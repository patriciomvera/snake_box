import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549069316126) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 5839167571) (lf 2056371)) (node (node (lf 9961593105864873598982) (lf 12214362166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094124083) (lf 136904298930391) (lf 1024065)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 1614019) (lf 1013431976446263456) (lf 3375413)) (node (lf 10846928735012479320070) (lf 7969930299079227113608) (lf 136905372803241) (lf 3408249))) (node (node (node (lf 4630814725) (lf 14362001443) (lf 4630814725) (lf 4630814725)) (lf 8855301943827497320616) (lf 12544308436063486623812) (lf 991351)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 35738221977645) (lf 1794203) (lf 14167657960940944228416)) (node (node (lf 8191210140627843104910) (lf 15772450916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 117111478853765) (lf 1062977070778040484) (lf 3178821)) (node (lf 11342749833) (lf 5436448837) (lf 132507057823949) (lf 3244417))) (node (node (node (lf 4764917767) (lf 12080971828) (lf 4764917767) (lf 4764917767)) (lf 1387172460461703204) (lf 119311441748167) (lf 2039929)) (node (node (lf 2080563207) (lf 15033983072) (lf 2080563207) (lf 2080563207)) (lf 139100905906333) (lf 14295867549) (lf 3244301)) (node (lf 106113677910173) (lf 56630687948871) (lf 8781695141208057757862) (lf 3539285)) (node (lf 1925307) (lf 6375989319) (lf 132507192058031) (lf 138548129792016))) (node (node (node (lf 110512261111943) (lf 100067638165556) (lf 110512261111943) (lf 110512261111943)) (lf 12282290327) (lf 6510288983) (lf 8389500989)) (node (node (lf 819742003734659206) (lf 126457259802696) (lf 819742003734659206) (lf 819742003734659206)) (lf 864796144299327662) (lf 123710025195735) (lf 3490079)) (node (lf 1466531) (lf 40136939708425) (lf 136904835916005) (lf 3506533)) (node (lf 1433647) (lf 62127843385361) (lf 958547) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 5839151123) (lf 1126035161941164210)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 12685107355) (lf 136903762026697) (lf 925793)) (node (node (lf 1279039888305635340) (lf 131955757547606) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1613893) (lf 15504023779) (lf 3522869)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 893035) (lf 3539321))) (node (node (node (lf 13221568645) (lf 15301640227) (lf 13221568645) (lf 13221568645)) (lf 3557187603) (lf 14564368581) (lf 974951)) (node (node (lf 7748434236364146507923) (lf 12885778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570810925) (lf 16980386011) (lf 3227907)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 125908377182341) (lf 1892455) (lf 3375433)) (node (lf 15637749897) (lf 7315496973) (lf 139104127590605) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 1597608) (lf 11208351879) (lf 11208351879)) (lf 12685058213) (lf 9076798002144061571270) (lf 16712130777)) (node (node (lf 5838659591) (lf 15436636262) (lf 5838659591) (lf 5838659591)) (lf 35738356211743) (lf 1135030266031079580) (lf 3375385)) (node (lf 123708011454623) (lf 127007486189767) (lf 1908841) (lf 3490135)) (node (lf 3020201997) (lf 14966972615) (lf 1080995317913600174) (lf 98966515908636))) (node (node (node (lf 1155085) (lf 109963242962996) (lf 1155085) (lf 1155085)) (lf 16711606453) (lf 53332287332425) (lf 16980598973)) (node (node (lf 153933775552520) (lf 136352864600136) (lf 153933775552520) (lf 153933775552520)) (lf 11806208975238779502624) (lf 123710025097375) (lf 3309861)) (node (lf 55528894275589) (lf 99135754527527676485877828) (lf 132506789404873) (lf 3457383)) (node (lf 4228243495) (lf 123709085573265) (lf 1007699) (lf 98966650126366)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 132503030833321) (lf 14698602707) (lf 8121131061)) (node (node (lf 88520417992845) (lf 12214689846) (lf 88520417992845) (lf 88520417992845)) (lf 16845889723) (lf 1117012018962530504) (lf 8389599297)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 55530236715013) (lf 57731139018789) (lf 3473719)) (node (lf 6715398561535624495238) (lf 1695949) (lf 1958123) (lf 3416479))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 65427317907527) (lf 7986798647)) (node (node (lf 117110136283269) (lf 138551351017536) (lf 117110136283269) (lf 117110136283269)) (lf 139101174472891) (lf 16980336797) (lf 3326211)) (node (node (lf 6509830175) (lf 16108052592) (lf 6509830175) (lf 6509830175)) (lf 8412670170696942895236) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 10994736881380318609442) (lf 1679557) (lf 9298226494919463764140) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 15033761888) (lf 13356032135) (lf 13356032135)) (lf 34638307581975) (lf 9076798002144061472918) (lf 8389615707)) (node (node (lf 84023517546408279781031942) (lf 16643981379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309039) (lf 53332690001999) (lf 3522841)) (node (lf 864779649745649808) (lf 127007083520135) (lf 62129454243913) (lf 3408225)) (node (lf 11879686309) (lf 14966972559) (lf 1085498367919587536) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 125356405981236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953493673) (lf 8120901717) (lf 909407)) (node (node (lf 153937533730824) (lf 125358553464916) (lf 153937533730824) (lf 153937533730824)) (lf 12953559201) (lf 1004422578034032798) (lf 3309863)) (node (lf 125905424130181) (lf 99135754527527676485861384) (lf 128108608430249) (lf 3285391)) (node (lf 91277957943850287122137102) (lf 132506252353741) (lf 679987) (lf 13087522846)))) (node (node (node (node (lf 1089541) (lf 13422362659) (lf 1089541) (lf 1089541)) (lf 132504104607913) (lf 1744981) (lf 7852564565)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548349) (lf 12765696389844703002650) (lf 8121098337)) (node (node (lf 105014031999119) (lf 136354475212896) (lf 105014031999119) (lf 105014031999119)) (lf 117111747322053) (lf 107598678076771388835266596) (lf 3408193)) (node (lf 11342766217) (lf 1794255) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 1543577607) (lf 16643981347) (lf 1543577607) (lf 1543577607)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 16712130743)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 106115557073053) (lf 16980385997) (lf 3547567)) (node (node (lf 4362346513) (lf 16913358972) (lf 4362346513) (lf 4362346513)) (lf 56630151028807) (lf 127008828350631) (lf 3391829)) (node (lf 1433763) (lf 15906480269) (lf 7449927759) (lf 9664552976))) (node (node (node (lf 1140924421) (lf 1925288) (lf 1140924421) (lf 1140924421)) (lf 11437512780695877238806) (lf 48934106603593) (lf 16980598971)) (node (node (lf 100615985488007) (lf 116561655005256) (lf 100615985488007) (lf 100615985488007)) (lf 106115691372703) (lf 6376087639) (lf 3391773)) (node (lf 417827) (lf 7896134315035445444742) (lf 66527500738633) (lf 3342691)) (node (lf 15906218149) (lf 53331750412305) (lf 1085498367650955440) (lf 123155772080156))) (node (node (node (lf 918828892453707908) (lf 131953475846196) (lf 918828892453707908) (lf 918828892453707908)) (lf 105565331554472) (lf 123709622509781) (lf 14093861976347205419070)) (node (node (lf 50029859676187) (lf 131955623329876) (lf 50029859676187) (lf 50029859676187)) (lf 565315) (lf 15101321377) (lf 3260715)) (node (lf 8412526040113757855906) (lf 119311039013061) (lf 136904835899593) (lf 3506547)) (node (lf 11745419407) (lf 132505178546321) (lf 2023635) (lf 123155906297886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1376291) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450033) (lf 6107603027) (lf 1859795)) (node (node (lf 87420906365063) (lf 13087719478) (lf 87420906365063) (lf 87420906365063)) (lf 4228341787) (lf 136903762043081) (lf 991345)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 1630403) (lf 1859683) (lf 3391797)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 132506789159081) (lf 3449251))) (node (node (node (lf 9463472261) (lf 14362632278) (lf 9463472261) (lf 9463472261)) (lf 1466419) (lf 1531287650685304900) (lf 8121147495)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 35738221977629) (lf 14698569883) (lf 3162371)) (node (node (lf 8191210140627843072142) (lf 131956697071716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 125907571875973) (lf 1044961022799544484) (lf 3211591)) (node (lf 15637749925) (lf 7315529805) (lf 132507057823917) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 12215189558) (lf 4765048839) (lf 4765048839)) (lf 11363716799950764785700) (lf 122610110881991) (lf 8121147497)) (node (node (lf 3691241495) (lf 15301640259) (lf 3691241495) (lf 3691241495)) (lf 7084401006900703232156) (lf 16980287645) (lf 3293455)) (node (lf 123705863954589) (lf 56630687883271) (lf 9076843046387410583718) (lf 3359063)) (node (lf 1053944579064430754) (lf 14027448519) (lf 132507191861423) (lf 86871887822876))) (node (node (node (lf 110512261111941) (lf 105565196386356) (lf 110512261111941) (lf 110512261111941)) (lf 9076653868811560468630) (lf 66526426882121) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 13422649416) (lf 963870385950048390) (lf 963870385950048390)) (lf 1581121) (lf 123710025195679) (lf 3178789)) (node (lf 1859747) (lf 57729259986953) (lf 128108608659657) (lf 3539301)) (node (lf 3288719399) (lf 123709085573321) (lf 958515) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 12214255651) (lf 1597573) (lf 1597573)) (lf 132504104607919) (lf 14430150867) (lf 8389599349)) (node (node (lf 26939175837705) (lf 123157516910646) (lf 26939175837705) (lf 26939175837705)) (lf 16845873339) (lf 136904298930377) (lf 925761)) (node (node (lf 1279055281669775386) (lf 136353804124246) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 46734412161093) (lf 1876069) (lf 3359031)) (node (lf 127004935774343) (lf 745549) (lf 876643) (lf 3187075))) (node (node (node (lf 13221601413) (lf 15302156388) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 14295802005) (lf 974935)) (node (node (lf 117108525670547) (lf 15772155968) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 15101288605) (lf 3252619)) (node (node (lf 18144022470673) (lf 136354877866086) (lf 18144022470673) (lf 18144022470673)) (lf 8412670172896167502018) (lf 57731273482279) (lf 3408201)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 139104127590573) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 13423149128) (lf 13355835527) (lf 13355835527)) (lf 12148056213) (lf 8191327264458147414166) (lf 136905708339416)) (node (node (lf 5838921751) (lf 1925187) (lf 5838921751) (lf 5838921751)) (lf 4362592311) (lf 1826911) (lf 3408153)) (node (lf 106113677893777) (lf 113812943986823) (lf 66527500755045) (lf 3539287)) (node (lf 7315234853) (lf 16040714439) (lf 1076488969238724782) (lf 100066027552796))) (node (node (node (lf 15944059559941) (lf 116560312827956) (lf 15944059559941) (lf 15944059559941)) (lf 12953510057) (lf 6510288981) (lf 16980484285)) (node (node (lf 153937533730838) (lf 138551887888456) (lf 153937533730838) (lf 153937533730838)) (lf 12953575613) (lf 122610245099679) (lf 3162407)) (node (lf 10773348923200854310916) (lf 99135164195684672269221896) (lf 132506789404841) (lf 3506535)) (node (lf 3154436111) (lf 132505178595473) (lf 1007667) (lf 100066161770526)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 132504104607917) (lf 14430134419) (lf 8389566565)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 1117015867454554312) (lf 8389533793)) (node (node (lf 52231030448159) (lf 15033262176) (lf 52231030448159) (lf 52231030448159)) (lf 55531042086981) (lf 107598678076773038304280644) (lf 3506487)) (node (lf 8486285992611741450374) (lf 1679555) (lf 2056427) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 1925283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550856883) (lf 52232641372183) (lf 7986667575)) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (lf 139100906021045) (lf 15101239501) (lf 3350935)) (node (node (lf 2214830097) (lf 16643981419) (lf 2214830097) (lf 2214830097)) (lf 8412670172895966150788) (lf 108203214755541699262988326) (lf 3293515)) (node (lf 1433773) (lf 15906480325) (lf 1957999) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 15302197348) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11437260579116744491030) (lf 9076798001593970114710) (lf 1007707)) (node (node (lf 100615985488019) (lf 16644595832) (lf 100615985488019) (lf 100615985488019)) (lf 4228309023) (lf 6510338135) (lf 3244315)) (node (lf 1335331) (lf 127008023109831) (lf 66527500755017) (lf 3490145)) (node (lf 12685025453) (lf 16040714383) (lf 1085498367919587504) (lf 109961632350236))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 16711688373) (lf 6510288969) (lf 909375)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 12953460897) (lf 1843297) (lf 3162411)) (node (lf 125906229502117) (lf 119310502125765) (lf 136905372803301) (lf 3482023)) (node (lf 11879702695) (lf 132505178579089) (lf 111830139851395718072385586) (lf 109961766567966)))) (node (node (node (node (lf 872488965) (lf 13423108168) (lf 872488965) (lf 872488965)) (lf 132503030800529) (lf 12544308436063486623812) (lf 7852564533)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 35738222026805) (lf 1827035) (lf 8121098305)) (node (node (lf 7010483411371519295630) (lf 138553498501216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 125907840344261) (lf 130307766132933) (lf 3506497)) (node (lf 15637749927) (lf 1794243) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (lf 1482805) (lf 103367511405016791359471638) (lf 16577781975)) (node (node (lf 2080563219) (lf 14362001475) (lf 2080563219) (lf 2080563219)) (lf 139101174472877) (lf 15101173917) (lf 3383707)) (node (node (lf 6509830161) (lf 136355548954736) (lf 6509830161) (lf 6509830161)) (lf 56630687899719) (lf 131407143297191) (lf 3424597)) (node (lf 1532079) (lf 1695823) (lf 7449927727) (lf 15771762704))) (node (node (node (lf 4899020805) (lf 16107503728) (lf 4899020805) (lf 4899020805)) (lf 11437512784544503480342) (lf 66526426882133) (lf 16846119099)) (node (node (lf 118208171532423) (lf 117661166649416) (lf 118208171532423) (lf 118208171532423)) (lf 106115691307167) (lf 6376087583) (lf 3440925)) (node (lf 811043) (lf 8486430125394151096454) (lf 66528037642313) (lf 3375461)) (node (lf 15906349229) (lf 53331750395977) (lf 1085497268139327664) (lf 125354795368476))) (node (node (node (lf 1171471) (lf 136351522422836) (lf 1171471) (lf 1171471)) (lf 136351657132200) (lf 119311441764553) (lf 1024121)) (node (node (lf 10404369013426501148690) (lf 136353669906516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 581699) (lf 15101272273) (lf 3309867)) (node (lf 1368103) (lf 114912455598217) (lf 136904835899561) (lf 3539315)) (node (lf 16040452263) (lf 132506252353681) (lf 2023603) (lf 125354929586206))))) (node (node (node (node (node (lf 1106053) (lf 1376419) (lf 1106053) (lf 1106053)) (lf 35737416622097) (lf 5704933395) (lf 1859763)) (node (node (lf 96217938927759) (lf 109963377180726) (lf 96217938927759) (lf 96217938927759)) (lf 8254873627) (lf 123709622493385) (lf 991329)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 1728707) (lf 6913040483) (lf 3424565)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 136904835670185) (lf 3473785))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 3691421747) (lf 1531287650886656068) (lf 8121147479)) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (lf 68723839311925) (lf 16846119067) (lf 3187075)) (node (node (lf 8191210140077751713934) (lf 136354743648356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 125908377247941) (lf 1062975421309026468) (lf 3293511)) (node (lf 11879653513) (lf 5436448781) (lf 139104396091597) (lf 11275468816))) (node (node (node (lf 10134560903) (lf 12886278208) (lf 10134560903) (lf 10134560903)) (lf 1387172460931489828) (lf 119311441649815) (lf 8121131113)) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 16980222109) (lf 3457297)) (node (lf 106113677910161) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 3408215)) (node (lf 1417261) (lf 14966989007) (lf 131407143362735) (lf 10940022812))) (node (node (node (lf 110512261177481) (lf 12080144436) (lf 110512261177481) (lf 110512261177481)) (lf 12953510069) (lf 5973401673) (lf 16980599021)) (node (node (lf 2214780937) (lf 15772221512) (lf 2214780937) (lf 2214780937)) (lf 35738356260897) (lf 123710025162959) (lf 3195173)) (node (lf 1351717) (lf 44535120437257) (lf 128108608659625) (lf 3359079)) (node (lf 4228259887) (lf 132505178595529) (lf 974931) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 132503030849681) (lf 14698586323) (lf 8121131109)) (node (node (lf 44531361882121) (lf 125356540198966) (lf 44531361882121) (lf 44531361882121)) (lf 12819325107) (lf 1008925627905638600) (lf 794689)) (node (node (lf 1279055281468424204) (lf 138552827412566) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 55531042054213) (lf 57731139264549) (lf 3408183)) (node (lf 127005875364007) (lf 745551) (lf 1007723) (lf 3219847))) (node (node (node (lf 11074183301) (lf 15435874339) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 972894631594852500) (lf 974903)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 95509714830349899919622172) (lf 16980336853) (lf 3260675)) (node (node (lf 2214846481) (lf 138553901154406) (lf 2214846481) (lf 2214846481)) (lf 7822338331541218279556) (lf 57731273252903) (lf 3457353)) (node (lf 483373) (lf 1712333) (lf 8855504637150434525356) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 14228455508) (lf 11208417415) (lf 11208417415)) (lf 846776247694688404) (lf 9076798002144061571222) (lf 2056315)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 4362592303) (lf 53332690034775) (lf 3473689)) (node (lf 123708011454621) (lf 127008023060679) (lf 57731273498697) (lf 3391835)) (node (lf 4094009357) (lf 13893165199) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 24740957921293) (lf 117659824472116) (lf 24740957921293) (lf 24740957921293)) (lf 16711688375) (lf 66526426865737) (lf 139105000063164)) (node (node (lf 153937533648904) (lf 117661971955796) (lf 153937533648904) (lf 153937533648904)) (lf 12953575601) (lf 122609976598687) (lf 3211559)) (node (lf 125905692598437) (lf 99135754527523827993837576) (lf 136904835915977) (lf 3178857)) (node (lf 7449468967) (lf 123709085556937) (lf 811091) (lf 105563719991326)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 132503030833297) (lf 14698569875) (lf 8389566549)) (node (node (lf 7674638256168252850316) (lf 136351656640566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845856923) (lf 6376087579) (lf 8389533761)) (node (node (lf 86441664369572614550798358) (lf 15772418144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042021381) (lf 107598678076773038304280612) (lf 3522871)) (node (lf 11342766245) (lf 1794253) (lf 1941613) (lf 3539325))) (node (node (node (lf 1105927) (lf 16107044899) (lf 1105927) (lf 1105927)) (lf 12282388627) (lf 103367511432038939215151174) (lf 16712130791)) (node (node (lf 954862087519248530) (lf 13423370312) (lf 954862087519248530) (lf 954862087519248530)) (lf 139100906021021) (lf 16980386005) (lf 3416479)) (node (node (lf 4362346525) (lf 16644923512) (lf 4362346525) (lf 4362346525)) (lf 1630279) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 1532077) (lf 13758931085) (lf 7584211047) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 15436415078) (lf 1122313) (lf 1122313)) (lf 11437512784544503578662) (lf 1777753) (lf 1007675)) (node (node (lf 118208171532435) (lf 16912449603) (lf 118208171532435) (lf 118208171532435)) (lf 4228243487) (lf 6510338127) (lf 3277083)) (node (lf 303139) (lf 127007486173319) (lf 66528037642341) (lf 3514795)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 116558702215196))) (node (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 16711590057) (lf 8120967257) (lf 778303)) (node (node (lf 17044376608787) (lf 14227955796) (lf 17044376608787) (lf 17044376608787)) (lf 869299194305052832) (lf 12986944728738332016672) (lf 3195179)) (node (lf 125906229436549) (lf 119311039013063) (lf 132506789388489) (lf 3359091)) (node (lf 16040468655) (lf 132506252353737) (lf 2056439) (lf 116558836432926)))) (node (node (node (node (lf 2483101701) (lf 14227767331) (lf 2483101701) (lf 2483101701)) (lf 132504104607889) (lf 1531272257522516036) (lf 7852433461)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 33539064504349) (lf 1794259) (lf 8120967233)) (node (node (lf 8191075032088930599054) (lf 126459138850916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 112713432342661) (lf 130307497435301) (lf 3522881)) (node (lf 11879653541) (lf 1053962173398220994) (lf 68726792429613) (lf 3506559))) (node (node (node (lf 4764803079) (lf 16912449571) (lf 4764803079) (lf 4764803079)) (lf 1387141674136125476) (lf 103367511432038939215052822) (lf 16577781943)) (node (node (lf 3691175955) (lf 14362894422) (lf 3691175955) (lf 3691175955)) (lf 139101174472861) (lf 16980385949) (lf 3178761)) (node (node (lf 6510092321) (lf 138554572243056) (lf 6510092321) (lf 6510092321)) (lf 47833655336967) (lf 9076870068535266394310) (lf 3473749)) (node (lf 1925295) (lf 5436465223) (lf 7449731119) (lf 131951059927056))) (node (node (node (lf 4899086345) (lf 16644374648) (lf 4899086345) (lf 4899086345)) (lf 12282388647) (lf 5973401685) (lf 1135045110511911098)) (node (node (lf 118209782210711) (lf 123158724870216) (lf 118209782210711) (lf 118209782210711)) (lf 105015911309471) (lf 6376054863) (lf 3490077)) (node (lf 1351843) (lf 8486466157489704943750) (lf 13282160193960349040712) (lf 3391845)) (node (lf 15906218125) (lf 53331750395921) (lf 974965) (lf 10469859356))) (node (node (node (lf 17043571204103) (lf 138550545711156) (lf 17043571204103) (lf 17043571204103)) (lf 1531963) (lf 136903762043093) (lf 1024113)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 680003) (lf 15101272225) (lf 3326251)) (node (lf 56628540203047) (lf 119310502109321) (lf 128108474212521) (lf 3252619)) (node (lf 16040583343) (lf 8265082710607389065360) (lf 2056419) (lf 131951999451166))))) (node (node (node (node (node (lf 1204357) (lf 12080021539) (lf 1204357) (lf 1204357)) (lf 106114751783081) (lf 6107619411) (lf 1728691)) (node (node (lf 113810124972175) (lf 116560447045686) (lf 113810124972175) (lf 113810124972175)) (lf 12819341499) (lf 136904298930389) (lf 991297)) (node (node (lf 10478020867438799962124) (lf 15772336214) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1859779) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 9150666052579048063176) (lf 3506553))) (node (node (node (lf 11074084997) (lf 15033720928) (lf 11074084997) (lf 11074084997)) (lf 3959857203) (lf 14564368595) (lf 8121147447)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 33538661785629) (lf 15101288661) (lf 3195139)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (lf 125907840311429) (lf 1062977070777794724) (lf 3342663)) (node (lf 15637815465) (lf 5167947789) (lf 139104396091565) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 1376323) (lf 13355786375) (lf 13355786375)) (lf 12148170917) (lf 118211661586583) (lf 13872496543863466164312)) (node (node (lf 3691175943) (lf 15435874371) (lf 3691175943) (lf 3691175943)) (lf 4362592315) (lf 1008926177527169180) (lf 3277079)) (node (lf 123705863954577) (lf 118211393167559) (lf 9076870067985174806694) (lf 3473751)) (node (lf 4094009381) (lf 16040730831) (lf 1080995317913796782) (lf 11275567132))) (node (node (node (lf 756683911430455428) (lf 13087703092) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282405033) (lf 8120901719) (lf 139105067180221)) (node (node (lf 5972959255) (lf 131954818023496) (lf 5972959255) (lf 5972959255)) (lf 4362575905) (lf 123710025162911) (lf 3227941)) (node (lf 55528894341157) (lf 57729259970569) (lf 136905372803303) (lf 3408231)) (node (lf 7449485359) (lf 132506252353743) (lf 974899) (lf 11275583518)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 106114751766697) (lf 14295916691) (lf 8121131093)) (node (node (lf 82209907356971112272592904) (lf 126456051843126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 12819325083) (lf 1117015867454570708) (lf 8389599329)) (node (node (lf 1279055281669775372) (lf 125359358771296) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 46734143692805) (lf 55531981545509) (lf 3424567)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 1941739) (lf 3391869))) (node (node (node (lf 13221666949) (lf 15436374118) (lf 13221666949) (lf 13221666949)) (lf 12282405043) (lf 1761367) (lf 7986798679)) (node (node (lf 117110136348821) (lf 136352327729216) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187741) (lf 14698586269) (lf 3293443)) (node (node (lf 4362346527) (lf 16107044971) (lf 4362346527) (lf 4362346527)) (lf 8412634141899923931268) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 483375) (lf 15906513101) (lf 9298240007368015970476) (lf 13087408144))) (node (node (node (lf 13355901063) (lf 14362673238) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 9076770979996205891734) (lf 1024123)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 4228341815) (lf 6510338139) (lf 3490073)) (node (lf 123708011454609) (lf 118210990497927) (lf 66528037642343) (lf 3318163)) (node (lf 7315234829) (lf 16040845519) (lf 132507192107217) (lf 10469531676))) (node (node (node (lf 42333143965709) (lf 123157382692916) (lf 42333143965709) (lf 42333143965709)) (lf 16711606441) (lf 5973385289) (lf 1007711)) (node (node (lf 1261056276323024904) (lf 123159530176596) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 12953559217) (lf 1008928926708908190) (lf 3227943)) (node (lf 125906229469349) (lf 99135754527527676485877768) (lf 136904835915945) (lf 3211625)) (node (lf 4228243471) (lf 132505178579145) (lf 811059) (lf 10603749406)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751733905) (lf 8043744303020015894674) (lf 8389566517)) (node (node (lf 7674638256168252850312) (lf 138550679928886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9224227824150620029082) (lf 8255135771) (lf 8389402689)) (node (node (lf 86441664369572614550765582) (lf 131956428636256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 97926681079912863791333380) (lf 107598678058756990325784612) (lf 3277117)) (node (lf 11879653543) (lf 1695939) (lf 68727060930661) (lf 3359103))) (node (node (node (lf 1006706695) (lf 16107462768) (lf 1006706695) (lf 1006706695)) (lf 12550824083) (lf 103366625961301253300994070) (lf 16712130775)) (node (node (lf 954862087519248516) (lf 14227767363) (lf 954862087519248516) (lf 954862087519248516)) (lf 139101174472885) (lf 15101239453) (lf 3514795)) (node (node (lf 6509830173) (lf 16912449643) (lf 6509830173) (lf 6509830173)) (lf 47834058006599) (lf 128108608413863) (lf 3375445)) (node (lf 1925293) (lf 1941709) (lf 62129856897103) (lf 123154966773776))) (node (node (node (lf 4899020807) (lf 1376363) (lf 4899020807) (lf 4899020807)) (lf 11437512784544503578646) (lf 53332287348821) (lf 16980599003)) (node (node (lf 118209782145171) (lf 16913031292) (lf 118209782145171) (lf 118209782145171)) (lf 106115691405471) (lf 6510338079) (lf 3375389)) (node (lf 319523) (lf 127008023044231) (lf 62129454227529) (lf 3539297)) (node (lf 12684992677) (lf 1712209) (lf 1085498367919390896) (lf 117658213859356))) (node (node (node (lf 918828892453732493) (lf 15772057652) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711688361) (lf 8120901705) (lf 8255168575)) (node (node (lf 32437673631771) (lf 15772319828) (lf 32437673631771) (lf 32437673631771)) (lf 1597507) (lf 15101321433) (lf 3244331)) (node (lf 6641602578041397330052) (lf 114912455614601) (lf 132506789388457) (lf 3391859)) (node (lf 12819226791) (lf 123709085524113) (lf 2023651) (lf 117658348077086)))) (node (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 7084346957107568115856) (lf 1531287650886656082) (lf 2023543)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 2056411) (lf 7584096321)) (node (node (lf 8191210140627843104918) (lf 15301697636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377215173) (lf 1062977070778040516) (lf 3547567)) (node (lf 97318121808009) (lf 1679437) (lf 139104396091621) (lf 3539327))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 1387172460931489842) (lf 103367511432038389123694614) (lf 16577650871)) (node (node (lf 5838659603) (lf 15033172035) (lf 5838659603) (lf 5838659603)) (lf 139100905971885) (lf 16980287693) (lf 3178765)) (node (node (lf 88521357631633) (lf 138555109113976) (lf 88521357631633) (lf 88521357631633)) (lf 56629748359175) (lf 9076870068535266394278) (lf 3490133)) (node (lf 1532067) (lf 7449747535) (lf 132507192058063) (lf 136349106503696))) (node (node (node (lf 9740205138888510980100) (lf 16912810108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819292327) (lf 53332287348809) (lf 2072701)) (node (node (lf 118209782145159) (lf 125357748158536) (lf 118209782145159) (lf 118209782145159)) (lf 105015642808479) (lf 6376054815) (lf 3522845)) (node (lf 1368227) (lf 1646665) (lf 132506789404901) (lf 3457381)) (node (lf 8707709976289488437388) (lf 53331750363153) (lf 958563) (lf 131951865233436))) (node (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 4228358203) (lf 123709622509769) (lf 1024097)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 811075) (lf 15101206689) (lf 3457327)) (node (lf 56628540137479) (lf 8560262142083443769540) (lf 136905372803273) (lf 3375481)) (node (lf 16040452239) (lf 1728595) (lf 2056403) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x117e19d845f0869 0x1d724a0c4010871 0x179421b49438f22 0x1aec3a18437887a) (w 0x8fa21ec0ef0d92 0x1d0a4a2c2250c3a 0x1ca639489478f32 0x1b244a4c7990e15)) (q (w 0x252e11280eb04ae 0x5aa3c7c7910f1d 0xc35186a50dc6 0x32c22e80ea929b) (w 0x25464a386c8929f 0x119407789538872 0x17c421c495580ba 0x89412b49578bce))) (q (q (w 0x107a4adc0cd12b3 0x1e5a4aec40108b2 0x68412647978f32 0x112c2fc845092bf) (w 0x114627283470897 0x2c4190c3210859 0x2586151823e8163 0x21c24b1c5f10bc2)) (q (w 0x259643c887d0b3e 0x23e447e859f11e1 0x25a615b866c92cf 0x246c45881491001) (w 0xb5c16d81c292d7 0x25be282852e92db 0x1cda36cc7910db1 0x22ba4b8c7430f32)))) (q (q (q (w 0x25ce48c87ff0292 0x25d638287830db5 0x108238cc7910e31 0x116c21a897792e2) (w 0x17ca4bcc4010c1e 0x1c123bac6bb0eea 0x252438047058f06 0x25f63c8873892f7)) (q (w 0x90e08789750485 0x1c0a3a9c7550ea5 0x3ea38cc2e90e32 0x113a142c497050a) (w 0x1e0c39d4497869a 0x43c21186db0e77 0x2606273844c92ff 0x25e24c1c34f0895))) (q (q (w 0x152c48749798c4a 0x261e24a84f4930b 0x952107c20f0385 0x9020f5c1ef03d6) (w 0x178c11e4989844a 0x1adc36e423d848a 0x1bec3a78732848b 0x24fa35bc1b1071e)) (q (w 0x178421246dd8cfe 0x1acc37e441d883a 0x1e443c044258362 0x17bc28b46fd8e06) (w 0x26363c887029317 0x234e41d88d3002d 0x1cfc4c7c7550e0d 0x264e21082411323))))) (q (q (q (q (w 0x26563af87730e79 0x1cfa4cbc5170842 0x18744c9473f8eaa 0x1d963cc87649327) (w 0x245a3ccc59f0ba1 0x1a0c45649998d06 0x2676258839c9337 0x10824cfc68b1275)) (q (w 0x1bec0d849a18be2 0x268e34588e68df7 0x21144d2c68b10b5 0x26a634388a2934f) (w 0x17424d5c3cb0b95 0xec41ce49ad8766 0x26be28083c90936 0x26c62d382110bb5))) (q (q (w 0x1c0c12b86b50e19 0x189c3088989044a 0x1f943f880169367 0xd4c1a488da8fcb) (w 0x6440dd82388fe3 0x26d60af827704e6 0x192a3c9c7050f25 0x115429b89b78c6a)) (q (w 0x26ee16582549373 0x1c5421f86b90e95 0x26fe18f8522937b 0x10d24e0c65b0c11) (w 0x17c411f49c389a6 0x271e244864a938b 0x1aa2387c7830e1d 0xc37b87838efa)))) (q (q (q (w 0x148c0ec85ae9393 0xafc0e149cb8a3e 0x1e0c39842bf8566 0x270a3c1c38f0006) (w 0x16a428f49c38c56 0x273e2d48520939b 0x274611b86590c11 0x18b44e9c22504a9)) (q (w 0xad416081c293ab 0x2676262899c93af 0x48c08e828f05c1 0xb8635986b0851f) (w 0x144a054c2310151 0x1ce43ae841b0bda 0x8cc30442318d6a 0x1824252865c8d63))) (q (q (w 0x48c0508447136a 0x147a050c0510242 0x1d22223c41b0612 0x1ace38984a58eaa) (w 0x1d26123825d04f1 0x18223aec2cb13a9 0x187420f49d58cae 0x2294186889c93b3)) (q (w 0x277614c82f493b7 0x17424efc401083d 0x192a4f0c5d903aa 0x1acc21b49e388fa) (w 0x256e319895a93cb 0x279e2e889e10b61 0x12241ba85d911f1 0x7cc0cb819093d3)))))) (q (q (q (q (q (w 0x1ace359825893d7 0x27b60658225086e 0x21e44f7c62b09a6 0x1d5439749f19126) (w 0x1b4635c86d093e7 0xa4fac30d0835 0x3c2354c6ab0d52 0x17c420f46ab8d96)) (q (w 0x7cc17a49f78482 0xebc2d849f983ee 0x47a4fdc5d30bb2 0x10444e040fd81fa) (w 0x21a4186887093fb 0x1c5635c871493ff 0x1c22500c1870385 0xc3c46f46b98d72))) (q (q (w 0x27240d84709862a 0x1bde37b81b09393 0xe3a501c5ef04a9 0x196435847318e62) (w 0x7cc0cb81c30322 0x28160af85d913c2 0x1b2a4e8c41313a1 0xcb2381c7030f22)) (q (w 0x281e28f80310762 0x6423a4c1950e91 0x9cc13681790366 0x5e6422819502be) (w 0x281e0ca8419140e 0x26d20bcc19502f1 0x91c3a48177000e 0xe7432b860904ba)))) (q (q (q (w 0x163c0ec81790b52 0x57c181868d140e 0x239a0bcc19500a2 0x1a3444e42478d12) (w 0x192c22081788e93 0xd3429c85370c6a 0x1874120417986a6 0x26ee31689ba936b)) (q (w 0x281e06182d31295 0x2440194a098c5a 0x5c05a8125023e 0x4043048237051a) (w 0xe740e187ed0cae 0x169c2cf8a090656 0x174c09b83af07fa 0x65c0cc87cd140a))) (q (q (w 0x267422184450882 0x22ac456887f0c96 0x1440af84f30606 0x61c0bc868d0832) (w 0x26e41a683530312 0x18d429b853b0a72 0x5e634688628123 0x24613b82750122)) (q (w 0x1b34396c7730e59 0x2960528238933b 0x242098c1311411 0x1ce420e40918d12) (w 0x1743d24a0b8d6a 0x283e50487e6941b 0x16ac2904a119086 0x18b4061825a9427))))) (q (q (q (q (w 0x1441d68a04942b 0x164c32b839d10b6 0x18d4181825d0c12 0xd4c29c853b0a6e) (w 0x2866220864a942f 0x285e29b8635142e 0x27e40938a111081 0x9cc05281250cd6)) (q (w 0x6440fb81f90376 0x2112508c05102be 0x4dc3e64a1b8d1a 0x284450d4a1d827a) (w 0x16941ce86570c12 0x110c222885b0ba6 0xd4c29d86350606 0x57c0c881f3037a))) (q (q (w 0x2443448a1700a2 0x192c29b85391372 0x18d450c85370c6a 0x25f436540918a6e) (w 0x1a943518002888b 0x1a3413688b08d47 0x2860a280a08d4b 0xff405081311001)) (q (w 0x174c2ec89fb0b42 0x6ec0fc81f703e6 0x9cc0c8887d0366 0x225c325844304ee) (w 0x57c27986350d4a 0x14e429d853700a2 0x24e41a9834d1372 0x1a2449e868d1162)))) (q (q (q (w 0x7de1698a148143 0x24633f80910141 0x28635a8739083d 0x225a0fcc9470e01) (w 0x254421d444393de 0x100431980cb129e 0x1ad620089c28d4b 0x3aa39cc6b30875)) (q (w 0x107a4e1c41f088a 0x5644da49ef888a 0x57c4f549fb82aa 0x96c2f3825293d7) (w 0x2284136888884a7 0x9a44ec886284b7 0x3143f54a1190fe 0x9b44ec8860942b))) (q (q (w 0x1aec39b8a1104e6 0x96c20086b50e86 0x27e235ac3351372 0x21e23a1c2bd0282) (w 0x5ec26989ed0d12 0x1a2448449ed8c5a 0x22b24f6c27313da 0x17644f689f98d12)) (q (w 0x1a3435a824f13d6 0x244325848d06ea 0x13cc31a83350832 0x26e429d853700a2) (w 0x1a242ec88ac8123 0x11f424483590786 0xdd60288303113e 0xdd235ac48906b1))))))) (q (q (q (q (q (q (w 0x24429d81f30d1a 0x27b629b86350c96 0x3c2213c4270c11 0x1a7c4224a1180b6) (w 0x28142ff8426942f 0x22b424483590786 0x285c346889f1156 0x57c181819104ba)) (q (w 0x24429c853b00a2 0x27b429b86350c96 0xf0c1ac4427885e 0xc0c2e685d913d2) (w 0x14e419a89f08a73 0x1a244f4c64b085e 0x109c0c48275032e 0x26e429d805102f6))) (q (q (w 0x109e29b86350122 0x27b6048869f113d 0x27b423e869f1141 0x14dc31a864b084e) (w 0x27c629c890893db 0x278c502c68d113d 0x1440cb89ed13e2 0x18d432580910a76)) (q (w 0x213a4f6c4270a6e 0x109c4f6884d08fa 0x14dc31a864b0122 0x192c4f489f0884f) (w 0x27b6112825893d3 0x192c23e868913d1 0x9cc13689eb109a 0x5ec31a842704ee)))) (q (q (q (w 0x26e429d853700a2 0x19fc42f44278122 0x27c6194852293d3 0x278a50bc69f1279) (w 0x285a50cc5370c6a 0x14dc33f83750a72 0x14421380910a76 0x7cc29b86350c96)) (q (w 0x6420f9c2731432 0x57c13a81f304d2 0x19fc47e41f380a2 0x109c04881f306eb) (w 0x1aec385825883e7 0x109c04883748a73 0xdd6221890c8123 0x110e367898f047d))) (q (q (w 0x2e409146bb8bba 0x263e269884e8e17 0x8d620782350c11 0x285e43f81891089) (w 0xdd250cc26f10bd 0x19fc43e8a1902f6 0x109c4dc833506a6 0x278c35a41f383e6)) (q (w 0x2440f983030c96 0x24629b80510c6a 0x11320f9c6330e71 0xa4c30443758816) (w 0x11744364427852a 0x25ec11f453790d6 0x148c1d985208d6b 0x17641d785d28e73))))) (q (q (q (q (w 0xd4c1a4848c9373 0x1a9622e86a49433 0x119419d84df086d 0x10ec2f6852e943f) (w 0x288e04280969443 0x3e607b80f90d6d 0x150a512c67d127d 0x289e31a85610a12)) (q (w 0x1122514c4e50891 0x113a515c41109c2 0x28b631f80d70826 0x28be4a08971083d) (w 0x70a518c7550ed5 0x1082157c2af0572 0x22944ed82b98c32 0x1cbe518872e9467))) (q (q (w 0xdb2518c3cb0b91 0x142429f47298e52 0x25744b8843a946b 0x1004317833b08b2) (w 0x28de2da852e88b3 0x144a3b0c7550ec1 0x1dcc3b44995932a 0x28e627385008ed3)) (q (w 0x28ee1f384e50a01 0x3d403e807f1391 0x4ac08a811701ee 0x1fe33e88f880fb) (w 0x242207bc67d0ff9 0x264421149c98cfa 0x1d7e3b9875e947b 0x28fe0bd83350a85)))) (q (q (q (w 0x19b21bac47906e9 0x19ec4864a418b3e 0x291633d88fc9487 0x225a523c67b11d5) (w 0xf841b84a498cf6 0x15d41fa85d887c3 0x1e61dc80789497 0x3e2170c2e10005)) (q (w 0x4ac085810f00da 0x293633d89388257 0x1762527c681115d 0x19ec4584a5187ce) (w 0x2956282853094a7 0x182252bc68b1125 0x1c7c38e4a598516 0x296e326866c8e3b))) (q (q (w 0x23a23b0c7610d9d 0xd842104a5d88ca 0x298633d883e94bf 0x147a531c68310f1) (w 0x21f2532c5a10636 0xac40e14a678cf6 0x142429e4a698576 0x28be2008a2e94d7)) (q (w 0x29b6348869b1279 0x8e2537c5fd0a49 0x164c32e423982c2 0x172e2c885ca8cbb) (w 0x171a1aec30306b9 0xc0c1ad45c78b22 0xd66181835886b7 0x105a195c3010655)))))) (q (q (q (q (q (w 0xc041994417860a 0xcb6180832c8667 0xcc2197c301065d 0x11fc22843318602) (w 0x6460af819088a3 0x17220c9c15f0325 0x163c2d645c98b22 0x16be2c785ae8b5b)) (q (w 0x5da2d8c58f0b61 0x16444d5417782ba 0x278e31b89e29357 0x28c2052c2930149) (w 0x55c0c042938b22 0x60e0ab81828303 0xd1218bc2f9062d 0x162c283434585f6))) (q (q (w 0x5ae0aa816a8a0f 0x2622518c6111311 0x18bc22f49898c3a 0x287e0628a1e88bf) (w 0x25324d7c301135d 0x1abc001494d82aa 0x1a9e35380028d5f 0x6c2001c6ad0005)) (q (w 0x1bd40d846ad8de6 0x6c637c81b08de7 0xe3a0f8c6ff03e1 0x1cd41c746f58e66) (w 0x12663a68498871f 0x17ca283c7590a0d 0x1dec2f946f98eee 0x17ce3bc85f28dff)))) (q (q (q (w 0x1be224cc7910931 0x1dcc36246f98f22 0x7c63b981f08d8b 0x1b82367c7550d9d) (w 0x1c7c36f46e18eaa 0x1bae3c586ea8dbf 0x1b92356c78b0d59 0x1e3435346e58f1a)) (q (w 0x1bce3c686f28d4f 0x1bba373c77d0dcd 0x1dc400146ef8efa 0x6c63b881b08007) (w 0x1c92361c74f0d85 0x1d3c357471f8e9e 0x1bd63a786f48d5f 0x5a1cbc397002d))) (q (q (w 0xc0400b4305860a 0x1c9640980168603 0x5a17bc2f7002d 0xc1c00b43038606) (w 0xe4e1c98016860f 0x5a1cdc39b002d 0x231400b47339092 0x1d3645a80168e6b)) (q (w 0x5a3a7c8b9002d 0x235c00b47559136 0x1dc646780168eb3 0x5a3b9c8bd002d) (w 0x232400b47779106 0x1dee46080168ef3 0x5a3bec867002d 0x1f4400b478b8f5e))))) (q (q (q (q (w 0x5600a839c802f 0xe723c6c8170739 0x441ce400b8016 0xe76419878c8023) (w 0x1c92052c1610149 0x205417b472582a6 0xc1e0b1830685ef 0x1cca283c15b0a0d)) (q (w 0x20ac39a4733900a 0x1d3640d874c8e6b 0x1d523a7c81f0e9d 0x20fc3ac47559022) (w 0x1dc641b87708eb3 0x1dda3b9c8230ee5 0x20bc3bc4777901a 0x1dee413877a8ef3))) (q (q (w 0x1e2a3bec8090ef9 0x1f1400b478b8f46 0x15d418f8388802f 0x54469478d87ea) (w 0x1e4649a800b0022 0x6243d1c63d0a85 0x1f1638a82568f5f 0x8fa3e8c2d312b5)) (q (w 0x160c1c348138dfa 0x118c46c481587ea 0x1834478481788b6 0xcec43948338c1e) (w 0x1554438484990d2 0x1554449486790f2 0x156c46f4883911a 0x1564442489b8aaa)))) (q (q (q (w 0x116c4a048b5911a 0x184443848b98c4a 0x156443848bd8c1a 0x156447548c190d2) (w 0x1ac4bf48c5924e 0x23ea464c619062a 0x100c3c148cf88d6 0x111420e4783880a)) (q (w 0x8fa538c0f111af 0x29ce4c6897d1342 0x1b1a53ac0bd0d51 0x95a068c0d10006) (w 0x95a116c0bd045a 0x252420f85f10bca 0x3ac36586c912fa 0x17c412b46c78186))) (q (q (w 0x13b4275879094ef 0x4400a875494f3 0x141451b4a7b8016 0x56c28a8828946f) (w 0x31c53a4a7d82aa 0x29fe061825694eb 0x144a4c1c0db1305 0xbfc46188d50b2e)) (q (w 0xb1417a4a8185f2 0x2a1602a80e89507 0x2a1e06a80db11a5 0x106e17e82f90835) (w 0x2a2631d834d0891 0x2a2e205847b0899 0x57c2c881fb057d 0x1060208532951b)))))))) (q (q (q (q (q (q (q (w 0x191c28a875f0f09 0x145630686230a0a 0x107c20e83130f05 0xfc0204a8f8836) (w 0x2a4636887888083 0x144a549c64701de 0x169c4b64a958a0a 0x2a661a6853c952f)) (q (w 0xc0254dc3f90705 0xf7c1b84a9d8062 0x540088734953f 0x11ec24b4aa18016) (w 0x188c52a4aa38816 0x2a760ae8a9c94ab 0x29ea552c0b90895 0xe8c1184a7b9156))) (q (q (w 0x8743d442318742 0x162c28943a19126 0xfac04a43a38b12 0xd4c1ea4aa7810e) (w 0x13b404383eb0b7e 0x2aae00a83029553 0x1ce03985a703bd 0x2a5e17a8a970bb5)) (q (w 0x2ab62e0818d0a7d 0x5400580110ee5 0x29e42254907920e 0x1a344574aaf950e) (w 0x51417a4ab18d0a 0x51454b4ab3843a 0x2a2254bc21d07f2 0x3a2544c47b0816)))) (q (q (q (w 0x2ade3898ab58d9e 0x2ae62b4834d070d 0x17ac55dc5b30cf1 0xf941f787908bd7) (w 0x2afe1d8832e957b 0x19643364ac1885a 0x2b160088a9c9587 0x21fa563c00b065d)) (q (w 0x133c3984ac98d1a 0x180c22944cf89aa 0x2b362588a7a9597 0x2b3e27584ed14f5) (w 0x70a568c68d13f1 0x13d2569c2130416 0x180c2a14ad5899e 0x1a2447c4ad788a6))) (q (q (w 0x1a2433f893c95b3 0xd1c1a78aaa95b7 0x5400887709557 0xc741c44add9262) (w 0x14f40fd8190863b 0xa41bf4adf8a86 0x19fc4584ae1870e 0x2b96199837e95c7)) (q (w 0x10b2573c94904a5 0x1a7c4494ae9815a 0x127c32e469f90fe 0xd3c06f844a95d7) (w 0xd3e209830481bf 0x2bb610680850129 0x2a7a577c68d1141 0x11cc4744a9f80ba))))) (q (q (q (q (w 0x106c45b4af188ea 0x30c16482568837 0x2bd61d9832e95e7 0x29d457bc17f04b1) (w 0x2be637d86f70d5e 0xef61df83bd0a5d 0xbec17c83691165 0x25c0118094877f)) (q (w 0x2bee18a841c8047 0x28ba57cc63115f1 0x2c1814afd8c1e 0x10b425984a7013e) (w 0xf8c2804aff809e 0x217a581c4e91603 0xf241ae4b058cfa 0x2c26341885a960f))) (q (q (w 0x2172585c67b10bd 0x1a044224b0d8d0e 0x2c462658434961f 0xdb2589c68110bd) (w 0x16842ed4b15861a 0x214c2aa885a962f 0x2c6e34288509633 0x16de2db83390a5d)) (q (w 0x215258ec5e5083d 0xc5a58fc84b0aa6 0x2142590c6a30e42 0x5cc2904b238d12) (w 0x156c42d4b258b46 0x14f4048853e964f 0x27d630c89f49653 0x147a595c5090a41)))) (q (q (q (w 0x1072596c5610a12 0xcec21b4b2f861a 0x15842848b289663 0x1b9c3984b338c6a) (w 0x2cde3158a2e966b 0x42a59cc30d132d 0x1741f04b3b81e6 0x251c3b28a2087c3)) (q (w 0x2cf61fa85da9443 0x2cba4cac9950841 0x11a45974b3f88de 0x2d0e1fa85009683) (w 0x32c21d4b4588fe 0xdac02e87ac968f 0xbe417d83d707f6 0x1eb64a4877e86d7))) (q (q (w 0x95a5a4c5090c11 0x193c37c4b4b8596 0x2d3e09b8a70969b 0x11ac46bc8d701d5) (w 0x1a3444c4b51826e 0x2d5609b80ea96a7 0x2d1a5abc581108d 0x18cc17e82fb08ba)) (q (w 0x2d6e4c8823e96b3 0x22fa5aec67b11a9 0xa8c3e74b5f8d0a 0x18342ac851296c3) (w 0xbe42ca859f1186 0x1a1c44c4b6385fe 0x2d9e1fa88b296cb 0x48a5b4c3490a79)))))) (q (q (q (q (q (w 0x18ec54c4b6b8112 0x5400582f69533 0x232c1d683e705ef 0x2dbe25a88b696db) (w 0x2dc6305860f11aa 0x2d72580c4e51601 0x7640bb4b73896a 0x125e31d849696eb)) (q (w 0x2daa5bbc31f0859 0x2b845724b6b89d2 0xfd423f85a515cb 0x1a0c4664b79967a) (w 0xdae1b58b6696f7 0xca3e2c7c50e95 0x18b43ba407780ee 0x193617f82fd0c9a))) (q (q (w 0x29c25b3c68b1199 0xfa42804b7d80ba 0x1d8e35c876296ff 0x2e0622683c9089d) (w 0x2e0e3ba8701047d 0x29fa4c0c4811301 0x1c544ad4a7f844a 0x2e1e2b689b6970b)) (q (w 0xbf430e8a3d047d 0x11ac20e4a3d85f2 0x2e2e34088d49713 0x159c3254b8d9132) (w 0x15844db4b8f8c6a 0x2e4e1698a7e9723 0x2e56224804f0899 0x2e525cbc68b1131)))) (q (q (q (w 0x2e6631b840b08fa 0x1c4a5cdc6370c95 0x120c3254b9d8dc2 0x18dc240864a973f) (w 0x2e8e2cf85209743 0x211a5d2c32d0a45 0x18742104ba784ea 0x14825d4c2f905fa)) (q (w 0x1740774bab8492 0x12945ac8b6e975b 0x9dc4234b6f8e26 0x185c11f4b5396a6) (w 0x25dc5ac4baf844a 0x2e525acc2f905fa 0x95a5d8c5f50bfe 0x1be25cec115173a))) (q (q (w 0x139c4c14bb3844a 0xefc2ad88cc9307 0xdae45983d706d6 0x2d625dac225047d) (w 0x121445d88b70c1e 0x2d6622a888108fe 0x2d8c5dbc2190bb5 0x15242ad88cd108e)) (q (w 0x1e041b5c36b0c8e 0x1cf44be872d0ebe 0x1dfc1b54b639166 0x1d1c4a389430e5a) (w 0x11e445d8b470e8a 0xbf417d8b630836 0x22cc44084550c4e 0x2d74343889916b2))))) (q (q (q (q (w 0x445b6436b96e2 0x2d6631386468837 0x2d8e423827116c9 0x2b0a17bc01105ed) (w 0x232c20d4b658b3e 0x12d45c5441b87ce 0xbde46582f696db 0x232e5b98471116d)) (q (w 0x2dc6307845b0c8d 0x230a5c5c5090a45 0x156c2ac88cd1482 0xdfc25c83329773) (w 0x22ec55c834d00c6 0x189c17e82fb168e 0x211c2a588c70a92 0x22cc1fa8a411186))) (q (q (w 0x1e04323864d1772 0x108439b897d128e 0x89431382f905fa 0x2d8c45b88650c22) (w 0x10821b5c88106d6 0xbe417e864d96b6 0x2204112836b0532 0x22dc5b188650c22)) (q (w 0x139417b436b96ba 0xdac5bd4ab989c2 0xaac51e436b96e6 0x12e425d88d50f9e) (w 0x3344de87d08f9f 0xdae465836a8fa3 0x89425987cf116d 0x2e9c43247cf9102)))) (q (q (q (w 0xdac46887cf1197 0x230c3188a368f9f 0x211c2b7857b118e 0xdac468888105f6) (w 0x2d2a4dec5490eca 0x22640658a37844a 0x211c13a827710ca 0x28f630f86371176)) (q (w 0x22044a489bd0c96 0x23424dec36b11a2 0x28f25a5c36b136e 0x185c32786ff0e2a) (w 0x2d6e11282ff05fa 0x22ec4408b6f1479 0xdac468864b0c6e 0x2d760658258947b))) (q (q (w 0x18c45ad8a3d11a9 0xdac468864b1102 0x2e5a51ecb4b118e 0x28f45a5c86504e6) (w 0x2d8251ec36b11a2 0x186c540823f097a 0x9dc2bd88991186 0x23444de875b0e02)) (q (w 0x89451e854906d6 0x23445a588471102 0x1f443f7475b86d6 0xbf417d84e30fa3) (w 0x13a43e847ef8996 0xbf417d87ef05ee 0x232c55c88bb0996 0x2e8445d47d18c62))))))) (q (q (q (q (q (q (w 0x22645b688b70d4a 0x234417d884704ee 0x2d5c440812706d6 0x2e3c46387d10a02) (w 0x23443e7875b119a 0x192a3adc88106d6 0x1f3e1b588d10b02 0x1f3c13b8b671131)) (q (w 0x1f3e423836b11a2 0x1dac4f98465077d 0xbec1af85510a5e 0x18dc45d861f05fe) (w 0xefe31a88c70b6a 0xbdc5ad84a911a9 0x22cc13a83e310ca 0x1d6c1eb8881077e))) (q (q (w 0x23443e7861f108e 0x9dc5c642f786d6 0xbdc466841b0952 0xdac46888470eb6) (w 0x232a17bc75b075a 0x2d1c3a2897d1752 0x121c45d88b70c66 0x234417b84550902)) (q (w 0x220417e82fb06d6 0xdae397852e85ef 0xefe17b8b53117d 0x1d61f980750131) (w 0x2d7a20dc44501d9 0xbde1df88d105ee 0xefe2ed83c70ba5 0x15d4397c31f06fd)))) (q (q (q (w 0x174a3adc34707ca 0xd6c224476b8b86 0x1f46208844c8f9f 0x147a3f7c6030a3d) (w 0x2196301852316ea 0x98a440c3f50711 0x126c27748b38c7e 0x22ee07f829689df)) (q (w 0x24ec4578695127d 0x230e065887e8d2b 0xdfc57083b30665 0x174c1058a68918f) (w 0x962465c59f1482 0x543a748cd92ae 0x26f647b80110016 0x112c2268357069d))) (q (q (w 0x81c107434f8c76 0xf2c023835c840f 0x2a8a107c37f0712 0x18f43584a3d8c76) (w 0xb3c16886b68d63 0x2a8e243864a9503 0xc455cc3b10659 0x5da5a5c51f0a42)) (q (w 0x147c0eb8b538062 0x6025abc52103af 0x14ce297853303da 0x16da5adc5090f5d) (w 0x177412b45b78aa2 0xfb400845dd8bc6 0x156c49445e387c6 0x18443234b5f8aa6))))) (q (q (q (q (w 0x18cc4ab825696c3 0x2d8e4a389490196 0x2b76498800b15b9 0x1d025b3c12901d5) (w 0x15945ad4b6d8e2a 0x3ac548864696b7 0x2dce346882496df 0x20e25bac6891049)) (q (w 0x1a1441c4b7b8cf6 0x2e5e3108646971b 0x3c25d3c6851049 0x63451a4a919522) (w 0x4400a8724946b 0x9c440147258016 0x2ee625a881c9753 0x2ea63438ba9101d))) (q (q (w 0x2ea441c82751005 0x2eee36780ea9753 0x284a5cfc637173d 0x11ec5bb4bbd82e6) (w 0x178421c4bbf8816 0x2f0e1d9832c9783 0xd625e2c13301e1 0x20d25e3c53f0796)) (q (w 0x16044148a7d0b2e 0x201c30b85490af6 0x2f1c3d74a7d9752 0x201c30b82408f5f) (w 0x26340aa81591752 0x2f2e1368b7a9793 0x20e45e6c26f1005 0x1a465e5880f0d22)))) (q (q (q (w 0x55c3488b5d1015 0x1a465e4870d02b2 0x2d760ac815716b9 0x201c0aa898912f6) (w 0x122c3254bc99752 0x2ea44ec88069797 0xee40ee85ac979f 0x116c2008bce97a3)) (q (w 0x27ec4034bcf9072 0x1d0435c8bd39752 0x25243ae4bcf979e 0x2f344054bd58e02) (w 0x2ee45e4cbcf1792 0x9025e6c691107a 0x56426984390bc2 0x11845d4880702aa))) (q (q (w 0x1c34389898d094a 0x9b44058b5d0196 0x2dca5aecbcd104a 0x2d765ae880f179a) (w 0x2e9a5b9c4291659 0x20f45e4881d096a 0x1a465ae88390d22 0x107a51ac63d1469)) (q (w 0x18ac3484b5d9322 0x27ec5ea880a8d23 0x2ea4403815704de 0x16044f149fb9006) (w 0x20844fd881d1006 0x9dc40749fb8d22 0x27ee40189fb174f 0x1a44410854913c5)))))) (q (q (q (q (q (w 0x1a444f188209793 0x20f425a8b74979b 0x14c43b3894314fa 0x15bc41685b50c52) (w 0x55c4018bc9179a 0x56e4fd883502b6 0x55c137875d1015 0x1c044a48ba9100e)) (q (w 0x55e4018ba71006 0x56c401cbd31039 0x20c4392415782ae 0x1c960ab8b8c82b7) (w 0x172a401c4b51005 0x202e2e985db078e 0x27ee0ab86211071 0x200e39288031049))) (q (q (w 0x176a53ec0310659 0x70a5bac5a507e2 0x176c2ec85a70b86 0x2b4c5ba815b07ce) (w 0x1a0c3438835101e 0x55c41c883102a6 0x2ee25c6c6570cb2 0x55c41c8ba788e2)) (q (w 0x20625dcc725104a 0x3c402a83670712 0x1a444108a3b024e 0x184412087070d9e) (w 0x201c0ac81571072 0xc241f381551752 0x20a42df88ca9793 0x20642a98559105a)))) (q (q (q (w 0x56c20e8bc908fe 0x12e425a84a9103a 0x1a0c3438835101e 0x20945c68bb916c2) (w 0x20c40a986210e4a 0x1c1c39f86911042 0x1844120898d0f02 0x201c0ac81571072)) (q (w 0x2d820a9c1551752 0x2e9c41241558c42 0x26343c087250c8e 0x20e430889fb1006) (w 0x15245d4880702ae 0x2dea0a9c83d02a6 0x141a0a9c15302ae 0x11fc4c1415785fe))) (q (q (w 0x56e242878c82b3 0x2ca217fc54b14a9 0x18945b845078c6a 0x1c9631b89808d23) (w 0x1d6a3c6c6351691 0x11ac5a7475b88f6 0x14562a585149007 0x2d1a403c473153d)) (q (w 0x1874539480f8c66 0x8c630c82309033 0x288240ec62515f9 0x18cc46648218c5e) (w 0x2d400380b6904b 0x15042fb8544816b 0x150622d881c816f 0x27d22a2c0151589))))) (q (q (q (q (w 0x204c5b0481d92fa 0x5a412048138c22 0x20b60a98b209053 0x8562d382150bb5) (w 0xa6420f89910479 0x12f43e648318cda 0x29042fe8520906b 0x9d442248398b3e)) (q (w 0x25244a38824907b 0x9043b18516904b 0x25444a045178c36 0x32c22c476381d6) (w 0x79450185309197 0x18bc49541e583ce 0xcec29741e78c4a 0x233606580ec8a63))) (q (q (w 0x2546341867b1279 0x6024c0c9211541 0x2fc21c41818076 0x18bc19d843a9307) (w 0x16662cc851293f7 0x226c491855911cd 0x189431388889137 0x2254319890a9407)) (q (w 0x19ec48d4a039406 0x2c00a878a9443 0x112a3c5c7bb0022 0x28aa52ac045008e) (w 0x472539c63b069a 0x1c9c1a2411d828e 0x136426e86b68e4f 0x89c11f4a9f82a6)))) (q (q (q (w 0x1f60a9807c9543 0x4aa07cc15301f1 0x54c351412b82a6 0xe0a980028d47) (w 0x1e0a353c1530d4d 0x54c170478382a6 0x1aa60a986a885c3 0x1bea357c1530d5d)) (q (w 0x54c21246fb82a6 0x1bde0a986f6884b 0x1bca356c1530d59 0x54c0d846f382a6) (w 0x2a3e0a98a8e8363 0x1ada068c15301a1 0x54c53a46b782a6 0x2b160a98af894eb))) (q (q (w 0x60a0a9c1531501 0x223a540c6af0de2 0x14fa57cc88d0a96 0x2bf628481890aca) (w 0x17560ec81d10ba9 0x17e02f86a30d79 0x1d8a35ec5051671 0x245a590c6330196)) (q (w 0x1dea594c68b0d1a 0x245400a800b0022 0x16941f785d09673 0x2d26170838e968f) (w 0x11320a5c14b05e9 0x2d3e209863f01ae 0xfd45b8c59f0bb5 0x19b432b84c696f7))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c0948a08898f 0x2e3644288690fe6 0x2e9e426846f1095 0x2ea623b846f11f5) (w 0x28025dcc6211025 0x11744a04a0182be 0x76c0ea82f49793 0x4bc062876283ab)) (q (w 0x6cc0dd82c2979b 0x62c1ab8542979f 0x1334398418b8c76 0x18744b044cd89a2) (w 0x236c23688ec89a3 0xc2c5a44817902e 0x17f4302829697a7 0x18cc065825697ab))) (q (q (w 0x31421c4bd7844a 0x27da5ecc62b09be 0x1e243c086b912fa 0x163c2c9866c93ef) (w 0x29f653e852097b7 0x2bf25eec17b0a7d 0x1a0c49a4bdf8c7a 0x2f8e3448b3897c3)) (q (w 0x184449c896910ed 0x164e2c785930c16 0x3b2305c4b51499 0x102c3e748778da2) (w 0x14c23e7c6371732 0x1b3c5b345318bde 0x2f82526c70712d3 0x216410c893104ee)))) (q (q (q (w 0x2f8606588249733 0x1c9a5f2c0cb086d 0x182c47b472785c2 0x1a1449a460b861a) (w 0x2f9e017832c91ef 0x2d4e2908b530a3d 0x22aa026c04d0321 0xa3a5f4cb990d0e)) (q (w 0x24d2025c04f0096 0x29dc407428f8d0e 0x251c3c487150196 0x122c1ac4a778efe) (w 0x71c3794beb8902 0x1a3448a4bed8dda 0x2f6c25e82c297df 0x1a0448a893904ea))) (q (q (w 0x22ac0e081b70d1a 0x7065f489351732 0x16442e883fb17dd 0x6dc110821f0b1e) (w 0x7045cc88ab037a 0x6f637386f6836f 0x21642c0868b1261 0xa3c0db8b991156)) (q (w 0x20520dbcb991156 0x9dc42c41c1890a 0xb0e34588aa8443 0x6dc2e989310442) (w 0x8f249cc58f0b22 0x11bc40c4b9982ca 0x24c42c0885897b7 0x88611082c31272))))) (q (q (q (q (w 0x24d2161c91511ee 0x2162305c2210c16 0xdc430589210aee 0x1884323878713e6) (w 0xf5c2e985490b26 0x174110893508ee 0xfd447283fb0f76 0x6dc2c785910bae)) (q (w 0x6de49888ab0586 0x2062161c4d317c9 0x884147458f861a 0x88449a8683036e) (w 0x8864ab8240836f 0xa3e05f80c905c1 0x60c2c8c6f30dd9 0xb3416386fa8b27))) (q (q (w 0xe0c1fa848e858f 0x183c20f448f870a 0x10043c0897d0c17 0x29ea348c69108b6) (w 0x277a379c4ab0976 0x99442147bb92fa 0x116c200860a90b3 0x22ae2ba8b708c17)) (q (w 0x1fe2472c6831125 0x1c5a47bc141029a 0x218a0d8c2ad0362 0x59c11e42ad8d0e) (w 0x15a424747178542 0x15a41fa837e922b 0xc3c19b8b489243 0x24c60c78542866f)))) (q (q (q (w 0x1f4a49ac68714a5 0x15d42934939897a 0x20d44514a538b3e 0x2f9625e87ca906b) (w 0x2025f4c2bd05e9 0x12f43ee408183de 0xcf419b41ef9226 0xf2c2e843378616)) (q (w 0x2fbe2fb851e8fbb 0x5da5f8c55f0a3d 0x14245f84bf38b56 0x21cc4b2887917e3) (w 0x6dc0e14bf590e2 0x26be0db89ae8387 0x275a4b6c1b712d9 0x6dc4e549d7836e))) (q (q (w 0xabe0db82ae9397 0x29a24f3c1b713cd 0x6dc15f4a69836e 0x2e0db800a857f) (w 0x52008c1b70021 0x6dc54b4015836e 0x2b1e0db8ac6952f 0x2bfa569c1b715a5)) (q (w 0x6dc5554aff836e 0x81e0db82069557 0x15122f1c1b70bc5 0x6dc5004545836e) (w 0x2806005877c836f 0x2fde00580150eed 0x1de25fcc0150eb1 0x2fee00580150022)))))) (q (q (q (q (q (w 0x1f0a4b8c97113f5 0x1f0e47b87d90292 0x23de00a80111401 0x280600580150e65) (w 0x10ea5fec0410a65 0x15945c5403d807a 0x2c0088bf89717 0x2ffe2cf852697f3)) (q (w 0xcf421d4c018aee 0x160c59e4c03819e 0x301e0b78b8a980b 0x302610482110385) (w 0x2d9a605c5830356 0x5343f64c0d818a 0x5243f54c0f8286 0x3140948b6e9823))) (q (q (w 0xb740e14c138c4a 0x7d415f42dd85be 0xfbc5a3866d0bb6 0x4400b42df8b4a) (w 0x126200bc00b002a 0x160c2ec44998ca2 0x44500465187ea 0x2fda5a3c4b91403)) (q (w 0x7a40c14c158022 0x3046608888a982f 0x8642c1820f0ca1 0x306e342886e9833) (w 0x21c44b285770ba5 0xc3c5e9496590f2 0x2d6c1498afc97a7 0x3f40e14afd8c7a)))) (q (q (q (w 0xf942e540fd85ba 0x307e0e3816a983b 0x2f5a610c4bd10a1 0x309638a8c238cea) (w 0x34e06c80d311a5 0x15bc5e3cbc70a85 0x30a6340893e984f 0x30ae189806f12fd)) (q (w 0x14fa509c16d1425 0x12ac3c84c2d8b82 0x30c625d83e7185f 0x203a20dc41b0841) (w 0x11144a74c338e8a 0x1efa222c4010842 0x32c0754c35842e 0x30e62748790986f))) (q (q (w 0x270a61dc5c30bad 0x30fe3f08c3d826a 0x25c6200897113e9 0x1c32620c5af0a4d) (w 0x15dc29047bb8f76 0x2f0c2904c438b3e 0x265e30c8996988b 0x95a4cac6191329)) (q (w 0x21dc3a54c478e1a 0x312609a844490ef 0x148c290802f1785 0x255609c89549787) (w 0x312e0d481a7012d 0x18cc601833d0e51 0x313626e8bd28e53 0xcb2627c32d1395))))) (q (q (q (q (w 0x12f43e44c5182e2 0xcd4513884898a7 0x251c129880f02f6 0x32c3a087370e2a) (w 0x1a44133889484a7 0x1a2c457484984ea 0x100425e8c3e98ab 0x1864065893f1232)) (q (w 0x316625e893e98af 0x32c2008619187d 0x30be25d8c2e98b7 0x31763488271149d) (w 0x252418485dd1891 0x2494364816f1802 0x1f8462d8135129e 0xb2c345893b18b2))) (q (q (w 0x24fc065845d1232 0x212413888af18ba 0x22ba424c68d0d22 0x9d4348884904e2) (w 0x316609989c29093 0x316e48d867d122d 0x1a0462ec27710c5 0x45262fc69110f6)) (q (w 0x317c43e411581e6 0x31246294c5f9092 0x218443889ff0c32 0x14dc348887b04de) (w 0x1e9a4ffc42f0832 0x19c44b2821b12aa 0x95a4aac5cd0b66 0x1d1c38a87690a62)))) (q (q (q (w 0x14c631989fb0e96 0x6740b88b750659 0x21cc5fa85091886 0x27fc28589550a62) (w 0x173432f840110d2 0x106429b86330b02 0x218416580cb085e 0x14c6348887b04de)) (q (w 0x186425e8c3d0f91 0x106429b80cb10e2 0x317c1378861085e 0x1004424869110f6) (w 0x310c0ce8b3c8a6f 0x192c2fb85370b3e 0x21ec2c085310916 0x6764248c5f0d22))) (q (q (w 0x21240ce868d10dd 0x1a44424887b18ba 0x14c63458878833b 0x218c348827710f5) (w 0x12e447b45378a62 0x67429b47478952 0x15c076419d9092 0xe241e1835c8a6f)) (q (w 0xc8c2934849870a 0x277a4aac57d02e2 0x25144b2c7070e7e 0x27fe2fb852293bf) (w 0x7ca5fac2cb17ad 0x1ca619e87290076 0x8fa61ec99109a1 0x5ec12c4c5392ca))))))) (q (q (q (q (q (q (w 0x318638a8bd698bf 0x30a2287c50f0841 0x18743264c638d22 0x1a4463188ae8c9b) (w 0x319633f891898c7 0x107c59b8c250e81 0x187413588950196 0x9ac44a4c258802)) (q (w 0x318c3488c2498cf 0x44c5c24c25833a 0x107c51789c30e82 0x44e062861d0802) (w 0x30925c2cc29115d 0x318e1378c2588ba 0x2c42634c6811139 0x309c2a1804b066a))) (q (q (w 0x18d42c0842f185a 0x1dd412c850302f6 0x1d0439b8715128e 0x894465841f114e) (w 0xd7c340887f1186 0x193c315861d0802 0x12e631819d184a 0x32c28084cb166d)) (q (w 0x227443f848b07ea 0x67430e804b0d02 0x2f22025cc63184a 0x256c26f8713094a) (w 0x21fc3f680cb05a6 0x12c631862b0d02 0x122c5a1404b833a 0x277e30e89de9623)))) (q (q (q (w 0x21fa5a1c12f01d5 0x1d04368894f18c6 0x674200868113b2 0x2f5a025c04b024e) (w 0x9bc44b82cb0f76 0x22c40ce8c250c3a 0x22b2025c04b18c7 0x31b63408c6b8cfa)) (q (w 0xb946304c6f8096 0x277c21084450e82 0x318630e8401061a 0x4be09782c91295) (w 0x22c4164c68b1279 0x228a025c04b18de 0x12c637c6810cfe 0x31c6346891a8097))) (q (q (w 0x24a2025c04b18c5 0x1332494c5810ade 0x18d461344cd8dde 0x309e1f385ca8ddf) (w 0x12e61282770095 0x2d261a183411691 0x282025c45d0095 0xa840b540a18c3a)) (q (w 0x2502150c23f0482 0x6f40b547c58f8a 0x1d1401e80ec837b 0x311a01ec0c90d96) (w 0x89420082cb0142 0x12a425c8790984b 0x318e344893a988f 0x48a612c6331849))))) (q (q (q (q (w 0x26c42e882dd07a6 0x31ce2bb859f07ce 0x12f43f08b5d09a1 0x30243b54c758c3a) (w 0xefa4ebc2b513ae 0x167c4eb8b651812 0x8645b849d78aee 0x246425e804a96e3)) (q (w 0x137c5e64c778d22 0x31e63ff8bcd8c56 0xb1c212820505d1 0x263438d87171542) (w 0xa8c30e86cb0d9e 0x1641474205826a 0x1bd410280eb01e2 0x18742008c2b071e))) (q (q (w 0x136426e81350546 0x1b7c59d811c840b 0x1e4405c8741010e 0x12a425c8c3f083e) (w 0x100426582050f7e 0x4d415188d10c3a 0x26c416e411d8fc2 0x12440798583023e)) (q (w 0xf9c36f85010216 0x107c3c8874109d2 0x10bc20c84a90972 0xa3e3f0883b0802) (w 0xc345ed805d0d55 0xba21c7c1350546 0x1c5c087808b058e 0x1b4435c86df01e2)))) (q (q (q (w 0x23243a086af0e3a 0x4d4151861d083e 0x22e14781470f7e 0x2e405f80c91276) (w 0x18ac08e87630d16 0x2344025861d0802 0x4d40ce82a31232 0x31e43488c770fc2)) (q (w 0x30b40e1428f8d22 0xb7413186050466 0x1a3414742c78c7a 0x30fa147c691112a) (w 0x1b4a174c61d0802 0x42c00d80fb0d52 0x1b4436f80f1021e 0x31d420f82270e82))) (q (q (w 0x136417480bf0192 0xa8c468861d0802 0x31dc3f08135033a 0x1a4448c804b0222) (w 0x740e4894c844f 0x1b7c078823d021e 0x107c3a086d10d72 0x89c3b180bf0192)) (q (w 0x234430e84010c56 0x4d40ce82a3051e 0x31e43488c770fc2 0x25120e4c68d0d22) (w 0x1f14172874b0d72 0x8943198b211792 0x1c0c4a742278196 0xa3e112813509a2)))))) (q (q (q (q (q (w 0x8942008c751231 0xb9409e89c285cb 0x187420081c90196 0x7260ce86910096) (w 0x1a440e4826b115d 0x109616289dc85d3 0x1efc5eb8945042e 0x1d0409987150d72)) (q (w 0x12f44e1841f0fc2 0x246430e84010292 0x44c3ff44918196 0x71c0d844918922) (w 0x225450184908363 0x674025842f05d2 0xba634881c9115e 0xbd2302c1371385))) (q (q (w 0x49c09d82c5186a 0xaf42698b210f8a 0x89406586050fc2 0xba413588951406) (w 0x100421781c9115e 0x12c0ce861d0d22 0x18160658c2485d3 0x223a37ac3df06dd)) (q (w 0x4d45f2471784de 0x20c5fb471b81d6 0x25c5ba84a90b7e 0x1ea40a3821b0bb2) (w 0xdb41eb805500ba 0x2fc2198bd306d2 0x1b2c395803d0e36 0x224c44587eb0142)))) (q (q (q (w 0x24a438b826f05ee 0x18ac02582e90802 0x67426c84dd09be 0x116630e84588e37) (w 0x14cc2f785050541 0x16c35786e90de2 0x1ae43b2872d06da 0x10843a087370e7a)) (q (w 0xbda150c61d17a6 0x324150453384de 0x1c6c19d8459017e 0x14cc315819d0802) (w 0x181426c84dd05d2 0xb840ab42a1833a 0x19345c1830f061a 0x1a44bf41578c3a))) (q (q (w 0x86c1fd809906c2 0x15402e87a9028e 0x1f2c151813501e2 0x1b2c3a28435097a) (w 0x224c44587eb0142 0x89c30e840104de 0x12c0ce82a1179a 0xcca113c62b05d2)) (q (w 0x6840d28c4316ea 0xfd440a8ae106fe 0x222c5e588848543 0x24a438b826f0c6a) (w 0x1ae45cc8c4285c3 0x107c1028741111a 0x51c3e587a90546 0x10042658b11097a))))) (q (q (q (q (w 0x17dc5e687eb0c3a 0x8162c0848b0c96 0xe2410781a50bb1 0x1d144be84210612) (w 0xa8419a8205086a 0xfd4245864b0bee 0x224c44588850b02 0x10bc20c82e10a52)) (q (w 0x14cc315861d0802 0x89c302820584de 0x1a3402582e9033a 0x25f415c404b8d16) (w 0x1d9c3788bfc841f 0x83c05f80c90d5e 0xc34282897102d2 0x18bc30e84010d7a))) (q (q (w 0x3145a1420f8676 0x2ff41ed84cc844f 0x1d143b3836908be 0x2b3215cc81d0e56) (w 0x310c41b42e1898a 0x134c51742e982ba 0x117e319861d06c3 0x1336319861d145d)) (q (w 0x230c43f863306c1 0xd8630e826f04ee 0x270c53d81271605 0x137c3f684b90952) (w 0x1874200848b099a 0x1c5e30e88ca8d7b 0x230c38dc6bd113a 0x9bc43f83611146)))) (q (q (q (w 0x60a38ec19d04ee 0x262416782d117da 0x1c5435c8bd704b2 0xc3451987290e82) (w 0x89431984010a16 0xcb23b3c89d13be 0x2e2c4e786ef000a 0x262412c816502f6)) (q (w 0x25943dd85090ddf 0x229c2b78767114a 0x10bc20c86bd0e3a 0x230c1b088a30c3a) (w 0x9bc43f82250c66 0x10e21b0c19d04ee 0xcd40f946b38d66 0x1af629f853d02f6))) (q (q (w 0x187426980cb166d 0x9b41b088411086 0x32c266471d84e6 0x18742698b368ecf) (w 0x23261398840903b 0xb440c181670b21 0x2f5c12c8989059e 0x1ca43a087150d72)) (q (w 0x18ac200830d0842 0x164611280cb0c3a 0x2572394c8771281 0x187407686cb12fa) (w 0x273e2b68bca9253 0xb3c16881c70379 0x24a45eb898900b6 0x277c2c887bb12ca)))))))) (q (q (q (q (q (q (q (w 0x210c06589cf1096 0x9b4294861d10a2 0x164643b89fa837b 0x12e443bc4a91401) (w 0x1f9c0a48b031253 0x2776245876709be 0x210c4ee88cb1095 0x6f430e885510a2)) (q (w 0x232e17c8bd2837b 0x1c74464826d0379 0x4a43b141bd86c2 0x277631580c509be) (w 0x12a43248b031401 0x52422c884b0972 0x32c26684df0fce 0xd84428884310aa))) (q (q (w 0x1c740de86390c6a 0x19265818746837b 0x1c7626f82d30f89 0x6f61b081bd1191) (w 0x5e23e2c5791795 0x12a453d48c9907a 0x6f44224a038972 0xc344ca41bd86c2)) (q (w 0x9dc42b4361923e 0x2eca0dec1bd1152 0x16fc05b49958c3a 0x9dc3b38842959b) (w 0x9cc42084d304da 0x2d0e4228b3b84ee 0x2d0c13788c31039 0x1444210481d9676)))) (q (q (q (w 0x1d1435c897d1312 0x100406589410e96 0x9bc43f49418c3a 0x20744644b43908a) (w 0x122c442481d9676 0xd8c40748c99116 0x1cdc368894701da 0xc342108b3b8e82)) (q (w 0x210c24580cb1096 0x2e6630c840110a2 0x14840fa859f0525 0x5940a482f5144e) (w 0x26243f382c502f6 0x137c14c8bd704b2 0x14243dd89650d7a 0x894065876713be))) (q (q (w 0x214442a884310a6 0x1004420861d1732 0x9b413b82730c96 0x18ac0de8549103a) (w 0x32c22c884a8d7b 0x214442088430916 0x9dc139864b0d7a 0x6f42a4881d04da)) (q (w 0x1af638180ec88b3 0x21fc4618b3b1465 0x1004285884504de 0x25943774a33913a) (w 0x142421784190f76 0x230c31982250c3a 0x9d4137886310fe 0x122c51988a5108a))))) (q (q (q (q (w 0x20742a4864b1146 0x21fa377c459037a 0x9d413788630e2e 0x227437788a7108a) (w 0x192c22c88a30916 0x11660de8549103a 0x2152377c5a712d9 0x1f9a40ec63504ee)) (q (w 0x265461949658292 0x96433b852d0a56 0x89426687bb17ae 0x210c42080cb0c3a) (w 0x187c200827304ee 0x11640de881d0c72 0x117c38d88a2837b 0x229c422827510c6))) (q (q (w 0x6f443f80cb0c6a 0x218a0dec4590c72 0x16fc2ec4459907a 0x13362df85d088bf) (w 0x1c72295c4bd0fc1 0x157c5a54677819a 0x8fa38dc5090b3e 0x18cc089471d96ba)) (q (w 0x147c5f98522903b 0x2cee0b28b8a9467 0x2d7619181750a45 0x44a5ccca6905e9) (w 0x30843e341138c4a 0x25b42d38b3c9767 0x176a5e9c7fb121e 0x2b4c18d854507ca)))) (q (q (q (w 0x1516290851f0cae 0x15242ec83f510a1 0x2f6e56985c10d0a 0x29045b285fd0a89) (w 0x1c6c42945458b3e 0x147a5f2cb1f10b6 0x167c0b88ab99572 0x2e2a5f6c5091886)) (q (w 0x214a191c32302e2 0x212c402885b0a8a 0x1fcc2a287fa9717 0x214c5bd885097e7) (w 0x1bc0954b7b9096 0x17f4223412b821e 0x1242223c59f1482 0x2172248c62b09a6))) (q (q (w 0x15d42a24bf784e2 0x6f43b38c668a8b 0x1d9c2488c668ecf 0x9c443d4491837a) (w 0x1d9e0de885d0922 0x2232455c3f51155 0x203444288930a8a 0x23742a2890e97fb)) (q (w 0xbe44bc4c21922e 0x31645d94c2585f6 0x251c39384349857 0x107c50087370776) (w 0x1ccc00c84010972 0x3fc08082c7031e 0x84c32c8233052e 0x52416c82f515a6)))))) (q (q (q (q (q (w 0x32405f80c50fce 0x215442185410172 0x2e2c428854b1282 0x1a442a4860f0c4a) (w 0x17ac3284101984a 0xb14288888b136a 0x1e7417a842104d6 0x129409386b912fa)) (q (w 0x22e43b1874b0e8a 0x250410c860f0802 0x25b2109c6250d22 0x1fac17a83f51362) (w 0x144610c8c111116 0x152410980c504d6 0x84e31286911282 0x2504109826b1169))) (q (q (w 0x84e34886250a16 0x2c845e9812705e9 0x15141358bfd0226 0x44e10c86910a92) (w 0x44c4708bed11bd 0x1a442a484190426 0x2c008874c8427 0x12a41f385eb802a)) (q (w 0x2dd446f859f0bb6 0x84c2a58c210226 0x1a442a481010432 0x44e06585408203) (w 0x40442d826b1126 0x84e2df87468203 0x1944438854b10e6 0x21e443782190a8a)))) (q (q (q (w 0x1a14080884110d2 0x44c42c41018d22 0x40608082710202 0x15440680cb0e51) (w 0x20dc10c81ab04d6 0x4040ae815f100a 0x1a0c34885490c4a 0x44e0938a828203)) (q (w 0x1c9e4c48c1f1289 0x26cc386850d0df1 0x189433a866f17ae 0x1a4420082250196) (w 0x84c328474d8c1e 0x1d34434887310de 0x134c127827b0432 0x84e348854b0202))) (q (q (w 0x19d433881f1153d 0x1ec08581cd00de 0xf54079810902f6 0x16fc14b86df016e) (w 0x8cc3a0873d0692 0x4cc500827d0cb2 0x12a41018ad3083e 0x1e9417a84b91766)) (q (w 0xfd40a48a9705b2 0x215442888430fce 0x100442b884b108e 0x132c34885490c1e) (w 0x2212037c4d309be 0x84c037826b0a22 0x137c34885490a96 0x260203dc10109a6))))) (q (q (q (q (w 0xfd42e985cb17da 0xb6c4d885a707ce 0x52417a84a912da 0x30845f9821916ea) (w 0x30ac3d240f39716 0x183c42587e7152e 0x100406582710a92 0x73634884d309be)) (q (w 0x1ec0e6827100dd 0x152420c80f30a96 0x40426984df0d22 0x1ee371872680df) (w 0x21e4079c7bb1845 0x216c135889304e2 0x1be080860f00de 0x1ba0e6c99510e9))) (q (q (w 0x9ac406406f8d06 0xba213ec74d0427 0x202413e882b0d06 0x2014138827d82c6) (w 0x6f43b3810100de 0x2c645ed885480df 0x4062a5850b1096 0x21bc16cc5c10ca1)) (q (w 0x1a14288c86910e6 0x1a442a586251282 0x222c16c888e8ce3 0x19c4342879d916a) (w 0x1a44285826b0a96 0x21e44a088828ce3 0x9ac2aa86250ce2 0x1442338c6910a16)))) (q (q (q (w 0x152c285879d0e9a 0x220a288c4d30d22 0x19c428888790e9a 0x1554080820704d6) (w 0x2dea080c6910a16 0x15243428b0915a6 0x22ac43745118d22 0x251443488710ce3)) (q (w 0x22e4342874b0d72 0x9ac446479d8196 0x2214455888a90b3 0x2164342888384d6) (w 0x277c438479d8f3a 0x277c3388868916b 0x2162338c4d3116a 0x1e7426986711106))) (q (q (w 0x1a0c4ef88788ce3 0x1e7413588e48f3b 0x40428882070ce2 0xadc158829914d2) (w 0x18944a082128203 0x2bf441742138d22 0xba44068c430a9e 0x9f4109882b13be)) (q (w 0x58c0dc88051012 0xa64348810102ba 0x1cfc3054101856e 0x1ba0dcc9450e0e) (w 0x2572037c7670202 0x124442e41018e7e 0x25e2109c1bd10f6 0x1a44394836706c6))))))) (q (q (q (q (q (q (w 0x183c31580f30196 0x174c2e08a6881e7 0x21e45f6887284fb 0x223a248c5491182) (w 0x1064135888d17da 0x224a288c6910a92 0x2f942a9851104d6 0xd7c348855b0ab2)) (q (w 0x2f9424880f30832 0x1a442ad85590aa6 0x1bc1af84190426 0x84e5b28ad281e7) (w 0xd7c20c827117c9 0x1d9c34885590ab6 0x2502037c06f01e6 0x3ce34886250e9a))) (q (q (w 0x228c50183491599 0x3cc248ca170d0a 0x218c2a4854b114e 0x22740de88af0d22) (w 0x22ac45140f380de 0x22945b28c090d0a 0x2274422881101e6 0x266c03781bd115e)) (q (w 0x3ce03781bd115e 0x22b44528bed114d 0xd7c2ad85590aa6 0x152420c80f30a23) (w 0x6f44578691108a 0x6e424840f380de 0x15542a588ad114e 0x22bc34888630a92)))) (q (q (q (w 0x22740798299037a 0x86c2ed449180de 0x19c605c81248aab 0xf3c1e987ed1386) (w 0x1f3450189dd0266 0x1eac15a82870512 0xfd410d8c090ba2 0x167c34288a31156)) (q (w 0x152430788110802 0x6f403788af0d22 0x227424888a51336 0x1bc0de88af108a) (w 0x152428840f381e6 0xc6c4e642b5908a 0x106415a80f28923 0x6f403788af0d22))) (q (q (w 0xad61f2845e81e7 0xfbc22fc5a50bb5 0x196460482b514f6 0x1a9a288c8110cae) (w 0x1c8c11683330032 0xf041a28675122a 0xf42a08055066a 0x106406588cd101e)) (q (w 0x1b4438a8625085e 0x25f439b89470e82 0xf63078401083e 0x226401e826710fd) (w 0x229c28882df0a16 0x152440888450a96 0x1a442ac889d01e6 0xf603781bd115e))))) (q (q (q (q (w 0x176c546837b1815 0x154c104889d0ba6 0x290445382bf0566 0x300429085fd0a12) (w 0x22942cf884502de 0x1a442a48811007a 0x3cc0de806f115e 0x6f403788af1336)) (q (w 0x288a037c68d007b 0x16fc5b440f3841a 0x8362e185d0837b 0x14841bc81d10bb5) (w 0x2d5c520437996a6 0x15cc2cf85f50bee 0x15cc1bc851e86f7 0x144609a87d886f3))) (q (q (w 0x1482391c00502ed 0x9e20e8cb5303a2 0xb8c245864b0c72 0x2142394c57f007a) (w 0x212c394874d80de 0x1234325472990ba 0x2ab40e147678c72 0x31323cec5fd0cb2)) (q (w 0x100421d84350192 0x1d1a19bc3370c56 0x26dc33584fb099a 0x29042fe8b4a899b) (w 0x24a415c5730b3e 0xac014800b07a6 0x87c0b28527065a 0x17442ed883103a6)))) (q (q (q (w 0x12f427d84fd179e 0x10bc3b384b90952 0x167c01e82e30802 0x19a41bd85730c96) (w 0x9e430e84191056 0x25c428282b88053 0x159c42a862f0676 0x106427987670a92)) (q (w 0x215c1af8401085e 0x24e127830d108e 0x3ac16e80870e15 0xe3c09a89e10f4a) (w 0x13dc50087c70b7e 0x12a425e84fb09fa 0x89c3f388050972 0x108401e87410da2))) (q (q (w 0x74e200830d0c3a 0x26da107c54d041d 0x83c42a856703a6 0x211c127809310a2) (w 0x24c63088428127 0x214a049c841007a 0xb8c42080930052 0xa6394835f007a)) (q (w 0x2caa049c06f1231 0xa442e41d38abe 0x83e345803c8053 0x216a10fc635139d) (w 0x314a014c029041e 0x28ca107c61d0452 0xae60028227865a 0x105a1c7c22509a1)))))) (q (q (q (q (q (w 0xa5c053c0a70946 0x29ca251c2330d62 0x18445ac466988fe 0x1c2e3168a368d63) (w 0x2ed2174c16305d1 0x18f455647298c22 0x6f62b481bc8ecf 0x20a217ec2fd0f05)) (q (w 0xbe441647838c36 0x20a630e8aa085f3 0x2b5a3e7c47d0f9d 0x1184161482d8c76) (w 0x20be3198c028587 0x27da418c45d1641 0x18cc53b48598c3a 0x163e237858e9107))) (q (q (w 0x4ba17dc2fb1691 0x18cc33b412f8186 0x22d64558b788cef 0x7923b1c45d0ec5) (w 0x117422241e582fa 0x16462328590888b 0x2a3a359c6330d65 0x18c40f248cd8c32)) (q (w 0x24562338c1283cb 0xdfa150c5830541 0x2eac5204941866a 0xcd457249718b3e) (w 0x4d435282df12e2 0x192c3e385f50bee 0x214424583f5097a 0x15fc13488430d1a)))) (q (q (q (w 0xf44d288050832 0x74a16fc0291096 0x25c62cf882b0492 0x210a4bcc30914e1) (w 0x12f43e3499584d2 0xc3430c8c49139b 0x25c442949cf807a 0x26541af8419139e)) (q (w 0x1d3601e89a50e9a 0x265435281351399 0x1d3442a833b007a 0xa416f806f10a2) (w 0xf942e185d885bf 0x1bc34582048e9b 0xf413788611122 0x14b4573420585be))) (q (q (w 0x49c4a786a50d92 0x122c0ce88730c92 0x21bc43487e9043e 0x32c3468bcd0c0a) (w 0xb7c102803d0596 0xd82102c2df04ea 0xd8602585890b16 0x203c1b183a30095)) (q (w 0x1cdc39e89470ebe 0xc3430c89f50836 0x3c21d1c0cb0802 0x305220dc13900ba) (w 0x2dd42ec84a90b7e 0x106c3d483fb0436 0x224c31a864b091a 0x10bc20c826f111e))))) (q (q (q (q (w 0x12c2ab854d06be 0x27d43a086d1007a 0xfec2aa45898802 0x1b2c20d87a90aab) (w 0x222c52b80a10b3e 0x9bc430888d00de 0x2862c4803d0802 0x286050826f1121)) (q (w 0x10042a4857b06c1 0x1c542ee842086c3 0x27ec2c8874b06ce 0x20aa2c4c0cb0802) (w 0x1a2c4388879099a 0x21bc129858910e6 0xb2c0bc819d10e2 0x106405086050746))) (q (q (w 0xd841af82e30802 0x9d416f8205007a 0xc2421140a185be 0x8162548bfa833b) (w 0x1ba050c45d0141 0x1be050891908ba 0x1d8c191811d1249 0x1f8405c80d3026a)) (q (w 0x2f343ff84bd058e 0xfd44d8883b0c56 0x22540c481c90a92 0x1174499803d05ca) (w 0x94e050806f09e6 0x2e405f80c90115 0x2344200811d0ec6 0x24cc17288950c3a)))) (q (q (q (w 0xa8c09a81e709e6 0x2f343ff84bd0fc2 0x21ec22e803d0052 0xa24092408b8142) (w 0x34c1e983cf16ca 0x25542e88c090f22 0x167c45584a90972 0x1ffc16e808b124a)) (q (w 0xfd44d8883b179a 0xb9444a81c90a92 0x1bc2798933007a 0x28443d845d0052) (w 0x21ec22e802904a6 0x117401e899f0142 0x138c61c408b8142 0x34e151852a8193))) (q (q (w 0x4d43b180b9058d 0x1f8408e83fb042a 0x62420d84bd0f7e 0x1d04495893b0da2) (w 0x10044fa854d0aae 0xf40e485491076 0x284315893308ba 0x194c0fc8336823b)) (q (w 0x88c0ab864d047e 0x3640698263041e 0x284c1ac82dd006a 0x2d6c5ef85090796) (w 0x10bc294863d0312 0x187441d88d10802 0x117401e81c90a92 0x249431588e91266)))))))))) (w 0x358142 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(17,7674638256168252850309),(20,76471199675162544740950101),(26,2821358725909753091053135140064648777029034037),(30,1139459090075525184),(32,108203214755541699262603271),(37,51081027056884454653599809),(38,819750800968704151),(47,21763099804354644795244548),(55,1139533859080822869),(57,626470504595802700874704461969),(58,72845344589573134576918664),(59,4138096883630202113681146359382149),(60,1067447680156934276),(61,117277168147375130702946308),(62,389300641935207681905832873525591345864708),(63,131955623436372),(64,9961593115210722435078),(69,9334957823786234863701),(72,1121523314164293729),(73,76473708684558148372717653),(80,1139547602976170069),(82,100067639189659),(83,117661972979867),(84,7748447747163028619411),(88,7969952822025367494789),(90,116560313417877),(91,1071984270166769830),(100,9150598493085333971064),(104,212945636025492529259076435972),(111,8191327264457543311495),(121,72845455265533977341075592),(123,131951999557662),(124,2150128559605231334346751075393563),(126,4503148070659668846165739286274198),(128,1932108017655521353),(137,869298093987192865),(138,86443915016481287933517846),(142,344403143573470605044623671580379516051509),(149,47189743978921096183509525336506474513),(151,4353827953900482109471),(152,436897546057981983),(165,7121298999746992775313),(169,262470492037476332793527459884),(170,1693419987324829749),(172,1013428127148531847),(173,8892362091552025682056),(181,1315106069726666756),(187,810742502202318980),(188,105565196656692),(192,1324087980348203017),(193,1324114368627269638),(197,8560329705974398263431),(200,819750800968704134),(201,1035923583082487942),(206,1531332182986629202),(216,307041168638452088749129244700),(219,1040433780048076967),(220,4464503925738563887157),(222,9076883578784056991945),(224,72846082625991811911721096),(225,102266259734690),(228,614069340512605500804619214913),(230,8458210500013480715471594657038391),(232,71335183677961894102442152),(233,1085497268072390820),(234,1067459227310989472),(235,584377824689863841435209760933),(242,108210298305266000844955695),(245,11437512780695877312527),(247,139095402348572),(248,128452426897000134244352014),(249,217903744076384856869003640854),(251,170427993604127),(252,2810165),(258,9335088452920212553830),(259,869296994543542434),(262,8892393620597372477615),(265,76473450452699253461885090),(271,136904701649097),(272,6937346690575388232314000783998998),(275,42041541452770861791971978035911262340),(278,1396180759832092691),(280,126034354072504369630814285),(282,9224480046622218576019),(284,837769598330101906),(286,169328817643556),(289,287220224957082514802155429900),(290,3514653),(291,131954817900616),(301,1121513960731312182),(318,5132046388157991857502107972534434),(322,1270082716897075218),(327,3210116310531607797789),(329,131957435981998),(336,5132046385135418986504954857439401),(342,105565196853300),(343,869298643609600157),(346,8892375605649040023728),(348,42041541452770861791971978035911262343),(351,1139514621721690274),(353,1540284404713701431),(356,138554572243009),(364,72846304040963890478440617),(366,860288145685758111),(368,1139523968308584512),(372,1139536611148849264),(379,1491011),(380,30225949719762040749342724),(381,262474421489161483201370275844),(382,32039670540121858879045636),(383,13208413752811003355174),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(395,11953940561512800755716),(398,70125667467949770584162437),(400,7969952822025367224453),(401,1040457421494231173),(405,1026937276964864197),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(411,56826646978078947293218976489900883986),(418,12027736546106405347334),(423,69823657410009289765077124),(428,963883583378350214),(429,1035941177416278150),(430,1035945575865442438),(437,99438502590357785602179142),(442,9076811516241478590614),(444,5050916749743274472837073518100648),(445,76473745681695617137934504),(455,11363577191111229612061),(457,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,119860593524899),(464,7121262964898364047376),(478,108203214755541699263078479),(479,1085497268139319472),(496,99136086640982995342229521),(523,981902380739747986),(525,1261056279074840593),(526,186922882998340),(530,869291495843684413),(531,1108009767241474203),(539,12617996333166656798742),(542,28413003779752411122548744),(545,1265575270992486450),(546,4280036485002005241888),(547,56497321867245873553575525976501821522),(549,999917878962077846),(552,1013428127551529110),(556,136902083084340),(559,9335137996364538552496),(583,5030634338930143517417094728155272),(584,9335097462319832735945),(587,8523368657784919367830),(588,15385147559110341443610),(593,5071174397523272421231499501068471),(594,3514711),(611,76473265962750964663812252),(615,14610298741271156064322),(616,11363577191111095369757),(631,123160269275294),(643,9187550532977523703905),(647,841834289289515618814126604325),(648,1008892084880941089),(650,4464598511229095051300),(651,31435797993673398306619428),(661,1139547060267057180),(664,131953475461172),(665,16711491651),(667,1261056279074488327),(668,15237542059880044871702),(672,544987237797502998),(674,76473450452703651844030626),(682,8892393620598513016977),(711,15385039467770274086965),(713,32040297616812779986280454),(716,881448370989392170525762625604),(726,1080994217999302828),(727,1135039063399170220),(728,1135037413527748780),(731,108203214796074095909396553),(739,131957436235950),(740,131957436039342),(741,131407076245678),(746,8892402627796626940069),(750,1396180210076278806),(753,1013429776953188487),(757,981897982156275784),(761,129359564235807841105625138),(770,3247018816874069024821),(773,186925097607253),(808,8892402623947866505385),(814,138555311210682),(820,1040455223679312073),(824,8191210140077751648279),(827,3247018816873397895199),(840,66527433515093),(842,1135043461646909560),(847,1080969475899793462),(849,1751936540138848260),(851,1769950938648330244),(852,1787965337157812228),(853,228704324419592),(854,1751958533056086060),(855,1823994134176776196),(856,13872496536165005320245),(857,232759326963785807757710770198),(858,1400683259813601330),(859,262470492037476332793191841836),(860,3547445),(861,1265576920259928114),(862,169880452251656),(865,3318031),(866,3481873),(867,35062095778621275825766431),(871,3514649),(872,3547417),(876,3416349),(878,138555109081185),(879,3547421),(880,3514655),(882,3219749),(883,3252517),(885,3186983),(887,76473450488728050682052767),(889,1013423178742210624),(890,812120101421584147896101642248),(891,1783483730447679532),(892,126035018231867610875183154),(893,1819512527466643500),(894,3088693),(895,130568490055422470280331314),(897,2531609),(898,3449141),(900,1026930671908069381),(901,1396151622304178198),(903,3449143),(906,3547447),(907,3800421139085892444213),(908,11400380605617169367072),(909,9335137995816192082120),(910,35062095778632271277760562),(911,3318087),(913,810742502202318983),(914,9187491976835109216406),(915,93098061459272188503171076),(916,1387175209710575669),(918,3481929),(919,70126147119328882568274118),(920,14610298737421724516418),(921,92368775725188),(922,1026900988382969956),(924,1044961022799618212),(925,3449173),(927,3514709),(929,9334921792243591536797),(931,1139534414608760884),(932,109964048474184),(934,8892375592454497632431),(935,954843394345042004),(937,3514721),(938,864771401797632064),(940,1134987379439861884),(941,8892362086054467592393),(942,1396151622304178214),(943,3481957),(944,2924825),(945,4353854987594887331862),(946,3383655),(947,8892375605650314944687),(948,3481959),(949,8892393620597305114799),(952,1080944183911415920),(953,963850593599782998),(954,124826092412252981700476978),(955,819735405523927094),(956,1035908187637710950),(957,1008886589873487968),(958,810728206269186100),(961,1387164214124494853),(965,981897982155816976),(966,9224493560170953719986),(967,3416445),(968,1117012568181407864),(969,3121461),(971,3383679),(972,9335137999664684245200),(974,5132071149981424160061995609325730),(977,8560329705973257527462),(982,3088695),(983,40878466961410820634091620507504132230),(989,1400683261692928085),(993,869283245211238428),(994,1121531562515243209),(999,75264118773201901591314632),(1000,9076798003793396162710),(1006,8892393620597372477639),(1010,711649014467035166),(1015,1062977070777917636),(1016,1040445326731427912),(1025,436895897662758920),(1027,12101532540045925842961),(1029,8892393620598848618670),(1031,12617969311018801217591),(1033,36574359943366671774162994),(1034,72846082639502610793832584),(1035,963886881912594521),(1036,15384980920974782726197),(1038,3247018816873397919775),(1040,1022571721747150195846537592854),(1042,124825059259460919339827222),(1044,1387155418501308469),(1045,76473745654667421163258044),(1046,70126220933327874010955926),(1047,103366404595866019775832071),(1048,423386199433338912),(1049,125358553636981),(1050,1139516265283977244),(1052,9335137996365947699364),(1054,136902084042816),(1060,574473699433001609407595872390),(1068,1697905443734986788),(1074,70126147096801536703266948),(1075,8855464075059792781364),(1083,1139534414608957608),(1088,72846340934460285912645768),(1089,13909241396177664458807),(1101,1080989268317249641),(1109,9335137994716411928752),(1113,7932955736241568268438),(1114,5132046386948807711423298992128176),(1116,12618117933655130808342),(1117,75564874335441879278280851),(1118,125356406153333),(1120,8412616116501197168692),(1121,864791189852258327),(1122,9298185943824139755625),(1123,586853704731496090487578239174),(1124,9187455929888497270838),(1125,262470492295739760873408970758),(1126,841831266974917040995550937092),(1127,1117009263874285657),(1129,1116972980930379896),(1131,396363501016449046),(1138,131953610137654),(1147,981897982156111924),(1155,981902380337037398),(1162,4464634540574929838109),(1168,72846304040972138493558980),(1172,139103322095784),(1176,74357498236005667501957255),(1178,16913006713),(1180,1139534414205222940),(1184,8560262142083443753031),(1185,3416421),(1186,1387155418501275701),(1187,3383639),(1188,3383607),(1189,35666558584841950558683158),(1190,30225580658762184805892100),(1191,1261055730124251168),(1192,16913399929),(1193,84931392682915844300881942),(1194,1062975419631083653),(1195,12617996333166656643094),(1196,11437512784544503603222),(1197,11437373172956055117855),(1198,1531287650819547209),(1199,6936791021115222950025),(1200,11363716802699543855133),(1201,1387154319325175837),(1202,1013416030306050078),(1203,8744711522236567945300),(1204,1932092620734177302),(1205,9297884160865784561694),(1206,869299742987010207),(1207,108203214782563847118823494),(1209,9150310206077084893214),(1210,2531613),(1211,12654988900505743933508),(1212,887257510808125448),(1213,2548021),(1214,3416405),(1215,287227781813447340497083539468),(1216,1026940575633997924),(1217,103367511432038939215151123),(1218,8412724170455587283040),(1219,106389051204313616998465563),(1220,1387155418165714980),(1221,107598678058756988312379428),(1222,3416373),(1223,117659019255903),(1224,2793781),(1225,26599504347346928864215076),(1227,257522057164262568514707554340),(1228,131956428709984),(1229,131954281226304),(1230,2695449),(1231,136355548954689),(1232,12544308436063486509107),(1233,131954817695809),(1235,16107700392),(1236,123158188204128),(1237,131407076188334),(1238,8892402627796627202245),(1239,8302007725051375820960),(1240,9335137996364538290345),(1241,4464391319254735290390),(1242,1387155418031472676),(1243,136904768807128),(1244,1085498367650930864),(1245,1396151622304153638),(1246,981901280825409620),(1247,8560320698775009566884),(1248,9076816018191502762162),(1249,4280040988602571948054),(1250,1387172462475051061),(1251,1121531562716471497),(1252,131955757654102),(1253,76171182117838041390874820),(1256,9335160511064610136211),(1257,11437512784544503603238),(1258,9335160511064878760114),(1259,76473450452706948768088221),(1260,1531272257522516021),(1261,8412616123095850721344),(1265,136904768676053),(1266,11474298200596664598550),(1267,76171219038349435975893196),(1268,16912810081),(1269,100067437764742),(1270,11437512780696078565398),(1271,1265575272871796818),(1272,8560320698775009263749),(1273,3514697),(1274,12544240882069076066377),(1276,131954281029696),(1277,103366958002694580072947734),(1278,9076816018191838306482),(1279,1112516666678870180),(1280,119860593524904),(1281,1139534414608859200),(1282,116561118240852),(1283,4353827948402789580831),(1284,396347007335399455),(1285,229254080667716),(1286,92368641007625),(1287,6198817625889736925216),(1288,1261056279074570245),(1289,9335097462319832473769),(1290,819741999438938135),(1291,1040437078246555702),(1292,8523404687681584226503),(1293,12886278241),(1294,105563586043937),(1295,1540287703248609311),(1296,138553498476640),(1298,138555109081201),(1299,1121523316177813670),(1300,74357239914028594649227462),(1301,9076811514592278274246),(1302,972895730301067411),(1303,35667591746643410593423382),(1304,1387175209375014948),(1306,8781695141208258961583),(1308,8302007728900270194847),(1309,8892344072205848141984),(1310,1040449725718405270),(1311,9076843046387409543207),(1312,1139548160853319868),(1313,138552827387990),(1314,138552693170260),(1315,138551887863880),(1316,138550679904310),(1317,8892402626148500578480),(1318,1391660665449717782),(1319,136352327770232),(1320,8892402627797768069296),(1321,9335137994714801275044),(1322,999917878961578119),(1324,9076816013242291151026),(1325,139104060145787),(1326,1117002666804453463),(1327,841834288809837219203554795529),(1328,16912769145),(1329,131953475919924),(1330,8892375604550803497161),(1331,138550545686580),(1332,1139516821281816738),(1333,9076870068535266418886),(1334,138554572218433),(1335,1130533264211607716),(1336,396363501016449032),(1338,1787965339640979460),(1340,9150589481488032718968),(1341,981897982156210240),(1342,584377824689863854081204355269),(1343,11437512784544503603231),(1344,30830043577577798159613956),(1346,153940822065174),(1347,9150553421901131186296),(1348,1040453574143418569),(1349,9076798001594171465878),(1352,207263847677960),(1353,299617157098853705928763686920),(1354,107598678076773038438522948),(1355,5132046386947922168615372374401169),(1356,8781695141208057897161),(1357,72846340826363998915141768),(1358,108312969494662),(1361,1121531562716569813),(1362,999917878962077719),(1363,72845418376549429549342860),(1364,8892371093253319286929),(1365,65894390187793823386845316),(1367,614083549412826601206813065336),(1368,16644571233),(1369,8892199942722308792465),(1370,235847391821832),(1371,170976205783048),(1372,71335183677961896250114180),(1373,14094388899703167893566),(1374,9150670547930928717944),(1375,125357748953220),(1376,68916741670855888258367620),(1377,139104060145851),(1378,421967749342159459622661963987299036446724),(1379,8412697195593711812805),(1380,105565330874422),(1381,9076820523440733208726),(1383,8228216242957416915008),(1384,16107700321),(1385,1085473625552068770),(1386,8032705744873831680095366049972256),(1388,131955623206996),(1389,16913399905),(1390,1080983771162443888),(1391,609136625549358428175966994566),(1392,8560262142083443769477),(1393,138551350796352),(1394,574473094970082798742581878982),(1396,7969952822025031950483),(1397,16913490106),(1398,72845455265533977341075596),(1399,117660629868630),(1400,136352864411737),(1401,11437512786193771020319),(1402,1067478469435760772),(1403,93696104915636158038458375),(1404,8486529194685113376822),(1405,1531279404549447685),(1407,4564077015301645584507787325751447),(1408,8302007728900203421856),(1409,8302007724501753921695),(1410,16912810097),(1411,1035950524204638342),(1413,16912810105),(1414,16644374593),(1415,12886278269),(1416,9187564039927510933664),(1417,16912810049),(1418,812120101569158107083049582600),(1419,8892375604549595537584),(1421,15033761913),(1422,1531289302033170517),(1423,1035937876733272169),(1425,15033761905),(1426,8892375604550803300525),(1427,1080956277666685001),(1428,16107962433),(1430,1121526065091354820),(1431,1531279404549447753),(1432,103366958029716727928528918),(1433,1121527164602982497),(1434,10810269458237556883522),(1435,4280068011849939591190),(1436,1008926177124515936),(1437,1040457421158686757),(1438,8892393620598513279152),(1439,186923755413577),(1440,1531279405153427529),(1441,136902083084342),(1442,8892344075504382976160),(1443,1139534415414280360),(1446,126035128912332053132492850),(1447,999917878961954963),(1448,436895897662758934),(1449,71335183677961894102401192),(1450,1261061227883503638),(1454,8560320698774204096645),(1455,1080990362527146057),(1456,13872496543862660726837),(1457,15237433991633413062711),(1459,1261056276255973398),(1461,68009715161149554038136982),(1462,2793783),(1463,36574359997418665274507286),(1464,76473450466229844895604905),(1465,9187541525228378857685),(1466,9335137996365679403184),(1467,8449581680390569533588),(1470,3247009803077945655313),(1471,8302034751047723122833),(1472,9076770979996205965462),(1473,302093037177397441584142131250),(1474,138555109671032),(1475,136904701575369),(1476,186923486978116),(1478,60453006406309093827084360),(1479,136905372786904),(1480,136904701681880),(1481,1396180759362314271),(1482,9076798002144061571207),(1483,1693419988130267224),(1484,76471679389618445088997536),(1485,136904768684247),(1486,2393557084698662332589892580884502),(1487,136904768676041),(1488,136904768757975),(1489,9335137996365948010660),(1490,574473397570472581674774593668),(1491,116561655693401),(1492,136353669652553),(1494,10330573038178879586321),(1495,1387177408733831221),(1496,1130525566757953671),(1499,8892393620597372362921),(1500,4464580488581496610866),(1501,235851150000150),(1502,9335097462319832539309),(1503,1031442526463664276),(1504,103367511535625029246705686),(1505,70126147164364328548991125),(1506,1261056276121657352),(1507,609136625549358436973267959942),(1508,12618104422856248696854),(1509,1121531562716569801),(1512,131957302001805),(1514,1022421581635739802),(1515,1396163717401862197),(1516,1540279456911474719),(1518,9076870068535266394151),(1520,15237433991633413005350),(1521,1008926177124515953),(1522,626461740326296295194405707876),(1523,954875284611965077),(1524,9334921800490532733085),(1525,9187491977934352736390),(1527,1112518865903722692),(1528,1085497268072390852),(1530,1396163717603188789),(1531,136352395337848),(1532,1135026966690889852),(1533,1035947774888738918),(1535,9335137996365947764900),(1538,8892393616748611764393),(1539,1040457421158785193),(1540,1085469776657326242),(1542,1261056280014086173),(1543,1013398437381013534),(1544,7121262956101197283358),(1546,981897982156128310),(1547,1324114369768120326),(1548,40047658884367738124248332023035863209),(1549,123157382897716),(1550,8892407130296810021038),(1555,8892407130297883828398),(1556,138555109081153),(1558,74357830281905344559308966),(1559,1117016416471720056),(1560,9150670551779219054712),(1563,1261056280014282784),(1565,8892393607403165581487),(1566,12581062299975925776413),(1567,5030423855269925933212164659093526),(1568,623994323909329222978881552548),(1570,574473397570472579475550011524),(1571,1139547060267761784),(1573,8597119579990615269518),(1575,5111761501465225093730987721425028),(1576,69218825511269061470003365),(1578,136352327729265),(1579,41208583185259383214758350444204400695),(1581,138554573062240),(1582,1121495274603675700),(1583,11437733491712570310678),(1585,136355548954721),(1586,136354475253880),(1588,109964048703560),(1589,131954281259072),(1590,16107700349),(1591,15033958525),(1592,138553498501185),(1593,2821372337869551083295031648471874688030859414),(1596,74959230527714640685342785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b440a3841b0f7d 0x1e4405c874118e6 0x12e461f895d0192 0x154449d84bd0952) (w 0x47449280351256 0x187441d840100de 0xf401481c910f6 0x22c474893308ba)) (q (w 0x181401e40298142 0xa463c403588ba 0xd444a845d007a 0x24a014c0a110f6) (w 0x28442e40358142 0x1bc133802880df 0x14aa037c0a1112a 0x2464418808b826a))) (q (q (w 0x284037803d0d1a 0x1a3432f8c568127 0x326050806f007a 0x252415f85dd088d) (w 0x1b2c36481f512fa 0x22c2cf894f0ba2 0x10041fa88ab0aea 0x246416580291076)) (q (w 0x1bc01e80cb0d1a 0x267c05080c9124a 0x1112014c0a1007a 0x251c2ee822d066e) (w 0x13644a786c91292 0x24cc049808b0196 0x1bc165862b11a2 0x28401488e9007a)))) (q (q (q (w 0x4d40754029806a 0x1be29c86c8806b 0x1d52014c45d0051 0x268c44e408b8d16) (w 0x116c343803c8127 0x156442940298052 0x212a050c84b007b 0x75c0e940c9964e)) (q (w 0xb9c07540d38a12 0x21c42a5887281b3 0x4964c28910823b 0x55e2ac854b11c1) (w 0x55c46f85531239 0x54005830682af 0x153c43941c98022 0x153c47041d790f2))) (q (q (w 0x12f43ea41e791ce 0x3aa10ac8ef041f 0x2fe20480bf12a6 0x88e47d821f11dd) (w 0x14245c7859f06f1 0x12b425f8a0084a7 0x8864a38220858f 0x26f216fc4b51231)) (q (w 0x26fa172c4a90972 0x25a173c5090ac6 0xcde0438123078a 0xd8625684bf0f21) (w 0xde60c4863d0f5d 0x1bea107c4b5041d 0x262a1d1c29d054e 0xc460b487830622))))) (q (q (q (q (w 0x2a021e2c3ab065d 0x209421c82d10812 0xbdc319894716c6 0x1c2a222c0cb049e) (w 0x111e06586c91292 0x133631a856d138d 0x297226ccc0f0f99 0x5418044e388ce)) (q (w 0xc9429cc39d0022 0xcf421e43258652 0x10c161432980ae 0x32c4a38825088a) (w 0x10c21b443d89a6 0x251c0658825088a 0x164609987a68b13 0x14a324c0cb1429))) (q (q (w 0x14e1aa854707a6 0x2dda2a3c6af0745 0x167c18f85750fde 0x194e3428c628c9b) (w 0x1ca2352c4c30fc1 0x1a923d3c0eb0e06 0xb4c5b186c9181a 0x1a9626984610ffe)) (q (w 0x26344a38bc1047d 0x4dc07586cb0d92 0x1f843d4c2250196 0x134c3158299057a) (w 0xf74040808e8f5f 0x1adc361805900d6 0xd0420383a3158a 0x10dc21c82d102fe)))) (q (q (q (w 0x251c5b188250d8a 0x3ac36486cd1292 0x1ea4153829d017e 0x5040a287e10f7e) (w 0x134c49988d1024e 0x1ae0658111044a 0x2d8c3f086c916a9 0x1ac17a82c50986)) (q (w 0x1ae26982190196 0x93c040c23b04f5 0x1a943d7806b011f 0x24ac315865308c2) (w 0x255c2f0823e80d7 0x1b244c689470872 0x3145b3827b8d96 0xf76135885c8683))) (q (q (w 0x225213dc27b01d5 0x1ae03586a587ba 0x1b0e13587a91129 0x34e2cf855f01a5) (w 0x209400082d10b25 0x3ac364843d16c6 0x1b0c09b82a7053a 0x32c29484d31266)) (q (w 0x1f8442e826b112a 0x18ac230806b0986 0x1c4a035cab10d0a 0x1b0e0668bd712d2) (w 0xb4c06689e512b5 0x1efc02e88e8819b 0x21ec5fb8ab08d8b 0x1f1a035c06b0d0a)))))) (q (q (q (q (q (w 0x179c35d47af8f52 0x1b0a13dc27b01d6 0x9b442145e785a6 0x1b0e2bf89c68d77) (w 0x1e0c0f48ac50879 0x26344a4882516c6 0x2fc07586cb0d92 0x4dc153829d0196)) (q (w 0x215c3e388530f5e 0x894319842f131e 0x1aec261824f05ee 0x174c1e3800a887b) (w 0xaec17781770bb6 0x147c29385fd1482 0x12b425f864b0852 0xaee2cf857306f6))) (q (q (w 0x1ac2308841087a 0x1aee34688a4887b 0x286a3d7c68d114d 0x10a428f443d887a) (w 0x1e0c1688ac48fdf 0x1b244c6894916c6 0x2fc153829d0d96 0x1f3450e87a901d6)) (q (w 0x22a426982250c66 0x1aec34684c30196 0x118413b8ac90a66 0x2fe035843d04de) (w 0x14ce18f8bef0d85 0x130c3d4ca1d01d5 0xcec161874b0da2 0x14cc346889d0196)))) (q (q (q (w 0x2b242c080bf0b3e 0x10f4137846104ee 0x167c5b940bf80d6 0x26343c142c3971e) (w 0xca436586c9088a 0x134c1128a1d0f52 0x1a3444e88c30986 0x1ebc26682c30d76)) (q (w 0x118413b8ac9017e 0x5e4035843d04de 0x2fe035843d04ee 0x216a0bccc5f0a85) (w 0xca605f82c38d12 0xca434482771159 0x1ac27980bf1652 0xca6139883c817f))) (q (q (w 0x1ae05f806b0d1a 0x214205fc68d1079 0x111625a843d80d6 0x30ea1a0c4df0681) (w 0x14ce1588a6915a6 0xd023d4c4b510a1 0x222a1a0c4670c4a 0xad446e47af84d6)) (q (w 0x243c2a48559024a 0xbfc3398bd6907b 0x61c0c289111116 0xb6c044820102f6) (w 0x2dba0c2c2190b86 0x1c540658bd70226 0x18942338b610f12 0x1d940c28a690f5e))))) (q (q (q (q (w 0x1e243bf87f90e2a 0x21bc2338b61122a 0x243c3068625104e 0x2ce441e84c30fb2) (w 0x1ac10c84bf095a 0x1ac48c844504e2 0x6161f283868227 0x1ac48c81131351)) (q (w 0x12b425f8b388227 0x30243b581c28c1b 0x167c2fe86591426 0x1dac534483d8aee) (w 0x29044d4876b8432 0x167c2bb860d107a 0x1ac41389190226 0x4cc5d64113888a))) (q (q (w 0x33626f80cc888b 0x2462089c4b50225 0x44e089806b1332 0x79a438c6871335) (w 0x1a0c41b41e796be 0x245604f80b291c3 0x44a4a7c6b517ad 0x36411f4113896a)) (q (w 0x1c34389898d0d9e 0x21bc30d822517ae 0xb2c03580cb08ca 0x4d422380ea81b3) (w 0x9dc42844478196 0x44c4adc8a312a7 0x9d406c495d80d6 0x366035811310a2)))) (q (q (q (w 0x25a6445826f10a1 0x243c089895d01b2 0x2ca445140d980d6 0x1ac06c88dc92e3) (w 0xaee19482ba81b3 0xaec41e876b1481 0x167c41388a30c1a 0x9d443742bb8ae6)) (q (w 0x275c3ec8465088e 0x10f4137860d1116 0x237441381130576 0x257206cc0d900d6) (w 0x1f6206cc0d91652 0x1c344c684c312c2 0x32c30d82250e16 0x9bc13a888b10de))) (q (q (w 0x243c4a988a3087a 0x228a15dc06b0226 0x10f6594832984ee 0x167c2d5824b02ee) (w 0x27fc28f8b77005a 0x15e44e385f70bf2 0x36424482bb063e 0xc12035c11300d6)) (q (w 0x12d403540d9873a 0x1ac014884c80d7 0x1a1447d82770227 0x2814035802911de) (w 0xaee014806b11de 0x111e1f384e90a01 0x23e24aec687113d 0x19cc41049858d06))))))) (q (q (q (q (q (q (w 0x1dfc065833b1106 0x19d418885889107 0x1c5435c894317ae 0x1e243c0877f1106) (w 0x227c138886b0d62 0x1564014806b0d0e 0x220e138886a8623 0x221c343826b113d)) (q (w 0x44c014806b0622 0x10bc47d88171066 0xa403588f111b2 0xa8c35a870a8623) (w 0x32c13b8215113e 0x13cc1378887044a 0xa403588f10c36 0x9dc345889e842b))) (q (q (w 0x85413a886a8d6b 0xc44089802900d6 0xf9c17242158576 0x167c2bb82190bb6) (w 0x85401489850623 0x257403581130576 0x83a40bc06b0052 0x654513495d92c6)) (q (w 0x23cc19a81d31317 0x12944ae89fb0876 0x259c3868713131a 0x227c345870b11f2) (w 0x18cc23280cb04ee 0x9d4137886b110e 0xaec089881711f6 0x197c46c82150a16)))) (q (q (q (w 0x29a210ac06b0052 0x205e2a288ab0416 0x5f435782cf0df5 0x1d3c443809b17ae) (w 0x123c030806304d6 0x25bc18483350686 0x250c3b2851305fe 0x1dfc0b381690e2a)) (q (w 0x2d8428a87890f02 0x190447a88b7085e 0x16542c188330c4a 0x23c42a5850508ce) (w 0x16cc2c18b3d1106 0x1a0c47c82190ca2 0xaec0898687113e 0x26e014806b042a))) (q (q (w 0x26c47982b505c9 0x227c47c82190b06 0xa403586870d06 0x26e08982bb042a) (w 0x1c344c68961041d 0x894165861b17ae 0x9dc443886b113e 0x26c47d826f04ea)) (q (w 0xaec035802911e2 0x17dc150409b8226 0x88c3e2848b1356 0x1744104868711f6) (w 0xc442cf88ab113e 0x88e2be84f307ea 0xaec089809b130a 0xb960358029042a))))) (q (q (q (q (w 0x23e417286b511f5 0xaec089809b0446 0x1ae014806b042a 0x16b204dc5690569) (w 0xe8c11f411383aa 0xcd4219817883ab 0x85638f86f082f3 0x88e2be831f0705)) (q (w 0x26fa15ac0890401 0xeac28f42bb8afa 0x14b421b42e5875e 0x1f7a17fc947104a) (w 0x21a2188c7d30ab6 0x21121a1c8730aa6 0x11c1bf43ab92ca 0x119c61b43af8712))) (q (q (w 0xf941f7800a8867 0x14562048982891f 0x1d9441082510a69 0x1bb450886a684a3) (w 0x16b650886ae8a6b 0x1ad61a685710a85 0x1bc620584790891 0x191a38fc26f10ad)) (q (w 0x9ac42b47d39522 0x1c7c49986871152 0x20862df8a6a8e3f 0x107a38fc71f1121) (w 0x11ac0754825938a 0x21ce33f88ee9067 0x23aa1d4c3a900e1 0x246c47e892702b6)))) (q (q (q (w 0x14f402881909107 0x1e4c33140518a7e 0x1e4e1558617047e 0x1c7245bc62d1725) (w 0x1a2c484471d8c2a 0x2dba4b0c8a112bb 0x1a0c48449658186 0x260e34388a092df)) (q (w 0x22824c7c06b11d9 0x58c304499580d6 0x17446c416182c2 0x1ac411499b8f66) (w 0x26961a384489347 0x271613584b51099 0x10642388ba911d1 0x27361868a94938f))) (q (q (w 0x273e2ad805d0fa5 0x213a4ebc3cb0bad 0x27764e2802904d6 0x2696272847f1349) (w 0xa6453481e10255 0x2d3c57083048257 0xf8c1a389a501be 0x37e272863f08fe)) (q (w 0x2e5a1eec26d07b9 0x214c59f897d0f02 0x11c4050860f1096 0x277e1ee826b138a) (w 0x21024f0ca0d1095 0x5aa4f2c26b04ca 0x1cc440986e7054e 0xc3c18585f10806)))))) (q (q (q (q (q (w 0x21644be841d083e 0xeec31086470f02 0x28043e3884b108e 0x93c38f84a90c1e) (w 0x12e428583dd08e2 0x271413589df097a 0x1c6c58f46e793ca 0x10644ef86e70192)) (q (w 0x1b9e4e283dd04d6 0x269405c83ff1385 0x12a425c8a0108a2 0x183c4ee863f04d6) (w 0xf744e284710dce 0x11fc5804731824e 0x12f45b3801693bf 0x139c05c86d10fca))) (q (q (w 0x191c224844f0f12 0x2c3108aab060a 0x277c1ce8011002a 0x18fc25487310972) (w 0x2774373847f0c1e 0xf761ee89c508e2 0x152440280df168d 0x2774373826b0952)) (q (w 0xa44de43dd87ba 0x1eb44e946e7920e 0x271630184488e63 0x27761e1801106b5) (w 0x2dba4fbc4e516fd 0x1e2c3bc81330a9e 0xfdc56e863b0172 0x2d14224844b002e)))) (q (q (q (w 0x139c0a484bd1472 0x11fc25488b70fca 0x5e1ee87770c5a 0x3821fbc2711401) (w 0x125c224878b89ce 0x1df224bc47f0c76 0x5e254801707ee 0x153c1bf83f515b9)) (q (w 0x25243bf86470a92 0x18b4238860f002e 0x12a425a89bd0eee 0xf7424b877908fe) (w 0xfde3c5844e802f 0x5c3c886370892 0x2aac1ee8301072e 0x1b6a00bc47f0952))) (q (q (w 0x21ec09588b70e1e 0x24cc3ff87e10f7e 0x4ae15b82f7112a 0x125e307861110d5) (w 0x2dba2a7c4b51309 0x125c2a7877988e2 0x12f41ee812b096a 0x1e2e336854f856e)) (q (w 0xccc28d85490aea 0x187c31b8381070e 0x53c5d88a550172 0x11444d284b5024e) (w 0x441dd89df09ca 0x2aac00b81590bc6 0x38200bc47f0952 0xe744ef84510292))))) (q (q (q (q (w 0x18842a747e5801e 0x19b425e83dd0256 0x146c2a485790aea 0x2e41c083870666) (w 0x1144093814f14aa 0x441dd89df09ca 0x102c18281590bc6 0x1f9455580170bfe)) (q (w 0x5e23f84a907ba 0x5a095c4710fa5 0x11c432340178972 0x5400580168a9f) (w 0x1407045e38952 0x11441ee80170fcb 0x1e2a508c9df0292 0x26942ba851b0bea))) (q (q (w 0x1c00984130666 0xe042a486211422 0xf8c1dd8641070e 0x53c0a48127096a) (w 0x2e423f834713be 0x22da3c5c5e308a2 0x21ac44387f5156e 0x1ac36e4a11896a)) (q (w 0x3c400f841c942b 0x1d444be87570da2 0x233e23a88ce943b 0xb7406e81971165) (w 0x3c401c88cc85bb 0x25a511cafb01d6 0xac445d4a33829e 0x7c17e48bb8cb2)))) (q (q (q (w 0x3c420e841f0072 0x181c2244a3781d6 0xc142244a578bf6 0x11b458a4a5d8606) (w 0x29ce340875494d7 0x221a53bc6870ea9 0x148a541c8890052 0x1a0444f4a8d8ac2)) (q (w 0x253e112894e951f 0x26344a3896313f5 0x119401a86cb0d92 0x57c0b1854292c7) (w 0x208c31d834d1523 0x21b6035886c953f 0x3c004801314e5 0x2a862bc8b9a94e7))) (q (q (w 0x74a556c06b107d 0x3c5e34ab78b3e 0x29da566c16302be 0x2b5e009800f0012) (w 0xda61de833906d1 0x58c0ae859f0a49 0x1496202841e877b 0x58c0ae8575137d)) (q (w 0xd6e1e1835a95cf 0x1ce257ec68511a5 0x197239cc16302ba 0x18dc3e781610732) (w 0x203a3e7c40b037e 0x2439941f983f2 0x1cce13b8013001e 0x6fc3e784e10cb9)))))))) (q (q (q (q (q (q (q (w 0x58631b840b02c2 0x22a0dfc1491471 0x3c00480130e66 0x234c2e688e08117) (w 0x3c00980090116 0x18dc24084488117 0x1f3e34188d28e67 0x150c29e81fb0b91)) (q (w 0x2c0623e842c91c3 0xf74584c67d0eb1 0x1a2c53d86891672 0x22c1c9839b072e) (w 0x1ccc24083f6962b 0x18dc04583050606 0xe6c1cb8be3162a 0xfde3e7808b0726))) (q (q (w 0xfdc483806b1611 0x22c1cd8393072e 0x1f3e2708b948e67 0x2c260148615127d) (w 0x141a58ac06b127d 0x26842684b198c06 0xbf2590c97d131a 0xdc41b68231067e)) (q (w 0x7e44a24231861a 0x1c720fcc45d0802 0xd4c410433f8556 0x208618f88648e3b) (w 0x2dda593c5a10a3d 0x1bc07748219042 0x2c02037c05702fe 0x30c5264b018816)))) (q (q (q (w 0x12cc4ee4a4d9462 0x112a595c501094e 0x28a25a2c3cb079e 0x2d82514c63b06a6) (w 0x103c5744b4988ee 0x2adc6288bf095d3 0x2d5627087d09697 0x2482546c5091519)) (q (w 0x15fc5cd4921869a 0x15dc2ed4b578906 0xe642644b598b42 0x15e43974b5b8722) (w 0x2aac1a3800a8af3 0x1df44e881b68e5f 0x62c31d8a130d6a 0x21040eb85090646))) (q (q (w 0x21a20dbc54910ce 0x17342ad81d71512 0x2f8451f84368647 0x23da35ac0cb128e) (w 0x1a044314867894e 0x28fe13b884093a3 0x113a298c53110c5 0x12fc54584eb0e5e)) (q (w 0x2e6a227c0dd0816 0xfcc22f4a8b8b02 0x2aae3468c5c88bf 0xd3c06d80d514b9) (w 0x297600280b2869f 0x210248ac9151581 0x28ec3a34aab9556 0x2a2c13b85309583))))) (q (q (q (q (w 0x2104555886f0902 0x1642298c87d10da 0x12f43a387c913ee 0x27442984591824e) (w 0x2a2e16986c68f93 0x2b923e4ca3f0f91 0xdd2555c37f0762 0x172a5afc63f01ba)) (q (w 0x2cda5b1c5d10416 0x115e269861508ae 0x176a157c2af05e9 0x28fc43d4b6396c6) (w 0x2d962408b8e947f 0x84a58bc3ef162d 0x23da105c20b14d2 0x28a449086690632))) (q (q (w 0x12cc43342138816 0x84c08e875b0cd3 0x12cc47b421388f2 0xd0c514866890cf) (w 0x84e20584790426 0x219a334c63b0e39 0x75c1918a2909c2 0x21bc23c821310f2)) (q (w 0x114a0ebc40b0d0a 0x1aa2109c0dd0c7e 0x298a191c05b00ae 0x21bc27d84ff1582) (w 0x210227fc86d0d0a 0xd0c460859f1696 0x13fe27f8a668687 0x14c438eca3f13a1)))) (q (q (q (w 0x1122433c4ff10f6 0x230631b847d0816 0x2486298869b10f5 0x21ea020c04115ed) (w 0x197c29889d18d0e 0x86445a8c1a947f 0x6dc2a48a3f10c6 0x21b41a6884103ae)) (q (w 0x197c298887b023a 0x75e43385da823b 0x167c2a488090416 0x21ec43681b7023a) (w 0x21ba45ac65f0a62 0x6dc08e88ab0d3a 0x197c298887b10da 0x210251fc8b510c6))) (q (q (w 0x6dc08e859f12aa 0x197c298887b10da 0x2d9e254886e95ef 0x197c298869d10f5) (w 0x295406a877c96d3 0xe1c1e7845102a2 0xfd4404872f11ee 0x174456084b908fe)) (q (w 0xfd43bec47f097a 0x22d42a4886f16ce 0x167c420821b15ee 0x21ec43681b7023a) (w 0x2da451f865f0a62 0x1d1a08ec8b510c6 0x21b45b4886f134a 0x15d40e886030bee)))))) (q (q (q (q (q (w 0x202410588630b3e 0x82c5b48862836f 0x2d9c3be41d19012 0x21ec27f886d10de) (w 0x86c0e8865f0a62 0x202410581b712aa 0x15d40eb85750b3e 0x1a6443741b78b3e)) (q (w 0x6dc34c887883a3 0x75e32f853110f6 0x1fa431380c30ef1 0x21844358497024e) (w 0x12d43a389df037e 0x75c437847f07ba 0x14c443d886d10ce 0x75e431811d0cbe))) (q (q (w 0x17b422483350a5d 0x1a6c0eb44ff87fe 0x14c443d81b710f2 0x197c49041b78cbe) (w 0x11c44b287e883af 0x12fc1f6886b037e 0x16440db88bd023a 0xf74430862708fe)) (q (w 0x197c298887b10da 0x28442388a928d33 0x11444ef80b90292 0x1a643c588f700aa) (w 0x218425485910c4e 0x474436847f07ba 0x14c443d81b7117a 0x7440eb88630cbe)))) (q (q (q (w 0x47632f853110f6 0x197c298868510f5 0x75e34c82ac83a3 0x7444378b670e5e) (w 0x14c443d886d1012 0x75c43742ad8cbe 0x75e32f853110f6 0x12d457285831081)) (q (w 0xfd415681b703ae 0x21bc23f811d10f2 0x8740a5411d90da 0x4760e8811c8297) (w 0x62a0dbc55f0cd1 0x88a0c5c5090aca 0x1c720e8c0610696 0x47608e887d0cf6))) (q (q (w 0x75e3e48c1b10f5 0x2eb2111c00d14b9 0x1ae441242ad8276 0x16463a8897d0eae) (w 0x284a334c1fd0b91 0xcb234cc5090aca 0x23e2015c02b076a 0x278407643b58ad6)) (q (w 0x1c76441893c8d37 0x2ee05d80c10d51 0x217a060c27510bd 0x1e2e458877d84ee) (w 0x24343f4c2cb129d 0x9bc2c2889713c6 0x186c3c582a310be 0x12dc3f180c110fa))))) (q (q (q (q (w 0x20262f685168183 0xd4631e83511261 0x16bc24f81bd17f1 0x8d428f8173076e) (w 0x1d6431e831f05ce 0x8d6284835116ba 0x9a44588a6d127d 0x5cc29085a304ca)) (q (w 0x270224fc5630a12 0x1d9c5fc81c3082a 0x18f441f85af037a 0x97c334853e9083) (w 0x924433c63d0946 0x8bc31e86090826 0x2a613080a890db 0xa542e4853f0496))) (q (q (w 0x18f40e1886d0bfe 0x1824051826284c3 0x63451a865d03fa 0x168429182610376) (w 0x21041c883950636 0x8d4117863d107e 0x14241a88b5d0eb2 0x98a11ac49f0ac6)) (q (w 0x18f40c68a3503fa 0xd64532886684c3 0x98c1e58287002a 0x8bc284863d0f46) (w 0x104c20785ff001a 0x52143c4150146 0xcb414ac5af037a 0x92429185210766)))) (q (q (q (w 0x142431e84a30566 0x103c2ff81b5000e 0x14fa124c4150826 0x18f4124825f050e) (w 0x29941ac42498a12 0xf2c14980d7002a 0x343d1853f04c6 0x92430482910cb6)) (q (w 0x6ec31e8509045e 0x14841d9829484bf 0x2b41258bc30a46 0x196432d825f0152) (w 0x6d41248609084e 0x2a611785090c7a 0x99413489510d29 0x5cc5de85210b46))) (q (q (w 0x4c284818d0386 0x168c33440ad8152 0x98c0e1824b0a42 0x4c117809f04c2) (w 0x14fc3d183cb0152 0x92631e8509015a 0x5cc29081db0499 0x124432b801484bf)) (q (w 0x28c1ac860915d6 0x97c0e1826101ae 0x1e8c29f83cb0492 0x3400980a9015a) (w 0x28e11785090c7a 0x2962054c68d0ef5 0xe6412681c3082e 0x14841ac8bc30b46))))))) (q (q (q (q (q (q (w 0x2b6002817516ba 0x9842e4859f1571 0x1e8c29f804f06aa 0x8bc31e8351031e) (w 0xa43b942498a12 0x92605182490e9e 0x5740458ab7106d 0xa5633d88d2850f)) (q (w 0xa1c41f43558eb2 0x17141ac87a2872b 0x93415f818d146a 0x140ba8b5d1786) (w 0x92611785090492 0x9342d782b30385 0x14845e1832704be 0x5d45ae80ad0a46))) (q (q (w 0x28d40af818f0606 0x142431e853f0a7a 0xc02056c0a3045e 0x148c0178bc306a2) (w 0x8bc284817304be 0x127420b415f8146 0x13c13182910c12 0x142431e818f0f46)) (q (w 0xa5212fc0a3045e 0x97c20ac75904d2 0x57c0e182490146 0x182424e800a84bf) (w 0x9342d7828b0b7e 0x148c2908bc3064e 0x70c12f817516ba 0x2b411785090c7a)))) (q (q (q (w 0xd62124c15f0492 0x1e8c027830316ba 0x9240c685c504c2 0x2b4051822f0a12) (w 0x9a433d883a815b 0x2b60568249872a 0x22c41b8ae71599 0xc94593801084bf)) (q (w 0x98c1488609081a 0x8bc29d8359009e 0x14243b38b250386 0x16fc31e80ad04be) (w 0x63c0ba835484c7 0x148c4f883008517 0x167c134828a8523 0x98c2a1818f0522))) (q (q (w 0x2b412f85090146 0xa4454e851f0c7a 0x14241318543031e 0x18f4056825f0146) (w 0xc0c0ba829084c7 0x142429f853d031e 0x18f4056825f0146 0xa2e399877084d3)) (q (w 0xa4a1cac29102ea 0x63c3d1804f04c2 0x28c1178509072a 0x9a431e80ad04be) (w 0x98633f877a809f 0x173c11a837f090a 0xc7c181851f0b3e 0x13c131835116ba))))) (q (q (q (q (w 0x18f4056825f04d2 0x1052027c0a30a12 0xe540ba81730f3a 0x102c30480a30522) (w 0x18f4284822f009e 0xd5c49840ad8492 0x16fc2d741738c7a 0x934290800b0566)) (q (w 0xc040178a9d064e 0x167c20a402f8a12 0x147c0ba83f70ee2 0x70c4fe802f0a46) (w 0x14f4548818d02be 0x28c117863d0a86 0x14240278173015a 0x30b433385ae805f))) (q (q (w 0x10440e18609031a 0xc9c126800b13fa 0x5d429185211786 0x8bc31e815f0606) (w 0x14240b980ad0146 0x13c0178353069a 0x57439c8ba48147 0xbc1a680a30012)) (q (w 0x14240278173015a 0x13e0458836805f 0x158449d826510e1 0x24ea051c02f0abe) (w 0x10444ea40ad92a2 0x9944388c5482bf 0x28c017855f0ac2 0x119c23b88da805f)))) (q (q (q (w 0x1722051c4e31216 0x213a0b9c65d0732 0x8be42681758052 0xcfa11ac3250a3d) (w 0x32442e42498802 0x23ec014890a8193 0x10b4257822284bf 0x12cc5004263881a)) (q (w 0x305a134c4a704cb 0x27da10ac345042a 0x15d42904291829e 0x20dc0b1815d0b3e) (w 0x1b44219415d8116 0x305c12c41638f12 0x12cc3c842b384ae 0x22c1744327894e))) (q (q (w 0xba61de804e8117 0x2c221a2cae7009d 0x12d430643518c1e 0x73e0e783a886af) (w 0x22ea1cac4e716bd 0x10443e742d785ae 0xfde2ba8b16877b 0x20f220ac4890af1)) (q (w 0x1564535408b8116 0x124630c89cc8867 0xd3a24ec60f0a9d 0x11cc156434f8c76) (w 0x8560218214855b 0x2d2a24fc47101d9 0x18445b744a38b3e 0x946318825089c7)))))) (q (q (q (q (q (w 0x1de2095c60f0255 0x18c402045238c1e 0x13fe2f284fe8083 0x1ba29dc477139d) (w 0x10c40bc406f818e 0x10c622e87ba82f3 0x153e47585531259 0x158e496854b124d)) (q (w 0x15e64428553111d 0x2242306c02912a1 0x7362c6858b039a 0x203c45c83c10429) (w 0x32c22d84010e8a 0x9c401489348b1b 0x18f60148a668c33 0x263433a858d17c1))) (q (q (w 0x32c4c489b30e02 0x18f4524858d88b6 0x24d232dc5290052 0x10c4159466784d6) (w 0x8940e3816b0002 0xd4431280cb0372 0x18f432d8a490c82 0x1bac3b786e50052)) (q (w 0x18342e6855d0eda 0x14a41af86910a16 0x217c01486670c32 0x22c2000c67b0052) (w 0x1a1c159c02904d6 0x9622aec02910be 0x32c40782250a5a 0x251c49a827110fa)))) (q (q (q (w 0x182c3a087370e2a 0x217c22d84010c4a 0x225c3488001125a 0x633d80290aba) (w 0x1a44014867b0ac5 0x6cc2e5452d8002 0x109412b455d8b62 0x32c11281b90862)) (q (w 0x182e4d689e68ac7 0x1cdc337850d0ee9 0x107c2a0858d044a 0x225c065827110fa) (w 0x1a1c493885f0566 0xa4312867b126a 0x116c200864106a2 0x14a4000835f0d22))) (q (q (w 0x154c2f540018a5a 0x2c14542b397f6 0x301c0b78c448a1b 0xa4333452d8a12) (w 0x2f5a2a0c0291492 0x158a2c6c431084a 0x1a1c49a896b0432 0x1894279881d0cf6)) (q (w 0x116c32083510052 0x6e22a0c5410c1a 0x150453341b98b1a 0x152401484190a5a) (w 0x2c2c00280010d22 0x19ec462452d8052 0x1a44014852d0a83 0x1504348452d8002))))) (q (q (q (q (w 0x6e22a0c0010052 0x20744b5864106a2 0x24d4138821910fa 0x217c1bc88970d0e) (w 0x14b42a085090cf6 0x116c014842f09e6 0x430686910a92 0xd4633d854e8373)) (q (w 0x1a4401480010372 0x226c10c80a08003 0x240401488f08373 0x227c00088a086f3) (w 0xaac11f445b915e 0x9fc12b452d8c2e 0x29bc520427f8502 0x15cc5d042818b3e))) (q (q (w 0x100422e89c28a83 0x158e1d68a388a9f 0xaca2c6c68b114d 0x174c1e384bf095a) (w 0x55c2a4859f176e 0xace0f38b1f0432 0x2002306c06b10bd 0x2fd445b890d09ce)) (q (w 0x30141e7855c8c33 0x70420a81a513ce 0x12cc1fa8487171e 0x2aec30541c18b02) (w 0x10fc440815b0bd2 0x70419a8b07008e 0x1c4c25284cb07ea 0x2e3c21787150f3e)))) (q (q (q (w 0x2cc221fc581090e 0x24b421f88eb08ca 0x121c345893d171e 0x32c5e488fd0596) (w 0x1c4c25284cb0c5a 0xb8c49a893f04f2 0x10fe43e8619049e 0x1c1a2aec57f1741)) (q (w 0x26740764619956a 0x27ea1f0c05d07c2 0x22c231ec40112ee 0x9dc458465b8d16) (w 0x10fe21f8b108ccf 0xb24334c5811741 0xb2642f82771162 0x196e42f82770cb5))) (q (q (w 0x1f8a348c05d0f81 0xaea34ac963096e 0x304493871d0342 0x17dc496869511d6) (w 0x23f42438aa3136e 0x9d443e82771162 0x225c164890d0196 0x24f42c084f304de)) (q (w 0x24f2060c85f0cb6 0x20040a1865b087e 0x1f8c319845d025e 0xb2448680c1051e) (w 0x9dc458827510fa 0x50e42f826f112e 0x23ac080871317e9 0x2434060861d0286))))))))) (q (q (q (q (q (q (q (q (w 0x22c443e88970592 0x217c13b827504de 0x50e5c7893c8183 0x2fe2147c1350fc5) (w 0x9cc29842bb894e 0x10fe1ac88e08593 0x24fa298c9af1101 0x246a34ac0c10002)) (q (w 0x1b9649f86950d0a 0x1d8a34ac69518e1 0x1a5433346eb818a 0x191a34ac85f0dca) (w 0x251c3c384390bc2 0x100c20288ca8bc3 0x2432372c41d083e 0xee42d8471d897a))) (q (q (w 0x69460243b983ba 0x1ce61d883b71102 0x8c218ec0630639 0x9c4df423186d2) (w 0x18221b4c60310ca 0x299a052c0a7014a 0x1f244e840a787ba 0x1f24053887a8e9f)) (q (w 0x21ec60d874f10c6 0x77403c40a78f92 0x7764e28a9880f3 0x14da3a7c3f116b1) (w 0x1d8e3728537818e 0x1e243c086d112fa 0x12e41dd83430c8e 0x75c31388750e8e)))) (q (q (q (w 0x21a423b80a710c2 0x21ec24b886b023a 0x1f2443d8a670f92 0x29c25a8a66814f) (w 0x298c0eb87c910f6 0x1cba053c7c910f6 0x12a4483411d873a 0x290a1a1c4b903af)) (q (w 0x19b21cec8ff096a 0x1a1447f44978a66 0x23b423a839c8a67 0x1cc4358439d88e2) (w 0x1d3c3b581d688eb 0xac4569859f0aee 0x12d447641d79046 0x240c16c88da8e63))) (q (q (w 0x75c480854b0ab2 0x208c1588ad314d2 0x26343c08647109e 0x222430882990e52) (w 0x16fc48141d787ba 0xb662a4854b0bb2 0x5a44ac80c71199 0x1e0442c871512fa)) (q (w 0x241416c86b10f12 0x22c52042d98776 0x1b9c1f382d91202 0x222447684a90972) (w 0x86417a82c507ba 0x75e25a884f03ae 0x75c0538271109d 0x19ec45088ff121a))))) (q (q (q (q (w 0x25bc31086870d0a 0x11c454541d7873a 0x1fdc09382d98c1e 0xf7444481d70292) (w 0x30620ebc5330e62 0x75c521439d87ea 0xa8c38c823e8a67 0x14cc4c1454b844a)) (q (w 0x1d1e15b80a68e33 0x25243c385dd0c8d 0x1d3e31386c90d9e 0x11fc0ee47678cea) (w 0x26020eec63b069a 0x2f5a3b5c4ed09d6 0x236a218c61d0862 0x1a5447e476d80d6))) (q (q (w 0x1dc633f876f921a 0x216a3bcc273014d 0x32c22b479d84ee 0x1e8e33f860c88af) (w 0x2d5c13b884f04ee 0x168c40547bb8f3a 0x1f26176896d05b6 0x1f3e29687031789)) (q (w 0x1eec405c2771095 0x21344f1884e8f77 0x208e1db8b62901f 0x26bc58380471101) (w 0xec44a0404787ea 0x2c0c4a38c15086a 0x28bc20f86490e6e 0x10d6315840108ba)))) (q (q (q (w 0x277c10f88231829 0x2c4424d83f50afe 0x221c30b84349047 0x10d625c84b30182) (w 0x221c508841513cd 0xe8402a812d0dd6 0x1fac32485d9070e 0x305458183cf0792)) (q (w 0x208c12d862b086a 0xfd458884cb0936 0x8ec171888b1192 0x1e743dd826d0afe) (w 0xf3c50043a18ef2 0x11c1bf84150c16 0x126c2bf84cd096a 0x1056588848b07ea))) (q (q (w 0xa5a21ac45d166d 0x17ec370812d022a 0x1f1438987b30bea 0xbb410e82ef15a6) (w 0x17644f382d3116e 0x26f458183cf0fea 0x30430b8435103e 0xfd424d84cb0afe)) (q (w 0x4560658b110916 0x192c023837b15c9 0x8ec20a8115043e 0xfd424582770afe) (w 0x186429641159622 0x10d43d987d50266 0x176c30b8055043a 0xec41db80c11102)))))) (q (q (q (q (q (w 0x45425c84b30976 0x132c112857f0196 0x45624583f51622 0xe441db8b8f16c5) (w 0xa5e24583f50afe 0x1b3c1bdc12d01d1 0x87402a87130f6a 0x17641c380c3116e)) (q (w 0x2c0c1e783c90fee 0x15fc08a8297120e 0x2c4424583f50936 0x2d8c1db811c822b) (w 0x150410f89e31556 0x2c4424d811513be 0x21442bf848b07ea 0x1e743dd82770742))) (q (q (w 0x174a08ac80b0ef2 0x25ec45b411d984e 0x236a10fc2250a5a 0x5d214bc64b0c6e) (w 0x1e8c407417596ae 0x5d44c784b510a2 0x253a0bacb570afe 0x193c3c943a185a6)) (q (w 0x2cf43e38595082b 0xbcc4f48851029a 0x210c112885f0afe 0x9b408a880b02ea) (w 0x176c60e85d2822b 0x1de413b811482eb 0x2542179c79d022b 0x7940f844cd896a)))) (q (q (q (w 0xb440f585bb02fa 0x277c25c8adc83cb 0x7a40d841eb8952 0x6c612c825704fe) (w 0x25420f8c2f30ca5 0x16ee179893b00d6 0x16ec48481eb12a1 0x7ae179893b11ce)) (q (w 0x23e21a5c34b06fd 0x5243fe84cd05b2 0xbcc49d81eb024e 0x7c60f8891683d7) (w 0x11ec22741eb83d6 0x47c1e8811a85b3 0x224c1ee89508237 0xbcc0f581f11276))) (q (q (w 0x9ac1ee8b0a83d7 0xf4633d876e83e3 0x2fe2227c49b0a01 0x2d5439744cd8cf6) (w 0x18fc23f80d7145a 0x16ee2b48a9e81af 0x157c2cf820b0bb5 0x18ae3428a208bf7)) (q (w 0xe5a0ebc06b03ad 0x9ac58d4649804a 0x1ac47f46eb83e2 0xb6631f82d88f47) (w 0x6cc028c5c900a1 0x11f403588888f77 0x8e40af47c59722 0xa4c60a81bb02bf))))) (q (q (q (q (w 0x1c0028adf1432 0x1fae5418509044e 0x16a42e481b316a5 0x1c6c28487eb0722) (w 0x13cc31a827704e6 0x1f142b085090a0e 0x1c6c34f47eb9722 0x2a0a3e2c7c50fd6)) (q (w 0x2a0a3f5c4890906 0x1f1444584870902 0x21fa3e2cb910fd6 0x1fae42182770d02) (w 0x27e23e2c7c5112e 0x96c241847d0e36 0x9b433f88b100d6 0x96e3468b910f8a))) (q (q (w 0x2d4a14dc29b1051 0x24422945af8b5e 0x9bc069882a8123 0x1421f40d3805e) (w 0x272c0ec81770722 0x142431a8b2d151a 0x1204428443f8ac2 0x20a612d8b911047)) (q (w 0x105c32e825d0c11 0xcb42d78007036a 0x2fac21f83910732 0x14f401784870916) (w 0x18d42b0853f031e 0x63e5c88c5b0a12 0x1e3229fc0c11235 0x1c0b9841704ba)))) (q (q (q (w 0xe642d78c4f036a 0x150c470818d0722 0xbc2b085090c6a 0x16ba0b9c48b090e) (w 0xa4c0d98b530766 0x1424245843f02e6 0x63c62d802f0ac2 0x1f1412d88291722)) (q (w 0x5cc035884e82e7 0x1fbc06941739052 0x14242cf8b8f04a6 0x228a017c02f0ac2) (w 0x9b458740d38d02 0x5cc017853f031b 0x1f14137825b0f8a 0x222c13b869e805f))) (q (q (w 0x9dc43f417384de 0x221c44485570096 0x13cc24384811192 0x2234448845502e6) (w 0x26dc1378893005e 0x12e421802f8ade 0x5ce3ea80290fad 0x12c1ee802f134d)) (q (w 0xbc42d867d0182 0x245c1368ad0805f 0x1a240c7c02f0096 0x94e34588a2836b) (w 0xbc0c781b504da 0x1a0429f402f8096 0x14c20c7c06b0097 0x9dc42141b587ea))))))) (q (q (q (q (q (q (w 0x2a0c3f580c084b7 0x18d401785671546 0xbc2b38ba112d2 0x9bc0c6425d92d2) (w 0x9bc5d0822f0182 0xbc2b386351546 0x302017c96904ba 0x1a34017418d8d02)) (q (w 0xbc12d8ac884bb 0x211221fc26f005f 0xbc136843f04ba 0x9763b688ea805f) (w 0x10fe2df8353016d 0xae20afc00702bd 0xa4c2e48adf0722 0x76c2d842938a12))) (q (q (w 0x33c19e843683b7 0x196411b878c819f 0x18544be86e48573 0x14c634982f2867b) (w 0x93c31a85c50525 0x2132149c561005e 0x29ea2d7c84b061a 0x362304c3ed07c6)) (q (w 0x63c47f40d98016 0x1a7e0c68c6a8cbb 0x14fa286c0110a19 0x54286476d8cfa) (w 0x29c13a89a68a1b 0x23623e2c0a704e6 0x1f123f5c46b08e6 0xa445047c5971e)))) (q (q (q (w 0x9d458747ef913e 0x12044504829814e 0x208c42748379146 0x9d4414853f00d6) (w 0x29c13987c5014e 0x2fe05f80a68f8b 0x3623e2c7790f8a 0x120c47548238022)) (q (w 0x122447548298ede 0x122c47f48299052 0x976035865f04ba 0x1d22283cacb0a0d) (w 0x120c46e85cd022a 0x1c11c47498902 0x57e0af8226907b 0x120c46e8749048d))) (q (q (w 0xb1433842478902 0x22dc4e982590fee 0xbca3a4c62d044a 0x97434688a10d12) (w 0x213a123c06b048e 0x2bbc035825d84ee 0x60a430c06b1083 0x2c840f186cb0a6a)) (q (w 0x93c17b81350a96 0x78c25e817283c7 0x1c2c4dd822d018e 0xc3413b88370596) (w 0x23fc24388ed045e 0x1154112852910c2 0x1ac480861b048e 0x5ce017862d0f8a))))) (q (q (q (q (w 0x23fc2438b2f11d9 0x1ac480824708aa 0x5cc386884112fa 0x2f743a4417380d6) (w 0x2cb229ac3cd0796 0x1d262b0850914fa 0x289c29e81950525 0x262438089490a6a)) (q (w 0x1424017863502ca 0x8ec03588ed0ac2 0x46c3fb45358f8a 0x1e3445b8239051a) (w 0x1d0420b80e30e2a 0xcb420e8007000a 0x29429a8a8d0612 0xd0c27b87490cca))) (q (q (w 0x12a425c84fd0e36 0x93c31a88ed091a 0x1f1411d806b005e 0x1424123835f08aa) (w 0x1c8c0c840a582e6 0xf2c2e28a27032a 0x2cb454689070b56 0x93c21484ad097e)) (q (w 0x121c47f8b33005e 0x1f1411d806b014a 0x4c43f640a582e6 0x46e13b8ad081c7) (w 0x1994113883d0f19 0x6cc2208b530b52 0x93c31a85c911c2 0xd7c3e2823b005e)))) (q (q (q (w 0x1424052847d048e 0x46e599811b0ac2 0x11f4123835f0e35 0x46c21e4173814a) (w 0x46e052848102e6 0x2d4a0afc15f0a19 0x46c0af85a90f76 0x8ec017824f0c6a)) (q (w 0x11f4123835f0f8a 0x5cc2b08509014a 0x93c31a80508237 0x6ec2b08509005e) (w 0x1724599897080a3 0x14413b81bb0902 0x14605281730236 0x18743ae8b6d0841))) (q (q (w 0xc2456888ef1146 0x104c1458171151a 0x5ec22a802f07fe 0xa4c0c58277144e) (w 0x18d42408a190a7a 0x91c1af85610a12 0x1f1411d847d02e6 0x2eea08dc0a500a2)) (q (w 0x9640908713024e 0x114c14680b901c2 0x46c21382b90f1a 0x18b40e1818b0cb2) (w 0x7ec14983cf07a6 0x289c29e85ab02f6 0x1441c88a190e92 0x14242b0828702e6)))))) (q (q (q (q (q (w 0x89411d824f0c6a 0xd7c22a802f0f8a 0x29423e8481048e 0x120456c88ee80a3) (w 0x281208dc0a508fa 0x23bc035880f04ee 0x159c052847d0902 0x9dc426411b8236)) (q (w 0x131c3778ab282bf 0x8744a2845f0532 0x200c3a08a0d0d72 0xc345a087e7100a) (w 0x4dc5048853020a 0x1d0c0268452820b 0x10fc2df8b190ed6 0x131425889811432))) (q (q (w 0x93c31a87db0ff6 0x29423e8481005e 0x13613b856700a2 0x28343d2813b14e1) (w 0x12c42628a011552 0x13418687e70f8e 0x115401781050262 0x29423e8481048e)) (q (w 0x159c3e2811b00a2 0x120413b885104ee 0x4e45be404d814a 0x41622a8aa90f6e) (w 0x12c408284c51671 0x31c0f189ba820b 0x2c844a5870d017a 0x1fe408287d9026a)))) (q (q (q (w 0x14a445182cb025e 0x18743168455044a 0x104404881aa820b 0x9045678a7b02ca) (w 0x1ae4554821b08be 0x1743a0868d0f56 0x200c5c480b900aa 0x159c30e822516a2)) (q (w 0x93c13c830d020a 0x120408d804d0476 0xbc3e28247014a 0x16fc28340918c6a) (w 0x18d45678a7b1432 0x4be2b3847d0902 0x96438986cf0559 0x2aa405c817b0f56))) (q (q (w 0x131453d812f087e 0x91c11287cd0962 0x1f140178567014a 0x41434680e30122) (w 0x12041238455061a 0x13408d862d014a 0x243a048c7c5005e 0x120402680910d76)) (q (w 0x1e0a026c051014a 0x14602d80f10e06 0x5a4048c8091325 0x2b4413b82c281c7) (w 0x1b3c0764105809a 0x9dc129411b8e26 0x134082891710a2 0x9e2026c0a50902))))) (q (q (q (q (w 0xbc12789b70ade 0x29602687c50476 0x13413b8b8f0585 0x15bc4264105814a) (w 0x1ea2097c04d136e 0x41409780a504ee 0x106413b822e825f 0x1e744564139825e)) (q (w 0x5ce4f7869a82e3 0xffc22580b9174e 0x28a41a984e50522 0x12a430e84190a1a) (w 0x6ee0a485628323 0x4e442884b90321 0x1345c787c504ee 0x2e1c0528105025e))) (q (q (w 0x2963b8804d809a 0x3b40f4803b0b25 0x1d2c38a86d112b2 0x10ec0f982a9053e) (w 0x32c200845d03f2 0x23fc48988ef0c66 0x14c44504105844a 0x14fa097c8ff0d2e)) (q (w 0x5e435a41398d1a 0x7e44a287011292 0x14320bcc45d044a 0x7e4427419187da) (w 0x2d3438641e3909a 0x150c10a850304ae 0x10ec21c83350782 0x15b411286350a52)))) (q (q (q (w 0x2e1c414861708aa 0x5ec3e2835f009a 0x7e601780cb0c66 0x2ebc0b3829f0b25) (w 0x1ae45eb81e90482 0x14a40fc874b0e2a 0x2e1c4148617044a 0xbc3e2835f009a)) (q (w 0x14a433f810483f7 0x20a424184890916 0x1f141af804d170e 0x73447a4105805e) (w 0x10c0fc81fb0e8a 0xbc1278633020a 0x2e1c24487c50476 0x120c245812e820b))) (q (q (w 0xd7c0268b871052 0x25f430b841e825f 0x73426988ee839b 0x41412c86b30e1a) (w 0x89409786330196 0x122c22a802f0f8a 0x1345c388290912 0x1004439410586be)) (q (w 0x12242458105025e 0xd7c0268b871052 0x122c05288ee820b 0x2965c384830912) (w 0x14240bc82a50651 0x29422b8851121e 0x122c2b6802f0c6a 0xd7c0268b871052)))))))) (q (q (q (q (q (q (w 0x29609781050f8a 0x73c02e82f31139 0xa1433186930d2e 0xc35186d50d7e) (w 0x30c05e80c70036 0x3c4075810f0216 0x1ae436782450f2a 0x185c29682ab0e0e)) (q (w 0xbc112824f05ee 0x41609b87c5014a 0xd941858a7515a9 0x3c4075841d00b6) (w 0xbdc367873f0ea6 0x294475802f049e 0x1df2097c04d126e 0x1c1c26888b1009a))) (q (q (w 0x1fac08288fd025e 0x1340178225026e 0x26f2097c7c5014a 0x12045aa85630522) (w 0x23bc47687f50f66 0x60c4e94179913e 0x43407d81af0506 0x1b0436986ed039e)) (q (w 0x2cb43848a750d4e 0x100c18487930b2a 0xcfc20e85e50bd2 0x31c093813502f2) (w 0x3c405c80c3017a 0x18d429487cf01da 0xaac052824f05ee 0x91436787011292)))) (q (q (q (w 0x14fc29687070e7e 0x1f14112804d025e 0x2a044e9410d805e 0x1b4c07d81af0506) (w 0x31c0728a750216 0xaac12782f70186 0x1c1c12287011292 0x2a02072c2250a5a)) (q (w 0x9644ac803b03d2 0x100c202801f01ca 0x14a419f841d0bca 0x1c044a4824f05ee) (w 0x89429687070e7e 0x2a3a072c02f0f8a 0x434072884d04ee 0x396026812f0a7e))) (q (q (w 0x29413b870b1139 0x89429687011292 0x294425802f0f8a 0xc5c2cb8792821b) (w 0x1c8447383a7050a 0x1a8c5c784230da6 0x1c9400c83ff14ea 0x42c08784e7069e)) (q (w 0x2f406380e70fe6 0x206c08680b90186 0xbdc23788db11ba 0xaac30b80a5049e) (w 0x14b4383873f048a 0x894026812f0a7e 0x39422a802f0f8a 0x1fe5c7807e8033))))) (q (q (q (q (w 0x14fc07284550032 0x2b1a00cc04d025e 0x2bfc25384b3064a 0x29431a86f106ea) (w 0x102c5148b8f009e 0x139c45b80f6809f 0x2e3c3e2802f009e 0x14b438089491392)) (q (w 0x2e3c3e2802f044a 0x1343b6404f8032 0x3945c7891681cb 0x13e026853f009e) (w 0x13c243847d11fd 0x11cc082404f8032 0x29402688db121a 0x1a240a140e5809e))) (q (q (w 0x13c072847d0cfe 0x199a00cc04d0032 0x134027c85f0d1a 0x29440540e58cfe) (w 0xa441ff817281cf 0xd4c5528a2901ef 0x12ac25d8a0109ca 0x1f1c240846f014a)) (q (w 0x13429f861710a2 0x39e13b87c501ce 0x1fe25b848100fd 0x1fc5c7867d0fbd) (w 0x14fc07389530902 0x2d94636407f809a 0x39e03f804d0a7e 0x39c0268c6f0a7d)))) (q (q (q (w 0x6600c80e500fe 0x1a04486407f84ba 0x6403f88a1009a 0x1fe25b87cc8033) (w 0x39e0758703175d 0x196a082c6bd0a59 0x14fa086c04d0cfa 0x4be026804f809e)) (q (w 0x50e2b3856f10b5 0x297c21d4173821a 0x1b443a2873f01da 0x100437f86f90be6) (w 0x244c2b38aa311ea 0x89431a858b125e 0x43401780cb0c66 0x11943e2812f0c2e))) (q (q (w 0x262c54641798032 0xac1dc808306b2 0x176c04c80970b7e 0x266c10d83fb0bb2) (w 0x10bc052804d109a 0x15431a8aa30032 0xb441548592809b 0x2f5c12c8945059e)) (q (w 0x13408087130e0e 0x3b40758057024e 0x32c31982250a52 0x11943e28617005e) (w 0x193c07281790032 0x57c44f404d825e 0x20bc26e833c8107 0x2fd404184011792)))))) (q (q (q (q (q (w 0x1b2c3648949128e 0x18cc3e28aa3009a 0x5e4232802f0196 0x18d4097864f01ca) (w 0x254c637404d8032 0x4bc072804d0107 0x26613b8c6c809b 0x43402680e590b6)) (q (w 0x31a2026c173025e 0x434052804d05e6 0x117433b404d825e 0x1fb20b9c7f311b2) (w 0x40433b871317ea 0x185c5478465044a 0x2940b9815f02f3 0x13431a8aa3044a))) (q (q (w 0xbc3e28019025e 0x19dc13b87e682bf 0x5cc232817902be 0x29411286351546) (w 0x4bc3e2802f0032 0x19fc0414019809a 0x4340a18019025e 0xbe22e86048033)) (q (w 0x1a7a026c275014d 0x24a041c0c104ee 0x1ac4b0409384ee 0x9dc245864b0c6e) (w 0x20e04180930b0a 0x12d415084f9008d 0x645cd864b0bee 0x634052c48b0b02)))) (q (q (q (w 0x20c444f410d8106 0x132c086887f1142 0x2e8413785cd05e6 0x292a086c0830b02) (w 0xf3c5728815034a 0x4be1fa83910792 0xdfc57087390a71 0x4340938047089e)) (q (w 0x4bc1fa80191742 0x11e04185810916 0x7d40d985b11679 0x2b944f389ab021b) (w 0x694440412f87ea 0x50e1fa85d90c16 0x56c0a1810d0b95 0x2c1c1e484b300c2))) (q (q (w 0x29402389e30382 0x20c2c080190916 0x29625a853e808f 0x11c44e84f30d02) (w 0x43604185cd05e6 0x2214053802f052d 0x22742c0826f04ea 0x236404185cd05e6)) (q (w 0x6320a1c047021a 0x50c24088db0052 0x11c44e810d11b2 0x11e04185cd05e6) (w 0x2214053802f1139 0x2364137827504ee 0x236c3348092805f 0x9dc634402f805e))))) (q (q (w 0xbe01784f3014a 0x161400c8739025d 0x80c2a540838916 0x12f41e587d70bb2) (w 0x12e415081270dce 0x17dc2548b1107ea 0x161432586371506 0xb2c4ae848b04de)) (q (w 0x9bc32586371506 0x1614023818d0052 0x24e30e802f0916 0x302086cb9b0fdd) (w 0x9dc245810d18da 0xc18b0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,76472860093842898354847876),(12,2040039),(17,7674638256168252850309),(20,16979255381),(21,116561655931021),(23,1121520015696535624),(26,1261056278537674774),(30,1026913082138239049),(32,886458763716739102561779728391),(35,1121520017240039496),(37,138555175993409),(38,16711491636),(39,16913473660),(40,30528623901018272754302981),(41,609136323133350497794323972231),(47,21763099804354644795244548),(53,2072663),(55,292184982358160571563046600711),(57,626470504595802700874704461969),(58,72845344589573134576918664),(59,4138096883630202113681146359382149),(60,130302598029444),(61,117277168147375130702946308),(62,389300641935207681905832873525591345864708),(63,1013427027032145948),(64,136351657033781),(65,623997044324460257167615271081),(69,9335183037310023884969),(71,136350716583989),(72,257522056795314166893839269924),(73,616562149463653342114793136181),(76,136905305170045),(77,1085494517682479280),(80,1026930677478531177),(81,136353804779609),(82,1121520016568582240),(83,1474612),(84,1008886589873487937),(86,138555110064240),(88,7969952822025367494789),(90,116560313417877),(91,1071984270166769830),(93,1787965338030366724),(95,136902083354676),(96,75264487721592524591407168),(100,1117024662406365289),(102,3247018808627060711455),(103,103366625961301252696891399),(104,212945636025492529259076435972),(105,123158188236896),(107,68010010372119423368839315),(108,8043730788922128744582),(111,70125999540869394259697826),(113,257522056795314166893839269893),(114,136905304809584),(115,37782178760160352359677974),(121,72845455265533977341075592),(123,2509127874526997281968814924411075566051696662),(124,2150128559605231334346751075393563),(126,4503148070659668846165739286274198),(128,1932108017655521353),(130,37782178728632404578320392),(134,76473745614127877691277376),(137,72544293960501566989910176),(138,1121528811319328840),(141,170979963879432),(142,596758434119235757447298023598),(146,8486529217774857560160),(149,4464643547774050369544),(152,436897546057981983),(156,138555176222785),(165,8892199942722308776081),(169,262470492037476332793527459884),(170,1693419987324829749),(171,1035953272043544681),(172,1013428127148531847),(173,8892362091552025682056),(174,139103590490275),(176,623997043918618371249631985827),(177,1697923585811079200),(181,1315106069726666756),(184,136905304703040),(186,72846488539945769561882798),(187,810742502202318980),(192,1324087980348203017),(194,72846340893922941464002696),(197,1040457422433755271),(199,136895640821825),(200,8855450585157538005193),(201,1035923583082487942),(206,1531332182986629202),(216,421970740409485156754903997205410333556758),(218,596757224935098662196595654792),(219,1085494519158989007),(220,8412616123651780976745),(221,8302007728900069138591),(222,9076883578784056991945),(223,8302007728900270465183),(225,102266259734690),(228,124809201172684),(231,1207024624592855044),(232,69218862422775455957721223),(233,1085497268072390820),(234,1000348643310819624366475952157),(235,139102583791737),(237,1135037413527748797),(238,71939646596775861007605961),(241,64685353525513138028863541),(242,8620910540316193182620555850170415),(243,1080990367828877417),(245,131954348261448),(247,139095402348572),(248,123708011634809),(249,217903744076384856869003640854),(251,170427993604127),(258,9335088452920212553830),(259,869296994543542434),(261,9335137994714264248482),(262,8892393620597372477615),(263,139103321096220),(265,8191322758108935544991),(271,562980193548099613),(272,8377397772434656832414255625306134),(273,98966516703367),(278,1396180759832092691),(279,139102583947432),(280,20942606168314005704460260651860771315353106496140143480602628),(282,71335183677961896652873934),(286,169328817643556),(289,287220224957082514802155429900),(290,3514653),(292,37782178881774034973245469),(296,8376907544552654404374835960995895),(301,136902151159862),(302,136903560536150),(303,1139547059529613432),(304,1008886589873487997),(305,8080646798915438805127),(306,1013429777221664936),(308,123709354000552),(317,28413003779746914973777942),(318,5132046388157991857502107972534434),(319,11437512783995016241174),(320,9335137994714465665188),(322,1270082716897075218),(323,139103724937379),(325,131951194325124),(327,1134992876326363169),(328,8302007728900203356305),(330,1116972980930379901),(333,1387155418836852789),(343,58337681351883070110957725),(345,76473044552275886439604329),(346,71938724074897649618436255),(349,9298172440177586831484),(351,1139514621721690274),(355,139102516789416),(356,136902150684724),(363,9334921798841399500947),(364,76472491149954224238117023),(366,532369531816799009435353890975),(367,1139547059461750880),(368,1139523968308584512),(370,1044961022799651021),(371,1040457422299799716),(372,139103590449315),(377,136902150586440),(379,1491011),(380,30225949719762040749342724),(381,262474421489161483201370275844),(382,32039670540121858879045636),(383,1022570210552941657016003649558),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(392,8855337961076086874140),(398,70125667467949770584432773),(400,7969952822025367224453),(401,1787969188669833225),(402,1031444175731146949),(403,1117016416941883512),(405,1026937276964864197),(406,954875284611965060),(407,1026932878649892996),(408,1026937276696404100),(409,1026937276964839556),(411,512564606734553706001419346056),(416,4464503911994198581277),(418,125908377215139),(421,70125667467950870096281735),(424,1135033563357323369),(426,1135043455338201220),(427,139102516789344),(429,1035942826683719814),(430,1035945575865442438),(432,1139547059462455416),(436,4706086068968265568331064403099785),(437,99438502590357785602179142),(444,1139536064413335652),(445,1261024939570503688),(455,11363577191111229612061),(457,923326993851793540),(458,1013428127954034847),(459,932334193106534532),(461,986377388634980484),(462,4888630234908171157741309091389609),(464,4280036471257237463071),(465,14905446626656480772125),(468,9887945740058032709636),(469,1013402285940146206),(471,8560262142083443753095),(474,8597223186422148497492),(476,138554371768461),(478,9076811514592278274183),(479,1085497268139319472),(482,1026935627428962436),(488,138552828133497),(494,139103321989303),(496,34155991723237509718786065),(507,1085493418036633776),(522,563009330606391325),(525,1261056279074840593),(526,186922882998340),(530,869291495843684413),(536,391859900986613813),(537,99136381775375726545518600),(538,522469239660650518),(539,12617996333166656798742),(543,8892375605649576943782),(545,1265575270992486450),(546,10330573038178678259729),(547,8892344072205310886047),(549,999917878962077846),(551,1013430327178821792),(552,1013428127551529110),(555,563003285574426679),(556,136902083084340),(557,9150598488138068787264),(559,9335137996364336988305),(570,299617156656059776273589116966),(583,1085487370991116421),(584,107598382910852910686052425),(587,626473226634521940825541714082),(588,15385147559110341443610),(590,1693419988264484949),(591,1261074421821653000),(593,626470506182461403437137985705),(594,3514711),(611,76473265962750964663812252),(614,1135026966690889849),(615,14610298741271156064322),(616,11363577191111095369757),(620,8301899612812734611484),(625,36574359943366671304228886),(631,123160269275294),(639,7261711771709979369254528056352851),(646,131956026753228),(647,841834289289515618814126604325),(648,1008892084880941089),(650,12618104422856315822099),(651,31435797993673398306619428),(657,4464643547774050369558),(658,1531287650886656019),(661,1139547060267057180),(662,1387177408264028189),(665,117660697174102),(667,1261056279074758663),(669,36574359997423612070199313),(671,138555176222816),(672,1121528813736173783),(674,76473450452703651844030626),(675,2150098844510337046311130433110020),(677,287221736446420953760455196701),(679,522465391235301398),(682,8892393620598513016977),(686,1121528813467656393),(689,8302007728900068868255),(700,8486403093895547002934),(708,124825354434388248360312836),(710,126456723021926),(711,15385039467770274086965),(712,13023923781979934785589),(716,881448370989392170525762625604),(726,1002816059875486802742230532102),(727,954873083440439365),(731,108203214796074095909396553),(733,1085494517279514710),(739,131957436235950),(741,131407076245678),(746,8892402627796626940069),(750,1396180210076278806),(752,8681893885409724608926462415396886),(753,76472860093845647872565441),(755,3247018800380589105181),(757,981897982156275784),(765,76473450461726245268234402),(772,8302016732800520552512),(774,11275305047),(780,169876694155272),(789,16913268857),(798,287233222201082117352451506198),(804,7637681711578803675270),(806,76473450452711899523522708),(808,8892402623947866505385),(809,16644964449),(814,1121519466879647809),(820,1121528813467656361),(824,8191210140077751648279),(840,1134986279256662025),(842,138546787311701),(844,1139537714687090857),(849,1751936540138848260),(850,136352394838070),(851,1769950938648330244),(852,1787965337157812228),(853,228704324419592),(854,1751958533056086060),(855,1823994134176776196),(856,13872496536165005320245),(859,262470492037476332793191841836),(860,3547445),(865,1121531563320451273),(866,1117002668415320073),(867,35062095778621275825766431),(871,3514649),(872,3547417),(876,3416349),(878,138555109081185),(879,3547421),(880,3514655),(882,841834289473933518305583767558),(883,9335034403677772824780),(885,12953510009),(889,1013423178742210624),(890,812120101421584147896101642248),(891,1783483730447679532),(893,1819512527466643500),(894,3088693),(898,3449141),(903,3449143),(906,3547447),(907,3800421139085892444213),(908,14362288214),(909,9335137995816192082120),(910,1013427574439641174),(911,876598),(915,93098061459272188503171076),(916,1387175209710575669),(918,3481929),(919,8043748802220925706402),(920,1139534415144861780),(921,80273342496881),(922,1026900988382969956),(925,3449173),(927,3514709),(931,139101174472756),(934,8892375592454497632431),(935,84931503408416281153953814),(938,864771401797632064),(940,1134987379439861884),(941,8892362086054467592393),(943,3481957),(944,2924825),(945,6896712546726327632027383126106167),(946,3383655),(947,84931503408420131189481494),(948,3481959),(951,138552828133500),(953,963850593599782998),(954,124826092412252981700476978),(955,819735405523927094),(956,16711688244),(957,1008886589873487968),(961,1387164214124494853),(965,138555176222784),(967,3416445),(968,1117012568181407864),(971,3383679),(972,9335137999664684245200),(977,139103255052384),(979,36573252940545723184971798),(982,3088695),(983,1008912430745255990),(993,869283245211238428),(996,596757225119624645330263621791),(999,37782178728632404578279432),(1000,9076798003793396162710),(1001,36574359997418665274507272),(1006,8892393620597372477639),(1010,819742003734659205),(1012,4280036474006352093237),(1015,1139528367697559616),(1016,1040445326731427912),(1025,436895897662758920),(1027,12101532540045925842961),(1033,36574359943366671774162994),(1034,72846082639502610793832584),(1035,76473450452716846520475810),(1036,15384980920974782726197),(1038,3247018816873397919775),(1040,4706086069875033720009534223843460),(1041,981900731069595794),(1042,102770058384058825925165109),(1045,76473745654667421163258044),(1046,70126220933327874010955926),(1049,1261061227682201622),(1050,1139516265283977244),(1051,9187455935386055524416),(1052,9335137996365947699364),(1060,574473699433001609407595872390),(1068,1697905443734986788),(1074,70126147096801536703266948),(1080,16107700345),(1083,1139534414608957608),(1101,1080989268317249641),(1109,9335137994716411928752),(1113,7932955736241568268438),(1115,170427993727007),(1120,1121518367436087494),(1121,864791189852258327),(1122,9298185943824139755625),(1123,586853704731496090487578239174),(1126,841831266974917040995550937092),(1127,136353669718105),(1129,1116972980930379896),(1131,396363501016449046),(1138,131953610137654),(1162,4624924244112600568747583270477956),(1172,139103322095784),(1178,16913006713),(1180,1139534414205222940),(1185,3416421),(1186,1387155418501275701),(1187,3383639),(1188,3383607),(1189,35666558584841950558683158),(1190,30225580658762184805892100),(1191,4280036472357084651573),(1192,16913399929),(1195,12617996333166656643094),(1196,11437512784544503603222),(1197,136904230830144),(1198,131955757334593),(1199,6936791021115222950025),(1202,299617157098853705930307272735),(1203,8744711522236567945300),(1204,136904230830134),(1205,9297884160865784561694),(1206,869299742987010207),(1208,131956429291616),(1209,9150310206077084893214),(1210,2531613),(1212,887257510808125448),(1214,3416405),(1215,287227781813447340497083539468),(1216,1026940575633997924),(1218,131955623403604),(1219,106389051204313616998465563),(1220,1387155418165714980),(1222,3416373),(1224,2793781),(1226,139102583783488),(1227,257522057164262568514707554340),(1228,131956428709984),(1229,954873081829687305),(1231,136355548954689),(1232,12544308436063486509107),(1233,16980295843),(1234,9076811512392852299977),(1235,16107700392),(1236,123158188204128),(1240,9335137996364538290345),(1242,1387155418031472676),(1244,1085498367650930864),(1246,981901280825409620),(1247,8560320698775009566884),(1249,4280040988602571948054),(1251,136352864346197),(1257,11437512784544503603238),(1259,8892393607403165769904),(1260,1531272257522516021),(1261,8412616123095850721344),(1262,8486484173537817460935),(1263,1013428127551529120),(1265,136904768676053),(1266,12953509940),(1267,76171219038349435975893196),(1269,100067437764742),(1270,11437512780696078565398),(1273,3514697),(1274,12544240882069076066377),(1279,1112516666678870180),(1280,119860593524904),(1281,1139534414608859200),(1283,4353827948402789580831),(1284,396347007335399455),(1285,229254080667716),(1286,92368641007625),(1287,6198817625889736925216),(1290,136347495702615),(1291,1040437078246555702),(1293,12886278241),(1294,1589819052677922821),(1295,1540287703248609311),(1296,138553498476640),(1297,841883855432596266546639781920),(1298,138555109081201),(1300,8523409190731657134287),(1301,9076811514592278274246),(1304,1387175209375014948),(1305,68009752068149049088393352),(1307,6896712546726327632027383126130720),(1309,8892344072205848141984),(1310,1040449725718405270),(1312,1139548160853319868),(1314,138552693170260),(1315,138551887863880),(1316,138550679904310),(1318,36573252918026624395632669),(1319,136352327770232),(1320,8892402627797768069296),(1321,9335137994714801275044),(1322,999917878961578119),(1323,999917878962077875),(1325,139104060145787),(1328,16912769145),(1332,1139516821281816738),(1336,396363501016449032),(1337,12886237309),(1338,1787965339640979460),(1339,864771401797632121),(1340,9150589481488032718968),(1341,981897982156210240),(1343,11437512784544503603231),(1344,30830043577577798159613956),(1346,153940822065174),(1347,9150553421901131186296),(1348,1040453574143418569),(1354,107598678076773038438522948),(1355,5132046386947922168615372374401169),(1356,8781695141208057897161),(1357,72846340826363998915141768),(1358,108312969494662),(1360,1121522215793909961),(1361,1121531562716569813),(1363,72845418376549429549342860),(1365,70126110225840185393356998),(1366,10939760727),(1367,614083549412826601206813065336),(1368,16644571233),(1369,8892199942722308792465),(1371,1139543212379906212),(1374,9150670547930928717944),(1375,125357748953220),(1377,139104060145851),(1378,421967749342159459622661963987299036446724),(1384,16107700321),(1385,1085473625552068770),(1387,12886237305),(1389,16913399905),(1392,8560262142083443769477),(1393,138551350796352),(1394,574473094970082798742581878982),(1396,972894630655205523),(1398,72845455265533977341075596),(1400,136352864411737),(1401,11437512786193771020319),(1402,1067478469435760772),(1404,8486529194685113376822),(1405,1531279404549447685),(1406,1116972980930379873),(1408,1121514519011033236),(1409,8302007724501753921695),(1410,16912810097),(1411,1035950524204638342),(1413,16912810105),(1414,16644374593),(1415,12886278269),(1416,9187564039927510933664),(1417,16912810049),(1418,136347764326487),(1421,15033761913),(1422,1531289302033170517),(1423,1035937876733272169),(1425,15033761905),(1428,16107962433),(1429,569520428339955512702639071392),(1431,1531279404549447753),(1434,10810269458237556883522),(1436,1008926177124515936),(1437,1040457421158686757),(1438,8892393620598513279152),(1439,186923755413577),(1440,1531279405153427529),(1441,136902083084342),(1442,1076479072627450006),(1443,1139534415414280360),(1444,13872496543862660603957),(1447,999917878961954963),(1448,436895897662758934),(1451,136905372655817),(1453,138553499181212),(1454,8560320698774204096645),(1456,13872496543862660726837),(1461,68009715161149554038136982),(1463,36574359997418665274507286),(1464,76473450466229844895604905),(1466,9335137996365679403184),(1467,8449581680390569533588),(1472,9076770979996205965462),(1473,302093037177397441584142131250),(1474,138555109671032),(1476,186923486978116),(1478,60453006406309093827084360),(1484,76471679389618445088997536),(1485,136904768684247),(1486,2393557084698662332589892580884502),(1487,136904768676041),(1488,136904768757975),(1489,9335137996365948010660),(1491,116561655693401),(1492,136353669652553),(1495,1387177408733831221),(1499,8892393620597372362921),(1500,4464580488581496610866),(1503,1031442526463664276),(1506,1261056276121657352),(1509,1121531562716569801),(1512,131957302001805),(1514,1022421581635739802),(1515,1396163717401862197),(1516,1540279456911474719),(1522,626461740326296295194405707876),(1523,954875284611965077),(1524,9334921800490532733085),(1528,1085497268072390852),(1530,1396163717603188789),(1532,1135026966690889852),(1535,9335137996365947764900),(1538,8892393616748611764393),(1540,1085469776657326242),(1544,7121262956101197283358),(1556,138555109081153),(1559,1117016416471720056),(1560,9150670551779219054712),(1566,12581062299975925776413),(1568,623994323909329222978881552548),(1571,1139547060267761784),(1573,8597119579990615269518),(1578,136352327729265),(1581,138554573062240),(1586,136354475253880),(1590,16107700349),(1591,15033958525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc45080cb0a9d 0x20c13781270a82 0x24c08680c11622 0x9dc2c280470c3a) (w 0x20e026802f0916 0x9dc44f84f3031d 0x18dc2c28bca8127 0xbc041809311da)) (q (w 0x16543ee88148107 0x1e54074866300aa 0x14b438386b90d9e 0x230c53d82250556) (w 0x1a04450887f0f9a 0x12dc25380a70c2e 0xfd413a84b3024e 0x9dc32780991622))) (q (q (w 0x20c5d0848b04de 0x294023802f0b0a 0x28aa023c4f30106 0x283437a40838c6e) (w 0x1ab403d40938f4a 0x5f42d7830f0e0e 0xaa40f9863d0202 0x100434a8615053e)) (q (w 0x215c426822f03c6 0xcec065822506be 0x195437b407b909e 0x1c543b2877503ca) (w 0x1d0439b873d14ea 0x265c4fa816702d2 0x211c282854d0b5e 0xd7c5d3862910ae)))) (q (q (q (w 0x266426861d044a 0x1d94396823113e9 0x1b2c36486cd12fa 0xbf2052c54d0a0a) (w 0xdb41b8833907b6 0x1cac4be8b408183 0x3b404c80c70182 0x2e9c3148857014a)) (q (w 0x1414112851702d2 0x1534426835f0b5e 0x16b40f283a28133 0x29c05e8225128a) (w 0x1d94136827304b6 0x1cf438a86d10d72 0x2d4402b87410e6e 0x21342d78803167e))) (q (q (w 0x18a41af8857108e 0x11cc00c88550a9a 0x15e09b85cd022a 0xa6419a8ab30125) (w 0x1cb4276823f1182 0x1b2c36680e1131a 0x3ac0038005058a 0x2e0405c89151296)) (q (w 0x210c30d8225058e 0x9cc1648473026e 0x102c23e87c704da 0x1ac42786370986) (w 0x217c428862906be 0x6442a854d0a16 0x25b2049c5cd022a 0x59410e8ab300e6))))) (q (q (q (q (w 0x4c40488a0d0fce 0x96c05382250132 0x1534402826d04e6 0xd7c2d7801910aa) (w 0x173408a884d08d2 0x24c02b87c7057a 0x29a02bc85f10a2 0xadc09b8121141e)) (q (w 0x7fc3e3846905e2 0x1284426882b03fa 0xb1c2e5849b0962 0x210c1d683c71402) (w 0x167c10585db0ba6 0x15c429857304da 0xd7c00c880510be 0x19fc42885cd022a))) (q (q (w 0x28ec500405790a2 0x22dc3f383ab0376 0x214c1868a0b0e1a 0x2e9c24085410952) (w 0xd7c25a884d045e 0xb8c02b85cd022a 0x9cc053826d1086 0xfec50683708123)) (q (w 0x22dc3f381bf07ae 0xc34505870d0e56 0x12042a088530a9a 0x215420c846f00f6) (w 0x15c2e681150032 0x9cc053826d1086 0x12cc2238a008127 0xb8c3f383ab094e)))) (q (q (q (w 0x12ac51d82648133 0x287c3e3884f029a 0x1c4c4c684a50a5a 0x121c04c88b70e1a) (w 0x24442f8093109a 0x9cc42180a7044a 0x45400c885504da 0x1f3a02bc0570b9a)) (q (w 0x1f1c42f87a5141a 0x12dc13484b507d2 0x13a413440918a02 0x1ec11284870122) (w 0x9cc4218465014e 0x6442a842f04da 0x2cac460407b8292 0x3da048c4810032))) (q (q (w 0x112c2248a010172 0x18dc240861d0106 0xd6a041c273014e 0x2e9c04189dd077a) (w 0x139c0dd8091109a 0x213c31b8481037e 0x52400c835f00f6 0x216c4948b0480f7)) (q (w 0x5242458b0300ae 0x269203dc07b1096 0x2c12041c6370816 0x24602b885b096a) (w 0xf8c1a3819d0701 0x3ac0748ba700aa 0x13943d284ff025a 0x1b3c5a3884d0522)))))) (q (q (q (q (q (w 0x1c44389897d0ed2 0x29fc30e85490e1a 0xb4c164864b0186 0x210c31b84810952) (w 0x1f9c42f83dd045e 0x18a4048884d00f6 0x216c00c88550b6a 0x15c42d867d00ae)) (q (w 0x15e02b885b1646 0x1ee18a81690a2d 0x2592048c05b01d9 0x19ec30640938c4e) (w 0x26602b885d109e 0x15c42e89291615 0x21743108522814b 0x12d458540c180ae))) (q (q (w 0x15c42e80c1109a 0x28ec22880b9024e 0x30604c847f014a 0x2b841c38a5500cd) (w 0x13941a380c10a92 0x26423f80a50522 0x143c4da409987ea 0x1e2435c85ef0bda)) (q (w 0x282052c78112fa 0x29a050cb1f036e 0x15c58740af815e 0x30425a885e8183) (w 0x2e045a340c1909a 0x3de31b84810952 0x2ec08786c10751 0x51c33687e70532)))) (q (q (q (w 0x1e9402d85950396 0x106c07580f10922 0x1cf436886df0ebe 0x1f1c4cb89f50e82) (w 0x2e9c02b8845108e 0x6442a85050832 0xffc2ff884b061a 0x28ec5a340bb824e)) (q (w 0x12a425e80bb021b 0x18dc240864b0a92 0x235a05dc54110a6 0x3dc05c810d024e) (w 0x1504429830d0176 0x12a42408057134e 0x30420c8ba71096 0x2ec2ae89a68177))) (q (q (w 0x15c4228b1300ae 0x213c0358b128177 0x2ee05d8057108a 0xc945f840c1961a) (w 0x2c7c0508be50b3e 0x11143a78559007a 0x1f1c3d280c305a6 0x5340a783ab08ee)) (q (w 0x264421810d1096 0x217c42d83dd0952 0x304422867b0d06 0x1d8a01ec0bb10ba) (w 0x1b444be83bb10ae 0x28432387890f02 0xf74421860f1096 0x211442d84b910ee))))) (q (q (q (q (w 0x115431086870d06 0xf423c884d08fe 0x1ac42780bb10ba 0x2ec42e867b10be) (w 0x286a04ccb1b007b 0x214404c885d00ae 0x934053403d807a 0x26611d80b280af)) (q (w 0x29a050c24b014d 0x257c05340b384e2 0x30613380a68177 0x5da07bc16f014d) (w 0xafc053410d8476 0x2c605880a6825f 0x2d20a1c23b10c9 0x8ec5c640b58476))) (q (q (w 0x5a65ae80a682bf 0x98a053cae9014d 0x8ec111416f8476 0x5de11d836882e7) (w 0x1e0a0bcc23b1041 0x26d20c1c3151342 0x7c00e84210be2 0x23ec00c88f2831b)) (q (w 0x67602e8bc4831f 0x64208dc11b04b1 0xa6402b419187c6 0x17a0d2c66302ca) (w 0x45c153803700fa 0xde3c1823f01d2 0x17e05689511449 0x217c3678a851029)))) (q (q (q (w 0x1f8c45b81290e26 0x1f6524867b1002 0x1f843ff821f127d 0x217203ec07d112a) (w 0x2b60748055102a 0x146208bc7130d9e 0x1e3c4a18613034a 0x114405c8116834b)) (q (w 0x126208bc12908fe 0x5f407c86b709b6 0x95c0fb85f10456 0x6942ce859b022e) (w 0x1f452b83bb05ee 0x269430f842d0612 0x1cbc272840b0172 0x12dc3f0893308fe))) (q (q (w 0x27c5df89250a0a 0xb4c25a893f0c9e 0x225422880d50ffe 0x35c25380150106) (w 0x2b207cc0130966 0x1cbc23f80f90d96 0x12dc3f081290172 0x20c22880d50ffe)) (q (w 0x4c25984a7002a 0x3e610c8c04815b 0x76c07c81510a01 0x295c40a80650176) (w 0x139405c80d500fa 0x12dc397808307c6 0x114404f8bbf08fe 0x4c06b84a7002a))))))) (q (q (q (q (q (q (w 0x2b458584b50966 0x19ec495407d896a 0x20c25a807d125a 0x129c00a847f1452) (w 0x20c02f840b0966 0x12cc25384b5002a 0xe0452a864880fb 0x7ac456409f8856)) (q (w 0x1434041805e815b 0x17e25984a7096a 0x11440a8b0b10b9 0x157403e84b501c2) (w 0x11fc1a3845100be 0x11620589a50c7e 0x102c04f8321072d 0x12d45304083868e))) (q (q (w 0x139402281590106 0x17c23f807d07ea 0x1140ac80831076 0x15741fa807d08fe) (w 0xc9a022c4e500be 0x17c2ae8045099a 0x11625a84a70966 0x17e3fa84710839)) (q (w 0x1f625484b90e5d 0x15a041c1d7031d 0xa041d8860117ce 0x15e3a38a410a8a) (w 0x20044868395112d 0x265204fc8fd1236 0xf7444f87ed072a 0x2ec25a88868177)))) (q (q (q (w 0x18fc5c083568177 0xaca06bc0dd0816 0x17410987d306a6 0xd5c3db84ed0266) (w 0x245c2618ab30fb2 0x237406b84550d06 0x279416c840b0c22 0x1fe4477888b14d2)) (q (w 0x2ec41388ff1146 0x217a04fc621013e 0x7c448d40bb84d6 0x27c03588971162) (w 0x35e0148694813f 0x22c405dc0bb112d 0x21441ee884281c3 0x12e4254850c81f3))) (q (q (w 0xbd410c88e4822f 0xf744068c1114d2 0x3e607080f90f5e 0x844604823305b9) (w 0xcac19b807682a3 0x66425c8a030eaa 0x29044598049032a 0x8cc14480ff016a)) (q (w 0x3040e180fd0cb2 0x139c06e811f0246 0x12640887ef02a2 0x285c0cd811d1361) (w 0x1de2d3887f1166 0x181c22983cd1405 0x21c40a8804900ee 0x139c091863f1022))))) (q (q (q (q (w 0x228c43f87ef01ba 0x1263f6841901c2 0x2dd445384a31149 0x15242a9855902a2) (w 0x17429d812b115a 0x12409381470f56 0x228c408860f0c42 0x21fc20c80e10fde)) (q (w 0x126422889d0fda 0x22cc0c9819b0639 0x182406c834d0c0e 0x1f44225844d060a) (w 0x11fc0ac8451169e 0x139c31f80dd0092 0x1fb443f87ef1146 0x106407080f91022))) (q (q (w 0xb3416a82d1013e 0x127a024c2c503c2 0x61453d40778172 0x3aa04fc8110e5e) (w 0x25f441240d98886 0x147a06ec61d131a 0x38618d85a10aea 0x10b401681d90219)) (q (w 0x17dc2fc89ff0a3e 0x15d42478388805b 0x3f612e88a081f3 0xa8c152871d0fad) (w 0x47634688fe81ff 0x54612e85331215 0x242a0acc06b0e31 0x6560ac819380d6)))) (q (q (q (w 0x24620ccc6531231 0x167c11a419b8dba 0x26fa0d2c4c90392 0x1b720d7c5750342) (w 0x45406941b38d86 0xd7c0d989191236 0x17dc31583f50b9a 0x2ddc0128067035e)) (q (w 0xf940d2840d095a 0xdfc1d683f507f2 0x34e2ba831f070a 0x15d425f84ad0349) (w 0x12d43d141158eb6 0x6ce3428a21035f 0x540cf83cb0bb1 0x9c0ec8099021a))) (q (q (w 0x17e44ff851f16ee 0xfd42ba831f0bee 0x6ee0ad84b3094e 0x53c5bb802500cd) (w 0x2c1c1ce850102ee 0x56c1fa8575063e 0x9c00a8302829f 0xd1428482e7037a)) (q (w 0x9c0a78934804f 0x12cc34281af0376 0x34c0d9815b094e 0x940bb8b76804f) (w 0x2882012c31f00c6 0x1a140138045022a 0x15d44f1819a804f 0x9c0228115008a)))))) (q (q (q (q (q (w 0x4340cf8650822b 0x945ad83cb0baa 0xc7c424835d06ee 0x43608a80d30aea) (w 0x4341a4832718c9 0x1ac01380d3127e 0x43608a80271216 0x24fc5ad814f149d)) (q (w 0x4341738a5306ba 0x45401380d3063e 0x11c01686c2804f 0xb62ba831f06be) (w 0xf2c016879916b5 0x64424835d06ee 0xc7c0698115004e 0x56c26440278aea))) (q (q (w 0x5e4301806101c2 0x5cc0b78b770c9a 0x15d418f8027000a 0xc141f281d0800b) (w 0xd1420788230286 0xd2a013c575063e 0x19a016c01107ca 0xdfc4df83f90342)) (q (w 0x2ac1818307070a 0xb41a2802716ee 0x15d400284c1095e 0x9407c4027863e) (w 0xc7c00284af004e 0x5a41cb40058aea 0x12bc3018823005a 0xd1405784c116ee)))) (q (q (q (w 0xc7c00280a70aea 0xdfc1fa81a4804b 0xd141818393072e 0xc7c00280a70aea) (w 0xfbc1d74025804a 0x180c0584027805a 0x9c012402d82d2 0x15d4002802d063e)) (q (w 0x129c315819a804b 0x17dc3258025095a 0x285448540278aea 0x9c05089be805b) (w 0x14012840d16ee 0x121431540058aea 0x1423d8159000a 0x9e06580e6804b))) (q (q (w 0x2462050c59f0c55 0x944858485142a 0x16002848908f6 0x9a053c20d025d) (w 0x1f82013c1370556 0x130c36e40ab896e 0x2c634080d6815f 0x5ac201830b1669)) (q (w 0x216420f841d0042 0x2562069c78112fa 0x2a8201fc9d3007e 0xeec28640e188fe) (w 0x39e25c84a90dca 0x3e635886fd1461 0x1e2409487150361 0x1ac407c80931026))))) (q (q (q (q (w 0x14ca086c2250186 0x13e422441158052 0x4be33685f50bfe 0x341c081a900cd) (w 0x231c14880170666 0x11fc2f183e3068e 0x1c3f24143808a 0x22dc02f87fe800f)) (q (w 0x1b2c364897d1292 0xe1c184805501d2 0x17e059857d06fe 0x19c1c0851b070d) (w 0x50c00680e100be 0x2e40938007002e 0x11444ef8291037e 0x12e42f1834707c6))) (q (q (w 0x1e23f8045049e 0xd1c4ef82f1025d 0x178a003c00708fe 0x542003c0070972) (w 0xf2003c00700d6 0x1e4293400d84ee 0x8c01581a1097a 0x85c04a8a331896)) (q (w 0x14aa00bc3e9010e 0x39a02fca090252 0x67403786cb12fa 0x89425e87e10266) (w 0x19e30e89330c62 0x25cc00b87bf11d2 0x17c3ff82e309e6 0x93c04088fb138e)))) (q (q (q (w 0x125a03cc007096a 0xf9c2cf808b8116 0x3441d808100f2 0x344924079849e) (w 0x27ac5cc407980f2 0x14f42a1896d0b8a 0x23c0c585650d32 0xd4c02f87ff12e6)) (q (w 0x24ac4e385090c76 0x3412f883b124a 0x13cc1278079031e 0x1e625a800705c6) (w 0x20b42ab80b907c1 0x69c0cb893b0f7e 0x1efa047c219042e 0xf1c011855707c2))) (q (q (w 0x2e454381191276 0xd4c416843f016e 0x386505870c812b 0x2d40194119861a) (w 0x14c4698bd1097a 0x17fc30184130cda 0x114c2b581a90346 0x25640bd80b9012a)) (q (w 0x29a417a82c504aa 0xe44285832b044a 0x13cc4b981190c5a 0xd4c047863b05c6) (w 0xc3401e883b0ffe 0x23a447d89c709ca 0x1e425a825f000e 0x61c16d82b48067)))))))) (q (q (q (q (q (q (q (w 0xd4c04780330b8a 0xc3412f84e5138e 0x12d447d803d0ffe 0xce00388e900f2) (w 0x2dac09080d50205 0x2fa41588a690112 0x14e272839905ea 0x86410b80670f7d)) (q (w 0x25cc4e3825f00a6 0x20ec3ff82e309e6 0x23a425a88fb007a 0x226019892b000e) (w 0x19c1ea80870f7d 0xcc49585c709f6 0x256405c844b05b6 0x1ffc3168089058a))) (q (q (w 0x1c47489c70232 0x97c272807911f6 0x17343504067896a 0x23e171865f09e6) (w 0xcd402a836b06d9 0x161c03385b50356 0x29d43d0808f1276 0xbb412a895902f6)) (q (w 0x1ec0b28089058a 0x24ac282854d0a2e 0xbdc31681190066 0x271c2858225049e) (w 0x12d447d803d061a 0x17c00388e900f2 0x12d400388fb138e 0xbc4254033801a)))) (q (q (q (w 0x2ee43c18546805f 0x2f425e88f50faa 0x1ae423b824f05ee 0x12d40f285050082) (w 0x1d943c287890e2a 0x189c2ac8b490efe 0x2612020c2250066 0x256416280530432)) (q (w 0x1c5425a881f0082 0x189c2ac8b490f12 0xcc0eb81490066 0xbbc0898ac28083) (w 0xe440298219040e 0x1a0c1da405f8292 0x25640bd80b9105a 0xd4c02f82c508ea))) (q (q (w 0x11dc02088f30106 0x1e2438a850b103e 0xcc31385591692 0x20425a87f509d2) (w 0x22dc0198641049e 0x15645a487890e2a 0x23e2020c0330c4e 0x156c0b288f3156e)) (q (w 0x1f540868a4d0aa6 0x189c171865f097a 0x23d401984770c22 0x17e25a804111e2) (w 0x82c2ed85770101 0x197c47c896707ce 0x202033c8f1103e 0x83a00bc149002e))))) (q (q (q (q (w 0x5c4cd87b3178a 0x2d243c486d10c82 0x17c3fa80670ab6 0x1c127804111e2) (w 0x11dc3138641096a 0x6743dc40418066 0x14dc27980e703de 0x1e04368897d002e)) (q (w 0x17342ad849d0f12 0x190425a8007049e 0xcc23b86110c4e 0x2cec4c4405f8082) (w 0x26345f281e70612 0x4cc36587d314e2 0x1f7c3de805d178a 0x184431384b5000e))) (q (q (w 0x142c020803308ee 0x167c045808080cf 0x5c033407987ce 0x93c25e805f00f2) (w 0xcc32084b5000e 0x2419682e880bf 0x1a0c03c87fc80cf 0x19c320824f00be)) (q (w 0xcc0038391096a 0x19e1f38b7080bf 0x1ee3c0830d1415 0x25f403d891f0ec5) (w 0x12743c487810da2 0x17c23b86110c4e 0x10601980410776 0x226c0dc85bf14a1)))) (q (q (q (w 0x104041c54902ae 0x106019800700be 0x282409484bd0621 0x156c5f2808300ce) (w 0x12d400385490ab2 0x17e020803308ee 0x434049812903dd 0x13cc23b804100be)) (q (w 0x184431382e30cbe 0x1c49c80418066 0xc4c0a9803e80bf 0x100c00b88df119a) (w 0x107420f87b10042 0xeec12782f70266 0x89440981c70c82 0x25f43c4871501f2))) (q (q (w 0x4343f9849d0f02 0x184431388e308e2 0x12d446c865f05c6 0x17c02080070066) (w 0x2f4466894c802f 0x1f4c2718039031a 0x71c35c897d002e 0x204c07c87890f02)) (q (w 0x89412782f7093a 0x238c30886270776 0x10446c803308e2 0x14a00bc4b5000e) (w 0x1a642a1896d13d6 0x18ec3f885090316 0x52403c81e70192 0x20c2a4881b0c82)))))) (q (q (q (q (q (w 0xfc25e815e807f 0xa408a8471002e 0x12d4019804111b2 0x2e8200bc007049e) (w 0x1a0c05640338a92 0x236c01988e905c6 0x17aa01fc0070052 0x20410c8b750952)) (q (w 0xa446d8033007e 0x23642a48017049e 0x45a014c007096a 0x12a44c04033802e) (w 0xf410c8b750ab2 0x128c00b85490052 0xf410c8b75000e 0x2dd410280330a92))) (q (q (w 0x152400b80330432 0x12d4014803d0aa6 0xa40068c468053 0x12d412f4029802e) (w 0x3400b8c46807f 0x14e3208ba88083 0x14e029847111b1 0x1cd202fc4a91379)) (q (w 0x44184830d0502 0x10742f5800b002a 0x262414c81650952 0x1ae400b8007128a) (w 0x191c3c0897d0f12 0x10401486110c4e 0x1c02984b900be 0xcc25a8041002e)))) (q (q (q (w 0x5e059803c800f 0x1340ca4007800e 0xce25a87ee8053 0x12f420e8c3d0fad) (w 0xde403588ed061a 0x8940038033096a 0x11bc39840298052 0xf4014c06b0052)) (q (w 0x21c1f580228067 0x1062b481dc8047 0x124202fc0c10079 0x31c35140678a9a) (w 0x17f43364079817a 0x2062cf85730a42 0x15cc2bf803311b5 0x106c2aa87b48067))) (q (q (w 0x3fc4a287070d9e 0x12d4476804d08de 0xf402380290b3e 0xa600380331142) (w 0x2224019c26f0079 0x257407e811d0052 0x362014c25d1142 0x1a408740478c3a)) (q (w 0x22606e878080d3 0x2372045c0f70079 0xf2012c8ef004a 0xd5c477404d809a) (w 0x19c43d3408f893a 0x13ac3db81330942 0x2edc2388b3907f2 0x23742cf802507ee))))) (q (q (q (q (w 0x15242a98851024a 0x17042e18911011e 0x7f40ff86270f46 0x1fe44c6878103ea) (w 0x1ca43808949116e 0x1d1c14c82bd0fb2 0x13ac59c40259116 0x12b4397408f89da)) (q (w 0x8242e54095897e 0x1442059c5d10bb6 0x4d43f040b5827a 0x29fc3d68b488183) (w 0x39e1fd85d88193 0xa5207bc6850ef5 0xcc207fc28b0a82 0x40e00c854102c2))) (q (q (w 0x160c059c3910165 0x11419983b307ea 0xc04217828b0b76 0x15041aa410d807a) (w 0xc04145810d02ba 0x2e8c07f8758821b 0x3fe54e83070516 0x3fc089c5770079)) (q (w 0x1c3bb40ff8516 0x40c14a411587ba 0xa2c08683010cbe 0x40c25a883e8207) (w 0xc0408680ff0662 0xf413b829481ff 0xc0453981150eb2 0xc0407f8773155a)))) (q (q (q (w 0x2afa081c0f701ff 0x40c41d828b16ae 0x1d62086c7730602 0x204208bc06b0d1e) (w 0x45c3bd41198d1a 0x2ca086c10d01fe 0x160419783c515ea 0x20ec00c803d0516)) (q (w 0x462059c301021a 0x1ccc059835f05e6 0x43441d80ff0ef6 0x3fc13040b38602) (w 0x2a740598ba30eb2 0xa2c2b9828b060e 0x40c46940b38166 0x1ac3b940b38166))) (q (q (w 0x19a408c877a81ff 0xf41458ad71076 0x2bf2081c7591346 0x40c08a877b04ee) (w 0x3da081c03d0eb2 0x1d6207bc759022a 0x2c0407f410d8986 0xe6c07b87910166)) (q (w 0x1d640818393072e 0x2cc04c87788167 0xe5c07b8791021a 0x26608183930736) (w 0x1d62059c69d11a5 0x160401e40f780d6 0x2cc086c9e301ff 0x1d5425a877b0516))))))) (q (q (q (q (q (q (w 0x3dc3b987590132 0x2ce08a8a768133 0x1dea07bc5830079 0x2ce3ac86850166) (w 0xa2c01e86690151 0xe6c37380b30f22 0x40c1cb83930eb2 0x343aa40998132)) (q (w 0xe6c05987910132 0x26608183970726 0xa2054c3f50321 0x4c08140b380d6) (w 0x45611b82d68207 0x23a08bc6851429 0x5742a2408f89ce 0x47631389588233))) (q (q (w 0x17ea090c15d102d 0x189c4f6412f850e 0x1ce1608072827b 0x16420a1c46b0261) (w 0x187421a414f8c3a 0x55e313847482a3 0x2920acc61d0305 0x11bc20d40a58bbe)) (q (w 0x1be318806e82b7 0x792053c66b014d 0x19ec04c415d8c52 0x586108803c82bf) (w 0xf20b4c2170079 0x15ec01e416b8432 0x5ce2c2803c82df 0xf20bbc57d0079)))) (q (q (q (w 0x15c401e41798ad6 0x62e135803c8307 0xf20c6c21b0079 0x18401e406580ca) (w 0x61e0c3803c80c3 0xf20c4c1890079 0x18c01e416d82da 0x63e0d0803c80c7)) (q (w 0x28da01ec1ab0079 0x2a41bf41918c3a 0x1a5c3aa419588fe 0x2a6a0cbc099001a) (w 0x2620cfc0f700ca 0x1dea0d0c7550d02 0xa2c07f81971742 0x1fa20cbc15f11a6))) (q (q (w 0xa940cb87730c2e 0xcc3bb40998132 0x234c00687550132 0x1de40d0409982be) (w 0x57e0af809911a6 0x1f020cbc3b90bad 0x16fc22285d9043a 0x12dc5fc87e307ce)) (q (w 0xa3c45884b3094e 0x65c55341a1896e 0x157c3e085bf043a 0x129c0d0844517f2) (w 0x49c25b87e30966 0xf9c1f882ba832f 0x2004458891b032e 0x65e23b8a45125a))))) (q (q (q (q (w 0x65a0d0c60f0a49 0x119c06b84df0ece 0x2434065853f127e 0x1b2436785e08347) (w 0x35c0cb41a58c4a 0x2445404197921a 0x902021c0430676 0x31020d3c0ed003a)) (q (w 0x141cf831f02ee 0x10c49382fb11d6 0x23540e281671502 0x5943b7890d126e) (w 0x1844110877e8087 0x18945b087890d72 0x6020d4c90d08ce 0x1bec076881304fe))) (q (q (w 0x1c5449b81a90086 0x1abc21c8407086e 0x145446a86a70dda 0x1dfc4a38957034e) (w 0x2d843c486b90c22 0x243423381a50c4a 0x6240bc803c8087 0x6060c5893481db)) (q (w 0x1aba0c4c1330255 0xdcc22641a58a4a 0xd9417c41a788a6 0x3ec1c68987119a) (w 0x27401c80030daa 0x13d41ec80708007 0xbf400184cf035a 0x1cfc5c489d9074e)))) (q (q (q (w 0x1aa44a286bf0e0e 0x3c401c80d10d46 0x2740a780dd0d96 0x43c4ba89448007) (w 0x3c401c800301a2 0xe04e80dd0d96 0x6c12185f112fd 0x6e30e801d003e)) (q (w 0x1b6c39d87051049 0x3c400d80030216 0xe30e80dd0d96 0x7b451184d50cf1) (w 0x1cec38289d30e4e 0x1b5c36d89490f2e 0x60c474401b85a2 0x5f459f803d1256))) (q (q (w 0x274c4a6816b02f6 0xb44153873b0e1e 0xa8c45786af0746 0x16f433c401d82ca) (w 0x2e241d38191099e 0xf40bc892a803f 0x274c0b5817b02fa 0x1e6c00f87410e2a)) (q (w 0x3c402a8165003a 0x1abc1d182d10d52 0x7a00ec2a3115e 0x1c0438387970e7e) (w 0x90400e8652813b 0x1abc1d182d1013a 0x7a00ec61d0d52 0x1c3438a897d0f3e)))))) (q (q (q (q (q (w 0x6400688a6803f 0x274c0be801d013b 0x89431682a3003e 0xa9c37b82d10d0a) (w 0x7b433c401d853a 0x1cdc38a879713a6 0xe2c24a81910e82 0x7408480fb071a)) (q (w 0xb44369862d0036 0x6e14e82a70dee 0x133c038808d09e9 0x19bc27a401d8d82) (w 0x1d44084801d074a 0x107c3a0897d0dbe 0x3c400d85e9050a 0x6e36982a70c3a))) (q (q (w 0x17a40f684cf0cf1 0x27644e9894d0626 0x25243cb82411712 0x1b2c364898d12fa) (w 0x1bdc37182d10036 0x18b41128a7500f2 0xa7430e80bd018e 0x2d5c44e401b854e)) (q (w 0x7605682f31142 0x8943c1899115f5 0x4dc00d8002803f 0xb8c558401b8186) (w 0x1e61528bae80e3 0x2362ee8b1d04ad 0x2b63df818d0bb5 0x31e0b581130bb5)))) (q (q (q (w 0x228a068c3f10b42 0x1eda084c6870dd6 0xe1c02a806506f6 0x22dc38986cf01ee) (w 0x42e44580b90ff2 0x36c0af80f715c1 0x426084810b01aa 0xe409e818b1115)) (q (w 0x256c48c40398076 0x5c451403b88e2 0x53e34189188217 0xf940bec08f09dd) (w 0xd34544810907de 0xec4778455147a 0xd7c2e682f31232 0x18aa084c10b1146))) (q (q (w 0x1d840744191897e 0x165409980b9152a 0x17642ed87d9168a 0x1edc33d891b0986) (w 0xe1c184805500ca 0x2ce439783e506fe 0x243c30d8455104e 0x4940c8816b01ee)) (q (w 0x24640848911000a 0x228c1af85cd05e6 0x3a601d88ef0216 0x246407484ad0c55) (w 0xd7c45185cd05e6 0x53a01dc03b11de 0xee01d891712b6 0x119c074c00d1231))))) (q (q (q (q (w 0xee451803b11fe 0x3a646e847701d1 0x3a2084c16f0c95 0x61201dc8a30076) (w 0x3a64138b390e5e 0x2ca2085c65d0075 0x1a1c48c803b16ae 0x42c48c414f8076)) (q (w 0x42e0a788ff08ce 0x11540a7c0ff1735 0x11dc48c846511fe 0xec594810b11ba) (w 0xa640b280808077 0x1e411f82411236 0x845184079844a 0x42e035862a8103))) (q (q (w 0x69c05c80e10279 0xf400b817b0936 0xec4778ae506fa 0x38644584110612) (w 0x1bac070817d1511 0x18ec1a6809b1672 0x42c38c80a1024a 0x15242ed83b31146)) (q (w 0x2a2404d817c8143 0x147438c8333024a 0xecc050810b0062 0x5ac34385490bb6) (w 0x5a018c6871146 0xb4c061812d1296 0x1840af81150ff2 0x67c1c187b700c6)))) (q (q (q (w 0x4942e0834d0386 0x1bac2cf85a71116 0xec413862b0f46 0x176c2ec80310c86) (w 0x152434388a302d6 0x174c01281748063 0x1524092859f0232 0x19b2012c6eb02d6)) (q (w 0x1862e785c114d2 0xb144b686c70ff1 0xd5c25088ef17aa 0x169c0c381c314d2) (w 0x4cc03085d3016e 0xec41384b10fb2 0x2a62031c65702d6 0x941a6806300c2))) (q (q (w 0x1e8c37586571116 0x19142a488270c56 0xfbc59c86871146 0xc41fc87b707ca) (w 0x2ce432b8060804b 0x167c0db82e50ba6 0x142431587a3025e 0x15640b58911121e)) (q (w 0x209c01288dd0aa6 0x266434388a30a92 0xc61e189d6804b 0x19642248b3915a6) (w 0x19b42fa85ff0cae 0x5ec0ab4061904e 0x15437b803d0092 0x4ac14e80f714ea))))))))) (q (q (q (q (q (q (q (q (w 0x49c3e188dd16de 0x5ac28982f5061a 0x243c4b680a502b2 0x22fc2ca859f0b4e) (w 0x189c32f88271226 0x1e044a1897d0c22 0xa6438a88b70ff2 0x26240b28945038e)) (q (w 0xec0aa87890d72 0x1240ab4063802e 0xf4357817b0746 0x1f640c480550072) (w 0xfbc1f28b390962 0x3dc54b85db0f6e 0x243c186816b11ba 0x68418480810502))) (q (q (w 0xa640b28063083a 0x244c45f89451312 0x1ae4313865f104e 0x22dc3fc878112fa) (w 0xec0aa87890e2a 0x5140114039802e 0x36c06a87b70ef6 0xc446e8453033a)) (q (w 0x23c0308ad308f6 0x12fc1ab85f50cb2 0x1f64205803b0cda 0x3a2011c8270986) (w 0x15407b847b095a 0x1edc0ce8bc511ba 0x169c2d2896d1566 0x1f6439482990046)))) (q (q (q (w 0x1fe401c88ef0986 0x1c5436886b9116e 0x209c00b81550f12 0x1e8c4cc80250076) (w 0x8c375888a8047 0x40a011c9a90c56 0x2d82012c009001e 0x46438d40398112)) (q (w 0x82c2af859f04fa 0x8e34280228093 0x2c008801502bd 0x4625c84a90017) (w 0x227c00383dd110d 0x1c1ee88e4802b 0x1272030c02310e2 0x2cfc06940638f02))) (q (q (w 0xe43c082a712fa 0x11b401cc60f16c2 0x29c41c40818aa6 0x197c01281130116) (w 0x18e4be80628113 0x224452808f967e 0x229c41a85530102 0x13cc44c88a9113a)) (q (w 0xeec3108687002a 0x8c030801107ce 0x1f2c01c80168103 0x14c17b88850af2) (w 0x20400383dd0e3e 0x188425e80110776 0xe60118687002a 0x188459f855900c5))))) (q (q (q (q (w 0x2232031c89d114a 0x20c3108885011e 0x1c6c031800707ba 0x1a1c00a80390022) (w 0x25e201cc0610046 0x3dc04f819500aa 0x12a4030801508e2 0x9403e84b908fe)) (q (w 0x444ef81270cbe 0x1a1c03587190072 0x16fc02040258046 0x2be4291404189ca) (w 0x9400383dd0242 0x2e409380410c42 0xe4008845113be 0x8c343801500c2))) (q (q (w 0x8c25a806b0e32 0x168c0b085da802b 0x1a441b740258226 0x24d201cc3d707f6) (w 0x24c4b54041802a 0x204c14c82f5024e 0x24b444b8623044a 0xb8c00a802309e6)) (q (w 0x1272030c6110082 0x23f4493862300f6 0x188c0644063925a 0x1ee49688971002) (w 0x1dfc4a380cf0085 0x32c09e8bd703d2 0x118c35887890e2a 0x20600a89508087)))) (q (q (q (w 0x262041c14d055d 0x2260098009001e 0xd42030c67b00c1 0x14c030408f802a) (w 0x541e84053811e 0x24e00a8a4480c3 0x14a04cc015148d 0x14e040804102d6)) (q (w 0x18c03d81130f91 0x20402080150cf6 0x24c2368089011e 0x14e02982c50132) (w 0x1f02031c67b00f5 0x67440082991566 0x1f8c45b82251772 0x2040208015112e))) (q (q (w 0x1e2436887150132 0x188404786110c8e 0x14c01184b70cf6 0x27e259800a80f7) (w 0x2a03dc47700f5 0x5242b184a71476 0x5403140a188f2 0x2922031c08f0132)) (q (w 0x18c050871917ae 0x11dc5b087890e2a 0x20402080150046 0x14c04786210132) (w 0x545244053858a 0x264029807a80c7 0x1ee00b804080a7 0x62c020405380a6)))))) (q (q (q (q (q (w 0x129c04f405380a6 0x2a047c4791476 0x249a04fc4a709d2 0xcd401c8433004a) (w 0x2e401e882d00aa 0x474273896d02f6 0x22dc162880102ae 0x59438a89f305ea)) (q (w 0x3e43c487870532 0x22401186b11026 0x184310809908ee 0x14c0bc80150126) (w 0x894020808102d6 0x47c1b380768073 0x22dc40084a1083a 0x1c1c4a486cf0e7e))) (q (q (w 0xbd414c89450e02 0x5404c84770082 0x4a425587e2807b 0xbac0ef40779412) (w 0x5b42d185270056 0xf403b880112da 0x3440db800b09c2 0x2240118039118a)) (q (w 0x24c00a809908ee 0x5ac029817900c2 0x5405d80410102 0x60444b402b8082) (w 0xac093896b1412 0x104171802309e6 0xae00a809908ee 0x10c35881a302c5)))) (q (q (q (w 0x104171802309e6 0x11dc02985290102 0xe638c80150132 0x20c2e08187016d) (w 0xd0406687e3066a 0x26423b80890046 0x5ac0298179002a 0x65a01ec0410102)) (q (w 0x1ca43d387070d9e 0x13cc17a8299007a 0x11dc029852905c6 0x1c64065816b0132) (w 0x20400a802b011e 0x1f0201ec0410046 0x19e409685b301ce 0x2f641b185e901de))) (q (q (w 0x1b3c06580cd09be 0x1c543cf8713094a 0x168c0e9404397ae 0x10c400896d02da) (w 0xe4462803d058a 0x224011808f0e32 0x54310809908ee 0x5ac02981790056)) (q (w 0x25aa015c0410102 0x13cc0158127140e 0x11dc02082e30046 0x2ec00a86210132) (w 0x1ec33d80150082 0x140425380a88057 0xedc0054039890a 0xf623f89df089e))))) (q (q (q (q (w 0xe422783cf0015 0xf403084850966 0x3dc0b585d9167a 0x544a883f50082) (w 0x200201cc02b0046 0x24c238867b1412 0x18c01c8149024e 0x104011801503e2)) (q (w 0x20042f387e28087 0x11438c84670cf6 0x5240f880630086 0x540118039029a) (w 0x10400b802b0082 0x27c1e784f0802b 0x12cc280844f13ce 0xae043800a8047))) (q (q (w 0x4c004800f02bd 0x3e18985988013 0x11ec1a683ad06fd 0x12c400540138632) (w 0x1d401580968073 0xaf40a5402b827e 0xac1f5800a8083 0x25b2005c18d00ea)) (q (w 0x104005818f00e6 0x2e00481690962 0x2ffa015c31501c5 0x249418481650226) (w 0x26342c78819047a 0x10e2b989e28083 0x11f4029c6370211 0x1ce07d810680c7)))) (q (q (q (w 0x1d60a082db05e9 0x29e203bc1310ffd 0x214079812307e6 0x1c1ee889480f7) (w 0x22bc044ca250103 0x1b4400d80ea8127 0x11ac09b8757143a 0x2b1401089888133)) (q (w 0x1014153898d1292 0x60c0098a788043 0x1a457640139512 0x2acc0a2829914d2) (w 0x13d41eb83df0f7e 0x1b4433a86d90eae 0x4dc075894b0d96 0x1a600481310ffe))) (q (q (w 0x44c2cf83bf06c1 0x5740ea409f82d6 0x1b344c689490eca 0x28611286cb0d92) (w 0x2acc0a2807b14d1 0x67407887bf00aa 0x2e405e86af0142 0x18c4468893300d2)) (q (w 0x4dc03781310ffe 0x114a037c009044a 0x19b453c80310bea 0x169c05c84bf06c2) (w 0xb6c4b6894b14d2 0x1ee004840b058a 0x23a4028854d00dd 0x27c492861b044a))))))) (q (q (q (q (q (q (w 0x18c409887ff00f6 0x1460b587e1026e 0x25455e8ae1155d 0x12fc07b806f895a) (w 0x4c43ff805108f6 0x16c40140518012 0xb140344095861e 0x10bc04a801b1296)) (q (w 0x1a609b88d11266 0x1b2416782d10041 0x252c06c89c30d96 0x89409b8b5101d6) (w 0x2492010c61d0c62 0x6c14c801f0232 0x1a447480210006 0x10bc098805111f6))) (q (q (w 0x1f8409b88d11266 0x1ba010c6dd0c62 0xda028c009097e 0x263436786e101ea) (w 0xb4c3868713173a 0x89409b88b709ae 0x1443ff80c30c36 0x249407b88d11266)) (q (w 0x233c36e8037800a 0x8422a8af108e6 0x24ac35287e10c62 0xff2010c1991232) (w 0x26e42ec8201010a 0x5e40c385c1087e 0x5ec05c811a80a3 0x29e41a9843f08a6)))) (q (q (q (w 0x2acc25f83610d8a 0x102c03d805114d2 0x18b411281790c76 0x2bc40b5818b112a) (w 0x23ea028c0091232 0x23a4578805100d2 0x22543168919026e 0xf643df40518316)) (q (w 0x100c0cf84f502a6 0xc241898675054e 0x2d444a580471386 0x264492801f0036) (w 0x23ec46780490c3a 0x18b4028834d0026 0x10bc0c58895044a 0x246409b88d11266))) (q (q (w 0x240cc80210fc2 0x11cc01b88ce8027 0x18b4098845515e2 0x4c3ff818b112a) (w 0x1b740cc87e11232 0x26c0ba40139232 0xc4225849301ee 0x4ec4a585a70172)) (q (w 0x18b43df82c512da 0x233c00582f50f22 0x504258807514f2 0xaf40b589190986) (w 0x240098199098a 0x6e26188ce8017 0x4c00d800b00ed 0x2ac40cd86a51232))))) (q (q (q (q (w 0x1b2c419400b9232 0xe09b80dd0006 0x4e1558619175d 0x1b244be89490119) (w 0x24c005401b8d96 0x244b6401f9276 0xc600480de8043 0x1f201bc00900ad)) (q (w 0x2405340478012 0x2600480828093 0x24943df83fb018d 0x23ec5d48b3f033a) (w 0x198c4b98595011e 0x185c279864f116e 0x1c044a482ab003e 0x1e54383873f0d9e))) (q (q (w 0x24fc112852d0d72 0x14600588af0102 0x30bc01085c30011 0x44c61880250bb2) (w 0x10fc617402182d6 0x24ac12a817902f6 0x198417a8067058a 0x1ae43af89450532)) (q (w 0x10743a0873d0e2a 0x24fc0108925061a 0x2ea4112816b0102 0x1f840a6808f11f6) (w 0x22bc00f88e900a2 0x1c9a010c62d0016 0x69420e86e9061a 0x2444c6897d0a6e)))) (q (q (q (w 0x30c169870d0036 0x234401087ff116e 0x894040893f0c2e 0x53404788fb1752) (w 0x7c47480510fc2 0x22bc352800b115e 0x225411284148037 0x1f842ca8081127e)) (q (w 0x3dc59e803d029a 0x7c00d83f502d6 0x22bc0c5800b115e 0x23ea00fc99f0037) (w 0x2b2010c00b096a 0x311c36583e702b6 0x12d447d8ba90082 0x23a400d800b0b3e))) (q (q (w 0x6a012c01f0226 0x94614403d8d02 0x9600d87e10546 0x24ac0e7854d1529) (w 0x59419180ed0d82 0x43c0c688950452 0x1741c784d1047a 0x1d7c02a86c500b6)) (q (w 0x1cf453886b90dbe 0x271c59f830d0e82 0x186c15188e911a2 0x8401e893e8083) (w 0x30401289250082 0x8600f801b0fc2 0x6c00584bd1851 0x12f400540218042)))))) (q (q (q (q (q (w 0x840188c46804b 0xc601081770016 0x80c44a82cb0a95 0x23ec30e88ab0062) (w 0x6c06087e1008a 0xc60058021003e 0xc401ec0471555 0x11400f83f501ee)) (q (w 0x30a4005802108fe 0x6c61480250036 0x3456888368017 0xa6c562401b885e) (w 0x89438a86b9045a 0x1204594801a803f 0x34005401b8016 0x155c48e402195a2))) (q (q (w 0x12d44b840258aa2 0x642c64031801a 0x296c3ba4041801a 0x19c17e82990b2a) (w 0x14dc4a285b7001e 0x1b4435c87650ebe 0xac3a087370e7a 0x18742378505083a)) (q (w 0x227c45488a513b6 0x18c41128019004a 0xec59788ee801f 0x3e345800e804b) (w 0x34007868b10fd 0xcc01880530082 0x3e005801b0042 0x1f7c3a086b9071d)))) (q (q (q (w 0x224c18684bd083a 0x11bc0b780331246 0x245c45688f90c96 0x3c0188637001a) (w 0x3e010801b0016 0x2c29f800d18d9 0x2372007c00f0042 0x84005800f005e)) (q (w 0x4d406e86aa801f 0x5cc5cf401b8546 0xb82007c00b001e 0x14dc39f86e50776) (w 0x8fc3e686cb0e0e 0x50c14c800301ba 0x11f444f882b0c3a 0x22a444c842f029e))) (q (q (w 0x894006889d08e6 0x345a1800d15c6 0xe2a0800d1146 0x176c26383eb05c1) (w 0x1eac2ca818d08be 0x251440380670532 0x1cf435c872d0ebe 0x227c4ed8b410e82)) (q (w 0x74452847d0a9a 0x1734217800d029e 0x2743c584f301fe 0x2c007867f0006) (w 0xc0068b428007 0x20dc0a740038016 0x3c001842f001a 0xe43ec40038016))))) (q (q (q (q (w 0xd9c29f801b08be 0x16e419c852f0d02 0x1b942f6818d0776 0x14dc20e841f0f6e) (w 0x1d94367873f02b6 0x15cc03c87010e0e 0x244431489130076 0x25a430e80190a82)) (q (w 0x10c34688dd11de 0x59c00f401b8a82 0x145c38a876502ba 0x1d0439b873d0056) (w 0xc3431482250596 0x222c01285050a9a 0x244445f891311de 0x1204019890f11ba))) (q (q (w 0x6c00c814f08aa 0x2c007868d021a 0x2c0078b570006 0x2462005c02d0007) (w 0x22bc49d800b0112 0x6e58a890a801f 0x1a2c007401d8006 0xc0c9400f9276)) (q (w 0x19d417f8250803f 0x14b44a787010ce6 0x8611286170556 0x23a419d80a30156) (w 0xc48581171232 0x7c49f88af0d4a 0x19d42c4401f9256 0x4144a7870100b6)))) (q (q (q (w 0x89430b82ab0a5a 0x14a405188e90156 0xc485806b127e 0x2c48c818b112a) (w 0x109200fc8af003e 0x25cc5eb894502d6 0x40422b87130e0e 0x1874457800f112a)) (q (w 0x62c001890b01ae 0x444457801f11f6 0x32c352401f91d2 0xc457890b003e) (w 0x22540138b14803f 0x96001890b08c2 0x9601280af0fc1 0x23ea013c45701ad))) (q (q (w 0x242c44a8027004a 0x121401140258006 0x30ba011c3f5000a 0x1f840b580090e9a) (w 0x23ec22e82250492 0x242c00780f70046 0x26040893f0006 0x23ec00482c50861)) (q (w 0x3c48580f70046 0x25cc0408003112a 0x44445780251232 0x26457818b003e) (w 0x4a415584df04f5 0x242c00487ff018a 0x2464040893f0006 0x542007c8af0016)))))))) (q (q (q (q (q (w 0x12dc47d80c509be 0xc485800f0fc2 0x2c48c80090ffe 0x1ffc1d086a4801f) (w 0x1f8415586170012 0x3c22e88fb096e 0x20449f80031216 0x26457800b1232)) (q (w 0x2600486810039 0x2e49f8081115d 0x2ca007c03f1709 0x316a00ec0090006) (w 0x14fa00ec01d15b6 0x7e27980030166 0x22011c009003a 0x7433e801f803e))) (q (q (w 0x96014890c803b 0x392013c0b31161 0x760118009003a 0x3f2011c6810049) (w 0x2401180090006 0x2cc44b40238006 0x9a015c0090006 0x2400680090006)) (q (w 0x9e00680088007 0x1fa016c00318de 0x86232833b0042 0x2b14369806d00e5) (w 0x4cc00980590d52 0x91438089490556 0x4e112852d0e0e 0x1940a381b5070d)))) (q (q (q (w 0x9640bf80130f56 0xb4420384091292 0x2e0c38087ed059e 0xaac29683a1129e) (w 0x18bc45488990c2e 0x1fc1fa82250c9e 0x227400288a50a0a 0x18e4461887f0042)) (q (w 0x227c45384871546 0x64001802d004e 0x2400e80ff0046 0x122c58186f28007) (w 0x1fb426c8717113a 0x1f340048019114e 0x35c43f82250492 0x21fc40e802308ba))) (q (q (w 0xc013802308ba 0xe0048033005a 0xec07584c30169 0x1b3c34688ef0096) (w 0xc0048bf50e26 0xac002c0230196 0x4c34b80028027 0xa002c0051116)) (q (w 0x7c00240138d02 0x1600480330026 0x1401180b10005 0x44c41c4003802a) (w 0x260438010800b 0x17a009c003002d 0x4e449f40178006 0x24fa00cc8b1002a))))) (q (q (w 0x6400180150592 0x4c0318ab08033 0x6400a806305be 0x6400a801a8033) (w 0x2ca00ec04f0037 0x6600e801b0032 0x6200dc0030099 0x4c45740198d02)) (w 0x13400a8019003b 0x198006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,53),(2,1139543212245352612),(3,139103321989175),(4,1139534411454357647),(5,1117016410968490048),(6,2040001),(7,1117016417008877688),(8,16980385998),(9,193),(10,121),(11,183),(12,1876181),(13,249),(14,16643981376),(18,136903559970902),(20,139104932773974),(26,1261056278537674774),(27,76473450452709699157786676),(30,5132024102819174759468971266277577),(36,76473450466218299956371508),(48,14363033721),(56,16643792961),(69,15369281588),(88,5839167553),(89,16980582614),(95,136902083354676),(96,1116978477548445729),(107,8322211925),(123,16175145161),(132,136905708314840),(137,16175145189),(184,136905304703040),(198,16174686353),(303,1139547059529613432),(556,136902083084340),(557,9150598488138068787264),(671,138555176222816),(672,1121528813736173783),(809,16644964449),(866,1117002668415320073),(878,138555109081185),(951,138552828133500),(956,16711688244),(1188,3383607),(1214,3416405),(1274,12544240882069076066377),(1336,396363501016449032),(1368,16644571233),(1401,11437512786193771020319),(1492,136353669652553),(1578,136352327729265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xc00c808b006d 0x24ec03888af0dba 0x1734329401f802a 0x1de405f401f803e) (w 0x9200fc01f0006 0xc22c402181ae 0x9600180488047 0x2462001c0030115)) (q (w 0x6c48c4027802a 0x9200fc01f002a 0xc002801107ce 0x5449f40038226) (w 0x1a0400f85410006 0xc00c80608007 0x1dbc059825e800b 0xc00286810032))) (q (q (w 0xc00a801c8007 0x116a002c01f0a82 0x1400980190036 0x422001c01f0006) (w 0x24ec002c6370902 0x46001801f002a 0x9600c80b111f1 0x23e400081711275)) (q (w 0x4448480250032 0x2252000c01f0006 0x1a2c0004003802a 0x24fc0038c548023) (w 0x1400080150cfa 0x14fc49f4005803e 0x1dbc010825e803f 0x2cc3b740218cfa)))) (q (q (q (w 0x8400c88fb0cfa 0x400c8005002a 0x21fc00680028003 0x600b80010022) (w 0x6c0098ab1004d 0xfd407b803c8007 0x1600084b508fe 0x400a801b1249)) (q (w 0x13cc25e801e8003 0x27d42f88af2801b 0x1b2c364897d1292 0x2ea400687e1006a) (w 0x23a406184b511f6 0x13cc00f801b000a 0x51c0048096801b 0x15436283fb031a))) (q (q (w 0xc3453880050036 0x12d406088fb1752 0x23a400687ff097a 0x13cc00f801b000a) (w 0xc00a862d0002 0x401188ae8003 0x13cc00a801f000e 0x5c44a40018006)) (q (w 0x600a80010036 0x7c00080291215 0x1a0400a800309e6 0x600d8015003a) (w 0x400a801b1275 0xc009800e8003 0x6c00a8001085e 0x2a002c68b0003))))) (q (w 0x6c0028003002a 0x10cfa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h20 h63 h64 h92 h110 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3979,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨(R Z326 u5 5),Z4051,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1452 21),Z2255,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z660,Z4125,Z660,Z660⟩,(R u101 (R u65 Z1692 65) 101),(R Z2486 u128 128),Z3563⟩,⟨(R Z957 u20 20),Z1866,Z2691,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1230,(R Z2141 u10 10),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1511,(R u110 (R u101 Z2311 101) 110),(R u64 Z3290 64)⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1753,(R Z2589 u122 122),Z3632⟩,⟨(R u92 Z1029 92),(R u37 Z1906 37),Z2791,Z3889⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4017 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1312 u10 10) u28 28),Z2198,Z3052⟩,⟨⟨(R u12 Z517 12),Z4086,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1546,(R u110 Z2373 110),Z3375⟩,⟨Z806,Z1782,Z2643,Z3715⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),Z2839,Z3916⟩⟩,⟨⟨⟨Z177,Z4034,Z177,Z177⟩,(R u92 Z1375 92),(R u12 Z2230 12),(R u64 Z3173 64)⟩,⟨⟨(R Z559 u76 76),Z4107,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1601 u127 127),Z2409,Z3465⟩,⟨(R u85 (R u65 Z873 65) 85),Z1822,Z2675,Z3782⟩,⟨Z1129,Z2030,(R u57 Z2917 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1215,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,(R u85 Z1481 85),Z2263,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R (R Z693 u10 10) u46 46),Z4129,(R (R Z693 u10 10) u46 46),(R (R Z693 u10 10) u46 46)⟩,Z1712,(R u121 Z2516 121),Z3570⟩,⟨Z971,Z1870,(R u37 (R u21 Z2710 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4001,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1245 57),(R u110 Z2154 110),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,Z1518,(R u110 Z2358 110),Z3321⟩,⟨⟨(R u12 Z778 12),Z4150,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1758,Z2594,Z3652⟩,⟨(R u92 Z1035 92),(R u37 Z1915 37),Z2796,Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4021 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1325 92),Z2217,(R u92 Z3088 92)⟩,⟨⟨(R u12 Z521 12),Z4090,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1559,(R u110 Z2379 110),Z3432⟩,⟨Z813,Z1797,Z2647,Z3722⟩,⟨(R u21 Z1082 21),(R u101 Z1995 101),(R Z2856 u127 127),Z3944⟩⟩,⟨⟨⟨Z247,Z4038,Z247,Z247⟩,(R u92 Z1424 92),Z2234,(R u110 Z3194 110)⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z4111,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,(R Z1627 u28 28),Z2417,Z3495⟩,⟨Z903,Z1839,Z2679,Z3789⟩,⟨(R u21 Z1140 21),Z2046,(R u57 Z2924 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1221,(R u121 Z2102 121),(R u57 Z2950 57)⟩,⟨⟨Z381,Z4059,Z381,Z381⟩,(R u85 Z1488 85),(R Z2273 u76 76),(R u64 Z3277 64)⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1728,Z2557,Z3577⟩,⟨Z983,(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),Z2187,(R u57 Z3014 57)⟩,⟨⟨Z505,Z4077,Z505,Z505⟩,Z1530,(R u110 Z2365 110),Z3327⟩,⟨⟨(R u12 Z784 12),Z4155,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1762,Z2616,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1936 101) 110),Z2804,Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1358,Z2221,(R u57 Z3111 57)⟩,⟨⟨Z538,Z4097,Z538,Z538⟩,(R u63 Z1571 63),Z2387,Z3439⟩,⟨(R Z824 u76 76),Z1801,Z2653,Z3759⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R Z2906 u128 128),Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4042,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1431 92),(R u12 Z2239 12),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u28 28),Z4116,(R (R u12 (R Z591 u10 10) 12) u28 28),(R (R u12 (R Z591 u10 10) 12) u28 28)⟩,(R u92 Z1644 92),(R Z2434 u127 127),Z3505⟩,⟨Z925,Z1844,Z2683,Z3823⟩,⟨Z1154,Z2051,(R u57 Z2928 57),Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z3993,Z35,Z35⟩,Z1226,Z2117,(R u57 Z2954 57)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,Z1500,(R Z2299 u46 46),(R u64 Z3281 64)⟩,⟨⟨Z767,Z4138,Z767,Z767⟩,Z1749,Z2566,Z3615⟩,⟨(R u92 Z1023 92),(R u101 Z1895 101),Z2765,Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4011,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1282,Z2193,(R u121 Z3029 121)⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,Z1540,(R u110 Z2369 110),Z3339⟩,⟨⟨(R u12 Z794 12),Z4159,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1771,Z2636,Z3708⟩,⟨(R u85 Z1065 85),(R u101 Z1941 101),(R u63 Z2823 63),Z3912⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4029 u20 20),(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1365 u28 28),Z2225,(R u121 Z3138 121)⟩,⟨⟨Z555,Z4103,Z555,Z555⟩,Z1585,(R u63 Z2394 63),Z3452⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,Z2661,Z3774⟩,⟨(R u85 Z1109 85),Z2020,(R Z2910 u128 128),Z3952⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4046,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 (R Z1441 u76 76) 92),Z2250,(R u63 Z3237 63)⟩,⟨⟨Z622,Z4120,Z622,Z622⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z2465 110),Z3522⟩,⟨Z931,Z1855,Z2687,Z3840⟩,⟨(R u85 Z1167 85),Z2056,(R u121 Z2937 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3981 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1182,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z331,Z4052,Z331,Z331⟩,(R u21 Z1461 21),Z2257,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2488,Z3564⟩,⟨(R Z959 u20 20),Z1867,Z2692,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1235,(R (R Z2142 u10 10) u46 46),(R u57 Z3001 57)⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1512,(R u101 Z2320 101),Z3317⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,Z1754,(R Z2591 u122 122),Z3644⟩,⟨(R u92 Z1030 92),(R u37 Z1908 37),Z2792,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1313 u10 10),Z2201,(R u64 Z3057 64)⟩,⟨⟨(R u12 Z518 12),Z4087,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1547,(R u110 Z2374 110),Z3388⟩,⟨Z807,Z1785,Z2644,Z3716⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z2842,Z3940⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,Z1393,Z2231,(R Z3183 u46 46)⟩,⟨⟨(R Z562 u76 76),Z4108,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1606,Z2412,Z3488⟩,⟨(R u85 (R u65 Z875 65) 85),Z1828,Z2676,Z3783⟩,⟨(R u21 Z1130 21),Z2042,(R u57 Z2918 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1217,(R u121 Z2093 121),(R u57 Z2947 57)⟩,⟨⟨Z365,Z4056,Z365,Z365⟩,(R u85 Z1482 85),Z2266,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z4130,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,Z1723,Z2541,Z3572⟩,⟨Z972,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4002,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R u110 Z2161 110),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z492,Z4074,Z492,Z492⟩,Z1519,(R u110 Z2359 110),Z3322⟩,⟨⟨Z779,Z4151,Z779,Z779⟩,Z1759,Z2598,Z3653⟩,⟨Z1038,(R u101 Z1932 101),Z2797,Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1328 92),Z2218,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4092,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u63 Z1560 63),Z2382,Z3433⟩,⟨Z817,Z1798,Z2649,Z3724⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),(R Z2858 u127 127),Z3945⟩⟩,⟨⟨⟨Z258,Z4039,Z258,Z258⟩,(R u92 Z1425 92),(R u12 Z2236 12),(R u110 Z3204 110)⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u28 28),Z4112,(R (R u12 (R Z588 u10 10) 12) u28 28),(R (R u12 (R Z588 u10 10) 12) u28 28)⟩,(R u92 Z1633 92),Z2421,Z3498⟩,⟨(R Z906 u20 20),Z1840,Z2680,Z3791⟩,⟨(R u21 Z1141 21),Z2047,(R u57 Z2925 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1223,(R u121 Z2106 121),(R u57 Z2951 57)⟩,⟨⟨Z401,Z4061,Z401,Z401⟩,(R u85 Z1490 85),(R Z2275 u76 76),(R u64 Z3278 64)⟩,⟨⟨Z734,Z4135,Z734,Z734⟩,Z1729,Z2562,Z3578⟩,⟨Z985,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,(R u121 Z1274 121),Z2188,(R u57 Z3015 57)⟩,⟨⟨(R Z506 u76 76),Z4079,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1533,(R u110 Z2366 110),Z3328⟩,⟨⟨(R u12 Z788 12),Z4156,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1763,Z2618,Z3668⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),Z2806,Z3907⟩⟩,⟨⟨⟨Z139,(R Z4026 u20 20),Z139,Z139⟩,(R Z1362 u28 28),Z2222,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z550,Z4098,Z550,Z550⟩,(R u63 Z1572 63),(R u63 Z2388 63),Z3445⟩,⟨Z830,Z1808,Z2655,Z3762⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R Z2907 u128 128),Z3949⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u92 Z1433 92),(R u12 Z2241 12),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R u92 Z1649 92),Z2435,Z3517⟩,⟨Z927,Z1846,Z2684,Z3830⟩,⟨(R u85 Z1156 85),Z2053,(R u57 Z2929 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1227,(R Z2138 u46 46),(R u57 Z2955 57)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1501,(R u110 (R u101 Z2304 101) 110),(R u64 Z3282 64)⟩,⟨⟨Z771,Z4139,Z771,Z771⟩,Z1750,Z2579,Z3618⟩,⟨(R u92 Z1024 92),(R u101 Z1898 101),Z2770,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4012,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1288,Z2194,(R u121 Z3039 121)⟩,⟨⟨(R u12 Z513 12),Z4083,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1541,(R u110 Z2370 110),Z3341⟩,⟨⟨(R u12 Z795 12),Z4162,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1773,Z2639,Z3710⟩,⟨(R u85 Z1066 85),Z1958,(R u63 Z2824 63),Z3913⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4030 u20 20),(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1366 u28 28),Z2226,(R u121 Z3150 121)⟩,⟨⟨Z556,Z4104,Z556,Z556⟩,Z1587,(R u63 Z2398 63),Z3454⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,Z2664,Z3775⟩,⟨(R u85 Z1111 85),Z2022,(R Z2911 u128 128),Z3953⟩⟩,⟨⟨⟨Z300,Z4047,Z300,Z300⟩,(R u92 (R Z1444 u76 76) 92),Z2251,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z644 u5 5),Z4121,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u37 (R u1 Z1672 1) 37),(R u110 Z2472 110),Z3524⟩,⟨Z936,Z1857,Z2688,Z3841⟩,⟨(R u85 Z1168 85),Z2057,(R u121 Z2938 121),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3982 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1190,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,(R u21 Z1467 21),Z2260,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3566⟩,⟨Z967,Z1868,Z2693,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1239 57),(R (R Z2143 u10 10) u46 46),(R u57 Z3002 57)⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1513,(R u101 Z2322 101),Z3318⟩,⟨⟨Z776,Z4145,Z776,Z776⟩,Z1755,(R Z2592 u122 122),Z3649⟩,⟨(R u92 Z1032 92),(R u37 Z1909 37),Z2793,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4019 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1314 u10 10) u28 28),Z2205,(R u64 Z3063 64)⟩,⟨⟨(R u12 Z519 12),Z4088,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1553,(R u110 Z2375 110),Z3395⟩,⟨Z811,Z1788,Z2645,Z3718⟩,⟨Z1076,(R u101 Z1986 101),Z2851,Z3942⟩⟩,⟨⟨⟨Z186,Z4036,Z186,Z186⟩,(R u92 Z1421 92),(R u12 Z2232 12),(R u110 Z3192 110)⟩,⟨⟨(R u12 Z570 12),Z4109,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1609,Z2413,Z3489⟩,⟨Z883,Z1831,Z2677,Z3784⟩,⟨(R u21 Z1131 21),Z2043,(R u57 Z2921 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1218,(R u121 Z2096 121),(R u57 Z2948 57)⟩,⟨⟨Z366,Z4057,Z366,Z366⟩,(R u85 Z1484 85),(R Z2271 u76 76),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z4131,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,Z1726,Z2545,Z3574⟩,⟨Z980,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),(R Z2167 u122 122),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z495,Z4075,Z495,Z495⟩,Z1524,(R u110 Z2361 110),Z3323⟩,⟨⟨(R u12 Z782 12),Z4152,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1760,Z2604,Z3656⟩,⟨(R u21 Z1046 21),(R u110 (R u101 Z1933 101) 110),Z2802,Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1339 u122 122),Z2219,Z3105⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R u63 Z1562 63),Z2383,Z3436⟩,⟨Z819,Z1799,Z2650,Z3735⟩,⟨(R u21 Z1084 21),(R u101 Z1997 101),Z2859,Z3946⟩⟩,⟨⟨⟨Z261,Z4040,Z261,Z261⟩,(R u92 Z1427 92),Z2237,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R u12 (R Z589 u10 10) 12) u28 28),Z4114,(R (R u12 (R Z589 u10 10) 12) u28 28),(R (R u12 (R Z589 u10 10) 12) u28 28)⟩,(R u92 Z1637 92),Z2426,Z3500⟩,⟨Z922,Z1842,Z2681,Z3793⟩,⟨(R u21 Z1142 21),Z2048,(R u57 Z2926 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1224,(R u121 Z2109 121),(R u57 Z2952 57)⟩,⟨⟨Z403,Z4062,Z403,Z403⟩,(R u85 Z1493 85),(R u37 Z2291 37),(R u64 Z3279 64)⟩,⟨⟨Z747,Z4136,Z747,Z747⟩,Z1732,Z2563,Z3579⟩,⟨(R u92 Z1017 92),(R u101 Z1891 101),Z2753,Z3879⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,(R u121 Z1277 121),Z2191,(R u121 Z3027 121)⟩,⟨⟨(R Z508 u76 76),Z4080,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1536,(R u110 Z2367 110),Z3331⟩,⟨⟨(R u12 Z789 12),Z4157,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1765,Z2619,Z3670⟩,⟨(R u85 Z1062 85),(R u101 Z1938 101),(R u63 Z2811 63),Z3908⟩⟩,⟨⟨⟨Z141,(R Z4027 u20 20),Z141,Z141⟩,(R Z1363 u28 28),Z2223,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R u63 Z1573 63),(R u63 Z2390 63),Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,Z2658,Z3763⟩,⟨(R u85 Z1106 85),Z2009,Z2908,Z3950⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,(R u92 Z1435 92),(R u12 Z2242 12),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z619,Z4118,Z619,Z619⟩,(R Z1656 u128 128),(R Z2457 u46 46),Z3519⟩,⟨Z929,Z1849,Z2685,Z3833⟩,⟨(R u85 Z1159 85),Z2054,(R u121 Z2935 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3995,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1228,(R (R Z2139 u10 10) u46 46),(R u57 Z2956 57)⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1506,(R u110 (R u101 Z2307 101) 110),(R u64 Z3283 64)⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1751,Z2586,Z3619⟩,⟨(R u92 Z1026 92),(R u101 (R Z1904 u69 69) 101),Z2771,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4013,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1309 u10 10) u28 28),Z2195,(R u121 Z3040 121)⟩,⟨⟨(R u12 Z515 12),Z4084,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1542,(R u110 Z2371 110),Z3351⟩,⟨⟨(R u12 Z796 12),Z4163,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1774,Z2641,Z3712⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R u63 Z2826 63),Z3914⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4031 u20 20),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 Z1369 92),(R u12 Z2227 12),(R Z3155 u127 127)⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,Z1591,(R u63 Z2399 63),Z3456⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R Z2670 u20 20),Z3776⟩,⟨(R u85 Z1112 85),Z2026,(R u57 Z2914 57),Z3955⟩⟩,⟨⟨⟨Z305,Z4048,Z305,Z305⟩,Z1447,Z2252,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z647,Z4122,Z647,Z647⟩,(R u37 (R u1 Z1677 1) 37),(R u110 Z2474 110),Z3525⟩,⟨Z954,Z1859,Z2689,Z3854⟩,⟨(R u85 Z1170 85),Z2059,(R u121 Z2939 121),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1213,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,(R u85 Z1475 85),Z2261,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z692 u10 10),Z4128,(R Z692 u10 10),(R Z692 u10 10)⟩,(R u101 (R u65 Z1704 65) 101),Z2511,Z3569⟩,⟨Z969,Z1869,Z2694,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4000,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1242 57),(R u110 Z2144 110),(R u57 Z3003 57)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1517,(R u110 Z2356 110),Z3319⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1757,(R Z2593 u122 122),Z3651⟩,⟨(R u92 Z1033 92),(R u37 Z1912 37),Z2794,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4020 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u92 Z1316 92),Z2211,(R Z3076 u28 28)⟩,⟨⟨(R u12 Z520 12),Z4089,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u63 Z1557 63),(R u110 Z2377 110),Z3427⟩,⟨Z812,Z1796,Z2646,Z3721⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),(R Z2854 u127 127),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4037,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 Z1422 92),(R u12 Z2233 12),Z3193⟩,⟨⟨(R u12 Z572 12),Z4110,(R u12 Z572 12),(R u12 Z572 12)⟩,(R u64 Z1622 64),Z2415,Z3491⟩,⟨Z901,Z1834,Z2678,Z3786⟩,⟨(R u21 Z1133 21),Z2045,(R u57 Z2922 57),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1219,(R u121 Z2100 121),(R u57 Z2949 57)⟩,⟨⟨Z375,Z4058,Z375,Z375⟩,(R u85 Z1487 85),(R Z2272 u76 76),(R u64 Z3276 64)⟩,⟨⟨(R (R Z697 u10 10) u46 46),Z4133,(R (R Z697 u10 10) u46 46),(R (R Z697 u10 10) u46 46)⟩,Z1727,Z2551,Z3575⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1265 121),Z2170,(R u57 Z3013 57)⟩,⟨⟨Z504,Z4076,Z504,Z504⟩,Z1529,(R u110 Z2362 110),Z3325⟩,⟨⟨(R u12 Z783 12),Z4154,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1761,Z2615,Z3658⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),Z2803,Z3905⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2220,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R u63 Z1566 63),(R u63 Z2385 63),Z3437⟩,⟨Z823,Z1800,Z2652,Z3756⟩,⟨(R u21 Z1086 21),(R u101 Z1998 101),Z2888,Z3947⟩⟩,⟨⟨⟨Z262,Z4041,Z262,Z262⟩,(R u92 Z1429 92),(R u12 Z2238 12),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨(R (R u12 Z590 12) u28 28),Z4115,(R (R u12 Z590 12) u28 28),(R (R u12 Z590 12) u28 28)⟩,(R u92 Z1643 92),(R Z2432 u127 127),Z3501⟩,⟨Z924,Z1843,Z2682,Z3794⟩,⟨(R u21 Z1143 21),Z2049,(R u57 Z2927 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1225,Z2112,(R u57 Z2953 57)⟩,⟨⟨Z404,Z4063,Z404,Z404⟩,Z1496,(R u37 Z2296 37),(R u64 Z3280 64)⟩,⟨⟨Z749,Z4137,Z749,Z749⟩,Z1735,Z2565,Z3602⟩,⟨(R u92 Z1020 92),(R u101 Z1894 101),Z2764,Z3880⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4010,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u121 Z1280 121),Z2192,(R u121 Z3028 121)⟩,⟨⟨(R Z511 u76 76),Z4081,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1539,(R u110 Z2368 110),Z3337⟩,⟨⟨(R u12 Z790 12),Z4158,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1770,Z2630,Z3707⟩,⟨(R u85 Z1064 85),(R u110 (R u101 Z1939 101) 110),Z2812,Z3909⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4028 u20 20),(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1364 u28 28),Z2224,(R u121 Z3137 121)⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,Z1582,(R u63 Z2392 63),Z3451⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2659,Z3764⟩,⟨(R u85 Z1107 85),Z2011,(R Z2909 u128 128),Z3951⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4045,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1438 92),(R u12 Z2243 12),(R u63 Z3227 63)⟩,⟨⟨Z621,Z4119,Z621,Z621⟩,Z1659,(R u110 Z2462 110),Z3521⟩,⟨Z930,Z1851,Z2686,Z3835⟩,⟨(R u85 Z1166 85),Z2055,(R u121 Z2936 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1229,(R (R Z2140 u10 10) u46 46),Z2999⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1507,(R u110 (R u101 Z2310 101) 110),(R u64 Z3284 64)⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,Z1752,(R Z2588 u122 122),Z3620⟩,⟨Z1027,Z1905,Z2790,Z3886⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1311 u10 10) u28 28),Z2196,(R u121 Z3041 121)⟩,⟨⟨(R u12 Z516 12),Z4085,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1544,(R u110 Z2372 110),Z3372⟩,⟨⟨Z805,Z4165,Z805,Z805⟩,Z1775,Z2642,Z3713⟩,⟨(R u85 Z1069 85),(R u37 Z1961 37),Z2838,Z3915⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4032 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 Z1372 92),Z2228,Z3158⟩,⟨⟨Z558,Z4106,Z558,Z558⟩,Z1596,(R u63 Z2401 63),Z3458⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,Z2674,Z3780⟩,⟨Z1128,Z2029,(R u57 Z2916 57),Z3957⟩⟩,⟨⟨⟨Z308,Z4050,Z308,Z308⟩,(R u21 Z1449 21),Z2254,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,(R u37 (R u1 Z1678 1) 37),(R u110 Z2476 110),Z3540⟩,⟨Z956,Z1865,Z2690,Z3858⟩,⟨(R u85 Z1171 85),Z2064,(R u121 Z2940 121),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
