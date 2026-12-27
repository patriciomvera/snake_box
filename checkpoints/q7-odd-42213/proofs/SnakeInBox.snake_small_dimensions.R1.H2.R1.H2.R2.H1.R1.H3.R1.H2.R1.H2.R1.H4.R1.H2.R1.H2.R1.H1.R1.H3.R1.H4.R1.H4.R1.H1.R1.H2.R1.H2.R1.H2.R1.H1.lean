import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2741951 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 2213861519564692815892) (lf 1144036915530023070) (lf 1474612)) (node (lf 14161207443) (lf 68723570860061) (lf 139104396091621) (lf 14161207443)) (node (lf 29140078370853) (lf 35738356260897) (lf 1126034062429536434) (lf 29140078370853)) (node (lf 3288703013) (lf 14966989007) (lf 141304224686273) (lf 3288703013))) (node (node (lf 2617319431) (lf 4353710855362368126998) (lf 4280131071041755185188) (lf 2617319431)) (node (lf 1237015) (lf 106115557138605) (lf 69826572574799) (lf 1237015)) (node (lf 125906229436549) (lf 1613893) (lf 8523800679) (lf 125906229436549)) (node (lf 4228243495) (lf 14027432081) (lf 3227943) (lf 4228243495))) (node (node (lf 9731907719) (lf 4362543159) (lf 1071984270166769830) (lf 9731907719)) (node (lf 103914386186381) (lf 35738356211759) (lf 1144046262788145326) (lf 103914386186381)) (node (lf 96218610196615) (lf 126457663250566) (lf 2072701) (lf 96218610196615)) (node (lf 26941055115281) (lf 14967070931) (lf 3293511) (lf 26941055115281))) (node (node (lf 96217938927759) (lf 106115288719529) (lf 132506789404841) (lf 96217938927759)) (node (lf 4362346527) (lf 106115691372719) (lf 958515) (lf 4362346527)) (node (lf 3837174995301750325256) (lf 7315628109) (lf 572024230804963390) (lf 3837174995301750325256)) (node (lf 132504104607917) (lf 14832738461) (lf 3252619) (lf 132504104607917)))) (node (node (node (lf 9798992004) (lf 4279914871868140847124) (lf 122060556337312) (lf 1867876)) (node (lf 3556941843) (lf 68723839311917) (lf 139104396091565) (lf 3556941843)) (node (lf 55528088969221) (lf 292768064398032928) (lf 8389566565) (lf 55528088969221)) (node (lf 7315234853) (lf 14966972559) (lf 3195139) (lf 7315234853))) (node (node (lf 10134560903) (lf 105015642742935) (lf 8707908163813707907236) (lf 10134560903)) (node (lf 10256632915856606773254) (lf 139101174472877) (lf 13503521126143398363182) (lf 10256632915856606773254)) (node (lf 1368103) (lf 13758931077) (lf 8523849851) (lf 1368103)) (node (lf 12819243183) (lf 1794259) (lf 3260715) (lf 12819243183))) (node (node (lf 11342585993) (lf 466999) (lf 7047274597) (lf 11342585993)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 62129856946225) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 127557309087880) (lf 563017031415988284) (lf 127004935774343)) (node (lf 62125695639569) (lf 68725718605853) (lf 3293515) (lf 62125695639569))) (node (node (lf 113811198828687) (lf 4228358203) (lf 15638241449) (lf 113811198828687)) (node (lf 35736342732817) (lf 140200686117039) (lf 1007667) (lf 35736342732817)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 1153061709118554334) (lf 8560118009301034123428)) (node (lf 132504104607889) (lf 16980353181) (lf 1179664) (lf 132504104607889)))) (node (node (node (lf 11074084997) (lf 9002857885867424759972) (lf 140752254009504) (lf 2080894)) (node (lf 99516339626131) (lf 68723570810909) (lf 139104127393965) (lf 99516339626131)) (node (lf 99517413531813) (lf 106115557171361) (lf 2072821) (lf 99517413531813)) (node (lf 12684992677) (lf 1712335) (lf 3318163) (lf 12684992677))) (node (node (lf 13356032135) (lf 855785096552431766) (lf 1892455) (lf 13356032135)) (node (lf 270359) (lf 139100905971869) (lf 132507192058031) (lf 270359)) (node (lf 56628540153895) (lf 15369609413) (lf 8523833403) (lf 56628540153895)) (node (lf 16040583343) (lf 134155184259220) (lf 3309873) (lf 16040583343))) (node (node (lf 86321394720901) (lf 3825639465) (lf 7047274537) (lf 86321394720901)) (node (lf 87421577519247) (lf 69823216672815) (lf 508966138500743216) (lf 87421577519247)) (node (lf 127005875298439) (lf 1695949) (lf 9445872513900345131196) (lf 127005875298439)) (node (lf 106114751783081) (lf 16980353243) (lf 3211615) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 12550824091) (lf 68727060930661) (lf 7674638247921714299016)) (node (lf 10805829789) (lf 140200551866527) (lf 2007251) (lf 10805829789)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 1148555359906676926) (lf 8560118009301034107016)) (node (lf 3557187603) (lf 1576312102422429726) (lf 138548129792016) (lf 3557187603)))) (node (node (node (lf 11074183301) (lf 9002857885867424645268) (lf 59930162274341) (lf 139653412798566)) (node (lf 10537312389) (lf 139101174472891) (lf 1957999) (lf 10537312389)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 2007221) (lf 125906229469349)) (node (lf 15906218125) (lf 14027448465) (lf 3293463) (lf 15906218125))) (node (node (lf 2751537159) (lf 31339772813353) (lf 4353927054535982366758) (lf 2751537159)) (node (lf 102815008792731) (lf 1564735) (lf 140203773452495) (lf 102815008792731)) (node (lf 10846928735012546469894) (lf 15503843527) (lf 17114816731) (lf 10846928735012546469894)) (node (lf 35737416622121) (lf 1794139) (lf 3293509) (lf 35737416622121))) (node (node (lf 918828891648401540) (lf 532537) (lf 7584161833) (lf 918828891648401540)) (node (lf 1318945) (lf 96114251522628260181950494) (lf 9445818464106941382832) (lf 1318945)) (node (lf 26940786663461) (lf 6241787981) (lf 9445872510601273245884) (lf 26940786663461)) (node (lf 132503030849681) (lf 1810637) (lf 3342701) (lf 132503030849681))) (node (node (lf 10134659219) (lf 35738222026805) (lf 68726792429645) (lf 10134659219)) (node (lf 12953329821) (lf 140200551768223) (lf 2056371) (lf 12953329821)) (node (lf 1532077) (lf 7449731143) (lf 17249067249) (lf 1532077)) (node (lf 12148170899) (lf 14966972575) (lf 1294366) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 4279914871868140961828) (lf 14967087265) (lf 1490998)) (node (lf 7748434236364146507923) (lf 35738221977645) (lf 132507057823949) (lf 7748434236364146507923)) (node (lf 55528357437477) (lf 2398355985748246003744) (lf 1024117) (lf 55528357437477)) (node (lf 4094042157) (lf 14966972615) (lf 17249050817) (lf 4094042157))) (node (node (lf 2617434119) (lf 4353683833214512447510) (lf 130307766132901) (lf 2617434119)) (node (lf 3691175955) (lf 106115557138589) (lf 69826572574767) (lf 3691175955)) (node (lf 810742502202318980) (lf 178125984538628) (lf 8523800631) (lf 810742502202318980)) (node (lf 7449468967) (lf 1974481) (lf 3162411) (lf 7449468967))) (node (node (lf 11342520455) (lf 4362543159) (lf 1071983720075411622) (lf 11342520455)) (node (lf 103914654638229) (lf 35738356211743) (lf 1144045712428351662) (lf 103914654638229)) (node (lf 127005338443943) (lf 15637979273) (lf 68726792364093) (lf 127005338443943)) (node (lf 62126769446957) (lf 16846151899) (lf 3342663) (lf 62126769446957))) (node (node (lf 113810124972175) (lf 106115288703145) (lf 15638257833) (lf 113810124972175)) (node (lf 35736342749201) (lf 106115691372703) (lf 1007735) (lf 35736342749201)) (node (lf 3837174995301750308872) (lf 3984911095072614285324) (lf 572024230268092478) (lf 3837174995301750308872)) (node (lf 132503030833297) (lf 16980353181) (lf 3187075) (lf 132503030833297)))) (node (node (node (lf 4630683653) (lf 101716973625493) (lf 140752388325536) (lf 1884262)) (node (lf 1946329093) (lf 68723839311901) (lf 132507057627309) (lf 1946329093)) (node (lf 55528894341157) (lf 292766964886405152) (lf 8389566517) (lf 55528894341157)) (node (lf 7315365933) (lf 16040714383) (lf 3227907) (lf 7315365933))) (node (node (lf 11208302727) (lf 855785096552530086) (lf 9003056068993060733092) (lf 11208302727)) (node (lf 100615985488019) (lf 139101174472861) (lf 13503584177088541343790) (lf 100615985488019)) (node (lf 30239724216359) (lf 1876165) (lf 8389615707) (lf 30239724216359)) (node (lf 16040468655) (lf 1728659) (lf 3309867) (lf 16040468655))) (node (node (lf 756683911430455428) (lf 35737953542185) (lf 57731273498665) (lf 756683911430455428)) (node (lf 52229017165847) (lf 69823350956063) (lf 508967238281003088) (lf 52229017165847)) (node (lf 100617059360903) (lf 127557309071496) (lf 563017030879117372) (lf 100617059360903)) (node (lf 62126769446929) (lf 68725718491165) (lf 3342667) (lf 62126769446929))) (node (node (lf 2951695233922430500872) (lf 4094124083) (lf 16175145129) (lf 2951695233922430500872)) (node (lf 4362346513) (lf 140200686117023) (lf 811059) (lf 4362346513)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 1153061709118554302) (lf 8560081976655523119240)) (node (lf 8855234388183685070992) (lf 1826911) (lf 125353990062096) (lf 8855234388183685070992)))) (node (node (node (lf 13221568645) (lf 9002857885867424759956) (lf 6913040483) (lf 126459138850916)) (node (lf 10537312403) (lf 68723570745373) (lf 1080994217999302828) (lf 10537312403)) (node (lf 95119098552453) (lf 106115557105825) (lf 16980549813) (lf 95119098552453)) (node (lf 11611185293) (lf 16174948559) (lf 3326211) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 4353927054535982596166) (lf 7305658333200028598407)) (node (lf 270357) (lf 139100905906333) (lf 140203907735759) (lf 270357)) (node (lf 56627600613383) (lf 15369543813) (lf 17114833147) (lf 56627600613383)) (node (lf 16040452239) (lf 134154513055892) (lf 3211583) (lf 16040452239))) (node (node (lf 95118293082253) (lf 3825639465) (lf 7584161893) (lf 95118293082253)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 9445818464107210014928) (lf 8191210140627843104918)) (node (lf 1035923583082487942) (lf 1794253) (lf 9445872513900345000124) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 14832853149) (lf 3244383) (lf 132503030849705))) (node (node (lf 7674638256168252850316) (lf 16845856923) (lf 62129722662957) (lf 7674638256168252850316)) (node (lf 10805829777) (lf 105015642808479) (lf 2007219) (lf 10805829777)) (node (lf 385069) (lf 6376005711) (lf 141304359002353) (lf 385069)) (node (lf 3959873587) (lf 17114587355) (lf 139647641436176) (lf 3959873587)))) (node (node (node (lf 13221666949) (lf 1499191) (lf 4280131071041755430980) (lf 13221666949)) (node (lf 12147990677) (lf 103916399665309) (lf 69826572574823) (lf 12147990677)) (node (lf 125905424130181) (lf 9445602264933595480224) (lf 1040503) (lf 125905424130181)) (node (lf 3288719399) (lf 1712333) (lf 3178789) (lf 3288719399))) (node (node (lf 1140924421) (lf 3825655861) (lf 1071984270166999238) (lf 1140924421)) (node (lf 120407194837147) (lf 35738356244535) (lf 140203773452463) (lf 120407194837147)) (node (lf 10847144907794660253702) (lf 13893165191) (lf 17114816699) (lf 10847144907794660253702)) (node (lf 35737416622097) (lf 6376104027) (lf 3342661) (lf 35737416622097))) (node (node (lf 918828892453707908) (lf 466985) (lf 15638257893) (lf 918828892453707908)) (node (lf 2214846493) (lf 106115691405495) (lf 9445818463007429755056) (lf 2214846493)) (node (lf 26940786663433) (lf 7315529805) (lf 2089087) (lf 26940786663433)) (node (lf 106114751766697) (lf 2072797) (lf 3211631) (lf 106114751766697))) (node (node (lf 10403094675) (lf 68723839311931) (lf 68726792429613) (lf 10403094675)) (node (lf 12953329809) (lf 9371810785588751483038) (lf 1859795) (lf 12953329809)) (node (lf 1532079) (lf 5302181903) (lf 141304358904001) (lf 1532079)) (node (lf 12550856883) (lf 17114587295) (lf 1376296) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 4279914871868140961812) (lf 17248805025) (lf 126456051843126)) (node (lf 1220629) (lf 35738221977629) (lf 132507057823917) (lf 1220629)) (node (lf 29139809902597) (lf 292768064666533936) (lf 958565) (lf 29139809902597)) (node (lf 7315267629) (lf 16040714439) (lf 17248952513) (lf 7315267629))) (node (node (lf 4764917767) (lf 4353710855362368028694) (lf 9003074085041039229124) (lf 4764917767)) (node (lf 3691241495) (lf 139101174472885) (lf 69826438291535) (lf 3691241495)) (node (lf 1026915284316102788) (lf 1679557) (lf 7986798647) (lf 1026915284316102788)) (node (lf 7449600047) (lf 1712273) (lf 3195179) (lf 7449600047))) (node (node (lf 9731907717) (lf 3825655849) (lf 1908841) (lf 9731907717)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 1974385) (lf 6936696433977169445004)) (node (lf 100616656707719) (lf 127557309087940) (lf 563017031416119388) (lf 100616656707719)) (node (lf 35737416572945) (lf 9224371956933029675162) (lf 3162443) (lf 35737416572945))) (node (node (lf 113810124955783) (lf 105565532897448) (lf 16175145189) (lf 113810124955783)) (node (lf 2214830097) (lf 140200686117047) (lf 974899) (lf 2214830097)) (node (lf 128105521160359) (lf 15906513101) (lf 572022031244836926) (lf 128105521160359)) (node (lf 132504104607913) (lf 16980353229) (lf 3219847) (lf 132504104607913)))) (node (node (node (lf 4630814725) (lf 103915996881045) (lf 1153043565163184288) (lf 1966192)) (node (lf 3557007381) (lf 33538661785629) (lf 139104127590605) (lf 3557007381)) (node (lf 55528894275589) (lf 106115691421857) (lf 7852564533) (lf 55528894275589)) (node (lf 12685025453) (lf 1712209) (lf 3252619) (lf 12685025453))) (node (node (lf 13355786375) (lf 855785096552530070) (lf 9003074083391570215076) (lf 13355786375)) (node (lf 100615985488007) (lf 103915996946589) (lf 140203907735783) (lf 100615985488007)) (node (lf 56628003282983) (lf 1613957) (lf 8389615675) (lf 56628003282983)) (node (lf 12819226791) (lf 134155184259268) (lf 3326251) (lf 12819226791))) (node (node (lf 42333143965709) (lf 4362543157) (lf 7584161895) (lf 42333143965709)) (node (lf 88521357615255) (lf 69823216705591) (lf 508967238281003056) (lf 88521357615255)) (node (lf 127005875364007) (lf 647245) (lf 563013732344234044) (lf 127005875364007)) (node (lf 91882494649641645491191848) (lf 1567303803656044572) (lf 3293521) (lf 91882494649641645491191848))) (node (node (lf 2951695242168969052168) (lf 12819341499) (lf 1080992019110461608) (lf 2951695242168969052168)) (node (lf 88521357631633) (lf 105015911309471) (lf 2056437) (lf 88521357631633)) (node (lf 8560118005452542083208) (lf 15906480269) (lf 1153061709118423230) (lf 8560118005452542083208)) (node (lf 3691421747) (lf 69825364451359) (lf 126453501706256) (lf 3691421747)))) (node (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 15504023779) (lf 138553766936676)) (node (lf 12147925139) (lf 106115557187765) (lf 1135039063399170220) (lf 12147925139)) (node (lf 125905692598437) (lf 106115288670369) (lf 2007269) (lf 125905692598437)) (node (lf 15906218149) (lf 14027448465) (lf 3350935) (lf 15906218149))) (node (node (lf 1122313) (lf 1515577) (lf 4353927054535982596134) (lf 1122313)) (node (lf 252219172795351048) (lf 7084401006900703232156) (lf 140203907735727) (lf 252219172795351048)) (node (lf 56628540203047) (lf 1630279) (lf 16980599003) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 1098999269451923604) (lf 3277119) (lf 8781505959783715618958))) (node (node (lf 112710479126669) (lf 466997) (lf 62129454227497) (lf 112710479126669)) (node (lf 8191210140627843104910) (lf 69823216607263) (lf 9445818464107210014896) (lf 8191210140627843104910)) (node (lf 1035927981531652230) (lf 1794255) (lf 9445872513899808129212) (lf 1035927981531652230)) (node (lf 106114751783057) (lf 16980353243) (lf 3318163) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 68727060930637) (lf 7674638256168252850312)) (node (lf 12953329823) (lf 140200551833775) (lf 2056419) (lf 12953329823)) (node (lf 163831125229612) (lf 7449747535) (lf 17249067261) (lf 163831125229612)) (node (lf 12282405043) (lf 14967070879) (lf 1277980) (lf 12282405043)))) (node (node (node (lf 13221798021) (lf 2287648496959042666518) (lf 4280131071041755430948) (lf 13221798021)) (node (lf 12147925125) (lf 139100906021045) (lf 62129856897103) (lf 12147925125)) (node (lf 99517413499013) (lf 9445602264933327044768) (lf 974951) (lf 99517413499013)) (node (lf 4228259887) (lf 16174948557) (lf 3227941) (lf 4228259887))) (node (node (lf 2751537157) (lf 3825655861) (lf 1071984270166999206) (lf 2751537157)) (node (lf 102814874558611) (lf 35738356244511) (lf 131407143362735) (lf 102814874558611)) (node (lf 10847144912193109417990) (lf 15503777927) (lf 16846119099) (lf 10847144912193109417990)) (node (lf 62126769446959) (lf 14967087323) (lf 3211591) (lf 62126769446959))) (node (node (lf 87420906365063) (lf 106115288719541) (lf 128108608659625) (lf 87420906365063)) (node (lf 35736342749213) (lf 106115691405471) (lf 974965) (lf 35736342749213)) (node (lf 3837174995301750325284) (lf 6241755205) (lf 572024230805094494) (lf 3837174995301750325284)) (node (lf 132503030833321) (lf 1810589) (lf 3285391) (lf 132503030833321))) (node (node (lf 14161191059) (lf 33539064504349) (lf 13429788193594314162220) (lf 14161191059)) (node (lf 864779649745649808) (lf 9371806279240076607646) (lf 1859763) (lf 864779649745649808)) (node (lf 12483674284) (lf 7449862223) (lf 17249067201) (lf 12483674284)) (node (lf 12282388627) (lf 140202699612319) (lf 125355600674856) (lf 12282388627))))) (node (node (node (node (lf 1204359) (lf 4279896855820162596884) (lf 140752388325584) (lf 1572928)) (node (lf 1946329107) (lf 68723839311925) (lf 139104396091597) (lf 1946329107)) (node (lf 55528894308389) (lf 292768064666533920) (lf 958517) (lf 55528894308389)) (node (lf 4094009381) (lf 16040845519) (lf 1157564759124345024) (lf 4094009381))) (node (node (lf 4765048839) (lf 101717107859607) (lf 9003074085041039229092) (lf 4765048839)) (node (lf 3691175943) (lf 106115557073053) (lf 69826438291503) (lf 3691175943)) (node (lf 1026919682631049348) (lf 15369609413) (lf 2056315) (lf 1026919682631049348)) (node (lf 11879702695) (lf 16174948497) (lf 3244331) (lf 11879702695))) (node (node (lf 11342520453) (lf 3825655849) (lf 62129454243941) (lf 11342520453)) (node (lf 8117414157133615939732) (lf 35738356146207) (lf 62129856946257) (lf 8117414157133615939732)) (node (lf 127005875314855) (lf 114362498449544) (lf 563017031416119356) (lf 127005875314855)) (node (lf 62126769446953) (lf 1810525) (lf 3195211) (lf 62126769446953))) (node (node (lf 113811198697607) (lf 105565532881064) (lf 132506789388457) (lf 113811198697607)) (node (lf 4362346525) (lf 106115691307167) (lf 1007715) (lf 4362346525)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140204578824383) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 14832738461) (lf 86871082516496) (lf 132503030800529)))) (node (node (node (lf 10000343173) (lf 6936804533563976614036) (lf 140752388227232) (lf 2064508)) (node (lf 3556941829) (lf 68723570810925) (lf 139104127590573) (lf 3556941829)) (node (lf 10773132750418941878276) (lf 106115691323553) (lf 16980549861) (lf 10773132750418941878276)) (node (lf 15906250925) (lf 1513254010252525584) (lf 3293443) (lf 15906250925))) (node (node (lf 11208417415) (lf 828762948696850582) (lf 9003074085041038983332) (lf 11208417415)) (node (lf 86871553228934) (lf 139100905971885) (lf 132507192058063) (lf 86871553228934)) (node (lf 30239321546759) (lf 15369543813) (lf 8523833435) (lf 30239321546759)) (node (lf 16040452263) (lf 120960373522580) (lf 3178801) (lf 16040452263))) (node (node (lf 9887797121271134789636) (lf 4362543157) (lf 62129454243881) (lf 9887797121271134789636)) (node (lf 105014166282395) (lf 69823216705567) (lf 508967238012370992) (lf 105014166282395)) (node (lf 127005338427527) (lf 181425459019852) (lf 9445872513900345131228) (lf 127005338427527)) (node (lf 91882494582086001678942224) (lf 1810651) (lf 3178845) (lf 91882494582086001678942224))) (node (node (lf 7674566190327676371080) (lf 16845873339) (lf 1941613) (lf 7674566190327676371080)) (node (lf 106113677910173) (lf 140200551866551) (lf 2007267) (lf 106113677910173)) (node (lf 8560118009301034123400) (lf 1695823) (lf 1153061708313116862) (lf 8560118009301034123400)) (node (lf 3959857203) (lf 69825364353055) (lf 131951059927056) (lf 3959857203)))) (node (node (node (lf 13221601413) (lf 9002857884217955877012) (lf 15436906723) (lf 131956831289446)) (node (lf 99516339626117) (lf 106115557187741) (lf 1135037413527748780) (lf 99516339626117)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 16443547829) (lf 99517145063557)) (node (lf 15906349229) (lf 16174948559) (lf 3244301) (lf 15906349229))) (node (node (lf 1140924423) (lf 35737953558581) (lf 4353900032388126785574) (lf 1140924423)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 132507191861423) (lf 87421711769747)) (node (lf 56628540137479) (lf 179225630400518) (lf 16980598971) (lf 56628540137479)) (node (lf 1450033) (lf 134155184144532) (lf 3178821) (lf 1450033))) (node (node (lf 95118293049477) (lf 4362543145) (lf 7047258153) (lf 95118293049477)) (node (lf 8191210140627843072142) (lf 96111964126363120197550110) (lf 9445818464107209818288) (lf 8191210140627843072142)) (node (lf 1384489) (lf 14631420108) (lf 9335178535360133824700) (lf 1384489)) (node (lf 132504104607919) (lf 14832853149) (lf 3342687) (lf 132504104607919))) (node (node (lf 1204243) (lf 1548349) (lf 68727060930605) (lf 1204243)) (node (lf 10805813393) (lf 140200551833759) (lf 2056403) (lf 10805813393)) (node (lf 1433773) (lf 6375989319) (lf 141304359002305) (lf 1433773)) (node (lf 12550840499) (lf 17114587343) (lf 105563719991326) (lf 12550840499)))) (node (node (node (lf 1105927) (lf 4353710855362368127014) (lf 4280113054993776934948) (lf 1105927)) (node (lf 810733704834072708) (lf 139100906021021) (lf 62129856897071) (lf 810733704834072708)) (node (lf 125906229502117) (lf 9445602263833815416992) (lf 974903) (lf 125906229502117)) (node (lf 7449485359) (lf 16174948557) (lf 3211559) (lf 7449485359))) (node (node (lf 2751602697) (lf 35737953558569) (lf 1044962122311188646) (lf 2751602697)) (node (lf 1286173) (lf 69823350956091) (lf 1080995317645164718) (lf 1286173)) (node (lf 100617059377319) (lf 127007486173319) (lf 1144052860663316666) (lf 100617059377319)) (node (lf 35737416605737) (lf 16846135515) (lf 3227975) (lf 35737416605737))) (node (node (lf 113809185431687) (lf 101717107974313) (lf 16175145191) (lf 113809185431687)) (node (lf 2214846481) (lf 140200686117051) (lf 1007733) (lf 2214846481)) (node (lf 3837174991453258285064) (lf 7315497029) (lf 572024230805094462) (lf 3837174991453258285064)) (node (lf 106114751766673) (lf 16980353229) (lf 3342703) (lf 106114751766673))) (node (node (lf 10403111059) (lf 68723570860085) (lf 13429788191944442740780) (lf 10403111059)) (node (lf 1351717) (lf 1581121) (lf 1728691) (lf 1351717)) (node (lf 1417261) (lf 14027448519) (lf 17249050865) (lf 1417261)) (node (lf 1482805) (lf 140202699514015) (lf 126455112319016) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x186e06e82c3060d 0x83e10784f30431 0x158210cc1f50459 0x148c169861d8a52) (w 0xb7c174817c8c3f 0x1661b5805885bf 0xba62ac84ed0aa9 0xdae21484ef085d)) (q (w 0x1c2214c49b0abd 0x16e1ab805b00be 0x17e2b084e90441 0x1c61db84f1075d) (w 0x153c1d7c4f70761 0x7b411043b78a22 0x1444299854e885f 0x156629485488aab))) (q (q (w 0x188604e832d0765 0x5f2311c08d0409 0x10ca16ec2dd05ce 0x15dc2a942e78826) (w 0x17942e346258a66 0x189e1d184068b8f 0x1892314c5330aa5 0x154a315c2a50a26)) (q (w 0x18b62ba8533055e 0x133a317c2f902f9 0x8f41034631889a 0x18d6294855c8c67) (w 0x157a31bc3250759 0x14cc2a846398a52 0x18f616285608c77 0x157a314c5750c51)))) (q (q (q (w 0x76c0be463f8a36 0x141c0f686328c83 0x190e19280708c67 0x802322c3a30821) (w 0xba2100c20909c2 0x16442cc42098902 0x16ac2ea85c889c3 0x84a2c8c175069e)) (q (w 0x172604a859983f2 0x191e28982a50aa5 0x16b60ba85950b59 0x154a324c4eb083d) (w 0x5f2325c2b10a26 0x14441d8464d8a6e 0x24c038464f87d2 0x22328c32507ce))) (q (q (w 0x4fc118465383fa 0x195e177817c8cab 0x154a32cc413083d 0x11bc1744405880a) (w 0x197627f822e8cb7 0x18a22d5c5ab02e9 0x136232fc51107b6 0x194c11746618b0a)) (q (w 0x5ba331c147067a 0x1522332c46b03ca 0x41c10046678522 0xf9e1f386428cd3) (w 0x10aa335c1cb0615 0x171c2ed466d8656 0xb2c184466f869e 0x19ce29985688ce3))))) (q (q (q (q (w 0x42d385e10b15 0x10ac0ca84948ceb 0xabc0be4495884a 0x7b4101429d853a) (w 0x19e6273841c8cef 0x87a33dc48d0849 0x148c11b821f83da 0xa7c159817c8cfb)) (q (w 0xace2ca8592853f 0x5f22c9c1f90105 0x85410982ed0322 0x14022cac1f50432) (w 0x2442cc467f83f6 0x1a06083815c8b33 0x1512341c1fb02f9 0xb1433e46858a52))) (q (q (w 0xdfc24583568cfb 0x134a1bfc4d909aa 0x125c343c4d9031e 0x14ec0be44d389a6) (w 0x16342c580008d13 0x6b40d383168b17 0x1a2e05c80d28b1b 0xc22346c35f0a89)) (q (w 0x1a0c116468f836e 0x7d41084691829a 0x19d633a81748d27 0x106a2d3c5a702e9) (w 0xa540be469589ce 0xab414d817c8d2f 0xff405d83c48537 0x64410946998a72)))) (q (q (q (w 0x1a7624784268d37 0x1a7e29180a50449 0x1a7a350c4e90ac1 0xb942b5469f85a6) (w 0x1a9601f85e88d47 0x872353c5330ad5 0xad210ec22509ca 0x7b41114225832e)) (q (w 0x1aae199842a8d53 0x1424356c4710a89 0x1ac605b80c68d5f 0x814359c4e90a91) (w 0x1ade19980708d6b 0x1ae61d581fd0a01 0x20e04980b70105 0x18f235dc2f10ae1))) (q (q (w 0x2ec063463d8a46 0x9cc13885008d7b 0x11dc147854684e3 0xd3c2e385d084e7) (w 0x174629d86ba8b8f 0x1a5a35dc1c50615 0x64415b46978542 0x1b0619080708d7f)) (q (w 0x1b0e14580e70615 0x1b1610384eb0839 0x1b1e26c836509a9 0xbea364c49b0ab9) (w 0x2ba17dc17702f2 0x7aa002c0050006 0xc7418c81ab031a 0xa5c153817c8357)))))) (q (q (q (q (q (w 0x1b3620984348d97 0x1642367c3850981 0x10f2368c4a5094e 0xb8436546d3882a) (w 0x104236ac31d063e 0x1b661ef86d78736 0x151a106c20d0859 0x9b435f46db88e2)) (q (w 0xc7235fc2150426 0x7840be46dd834e 0xc6418f82db05c2 0x1b860a6822a8dbf) (w 0xf1c371c5030ab1 0x1b9e16d817c8dcb 0x1872374c0b904e9 0xb9411546eb8a36))) (q (q (w 0x3c008820e8ddb 0x2e605c80c68ddf 0x18d2378c4810aa1 0xacc00046f38936) (w 0x1bd60eb86968567 0x1b7617086dd0455 0x1a5a351c4ed0d45 0x1bde18f831d05c2)) (q (w 0x85232bc2f50cad 0x8ba37cc5170242 0x6b60fa8219035a 0x8c234dc69b0429) (w 0x133237dc1290572 0x5406446fd8936 0x1c0620984368dff 0x15aa10cc2e50431)))) (q (q (q (w 0xcac09247038d12 0x1c1e10a83b30e0b 0x1c261d1845f0691 0x1092385c3db0761) (w 0x5f2386c483064e 0x15aa387c2a90532 0xcf4384471189f2 0x15b425a86888e27)) (q (w 0xae42b647158ade 0x1c5e27485270442 0x12b42e8862f0e29 0x1bdc37a86de8c5f) (w 0x5f4178856c8dbf 0x5c02c46f58d12 0x86612e821880b3 0x19b2316c5130c59))) (q (q (w 0x143c34e466d8a2a 0x1aae28a86aa8d3b 0x19a2214c5210851 0x138c38b46698496) (w 0x6b60d685948def 0x22c7c58f0001 0x168c0ba40018b12 0x16562d281748b13)) (q (w 0xd3a0bac5a902e9 0x172c1a745a38b8a 0x16262f18588869f 0x22d1c5e30b45) (w 0x17942ca40018bca 0x16762f0859c8b2b 0x16fa2d0c5e10b41 0x17740ba45a58bc2))))) (q (q (q (q (w 0x16a62ea85b882eb 0x17322dcc5d50b81 0x17542c745bf8baa 0x170634882308b1f) (w 0x1b1202dc00300b5 0x41c21045c5820e 0x41c32482028843 0x173619680088b97)) (q (w 0xf6c1d880710756 0x7bc33a45d58a22 0x804102810503e2 0x1194195834a8bbb) (w 0x14342e545e18746 0x178e142830a8b97 0x1b6a2f2c50b0db5 0x51c21f46498a12))) (q (q (w 0xfcc1fb83568d23 0x1b6e0cb85528d8b 0xda427b87158926 0xedc28883b100e2) (w 0xadc10943b787b6 0xade27c853b0d36 0x8f429dc1ed0409 0x8b632b822c8e2f)) (q (w 0x93c38cc2cb060d 0x178e12785e28e37 0x186a38ec1cb0611 0x13b415b471f8486) (w 0x1c5638a854e856f 0x185628185050c29 0x1c861fb8397080d 0x1c8e0e4803f02c5)))) (q (q (q (w 0x1c96083850d0405 0xc640ea81df0dcd 0xb8418e41df863e 0x77c38781d50e4f) (w 0x179427487248e53 0x16de2db83228bcb 0x1512395c5a30212 0x1cb6284841d09ce)) (q (w 0x1932397c1950925 0x19361748553031e 0x19d609681330ce9 0x492398c5330ad9) (w 0x8441098019032a 0x1cce174855309f2 0x157a39ac0a30b15 0x4c436647378cf2))) (q (q (w 0x1ba60fb86e88e73 0x1a4a39dc1c70615 0x1474219473d84ba 0x1d0629b85528e7f) (w 0xec23a1c33b068d 0xf9431b47458136 0x1d2604e83b08e8f 0x1cd23a5c0870b1d)) (q (w 0x2941104735814e 0x1d3e238841a8e9b 0x1d46140852d0a91 0x157a310c5190c41) (w 0x135a3a9c19d033e 0x9923aac55f0932 0x1d5e107821703ea 0x16ea23ec18508f9))))))) (q (q (q (q (q (q (w 0x2c2ddc3230566 0x9601284368017 0x1d660cf819b0d99 0x923adc4130839) (w 0x12b426c40258046 0x106e209841a8ebb 0x97428982a50d25 0x11f42d685d88ebf)) (q (w 0x1c0628e870088fb 0x151a3b0c277060d 0xc1a3b1c47b0306 0x1a542a34765857e) (w 0x11ec33c87628ecf 0x42401e81628ec7 0x1b3628e86cc8213 0x12a2298c5310abd))) (q (q (w 0xe341a445df8bbe 0x1d9613d87648ed3 0x6e60dc81bf0b55 0x1dae258814d0879) (w 0xec239cc51f0e71 0x16d416c476d89fe 0x25434d870685b3 0x16d6310851903f2)) (q (w 0x158e2b284e30ac5 0x7840eb82df0e05 0x11e42a245658af6 0x12b436347038a12) (w 0x15ec256856508be 0x1c1e29b85508d8f 0x1dbe2b484f50875 0x1dc625783390881)))) (q (q (q (w 0x5f23b9c5230abd 0x1ca0ebc1e103ae 0x254004477583b2 0xca6194834a8eef) (w 0xd123bcc0410691 0xc22009c3490026 0x2541d9477b8586 0xefe1df853e8efb)) (q (w 0x155229fc4b309a5 0x1ca3bfc48707ca 0x84a039c1d900c2 0x17e23c0c09b0536) (w 0x1d641844783814a 0x1e1e16182208f0b 0x9c19b4789814a 0x1cd409b82228f17))) (q (q (w 0x1e362d585a70b1e 0x1e3e1ba83710865 0x1e323c8c13f0455 0xa1c2a3478d8a4a) (w 0x1e5616283068f27 0x1e5e1fc8391081d 0xd02379c5210de5 0x100c20247998706)) (q (w 0x1e6e2bf854e880b 0x1d9a3cec4810a9d 0x1e7e23887678a12 0x136a2b2c4ad0ac9) (w 0x15dc35347a18906 0x1c1619687048f47 0x1c23d2c44d0df9 0x2743bb47058e0a))))) (q (q (q (q (w 0x12ec38886ec8eef 0xfa43124711829a 0x63c18b47a78556 0x1b2629086c8831f) (w 0xeb23a7c5090e9d 0x1c1410a47a98656 0x8c40d381528e0b 0x1eb61ed82e88f57)) (q (w 0x1ca23d7c3a309b5 0x111c20e472981f6 0x14a431f44478826 0x126415c86388c7f) (w 0xeb400d83b08c73 0x26419680708037 0x1ece19c843a8f63 0x1a406b47b58972))) (q (q (w 0x1ede256856880d3 0x1ee625983f70add 0x48a3ddc2850409 0xaac17447bd832a) (w 0x1f0625c84428f7f 0xeca3e1c2ab0aa5 0xfe403447c58656 0x14441f4855680d3)) (q (w 0x14cc15485508f8f 0x8123e4c48f0a1e 0x188a3e5c08d0522 0x19b23e6c24903da) (w 0xcac1b547cf882a 0x1c2e288870a8fa3 0x8823e9c399081d 0x1f560f680a50476)))) (q (q (q (w 0xd9e1d883670765 0x18f21d9c1c50611 0xb4c3ea463d8a52 0x1f5e079840e8fab) (w 0x1e221b4c3690925 0x14543e247898482 0x1d1e28887468f8b 0x1e723ecc3930695)) (q (w 0x39c183479d8a1e 0x1f7624d863e8fb7 0xb0c3efc0e1060d 0x1f8619580708587) (w 0xc2a3f1c3ab0761 0x120438340e981d2 0x1f961fc84088e0f 0xc12378c50f0de1))) (q (q (w 0x14443d347e7858a 0xa4428387cc8f4f 0x1fa627b854e8f9b 0x1f5a3f5c2c50441) (w 0x71c26747d787f6 0x1fbe19583448fdb 0x10923f8c4b709a9 0x13c427d842b0f7a)) (q (w 0x1fce1d1834a8f7b 0x14cc24085730a9d 0x14441d647f58a1e 0x15d42aa47f787b6) (w 0x51c11747f987b6 0x63e0c7863a8ff7 0x14fa3fec287060d 0x14fe2bc8351072e)))))) (q (q (q (q (q (w 0x842178c2f10dd1 0x19020fbc11903ee 0xb41a0464183a2 0x1ba61a2834b070a) (w 0x10cc21b81a30271 0xe441cd8356886f 0x13dc10685568fff 0x1a9a106c4fb09e2)) (q (w 0x9b40be44f18cae 0x20062a9854f032e 0x12fa31bc3d90c6d 0x1b720d9c1b30716) (w 0x129419b46dd89f2 0x200e06e8306894b 0x1fc05748058516 0x534369407f828a))) (q (q (w 0x201e27f82148da7 0x5a2404c4ad0d4d 0xeac2da480b8222 0x145c14a81f68b6b) (w 0x44c0b841f784c6 0x20361b28424852b 0x124a32dc2770cb5 0x154a1b6c36d0332)) (q (w 0x13dc1da480f87c6 0x1b0604286c09023 0x1c02409c3810821 0x15dc3e447018892) (w 0x20262b988088f93 0x1b32390c5790e41 0x14543d446cd8892 0x1c1e28787068f53)))) (q (q (q (w 0x10823a4c5190e91 0x14cc15b44218a1a 0xb0e12082c2856f 0x1c0a36fc25d0dbd) (w 0x14643c0470386b2 0x1cce28987328f03 0x1d3a394c5830e51 0x14342e2474f88a6)) (q (w 0x1d8e0c087628b8b 0x1ce2382c69b0e09 0x141c38b47398896 0x1c4617a87108e2f) (w 0x1c123b1c5090ec5 0x115c30947058a32 0x4443af461388a2 0x41c286841e902b))) (q (q (w 0x22c3a5441f8826 0x26c1d7864a8117 0x107a325c51107d2 0xdb4064441f8892) (w 0x141c12a82048e97 0x20660868206902f 0x57e099803902bd 0xba2339c5750ce5)) (q (w 0x104240dc489055e 0x16141d183dd01f2 0x207e3bb83b0903b 0x1922410c51f0c05) (w 0x204c20546798cf2 0xe7c1f0840c9027 0xe841cc83569047 0x1f7e16587de904b))))) (q (q (q (q (w 0x182a272c4e50d41 0x1822350c6090f9e 0x168409c47cf8656 0xb4410f41398b4e) (w 0x440b44827826a 0x65c064401182de 0x173c1e641998332 0xdcc26548298b46)) (q (w 0xad22aec4a10aba 0x80a415c17702f6 0x1a4a416c5070216 0x67c254482f84be) (w 0x8b409f86828953 0x3c1a3422d8462 0x582341c32d00e2 0x8f421748318262))) (q (q (w 0x4c4052821c885f 0x20d61f686d09067 0x20c241bc4770b21 0xfc0b04247848e) (w 0x20e607d84109063 0x19c241dc25b0bf5 0x904184483d81c2 0x20b6141882c907f)) (q (w 0x8aa121c2430fcd 0x62c20e47e783ea 0x13cc115418b830e 0x7bc0f886749083) (w 0x210e08281628ceb 0x1676087859d0b4d 0x151a422c49f0b21 0x3fc10048478a52)))) (q (q (q (w 0x212e00c81229093 0xeac0fe80ab0105 0x213615f85308107 0x162a263c4c70c7d) (w 0xc12097c5a7025e 0xeec2a2484f838e 0x60c2c8452b8a56 0x2146130831c8307)) (q (w 0xc1a429c5950b3d 0xd6426548558572 0x4ea2a2c4750a8a 0xafc2d5485390a6) (w 0xb8c42848578592 0x160c1f187be90a3 0x26604c86b68f7f 0x10d235bc4e70869))) (q (q (w 0x80a0d2c1a1034a 0x566182821f02b2 0x133a101c23d0d51 0x1c721b9c37d06e6) (w 0xac440746a981d6 0xde4255471d8afe 0x11ec2a344ab8e02 0xa942c18732901f)) (q (w 0x14b629685468e67 0x2166141810b0401 0xd12407c289101d 0x10fa42dc45f0746) (w 0xa0c100485d82a2 0x128c2b1485f8202 0x35c1c5857090c3 0x40414682008717)))))))) (q (q (q (q (q (q (q (w 0xa36256856a8203 0x58a431c2e50ad9 0x13d421248658312 0x21a625d867290cf) (w 0x1b7a435c1c709a1 0x2b4118486d8b0a 0xb0616085aa90df 0x124a438c4e90a8d)) (q (w 0x101c2a783a30736 0x144c2ba85330c5a 0xc7c0ed82de90e7 0x1341b148758632) (w 0xd8e14c8640809b 0x21de16f86410639 0xc7c18c82db0c81 0x1c3c320872690f3))) (q (q (w 0x1fa14cc8790532 0x7ec13a822b019a 0x16aa03fc22d02fa 0x1eba13ac2790506) (w 0x9ec183472788d6 0xa5c153887690f7 0x5f214bc57d10ea 0x17da153c1d303ba)) (q (w 0x20ba2fbc0f101f2 0x5f2417c5170232 0x10da176c2f305da 0xd8c42848758826) (w 0x7440ed807e86c7 0x8b203fc2e5062e 0x11ac26c422d8cae 0x2e40be48518746)))) (q (q (q (w 0x13f434840b9853e 0x4ea348c4630ff6 0x1ba4428413b8342 0x21e20d0c1e508d6) (w 0xd8e2c180f506c6 0xc2a373c2e10dcd 0x128c2af47fb8302 0x157c254830490ef)) (q (w 0x15fc1cb840c8953 0xbb4345817c90f3 0x21f625184cc8d17 0x119c240850f10cd) (w 0x49c0b448678f3a 0x198c348487f8022 0x1a460eb831a8cc7 0x352440c6cf0879))) (q (q (w 0x45434e41b38366 0x5f434482f08d3b 0x220e1fc887885e3 0x1ab2442c57f0f39) (w 0x1d4c43e46958d2a 0x221e274855e8d5b 0x127e24f81350869 0xd5a41bc475106d)) (q (w 0x157a1f0c3d307c2 0xdd426648898346 0x12e4339437589a2 0x19ce0de887c8973) (w 0x133a43ec1290445 0x3ac335488b836e 0x223617982328cd7 0x136a447c39f0821))))) (q (q (q (q (w 0x3e414b4891873a 0x6ee0dd8308852f 0x1fae0f682370fd5 0x18a2160c2bb0581) (w 0x18ea449c3e3053e 0x14cc03f4895891e 0x154a03fc2610532 0x1f2416f4897853e)) (q (w 0x15ac1c387308f93 0x4042ee48998a66 0x80432d85c48203 0xa7444a86f48bbb) (w 0x195a32dc73105f2 0x136237ac8090912 0x4842154895895e 0x74418b432f865e))) (q (q (w 0x1e8e25d87a29137 0x1e8a440c881087d 0x1e8e38782a905be 0x1b9a1b1c26106c5) (w 0xb74348489d902a 0x98409f887e85bb 0x75e38381d68d23 0x225233dc3270cf5)) (q (w 0x12bc3d943938726 0x1ece25a84f08e0f 0x5f2225c44b0eb5 0x1d6e27a85370ed6) (w 0x1a9a278c4bb09e1 0xfe420344bf897e 0x9d243fc3910ed7 0xd9438a48958b1e)))) (q (q (q (w 0x12fe44c84be86cb 0x153a15ac26d0569 0x534446436586ca 0x6460c8842c911b) (w 0x1b4a44fc1bd04e9 0x127442244bb8976 0x228622f8770908b 0x1a12451c51b0c69)) (q (w 0x144c38e46858a06 0x92e125885e8e3b 0xcba3f5c5230fd5 0x117c383432f8a2e) (w 0x11f60c2847c8e0f 0x91a286c50d1031 0x914419424788a2 0x9ce2858272848b))) (q (q (w 0x1e4a178c29b05e1 0x149424f47938a16 0xa661308298893f 0x209a292c519103d) (w 0x140c2a448198a46 0x1aa612c86a8903f 0x14ea03fc57700fd 0xac42cc453b846e)) (q (w 0x1db410945998a26 0xac404d851307d2 0x1cc443488008edb 0x196e1fd865a8e63) (w 0x20061fa83d1080d 0x81a413c4f90465 0x11242ff4105820a 0x102a2fec6130bfa)))))) (q (q (q (q (q (w 0xe443f245ff87ea 0xa743a0817c8c27 0x13bc2a947418a26 0x9e423e47e589ea) (w 0x177608385dc88fb 0x4f2419c1f1040d 0x14d438a413d8042 0xe661cc840890bf)) (q (w 0x21a604983ab0c9d 0x1c2312c7a30c49 0xccc35580198032 0xc6c0ea864c8667) (w 0x14cc36d85548c9b 0x227c18445558a22 0x1ba36dc857060e 0x34605d80d1104a))) (q (q (w 0x18e1fc806301ad 0x35e20a845b0cd9 0x1ae400d809f0761 0x1e8e28885350752) (w 0x5a40088195024d 0x5d60ba82d88023 0x215a0d4c1a902f9 0x155427842d98386)) (q (w 0x20961ed85751126 0x34602880f101a1 0xb6618382d90615 0x121c3a384f70f35) (w 0x15d41fd87308f37 0x5cc13a47318a66 0x8120b9c6db05b2 0xe941a5427583de)))) (q (q (q (w 0xeac3e1809e85b3 0xf6c3d4807109ee 0x1ac236dc32b0b06 0x1fec10046b18126) (w 0xfa444b47fb8506 0xcc41ab48938a22 0x164373864c8663 0x16615580c90332)) (q (w 0x20420ccc0a10df5 0x3e43df855300b2 0x1661f482ab0b06 0x10ea326c3db0e61) (w 0x59627a844302ca 0x10ee168812b043d 0x154c2a781fb0449 0x1ba112c8270466))) (q (q (w 0xf6c322406f80ba 0x1b0410046fb8afe 0x177a360c1070b96 0x1b9c2e045df8b5a) (w 0x14dc24482dc8b83 0x2a16ec55305d2 0xeb2398c20103e2 0x1efe28883d50752)) (q (w 0x14441f480ef05b9 0x225e27f822a85bb 0x227e13181110421 0xbf60bb817905f9) (w 0x1f0a452c48d06ad 0xcc23e1c51107d2 0x219e3ce88670a6a 0xeb2210c3210841))))) (q (q (q (q (w 0xe1c26b48a789ee 0xed243cc39710f2 0x1eda216c42d1096 0x1ecc3a047b787e6) (w 0x5f23d9c3db1036 0x14dc34e82a70fe2 0x219c233848109ea 0x53c19f8442854f)) (q (w 0x3d4200414f897a 0xe442034443880e 0x1fc603c809e8d3b 0xa9444f84930f59) (w 0x14441ed871509f2 0xe6e1cd84069037 0x1fda3b5c3970ed5 0x144419888a50fd2))) (q (q (w 0xfe420747e987b6 0x12e61fb84b89097 0xe4a16ec2ab05b9 0x7640be439388be) (w 0x58c09e815c83b3 0x1444453855282bb 0x1c9439885ca90cf 0x1d2c3e345cb820e)) (q (w 0x644216473187d2 0xf6c288879a8323 0x1d2e27581a4885b 0xd1234cc3a90d31) (w 0x8ca3cdc34b005a 0xc343c848a5815a 0x219a3c8c4ff0e1e 0xf6c40d82a5064a)))) (q (q (q (w 0xa14401481b8b06 0xa9e15388849007 0x200a453c57f07b6 0x1cbc10b48038596) (w 0x22a6073873a8e5f 0x1f9a452c1511149 0x16ba3f3c14704be 0x1cfa0e7c1cf0b12)) (q (w 0x27437c45af88a2 0x38416587fc8df3 0x4ae095812e8e7f 0x1022097c46f0f25) (w 0xe623fec3f5079e 0x148c3ea439987f2 0xe8c3d483649157 0x14441d483d10a6a))) (q (q (w 0x22be1e88407115b 0x179a458c2610ca9 0x49a2f3c0eb01c2 0x108e0b781670846) (w 0x7f42118043015d 0x4fc32a822b000a 0xaa418683130e1e 0x108e32385530a9e)) (q (w 0xf4411a883b0a22 0x22ce07a85830a6a 0x2d245ac4570bb9 0x17062e080a18142) (w 0xf043d484170f45 0x23401f85c1115e 0x18042fa85e90bf6 0x22cc07d80d90c8e))))))) (q (q (q (q (q (q (w 0x154c15480f50846 0x14d41e885830a22 0x108e1f988628783 0xf0418885110aa5) (w 0xf062c1853507a2 0x160c1e888ad0821 0x160c29a87c30782 0x17061c186828783)) (q (w 0x2d23d1c641062d 0x16341154863810a 0x1b9c18b81d703d6 0x7d41528583023e) (w 0x75e12e87290ebe 0x9740eb83db0e65 0x23402c85f483af 0x182a02cc511010a))) (q (q (w 0x146c28e86110c4a 0x115c02c85dc8b1b 0xf6c30085fb0c12 0x1660eb883b0b06) (w 0x1b6a394c3db0d39 0xe041ed850f0d06 0xe062c187290706 0x1eb427a84f70321)) (q (w 0xcc41ab848d0a9e 0x16428783db0702 0x1661e0858303ae 0xa6413087910f51) (w 0x1e8a0c8c58307b6 0x154c24785370dce 0x9842c181910f5a 0x64628883db00b2)))) (q (q (q (w 0x12441f5869d06ad 0xc5c15c86e70ac2 0x184429385370c82 0xf0403f87ad0aa6) (w 0xf6c288858d04c2 0xeb203fc0590b06 0x1409381670686 0x1e4409f86550d22)) (q (w 0xaa418683130e1e 0xf6c288826100fe 0x1642c1829906c6 0x226c3a0407f8322) (w 0x1fc1528815113a 0xf6c02c82610b06 0x1fe35b855e80b3 0x18220c8c51b0c21))) (q (q (w 0x15320ebc5fb08ae 0x1a6214cc54b09be 0x96441e433187ae 0x13cc27f83668687) (w 0xd9e1fa88ae86c7 0xe062d685d908fd 0xf0607c86cb0631 0x1aea23fc079015d)) (q (w 0x4bc1b5448f81d6 0x80410280ff09d2 0xa1c182412f850e 0xdae2e383f0860b) (w 0x1bc223ec1c708f9 0x1642248c5330ae6 0xf6436b44df86ee 0x153614885e48a97))))) (q (q (q (q (w 0x10ca2c6c2cd0a61 0x102a2e3c4350f16 0xc843cf45d9879e 0x195629486ae8bcb) (w 0x23440b84e9103d 0x1ab42c846918522 0xf2c1e482810526 0x1ab62ba88ae8d33)) (q (w 0x228a35dc80d0929 0x151a36bc3730942 0x1b6e2d688370526 0x1ca62c283a71071) (w 0xa4c0e088650a8d 0x86401786ec8383 0x1922017c1f504ba 0x14a4342855d0d32))) (q (q (w 0x224000464988e2 0x6943ac83028003 0x6943c243038826 0x1acc39246998826) (w 0x6600e80188d67 0x125200ec1d50d95 0x14643be41d587b2 0x1cce1ec888e8e4b)) (q (w 0x1d0604682910401 0xa62392c3ab0e49 0x1f82149c29308ee 0xa2c074429987ba) (w 0x98c0f2816881d3 0x1df61eb83b08eb3 0xec23c2c3dd0811 0x1e2e28c83ab012a)))) (q (q (q (w 0x8de0f682370c45 0x1d72071c0e30765 0x122c44843b38af2 0x6ae0d5856a8c47) (w 0x27a3aec1b102f9 0x65c3ae47918006 0x136e13684db09b2 0x111a372c6e50819)) (q (w 0x141423987a50302 0x1d760e4883088e7 0x7636a801d03bd 0x12520efc39d0f41) (w 0x12561958515082a 0x1dca0d9c1b30ae1 0x104c3a74571858a 0xeac04983b48dab))) (q (q (w 0x1cca1dac5150656 0x1c3c8474f8b0a 0x1e4627683c48ee7 0x1dfa3cfc503108d) (w 0x6c4260477f8ae6 0x1e8e162883e8f43 0x6a2000c08f0001 0x17d20d4c26d031a)) (q (w 0x1e96300826d811a 0x164a406c33d10b9 0x89e0fa8213044e 0x53436981b10465) (w 0x1b3c38683568363 0x14f421f843d070a 0x7d41d585010d12 0x5e40bd8517082a)))))) (q (q (q (q (q (w 0x5e404a822682f3 0xeac280827104de 0x5e628b81f5082a 0x109c0cb8095042d) (w 0x10540a6817d023e 0x5ee0bc851703ea 0x159c21384850f41 0x8bc280817d0416)) (q (w 0x1e403e81b10466 0xe140bc851703ea 0x10540bd843d087e 0x109c0cb821680fb) (w 0xd5a105c517023e 0x1492113c67b0a6a 0x2042808227077e 0x82c0be84bb0362))) (q (q (w 0x10fc21e838500fa 0x1054003817902f6 0x22003c51703ea 0x1f600481210d56) (w 0x116c0038415101a 0x47c1578216800f 0xf942ab40818a2e 0x1a5c08f873c8243)) (q (w 0x1cea08fc5170dce 0x146c31c417984ee 0x24404b800882f7 0x54419f87c08363) (w 0x3a60e280e88417 0x89e192839d0695 0x151c25483610cdd 0x14a428d85030dc6)))) (q (q (q (w 0x140c29485490776 0x9be31f86eb06fa 0x4ee110813b0445 0x1ab2138c5190b91) (w 0xb84458433f87e6 0xe76287867a86c3 0x18a1dfc2a1113d 0xf641cd406381e6)) (q (w 0xf9629c84228737 0x16320efc46503bd 0x144409043f38a46 0x47e170811e8243) (w 0x1932211c5730f65 0x8e421d44278a22 0xb762c082dc8473 0x136a21dc257091d))) (q (q (w 0x1444412443f8352 0x123e2bf8878890b 0x20ca254c5130cb5 0x142435944bb8112) (w 0x1406229864889b7 0xb6c37386411015 0xeca16dc1470fce 0x9840b4450f8746)) (q (w 0x14e43db452583ca 0x15941d9453d8af2 0x1a240d3843c8767 0x62433b41a789ea) (w 0x151e281828f0f3e 0x20dc36d83cd0d09 0x173c1a785290a06 0x60420e434f8b46))))) (q (q (q (q (w 0x8ec2858204879b 0xac4064454983da 0x1b9c115456787c6 0x142c3e5458184ba) (w 0x9ac13482208b1b 0x164e2bf87ac84d7 0x1dd22e4c0930fc5 0x38438d45cf874e)) (q (w 0xddc1bc88a28c73 0x8f611e854686f3 0x176214fc29f0f8d 0x113c37e454787ea) (w 0x17661ee87b0889f 0xf4e05d83d30789 0x19261d483cf0f51 0x5c214ac0470529))) (q (q (w 0x2ec0d9465b8236 0x1b740f541b38a72 0xc7418c818d0356 0xff42b6418d85ca) (w 0xb4c02f41ab8a72 0x13fc39787c680bf 0x144c1d883e709ee 0x7ae04d83e90562)) (q (w 0x6d218cc33b0691 0x112420d43fd8296 0xb4c3a645138a0a 0x63e154818e8a73) (w 0x62e23d818b0f3d 0x16da154c5790c4d 0xcf43bc456d8b46 0x16de1e386848b47)))) (q (q (q (w 0xca20ecc1e303b1 0x142440741e3808e 0x161407a86448653 0x5f4344867e8cdf) (w 0x155e27985568cf7 0x63232dc0470cb5 0x762be8297003a 0x5a40b8802b02a9)) (q (w 0x4560ee8467022a 0x5561fd80f10f09 0xae4175874d0bf1 0xa5e2598356831b) (w 0xe5c2b781a909ad 0xf7c1ab83f70966 0x221424086f107a2 0xa4438b43f78a66))) (q (q (w 0xbac12285f888cf 0x1a9412342458572 0x18020f4c1b703d2 0x12bc30542478d2e) (w 0xbae222844909b2 0x1822259c3770865 0x117c1d9467f88a6 0xf3c14b43b38746)) (q (w 0xa5e154839b0ade 0x6820fbc1f70c01 0xf7c1ab41a18746 0x96418343d187a2) (w 0xa96152860087bf 0x1522344c35d0d19 0x1a5c36586010f4a 0x304039454984ee))))))))) (q (q (q (q (q (q (q (q (w 0x1ce03080ed01aa 0x1802060c3d70d79 0x37c05a40ed856e 0xade1fa83d281bf) (w 0xf4e07c83dd0815 0x1c21ebc3c709b5 0x10861e385430842 0x180226dc3d90c85)) (q (w 0xac1a3454384ba 0xa5424b40318062 0x11ac3d7865b03c6 0x161402c826103ca) (w 0xa443cf41e38746 0x190e2798232852b 0x188a32dc51d0c15 0x1b1c1a041e183c2))) (q (q (w 0xf6433786830802 0x16141a883530736 0xd5a311c0030746 0x161417283e50f72) (w 0x3c22f87f28d1b 0xf3c34180710682 0xcb400183a306ae 0x1ab619c885a8d4b)) (q (w 0xc3e18783150f55 0x11bc30786850c21 0xf1c002830f09ae 0xe14207862701ea) (w 0xc1d185850f32 0x1ab40f180590d1a 0x1bba001c32d0d4a 0x9dc148860104ba)))) (q (q (q (w 0x183c2fa86110ab2 0x11941e380590c2a 0xc0098683068e 0x1a341d185d9065a) (w 0x103c1de84108007 0x183431180028027 0x134c25785fc8007 0x14920f1c4450fde)) (q (w 0x5dc0ca84c3028e 0x11ac4288727092e 0xc3e2c2805903ca 0x1a2423c87030099) (w 0x117c30586d10796 0x704451849909a6 0x75c01f86eb059e 0xfac2fc85e90bf6))) (q (q (w 0x1ca4304830f0a52 0x192430886270cde 0xd541dc83e5079e 0x20742fa83a30b0a) (w 0x13602c860f0a06 0x106c1e583c90e55 0x70628186850896 0x6dc118817b09ad)) (q (w 0xfc1a381630052 0x242f4833b0062 0x97443685b501f6 0xc8420c87410c02) (w 0x16430783a30b0a 0x11bc2fd881d0bea 0x12dc03383fc82f7 0x2418686970626))))) (q (q (q (q (w 0x21b428c85b50d26 0x196430080ff04ba 0x1802033c5fb083e 0x191436f83c70cce) (w 0x140c40e85f50b0a 0x16430786110a52 0xbac3e786e883af 0x16140f288510726)) (q (w 0xce4305425d8746 0x9742fd81e308a2 0x134a0f1c3a30b0a 0xcec1c2804b0bc2) (w 0x19c305425d8746 0x12c01586091142 0xd141a483210656 0xe8c2c2805904ba))) (q (q (w 0x11bc2db86268057 0x7944288727070e 0x140c2c281e30056 0x3ec30880590c1e) (w 0x5ec0e0402b83ae 0x17ec304860b00ce 0x1114235846508be 0x20742fa86110056)) (q (w 0xdbc02c860f0a06 0xac17287b88057 0x18342c2804d06ae 0xcac0d0402b8006) (w 0x14641df82db092e 0x1c9c235805903ea 0x1802026c58503ca 0x20ec11a804d04aa)))) (q (q (q (w 0x2ba015c60d0056 0x1e43f88401005e 0xe6c1ec84db0cde 0xd4c1a88585103a) (w 0x78411684c2809b 0x11ac331836110a2 0xd442c2826103ca 0x54c0d786a280cf)) (q (w 0x19c36382330c6e 0x27c3b981fd0756 0x19bc20082e50432 0x20741cd83d909b6) (w 0xac1a88353009a 0xe30685850006 0x1e7c015c1890401 0xb542c8404d851e))) (q (q (w 0xd7c0054067859e 0x16542d982d68017 0x54e274879280f3 0x1cb42e280850841) (w 0x1724004417b820e 0xe8420841898f62 0x54e0a982048343 0x7060c483a50b45)) (q (w 0x1b0200ec0f90039 0x13ec40641d787ae 0x63e172818e83c3 0x19e20f1c2e310dd) (w 0x322116c4710a12 0x142434a425d8536 0xaec43d42d788e2 0x7b411f81588577)))))) (q (q (q (q (q (w 0x8fe1d4877c82b3 0x35603082f901a9 0x354062805305e1 0x27400c8806818b) (w 0xa2c2fa40198e92 0x3dc0d042db8c0e 0xb8e297836a8343 0x8da175c4a1106d)) (q (w 0x1ec0044237850a 0x1f6a03dc01b078a 0x1d1c38a42f18482 0x172217cc3db0f52) (w 0x1ffc1a5430f87ba 0xc62189c32b0c92 0x1ec218ac3570ffe 0xa8c300431987d2))) (q (q (w 0xf541a9885e8547 0xd4e1ff838a8673 0x143a1aac4ed1021 0x141c11b436188be) (w 0xdbe1b78336846f 0x1ad21c2c09b0c01 0x7e4300438b8a16 0x26e04d825c83f3)) (q (w 0x1fea12ec2f70355 0x18021c9c0e7011a 0x47430042ad855a 0x4460888600823b) (w 0x1802108c2110c01 0x84c3004215842a 0xa8615086008427 0x180210bc2170c01)))) (q (q (q (w 0x7fc04f420f841e 0x25e04b8600813f 0x1802048c0910c01 0x2743004095812a) (w 0xe8628c8600813b 0x18021dcc5170c01 0x45c300426384c6 0x97e12f8600822f)) (q (w 0x18020fac1f50c01 0x7fc13341198232 0x48e0ff812284cf 0x1802093c1ff024d) (w 0xabc30042b18562 0xef63168600855f 0x18021dfc6930c01 0xa6c30041ad835a))) (q (q (w 0x86610c86008537 0x18021eac69b0c01 0xa7430043d78d7e 0xf963af8600853b) (w 0x18021fec7570c01 0x18ac30043ff8c42 0x106e3c086008833 0x1802210c7050c01)) (q (w 0x83430044978c8e 0x12860ff87bc841b 0x1802257c64b0c01 0x7fc41544b78eee) (w 0x143e38e86008987 0x180228bc8730c01 0x1db43004519905e 0x12a625486008a4b))))) (q (q (q (q (w 0x18022acc5990c01 0x108c300432f865e 0x8960ff82248847 0x4215ac1ff0569) (w 0x206c300401183fe 0x168e0ff87f08b33 0x18022d9c78b0c01 0x1c9430045b58eb2)) (q (w 0x9c613886008b6f 0x1802017c02f0c01 0x1f4300411f823e 0x206040860080fb) (w 0x1dca0d8c1b10c01 0x1be430041ff83fe 0x1e00386008b8b 0x18022c0c5810c01))) (q (q (w 0x7ac30045678ace 0x316062860083d7 0x180200cc0190c01 0x26c30045e18e8a) (w 0x4be283812e8137 0x19e1f783ed00cd 0x157c30e837d06d5 0x7a430545fd8a52)) (q (w 0x2ac00441e98aca 0x23c0824565815a 0xaac1368204820b 0xfcc3c6460184ee) (w 0x3e42a586c487e7 0x18221e9c57d07a6 0x1134229860b092a 0x60a24ac4c5088a)))) (q (q (q (w 0x133429582690ea6 0x18d431f879f0aba 0x14a4281851b0a8a 0xb3c16a834e8307) (w 0x9a61f683ef06d6 0x19aa120c2410ef5 0x13ec3e242cf850e 0xd2c01684b700fa)) (q (w 0x1ada016c5b7068a 0x35414d407d89c6 0x142c0a940c5818a 0x7fc007800881ab) (w 0x1ea418987e10756 0x54e148838a801f 0xb562c281e50e4d 0x208a1a7c5790fad))) (q (q (w 0x2dc00444b781e2 0x6160c283cc899b 0xb5c3a8800d0b39 0x18fa16bc4710e5a) (w 0x181a1e6c6eb106a 0xb44307860300b2 0x146c43b44e38592 0x63e2bb818e8a57)) (q (w 0xc9c24184650849 0x120e098867c864f 0x13522cec49b0c19 0x17e226ac6a70352) (w 0x180430740dd81ba 0x44416f45498a92 0x98c12385b5062e 0x2a2dac1e50af6))))))) (q (q (q (q (q (q (w 0x107431986590112 0x2e20984490a0a 0x1b403580e5009d 0x171c1a6878f06f6) (w 0x16c42cb85c3039a 0x1dc2c7858b0566 0x12402185e90012 0x4340b58035008e)) (q (w 0x16d400580ff0216 0x4a409a813708d6 0x112420986cd05ce 0x7940ab86031042) (w 0x182c25a84990c0e 0x1522005c60d095a 0x3e42fa404f83da 0xc6c248860f0b1a))) (q (q (w 0x18342bd818d009e 0x7b428382491042 0x4540be404f8c06 0x1824027826303ee) (w 0x79425684b50016 0x794428860d0c0e 0x2e30686070af6 0x136c01a80db10c5)) (q (w 0x1b141a385f90f06 0x1c042b7833507f6 0x144c2fa8321048a 0x182430583d30262) (w 0x135c237846508be 0x180c124857b09b2 0x7a430140358bf6 0x77c362404f8bf6)))) (q (q (q (w 0x91439c82970c12 0xd41d984990c16 0x17ec301857b0746 0x1834303800b009e) (w 0x2c00186068017 0x1e5c39983568017 0x17e201ac0f50a8e 0x148c30680350faa)) (q (w 0x215411940358c06 0x1ae1ca8742809f 0x9b42fa81530c1d 0x1b61ed83c704aa) (w 0x13ec1d58333013d 0x145403683ad00e2 0xd5a036c4650656 0x2419380430fb2))) (q (q (w 0x172427d83a90942 0xcac28a83ad0132 0x1b41ee806d08ca 0xcbc27d83fe80db) (w 0x2663c1860280ef 0x1dc00483a30f35 0x1194195806d0b6e 0x1de1d4835680db)) (q (w 0x1aa06dc6570ad5 0x150c118406b8082 0x15e43dc40e5823e 0x45628387ba821b) (w 0x9d2013c0270271 0xb24430411f84f2 0x14404b80c8826b 0x4de2bf840c80a3))))) (q (q (q (q (w 0x171a09cc1810ced 0x157c2ca84e70b7a 0x1f20a9c5210a62 0x1f629087530336) (w 0x8e10f8023085d 0xba2019c0650065 0x1c5a032c57f0562 0x1e9c20c827704da)) (q (w 0x60630883db0cbe 0x17e20c6c5230a71 0x21fc1f5809900be 0x86c41d83570d3a) (w 0x125c29a81810a46 0xf6c1528867064a 0xe1c1ab405f8b06 0x16640f2862710a2))) (q (q (w 0x14d4192832b00be 0x160c152849710ce 0x794428405f87b6 0x736289860a8337) (w 0xbf418b81650c12 0x156c3d6846f0926 0x86c43f83830302 0x1fdc19085370c82)) (q (w 0xe1c0cd871509ee 0x160c28883510d3a 0x21f40da416587b6 0x19040b2830d0e1e) (w 0x60429187150a6e 0x17c0f6823b0a22 0x2641c4881306a2 0xe1c0cd821b10fe)))) (q (q (q (w 0x5962c183db0d3a 0x3e40b28469001d 0x17c1ed85831026 0x6d632487e882cb) (w 0xce43ff84430821 0x77e28883db0b06 0xc4438781af0021 0x66c20085350aa6)) (q (w 0x191423582d503ca 0x6d40ef86270cde 0x6042ad858302ca 0x4602f851107b6) (w 0x160c10d84c50069 0x177201ac05f0302 0xd2422286090476 0x3ec34181ff0096))) (q (q (w 0x204c042838301f2 0x77c1db869d0722 0x6042ad8583006a 0x442fd805f07b6) (w 0x1f0c2e0809e8023 0x13dc1d587ff0d3a 0x1ea432487e1036a 0x160c1ed805f0022)) (q (w 0x12fc26185528023 0x222410f40358a66 0x17ea025c2d10a46 0xeec1f8405f8a32) (w 0x4402c860282cb 0x16604286688023 0x60629985750a9d 0x17a20cdc2590e31)))))) (q (q (q (q (q (w 0x66c2fc80f30876 0x1fd4104861104ee 0x6be2bf83db01b2 0x1dfc0dac6c50551) (w 0x9643b041df87b6 0x7a60088607058a 0xd5c28987070c15 0x219c23785350642)) (q (w 0x7a42c987e50aa6 0x1824322842d01b2 0x18442bf851107b6 0x1bea0f4c60303be) (w 0x7a415385fb035e 0x44303857f07b6 0x220c447835683d3 0x14d42b082cb0bf2))) (q (q (w 0x644308879d0a4e 0x44303857f07ee 0x17d41fc80dc8323 0x181c0c883e307a2) (w 0x181a06ec3eb0022 0xfdc30880110336 0x17e20cdc2770afe 0xf441cb819b1096)) (q (w 0x19c42fc419b8afe 0x9642478883036e 0x184424080110c0e 0x6420fbc57f07ee) (w 0xd5c1cf813707d6 0x66c3ce853503ee 0x37409b41918afe 0x179a06ec191073e)))) (q (q (q (w 0xd5c247888303b2 0x1e7429a853701ba 0x120400886070afe 0x39c2fa40dd8322) (w 0x64406e83e3026f 0x17ea06ec0110c0e 0x4430388a7035e 0x376240859301ba)) (q (w 0x17ea0b8c1710bf5 0x5b42fd41198232 0x64633285fa82db 0x15c40cdc37d0bbd) (w 0x21da0d7c4e909ca 0xd6c17141f789c6 0x1a0409e81628413 0x4fc14d413d820e))) (q (q (w 0x58e12f81f50456 0xbd402983dd0135 0x6ac1ab409b8cae 0xfec2bc810d096e) (w 0x6cc3ff87848357 0xbdc06c83fb0356 0x39c2fa80e10bf2 0x31402280d08357)) (q (w 0x4dc0d880eb0bd2 0xbdc45280ab0012 0x6ac06c81f507f6 0x31607085f88157) (w 0x13b41a940ab8156 0x474064821707c2 0x6c405b800900ae 0xfec069868b0536))))) (q (q (q (q (w 0x7d417b88a5111a 0x14405e800880af 0x31c064805302fa 0x5340d8829b07ba) (w 0x26c11940bd82a2 0x15c2f381f5017a 0x4dc0d580d90156 0xbcc0b1842080af)) (q (w 0xe841c2841b0426 0x4dc06281f507ba 0x11e434485128137 0x122403240ab8a06) (w 0x2040f540bd87c6 0x7d409b80bd070a 0x209c24681208103 0x2e4034814b06ae))) (q (q (w 0xf8c15883850182 0x1a60f582ed015a 0xff406380150999 0xac428881b10ace) (w 0xd5a00ac06907c6 0x1944418535090e 0xbfc04080150a1e 0xf8c04d825f01b2)) (q (w 0x2440634015826e 0xe140634065816e 0x2b4031835680d3 0xe1406480550012) (w 0x19402880690176 0x14c1c280c880c7 0xd5a031c06305da 0x173c1fc83f500aa)))) (q (q (q (w 0xa6c176807300c2 0x18a02ac3a7055a 0x36409b805507ba 0xd5a02ac0eb0bd2) (w 0x1861f085ff0342 0x36403083f90fa5 0x15402b8587026e 0x136a030c2ff002a)) (q (w 0x102c1fa8357070a 0x1c2f5406387c2 0x36403140658bda 0xbfc00a8587026e) (w 0x1a12031c05700aa 0x1b941e38301098e 0x1a606c838d081a 0x21ac24d847100c9))) (q (q (w 0x18c1fc80690fda 0x17bc2f985f108b2 0x5402a858700c2 0x97c2fd805705fe) (w 0x5606280eb0136 0x17ea02ac3591051 0x148c11c405788d6 0x18e1d085e080c3)) (q (w 0x62032c0f30731 0x147c10140198742 0x1ce0fa858080d3 0x8a040c24f0229) (w 0x94408240238a3e 0x26e07082408123 0x62a05bc5750951 0x67c03e40bb8a0a)))))))) (q (q (q (q (q (q (q (w 0x2f625182ea80fb 0x1402062c28701a9 0x144417c40c78a36 0x34e2b984d481a3) (w 0xb3a03dc3a900f5 0x5ec0eb40d5849a 0x4560ed85fa820b 0x17ea08ec1dd0bf5)) (q (w 0x4442fd41138226 0x4860e885fa8223 0x17ea09bc1e50bf5 0x11a42fd414b88ba) (w 0x58e23085fa829b 0x17ea0bdc4630bf5 0x98c2fd418b84c2 0x6860f385fa833f))) (q (q (w 0x17ea0d5c1d30bf5 0x10c2fd40498092 0x45e08b85fa8087 0x17ea0d8c25f0bf5) (w 0x5042fd413f827e 0x50e0a185fa8283 0x17ea0a4c1490bf5 0x46c2fd4147828e)) (q (w 0x11e02385fa8237 0x17ea0a2c1450bf5 0x59c2fd416982d2 0x5be0b785fa82cf) (w 0x4920b5c16b0bf5 0x55c091412582ae 0x6ce0ab82648247 0x99a0e8c15708d9)))) (q (q (q (w 0x146c3aa415782ae 0x76e28482d683a7 0x10ac21281950245 0x13602680788247) (w 0x6ba0cac753039d 0x88410e81f30346 0x14a416285710652 0x8ac08986e6835f)) (q (w 0x85a089c18b02da 0x6ac0be41cf8742 0x9405a41dd823a 0x51c0c586ec83cb) (w 0x7ae0c5822a83cf 0x9a2082c4710209 0x126c3ee86f30a8a 0x4242dd42038a52))) (q (q (w 0xa1c0eb421d88ae 0x41210fc45704a6 0x1102082c45704a6 0x1aaa118c33d0292) (w 0x52e0a584150236 0x22a200dc01b0b45 0x221c3a642398516 0xa5211dc24905a6)) (q (w 0x7ec089424188e2 0x454090812702fa 0x5ec0a3816f02da 0x5b613f82748227) (w 0x5a611581a902d1 0x137a01ec03d1085 0x157c1738635034a 0x14a429084130da2))))) (q (q (q (q (w 0x11ec085841c82fb 0x4fc039410b8a16 0x69a039c2a1048e 0x122c26b41a78d0e) (w 0x27c1b141fb873e 0xfe41ab409f83fa 0xf3c3ff42458a8e 0x1b14128c40f0816)) (q (w 0xe1c200425f8a96 0x103c00984d3048a 0x4441df40138e9e 0x98628881b1055e) (w 0xb7a00ec18b0039 0x1d2c0ba4115822a 0x59a0bac16d040a 0x18120b3c2290352))) (q (q (w 0xf020d4c51d0a3e 0x8a607c831d0242 0x18ea131c67f0c19 0x12b42b986f501a6) (w 0x1b1408e81fa81a7 0x10f427a856901b6 0x15e40b184ad028e 0x13f40c7867a81b7)) (q (w 0x79c3888841112e 0x15dc172818b028e 0x1dbc0ee837e823b 0x12b41fd85d10c5e) (w 0x58e2bc853d02c6 0xe720c7c0110c0d 0xe3a0eec41508b6 0x1bfc10b41e786ea)))) (q (q (q (w 0x1b142074097812e 0x15d419f86d90ffe 0x85e0e3809a83f7 0xa341b0845f034d) (w 0x69e1d18579095a 0x11c0a6811b02e1 0x5c639a80688237 0xb140ac80231129)) (q (w 0x18428f82530a0e 0x9601280a880c3 0x1e1a054c4f90aad 0x7b429d80a509ba) (w 0x566126808d050a 0xec2126c2fb0569 0xfc06f401b8036 0x94e1ec835681bf))) (q (q (w 0xc84132c04905b1 0x29e053833684cf 0x194a132c26501f9 0xb8409086e10236) (w 0x5ec20a880d1102 0x13b41d7411b828e 0x5563ff815484d3 0xe8c036825f0025)) (q (w 0x215c0dd40138b0a 0xec2c5858f0b4e 0x176404180088077 0xce19d80328377) (w 0x1cc201bc0370075 0x3240a5801706aa 0xee2be825e802f 0x1ae3df806b06ad)))))) (q (q (q (q (q (w 0x20c004814503c5 0x11c02180088107 0x9d63fe835683c7 0x5aa13cc80106ad) (w 0x5dc0d58141024e 0x21a444981e30012 0xd5a0a0c06d0632 0x1e6c1a041778ed6)) (q (w 0x214c0b841ab868a 0x8c42941718b4e 0x183c3d386068047 0x1fac0518060851b) (w 0x1d4c1b9836a80c3 0x17f405e80791146 0x1a440b684750792 0x954283808d052a))) (q (q (w 0x10d2051c5290a36 0x8aa013c433004e 0x63c30740bd827e 0x6f42648026852b) (w 0x11dc2758175060a 0x21c41024175840a 0x7dc01342978a0e 0x126c28e84e909d6)) (q (w 0xa6e358800883ef 0xa5a005c00b0c21 0x18ca015c28f0056 0x47a0c3c717030e) (w 0x90a08fc24f0a0e 0xa0c12785070272 0x42e209810a8273 0x79e1c081e709a1)))) (q (q (q (w 0x141c0f7827d0409 0xb14011867c83df 0x52c1da80088047 0xdcc104852a8487) (w 0x4d41648343099e 0x4d60de86730946 0x5ec0a3804902d5 0x6dc07f86030bd2)) (q (w 0xa142f1866b0402 0x2234260420184aa 0x2b4118803309fa 0x6ec0a3880d0086) (w 0x17d42fc860302f6 0xcc07382008067 0x702019c55b098a 0x14442fa85e902f6))) (q (q (w 0xd0c40181cb07b6 0x8c019c2550066 0x1752011c255023e 0x2cc0b9858f003e) (w 0x8c042808f0112 0xd2a011c255026a 0x5ec1d5836903c6 0x3442aa87e90ffe)) (q (w 0x15d419f84b907b6 0x8c30885330ff2 0x131414a860b0c1e 0x181c00186028047) (w 0x93400d8224815b 0x14d440084050282 0x51c3b8807706ae 0xf6c0f48645080e))))) (q (q (q (q (w 0x15c2bf8511085a 0xbfc2ad860d0746 0x183406d81e88167 0x182c30780b30c22) (w 0x90a011c023052a 0x98a059c415101a 0x78c19e83130e12 0x14442ec830f0012)) (q (w 0xd9c2fc40d1888a 0x10b43b883570c72 0x180c30681470afe 0x39c304879508a6) (w 0x3442fa800f050a 0x111412a829507b6 0x506307860b0046 0xf4430487c91131))) (q (q (w 0x2c2bb862508a6 0x5ce30885110c0e 0x52c40686b90011 0x18342298609082a) (w 0x1444299844501a6 0x9b429d40d38c22 0x180c32f80d104ee 0x504308817301a6)) (q (w 0x141c011860b0c1e 0x2cc3da83e08047 0x552059c17b082a 0x1b9c0f540d18662) (w 0x12f40ee835681a7 0x240b58231024e 0x1ac4090814303c6 0xaac05c80c1002e)))) (q (q (q (w 0x17e430380ef05ba 0x5ec0bf88ab0272 0x3fc350401787d2 0xa34141882d0cee) (w 0x21413680170c22 0x8c12a8507030e 0x5e0f6860b02f6 0x46c0fe81e30225)) (q (w 0x2b40c580d3098a 0x2e630181470c0e 0x1dc41d1857f04f1 0xcc30640c1885a) (w 0x51c0bd85f90182 0xa0c12a87df0c06 0xce0bf855b0172 0x9b432781e10ba9))) (q (q (w 0x180c0bd8033010a 0x3c1b482648067 0x12143fc81fb084e 0x195c08e880907b6) (w 0x5c30180330c22 0x182c0bd802302fe 0x24403040178c1e 0x35a011c1ed0a0e)) (q (w 0x57409e860901fe 0x92c09a85a70b42 0x95422c81c7023e 0x15fc45a86088067) (w 0x954019860d01ba 0xa7a019c02307b6 0xbec383814f06d2 0x197444b80770aca))))))) (q (q (q (q (q (q (w 0x9a418c815109f6 0x175438584db00e2 0xcc042826d0fc2 0xf6c0ab80230c06) (w 0x5c2ad82950022 0x1641db40238c16 0x197c3f482770c12 0xcfc0ef85750972)) (q (w 0x5c0118611031e 0x116c00740178c16 0x5e00b860e801f 0x129c09684e300fd) (w 0x2d2011c4510a3a 0x6542708037004a 0x13ac0f881f710ae 0x7bc2f1830709d2))) (q (q (w 0x8dc1c980811006 0x954046828501ce 0x139c25940258a3a 0xb142b881530ac6) (w 0x9c25284368067 0x16542cf85ab0b72 0xfc42d285d2806f 0x14bc21983770b8e)) (q (w 0x157c2b1834309ce 0x1474253807d0592 0xde42c803680b3 0x4e401981e90b39) (w 0xc4a019c51d0436 0x47c01b4061829a 0x21d201bc4130a3a 0x167c2de807706de)))) (q (q (q (w 0x214000870b07ce 0x7c0308609006e 0x21a42ec81e30012 0x147412a80250bea) (w 0xa5402c82950066 0x3743064001802e 0x11242268609004b 0x792000c0170002)) (q (w 0x20408084eb0072 0x1144046828501ce 0xce28e82550a0e 0x113c318835b03cd) (w 0x9422881c70936 0x66418440378c12 0x3ac0e280b502c2 0x16ac2df8037007e))) (q (q (w 0x180c011824b023e 0xa5412a84510906 0xdc04287e0806f 0xcc2fa83e30c12) (w 0x872019c2950046 0x112c1af85cb08fa 0x41c20f815f0976 0x114401182950066)) (q (w 0x40ab82550a0e 0x600b829505fe 0x136c06182b50069 0x1ffc20386c50efe) (w 0xcfc2ba81fb032e 0xf6c30881810c52 0xa5417f80010a22 0x20a000c0170862))))) (q (q (q (q (w 0x152c12240178316 0x4307402384a2 0x141c0b6804c8003 0xd60a687d08067) (w 0x8a01bc7cd0145 0x18442be803981ea 0x16630385f9009b 0x1a82030c81d0c0d)) (q (w 0x8405a407d82f6 0x169c0b8873500d2 0x114c28681830946 0xa3c07f807d08e2) (w 0x141c0b687170c66 0x8630581ed04aa 0x17d42fc87b10535 0x4ec32a801f078e))) (q (q (w 0x3fc06c80b100fa 0x169c31980210b42 0x8f413b827f0096 0x7b43e6860b0e2e) (w 0x4294851b04aa 0x18240c5811a8043 0x1a6303804b8c06 0x16b430e85d702c9)) (q (w 0xac251827f00f2 0x1a140c1855d0f3e 0x182c034847108a6 0x156c12a84c50042) (w 0x402c85290a36 0x18603085f48043 0x183403087cd0159 0xd5a010c0010042)))) (q (q (q (w 0x184c1348077056e 0x17dc030c3dd09b6 0x21404685f50bf2 0xd430440218042) (w 0x18cc034c0ff006b 0x126c0c1847108de 0x1a41034079889a 0x1e401981a509d6)) (q (w 0x1f740c1846f08e2 0x954283844d0936 0x4a019c0590a3a 0x181c2fc805701ea) (w 0x150401980138c1a 0x7b440c83f28067 0x176400b406984aa 0x181c2fc860304da))) (q (q (w 0x14a424d827300d2 0x40198089011e 0x150402c80130042 0x12c30540138002) (w 0x13bc0c440178c0e 0x5ec1188147087a 0xf1c30585f50c06 0x9040c186850932)) (q (w 0x156c00b847108a6 0x4c00088ab098a 0x8609b8660802f 0x5c019c8ab0159) (w 0x19c36440178026 0x11343ee854504e6 0x12e29485070936 0x4c00080170066)))))) (q (q (q (q (q (w 0x17d413684668027 0x4308803b01f2 0x11bc2388034802f 0xa443a0829701fe) (w 0x184400e85f504da 0x180c262800104aa 0x4c303800b002e 0x31408f81748027)) (q (w 0x5e22682870a0e 0x1cfa00ec0f100c1 0x74136403384aa 0x182201ac0850bf2) (w 0x1f8403884950bca 0x15042fa83dd09b6 0x2140008013050e 0x136c0da4061811a))) (q (q (w 0x17d430683dd0c22 0x403080350066 0x18604680850026 0x15c1d1822704e9) (w 0x8c30981e30b0e 0xf7400e80f10126 0xbfc2a085f50bf2 0x1a601980678ab6)) (q (w 0xa1c12a88490d41 0x5ec03080010026 0x1594067864280f3 0xfd41e287fd0762) (w 0x9a41ab8077065a 0x1ea03ec4db00e2 0x1ee119882709e6 0x6e00d80cd0f21)))) (q (q (q (w 0x1dc00d885500f5 0x7fc0a3825506ae 0xa1c0738409017e 0x6e000801300d2) (w 0x11c2b2809f009d 0x1f40bd801b044e 0x90430683a31142 0x51c12a80bf00f2)) (q (w 0x180c01985f90c16 0xa1c28380e70a76 0x4009806100d2 0x159404f82328037) (w 0xd5c15c8227008e 0x94a023c3f5060e 0x11c00d804f879e 0x1e4120860d1142))) (q (q (w 0x954305817b028e 0x39c29d8603017e 0xcc2fc82870a0e 0x4009806100d2) (w 0xf2c15f817c8037 0x1b8c1ef810b0792 0x4ba023c2870892 0x11c304814d0656)) (q (w 0x1a407382550036 0x6e000801300c2 0x1b4154853f009d 0x99c2f4404780ae) (w 0x11c422980d50ece 0x14540ea404f850e 0x182420a800f0656 0x42a0817b009e))))) (q (q (q (q (w 0x5a034c60d0026 0x1a4305865b0e2e 0x17e41fd80470c1a 0x4c143854104aa) (w 0x6c30880610002 0x6ac19286c4802f 0x1b429f804701b6 0x9a03cc0570746)) (q (w 0x2114102807b89d6 0xf241e5819d057a 0xe2c402830b0056 0x1a4305865b089a) (w 0x56430180790c1a 0x9542838611002e 0x18400082870a82 0x4c07380bf0036))) (q (q (w 0x2cc0278608802f 0x180c03c860d02f6 0x184414385070a76 0x132403d404f8a82) (w 0x6f415e80c5040a 0x113418583df0056 0x1834027860b0cb6 0x38429d860300f2)) (q (w 0x141c30880d10bf2 0x17d4143854104aa 0x4c030801b002e 0x36401140138002) (w 0x71c019830b0bf2 0x1824036860d0b0e 0x95417f8287043e 0x182a00bc55b0a82)))) (q (q (q (w 0xfac3cd86c908b6 0x17d41ee87850312 0x192428a87ff006e 0x414304802b0656) (w 0x8c2c2860d08b2 0x95401a85f901ea 0x4c00b86070a52 0xf1c007401b8002)) (q (w 0x12c34886090c16 0x2fc45580ad020a 0x6c0008013002e 0x105422d81228047) (w 0x1824305832b0a2a 0x176430681050096 0x6c01185f5103a 0x4c00080170c0e))) (q (q (w 0xe6c0868356802f 0x15e41fd825d05ee 0x18441a785e88037 0x115c0eb40238746) (w 0x2c143806d0c12 0x4c00082550c1a 0x1b0c2fa4033802e 0x1640688035838e)) (q (w 0x42fc82550c22 0xde0098033002e 0x95414380e10e75 0x81433a860a8097) (w 0xac1e3800f02c2 0x182401f85070716 0x17a40e4803d0a9a 0x17d4148845901f6)))))))))) (q (q (q (q (q (w 0xec07c826d04aa 0xdc02586070c22 0x5c00080130066 0x3e07d803a8003) (w 0x78c3f987130b99 0x194407e401380ae 0x14fc1ab825f0342 0x58c1d983610026)) (q (w 0x1b402b853d0af2 0x116c35d802c802f 0x420a83b90656 0x19b427d87f68057) (w 0x183c08c832b029a 0x5340b440338002 0x17c0d881f50232 0x71c3d140378002))) (q (q (w 0x14942fa80e7004a 0x44019821b0366 0xf6000860f052a 0xf430881790cbd) (w 0x6cc29285f501ce 0x9414a80110436 0xf600080330c1e 0xfe00083850fc1)) (q (w 0x1ea4106846f089d 0x940e3832b0fc2 0x1ac07e40258002 0x2424680b703f6) (w 0x16dc04e820d0c22 0xcac3f087a9004a 0x180c003860b007e 0xa541ed8011007a)))) (q (q (q (w 0x46000860f0066 0x181c08c83e50c05 0x4412c825b0492 0xb2008c0010c1e) (w 0xcac0a686490ffe 0x25410a40258002 0x1b4306402d83f2 0xb6000802c8067)) (q (w 0x17e42fa83850039 0x1504015403d8002 0x85c361803c8057 0x940088033038e) (w 0x88c2de80a6807f 0x11dc1bc84eb0b2a 0xb440c18439086a 0x4c43ee849b059a))) (q (q (w 0xcc28f84590c16 0x3c2f4404b8022 0x1164098875d0c22 0xcc02586070c16) (w 0xcc262802a801f 0x9401f800f0022 0xe1414c400f8492 0x3c30140258002)) (q (w 0x240a280368057 0x17141dc802d0067 0x408c81f50362 0x2401880e4806f) (w 0x17142db87ff0aca 0x150c19586490bf2 0x8e430586070406 0x7d400380110a06))))) (q (q (q (w 0x2ba018c0010c1a 0x181c0268219005e 0x184419585b70472 0x1b430685f50062) (w 0x9400080370022 0x1b430b40118056 0xdc008845908a2 0x1e000802b000e)) (q (w 0x180c0fa85c50065 0x96c08c802d001e 0x41dc8007046a 0x41ee8062800f) (w 0x1040228008801f 0x9600082108023 0x84a015c0010429 0x42a140318002))) (w 0xde000820e8067 0x25201fc0010709 0x404e40458002 0x97))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,12953510000),(2,10604437637),(3,229),(5,8456634432),(7,1720477),(8,9799082121),(9,132506654490664),(10,100609676443681),(11,1148556459619704872),(12,120958628175924),(13,140203907276959),(14,10671595668),(16,8892402627796627103784),(17,132501822488592),(18,1098981675520901284),(19,19608344260406572436115039132403990568),(21,1098979476094877844),(22,134152767963283),(23,1148524020133584948),(24,1098981675520901268),(25,12953526455),(26,5755947163077570920489),(27,103366442385556),(28,17181450399),(29,17114341536),(30,245788),(31,1286293),(33,9195020328),(34,1220755),(35,1148556459619631144),(36,9731907624),(37,1220741),(38,12953313406),(40,66497856775238581174181940),(42,418884248805163036),(43,16175145000),(44,8456241182),(45,4422080338314117699579800034803847),(50,120960171892881),(51,4686035980412459925532),(55,62870046294216368882516103),(56,14765555860),(57,869298644212678696),(59,14161658060),(69,222653050953734),(75,604181237028121879175312220212),(76,12215107607),(77,35737819283487),(80,680074332206170120),(84,1139540462862303411),(85,563017030543646797),(86,7516717110),(93,4686036001857030864941),(94,7010591510958326538280),(99,572025879736918045),(111,2066220000884098760721),(113,2398355983548215975953),(116,4611978783192244264977),(118,77078282130749906077515828),(132,3837377661683498295301),(136,95118829191208),(138,1148524020670799912),(139,90718635196456),(146,1026915284114505769),(149,17531453724441157293981700),(159,100617059360808),(162,100616522227752),(163,127005875298344),(164,127004801294376),(179,472950223541218124266982146088),(183,8560118009300832550952),(187,9445818454210397175967),(189,15638257704),(190,2576175536109455283082613892792364),(193,4686036006805437251688),(194,4280113054993776779309),(196,134155183825030),(198,571987942693027871),(200,8892199939422297325608),(205,33854018585813373099032620),(207,106115287646248),(211,140203907670206),(212,15436529783),(214,73751264222557657822822452),(215,21104030026473698899040575318445711382),(216,101717106917416),(217,105565532897321),(220,1819489987478298665),(230,126451085779012),(231,846774597487591476),(232,1080992019110461481),(233,633898146602546530435076145214),(236,132503634845841),(237,20771479603946580095619379956856193053),(241,9799016488),(244,16980517046),(250,12282388532),(261,9408879933364500881543),(268,1148524020133707828),(275,132506722082952),(276,9445602264933326889000),(278,4612194982366663901220),(280,1071984270166253608),(284,4612194960923167105053),(285,572022031244517407),(287,134155116716180),(291,106115557081140),(303,17181958304),(304,1139511322648936488),(309,4353706353412075347990),(311,314474553042879622397307617336),(312,103366442246196),(329,563012082002665501),(330,1015872),(334,139100905914420),(337,106115556941876),(343,139100905906228),(349,4611978784842518552608),(352,1819489987813892140),(353,35738154885151),(365,105563586273341),(374,105015642783903),(376,292768064666525725),(385,2393581855892634859269510134095904),(391,16375849107),(394,1044954974008705159),(404,563017030409134125),(417,69823350833183),(432,140203907670192),(434,633901773896676373164203933905),(435,140754468692127),(436,1080994217999245484),(438,131957302001805),(464,2007092),(478,1148557007965757492),(479,9002857885867558862900),(486,314474552710721133830688047135),(488,16980353230),(490,9002839868169843277876),(491,5111771392894879038907413972549684),(499,13758603412),(525,828760199649271860),(529,1148557009375125556),(532,572024230469492798),(534,16980517069),(543,9445818460806795747517),(547,4280153591239049781284),(569,572019281996062765),(575,86871553253510),(591,4169432591651031146543),(597,906210194052786850746367066150),(599,140754468184116),(621,1679508),(632,77380661434351570652618924),(649,59380540940356),(651,9408979013656821596212),(662,563013732343971899),(684,1139511871331786804),(690,100615985488004),(694,405366852517666820),(708,213858904293420),(712,3320765255823988736044),(714,216057927548972),(724,3318085),(727,495452590436827177),(729,14765154356),(732,3318087),(739,98531808225646813721149518),(746,16979755142),(748,1286277),(751,33854018585804027250196524),(781,2398346976349900759069),(783,572025878461472799),(787,140753663410396),(792,508967237945262128),(798,572025878461554743),(799,69827377872958),(806,1148557009576845471),(810,572025879736918108),(811,140200551833772),(813,1884279),(815,17114833084),(824,4685765759487552258079),(834,69827377856604),(839,797172872333688864),(844,292185285143143903719154114592),(847,571987942692929567),(852,62126769553425),(855,563017031214735452),(860,1126034062429315219),(865,562985691307704349),(870,60480052568102),(874,563012082741321796),(875,4686036006805034360880),(881,69827377725500),(885,69827377741886),(891,77380661294680600052424726),(908,4685765761687112384543),(911,292766964819157021),(912,140203907580111),(913,4169432565808682532881),(923,2576158208575941032552580413636644),(937,572024230804594735),(941,76473819441645366543835308),(942,4169432565808682549265),(945,563007134804353069),(946,4686035980413735206944),(947,4612172464368527114300),(948,127556637491281),(952,1085495069048955046),(964,531460493849018399),(967,4353900032388126875727),(973,127557309071495),(975,69827377856572),(977,571992890495336480),(983,1153054011597586608),(1007,571992890830946335),(1020,17114833132),(1022,120410483196063),(1026,4611978786491785797661),(1038,16174817437),(1040,1491063),(1062,572022031244599355),(1063,4169256928723025199145),(1065,30829748429675369062522886),(1067,1819524072808636460),(1077,4169450606598088564777),(1079,7010591510957521100935),(1093,797199263834374224),(1106,8523251546600273862791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741951,get4 s2741951 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741951 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xe82027c001021d 0x40fa405f8002 0x18e00082ae80c3 0xefa034c0010779) (w 0x40d6406b8002 0x1e6000824680db 0xf5203dc0010431 0x41eb407d8002)) (q (w 0x206000829c80ff 0x106a041c00101d9 0x425740858002 0x23600085588113) (w 0x16ca047c0010845 0x413840918002 0xbe000802e8127 0x6204ac0010a2d))) (q (q (w 0x415140198002 0x27e00081da813b 0x67a028c00100a1 0x408b40a38002) (w 0x560008014814f 0x442057c0010361 0x413040b18002 0x2d600081ce8167)) (q (w 0x25a039c00100e5 0xa240cd40018002 0x9bc375863f04f6 0x10a42748788812f) (w 0xc7a05bc2c50a46 0x27407c8229022a 0x149c0e940b98afa 0x1140258008817f)))) (q (q (q (w 0x12c053802a8183 0x28c0c840c380be 0x12c0538036818b 0x31201bc0930012) (w 0x5ba025c0430292 0x8c40a484991116 0x302021c04302f6 0x1594036822f028a)) (q (w 0x21ba036c0610186 0xda049c0af028a 0x2bc09f81450102 0x1f603e8124814f) (w 0x72062c0070c11 0x2fc2a8401d807e 0x164205fc57f0a22 0xfb404b80cd8156))) (q (q (w 0x18fc375875306fa 0xca43b282cb0ce2 0x25e06285290a36 0x88405581f30799) (w 0xca404b80cb035e 0x31431e82c50a52 0x38404b40ab8a36 0x2ec06685de812f)) (q (w 0xfb40d184eb03e6 0x187c34f818d07de 0x14a428d80c50476 0x86c0f4860e8177) (w 0x17d416d82f08197 0xb1405585f9003a 0xda055c0cb0c0e 0x28c258804b00f2))))) (q (q (q (q (w 0x112422b80210c16 0xe42fc80bb088a 0xa542c280c50746 0x1cda010c0ab05fe) (w 0x1ac237849901fe 0x6dc13b87af09b2 0x144416583430fbe 0x146c28283a30afe)) (q (w 0x175201cc0af00ae 0xbb4049804b8182 0xe605980390bf2 0x16a02bc57f0111) (w 0x189c2a980410786 0xf6c216804b0912 0x6dc13b85e9017e 0xb2c1a187df01c6))) (q (q (w 0x15c1d1857f0a22 0x10b40bb40418c1e 0x17e42bf836707b6 0x183c30180390082) (w 0x10fc1e885528073 0x51c3ad822b0ee2 0x115c30580b3015e 0xe8c01c84450892)) (q (w 0x15fc288860300c2 0xe601080c50c1e 0xf1c04880930011 0xc1c37180c30572) (w 0x18405780670516 0x1062fc8603002a 0xe404b801d0bf1 0x4422f822680af)))) (q (q (q (w 0x2443fe83570c16 0xf24079806502fa 0x1b8c2f483c70796 0x15c2fa82db01d2) (w 0x17e43b283290082 0x180c00a80c5012e 0x181c01c85290042 0xc3c00940418746)) (q (w 0x11403f405780be 0x8ac02f801300ae 0x115c30580af028e 0x18406280410892) (w 0xe42a080210c06 0x8430180030c0e 0x49401240038c1a 0x92412c80ac8027))) (q (q (w 0x64c09240038006 0x17c0648001016a 0xaa000c007007e 0xc2010c00700fa) (w 0x21340134039807e 0x126c209869908e6 0x12a013c0030a36 0x70c1358853003e)) (q (w 0x29434f80b7037a 0x183c07087190ce2 0x1d200fc0030a46 0x17d402e80e70d1e) (w 0x3cc1d2804b003a 0x17a4024801f0bf2 0xb14001860f0d52 0xb6c07b840a803f)))))) (q (q (q (q (q (w 0x1e7c1f585e9078e 0x161c37586a90d0a 0xb1417f84c50ab6 0xc00f84710a82) (w 0x4a00fc0070c12 0x1bc1b680530152 0xe9400880510012 0x131428883e3011a)) (q (w 0x4600380f30006 0x195443583bb00a9 0x183c23886eb0dae 0x9dc07385f50022) (w 0x17a42fc884f0f46 0x115435483430366 0x180c162801f038e 0x1c304800305fe))) (q (q (w 0xa40bd816e8023 0x9dc0db803108fe 0xae417683070612 0x182c0a3822b045e) (w 0x14440598453004e 0x86c30480030c1e 0x44057801500c2 0x17c01c4013800e)) (q (w 0xbfc3cf827705b6 0x11c400880af00c2 0x1c30480030026 0x215c2dc85c68027) (w 0x16bc318847306e2 0x1154184849b0826 0x4c0e386090a36 0x1c00880150006)))) (q (q (q (w 0x182c452804a803f 0xae41a185f9003e 0x71c30780150612 0x4c00880610006) (w 0xf1c0788000803f 0x1a142fc827705b6 0x18417f83430616 0x18242388011002a)) (q (w 0x7c0018013038e 0xa54008c259000e 0x16242cd804e8027 0xdc0bd8230803f) (w 0x13fc00740278146 0x3e401380018002 0x126c063860b0bea 0x60c1e382770932))) (q (q (w 0x181c22986850f3e 0xc30484710022 0x7a001c0070026 0x3e40004011801a) (w 0xda000c09d07ba 0x12ac366401380e6 0x197c308401f8006 0x180c2fc82c304ee)) (q (w 0x252013c0030c1e 0x183c30883fb07b6 0xc60138003000e 0xc8439086d50c19) (w 0x3c03884db00ee 0xc30883dd007e 0xd740068322806f 0x11c436a8447013e))))) (q (q (q (q (w 0xfec2d480470c1a 0xc0c0c285f90582 0x39c361861b05e2 0x184401b85f505b6) (w 0x14242a0841305fe 0x96401880030892 0x180c06284310352 0x2404186b88063)) (q (w 0x29c32b822a806f 0x18430786110166 0xe60188003015e 0x2bc03082f50179) (w 0xde06080368083 0x201415c822b028a 0x17e402080850bea 0x10c420b861100da))) (q (q (w 0x2bc06182ff00be 0x116003800300c2 0xe201bc05f006d 0xc612c8031008a) (w 0x195c058816700d5 0x514117822b0052 0x17c0618085006e 0xde02080af00c2)) (q (w 0x62201cc0030c21 0x8fc1f381e3062a 0x17c01f830f07ba 0x7a400b404182f6) (w 0x8b40088766802f 0x11c41458763037a 0x4607386c30576 0x44307864d004d)))) (q (q (q (w 0x17d400b860d08a6 0x180c12c805f0082 0x1824018860b0072 0x1bdc3574011800e) (w 0x105c01b8618802f 0x302020c0070006 0x9401581670052 0xe432b805f0162)) (q (w 0x1040a3822f0456 0x2bc030803105fe 0xa40b340118022 0x17c01680250012) (w 0x2a012c0af00c2 0x27a014c0030022 0x44303402b8526 0x28c05c8038805b))) (q (q (w 0x1e3c24e84ca8063 0xac1e483cb0ada 0x144c223849f001a 0x114c23885030826) (w 0xcf43b48042801b 0x64048800903c6 0x100c00b400982f6 0x343058009078e)) (q (w 0x114c12480990076 0x1824301804d0bea 0x1c001857d0146 0x440168031052a) (w 0x2601c88210052 0x92006c2810a59 0x8ac11786570162 0x2bc03080c3028e))))))) (q (q (q (q (q (w 0xdc01780128023 0x240578011082e 0x82004c0070072 0x3c2ec81b309fe) (w 0x2402f881d007e 0x115c34c801e8023 0x8c2fc40138012 0xa2c185871f038a)) (q (w 0x180c0f485f50c1e 0x364004800304b6 0xe4008857904be 0x46001800b0c1a) (w 0x3c26d872100ed 0x28200bc03f07ba 0x4cc0ad82330116 0x182c2ed80130252))) (q (q (w 0x6fc0dc81a70b2a 0xc2c15c82c7057a 0x54030825b100a 0x4e00380090c12) (w 0x69c1b082ef03b1 0x17e407e80130cb6 0x183c17f82db0bea 0x5c2bc825f011e)) (q (w 0x183401c80110036 0x82005c0030016 0x1ec01780050182 0x4622c8008800b) (w 0x1a41b283690f35 0xf6c3fc804b0a66 0x4e003805f0aea 0xc308865f0c1d)))) (q (q (q (w 0x39c1858277002b 0x95c013801d0bea 0x5e00481c70012 0x18c04084f103a1) (w 0x183c00a85750026 0xc00380090c22 0x4e0058017098a 0x71c301809b0079)) (q (w 0x95c11c80090016 0x5600980090016 0xd5c190820b0399 0xf9c038818909f6) (w 0xfc1ee800f047e 0xd4003860900be 0xe412b860908e2 0x2c00980070012))) (q (q (w 0x3e14a8007802a 0x42408180870255 0x72439180df0eba 0xec05280fb0bd2) (w 0x2c00880590c22 0x42fa80c504b6 0xc00480070c0e 0x423885f5001a)) (q (w 0x2c30380c50c06 0x240078503000e 0x184401980048003 0x17c0038607009a) (w 0xc004800100c2 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h44 h60 h64 h76 h107 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u12 Z2233 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2239 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2242 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2243 12) 44) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u81 := (R (R Z3998 u43 43) u107 107)
  have u33 := (R (R Z4083 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u100 := (R (R (R Z4104 u36 36) u43 43) u107 107)
  have u106 := (R (R (R Z4114 u42 42) u43 43) u107 107)
  have u112 := (R (R (R Z4124 u43 43) u48 48) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2741951 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1309 u154 154),(R Z2434 u107 107),(R (R Z4040 u43 43) u107 107)⟩,⟨(R u65 Z447 65),Z1510,Z2790,(R u65 Z447 65)⟩,⟨Z894,Z1609,(R (R u121 Z2945 121) u123 123),Z894⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),Z3305,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1364 u155 155),(R Z2567 u178 178),(R u1 Z91 1)⟩,⟨Z512,Z1537,Z2814,Z512⟩,⟨Z929,Z1712,(R u57 Z3010 57),Z929⟩,⟨(R u21 Z1140 21),(R u112 Z2052 112),Z3501,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u12 Z1400 12),(R Z2645 u123 123),(R u100 Z174 100)⟩,⟨Z705,Z1558,(R Z2856 u117 117),Z705⟩,⟨Z968,(R (R Z1817 u97 97) u107 107),Z3158,Z968⟩,⟨Z1194,(R u101 Z2313 101),Z3649,Z1194⟩⟩,⟨⟨Z334,Z1425,Z2680,Z334⟩,⟨(R u12 Z783 12),Z1584,(R u57 Z2918 57),(R u12 Z783 12)⟩,⟨(R Z1014 u148 148),(R u37 Z1913 37),(R (R Z3234 u64 64) u191 191),(R Z1014 u148 148)⟩,⟨Z1223,(R u112 Z2370 112),Z3854,Z1223⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1314 u154 154),(R u112 (R Z2483 u108 108) 112),(R (R Z4125 u43 43) u107 107)⟩,⟨(R u12 Z462 12),Z1515,Z2794,(R u12 Z462 12)⟩,⟨Z899,(R (R Z1631 u64 64) u160 160),(R u57 Z2951 57),Z899⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),Z3319,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1384,Z2590,(R u65 Z116 65)⟩,⟨(R Z538 u43 43),Z1541,(R Z2829 u53 53),(R Z538 u43 43)⟩,⟨Z936,(R u100 Z1751 100),(R u57 Z3106 57),Z936⟩,⟨(R u85 Z1157 85),(R u121 (R u106 Z2096 106) 121),Z3522,(R u85 Z1157 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u60 (R u12 Z1404 12) 60),(R u60 Z2649 60),(R u100 Z186 100)⟩,⟨Z723,Z1562,Z2863,Z723⟩,⟨Z972,(R (R u100 Z1869 100) u108 108),(R (R Z3181 u64 64) u190 190),Z972⟩,⟨Z1201,Z2339,Z3668,Z1201⟩⟩,⟨⟨Z346,(R u21 Z1449 21),(R u100 Z2689 100),Z346⟩,⟨Z791,Z1588,(R u57 Z2925 57),Z791⟩,⟨Z1037,(R u101 Z1937 101),(R Z3258 u123 123),Z1037⟩,⟨Z1228,(R u106 Z2374 106),(R (R Z3908 u43 43) u107 107),Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1336,(R u112 (R Z2487 u108 108) 112),(R (R Z4132 u43 43) u107 107)⟩,⟨Z491,Z1519,Z2799,Z491⟩,⟨Z920,Z1644,(R u121 (R u106 Z2978 106) 121),Z920⟩,⟨(R u85 Z1107 85),(R u112 (R u100 Z2042 100) 112),Z3326,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u123 123),Z2594,(R u65 Z130 65)⟩,⟨(R u44 (R u12 Z572 12) 44),Z1545,Z2839,(R u44 (R u12 Z572 12) 44)⟩,⟨Z945,(R u106 Z1755 106),(R u57 Z3118 57),Z945⟩,⟨(R u85 Z1170 85),(R (R u106 Z2166 106) u108 108),Z3550,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,(R u12 Z1408 12),(R u60 Z2656 60),Z284⟩,⟨Z761,Z1571,(R (R Z2885 u64 64) u184 184),Z761⟩,⟨Z982,(R u101 Z1889 101),Z3206,Z982⟩,⟨Z1213,(R u112 Z2358 112),Z3752,Z1213⟩⟩,⟨⟨Z402,(R u85 Z1490 85),Z2764,Z402⟩,⟨(R u112 Z807 112),Z1595,(R u121 Z2933 121),(R u112 Z807 112)⟩,⟨Z1041,(R u37 Z1959 37),(R Z3263 u123 123),Z1041⟩,⟨(R u57 Z1245 57),(R (R Z2404 u43 43) u48 48),Z3916,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1340,Z2560,Z4153⟩,⟨(R u106 Z503 106),Z1530,Z2806,(R u106 Z503 106)⟩,⟨Z924,Z1655,(R u121 (R u106 Z2982 106) 121),Z924⟩,⟨(R u85 Z1112 85),(R u112 Z2046 112),Z3428,(R u85 Z1112 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1396,(R Z2619 u179 179),(R u12 Z149 12)⟩,⟨Z647,Z1553,Z2849,Z647⟩,⟨(R Z957 u17 17),(R u100 Z1797 100),(R u121 Z3143 121),(R Z957 u17 17)⟩,⟨Z1187,Z2276,Z3639,Z1187⟩⟩,⟨⟨(R Z296 u69 69),(R u60 (R u12 Z1413 12) 60),(R u60 Z2665 60),(R Z296 u69 69)⟩,⟨Z777,Z1579,Z2910,Z777⟩,⟨Z990,(R u37 Z1907 37),Z3210,Z990⟩,⟨Z1218,(R u112 (R u106 Z2366 106) 112),Z3817,Z1218⟩⟩,⟨⟨(R u65 Z434 65),Z1501,Z2770,(R u65 Z434 65)⟩,⟨(R u112 Z819 112),Z1599,(R u121 Z2941 121),(R u112 Z819 112)⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u112 Z3298 112),(R u85 Z1062 85)⟩,⟨(R u121 Z1271 121),(R u112 Z2417 112),(R (R Z3971 u43 43) u107 107),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1310 u154 154),(R u112 Z2465 112),(R (R Z4055 u43 43) u107 107)⟩,⟨Z455,Z1511,Z2791,Z455⟩,⟨Z896,(R Z1627 u160 160),(R u60 (R u57 Z2947 57) 60),Z896⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u112 Z3306 112),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1365 u155 155),Z2580,(R u1 Z102 1)⟩,⟨(R u12 Z515 12),Z1538,Z2815,(R u12 Z515 12)⟩,⟨(R Z930 u81 81),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z3012 57),(R Z930 u81 81)⟩,⟨(R u21 Z1142 21),(R u112 (R u100 Z2054 100) 112),Z3517,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u60 Z1401 60),(R Z2646 u123 123),(R u100 Z177 100)⟩,⟨Z709,Z1559,(R Z2858 u117 117),Z709⟩,⟨Z969,(R u100 Z1860 100),Z3178,Z969⟩,⟨Z1197,(R u101 Z2316 101),Z3651,Z1197⟩⟩,⟨⟨Z335,Z1431,(R u100 Z2683 100),Z335⟩,⟨Z785,Z1585,(R u57 Z2919 57),Z785⟩,⟨(R Z1015 u148 148),(R Z1931 u166 166),(R (R Z3235 u64 64) u191 191),(R Z1015 u148 148)⟩,⟨Z1224,(R u112 Z2371 112),Z3866,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1328,(R u112 (R Z2484 u108 108) 112),(R (R Z4126 u43 43) u107 107)⟩,⟨(R u12 Z470 12),Z1516,Z2795,(R u12 Z470 12)⟩,⟨Z901,(R (R Z1632 u64 64) u160 160),(R u57 Z2953 57),Z901⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),Z3321,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u123 123),Z2591,(R u65 Z117 65)⟩,⟨Z550,Z1542,(R Z2830 u53 53),Z550⟩,⟨Z941,(R u106 (R u100 Z1752 100) 106),(R u57 Z3111 57),Z941⟩,⟨(R u85 Z1159 85),(R u121 (R u106 Z2100 106) 121),Z3524,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1405,Z2651,(R Z188 u76 76)⟩,⟨Z731,Z1563,(R (R Z2880 u64 64) u184 184),Z731⟩,⟨Z979,(R (R u100 Z1870 100) u108 108),(R (R Z3182 u64 64) u190 190),Z979⟩,⟨Z1202,Z2349,Z3670,Z1202⟩⟩,⟨⟨(R Z376 u136 136),(R u21 Z1452 21),(R u100 Z2692 100),(R Z376 u136 136)⟩,⟨(R u12 Z794 12),Z1589,(R u57 Z2927 57),(R u12 Z794 12)⟩,⟨Z1038,(R u101 Z1938 101),(R Z3259 u123 123),Z1038⟩,⟨Z1231,Z2382,Z3910,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1337,(R u57 Z2490 57),Z4141⟩,⟨(R u106 Z492 106),Z1520,(R Z2802 u117 117),(R u106 Z492 106)⟩,⟨Z921,Z1646,(R u121 Z2979 121),Z921⟩,⟨(R u85 Z1108 85),(R u100 Z2043 100),Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R Z1393 u123 123),(R Z2615 u179 179),Z139⟩,⟨(R u44 (R u12 Z578 12) 44),Z1546,Z2840,(R u44 (R u12 Z578 12) 44)⟩,⟨Z946,(R u106 Z1758 106),(R u121 Z3132 121),Z946⟩,⟨(R u85 Z1171 85),(R (R u106 Z2167 106) u108 108),Z3608,(R u85 Z1171 85)⟩⟩,⟨⟨Z287,(R u60 Z1409 60),(R u60 Z2658 60),Z287⟩,⟨Z773,Z1572,Z2906,Z773⟩,⟨(R Z985 u81 81),(R u101 Z1891 101),Z3207,(R Z985 u81 81)⟩,⟨Z1215,(R u112 Z2359 112),Z3753,Z1215⟩⟩,⟨⟨Z403,(R u85 Z1493 85),Z2766,Z403⟩,⟨(R u112 Z812 112),Z1596,(R u121 Z2934 121),(R u112 Z812 112)⟩,⟨(R u21 Z1044 21),(R u37 Z1960 37),Z3292,(R u21 Z1044 21)⟩,⟨(R u57 Z1248 57),(R u112 Z2411 112),Z3917,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1341,(R Z2562 u178 178),(R u65 Z70 65)⟩,⟨(R u106 Z504 106),Z1532,Z2811,(R u106 Z504 106)⟩,⟨Z925,Z1656,(R u60 (R u57 Z3000 57) 60),Z925⟩,⟨(R u21 Z1130 21),(R u112 (R u100 Z2048 100) 112),Z3488,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u12 Z1397 12),(R Z2641 u123 123),(R u12 Z152 12)⟩,⟨Z648,Z1554,Z2850,Z648⟩,⟨(R Z959 u17 17),(R u100 Z1798 100),(R u121 Z3144 121),(R Z959 u17 17)⟩,⟨Z1190,(R u37 Z2278 37),Z3641,Z1190⟩⟩,⟨⟨(R Z298 u69 69),(R u60 (R u12 Z1414 12) 60),(R u100 Z2676 100),(R Z298 u69 69)⟩,⟨(R u12 Z778 12),Z1580,Z2911,(R u12 Z778 12)⟩,⟨Z995,(R u37 Z1908 37),Z3211,Z995⟩,⟨Z1219,(R u112 (R u106 Z2367 106) 112),Z3820,Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1504,Z2771,(R u65 Z437 65)⟩,⟨(R u112 Z823 112),Z1603,(R u121 Z2942 121),(R u112 Z823 112)⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),Z3299,(R u85 Z1066 85)⟩,⟨(R u121 Z1274 121),(R u112 Z2418 112),(R (R Z4024 u43 43) u107 107),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1311 u154 154),(R u112 Z2471 112),Z4058⟩,⟨Z459,Z1512,Z2792,Z459⟩,⟨Z897,(R (R Z1628 u64 64) u160 160),(R u60 (R u57 Z2948 57) 60),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u112 Z3310 112),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1366 u155 155),Z2588,(R u1 Z103 1)⟩,⟨(R u12 Z518 12),Z1539,Z2823,(R u12 Z518 12)⟩,⟨(R Z932 u81 81),(R u106 (R u100 Z1749 100) 106),(R u57 Z3014 57),(R Z932 u81 81)⟩,⟨(R u21 Z1144 21),(R u112 (R u100 Z2055 100) 112),Z3519,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u12 Z1402 12),Z2647,(R u100 Z180 100)⟩,⟨Z718,Z1560,Z2859,Z718⟩,⟨Z970,(R (R u100 Z1865 100) u108 108),(R (R Z3179 u64 64) u190 190),Z970⟩,⟨Z1199,Z2325,Z3661,Z1199⟩⟩,⟨⟨Z344,(R (R Z1445 u76 76) u124 124),(R u100 Z2685 100),Z344⟩,⟨(R u12 Z788 12),Z1586,(R u57 Z2922 57),(R u12 Z788 12)⟩,⟨Z1024,(R u101 Z1934 101),(R (R Z3236 u64 64) u191 191),Z1024⟩,⟨Z1226,(R u106 Z2372 106),Z3868,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1331,(R u112 Z2485 112),(R (R Z4129 u43 43) u107 107)⟩,⟨(R u12 Z471 12),Z1517,Z2796,(R u12 Z471 12)⟩,⟨Z903,Z1635,(R u57 Z2955 57),Z903⟩,⟨(R u85 Z1104 85),Z2011,Z3322,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1390 u123 123),Z2592,(R u65 Z118 65)⟩,⟨Z555,Z1543,Z2837,Z555⟩,⟨Z943,(R u106 (R u100 Z1753 100) 106),(R u57 Z3112 57),Z943⟩,⟨(R u85 Z1166 85),(R (R u106 Z2164 106) u108 108),Z3525,(R u85 Z1166 85)⟩⟩,⟨⟨Z262,(R u12 Z1406 12),(R u60 Z2652 60),Z262⟩,⟨Z751,Z1566,(R (R Z2881 u64 64) u184 184),Z751⟩,⟨Z980,(R u37 Z1873 37),(R (R Z3184 u64 64) u190 190),Z980⟩,⟨Z1204,(R (R Z2351 u42 42) u48 48),Z3694,Z1204⟩⟩,⟨⟨(R Z378 u136 136),(R u85 Z1475 85),(R Z2695 u124 124),(R Z378 u136 136)⟩,⟨Z805,Z1591,(R u121 Z2931 121),Z805⟩,⟨Z1039,(R u101 Z1941 101),(R Z3260 u123 123),Z1039⟩,⟨(R u57 Z1239 57),Z2398,Z3911,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1338,(R u121 Z2516 121),Z4146⟩,⟨(R u106 Z495 106),Z1527,(R Z2803 u117 117),(R u106 Z495 106)⟩,⟨Z922,Z1649,(R u121 (R u106 Z2980 106) 121),Z922⟩,⟨(R u85 Z1109 85),(R u100 Z2044 100),Z3328,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,Z1394,(R Z2616 u179 179),Z141⟩,⟨(R (R u12 Z586 12) u140 140),Z1547,Z2841,(R (R u12 Z586 12) u140 140)⟩,⟨Z954,Z1765,(R u121 Z3137 121),Z954⟩,⟨Z1180,(R u106 Z2168 106),Z3610,Z1180⟩⟩,⟨⟨Z288,(R u60 (R u12 Z1410 12) 60),Z2660,Z288⟩,⟨Z774,Z1573,Z2907,Z774⟩,⟨(R Z988 u81 81),(R u101 Z1895 101),Z3208,(R Z988 u81 81)⟩,⟨Z1216,(R u106 Z2361 106),Z3756,Z1216⟩⟩,⟨⟨Z404,Z1496,Z2767,Z404⟩,⟨(R u112 Z813 112),Z1597,(R u121 Z2939 121),(R u112 Z813 112)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1961 37),(R u112 Z3293 112),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1265 121),(R u112 Z2412 112),(R (R Z3951 u43 43) u107 107),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1362 u155 155),(R Z2563 u178 178),(R u65 Z71 65)⟩,⟨(R u106 Z505 106),Z1533,Z2812,(R u106 Z505 106)⟩,⟨Z926,Z1657,(R u60 (R u57 Z3001 57) 60),Z926⟩,⟨(R u21 Z1131 21),(R u100 Z2049 100),Z3491,(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u60 Z1398 60),(R Z2642 u123 123),(R u12 Z155 12)⟩,⟨Z650,Z1556,Z2851,Z650⟩,⟨(R Z962 u17 17),(R u100 Z1801 100),(R u121 Z3150 121),(R Z962 u17 17)⟩,⟨Z1191,(R u101 Z2304 101),Z3644,Z1191⟩⟩,⟨⟨Z331,Z1421,Z2677,Z331⟩,⟨Z780,Z1582,(R u57 Z2914 57),Z780⟩,⟨(R Z1011 u148 148),(R u37 Z1910 37),(R (R Z3232 u64 64) u191 191),(R Z1011 u148 148)⟩,⟨Z1221,(R u112 (R u106 Z2368 106) 112),Z3823,Z1221⟩⟩,⟨⟨(R u65 Z441 65),Z1506,(R Z2777 u53 53),(R u65 Z441 65)⟩,⟨(R Z824 u76 76),Z1605,(R u121 Z2943 121),(R Z824 u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1972 37),(R u112 Z3300 112),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1277 121),Z2424,Z4026,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1312 u154 154),(R u112 (R Z2482 u108 108) 112),(R (R Z4069 u43 43) u107 107)⟩,⟨(R u12 Z460 12),Z1513,Z2793,(R u12 Z460 12)⟩,⟨Z898,(R (R Z1629 u64 64) u160 160),(R u60 (R u57 Z2950 57) 60),Z898⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),(R Z3312 u124 124),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1375,Z2589,(R u1 Z104 1)⟩,⟨(R u12 Z520 12),Z1540,Z2824,(R u12 Z520 12)⟩,⟨(R Z934 u81 81),(R u100 Z1750 100),Z3105,(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),(R u112 Z2057 112),Z3521,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u60 Z1403 60),Z2648,(R u100 Z183 100)⟩,⟨Z720,Z1561,Z2862,Z720⟩,⟨Z971,(R (R u100 Z1866 100) u108 108),(R (R Z3180 u64 64) u190 190),Z971⟩,⟨Z1200,Z2329,Z3663,Z1200⟩⟩,⟨⟨Z345,(R (R Z1446 u76 76) u124 124),Z2686,Z345⟩,⟨(R u12 Z789 12),Z1587,(R u57 Z2923 57),(R u12 Z789 12)⟩,⟨Z1036,(R u101 Z1936 101),Z3252,Z1036⟩,⟨Z1227,(R u106 Z2373 106),Z3897,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1335,(R u112 (R Z2486 u108 108) 112),(R (R Z4131 u43 43) u107 107)⟩,⟨(R u12 Z473 12),Z1518,Z2797,(R u12 Z473 12)⟩,⟨(R Z904 u17 17),Z1640,(R u121 Z2977 121),(R Z904 u17 17)⟩,⟨(R u85 Z1106 85),(R (R Z2033 u36 36) u48 48),Z3325,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1391 u123 123),Z2593,(R u65 Z128 65)⟩,⟨(R (R Z560 u76 76) u107 107),Z1544,Z2838,(R (R Z560 u76 76) u107 107)⟩,⟨Z944,(R u100 Z1754 100),(R u57 Z3117 57),Z944⟩,⟨(R u85 Z1168 85),(R (R u106 Z2165 106) u108 108),Z3545,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z272 u5 5),(R u60 Z1407 60),Z2654,(R Z272 u5 5)⟩,⟨Z753,Z1569,(R (R Z2884 u64 64) u184 184),Z753⟩,⟨Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3205,Z981⟩,⟨Z1205,(R u112 (R u106 Z2356 106) 112),Z3742,Z1205⟩⟩,⟨⟨Z401,(R u85 Z1482 85),Z2753,Z401⟩,⟨Z806,Z1592,(R u121 Z2932 121),Z806⟩,⟨Z1040,Z1958,(R Z3262 u123 123),Z1040⟩,⟨(R u57 Z1242 57),Z2402,Z3914,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1339,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4150⟩,⟨Z502,Z1529,(R Z2804 u117 117),Z502⟩,⟨Z923,Z1654,(R u121 Z2981 121),Z923⟩,⟨(R u85 Z1111 85),(R u112 Z2045 112),Z3375,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1395,(R Z2618 u179 179),(R u12 Z146 12)⟩,⟨Z645,Z1550,Z2842,Z645⟩,⟨Z956,(R (R (R Z1787 u33 33) u36 36) u43 43),(R u121 Z3138 121),Z956⟩,⟨Z1182,(R (R u106 Z2169 106) u108 108),Z3632,Z1182⟩⟩,⟨⟨Z290,(R u12 Z1411 12),(R u60 Z2662 60),Z290⟩,⟨Z775,Z1574,Z2909,Z775⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3209,Z989⟩,⟨Z1217,(R u106 Z2362 106),Z3757,Z1217⟩⟩,⟨⟨Z406,Z1500,Z2768,Z406⟩,⟨(R u112 Z818 112),Z1598,(R u121 Z2940 121),(R u112 Z818 112)⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z3294,(R u85 Z1060 85)⟩,⟨(R u121 Z1268 121),(R u112 Z2416 112),Z3966,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z1363 u155 155),(R Z2565 u178 178),Z88⟩,⟨(R Z506 u76 76),Z1536,Z2813,(R Z506 u76 76)⟩,⟨Z927,Z1658,(R u60 (R u57 Z3003 57) 60),Z927⟩,⟨(R u21 Z1133 21),(R u112 Z2051 112),Z3500,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1399,(R Z2644 u123 123),(R u12 Z158 12)⟩,⟨Z671,Z1557,(R Z2855 u117 117),Z671⟩,⟨Z967,Z1810,(R Z3155 u117 117),Z967⟩,⟨Z1193,(R u101 Z2310 101),Z3645,Z1193⟩⟩,⟨⟨Z333,Z1422,(R u100 Z2679 100),Z333⟩,⟨(R u12 Z782 12),Z1583,(R u57 Z2915 57),(R u12 Z782 12)⟩,⟨(R Z1013 u148 148),(R u37 Z1911 37),(R (R Z3233 u64 64) u191 191),(R Z1013 u148 148)⟩,⟨Z1222,(R u112 Z2369 112),Z3825,Z1222⟩⟩,⟨⟨(R u65 Z443 65),Z1507,(R Z2778 u53 53),(R u65 Z443 65)⟩,⟨Z883,Z1606,(R u121 Z2944 121),Z883⟩,⟨Z1076,(R u101 Z1985 101),(R u112 Z3304 112),Z1076⟩,⟨Z1288,Z2428,Z4027,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
