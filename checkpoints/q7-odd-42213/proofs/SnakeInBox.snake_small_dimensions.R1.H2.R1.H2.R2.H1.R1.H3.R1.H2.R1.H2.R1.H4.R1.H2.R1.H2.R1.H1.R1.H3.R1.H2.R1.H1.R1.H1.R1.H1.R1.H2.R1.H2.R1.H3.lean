import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s801070 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 140202833862875) (lf 3219847) (lf 141838207991812)) (node (lf 53330676293649) (lf 132506789159081) (lf 105565196386356) (lf 53330676293649)) (node (lf 11658630518499585654812) (lf 9445881521099734106334) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14966989007) (lf 3227973) (lf 14966989007) (lf 14966989007))) (node (node (lf 9961593105863934074886) (lf 9445746396616225063072) (lf 136349106503696) (lf 9961593105863934074886)) (node (lf 22542605918217) (lf 69826438291503) (lf 126457259802696) (lf 22542605918217)) (node (lf 1153027620231151776) (lf 141304358969585) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1786067) (lf 3342673) (lf 1786067) (lf 1786067))) (node (node (lf 10470228117) (lf 1908841) (lf 98966515908636) (lf 10470228117)) (node (lf 62126769446957) (lf 811059) (lf 62126769446957) (lf 62126769446957)) (node (lf 12027736546106405347334) (lf 3326211) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6510288969) (lf 3473761) (lf 6510288969) (lf 6510288969))) (node (node (lf 972865490711134344) (lf 62129453998121) (lf 1376296) (lf 972865490711134344)) (node (lf 2015382) (lf 2056315) (lf 2015382) (lf 2015382)) (node (lf 181425459019852) (lf 3227943) (lf 181425459019852) (lf 181425459019852)) (node (lf 15101305051) (lf 3244399) (lf 15101305051) (lf 15101305051)))) (node (node (node (lf 1543577607) (lf 53332690051153) (lf 3408255) (lf 1543577607)) (node (lf 106113677910169) (lf 62129722662957) (lf 126455917625396) (lf 106113677910169)) (node (lf 12685058205) (lf 70927023808625) (lf 12685058205) (lf 12685058205)) (node (lf 53331750412361) (lf 3408201) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 1220629) (lf 13134568226422340206660) (lf 98966247473176) (lf 1220629)) (node (lf 15570641032) (lf 139654084813006) (lf 125359358771296) (lf 15570641032)) (node (lf 5167980613) (lf 17249018049) (lf 5167980613) (lf 5167980613)) (node (lf 186923151458324) (lf 3539285) (lf 186923151458324) (lf 186923151458324))) (node (node (lf 1677910023) (lf 66528037642343) (lf 125354795368476) (lf 1677910023)) (node (lf 1482805) (lf 17114800375) (lf 1482805) (lf 1482805)) (node (lf 99135754527527676485877828) (lf 3383707) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136903761928345) (lf 3342691) (lf 136903761928345) (lf 136903761928345))) (node (node (lf 51129237069845) (lf 128108608659625) (lf 1835104) (lf 51129237069845)) (node (lf 3557105689) (lf 17248919741) (lf 3557105689) (lf 3557105689)) (node (lf 14631420108) (lf 3326251) (lf 14631420108) (lf 14631420108)) (node (lf 1008927827197264028) (lf 3441009) (lf 1008927827197264028) (lf 1008927827197264028)))) (node (node (node (lf 4764917767) (lf 106389051217826615441096736) (lf 3539327) (lf 4764917767)) (node (lf 123705863938201) (lf 15906676941) (lf 109964048269376) (lf 123705863938201)) (node (lf 69823216705567) (lf 70927023743041) (lf 69823216705567) (lf 69823216705567)) (node (lf 62127843418185) (lf 3162443) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 1946361877) (lf 15571132612) (lf 125354526933016) (lf 1946361877)) (node (lf 3288703013) (lf 62129856716849) (lf 139653010145376) (lf 3288703013)) (node (lf 6778560517) (lf 141303956119745) (lf 6778560517) (lf 6778560517)) (node (lf 188022394503190) (lf 3473751) (lf 188022394503190) (lf 188022394503190))) (node (node (lf 10604445847) (lf 57731273269289) (lf 1294366) (lf 10604445847)) (node (lf 3557072917) (lf 2089207) (lf 3557072917) (lf 3557072917)) (node (lf 110514274869385) (lf 3277079) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967087323) (lf 3359079) (lf 14967087323) (lf 14967087323))) (node (node (lf 86441664369572614550798358) (lf 136904835915945) (lf 2031736) (lf 86441664369572614550798358)) (node (lf 8120705065) (lf 137454792966332) (lf 8120705065) (lf 8120705065)) (node (lf 7315628109) (lf 3522869) (lf 7315628109) (lf 7315628109)) (node (lf 53332690034719) (lf 3252619) (lf 53332690034719) (lf 53332690034719)))) (node (node (node (lf 92919001391241) (lf 106390194929469984315408416) (lf 105562780467216) (lf 92919001391241)) (node (lf 55528894341157) (lf 62129856897071) (lf 131954281152576) (lf 55528894341157)) (node (lf 139650863194270) (lf 17249067257) (lf 139650863194270) (lf 139650863194270)) (node (lf 62128917192721) (lf 3342667) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 3557007381) (lf 13208364209916567371814) (lf 139648178307096) (lf 3557007381)) (node (lf 7449468967) (lf 111225898279994892218925104) (lf 131956831289446) (lf 7449468967)) (node (lf 1630279) (lf 3227907) (lf 1630279) (lf 1630279)) (node (lf 991321) (lf 3342685) (lf 991321) (lf 991321))) (node (node (lf 119307280507029) (lf 66527500738601) (lf 125354929586206) (lf 119307280507029)) (node (lf 1482900) (lf 140754200477928) (lf 1482900) (lf 1482900)) (node (lf 8560262142083443769480) (lf 3326235) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6510321741) (lf 3178861) (lf 6510321741) (lf 6510321741))) (node (node (lf 35736342749213) (lf 136904835899593) (lf 109962437656616) (lf 35736342749213)) (node (lf 4228341787) (lf 14093889002893577404478) (lf 4228341787) (lf 4228341787)) (node (lf 7449747535) (lf 3408193) (lf 7449747535) (lf 7449747535)) (node (lf 69825498701855) (lf 3473785) (lf 69825498701855) (lf 69825498701855))))) (node (node (node (node (lf 4630683653) (lf 140202833862815) (lf 3416479) (lf 4630683653)) (node (lf 87046201075363972785569808) (lf 136904835670185) (lf 109963242962996) (lf 87046201075363972785569808)) (node (lf 106115557138589) (lf 9445881521099733975230) (lf 106115557138589) (lf 106115557138589)) (node (lf 14966972615) (lf 3211591) (lf 14966972615) (lf 14966972615))) (node (node (lf 44531361898505) (lf 6913040483) (lf 85772107743256) (lf 44531361898505)) (node (lf 3288670247) (lf 13503521126143398363182) (lf 131954818023496) (lf 3288670247)) (node (lf 1153027620231053472) (lf 141304358969569) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6241689621) (lf 3375445) (lf 6241689621) (lf 6241689621))) (node (node (lf 1237015) (lf 62129454243941) (lf 105563585773596) (lf 1237015)) (node (lf 62126769446953) (lf 203417839222834) (lf 62126769446953) (lf 62126769446953)) (node (lf 13826064583) (lf 3350935) (lf 13826064583) (lf 13826064583)) (node (lf 136904298930377) (lf 3490145) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 972865490711117960) (lf 66527500509225) (lf 1474612) (lf 972865490711117960)) (node (lf 4362510377) (lf 8523833435) (lf 4362510377) (lf 4362510377)) (node (lf 1695949) (lf 3309863) (lf 1695949) (lf 1695949)) (node (lf 14832853149) (lf 3285391) (lf 14832853149) (lf 14832853149)))) (node (node (node (lf 4764803079) (lf 70925010329693) (lf 3441023) (lf 4764803079)) (node (lf 123705863954585) (lf 1639371844329504812) (lf 131953475846196) (lf 123705863954585)) (node (lf 1564735) (lf 70927023808609) (lf 1564735) (lf 1564735)) (node (lf 62127843434569) (lf 3424585) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 29139004465171) (lf 13134550210374361710628) (lf 105563317338136) (lf 29139004465171)) (node (lf 127555161366664) (lf 1974385) (lf 126458870415456) (lf 127555161366664)) (node (lf 6778593349) (lf 17248952545) (lf 6778593349) (lf 6778593349)) (node (lf 186922882859028) (lf 3359063) (lf 186922882859028) (lf 186922882859028))) (node (node (lf 2080563219) (lf 62129454243913) (lf 126454307012636) (lf 2080563219)) (node (lf 3557187605) (lf 16712130791) (lf 3557187605) (lf 3557187605)) (node (lf 99135754527523827993837576) (lf 3211529) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136354476007624) (lf 3375461) (lf 136354476007624) (lf 136354476007624))) (node (node (lf 1302559) (lf 136905372803303) (lf 1867876) (lf 1302559)) (node (lf 8120606761) (lf 140754267504860) (lf 8120606761) (lf 8120606761)) (node (lf 1679437) (lf 3375413) (lf 1679437) (lf 1679437)) (node (lf 1826911) (lf 3457393) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1122313) (lf 106390194929471084095537184) (lf 83572547584016) (lf 1122313)) (node (lf 123705863905425) (lf 131957302001868) (lf 123158187999296) (lf 123705863905425)) (node (lf 12953575583) (lf 70927023611969) (lf 12953575583) (lf 12953575583)) (node (lf 62128917192777) (lf 3195211) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 3556974613) (lf 129757943210180) (lf 126454038577176) (lf 3556974613)) (node (lf 7315267629) (lf 111225898279995991999184976) (lf 126459138850916) (lf 7315267629)) (node (lf 11953940561512800755716) (lf 3162371) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1777753) (lf 3490135) (lf 1777753) (lf 1777753))) (node (node (lf 1253401) (lf 66528037642341) (lf 105563719991326) (lf 1253401)) (node (lf 11363464594523139899412) (lf 2023655) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119310502109321) (lf 3162395) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810525) (lf 3408231) (lf 1810525) (lf 1810525))) (node (node (lf 86441664369572614550798350) (lf 136905372803301) (lf 2080894) (lf 86441664369572614550798350)) (node (lf 8120705049) (lf 140753327849660) (lf 8120705049) (lf 8120705049)) (node (lf 15906513101) (lf 3326269) (lf 15906513101) (lf 15906513101)) (node (lf 6510338127) (lf 3375481) (lf 6510338127) (lf 6510338127)))) (node (node (node (lf 110511187435657) (lf 9445746397716005191888) (lf 109960827043856) (lf 110511187435657)) (node (lf 55528894275589) (lf 69826572574799) (lf 139650862661696) (lf 55528894275589)) (node (lf 1581121) (lf 17249067249) (lf 1581121) (lf 1581121)) (node (lf 101553901283135817486237712) (lf 3359055) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 3556941829) (lf 13208337187768711561254) (lf 86871887822876) (lf 3556941829)) (node (lf 7449468943) (lf 132507192107241) (lf 139654083887216) (lf 7449468943)) (node (lf 5302198343) (lf 3252619) (lf 5302198343) (lf 5302198343)) (node (lf 729113) (lf 3318163) (lf 729113) (lf 729113))) (node (node (lf 720660063086346376) (lf 57731139051561) (lf 126454441230366) (lf 720660063086346376)) (node (lf 1556630) (lf 140754200477912) (lf 1556630) (lf 1556630)) (node (lf 8560262142083443753096) (lf 3359007) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6510321693) (lf 3309933) (lf 6510321693) (lf 6510321693))) (node (node (lf 53330676293663) (lf 136904835899561) (lf 125355600674856) (lf 53330676293663)) (node (lf 1548349) (lf 14093889002893577273406) (lf 1548349) (lf 1548349)) (node (lf 7449731143) (lf 3506497) (lf 7449731143) (lf 7449731143)) (node (lf 8523604059) (lf 3506553) (lf 8523604059) (lf 8523604059))))) (node (node (node (node (lf 4630814725) (lf 1144036915530023070) (lf 3359103) (lf 4630814725)) (node (lf 88521357631641) (lf 1941613) (lf 123157382692916) (lf 88521357631641)) (node (lf 12953559221) (lf 9408965512754617893054) (lf 12953559221) (lf 12953559221)) (node (lf 16040714439) (lf 3227975) (lf 16040714439) (lf 16040714439))) (node (node (lf 44532435656713) (lf 194620404039779) (lf 86871619387416) (lf 44532435656713)) (node (lf 11812544648) (lf 140203907735783) (lf 136352864600136) (lf 11812544648)) (node (lf 1153027620096835744) (lf 17249018097) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 186923151458372) (lf 3391829) (lf 186923151458372) (lf 186923151458372))) (node (node (lf 1677910035) (lf 66527500755045) (lf 109961632350236) (lf 1677910035)) (node (lf 62126769446929) (lf 2056439) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646665) (lf 3416479) (lf 1646665) (lf 1646665)) (node (lf 123709622395033) (lf 3514795) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 10404369013426366930962) (lf 132506789404901) (lf 1572928) (lf 10404369013426366930962)) (node (lf 4362510361) (lf 8523833403) (lf 4362510361) (lf 4362510361)) (node (lf 1794253) (lf 3244331) (lf 1794253) (lf 1794253)) (node (lf 15101305037) (lf 3342703) (lf 15101305037) (lf 15101305037)))) (node (node (node (lf 1543626759) (lf 53332555735073) (lf 3473791) (lf 1543626759)) (node (lf 88521223381137) (lf 1639370194458083372) (lf 136351522422836) (lf 88521223381137)) (node (lf 69823350956091) (lf 70927023808577) (lf 69823350956091) (lf 69823350956091)) (node (lf 62128917192783) (lf 3457353) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 1946329107) (lf 13134568226422339960868) (lf 109961363914776) (lf 1946329107)) (node (lf 385069) (lf 62129856946257) (lf 131956428636256) (lf 385069)) (node (lf 4899512325) (lf 17248952513) (lf 4899512325) (lf 4899512325)) (node (lf 188022797303878) (lf 3408215) (lf 188022797303878) (lf 188022797303878))) (node (node (lf 10256524826167014998022) (lf 66527500755017) (lf 131951865233436) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 2040055) (lf 29140480991253) (lf 29140480991253)) (node (lf 99135754527527676485877768) (lf 3244303) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 123159866572952) (lf 3391845) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 34636831121431) (lf 132506789404841) (lf 1884262) (lf 34636831121431)) (node (lf 8120606745) (lf 140754267504828) (lf 8120606745) (lf 8120606745)) (node (lf 6241787981) (lf 3391797) (lf 6241787981) (lf 6241787981)) (node (lf 6510338139) (lf 3482023) (lf 6510338139) (lf 6510338139)))) (node (node (node (lf 40133315338247) (lf 106390194929471084095471648) (lf 85771570872336) (lf 40133315338247)) (node (lf 123708011454617) (lf 1957999) (lf 125357211287616) (lf 123708011454617)) (node (lf 17114341567) (lf 70926620958785) (lf 17114341567) (lf 17114341567)) (node (lf 53331750363153) (lf 3244363) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 29139004465157) (lf 1892455) (lf 131951596797976) (lf 29139004465157)) (node (lf 7315365933) (lf 111225898279995991999184944) (lf 131956697071716) (lf 7315365933)) (node (lf 13691846853) (lf 3187075) (lf 13691846853) (lf 13691846853)) (node (lf 794713) (lf 3539287) (lf 794713) (lf 794713))) (node (node (lf 18143619768341) (lf 62129454227529) (lf 109961766567966) (lf 18143619768341)) (node (lf 1540277) (lf 2039929) (lf 1540277) (lf 1540277)) (node (lf 8560262142083443769540) (lf 3244315) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6510321755) (lf 3424615) (lf 6510321755) (lf 6510321755))) (node (node (lf 86441664369572614550765582) (lf 132506789388489) (lf 98967321215016) (lf 86441664369572614550765582)) (node (lf 8120508441) (lf 2089087) (lf 8120508441) (lf 8120508441)) (node (lf 15906611405) (lf 3350935) (lf 15906611405) (lf 15906611405)) (node (lf 8523620447) (lf 3408249) (lf 8523620447) (lf 8523620447)))) (node (node (node (lf 110512261177481) (lf 9445746397716005191840) (lf 123154966773776) (lf 110512261177481)) (node (lf 1324083581899038726) (lf 69826572574767) (lf 123158724870216) (lf 1324083581899038726)) (node (lf 96718788228421268288176160) (lf 17249067233) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 101553901350691461298487312) (lf 3178833) (lf 101553901350691461298487312) (lf 101553901350691461298487312))) (node (node (lf 83417800140907063963435012) (lf 135255904026855) (lf 1277980) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 1007715) (lf 1450033) (lf 1450033)) (node (lf 6912811079) (lf 3260675) (lf 6912811079) (lf 6912811079)) (node (lf 6510288969) (lf 3375457) (lf 6510288969) (lf 6510288969))) (node (node (lf 972865490711134356) (lf 66528037642313) (lf 131951999451166) (lf 972865490711134356)) (node (lf 2015422) (lf 136905708339416) (lf 2015422) (lf 2015422)) (node (lf 647245) (lf 3522847) (lf 647245) (lf 647245)) (node (lf 6241755165) (lf 3342701) (lf 6241755165) (lf 6241755165))) (node (node (lf 53330676293661) (lf 136905372803273) (lf 126455112319016) (lf 53330676293661)) (node (lf 35738221977645) (lf 14093889002892771967038) (lf 35738221977645) (lf 35738221977645)) (node (lf 5302181903) (lf 3522881) (lf 5302181903) (lf 5302181903)) (node (lf 8523604047) (lf 3539321) (lf 8523604047) (lf 8523604047))))) (node (node (node (node (lf 1006706695) (lf 1843297) (lf 3383707) (lf 1006706695)) (node (lf 123705863954589) (lf 62129722662989) (lf 125356405981236) (lf 123705863954589)) (node (lf 12953559197) (lf 2105473) (lf 12953559197) (lf 12953559197)) (node (lf 1712209) (lf 3375433) (lf 1712209) (lf 1712209))) (node (node (lf 1543675923) (lf 1876069) (lf 1245208) (lf 1543675923)) (node (lf 15570698409) (lf 131957436235982) (lf 139651399532616) (lf 15570698409)) (node (lf 1613893) (lf 17249018081) (lf 1613893) (lf 1613893)) (node (lf 1531274456746983444) (lf 3473749) (lf 1531274456746983444) (lf 1531274456746983444))) (node (node (lf 2080579607) (lf 57731273498697) (lf 123155772080156) (lf 2080579607)) (node (lf 132504104607913) (lf 16779231442) (lf 132504104607913) (lf 132504104607913)) (node (lf 44535120453701) (lf 3547567) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904298930329) (lf 3539297) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1286173) (lf 136904835916005) (lf 1638472) (lf 1286173)) (node (lf 8120705077) (lf 2089211) (lf 8120705077) (lf 8120705077)) (node (lf 1794255) (lf 3309867) (lf 1794255) (lf 1794255)) (node (lf 15101304989) (lf 3375473) (lf 15101304989) (lf 15101304989)))) (node (node (node (lf 2617434119) (lf 106390194929471084095537232) (lf 3506559) (lf 2617434119)) (node (lf 106113677893785) (lf 16175177957) (lf 139650057355316) (lf 106113677893785)) (node (lf 69823350956063) (lf 70927023743073) (lf 69823350956063) (lf 69823350956063)) (node (lf 53331750395977) (lf 3490121) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 3556941843) (lf 15839592677) (lf 123155503644696) (lf 3556941843)) (node (lf 163831125229612) (lf 62129856913489) (lf 136354475212896) (lf 163831125229612)) (node (lf 6778626117) (lf 17248821441) (lf 6778626117) (lf 6778626117)) (node (lf 188022797303830) (lf 3424599) (lf 188022797303830) (lf 188022797303830))) (node (node (lf 10671562903) (lf 66527500754985) (lf 139648446742556) (lf 10671562903)) (node (lf 4094074901) (lf 17114783975) (lf 4094074901) (lf 4094074901)) (node (lf 99135754527527676485861384) (lf 3178773) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6241869851) (lf 3457381) (lf 6241869851) (lf 6241869851))) (node (node (lf 86441664234464075638292494) (lf 136904835915977) (lf 1966192) (lf 86441664234464075638292494)) (node (lf 4362412057) (lf 140754267373756) (lf 4362412057) (lf 4362412057)) (node (lf 6241755205) (lf 3506485) (lf 6241755205) (lf 6241755205)) (node (lf 69825498701915) (lf 3391859) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 79790579942186610048679940) (lf 106390194929471083827036192) (lf 1179664) (lf 79790579942186610048679940)) (node (lf 55528894308389) (lf 69826572574823) (lf 126456722931776) (lf 55528894308389)) (node (lf 17114325151) (lf 70926084087873) (lf 17114325151) (lf 17114325151)) (node (lf 62127843385361) (lf 3293515) (lf 62127843385361) (lf 62127843385361))) (node (node (lf 1946329093) (lf 13208364209916567371846) (lf 136349643374616) (lf 1946329093)) (node (lf 7449485359) (lf 111225898279995991730552880) (lf 139653278580836) (lf 7449485359)) (node (lf 15302492357) (lf 3195139) (lf 15302492357) (lf 15302492357)) (node (lf 729161) (lf 3178845) (lf 729161) (lf 729161))) (node (node (lf 88520954929301) (lf 66527500738633) (lf 123155906297886) (lf 88520954929301)) (node (lf 12617949332) (lf 1693423836756508760) (lf 12617949332) (lf 12617949332)) (node (lf 7969930299079227113608) (lf 3293467) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6241869853) (lf 3457383) (lf 6241869853) (lf 6241869853))) (node (node (lf 1318945) (lf 132506789388457) (lf 105564391079976) (lf 1318945)) (node (lf 4228358203) (lf 14093889002893577404510) (lf 4228358203) (lf 4228358203)) (node (lf 5436465223) (lf 3375425) (lf 5436465223) (lf 5436465223)) (node (lf 6510338079) (lf 3449251) (lf 6510338079) (lf 6510338079)))) (node (node (node (lf 110512261243017) (lf 9445746397715736690848) (lf 131951059927056) (lf 110512261243017)) (node (lf 1384489) (lf 69826438291535) (lf 125357748158536) (lf 1384489)) (node (lf 141300197744829) (lf 17249067201) (lf 141300197744829) (lf 141300197744829)) (node (lf 132506252353737) (lf 3211601) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 99516339658901) (lf 135255501365446) (lf 92369446043676) (lf 99516339658901)) (node (lf 35737416605713) (lf 1007667) (lf 35737416605713) (lf 35737416605713)) (node (lf 4899528711) (lf 3293443) (lf 4899528711) (lf 4899528711)) (node (lf 8120967257) (lf 3408225) (lf 8120967257) (lf 8120967257))) (node (node (lf 972861642219094152) (lf 66528037642281) (lf 139648580960286) (lf 972861642219094152)) (node (lf 16510337174) (lf 140754200363224) (lf 16510337174) (lf 16510337174)) (node (lf 745551) (lf 3326241) (lf 745551) (lf 745551)) (node (lf 12839366271999406604316) (lf 3211631) (lf 12839366271999406604316) (lf 12839366271999406604316))) (node (node (lf 53330676293657) (lf 136905372803241) (lf 131952670539816) (lf 53330676293657)) (node (lf 35738221912093) (lf 14093884496544365527102) (lf 35738221912093) (lf 35738221912093)) (node (lf 100949364644900102929432590) (lf 3547567) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523603999) (lf 3187075) (lf 8523603999) (lf 8523603999))))))
set_option maxRecDepth 65536 in
private def p801070 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f609e81bd0359 0x35a1e6c4030799 0x101c1d541038206 0xbe2260c387097f) (w 0x101217cc311052e 0x22c03044c3880e 0x131e1118236898b 0x13260e481c70939)) (q (w 0x132425781c50949 0x10b40e1842e895f 0xbba264c4af086e 0xb7a265c2e7063e) (w 0x11d419384cd8506 0x133e2468483090a 0x13461d584070745 0x132a269c2e705dd))) (q (q (w 0x101c1de44d5820a 0x6aa26cc40509af 0x6e40d684db89a2 0x137e18682fa89bb) (w 0x13861eb83ed0761 0xe92271c11701b5 0x139e1df84e58806 0x69e0da8211034e)) (q (w 0x6b4108c4d70755 0xf0e1e283c289af 0x13a608e821706f6 0xbb2275c4e30935) (w 0x101c1bb44ed85ce 0x13c612284a889df 0x13ce24181c90919 0xe5a27ac2cd05b9)))) (q (q (q (w 0x2bc0b083670776 0x13e616682da89ef 0xb720bec17d0359 0xd0c1b444fb8506) (w 0x4241774369815e 0xdb6201836c89fb 0x13fe1e783ed074d 0x10c2280c22b0356)) (q (w 0x35a129c43504a6 0x13bc20245038212 0x13be18c82d8880b 0x1416048808f0925) (w 0x216048808508ad 0xf42283c4e507e9 0xb8c17d43d1880e 0x2a4140846e8a13))) (q (q (w 0x143616880e08a17 0xb6a1b3c367015d 0xeac0d7450f8592 0xd2610b83bd0692) (w 0x49604781070249 0xeba288c1c10859 0xebe0d6840b07ee 0x41ca83f10671)) (q (w 0x7d40d6451382c2 0xe9420183888a2b 0x8ba28cc1490a2f 0xd0c1a042918522) (w 0xd0e1e283b28683 0xece08582e105f5 0x146e0ed80390351 0x84a28ec2cb05b1))))) (q (q (q (q (w 0x4ac24844d789ae 0x844109451f892a 0xe3e1e2838e8423 0x6921e2c199042d) (w 0xce400045218256 0xe940d443398676 0x120c09584868677 0xd1e1a383708907)) (q (w 0x12d2057c365015d 0xe540b0425b84b6 0xdc61f683ea86cb 0x86415c83958782) (w 0x4ac12a81488433 0xe361f6838c8783 0xbea1f5c5170355 0xccc00042bf857e))) (q (q (w 0xd1419d4333866a 0x7d41088514866b 0xc1608b83048423 0xb7219dc3ff06a5) (w 0x7c03143458392 0xf2a1a9c1c900c7 0x43c17d43cb880e 0x13c06f451783fe)) (q (w 0xbde14b82f68a47 0x6a2292c12b0355 0x6aa268c1af09a2 0x13ac22945278a3e) (w 0xf4a023c043008e 0x61415444eb8806 0xa7c15084f68553 0x14a6260814a8543)))) (q (q (q (w 0xada1f4c3f707d1 0xb3416c452b87ce 0x13fe27f82288a5b 0xe921ebc3ed07ad) (w 0xfb41e743a589d6 0xe2e1f4838a879f 0xb5c0d784bf07e5 0x45406e43e98372)) (q (w 0x141c0d443ed85a2 0x93c25044eb85ae 0x4f4251424f84c6 0x8ac1e583aa8a0f) (w 0x88c09e812b0362 0xd061a080008757 0xa5c08e840505f9 0xe2c0a643cb8622))) (q (q (w 0x5360cb8297056e 0x36a0cbc3eb0295 0xfae17e838b8216 0x8ea1bec37f06f9) (w 0x37a202c13d0446 0x13e2297c11505a2 0xfdc1ea43318662 0xfde08280d487ab)) (q (w 0xc9c16d453188ca 0x14d60e382cd0a67 0x3c40778471084e 0x44c06d45378a62) (w 0xd761bf835c8a73 0xdfe21480f50919 0xdfc07580e9086d 0x109c0e3833086ff)))))) (q (q (q (q (q (w 0x38c074847108ca 0xcc629b846301d6 0x138a0abc13902ad 0xb3406f448d809e) (w 0x40e01f810289c7 0x148a29bc1b50a29 0x91c2024523859a 0x12be25784ce880b)) (q (w 0x5320bec1fd02f9 0xcfc000414d8496 0xcde19b8000867f 0x582000c33d0001) (w 0xe4c0b0433d8722 0xe4e1cb81608723 0x5fa0b0c39902c1 0xf24112417f8736))) (q (q (w 0xb0e1f782c2844b 0x5fa1adc40706b5 0x100c161417f880e 0xcf61ff833c8587) (w 0xe4219bc401066d 0xfc41b043918802 0xe061f8838086c3 0x21c2c3f10709)) (q (w 0xeec1ab400187c6 0xcfe1dd833e86af 0xd621c9c3bb0725 0xdd41b9435986ea) (w 0xd7e1ba835e86e7 0x8b21bac2470755 0xb4c11f4397812e 0xe6e14b83ea8733)))) (q (q (q (w 0x5660cf828102b1 0xbaa1d5c1b9035d 0x31420d43bb8526 0xa9411e43c98946) (w 0xf8e1738302854b 0x84a1f5c1ef0a11 0xf6c14641f183e2 0x1364109428d8726)) (q (w 0x7be0ea81ef07d6 0xe4e089811508bd 0xefa0f8c1d503e1 0xf6e1098335866a) (w 0xf8a0bac17505dd 0xa1415943ef863e 0x88c14b823687e3 0x44608882fa87ff))) (q (q (w 0x2cc19e83d90515 0x66c19e839c87b3 0x45e08b83e2873b 0x35a1f1c0110475) (w 0x3c1f140d7820a 0x5bc0b8822c801f 0x43417284de87c7 0x5c60b88228821b)) (q (w 0x192200c28505d5 0x3e6037807501f2 0x134a201c10b05f5 0xc64276431b8636) (w 0x96e130825a880f 0xa920bac175080d 0xfc281426184da 0x41a8804c84db))))) (q (q (q (q (w 0x143a026c0270003 0x6e427542a58646 0xa3c19582ea8647 0x133e0d082c686a3) (w 0x532269c28f05d5 0x4f426b414d827a 0x136619482da89af 0x13d2275c32505b5)) (q (w 0xa5c17e427984f2 0x142608781f90a07 0x11f2287c32505bd 0x10fa23cc479049a) (w 0x9ac16c443f820e 0x1ec0fb82168a77 0xc9413982d88a7b 0x15061e884048a7f))) (q (q (w 0x150e16582670479 0x1516165826705b1 0xa6c09d817d02fd 0x138411b417d897e) (w 0x1386095850082ff 0x6c22a3c223048e 0x13fc0d54549897e 0x76c03e821089ff)) (q (w 0x76c03e82128a97 0x15360da81f50626 0x4922a7c10705dd 0xc7c2a74551818e) (w 0x154e1d181aa8a9f 0x8722aac28f045d 0xa9c1804087810e 0x72427d42a78592)))) (q (q (q (w 0x155e045820489f7 0x56a2acc0c3056d 0xc6416d415b833e 0x8a40e984008ab7) (w 0x157606682c28803 0x9ac2afc32505b1 0x9e60e482788ac3 0x8fc11e81850285)) (q (w 0x71400f80608287 0xc161688304830b 0x52a1a2c2cb0689 0x158e202813d0142) (w 0x110a1e2c30f0789 0x2e404e45658212 0xd0205cc2370476 0x12e211dc02f0076))) (q (q (w 0x84a2b3c24d04ba 0xe620dfc315037e 0x71c152439984d2 0x18e0e28062854b) (w 0x17402d801f0395 0x15a60f382ee8397 0x14ea0c0c1810441 0xb242ad43218642)) (q (w 0xc8616783208a77 0xd12130c2cf04c1 0x90c1ff42cf84de 0xffe1888508868b) (w 0xdd20bac2e702e9 0x7f40be4375836e 0xd260fa834882fb 0x5d2078c0f108c1))))))) (q (q (q (q (q (q (w 0x6e426841758632 0x5f60c5817c8a13 0x5821a4c3130691 0x11e22adc1d503b2) (w 0x15740d5424f849e 0x42608480d488f3 0x156a2aec5630455 0x158e29081ab0476)) (q (w 0x45a2b5c27f0a59 0x4f411b411785a2 0xb1a2b6c223046f 0x6c2163c2e705a2) (w 0xc2415a41b1827a 0xd3c01e42b5852e 0x7d422f403d8666 0x654251434f83ee))) (q (q (w 0x60410e445f8332 0xadc059828c8303 0xc7408b40b38566 0x85c0b682128567) (w 0x66c25e82a28adf 0x13dc1cf83df017e 0x15bc15881790722 0x8520cdc0b7042e)) (q (w 0xac414d83690ab6 0x85605b83130182 0xde408e81b50335 0xdbc1b684bf0786) (w 0xfac17e807b06d6 0xc4c0fc82fb05ca 0x156c1ed419b821e 0x38c05384608563)))) (q (q (q (w 0xa7c25c436b817a 0x9fc13882b10536 0x2c41b481b506d6 0x34c17282fd016e) (w 0x1ec07184610336 0xc4c0fc82fb057e 0xc942b540b1821e 0xac6192852c853f)) (q (w 0x72425181470a6d 0x13a40d582b1086a 0xddc25f80e50366 0xc4c08e837909ca) (w 0x264099436989ea 0xd9427b80050702 0x13a42b781ab0326 0xa7414d84f50366))) (q (q (w 0xb941f582fd06d2 0xf0c1bc84e505f6 0x16189811d06f6 0x4ce1e581930941) (w 0x12e425a80990541 0xf0c274856f0266 0x266189811d06f6 0x70425183cb0941)) (q (w 0x9c413d82830132 0xbf4058800504fe 0x66c06982e507d6 0xafc03d80e308c2) (w 0x43c18981f905f6 0x26600c80a4800b 0x1423840b18842 0x341a0400581ce))))) (q (q (q (q (w 0x1a4015807100e6 0x34039402b806a 0x8ec006c06500e2 0xd64015802f006b) (w 0x85c2b7817902c2 0xf0c1bb835b0426 0x38c230402b86f6 0xcfc1b1809c80d3)) (q (w 0xd2038c027001e 0x15bc0bc816106b2 0x12fc1ae83bd042e 0xd60178039076a) (w 0x4fc151833907c1 0x2dc25e851502f6 0xbf401a803b005e 0x2fc27b409d83f2))) (q (q (w 0x38e10b856f073a 0x19405f802100e5 0xd341aa80af06ba 0x440718339078e) (w 0x27428a81af02f6 0xec0178039016e 0xfac17d82e5006a 0xc4c0fc807b05fa)) (q (w 0x3419f4021821e 0xf1c1b3835d06ae 0xec01082150182 0xfac03d8039005e) (w 0xbf405b82fb05ca 0x47418981f9021e 0xfac17e807b0056 0xc4c0fc82fb05ca)))) (q (q (q (w 0x160da8005021e 0x7c409583d90451 0x64c25a84b90446 0x70410b856f0312) (w 0xf0c20483cd03f2 0x9fc120811d081e 0xdf4034827b04e2 0x1ec08780050822)) (q (w 0x2641e4400d8626 0x9fc08e80bd001a 0x10441be80690506 0xc4c03d810f000a) (w 0x10d409e8344801b 0x342198431085a 0x9fc138827b0506 0x1a4072840b07aa))) (q (q (w 0xac421a400d800a 0x51428882170326 0x74055402183f2 0xac421a80c50826) (w 0x103c1e18021085a 0x34034811d017a 0x14208837d01ca 0x76189807b021e)) (q (w 0x2aa010c2cd09f5 0x47405e8069001a 0x43c002841106fa 0x107a015c31300f6) (w 0x157c22f83c90326 0x84166802b0032 0x7e420783c3042e 0x474034800d003a)))))) (q (q (q (q (q (w 0x43c002841106fa 0x360da831300f6 0x29200ec1c10949 0x654058402b803e) (w 0xd605e802b094a 0xd410b802b0039 0x394034800d086e 0xf0c08e80bd01ce)) (q (w 0x14208840f06fa 0x1ec0fc8313021e 0x3611184e0800b 0x7625883170975) (w 0x7418883130959 0x62409d8148803b 0xd61bf84608057 0x4f409f823b0449))) (q (q (w 0xf6013803c80cb 0x1ce0f981ed06c9 0x13aa04cc2d301c1 0xe140a0409d859a) (w 0xcc423040a586ca 0x2be02780da8157 0x462058c2c909dd 0xab42b640b7809e)) (q (w 0x7d410740c18782 0x13da06dc193037a 0xbda071c289050e 0x4ce09e8119875e) (w 0x1561f480550645 0xa5c17b82bd0471 0xcf41db81de82f3 0xf6008803c8313)))) (q (q (q (w 0x77a0cac2030565 0x5c40d2419b82be 0x4142b2412f825e 0x126418383f082e3) (w 0xb9c18d84fd05e2 0x3d423041c18936 0x4b409d851281eb 0x7b61368442825b)) (q (w 0x7060b881c10885 0x40e08184d5089d 0x7c622082e70a9d 0xfdc0f6c1ed0855) (w 0x40e081842683e7 0x14c4240852f091d 0xc8c284830b0086 0x76c07a81f283f3))) (q (q (w 0x7ce19880f108d2 0x80e17783b30241 0xb14170840301bd 0xad4051817881bf) (w 0xa1407082d30912 0x132c24780df05e2 0xdc4101832d0916 0xfe402183d10986)) (q (w 0xc2c16b83e907e6 0x41c04784cb091e 0x7cc01a84810882 0x6e416a81d303b6) (w 0x7e419880f108d2 0xd619880f108d2 0xdc0eb81dd0a25 0xbfc18482a2806f))))) (q (q (q (q (w 0x28e0af82e305f6 0x58206fc2e50221 0xbf417d817b05c6 0xb8c0bd81888223) (w 0x58618684df05fa 0x55205ac0b50201 0x4060e2819f04ea 0xbbc0aac2c501c1)) (q (w 0x44c0904179865e 0x1114080844c8227 0x41c0f381788203 0x1202080c46b0202) (w 0x1b410b417983da 0xbea036c11102ee 0x156a07bc2e501ee 0x1112036c1d900da))) (q (q (w 0x12120bbc49d03ce 0x3c4198849301ae 0x66a0eec02901d6 0xc01e415d82ba) (w 0x139425f81a5035a 0xb5c1f483f507e6 0x35c231403d8372 0xa4078819b88ca)) (q (w 0x201ac0eb006a 0x4fc09641ed80f6 0x22c21d412d8252 0xb4408a83ee8117) (w 0xc7c182845283e7 0x45c22941f985ce 0xe4c16883ee822f 0x454181420f822e)))) (q (q (q (w 0xc7c107411585a2 0x76c0bc8103091e 0x7ac07a81f703ea 0x74c07880eb006a) (w 0x5e619884688207 0x22402b852f069d 0xe4c23181050242 0xc1c232819b084e)) (q (w 0x7d407881030646 0xd407a817903ee 0xb9c08a408981d6 0xda081c48f0902) (w 0x774044402d805a 0x126c2468452806f 0x40a06bc0d70856 0x35c2478481063e))) (q (q (w 0xdc0fb81f501e2 0x7ac07a80890052 0xd604f80eb006a 0xde21d848d089d) (w 0x872016c02d0355 0x364286805700b2 0x3b42154089863a 0xd423040d78902)) (q (w 0x7c140815a81eb 0x45613b82308207 0x119423981eb03e5 0x3e00780b88243) (w 0x8c205cc0190835 0xcc242415b84d2 0x7c0ac4179885e 0x3cc2134159838a)))))))) (q (q (q (q (q (q (q (w 0x40a0eec1210337 0xa406c4103838a 0x85618a8323041f 0x2240f081a1058d) (w 0x77410a847308d2 0x111a0d0c12103d6 0x118a042c0850116 0x4840d0808b81ce)) (q (w 0x45c14a81f88243 0x108a08bc4d50382 0x7ac08b810901e6 0x8240ed81f703a6) (w 0x82c16b83f906e2 0xda08bc1b90242 0x7dc0ed811704da 0x38201bc4690242))) (q (q (w 0x146168819500a2 0x17e00f81c500bd 0x7ac01b808900a1 0xde231812103a6) (w 0x110a028c3ed08c9 0x1192044c0950122 0xdc07381eb03e6 0x14640d5403788e6)) (q (w 0x45e0b880d48123 0x1424021852f008d 0x109c23181170062 0x4402a81ec8063) (w 0x6940d681bf0006 0x9c27284bf0786 0xc8c1fa83f307f6 0xc418a82d707d2)))) (q (q (q (w 0x42422140038372 0x9e0ed81d309aa 0x74c01381f10901 0x108a013c00303b6) (w 0x3cc21480318212 0xdc00181db004e 0x9e07684268007 0xec02640038006)) (q (w 0x6fc03e803c808f 0xf618a81b90352 0xf0c10980770395 0xb5c19183fb0052) (w 0x15610381b905aa 0x23410b81990831 0x10c02a412180ee 0x39c01e405587d2))) (q (q (w 0xfec1e183f509ca 0xf618a81b905ae 0x76c21e810908c5 0xc0298051007a) (w 0xe02880e7006e 0x14201ec0430a19 0x6420b41718336 0x6860e284c4832b)) (q (w 0xdc01e820f0a11 0x5cc0b441bf88c6 0x88410082e705d6 0x15c02c8181043a) (w 0x14341f4830701b2 0x6fc234803d03a6 0xe01b800302e2 0x6e409d812d0059))))) (q (q (q (q (w 0xc231402d83ae 0xc07380508007 0x14c4231400388e6 0xbe201ec19b006f) (w 0xa5c0858237057a 0x11ac08a846f015e 0x1144027809908da 0x130c1e8812b00a3)) (q (w 0xa40d5812707e6 0xc3416b83f509ca 0x682096c1b900af 0x119c2348169803e) (w 0x4b40b8c451009e 0x7fc0fa803701b2 0xf601e80f50006 0x43c025802d02c1))) (q (q (w 0x6e402b8002805b 0x6b400884c3005a 0x5bc1f483f3097e 0xb5c1fa84e50356) (w 0xc3401483230372 0x14f4028402d8006 0x49c0958147005a 0x139406c80290356)) (q (w 0xf0c26183d107ea 0x12fc01e81ad07f6 0xdc18682d707e6 0xb607a81b90006) (w 0x7142838351093d 0x56420f405180c2 0x4e402880930836 0x47405f8469032a)))) (q (q (q (w 0x4c428182a101fe 0x5ec03c8341014a 0xb8c17e81610222 0x145c087804b05c2) (w 0x4341fe837d02e2 0x6b400880430986 0x6e416b83f3097e 0x74c001830d07d2)) (q (w 0x153421e404b82de 0xfc19181ab0096 0x139401680d90052 0x3d41fd83c307ea) (w 0xdc18682d7007a 0xdc0cd81b90006 0x264236402d88c6 0x119201ec13d006f))) (q (q (w 0x7fc228804f0a72 0xb407380ed084e 0x21402d403f8006 0x11b2025c0290072) (w 0x45423740518732 0x11a2030c46b00af 0x3b4016407983ea 0xa5c0804093884e)) (q (w 0x4d40a781410922 0xaf40b5816d025e 0xe2c17e82fb0222 0x39c044805b0026) (w 0xd041c183b702ba 0x4402f83370666 0xbc01c803b0272 0xe3c0d581ad0052)))))) (q (q (q (q (q (w 0x13941e684bf0986 0xfd41f983fb0086 0xc0dc82d707d2 0x17e103803f005a) (w 0xf4052c5290359 0x12440838112817f 0x16c00980bf088a 0x2fe0448063009e)) (q (w 0x11ba07ac30d08c9 0x42c07a8123018e 0x8b414580ad0146 0xf9417182c3044a) (w 0x4f411d818907ba 0xc24183813f0276 0x32c06880390006 0x103c1d683cd005a))) (q (q (w 0x28e0dc81af0686 0x73c012802300dd 0xee41a581df002e 0xe4017823b066e) (w 0x20c07c40178076 0xedc1dc833b06be 0xd7c041402383be 0x73c0ce806f0742)) (q (w 0x54003802302be 0x28c0a58149002e 0xc184830d006a 0xd740168039005e) (w 0x6bc1d8838d076a 0x134c25c40078372 0x4f4161839905c2 0x524032846b0272)))) (q (q (q (w 0x74c003816d07c6 0x3440018309060e 0xeb41e6802d0196 0xfc0d783b1071a) (w 0x14c02184670372 0x2fc228808900c6 0xc1c014802d0072 0x17c18681b9007e)) (q (w 0x292003c2070006 0x4c01b8467027a 0x224031800700b6 0xb40dc80290072) (w 0xc02f830d007e 0x4e021803c800f 0x126200ac18508cd 0x5404a849102b2))) (q (q (w 0xeac0218013002f 0x13741d18139097e 0xc3418480070356 0xfc00181b900be) (w 0x111c0738504800f 0x41a0806d0047 0xe401d80110396 0x6ac0d68029005e)) (q (w 0x139425f84c30786 0xfd41f983fb0086 0x6e416a82d707d2 0x14c01f802d0006) (w 0xc2c2344001800e 0xc0038001004b 0x1e01984268003 0x125a000c0010125))))) (q (q (q (q (w 0x56404c84990736 0x4c00a80950922 0x130c0d6813901ce 0xfa41f98043097e) (w 0xb400181b905ae 0x1442354013807e 0x18200ac12b027a 0xc24093803d8256)) (q (w 0x17e00f850a80a3 0x4c184805108ce 0x14604980010006 0x2030c281014d) (w 0x12fc0d68139002a 0xfc0dc82d707e6 0x111419685508003 0x17c00ac4910946))) (q (q (w 0x17c28d846880bf 0xe6c01b405f8372 0x4073805f00cb 0xfcc02184e50986) (w 0x6e416b83e907ea 0x14401f802d0006 0x9c0288003004a 0x4f400b4001805a)) (q (w 0x4e40738309006e 0xeac0d682d70086 0xe8c27284bf07ea 0xfc01680030372) (w 0x18c01e8014802f 0x4c18683090112 0x6a409380290072 0x40018017034a)))) (q (q (q (w 0x72a009c1b9005a 0x10c01480390046 0xb541f4832300aa 0xc0098025005a) (w 0xc8a009c001007e 0x4c0168001000e 0x4f4030842c802b 0x12fc0d680990866)) (q (w 0x6a428483a30086 0x35c21a80c7000e 0x4c00a830d0612 0x3b401f80c90006) (w 0x11840dc802d0002 0x3642314001806a 0x4e13881428007 0xada00ac1c30999))) (q (q (w 0xa0c2964017872a 0x9601480028047 0x9e2a681db0669 0x102016c00108e1) (w 0x46c06c80dd016e 0xbd4084802d059a 0xd601682cd01c2 0x11cc02080590a75)) (q (w 0xd4084802d0006 0xd601682cd01c2 0xf601a8067022d 0x10408f805905b5) (w 0x119406c80dd01aa 0xb34070802d059a 0x118c01a803d005a 0xf61938568806b))))))) (q (q (q (q (q (q (w 0x147201fc3a50689 0xc9c296405184e2 0xa3c13b822e80ab 0x60c0b2820480bf) (w 0x5640cf821b026e 0x4da030c32b0206 0x186081806103ca 0x6aa031c1c70a65)) (q (w 0x155c10d403f807e 0x58c0b281730442 0x101a033c3bb05d6 0x1482036c1750526) (w 0x12640ed854d09ce 0x139c06d406f889a 0x4d2044c5210107 0xd1422540938522))) (q (q (w 0xec40ed83d7089a 0x143a04ac5150422 0xc9c00a40a384fe 0x5f41c3802a802b) (w 0x2b620081a4814b 0xb6a043c1e7010d 0x15ac16684ad038e 0x2fe14181cc816f)) (q (w 0x14b2065c1c90999 0x139423c40d184f6 0x6dc0d88375075a 0x8aa06bc2230256) (w 0xf3416181ab019a 0xb3400940cd89ca 0x2ee05d84f68027 0x1cc01584c1035d)))) (q (q (q (w 0xec11d83390ab6 0x12f2015c1d9005e 0x242017c12b09b6 0x2460958193027a) (w 0x13c06cc01308b5 0x2e2070c2cd09f6 0x5fa02dc05b06a6 0x4f425e80b9857a)) (q (w 0x39e14b81f50266 0x3d61a1840f0735 0x15b207cc27105bd 0x9ec16c4101852e) (w 0x9fc13884b88207 0x1ce1b08072821b 0x44621880cb093d 0x1324088827b05bd))) (q (q (w 0xbe408580ae8223 0xf442618237057a 0x3d40d640af852e 0xdc415c4113827a) (w 0x140416080d2822b 0x53c005814881a7 0x12015c02b0017 0xc9c2344117819e)) (q (w 0xc64239411d805a 0x47e08e802d03ea 0xf12091c4fb084d 0x13c03240818102) (w 0x109c032c343081e 0x4b608f81af060e 0x13ec22a80e701b1 0xc1c166812d084a))))) (q (q (q (q (w 0xb4192811d08de 0xd408e80cf000a 0x36c0d1802a819f 0x4841a984910326) (w 0x33c21584990886 0xec425f838d077a 0xc941948307035e 0xa408f811d005a)) (q (w 0x6b2015c0350072 0x1ac023801100ca 0x45c213801188a2 0xb4192830708de) (w 0xac01a811f023a 0xae016832908ca 0xb4023c32508dd 0x115407380e080d7))) (q (q (w 0x63405d40cf809e 0x37c07e807505fa 0x1ec002810f0692 0x33c07a8036800b) (w 0x1421382cd09f6 0x764016830700d6 0xd7408e84d103aa 0x6bc1a1840f076a)) (q (w 0x11940158035023e 0x119a002c02d0652 0x47c18380370226 0xae01682cd09f6) (w 0x66406280170101 0x11bc0158426802f 0x14021802d064a 0x394016831908e6)))) (q (q (q (w 0xca42324005806a 0x1601680050057 0xde14f80b70869 0xd40fa80050066) (w 0x21c212406b805a 0x12aa03ac1790846 0x6440c4407b8a6a 0xe8c1c38149034a)) (q (w 0x11a40e3821e8103 0x20409480b3030e 0xec41f383d70202 0x7f40f581b10a92) (w 0x7fc042831103f6 0x1ac14b80350072 0x14028807b027a 0x532043c02d03ea))) (q (q (w 0x71c00c841d018a 0x13402e804b0012 0x14403d80870086 0xa4002802d010a) (w 0xd401d80390066 0x1ac18881ff03ea 0x4f41e880808013 0x10c4219812b0202)) (q (w 0xb400480d100a2 0xd40198039000a 0x1ac0fd81fd03ea 0x12740bb821c8013) (w 0x132403a80cb010a 0x7ac0fa81ff0012 0x1401680c90002 0x2601a80390066)))))) (q (q (q (q (q (w 0x6600280370059 0x6b2025c0350066 0xa5c09e81190172 0x176028807a809b) (w 0x17602e80510865 0xcc002802d009a 0x12c1888009006a 0x89c162806680d7)) (q (w 0x44416d849d02ee 0x10b2033c4c90196 0x1ac0338179002a 0x324000804b0556) (w 0xe417a8005005a 0x14b200ac0350066 0xa7c237404b821a 0x158a03ac02d00d7))) (q (q (w 0xec4272838d0016 0x42005c12b075a 0x29400581af022e 0xcc06884b30256) (w 0x140288009006a 0xc4c0738193005a 0x1152008c075002a 0xd0c20783ff00ca)) (q (w 0x23402d8043035e 0x128414b80170836 0x32c0288011088a 0xe40148005005a) (w 0x541898009006a 0x3e4219400980ea 0x81c0a280e7039a 0x44011842c8023)))) (q (q (q (w 0x5418980750012 0x1401680350066 0xd407280188013 0xa7c06884b48023) (w 0x54017804a802b 0x7d40168009000a 0x13ec25140118022 0x39414f82cd086a)) (q (w 0x4601a802d0022 0x115c09580af0aa5 0x5606885350952 0x344218812b007d) (w 0x39402e813d002a 0x14004801103fe 0x172004c035005a 0xd4004804d01ca))) (q (q (w 0x441888005005a 0x56028846c8013 0x240738005005a 0x13e2004c0110622) (w 0xa0c23340118992 0x1401680198a5a 0x2b2004c0090047 0xeb417084e5079a)) (q (w 0x88c09581b101ae 0x33417080ac8053 0x1c201fc4e5079a 0xf4c20284c70532) (w 0x4ac1118029007e 0x11aa01dc03b027a 0x27c01d804b81a2 0x19601b805d00b7))))) (q (q (q (q (w 0xfc1c483d30181 0x1c6095822309fe 0x12dc25482a50861 0xdc032807101a2) (w 0x3a032c05d027a 0x12419f83d306c6 0xa404d803f008a 0xcc006812b0446)) (q (w 0x394032400d827a 0xd401680050012 0x27c01d846e808b 0x12ec246845c8077) (w 0xec017809103ee 0xb3416d81cd0096 0x541038145053e 0x140168035008a))) (q (q (w 0x12a2004c0230012 0x1c4166810300c6 0x17409e803700b6 0x10c2011c0010022) (w 0x8c068800700e2 0x4401b805d027a 0x4ac01f40078002 0xc3c07340238446)) (q (w 0x3c0c78072805f 0xeb41e98149097a 0xa409580230712 0x1401a809f0446) (w 0x9ec236846b027a 0x1400380510a5a 0x1e0028019006a 0x13e2007c05f08dd)))) (q (q (q (w 0x119a00cc52d017e 0x1427c80190386 0x34025401980a6 0x1c00a8019013e) (w 0xf2002c035000a 0xb14165844b020e 0x1514224400780c6 0xb3c225400d8896)) (q (w 0x10c1cd4015888a 0x6625f84c3035e 0xb3426c81c908cd 0xde135846c8053) (w 0x13942ad83bf01b5 0x145409f85630476 0xc3c0c980a50016 0xdc237800b8256))) (q (q (w 0x11b201dc0290a5a 0x14b401d846b04ce 0xe40038469084e 0x5541764007884e) (w 0xe5c069828501f6 0xf3c1d48347012e 0x10c09581ab074e 0x1dc21f82028077)) (q (w 0x36c10b81d303b6 0x9ac23f830f0326 0xefc0d7803b08fa 0xe8c27284bf0986) (w 0x7d4296812b0356 0x99c25c403b8052 0x20c0d4403d88d6 0xa1408a403f861e))))))))) (q (q (q (q (q (q (q (w 0x74c10182f3081a 0xf41878193007e 0x41c092808f017a 0x14b40fa800d006e) (w 0x9ac13984b2801b 0x340ed803f007a 0x3629680290076 0xb2c01bc06308d1)) (q (w 0x109c003800d00f6 0x8c1d64007800a 0x11ba006c029097a 0xb3416c846b04e6) (w 0x7d40068029005e 0xda003c007084e 0x1e2138007059a 0x9ac24a800b0931))) (q (q (w 0x9cc24a400b84ce 0xbc1d684990046 0x2d2006c1f5097a 0x34c1cb837301ee) (w 0xf3c0be81db0ab6 0xc3c01f83470986 0x25c1d483a3074e 0x125428f85270932)) (q (w 0x125c133826b0016 0x7d40e48491001a 0xb3424982d905b6 0x1c21584770a6a) (w 0xc840364007800a 0xb9c0f184ce8017 0xaec153400d8996 0x7a40b381d10602)))) (q (q (q (w 0xb9c27681750996 0x3603182d9001a 0x119400383ed08e5 0x13641fb84f2800f) (w 0x1c21382cd05aa 0xa618780888047 0xf341c683d70ab9 0x145411183ad0762)) (q (w 0x11d424284870906 0x122a01bc13d028a 0xdc014848904d6 0x1222014c485090e) (w 0x14fc133848b005e 0x123c24281db0052 0xa608381050882 0x18c01480d508c5))) (q (q (w 0x8c21382cd05b2 0x2a011c007000a 0x2c4164800d04ce 0x3608284628017) (w 0x1c01184270016 0x1182003c02b08ca 0x16003800501d2 0x119400283f708c5)) (q (w 0x1e09584fe800b 0x14120832905b1 0x8ba002c2cd08ca 0xb2005c28f04ca) (w 0x142384023800a 0xa60758460800b 0x118412c855508d5 0xa4002402b8482))))) (q (q (q (q (w 0xb606380a68053 0x119a01bc2410151 0xa401b803b803e 0x2a2014c023084e) (w 0xac01140378076 0x97c23a402b800a 0x8c01580d50916 0xa40068029000a)) (q (w 0x3401b8426801b 0x11ea006c0230482 0x2e127847f0016 0x2c23782410059) (w 0x514131825d04ae 0x2e0028023001a 0x2c00280ed08c5 0x1408280d5000b))) (q (q (w 0x11ac0498056800b 0x1600284648017 0x10ca006c2730aa9 0x1a4002402380f6) (w 0xa6c295402988c6 0x9a015c18b02fa 0x92c0264027836a 0x5e1898016805b)) (q (w 0xba01dc1c500c1 0xb2c2b0402f837a 0xfe0588472807b 0xc28680590081) (w 0x42406484730a76 0x9f42af40038052 0x11607780048083 0x65c1d180a10a81)))) (q (q (q (w 0xc2024c5250a8e 0x9c00a4031804e 0x8d4018801584da 0x1272025c005008a) (w 0x132416e853304de 0xa4001804b008a 0x54219404b859a 0x1360138444802b)) (q (w 0x49c0c381570129 0x6ac2ac801b041a 0xe8c1f384150352 0x113414b8019002e) (w 0x5e18981f5004e 0x6600c83bd0a99 0x90400b84b50892 0x13402081c905ba))) (q (q (w 0xb3400a842704da 0x56002831303ea 0x5e25082790865 0x9b425180190889) (w 0x14fc00b842704f2 0x7d41898045002a 0x11a200ac2cd000a 0x5402284c90a66)) (q (w 0xc01482cd0096 0x5e013844a802b 0x5423040198956 0x1124189854a802b) (w 0x4ac024401b8952 0x9b400c813d0036 0x27429681cd0482 0x5140068325000a)))))) (q (q (q (q (q (w 0x1bc256400d807a 0xc6018842e8037 0xbd42a182a9047d 0xba01ec267059a) (w 0x10bc219843504a2 0x1f40ed84d6805f 0x12b422684b903ea 0x12d2020c2f5003a)) (q (w 0x38c003401b8036 0xbec14e82bd05c6 0x14941d184c305fa 0x86407f828c800f) (w 0x1f40ed81ef09d2 0x12d422481930056 0x4ac094826d0952 0xae00282f5003a))) (q (q (w 0x1c00dc26d0035 0x6b417d813b05ca 0x14941d184bf0986 0x1417a801d0236) (w 0x1f40ed81a6800f 0x12d413681930892 0x1401580070952 0x6bc02184e2800f)) (q (w 0x42c29283a3097e 0xac29184588057 0xc403c810b021e 0xae00280ab008a) (w 0xac00380c30035 0x11408d803100f2 0x14055800d04b6 0x2ac006803c800f)))) (q (q (q (w 0x9b40204007800e 0x9b400b401b800a 0xbd400e802d0046 0xbc03c801b000a) (w 0x114055800d000e 0xa4001801508c2 0x1e12080088007 0x3623180e50009)) (q (w 0x119c00ac2cd0245 0x132427a400d801a 0x360068002802f 0x6e0028007007d) (w 0x85c17e82af0069 0x12fc1a183bd081e 0x374021810b035e 0xb2c0fa80c90132))) (q (q (w 0x112200ec0050626 0x6412183db03b6 0x8ca011c31303ea 0x35405482e902a6) (w 0xac01180348057 0x32429684f50212 0x1ac00e800500fe 0x13d200ec00500fe)) (q (w 0x742344023839a 0x154029801b0046 0x10e200dc005000e 0x13200ec4a70042) (w 0x7400a842d04da 0x1c058801b002e 0x36001800d000a 0x1c12a80470a59))))) (q (q (q (q (w 0x1c005401b800a 0x11b2003c005028a 0x1c12581450026 0x3400280090036) (w 0x6d423440038006 0x3600180ab000f 0x127400bc283002d 0x6d40db800d0376)) (q (w 0xc9c008400d8006 0x6ec0da81b7001a 0x94001c4710006 0x1c014800d8192) (w 0x6d40db849c800f 0x1e05580068023 0x5400dc03308c5 0xa00ac003000e))) (q (q (w 0x119a00dc4270036 0x4c003401d802a 0x2a009c46d002a 0x1c009824b048e) (w 0x24120801d002a 0x42004c005000e 0xe40338327002e 0x6dc29d80a3095e)) (q (w 0x14c00481b3036a 0x1c04f80030036 0x12001c471001a 0x1e00181b901e2) (w 0xc0dc808b0009 0x2e27884aa8013 0x11aa006c26108e5 0x36006846d048a)))) (q (q (q (w 0x4621882450865 0x1c001800d0001 0xbf414a823c801b 0x7d40d78343081e) (w 0x1418680010482 0x26402180030372 0x11a416980dd0216 0x9142244013801a)) (q (w 0x3cc008826d0032 0x2c0dc8005004e 0x2410780030002 0x1c0078013001a) (w 0x66c00240098556 0x119a005c0030372 0x13c235803b04ae 0x95c12284a08023))) (q (q (w 0x127c12684b28027 0x5a401d40138026 0x2c00880990026 0xc000800d05ea) (w 0xda004c009000e 0x2e120846b04ae 0x1c155800f0011 0x1407982528013)) (q (w 0xc00080090372 0x40058006801b 0xe62005c00d0006 0xa44054813502a2) (w 0xc000824102b6 0x128a005c0070016 0x10ca006c435003e 0x3412484a1003e))))))) (w 0x6e400280a901e6 0x42b380070482 0x580030012 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok801070 : (runProg 5 (evenMask 217) (s801070,get4 s801070 0) p801070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h81 h91 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801070 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2411,Z3868,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z797,Z2692,Z4035,Z797⟩,⟨(R Z1524 u62 62),Z3258,(R Z1524 u62 62),(R Z1524 u62 62)⟩,⟨(R u101 Z1986 101),Z3635,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R Z323 u5 5),Z2487,Z3915,(R Z323 u5 5)⟩,⟨Z992,Z2824,Z4107,Z992⟩,⟨(R Z1655 u92 92),Z3295,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),Z3696,(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z2647,Z3944,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨Z1197,(R u57 Z2927 57),Z1197,Z1197⟩,⟨(R Z1788 u33 33),Z3327,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u42 Z2234 42),Z3761,(R u42 Z2234 42),(R u42 Z2234 42)⟩⟩,⟨⟨(R Z616 u92 92),Z2666,(R u81 Z3982 81),(R Z616 u92 92)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z3105,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3501,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R u126 Z2358 126),Z3821,(R u126 Z2358 126),(R u126 Z2358 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2437,Z3882,(R u1 Z90 1)⟩,⟨Z809,Z2766,Z4043,Z809⟩,⟨(R u126 Z1545 126),Z3269,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2016,Z3653,Z2016,Z2016⟩⟩,⟨⟨Z459,(R Z2562 u58 58),Z3923,Z459⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R (R Z2856 u87 87) u117 117),Z4133,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨(R u42 Z1723 42),(R u126 Z3303 126),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3715,(R (R u42 (R Z2140 u41 41) 42) u58 58),(R (R u42 (R Z2140 u41 41) 42) u58 58)⟩⟩,⟨⟨(R u43 Z521 43),Z2652,Z3953,(R u43 Z521 43)⟩,⟨Z1288,(R u121 Z3026 121),Z1288,Z1288⟩,⟨Z1839,Z3341,Z1839,Z1839⟩,⟨Z2269,Z3774,Z2269,Z2269⟩⟩,⟨⟨Z678,Z2677,(R u81 Z4000 81),Z678⟩,⟨(R u28 Z1408 28),(R u126 Z3199 126),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3525,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2377 u106 106),Z3828,(R Z2377 u106 106),(R Z2377 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2457,Z3886,(R u1 Z103 1)⟩,⟨Z816,(R u126 Z2796 126),Z4067,Z816⟩,⟨Z1569,Z3273,Z1569,Z1569⟩,⟨Z2023,Z3661,Z2023,Z2023⟩⟩,⟨⟨(R u42 Z472 42),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3932,(R u42 Z472 42)⟩,⟨(R u21 Z1077 21),Z2869,Z4140,(R u21 Z1077 21)⟩,⟨(R u42 Z1732 42),Z3309,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3721,(R (R u43 (R Z2194 u41 41) 43) u59 59),(R (R u43 (R Z2194 u41 41) 43) u59 59)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u107 107),Z2657,(R u81 Z3962 81),(R (R (R Z560 u67 67) u73 73) u107 107)⟩,⟨(R u28 Z1302 28),(R u121 (R u91 Z3038 91) 121),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z1848,Z3427,Z1848,Z1848⟩,⟨(R u101 Z2304 101),Z3784,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z747,Z2682,(R u81 Z4012 81),Z747⟩,⟨(R u28 Z1412 28),(R u126 (R Z3209 u122 122) 126),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u37 Z1913 37),Z3570,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2386,Z3854,Z2386,Z2386⟩⟩⟩,⟨⟨⟨Z184,Z2461,Z3903,Z184⟩,⟨Z901,Z2813,Z4075,Z901⟩,⟨(R (R Z1603 u87 87) u93 93),(R u126 Z3291 126),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2031,Z3670,Z2031,Z2031⟩⟩,⟨⟨(R u42 Z478 42),(R Z2616 u59 59),Z3939,(R u42 Z478 42)⟩,⟨(R u21 Z1142 21),Z2885,Z4150,(R u21 Z1142 21)⟩,⟨Z1765,Z3321,Z1765,Z1765⟩,⟨(R u43 (R u42 Z2226 42) 43),Z3749,(R u43 (R u42 Z2226 42) 43),(R u43 (R u42 Z2226 42) 43)⟩⟩,⟨⟨Z595,Z2662,Z3973,Z595⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z3100 u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1869,Z3449,Z1869,Z1869⟩,⟨(R u42 Z2340 42),Z3810,(R u42 Z2340 42),(R u42 Z2340 42)⟩⟩,⟨⟨Z780,Z2687,Z4022,Z780⟩,⟨(R u21 Z1461 21),(R Z3233 u59 59),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u37 Z1961 37),Z3615,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2392,Z3862,Z2392,Z2392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2418,Z3875,(R u1 Z44 1)⟩,⟨Z803,Z2693,Z4038,Z803⟩,⟨Z1538,Z3260,Z1538,Z1538⟩,⟨(R u101 Z1995 101),Z3644,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z360,(R u57 Z2490 57),Z3918,Z360⟩,⟨(R u28 Z994 28),(R Z2829 u53 53),Z4110,(R u28 Z994 28)⟩,⟨(R Z1657 u92 92),Z3296,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u42 Z2135 42),Z3707,(R u42 Z2135 42),(R u42 Z2135 42)⟩⟩,⟨⟨Z512,Z2648,Z3946,Z512⟩,⟨Z1200,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z1200,Z1200⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3328,(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,⟨Z2266,Z3762,Z2266,Z2266⟩⟩,⟨⟨(R Z617 u92 92),Z2667,(R u81 Z3984 81),(R Z617 u92 92)⟩,⟨(R u28 Z1405 28),(R u57 Z3117 57),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u101 Z1889 101),Z3505,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u126 Z2365 126),Z3823,(R u126 Z2365 126),(R u126 Z2365 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2438,Z3883,(R u1 Z92 1)⟩,⟨Z810,(R (R Z2777 u53 53) u62 62),Z4046,Z810⟩,⟨Z1553,Z3270,Z1553,Z1553⟩,⟨Z2017,Z3654,Z2017,Z2017⟩⟩,⟨⟨Z465,(R Z2565 u58 58),Z3925,Z465⟩,⟨(R (R Z1041 u82 82) u92 92),Z2859,Z4134,(R (R Z1041 u82 82) u92 92)⟩,⟨(R u42 Z1726 42),(R u126 Z3304 126),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3716,(R (R u42 (R Z2141 u41 41) 42) u58 58),(R (R u42 (R Z2141 u41 41) 42) u58 58)⟩⟩,⟨⟨(R u43 Z525 43),Z2653,Z3954,(R u43 Z525 43)⟩,⟨(R u28 Z1291 28),(R u121 Z3027 121),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z1842,Z3352,Z1842,Z1842⟩,⟨(R (R Z2270 u106 106) u107 107),Z3775,(R (R Z2270 u106 106) u107 107),(R (R Z2270 u106 106) u107 107)⟩⟩,⟨⟨Z724,Z2678,(R u81 Z4002 81),Z724⟩,⟨(R u28 Z1409 28),(R u126 (R Z3205 u122 122) 126),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z1905,Z3563,Z1905,Z1905⟩,⟨Z2382,Z3829,Z2382,Z2382⟩⟩⟩,⟨⟨⟨Z141,Z2458,Z3895,Z141⟩,⟨Z821,(R (R Z2802 u86 86) u117 117),Z4070,Z821⟩,⟨(R u91 Z1585 91),Z3274,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2028,Z3663,Z2028,Z2028⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z2593 u82 82) u122 122),Z3933,(R u42 Z475 42)⟩,⟨(R u21 Z1080 21),Z2880,Z4141,(R u21 Z1080 21)⟩,⟨(R Z1735 u33 33),Z3317,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2223,Z3722,Z2223,Z2223⟩⟩,⟨⟨Z565,Z2658,Z3966,Z565⟩,⟨(R Z1313 u58 58),(R u121 (R u91 Z3040 91) 121),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1859,Z3441,Z1859,Z1859⟩,⟨Z2329,Z3786,Z2329,Z2329⟩⟩,⟨⟨Z748,Z2684,(R u81 Z4016 81),Z748⟩,⟨(R u28 Z1413 28),(R u126 (R Z3210 u122 122) 126),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u101 Z1934 101),Z3604,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u43 Z2387 43),Z3858,(R u43 Z2387 43),(R u43 Z2387 43)⟩⟩⟩,⟨⟨⟨Z185,Z2482,Z3906,Z185⟩,⟨Z903,Z2814,Z4078,Z903⟩,⟨Z1606,(R u126 Z3292 126),Z1606,Z1606⟩,⟨Z2034,Z3680,Z2034,Z2034⟩⟩,⟨⟨(R u42 Z479 42),(R Z2618 u59 59),Z3940,(R u42 Z479 42)⟩,⟨(R u21 Z1145 21),Z2886,Z4164,(R u21 Z1145 21)⟩,⟨(R u43 Z1770 43),Z3322,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u43 (R u42 Z2227 42) 43),Z3756,(R u43 (R u42 Z2227 42) 43),(R u43 (R u42 Z2227 42) 43)⟩⟩,⟨⟨(R Z612 u92 92),Z2663,Z3974,(R Z612 u92 92)⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R Z3101 u92 92) u122 122),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩,⟨Z1870,Z3460,Z1870,Z1870⟩,⟨(R u42 Z2342 42),Z3816,(R u42 Z2342 42),(R u42 Z2342 42)⟩⟩,⟨⟨Z787,Z2688,Z4026,Z787⟩,⟨Z1500,(R Z3234 u59 59),Z1500,Z1500⟩,⟨(R u37 Z1970 37),Z3618,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u43 Z2394 43),Z3863,(R u43 Z2394 43),(R u43 Z2394 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z2434 u107 107),Z3880,(R u1 Z45 1)⟩,⟨Z804,Z2753,Z4041,Z804⟩,⟨(R u126 Z1539 126),Z3263,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u101 Z1996 101),Z3645,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z371,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3919,Z371⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),Z2837,Z4111,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨(R Z1658 u92 92),(R u126 Z3301 126),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3708,(R (R u42 (R Z2138 u41 41) 42) u58 58),(R (R u42 (R Z2138 u41 41) 42) u58 58)⟩⟩,⟨⟨(R u43 Z516 43),Z2649,Z3949,(R u43 Z516 43)⟩,⟨Z1202,(R u121 Z2935 121),Z1202,Z1202⟩,⟨Z1818,Z3331,Z1818,Z1818⟩,⟨Z2267,Z3763,Z2267,Z2267⟩⟩,⟨⟨(R Z643 u5 5),Z2674,(R u81 Z3988 81),(R Z643 u5 5)⟩,⟨(R u28 Z1406 28),(R u57 Z3118 57),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u101 Z1891 101),Z3521,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u126 Z2369 126),Z3825,(R u126 Z2369 126),(R u126 Z2369 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2450,Z3884,(R u1 Z99 1)⟩,⟨Z814,(R (R Z2778 u53 53) u62 62),Z4047,Z814⟩,⟨Z1557,Z3271,Z1557,Z1557⟩,⟨Z2019,Z3656,Z2019,Z2019⟩⟩,⟨⟨(R u42 Z466 42),(R Z2567 u58 58),Z3928,(R u42 Z466 42)⟩,⟨(R u21 Z1044 21),Z2862,Z4137,(R u21 Z1044 21)⟩,⟨(R u42 Z1727 42),(R u126 Z3305 126),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3718,(R (R u43 (R Z2191 u41 41) 43) u59 59),(R (R u43 (R Z2191 u41 41) 43) u59 59)⟩⟩,⟨⟨(R Z533 u27 27),Z2655,Z3957,(R Z533 u27 27)⟩,⟨Z1296,(R u121 (R u91 Z3029 91) 121),Z1296,Z1296⟩,⟨Z1843,Z3385,Z1843,Z1843⟩,⟨(R (R Z2271 u106 106) u107 107),Z3776,(R (R Z2271 u106 106) u107 107),(R (R Z2271 u106 106) u107 107)⟩⟩,⟨⟨Z730,Z2680,(R u81 Z4004 81),Z730⟩,⟨(R u28 Z1410 28),(R u126 (R Z3206 u122 122) 126),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u37 Z1907 37),Z3564,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u43 Z2383 43),Z3830,(R u43 Z2383 43),(R u43 Z2383 43)⟩⟩⟩,⟨⟨⟨Z148,Z2459,Z3896,Z148⟩,⟨Z822,Z2806,Z4071,Z822⟩,⟨(R u91 Z1586 91),Z3283,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2029,Z3665,Z2029,Z2029⟩⟩,⟨⟨Z476,Z2594,Z3936,Z476⟩,⟨(R u21 Z1085 21),Z2881,Z4144,(R u21 Z1085 21)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3318,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩,⟨(R u43 (R u42 Z2224 42) 43),Z3724,(R u43 (R u42 Z2224 42) 43),(R u43 (R u42 Z2224 42) 43)⟩⟩,⟨⟨Z566,Z2659,Z3969,Z566⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3052,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1865,Z3445,Z1865,Z1865⟩,⟨(R u42 Z2330 42),Z3787,(R u42 Z2330 42),(R u42 Z2330 42)⟩⟩,⟨⟨Z749,Z2685,Z4017,Z749⟩,⟨(R u28 Z1414 28),Z3211,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u101 Z1939 101),Z3613,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u43 Z2388 43),Z3859,(R u43 Z2388 43),(R u43 Z2388 43)⟩⟩⟩,⟨⟨⟨Z186,Z2484,Z3909,Z186⟩,⟨(R (R Z957 u17 17) u27 27),Z2815,Z4105,(R (R Z957 u17 17) u27 27)⟩,⟨Z1630,(R u126 Z3293 126),Z1630,Z1630⟩,⟨Z2035,Z3689,Z2035,Z2035⟩⟩,⟨⟨Z480,(R (R Z2642 u83 83) u113 113),(R u81 Z3942 81),Z480⟩,⟨Z1182,(R u57 Z2923 57),Z1182,Z1182⟩,⟨(R u43 Z1773 43),Z3323,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u43 Z2228 43),Z3758,(R u43 Z2228 43),(R u43 Z2228 43)⟩⟩,⟨⟨(R Z614 u92 92),Z2664,Z3977,(R Z614 u92 92)⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R (R Z3102 u92 92) u122 122),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩,⟨(R u37 Z1873 37),Z3467,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u42 Z2347 42),Z3817,(R u42 Z2347 42),(R u42 Z2347 42)⟩⟩,⟨⟨Z793,Z2690,Z4027,Z793⟩,⟨Z1511,(R Z3236 u59 59),Z1511,Z1511⟩,⟨(R u37 Z1971 37),Z3619,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u43 Z2399 43),Z3864,(R u43 Z2399 43),(R u43 Z2399 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z2435,Z3881,(R u1 Z89 1)⟩,⟨Z807,Z2765,Z4042,Z807⟩,⟨(R u126 Z1542 126),Z3264,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2011,Z3652,Z2011,Z2011⟩⟩,⟨⟨(R u1 Z408 1),Z2541,(R u81 Z3921 81),(R u1 Z408 1)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R Z2855 u87 87) u117 117),Z4113,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1712,(R u126 Z3302 126),Z1712,Z1712⟩,⟨(R u42 (R Z2139 u41 41) 42),Z3712,(R u42 (R Z2139 u41 41) 42),(R u42 (R Z2139 u41 41) 42)⟩⟩,⟨⟨(R u43 Z519 43),Z2650,Z3952,(R u43 Z519 43)⟩,⟨Z1226,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z1226,Z1226⟩,⟨Z1819,Z3339,Z1819,Z1819⟩,⟨Z2268,Z3764,Z2268,Z2268⟩⟩,⟨⟨Z671,Z2675,(R u81 Z3994 81),Z671⟩,⟨(R u28 Z1407 28),(R u126 (R u121 Z3132 121) 126),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u101 Z1895 101),Z3524,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u126 Z2371 126),Z3826,(R u126 Z2371 126),(R u126 Z2371 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2456,Z3885,(R u1 Z102 1)⟩,⟨Z815,(R u126 Z2790 126),Z4049,Z815⟩,⟨Z1563,Z3272,Z1563,Z1563⟩,⟨Z2022,Z3658,Z2022,Z2022⟩⟩,⟨⟨(R u42 Z469 42),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3931,(R u42 Z469 42)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2865,Z4138,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u42 Z1729 42),(R u126 Z3306 126),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3719,(R (R u43 (R Z2193 u41 41) 43) u59 59),(R (R u43 (R Z2193 u41 41) 43) u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z2656,Z3960,(R u91 Z544 91)⟩,⟨(R u28 Z1300 28),(R u121 Z3036 121),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z1844,Z3412,Z1844,Z1844⟩,⟨(R u37 Z2285 37),Z3780,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z746,Z2681,(R u81 Z4010 81),Z746⟩,⟨(R u28 Z1411 28),(R u126 (R Z3207 u122 122) 126),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u37 Z1910 37),Z3569,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2385,Z3835,Z2385,Z2385⟩⟩⟩,⟨⟨⟨Z162,Z2460,(R u81 Z3899 81),Z162⟩,⟨Z898,Z2811,Z4072,Z898⟩,⟨(R u91 Z1598 91),Z3284,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2030,Z3668,Z2030,Z2030⟩⟩,⟨⟨(R u42 Z477 42),(R Z2615 u59 59),Z3937,(R u42 Z477 42)⟩,⟨(R u21 Z1133 21),Z2884,Z4147,(R u21 Z1133 21)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),Z3319,(R (R (R Z1763 u66 66) u97 97) u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩,⟨(R u43 (R u42 Z2225 42) 43),Z3742,(R u43 (R u42 Z2225 42) 43),(R u43 (R u42 Z2225 42) 43)⟩⟩,⟨⟨Z592,Z2661,Z3972,Z592⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z3073 u58 58) u59 59),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨Z1866,Z3447,Z1866,Z1866⟩,⟨(R u42 Z2336 42),Z3789,(R u42 Z2336 42),(R u42 Z2336 42)⟩⟩,⟨⟨Z777,Z2686,Z4019,Z777⟩,⟨(R u21 Z1449 21),(R Z3232 u59 59),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1959 37),Z3614,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u43 Z2389 43),Z3861,(R u43 Z2389 43),(R u43 Z2389 43)⟩⟩⟩,⟨⟨⟨Z187,Z2486,Z3914,Z187⟩,⟨Z989,Z2823,Z4106,Z989⟩,⟨Z1636,(R u126 Z3294 126),Z1636,Z1636⟩,⟨Z2054,Z3690,Z2054,Z2054⟩⟩,⟨⟨Z497,(R (R Z2644 u83 83) u113 113),Z3943,Z497⟩,⟨Z1196,(R u57 Z2925 57),Z1196,Z1196⟩,⟨(R u43 Z1774 43),Z3325,(R u43 Z1774 43),(R u43 Z1774 43)⟩,⟨(R u43 Z2229 43),Z3759,(R u43 Z2229 43),(R u43 Z2229 43)⟩⟩,⟨⟨(R Z615 u92 92),Z2665,Z3980,(R Z615 u92 92)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R Z3104 u92 92) u122 122),(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨(R u37 Z1879 37),Z3475,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2353 u62 62),Z3820,(R Z2353 u62 62),(R Z2353 u62 62)⟩⟩,⟨⟨Z796,Z2691,Z4030,Z796⟩,⟨Z1514,(R Z3237 u59 59),Z1514,Z1514⟩,⟨Z1983,Z3620,Z1983,Z1983⟩,⟨(R u43 Z2401 43),Z3866,(R u43 Z2401 43),(R u43 Z2401 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p801070 ok801070)
