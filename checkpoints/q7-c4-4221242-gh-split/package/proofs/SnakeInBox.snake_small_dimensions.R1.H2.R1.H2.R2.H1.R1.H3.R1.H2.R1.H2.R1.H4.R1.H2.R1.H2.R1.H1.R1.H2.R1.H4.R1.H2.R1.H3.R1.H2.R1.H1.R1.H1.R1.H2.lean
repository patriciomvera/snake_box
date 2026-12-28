import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1969568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956428636256) (lf 57349) (lf 57349)) (lf 15906218125) (lf 14832738501) (lf 2023669)) (node (lf 1543675923) (lf 33538661720085) (lf 9076798001593970114710) (lf 137454927200446)) (node (lf 103914654638235) (lf 95509714830349899919622172) (lf 123709890961569) (lf 3309875)) (node (lf 30239724216359) (lf 6778593349) (lf 1049465172316979368) (lf 1277980))) (node (node (lf 11074084997) (lf 16040468655) (lf 14027448519) (lf 16980549861)) (node (lf 99516339626131) (lf 531458844581576742) (lf 9224371956933029675162) (lf 3293443)) (node (lf 88521357615247) (lf 139100905906333) (lf 486445941139456036) (lf 3260743)) (node (lf 127005875298439) (lf 56630687948871) (lf 132507057627309) (lf 109961632350236))) (node (node (lf 11208351879) (lf 62125695639569) (lf 114912724066449) (lf 2056315)) (node (lf 118208171532423) (lf 101717040857256) (lf 123709890863261) (lf 3162395)) (node (lf 10625756967207516225552) (lf 106115691405495) (lf 4353927054535982596134) (lf 3277149)) (node (lf 128105521160329) (lf 40136939708425) (lf 16175194319) (lf 123156577386536))) (node (node (lf 918828891648401540) (lf 1466419) (lf 6174687252) (lf 8389500989)) (node (lf 120409073901723) (lf 16845856923) (lf 15101321431) (lf 3211559)) (node (lf 55528894308389) (lf 4362575921) (lf 7584161893) (lf 3211631)) (node (lf 3288703013) (lf 745551) (lf 132507057660081) (lf 131953610063926)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 14832738445) (lf 2007219)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 15034163400) (lf 1024097)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 1013431976446263456) (lf 3244351)) (node (lf 56628540153895) (lf 11953940561512800755716) (lf 68727060930661) (lf 1490998))) (node (node (lf 13221798021) (lf 16040583343) (lf 16040845519) (lf 974951)) (node (lf 98966046916740) (lf 105015777091751) (lf 6241869853) (lf 3178761)) (node (lf 8191210140627843104918) (lf 1564735) (lf 9003074085041039229124) (lf 3195211)) (node (lf 1384489) (lf 127007486189767) (lf 139104127393965) (lf 131951865233436))) (node (node (lf 1122313) (lf 106114751783057) (lf 132506252353681) (lf 1702428837122097210)) (node (lf 17044376608787) (lf 4228358203) (lf 1135028616763637916) (lf 3178785)) (node (lf 106113677910161) (lf 12953575607) (lf 9076870068535266394278) (lf 3277151)) (node (lf 8560118005452542083208) (lf 468418346611163144) (lf 16040911023) (lf 105565196386356))) (node (node (lf 9961593105864873598982) (lf 3959873587) (lf 52232641372183) (lf 139104664527069)) (node (lf 1286173) (lf 35738222026781) (lf 14967070935) (lf 3326247)) (node (lf 10773348923201055662084) (lf 106115691421881) (lf 7584161865) (lf 3342703)) (node (lf 3020201997) (lf 1794255) (lf 1085498367919390896) (lf 125357211287616)))) (node (node (node (lf 1409359877) (lf 3154436111) (lf 5436465223) (lf 2023603)) (node (lf 7748434236364146507923) (lf 9002839869819446395028) (lf 6241869851) (lf 794689)) (node (lf 52231030431771) (lf 106115557138605) (lf 194620404039779) (lf 3178821)) (node (lf 10847144907794660253702) (lf 125907840311429) (lf 13429734148748914294828) (lf 1835104))) (node (node (lf 4764803079) (lf 35737416622121) (lf 101553901350691461298487368) (lf 7986798647)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 8389369933) (lf 3211535)) (node (lf 35736342749213) (lf 35738356211743) (lf 9003074083391570215076) (lf 3342667)) (node (lf 468400752277372964) (lf 127007083520135) (lf 1957999) (lf 105563719991326))) (node (node (lf 110512261111943) (lf 132503030833321) (lf 745555) (lf 2056411)) (node (lf 10404369013426501156891) (lf 8254906427) (lf 53332690001951) (lf 3326241)) (node (lf 123708011454621) (lf 12819325111) (lf 1908841) (lf 3195235)) (node (lf 483373) (lf 8560262142083443769540) (lf 7584194609) (lf 126455917625396))) (node (node (lf 44531361898505) (lf 12550840499) (lf 531472590289027094) (lf 1139548161054572732)) (node (lf 33537319477269) (lf 35738221977645) (lf 14967038111) (lf 3260715)) (node (lf 125905692598437) (lf 106115288670369) (lf 128108608659657) (lf 3277179)) (node (lf 3984766962290204639244) (lf 6241787981) (lf 974931) (lf 123158724870216)))) (node (node (node (lf 2483200005) (lf 7449468943) (lf 7449731143) (lf 1859795)) (node (lf 1946329093) (lf 34638307680279) (lf 8255135771) (lf 3195139)) (node (lf 52231030431759) (lf 139101174472861) (lf 59930162520133) (lf 3342661)) (node (lf 100616656707719) (lf 47834058006599) (lf 132507057823949) (lf 2064508))) (node (node (lf 4765048839) (lf 26941055115281) (lf 132505178595529) (lf 2023607)) (node (lf 47832446984199) (lf 106115288719541) (lf 139103322218715) (lf 3277077)) (node (lf 35736342732817) (lf 11732417495893935570990) (lf 61029808365639) (lf 3293521)) (node (lf 97318121824421) (lf 1035945575462789254) (lf 1648378493358686254) (lf 126454441230366))) (node (node (lf 24740957921293) (lf 132504104607913) (lf 14430134419) (lf 8389615709)) (node (lf 120407194837147) (lf 12819341499) (lf 12913153249393756454942) (lf 3260709)) (node (lf 1351717) (lf 12819226783) (lf 57731273498665) (lf 3178861)) (node (lf 1532077) (lf 8560262142083443769480) (lf 132507192107217) (lf 109963377180726))) (node (node (lf 2951695233922430500872) (lf 1482805) (lf 9076798002144061571270) (lf 16040845503)) (node (lf 51129237020685) (lf 33538661785629) (lf 6510338141) (lf 3211569)) (node (lf 125906229436549) (lf 869299194036617376) (lf 132506789388489) (lf 1179664)) (node (lf 12684992677) (lf 5167947789) (lf 811091) (lf 138551887888456))))) (node (node (node (node (node (lf 155653) (lf 138553498501216) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 15906480325) (lf 2056437)) (node (lf 3422724115) (lf 32988906012708) (lf 123709622509769) (lf 135255903944894)) (node (lf 6936696433977169445004) (lf 95509714830349899516968988) (lf 1013431976714764496) (lf 3178813)) (node (lf 25841275035655) (lf 4899512325) (lf 1080992019110232232) (lf 1294366))) (node (node (lf 13221568645) (lf 12819226791) (lf 16040730831) (lf 16980549813)) (node (lf 99516339626117) (lf 531458844581576726) (lf 1810525) (lf 3318163)) (node (lf 105014166282395) (lf 7084401006900703232156) (lf 468429893160960036) (lf 3293511)) (node (lf 819750800968704134) (lf 56630687883271) (lf 139104127590605) (lf 123155772080156))) (node (node (lf 11208417415) (lf 91882494649641645491191824) (lf 132506252353741) (lf 8389615707)) (node (lf 118209782145159) (lf 105565532897448) (lf 139103322218653) (lf 3244315)) (node (lf 10625756967207516209168) (lf 106115691405471) (lf 4353900032388126785574) (lf 3293533)) (node (lf 6789194545579406164104) (lf 44535120453641) (lf 16175194287) (lf 125355600674856))) (node (node (lf 25840603766799) (lf 3691421747) (lf 5503483924) (lf 8389369917)) (node (lf 837756402579759250) (lf 9224227824150620029082) (lf 123710025162911) (lf 3227943)) (node (lf 55528088969221) (lf 4362575905) (lf 62129454227497) (lf 3244399)) (node (lf 4094042157) (lf 181425459019852) (lf 1085498367919587536) (lf 138550679928886)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 15906480269) (lf 2056439)) (node (lf 10403111059) (lf 6936804533563976614036) (lf 1794139) (lf 1024065)) (node (lf 52229017165847) (lf 103916399665309) (lf 1013430876934635680) (lf 3277119)) (node (lf 56627600613383) (lf 125907840344261) (lf 62129722662957) (lf 1572928))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 14966972559) (lf 974935)) (node (lf 98966516703364) (lf 135802102669479) (lf 6510321741) (lf 3211529)) (node (lf 8191210140627843072142) (lf 35738356244535) (lf 9003074085041039229092) (lf 3244363)) (node (lf 26940786663461) (lf 113812943986823) (lf 1080994217999302828) (lf 138548935098396))) (node (node (lf 40134925950983) (lf 132504104607919) (lf 8855378520966094717072) (lf 2072827)) (node (lf 32437673631771) (lf 4094124083) (lf 1826911) (lf 3211553)) (node (lf 123705863954577) (lf 106115691307167) (lf 9076843046387410583718) (lf 3318163)) (node (lf 8560118009301034123400) (lf 468418346611146760) (lf 16040714415) (lf 109963242962996))) (node (node (lf 783713206245908614) (lf 3691405331) (lf 531476438915366982) (lf 139104127525053)) (node (lf 33537051025429) (lf 33539064504349) (lf 122610245099679) (lf 3162411)) (node (lf 10773348927599370608644) (lf 106115691389105) (lf 7584161833) (lf 3252619)) (node (lf 7315234853) (lf 14631420108) (lf 1085498367650955440) (lf 126456722931776)))) (node (node (node (lf 4630585349) (lf 7449468967) (lf 6376005711) (lf 2056419)) (node (lf 1220629) (lf 9002857884217955877012) (lf 6376087635) (lf 1729450434148171840)) (node (lf 34636696838159) (lf 139101174472885) (lf 15504023779) (lf 3227973)) (node (lf 10847144912193109417990) (lf 112163609419908) (lf 13429788193594314162220) (lf 1867876))) (node (node (lf 4764852231) (lf 26941189333009) (lf 101553901283135817486237712) (lf 7986667575)) (node (lf 30238650327047) (lf 9076626847213796245654) (lf 6241755165) (lf 3244303)) (node (lf 53328528793629) (lf 35738356146207) (lf 9003074085041038983332) (lf 3178833)) (node (lf 468396903785332744) (lf 127008023109831) (lf 62129856897071) (lf 109961766567966))) (node (node (lf 110510650499205) (lf 106114751766673) (lf 679955) (lf 2056379)) (node (lf 10404369013426366930962) (lf 3959840795) (lf 53332689936415) (lf 3178789)) (node (lf 123708011454609) (lf 12819325087) (lf 62129454243941) (lf 3228003)) (node (lf 483375) (lf 7969930299079227113608) (lf 62129722499121) (lf 131953475846196))) (node (node (lf 26940249612297) (lf 12148170899) (lf 531476438915268630) (lf 1139548160517701820)) (node (lf 51129505521685) (lf 35738221977629) (lf 14966972575) (lf 3309867)) (node (lf 125906229469349) (lf 869299194305118384) (lf 132506789404873) (lf 3309947)) (node (lf 11879686309) (lf 7315529805) (lf 974899) (lf 125357748158536)))) (node (node (node (lf 4630683653) (lf 4058562945784431820814) (lf 5302181903) (lf 1859763)) (node (lf 3557007381) (lf 30239992635415) (lf 4501428942933745877018) (lf 3227907)) (node (lf 2287540397372235497486) (lf 103915996946589) (lf 55531981545509) (lf 3162439)) (node (lf 127005875314855) (lf 56630151028807) (lf 132507057823917) (lf 86871887822876))) (node (node (lf 10134560903) (lf 62125695672361) (lf 132506252353743) (lf 16577781975)) (node (lf 10256632915856606773254) (lf 101717107974313) (lf 123709890977949) (lf 3293461)) (node (lf 53328528777233) (lf 11732417495893935570974) (lf 56631493189671) (lf 3342673)) (node (lf 101716168319113) (lf 1646665) (lf 16175194343) (lf 131951999451166))) (node (node (lf 9887797121270329483268) (lf 132503030800529) (lf 14698569875) (lf 8389615677)) (node (lf 120407060603027) (lf 12685107355) (lf 123710025195735) (lf 3309861)) (node (lf 29140078370853) (lf 7084410014100092207262) (lf 7584161895) (lf 3244397)) (node (lf 1532079) (lf 8560262142083443753096) (lf 132507192107185) (lf 123157516910646))) (node (node (lf 2951695242168969052172) (lf 33538661834789) (lf 8191327264458147414166) (lf 137455464202462)) (node (lf 51131384569877) (lf 68723570810925) (lf 6510321697) (lf 3244337)) (node (lf 810742502202318980) (lf 869298094524989600) (lf 132506789388457) (lf 105562780467216)) (node (lf 15906218149) (lf 7315628109) (lf 811059) (lf 126458199326806))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 1433647) (lf 13758931085) (lf 2007267)) (node (lf 1812127763) (lf 32988906012692) (lf 15034163414) (lf 1126035162746568894)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 1013431976714764448) (lf 3244349)) (node (lf 56628003282983) (lf 6778626117) (lf 1080992018976014504) (lf 1376296))) (node (node (lf 13221601413) (lf 16040452263) (lf 14966972615) (lf 16443547829)) (node (lf 85771907383428) (lf 531454995955236886) (lf 6510321755) (lf 3326211)) (node (lf 105014166282391) (lf 9298023808194401697948) (lf 486445941139210276) (lf 3342663)) (node (lf 1035923583082487942) (lf 12027736546106405347334) (lf 139104127590573) (lf 125354795368476))) (node (node (lf 13355901063) (lf 106114751783081) (lf 132506252353737) (lf 8389615675)) (node (lf 819742003734659206) (lf 105565532881064) (lf 139103053652125) (lf 3277083)) (node (lf 106113677910173) (lf 12953575611) (lf 4353927054535982366758) (lf 3342685)) (node (lf 8560118009301034123428) (lf 468418346611163204) (lf 132507191861423) (lf 126455112319016))) (node (node (lf 25840603750407) (lf 3959857203) (lf 6174572564) (lf 68726792364093)) (node (lf 981871590655615122) (lf 1548349) (lf 15101321423) (lf 3260711)) (node (lf 55528894341157) (lf 4362477601) (lf 7047258185) (lf 3260783)) (node (lf 7315267629) (lf 1695949) (lf 1085498367919587504) (lf 109964048269376)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 8707854109071898083468) (lf 2023651)) (node (lf 12013723795) (lf 9002857885867424759972) (lf 6376104027) (lf 925793)) (node (lf 52231030448159) (lf 139100906021045) (lf 1859683) (lf 3326271)) (node (lf 56628540203047) (lf 112713432342661) (lf 68726792429645) (lf 1638472))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 974903)) (node (lf 1237015) (lf 7010591510958326464662) (lf 8389402717) (lf 3178765)) (node (lf 1318945) (lf 35738356244511) (lf 8707908163813707907236) (lf 3260747)) (node (lf 22542605918217) (lf 127008023060679) (lf 1135039063399170220) (lf 98966650126366))) (node (node (lf 40134926016521) (lf 132503030849681) (lf 1728595) (lf 16980599003)) (node (lf 50029859676187) (lf 8254890043) (lf 53332690034775) (lf 3244321)) (node (lf 123708011454623) (lf 12953575599) (lf 9076870068535266164902) (lf 3342687)) (node (lf 8560118009301034107016) (lf 114912455614661) (lf 1080995317645164718) (lf 123157382692916))) (node (node (lf 927837191354310790) (lf 11289668611578937106450) (lf 423386199232135190) (lf 1139548161054703836)) (node (lf 51129237069845) (lf 68723570860085) (lf 14967070879) (lf 3195179)) (node (lf 99517413531813) (lf 106115691389089) (lf 7047028777) (lf 3187075)) (node (lf 4094009357) (lf 1679437) (lf 1085497268139327664) (lf 131954281152576)))) (node (node (node (lf 1409392645) (lf 4228243471) (lf 7449747535) (lf 2056403)) (node (lf 1946329107) (lf 9002857885867424645268) (lf 8255168603) (lf 3162371)) (node (lf 52228882882575) (lf 106115557073053) (lf 15436906723) (lf 3260741)) (node (lf 100617059377319) (lf 125358017388676) (lf 13429788191944442740780) (lf 1884262))) (node (node (lf 2617434119) (lf 62125695688745) (lf 101553901350691461298487312) (lf 2023655)) (node (lf 47830836371463) (lf 9076653869361651826838) (lf 8389369885) (lf 3178773)) (node (lf 35736342749201) (lf 34638576148511) (lf 1892455) (lf 3211601)) (node (lf 468400752277372936) (lf 963883583378350214) (lf 1648379043718676558) (lf 123155906297886))) (node (node (lf 110512261111941) (lf 132504104607917) (lf 5839151123) (lf 2072701)) (node (lf 10404369013426501148690) (lf 8254873627) (lf 52232909938719) (lf 3195173)) (node (lf 864779649745649808) (lf 12819292335) (lf 7047274597) (lf 3309923)) (node (lf 163831125229612) (lf 8560226109437932765320) (lf 4169459615997977296944) (lf 138550545711156))) (node (node (lf 44533509398537) (lf 12550856883) (lf 122610110881943) (lf 1139544861982818492)) (node (lf 51131384602653) (lf 68723839311925) (lf 8265145767599913156766) (lf 3326251)) (node (lf 125905424130181) (lf 869299194305118368) (lf 132506789404841) (lf 3342715)) (node (lf 12685025453) (lf 6241755205) (lf 1007715) (lf 126457259802696)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 7449862223) (lf 1728691)) (node (lf 3556941829) (lf 34638307581975) (lf 14967087323) (lf 3252619)) (node (lf 3468267126628559306766) (lf 139100905971885) (lf 59930162274341) (lf 3211591)) (node (lf 127004935774343) (lf 56630687899719) (lf 139104396091597) (lf 100066027552796))) (node (node (lf 13355786375) (lf 35737416572945) (lf 123709085556937) (lf 16577781943)) (node (lf 10256777031044682629126) (lf 106115288719529) (lf 139103053766813) (lf 3277079)) (node (lf 10625612834976808796176) (lf 11732417495893935505438) (lf 61029808136231) (lf 3178845)) (node (lf 128105521160357) (lf 44535120453701) (lf 132507192058063) (lf 138549069316126))) (node (node (lf 9887797121271134789636) (lf 132504104607889) (lf 6241689621) (lf 68727732019293)) (node (lf 120409073885339) (lf 12819325107) (lf 15101321435) (lf 3326245)) (node (lf 55528357437477) (lf 1581121) (lf 7047274569) (lf 3309933)) (node (lf 12483674284) (lf 647245) (lf 132507192074449) (lf 125356540198966))) (node (node (lf 7674638247921714299016) (lf 33538661834773) (lf 9076798002144061571222) (lf 137455464202430)) (node (lf 2213753419977885646860) (lf 68723570810909) (lf 436900847076114464) (lf 3260721)) (node (lf 1026919682362613892) (lf 1613893) (lf 128108474212521) (lf 125353990062096)) (node (lf 12684992653) (lf 14832771277) (lf 679987) (lf 125359358771296))))) (node (node (node (node (node (lf 141838207991812) (lf 131956697071716) (lf 141838207991812) (lf 141838207991812)) (lf 3288719399) (lf 15906611405) (lf 2007251)) (node (lf 3422740499) (lf 29140413874196) (lf 14564376776) (lf 1024113)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 1013431976714698912) (lf 3326269)) (node (lf 30239321546759) (lf 6778560517) (lf 1941613) (lf 1474612))) (node (node (lf 13221666949) (lf 12819226767) (lf 16040714439) (lf 2023543)) (node (lf 98966516703378) (lf 531458844581478422) (lf 8389369947) (lf 3350935)) (node (lf 122606352326807) (lf 9298023808193998979228) (lf 130307766132933) (lf 3162443)) (node (lf 1035927981531652230) (lf 118211393167559) (lf 130307497500845) (lf 126454307012636))) (node (node (lf 13356032135) (lf 132503030849705) (lf 132505178546321) (lf 8255135803)) (node (lf 963857191810515078) (lf 1531963) (lf 1008927827197264028) (lf 3326235)) (node (lf 123705863954589) (lf 106115691372719) (lf 9076870068535266394310) (lf 3211615)) (node (lf 8560081976655523119240) (lf 468414498119122952) (lf 16040911055) (lf 100067638165556))) (node (node (lf 9961593105863934074886) (lf 3557187603) (lf 1761367) (lf 563017030879117372)) (node (lf 981886983952621714) (lf 35738222026805) (lf 15101321375) (lf 3309863)) (node (lf 55528894275589) (lf 292768064666468384) (lf 7047258153) (lf 3285391)) (node (lf 4094009381) (lf 1794253) (lf 8892402629997261095088) (lf 123158187999296)))) (node (node (node (node (lf 9798992004) (lf 138554572243056) (lf 9798992004) (lf 9798992004)) (lf 4228243495) (lf 1695823) (lf 2023635)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 8255152219) (lf 925761)) (node (lf 34636696870935) (lf 139100906021021) (lf 6913040483) (lf 3350935)) (node (lf 56628540137479) (lf 125907571875973) (lf 68726792429613) (lf 1753174))) (node (node (lf 1543577607) (lf 1450033) (lf 1712209) (lf 7986798679)) (node (lf 47830836371475) (lf 9076653869361651925158) (lf 6510321693) (lf 3244301)) (node (lf 18144022470673) (lf 35738356211759) (lf 9003056068993060733092) (lf 3293515)) (node (lf 26940786647049) (lf 118210990497927) (lf 1135037413527748780) (lf 100066161770526))) (node (node (lf 9740205138888510980100) (lf 106114751766697) (lf 712787) (lf 16980598971)) (node (lf 10404368998033204142098) (lf 4228341787) (lf 53332690001999) (lf 3293473)) (node (lf 123705863938193) (lf 12953575583) (lf 9076870067985174806694) (lf 3162467)) (node (lf 385069) (lf 128107132035271) (lf 1974385) (lf 125356405981236))) (node (node (lf 1187857) (lf 12282405043) (lf 531476438915366934) (lf 1139548161054703804)) (node (lf 51131384569883) (lf 68723570860061) (lf 14967038159) (lf 3244331)) (node (lf 95119098552453) (lf 106115557171361) (lf 132506789404901) (lf 3219847)) (node (lf 7315365933) (lf 5436448837) (lf 1007735) (lf 138551351017536)))) (node (node (node (lf 4630618117) (lf 7449600047) (lf 6375989319) (lf 2056371)) (node (lf 3556941843) (lf 1499191) (lf 6376087579) (lf 3187075)) (node (lf 52231030431767) (lf 139101174472877) (lf 1876069) (lf 3293509)) (node (lf 127005338443943) (lf 1630279) (lf 139104396091621) (lf 1966192))) (node (node (lf 4764917767) (lf 35737416605737) (lf 123709085573321) (lf 2023639)) (node (lf 47832447049751) (lf 9076653868811560468630) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 53328528793617) (lf 34638307647519) (lf 57731273252903) (lf 3244369)) (node (lf 468400752277356552) (lf 1035941177416278150) (lf 1648379043718479918) (lf 125354929586206))) (node (node (lf 900799099506311300) (lf 132503030833297) (lf 14698602707) (lf 8389615725)) (node (lf 102815008792731) (lf 4501284810151336230938) (lf 52232641437727) (lf 3227941)) (node (lf 1008894837821505680) (lf 12819292319) (lf 57731273498697) (lf 3342691)) (node (lf 1433773) (lf 8560262138234951729288) (lf 132507192107241) (lf 105565330604086))) (node (node (lf 2951623176328392572936) (lf 12282388627) (lf 122609976533143) (lf 16577847487)) (node (lf 33537050976269) (lf 35738221912093) (lf 1843297) (lf 3178801)) (node (lf 125905692565637) (lf 869299194305052832) (lf 128108608430249) (lf 3342721)) (node (lf 15906250925) (lf 7315497029) (lf 1007667) (lf 131954818023496)))) (node (node (node (lf 10000343173) (lf 12819243183) (lf 6375989263) (lf 9224480056518695862450)) (node (lf 10182836931262867980292) (lf 279253416822489110) (lf 14832853147) (lf 3260675)) (node (lf 88521357615255) (lf 139100905971869) (lf 486445941139456068) (lf 3227975)) (node (lf 127005875364007) (lf 47833655336967) (lf 139104396091565) (lf 105563585773596))) (node (node (lf 10134610055) (lf 62126769446953) (lf 132505178579145) (lf 16577650871)) (node (lf 118209782145171) (lf 106115288703145) (lf 139103322218701) (lf 3293463)) (node (lf 10625756967207516225564) (lf 11732417495893667069982) (lf 4353927054535982596166) (lf 3244381)) (node (lf 101716705222793) (lf 57729259987013) (lf 132507192058031) (lf 109962437656616))) (node (node (lf 918820095555379332) (lf 8855234388183685070992) (lf 6174687300) (lf 68727731888189)) (node (lf 120407194820755) (lf 12819325083) (lf 123710025162959) (lf 3162407)) (node (lf 29139809902597) (lf 4362592305) (lf 7047274537) (lf 3342701)) (node (lf 1417261) (lf 745549) (lf 132507057856721) (lf 126456051843126))) (node (node (lf 1204243) (lf 29140480991253) (lf 9076798002144061472918) (lf 137455464071358)) (node (lf 3394471143134332141580) (lf 68723570745373) (lf 123710025179297) (lf 3277107)) (node (lf 1368103) (lf 5167980613) (lf 132506789159081) (lf 126453501706256)) (node (lf 15906349229) (lf 15906513101) (lf 549504032302579762) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11aa408c39d08d5 0xad2409c3a1099e 0xa52156c2ad0c22 0xac2145c28b0c12) (w 0x113c237429584de 0xd141a681dc856b 0x11cc2f8846c902b 0x19d4301867288db)) (q (w 0x18dc277847888e7 0x19f411282b68be3 0xc3c19081dd06aa 0x1814299467388e6) (w 0x186c2a4452d8a5a 0x185433d45338c22 0x17f423746758c1e 0x13741f548178be6))) (q (q (w 0xa8a40dc4e51033 0x207e05b881d84c6 0x11f2410c44f08c1 0x6ec14748238c6e) (w 0x183c23f41bb8526 0xaa40d3447b88f6 0x1d9c37242a98446 0xd0c1a581dc88ff)) (q (w 0xd2e287853e8687 0x188c372c64b0ce1 0x19c2413c313104b 0x772414c64b063a) (w 0x17e4291482b86b2 0x1e1415e878a905b 0xb5406a482f8f12 0x74c06a44998932)))) (q (q (q (w 0x1e1415f878a9063 0x20d6325866e9067 0x138441bc3af08f5 0x20ee0b681dc9073) (w 0x77241ec611051d 0x844150483f849e 0x98c1434841842a 0x21162cb84729087)) (q (w 0x19ba351c6a30d7d 0x1cba35fc6090c2e 0x7541f186f30e96 0x21262e181dc908f) (w 0x3a425c25906e5 0x5b414543af875e 0x165c2e185e4909b 0x188c1898670909f))) (q (q (w 0x75435386f490a3 0x214e31c82b08deb 0x19c242ac5fb0a45 0x77242bc31f0c46) (w 0x1674239485983e6 0x15843c9485b898a 0x9dc007485d8f2e 0x217e1a881dc84ef)) (q (w 0x1282430c58708e5 0x12fc28148638c9a 0x219e2fe846290cb 0x72a379c6f303a9) (w 0x215a434c577033a 0x9dc159486b8986 0x9de0cd863d0762 0x19cc304c6090cd9))))) (q (q (q (q (w 0x116c06d84a08ce7 0x116e347879681b7 0x6c2436c5fd0509 0x192c33d486f82b2) (w 0x21ce3b5869a90e3 0x77243ac0070dde 0x1caa43bc30d063a 0x21ce1f1800710e6)) (q (w 0x1caa43cc2630505 0x12f4250487b8ed6 0x98c150487d81b2 0xc3c19081dc90ff) (w 0x1a9635386a4861f 0x1a9e22f85f90a3d 0x14a2440c2750c3d 0x6c2441c45f06fa))) (q (q (w 0x158e2b1888582c2 0x187a443c27503b9 0x26c230461f8c9a 0x5641434889895e) (w 0x1fa41c087e49117 0x113c319846a911b 0x10842d083ea911f 0x178a448c5eb0bca)) (q (w 0x207a449c5eb03ee 0x224c2d7481f8c66 0x194c0ee48958bc6 0xde418a8342912f) (w 0x117a1a1c14506f6 0x1a6c00348998702 0x17f4230469b8d3a 0x8741bb45fd850e)))) (q (q (q (w 0xe043ec469d8446 0x9bc146489b8fba 0x227e0cb81dc913b 0x75243ac87503a9) (w 0x17ec15046ef8dde 0x1cae39583e29143 0x772451c30503b9 0xa3a185c31b0616)) (q (w 0x1a54003431b83f2 0xd2433e46958d2e 0x2296056846c8d2f 0xa9a453c27505c5) (w 0x19f2454c6330662 0x17cc14f48ab8c96 0x1db4360429f854e 0x17ce1a98684854f))) (q (q (w 0x1182360c09b0509 0x194c2f948ad8126 0x22be17e879e8be7 0xc9a451c3111145) (w 0x1482192c32503b2 0x1792193c2870bf6 0x228a458c5eb07fe 0x9261bc83750492)) (q (w 0x211a459c4b508c1 0x80a45ac0cb019a 0x11e245bc2550bae 0x19fa45cc45709b6) (w 0x22ee31f834909c2 0x22f6183831503b9 0xdea45fc4e70cfd 0x17e42a148c182a2)))))) (q (q (q (q (q (w 0x231612583789187 0x231e21d84df0a11 0x232626d84bb0a09 0x2054451825306f5) (w 0xdea124c249069a 0x101c28085ab03ee 0x11c2129c66f0ce2 0xd2415745019186)) (q (w 0x8414548c38c72 0x18e414a401f803e 0x15b42af87f48043 0x23362cb866e9197) (w 0xad242cc21f10b1 0x18d42a548cf8c56 0x15e422285ea91a3 0x1a96352800691a7))) (q (q (w 0x1a5a46ac4e108f5 0x1eea34bc6030c02 0x217a46bc7e1016e 0x894157485f86aa) (w 0x192c1aa867d11b3 0x143c2a048db8c72 0x237e22788b291bb 0x208a18dc31b0521)) (q (w 0x143c2a148e189c2 0x861a4802091c7 0x236e13788db10ed 0x292472c8970cf9) (w 0x772473c00d0012 0x22ca474c3170612 0x170c44b48eb8136 0x19fa476c6830cfe)))) (q (q (q (w 0x17dc32082a30652 0xf8c43d871291df 0x1a3c407487b8712 0x20ac47648f18d16) (w 0x17ce31a85bb0be6 0x23ce3de80b70fc5 0x23d6188825506f5 0x19b447bc6130a61)) (q (w 0x7741a9867e91f3 0x182c34148fb912e 0x2dc3ef46818d02 0xe0440446838f72) (w 0xae401048fd8ff2 0x20a631188288043 0x21a241cc4831071 0x18bc408486980a2))) (q (q (w 0x204e31788129023 0x23e2454c0b71151 0x17bc47748f98c42 0x19ce32586728bdf) (w 0x1a350c6a1000d 0x1a7c00346998d32 0x1a7e37581d4800f 0x752375c6ed03a9)) (q (w 0x1bfc13641d58de2 0x9b6380826c8ddb 0xf8a378c72707c5 0x1cb41f146ff8e52) (w 0x1c9e39783e28e03 0x14421f1c73107c5 0x1d5c28847298ea6 0x1cbe3a885108e5b))))) (q (q (q (q (w 0x1442398c7550a21 0x1dc432445118e9e 0x1d463ba86488e9f 0x1b7a324c7730c91) (w 0x1db438d46df8eda 0x1a7e3b6869e8e37 0x1442378c76d0de1 0x1dbc36a45118eda)) (q (w 0x1a663b786988dab 0x1bfa375c76f0dd5 0x1dbc39746ff8ede 0x1ade3b586b68e5f) (w 0x1b8a36bc76b0dad 0x1dac38946e38ed6 0x1c7e3b5871e8e27 0x1b62394c76b0e51))) (q (q (w 0x1d9c3b246d98ece 0x1c563b387148ea7 0x1c8237ec7670df9 0x1d9c00347218ece) (w 0x7563b381d4800f 0x1aea380c7670e01 0x1d2c36746bb8e96 0x1c5e3a587168d9f)) (q (w 0x1ce2391c74b0e45 0x1d2c3a147398e96 0x1a863a586a08e87 0x1c32393c74b0e4d) (w 0x1c3c36e470d8e1e 0x1b1e38786c68dbb 0x1c1a374c70f0dd1 0x1c3c36847078e1e)))) (q (q (q (w 0x19ce31c86728da3 0x1492193c161064d 0x2154141470f82c2 0xbd43d5474b82c2) (w 0x159c3f9475585e6 0x2dc15147578ada 0x152a3b3c3310ecb 0x178a3b5c19b0c7a)) (q (w 0xfaa3b6c5990886 0x7fc338476f89ca 0x98c14247718b56 0x1dd642f88528ee7) (w 0x214e3e5839d0fa1 0x15d442ac5bb0bc9 0x19fc114835a91df 0x1c9a47fc64b10e2))) (q (q (w 0x1eca480c4d709aa 0x1f62481c7b70aca 0x203a482c7dd0aca 0x202a483c8090ac2) (w 0x19b2484c5550ac2 0xcc440f47718ee2 0x24360b082829217 0x243e229845110e5)) (q (w 0xa3420381fb0b55 0x182c308866f0ce2 0x244e43382849223 0x24560c2818b10e9) (w 0x33a48bc64b0cfd 0x62446e4085810a 0x13ac22b887c819f 0x5243be44eb8c9a))))))) (q (q (q (q (q (q (w 0x9ac151487d8f6e 0x246e252845e9233 0x218248ec637122d 0x74c19f491f8946) (w 0xd3c3d7433b8676 0xae444e433f8692 0x248628c85fe913b 0x248e04981590525)) (q (w 0x19c2492c4a31159 0xd3c48e49278c9e 0x6242a1492989e2 0x24b620386709257) (w 0xa921d3c3a70be1 0xd3c1bb492f830e 0x30606088369263 0xb2419e81d50e15))) (q (q (w 0x20de40a891c8e17 0xa2c149826f0585 0x1bc43ac85928587 0xfce0f283f31267) (w 0x1bde121869f0ded 0x164a49ac01b0a49 0xae4147493783ca 0xd5c48b493984de)) (q (w 0xdcc18888ec9277 0xa7a49ec2b90692 0x1a9a49fc209040e 0x24c22c6c58d070a) (w 0x16ec2f441498292 0x250e0a289309283 0x23724a2c0370a85 0xa4a4a3c20d040e)))) (q (q (q (w 0x143c29049498626 0x11941c2890e9297 0xc4c49c494d88c2 0xd44a249398c46) (w 0x18dc278867e928b 0x1ec43eb864b06ae 0xca4150494f8fde 0x254e168833c92a3)) (q (w 0x147a4aac5bb0bd5 0x58c49a49578a1e 0x188c43b8292926b 0x256e27783ea92b3) (w 0x25761fa83fb0a49 0x257e49b86f50ebd 0x1a024b0c3fb0a3d 0xeb42a349638b76))) (q (q (w 0x3f24b2c5bb0ae6 0x18a4471496785d2 0x25a62c7852491c7 0x6ca4b5c50f0bfd) (w 0x18a446e496d8032 0x25c602d80fe92df 0x25ce34886890fdd 0x20d24bac5c110e1)) (q (w 0x25de311831d0b3e 0x1bca4bcc17f056d 0x15224bdc231046e 0x23b24bec5bf033e) (w 0x18e41a4893d04aa 0x25fe42f867e927b 0x126a4c0c64b12ee 0x114422f498381d6))))) (q (q (q (q (w 0x261e31880ce930b 0x199a4c4c81511d9 0x7840f185210bea 0x2054472498b83ca) (w 0x150a472c2550496 0x143c2ac80cf0832 0x19ba067c1890c62 0x8a447d464f8c9e)) (q (w 0x26364bb891d10e2 0x3124c7c5bf0a99 0x23b24c8c479008a 0x114448d499386b2) (w 0x95412581dc88a3 0x246e4bb88148497 0xf6a495c6311255 0x8c1e843db871a))) (q (q (w 0x8a42e643d187b2 0x265e48e8871132b 0xf4a411c9911045 0x14e029838d0882) (w 0x225c0ee83530cf9 0x2252126c257049a 0x170c33e42578b82 0x170c1ac867c871b)) (q (w 0x93612685ea8883 0xa8244ac1a7038d 0x2646318832f031a 0x14fa0c7c18f0549) (w 0xf1220ac4150822 0x13a423c4999872e 0x259631b89649337 0x11421284770769)))) (q (q (q (w 0x1c35e80ba933b 0x10ac01f806c933f 0x10ae31c88aa807f 0x19b24d0c1fb1069) (w 0x16ec47249a38b2e 0x16642f648e58c6a 0x23d440a8374934b 0x26a605b88ce934f)) (q (w 0x26ae3df855d0f89 0x26b634a87110711 0x23624d7c5130a55 0x28400748d98452) (w 0x26c621485cc8143 0xfc063803b00f9 0xfe093847502ae 0x225a093c0430349))) (q (q (w 0x217c340867f11b2 0x26ce22285ec88eb 0x14824dac38108c9 0x2824dbc50f0aa6) (w 0x111428440a18146 0x124c23040a38906 0x170c3404493891a 0x1a04115812a9373)) (q (w 0x111424185028257 0x26ee22485068457 0x171c1d4c3a90a8d 0x16ec33d49bd8c6a) (w 0x139434049bf8c6a 0xc6423949c18b82 0x188418c86709387 0x5cc15f828a938b)))))) (q (q (q (q (q (w 0x27262798680938f 0x188432583170cdd 0x192c43549cb8b4a 0x273e3258440939b) (w 0xb8617082df0cfd 0x39a4e8c1510a0d 0x185422b867f069e 0x11423e40e785c2)) (q (w 0xe4c29742e188f2 0x19ec4ca867e93a7 0x275631089a2932b 0x3024ebc2630bfd) (w 0x165c32740c189c6 0x193e10f85e889c7 0x218a2d6c2010b59 0x1884466486389b6))) (q (q (w 0x137432884a0919b 0x276e22b82e093b3 0x2776325831f1199 0x16024efc4390bd5) (w 0xedc23c45818352 0x278e22b847c93c3 0x7224f2c64b1175 0x192c4d141c98336)) (q (w 0x66c15949a38c42 0x25d6272897493cf 0x95a4f4c2bb051d 0xa9212bc3e50876) (w 0x20443a4817902e 0xa844c882a50656 0x5cc138828c9323 0x20fe122883e93d7)))) (q (q (q (w 0x151a4f6c63d055d 0x12341f149ef8c6a 0x18f444049f187f6 0x153631a854c9103) (w 0xa40bd49f38b76 0x5ee18f879e8053 0x1a9218fc14d1261 0x218a498c097013a)) (q (w 0x22fa431c4b908ae 0xfaa4fac6150c1e 0x10aa21ec437087a 0xb640ee442b90be) (w 0x27de338866d03fe 0x266e31b84571335 0x1b5c05c892f02d1 0x24be37986ef0d42))) (q (q (w 0x2e4152803908e1 0x27ee20883a493f3 0x31a4fec7270c91 0x22fa063c1990116) (w 0x18d445549ff8c6a 0x14ca501c5bb1403 0x100c1c94a058442 0x282631a867e940f)) (q (w 0x27aa0cbc197131d 0x263e15f8625060a 0x23d445188151189 0x17044ef48c5934e) (w 0x269e0b781cc91eb 0x277e20582010b55 0x247a505c5c311d1 0x16ec215491f85ca))))) (q (q (q (q (w 0x167c2394a0d8b3e 0x28462248508941f 0x16b2509c31910b5 0x120c060440b8816) (w 0x16b62aa88e28183 0x522471c55512dd 0x1884271414984ba 0x138e31289ea84bb)) (q (w 0x1d9a0cbc575032d 0x15544a547678c66 0xfce2e983f29297 0x2602488c6011221) (w 0x18dc4cb496f8c72 0x39e30780e69303 0x11d24cbc63313f1 0x18cc40b44758c72))) (q (q (w 0xfe27f803e902f 0x29e053800b0155 0x1632055c559130d 0x23c07344ff8962) (w 0x39e31b898c811f 0x16362af85671009 0x261e25284ab07c5 0x263628781610a45)) (q (w 0x1c3a4d5c8cb1355 0x15943a58899123e 0x277e4ef810893d7 0x251443a49f988e6) (w 0xa0c10482c90102 0x21fc15281b1050e 0x21d60c4863104c6 0x21d40d881e30505)))) (q (q (q (w 0xa1a43ac18904c6 0x6cc13188750022 0x21d628781890ab2 0x118250ac167050d) (w 0x23ea50bc66d0946 0x130c3cf4a19939e 0x100e20184729437 0x14142838445090d)) (q (w 0x24ee31c893a943b 0x287e16482cb0541 0x824450c8a10a81 0x2ac3e04a21841a) (w 0x2822511c7db0ffe 0xc742394a098c96 0x12fc1f5431d8b3e 0x1d1c26c4a258972))) (q (q (w 0x11c2514c6ff144f 0x1202317c62f073a 0x117a515c63708ae 0x26b4516c3e3094e) (w 0x9ac1524a2f8d4a 0x84c2dc4a318162 0x1a5435a809e9467 0x223c20983c8946b)) (q (w 0x7840b5488f8732 0x8ec11c8434946f 0x2c405c8a349473 0x18dc27084809477) (w 0x110c2608506947b 0x22fe1a788be947f 0x290615e819b1185 0x11ea4f4c26f13d1)))))))) (q (q (q (q (q (q (q (w 0x22e2521c03b007a 0xe9245cc63b075a 0x16943364a458e4a 0x15543ef4a478ee2) (w 0x19c08e4a498fba 0x292e49883e280cf 0x263429083f70b25 0x1aa2526c1610a1e)) (q (w 0x123c4fe4a4f8d2a 0x17fa4fec5ff129a 0x10fc2f14a518e9e 0x12f41f54a538b3a) (w 0x22f44604a55898a 0x295e18987869183 0xd743c288331095 0x150c1d1894c9097))) (q (q (w 0x10a41f54a59819e 0x26244558a5b893a 0x188c41a8827080e 0x29764bb891b0626) (w 0x58c149809314b1 0x1e3c0c4894b02b2 0x189c31c86370f12 0x15642878a5d0c22)) (q (w 0x246c501884b0f2a 0x20d42c388270946 0x15663c983130c46 0x245c2e3849d07d5) (w 0x209c20386351156 0x212e1898623106a 0x101c4558a5b122d 0xc4c3118835104e)))) (q (q (q (w 0x296e346879694b3 0xc4c32588cd0ab1 0x297652d87908ab3 0x101c1f58a5f8972) (w 0xa942fd854094c3 0xdcc419818914c7 0x97a532c31306ba 0x7dc48881dd131e)) (q (w 0x1e0c05b8a6506e2 0x189c189814d02a6 0x11820fbc7970ab6 0x8bc0c481b11246) (w 0x7dc1ba83771066 0xd742278a5b0f22 0x184425183130c46 0x29842e587970ab6))) (q (q (w 0xc4c31188350b62 0x18dc3c786390f12 0x1e5452c8559104e 0x26a43c141f79096) (w 0x12741f584f306e3 0x1e3c0fb86810996 0x296431c86370f12 0x188c41a8827080e)) (q (w 0x134446741f78626 0x1e0c1a48789016e 0xa4a313c1f7069e 0x113c3118611115a) (w 0x12e43b788709097 0x128c31387911096 0x20d40fd8827080e 0x7dc40a83130c46))))) (q (q (q (q (w 0x21c424e895a9097 0x212c3c749118c6e 0x20d441384071222 0x2082425c3130c46) (w 0x128c189828b0126 0x244405588329223 0xd741f585c70f2a 0x20d40fd8827080e)) (q (w 0x272c3c983130c46 0x1e2442585b1102a 0x1e42488c1f70692 0x209c48884b90c4e) (w 0x244634687908c4f 0x1874139882304a6 0x189c3c7864b051a 0x7ec42586770cf2))) (q (q (w 0xd3c1898623106a 0x272c2ac87970692 0x1e52129c1f7102a 0xfac2e3861d8156) (w 0x16c4129883314be 0x1e244e587931096 0x15640fb8349102a 0xc4c4138835080e)) (q (w 0x1e320fbc35d0c46 0x108c2848483136a 0x12fc3c083eb0136 0x40a129c4a30986) (w 0x131c10084610126 0x181c226808f106a 0x128c1f284270902 0x23e48b881510e2)))) (q (q (q (w 0x1e04101809b1115 0xfac52a85a90812 0x94c15180ad011e 0x1e1c131832910e2) (w 0xd243c4862d03ee 0x245c40a89cb0f26 0x23c40f878e811f 0xda41b687890f06)) (q (w 0x245c1948349069e 0x1e0a047c1f70f0e 0xd241a78789103e 0x12fc3b741038652) (w 0x23e04782539222 0x23c1b58253122d 0x94e2008402811f 0x18221b4ca0b1155))) (q (q (w 0x7fc084436b8c2e 0x16ec22541098402 0x1cb2100c421076e 0x100e1ce839f1262) (w 0x76e0eb81db0645 0x1a4433884c31001 0x15660408a34889b 0x16a626784cd0e55)) (q (w 0xab43ba8195110d 0xab642f8684832b 0x1fba304c2f30d81 0x21ca313c68f0d0e) (w 0x117c04c809506fe 0xe7c1cc844f11be 0x1a1631e89e68cef 0xe923b7c56f0a91)))))) (q (q (q (q (q (w 0x21fa3bac72b0e3e 0x6240da48238312 0xabc09382b09097 0xac631a867c824f) (w 0x2292443c6a51489 0x18f42a782b7072e 0x14ac01485289117 0x2296058846e8053)) (q (w 0x1482488c4a308bd 0x2782491c1e703de 0x57c0db495b85c2 0x279e527804e93c3) (w 0x14061d180b90a01 0xeda505c9150361 0x5641444a45808e 0x29661328282949f))) (q (q (w 0x297e1c084a71309 0x29860ae8237036d 0x29960b183870a45 0x62e0c583a30b59) (w 0x342533c0390d49 0x130c4e140d1859e 0x29a62fa85409387 0xa0c0d8826112f1)) (q (w 0x21fc0d5828292f3 0x20b61c0882c94d7 0x6d2536c09d0d35 0x29be1d280310072) (w 0x233c23580370ab1 0x6da538c44f0c56 0x24ea539c01102c6 0x105c2384a7589ce)))) (q (q (q (w 0x29e64d6845e94ef 0xf8c1c4848d1309 0xb4c24d49858e32 0xe144b0845e94f7) (w 0x16b420c85b692c3 0x24dc4a581ab11ba 0x29f64a3875f0ed2 0x28b638c83891459)) (q (w 0x17fa53fc5b70a81 0x1d0425b4a81891e 0x11142424a838e02 0x21c21ebc3d707aa) (w 0xf8425b44858c6a 0x1c943a28a6f150b 0x2a2627389ba950f 0xe92545c74909b1))) (q (q (w 0x2a3639283e314be 0xf8c547c38508bd 0x62451888729523 0x5ee189817a9527) (w 0xc4e2fb8a7b04d9 0x1ec253dc64b10ad 0x2a563f387d714ea 0x4a428380d90879)) (q (w 0x64a06cc14d09ce 0x2a5e0d981b7040e 0xfaa54cc4c107d5 0x1a043f685c1147e) (w 0x1ec40a383570c4e 0x122c3eb87e70f3e 0x2a6e20b86f086af 0x27e254ec0390365))))) (q (q (q (q (w 0x2a7e0a884c3143a 0x9b2504c34f1411 0x152a550c16b03a2 0x73c0c94aa382fe) (w 0x2a5c51b816b036a 0x2a9e3748a96954b 0x17fa554c08505ad 0x1b6c5524aab8c92)) (q (w 0x2ab634c86a10dc2 0x6244258a370365 0x2abe35088870db6 0x6d2558c57907ad) (w 0x26b2559c1b3146e 0x1f3255ac0130782 0x1f1c3d687d514ea 0x2ae61798288956f))) (q (q (w 0xfaa54fc319153d 0x168c3268487086e 0x188433885070a0a 0x54426189c30632) (w 0x1b8429f8a969577 0x81c42386eb083a 0xf5a375c1b3036e 0x27343cc4abd8ae6)) (q (w 0x27363c387910f02 0x1e0a55fc4a9094e 0x2bc560c78914ea 0xdc43c44ac38162) (w 0x1724455842b06b2 0xf8c1d087950c6a 0x1b9443b8ac30d4a 0x11ac01b86231052)))) (q (q (q (w 0x1e621b8c44f0c56 0x1e441b88ac58d16 0x128c46787870f16 0x118c55f838707ea) (w 0x1e6255fc44f08c2 0x3620fbc78703ee 0x1e244d48783069e 0x1e1c3c887810042)) (q (w 0x7dc46f8ac78f1a 0x128c46780ad157e 0x113c231838108c2 0x7411f81b6957f) (w 0x2ad44ea83710f2e 0x2734561864b0952 0xdc1fa84a30f32 0x233c227862b08d6))) (q (q (w 0x1a2c3c987910f0e 0x2b26227846108c6 0x364565c4870a09 0x1e04273834f029a) (w 0x1e644d488df0f06 0x1e2c01088270f12 0x119c3c387911592 0x118425188cf015a)) (q (w 0x1ba455240d9889e 0x2b26288872d0da6 0x1f543e789a30fa5 0x14ec553872c959b) (w 0x1c8c3984aa78366 0xf8424783a50bfe 0x2b3e2b889f28e47 0x6244d6801d0365))))))) (q (q (q (q (q (q (w 0x21ca568cab5073a 0x2342569c3830732 0x3622b8c5710a26 0x1a443c540d9957e) (w 0xe840c2884691a3 0x1fbc53d879e957f 0x2b5616685fe94f7 0x192c4d188570f49)) (q (w 0x1fdc2b8880a95af 0x2b3c4064571900e 0x12b40fb47f78ff2 0x113c23080d911a2) (w 0x23460fb878a81b3 0x7720d0c1a10a95 0x21ca1a3c341068e 0x2b3e04c84a90966))) (q (q (w 0x6da4b6c01112d9 0x273256cc0110032 0x4242f44adb8caa 0x26ec15b867910be) (w 0x9bc31c8449029e 0x1e243c087790f2e 0x8f411f817f0f22 0x6456c81b3045e)) (q (w 0x128c0498a710022 0x13a084c8cf015a 0x64c4bd81b500f6 0xe8408e8333065a) (w 0x2b3c208841b0732 0x1a6435086ab0dc2 0x3cc07c80ed133e 0xdc04081090132)))) (q (q (q (w 0x233c227862b08d6 0x1e0c0a78a8881f3 0x1e443c087790f2e 0x1aae2b989f28213) (w 0x4224ddc8010fe2 0x2b6456ec23d047e 0x3e44d484a314e2 0x2b7e1b8879081f3)) (q (w 0x1bbc0ae83a10e59 0x19240d885ff159e 0xcac1978299053a 0x3ec079844f06ce) (w 0x1a6c35284b50952 0xdc04080990d42 0x12a42518ade81e7 0x1e6446780990966))) (q (q (w 0x3643c580f9096a 0x192c42b878081f3 0xdfc1f140fb8f32 0x215e49c87888c93) (w 0xa2249cc2330ddd 0xa2256fc15b05e2 0x6da570c15b03c6 0x7bc1804ae383ca)) (q (w 0x2ab2572c5250e96 0x214a573c01b0702 0x14c429685130af2 0x2bae0f7859295d3) (w 0x2bb60b083270512 0x117c387891f0e95 0xf041ce8a96923f 0x2bc603d89e695df))))) (q (q (q (q (w 0x7b60f181ed036e 0x2a5a579c4a90601 0x6cc3778abf0dc6 0x204c408887a957f) (w 0x226c4d187e095eb 0x201c50686729137 0x1b92506c7a5100a 0x2be63d48af7861e)) (q (w 0x283431088f90b2e 0x175244dc37d1136 0x2bee11a81b50426 0x15bc2dd851313dd) (w 0x23c4404880d15fb 0x81457d86931136 0x17fc2ca82650de6 0x1cc424784a9094e))) (q (q (w 0xeec1ce8ad3077a 0x5840ad8ab5135a 0x128c227862b02b2 0x1d7c350839707ea) (w 0x47257fc6a50eee 0x84410780f501de 0x17442b186f30602 0xc9c57689230d1e)) (q (w 0x17ec1328663135a 0x2bfc143828915de 0x1a843af87050dc2 0x267c352869b0d32) (w 0x118423183f5015a 0x113c315846b006e 0x29d43db40f5919e 0x1b922b1c7dd0ffa)))) (q (q (q (w 0x1e642b18aff8c42 0xa140b082e50cc6 0x128c13380af050e 0x2afc3818af29603) (w 0x2b8410383610d3e 0x6cc0db82650cc6 0x57c00982870512 0x2c0401b83f501ea)) (q (w 0x1184231862b08d6 0xe2207ac8cf089e 0x1d0437887150732 0x1c0e1fa84b70e7a) (w 0xe641ce87270e61 0x1c441d085108e2b 0x17fc38a838910f6 0x2bce1fa87030cbe))) (q (q (w 0xe6438a87271555 0x3d607a80d89557 0xccc4f3813506cd 0x1a6c4bd86ef036a) (w 0x28343ee4b018d42 0x2c0648a8b00941b 0x1e64581c9a30f25 0x1a2c25181610f2e)) (q (w 0x268c57c4b058d1e 0x28363478a0d0c42 0x203457cc56f13e5 0x283440488f1160f) (w 0x6c40bf8193040a 0x2836345826512f6 0x17fc173848f0ea1 0xe742018a0d0506)))))) (q (q (q (q (q (w 0xe5c04d844f0c56 0x1a6437086a11262 0x1a2c2518097013a 0x2c2631c8978941b) (w 0x1f8a585c68f0fc2 0xca45858b031612 0x6dc4f3813506ce 0x1a84132827d12f6)) (q (w 0xf745434b098d16 0xb9c0d88915110e 0x2c24141836105e2 0x25c04e809b141a) (w 0x283634584a31262 0x25742928aeb0e95 0x267c0568b05141a 0x24c43af8097013a))) (q (q (w 0x1a3c345845d006e 0x16e40d785d4941b 0xfec1f881d30796 0x123c34984b70ea2) (w 0xe7420185ff0cb2 0x1d1404d844f0732 0x9fc22e87770ed2 0x17fc1d08730950f)) (q (w 0x113c2588659145a 0x2c1631c82b695d7 0x2c263ce83190fad 0x18e433f89b11155) (w 0x26c632586711612 0x279c038821b0652 0x81411a81b50baa 0x172c1f540718b9e)))) (q (q (q (w 0x75c58485a30856 0x192c4d886710cda 0xb5c37749b18c42 0x18844d880710652) (w 0x14e429d85cf0d36 0x124439185ff0a6a 0x19b42c3848b091e 0x1c625186210c96)) (q (w 0x14e60d5853d0ba9 0x13743d183190fcd 0x14d442f89b1122e 0x1c425b83dd110e) (w 0x19b458481ff0c72 0x1e64310864b0ce2 0x2bac34985cf0f26 0x56c13f8281150e))) (q (q (w 0x1a8404d844f0c56 0x1ddc3a2809d012e 0x1bba038c4a31262 0x165229ec23b046a) (w 0x73c2ea872387f6 0x14f40d881931466 0x129c3954b0b8d26 0x2b541414b0d8962)) (q (w 0x2c345858265161f 0xe742018a970786 0x1d7c34d844f0732 0x1b8449887770ed2) (w 0xf0e04b809d0d32 0x7fc585c85f1609 0x19c4336817f1612 0x14f4310864b0362))))) (q (q (q (q (w 0x2c4634987930f32 0x18e44bc83490f15 0x24e611c893892f3 0x5fc3ef8af90fc1) (w 0x1e4c49c81b112f2 0x28b41d08a9713ce 0x9f458884b10d0e 0x26c227826104ca)) (q (w 0x24c43bb869b072e 0x25c04e86990dc2 0x18ac03883c30946 0x1e4c57f879892f3) (w 0x25e41418aeb05ca 0x1a8431580710786 0x128c498809d012e 0xb94239879880e3))) (q (q (w 0x14943a585870cca 0x1174506807102c2 0x1c601b80ad0946 0x18e4289856f0a95) (w 0x1f8c40488f1101a 0x130c3d243c38d16 0xc3c3d347e38ffa 0x165c46685310a26)) (q (w 0xc3c22649798c42 0x1f8c31089790f52 0xf0c347837d1136 0x1bbc0da820502fe) (w 0x17fc320864712f6 0xf04201837f0e56 0x18ac1dd8399073a 0x5641cb809b089e)))) (q (q (q (w 0x1e5a1e1c27f02b6 0x130c3d0444d9606 0x15e429647f18fe2 0x130c3d4489b8b2e) (w 0x1fc444d8a0d9002 0x1e640ac844d0fc6 0x1a6c056809b0786 0xdc04e80970d42)) (q (w 0x113c038845f06fa 0x2c021e1c68f0d16 0x99413e897b03e2 0xb9c505444d8d42) (w 0x1134141836105e2 0xf741fb83f9110e 0x267c1e18aef135a 0x27401b86990dc2))) (q (q (w 0x113c038845f012e 0xf8c087849a8787 0x64c09a83a106ce 0x6dc0d881cf13ce) (w 0x9f4290897b0b26 0x267c2fb85fb04ca 0x1a64370875f0d42 0x1ea09ac161006e)) (q (w 0x1bbc4f389fb0422 0x6dc0d88a4d00ba 0xd841b182f105ce 0xe041c281350506) (w 0x1a2c34783c302c2 0x24c43af87250136 0x25c01b869b0d5e 0x11ac038845f013a))))))))) (q (q (q (q (q (q (q (q (w 0x4d622788cf0c56 0x1a4c2ca8afb0ddd 0x1cac2ff86430c8e 0xf041de840306fe) (w 0x9fc0ad844f0732 0xe5c2338ab086c7 0x117c1be862b08d6 0x1e343cb8049089e)) (q (w 0x150410681b50f26 0x19142fa86ef122a 0xfdc34d86930cce 0x117c4d683dd110e) (w 0x18ac23588cf006e 0x16cc2ea420d889e 0x2c221e1c53d0dde 0x192c3388a470856))) (q (q (w 0x1f9e50d87e6889b 0x282e3ed84c30f39 0x11343f389cb0856 0x13743c8444d8c42) (w 0x18e442f89171362 0x192c31086711612 0xdcc24e808e9363 0x282c31c885f122e)) (q (w 0x16944d887e70cd6 0x1504117850d0a62 0x188422685b10baa 0x1a1c3c987990a72) (w 0x221c29a820d0b9e 0xf741f683ef07ee 0x56c1408363135a 0x27404b869b02b2)))) (q (q (q (w 0xdc49887770ebe 0x11ac038845f06fa 0x4d422788cf0c56 0xbb448a408f8136) (w 0x26b41ee8887041a 0x11ac467803708be 0x14e6349844f0c56 0x6c429c82fb03e1)) (q (w 0x2bbc4d683f907ee 0x11ac01b86990dc2 0x113c22f88cf0c56 0x24e44f341f18d26) (w 0x83429c82ed0366 0x1a643708aef0d36 0x11ac467803708be 0x7c4349844f0c56))) (q (q (w 0xce40a18066841b 0x7440e7823901a6 0x1c244cf81f1041a 0x1a6c36686c30d66) (w 0x2bbc4d683df07ba 0x11ac01b86990dc2 0x113c22f88cf0c56 0x9945538b0e80cf)) (q (w 0x1754120853d13ce 0x1a1c3cc844d0b62 0xfdc3c980670b9e 0x2bbc4d683ed07de) (w 0x24c43bb869b011e 0x27401b86990dc2 0x11ac038845f012e 0x4d422788cf0c56))))) (q (q (q (q (w 0xd2416240678136 0x23e31c8b050566 0x2b413c828304c2 0x7c60d8817f119e) (w 0xd241bb82550f2d 0x23c13a81dd0f16 0x814108807b025a 0x5fc357805d0dde)) (q (w 0xbb44a589fb05f6 0x1e240f882e50cc2 0x9e40db81b113ce 0x1c9404e80970d36) (w 0xe041c281610136 0x2b4038845f00ce 0x24c43bb81350d26 0x113c315846b006e))) (q (q (w 0x6ca047c0f5119e 0x1bbc49c820713ce 0xbb452c420d8d36 0x1a4c047898b041a) (w 0x24c43bb8097013a 0xe040b08135006e 0x11ac038845f00ce 0x113c07a88cf0c56)) (q (w 0xb344b58192811f 0x26dc0c9423983a6 0x8e418081cf03de 0x6c43c481f104fa) (w 0x1b8434d87050136 0x18ac23580370d32 0x113c0b08097013a 0x2a5a0f8c0f5119e)))) (q (q (q (w 0x9044db823993ce 0x23c34381f10ba2 0x4d403381610702 0x1a64370807108be) (w 0x25c467846b006e 0x3d4227862b013a 0x128c07c8acc80cf 0xd9c08780fe80e3)) (q (w 0x28dc17b81e9011f 0x2452087c13102d6 0x44c1b382f705d2 0x6dc0d889e700f6) (w 0x32c07f41138262 0x221c089836112f6 0x26b41ee83ef07f2 0x1b8436d810f15de))) (q (q (w 0x267c34c86a10262 0x1c422f801b0ab2 0x1a3c345835d00ce 0x11ac01b80f50102) (w 0x43e467844f0c56 0x4743e883291405 0x1f543e9841b0742 0x20407c80ed159e)) (q (w 0x113c315846b006e 0xccc37740ed919e 0x279c0da4113865a 0x1bbc08e80630422) (w 0x4c41b382e901d6 0x25c2031c69b0226 0xd844bd823d0196 0x117c44c838500c6)))))) (q (q (q (q (q (w 0x1a8409886af01da 0x5742ac899f0d36 0x1a2c1ae80670032 0xdc07a80810d1e) (w 0x233c227862b08d6 0x3e43c340cb821e 0x23a076c35d00ce 0x18c4f382f700b2)) (q (w 0x18e0988081036e 0x18c11e8a7d0471 0x267c35286990dc2 0x226400d83850ab2) (w 0x43c06580ed08be 0x233c040846b006e 0x113c315868b0d1e 0x1e1a031c06701ea))) (q (q (w 0x863c587890042 0x23e1ce83c115cd 0x233c010c0ad0041 0x191417786668197) (w 0x18c03380ca81db 0x19e1ee8a8480c7 0x32e10782110239 0x6c410582090239)) (q (w 0x2bc40da40cb8196 0x245410681b081eb 0x221c332806681f3 0x1174387898d0e96) (w 0x24c43a2809d0136 0x44e567845e821f 0x85c10c812f0239 0x24540da88dd13ce)))) (q (q (q (w 0x1bbc1f080cd110e 0x191c2ff412f8d36 0xf8c3748192826b 0x2a020f8c399073a) (w 0x5841fa8ad30e62 0x98c421846108c6 0x82e1ce862b089e 0x86643f81ad0795)) (q (w 0x1d4425b832b07e2 0x58420185ff091e 0x11743a28263089e 0x6c40c086ee858b) (w 0xd8417882e705df 0x86a196c2630506 0x25ec19781811082 0xdfc5698647125e))) (q (q (w 0xb14201845f0bfe 0xe641ce85b50416 0x1da4350862b089e 0x58413186090d4a) (w 0xfd44d642c582b6 0x2642199c46108c6 0x19c53c43398312 0x14e6443844d87ba)) (q (w 0x56c16283330672 0x1a3c304832d02c2 0x18ac22782630d16 0xb1635287450d36) (w 0x1d42196c161150d 0x174624785b5859a 0x203450f86351545 0x145c4f58ae50b0a))))) (q (q (q (q (w 0x17442ff850d0806 0x1a4c2e7832d0506 0x98c1cb845d161a 0x1c143bb862b089e) (w 0x26c1ce83990776 0x78c16686ee865b 0x6dc14185ff0302 0xf041b187310366)) (q (w 0x82c196845f1132 0x18ac2278263073a 0x1ddc3af86a10d36 0xcca196c2c50d4a) (w 0x2bfa1b1c84302c2 0xdd22c2c79911d2 0x1e0416081510632 0x192c4e246618f32))) (q (q (w 0xa5c33088030f46 0x18ac411832904f2 0xb041a187828cc3 0xd0e11782c18f02) (w 0x1e4c44386610f15 0x98c2518aeb00ce 0x1a943a286a10c56 0xcb41b1809b058a)) (q (w 0x14c2330c161089e 0x1e2a374c6210cd6 0x1a407a822f0582 0x1ddc34983c303a6) (w 0x1b3409f86b30d4a 0x85c49742c18d36 0x199c2fa86450a82 0x221c0c488230582)))) (q (q (q (w 0xf741f783f707f2 0xa04330845f135a 0x2dc14b816102b6 0xb14315826304f2) (w 0x2e419683630136 0x6c2160c44f0162 0x14e21e1ca1f0a7a 0x1a6c34983c30312)) (q (w 0xf0e35287770e8a 0xbec2ff80f90e61 0x98c1e1865b05da 0xd0c2ea43c38d42) (w 0xc0416685ff0a32 0xbba1a1c6930f16 0xd0c1768539841a 0x27ec20c841b03da))) (q (q (w 0x43c43a845f110e 0x4fc16082830786 0xb1419683630136 0x1c943bb86cd0e0a) (w 0x2c414b86a50d36 0x98c13c80b9016e 0x210a087c62b089e 0xbba0f6c09d02be)) (q (w 0xa0c17882e712f6 0x6b443f42c184c6 0xfc41688218858b 0x117424784b70ea2) (w 0x6d210cc09b0e8a 0x24bc0c0887f0412 0xf041bf83e30c8e 0x113c0ad821908be))))))) (q (q (q (q (q (q (w 0x6da10cc39904c6 0xc0422f81e30782 0x86414182cd0ba2 0x86604d8263089e) (w 0x2c34321864908bd 0x98c20185ff0432 0x8661cc8705089e 0xbbe35287450899)) (q (w 0x1bba178c21500d1 0x7b4087432d8412 0x1edc544877c821f 0x268c3dd4343900e) (w 0x139c56543638f7a 0x1ff21a1c34306c6 0xd0c40188011346 0x1edc27385f28687))) (q (q (w 0x1ee21b1c807100a 0x18342898877139e 0x23342cb8ae90dd2 0xe5c58383c38c42) (w 0x23ec2e58870889b 0x12fc273863507d6 0x113440788d71016 0x172e28986e8891f)) (q (w 0x1ff2247c48f06c5 0xd0c2478801089a 0x17fc1b38641025a 0xa7414d86930916) (w 0x6d42ea83e302fe 0xf041de837f00f2 0x16e4567845f06fa 0x79c0f581e900d2)))) (q (q (q (w 0x5ac51b81df039e 0x113c315846702b2 0x1ddc3b480b7052e 0x1b6c34d86b30d4a) (w 0x1a8439883990776 0xd0e1ce80b90162 0x44e0db83c10225 0xa6c07f84990bfd)) (q (w 0xf041bf81b300b6 0x8f41b2807108be 0x2dc1ae868f06c2 0x1cc434d86c30d5e) (w 0xd0c089839d0d42 0x43c06c8a710732 0x233c05880b908d6 0xd86315844f00c6))) (q (q (w 0xdfc2ff864707c5 0x2b3c377845f04d2 0x1a6c1b08693046a 0x1a8439886a50eee) (w 0xe641a18113073a 0x11ac08780d914e2 0x18c46780b10172 0x1a4a1b0c62b089e)) (q (w 0x44c1b082370476 0x43c06c8a710686 0x2c405c86a50eee 0x18c2358399119e) (w 0x19da11dc44f0c56 0x2acc14d85ff0c86 0x8ec25a845f0782 0x43c06c8a710e62))))) (q (q (q (q (w 0x2e405886a10db6 0x18c235839d119e 0x226211dc44f0c56 0x2c41cc823b159e) (w 0x43c06c8a710172 0x233c227862b08d6 0x3cc349423b80c6 0x26b42ca845f0baa)) (q (w 0x221c4fd83dd0832 0x113c0b581b10312 0x1a943bb875f0e4a 0x2e405886a10db6) (w 0x279c09c80fe8687 0xf741ef8aaf01aa 0x18ac079845f135a 0x1a6c36180b7089e))) (q (q (w 0x7a446880b90162 0x29c41a181d103ce 0x18ac467844f08d6 0xf843a885fe81ab) (w 0x62414d88870e62 0xd0c0e880d50362 0x29c4227862b08d6 0x2e405886a10d4a)) (q (w 0x90434940d5919e 0x1a3c0384241847a 0x18ac235810f06ba 0x1c603188cf089e) (w 0x1f441a1c635117d 0x23421b0c7cd0f5a 0xf744d6845f00e2 0x35412089e7155e)))) (q (q (q (w 0x18ac235810f01b2 0x2c43528777089e 0x8ec03188cf0172 0x199c2db8a6880e3) (w 0x6c40b581e7039e 0x3b40c489e71272 0xf741fb8887155e 0x1a1c25a845f135a)) (q (w 0x43c06c8a7100e2 0x1a6c227862b08d6 0x1a8436d86a50ed2 0x18c46780b90162) (w 0x3ac1b340718476 0x4e42fb82990936 0x9a409a40d58672 0x35434985b30dde))) (q (q (w 0x279c0ae8acf07c6 0x143c42581b112c2 0x1a6c44381890156 0x1bba06ac6a50eee) (w 0x9a414c829b0436 0x1e1c1b88798826b 0x103c51283e107ba 0x26ec51141cf8f32)) (q (w 0x73e150817f039e 0xe5c14b875105a2 0xf8405880b90d4a 0x113c315846b0832) (w 0x1bbc17483668483 0x279c0c0829d0272 0x17fc28d81b70362 0x106434d81350482)))))) (q (q (q (q (q (w 0x8ec03880d50836 0x117c34780b10172 0x43c06c8a7101e6 0x18c31588cf08d6) (w 0x4e41b340d5889e 0x29840d889e7053a 0x2c406a815d05ee 0x43c06c8a710172)) (q (w 0x233c227862b08d6 0x356038823b00c6 0x18ac235810f11a1 0x3ce2278063119e) (w 0x3ca09aca250f21 0x16dc05540d581aa 0x4e63528769110e 0x10644bd8269039d))) (q (q (w 0x1a3c1af82310272 0x11ac0878397052e 0x8ec350844f0c56 0x2c405c80d500e2) (w 0x17fa06ac063119e 0x8c615081cf85a2 0x90613481ab0a36 0x199a06ac0d501e5)) (q (w 0x6c4321851d1306 0x11ac44381891526 0x3b437740f38c56 0x6d40ae851d0302) (w 0x2af43cb4299836e 0xa64024878d0f2a 0xe5c23380f30742 0x2c434d862b08d6)))) (q (q (q (w 0xdf427f88cf0172 0x113c53884b508be 0x221c4a3813881e7 0xba618f87828533) (w 0x20c407f42f78f22 0x16e0a0805b0486 0x9a407686451241 0xbdc172805b1272)) (q (w 0x262c14c83e10f16 0x13fc22f80f3045e 0x3543458687096a 0x29c405b823b00e2) (w 0x18ac235810f01b2 0x1b3436186af089e 0x2e4058869b0df6 0x3fa02dc063119e))) (q (q (w 0x9a450f82a1059e 0x6244f380731272 0xf741fc8887155e 0x1c634d845d135a) (w 0x36402d80991399 0x233c315846b021e 0x1bd206ac44f00c6 0x17fc39a86451472)) (q (w 0x129c39483e30dfe 0xf2c1f880d5161a 0x6c22f8ad90732 0x6cc14d81890302) (w 0x36402d80190022 0x18c467846b021e 0x2b7206ac62b089e 0x2b1c3c540f38946))))) (q (q (q (q (w 0x2b406a80f30477 0x128c56c8099016e 0x36402d801b08be 0x233c315846b021e) (w 0xc0a06ac44f00c6 0x1ce416b8435047a 0x1d7c3ae84910e0e 0x7942c9895f07e6)) (q (w 0x1b1c55440f38ba6 0x297c5468665108e 0x117c1cc83cb01e6 0x422079c1e5089e) (w 0x162411d84a3047a 0x25742fa80f3139a 0x128c06a8a65126a 0x60414e81890536))) (q (q (w 0x2b6404c81b308be 0x16c008801b0032 0x2e4235810f01b2 0x18c46780ad016e) (w 0x261a02dc44f0c56 0x18e22f84631262 0x7c413381d31555 0x3561bf844f15a6)) (q (w 0xdc06a80b115a5 0x268c3f640d586fe 0x1e5a079c7ef0fd2 0x8143cc879312f2) (w 0x190432386ef021f 0x9fc346869b0bfe 0x129423080810806 0x6dc0ac815b01aa)))) (q (q (q (w 0xdf41c183c1036a 0x18ac23580371112 0x18c2278811119e 0x11ac1cc88cf006e) (w 0xa12031c44f0c56 0x2b4c1338aab15aa 0x118c06ac44f0e2a 0x129425589871262)) (q (w 0x43a0f8c399089e 0x4dc2ff82430c82 0x267c0ac815b04fe 0x1a6437c86e1152e) (w 0x191c49c410f8102 0x98c05b85ff027a 0x13f4365868d021e 0xdfc56986990d36))) (q (q (w 0x100c1be83c1077a 0x118422f8081013a 0x2224031869103e2 0x233c315846b006e) (w 0x18e344844f1022 0x43e4d68ab513c1 0xb342ff8af50e61 0x1c5c0ad87070602)) (q (w 0xe2414282870e32 0x2afa0f8c00304ce 0xa1c0d98265040e 0x43c0af81ed15c2) (w 0x1a440f889ad156a 0x11ac01b888908ba 0x18c467844f0c56 0x64a087c4ab094a)))))))) (q (q (q (q (q (q (q (w 0x9fc06981b10196 0xb4408e40cb84ca 0x32c2ff875105aa 0x9fc0e98a508197) (w 0x279c0da81b70326 0x1c4cf80cb026e 0x1a64370869b0d86 0x1aac40240cb8102)) (q (w 0x27543fb41f18fe6 0x5fc2ea857103e2 0xb440e8887f0e46 0x98c2ff86410ea2) (w 0x106420d87310196 0x128c1cb88130822 0xdc040875f0d42 0x8e2065c62b08d6))) (q (q (w 0x1a6c132827f1272 0x4720f8c6990dc2 0x1d4416a82d109f6 0x1cc44cf81f10bfe) (w 0x29aa08ec0810d42 0x17fc3a885d105a2 0x32c398811d04c6 0x1a844c388130836)) (q (w 0x118c040809d1262 0xdc44484a5021e 0x233c227862b08d6 0x226c3f640cb80c6) (w 0xc643d0410f8fca 0x1e5c08ec89b119a 0x1e640f8c793021e 0x56413f85ff0c82)))) (q (q (q (w 0x279c0da81b70a76 0x2224315899f026e 0x2740408037089e 0xfaa11cc68d0d22) (w 0x41409484bd09e6 0xc641bb824b01ae 0x201c3d287b70fd2 0x8844e483ea820b)) (q (w 0xddc338825f097a 0x47446b87a90632 0x43c310864b1396 0xfaa11dc0ad020a) (w 0x176421c868109da 0x20242bc852d07aa 0x8ec47987f9101e 0x6c4194806f02b2))) (q (q (w 0x624411813d0092 0x8e414b80b71096 0xdf404983971112 0x221c1f6869b0d9a) (w 0x4b4346869107ba 0x2744d683ef09fa 0x18c315846b006e 0x117c46784610102)) (q (w 0x12602d80cb089e 0x2c2c3f08b091199 0x77c0f1828304c2 0x6cc0bf82070486) (w 0x1e4c32581f102b2 0x267c09b89e70f32 0x1bec2278889015a 0x78e34686910d36))))) (q (q (q (q (w 0x1804301844103b9 0xddc2bc83150a5e 0x1fe440787ab1012 0x56411d897311e6) (w 0x150416381b30a1a 0x16dc19e806f00e6 0x208c510813d0652 0x78c14b80b70312)) (q (w 0x1a340968049045e 0xfbc44384fd0d22 0x1c2436683dd07da 0xdf434d89ad0ed2) (w 0x24c040809d1262 0x2224065846108be 0x113c315846b006e 0x1a2402d8063119e))) (q (q (w 0x2b5c2b8404980b6 0x8fc07d8acc80c7 0x29c40088019036e 0x16c25784ad0946) (w 0x2342037c04901b2 0x16c256806f0092 0x4cc1f784fc80df 0x204047899f135a)) (q (w 0x3ca039c0370036 0x1fb2065cacd10a2 0x3ce0fb87e9089a 0x7dc3f689410fd5) (w 0x3cc0ac8113045e 0x2dc01b8081089e 0x131c20383fd0732 0x122c3cc80e90196)))) (q (q (q (w 0xa6c2ff8ad30c82 0xdfc3968ab302fe 0x1a4427b88110782 0x1a8436d86a506fa) (w 0x29c403980370102 0x117c315846b0036 0x36403788cf089e 0x279a079c05b0092)) (q (w 0xfbc55784fd0276 0x3ca07dc9ad07ba 0x1cc07d868d0d12 0x11ac00d803714e2) (w 0x18ac467808108be 0x12406c805b089e 0x1a3c180404980de 0x1a6c3af870515da))) (q (q (w 0x7bc13382650d4a 0xa2425584ad070e 0x11842318327050e 0x164a037c1611112) (w 0x1c3c3a581ef0d1a 0x24c43af84ab08ba 0x11ac467803700de 0x2a5a039c44f0c56)) (q (w 0x1e22079c1b714fa 0x5fc14182611616 0x293444281df03de 0x13f44fd80751296) (w 0x267c07989e7026e 0x1d7c3928161015a 0x1d601b86990dc2 0x3ce3d48a5513f1)))))) (q (q (q (q (q (w 0x1fd43d9834f1405 0x6c450f893881f7 0x3ec35587948227 0x1aac40640f381e6) (w 0x5fc079880f11fa 0x4b409e878b0226 0x27ec172840f09fa 0x2dc43a8283110e)) (q (w 0x222428b807504c6 0x24c43928093072e 0x25c348869b0d9a 0x233c01b806f013a) (w 0x22640b0862b08d6 0x16c039845f070a 0x16c3468049089e 0xc0a037c05b0d12))) (q (q (w 0xa7404282d70d22 0x1b7c3838193016e 0x257c3ac875f054e 0x7941038037126e) (w 0x17ec2fa850f0d1a 0x29cc53289350366 0x12bc53880110032 0x12402d84a50956)) (q (w 0x11ac467806f01b2 0x3fa039c44f0c56 0x191c09780591246 0x29f418980cd0bfe) (w 0x27ec1f184330a1e 0x267c09984fd0822 0x1a9439d87250d42 0x25643f74059806e)))) (q (q (q (w 0x81403ac1f70f92 0x33613082690dde 0x1fb444686ab0fd5 0x6d4079c17f03ee) (w 0x3342ff87510482 0x18ac0ac815d0a36 0x6ca066c517089e 0x4ec4f380cd01e6)) (q (w 0xe944fd83e109fa 0x1c941cb80930a2e 0x1a4401b869b0d4a 0xe1c1c28a7100b2) (w 0x11ac039889908be 0x12403780d90102 0x233c315844f00b6 0x5641308074819b))) (q (q (w 0x85c0d882050542 0x29f405581890272 0x24c02c80cd1026 0xe1402d86911132) (w 0x117c1c386a514e2 0x11ac01b804900e6 0x233c040844f0c56 0x16c346806f01b2)) (q (w 0x12da024c05b0d12 0x1a943a0815f1572 0x2bc05a83e30e02 0x245a02cc56309ae) (w 0x1f842d2863910be 0x188432589d50cda 0x128c265805900b7 0x9944bd40598f32))))) (q (q (q (q (w 0xbcc304813106ce 0x1d0448b84b70652 0x1f7439387010c72 0x1be251805b0ac6) (w 0x1e62039c39f01a9 0x164238841700de 0xfd424984cb0c56 0x166227846308c2)) (q (w 0x1be3ee893b0f6d 0x132c3cc807580b6 0x118402c84d10946 0x293c47c4059889e) (w 0x2ae2cb884505ca 0x128c066c05b0f25 0x56444d40d58996 0x9941bf82830fe2))) (q (q (w 0x1a94350897b07c6 0x42c08b80b506ce 0x26c1be8097013a 0x2b4a06cc4d509ae) (w 0x2122079c37f073e 0x1834476887105b2 0x15e444d852903f2 0x192c46685970c42)) (q (w 0x44e079847081f7 0x25c22784d501b2 0x170c29f897881b3 0x14c42f4850d0b62) (w 0xf241178159085e 0xd401781b50366 0x18843258469133e 0x9fc57741178b2e)))) (q (q (q (w 0x125434c85ff0dc2 0x11c40798403073e 0x3ec3f880d9022e 0x132c22788cd05ca) (w 0xdf43258097013a 0x1e4c02d8a0d0136 0x1f6206cc09b0996 0x44a096c7b31276)) (q (w 0x113c07d812d022e 0x1e5c089c37d0996 0x36426884cd00de 0x132c22780d508be) (w 0x36604b809d0136 0xf8c23880b51261 0x25c227837f01e6 0x1e6208bc4d709aa))) (q (q (w 0x12402c862b01b2 0x133c3a1806680b3 0x164c49982f30eba 0x124c56f828912ba) (w 0x5842278461064e 0x1f6c49d87b481b3 0x4be0188a9c825b 0xf8c49880b508e2)) (q (w 0x4de22784d709aa 0x4dc3c4893b0f05 0x4e60b084cb070a 0x4f63f0893b0f75) (w 0x18ac2278139123d 0x64e01781b28273 0x36409cc1390f31 0xd40c940d98092))))))) (q (q (q (w 0x162097c12f08e2 0x2ac3c9405981b2 0x201a055c37d0f32 0x128c055880f00b6) (w 0x132c227846108c6 0x20d431c8b088157 0xcfc3108597122e 0x1fc206cca950ac6)) (q (w 0x45c58187e301f6 0xdf404d84cb01b2 0x3343cc40d98f32 0x1e5c06c845f0946) (w 0x4f2066c4cb089e 0x1bc251845f0226 0x1e64265844f00ea 0x25c06684d1099a))) (q (w 0x1be055809b013a 0x1d63c08abb0f25 0x99c576869b0eb5 0x118c143895d070e) (w 0x4bc09c816108c2 0x12402c806f02c2 0x1a3c02cc44f0c56 0xdf))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,846777897163235461),(16,35187996393495),(20,604186074354943536044875022504),(31,37056632180424777868648959363538632844),(36,756661918311833641),(41,7969916788280344584325),(44,415985334032834920575087845417),(45,9335083947672256512054),(49,42041297987089733423247809218498592796),(51,12839492374438441771036),(55,415985333737610442107441815593),(56,723415726463072293860676560502501200424650340022769205252),(57,168799662134187121256138357803701632409620),(58,76472860125375242571644956),(66,10404368998033204142103),(71,141571921474356271168995001462617060556806),(80,99516339626118),(81,8892344075504382976160),(83,12080873621),(96,1013428127148531847),(99,64684283618913795393675415),(101,626473225859254233787735212084),(103,463926292258414633),(104,10404369016175280226331),(106,9334556959437256106038),(109,9224371956933029240979),(115,9335137990867449979039),(118,563009333223710749),(121,3320805786572240232466),(122,1159747652645032722915952963726920701702094852),(124,17282053211673979174780475922614108164),(125,9335137994716210602180),(129,106115690586165),(130,2821354639031923669809148285857566035949109276),(132,8117071848369039835152),(135,626466878113563814809278414912),(139,292182564469627861854060797973),(142,5132068672589745430774911731302428),(147,609136019573626447386241253544),(149,8191210148874247463062),(150,9335061429665797685278),(151,35667148993257142550298631),(154,139103053660256),(155,19608222543661193303997927595159314453),(164,1085473625686139025),(189,1139514621720789020),(197,463926292795170823),(199,4353895502396998729735),(202,7010591510957923836054),(203,9076883578782177681577),(208,74357498236005667501957255),(221,73751411787513494880026761),(228,70126220762173494038659208),(231,4353872999243141570610),(234,220455974060076),(237,864795044384989340),(246,30240126869509),(251,12953026612),(256,72241029379841192283472006),(261,67127778537534475475313381187774464006),(262,17281424422311224789912552945005674500),(268,20490887625546441377906080686467019392317511278577067908808708),(277,8892344075504718635209),(280,35666927609797616454746150),(292,869295895300276369),(293,132504104681649),(294,74357830308927490871255185),(297,139101979844796),(299,9298244508218461790415),(302,1139543212245352635),(310,14905230450026009223186),(315,571989054014914226403918659716),(325,846777897163456660),(330,9076653869361651949718),(335,34088551759894),(339,3186971),(340,1035932930072174726),(342,9224480053219892322476),(344,137454927274174),(346,64877494984726),(352,1000375239235944641954280972324),(353,73751559392992931148497044),(354,35665599322623819953512457),(368,9076798002144061571207),(372,1013416031648350238),(375,20605062413335834634056355051837898756),(376,9961593115210722435078),(389,103915996954781),(391,139100905914525),(397,9002839869819446468756),(398,1139543211641315501),(402,1135012671898681500),(403,3984965149811403989012),(406,1783460090947706924),(409,30226171080663987229081604),(412,19608202186965514929376545890013069316),(413,1432179870104207390),(415,106115690315806),(417,1126026915536707743),(419,106115691372716),(421,4353927054535982620742),(427,5111716923529645181903869241966620),(432,75564984979830789768642590),(433,68917073527547747661283358),(436,9335160519309470974141),(437,139104060407987),(454,1126035162947633327),(467,972895731106570441),(468,74357719601440902302261449),(471,968384434159108228),(481,2821384590028683357916299420142390617427050526),(488,8560262142083443769477),(491,72846340884912443473035400),(493,70125667467949770584162437),(497,224306412503116),(513,30226798337545628379684885),(517,138554573168781),(522,4353900032388126875727),(533,139104194322604),(542,123709689569481),(544,1126035162947510431),(552,6510305348),(557,1966145),(566,51682885550102),(569,139104060407996),(570,999900284628385964),(573,999917878962077846),(575,3285287),(578,139104194715870),(585,6376087572),(588,1270082716897075218),(625,8449455565305607004329),(629,1139531116677685405),(639,68726456885325),(640,35667149065317486306836487),(648,213861857525859),(662,1062977070777794724),(665,1071984270166614182),(668,539024550627188839164164020146809614680068),(670,1783487578738401321),(678,1071984270166769830),(684,1918587497101152796676),(689,9335079376994097872926),(704,1049465172316979241),(706,1031445273900335228),(710,126459138875433),(724,1783478785128718412),(726,56631627399206),(730,1837536825943212093),(741,76473081517833172970610852),(744,1837536825943236669),(759,1108007562378666006),(760,972895731106570438),(761,1085494518688874655),(766,50581091942420),(772,35737685082141),(782,1035888394213187625),(783,76473634987712128990462130),(787,16913006705),(791,463918595878494230),(807,8892402629995650343087),(825,9335115471767653818518),(826,15973728467),(832,15973728446),(833,8486322015906839584791),(834,8523224525002509721750),(842,213856219611140),(843,134706147893431),(844,216055242866692),(845,218254266122244),(846,869298093920936096),(847,213858904293420),(848,222652312633348),(849,3318039),(850,224851335888900),(851,486445941139406916),(859,3252501),(861,3318037),(863,139104060145843),(864,32988906012701),(867,3350811),(871,3318049),(872,3350817),(874,3219749),(875,3252517),(876,3285285),(878,3350821),(881,3252519),(882,139104597278908),(884,76473007717346079250292900),(885,88307583774492318557949226395483902369995284593836038),(886,14757656497436332810258),(887,217707194990636),(888,213861052039244),(889,222105241501740),(890,224854020571180),(891,33852284393686771224117264),(894,3285297),(895,216060075294796),(896,220458121805900),(897,20605062413339159585956242541011763204),(899,3350845),(901,2361467001749538963486),(902,3350847),(905,3252549),(906,30226798351064124178899015),(907,3318085),(909,3187015),(911,3252551),(912,3285319),(915,222657145061452),(916,218259904036963),(917,217709342736460),(918,224307217989731),(919,216060880781411),(920,222108194734179),(935,1801508028924248122),(936,1837536825943212090),(937,3285359),(938,1134992872366907445),(939,125357748199465),(946,4353823448651587272735),(947,391848905400533023),(949,8560329705973257527465),(950,8892402627798036652237),(951,74357830308926942525276326),(952,76473782561672415852331212),(953,32989040254996),(954,30830929165428868883472390),(1011,9335047902374241239068),(1034,12953575596),(1035,423386197419933718),(1036,123710025089228),(1037,15101321420),(1038,531458844581601302),(1039,391847256133115935),(1040,6174728212),(1041,4353895506245625225257),(1042,139102986404021),(1043,139102986444981),(1044,139102986346669),(1045,105015844110495),(1046,468429892154368036),(1047,101709120978984),(1049,101716972797992),(1050,139104597409980),(1051,1139532765945405612),(1052,1013428127148458119),(1053,837769048171552933),(1054,9113790554088039424148),(1055,106115355779241),(1057,30240126828564),(1058,1139543212245614780),(1059,3320765255823988736044),(1062,6936804533563641110676),(1063,9335137996365947601071),(1065,8486403092793753395252),(1066,1085497268139516080),(1067,1139516820744732726),(1068,105015844151461),(1069,1139543210634739869),(1070,16107995241),(1071,12819292332),(1072,139102986403949),(1073,1139534415481462938),(1074,9335065933273479381197),(1075,4563820564),(1076,8523301086745796616327),(1077,1139548159779184797),(1078,45633759518740),(1079,743151116342337574),(1080,139104731644126),(1081,3320765255821304053764),(1082,3800484172986658922532),(1083,139100905971886),(1084,32989040255012),(1085,30226466255621554296102916),(1086,8412584580857035210768),(1087,531458844581601318),(1088,75566866777478066511241399),(1089,73753182904656193364131922),(1090,3837377660034230853670),(1091,30830486416546749686530052),(1092,53331817308189),(1093,4827785482278566801817606686490711),(1094,1026930679088717888),(1095,3837314623934776664072),(1096,72846562326915467196104877),(1097,1085498367650955437),(1098,4706088535477877643381044008779910),(1099,16845750444),(1100,55531511889993),(1102,9002880406064719110308),(1103,1040433780048076967),(1104,35667370430758767011749926),(1105,106115557138606),(1106,4353854987594686193683),(1107,9224227824150620070042),(1108,391848905400434719),(1109,139104731644094),(1110,9999974482),(1111,7084252354570109820981),(1112,1085498367650930864),(1113,68724979900436),(1114,23576857594774246954082331),(1115,596759340850327303037004316812),(1116,8523409192380991725769),(1117,1126023616330735799),(1118,106115557081245),(1119,1126035161873916063),(1120,8301904129064263073949),(1121,869295895434641574),(1122,1085473625417883808),(1123,8892344072205848141984),(1124,8302021240249377882269),(1125,126457259827241),(1126,1139548160853319868),(1127,6308945942),(1128,8322023476),(1129,8892402626148500578480),(1130,1013428677844189334),(1131,8855256897381701705751),(1132,9076874545743393079471),(1133,1139514621923090613),(1134,4353927054535982620710),(1135,68725315444756),(1136,1013428677844287638),(1137,60480052568102),(1138,132506654875825),(1139,10470203527),(1140,139101174472878),(1141,68724980097053),(1142,1108018014384013484),(1143,1085497268071956649),(1144,16913399873),(1145,9297978755151536250903),(1146,1085495067438293168),(1147,9261364533069014925476),(1149,1108007565802176671),(1151,76473634888614243275817118),(1152,1824010081726464031),(1153,1026930676807311390),(1154,1026930678417924150),(1155,1135039062794535017),(1156,131956831232101),(1157,391848905400557599),(1158,454896551270432809),(1159,373841655125557252),(1160,14831730756),(1161,37387422310420),(1162,31131979875570177766735876),(1163,139104731513022),(1164,531458844581347347),(1165,1139543209829458101),(1166,139103120842942),(1170,14832279634),(1171,1139544860908814523),(1172,139102650900639),(1173,3837386691973973729321),(1174,9335178535360200810684),(1175,160629894301343519389951444589643965808644),(1176,224853684822022),(1177,37480832969667857997201452),(1180,1783457341564592145),(1181,139103120580767),(1182,1085489568940482741),(1183,30239858483222),(1185,869298093987979421),(1186,4353900032388126400519),(1188,76473560971027511392895124),(1189,59380540940324),(1190,3726656676937343221764),(1191,7932964710997578661918),(1192,860252403705200678),(1193,11732683208822041722910),(1194,1085495069048963248),(1195,486445941273698372),(1197,609136020754362200886062203080),(1198,468429892825489444),(1200,468429893161074765),(1201,132506655113406),(1202,1085494518957662409),(1203,19647221428669554555518988),(1204,4612154448318535409700),(1206,468396903785209861),(1207,1139543211775549621),(1209,16913006689),(1210,1139545961830031567),(1211,139104395632813),(1213,1819489987478298665),(1214,74357830281905344559374511),(1215,1126035161672507564),(1216,9335133491666339160270),(1218,123314123377391768384897028),(1219,224306882388046),(1220,1108018014384038060),(1223,1031430430090764457),(1225,9076883573832831828127),(1226,9224480054319941140686),(1227,391858251249369095),(1228,896273505820680260),(1229,120411020517574),(1230,122608969900183),(1231,1992383480595044417540),(1232,1139544858761207973),(1233,139104396026076),(1234,8892375604549595537584),(1235,70124486732196270763475077),(1236,51682885427231),(1237,126457260343401),(1238,30225949719762040749342724),(1239,9003074085041173471396),(1241,8892393620598513279152),(1242,55531511816212),(1244,132506050871471),(1246,1044962122311262409),(1247,137455128600798),(1248,132506252337342),(1249,1139540463197888669),(1251,8449478083853298245780),(1253,139103590424749),(1254,68176163799068),(1255,1139545961829621919),(1256,8302034753246813757597),(1257,604184865318429934081275101316),(1258,1139548160853319900),(1259,4501537032622733451317),(1260,1013430877135978650),(1261,9076798003793396162695),(1262,1139543212245295261),(1263,594282856124500891624589729940),(1265,9076798003793396162710),(1266,1139534415212847287),(1267,2656412220204165152772),(1268,9002857885317668872340),(1270,8523251547150365376678),(1271,1071984270166999238),(1272,1837528577726980174),(1273,1085495069048881318),(1274,123709219651743),(1275,9335178535359059845294),(1276,626470203840285489743847989396),(1278,1382806832369576643701433305282202998367371268),(1279,1126026915536683167),(1280,139104194715838),(1281,139104396042430),(1282,8560329680133324923046),(1283,130305551278212),(1284,1139537714217492639),(1287,1139543211641372845),(1288,8892344075504449749137),(1289,1139543210634780829),(1290,454892702778163205),(1291,9335178535360132694036),(1292,9335160519311416983711),(1294,8892344075504718626976),(1298,139103322218702),(1299,14462679751585358790686),(1300,3542202753600092471326),(1301,999919528229519510),(1303,2535548813250173215536938313891844),(1304,531472588476825619),(1305,1648378493358686247),(1306,1918587496001439842308),(1307,10773348927599706152964),(1308,831924723608170158329017245737),(1309,26296165952668867930267652),(1310,1013428127752831126),(1311,8892344075503711551645),(1312,1040437629077045417),(1313,999917878961578119),(1314,1035941177416278183),(1315,76473782561672415315329197),(1316,1035953270835454006),(1317,3320765255823652986886),(1321,9335137999664684048585),(1322,139103053660317),(1323,139101174472756),(1325,1966177),(1326,1966304),(1329,35667370430758766541848598),(1330,468429893160738821),(1331,1842011282874712068),(1334,1787958190533656582),(1335,807168341448865030987638505513),(1337,3837377657284981858309),(1338,139103321907359),(1339,4353859491194313760790),(1341,8117432183074782183452),(1343,7423654102639543060811161566298150),(1345,37480242601799905253621788),(1349,14757827656764711616542),(1350,1010196854752323958964562223110),(1351,55531511889997),(1352,15052998078292933886030),(1353,19608202248872189333364267682101248004),(1354,9334917245206341795870),(1355,727940178934492589958258294790),(1356,1013431426824650909),(1357,1751952487889862727),(1359,626466576952155202909187055764),(1360,8194816467083355486296141260275716),(1362,400220582430492951235215441899464352120836),(1365,168799662134187121256359732244484675026994),(1366,17282032998587809092419628023616159748),(1369,722988418703555085364703068164),(1370,30225949715258441121996806),(1371,6641386365669414961182),(1375,9500764294615695641006561732046626002703617163270),(1376,139103320850462),(1377,1139534406621519891),(1378,2064449),(1380,17282032998601409581726821136954605572),(1382,8117378108542367334452),(1383,3431445694425239535622),(1384,141574580478012516496840492885108947304454),(1385,222855504012178968680335556614),(1388,468400752277233669),(1389,139094663790620),(1393,4021858607171692167176),(1399,48851238431118070454551571324933013510),(1401,10779689743259218551632912725239620562275203776516),(1403,1139544860908699805),(1405,34156139369251540314693640),(1406,132506655170758),(1407,139103590645948),(1412,9334903781686459678748),(1413,824256599887757462),(1414,217711691669582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969568,get4 s1969568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae31c8349122d 0x11c2066c7dd0fd2 0x21ec3528073016a 0xa24142815f04ce) (w 0x19c206cc3e3089e 0x33632580cd0c42 0x135c06c82e50f32 0x3661fa84a30996)) (q (w 0x99c13289150a81 0x1f7c0af815b0bf6 0x18d42d88289050a 0x245c34082e50c72) (w 0x132c54a833f019a 0x124c25180d90f32 0x366227846108c6 0x2c243ce84c30199))) (q (q (w 0x4b419f89170c72 0x1f9c5234113952a 0x18e448b834910be 0x130c3ed412d8c96) (w 0x4b4584879d019a 0x45c43d80cd87da 0x188408984d709aa 0x4b604e809b0996)) (q (w 0x135422f80cd1505 0x1884089812d09ae 0x36404d87990f26 0x3362e784cb089e) (w 0x3663eb893b0f61 0xcfc48b86390f11 0x13443cc84cb01b2 0x164024862b019a)))) (q (q (q (w 0x12c1e4406f80de 0x1d603a8790819b 0xe1c4f882670d49 0x11842318327050e) (w 0x267c23840d982c2 0x99c20b811389ae 0x118c14380d9070e 0x3e206cc161089e)) (q (w 0x17fc2c5812d84ca 0xf8c287894b092a 0x267c2388417110e 0x2741c08385026e) (w 0x4bc06c8931012e 0x4e6315844f02c2 0x257424685a9096d 0x1a6c3a2813908be))) (q (q (w 0x26c04e80971262 0x1bc0b0812f01b2 0x124227862b00b2 0x11c4058869480b3) (w 0xfd425b87030e7a 0x4e6058808880df 0x17fc20e85450e61 0x1d3c10583e30302)) (q (w 0x1a8419986a5125e 0xbac0778139000e 0x124c4cb862b03da 0x118c1fa8263050a) (w 0x210c0ad844f08c2 0x1cc0588470827b 0x133c2d4887b0d36 0x124c1fa813d00de))))) (q (q (q (q (w 0x18ac0f6846108c6 0x1be2278263132e 0xbbc19582c50791 0x13643a884170826) (w 0x1cb42ff84950e9a 0x1d9c160815b0672 0x1a84498809b0c56 0x265c03780970d36)) (q (w 0x1ce0f6844f04c6 0xa9409ec189110d 0x135c08b84710327 0x25c131844f016e) (w 0x151410b85b683c7 0x100c39881891046 0xf7c24a89850bfe 0x1da4227826307c2))) (q (q (w 0x17fc168875083cb 0x98c43f85450e5a 0xa0c2da85fe83e3 0x7c40c481ad0e5a) (w 0x104c20e82ef0792 0x1d3413184d9082e 0x7e62d8868083e3 0x62441185450652)) (q (w 0x26142ff84030e62 0x7c41f083df092a 0x1a84498809b0996 0x113c13181e3012e) (w 0xa9410c813c8417 0x113c0f880b708e2 0x1a6c498809b04c6 0x117c2468067012e)))) (q (q (q (w 0x26c31580730416 0x12403789310e8a 0x113c131899703da 0x11a40c9407380b2) (w 0x43e08787e8827b 0x1edc43e834f0209 0x235c504880a820b 0x2b40878105023a)) (q (w 0x4762dd82b0820b 0x203c479880d069e 0x1e42ea81050fde 0x21fc0ac81ad0356) (w 0xb442dc80690506 0x19043a881d3059a 0x98c14b872d0bfe 0x1a342db40698ed2))) (q (q (w 0x6244118545042e 0x1a4409e847100d2 0xdfc1f783f707f2 0x261c1f6845f06fa) (w 0x134426784cd0b52 0x1a6c3b486b100e6 0x26c04b89310d32 0x124265806f0126)) (q (w 0x98c4cb862b03da 0x1ffa034c059089e 0x18d433887a70986 0x1be325867f0c02) (w 0x58443a81030f32 0x26c265878b05ca 0x16a44c38a8e80e7 0x1a6c1608073099e)))))) (q (q (q (q (q (w 0xa0c04b89310d42 0x265c03481611086 0x113c02c826303da 0x44c1f140598092) (w 0x99c4d686a515a6 0x1362034c44f0c56 0x1bfc3528747015e 0x6b41e4407387c6)) (q (w 0x1c6439683890a8a 0x6bc0d6821a80f3 0x14440c28544820b 0x4141e483890e22) (w 0x1e438686f50676 0x104c20f841d09ae 0x2bcc2ff847100e6 0xa140ad82ed0cbe))) (q (q (w 0x23ac3158069050e 0x1184258868b095a 0x1a622784630926 0x6d411a82330869) (w 0x12c39a81830792 0x21ec37f8847073e 0x14f449c8108820b 0x6d41c487130213)) (q (w 0x11c401780350792 0x41420b841309ae 0x18ac097815b04ca 0xe2438b87308227) (w 0xbc01a83c90a8a 0x17fc2388413083a 0xbb432f8af3020a 0x4bc0ad8113050a)))) (q (q (q (w 0x128c475862b00d2 0x124c23084b1095a 0x1baa034c44f08c6 0x99417d8207157e) (w 0xa240d981b70bf6 0x40af8013050e 0x118c24984b100d2 0x1a6227862b08c2)) (q (w 0x26b44cf8aef08e1 0x117433383f7026e 0x1a64370827d0bee 0x274227827f025e) (w 0x267c53b4105812e 0x4bc34d8137161a 0x12c404b809d089e 0x9fc082845f0227))) (q (q (w 0x416034844f0c56 0x3cc20184950bfd 0x27408b899f08e2 0x1dba09ec44f012e) (w 0x60e31a85130b76 0xd2433f41938f2a 0x74e3c481ab8c72 0x7c633386410f16)) (q (w 0x1ea103c4cb0502 0x13c23882110216 0x83454b83a50362 0xbb417d86f301f2) (w 0x18ac26c82070506 0x1b8434a86a90d42 0xfdc1fc86890d32 0xe241ee83df07de))))) (q (q (q (q (w 0x1c943a6868b027a 0x25c04e89310e32 0x1174315844f020a 0xcfc1ab404f80d2) (w 0x14c430086030cfe 0x17fc333850d0b0e 0x113c31584d5092a 0x289a07cc6550996)) (q (w 0x27443d86ff022e 0x19fc31a87de822f 0x19043c5833f0356 0xe2438885110bfe) (w 0xbc01a83c90a8a 0x104c20e84d708e2 0x2742658117082e 0xfdc0f84117889e))) (q (q (w 0x132c3c980f9022e 0x1a2c0ac837d11d6 0x1174027812f0502 0x1a4315844f020a) (w 0x164344804900b2 0x3e605d8470809f 0xf8c35e841709ae 0x2742278931000e)) (q (w 0x12c1e34117812e 0x50c08d413d873e 0x211c06982330412 0x6d439485ff0c8a) (w 0xc401c83a30066 0x1b4436380b508e2 0x1bfc3a384d907c6 0x12b4315844f161a)))) (q (q (q (w 0x1e52019c4b1091a 0x1e2c19f86810b76 0xd42a286870f2e 0x105c20e84d708e2) (w 0x56c08b868b0066 0x117c24684b10226 0x1a404b8105009e 0x23ac02484cb0c56)) (q (w 0x4b2019c44f00b2 0x143c4a585ff0b1e 0xf8424a8471110e 0x44c08b899f1132) (w 0x36404e8097026e 0xcc0b084ff025e 0x164024844f0c56 0x107435280788067))) (q (q (w 0x11c403980b10826 0x12c432f8af30bfe 0x210c2498285095a 0x7b4475846108c6) (w 0x113c13189970c56 0x1a60c48544809f 0x60443f820901e9 0x98c0ad805d125e)) (q (w 0xa0a039c6950d5a 0x17fc32280730cbe 0x1a2c09f80690e5a 0x107c20e84d7078a) (w 0x12c458684170826 0x18ac47584ad08ba 0x1a54364869b1262 0x98c4cb804f012e))))))) (q (q (q (q (q (q (w 0x792039c1ed089e 0x7b404b86a10d0e 0x98c4cb804f1262 0x136203cc62b089e) (w 0x522069c74d0d12 0x1a0c405877f117a 0x1a1c33f86350f4e 0x24bc10d82050652)) (q (w 0xa0c0ad81af035a 0x98c14b84cb0c56 0x6c206cc41d083e 0x1bcc0c0887f0412) (w 0x191406c828105f6 0x1cb43c585ff0c82 0x11c41e48069009a 0x105c209841d0712))) (q (q (w 0x78c03c80d307ba 0x1c64039845f0d16 0x13c04b89310d42 0x7b402c88eb0092) (w 0x113c13189970c56 0x82443f404f8066 0x1a843798181110a 0xa0c04b82ed05f6)) (q (w 0x265c02781611086 0x164019826303da 0x2a92019c44f0c56 0x13e238862f0782) (w 0x1661c486a5010e 0x1e5a039c13109b1 0x234203cc791143a 0x1d1c25b80fd00e6)))) (q (q (q (w 0x13e438087410dfe 0x5c13682d30596 0x1b9c38880590006 0x1c9c37883e30db6) (w 0x118c1fa84930c56 0x2a5a02cc44f08c2 0x1af400e801308fe 0x14fc04380bb133e)) (q (w 0x105c20e84d708e2 0x118c2fd862b00b2 0x1b6c5504059889e 0x105c20980cc80e7) (w 0x1cc38b87270712 0x1640028001025e 0x1184231849307ea 0x234202cc44f0c56))) (q (q (w 0x16402440878066 0x2bc04440598066 0x22d44b340af8192 0x6dc0c2823712f6) (w 0x4c00b8a970366 0x4c405786a5003a 0x2a0c373874709b2 0xfd439386ff07c6)) (q (w 0x158c347805a802f 0x132c00b84d70f32 0x7ac0db40178946 0x124c02c80168177) (w 0x113c23084630092 0xe2438b86da802f 0xbc01a83c91566 0x420b841308e2))))) (q (q (q (q (w 0x2acc01a847080b3 0x21ec36d839f0096 0x32600080590e4e 0xfd4064801711a1) (w 0xcc231849308c2 0x5e315844f0092 0x5c22784f908c1 0xe8c53740178092)) (q (w 0x4f405a8a3708e2 0x25404c8acf025e 0x1bfc54186db0e3a 0x33622e844f0e4e) (w 0x158a069c68f01a9 0x25d41f540d580b6 0x2b343e984b9097e 0x1f1c31c868f0f9a))) (q (q (w 0x135c064887281b3 0x1b9c02740fd89aa 0x21ec027c0810db6 0x6c07e89010192) (w 0x1e5a082c4d509ae 0x3ec3f0411392de 0x3ee08987dd0fb2 0x132c227810506fe)) (q (w 0x364347837d0f32 0x1e64069845f0c56 0x25bc3dd40d9889e 0x23c23841139276) (w 0x23e00d844f133e 0x564374860d1431 0x25dc466808f025e 0x3ec08987e10f5e)))) (q (q (q (w 0x158c1be844f0c96 0x2adc06a89cd012a 0x117c06c868f0f32 0x132c227862b01a6) (w 0x2ac3e440d38f32 0x215c3c540d58f8e 0x1e6406980d501b3 0x23a069c0930996)) (q (w 0xdfc0648727009e 0x6c43d844f0036 0x35604a8ace809f 0x5c01980d30091) (w 0x1f1c49d87ac81a7 0x36207dc4d10996 0x1e6404980fb0d22 0xcc024801701a6))) (q (q (w 0x9ac5698774802f 0x22a43b384710312 0x34e22780b709ae 0x2be07e826b015d) (w 0x1f4442985b100d1 0x22fc1a786350d02 0x2b441d240d98c96 0x2bc38e80030706)) (q (w 0x11c40648a830dfe 0x124c31580b709ae 0x113c230846307ea 0x18d42e48870815f) (w 0x275440580fb90ee 0x19c433681ff06c6 0x2002089c6230c96 0x192c08987fd13aa)))))) (q (q (q (q (q (w 0x45e2b785288227 0x1a4096c68f0225 0x132c20b8131883a 0x246209eca29026f) (w 0x18ac09e41438162 0x1b9407d87ea827b 0x1a407dc623104e 0x132c5148417083a)) (q (w 0x7400981b28293 0x522009ca310d4a 0x124c3158787027a 0x118423183f50946) (w 0x2be3cc80af089e 0x1f3c3e881830fa5 0x6c0798886827b 0x18c00883ca8293))) (q (q (w 0x33406a83f1146a 0x4f40a4845f0946 0x5fc0c381890d1e 0xe5c19888a90286) (w 0x113c31580b708e2 0x2bc26b84d511a2 0xc455940638f32 0x11c20adc187019b)) (q (w 0x1a6405c8187019a 0xcc3c340cd8daa 0x6b6317812c830b 0x4c38d81890749) (w 0xe2436e871102b6 0x202a0d7c3df130a 0x5641e182930b96 0x1a3c0db81df06c6)))) (q (q (q (w 0x9a40c0897b0de6 0x1b4c2ff8ab304c2 0x1a9434a86a10e5a 0xdf431180930c56) (w 0x27fa0d9c64b0036 0x50c3cd87a70652 0x21ac0d681b3012a 0x18bc1cf862b0c96)) (q (w 0x17ca0d6c3c1089e 0x1ffc347880112ee 0x6bc31781ad0f6a 0x132c227862b08d2) (w 0x1a020d6c4950036 0x150c2d885fb12a2 0x23ea0d9c18900d2 0x160c47f81e38882))) (q (q (w 0x14c4296860d0a26 0x77c186866b06c6 0x6c40ac816b0526 0x9a414d897b0d1e) (w 0x1cb409685ff04c2 0xd7404982970366 0x1a84352837d0c46 0x6c04086950da6)) (q (w 0x21bc29841df8c96 0x9a414d85a312f6 0x1ffc2ff84c70a26 0x1ff40d9872d025a) (w 0x188c02484cb03be 0x3a435086a506fa 0x2e404080331476 0x6c227862b08e2))))) (q (q (q (q (w 0x20405c89ad0776 0x122c24a81ad08e2 0x124227862b07be 0xe92074c01b0066) (w 0x11c40c48a2906fe 0x1c8400280b11462 0x13643a38749019a 0x124227862b01d2)) (q (w 0x4da074c01b0066 0x18ac074840f026a 0xcc00b8063015e 0x29fa074c1850092) (w 0xa9414f85fb065e 0x1d4c34781130312 0x105c23484d90e92 0x123425184cb0c56))) (q (q (w 0x33404c8ada825b 0x20424684d90e8e 0x18c22f812d08e2 0x4c4057844f0c56) (w 0x3a422f84a3025a 0x18c265844f0c56 0x6140248033002e 0x171c1f540e98f32)) (q (w 0x1e5431a8871025b 0x44c3c88131897e 0x2ec2ea4113827a 0x28cc37781130a7a) (w 0x2acc134817f0302 0x1a5439686d30bfe 0xef41e086a50d36 0x122c24a81af073e)))) (q (q (q (w 0x3343a3876109b2 0x1f4205dc4cb089e 0x245c037863502f6 0x2ec04a81430652) (w 0x2a2a037c01b0996 0x18bc5188007035e 0x11a403781890746 0x32a037c01b089e)) (q (w 0x3fa05dc64b0262 0x6c40b581e903ce 0x1e440a080bb0a7a 0x9a414d8ab3009a) (w 0x125424b89ad0bfe 0x1b4c26c83df0916 0x1a5436587470e5a 0x28ec06686a50d36))) (q (q (w 0x11c40d980810172 0x1174265844f00de 0x3643e4406f8036 0x289407d40bb8f5a) (w 0x26b41dd87910176 0x16423881b30102 0x1bc20783dd082e 0x1be00d84cb089e)) (q (w 0x1bda05dc513022d 0x1b5c49f893903c2 0x4bc0ad8a6f04d2 0x1c740a480f3132e) (w 0x36600d844f019a 0x29bc13486d70a79 0x3cc38e899702b6 0x6c22780cd0292)))))))) (q (q (q (q (q (q (q (w 0x1e2c413836081f7 0x1bc22f84a30c96 0xcc057806301d2 0x195400b862b0092) (w 0xcf2089c44f0352 0x9a4008870d15f6 0x28d41fd83f10e9a 0x28a426c829f054a)) (q (w 0x140420b8469159e 0x44c0c481b31462 0x117c251848d0196 0x18ac227806f0c96) (w 0x2bc07480630996 0x1240198655002e 0x9a42ff406f8352 0x5644a4810e815f))) (q (q (w 0x188c130829b0362 0x43e13482308197 0x1d4449c80cb0bfd 0x195455989e7021e) (w 0x1a54369869b0d4a 0x279c12181b68197 0xb340b580ff0276 0x17fc3a8849903a2)) (q (w 0x195406581810536 0x1b4c00386c50d4a 0xdfc1fc868d0d2a 0x52439683e308e2) (w 0x133c2688a350d4a 0x24c024806f099a 0x33437c845d06fa 0xcc32a80170036)))) (q (q (q (w 0x32e315844f0352 0x2e423880fb01b1 0xcc315844f0196 0x13342678655002e) (w 0x32e0d4804900de 0x1eb43e48a090fa1 0x3fe4a985fe81f7 0x1c74392872f0e1a)) (q (w 0x1c540e78aaa821f 0x60408783a506fe 0x20c518814308e2 0x3ec06580050162) (w 0x132c019862b089e 0x133c2688655002e 0x6a4024806f099a 0x17ec10b82a08197))) (q (q (w 0x62403485430b6e 0xa7c17880f4821f 0x1a34087846900e2 0xdfc1fc89e70276) (w 0x133c26883e307de 0x28d4024806f099a 0x33435880130ed2 0x1a543698ab3089e)) (q (w 0xcc3158a310a02 0x195400b801b0312 0x29ea065c0cb0352 0x27a089c655104e) (w 0x3ea08bca3112da 0x45c07dc1890226 0x12bc25586f10d6a 0x113c065845f0946))))) (q (q (q (q (w 0x5c26580330c56 0x133426784d10caa 0x32e0d4804900de 0x3244c380fb0025) (w 0x118c25184af0956 0x18ac22780cb08c2 0x195400b84cb0066 0x1bc26684cf09a2)) (q (w 0x1bc34881a90092 0x20c07f814280df 0x6c00986a50302 0x1a243cc40138e1a) (w 0x1bb207dc06f0197 0x17fc04f859101da 0x78428886bb0ebe 0x1b4c36d86dd0db2))) (q (q (w 0x11c401a8ab3036a 0x4bc002839f0096 0x144403985fe8097 0x12c1c487110e2e) (w 0x12e09780050036 0x1a1c0258495009d 0x124315844f00b2 0x11740d480170066)) (q (w 0x17fc1e08ac88097 0x23c040808308e2 0x6a4019862b089e 0x14442ff40738036) (w 0x28bc1c480830e22 0x113c027849500e6 0x5c01980490c56 0x13e025801b0352)))) (q (q (q (w 0x29dc039c081133d 0x6c024804b009e 0x12e227862b0352 0x11c401a802f1565) (w 0x4bc51b8a6f005f 0x1cc1d28470809f 0x1d2436a8721009e 0xf7c1bf84d90e8e)) (q (w 0x18ac227804b07ba 0x6c0d480330092 0x3ac078811a8097 0xa2c15c8788811f) (w 0x8143c587871146 0x1aec04f80ed0d3e 0x6d436986db03c2 0x11c401880391566))) (q (q (w 0x1409780b502b2 0x24e403d40eb8126 0x2ab434d80ed13ce 0x20408581150ab2) (w 0x17fc32081d280f7 0x20c38e872f0f16 0x1ec2388149074a 0xdfc1fb83f901d6)) (q (w 0x135c26a810507de 0x113c22e801b0096 0x5c02484cb0c56 0x12e0d4803301f6) (w 0x1bc436c8417005d 0x404f86b50d72 0x105c5144001800a 0x3e2017c07308e2)))))) (q (q (q (q (q (w 0x1b9c37f86a3082e 0x4400c8a970dc2 0xe000802f0006 0x28d404186590bfd) (w 0x4400c8a96805f 0x2c343718729005e 0x12c4000800309ae 0x12c22f84b5091a)) (q (w 0xcc315844f002e 0x607d81a90092 0x324238839f035d 0x124315844f0172) (w 0x932001c1a90066 0x18d42dd856f0892 0x1ec43f5877b0fda 0x53450840178fd2))) (q (q (w 0x1e0c3cb8779090e 0x119c00bc791002e 0xa6c559804d0d0e 0x1241dd84cb0066) (w 0x7ac571402f8352 0x60437982ff0cce 0xbc2388ab51566 0x1b4c24a85ff04d2)) (q (w 0x1a844d6872d07c6 0x12400186a50d2a 0x18ac22781a90066 0x1343438016805f) (w 0x1644d683bb111e 0x113c2338095005e 0x12426580330c56 0x117400080fb0352)))) (q (q (q (w 0x1a1c2c840178036 0xcf40e882c90cce 0x1cb4394870d0eb6 0x60451484950bfe) (w 0x28d40418a310286 0x28ec23884170006 0x124315844f002e 0x407d81a90066)) (q (w 0x1bc3cc801b08ba 0x1c8402780128007 0x1d243a686d50e5e 0xdfc00d84d90e8e) (w 0x113c00183dd07be 0x6a401980490c56 0x1e52001c00101f6 0x17fc00bc5ef0c6a))) (q (q (w 0x3f4398802f8106 0xcc00d84cb1202 0xc05b81a90092 0x12e227862b0002) (w 0x1c7400b872f0bfd 0x3640028083074a 0xdfc26a84d70996 0x2dc23880490096)) (q (w 0x113c31580010006 0x18a00bc1a90066 0x12407d80030d0e 0x5c0d480330002) (w 0x12cc25889cc8007 0xcc024848d1452 0xc22f80fb0352 0x64c3cb4017889e))))) (q (q (q (q (w 0x25b40bf86870f26 0x117c01984b51476 0x5c20b84710006 0x18ac00081a90092) (w 0x5e0378799089e 0xf2a025c645015d 0x1360088ad91472 0x1bcc026802f013d)) (q (w 0x61c0c087750096 0x1adc3948733022e 0x12c458689010de2 0x135c0318471096a) (w 0xcc3158017016e 0x117c24680fb0996 0x12422780010006 0x24f43cb40018352))) (q (q (w 0x6a402484cb0f12 0x1e440a687828007 0x1e2c3438002802f 0xe0d480330f0e) (w 0x1362017c4cb0365 0xbc20b839d035e 0x124066874701f6 0x25b451a84b508be)) (q (w 0x28c428081a90066 0x18ac00180010312 0x1c407a402f889e 0xfbc1fc810d0232) (w 0x3f414f862f08e2 0x28d4024844f016e 0x14040d4803312da 0xbc31581891462)))) (q (q (q (w 0x25b451a84b508be 0xc0c48a310a02 0x6a4019862b089e 0x603787990002) (w 0x1e2017c4ad1041 0x13e0a8804d8d0e 0x132c23387910f02 0xbc3c581a90092)) (q (w 0x113c23084a311be 0x603787990002 0x25cc074402f8d16 0x1bc000835d005e) (w 0xa2c3c340018352 0x11c41048a6e805f 0x1940c580b5011e 0x28a4423871f0d36))) (q (q (w 0x140a02cc62b0e56 0x1a2c0014063890e 0x146416486668007 0x12543868013067a) (w 0x6243ba8a8d09aa 0x1451881430302 0x226423084ff0c56 0x113c000800308be)) (q (w 0x4e0d48049082e 0xa7c0ae832d0369 0x61c097803104d2 0x27c51a86b7132e) (w 0xe1c51d84710026 0x18ac227846108be 0x400181a90066 0x211c19a8a288027))))))) (q (q (q (q (q (q (w 0x1940ae896880cb 0x62420b87750702 0x28c40a184710302 0x18ac22780050162) (w 0x12b4000800309fe 0x160d48049091a 0x1e0c3cb85f30f29 0x1e2c00b807880df)) (q (w 0x1a6c58684d70d0e 0x18ac2278467025e 0x12b425180490996 0xe1c00980050352) (w 0x42407a40718002 0x107c26b8181027e 0x2c34377805d0826 0x12434d86af0d9a))) (q (q (w 0x6a425684a309fe 0xe041c38013000a 0x1c428d804b02ba 0x113c31580030002) (w 0x19419b8a2880bb 0x61c238829f082e 0x1c40ae805d0172 0xc27f862b089e)) (q (w 0x4c24684ad0002 0x28a202ec1a90092 0x12431580650eca 0x400184ff0352) (w 0x1c609f807680cb 0x1ce37986f70d9e 0x1bf436480710485 0xb5c04286c5054e)))) (q (q (q (w 0x135c238829d00e6 0x19420b8413083e 0x54539896d0302 0x19942fd8a350022) (w 0x4bc32e858f0b12 0xcc31585250a46 0x6a4024848d095a 0x1742318013000a)) (q (w 0x460008003089e 0x27c2388a9b0d69 0x118c00880191476 0x4c246800500ba) (w 0xcc024862b089e 0x400184ff0352 0x163c0258538800b 0x14e2008c69b0a32))) (q (q (w 0xbfc33340138d36 0x3b429080130bea 0x46315812f0022 0x24fc14f821501e9) (w 0x239417440138302 0x1e443c587970f2a 0x4c234810f002b 0xb9407880f70862)) (q (w 0x135424a86670d0e 0x1d8c39b851d0e56 0x1bbc02484ff0b52 0x18ac28d804b0d36) (w 0x25404c801102ba 0x12d444c845f1166 0x422781a9000a 0x228c00a40138006))))) (q (q (q (q (w 0x81434387870f16 0x1bbc00984d7019e 0x124019869b0b52 0x146c025815d09fe) (w 0x25404c80110c56 0x117c0d488991166 0xc00284b5089e 0x135438540138002)) (q (w 0x6d4344893f00b2 0x17dc20b80310cce 0x265c0c38471053e 0x147402580130172) (w 0x264008815d0a36 0x22cc44c845f012a 0x18ac2278005096a 0xc27f81a90092))) (q (q (w 0x21a001c68b0002 0x118a002c0030352 0x2994549401181aa 0x143c067818b12c2) (w 0x4e000862b089e 0x1e6200ac6910009 0x25bc22d40198006 0x236443b40318f12)) (q (w 0x132c018404b855a 0x640d480050092 0xc60d480330f0e 0x192c414863912fd) (w 0x1663c387990f12 0xcbc19581d50e91 0x28ec3b382a309b2 0x58c0ae84630bf6)))) (q (q (q (w 0x2a0c4ae838512c2 0x4019862b089e 0xc400a80050006 0xe0d48049091a) (w 0x18d443885bb08b5 0x12426580130f2a 0x6a400280190062 0x18d42d8861c802b)) (q (w 0xb0a02ec9170d02 0xd4c43b81dd1342 0x13543c1805d06b2 0xcc3c38623002a) (w 0xd7400080490996 0x118404980190062 0x560d48005089e 0x12cc56780d308c5))) (q (q (w 0x22a40018143030e 0x18ac22784d70662 0x542468031000a 0x23ea001c1a90092) (w 0x20a431a805d06b2 0xc3c387950f06 0x54251848d0026 0x12426580330032)) (q (w 0x601881a90002 0xc1441f40038f0a 0x5c1a7837906ea 0x16419878b0f06) (w 0x4e00180010196 0x5b418886031139 0x5613784750356 0x26404a83a30d35)))))) (q (q (q (q (q (w 0x13fc230872b08e2 0x6605b862b089e 0x22c4018c65107d5 0x15d42dd82570cf6) (w 0x1e0400c87950c6a 0x145c12c88c502a2 0xc00a87890f32 0xce34387968033)) (q (w 0x1e2c3cc87910032 0x5200cc0011066 0x132c00c4015857e 0x4c26a84d709a2) (w 0x170425d83ea8027 0x1e443cb8079147e 0x23ac3c086870033 0x1e1c00b834f0d02))) (q (q (w 0x113c23387990f06 0x12606580130996 0x230c3ca817f11b9 0x1a0430b85b11482) (w 0x20bc3c483490356 0x13fc525846080bb 0x1e1c02e8263132e 0x1e2c00180010f32)) (q (w 0x135c26a844f0c56 0x132c009878b0092 0x12613189968027 0x18444c4405d9262) (w 0x18944e382910622 0x1e5c15f879302e6 0xc04984cb0d0e 0x19641080130f32)))) (q (q (q (w 0x1a044a185c31179 0x2052038c34f04b2 0x15ec34085e50b36 0x5443cb801904b2) (w 0x26c3c086870f22 0x119c3cc87930f0e 0x19406580030996 0x93c40a40138026)) (q (w 0x118200cc37506f6 0x14b2009c44f0026 0x1962bd81710b36 0x23b2009c0130f15) (w 0x7da039c63910be 0x24c454840778caa 0x113c03b87890092 0x1334230864b0356))) (q (q (w 0x132c009844f099e 0x1e4454f878080f3 0x119c04980770136 0x1e423085170996) (w 0x296a03cc013089e 0x1e0c04d878100e2 0x132c001865503ee 0x4c227846109a2)) (q (w 0x1d404d81f680e3 0x119c03884610caa 0x1e400984cb089e 0x205441f83788027) (w 0x6418b830900e3 0x4e009878a80eb 0x1e643b83591371 0x25dc0f18611051e))))) (q (q (q (q (w 0x27a203dc6230c96 0x23fa041c62311b6 0x27e2042c61104e2 0x180431088710bb2) (w 0x141c325867108e6 0x23e300883c810f 0xb8c157811f018d 0x18e40ca81dd04ea)) (q (w 0x176227805c812b 0x11c204fc2bb0005 0x2dc454814314ce 0x2be51483e30662) (w 0x4a05ac53b0321 0x170c43b40b9958a 0x31e0df81bb0bd6 0x107426b834b00dd))) (q (q (w 0x31a064c4cb082e 0xa6c2d640c78c46 0x31c1eb839708e2 0x78c28786110bfe) (w 0x12543c1806f00f6 0x111406480af09aa 0x1e5c3c889770afe 0xe143c6868f0d22)) (q (w 0x2264049801b06fa 0x1e24325846108be 0x132c315844f08ce 0x32600180b90026) (w 0x32e2bd85970a59 0x116a066c5a307d5 0x5cc22f837d0196 0x2e4009844f0f26)))) (q (q (q (w 0x12a064c0c90006 0x208404989e90636 0xc311864b0c72 0x132c064809f04de) (w 0x1354057404b8172 0xd6409540af89ae 0x1e0404d87868193 0x1e0c1c280ae819f)) (q (w 0x28744d181470f26 0x33c261868f0f2e 0x119c3c486910f22 0x6c05c84cb0c56) (w 0x4c025846108be 0xc3c50740d3889e 0x1e443cb84c310be 0x245c1aa8461019e))) (q (q (w 0x1a443478639089e 0x12c05c80130996 0x12e27c801381a6 0x1e2a03cc0791049) (w 0x1340a880b98d16 0x128c26584670f22 0x1363cc87810026 0x4c02684b50f31)) (q (w 0x1e0c03c845a809b 0x128c2658001000a 0x12c02680030026 0x195402589cc81a7) (w 0x1e4c1c3846281ab 0x1e5c05789a30132 0x354259878b0d1e 0x13441380d30f12))))))))) (q (q (q (q (q (q (q (q (w 0x4c251862b089e 0x12c3c8404d8096 0xc00a878a8097 0x213200ac4cb009a) (w 0x2661aa885f0616 0x16200ac68b0029 0x132c0268015052e 0x563c380130946)) (q (w 0x64183831500e1 0x13618780868033 0x77202cc2bd0031 0x4e2038c24704a2) (w 0x7434d814301a2 0x98c02e828708c6 0x1b1c315844f0092 0xa1417389fc810f))) (q (q (w 0xe1c287869b04ce 0x24c423140af88c6 0x28a426c83f50e9a 0x21c39f40d1891a) (w 0x123406880670e8a 0x1e62033c44f0092 0x54402c40879582 0x1e043c4878b00b3)) (q (w 0x12c001868b01a3 0x11cc2cf845a81a7 0x245c1aa885f061e 0x34431c80d30f32) (w 0x128c26587810f12 0x34e001804b0026 0x34c25a80870095 0x2ac3c540878026)))) (q (q (q (w 0xd2a06ac7890f32 0x1e4c3ca80af0746 0x1a3c3cb805b137e 0x18e432588710b62) (w 0x1e243cc80d50e56 0x12d4259808709ae 0x18ac22780d30136 0x4c24684a30996)) (q (w 0x13c3c5405b802a 0x13dc25184670f02 0x1a2c02584cb0026 0x1b8405a85fe809f) (w 0x25c02e86990ea2 0xcd41fa8463013a 0x2a0c1528471066e 0x19c26b80b7103e))) (q (q (w 0x1234000862b009e 0x12402584f70026 0x5402d8263089e 0x17fc28d81688097) (w 0x1a9434a87510da6 0xbac07782f90272 0x210c1428463003a 0x98c025809b096a)) (q (w 0x113c00a805b0092 0x4c24680010c56 0x5605688ce8027 0x252025c68911a1) (w 0xd241b98245049e 0xc5c00a8194809f 0x1e641a4864b009e 0x1e6403a84670f12))))) (q (q (q (q (w 0x43c58689105e 0x5634880130006 0xc641bb825914b5 0x51400186890f32) (w 0x113c44487810f06 0x233c05b81030f16 0x54348878b0096 0x109c33d40158026)) (q (w 0x16e42f81948097 0x17fa033c59f0ce5 0x21e352851b0ba2 0x19bc2f6822110ed) (w 0x188c2ce843f14a6 0x1c42e185e8812b 0x19bc1fe830d10ee 0x188c325859d0cda))) (q (q (w 0xa1450a8086815f 0x1e42043c463050e 0x4c46740b581a2 0x26a400240218042) (w 0x400180210f0e 0x1e62002c0150026 0x1a2c45687890106 0x860028003089e)) (q (w 0x18e414a80990f01 0x233c05680030f12 0x66405087808107 0x1e2431c826f0566) (w 0x233c05680030106 0x20a43cc4083896a 0x2b4041878900b6 0x842518003119e)))) (q (q (q (w 0x1e22010c7870026 0x860108787013e 0x1e5c03c892500f5 0x113c345868f0f32) (w 0x2dc3c184e70f0e 0x843c88005119e 0xf5203dc0150026 0x1e3421d857f018e)) (q (w 0x12e41ce861107d6 0x25dc03c806f03c6 0x1e0c2738797015e 0x24c1be864b072e) (w 0x1e4251846108be 0x1a2c34787990f2e 0x1e0c23584e700f6 0x1e443c388cf016e))) (q (q (w 0x18ac22780030042 0x1600280150026 0x113c1cc80f30021 0x7419940118952) (w 0x1be00a87908043 0x118414380870041 0x23ac05a402188c6 0x14001844f002a)) (q (w 0x1d418b804e80f3 0x16c3c587990c96 0x20bc05684670f12 0x4c467800100f2) (w 0x20fc1bb40018006 0x1182027c8bd01ae 0x33c47580210022 0x4a4064804f0f02)))))) (q (q (q (q (q (w 0x5c081846b09ce 0x2b405b80b10f06 0x98c024878b119e 0x4c315844f0002) (w 0x1bc0028279002a 0x167422d40018006 0x5627284dd07d6 0x130c00bc06708b5)) (q (w 0x217c00a89168043 0x18e426186730042 0x9e43c480cf0f32 0x233c34580ad00de) (w 0x5600280010026 0x5fc0cd85410f29 0x217c21582b70b62 0x5c2fd82610c72))) (q (q (w 0xb9457f8792802f 0x11842518285010e 0x15dc4f940218f32 0x1a3c3ca87970336) (w 0x7434d872b0742 0x12a400882890f1a 0x8400b878105e6 0x1bc3c487991586)) (q (w 0xdc1cb80ad0006 0x233c315846b0d16 0x11841fa84a30026 0x4227801508c6) (w 0x1a2c0004003800a 0x130c064804c8023 0x2b404980110f32 0x18243c0814709ce)))) (q (q (q (w 0x2dc3c1806f04c6 0xc0028001119e 0xbd401040118026 0x98c0588011050a) (w 0x233c23580370006 0x4c315844f0002 0x186c3b54001800a 0x27b2001c5770d0a)) (q (w 0x20fc0e640058336 0x460b9898f0afa 0xdda001c2770005 0x102c01540138496) (w 0x5e2df8548802b 0x19ac12385c50bd1 0x15ec295402190ee 0xe4443402b8b2e))) (q (q (w 0x14ac0138a068073 0x9c441d40278a5e 0x1502024c28f0516 0x8a4187404d831a) (w 0x16e0ba8392809f 0x82033c99311f5 0x171c24240218876 0x170c12388d280df)) (q (w 0x16641c5852c80eb 0x1ee24e84c680f3 0x14b2041c39708d5 0x542be8175071e) (w 0x14ba00ac175071e 0xe2043c6010c1a 0x11c415a82a5082e 0x83c3854039889e))))) (q (q (q (q (w 0x27e21f85ec8133 0x118a00cc1510031 0x761438333003a 0x2bda050c5770391) (w 0x184c01540af8986 0xfaa05ac62113aa 0x2052063c43b0886 0x10a448b40c99396)) (q (w 0xf52068c64b0cfa 0x167c40a40d3872a 0x23942dd8a030bca 0x1274066883481ab) (w 0x3442e4858511d2 0x272c40a89171402 0x1e5c2b087930c42 0x19543ca863501aa))) (q (q (w 0x17b2066c0010aa2 0x92c1c583eb0872 0x1ff206ac5290c9a 0x72a06bc7c10ace) (w 0x184c06a40d9907e 0x165c31088cd04ba 0x3a62e4854881ab 0x3ae3c2856b0f2d)) (q (w 0x1e343cb80d50f25 0x156c2aa80010aa2 0x213a06ac0cd0002 0x1e5c3c988e9107e) (w 0x154406a83090f0a 0x42aa855b0abe 0x184c44140d5819a 0x165c42288cd0946)))) (q (q (q (w 0x157400040ed8c42 0x2012066c0cd01aa 0x1e2a06ac8070ab6 0x227c07440cd819a) (w 0x1282074c63503ba 0x3be303860301ba 0x1792078c5bd0751 0x170c21540f3843a)) (q (w 0x3ca07ac30f0642 0x7cc29540f3844a 0xd4c41540298052 0x3e62b789ae81ef) (w 0x1dc207dc5cd1155 0x34407d40fd87fe 0x3fe16c832281f7 0x22e207ec0fd0cd9))) (q (q (w 0x13a451541038906 0x1e62bc8078820b 0x50a084c6331461 0x1884015410b8c66) (w 0x43631e897c8057 0x39a078c57301e1 0x18c441140e789e2 0x1a63188068821f)) (q (w 0x52008c2bf0021 0x9bc042401580aa 0x44e0b08874810b 0x118a01cc6330071) (w 0x16fc43b41158702 0xe4c22182530bc6 0x144c07c852902f2 0x45e2cb86230ade))))))) (q (q (q (q (q (q (w 0x60a08cc92d1069 0x1274340411b8446 0x2542f284c7043e 0x27744ea85970af2) (w 0x192c46688770b86 0x4a604d879c812b 0xd6a095c09b0f4d 0x3ee0ed80fb05b2)) (q (w 0x1f12097c7570f7d 0x4c62c687c30aaa 0x4d63e0855f0ffd 0x1f0a09bc55f0f29) (w 0x4e63ab812f0aca 0x4ee2b2856d0f85 0x111443b85c30bc5 0x165c3258095119a))) (q (q (w 0x132c04189ee812b 0x4f634880cc8107 0x4f406b89751031 0x16ec4df863514a6) (w 0x4bc09885510c96 0x215206bc0010276 0x188400085510052 0xa606b85130b2e)) (q (w 0x3cc4ea860b002d 0x3b422f88770946 0x1884289852906fa 0x154422780290b2e) (w 0x4d2076c0d70002 0x33400080ed0d22 0x12fc2e083ea81db 0x11144d185e30972)))) (q (q (q (w 0x3ce2cb85511356 0x3cc0148095022d 0x3b406b80010aa2 0xa407580008053) (w 0x1c444880e88053 0x16ec04189be812b 0x42a8844f0c96 0x167c47740838c56)) (q (w 0x273c1a9807103ba 0x20c30680291406 0x6c207888681af 0x117c27a8081077e) (w 0x27dc251849d08c2 0x11ac1cb8037032e 0x280c4df84cb08de 0x1834309860501ae))) (q (q (w 0x422784670106 0x6e31585350052 0x65c3028a2513ed 0x132c235839713de) (w 0x16ec4df863512ea 0x113c00d864b1406 0xa400085510c56 0x2062aa8794806f)) (q (w 0xdc041c7930002 0x117c25189a2806f 0x4f43c840d7889e 0x18843258a1681d3) (w 0x268c26180cf0b2e 0x3a60748037089e 0x400d80810f25 0x32c1be80d68037))))) (q (q (q (q (w 0xa400d80e902e6 0x21dc49381dc8037 0x15543fa40cb8c46 0x157440240d78aca) (w 0xfaa06bc0d70fe6 0x12fc30988cd0042 0x5cc05a802b0972 0xa4074801b006e)) (q (w 0x8648480d48037 0xa630986050ce1 0xae3d285610f51 0xde3ca855b0f2d) (w 0x6e00d845b0199 0xfaa05ac21f03b9 0x3d442d40cd81b6 0x3a622a88a481ab))) (q (q (w 0x2432076c62101f1 0x10941da40f384c6 0xc5c40a836881eb 0x75c0ec835a81f3) (w 0x192c1ac89f6822f 0x4c626e89be825f 0x140a09ac45b0f15 0x1394037413b886e)) (q (w 0x32e18e80ca80df 0x4f640b853708d9 0x4fe3f585550fd1 0x5063e8855d0f95) (w 0x229a097c12f13e9 0x53c28341438682 0x5263038478828b 0x68a0adc86d08c1)))) (q (q (q (w 0x5762a48547008e 0x22c16d810101c5 0x5e40074163823e 0xf341e789e3010e) (w 0x3f43c780c108f6 0x37c281801b088a 0x51c0708323023e 0x19b40ff8505029a)) (q (w 0x30632684b90ce2 0x18ec522822d03b9 0x1e3c1f489e308f6 0x30422585e10bb2) (w 0x38408f81230242 0x52c00d83e707d2 0x19c40ff85030a0a 0x30632684b90cda))) (q (q (w 0x1934060812f0941 0x11f43c740c18972 0x180430384a1023e 0x1414326801b0182) (w 0x6c3c740c18972 0x37c081898081bf 0x12e4281844507d2 0x11ec00683b681c3)) (q (w 0x3f616d816301c6 0x256a08fc2e1076d 0x3f607e86710c02 0x3141db810d03b9) (w 0x177c4f1847905c2 0x19c423986010b3e 0x218c06e81010052 0x140c28283e908ae)))))) (q (q (q (q (q (w 0x12e432680db0182 0x304282815501be 0x12e4281844901c2 0x18ec4cc847881b7) (w 0x218c2b2838101fa 0x1e343c7879308ae 0x304281842f07d2 0x19344ea80e10036)) (q (w 0x12e428280db02a2 0x40631085aa81b7 0x38c338847303b2 0x18ec4f1808b02c6) (w 0x37c22b886301fa 0x38406d844b029e 0x140c32683e707d2 0x30606084b90a0a))) (q (q (w 0x11ca06dc047056d 0x6aa070c59f062e 0x137c09d40fd89ba 0x4861c08956821b) (w 0x48e00d89e50f1d 0x21c2097c61908f1 0x136c060413b8c6e 0x5263008148828f)) (q (w 0x3d657e80f50d01 0x52e31b84e1122d 0x5d42978023038d 0x2bf40238182829b) (w 0x55617a8282829f 0x4ea076c59701d9 0xe6c1e2416389c2 0x192c4664169882a)))) (q (q (q (w 0x5e604b8a6c82d7 0x12020bdc45308c1 0x218428f4181876e 0xb9423285f90946) (w 0x21641bd4185822a 0x2ac062418b86ea 0x2544f7418d9252 0x15d430986510ca6)) (q (w 0x117a04ac9bf0b76 0x28140244191905a 0x10a423d4049851e 0x9d40024193884e) (w 0x1615e819b01b2 0x1884076805b0175 0x27e2d0809e80b7 0x3b62cc857b0bd9))) (q (q (w 0x255a092c1250a11 0x105427e41958aa6 0x6b621f89a4832f 0xeda05dc5990175) (w 0xed20d7c99b13b6 0x17c20d8cafd029e 0x6ce21184210cea 0x3420c7c945031d)) (q (w 0x2602064c6370192 0x13bc09d40d189c2 0x18dc4c4413b8b82 0x6de3288994836b) (w 0x19fc4fb822910e1 0xb7c05a41bb8c96 0x942028392837f 0x19ec3298070804b))))) (q (q (q (q (w 0x7d405a40718bd6 0x116406240b585b2 0x18dc270847911aa 0x15344ce82b68393) (w 0x18f42ba819b0a66 0x18f41d881a08397 0x73e22b861e8343 0x74631388f10fd9)) (q (w 0xa0c3aa88af0fdd 0x7561c086a683a7 0x3020a2c4490289 0x18cc07440c189ba) (w 0x3f632880fc81d3 0x6b2086c4830219 0x13bc0d941ad8af2 0x16e2cb805a8367))) (q (q (w 0x298a0c8c3810321 0x53c07a41d98c62 0x53e318818e81eb 0x1e3207dc0fb0649) (w 0x1e5401b855d11a6 0xc44451889f044a 0x20fc0e2898f107e 0x1f642ae87de831f)) (q (w 0x29600c80a483b7 0x12404786050a95 0x21a406c8305014a 0x4401083b1033a) (w 0x42a8800f00a2 0x21740004049857e 0x263c0c7828c80a3 0x9cc028862502e6)))) (q (q (q (w 0xafc00085510092 0x154008885c8093 0x29a008c0010092 0x26200cc0110032) (w 0x42c07482fb0222 0x1dcc05880890212 0x145c1318997003a 0x1e6442e8787105e)) (q (w 0x76000844f0036 0x198c3f087730fa5 0x7400c40498d0e 0x6a41ae83bb0126) (w 0x1243cc40198022 0x7622784610036 0x72024c01b0f31 0x19041a1401d8022))) (q (q (w 0x1cb405b89d70f06 0x27402e82630072 0x18ac01b8787012e 0x1e5c2ad8561089e) (w 0xeec00e87890002 0x164067401d8022 0x3c04688c28073 0x144c001819b0342)) (q (w 0x742a88037057a 0x16401540038002 0xe4001890711be 0x400d8011003a) (w 0x140b783468007 0x15400a80210142 0x6c00e82bd0006 0x3ac00c80010aa2)))))))) (q (q (q (q (q (w 0xe00d81d10002 0x1e404a89bd1031 0x42a880030a26 0x25540dc8182800b) (w 0xc2228551000a 0xe2c05d40058002 0x15444de83ea8023 0x57200ac5130002)) (q (w 0x16ec2f38549043a 0x542cc80110c02 0xc22280010aa2 0x178a002c0050a26) (w 0x3c41f585990b76 0x42a880050c7a 0x162898003088a 0x14008c6510261))) (q (q (w 0x12ec4e840058006 0x7744c78786802b 0x9642f6859b11d6 0x1e042af878500ea) (w 0x11142a880150f2a 0xc00280b909ba 0x6c3cc8001089e 0x6b447a83ea8033)) (q (w 0x6400180010aa2 0x12412c80b88033 0x4dc3c280190006 0x1604180050002) (w 0x1e2c00cc8e512a9 0x154400d87990d16 0x1400184450002 0x4406388928007)))) (q (q (q (w 0x19fa002c5510b76 0x7340d382a90556 0x8c32884dd038e 0x110c1c9800907d6) (w 0x1940b885ed0876 0x26ac06b82510b36 0x162a881d7000a 0x3b412c868b0fd5)) (q (w 0x35c40683eb0886 0x3d409c401d9356 0x1f92010c5bb0396 0x110c07682590d16) (w 0x742ae87f907d6 0x137401089ab01ae 0x119c039885f09ca 0x400180050036))) (q (q (w 0x1ecc05b813c803b 0x8600180010aba 0x76c01089a90f71 0x2412010c0030002) (w 0x840d889031352 0x119c26584e709ca 0x8600e80010006 0x1a0409c811b112d)) (q (w 0xae2dd8095137e 0x274a01bc43b0859 0x178c2f585990372 0x1e1c06788428073) (w 0x14bc25d815902e6 0x110c1f5839313b2 0x180430680370072 0x11c02082df0cf6))))) (q (q (w 0x69c0ee88970012 0xde34086750446 0x98c00d84bb03a5 0x1e640aa878a8073) (w 0x5640b9814104c6 0x194433d80870083 0x10ec22183eb0726 0x35c4d585510036)) (w 0x205400e802b03b6 0xc00280210d02 0x23c0090002 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,15101141079),(2,1085491218677604457),(3,220453289377796),(8,132506655138011),(9,8892199942722309013664),(10,8302034752697057943709),(11,74357830281905344559308966),(12,1085495069048963265),(13,2072663),(14,132506252140631),(15,846777897163235461),(16,132506252468311),(18,13423386765),(19,73753035317191153793925269),(20,139103456428220),(21,8892371097101140328553),(23,846777896022474804),(24,16846012620),(25,1966205),(27,22016522516795606802335495325294532486980347158583),(28,557139818910493475212194390052),(31,37056632180424777868648959363538632844),(32,5111736741756674957112213255299127),(35,8892402623948403040343),(37,1126035161672704199),(38,35667370430758769427669039),(39,1139542110183596189),(41,7969916788280344584325),(45,76473450461726244999856297),(49,8302034753247216533704),(51,1108018014383866015),(52,4058752127206894788649),(55,139103724904655),(56,74357830308927491811180713),(57,132506050814124),(59,16980123700),(61,1008928926910218396),(64,15435898981),(66,9335052405979573805214),(67,1112516666678870180),(79,8892375591354986004653),(81,8892344075504382976160),(83,12080873621),(85,139103120662711),(87,1139544861244244125),(90,12819341489),(96,139103322202328),(99,132506252427473),(100,1139536614236217537),(101,1139543211641315502),(102,75566055071188231870718099),(103,12080873493),(104,9335133491666540486862),(105,574473094674898860917516206212),(106,1139543210634698909),(107,126459139653737),(109,74356280566225577106915463),(111,2072790),(112,1139543211641413805),(115,1139543211305771167),(118,8892362082205639770281),(119,9039904516195933970589),(121,454896551404675113),(123,12819202207),(124,1139545961829769405),(125,4990067043237486935668854621454492),(126,123709756547255),(127,7084410015749225414812),(128,9335156015163040694444),(129,1040455223679312073),(130,120410953269398),(134,1013430876867518665),(135,463904850171043881),(137,463926290647785513),(138,55530840727572),(139,864796144030818462),(140,1139548161054449852),(142,137455128600766),(143,4990042282019735149658621567631559),(144,486445941273698377),(145,139103321989303),(146,68010268680583499658551447),(147,609136019573626447386241253544),(148,819740897712709653),(149,1035913683047718933),(150,131407143452876),(151,9076820523440800456902),(154,1966272),(157,139104395911375),(159,1035953271506542656),(160,1035937877538447412),(161,9224241334949502181530),(162,8892344075504718160017),(163,1139534415481471191),(164,1103503968993730758),(165,139103322169534),(166,604184865318429918686031954053),(167,3837386691972967055367),(173,50581561843732),(177,139104194666711),(180,35667149065323535231688772),(181,139104396026044),(188,218256615055366),(189,6174179347),(192,4990042282019698233650276585357446),(194,76468395468296325989638164),(197,7121289991448763343008),(198,76472749413374055232454790),(200,468429892758347812),(201,1076479072627450006),(202,508966138433806404),(203,2393581855892524322938950066495520),(213,137453853221047),(215,609136020754375712235035672776),(217,118761685917903),(218,1085489570416959660),(219,9076879074634405470414),(221,1139545962031333596),(223,105015240130715),(228,68010047315145517354434694),(231,76473634987712128990503090),(233,9298023790043533295652),(234,486445941139406921),(236,4058752127205888016406),(237,1035937877672665142),(252,14899724399),(256,72241029379841192283472006),(277,8892344075504718635209),(292,869295895300276369),(293,132504104681649),(335,34088551759894),(391,139100905914525),(415,106115690315806),(421,4353927054535982620742),(437,139104060407987),(454,1126035162947633327),(467,972895731106570441),(471,968384434159108228),(488,8560262142083443769477),(493,70125667467949770584162437),(542,123709689569481),(552,6510305348),(557,1966145),(569,139104060407996),(573,999917878962077846),(625,8449455565305607004329),(629,1139531116677685405),(662,1062977070777794724),(704,1049465172316979241),(710,126459138875433),(766,50581091942420),(807,8892402629995650343087),(825,9335115471767653818518),(826,15973728467),(832,15973728446),(843,134706147893431),(845,218254266122244),(846,869298093920936096),(848,222652312633348),(851,486445941139406916),(863,139104060145843),(864,32988906012701),(887,217707194990636),(889,222105241501740),(899,3350845),(950,8892402627798036652237),(953,32989040254996),(1034,12953575596),(1037,15101321420),(1038,531458844581601302),(1042,139102986404021),(1043,139102986444981),(1047,101709120978984),(1049,101716972797992),(1050,139104597409980),(1051,1139532765945405612),(1052,1013428127148458119),(1057,30240126828564),(1069,1139543210634739869),(1073,1139534415481462938),(1074,9335065933273479381197),(1075,4563820564),(1083,139100905971886),(1084,32989040255012),(1087,531458844581601318),(1088,75566866777478066511241399),(1093,4827785482278566801817606686490711),(1094,1026930679088717888),(1098,4706088535477877643381044008779910),(1099,16845750444),(1104,35667370430758767011749926),(1105,106115557138606),(1109,139104731644094),(1112,1085498367650930864),(1115,596759340850327303037004316812),(1117,1126023616330735799),(1120,8301904129064263073949),(1123,8892344072205848141984),(1124,8302021240249377882269),(1125,126457259827241),(1132,9076874545743393079471),(1136,1013428677844287638),(1137,60480052568102),(1138,132506654875825),(1139,10470203527),(1141,68724980097053),(1142,1108018014384013484),(1146,1085495067438293168),(1147,9261364533069014925476),(1151,76473634888614243275817118),(1157,391848905400557599),(1158,454896551270432809),(1159,373841655125557252),(1160,14831730756),(1161,37387422310420),(1165,1139543209829458101),(1166,139103120842942),(1172,139102650900639),(1173,3837386691973973729321),(1177,37480832969667857997201452),(1189,59380540940324),(1190,3726656676937343221764),(1191,7932964710997578661918),(1195,486445941273698372),(1201,132506655113406),(1202,1085494518957662409),(1211,139104395632813),(1226,9224480054319941140686),(1233,139104396026076),(1235,70124486732196270763475077),(1237,126457260343401),(1241,8892393620598513279152),(1242,55531511816212),(1244,132506050871471),(1247,137455128600798),(1248,132506252337342),(1249,1139540463197888669),(1256,8302034753246813757597),(1258,1139548160853319900),(1259,4501537032622733451317),(1260,1013430877135978650),(1263,594282856124500891624589729940),(1281,139104396042430),(1289,1139543210634780829),(1290,454892702778163205),(1298,139103322218702),(1310,1013428127752831126),(1313,999917878961578119),(1316,1035953270835454006),(1322,139103053660317),(1323,139101174472756),(1326,1966304),(1338,139103321907359),(1356,1013431426824650909),(1378,2064449),(1413,824256599887757462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18341c980410a5d 0x178c03885990c02 0x154400d8009008e 0xac0ed80d71356) (w 0x843408815003a 0x1060008003000a 0x17ac113825b00d5 0x74a023c43b085a)) (q (w 0x332024c2630036 0x50400780490072 0x26ac0ac817302ea 0xc1f581db01ae) (w 0x24444ec40498002 0xdf41c9814d037e 0x180430680490a5e 0x11c1f586510cf6))) (q (q (w 0xdc02083b90eda 0x1a0433a881501ee 0x26ac2a8844f08ce 0x8401581db01ae) (w 0x4001801d000a 0x1e842ae87a6806f 0x23ac48587bc8083 0x1fba023c44f0036)) (q (w 0x4020804711d6 0x41a023c44f0036 0x1864013852f004a 0xb7c25d80ef13b2) (w 0x2b14419402585b2 0x94023814109c6 0x232c4d585510036 0xfac00e81db01ae)))) (q (q (q (w 0x2054010802b0b82 0x170c0ee82d901ee 0x40018005006e 0x1840548106804b) (w 0x340238039028a 0x5cc0ba80490282 0xb7c16c802502b2 0x35c4d5881501ee)) (q (w 0x225c0ee801d03b6 0xdc2e083eb0b86 0xc00280210056 0x127c03140258002) (w 0x102013c00308ce 0x276425d88430136 0xe4c29485d9004e 0x5640b981750282))) (q (q (w 0x76c06b89ab0aa2 0xdc2e083eb003a 0x183c30686010056 0x84002802511da) (w 0x2252013c0010006 0xe4c01185db0012 0x183401380870a56 0x154401288ed0c02)) (q (w 0xac06b89ab003a 0xc00080050042 0x18a011c0370b86 0x84011844308ce) (w 0x26c42140258006 0x14b40ac81730282 0x9426084010082 0x35c0ed80230b32))))) (q (q (q (q (w 0x74010802b1356 0xc0008551000a 0x15a43c6401d8f2e 0x60008003003a) (w 0x18fc00680bf0301 0x8608f8148803b 0x732011c055134d 0xeac1ec402582ea)) (q (w 0x4541fd890e804f 0x49a015c38108ca 0x181c010403791b2 0xe602a83da8043) (w 0x1060ee88971101 0x11e1db848908f5 0x28f2012c0550049 0x110c0764049872e))) (q (q (w 0x1661f481b680a3 0x17604d82fd0ee5 0x62030c8a30f0d 0x69a00cc4450ae6) (w 0x225c17140638446 0x16ba032c1dd102a 0x26cc01280390046 0x48c15e82590afe)) (q (w 0x13840394023888a 0x15cc1d683d0804b 0x1ae264810c8073 0x22ec3408617006d) (w 0x8c31f834909c2 0x8e22284830072 0x23244638a990a15 0xfa4035403782a2)))) (q (q (q (w 0x33c144403987ca 0x1e643c3878105fa 0x27c20488b702b2 0x140c1f5825506de) (w 0x3f434080250146 0xdc01c834909c2 0x48c24180230572 0x95404f4023888a)) (q (w 0xe001878e806f 0x20e2011c7970046 0x116447040398186 0x120c01c800f017e) (w 0x1ae00087fa8073 0x1e3401180390005 0x6cc09281928047 0xe627080d102c6))) (q (q (w 0x180c0a4804b0041 0xfac21e80268043 0x12e31b8058804f 0x16623981010ce1) (w 0x180c1d384e11329 0x193c33e40718c0e 0x13c403340758b86 0xfa427481ae80cf)) (q (w 0x20e30188f680f3 0x1e1a043c16d0f0d 0x188c3c340898622 0x23e15f8786811b) (w 0x1e1a04ac27902f9 0x21dc3c3401f803e 0x2664bb8786812f 0x1e1a04fc0e70f0d)))))) (q (q (q (q (q (w 0x209c3c340a1904a 0x2a648d8786814b 0x1e1a053c279014d 0x9e40674085810a) (w 0x2de13c80fa8163 0x1e1a05cc27901fd 0x9243c340bb8196 0xe1c4338a14817f)) (q (w 0x33613186c08197 0x1bca067c81506ed 0x1af405e8335066e 0xfaa003c0070d42) (w 0x2dc04b40bd9162 0xe5429380c9106a 0x24521802707a6 0xe40a384e10392))) (q (q (w 0x344213843707ca 0x18dc2418071015e 0x9e0a581630452 0x28c21e81030095) (w 0x51201cc4e10a12 0x24aa025c4dd0976 0x19ea038c2a10bf6 0x28e31b865109d2)) (q (w 0x1c60c4863100e1 0x1c419481f900d1 0x61c05982a480d3 0x14612c805080e3) (w 0x164c18087070ebd 0x22ac05a85e4815f 0x84c10b887e8167 0x11406d40b58c5a)))) (q (q (q (w 0x2de21e8502808b 0xd643f80351039 0x58c0a5804f08e5 0x274065404f8986) (w 0x138406080b68197 0x12fc09640b78906 0x9e05b8163004e 0x111409d886507d5)) (q (w 0x120c2708147004e 0x2c2013c29701be 0xd42c3802b1386 0xca41c081950196) (w 0x24743ca87970f26 0x103c037813b0192 0x137c013878d0c5a 0x614066402b81be))) (q (q (w 0xd61c087810162 0x16a037c0270f19 0x1e543c9879700a2 0x15a42b2855d004e) (w 0x146037856d0f0a 0x1dca02dc4e1106d 0x11cc172806f8162 0x2de25f859d1426)) (q (w 0x180434e80170f29 0x19c42ef81dd0242 0x274406e85870052 0xd40a889c30632) (w 0x193407089d50f26 0xfac25c84db10c6 0x14401580270f1a 0x1ba00bc0b701be))))) (q (q (q (q (w 0x452014c2e50632 0x17e40a889df0126 0x1e4c1c080350a3e 0x11cc2c385a3006b) (w 0xa43c68017097e 0xd2037c051004e 0x11cc02c85870b4a 0x1bc1f584b90c9a)) (q (w 0x5c015878d0052 0x5e03b8051004e 0x20d2013c5570241 0x23452b80a5080e) (w 0xae0c481d88053 0x178a01ac3fd0bd1 0xeb4097405187fa 0x19ea02cc63512ca))) (q (q (w 0x1be325863709e2 0x1e3a03bc2550405 0x192c08c40018002 0x2962bf87848127) (w 0x1e205bc62d1039 0x120c01c40798c6e 0x3061a6838c8073 0x19a00ec4590039)) (q (w 0x18b443f40678c6e 0x8630080208193 0x2ba04ec09d1429 0x9443c240af83de) (w 0x3460b787848197 0x1e12043c0870f09 0x15ec3c240d984b2 0x3762ba878481b7)))) (q (q (q (w 0x1e1206fc2bd0f09 0x91c3c2408f811e 0x3a60e0878481cf 0x1e12075c1bd0f09) (w 0x1543c240ed82e2 0x3c60cc878480ab 0x1e1207ac1c50f09 0x71c3c240f78386)) (q (w 0x3fe0d481a281f7 0x252080c1a90349 0x3c400740958352 0x3b407d40f18fae) (w 0x3fc06e40ed8196 0x16ec30985470a9e 0x23c1b940ff937e 0x32c07381dc8207))) (q (q (w 0x36406d85ec81cf 0x3e2083c4430b32 0x1c400340f98c6e 0xff403a4007821e) (w 0x1674049866d012e 0x6ea038c08d0c96 0x12f427588ff01de 0x28a077c63709d2)) (q (w 0x1c404b83eb0b86 0x1e2a04bc13b0c6e 0x1e2084c16b01f2 0x2cc23940798912) (w 0x37405183eb0b3a 0x2ce09d86370b76 0x58404d84af0bf9 0x1e7405780f28217))))))) (q (q (q (q (q (q (w 0x4043d38b0b1296 0x19450182c70116 0x58403b881503ba 0x2be3d2800f012a) (w 0x11440b281691265 0xe0428781910d4e 0x2943d387a10c52 0x17a42f685bb0aa2)) (q (w 0x3043d280af01b2 0xa450983ed0c96 0x10241fe84a30d7e 0x82057c59d08e6) (w 0x861b986790912 0x1dc03e8157019d 0x29401080eb01d2 0x3642f485ed0b76))) (q (q (w 0x9ec003802a80fb 0xbe42fe87dd02be 0x1edc402862902b6 0x1fc057809b0216) (w 0x163445585b10946 0x205450181011616 0x25403b80650116 0x1afc23984090052)) (q (w 0x3c32580c10b3a 0x11cc1fe840900fa 0x4242ce8a130126 0x192c060806d01f2) (w 0x4ec3c589290c6e 0xa60158794800f 0xa43ce810b0fb9 0x16340538091015a)))) (q (q (q (w 0x2c4421882e8053 0x1dc0ac81570316 0x2942f6844700be 0x127c35f80790052) (w 0x38412a859f097a 0x6ac2d880a9068a 0x28c48e89bf036a 0x3e400383eb09d2)) (q (w 0x3c22c878b1252 0x1e084813b0c96 0x2b448e8329016d 0xa427880c48053) (w 0xa600d878f0016 0x11cc1fe840900f9 0x167407c8a13106a 0x17c089879280bf))) (q (q (w 0x1e543c580c100da 0x42409d86370c96 0x4ec27484f107d6 0x36406880fa80f3) (w 0x15602a80a5036a 0x6243ca407d8f16 0x18c023807d0192 0x4ec03c891d0652)) (q (w 0x304036805e808f 0x17e09d86370c96 0x1e3c0038029008d 0x1a4434686890036) (w 0x42c3ce40298f22 0x11e4948a1300be 0x13a41db818d0209 0x1e74085805480c7))))) (q (q (q (q (w 0x6d407084bd00c6 0x69c02383eb09d2 0xa43eb87dd0182 0x42409d86370c96) (w 0x6c3c780070016 0x1e44348868d0d12 0x13a40d5878a8053 0x14c2c040478c96)) (q (w 0x17b40ab803f08ee 0x10241258013056e 0x1afc0a1810107fa 0xd2402f80e508e6) (w 0x24a406080f90156 0xfac2ce80d50f16 0x18dc3258029008e 0x1c00581090276))) (q (q (w 0x1a34344801b0f1e 0x212003c7910d22 0xfac27481cf036a 0x27c046809900e2) (w 0x4ec31b8515000e 0x1a4400d878f0212 0x39c05e40078f22 0x3543cf810b01ba)) (q (w 0x1c450185bb06a2 0x11cc06e80508017 0x16743cf80b90216 0x2cc172890c8027) (w 0x98c00984c510b6 0x1fa400581170fae 0x28c0378a030276 0x2e31b80710b76)))) (q (q (q (w 0x3e4472803508e5 0x28c1f5859d0016 0x4ec003800b8b76 0x1a4400d878f0212) (w 0x4ec00540078f22 0x29407580208017 0x95404a85e90bda 0xff4204806500ee)) (q (w 0x24c23986bf01ca 0xf9c2ce80711426 0x192c06089290212 0x26d2009c0f90c6e) (w 0xebc1a587f50256 0xa8c0568105072e 0x8604082630c5a 0x59c4a684d3032d))) (q (q (w 0x4cc28786290bfa 0xcfc094879d0053 0x340108a490fbe 0x6ac005802d0012) (w 0xca405185b10c96 0x12f4251891d0152 0x1e4c27481b501c2 0x3409d801307d6)) (q (w 0x424003800b0012 0x1e44348801b0f1e 0x1e7c52a86728027 0x30c4a585870216) (w 0x860b081130fae 0x3c4061882f0565 0x2400686370fae 0x164c4468956806b)))))) (q (q (q (q (q (w 0xfac03a83ed087e 0x1e7c3ad80ef061e 0x1dcc066816502f2 0xb9401a829710f2) (w 0x18dc325847306d6 0x1fac09f8021005a 0x8609d87e90016 0x1cc47f82df0941)) (q (w 0xfac22b84e9123a 0x842cf859d00ce 0x8609d86370c96 0x247403982dd11fd) (w 0x19c1f5807b039e 0x18dc2cf859d0cd2 0x2d402640358276 0x5ec175869b0dde))) (q (q (w 0x210c04e816502b6 0x26c287862904c6 0xfc014894e807f 0x128c52a879f0136) (w 0x1fac09f802d0042 0x4ec08487e90016 0x20d452a80348043 0x8404680970142)) (q (w 0x1c00585150026 0x6c3c7813b0212 0x1e44344868d0d22 0x1e3c886890f32) (w 0x6d401d859b01a5 0xebc1f584e9020a 0x17642eb800d0012 0x1e0038a5c8013)))) (q (q (q (w 0x1e4a005c1891141 0x2b424083970696 0x1e543148789016e 0x3606b801b0f1e) (w 0xdf41f580c70819 0xb940fe88631226 0x13c23980b101c6 0x29d41a8801d0b3e)) (q (w 0x52c194800d00e6 0x2ec30389a30b62 0x18dc0dd81630b86 0x2894115864b137e) (w 0x1e3c003813b09c2 0x1e22006c45b0036 0x1c09a8349002e 0x1c00d878f0296))) (q (q (w 0x1e2c070805a8027 0x1e3c009813b144a 0x36003800d0036 0x36c2cd80cb0bd9) (w 0x1e2c0068ac48027 0x360068798802f 0x4003401b8066 0x1a405680488043)) (q (w 0x54c05f40298056 0x5dc1c880828057 0x5a4487402d8b4e 0x143c04e89d7029e) (w 0x1e4c31482630702 0x41c019c7950f12 0x190432883eb07da 0x5c27086370cfe))))) (q (q (q (q (w 0x4003801b1382 0x206c0da4035800e 0x1574002810700d6 0x5c003803501ae) (w 0x1e4a01ac78d0036 0xe5c01e834b01da 0x41410085dd0b62 0x138402580150146)) (q (w 0x1e4c2c38026802b 0x10ec2e080130bd2 0x2b43c0801507d6 0x3240bf82a300ba) (w 0x1e543c4862904c6 0x14194800d01b2 0x5c00d8035102a 0x195c0ea4013800e))) (q (q (w 0x41c01987930cb2 0x14006801307da 0x6c00b8035102a 0x16010878d000e) (w 0x13844e080310cfd 0x1854014400d8c6e 0x1a042d886370cfe 0xca4009c00709c2)) (q (w 0x1e243ca810f002b 0x1c00080051196 0x26e40308102800b 0x3dc00f8056804f) (w 0x230401788e7034e 0xd3404380890056 0x6c06c8007102a 0x9c0028017011e)))) (q (q (q (w 0x5c002801b01b2 0x28f2002c00709c2 0xe5c2d880ad0cea 0x624034800b053e) (w 0x7e3ca800b89c2 0x4e46580130f29 0x18b40098329003d 0x1c00288cb0f12)) (q (w 0x2002c0070002 0x6c002896309c2 0x10c51e4013800e 0x19d431a80ff0a9e) (w 0x13844df86130b76 0x110c2d085e8803f 0x7c1d983eb004f 0x20541a682550042))) (q (q (w 0x1c00880170026 0x1600d80050b76 0x5fc3ca88e30f25 0x1a0430b85b1055e) (w 0x18e406f84e11176 0xd244e083eb020e 0x1c00280fd0036 0x460038001002e)) (q (w 0x3c06180451479 0x16842f68581005a 0x7430a8617004a 0x110c31c84e11176) (w 0x3f41a489c107d6 0x5c00280110002 0x2007c01b000e 0x140078255004a)))))))) (q (q (q (w 0x3e003801b002e 0x9c020819f1115 0x185430b878f11ca 0x1a5c26584e10c26) (w 0x3c2dd8963023a 0xd2407e89c107d6 0x6c00b8007000a 0x1401c8000800b)) (q (w 0xdb407a4001800e 0x7ec004800d034e 0x6427081b5006e 0x17ac2e188f51366) (w 0xc052844501b2 0xeec00d85cf0046 0x1c00b8001000a 0x1c00a800a8003))) (q (w 0x1e243ca855f0c5a 0x8c24184e100b2 0x141dd801b0b9e 0xc00b8001000e) (w 0x5000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h44 h63 h64 h76 h106 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4137,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R u121 Z2930 121)⟩,⟨(R u1 Z408 1),Z1305,Z2222,(R (R u127 Z3261 127) u128 128)⟩,⟨Z700,Z1524,Z2474,Z3560⟩,⟨Z941,(R u42 Z1726 42),(R Z2697 u124 124),(R (R Z3918 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),(R u101 Z1985 101),(R u121 Z2977 121)⟩,⟨Z491,(R (R Z1363 u28 28) u155 155),Z2325,Z3325⟩,⟨Z752,Z1546,(R (R Z2563 u58 58) u178 178),Z3647⟩,⟨Z982,Z1782,Z2795,Z3949⟩⟩,⟨⟨(R u65 Z126 65),Z1201,Z2050,Z3105⟩,⟨Z556,(R (R Z1444 u76 76) u124 124),Z2370,Z3441⟩,⟨(R Z802 u12 12),Z1580,(R Z2616 u179 179),Z3746⟩,⟨Z1035,Z1822,(R u127 Z2840 127),Z4025⟩⟩,⟨⟨(R Z296 u69 69),Z1235,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u64 Z3173 64)⟩,⟨Z660,(R u85 Z1493 85),(R u127 Z2414 127),Z3500⟩,⟨Z898,(R u64 Z1621 64),(R u60 Z2658 60),Z3820⟩,⟨(R u21 Z1077 21),(R u37 Z1879 37),Z2901,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u101 Z1940 101),(R u121 Z2934 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2275 u76 76) u106 106) u124 124),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z723,Z1530,(R Z2486 u128 128),Z3609⟩,⟨Z945,(R Z1735 u33 33),Z2764,(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R u101 Z1998 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z509 u76 76) u106 106),Z1372,(R u42 Z2336 42),Z3351⟩,⟨Z773,Z1553,Z2588,Z3663⟩,⟨Z989,Z1797,Z2799,Z3957⟩⟩,⟨⟨Z141,Z1216,Z2057,(R (R Z3129 u53 53) u63 63)⟩,⟨Z619,(R u21 Z1449 21),(R Z2380 u106 106),Z3469⟩,⟨Z811,(R u127 Z1586 127),Z2642,Z3754⟩,⟨Z1039,(R (R Z1843 u44 44) u164 164),(R u127 Z2850 127),Z4035⟩⟩,⟨⟨(R Z326 u5 5),(R u57 Z1248 57),Z2188,Z3201⟩,⟨Z671,Z1503,(R u127 Z2420 127),Z3506⟩,⟨(R Z906 u17 17),Z1633,(R u60 Z2664 60),Z3825⟩,⟨(R u21 Z1082 21),(R u101 Z1895 101),(R Z2909 u128 128),Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1141 21),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨Z455,Z1338,(R u37 Z2285 37),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z740,Z1537,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3632⟩,⟨(R Z959 u17 17),Z1757,(R Z2776 u53 53),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z92 1),Z1187,Z2032,(R u57 Z3014 57)⟩,⟨Z528,Z1390,(R u42 Z2346 42),Z3384⟩,⟨Z780,Z1559,Z2592,Z3670⟩,⟨(R (R Z1011 u28 28) u148 148),Z1801,Z2806,Z3966⟩⟩,⟨⟨Z177,Z1221,(R u57 (R u42 Z2070 42) 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z642 u5 5),(R u21 Z1462 21),Z2389,Z3475⟩,⟨Z819,(R u127 Z1592 127),Z2647,Z3767⟩,⟨(R u21 Z1046 21),Z1865,(R u64 Z2874 64),Z4043⟩⟩,⟨⟨Z360,(R u121 Z1268 121),(R (R Z2194 u44 44) u171 171),(R Z3207 u128 128)⟩,⟨Z683,Z1511,(R u127 Z2427 127),Z3522⟩,⟨Z922,Z1649,Z2676,Z3870⟩,⟨(R Z1102 u150 150),(R u37 Z1907 37),(R u57 Z2921 57),Z4105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1145 21),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨(R u42 Z477 42),Z1353,(R u37 Z2296 37),Z3319⟩,⟨Z744,Z1542,Z2547,Z3641⟩,⟨Z970,Z1770,Z2791,(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z104 1),Z1194,Z2043,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z532,Z1421,Z2358,Z3417⟩,⟨Z791,(R Z1575 u63 63),Z2606,Z3694⟩,⟨Z1016,(R Z1815 u97 97),(R (R Z2832 u53 53) u63 63),Z3974⟩⟩,⟨⟨Z261,Z1226,(R u121 Z2106 121),(R u64 Z3161 64)⟩,⟨Z648,(R u85 Z1475 85),(R Z2406 u63 63),Z3493⟩,⟨Z883,(R u127 Z1599 127),Z2651,Z3810⟩,⟨(R u85 Z1062 85),Z1869,Z2888,Z4053⟩⟩,⟨⟨(R Z376 u136 136),Z1288,Z2217,(R u127 Z3257 127)⟩,⟨Z689,Z1517,(R u64 Z2438 64),Z3546⟩,⟨Z929,(R Z1657 u128 128),Z2685,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),(R u37 Z1912 37),(R u57 Z2926 57),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4139,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨(R u1 Z414 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2254,(R (R u127 Z3262 127) u128 128)⟩,⟨Z718,Z1526,(R Z2482 u128 128),Z3598⟩,⟨Z942,(R u42 Z1727 42),(R Z2698 u124 124),(R (R Z3919 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R u101 Z1987 101),(R u121 Z2979 121)⟩,⟨Z502,(R (R Z1364 u28 28) u155 155),Z2329,Z3326⟩,⟨Z753,Z1547,(R (R Z2565 u58 58) u178 178),Z3649⟩,⟨(R Z983 u81 81),Z1785,Z2796,Z3952⟩⟩,⟨⟨(R u65 Z128 65),Z1206,Z2051,(R u57 Z3111 57)⟩,⟨Z558,(R (R Z1445 u76 76) u124 124),Z2371,Z3445⟩,⟨(R Z803 u12 12),Z1582,(R Z2618 u179 179),Z3747⟩,⟨Z1036,Z1825,(R u127 Z2841 127),Z4026⟩⟩,⟨⟨Z308,(R u57 Z1239 57),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u64 Z3174 64)⟩,⟨(R Z665 u69 69),Z1496,Z2415,Z3501⟩,⟨Z899,(R u64 Z1622 64),Z2660,Z3821⟩,⟨(R u21 Z1078 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2906 u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4150,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨(R u65 Z443 65),Z1335,Z2276,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z731,Z1532,(R Z2487 u128 128),Z3610⟩,⟨Z946,Z1750,Z2766,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),(R u101 Z1999 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z511 u76 76) u106 106),Z1376,(R u42 Z2340 42),Z3352⟩,⟨Z775,Z1554,Z2589,Z3665⟩,⟨Z990,Z1798,(R Z2802 u117 117),Z3959⟩⟩,⟨⟨Z151,Z1217,Z2060,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z621,(R u21 Z1452 21),Z2382,Z3470⟩,⟨Z812,Z1587,Z2644,Z3756⟩,⟨Z1040,(R (R Z1844 u44 44) u164 164),(R u127 Z2852 127),Z4038⟩⟩,⟨⟨(R Z347 u69 69),(R u57 Z1251 57),(R (R Z2191 u44 44) u171 171),Z3204⟩,⟨Z677,Z1506,Z2421,Z3517⟩,⟨(R Z908 u17 17),Z1637,(R u60 Z2665 60),Z3854⟩,⟨(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2910 u128 128),Z4072⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1142 21),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨Z459,Z1339,(R u37 Z2287 37),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z741,Z1539,(R u121 Z2516 121),Z3635⟩,⟨(R Z962 u17 17),(R (R Z1760 u97 97) u106 106),(R Z2777 u53 53),(R (R Z3932 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z101 1),Z1188,Z2034,(R u57 Z3015 57)⟩,⟨Z529,Z1391,(R u42 Z2347 42),Z3385⟩,⟨Z781,Z1561,Z2593,Z3689⟩,⟨(R (R Z1013 u28 28) u148 148),Z1808,Z2813,Z3969⟩⟩,⟨⟨Z180,Z1222,(R u57 (R u42 Z2074 42) 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z643 u5 5),(R u21 Z1464 21),Z2391,Z3488⟩,⟨Z823,(R u127 Z1595 127),Z2648,Z3769⟩,⟨(R u21 Z1050 21),Z1866,Z2875,Z4046⟩⟩,⟨⟨Z370,(R u121 Z1271 121),(R (R Z2195 u44 44) u171 171),(R Z3208 u128 128)⟩,⟨Z684,Z1512,(R u127 Z2428 127),Z3524⟩,⟨Z924,(R Z1654 u128 128),Z2679,Z3871⟩,⟨(R u85 Z1103 85),(R u37 Z1908 37),(R u57 Z2922 57),Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1154 u151 151),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨(R u42 Z478 42),Z1355,(R Z2299 u173 173),Z3321⟩,⟨(R Z745 u143 143),Z1543,Z2551,Z3642⟩,⟨Z971,Z1771,Z2792,Z3940⟩⟩,⟨⟨(R u65 Z116 65),Z1195,Z2045,(R u121 Z3039 121)⟩,⟨(R Z533 u12 12),Z1422,Z2359,Z3418⟩,⟨Z792,(R Z1576 u63 63),Z2610,Z3696⟩,⟨Z1029,Z1818,(R u127 Z2837 127),Z3977⟩⟩,⟨⟨(R Z270 u5 5),Z1227,(R u121 Z2109 121),(R u64 Z3162 64)⟩,⟨Z651,(R u85 Z1481 85),Z2409,Z3495⟩,⟨Z894,Z1600,(R u60 Z2652 60),Z3813⟩,⟨(R u85 Z1066 85),Z1870,Z2889,Z4056⟩⟩,⟨⟨(R Z377 u136 136),Z1293,Z2218,(R (R u127 Z3258 127) u128 128)⟩,⟨Z690,Z1518,(R u64 Z2451 64),Z3547⟩,⟨(R Z930 u81 81),(R Z1658 u128 128),Z2686,Z3903⟩,⟨(R u85 Z1109 85),(R u37 Z1913 37),(R u57 Z2927 57),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨(R u1 Z417 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2272 u76 76) u106 106) u124 124),(R u127 Z3263 127)⟩,⟨Z720,Z1527,(R Z2484 u128 128),Z3601⟩,⟨Z943,(R u42 Z1729 42),(R Z2699 u124 124),(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨(R (R Z507 u76 76) u106 106),(R (R Z1365 u28 28) u155 155),(R u42 Z2330 42),Z3327⟩,⟨Z756,Z1549,(R (R Z2567 u58 58) u178 178),Z3651⟩,⟨(R Z985 u81 81),(R Z1788 u33 33),Z2797,Z3953⟩⟩,⟨⟨(R u65 Z129 65),Z1213,Z2054,(R u57 Z3112 57)⟩,⟨(R Z559 u76 76),(R (R Z1446 u76 76) u124 124),Z2375,Z3446⟩,⟨Z806,(R u127 Z1583 127),(R Z2619 u179 179),Z3749⟩,⟨Z1037,(R (R Z1839 u44 44) u164 164),Z2842,Z4027⟩⟩,⟨⟨Z317,(R u57 Z1242 57),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3178⟩,⟨(R Z666 u69 69),Z1500,(R u127 Z2416 127),Z3503⟩,⟨Z901,(R u64 Z1626 64),(R u60 Z2661 60),Z3822⟩,⟨(R u21 Z1080 21),(R u101 Z1889 101),(R Z2907 u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z1957,(R u121 Z2936 121)⟩,⟨(R u65 Z446 65),Z1336,(R u37 Z2278 37),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z734,Z1533,Z2488,Z3612⟩,⟨Z954,Z1751,Z2770,(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨Z88,Z1180,Z2009,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z512,Z1388,(R u42 Z2341 42),Z3372⟩,⟨Z777,Z1556,Z2590,Z3666⟩,⟨Z992,Z1799,(R Z2803 u117 117),Z3964⟩⟩,⟨⟨Z160,Z1218,Z2064,(R u121 Z3137 121)⟩,⟨Z622,(R u21 Z1456 21),Z2383,Z3471⟩,⟨Z813,(R u127 Z1588 127),Z2645,Z3757⟩,⟨Z1041,Z1845,(R Z2855 u117 117),Z4041⟩⟩,⟨⟨(R Z352 u69 69),(R Z1256 u17 17),(R (R Z2192 u44 44) u171 171),(R Z3205 u128 128)⟩,⟨Z678,Z1507,(R u127 Z2424 127),Z3519⟩,⟨Z920,Z1638,(R u60 Z2667 60),Z3866⟩,⟨(R u21 Z1084 21),Z1905,(R Z2911 u128 128),Z4075⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1143 21),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨(R u42 Z466 42),Z1340,(R u37 Z2290 37),Z3317⟩,⟨Z742,Z1540,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3637⟩,⟨Z967,(R (R Z1763 u97 97) u106 106),(R Z2778 u53 53),(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z102 1),Z1189,Z2035,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z530,Z1392,(R u42 Z2348 42),Z3412⟩,⟨Z785,Z1565,Z2594,Z3690⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1813 u97 97),(R (R Z2827 u53 53) u63 63),Z3972⟩⟩,⟨⟨Z183,Z1223,(R u57 Z2080 57),Z3158⟩,⟨(R Z644 u5 5),(R u21 Z1467 21),Z2395,Z3489⟩,⟨(R Z824 u76 76),(R u127 Z1597 127),(R u60 Z2649 60),Z3773⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1867,(R Z2882 u184 184),Z4048⟩⟩,⟨⟨Z372,(R u121 Z1274 121),Z2203,(R Z3210 u128 128)⟩,⟨Z687,Z1513,Z2430,Z3525⟩,⟨Z925,(R Z1655 u128 128),Z2680,Z3872⟩,⟨(R u85 Z1104 85),(R u37 Z1910 37),(R u57 Z2923 57),Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1156 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨(R u42 Z479 42),Z1358,(R u101 Z2304 101),Z3322⟩,⟨(R Z748 u143 143),Z1544,Z2560,Z3644⟩,⟨Z972,Z1773,Z2793,Z3945⟩⟩,⟨⟨(R u65 Z118 65),Z1199,Z2048,(R u121 Z3040 121)⟩,⟨(R Z534 u12 12),Z1425,Z2365,Z3427⟩,⟨(R Z798 u12 12),(R Z1577 u63 63),Z2613,Z3742⟩,⟨Z1030,Z1819,Z2838,Z3979⟩⟩,⟨⟨(R Z272 u5 5),Z1228,(R u42 Z2135 42),Z3166⟩,⟨Z654,(R u85 Z1484 85),(R u127 Z2411 127),Z3496⟩,⟨Z896,Z1606,(R u60 Z2655 60),Z3816⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1873 37),Z2891,Z4057⟩⟩,⟨⟨Z402,Z1294,Z2219,(R (R u127 Z3259 127) u128 128)⟩,⟨(R Z692 u142 142),Z1519,(R (R Z2457 u44 44) u176 176),Z3548⟩,⟨(R Z933 u81 81),Z1712,Z2689,Z3910⟩,⟨(R u85 Z1110 85),(R u101 Z1933 101),(R u57 Z2928 57),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4144,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R u121 Z2933 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2273 u76 76) u106 106) u124 124),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z722,Z1529,(R Z2485 u128 128),Z3604⟩,⟨Z944,(R u42 Z1732 42),Z2753,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),(R u101 Z1996 101),Z2999⟩,⟨(R (R Z508 u76 76) u106 106),(R (R Z1366 u28 28) u155 155),(R u42 Z2335 42),Z3328⟩,⟨Z757,Z1552,Z2579,Z3661⟩,⟨(R Z988 u81 81),Z1796,Z2798,Z3954⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2056,(R u57 Z3124 57)⟩,⟨(R Z560 u76 76),Z1447,(R Z2377 u106 106),Z3449⟩,⟨Z807,Z1584,Z2641,Z3752⟩,⟨Z1038,(R (R Z1842 u44 44) u164 164),(R u127 Z2849 127),Z4034⟩⟩,⟨⟨(R Z323 u5 5),(R u57 Z1245 57),Z2170,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z670 u69 69),Z1501,(R u127 Z2418 127),Z3505⟩,⟨Z903,(R (R Z1627 u28 28) u160 160),(R u60 Z2662 60),Z3823⟩,⟨(R u21 Z1081 21),(R u101 Z1891 101),Z2908,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1140 21),Z1958,(R u121 Z2937 121)⟩,⟨(R u65 Z450 65),Z1337,(R u37 Z2284 37),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z736,Z1536,(R u57 Z2490 57),Z3613⟩,⟨Z956,Z1754,Z2771,(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z90 1),Z1182,Z2011,(R u57 Z3013 57)⟩,⟨Z525,Z1389,(R u42 Z2342 42),Z3375⟩,⟨Z779,Z1558,Z2591,Z3668⟩,⟨Z1001,Z1800,(R Z2804 u117 117),Z3965⟩⟩,⟨⟨(R Z163 u12 12),Z1219,(R u57 (R u42 Z2067 42) 57),(R u121 Z3138 121)⟩,⟨(R Z640 u5 5),(R u21 Z1461 21),Z2387,Z3473⟩,⟨Z818,(R u127 Z1589 127),Z2646,Z3765⟩,⟨(R u21 Z1044 21),Z1850,Z2859,Z4042⟩⟩,⟨⟨Z353,(R u121 Z1265 121),(R (R Z2193 u44 44) u171 171),(R Z3206 u128 128)⟩,⟨Z681,Z1510,(R u127 Z2425 127),Z3521⟩,⟨Z921,Z1644,Z2674,Z3868⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),(R u57 Z2919 57),Z4077⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1144 21),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨(R u42 Z469 42),Z1341,(R u37 Z2291 37),Z3318⟩,⟨Z743,Z1541,Z2541,Z3639⟩,⟨Z969,Z1765,Z2790,(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z103 1),Z1193,Z2042,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z531,Z1393,Z2353,Z3415⟩,⟨Z786,Z1570,Z2604,Z3691⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1814 u97 97),(R (R Z2830 u53 53) u63 63),Z3973⟩⟩,⟨⟨(R Z189 u76 76),Z1224,(R u121 Z2102 121),(R u64 Z3160 64)⟩,⟨Z647,(R Z1470 u157 157),Z2400,Z3491⟩,⟨(R Z825 u76 76),(R u127 Z1598 127),Z2650,Z3774⟩,⟨(R u85 Z1060 85),Z1868,Z2886,Z4050⟩⟩,⟨⟨(R Z375 u136 136),(R u121 Z1277 121),Z2214,(R u127 Z3255 127)⟩,⟨Z688,Z1514,Z2435,Z3545⟩,⟨Z928,(R Z1656 u128 128),Z2683,Z3892⟩,⟨(R u85 Z1106 85),(R u37 Z1911 37),(R u57 Z2925 57),Z4110⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1157 85),(R u37 Z1973 37),(R u121 Z2945 121)⟩,⟨(R Z480 u12 12),(R (R Z1362 u28 28) u155 155),(R u101 Z2311 101),Z3323⟩,⟨Z751,Z1545,(R (R Z2562 u58 58) u178 178),Z3645⟩,⟨Z980,Z1774,Z2794,Z3946⟩⟩,⟨⟨(R u65 Z125 65),Z1200,Z2049,(R u121 Z3041 121)⟩,⟨Z554,Z1431,Z2369,Z3428⟩,⟨(R Z800 u12 12),(R Z1578 u63 63),(R Z2615 u179 179),Z3745⟩,⟨Z1032,Z1821,Z2839,Z4022⟩⟩,⟨⟨(R Z295 u69 69),Z1231,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3168⟩,⟨Z657,(R u85 Z1487 85),Z2413,Z3498⟩,⟨Z897,(R u64 Z1615 64),(R u60 Z2656 60),Z3817⟩,⟨Z1076,(R u37 Z1875 37),Z2897,Z4058⟩⟩,⟨⟨Z406,Z1296,Z2221,(R (R u127 Z3260 127) u128 128)⟩,⟨(R Z695 u142 142),Z1520,Z2468,Z3559⟩,⟨Z936,(R u42 Z1723 42),Z2692,Z3911⟩,⟨(R u85 Z1111 85),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
