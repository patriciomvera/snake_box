import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2755731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 99135754527527676485877828) (lf 57731273269289)) (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 12396576851988690042896) (lf 1712305)) (node (node (lf 117108525670533) (lf 12885426211) (lf 117108525670533) (lf 117108525670533)) (lf 4362412057) (lf 119311441764553) (lf 14020088513050675216444)) (node (node (lf 12819095707) (lf 15435874371) (lf 12819095707) (lf 12819095707)) (lf 9371810785588751483038) (lf 53332690034719) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (lf 7046766601) (lf 1679555) (lf 136904835899593)) (node (node (lf 96217938927759) (lf 13087473688) (lf 96217938927759) (lf 96217938927759)) (lf 106114751783081) (lf 5839151123) (lf 2007251)) (node (node (lf 1302675) (lf 109962437656616) (lf 1302675) (lf 1302675)) (lf 68723570860085) (lf 123709622395033) (lf 17114833145)) (node (node (lf 53328528777233) (lf 13422649416) (lf 53328528777233) (lf 53328528777233)) (lf 1614019) (lf 9371954918371161129118) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (lf 876591) (lf 6241755149) (lf 68726792429645)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 102762974726246480931749908) (lf 16980582645)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 9224371956933029675162) (lf 1843393)) (node (node (lf 123705863938201) (lf 126458199326806) (lf 123705863938201) (lf 123705863938201)) (lf 125907571875973) (lf 107598678076773038304280644) (lf 3440961))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (lf 7315365933) (lf 7449862223) (lf 17114718439)) (node (node (lf 46732801187861) (lf 98966650126366) (lf 46732801187861) (lf 46732801187861)) (lf 93091568025196665124454420) (lf 12618104422856248672326) (lf 2056315)) (node (node (lf 121506840682637) (lf 126456722931776) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956063) (lf 68725718491165) (lf 3178761)) (node (node (lf 55528894341157) (lf 16644866148) (lf 55528894341157) (lf 55528894341157)) (lf 118211393167559) (lf 61029942616135) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 11745435815) (lf 99135754527527676485861384) (lf 136904835916005)) (node (node (lf 95117487743109) (lf 123154966773776) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 14027448465) (lf 958547)) (node (node (lf 7822122132367603810436) (lf 14362001443) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094124059) (lf 136904298930391) (lf 16980598973)) (node (node (lf 18144022470681) (lf 1925315) (lf 18144022470681) (lf 18144022470681)) (lf 4362592305) (lf 69825498701903) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 1794255) (lf 16712016041)) (node (node (lf 44531361898505) (lf 123155503644696) (lf 44531361898505) (lf 44531361898505)) (lf 12953460911) (lf 14698602707) (lf 2056371)) (node (node (lf 1761415) (lf 125355600674856) (lf 1761415) (lf 1761415)) (lf 68723839311925) (lf 8265118743802991411352) (lf 17114800353)) (node (node (lf 53330676293657) (lf 139651399532616) (lf 53330676293657) (lf 53330676293657)) (lf 1613893) (lf 12986944728738600517664) (lf 3391797))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 14832771277) (lf 16980484325)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (lf 1482931) (lf 9003002018649834406084) (lf 16980549861)) (node (node (lf 32437673615379) (lf 12080472116) (lf 32437673615379) (lf 32437673615379)) (lf 103915996946589) (lf 53332555816989) (lf 3219847)) (node (node (lf 123705863905425) (lf 138552827412566) (lf 123705863905425) (lf 123705863905425)) (lf 7822338331541218279556) (lf 128108474425509) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 14027448463) (lf 16040714415)) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (lf 1098981675319574692) (lf 1777753) (lf 8523833435)) (node (node (lf 8117288054694580748428) (lf 138551351017536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575611) (lf 123709890978005) (lf 3457297)) (node (node (lf 95119098552453) (lf 15772467302) (lf 95119098552453) (lf 95119098552453)) (lf 127007083520135) (lf 108203214782563297027211302) (lf 3178833)))) (node (node (node (node (lf 106662426886276) (lf 3211615) (lf 106662426886276) (lf 106662426886276)) (lf 15503532199) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 918828891648401540) (lf 139647641436176) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 15101206729) (lf 1007715)) (node (node (lf 1253523) (lf 1925155) (lf 1253523) (lf 1253523)) (lf 12685107355) (lf 136903762043033) (lf 14093884496544902529118)) (node (node (lf 35736342749209) (lf 16913031292) (lf 35736342749209) (lf 35736342749209)) (lf 106115557105825) (lf 52232909938719) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (lf 128104984289445) (lf 1053962173398220994) (lf 909419)) (node (node (lf 44533509398541) (lf 15771828248) (lf 44533509398541) (lf 44533509398541)) (lf 11879686313) (lf 51133264076883) (lf 1126034062429536434)) (node (node (lf 10330573015638421438472) (lf 16644374568) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723570810909) (lf 6376104027) (lf 2072825)) (node (node (lf 106113677910173) (lf 126458065109076) (lf 106113677910173) (lf 106113677910173)) (lf 55530236715013) (lf 15101304993) (lf 3227961))) (node (node (node (lf 40133852274697) (lf 3506547) (lf 40133852274697) (lf 40133852274697)) (lf 1925307) (lf 13758931085) (lf 139104127590573)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 9003002017000365523092) (lf 16443547829)) (node (node (lf 120407194837147) (lf 139650057355316) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401697964) (lf 68725987057749) (lf 3293443)) (node (node (lf 8265006124671624741008) (lf 15033262176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 47834058006599) (lf 130307497435301) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (lf 15906349229) (lf 16040714383) (lf 1958125)) (node (node (lf 117110136283283) (lf 126454441230366) (lf 117110136283283) (lf 117110136283283)) (lf 1098981675319459988) (lf 53332287348809) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 14227767363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114341567) (lf 123709890928797) (lf 3522841)) (node (node (lf 125905424130181) (lf 2031723) (lf 125905424130181) (lf 125905424130181)) (lf 8486430125394151096454) (lf 1071984270166999238) (lf 3391829)))) (node (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (lf 15503515783) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 25840603766799) (lf 92369177608216) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622097) (lf 5839167571) (lf 679987)) (node (node (lf 14429708441) (lf 98967321215016) (lf 14429708441) (lf 14429708441)) (lf 9224227824150620029082) (lf 136903762026697) (lf 14093884494345342271550)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 565315) (lf 105785658223678075989245982) (lf 3309867))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 5436448781) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 86871887822876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751733905) (lf 102762974726248130400632900) (lf 8389566517)) (node (node (lf 10805780617) (lf 12080144436) (lf 10805780617) (lf 10805780617)) (lf 106115557187741) (lf 14832853203) (lf 2072769)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (lf 117111747322053) (lf 1053968771944571074) (lf 3309887))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (lf 3288702989) (lf 7449747535) (lf 69826438291503)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 12617996333166656897094) (lf 7986798679)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (lf 9298023808193998979228) (lf 68725987057693) (lf 3449251)) (node (node (lf 811043) (lf 139653010145376) (lf 811043) (lf 811043)) (lf 56629748359175) (lf 8707908163813707907236) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 86871082516496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 44535523123217) (lf 1941713)) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (lf 12752142502) (lf 53332287332377) (lf 2072701)) (node (node (lf 10551960982613844549646) (lf 15033172035) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 140200551866527) (lf 9298167940976811278492) (lf 3391773)) (node (node (lf 810742502202318980) (lf 17046683755) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120453701) (lf 1071983720075411622) (lf 3539285))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490135) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 99135164195684672269221896) (lf 57731139051561)) (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (lf 7449600047) (lf 14027448521) (lf 1071986469257216176)) (node (node (lf 117110136348821) (lf 1597475) (lf 117110136348821) (lf 117110136348821)) (lf 171527303921688) (lf 136903762043093) (lf 14020088513050138345532)) (node (node (lf 14966579355) (lf 15436636262) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 53332690001999) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 89464347790445215167578120) (lf 1794253) (lf 136904835899561)) (node (node (lf 113810124972175) (lf 109961363914776) (lf 113810124972175) (lf 113810124972175)) (lf 97318524493969) (lf 14430150867) (lf 2007219)) (node (node (lf 1761427) (lf 116559507521576) (lf 1761427) (lf 1761427)) (lf 68723570860061) (lf 136904298930329) (lf 2089213)) (node (node (lf 53330676293661) (lf 15772221512) (lf 53330676293661) (lf 53330676293661)) (lf 1630403) (lf 9371954918370892693662) (lf 3326257))) (node (node (node (lf 1368199) (lf 3260783) (lf 1368199) (lf 1368199)) (lf 876603) (lf 7315496973) (lf 68726792429613)) (node (node (lf 1812111379) (lf 10469531676) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 102762974726248130400518164) (lf 16712114405)) (node (node (lf 17044376608787) (lf 123157382692916) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138589) (lf 1810525) (lf 1144052860462039232)) (node (node (lf 106113677893777) (lf 14362173526) (lf 106113677893777) (lf 106113677893777)) (lf 125908377247941) (lf 107598678076773038304280612) (lf 3473729))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (lf 7315234829) (lf 7449731087) (lf 16040911055)) (node (node (lf 46732801122309) (lf 105563719991326) (lf 46732801122309) (lf 46732801122309)) (lf 103915996995749) (lf 14564384979) (lf 8523849851)) (node (node (lf 121508719763613) (lf 12885778496) (lf 121508719763613) (lf 121508719763613)) (lf 69823216705567) (lf 105180088500219139439820828) (lf 3178765)) (node (node (lf 55528894275589) (lf 138553766936676) (lf 55528894275589) (lf 55528894275589)) (lf 127007486189767) (lf 108203214782563847118798918) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (lf 96218610196615) (lf 119310502125705) (lf 128108608659657)) (node (node (lf 95118293082253) (lf 15771762704) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 14027432137) (lf 1007735)) (node (node (lf 7822230218758660702340) (lf 15033172003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 94905178124558541550665754) (lf 123709622509721) (lf 16980353213)) (node (node (lf 18144022470673) (lf 2031683) (lf 18144022470673) (lf 18144022470673)) (lf 4362592289) (lf 53332689936415) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 97318121824393) (lf 1925327) (lf 15638012073)) (node (node (lf 44533509398543) (lf 125354526933016) (lf 44533509398543) (lf 44533509398543)) (lf 11879702673) (lf 14430134419) (lf 1859795)) (node (node (lf 963857191877623942) (lf 126455112319016) (lf 963857191877623942) (lf 963857191877623942)) (lf 68723839311917) (lf 9150593986187843240088) (lf 17114800321)) (node (node (lf 53330676293649) (lf 117661971955796) (lf 53330676293649) (lf 53330676293649)) (lf 46734412161093) (lf 12986944728738600452128) (lf 3424565))) (node (node (node (lf 40133852209159) (lf 3482023) (lf 40133852209159) (lf 40133852209159)) (lf 1925293) (lf 15906513101) (lf 15906676941)) (node (node (lf 1269907) (lf 117658213859356) (lf 1269907) (lf 1269907)) (lf 12550840499) (lf 8117540287063797563540) (lf 16980549845)) (node (node (lf 10404369013426366930962) (lf 15772057652) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905971885) (lf 68725718605909) (lf 3227907)) (node (node (lf 123708011454617) (lf 139652339056726) (lf 123708011454617) (lf 123708011454617)) (lf 8412634141899923931268) (lf 130307497681061) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 14966972615) (lf 140203773452495)) (node (node (lf 117108257235091) (lf 117658348077086) (lf 117108257235091) (lf 117108257235091)) (lf 1098981675319574676) (lf 53332287348821) (lf 8523833403)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405471) (lf 139103053766869) (lf 3277077)) (node (node (lf 125905692598437) (lf 16644882534) (lf 125905692598437) (lf 125905692598437)) (lf 127008023109831) (lf 128108608413863) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 918828892453707908) (lf 85772107743256) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 14027399313) (lf 1007699)) (node (node (lf 14429659283) (lf 2031651) (lf 14429659283) (lf 14429659283)) (lf 16845873339) (lf 123709622493385) (lf 14093884496544902529086)) (node (node (lf 53328528793625) (lf 17046683715) (lf 53328528793625) (lf 53328528793625)) (lf 12953559217) (lf 69825364451359) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3506535) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 5436448837) (lf 876643)) (node (node (lf 82209907429036952849055752) (lf 16644243480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 51133264076869) (lf 2007157)) (node (node (lf 10805780629) (lf 138549740404776) (lf 10805780629) (lf 10805780629)) (lf 68723570745373) (lf 6241869851) (lf 16980582625)) (node (node (lf 123705863954589) (lf 14227955796) (lf 123705863954589) (lf 123705863954589)) (lf 55531042086981) (lf 1859683) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 3539315) (lf 40134926016521) (lf 40134926016521)) (lf 128655344124076) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 46730922074131) (lf 10469859356) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 9003002018649834291348) (lf 16443416757)) (node (node (lf 102814874558611) (lf 12885450816) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401697948) (lf 53332555767837) (lf 3326211)) (node (node (lf 303139) (lf 15772418144) (lf 303139) (lf 303139)) (lf 56630151028807) (lf 134705543946405) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 1958097)) (node (node (lf 86321931657349) (lf 10604077086) (lf 86321931657349) (lf 86321931657349)) (lf 1564851) (lf 53332287348761) (lf 17114816699)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 106115691307167) (lf 121510330736797) (lf 3244315)) (node (node (lf 99517413499013) (lf 2031851) (lf 99517413499013) (lf 99517413499013)) (lf 8486466154191170060422) (lf 1071984270166999206) (lf 3424597)))) (node (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (lf 1035923583082487942) (lf 8560262142083443753096) (lf 16712016101)) (node (node (lf 43432789811215) (lf 98966247473176) (lf 43432789811215) (lf 43432789811215)) (lf 35737416605713) (lf 6107603027) (lf 111830139851395718072385586)) (node (node (lf 1253511) (lf 105564391079976) (lf 1253511) (lf 1253511)) (lf 1548349) (lf 119311307448473) (lf 17114816703)) (node (node (lf 35736342732825) (lf 123158724870216) (lf 35736342732825) (lf 35736342732825)) (lf 581699) (lf 140202699612319) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 1044931881915957384) (lf 6241755205) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 10469269532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 102762089264516544363790356) (lf 7852564565)) (node (node (lf 14563942553) (lf 13087703092) (lf 14563942553) (lf 14563942553)) (lf 103916399665309) (lf 16846135515) (lf 2040033)) (node (node (lf 106113677910161) (lf 139652204838996) (lf 106113677910161) (lf 106113677910161)) (lf 125907840344261) (lf 1876069) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 5436465167) (lf 69826438094895)) (node (node (lf 29138736029701) (lf 139648446742556) (lf 29138736029701) (lf 29138736029701)) (lf 4094074901) (lf 12618104422856315822162) (lf 16712114393)) (node (node (lf 51129237069845) (lf 117660629778496) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 68725718556749) (lf 3514795)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 56630687948871) (lf 9003056068993060733092) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 9663963152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719375) (lf 53331750412305) (lf 1941681)) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (lf 4362510377) (lf 48933972287513) (lf 68727732019293)) (node (node (lf 12819112095) (lf 15033983072) (lf 12819112095) (lf 12819112095)) (lf 12819226783) (lf 1826911) (lf 3522845)) (node (node (lf 1026915284316102788) (lf 17047576702) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 57729796874311) (lf 1908841) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 99135754527523827993837576) (lf 1621353596925313064)) (node (node (lf 9887797121270329483268) (lf 116557896908816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468943) (lf 114912858284177) (lf 974965)) (node (node (lf 117110136283269) (lf 13422362659) (lf 117110136283269) (lf 117110136283269)) (lf 1531963) (lf 119311441764505) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843104910) (lf 1925187) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362592317) (lf 69825498701911) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 1925325) (lf 128108474212521)) (node (node (lf 113811198713999) (lf 116558433779736) (lf 113811198713999) (lf 113811198713999)) (lf 11879702697) (lf 14698586323) (lf 2056419)) (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 35738221977645) (lf 136903761928345) (lf 17114833121)) (node (node (lf 35736342700049) (lf 16644636744) (lf 35736342700049) (lf 35736342700049)) (lf 1728707) (lf 1843297) (lf 3277107))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 13429720636300764741676)) (node (node (lf 1220755) (lf 13087506460) (lf 1220755) (lf 1220755)) (lf 3557187603) (lf 121510599237843) (lf 16712114389)) (node (node (lf 32437673631771) (lf 125356405981236) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472885) (lf 53332555817045) (lf 3162371)) (node (node (lf 123705863938193) (lf 15772336214) (lf 123705863938193) (lf 123705863938193)) (lf 125907840311429) (lf 107598678058756990325784612) (lf 3506497))) (node (node (node (lf 92918464454789) (lf 3506557) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 100949364644900102929432590) (lf 16040911023)) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915996881045) (lf 14564384967) (lf 8389615707)) (node (node (lf 121508719730829) (lf 15772155968) (lf 121508719730829) (lf 121508719730829)) (lf 69823216607263) (lf 105181121531399715726917660) (lf 3293455)) (node (node (lf 88253503491431971867082756) (lf 139653278580836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 113812943986823) (lf 108203214782563847118798886) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 128107668906181) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 16644177936) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 123709085556881) (lf 974931)) (node (node (lf 7822230220957683957892) (lf 15301640227) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819341499) (lf 136903762043081) (lf 9335178535360133824700)) (node (node (lf 35736342749213) (lf 2031811) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238779502624) (lf 69825498701855) (lf 3375401))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (lf 128104984289447) (lf 1794243) (lf 136904835670185)) (node (node (lf 26939175837705) (lf 126454038577176) (lf 26939175837705) (lf 26939175837705)) (lf 106114751766697) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 1253401) (lf 11275165736) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 9150593986187843141784) (lf 2089185)) (node (node (lf 88521357631641) (lf 123159530176596) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 12986944728738332016672) (lf 3506485))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 14832738501) (lf 15906676909)) (node (node (lf 1466515) (lf 123155772080156) (lf 1466515) (lf 1466515)) (lf 12148170899) (lf 9003002018649834406036) (lf 16980549813)) (node (node (lf 10404369013426501148690) (lf 16644472884) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971869) (lf 51133398294557) (lf 3252619)) (node (node (lf 8265006124671624773784) (lf 125359358771296) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 8412670172895966150788) (lf 125909316706469) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 3408255) (lf 110512261111941) (lf 110512261111941)) (lf 11611185293) (lf 16040714439) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 123155906297886) (lf 99516339626131) (lf 99516339626131)) (lf 1098977826827436180) (lf 48934106603593) (lf 17114833147)) (node (node (lf 8117414157133615939724) (lf 13422362691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953575599) (lf 121510733455517) (lf 3375385)) (node (node (lf 99517145063557) (lf 138553901154406) (lf 99517145063557) (lf 99517145063557)) (lf 127008023044231) (lf 127008828350631) (lf 3293521)))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (lf 11745419399) (lf 8560226109437932765320) (lf 136904835915977)) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (lf 8781505959783715618958) (lf 15101206673) (lf 1007667)) (node (node (lf 10671562887) (lf 16912449571) (lf 10671562887) (lf 10671562887)) (lf 12819325083) (lf 136904298930389) (lf 14093884496544902398014)) (node (node (lf 35736342749201) (lf 17047249022) (lf 35736342749201) (lf 35736342749201)) (lf 12953559201) (lf 69825364418591) (lf 3244331))) (node (node (node (lf 2617368583) (lf 3260777) (lf 2617368583) (lf 2617368583)) (lf 792726454291169416) (lf 6241787981) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 138548666662936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460909) (lf 51133264076821) (lf 8389566565)) (node (node (lf 10268876937) (lf 139649252048936) (lf 10268876937) (lf 10268876937)) (lf 95507501207548606221221916) (lf 104576584825608357357961242) (lf 16980582593)) (node (node (lf 88521357598865) (lf 15772319828) (lf 88521357598865) (lf 88521357598865)) (lf 55531042021381) (lf 6913040483) (lf 3178813))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 5436465223) (lf 1957999)) (node (node (lf 46732801122323) (lf 15771861020) (lf 46732801122323) (lf 46732801122323)) (lf 3557187621) (lf 1761367) (lf 8523800679)) (node (node (lf 981886983818403986) (lf 13087801408) (lf 981886983818403986) (lf 981886983818403986)) (lf 9298023808194401632412) (lf 68725987057741) (lf 3350935)) (node (node (lf 319523) (lf 16644833376) (lf 319523) (lf 319523)) (lf 56630687899719) (lf 9003074085041039229124) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 1712209) (lf 1958065)) (node (node (lf 99516339658901) (lf 15771877406) (lf 99516339658901) (lf 99516339658901)) (lf 1466535) (lf 48934106505241) (lf 16846119099)) (node (node (lf 10551960982613844549658) (lf 14362001475) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 12819325087) (lf 139103053717661) (lf 3277083)) (node (node (lf 125906229502117) (lf 16912449643) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489704943750) (lf 1044962122311188646) (lf 3473749)))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 12175328519692063703106) (lf 15638241481)) (node (node (lf 9961593105863934074886) (lf 105563317338136) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 5704933395) (lf 2056437)) (node (node (lf 14429659271) (lf 11274838056) (lf 14429659271) (lf 14429659271)) (lf 35738222026805) (lf 136903762026649) (lf 17114718399)) (node (node (lf 53328528777241) (lf 125357748158536) (lf 53328528777241) (lf 53328528777241)) (lf 680003) (lf 8265145767599913156766) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 1044931881915941000) (lf 7315497029) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 92369446043676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 102762974726248130400632852) (lf 7852564533)) (node (node (lf 14563877001) (lf 109963242962996) (lf 14563877001) (lf 14563877001)) (lf 139100906021045) (lf 14832853147) (lf 2040001)) (node (node (lf 88521223381137) (lf 123159664394326) (lf 88521223381137) (lf 88521223381137)) (lf 125908377215173) (lf 59930430971973) (lf 3375425))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (lf 3020201997) (lf 6375989319) (lf 13503516619794991923246)) (node (node (lf 46730922074117) (lf 10603487262) (lf 46730922074117) (lf 46730922074117)) (lf 3557072917) (lf 12618104419557713788998) (lf 16712016089)) (node (node (lf 85837127663781805736280084) (lf 123158187999296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 51132995575837) (lf 3547567)) (node (node (lf 55528894308389) (lf 15301697636) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883271) (lf 9003074085041038983332) (lf 3244363))) (node (node (node (lf 1155085) (lf 92368640737296) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 53331750395977) (lf 1908945)) (node (node (lf 117110136316053) (lf 11274616867) (lf 117110136316053) (lf 117110136316053)) (lf 4362510361) (lf 53332287234073) (lf 14020088513050675347548)) (node (node (lf 14966595743) (lf 15301640259) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 53332690034775) (lf 3359007)) (node (node (lf 1026919682362613892) (lf 16913465468) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 57729796874309) (lf 57731273498697) (lf 3408215))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (lf 10846892702916925472774) (lf 99135754527527676485877768) (lf 15638257893)) (node (node (lf 86321394720901) (lf 117657408552976) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 123709085573265) (lf 1007733)) (node (node (lf 6641530511650192507012) (lf 14227767331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228358203) (lf 123709622509769) (lf 14020088509751603462204)) (node (node (lf 1318945) (lf 1597547) (lf 1318945) (lf 1318945)) (lf 35738356260897) (lf 53332690001951) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 1695939) (lf 16712016073)) (node (node (lf 927837191354310790) (lf 117657945423896) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751783057) (lf 14295916691) (lf 2056403)) (node (node (lf 1761439) (lf 123156577386536) (lf 1761439) (lf 1761439)) (lf 35738221977629) (lf 9150593986187843240136) (lf 2089209)) (node (node (lf 53328528744465) (lf 138551887888456) (lf 53328528744465) (lf 53328528744465)) (lf 1859779) (lf 12986944728738600517712) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 14027432133) (lf 13429788191944845393964)) (node (node (lf 12013707411) (lf 109961632350236) (lf 12013707411) (lf 12013707411)) (lf 11289668610479358230546) (lf 121510599237781) (lf 16712114357)) (node (node (lf 50029859676187) (lf 126455917625396) (lf 50029859676187) (lf 50029859676187)) (lf 106115557073053) (lf 68725987057755) (lf 3187075)) (node (node (lf 106113677861009) (lf 16644751446) (lf 106113677861009) (lf 106113677861009)) (lf 125908377182341) (lf 107598678076771388835266596) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 3539325) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 14027448519) (lf 17114718415)) (node (node (lf 86321931657363) (lf 109961766567966) (lf 86321931657363) (lf 86321931657363)) (lf 846776247694688404) (lf 999917878962176198) (lf 8389615675)) (node (node (lf 6936696433977169445004) (lf 16644571200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11732417495893935505438) (lf 105181121517887267174711324) (lf 3326223)) (node (node (lf 99517413531813) (lf 15435915366) (lf 99517413531813) (lf 99517413531813)) (lf 127008023060679) (lf 108203214755541699262988326) (lf 3490127)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (lf 11342766215) (lf 119310502109321) (lf 16712016103)) (node (node (lf 95118293049477) (lf 138548129792016) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 14027432081) (lf 974899)) (node (node (lf 10671562899) (lf 15435874339) (lf 10671562899) (lf 10671562899)) (lf 12685107379) (lf 119311441666201) (lf 2089087)) (node (node (lf 53328528793629) (lf 16912449603) (lf 53328528793629) (lf 53328528793629)) (lf 12953575601) (lf 69825364451415) (lf 3522857))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 1925339) (lf 893035)) (node (node (lf 44531361882121) (lf 10201423896) (lf 44531361882121) (lf 44531361882121)) (lf 97318390276241) (lf 1744981) (lf 1728691)) (node (node (lf 1677893641) (lf 15771959336) (lf 1677893641) (lf 1677893641)) (lf 68723570810925) (lf 1794139) (lf 2089153)) (node (node (lf 88521357631633) (lf 125358553464916) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 12986944727638820388896) (lf 3522869))) (node (node (node (lf 40133852209157) (lf 3391859) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 15906480325) (lf 16980484269)) (node (node (lf 1728659) (lf 125354795368476) (lf 1728659) (lf 1728659)) (lf 1532083) (lf 9002984002601856041108) (lf 16443547861)) (node (node (lf 102815008792731) (lf 138550545711156) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 53332555767885) (lf 3260675)) (node (node (lf 8265006124671624773776) (lf 126458870415456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1630279) (lf 128108474179749) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (lf 15906218149) (lf 13893165199) (lf 9372022478413690945710)) (node (node (lf 117108525670547) (lf 125354929586206) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 48934106603545) (lf 16980598971)) (node (node (lf 8117414155484147122316) (lf 13423370312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575583) (lf 123709890928845) (lf 3408153)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 131407143297191) (lf 3375445)))) (node (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 8560262138234951729288) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 1728595) (lf 811091)) (node (node (lf 1302681) (lf 17046683683) (lf 1302681) (lf 1302681)) (lf 16845889723) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 53328528793617) (lf 116561655005256) (lf 53328528793617) (lf 53328528793617)) (lf 869299194305052832) (lf 69825364353055) (lf 3260715))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (lf 1044931881915957412) (lf 7315529805) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 139648178307096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686289) (lf 51132995510293) (lf 8389566549)) (node (node (lf 14563877013) (lf 105565196386356) (lf 14563877013) (lf 14563877013)) (lf 106115557187765) (lf 14967087323) (lf 2072801)) (node (node (lf 106113677910169) (lf 16644735060) (lf 106113677910169) (lf 106113677910169)) (lf 97926681079912863791333380) (lf 15504023779) (lf 3326269))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 6376005711) (lf 69826438291535)) (node (node (lf 29139004497941) (lf 16644276252) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 103367511432038939215151174) (lf 8523800663)) (node (node (lf 981886983952621714) (lf 109964048269376) (lf 981886983952621714) (lf 981886983952621714)) (lf 9298010295745849426076) (lf 53332555702301) (lf 3416479)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 47833655336967) (lf 9003074085041039229092) (lf 3490121))) (node (node (node (lf 7379382255801213173892) (lf 85771570872336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 53331750412361) (lf 1941737)) (node (node (lf 117108525703317) (lf 16644292638) (lf 117108525703317) (lf 117108525703317)) (lf 1564839) (lf 53332287332425) (lf 9372081034554964132026)) (node (node (lf 86441664369572614550798350) (lf 14362894422) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 17114325179) (lf 9298167940976811344076) (lf 3326235)) (node (node (lf 125906229436549) (lf 16913358972) (lf 125906229436549) (lf 125906229436549)) (lf 1646665) (lf 1071984270166769830) (lf 3490133)))) (node (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1695949) (lf 15638241449)) (node (node (lf 87420906365063) (lf 10201096216) (lf 87420906365063) (lf 87420906365063)) (lf 11215841098488869093392) (lf 6107619411) (lf 2007267)) (node (node (lf 1761433) (lf 13087604776) (lf 1761433) (lf 1761433)) (lf 68723839311931) (lf 136904298930377) (lf 1148555359906676926)) (node (node (lf 35736342732817) (lf 126457259802696) (lf 35736342732817) (lf 35736342732817)) (lf 811075) (lf 9371954918371161194654) (lf 3211569))) (node (node (node (lf 1171591) (lf 3211631) (lf 1171591) (lf 1171591)) (lf 483375) (lf 7315628109) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 102762974708232082422267924) (lf 7852433461)) (node (node (lf 972865490711117960) (lf 116560312827956) (lf 972865490711117960) (lf 972865490711117960)) (lf 139100906021021) (lf 14967070931) (lf 16711950529)) (node (node (lf 106113677893785) (lf 125358687682646) (lf 106113677893785) (lf 106113677893785)) (lf 117111478853765) (lf 59930162274341) (lf 3408193))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (lf 7315234853) (lf 7449731143) (lf 13503584176538449985582)) (node (node (lf 46732801155093) (lf 92369580261406) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 12618104422856315822150) (lf 136905574121688)) (node (node (lf 85837127663781805736230924) (lf 125357211287616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956079) (lf 68725718556701) (lf 3383707)) (node (node (lf 55528088969221) (lf 15772450916) (lf 55528088969221) (lf 55528088969221)) (lf 98531217785703672605851654) (lf 1892455) (lf 3260747))) (node (node (node (lf 15944059559941) (lf 98965710602256) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 53331750363153) (lf 1908913)) (node (node (lf 99516339626117) (lf 12080021539) (lf 99516339626117) (lf 99516339626117)) (lf 3557105689) (lf 123709622509781) (lf 14020088513050675347516)) (node (node (lf 10671579279) (lf 15302418532) (lf 10671579279) (lf 10671579279)) (lf 17114325151) (lf 69825498701915) (lf 3408159)) (node (node (lf 1026919682631049348) (lf 17047683198) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 44535120437257) (lf 57731273498665) (lf 3424599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280e1ea84f109ad 0xc9c386857511ad 0x1a8c1784a058636 0x7cc1a482e785ce) (w 0x7b417341f381fe 0x1b8c38a4a0781fe 0x282e24c84da9413 0x2836135826d02cd)) (q (w 0x283e37e86930971 0x284634686930e29 0x284e02f806b0021 0x136250ac8611045) (w 0x24226cc4df0d1a 0x13cc26c409188a2 0xd0c17544df8b0e 0x286643587fa942f))) (q (q (w 0x287626c8a1b8f9e 0x287e1ea8601080a 0x205c510c86110bd 0x28962d486fd1447) (w 0x1772513c6410aaa 0x17ca2ecc5d90d3e 0xc440ab45dd8d5a 0x136a188c16902e2)) (q (w 0x132a514c68f0d32 0x1332265c4d30d42 0x13b425e44d38d4e 0x3e40084a2b8932) (w 0x21ac4344a2d81d2 0x1c54518c85d145f 0x1b8c36b85950e02 0x4141df84ce9467)))) (q (q (q (w 0x1b1c36689fc946b 0xdac1b98252946f 0xdce2da85e286d7 0x253449e8519127d) (w 0x255c28c89589473 0x14944cb4a3b92ce 0x146c4db4a3d8a3a 0x229251fca3d134a)) (q (w 0x28fc45988a30a32 0x1494291899a9483 0x275429089a49487 0x147c4544a459486) (w 0x291e52288b31146 0x13323bcc8610ef1 0x1ccc4a74a4981fa 0x29364a689431497))) (q (q (w 0x1fec527c86b0fdd 0x1cac390896894a3 0x280439a896a94a7 0x216c3ed4a5394a6) (w 0x295e435881494ab 0x296e2d68a5990d2 0x1a6a52eca51097d 0x1b7a426c75f109a)) (q (w 0x259c30a8a5f8d8a 0x29864b0895712b2 0x298e418884b1001 0x1fc2532c6970b89) (w 0x29a640b8a6790c2 0x1fea535c6250ba9 0x29b626b8a5794ae 0xf9c537c2110be9))))) (q (q (q (q (w 0x29ce40e881a94e3 0x29d61c685ad0f8a 0x1c4253bc8570fe5 0x14844764a798d26) (w 0x1b4c5244a7b91ce 0x7bc4ef82529493 0x79c1294a7d83ce 0x22fc07e88c894ff)) (q (w 0x2a0e15682529503 0x25a2542c3b90995 0x1c543718a878e62 0x1b1c360894e9513) (w 0x2a3631686de9517 0x3f44db4a8f9516 0x1b2c4db4a91929a 0x3f44dd4a938d82))) (q (q (w 0x20542d64a9592a2 0x1e6440987e0952f 0xbaa54cc245083a 0x2a760788a9b859a) (w 0xb9a54fc0f10021 0x1a242614aa183ce 0x1d543cd44bb8976 0x128c266479b848a)) (q (w 0x2a9640b85ae9547 0x24fa553c6d713fd 0x2a0654080f501ee 0x2aa62ba86cb0999) (w 0x1062555c2c905d5 0x94a556c417088e 0x21843d44aaf84ce 0x2ac64c680108f53)))) (q (q (q (w 0x271a2f4c6d50bd1 0x2662287c50f0a4a 0x143e28789a50a22 0x12fc413884b0fe9) (w 0x29a42d74ab38b8a 0x2ade10885f6956b 0x94a55cc34d05d5 0x2ad42614abb86ee)) (q (w 0x2af640e87f6956b 0x20aa55fc5511169 0x1ba438a482b90d6 0x1e663cc82449583) (w 0x1864561c2130475 0x2b1e236866e958b 0x8f2564c26904a5 0x284426d4acb8562))) (q (q (w 0x6fc07a813e959b 0x23964728010959f 0x2ae616486cd1571 0x2b4608d81110021) (w 0x2b4e31582bb0475 0x218a56ac99515a1 0x41454f4ad790ae 0x2b662ac8700953f)) (q (w 0x1a0a542c5731509 0xa744434adb8ca6 0x2b7e2f586de95bb 0x8444924ae189d2) (w 0x1cf44ad4ae385f6 0x1b1c4a08ae315cb 0x1a0a570c3e715c2 0x13dc4dc4ae38c7e)))))) (q (q (q (q (q (w 0x13dc49f4ae7934e 0x1a2c3804ae9927a 0x2bb651886fe95d7 0x2292577c727116d) (w 0x2ba2578c8a309ee 0x1b7c36386c505f6 0x1cf44ac4ae989d2 0x2bd6380855115e7)) (q (w 0x13dc57bc73d12ad 0x3cc073801095f3 0x297c57c8af281cf 0x17ac57084e915d2) (w 0x17ac2748a5e95d3 0x248427b892295f3 0x2ba457c821115f7 0x3cc09f4ae195c2))) (q (q (w 0x1cf417d8a6095d3 0x1b1c49f82111246 0x13ac27884e90bbe 0x17ac27486df15c2) (w 0x2b861de85da94c3 0x106a57cc6f50d61 0x29821dcc3b90916 0x29862f584e914be)) (q (w 0x1b7a57ec6e315dd 0x2c063628aff8a32 0x2bfe36285eb15fd 0x4257ecafd0e01) (w 0x66444a4b03818a 0x107452a883e960b 0x215c3ff4b078cba 0x2b7a585c86f1613)))) (q (q (q (w 0x215c3e94adf8d8a 0x101c587c819161b 0x1d2a589c5ad1623 0xc3ca8b1590aa) (w 0x2c5e2ea88aa8f2b 0x2c6619e834b04a5 0x100258dc7fb09b1 0x229c2c283cf143a)) (q (w 0x5040c38184943b 0x151c24f85350b52 0x20fc3a487db083a 0xd841af865d112a) (w 0x21bc504871106b6 0x227c45788091032 0x202637185850dae 0x10740018b150fb9))) (q (q (w 0x1d643ff84d8962b 0x2c7e23e8809163b 0x229c2c283cf143a 0x1c441af865c943b) (w 0x1bfa590c6e31412 0x161458f4b238c7e 0x10ec2d34b25916a 0x1d7c3ac88151012)) (q (w 0x13642c287fb0ffe 0xf3c50e8b25164f 0x287645a88a70b0a 0x22d42c283cf164d) (w 0x20242aa85a6964b 0x100a404c5851032 0x20243ac87d30442 0x22d445183cf164a))))) (q (q (q (q (w 0xf3c50e8b1f1132 0x11ac23784531146 0x161402383a307de 0x227410888b5114e) (w 0x140c2ef873d0e62 0x1f4e5308aff15be 0x20263ab885f0e01 0x16bc50eca230e01)) (q (w 0x29fe53f82ec95bf 0xbb258fc8550fb9 0x1f4c5774b258592 0x2c9e2c284d68fa7) (w 0x1cac45b8b298dae 0x218c57e8329113a 0x1fcc3af87590ff6 0x15441d784b90fde))) (q (q (w 0x1b0c45a889b1156 0x126435986c10d8e 0xebc31f8b169657 0x217425c86fd0752) (w 0x135c3fd875f0fde 0x126436b85850dc6 0x22d457785510d6e 0x1cc41e788a51656)) (q (w 0x1f4c53085ed0bd6 0x2cae032823c962f 0xcfe19f834f04a5 0x16b4596ca590e29) (w 0x1d4a597c3610b1a 0x21643ec47538eaa 0x8f23aac41d0ec6 0x49c44a47638cf6)))) (q (q (q (w 0x20fc590858d1663 0x126c20e87db0e92 0x22bc2ef84b90d1a 0x22742a886b7113e) (w 0x21b439388b70e7a 0x3fc07680108e93 0x224c1648b2185d6 0xc6c194832d1136)) (q (w 0x1bd416786b09667 0x193421882530952 0xebc45585d50c96 0x1d2237ac8b10752) (w 0x217c3ab847d08ee 0x1c0443187590fe6 0x1adc39e889d1666 0x154439388b70dc6))) (q (q (w 0x100c11084008e93 0x1d5c3e886f50e92 0xe8c599870110be 0x17b42f58047079e) (w 0x1adc45383eb14c2 0x22643e988a50aa2 0x1cf444e8b170422 0x22d439388b70dc6)) (q (w 0x16a2110c2170e62 0x6642c68757102e 0x49c57e889510be 0x1c9c44e88b70652) (w 0x884363889b0e7a 0x1cc445a86b70aa2 0x22945308b17114e 0x286442e42218fa6))))))) (q (q (q (q (q (q (w 0x1bd640e88028807 0x2ae23a4c0ed1535 0x3fc55c4a9b81da 0x1c041c38a0895fb) (w 0x205442e886f0b52 0x1fec3ff875f0eb2 0x1adc2a8838789ae 0x22d436b85850dc6)) (q (w 0x1c9c398889d116e 0xf9c45384990e7a 0x29841e782211146 0xe1a110c7d3114a) (w 0x1adc37184990dae 0x38425e43878aa2 0x19723e9c6bf0aa6 0x1b8c3804b17907e))) (q (q (w 0x77430185c4966b 0x2cde53685a883bb 0x2ce64af83af12ad 0x175259dca690b51) (w 0x126425e4b3d8c96 0x2d0650e85a8967f 0x94a5a1ca570b51 0x14644904b458de6)) (q (w 0x1f5e40e87d6968f 0x248a3b8c75d0ee1 0xebc25c4b498422 0x2d3606c88be9697) (w 0x218a5a7c4750b5d 0x1a4c25e4b5194ee 0x218c3fb8b538e02 0x1eac3d687590eb6)))) (q (q (q (w 0x1d343a580028eb7 0x1d3635b875a8e97 0x2c9a3adc6c30ba9 0x126436b84bd14a2) (w 0x1fde30184048f57 0x2be2593c31b0e01 0x1543fb44a98952 0x24f41d789448fef)) (q (w 0x2d563cd884895f3 0x1a0a5abc43d0df9 0x139436f4b5988ea 0x2d762f586c316b7) (w 0x1e3a5afc2c905d1 0x84448c478f8eba 0x2d8e17e8b618602 0x281c5b2c2cd0021))) (q (q (w 0x1b1c5ad4b6785d6 0x94a5adc5eb16c6 0x2d6c1104b63841a 0x2da639e893696b7) (w 0xbfc5b5c73d1235 0x1eba5b6c21116d2 0x1e54122475d8eba 0x2d6c5b682208f2b)) (q (w 0x2db60fa8b5e8f5f 0x25aa5b7cb0f0b5d 0x2dce39e8b718602 0x24625bac73d12d5) (w 0x25aa5bbc91b05fa 0x1c9c4a84b798e4e 0x2df616987ae96f7 0x10125bfcb510979))))) (q (q (q (q (w 0x1fdc48d4b8180aa 0x1fc43ab87d10422 0x257c59c89570986 0xf9c53083cf0e7a) (w 0x1072261c5510d6e 0xcdc12947dd8fba 0x8845ad84c28fef 0x76c17344c396ba)) (q (w 0x1a5c18d8b838b8a 0x208c42f84b915ea 0x10143e887570fe2 0xf3c48d860300aa) (w 0x3442a886b7095e 0x1cf44ab8b3912be 0xd2419d8252970b 0x2e141068b67170f))) (q (q (w 0x1b1c39e89651182 0xe8c3718b5b0f5e 0x2d741f38a61008e 0x88426180d901a2) (w 0xbac0f68b648f5f 0x2e1c46042f185e2 0x1c9c4fd4b5b92ca 0x2e1c39388da96cb)) (q (w 0xc4c53f4b6596ca 0xbc253fc63d0d52 0x11c1d1820d16ca 0x1a4c38042f18d8e) (w 0x1fc442f84b916cb 0x10143e8885f8eae 0x24d41d7860300aa 0x1c9c35b89a913ca)))) (q (q (q (w 0x2d9e2a883cf0636 0x2c3e2d78b0f0801 0x12e45c1c6971705 0x1f443ab87f11046) (w 0xebc3018055080a 0x1c9c4d489e5126a 0x29841e782f116ce 0x3442a886b707ce)) (q (w 0x130c3d78b7b01b2 0xbc61108b5d16fa 0x130e39387311401 0x1f423d7c5531569) (w 0xa41754823942a 0x2d9e13582ea96bb 0x2d323eac84b0fa9 0x21c0b84b4d81be))) (q (q (w 0x1d5c3f884ba96fb 0x194632885d68eaf 0x2e160d4819d1181 0x1dba5c4c6950e29) (w 0x153c25c4b8b94ce 0x1d1c3a28002971b 0x1d1e18089328e8b 0x8444994b8f8422)) (q (w 0x2e4e5458b9185fe 0x2e3c5cac73d12d1 0x2e661b78396972f 0x8841788731172d) (w 0xb245c38b2085e3 0x2e5e06786b09643 0x154c5cdc19d0b51 0x161410b8b2111b2)))))) (q (q (q (q (q (w 0x844499830114a6 0x2e465c8894f13ee 0x1fec5948b8f14a5 0xe8c5c888150ebe) (w 0x8845308047079e 0x2e4c17889c90932 0x16141c34b8f8442 0xbac0148b02870f)) (q (w 0x2d12581c2c916be 0x2e2c25e4b458c7a 0x1bc42cd871e9723 0x1bc610b8b208b37) (w 0x2b92590c3a90971 0x8444928b938602 0x1372178c22105e2 0x1d643fd886315d6))) (q (q (w 0x12f43f787f30ebe 0x23043acc31b01b2 0x24dc36386f11606 0xe8c18082ff12ca) (w 0x126435b8047079e 0x2c0c3ac88bc8fe7 0x2ddc49786c70de2 0x1264108873d0fe6)) (q (w 0x2e3c35b855105e2 0x298402383cf0746 0x2bf400842f18442 0x2d0c59447599536) (w 0x1cc417847f38b0a 0x2bae24c8b2885e3 0xa0c32e835d16a9 0x2c6a581c7110e2a)))) (q (q (q (w 0x1fcc49a4b1b8b0a 0xc34358871f092e 0x6742ac82530626 0x2c9417588bd04d6) (w 0xf3c1d182c90de2 0x29842f685ef008e 0x11ac10b892f0d8e 0x1b7c281892507de)) (q (w 0x2a7c36382210bd6 0x24cc57f83a3008e 0x24d2378c7310422 0xf1c2ed4b778e4e) (w 0xb340088adb171f 0x119c20f8a9f05da 0x2e7636383a307de 0x2b6e00881f715b5))) (q (q (w 0x119c20f86b1094e 0xb8c36383a307de 0x93c1438aff173a 0x17bc2f68731048e) (w 0x1bda5cec0470bd6 0x9343988b9d0e4e 0x2bfc1d183ef0852 0x1b7a5cec047049e)) (q (w 0x17ac5ce8b9f8a06 0x17ac5cf4b9d8d8e 0xb40084ba18d8e 0xb9c1668ada9747) (w 0x17bc2f586c705d6 0xa1c1238731153e 0xfbc233841f173a 0x93c57f83a31742))))) (q (q (q (q (w 0xc044ad4adb808e 0xc04301895e95ff 0x28ea5cec0550446 0x1e345ce8ba18602) (w 0x2bfc5b88b1b0ebe 0x7dc3298683052e 0x1c7c35884a70022 0x94c19b8313061a)) (q (w 0x107c215846708d6 0x9ac281851907de 0x2c9436f82eb03b6 0x2a7c3788adb0592) (w 0x11c10083cf0746 0x29842f685ef0bd6 0x1b1c39882f10442 0x2d24180822088d7))) (q (q (w 0x11ac57982f108d6 0xdfc38f42f185e2 0x136452b85ac88d7 0x1bc61e384ca8bdf) (w 0x1d7e49285851269 0x1e3625382d10d61 0xbc41108b6116d1 0x2a7e108891a85e3)) (q (w 0xbc417f82fd0e7a 0x1cc44a742218442 0x1ac408884ac85e3 0xbac13582530626) (w 0x28b41648217164a 0xfbc215842905e2 0x1b7c288851d0a4a 0x17ac02383a31516)))) (q (q (q (w 0x2e5256dc2210bda 0x2bfe398893305f6 0x2da58dc55311b1 0x84457f4b4980c6) (w 0x66446f4adb95b6 0x2d8639889b895ff 0x1b7a5b8c51d14bd 0x15d42664b9d8a22)) (q (w 0x2e9e39e88e2974b 0x1ae419481991681 0x2eae17d8b749753 0x24d25d6c74d05c1) (w 0xebc0ee4bab9756 0x191424081d9120e 0x1e4c41c87ed048a 0x20fc423885b1026))) (q (q (w 0x65c1b284590cba 0x18bc21b82610642 0x16a42d387150e22 0x208443786fd0e02) (w 0x21ac42b885d102a 0x1b5c26c87fb0ffe 0x1fb62c686e30d72 0x1b8c1e78ba915ca)) (q (w 0x5c25d7c11f0b1a 0x6fc18d813f003a 0x1c541b0895915ea 0x21ac42b885d10de) (w 0x1b5c26c87fb0ffe 0x156446489ab01ce 0x2b445d785430aa2 0x1ae41d183cf023e)))))))) (q (q (q (q (q (q (q (w 0x2d02073c58d0dc6 0x2bd635c8331031e 0x2494491838716d5 0xf3c2ef811f01ce) (w 0x39e5d586db0d8a 0x39c46f82fb174d 0x29840238211022e 0x1b7a073cadb0442)) (q (w 0x7645aa4baf8a4a 0x1164141869b0cba 0x18bc130832105ae 0x1c042d387111412) (w 0x205443788510dfa 0x21ac42b881d10ba 0x1eac3fd87ff1006 0x1ae436b849915d6))) (q (q (w 0x2dc216bc5510dc6 0x23a23d5c2210bd6 0x161416b4803822e 0x2ec608b88ea96ab) (w 0x200c36f851116aa 0x17ac1e785df0f56 0x39c56d822114c2 0x216c1b28b168f57)) (q (w 0x21bc3ed87111412 0x15542a38857083a 0x1b8c26c87ed0ffe 0xb5c4b889b30dae) (w 0x11f42d347ed8b1a 0xb5c3f68922962f 0x163456d83cf0bbe 0x2dc41088a610f56)))) (q (q (q (w 0x1b7c29283ef08a6 0xe8c11080e70bd6 0x2ea457242d7808e 0x2dc416b89ab0aa2) (w 0x1b8c1108a610bd6 0x2e743d5858d15b6 0xb5e07382210bd6 0x29b23d5cb0909ad)) (q (w 0x6645d485a90d16 0x45c47d8b750b0e 0x14442a889cb0932 0xb5c5b886df1376) (w 0x29842f583cf01ce 0x2042073cadb0442 0xb5e2cc841d14aa 0x2d222ccc28d0169))) (q (q (w 0x1d409f47ed810e 0x39a52ac5251023 0x1b1c36f40e78e4e 0x1fc450884b894db) (w 0x205c40e886110e2 0xd840cc85a91036 0x2be408c88e10b1a 0x1adc2a886df0d86)) (q (w 0x2da42888a6d12a2 0x1fc62888a6d0e4e 0x29b43f88b71127d 0x29842f583e70a22) (w 0x1fc60738adb0442 0x29841e7838716f5 0x8845b8893f15b6 0x39c3f889410bd6))))) (q (q (q (q (w 0x1fda073c0e716d2 0x9ac1aa47f78682 0x29863638aaa9037 0x2b6e35880cf0959) (w 0x2c9413582530626 0x1b1c2f683a30592 0x10ac2148a61042e 0x28b4536852507de)) (q (w 0xe8c3f88b7101ce 0x11e11085eb008e 0x39e1a9824906b1 0x8865aa8387126d) (w 0x226c49f84ef1281 0xd662918a6c86a7 0x17ae023873b13b1 0xebc3838b510971))) (q (q (w 0x1fc625184ce8bdb 0x17aa530c86b1041 0xd8438a45eb8e4e 0x1b145cf4b498b2a) (w 0x2e7e14680a696d3 0x2ea61f583e30a51 0x2b6a5d9c6270dbd 0x18f4217863b1312)) (q (w 0xf542ca84d895b7 0xb2417c4bb589ea 0x2ee62af84bc976f 0x5160a281471531) (w 0x1cec5ddc74112cd 0x2e2e5c58130977b 0x2efe12382490701 0x4aa5e0c5b70be9)))) (q (q (q (w 0xbe25e1c007000a 0x2b5c4124bc58d46 0xd525e3c6ff15af 0xa407f8b5f061a) (w 0x2d765ae8b5e9793 0x48c5584bcb8592 0x282c52884bc979b 0xce41a38252979f)) (q (w 0xd1e3b881308673 0x4c25e8c0430435 0x1aec25f4b919722 0x2ce64af8b3917a7) (w 0x157c5bfcb7f0e01 0x2ac25ebc6e317ab 0xbac5af80c50052 0x196454c4bd98592))) (q (q (w 0x124420d4bdb8cae 0x2f7e2db85f297bb 0x13725f0c6150dbd 0x13b45158be394a2) (w 0x28ae24c86d907aa 0x3e409f802105d9 0x13045a8870497cb 0x209642b882497cf)) (q (w 0x5725f4c6271345 0x293c4344beb828e 0x20c64258830949f 0x265a5f6c11f1195) (w 0x46c10d4bef8c4e 0x2ba25f8c2f9050e 0x2640a24bf380d6 0x28042ca88f897eb)))))) (q (q (q (q (q (w 0x212c4134bf79392 0x2fe636186de904f 0xbb4175830d1035 0xa5605082949037) (w 0x2e8a5fdc21705f1 0x2e8e26684cb019e 0x104a0a7c14f0631 0xdc417c4bfd8752)) (q (w 0x7c01082e686e3 0x171453087fa97ff 0x16d41ea83af09ba 0x2abe1448aae94c3) (w 0x300608f897715a1 0x1bf2601c0fd099d 0x1ab41744c0596a2 0x1ab41764c078d3e))) (q (q (w 0x1d4c0014c098d3e 0x57c04081448ea7 0x2d22040c18b02ba 0x47c4e34c0b8dae) (w 0x21ac4348c0b181b 0x1b8c1b0838d0f7a 0x28ca434c8f712ce 0xdf455d4c0f86c2)) (q (w 0x304601081fa9577 0xd52609c55f0e01 0x51c58a4c15849a 0x1b440fb82ec982f) (w 0x25c0a18c169833 0x17140bc81750766 0x21ac42b88210f02 0x1fec3ff85b508a6)))) (q (q (q (w 0x184427089eb07ea 0x1244209841b079e 0x244c4c5898d13e2 0x25e35d89c70932) (w 0x12e40adc15b02e9 0x215c3f78781097e 0x136c3fd87ff10d6 0x1aec24c84ed075e)) (q (w 0x25c2fd841a8ff7 0x271c3fd89a50922 0x271c1b086d70b2a 0x305e14782f8812f) (w 0xbb260dc5b50bc9 0x1bd42704b6796ce 0x16c45d14c1d90e2 0x2e8e3698be505da))) (q (q (w 0xb446b80971119 0x7040e4813903b6 0x4c5f282ed030e 0x21a204bcc1913c2) (w 0xb9c446831b053a 0x4fc01681870392 0x269450984910826 0x282c27084ed079e)) (q (w 0x282443788570ffe 0xb2424c8097146e 0x28b4568811109aa 0x165436b898d0236) (w 0x259c08b88f706c2 0xa765168ba2812f 0x27fa3ffc6550e3d 0x26dc04b88698e5a))))) (q (q (q (q (w 0xb2408d8ad1053a 0x2ff44d24097931a 0x1d0404b8c0c853b 0x284e18986b0812f) (w 0xcb42af86b7181d 0x25e39d8096945b 0x1f1a2d8c5b1027d 0x21cc1c687c78f92)) (q (w 0x25c29189669747 0x125405f4bfd8e82 0xf542da85e6983f 0x27840c687fa9843) (w 0x30642ca836111ae 0x4dc56888f70eb2 0x263416481170236 0x27f439289ff0dae))) (q (q (w 0x26dc09685a5148e 0x142c29189c70a2e 0x2d2458584da8e4b 0x1b5c37187598b2a) (w 0x45c47b88690ff7 0x26dc24c8725131b 0x13a428589c70a2e 0x25e5fe80970a46)) (q (w 0x7ea392c6d91841 0xbb42678a47877a 0x2ff627a89a495a3 0x22ca610c04305f1) (w 0x13b45054c238e76 0x20be42b882e984b 0x2ef418080971845 0x253417d8bba812f)))) (q (q (q (w 0x16dc2f84097812e 0x2ef624c8bce90af 0x135a5e7c023099d 0x16543d54c2787aa) (w 0x2e8c5a447ab90de 0x30a636b83610dc6 0x28223c1c7c90f05 0x1cec04b4aed95da)) (q (w 0x30ae3718712812f 0x2534616c2ff1165 0x2d263718b48985f 0x30c64f6832d11a1) (w 0xedc20e8b1f0f95 0x269c1d789e2876f 0x2c7e2ca8a088f97 0x30ce012826d03f5))) (q (q (w 0x2e7a048c0270121 0x18f437b40418082 0x19be31c866e8def 0xfc21fac3a307e9) (w 0xe9c2dc43f18746 0xfbe1d183ee8b73 0xf32256c3a50959 0xe841e443cd8742)) (q (w 0xf2e1d083ca8793 0x194a1f9c3a307e5 0x18e456346538c6e 0x2e7e3638b5e958f) (w 0x285a592c6c71649 0x18bc3234a1781ea 0x191631786448c8f 0xb1a103c1d5040d))))))) (q (q (q (q (q (q (w 0xe6c1ef42c783ae 0x7960e981e487bf 0x197232fc6310cbd 0x184562465d8c62) (w 0x2b863678ae0958b 0x2baa328c6c90ca1 0x6f43f64aeb89d6 0x2e3e3678b8e8fdb)) (q (w 0x1c92601c6d31805 0x1b6450147258bfa 0x77635e81dc9407 0x2d225dcc6b71771) (w 0x1b5c58f4b498dae 0xe1e2758386963f 0x289a53fc69d14fd 0x1b2c5024a278d6a))) (q (q (w 0x2d562758b54940b 0x2bd2110c4eb0441 0x18c45ed4af58ab2 0x2cce4508b3297b7) (w 0xa530c6d914c1 0x1d3c00147518ea2 0x1d3e3c882448007 0x9123c8c7930489)) (q (w 0x1e7413242458f2e 0xb1e3d282c684cb 0x1072185c7b30615 0x1f6c20e47938fb2) (w 0x1e763ef841c8f2f 0x10723d2c7e10839 0x1f94222441d8fc6 0x11963f38464888b)))) (q (q (q (w 0x14d23d9c8070a69 0x213c34d45359016 0x1f6e429869a8fb3 0x1df234dc8510d35) (w 0x2184132477d90d6 0xc2e430830a84cb 0x1eca222c8610889 0x21843ec47b390c2)) (q (w 0x1da642587688fb3 0x14d2232c81d08c9 0x1f243bd4535903a 0x1d3e42c874e8ef7) (w 0x20e23c9c8590f25 0x216c3c847c990b6 0x1e5e42d87968f23 0x1ec23c3c8550f0d))) (q (q (w 0x21543e647b190aa 0x1f7e42288428f9b 0xa3f0c8451069 0x21141224003908a) (w 0x1e76422879c848b 0x1d423b2c8130ec9 0x204c3d247519026 0x1d9e3dd87668f4b)) (q (w 0x1dda3c4c7bb0f11 0x1eec3db47778f76 0x1e8e3dd87a28f6f 0x423ddc9890021) (w 0xe940084427884e 0xe861d08010874b 0x423f1c9030021 0xe8c00847e5930e))))) (q (q (q (q (w 0xe9e1d380108747 0x42210c4210021 0x247c008442d885a 0x201e4bf80108fcf) (w 0x42405c96f0021 0x2554008481392e6 0x20d64c88010903b 0x4241cc9950021)) (q (w 0x260c008484392ee 0x212e4508010908b 0x42427c97b0021 0x220c00848519276) (w 0x46462801090a7 0x10c2007c00f0861 0x3421840098012 0x10c63638bca801b))) (q (q (w 0x2a2242ac199165d 0x17f453048598daa 0x46c088881c90b7 0x18741de841a90c3) (w 0x3042441c49110d7 0x2ac2450c2ed16ce 0x27cc004800d001e 0x46c08883a0918b)) (q (w 0x247e0888ab09207 0x206c17c493b8236 0x8e413381fe92ab 0x84e1098619158a) (w 0x1bcc5b3835505d5 0xb34176496f8d52 0x18ac20c497383de 0x10f454c49778922)))) (q (q (q (w 0x170c2e2862f04b6 0x24f41ea894692f7 0x12841eb874a92ff 0x26a24c1c4db09b2) (w 0x105a4c3c9e5075e 0x44408d89030746 0x26460f682ec9313 0x298636689958592)) (q (w 0x2aba4b7c69d12dd 0x8ec11c82f906ee 0x84433086130bba 0x5d45fa81789513) (w 0x1f9a597c1790136 0x21425e5c11b0222 0x17ca5fac11b0222 0x13e44db4c118422))) (q (q (w 0x30de23a80be986b 0x30e614482910169 0x30ee1738c3302e1 0x2c5624e849b1629) (w 0x102261ec0d90975 0x76c2e24b6f96de 0x12e40688b82987f 0x299c50a86bb0976)) (q (w 0x80c10287949707 0xacc15382528407 0xa9e1ad8396840b 0x204a3cac57f1581) (w 0x16042d44ac181da 0x310e165814e9883 0x31164f982051119 0x15fc3ca8a590b51)))))) (q (q (q (q (q (w 0x49c47b4c478a8a 0x312e2a284b89893 0x3102626c57f0b51 0x284425e4c418a8a) (w 0x205c40a8a67145e 0x28c05d4c4f8b52 0x31362a48c4c98a3 0x314e44081af1181)) (q (w 0x207262ac1050999 0x315e004800d001e 0x31660438067017d 0x19c0048485017d) (w 0xd8c38a4485810e 0x317609388e298b7 0x317e439878302e9 0x27d2630c5510b5d))) (q (q (w 0x318e31786350dfe 0x1c023dac7b50669 0x319e1918c658dce 0x28d2634c3bf0835) (w 0x4a45e64a358da6 0xe741cc84b8979b 0x1e4c41b864698d7 0x31be12d8c6d8c5e)) (q (w 0x1fa624087930fd1 0x319214ac37b0529 0x9dc60d4c71863e 0x11842f14c7384fa) (w 0xd141a188d888c3 0x1b341a28aaa98eb 0x31e62da85c098ef 0x2d7a0bbc14b02ed)))) (q (q (q (w 0x31ba63dc6cd068a 0x18c43884c7d887e 0x9ec0bc4c7f8c6a 0x10fc2e0427984f2) (w 0x320e36989b89903 0x17c2642c14b02e9 0x128c2684c8787ce 0x322e24984149913)) (q (w 0x1c42203c055080d 0x32362c485ad08b2 0x95e32182570dfd 0x1c7a647c02d0741) (w 0x1b346414c918cc2 0x324e08288349907 0x3256251810309a1 0x197262bc96518ad))) (q (q (w 0x18cc2e04c979082 0x11342bc46338c5e 0x31641e64c99899e 0x28c24480ba9937) (w 0x1e9441d8644993b 0x2126424865c993f 0x328633282170be5 0x3c004800d1085)) (q (w 0x1b5432e4ca3938a 0x1c7a652c7150e2e 0x2d9c5684ca78d4a 0x28d436982cd01e2) (w 0x2c4658885ae95a3 0x20fc1ae86eb1949 0x12e2652c7971532 0x1a2c38b4ca98936))))) (q (q (q (q (w 0x1c6651787178e32 0x1012655c6ef0e19 0x40c5554cad8762 0x1702657c6d30686) (w 0x190421986fd15ae 0x122c46244338d6a 0x11341e54cb18906 0x3c4659c4cd099e)) (q (w 0x16345004cb5800e 0x10c40fd4cb791f2 0x17da65cc6c716be 0x1b7c2728cbb8cca) (w 0x1b8c5a04cbd8c1e 0x1e92660c58d197f 0x1f72661c5890afe 0x313a662c5890afe))) (q (q (w 0x312a663c55301b2 0x1c6440a4c4b8936 0x128c28184cc8e33 0x332e2a885a89993) (w 0x94a666c5590b51 0x217a667c2b50552 0x42668cb830636 0x2ea669c103020a)) (q (w 0x128c51a4cd58556 0x2ab41e6841699af 0x334e0788cd2955b 0x10422dcc63b0b71) (w 0x133a66cc4190046 0x29a425e4cdb81e2 0x306a66fc5a919bb 0x29643884ce18caa)))) (q (q (q (w 0x11d42d54ce38b52 0x1c42672c4130a86 0x28405d4ce78dc6 0xdec5fd4ce98556) (w 0x40c5c382ea99d7 0x33be3138b0099db 0x2692678c0d91771 0xecc5074cf389fa)) (q (w 0x288453386b50c82 0x33d62de8a24941f 0x33de22c84550bc5 0x33e602c80651039) (w 0xbe232fc83f0cbd 0x1ad46684cfb86fa 0x2f400e80ba99a3 0x162e2c585ac803b))) (q (q (w 0xbe267ec2010475 0x97c0f24cff8412 0x198430885f083cb 0xed406e84ba9a03) (w 0x1c7c32a85e4876b 0x340e38086e10d22 0x1c3c2f885eb0be5 0x341619486fe8bd7)) (q (w 0x2d02683c0cb02ad 0x1bda684c4f30b0e 0x12b218bc71b062e 0x3d455c471b819e) (w 0x69c23f85ac9a17 0x343e07a82ea9a1b 0x4fa688c6c5099d 0x24aa689c06b01f2))))))))) (q (q (q (q (q (q (q (q (w 0x47c4924d158c1e 0x346660c8bca9a2f 0x45c46f4d1b8592 0xb2407a8d189a3b) (w 0x1cec4984d199232 0x1a4434b8be69a3f 0x20a455e84c097cf 0x2f9c38285c10d26)) (q (w 0x3ec5e547058d6a 0x76c3ae82e097cf 0x348e1ea8d149a43 0x13c423f81970bde) (w 0x237c490887d0b0e 0x45c492806b00c6 0x349609f811f1796 0x249c5f3893116e2))) (q (q (w 0xf5426c4be79a3e 0x16aa694ca191a4f 0x161c68e4a239446 0x249c08f89251a57) (w 0x1a4c26d4d2d9a3e 0x286469184d89a5f 0x61c5b885a9102a 0xefc2a1892109e2)) (q (w 0x347c4938d11099a 0x34b45e586c517ce 0x24d43fd89329a47 0x45c46f87270e62) (w 0x34c61df892109e2 0x205450c8a031a29 0x345649384f10b52 0x34ce2d48a5709b5)))) (q (q (q (w 0x345469ac6271241 0x246c69884cb0a86 0x249c0c3849716e2 0x34b45e58be71a3e) (w 0x345668b873d1a46 0x2f9e68a813317cd 0x345a68ac47f0bdd 0x286426d4d238b0e)) (q (w 0x16343718af49a63 0x1b8c404886c9a6f 0x34e62ac83311412 0x4fa5f3cbe71261) (w 0x21f40798d3b80c6 0x237c0c78197117a 0x34f60c38bcb022e 0x13ac69fc6d71a65))) (q (q (w 0x348c08f89250932 0x24d469e811711be 0x24ca69ec72b0aa2 0x249c4988d3d0e6a) (w 0x34f65f389231a3e 0x1b7a68bc4eb1a2d 0x1cc44994d418c36 0x13dc2d485511a87)) (q (w 0x2d043718b769a8b 0xca42a88d171a8f 0x24c45f389230d7e 0x246c68f89270332) (w 0x348c4988d431a7a 0x2f9e68e8d1f124e 0x2fe268bc05f0749 0x1b440fd4d1d8c42))))) (q (q (q (q (w 0xb340658a17141a 0xe45ff82e70fce 0x3d40df8acf0686 0x2b3e2c38d32942f) (w 0x2f9c48c86c71261 0x11fc6688aa49a47 0x15443138921075e 0xb343f34aa58bf6)) (q (w 0x4fc01c88a100c6 0x1b7a69ec0f5037a 0x285c48d81ab154a 0x2bec3138a6c9a93) (w 0x24644918d431a92 0x348c69e887d1262 0x246468f89271252 0x186c5364d2397ce))) (q (q (w 0x348c5f38d189a7b 0x45403187e69a33 0x348e0da813f021e 0x35166a2858d16ed) (w 0x351440b8cd11a85 0x248c4908afb075e 0x154c53685fb0c4e 0x22f469e89290346)) (q (w 0x249c5f389191a32 0x1f9a668c9231a3e 0x45469180f901d2 0x246443e8cd111be) (w 0x2a944994cd197ce 0x186c3988afb1252 0x68c53689230c4e 0x346445e8d1f124e)))) (q (q (q (w 0x24c46688be71232 0x2a945b58930954b 0x2bee2a18d32954b 0x3f45554cd1892e) (w 0x2f9c48c8aa50da6 0xbb40168bca9a33 0x1c2c52484cb0d5e 0x2a9436980fd1a32)) (q (w 0x7ea5e5cbe71232 0x2dc268cc02d0b9e 0x183c10d4d238c36 0x9340fd82f9000a) (w 0x58c1aa8d1b1036 0x2dc46928d190996 0x2d9c17682eb124e 0x24c407e86d30592))) (q (q (w 0x2f9c48c8aa51a3e 0xe43f34d1b9796 0xbac1ca8be5027e 0x1b4c07e86af094e) (w 0x1ac42e681fa9a4b 0x4fa2e6c2ed16ce 0xb242e64d3d8072 0x15e429d86d301fa)) (q (w 0x2f2c50b8c03089a 0x346c6928a491a3e 0x285e5f38919154a 0xb409f839505cd) (w 0x34946018a170046 0x246455280fd1a36 0x1a4c6994a1797ce 0xefc5234aa59682)))))) (q (q (q (q (q (w 0x2bfe08b8afe948f 0xbb45e5cb6703f5 0x346e53387d297cf 0x349650b85251261) (w 0xbaa6a2c4a509a1 0x16dc3c64d498da6 0x353639e89309a97 0x353e32681f50bad)) (q (w 0x17126a8ca191849 0x17ca6a9c4bf05ba 0x354a6aac5f1008e 0x354e35d8a67142a) (w 0x2d2a6abc7311261 0x280c5288b4b8d76 0x1a441fe85e69ab3 0x20c440a87010b4e))) (q (q (w 0x200450c8a2110be 0x126435b8a030ffa 0x356e1ea86d90aa2 0xf5457f8d2b166d) (w 0x1264274892b0db2 0x249428e89230aa2 0x24cc4988a170a22 0x24846a6891b1aae)) (q (w 0x2bfe68f89271a4a 0x18fc30485b70eb5 0x1c1c1d489291a57 0x299c510885f1696) (w 0xa1c05a4d5d8d6e 0x3d45554d5f8142 0x24cc18d832d117a 0x1b1c6a6891b1aae)))) (q (q (q (w 0x1b5c5044d619262 0xe2c39389351ac7 0x357440b886d0b52 0x12642748d611abb) (w 0x249428e89230aa2 0x24cc4988a170a22 0x24846a6891b1aae 0x2bfc68f89271a4a)) (q (w 0xca46ae4d619a5a 0x2bfc6968d611232 0x249449184990aa2 0x24cc49885110a3a) (w 0x24846a6891b1aae 0x249c50b84e91a4a 0x291c6884a179a3e 0x136c49084970a32))) (q (q (w 0x85c49586d907aa 0x2d9c1be82f909b2 0x22f40818ced164a 0x16a42a885591246) (w 0xb240d4892f09e6 0x24c417e89190d8e 0x205c3fe8a171132 0x332e27c8cca95ff)) (q (w 0x13a427e8d350dbd 0x24c417e89190d8e 0x1342692ca171132 0x125c0908125191e) (w 0x1b8c60584db11be 0x2bfc696c9350dae 0x40c5928cc9124a 0x16a42a18559117a))))) (q (q (q (q (w 0x21b466589231a4a 0x1b1c0d487fd102e 0x226449882fd1232 0xa4c60b4aff942e) (w 0x48409287e68527 0x1fec49488df03ee 0x24a260bc6890d6a 0xd745ed81f70c86)) (q (w 0x1c446b1892b0fce 0x237c4388ceb0242 0x23f426d87fb0dea 0x1b8c36b82c9123a) (w 0x21f41558682923b 0x146468c89211a1a 0x13cc59284cd09a2 0x34963638cc9124a))) (q (q (w 0x1fec48e812511bd 0x1bfc31f8d25092e 0x288449a86e3182e 0x2c942aa854715fe) (w 0xa4c175831b16ce 0x11d4164892f19da 0x332449284f30b5a 0x150c2ac88bd0206)) (q (w 0x24c417e89190d8e 0x247650b88990352 0x60c0be802502d1 0x129c38f812b0fce) (w 0x1c9c48e417d8d4e 0x2d1c26641839262 0x854495817d07aa 0x2c941be82f9042e)))) (q (q (q (w 0xa4c0818cc9124a 0xb24363892f19da 0x226449882fd1232 0x28bc26c8d2d142e) (w 0x13cc0c188151432 0x40c5928cc9124a 0x1b1c2a18559117a 0x226449882fd1232)) (q (w 0x13a460b417d942e 0x33242668183924a 0x60a353cb250d8e 0x17342e48d1116d2) (w 0x1a9c2b686f70d62 0xb241758355126a 0xe0c37c824d0d8e 0x1ad449481f7048e))) (q (q (w 0x13cc60b4183964a 0x60c25189250b93 0x2c94175831b166a 0x246449886c70592) (w 0x24d450b889905fa 0x24942e48b348307 0xd54094832d173e 0x41408187e7117a)) (q (w 0x1be449a8183018a 0x24c41c1824d048e 0x285c44c82fd1232 0x31408287e68307) (w 0x1a243498d088b93 0x237c27986d91a66 0x17360918121124a 0x288449887270305))))))) (q (q (q (q (q (q (w 0x2dda0c1c17d15fe 0x306449486b5166a 0x33b445e832d020a 0x1a9e363892f0592) (w 0x94c49583131a95 0xbac5b385cd03f6 0x6a42e487e7164a 0xb2467688bd065a)) (q (w 0x60c35386c7125e 0x24c457f8a2102fa 0x285c44c82fd1232 0x2b405a887c8b93) (w 0x1f41c68131052e 0x207c0af87c70ee2 0xd6c40d85a901a2 0x249417c81cd09e6))) (q (q (w 0x10c01f81250072 0x6a42d285c90252 0x5f457f87790df2 0x60c67688bd065a) (w 0x1b1c49783830592 0x226449882fd1232 0x2d9c55d40ad942e 0x2c7c25e893501a2)) (q (w 0xbe446f849906b6 0x4a40218125124a 0x246436382c9125e 0x2bfc533893105fa) (w 0x28bc2a886b709f2 0x2b44918ccb102a 0x5f650b88990352 0xb24175831b1a8d)))) (q (q (q (w 0x24c417e89190d8e 0x248c2a886b709f2 0x285c44c81a9015a 0x1a4c59384308307) (w 0x34406284bd0fce 0x24c417e89190306 0x13e457f8a2114ce 0x154435b8a171132)) (q (w 0x2b60be80ad1246 0x350a0bec6d91415 0x3082056c931015a 0x1a4c69841838592) (w 0x1b5c2d68855102a 0x17361d78c3c8b93 0x3552353cb2d0b51 0x31b23bcc6090b6e))) (q (q (w 0x298c2f1425f84be 0x2b45b547e789b2 0x1bd426c40ad9262 0x136453185e690fb) (w 0x20ca44cc2f90402 0x189c5b4483390fa 0x22f636b8bbc90fb 0x188448ec50d0dbd)) (q (w 0x24ae39389308c43 0x2f8250bcb4f0829 0xebc5594aff8a1a 0x163409388de963f) (w 0x2b449589350ebe 0x13fe27f8aa2815b 0x358a3afc2870435 0x11427348df90e2))))) (q (q (q (q (w 0x12645f184be9257 0x2c940ed885a965b 0x1aec1d78b2d01a2 0x2cb61ea86d90932) (w 0x17325a3c34916d9 0x3fc60c45cd89f6 0x2b468f8926969f 0x13dc1d784ba815b)) (q (w 0x2dde24f8d3296d7 0x1ac25f0c5470afa 0x305e3618be38b6e 0x3086264802b0999) (w 0x1a45744c3d8d8a 0x154435b8c6a95d3 0xbac1668c8e98d7 0x33262688c6d85ce))) (q (q (w 0x342606c85530975 0x16a260ec5951839 0x13ac2c285530346 0x161c0c78d329a3f) (w 0x4041df84ca9a4b 0x34d613781f89a5b 0x2baa6a1c3bd099d 0x12e44ba87ef1432)) (q (w 0xe741cd84e90a22 0x13e46844d478732 0x133422684ce9a13 0x353615e823a9a97) (w 0x2d7264ccc990999 0x6642d44d578d8e 0x358636382ea9abb 0x24ae25185031255)))) (q (q (q (w 0x17aa6b2c73b12f1 0x149454645eb8cc2 0x35a602e823a9acf 0x132c357870b05d5) (w 0x35ae28d80fd1806 0x2e926a1c6cf1a85 0x14145d2c6cb01ee 0x120c20d4d6d8946)) (q (w 0x35c60c985a89adf 0x35ce07e83bd0995 0x350a6bac4a70999 0xf9c2fb4d77894e) (w 0x1b8c4264d798c32 0x35f652d87169af7 0x236247808d017d 0x139a6bfc5870b51))) (q (q (w 0x146c6b943f187e2 0x2a8e3658aa29ae7 0x25ca6c0c6ab0ba9 0x17524b9c6d101d2) (w 0x1a8435585db1a6a 0x361610882389b07 0x262a6bbc0eb1aed 0x361e4c5861b17f2)) (q (w 0x25c46358731131d 0x262c291851d12f2 0xe6c26e87fd14ce 0x25d46c384e9073a) (w 0x1c9c4c94c6b823e 0x31ac36b898b1b0f 0x254a635c11f12ea 0x1cf44c9898f070e)))))) (q (q (q (q (q (w 0x1f626c4c7270e62 0xb0444c42d985b2 0x358c371835b0fb2 0x21c4398898f0d6a) (w 0x161459487fd0dea 0xe741cd87271326 0x2dc2160c6d9073e 0x25c44b6839f8c4e)) (q (w 0x25c244cc4eb09e2 0xb042fd8b711b12 0x264a160c8990736 0x263c39e87270442) (w 0x25c41cd873114da 0x8864c0860f16e2 0x263c2a88d471b0d 0x25c435d82210e62))) (q (q (w 0xb044c0860f16e2 0x886635897d1316 0x3594110811f12e9 0xb0603a841a8443) (w 0xbb2110c2211315 0x2dc244cc0fd0da6 0x186c5fc496d8c52 0x26062928d1c92fb)) (q (w 0xbb2223c4470d05 0x7bc635c2c90da2 0x54e0a983189a8f 0x18646b2c06d0471) (w 0x362603384129b0f 0x34004800f1025 0xde46214d8b936a 0x3a407c881286f3)))) (q (q (q (w 0x36362888bf89887 0xb2c1744d8f8c36 0xf6c5754d9183de 0x2a0e1508a829b27) (w 0x365610682a50475 0x154c3e9818f1675 0xf5410f84049677 0x1b8c512421f8e4a)) (q (w 0x7e26cbc6b70aa2 0xa041034d99805a 0x29ba6cdc5e30bce 0x40c1764d9d8b6e) (w 0x338a6cfc6c50592 0x21e26d0c5510dc6 0x2c126d1c1ab0332 0xcfc6554b058352))) (q (q (w 0x38c3a94cab84a6 0x154442f4da581aa 0xa400f82349b4f 0x1b8c1988ad89b53) (w 0x36ae197870095b3 0x36b623f81970b59 0x245a6cec60d1b39 0x1bd45054daf8e4e)) (q (w 0x1b5c2c2869b1b63 0x7640eb849909d6 0x36ce39d890a8d37 0x1c9242dc49910b5) (w 0x2412419c3d51066 0x1a6c483883319de 0x1b8c39d890b0b0a 0x111c1e54db583aa))))) (q (q (q (q (w 0x15641968b40888f 0x36e610882f89b6f 0x13626ddcced1175 0x185c6dec5f7079e) (w 0x36d4437890f1612 0x24341ad86b51412 0xa4c1048d4705f2 0x241c45d8ced0206)) (q (w 0x24442d48ccb0ab2 0x1b5c27986c70592 0xc0405681a90b0a 0x15641048dba9b6b) (w 0xd6c1c28b3505f2 0x136c50489070d12 0x288450c8a2f1416 0x24446da8817102a))) (q (q (w 0x1b5c27986c70592 0x36d618080ad0b0a 0x241448784f51065 0x18b430b8595121a) (w 0x225c11d89090c46 0x75408d80390252 0x36fe07c8c189b77 0x79c6e0c30111f9)) (q (w 0x245c55d834905d2 0x242427784990ff6 0x4940c1812911ba 0x40c07f89070fc6) (w 0x245436382c91222 0x245a6e1c0c50e62 0x79c1188abb1b76 0x237402181831222)))) (q (q (q (w 0xa245644231824a 0x8c45cf8235061a 0x244436f8301015a 0x60c02180390d8e) (w 0x2e7c13482348463 0xc040568abb03ce 0x14544858db5122e 0x10c08489090462)) (q (w 0x140c180390252 0x370c062812d1222 0x36a2118c731122a 0xbdc5e48ac984d2) (w 0x16e433d85d89793 0x28ac48484e30d62 0x36ba6ddc90f0d6e 0x147c484890b1b6a))) (q (q (w 0xc4c6dd89050a1a 0x1b7c11e826906aa 0x2f2417c82110c52 0x3441c186c70592) (w 0x7c014802b0862 0x1f8c08289070abe 0x1cc448a80c50462 0x8c66e08dc31176)) (q (w 0x2e5a5e4c6291b81 0x8443f18a7f0b72 0xb2417580430412 0x2c940f68d470d8e) (w 0x242409187e2972f 0x245c11d8db50072 0xbe41868abb155e 0xc0405681ed172e)))))))) (q (q (q (q (q (q (q (w 0x242c5b389111792 0x2c9416482eb0e76 0x8c43638731122a 0x244639e89008463) (w 0x35ec48b42318462 0x2f2639f890a972f 0x24126bdc36d19fd 0x16342d44db58c4e)) (q (w 0x1b641ea85e69b77 0x300a6e0c1d903aa 0xebc4838dc38a3a 0x1f642e284970752) (w 0x7640e981d7142a 0x370408f89089b8b 0x241435a8dc5105a 0x17ec30d8627121a))) (q (q (w 0x24543718231112e 0x245c48786d50e62 0xe1c4804dc58e4e 0x242448283d50e7a) (w 0x2dc42888525120e 0x1b1c4878dc50dbe 0x8c444b8731122a 0x1cec4858727122e)) (q (w 0x242435b869a9b8b 0x1b7c5b88511120e 0x1b8c11888970d8e 0x1cc448a8727122e) (w 0x3714307873b1216 0x1b4c08289908463 0x26462808cd68d37 0x335e0d185591a65)))) (q (q (q (w 0x29826e2c3af0b89 0x4443f14dc781f2 0x8c448947e38236 0x7b400f82388463) (w 0x372e28d8a349b93 0x313a5efc21717bd 0x37362a9858d031e 0x373e24a81c90179)) (q (w 0x225a53cca7909b5 0x37046da4dd1823e 0x1abc1764db58bf6 0x128c2808d429b83) (w 0x37562928a6c9ba7 0x1b7a6ebc44f0791 0x16143884dd98c52 0x154459f4ddb8dc6))) (q (q (w 0x377623f85ae967f 0x2b4265dc20d1975 0xcc445d4ad1894e 0x75c06880f705c2) (w 0x8c447f86b903a6 0x13342a187009bbf 0x23fc35c86c50a3a 0x1ea46ef8a210462)) (q (w 0x1f6424b89071226 0x76411888ff0d72 0x11b41f74de183ae 0x161c68a4de38be6) (w 0x1fb446e887b032e 0x11bc23387e3022e 0xfdc26a83cf07de 0x8c3f147ed8236))))) (q (q (q (q (w 0x244c28e8d11027e 0xcc448088bb037e 0x1ea46ef8de10652 0x1ae43ec8497120e) (w 0x75c0ec823111fe 0x8c417e88fe8fc7 0x13426efc91110f7 0x17ca6f0c6cf077a)) (q (w 0x377c4894de58d3e 0x1f8e3f18ddf912e 0x23fa6f3c1931afd 0x23f26f4c23105f6) (w 0x21ec6f4889712da 0x37ae39589009bd3 0x244c37189171bd2 0x23723f1c9070fc6))) (q (q (w 0x183c5b84de9822e 0x243c6da86de9bdb 0x1f8c416851d1bda 0x377c48389130d8a) (w 0x241e16782f88fc7 0xcc4070855f1759 0x23fc35c81d303ae 0x75c5d64db58462)) (q (w 0x8c447f86b903a6 0x2eb639e891283a7 0x2d2c3f78727172d 0x1ae40ec81d70aa2) (w 0x13b46d9823111fe 0x2e5e48987e30932 0x61c0d68acf11b9 0x22ec17d88fd14aa)))) (q (q (q (w 0x13ac0e98db501a2 0x241439d890b0aa2 0x23fc1948499172e 0x244c5d689010462) (w 0x161c6f441d38fc6 0x1fb46ce890f1ab6 0x242c45d82fb11fa 0x75427485231b6a)) (q (w 0x240411888ff0652 0x260448287e3175a 0x350448981d3121a 0x244c0e9890d0d86) (w 0x75643d8dea83a7 0x12f448085511791 0x126435c87ef10f6 0x13bc11888ff01be))) (q (q (w 0x1b8c0ea89168fdb 0x7640eb87ed109a 0x8c447f84990d72 0x244c3f181d3112e) (w 0x756290881083a7 0x74c48a87311225 0x75e21a856683a7 0x323422a86931651)) (q (w 0x8c602283ee83b3 0x74c48986d71b5d 0x159e30785ea83a7 0x74c484887b1ba1) (w 0x1a409f41d39222 0x74e0e989128bd7 0x310a110c221113d 0x146c6bb47e381fa)))))) (q (q (q (q (q (w 0x204628988828fdb 0x2d1a43dc6d31929 0x1b4c62a48838da2 0x227e3098d94912f) (w 0x32ea45dc6d11b21 0x1bb44b748dd8c26 0x23fe3698cb491fb 0x283a12bc6b504ad)) (q (w 0x13f468649018ab6 0x242635c8ad8920b 0x84a42dc4ed10b5 0x1adc42f4213800a) (w 0x10ce21a843290bf 0x3322485c6d319d9 0x1b4c6b5490d8da6 0x244636b8a78921f))) (q (q (w 0x1722489c19d198d 0x10a42d145c98b0a 0x129c47f459f8b3e 0x23fe36b8dda8b47) (w 0x84a42dc6bb10b5 0x1ae469c421380c2 0x244e27c8912922b 0x2ab248bc4fb1659)) (q (w 0x2ac24b7c4170056 0x5b2507c93100c2 0x1072226c44d08a2 0x1712228c5450a9e) (w 0x20ac3ea8827043e 0x12645a587ef0fea 0x29e635d85b509da 0xf5427a84a109b9)))) (q (q (q (w 0x3e44304acf8db2 0x2cb6311823695b3 0x2d1e01685cf0795 0x1741d24b979a96) (w 0x2eb635780211142 0x178a5e4c6d913d5 0x310e2da85e387aa 0x23e262ac6ed0d61)) (q (w 0x83c11c4c95822e 0xf5426e4cb580ba 0x2d5c25c4cbb8db2 0x2d5e5108a670ab6) (w 0x2262663c0f91a75 0x2f2e07e86d31796 0x3302664c2c90d35 0x15e42684ced8ab2))) (q (q (w 0x3436210842d0742 0x34e62c685871395 0x34e4475858511f5 0x1ad466089fe9a77) (w 0x2784397818f0ab2 0x4446864d4191ae 0xd0c1a286d30236 0x27f26adc0fd1992)) (q (w 0xd1418d88f71a82 0x129c1d281150686 0x14742748cc91ab6 0x10c1c982349a83) (w 0x7bc17686af1a1a 0x1b4c09e8d4112e6 0xd0c1a28cc901fa 0x1b4c5d68d0c8727))))) (q (q (q (q (w 0x295c26c4bad81fa 0x1b4c1c98aaa9a83 0x82c11a439381fa 0x35ae088884e9ab7) (w 0xe4e1c98cc90236 0x332411d8d691759 0x2eb60f78343068a 0x8be1c8822f027d)) (q (w 0x8ec5d680750b45 0x3f41c9822f03de 0x2a0c6ad8252845f 0x3264686842f00ba) (w 0xcdc1a186af059a 0xb9c1768341068a 0xe4c66480fd0da6 0x2eb61d28d0c8723))) (q (q (w 0xe441138395027d 0x1b4c555839301fa 0x1745694c9981fa 0x352c26783a10796) (w 0x1b4c17586af059a 0x7bc1c98cc901fa 0x168a686cc990722 0x8cc08d8bad15a6)) (q (w 0x34341a28343045e 0xe4c1c881ef1932 0x8be07e86d31992 0x34004800f10a5) (w 0x295c50543919116 0xe4e2a884eb0b4e 0x330252bc32b0e01 0x148c4d589bd0aa2)))) (q (q (q (w 0x16aa5d6c4e90a3a 0x29cc1c681790156 0x219c43287c70f06 0x2ae0ca8361166a) (w 0x2ac2a8896d1355 0x4fc0e089bd1a72 0x23ac4e58195175a 0x300403480f3022e)) (q (w 0x2eb40cc89bc8157 0x221c0de813f0a46 0x23ac07980690156 0x2ae4e581171802) (w 0x136a5d6c3bf1b11 0x121c0044c998b22 0x1aac2684487891a 0x10d42d4448d8d3e))) (q (q (w 0x74c5814d0d8b5a 0x5160e981449607 0x2f6a040c1d30101 0x74c1014bdb83a6) (w 0x25ee0e9897a8407 0xa3a2c1d30e89 0x74c58a400383a6 0x1d4e0e98752962b)) (q (w 0x1d423a5c1d30e95 0x74c3cc475183a6 0x2cbe0e98b2e8f33 0x1d3a3cdc1d30f35) (w 0x74c3c8474f83a6 0x9160e982448f23 0x32924c1c1d31305 0x74c54c4ca583a6))))))) (q (q (q (q (q (q (w 0x74e0e98da49533 0x2a6229bc5370b39 0x1a3c5c44d3988ee 0x2e2608f88b28d1f) (w 0x1cc44e34d5b8e62 0x271a6adcd5b1ad3 0x229a282c8b30a0a 0x141628285030a3a)) (q (w 0x356c4fe896d1169 0x12fc6c787ca9ab7 0x35de45a89c91372 0x36261fb86870e62) (w 0x27842f3861f19f9 0x1bc1d783f907fa 0x26dc459888d097e 0x19745018d5b1b12))) (q (q (w 0x1fac41f829b0902 0x343422c87971532 0x1a4434386310b5a 0x120613e82970442) (w 0x1924327802d03fd 0x18ac341823d0836 0x1fae2758c0c8c9f 0x132461080eb0741)) (q (w 0x83c2b584a5099a 0x18ac327823b1962 0x8ea2b5c6cb00ea 0x308602e864f841e) (w 0x33f64d284f11819 0x1fac4db84e90ad6 0x195445989fd0ad7 0xd8438b82971412)))) (q (q (q (w 0x35544f647eb8b1a 0x356e36f869f0d82 0x27226c4cbbf03fd 0x26e42758d91823e) (w 0x365636086c5116a 0x18a46d2c4e90dbe 0xe3424087eb1b5f 0x20ac55e8a730f7e)) (q (w 0x1e9c3d687a91432 0x282438b8a110332 0x163438a86eb0f2a 0x28246d7448186c2) (w 0x22923d3c3610b1a 0x5e23d6c9ab0a22 0x36be2d6881f0f06 0x1c5c32e847b08c6))) (q (q (w 0x280c4d54db38b1a 0x11446274db59482 0x14742888db49ba3 0x376e52f8b609b6b) (w 0x36d450185051149 0x28646e88ddb1482 0x195c5ed8d0d102a 0x28440cc829f1b66)) (q (w 0x88434387951412 0x1e7c3cd82fb05fa 0x18c413e8791107e 0x163438a86eb0e2e) (w 0x9543d3862906c2 0xbec056848105c2 0x1a1c34782d305fa 0x1e9e1b0858d0e2a))))) (q (q (q (q (w 0xbec41fc6290159 0x36d639888b49b67 0x37466ed8b610a3a 0x163417e8a091b66) (w 0xfe45754ddf86c2 0x22d429289a71aee 0x1cc427484bf095e 0x286417e84e914ea)) (q (w 0xe343df8a670f7a 0x11441d984c094eb 0x278c0f0879b1532 0x195c32c873117f2) (w 0x19545088a751ab6 0x1e5450487170c62 0x1a1c17e82210dd6 0xe343df8a670e2a))) (q (q (w 0xb843d38ddf0c52 0xbf417d80ad0902 0x1a1c34782d30332 0x1e9e1b0858d0e2a) (w 0x11f42e0843f0b55 0x19640f08a99075a 0x27ac4d289e10cae 0x29cc309862b0c3e)) (q (w 0xe343df87c5142a 0x36b23dfc5fb0c62 0x235a53ac58d0fd6 0x13040af89b71ada) (w 0x280c21f8443138e 0x299c50a8a190b82 0x207c40b88150ef6 0x27845ed83ad14ea)))) (q (q (q (w 0x18ac30f89eb134a 0x28440cc829f0c26 0x88434886870f2a 0x17ec50489fd1166) (w 0x9f431887910f3e 0x163438a86eb0e2e 0x1c5c3df825506c2 0x88437586910f2a)) (q (w 0xbec056848105c2 0x1a1c3d382fd05a6 0x6642c6868f0e2a 0x1a449d44c186c2) (w 0x22cc14b823d0f7f 0x110412e8a9894eb 0x269423f85ab0166 0x3032059c04900ea))) (q (q (w 0xefc20b425d9406 0x138427583cf136e 0x136a220c98909b6 0x2694606844109d2) (w 0x195c32c80b304ba 0x22cc11086310b1a 0x9763df8d848167 0x223403782bd0479)) (q (w 0x29cc12e89eb0166 0x1f0c3e28a190ed2 0x130453a838d0f7a 0xb840ed87a71166) (w 0xbf417d80ad0902 0x1a3c508819905a6 0x1bac34387950e2e 0x2ce1b0858d0e2a)))))) (q (q (q (q (w 0x150c4db8aa3138d 0x16ac27484f709e2 0x22344d2847f1b5a 0x203a12ec06f00ea) (w 0x3212220c1d70f3a 0x20340ad81d701aa 0x116420e87930eee 0x56e2d485ad1a1a)) (q (w 0x29cc3de877d0c62 0x339426541d78f8a 0x26944db83cf077e 0x271c27884eb09c2) (w 0x75c274811f1276 0x3443e28a7304ba 0x136c606425d93fa 0x9741c682970ad6))) (q (q (w 0xb4c58488b313fa 0x1c5c32a8a110332 0x2cc37587951412 0x163438a82fd0442) (w 0x1fac0ad425d86c2 0x1f043c08819071a 0xb4c17e822104ba 0x282438b86310332)) (q (w 0x163438a86eb0f2a 0x2b20adc0b306c2 0x56e0ad825d85f6 0x81a240c62d16d1) (w 0x30c01a87510f16 0x5d2260c17502f2 0x1ddc64240c38186 0x18a46ed44e1883a)))) (q (q (q (w 0x1d2c3b98c848ad7 0x18b457345ab8442 0x15ac2578da50e62 0xbf4274815b1412) (w 0x15ae1b0858d04ba 0x16b4686845909c1 0x201450c8783102a 0x138606a80e10c62)) (q (w 0xf5c32e874b1081 0xf5e5018b2908be 0x16a42d6845908a1 0x74c2d5877d102a) (w 0x35407082210c62 0x11646d745ab81c6 0x205a347c58d08c6 0x343423e83ab088a))) (w 0x1e74228825b04b2 0x9163ba8777048a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(14,7674638256168252850309),(32,113260906135695),(35,1121523314164293729),(64,3166850113202627131669033295454382120826470417),(70,7563957791726800871560),(72,108313439240333),(75,1843241),(85,345768261353896410756052347977536505389116),(86,1376296),(89,7748194941031807228286499360595988),(97,86441664369572614550757395),(115,1135012671898681500),(162,2150128559605231334346751075393563),(167,75564874335441879278280861),(169,75564874335441879278264467),(173,7748494525242172291814973717782559),(187,389329884951174371177438968872876080513038),(190,12618036868861905264725),(193,12752167047),(233,15089819494550180372486),(234,8301940149613870915732),(235,240212044974121274607297581897582886385522780544426005),(236,520009949623907065356184682592640187359264),(238,107598124629397786098835497),(242,10773389459995748507652),(249,99517413433477),(257,2150190453584585897409895756611588),(258,1053948428160475281),(259,1324083581899038726),(265,8523422693281852891271),(271,487338849888236706186831970438570788069413),(272,548888),(279,8265100717857529208985),(280,117661570236615),(290,211775424772759929722171727258828197551084114339545120),(299,14020088513049668231213),(302,11274821685),(303,37480722203628425615786021),(306,126034501461787381667758092),(316,10551960975468025610271),(329,16040476847),(330,8781442908838572581009),(334,74961370746404434629689413),(339,869298093987987519),(352,70125667467947571225632921),(355,1801471740275482642),(363,2555846082063747991168796903096350),(364,8458066897759923964227587458506773),(371,103366241058964),(376,136901278269492),(389,126035017979635242799349786),(392,544759509646406076895413289100),(395,138555311210687),(412,1053948428361777309),(415,1139539361270186141),(419,15975276702193544232968),(425,7896161325634938413108),(428,1121523865665052825),(437,1053948428495978655),(440,140200686010534),(441,108203214782563847118823494),(444,77078245219249011094184093),(451,38388006895679902000398401),(456,981897982155816976),(457,37783285731459403904360528),(463,136903493492889),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(474,102762421323925919113617413),(475,2150183033198643116711202311913476),(476,8560262144832491298952),(484,954875284611965060),(485,1026932878649892996),(486,1026937276964839556),(491,31241013746369646280283227187451565301168724918276),(495,12027736546106405347334),(503,963883583378350214),(504,569519521424225367597751271558),(505,1035945575462789254),(506,1035945575865442438),(513,3121495),(515,812120101089506725772310945817),(526,15053020595190753755202),(528,112709740839044),(531,113809252466820),(534,120406322233476),(536,136901815607429),(537,37783433336941040001228877),(544,20605184100368234344513846969725632540),(547,589330793883514454853947883652),(550,7564052382712339865754),(552,123314344747336099095494722),(560,886400735277397600364078424134),(562,129661352860747545828704270),(565,1148555359906676895),(576,1121514519011074217),(578,4746623650774252489188737853563013),(579,8634089656273022886021),(582,1022438075987951764),(596,9003029041897000100018),(598,981902380739747986),(605,12544200349672429617172),(608,389298647525296627273611646521619211526148),(609,16711139452),(613,990910679573102740),(617,9261364524272049627284),(620,1540282755513507910),(623,12618009843414641926169),(624,256673211790826933276550863967755452430112948465426453),(639,9003024538847128756372),(642,119311306506264),(647,119307279974472),(666,129661795582611912733114394),(667,8265145769249180598430),(691,140204444541154),(693,7748194941031807336375639666499615),(709,106389051190798420002734111),(716,53199193175658590463164552),(717,1148548761561579679),(719,1144037465621446814),(721,8412688192242479177875),(725,83068922454723733852556363723736957910524485007745030),(728,8302030247444471775368),(732,15436906723),(740,314466089676631058707153944607),(742,102762421323924269040902169),(748,1062977070777794724),(750,1071984270166614182),(753,886400735498763035597200875593),(756,108203546823956623799140390),(757,7969754636150751002757),(758,20771540461078911365075845027415531580),(759,29319919509905216216023072),(784,1121530463003533513),(793,13134604256868827963460),(802,1639370194458083372),(803,1639378441399271468),(807,1044931881915711623),(808,9335097462319832473764),(809,1135037413527748780),(814,1648378493358686254),(815,1765480330611507246),(823,1144045712428351662),(839,314470321249045606285707575327),(845,959366238378991749),(851,2576168112700238546999185020272672),(888,8449599696438547349637),(890,3514711),(891,1144052860663316666),(898,63140865368410444705342629295335899156),(907,1720444884026638398),(908,1589840494832894014),(909,119861130461395),(914,13208332683068834390054),(930,1751936540138848260),(931,1134999473396129817),(932,1098981675319402643),(933,1787965337157812228),(934,93394131665628081068408852),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,9924825742699498405954),(939,15384998937023700566036),(940,314473646569812802011128143903),(941,9187541525778134745284),(942,3547445),(943,1035925232349929606),(945,1067480666378371208),(946,3318031),(947,3350799),(952,3547417),(955,3350811),(956,1121527164602982497),(957,3547421),(958,3383583),(961,3547423),(963,3252517),(964,3350821),(966,1126034062429560979),(967,3547433),(968,1769972931565568044),(969,14352044320389790793794),(970,14093884494344469831742),(971,14499618272979467206722),(972,1819512527466643500),(973,1842030525603495980),(974,14794766178158820032578),(977,3350833),(978,14942340130748496445506),(980,3416373),(981,948300457841202021045948170271),(982,9187455946380500697112),(983,2352999700990719471290939779293204),(984,3252537),(985,126035018123768025208995866),(986,117268165960611931365933084),(987,3350845),(989,129202415255684),(995,3547457),(996,3219821),(997,9298185943824139460677),(998,3252551),(1001,102762273731957281459183645),(1002,3481929),(1003,3514697),(1004,126035018231867610875183154),(1005,130568490055422470280331314),(1006,14610298737421724516418),(1007,3285359),(1008,3285353),(1009,815235655193903188),(1010,80273342496875),(1011,2393596711475411674350242604179526),(1012,262470492148165809933201719312),(1014,1031441426146336915),(1016,9002984003701568995476),(1017,314466089824209518745889587232),(1019,1053948428361834670),(1021,38388006855147505152696351),(1023,1148555358832672879),(1025,116558500888606),(1027,1026900988382969956),(1028,15385147574505182036028),(1029,900800198816596040),(1032,1031448024021803144),(1033,954843394345042004),(1037,623995531359238162279860240532),(1038,864771401797632064),(1041,2924873),(1042,3449189),(1043,3481957),(1045,3383655),(1047,3449191),(1048,3481959),(1049,31133566520766339901628454),(1050,1134987379439861884),(1052,1143994578694602878),(1055,16712015912),(1057,963850593599782998),(1058,1035908187637710950),(1060,1837529677708247086),(1061,684627416702812184),(1062,124826092412252981700476978),(1063,1008886589873487968),(1064,810728206269186100),(1065,657604719426961424),(1066,314473646569853334957396074527),(1067,1071984270167023814),(1068,945861452730423278777357828158),(1069,3800484190580992712740),(1071,126035128795223068785541180),(1072,105563385004096),(1076,16644841598),(1077,8449581680390435315848),(1085,8117535783463230546077),(1086,136903627808969),(1089,125906229502109),(1099,8117540287063797440645),(1100,959366238378950809),(1103,127005338443912),(1104,73752887527039391577047177),(1117,1031427681311695017),(1118,314471832295657679477908611092),(1122,136354073264332),(1134,127006881996969),(1135,15790984952973837918270),(1138,711649014467035166),(1150,9408969986663605567636),(1151,14093884498193632993367),(1152,15385147562958430838861),(1153,13221699716),(1154,12986944728737324933137),(1155,12752216230),(1156,14020097521897922011165),(1157,8634035592734449189021),(1158,66498779337639292866560134),(1159,9335011878531736445081),(1160,115465033918161135642280023),(1161,314471832406347149468475039769),(1162,314474553264218049226603929629),(1163,616548847257941129450912030745),(1166,1121530463204860105),(1167,136349710598276),(1173,1121518367436087431),(1181,16644251780),(1194,623995531359193124633513787540),(1206,136903493230745),(1207,574473094970082794893888102536),(1209,1031423831812808851),(1211,8302007721203017785480),(1213,3969690553638714945877731433676775144420655140),(1214,16711983320),(1215,8486403092793753395252),(1216,136904567234713),(1217,8052963399303364421297108674953220),(1219,9371972920119111884869),(1220,8560262138231931338884),(1222,614086267208168624133937709121),(1224,968391031363379333),(1226,1098977826223325317),(1281,103366958043230825345597513),(1282,626473226892776360596723966005),(1283,846776247090651269),(1284,14093884498194169839678),(1285,12618104422856315822165),(1286,6383316631413488566420),(1287,9150490364358582894632),(1288,1720444882952806462),(1289,9003029036947452944562),(1290,3416421),(1291,58490737831276090447835880844184715296),(1292,3383639),(1293,2810185),(1294,13023964333070359429180),(1295,255044061096568090692025655304),(1296,3416445),(1297,14056855885013754445856),(1298,2535603292888878138225496202870816),(1299,309521885785522518650746675232),(1300,1540282755513507891),(1301,35062649212482430412857364),(1302,38388006850642804872568861),(1303,3383679),(1304,3137917),(1305,314474553190408551085338230815),(1306,7969952822025367494789),(1307,16443154556),(1308,977380080823631924),(1309,977386677893398592),(1310,1121515614495211592),(1311,119307279958088),(1312,119302649348120),(1313,1121515614495309896),(1314,119307280056392),(1315,7859218307238809895077),(1316,8117540287063797440665),(1317,1121520014353989684),(1318,98964368785460),(1319,3137877),(1320,2810197),(1321,136897654390848),(1322,9187383865151929393300),(1323,114852565098911131373150253),(1324,3137889),(1325,14130642861308324216864),(1326,103669669072943054303297556),(1327,136904768684245),(1328,1139510222869659781),(1329,2941271),(1330,107598678058756989319151652),(1331,3416405),(1332,2892117),(1333,73753182891143743537709225),(1334,136904768684213),(1335,1044962122311188649),(1336,8560329705974398525609),(1337,3514721),(1339,3449173),(1340,2109625644956638050465994297081897),(1341,8006598580850152505374),(1342,6863004042621361627236),(1343,9261116804849248575636),(1344,689132662241525788),(1345,1053948428160475305),(1346,7969952819276588228756),(1347,136902083575872),(1348,1148546563343458440),(1349,136905640345652),(1350,1121530462131003561),(1351,9187451436739129737268),(1352,1116976830227316788),(1353,16980549716),(1354,9371635122109512581172),(1355,15200554017583478210592),(1356,262470492037476332793191841836),(1357,139100368904339),(1358,1098995419684708499),(1359,1040437078246555688),(1360,846776247359185044),(1362,20771581045703950444968155034079952928),(1363,139654620700759),(1364,9335025395928627650708),(1365,134153036538004),(1366,574473094970082794893887996036),(1367,1053947328648847525),(1368,136349240836228),(1369,19275915559573569796066474858350149652),(1370,2352999702199755993894608833871892),(1371,1071984270166769833),(1372,139100368904340),(1373,140203437580460),(1374,3514709),(1375,9297843613625530097688),(1376,64079746868077093224218708),(1377,8560329678483520290951),(1378,1040442026653720711),(1379,1144045712428294318),(1380,6973648475517619445893),(1381,1044930232648499336),(1382,945889557857612051978576912446),(1383,12618036865012607426579),(1384,7969952817076222886035),(1385,905329639316308104),(1386,139648245465214),(1387,3121509),(1388,864790644526325824),(1389,1099007516057698482),(1390,7895855029177391915049),(1391,2535603292888472287334577115463712),(1392,8560320698775009566884),(1393,1071984268623085677),(1394,136903559659584),(1396,7969754636151019479173),(1397,12618144956902162473030),(1398,2576175541550174941234547688718396),(1399,136899399237656),(1400,7822320290747717984280),(1401,136903425425472),(1402,309521885637935051961304080413),(1403,136902620020800),(1404,8412616116498780954676),(1405,547205164254908450115043344416),(1406,139100368904325),(1407,1121530463137751241),(1408,136904768659657),(1409,63473212966842433501781209536038182956),(1410,711652310518341665),(1411,274854729019115366590001463342),(1412,3449175),(1413,3137879),(1414,3449161),(1415,2109610786955935926285395525402656),(1416,2109610786955935926285395525107720),(1417,2109610787560398836092710112460808),(1418,262468981064678267941168398340),(1419,106389051217826615441072201),(1420,1139539361270243502),(1421,9297861642867715055701),(1422,1896067126075777094),(1423,19275915559573569796066474858685693972),(1424,102765963206876661629493330),(1425,14020592917858611003452),(1426,136901345706132),(1427,14020376745076497219676),(1428,103367843486943064869191750),(1429,8560081976655388745861),(1430,9187509969790390550692),(1431,389300641935232441916208542080817074249745),(1432,118207700779032),(1433,73750083410241861267726360),(1434,14020097521899197399100),(1435,2393564522011669832017055712854048),(1436,6896583826352857004366684597256212),(1437,240188780625134525140777033757),(1438,9003056068993060806852),(1439,841837009926003066741935742996),(1440,2535603292888472296343975930331168),(1441,12654903335411828588576),(1442,140204578291884),(1443,1049450876786745509),(1444,14093884498192089227295),(1445,102762421323925919114084425),(1446,810733700538114069),(1447,1031423832416821381),(1448,3121493),(1449,7708157486397560741648699153154068),(1450,314474552673922235021151223861),(1451,1032479776197398126353701290061),(1452,1071986469256953937),(1453,7084401004151520624668),(1454,1098981675319574661),(1455,134153036538020),(1456,136903425753172),(1457,8634116660276118233255),(1458,14020088509750529646652),(1459,1098977826827509908),(1460,136904768676053),(1461,102762421346446116274118676),(1462,1099004215777730733),(1463,2109610786955935926285395390889992),(1464,136904768659609),(1465,1144051203005816857),(1466,139654687866944),(1467,292183169190877666690479087648),(1468,136902083592256),(1469,136901278285876),(1470,66497856775238581375606917),(1471,2535603292888287801877792377241620),(1472,812120101089475198925517692953),(1473,8458230324885248585012813404741700),(1474,864776896871931929),(1475,1053946228801650845),(1476,16644759576),(1477,12581075792630986735624),(1478,841834289141892124979080306756),(1479,8560320698775009263749),(1480,2352987321590326626475598363656200),(1481,1121513960731123737),(1482,138555176222784),(1483,4949484888639168088682494141178004),(1484,869298093987987615),(1485,106389051217826615440678937),(1486,1121530463204860057),(1487,136901815607460),(1488,8006751665302721077273),(1489,14130498728526183006240),(1490,9335025395928627650713),(1491,136899801382942),(1492,69823731201487537983512728),(1493,1144051205825085493),(1494,65289853509024612403519621),(1495,1121530463204745369),(1496,117658012532766),(1497,136905573990601),(1498,103367843513964111937658905),(1499,12752167078),(1500,102763306749625409193877524),(1501,16644841536),(1502,292188911588520834529724375060),(1503,1144019871287582878),(1504,1044962122512515238),(1505,117658348617861),(1506,16443228326),(1507,13171538285660035973180),(1508,136354877857879),(1509,68916630846258663591714948),(1510,16644759684),(1511,73752444949314401467441285),(1512,126455515512999),(1513,102762421305909871135719444),(1514,2535603292888140214412753074626580),(1515,2576175539735679267542296971943956),(1516,1117026860624420998),(1517,314470321470415540720478142508),(1518,8560302678878136598664),(1519,1071984270167023791),(1520,37783285731457754704044064),(1521,9224471042172816867506),(1522,73752444805181622010978437),(1523,73752887527039391577047172),(1524,136904970149960),(1525,703177750965524787600768081940),(1526,85772175327260),(1527,1121524414547656776),(1528,8486358055704008655001),(1529,7969898751339095335045),(1530,98966315237428),(1531,9372081014208897974367),(1532,136904768790744),(1533,127006345150639),(1534,1117002664724062233),(1535,103366240837765),(1536,10268737622),(1537,7969952822025031950489),(1538,12581242475301330321500),(1539,124807187701924),(1540,124806717800596),(1541,14093884496542821785631),(1542,16644251734),(1543,314474553190408551085539557407),(1544,1071984270166999209),(1545,114852565098911130903347229),(1546,9298023808193663434908),(1547,9224493560170953719986),(1548,1031423832416747653),(1549,108203214782563847118823462),(1550,115759333232568055993253919),(1551,8301827554674377588872),(1552,1044931881915850887),(1553,15100739608),(1554,12618104422856248696905),(1555,846786653983331405525146026057),(1556,314474552120375782775898505247),(1557,14093884498194169970750),(1558,136349642825769),(1559,136351522684969),(1560,9298194926832661831741),(1561,125355601207437),(1562,1117009262330716185),(1563,6493974569610130817105),(1564,7047444454062500708488),(1565,564567155771003225575670390932),(1566,9187469459386929922181),(1567,107600485893721058859302980),(1568,106389051204313617334009887),(1569,886400735498763035597402202185),(1570,1116998822943662096),(1571,314472436869243447634991497248),(1572,16644759582),(1573,102762974748767778006278212),(1574,106390158035981287140098077),(1575,21103847432788343848839105142306635796),(1576,62871780364728738858016908),(1577,7084274891259944075280),(1578,9408979022453182972082),(1579,981897982156210240),(1580,62871559003799854209179781),(1581,115457101795695840444506143),(1582,118210385412126),(1583,14130629332913497563162),(1584,106390084249003342833516576),(1585,1711506404651393084),(1586,14020088509750529458235),(1587,14020088509750529450013),(1588,70125667490469417988456581),(1589,125906229428372),(1590,9002898420463094104198),(1591,37480722203628425615786033),(1592,14020088509750529499195),(1593,108203214755541699464142895),(1594,869298644079050780),(1595,139101174407316),(1596,107598678076773038438522948),(1597,139101174407332),(1598,37480722217145821701881905),(1599,1720444884563615838),(1600,881448370657337264750505599044),(1601,134702322122836),(1603,8781695141208057897161),(1604,9003002018100078477460),(1605,8560194582591139094664),(1606,7748752016770491319457928652120096),(1607,108312969494662),(1608,1148555359436914878),(1609,76170185763930494244798588),(1610,138548733771806),(1611,1783486482179801134),(1612,103367511418528140333039647),(1613,37887298265750795507885342006801834129),(1614,7637744768021773295756),(1615,269902968788186869195566759980),(1616,127558852821167),(1617,981902380337037398),(1618,519972560299795235629690440237428496515116),(1619,1148548762098712766),(1620,102762974726249779869425732),(1621,626471413061316077540284399773),(1622,812120101569158100485777981445),(1623,117110941851805),(1624,136354073288905),(1625,604183655912936430039030988932),(1626,1044928033289609351),(1627,9372080983420290474079),(1628,9187505472788638302376),(1629,12618036865563303231561),(1630,9187577554024457953446),(1631,2576175539736011349473519827648544),(1632,2576175539736011340464119670374431),(1633,122408425186410819356295234),(1634,119688342092277903713206338),(1635,7969808679346279424133),(1636,117110136447109),(1637,106390084249006641368006681),(1638,106390084249006641569333277),(1639,128655813984433),(1640,547233272554991255436640575520),(1641,959366236432547868),(1642,7674633752568625479820),(1643,2535593383625649662643498954268701),(1644,8560262142083443769477),(1645,73752444949314404689027219),(1646,106691983639995675218427924),(1647,2352999702804366491168061698342932),(1648,108207678930658481849278502),(1649,2576168112700718175857000131002400),(1651,14093884498194169970782),(1652,7674633752569565028492),(1653,127005539819679),(1654,2576175539736011322434326119047197),(1655,16711852233),(1656,102763306749625409193877529),(1657,1117002665260949529),(1658,170161456540424463659548822817798074441760),(1659,108203214755541699263078479),(1660,7084310912915574169664),(1661,140199679352998),(1662,1117002669019111513),(1663,104465551450281),(1664,1148544913740734662),(1665,34714656067124385479087459189928223306220388712486),(1666,114852565098911132446892085),(1667,119859250970779),(1668,12544222866020157857817),(1669,139100368904345),(1670,12986944728738331992096),(1671,9002857884217955819673),(1672,9187451443338951557268),(1673,7969898762884168753285),(1674,240188780625143527393370308625),(1675,7785431306752970793092),(1676,1049447026616762533),(1677,126034095759538893072277533),(1678,136904567357641),(1679,106390158035979087915786269),(1680,130872307921278477994967060),(1681,136904567333017),(1682,292183169117072673797705031709),(1683,12618036868861905264713),(1684,15237474527328661594185),(1685,1121523316177797229),(1686,8117540287063193264261),(1687,12618126954048994869335),(1688,15237542081323072151634),(1689,292183169190877665041144496160),(1690,1067452079008948356),(1691,38388006895680449608409117),(1692,17614238560735380151456110419145769004),(1693,1144031963700273247),(1694,972865490711117959),(1695,314466089898014509989328732192),(1696,1589822351414583366),(1697,8449581680390569533588),(1698,9003002020299101733012),(1699,125906229469332),(1700,959370086871089300),(1701,9002984002601856114836),(1702,1044928033423761544),(1703,9003056068993060610221),(1704,15237542081323005026377),(1705,8458022326779910829354518493823029),(1706,9187550532977523703905),(1707,1121499673456427141),(1708,17115859209289541455071325853751853129),(1709,75264413966143621000118369),(1710,106389051217826615440973855),(1711,52896666541324006669254792),(1712,1121499673456427156),(1713,14093884498192559169598),(1714,8560194566646207381637),(1715,1121530461124108441),(1716,16980295766),(1717,1008890438164185184),(1719,8560262141533687939208),(1720,106389051217826615440695321),(1721,8449599694788474871961),(1722,9003002018649833898131),(1724,8781690628810659405990),(1725,106114818891945),(1726,314470019017617729175188652064),(1727,106389051208817217095598111),(1728,9003074085041039106244),(1729,70126147096801536703266948),(1730,1044962118485704840),(1731,8523301078498788278405),(1732,628942455813101224312129699972),(1733,981901280825409620),(1734,1121523865933766809),(1735,136904567349401),(1736,138548733771862),(1737,103367843513969610435764303),(1738,9187581998792293687320),(1739,314474552895283167754157989920),(1740,887308094182588581),(1741,7261830582517546880698291272876038),(1742,127008962560169),(1743,1121513417351659677),(1744,2576175540340953888138649257287712),(1745,711647912471830561),(1747,1032479775975951629076266516540),(1748,792726454291046533),(1749,114852565098911131373051949),(1750,106389051217824415410806801),(1752,15827837891681777803349),(1753,136904834555957),(1754,136899399221272),(1755,2535603292888472296341775363342365),(1756,127006345150633),(1757,106390158035981836895911967),(1758,846822926517796851447824580695),(1759,1031423832416788613),(1760,1098994319703179412),(1761,9187437930889862357145),(1762,881448370657337264749968695332),(1763,1139510222869700741),(1764,8560104494653659848837),(1765,7859258841835083341957),(1766,2576153251072574487516863145418772),(1767,8301827550826086908040),(1768,1121523858886262808),(1769,1031442526463664276),(1770,1121523864054440089),(1771,1067469673342738564),(1772,136905573990569),(1773,1121523865060606036),(1774,106389051208817216156074001),(1776,8449599694789079015572),(1777,574474002033391393989526339718),(1778,1103512766160625830),(1779,106389051208817217095589913),(1782,136904701550745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755731,get4 s2755731 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755731 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d44e48d8f13c5 0x12dc63e85c70e62 0x1df450a88150b52 0x9140a581750efe) (w 0x18c450883d70d1e 0x38c06a80e104fa 0x163438b822109c2 0x1fa414d8a98848b)) (q (w 0xf5e2d68d0d04b3 0x18142f3803702f1 0x197425c84c10766 0x1f7c3f0879d08a2) (w 0x5d40a587750eee 0x20543c18a671056 0x6641eb881f102e 0x356a01bc27d0c62))) (q (q (w 0x16ac28780370cae 0x35407086910d0e 0x1bac1108db501c6 0x19540cc87950e2a) (w 0x16345048a110e2e 0x18a412284db06c2 0x1a443438a091422 0x1c54375822109c2)) (q (w 0x16340cc87170f2a 0x14143d6403786c2 0xdc3148dd081ab 0xbec12e81d7071a) (w 0x1c5c0cc82fd0442 0x1c5437587951412 0x56c05983610b1a 0xde05982dd0ad6)))) (q (q (q (w 0x271a059c6170dbd 0x1b146ec40e39712 0x26ac08f88a48297 0x97407180d50296) (w 0x56e01b86d705fa 0x2ac0ebc7311391 0xbf445340ab89ca 0x1b7c27288cb0156)) (q (w 0x185c6aa85f70d3e 0x47c45640ab8422 0x1c3c05589c1048b 0x1b5436b87170caa) (w 0x56c17e8a111676 0xd842c680370d0a 0x56e34f86de8157 0x111630b83d79aaa))) (q (q (w 0x17ca055c0ab04b9 0x11462db82110c1a 0x1b5c17e80ab01c5 0x35e467940ab806e) (w 0x9741088c0d1166 0x267a071c9c713d6 0x13e427e89b10902 0x13a422289c1048a)) (q (w 0x1b5c36a80ab01c6 0x163438b8655006e 0x8f201bc25d06c2 0x1702055c62d00ea) (w 0x31042a883af18de 0x13a452f8af081c7 0x191413b8724848b 0x1e8c41d88a7053e))))) (q (q (q (q (w 0x10743d2825b16d2 0x15442a386ff114a 0x11dc6da86b90dc6 0x9142d68d0d1b5a) (w 0x22bc110858d07ee 0x111616182e084ef 0x2c0445285511b69 0x21b451082771146)) (q (w 0x21c4539886f105e 0xbf46d982fb071a 0xd8401b88730f8e 0x2cd46ca42778332) (w 0x16a427486df0d66 0x36542a888a48903 0x13a412286df1602 0x9ec0608176848b))) (q (q (w 0x16414f884b047e 0x107443a87770f46 0x2c04451847708fe 0x151c37f88a504b6) (w 0x1ae43718af50aa2 0x36d445782210b1a 0x8412285ad1a1a 0x22b4108823b046e)) (q (w 0x120417d878304ee 0xa5c17e825d1b66 0xd8443987c7071a 0x21b4510887114e6) (w 0x3062c68199006e 0xf34563844f0d05 0x10641088209005a 0x1d4055823b0836)))) (q (q (q (w 0x2ae5b885251302 0x83c39881111069 0x38a0bbc2970476 0x1afc23b85fd0b6a) (w 0x26e44d389ed13c6 0x8440bb81f10e62 0x88450a823d0476 0x21b451082fd0902)) (q (w 0x11d40558d0d16e2 0x16344388a730b5a 0xa5c12e8db30182 0xdc43987c7071a) (w 0x38e387819906c2 0x5de4d3847f111d 0x2ac071806f0e62 0x21c453985ad08ea))) (q (q (w 0x9746d980c10b1a 0x21cc3e3838d052e 0x1c3c0cc8361006e 0x2f4238804081c7) (w 0x1a0c03781bd0476 0x265c31f847f110a 0x2bd42a886ff1192 0x2ac07186b90dc6)) (q (w 0x120438785ad08ea 0xe3414b82fd04ba 0x21b4510887114e6 0x3045b881730b1a) (w 0xdc43987c71b66 0x26aa071c19906c2 0x265c278823f823e 0x167c0a08540848b)))))) (q (q (q (q (q (w 0x122c6c5811f02ea 0x154412280ab0906 0x1b7c34e86a11b2a 0x3045b880e309d2) (w 0x1c3c6d984810a86 0x1e0c2c685a502e6 0x21c4539886d1442 0x97417e838d052e)) (q (w 0xd8401b88730f8e 0xefc49d40ab8332 0x38e67e88b28183 0x106c27580c1136d) (w 0x13a41f08467138e 0x44464740c180ea 0x13a40608245882e 0x47c1fa40c180ea))) (q (q (w 0x8ec10880c1048a 0x13a40718075047a 0x30614b88b31842 0xf7425f81d30839) (w 0x311c57584991b26 0x105452083a90d7e 0x47c4e383f50832 0xfdc45989f10442)) (q (w 0x235a0e9c9eb0daa 0x174c2e889fd1956 0xf342a8855303d6 0x105428d8a41005a) (w 0xfdc2a189f30832 0x271a122c8b300ea 0x9141e783e109b2 0x84410481d3083e)))) (q (q (q (w 0x308403a823d0476 0x11c405c41d39166 0x192465586830126 0x1d0a049c41f0d92) (w 0x24c0ff42458e1e 0x17141fc85e68127 0x285435e85fd0b6a 0x9de437882f10da)) (q (w 0x1924049866f0d05 0x9dc4f081eb03e2 0x8244f586d5048a 0x8ec0ed82010422) (w 0x36b4446806f047a 0x150c23a81d3134a 0x3042d485ad1a1a 0x169438782d30706))) (q (q (w 0x2c244368a670b1a 0xa5c4388a7310de 0x22cc4f9825d071a 0x21cc3e382fd0156) (w 0x24e0cc8361006e 0x1e7c26084450f21 0x171412d83b1053e 0x16d413b8c730b86)) (q (w 0x11fc30989eb0daa 0x21cc3ae87830b1a 0x21bc417886d142a 0x278435e85fb13e2) (w 0x18ac4d240c18c3e 0x52418540c18182 0x1f243c886470dce 0x1e7c3d0874b0b82))))) (q (q (q (q (w 0x179c14f83d907f2 0x1b542da820118e6 0x184c03789eb046a 0x269423f847d111a) (w 0xb5412a81e30c56 0x278435e80c103b6 0x20bc4368a150c3e 0x17ec4f8829710de)) (q (w 0x16b431580e28183 0x2ac45980930182 0xbf417d825d0442 0x21c43e38a73071a) (w 0x16341b0803710e6 0x99c34140378332 0x1d143b0409384de 0x18b448e405780ae))) (q (q (w 0x3063118bf88157 0x38e2c284eb189d 0x337a0a4cd531059 0x2c7a0e9c57d0a8a) (w 0x3442741eb8b6a 0x9164e9800f0012 0x107212acb091415 0x68c66642778ea6)) (q (w 0xc2e224841284f7 0x111611d8021046d 0x26da240cc2f0159 0x1ad42f644c189f6) (w 0x14165b185f689c3 0x158a2a0c4ef1415 0x2d22b1c793101a 0x81603182050112)))) (q (q (q (w 0x35722b5cabb0e3d 0x146c26545ab8aa2 0xfba2e9c3bf01f6 0x1abc60145e7807a) (w 0x3f469e82eb18da 0x1f341ef45ed8da6 0x31409f43df8fba 0x191e5ed87128c0b)) (q (w 0xfc2310c6c30c41 0x12e21f8c92b0946 0x86c17c466f94ce 0x1b9e5e882f88d1f) (w 0x1a3e0c182c90d1d 0x4fa3aec73d13e5 0x1e6c424476181f6 0x175c6cc85d48ed3))) (q (q (w 0x1dd625087d88ee7 0x274a3bec0970159 0x18e46aa877f8e76 0x2f2a3c0c9f30c76) (w 0x183c4f947918592 0xaf444547818f02 0x29f42eb47938356 0x18dc128824f13be)) (q (w 0x18e4608479f8c76 0x1e4c4e947a18c76 0x1e9e34084148f27 0x1eb64ef86d10f3d) (w 0x22c23dfc2831531 0x1c9c4f947c185fa 0x1f1608b88f48f87 0xf541c3873113ed))))))) (q (q (q (q (q (q (w 0x14944da89c51346 0x1e044f48b710a22 0x1eea3e4c75d12ca 0x4942718adb0d36) (w 0x1ac417c80cf0702 0xbf44a582c90d8e 0x93c31e87c91162 0x1d744b2863b04a2)) (q (w 0x138e3e189fb13e6 0xbf44a589170f59 0x26d445889c51346 0x145429185090a3e) (w 0x1d744b284e313a6 0x138e4f9878113d2 0x1a6e36382fd1295 0x27cc27189650dbe))) (q (q (w 0x45c1c047ad8eba 0x93c36f86a305f2 0x138c3d688b104a2 0x138e3ae89f30f86) (w 0x252c1c081170f81 0x1b7c35186c70dce 0x1d743c0896504a2 0x1eb6271870f049e)) (q (w 0x1f243e6c3011161 0x1eb43ae892f12ca 0x138e4f9877f09c6 0x10ac08b811f0b39) (w 0x1f0c4fd459d885e 0xc044b244e389c6 0x16762ce871e8f5b 0x86a271c67f09c5)))) (q (q (q (w 0x175a115c03b0456 0x18ec31b822d044a 0x8942ec47c389c6 0x1cc41aa47c9845a) (w 0x1ac406487bb01fe 0x92c1648b9f164a 0x1d7431d82510c7a 0x138c4f986c7044a)) (q (w 0x16a2064c4e3041e 0x1e4a112c55109d6 0x27cc3ae89650a46 0x28ac2af88d48f27) (w 0x1b044d180f313ee 0x1b7c4b780d10f76 0x1e4c060813f0c0a 0x27a421589c507ea))) (q (q (w 0x83c12787810456 0x8b45b889b50d7e 0x3244a589f309c6 0x1672115c11f030e) (w 0x23d461489fb0e52 0x27dc194811705ee 0x18e431e86df0d82 0x8b43ae8965052e)) (q (w 0x27cc064894b09c6 0x8ae08f89c50456 0xebc39285b50291 0x1f0c4d189df0bfa) (w 0x8ac27486db0a4a 0x26d408f89c50932 0x8043c089e916e2 0x252c271822d13e6))))) (q (q (q (q (w 0x1d744b287c10192 0x974064c0c91296 0x29e20a4c75d12ca 0x14443e6422b8c02) (w 0x1ac4256867f0dbe 0x5244a586c70592 0x18ec217863d095e 0x2c3ae892f12ca)) (q (w 0x138c12780c90436 0x1f320a4c9f30f02 0x5244da867f16e2 0x2594064892f13e6) (w 0x2ebc4d140c98eba 0x2dc44da838707aa 0x35544f489f712ca 0x18e439e87310c76))) (q (q (w 0x27ec3638b9d138a 0xdc3e241498e4e 0x27ec0a4894b0652 0x27dc39e89650e4e) (w 0x1e2a0a4c77f0e62 0x93e6cd822d8ea2 0x27a423a83d50bdd 0x35540d486830b0a)) (q (w 0x2c044e989c51346 0x18dc31c851516d2 0x1cf44b280c90c76 0x13a44fd81491162) (w 0x1b54623864689c7 0x31c459a8a57070a 0x20545108901145e 0x1a0c23a85af102e)))) (q (q (q (w 0x18dc31c81a90aa2 0x27ec37180c9130a 0xc0449787a113d2 0x3264fb86b512ca) (w 0x14244d189171389 0x26d406489d30a3e 0x1e843cf89e909c6 0xc0417e892f1296)) (q (w 0x1cf44b286df09d2 0x1c9c0a488b10e62 0x22c439e89650d36 0x151c5ed40c98292) (w 0x280c34b85e28293 0x23fc4378b09105e 0x10021c2c6d50b0a 0x15e2271c5c11046))) (q (q (w 0x16762648d1101ee 0x178e0648629125d 0xc6c1948cb91295 0x87439e89650496) (w 0x27dc064861b0bc6 0x341c0b746378e62 0x367c0138351022e 0x3dc2658d190796)) (q (w 0x92c2a1855911aa 0x874217842504a2 0xe1c4da86dd0c4e 0x27ec1ea83011162) (w 0x274c39889f70e4e 0x186c30789e90e76 0x1cf44b285e317d2 0x303c3e240278192)))))) (q (q (q (q (q (w 0x18dc18088b1004e 0x27ec2f1873d12ca 0x1cc44fb86b50e4e 0x9e064861b13be) (w 0x92e2f1873d0f59 0xfc4128c1190b41 0x189c217842b07e3 0x324307873b0dba)) (q (w 0x22c401389c50e4e 0x2e0c4a544258496 0x16a418d8329102e 0x16862a886b51682) (w 0x16342f1c11911e9 0x6642f1463793f6 0x1cec4e9873d12ca 0x92c4588027138a))) (q (q (w 0x26d41d785a08bc7 0x2fa44b285fb084a 0x27ec371861b13be 0x22c431b873113ee) (w 0x274c01389c50496 0x1cf406487270e76 0xfc44da44258bc6 0x92c458842509ee)) (q (w 0x1cec4e98027138a 0x183c31386dd0e4e 0x324217842b17d2 0x3265a88b4a804f) (w 0x7942e0424b8dfa 0x195c38841e58b8a 0x152c65443f18b12 0x1d3c41b4425875e)))) (q (q (q (w 0x6e00d85c48857 0x1022013c02713e5 0x12843a5440980aa 0x16862ac8b9a885f) (w 0x2d5a2e0c54f0b5d 0x40437845e38932 0x18e603a89768c6f 0x179231dc0710179)) (q (w 0x299213fc27f0506 0x16141c9463d875e 0x3fc07688068727 0xecc64084b88c8f) (w 0x90c163884c8d37 0xf6c23042438c6a 0x1d2c12187dd02fa 0x20ac50c84990006))) (q (q (w 0x1e7440785648007 0x11bc04f83f48487 0x1bfa04fc415017a 0xa408442c78c86) (w 0xb1a230cc7718f6 0x45c476446f8656 0x1b0608b88e68acb 0x316a378c2190be9)) (q (w 0x31dc44d47518dd6 0x1bac18387148ebb 0x1e060138aba8eff 0x1e4e2ad854b0fb9) (w 0x1e7e324861d0bb1 0x20d221ec43d0c89 0x1eb608887a18236 0x17523ddc5651151))))) (q (q (q (q (w 0x94a3e0c5b70c0e 0x9c1b54253804e 0xcfe013833e86d7 0x1fda3e1c027170d) (w 0x9c19c47c5804e 0x1f360138aae8673 0x2a223efc0271631 0x9c00447e1804e)) (q (w 0x36013800c8013 0x1212007c027001d 0x9c4854485804e 0x1fde0138cce8fd7) (w 0x121a406c0271505 0x9c2b54487804e 0x141601385048ad7 0x2d8a102c0270409))) (q (q (w 0x1f141734027804e 0x20de0878834901f 0x22e241dc11711c1 0x1d3c3da4841822e) (w 0x15ac14987de8e9f 0xb243768b6705d6 0x1ed600788348ddb 0x21da407c1ed101d)) (q (w 0x6ee62981bb0362 0x2f72424ca511975 0x2e42445c0750c56 0x8243e248b18092) (w 0x23d6194870691ab 0x1ed6004800d0f69 0x1e6618e83250f31 0x18e2485c1c103a9)))) (q (q (q (w 0x148444546398a42 0x245e2da85c49117 0x2d3444980e11135 0x1bb636686ec923b) (w 0x24ae15e862b0475 0xd245ad878119fd 0xac411a492f8592 0xbe401c878103ce)) (q (w 0x1f0c550494b841e 0x94a4b2c37d0f02 0x20d24bbc2a50562 0x7bc5af4985824a) (w 0xdd4129499f8da2 0x45c47d49a386f6 0x2716351814e936b 0x424e9c1e716bd))) (q (q (w 0x277e004800f001a 0x224c07680ff1095 0x27ce107883493d3 0x94a4fbc0390469) (w 0x154c46d436986d2 0x22743ae88b493f7 0x294635682f88ebb 0x20ea52bc6ef04a5)) (q (w 0xdb41b44a5f8b2a 0x1f0c4d18cfe86d3 0xb2450381f314cb 0x484092884e94eb) (w 0x1d4a53eca6114f3 0x212a069c0d301ba 0x22d453081250242 0x278c55c88ce8ea7)))))))) (q (q (q (q (q (q (q (w 0x2a263a988949507 0x2a8644a812513d1 0x1a6a32ec2830cb9 0x1a6e50a8a670b6a) (w 0x4fa485c0f51215 0x148c1ac8b250466 0x70408b88f711c2 0x255616489548467)) (q (w 0x1b1c1ac8b250452 0xe0c08b88f711c2 0x8ce2b282330df2 0x1b1c1758b6714c9) (w 0x4845584a658592 0x29d45328aa3824a 0x29dc5a5893c955f 0x2cb4431806d128a))) (q (q (w 0xc6c1348b35046a 0x23c0b481670a86 0xbe44d18181141a 0x2836092812110a2) (w 0x2aee65d8a630e49 0x1cec4a64ac7927a 0x2b9e0688aaf15b7 0x2bd630b8de30be9)) (q (w 0x147e316851f0dbd 0x22ca58cc73b11ed 0x211258fc8d701b2 0x84440588071576) (w 0x7b409281210402 0x1b1c59289550a3e 0x2b9c48e8d47163e 0x8cc37c83831632)))) (q (q (q (w 0x126406885850b2a 0x299406c88cc95cf 0x27544a188ed1152 0x1614068823315ce) (w 0xbc44a642338b2a 0x23e2596caaf15cf 0x275a5a6c8e11572 0x2cb45a64a7d94fa)) (q (w 0x48406c8010965b 0x7b409281170ea6 0x34451b82c905da 0x292e525894c8ea7) (w 0x1d4c47b873311f1 0x29f447647539496 0x8cc59687531286 0x8ce06885850b2a))) (q (q (w 0x2ac412980cb0631 0x281c34e81e70633 0x83c3e18aab05ce 0x27fc4b282f90412) (w 0x292e39d87538592 0x7042918ae917e9 0x2cb602285f494fb 0x1ca44a64b5b95ea)) (q (w 0x2e1e525895116c7 0xbe41be8d3b13b1 0x299417587c30412 0x2e6e16487530d8e) (w 0x2e6c5cecb7b1299 0x1e025c3c4d5170e 0x2e6e17c823504d2 0x1ca435880cf1071))))) (q (q (q (q (w 0x60c10883130b72 0x351c40d895506aa 0xb243638b6705d6 0x21a43998b2503da) (w 0x23da5e5c38301a2 0x275458f81170b0e 0x236c06c88b697a3 0x1c9c608cad517d3)) (q (w 0x2f2c5e88b2503da 0x161c41d4bd181a2 0x254448e8b631286 0x3441198b8717a2) (w 0x2f4624c87fa8467 0x30860688ab913fa 0x29d647b8a751545 0x1fec4fe4c219842))) (q (q (w 0x45c49d88f71b8e 0x12646108b1f185f 0x22d46f389d69843 0x12dc3e58d670a3e) (w 0x2d344f186910b8a 0xbe41ad8d630e2a 0x2ae453287c30412 0x1b1c1758d470dae)) (q (w 0x34459281db0592 0x60c0908010896f 0x2cd440d8b190abe 0x7b424c86f90ff6) (w 0xb24175831b164a 0x20d2620c3830d8e 0x314e08d81110e66 0x1cc44f187cb0b89)))) (q (q (q (w 0x48445c4c5b8d22 0xd6c06c81830022 0x316c60587151512 0x351c28f8c4118a6) (w 0x288459281ed03b6 0x205437a8871096e 0x282c3fe8a151432 0x2a2636b80d10d8e)) (q (w 0x2cd42af85511199 0x236468f89d69883 0x12dc5448c410e62 0x2854510881510e2) (w 0x282c3fe8a190dea 0x308436382eb0636 0x1b5c11980d10592 0x226a544cadb096f))) (q (q (w 0x34cc47081a9022e 0x12642a886d70ff6 0x310636b8db09843 0x2a244a18c2105e1) (w 0x12de25b894d0466 0x15445a0868b1a65 0x292c45b89d90352 0xbe41be8a0115aa)) (q (w 0x7b418d87c30412 0x1d4c3638b2505d6 0x292e16484991572 0x136a544c93b163d) (w 0x288419687010d16 0x16a440a8a19102e 0x29845444c218346 0x27542a98c2113fa)))))) (q (q (q (q (q (w 0x2a26068849911ae 0x16e435880cf0749 0x60c17c82111843 0x7b460888fd0f02) (w 0x2a243638b2516ce 0xb246a38a4b1796 0x12dc5ce838301a2 0x45c58f42338466)) (q (w 0x12de06888f7155e 0xbac532834311c5 0x2552544c2c90d8e 0x1ccc1ac82290e7e) (w 0x23b21accb250d8e 0x235440e4aaf94f2 0x4944d1812105f2 0x36444a4bcb8592))) (q (q (w 0x2abc1ac8bcb1172 0xbac5b381ed1512 0x165425b86c7164a 0x12de16480d10b0a) (w 0x83c12981530255 0x358c1ad82f90412 0x2a8c50586f510e2 0x281c34e81e71276)) (q (w 0x13541a18aab05ce 0x31dc4fe82c90dae 0x34cc0c788f682a7 0x157c3a089d5022e) (w 0x27f40a988d7163e 0x34424c896718ee 0x1c52608c4b70dae 0x282c1ad86f510e2)))) (q (q (q (w 0x82437182f918a7 0x2ae41a187c312d2 0x316e16482eb0dae 0x442a9818f1981) (w 0x31dc42788e5106a 0x218408b811b0222 0xc6c59281ed06b2 0x31b616486c705d6)) (q (w 0xd6c46088d505f1 0x1b8c3808d630abe 0x230246ac31b0592 0x23543ae80d918ea) (w 0x1bd4510887118da 0xbac62d8a0b0ffa 0xb2425b8c110d8e 0x250a25bc6d701a2))) (q (q (w 0x1d3a3aec5850e7e 0x1bf4183828304c2 0x15445048ce70e02 0x1cd44a748d58dc6) (w 0x3104432887111aa 0x5643ae873f1286 0x2fd23aec9370dae 0x17ae29181cb0bd6)) (q (w 0x45c699818f11c1 0x297c2f589430aa6 0x24dc3ae88bf123a 0x126436b84b7129a) (w 0x82440744b781a2 0x259c58f83711276 0xb2406889ff0ea6 0xd0c497896a8bd7))))) (q (q (q (q (w 0x218444e475d82b2 0x1f12407c8c101b2 0x1d7440788d59af6 0x1b1c59282eb03da) (w 0x17ae06882c90bd6 0x253449b872b12a1 0x8ce11984b70bd6 0x29d225bc499185d)) (q (w 0x126455c89fd0ff6 0x203e55188f68bd7 0x10ec121491d8b2a 0x12fc38b84630a66) (w 0x299c438817902ea 0x1fec1b081910f06 0x23dc40287fd0dea 0x12645518bbd0a82))) (q (q (w 0x274a497c6d71316 0x274e1bd89a30f86 0x5642d2891d125d 0x12fc1ff829c923b) (w 0x1dc453384750262 0x23dc40287fd0b92 0x2a8c01c80450a82 0x6a42c286d70932)) (q (w 0x2ac448e89d50a56 0x3d407680ff1166 0x8cc26a84af0bd6 0x347c2a98cdc853b) (w 0xc6c5eb43ff8932 0x7b453082e713fa 0x1a444bd45eb9546 0x1d4438b869188c6)))) (q (q (q (w 0x21c41c681791816 0x9d43e38783142a 0x1ff437a831b03b6 0xbb43ef854d100a) (w 0x27f45de854105d6 0x16541b08a2d146e 0x22cc0cd85eb11ee 0x12646a389e1096e)) (q (w 0x235c36b898b0592 0x1b8c1968bd48bd7 0x8244bb8da8923b 0x2a8c5ae87df067a) (w 0x24744fe8a370592 0x9da497c8d70932 0x5c0a184630062 0x5d40bc84bf0e2e))) (q (q (w 0x1e0c53388710262 0x20143fe86f50ee2 0x2ef42a0855d0a9a 0x24bc47b859506c2) (w 0x17ac25b88b30336 0x126436b829d11ae 0x2ac214ec98b0466 0x1d4c07680ff1296)) (q (w 0x12de14e89ff0592 0x2ef460d857b0ffd 0x1fbc5e489eb1056 0x2ee4100821105ee) (w 0x7b44fe8b9b0abe 0x126449d80691b8e 0x17ae6a389e10592 0xb9a3ffc1ed1275))))))) (q (q (q (q (q (q (w 0x235c1c188fd0bd6 0x3e449d45eb8ffe 0x338438f45eb8bd6 0x2ef43f7857b1056) (w 0x27f438fc55f1772 0x2a8c17c8a610402 0x2784164849906fe 0x1ffe4f58bc91a8e)) (q (w 0x110c00a83dd0005 0x57c26e87070286 0x1dec50c886502ba 0x1fe43f78abd0b22) (w 0x157c5dc8b91177a 0x14fc38d40038932 0x28dc4fe86b10dda 0x16d43ff88f70006))) (q (q (w 0x12bc5e489eb0b72 0x27844c582c909aa 0x157c45840039a8e 0x1f7c0f389fd1736) (w 0x84417c837d0f02 0xc6c16484990006 0x1e046dc8002802b 0xb9c51b81e7065a)) (q (w 0xb2447e80151556 0xe46b819b0706 0x15ec41588651a05 0x2ee45de87ef157a) (w 0xc6c3ef89fd0abe 0x1c7c51b40158932 0x267c5ae89e10d3a 0x8445e489eb002a)))) (q (q (q (w 0xdfc17c82010412 0x12bc06281091786 0x235c164849909aa 0x17ac4598003002b) (w 0x8cc14e89ff096e 0x23943fd88388007 0x44408d837d0f42 0x29940f6820905f2)) (q (w 0x342c6878b250f86 0xa7636382c901ea 0x38e0d4855101c5 0x1fec58c889511da) (w 0x14cc34844b78932 0x5e460587510e2e 0x2854438838d02ea 0x1ff437a87c70f06))) (q (q (w 0x2ef42a08191100a 0x278c4c78bf7169a 0xbe41ad84b7116a 0xc6c3e182750412) (w 0x2c941758a6503b6 0xb2426a8d471572 0x1c3c24c829d0d8e 0x27dc095453f8dae)) (q (w 0x82417c89d30512 0x164636382c90f86 0x3b426a85eb85ca 0x29e423a83928d23) (w 0x7ac405851f082a 0x8441148227108a 0x323c1d1880705f2 0x1b5c24c81251346))))) (q (q (q (q (w 0x16cc2fa422783b6 0xebc4788ab30c2e 0x23b428f88e703d6 0x83c022835b01c6) (w 0x89c09588ef0306 0x126426a87fb1542 0x79c0ed86c70592 0x1ac41048a5681c7)) (q (w 0xe9c41a83a505f2 0x23e2114c1251346 0x2a404e43938e62 0x107412187670b92) (w 0xa1423183990876 0x5e425f87170a66 0x299c438813102ea 0x1ff437a87710f06))) (q (q (w 0x6445de8541100a 0x2a636b84990b2a 0x60c1ad8db50726 0x38c114812b005e) (w 0x1a445cf899f03ce 0x135429f80ed01fe 0x56436382c90466 0x38e24c8003053a)) (q (w 0x17aa121cb871495 0x8245a2443b81da 0xe9c1d282f90d62 0x14ce09289a31072) (w 0x18b420a86810475 0x7ac55989a90752 0x19d42fb453f8b6a 0x14fc4f786170476)))) (q (q (q (w 0x11401c878113ca 0x14cc0958183041e 0x2e7c4cf81db03ce 0xb2424c84d50876) (w 0x14ce07f80ed0d8e 0x126414e80e30486 0x3732071c0030466 0x2394008884f06c2)) (q (w 0x45c088811b06b2 0x1502121cb2503da 0xe4c2ca8c0b1616 0x1b5c2dc86b10dc2) (w 0xd6616486c71a8e 0x1ccc5d4840b07dd 0x185c36f823b0bee 0x4ac06783590a7f))) (q (q (w 0xd6636384d5095e 0x50c231839904ed 0x5e425f8717002e 0x299c438813102ea) (w 0x1ff437a87710f06 0x15042ae854d100a 0x16540c880a9177a 0xa4c1ac802f0726)) (q (w 0x12dc3ef87cd1b6a 0xbdc4d1881b061a 0x1b5c1c1849906b6 0x1b1c1648b6705d6) (w 0xc0718243164a 0x29fc61040178466 0xbe4121c2090422 0xbac0f680170306)))))) (q (q (q (q (q (w 0x1b1c1648d47164a 0x1ccc3da40178006 0x109c1ff891d048a 0x3e4008842d0842) (w 0x91606284990236 0xd6617b8ac91345 0x18b41fa87a70479 0x2aec38d88c70852)) (q (w 0x13542dc88cf0d62 0x1d8c2ec439391a2 0x18b456544b78c46 0x2aec18988c706aa) (w 0x234425b88cf0726 0xb2424c84af123a 0x275a1c9c6c70706 0x23641ff84b78e76))) (q (q (w 0x82410887df0726 0xac1ac82f90402 0x10c45e181ed003e 0x3141228109000a) (w 0x8cc26a84af002e 0x5e07180030592 0x23f41d383a50d61 0xb2456a81110236)) (q (w 0x16e438486b0848b 0x33c29f86c70592 0x1f7c3e688390526 0xbe44aa830d0f02) (w 0xbac6a384d5095e 0x7b412282c916ce 0x351c12186c7164a 0x7b416486c705d6)))) (q (q (q (w 0x7ac4d44243964a 0x8ec30b862d13de 0xc343c087cd13ca 0x90c0c1820f0072) (w 0x2c941758b6703b6 0x1b1c16484991a8e 0x4d45cd883883d7 0xb9406282c901f2)) (q (w 0x4241ac812a8487 0x1e02121c0c50486 0x10c45cf883903ce 0x31416482f90486) (w 0x157c515880a8487 0x4442288351ace 0x1e9a122c4af0212 0x18b426e823d079e))) (q (q (w 0x28ac3f789a91432 0x27bc2af8bb90db2 0x1c9c24c88db1402 0x1f7c122801f0056) (w 0x82406286c705ca 0xe0c0f582430422 0xc07180170466 0x9121c9c4af09aa)) (q (w 0x20e41d383a518aa 0x90c10883930862 0x1b1c16484d5095e 0x38c00b81eb018a) (w 0x90e11983830006 0x314002811b0211 0x12bc0f582430727 0x38c00183830466))))) (q (q (q (q (w 0x1f7c40d4003802e 0x16540a9401785d6 0x2b4c4d240e38ea6 0x1ff453384bf075e) (w 0x2a9c4ff85950a82 0x2ac4107803906e2 0x22cc47b80e301da 0xb2424c893b1546)) (q (w 0xd0c4cf89e1140e 0x165462d40e392ce 0xb241758a890eba 0x21644b041538d8e) (w 0x1c5c31686550bee 0x1bd453388711672 0x238c2ca85410ffa 0x83c092804506b6))) (q (q (w 0x126444e881d0306 0x89c11442438dae 0x90c1b481830256 0x79c36382c909aa) (w 0x10ec5cf899f0a66 0x3fc07680f509aa 0xc11980e302a6 0x1b8c1b889fe81c7)) (q (w 0xc6c3e287010412 0x83c18c41538592 0x7b41b482f90412 0x2aac173869d03ce) (w 0x2ee455e886502a6 0xb2463b89fd0abe 0x89e3a089d482a7 0x27f42af8bbd0b0a)))) (q (q (q (w 0x542308aa713fe 0x3141c98ab101f2 0x259c46b8153095e 0x147c59c40158932) (w 0x154c3fe895d14ce 0x238c2ca8bbd0a82 0x1b5c6368bcb113a 0x7ac1758b6703da)) (q (w 0xb2424c8d47164a 0x285a0a9c8c10d8e 0x13744ae83cf170a 0x286440b862d0a3e) (w 0x28ac3f78a6712ae 0x25a436c855f1772 0x82410887df12c2 0x7c015835905f2))) (q (q (w 0x227409581090862 0x54c56c80c50726 0x126426a84af1182 0x54e00a86c70592) (w 0x2d9c3e2836919fd 0x7ae36382c91ac2 0x912114c2c911a9 0x4dc39a8a6d0c2e)) (q (w 0xe4c11484310212 0x12bc0a981eb018a 0xc07180150d8e 0x18a411b40038466) (w 0x2ef200ac26b04d2 0x250c2c280e38aa2 0x250a0a9c6d90e76 0x7ae5de85510e52))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c098803102f1 0x2a450588050ee2 0x1be447081910b2a 0xd6c1c183511346) (w 0x2832018c6d7061a 0x2efc4a780a982f6 0xbcc17b8383069e 0x1cc41a842438e1e)) (q (w 0xe0c24c8243048b 0x543c04243861a 0x253417b824312a2 0x9144a642438006) (w 0x91616783830006 0xc4a682f9002a 0x154445e43198486 0xd3e56d89430b0a))) (q (q (w 0xc64104833f129e 0xd4218cc0030466 0xbe416780150e42 0x1b640f54015929a) (w 0xcfc4a3894f03d7 0x254400a82090422 0x8cc1218319170e 0x561c18003129a)) (q (w 0x31408b83590215 0x36a45fa889a8487 0xe045df82890062 0xe0c257830d0486) (w 0x4d408540318e1e 0x9ac13482351b52 0x12bc01882f9048a 0xc00a80c502b2)))) (q (q (q (w 0x54c4a740158466 0x824108833f128e 0x8cc001894d002a 0x18b45638944802b) (w 0x545bd40318c46 0x238200ac003129a 0xbcc24c87fb0152 0x2a6001894d15ce)) (q (w 0x253431482a50889 0x54e3168d64826b 0xe1c121c73b1285 0x54c57a894d12fe) (w 0x214409a825303d2 0x13543fd88e1024a 0xb44356894d0932 0xbe41788135859e))) (q (q (w 0x2a6001894d0152 0x253a0f5c1eb1515 0x250c2a882458e42 0xc6636c8bbd0e52) (w 0xc4a680a916f5 0x25341a782f08153 0x2e1c18c8950867f 0x2a41088947067e)) (q (w 0x2a6001894d0466 0x24f430b8a2b128d 0x5b40a982390a86 0x42c04781e9003e) (w 0x45c4d1818102f6 0x1fec09a88e105f2 0x12bc24c894d018a 0x8cc00a80a905e2))))) (q (q (q (q (w 0x361a047c003129a 0x4d608585290052 0x5ee2c38b631285 0x1141d180f30255) (w 0x7ac4a3861714de 0x2f141bf88e102f6 0x3144a684d50d3e 0xa40a9893c8303)) (q (w 0x45c2a8810b1456 0x5ec5b188e11286 0x3144a684af0632 0x1ca409b81348217) (w 0x4d606286170dbe 0x4d44a3810b0489 0x12bc04789510302 0xc4a6823309aa))) (q (q (w 0x53c4bb408f8152 0x1cec294410b8d3a 0x1544178413589aa 0x147c4a18585117a) (w 0x12bc08586df026a 0x12644a689470062 0x2f0c018823d173a 0x251c00f80f30052)) (q (w 0x84417b82f510a2 0x3140478201041e 0x126426a80150152 0x56001894d0466) (w 0x90a018c7ab1691 0x253445f8b7b07fe 0x561198003002a 0x24dc047c73d1299)))) (q (q (q (w 0x24ea001c003002a 0x23dc51689fd1b8e 0x21a448588d7022e 0x72c689893a802b) (w 0x27544d2801512ce 0x1b1c6ec40159166 0x13b427584e9002a 0x29f445f401589de)) (q (w 0x1cfc4a88937145a 0x293408b872911c2 0x544a683531286 0x1354257800309d6) (w 0x42430f8dc88007 0x8246a38c2f018a 0x259c4cf87df069a 0x283a00ac1ef18f6))) (q (q (w 0x18946e48239018a 0x8240f78d47043a 0x5467d89fe8153 0x27844cf87df0412) (w 0x2a0a00ac2c913fa 0x16444cf410b9a8e 0x1cc44f1413583de 0x42c07684d5026a)) (q (w 0x34ca0a7c29d02b2 0x16140a9c5530346 0x1a1424c88cf139a 0x4dc294417b8d76) (w 0x5ec3118d470dbe 0x5435984d50e76 0x12bc24c86b70d76 0x1adc35d8015029e)))))) (q (q (q (q (q (w 0x60a0a7c4af0932 0x2734323858518a6 0x42c07684d5026a 0x19ec3e4410b82b2) (w 0x3724036802b047a 0x351c0f780c50212 0x359c08584af02f6 0x1acc0a7862d0a3e)) (q (w 0x1a1c35b86bb002a 0x42e25784990d0a 0x53e4f1873512bd 0x8a410487df12d1) (w 0x4dc09a81091b92 0x351c4cf86df018a 0x1354257814f0c46 0x1aec00a86b30216))) (q (q (w 0x130c25784990d6e 0x1adc24c84af002a 0x2a43ef40158d76 0x27f44f089a5133e) (w 0x2a3c311899c8153 0x13a427680a90dbe 0x1aec35b86b3002a 0xe00186b715ce)) (q (w 0x2ac200ac0731255 0x17ca085c10f022a 0x2d141bc41358cca 0x6ac6ee414f84a6) (w 0x161c0cc8d3282f7 0xa94105823a8303 0x7ae02e8ab08397 0x8a624c88491695)))) (q (q (q (w 0x8ce324861f0bad 0x22ec603865104a5 0x8e411e82870fbe 0x9160e183968487) (w 0x2242064c0c90e01 0x17441a4287857a 0x1c9c4ec429d80d2 0x3d43e182e685eb)) (q (w 0xcfe5348b4a8633 0x90a1a7c5531a3e 0x298c621424383de 0x175c0158dd686a7) (w 0x79c12943598bb6 0xde617582e70596 0x1cac4f7443b8f86 0x64c699446192c2))) (q (q (w 0x147e39d88a8897f 0x2ac225fc587097d 0x1741d34533841e 0x187c121823300d2) (w 0xd62119c1ef12e6 0xf544f585b70c1a 0xeec2ec4243934a 0x8445ad453f8c96)) (q (w 0x16460a081748abb 0x45c2f5c2fd1165 0x13b424c87fb11ee 0xc39689ff134a) (w 0x191e2f580028c1b 0x222c09f802b0215 0x191c52280750372 0x169424c87fb11ee))))) (q (q (q (q (w 0xe8a323c9ff07ee 0x222c09f86050056 0x291403a81b90c72 0x11120dcc3f70b4a) (w 0x3074605465192ee 0xf3c02281b911ee 0x191c27788b30c72 0x1b8c55384990c1a)) (q (w 0x6e64fe872d13fe 0xfd2306c115106d 0x18e620b841b08ce 0x23da0dcc73b0371) (w 0xbf40014647822e 0x19ae33583ee8d03 0x2f22348cae91069 0x23dc03481810fc2))) (q (q (w 0x13ac24c81171276 0x1d0c17e88b30aa2 0x275400189fd0706 0x1fec47646ed8372) (w 0x2d0238dc9d90e13 0x6040cc868b8d16 0x2cd42018a0a8e3f 0x1c7c47d86d70e43)) (q (w 0x135438d85511a76 0x1614390471b8932 0x1c6a390c5510e3f 0xca435f8727022e) (w 0x1c6e37681b90006 0x6e4394c2fd1151 0x1c82399c71b0006 0x2bbc390c3290d7e)))) (q (q (q (w 0x2bba39ac00305fa 0x1ccc17e87350dae 0x1c6e37680030e36 0x1c5c22c82851531) (w 0x153c2a285c902f2 0x1e0c4388325063a 0xdc0c0819906c2 0x282c47c88050dea)) (q (w 0x16144c78499022e 0xd4e1a98a028e67 0xffa39ac0450745 0x356239fc6bf01c2) (w 0x1ccc50047538932 0x1c6c0dc89d70006 0x2bd2399c6ed0e4e 0xbe435186ad1ace))) (q (q (w 0x1e846c281e90f02 0x84408d8111053a 0x1b6450089ed0c2e 0x1bb426a87330dae) (w 0x1a0445a429d8e36 0x100214ec71b053a 0x4844c246819436 0x1cce337886c8e37)) (q (w 0x17cc3aec6750889 0xb542e247638422 0x21b42598a150fb2 0x12643718b49181e) (w 0x16d417a83290d7e 0x23b43b189cf0db2 0x1d400181171312 0x2fe44e686df0d3e))))))) (q (q (q (q (q (q (w 0x266c31684ef1152 0x275c27584e909da 0x6e4376829d09d6 0xa765dd89d48373) (w 0x1cec376c73d12b9 0x1d9e0dc829d0ec7 0x1c04504831b054d 0x1ff437a8a2110e2)) (q (w 0x34cc50582bb030e 0x126436b86e30b0a 0x27f42a889670d7e 0x1e9e39789fe854f) (w 0x6e44b38003054e 0x10ac32242a78ece 0xebc19082830857 0x36ac47f8a0912ae))) (q (q (w 0x295425c87010dfa 0x299c51085e310e2 0x3443fe86f5030e 0x12645de8a0b1a66) (w 0x161437185510d7e 0x178e4b58003113a 0x16142f180df1779 0xa9c00186bf12d6)) (q (w 0x1d9c0dc89690aa2 0x34aa2f1c2a70e4e 0x1cf42f146458752 0xe3c48345e3854e) (w 0x64c47d438f901a 0x22dc09080df1722 0x12401c8ad51072 0x8441c7823b088a)))) (q (q (q (w 0x154430b8b790e56 0x1b5c36c8a5308c2 0x12643b382a70bc6 0xa9e0dc80030d7e) (w 0x6e415384eb0539 0xe3e39d895c853b 0xa9c27587630539 0x35443f741b98372)) (q (w 0xa9e0a88168853b 0x844537840b0475 0xf741ed827688c3 0x178e39189fe84ef) (w 0x2ba43fe8d1b11ad 0x1d9e24c810b184a 0x6e23d5c73912cd 0xa1465247c98e6e))) (q (q (w 0x21c40bc871708b6 0x10d440286f50f06 0x12642e481811416 0xd840cc8c470b0a) (w 0xa1601b83250dae 0x1f8608b845b91ee 0x1f2400189d51316 0x6e42f181b90f56)) (q (w 0x28c05e47c99166 0xabc15182528fff 0xc17e87c8901b 0x116a3d5c1b90f56) (w 0x1cfc46b898b035a 0x4d4129445b93fe 0x1f261ad8c4e8e7f 0x6e60dc87310f55))))) (q (q (q (q (w 0x1f4a41bc0e111b5 0xcfc2d347d3957a 0x21665f988609093 0x17da445c2ff0159) (w 0x87444548b18cc6 0x23562a988d69177 0x25341648dbf1275 0x242e02f8ab0920f)) (q (w 0xf061e081f70bb5 0x17ca48ec5871675 0x20c040466d8cda 0xda417c408182be) (w 0x22c61f188b09257 0x9e12980270cd9 0x19b639c873112cd 0x24be30786111349))) (q (q (w 0x2332485c06b1215 0xd745ed494b8336 0x94a4aac7150e22 0xbec49849739942) (w 0x25ee3368731129a 0x2df24c2c6d9184d 0xb246df40f381e6 0x14fe30e853e93a7)) (q (w 0xf02458c6111161 0xe7458a43c18da2 0x283635c8daa93ef 0x310a50bc49f1931) (w 0x1b541f84a1b8db2 0x109635d842487e3 0x34120a7c7c3029d 0x1ae447a4a2b8d72)))) (q (q (q (w 0x8a6276822891eb 0x369a2e4c1990b91 0x1adc5ab4a458d6e 0xe661cc83b69497) (w 0xffa1dbc39b07bd 0x13ac3a943df89d6 0x118630c846087ff 0x1f9a13bc39b04ed)) (q (w 0x127c0e947538db2 0x12fe27984be83a7 0x2c0a10fc5fd043d 0x62c59747e798fe) (w 0x255636a8954949b 0xf2c207840d0395 0xb2c12984cd089e 0x2434002826f03f6))) (q (q (w 0x1c3435784d10ba2 0x1b342ba82eb0d52 0x9be1a6810305ce 0x8ca206c5fd1435) (w 0xebc11542338d92 0x8160e382048457 0x2f4a0e9c4eb03a5 0xbf4336444f875e)) (q (w 0x1cc44a688b30d93 0xa1250dc117121b 0x27544ff89f11316 0x286c47b866d129a) (w 0xa742274a1b8e62 0x8c214ecaa70932 0x113e2288d9d08da 0x286e39187371435)))))) (q (q (q (q (q (w 0x1cc4529c3011165 0x54c46b4a578cda 0x286c0a9c4991a16 0x1cc44ff8585154e) (w 0x1144b74a5f8cda 0x281c3a48a0f1562 0xf7c46b834d1572 0xfdc05485bb0d76)) (q (w 0x286c36684af0df2 0x19b449887ab0bf6 0x1fca054c73113e2 0x267c121834d11aa) (w 0xa744f081ef1a8e 0x1b3424c84af134a 0x22cc0d489ff0b0a 0x286c336873114be))) (q (q (w 0x14ac52b89310152 0x12bc26a89d514be 0x1062054c73113fe 0x1cdc054424380be) (w 0xde40e58ab08153 0xa761a68a070e92 0x2752054c7230151 0x2a4275852b8e6e)) (q (w 0x6a444940a98e62 0x13ac45448d58346 0x13b44cd496f89de 0x294c4984a1b89d6) (w 0x16140a94a578cda 0x295c4bd84eb0cda 0x1cc44ea89ff154e 0x27fa0a9c77d0e46)))) (q (q (q (w 0x19b44c587230fc2 0x37c45989d513e2 0x1f8639880a9129a 0x2a40688ab9163d) (w 0x82411d497b8e62 0x2aac19e87df12ee 0x1b3414e49778d9a 0x25de03a8976853b)) (q (w 0x17ec05480d112f6 0x26944f881530f56 0x23da3f0c7e10e62 0x1614142845b0ece) (w 0x262c4f889ff154e 0x13541fb852713aa 0x1c8c06f88b3095e 0x1f840a980a90cda))) (q (q (w 0x281c0f542858e62 0x7ae1a6829d1536 0x27840f5834f11ad 0x34424c897b0466) (w 0x1eac2fd866d0152 0x1f844ea89f102a6 0x178c3988285129a 0x26920f5c7370e62)) (q (w 0x253400185fb12ee 0x7540e088d701c2 0x13b445989d5134a 0x27c40f584ef09d6) (w 0x2a406881530e62 0x54e2c28d308153 0x14120eac1251071 0x934332889f0bce))))) (q (q (q (q (w 0x3c00483a683d7 0xb3c0134233801a 0x8443c082f90d5a 0xa1664687e6804f) (w 0x97405683011135 0x3bc2538aa8853b 0xd3e3b2878a869b 0x2e3c22dc0290995)) (q (w 0x117c3df4505878e 0x21c08081708bc7 0x5fc24380b68bcf 0x182c570415182a2) (w 0x185c2ae417f8b6e 0xa261448252890f 0x286451786551221 0x16b41e788150bee))) (q (q (w 0x259a2aec5850bde 0x19546de460b85fa 0x16140a986930e22 0x29ba0a9ca2f1432) (w 0x5423b2c3a70746 0x34ba0a8c0870366 0x17e20d9cc0b0b2a 0xf3c32a835b14a2)) (q (w 0x136c26c89111422 0x21422fcca19145e 0x1854580476781de 0x1f8603987fe8f7f) (w 0xf0c006800f0741 0x8440a943c3878e 0x227e30987ff8dae 0x24444c1845f192d)))) (q (q (q (w 0x182a4bbc6d709b2 0xa0c508497b8e72 0x1b5c4bb891109b6 0x294636b8acc92ef) (w 0x25de50c8a2f12ed 0x295e2c7849f09b5 0x297e07580fb109d 0x350a295c7310a55)) (q (w 0x19241de861d1b02 0xb4c24046cb8d96 0x298e3058a408903 0x299644680511349) (w 0x20ca187c30f0d61 0x227253ac2f90402 0x1712445c88b04ba 0x77e30181df0762))) (q (q (w 0x22a253ec0c5020d 0x155c2d74a7f8602 0x146c121455788fa 0x16be0cc8d7e8487) (w 0x135a541c2ab04a5 0x106a1cdc39b073a 0xbe226bc51b00e2 0x31fc4fc4a898432)) (q (w 0x197632e8710951f 0x1c5a388ca111309 0x240c2654aa186ca 0x286451787109207) (w 0x18c420689e68e23 0x1e5c140865e9553 0x1036554840d0e4a 0x197e31283bd0829)))))))) (q (q (q (q (q (q (w 0x29420eac12103a9 0x2e02392ca19145e 0x1a4c4c2479787aa 0x28bc50c8c0b0b2a) (w 0x2aa607d8d8294a3 0x2ace20d803d0821 0x2ae6241848b0011 0x136a563c04f1959)) (q (w 0x2b3c12744a18942 0x8445db424f87aa 0x275427889a49593 0x2864415824e9597) (w 0x12c0278815159b 0x1b642788b130b5a 0x30e44464acf87aa 0x13cc4514ad388fe))) (q (q (w 0x166411a4ad989e2 0x21c0f683190546 0x27c2151c06f037a 0x41460c4adb8e4e) (w 0x2b6e56d89f895cf 0x215a319c3af0c65 0x49c47948578cc6 0x48c09487e495df)) (q (w 0x2bd639d89f08fcb 0x2c0e4f884310fc9 0x21b4510873118c5 0x16345774b158636) (w 0x1c3c5818b15151e 0x3022547c9c313e2 0x13942fa81ed1b92 0x2cc30b82110fca)))) (q (q (q (w 0x33b44fa40b38d8e 0xc6c1a1834511a6 0x2bbc6ab87e495df 0x258c09388f30326) (w 0x13f4059892d0602 0x1b544f38aff1342 0x27c436382c9151e 0x28c438140b39386)) (q (w 0x27d42c6855919ce 0xd0c1a288f311a6 0x18c431a862f024e 0x1adc4d946358636) (w 0x1cc431489f516d2 0x18d44b18301125a 0x27c405986851606 0x2ce4e888af1386))) (q (q (w 0x27c439e82fd12c5 0x22bc57a80b31292 0x2ce4e18adb023e 0x156431ac3311681) (w 0x2aa426447e5833a 0x110c042492d8996 0x110e0d585ac810b 0x17d433184e50461)) (q (w 0x1a744e249d18be6 0x279e39d89c6938b 0x28c625784c11349 0x1c1a547c3af18f1) (w 0xe82381c7030d0e 0x2fa383c1290246 0x15e2554c493056e 0x1b4c26584cf0a72))))) (q (q (q (q (w 0x7dc6048b8e8a73 0x2bbe2a3841c95b7 0x13fa14cc2990fd1 0x139a27fc6d30206) (w 0x42273c3a3074a 0x15442ac881310f6 0x30e43e1487b8a86 0xbb46b088a11866)) (q (w 0x22144648a81037a 0x34a440a8dad04f6 0xb4c278858714ea 0x9ee4d786c70592) (w 0x9ec442c73b1359 0x9ee4d887311372 0xc6c1968a8105d5 0x9ec5f74af585a6))) (q (q (w 0xe544ac823f0c1e 0x204c4e981ed17ca 0x46c08b811111d2 0x1b1c16482ed1ac2) (w 0xe4c3f1427b94da 0x21ba13dc27b01ea 0x4c4094b03963a 0x1f744c1811b0222)) (q (w 0x2c2453985a90a8e 0x21bc438847708fa 0x1b8c0cc8b4910aa 0x1cf439889591372) (w 0x290427489b312e2 0x1cec4d68585025a 0x1c9c11f89bb0dae 0x8fe08b88e904f6)))) (q (q (q (w 0xda13dc7271375 0xdc4014b15864e 0x24fc39e89590652 0x9ec39889b9047e) (w 0xda11fc73b135a 0x110459b48038652 0x1e54508847708fa 0x6641b08b490b92)) (q (w 0x161c26c86f510e2 0x284610e825c8f2b 0x2c7611f82fd1149 0x2562597c0c50255) (w 0x3764491873d0602 0x13541fb85a50a52 0x2bca59cc23f114a 0x2ce4363893f163a))) (q (q (w 0x127c2c789849673 0x221659c88848b1f 0x268a59cc6171b09 0x1d9259dc4450562) (w 0x84411c8cb500d2 0x194c3414b458222 0x1c2c18687cd0ca7 0x13644a082eb05da)) (q (w 0x34ec2d488151432 0xbe43938543177e 0x1b763bc84e90dba 0x1f3645383011249) (w 0x33423383cf0db9 0x1de41e584d1008e 0xfbc20f800708da 0x1b140628519008a)))))) (q (q (q (q (w 0x14745828383019e 0x34d43ad40478242 0x33630d86c30bb6 0xf2e67b83d30801) (w 0xe5a22ec45d1531 0x15c427f446d857e 0x15c62a5870089ff 0x132236ec5031a21)) (q (w 0x334c26847798da6 0x2d3636985430ab2 0x1672125c6b70495 0x27f22cec6c50a3a) (w 0x35125abc0a90d6e 0x3ec2674b5b8da6 0xb24021837096c7 0x2e06088884296fb))) (q (q (w 0x2e1e07480f91085 0x34425cec0fd1a91 0x1b1c1738d4b168e 0x1a5434c8b7e968f) (w 0x1a5635b874d05c2 0x280234cc4eb0b5d 0x2dfe054874d8aa2 0x299c50a863d0971)) (q (w 0x167c239463d8d76 0x1b7c3138b4688e7 0x14743628b9d0d5e 0x37b412686e68b3f) (w 0xe540b1881b06aa 0x14743628be717ca 0x167c171826b0e62 0x346436f42e39a46)))) (q (q (q (w 0x167c13582e30996 0x2a544b6851d0d8a 0x93a171c9511376 0x286441587d7158e) (w 0x1b642da88211052 0x3532127c4f507aa 0x1b6456643558c52 0x2722cfc04f0096)) (q (w 0x12c0288207069e 0x81c061822c813b 0x1f5401a8131158e 0x5e4231809d0ee2) (w 0x20041ad82810f06 0x29d44198753100a 0x23ec69d819309be 0x17f41ea82c903aa))) (w 0x87445b89930b6a 0x26a427489e512a2 0x272c28a89d90a32 0x1ac9bb0a06))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6235476935654773530676),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,110512261349521),(11,604172774658078561908974387348),(13,881448370657337264748827418629),(14,7674638256168252850309),(19,1148545463831855273),(24,2576175540340142186356811485421599),(26,345768261637968991077687727305624535072820),(27,4685909879624235917343),(32,113260906135695),(35,41376907142754612520412621080069939252),(43,178283314408939000453610389508),(64,3166850113202627106908418604445470220431294481),(66,9887945740058032709636),(70,7563957791726800871560),(71,12953485364),(72,108313439240333),(73,1071984268623061157),(75,1843241),(79,315820256148460409418912161102249963167880),(84,16979255381),(85,1121530462063894697),(86,1376296),(89,876630),(96,136904567357609),(100,20771662175343573903664473109309235260),(102,75264081897717705106325636),(105,15089819494548301324294),(106,1121515609998917656),(113,2535593389368158013299577647177748),(115,1135012671898681500),(121,66497856775238581711151237),(133,136350113407108),(154,1044962122311000230),(162,2150128559605231334346751075393563),(164,21104030009139818081447655068085469228),(165,136903694917801),(167,9408654724793481027741),(168,68007944125088694094856325),(169,8377209640307959275337104757555287),(173,136904768774360),(187,9298059812248247607377),(189,106389051208817216156344337),(190,12618036868861905264725),(191,1040457422299799716),(192,292183169117072673797705310239),(193,12752167047),(217,945889557857612048679974739999),(220,6235476935654840655957),(221,725166955476254736),(229,1044931332159897735),(233,35062427847049946270531604),(234,139648648118398),(235,136903559970902),(236,520009949623907065356184682592640187359264),(238,107598124629397786098835497),(239,107598678045244540498288645),(242,59156568563266547544185103954687098884),(245,574474001590633507421867573417),(249,99517413433477),(257,2150190453584585897409895756611588),(258,58337533764408135539343493),(265,8523422693281852891271),(271,59489605696771159777096836939048624165),(272,548888),(274,106390084249006641502658592),(275,16644579424),(276,3800484193329906098249),(277,31133566511758590756855849),(279,8265100717857529208985),(280,117661570236615),(281,124809201172684),(287,136903425990740),(289,70125556787483129102409863),(290,7121298999746992775313),(293,2535603290470768222057908778188873),(295,59318908937546827281852354479853346822),(296,76775054691296552574107801),(297,12483674284),(298,15532689986502424977493),(299,14020088513049668231213),(300,144294679032498808326202026140991415001134),(302,11274821685),(303,37480722203628425615786021),(306,126034501461787381667758092),(311,139102516584605),(315,262474421489161483201370275844),(316,10551960975468025610271),(317,136903425769556),(319,108203214755541699262930991),(322,4259921471595942880631744066504414591539576864),(323,1144011623473594384),(324,105015844151468),(329,16040476847),(330,8781442908838572581009),(332,17614096561584327188257083269163917359),(334,98967322034241),(337,6678482549341814923397),(339,66499000473372251483439244),(352,70125667467947571225632921),(355,114852565098911131977089069),(363,2555846082063747991168796903096350),(364,8458066897759923964227587458506773),(369,76775976767255719562608692),(371,103366241058964),(376,136901278269492),(378,136904231075936),(389,66801121450496542247518344),(391,9224471039422762557627),(392,544759509646406076895413289100),(395,138555311210687),(396,815247201072816281),(412,106115557081245),(415,106691430237673463931879497),(419,15975276702193544232968),(422,1139529467276009619),(425,19608344260406572546971165953113079881),(426,1121489227089059976),(428,604184865318429938479321612437),(436,12953575596),(437,106115691282591),(440,140200686010534),(441,108203214782563847118823494),(444,9002857884217687482516),(450,314474552969101674194794111049),(451,38388006895679902000398401),(455,136902083346496),(456,981897982155816976),(457,116558702747783),(460,262473514794756239832910438404),(461,12618104422856315822147),(463,136903493492889),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(474,102762421323925919113617413),(475,262474119257666047147497807878),(476,8560262144832491298952),(480,8560320698774204096645),(481,1031444175731146949),(484,954875284611965060),(485,59489605733910268203474826212166672452),(486,1026937276964839556),(491,9187550532977523621985),(495,314471832406315624271284772884),(503,963883583378350214),(504,14093884496543895789647),(505,1035945575462789254),(506,1035945575865442438),(511,255046177048825345263880806473),(513,3121495),(515,812120101089506725772310945817),(516,812120101089506725772176728089),(518,487322567291501352247799435107966036549698),(526,15053020595190753755202),(528,112709740839044),(530,102763306808175503287689289),(531,113809252466820),(533,32947139744644019507281964),(534,120406322233476),(535,14647106653327127003140),(536,136901815607429),(537,37783433336941040001228877),(541,9002826355171669549204),(542,1639370194458026028),(544,20605184100368234344513846969725632540),(545,106389051217824415880847377),(546,1044931881915957381),(547,589330793883514454853947883652),(550,7564052382712339865754),(551,1040457422366900393),(552,130857387729065),(557,8117540287062857785477),(558,2150170653798176453410861072367660),(560,8523413694880100516009),(562,129661352860747545828704270),(565,1148555359906676895),(566,869299194304921745),(567,114852565098911131977130029),(569,5152321366493966170438770516803726),(576,136350717378613),(578,539803519761609985081052635269),(579,9187519004480456163497),(582,1022438075987951764),(592,12618104422856315822099),(596,9003029041897000100018),(598,981902380739747986),(603,138555176222816),(605,12544200349672429617172),(607,35666890761360860283920409),(608,1117009261793714201),(609,16711139452),(613,990910679573102740),(617,9261364524272049627284),(619,70125556787483128968192145),(620,1540282755513507910),(623,12618009843414641926169),(624,2535568626033715987675235796721724),(625,19275996696640531701773554442528407620),(627,8191327264453851922564),(639,1013428127954018461),(642,70126147164368727669645445),(647,119307279974472),(655,136899398991896),(661,2072672),(665,1116985627528806532),(666,129661795582611912733114394),(667,8265145769249180598430),(668,5111721882547674288205326105936020),(671,125907840344228),(672,12618104422856248696857),(683,106389051190796770332639261),(686,4706091006520444807942146875850784),(689,2150173130585465956269840052797468),(690,123155570753566),(691,140204444541154),(693,1148555359906676908),(696,114852565098911131306205244),(709,106389051190798420002734111),(711,103367843513966311968006217),(712,10552235719785313468447),(716,53199193175658590463164552),(717,1148548761561579679),(718,5111783781967674704429161278636185),(719,68623504908040331697814292929934729225),(720,106390084249006641569308697),(721,8412688192242479177875),(725,871547570167862407739535269919),(727,106389051208817217095868447),(728,8302030247444471775368),(732,15436906723),(736,106389051190801168849281056),(740,38386973837479377283588127),(742,102762421323924269040902169),(745,990909029500002437),(748,1062977070777794724),(750,1071984270166614182),(753,2251609936497299083896645445173292),(755,66498779238544706290983045),(756,108203546823956623799140390),(757,136349642924085),(758,7969952809929397239961),(759,29319919509905216216023072),(764,1022608294040697906403258073175),(770,972865490711109768),(773,136352327180313),(774,1134994527540510844),(784,136904567349449),(793,107598678072269438676803657),(794,20771662175342365051649850820803166237),(795,8449599696438547423365),(796,574473699433001609407595872390),(797,62871559003799853940744334),(798,8458022326779689468425633375223844),(802,1121523316177084485),(803,16644251678),(807,1044931881915711623),(808,1044937379474096261),(809,623993719446414914264226988204),(814,7748786679091591310108375009312831),(815,69218862422772157221511304),(821,77077839584549018143350918),(822,2072640),(823,126034796753829742013726788),(832,103669226351082535891025988),(837,2535595865248236584062326535585824),(839,1035932380047982760),(840,5111702061300211775084397369278588),(842,309512818362206001125912772628),(844,106389051208816667205836831),(845,8458052038247732569181269674049613),(851,2576168112700238546999185020272672),(864,109961431023646),(868,16978976793),(869,9335083944373252595860),(878,9187446939739324186772),(883,1035932379846656168),(886,136904230830144),(888,1044962122311188615),(890,3514711),(891,1144052860663316666),(897,1711436585126035516),(898,63140865368410444705342629295335899156),(899,14430019716),(900,4543650978658395246307904674480193),(904,1022576859644949537476464681022),(907,1720444884026638398),(908,1589840494832894014),(909,138549136490620),(911,21104030026474907640352229460342906940),(912,2576175540340474232256487670423605),(914,15237582613719718486078),(916,1008889885857685557),(921,115758927287105394028724292),(922,13355860100),(927,8560329705972452130982),(930,1751936540138848260),(931,1134999473396129817),(932,1098981675319402643),(933,1787965337157812228),(934,9372080965826292457557),(935,262462633392378466706752110620),(936,14093884494344268242975),(938,9924825742699498405954),(939,15384998937023700566036),(940,314473646569812802011128143903),(941,9187541525778134745284),(942,1076487865633128581),(943,1035925232349929606),(944,7969952794534355206277),(945,16710893632),(946,8560329674633686073476),(947,64381941429492603098791988),(948,33551602663459632861003820),(952,3547417),(953,604186074354943536044875022504),(954,1032478869355459468289835941907),(955,3350811),(956,8117540287063797563573),(957,3547421),(958,1843368),(959,14093884494344268259387),(960,17114325164),(961,3547423),(963,3252517),(964,3350821),(966,1126034062429560979),(967,3547433),(968,8412674663849263308932),(969,119688268305299409180672066),(970,11601985134576597469001371658811780238950424371228),(971,6652887872659006132038855888805913),(972,14905446628856040955950),(973,1842030525603495980),(974,14794766178158820032578),(975,1139536613296603300),(976,1134991228535865468),(977,3350833),(978,14942340130748496445506),(979,16644579454),(980,3416373),(981,74959636293042663672438869),(982,138548733837436),(983,2352999700990719471290939779293204),(984,3252537),(985,126035018123768025208995866),(986,1135026966690889852),(987,3350845),(989,123151745007640),(991,136904701550793),(992,1099008066954502340),(993,103915996954781),(994,106115557138606),(995,3547457),(996,31737894552615939261458378806519922708),(997,9298185943824139460677),(998,963862689435271233),(1001,129660873218382780596396061),(1002,3481929),(1003,3514697),(1004,126035018231867610875183154),(1005,130568490055422470280331314),(1006,14610298737421724516418),(1007,139100905971886),(1008,515045625670267095502954946705),(1009,815235655193903188),(1010,2535603292888472296341774558011417),(1011,7748194942241507977804103924850732),(1012,262470492148165809933201719312),(1013,959366238379032733),(1014,1031441426146336915),(1016,9002984003701568995476),(1017,314466089824209518745889587232),(1019,12953534641),(1021,38388006855147505152696351),(1023,1022608598670418695775146672215),(1025,4686035998006323879967),(1027,1026900988382969956),(1028,15385147574505182036028),(1029,900800198816596040),(1030,102266461036689),(1031,16644079646),(1032,1031448024021803144),(1033,954843394345042004),(1037,623995531359238162279860240532),(1038,864771401797632064),(1041,2924873),(1042,3449189),(1043,3481957),(1045,3383655),(1047,3449191),(1048,3481959),(1049,31133566520766339901628454),(1050,1134987379439861884),(1051,9371648620261259255829),(1052,1143994578694602878),(1053,98966314582046),(1055,16712015912),(1056,85772174868508),(1057,963850593599782998),(1058,1035908187637710950),(1060,2048763558749591434808852929445961),(1061,684627416702812184),(1062,124826092412252981700476978),(1063,1008886589873487968),(1064,810728206269186100),(1065,657604719426961424),(1066,314473646569853334957396074527),(1067,1044962122512588998),(1068,65289410715086706596585536),(1069,3800484190580992712740),(1071,126035128795223068785541180),(1072,105563385004096),(1076,16644841598),(1077,8449581680390435315848),(1085,4361203391989789400602839052197981),(1086,136903627808969),(1089,125906229502109),(1090,1121512861286957129),(1093,105564391800885),(1099,8117540287063797440645),(1100,959366238378950809),(1103,124830114032150678625517655),(1104,73752887527039391577047177),(1112,127007486189734),(1117,3557105689),(1118,314471832295657679477908611092),(1122,136354073264332),(1130,702645111263600673),(1134,127006881996969),(1135,15790984952973837918270),(1138,711649014467035166),(1146,14020088505352482988085),(1150,9408969986663605567636),(1151,14093884498193632993367),(1152,15385147562958430838861),(1153,8117540287059971965060),(1154,12986944728737324933137),(1155,136354811027508),(1156,14020097521897922011165),(1157,1117003218775326857),(1158,16980017304),(1159,9335011878531736445081),(1160,115465033918161135642280023),(1161,314471832406347149468475039769),(1162,314474553264218049226603929629),(1163,107598678058758090038738980),(1166,240186967199511615049595871261),(1167,136349710598276),(1173,106114818867366),(1174,40546159957511018193840255936633307289),(1175,15638257736),(1181,16644251780),(1189,8264843959344669401113),(1194,63473212966837899587181743815665393708),(1202,9408699764637844086932),(1206,136903493230745),(1207,1008889885388103765),(1209,1044962122311090348),(1211,8376949633909195156103541373288452),(1213,139104864346137),(1214,16711983320),(1215,8486403092793753395252),(1216,136904567234713),(1217,8052963399303364421297108674953220),(1218,103366958029716727928602697),(1219,9371972920119111884869),(1220,8560262138231931338884),(1222,614086267208168624133937709121),(1224,968391031363379333),(1226,1098977826223325317),(1231,125906699329705),(1233,12819202207),(1242,139648245415966),(1250,9039760383413524357277),(1256,8560329705974532735142),(1257,125906229338245),(1263,981897982155915292),(1267,15101247574),(1268,6678405983748827086872),(1273,9297920213305659523196),(1275,32039670540121858879045636),(1277,9371648620262064889941),(1281,103366958043230825345597513),(1282,626473226892776360596723966005),(1283,846776247090651269),(1284,14093884498194169839678),(1285,12618104422856315822165),(1286,14020088513049064284205),(1287,9150490364358582894632),(1288,4362510377),(1289,9003029036947452944562),(1290,3416421),(1291,12618104421207048380447),(1292,3383639),(1293,1008916273667170389),(1294,13023964333070359429180),(1295,255044061096568090692025655304),(1296,3416445),(1297,14056855885013754445856),(1298,2535603292888878138225496202870816),(1299,309521885785522518650746675232),(1300,1540282755513507891),(1301,14020088513050138124341),(1302,38388006850642804872568861),(1303,3383679),(1304,1117002664724045849),(1305,314474553190408551085338230815),(1306,7969952822025367494789),(1307,16443154556),(1308,977380080823631924),(1309,977386677893398592),(1310,1121515614495211592),(1311,119307279958088),(1312,119302649348120),(1313,1121515614495309896),(1314,126035128817741066922393660),(1315,7859218307238809895077),(1316,8117540287063797440665),(1317,126035128930331057606770765),(1318,47522051017484428944849675546907615249),(1319,3137877),(1320,1022576859644922515328005054495),(1321,136349642924073),(1322,9187383865151929393300),(1323,12618144968447303024727),(1324,3137889),(1325,14130642861308324216864),(1326,103669669072943054303297556),(1327,8265100695865148883040),(1328,1139510222869659781),(1329,9150562447237831000117),(1330,1117002668414541833),(1331,3416405),(1332,2892117),(1333,73753182891143743537709225),(1334,136904768684213),(1335,1044962122311188649),(1336,8560329705974398525609),(1337,3514721),(1338,470471015927901549889426481225),(1339,3449173),(1340,123155973701728),(1341,8006598580850152505374),(1342,810733705035423876),(1343,1008889885857685545),(1344,689132662241525788),(1345,102266461061265),(1346,7969952819276588228756),(1347,136902083575872),(1348,127006345150599),(1349,136905640345652),(1350,1121530462131003561),(1351,881448370804924730888380129353),(1352,1116976830227316788),(1353,16980549716),(1355,15200554017583478210592),(1356,262470492037476332793191841836),(1357,139100368904339),(1358,1098995419684708499),(1359,1040437078246555688),(1360,14093884489946221633567),(1361,16644300932),(1362,20771581045703950444968155034079952928),(1363,139654620700759),(1364,7416370328337436999816),(1365,134153036538004),(1366,574473094970082794893887996036),(1367,123154161467422),(1368,136349240836228),(1369,8560262142083443753095),(1370,2352999702199755993894608833871892),(1371,1071984270166769833),(1372,119860794826885),(1373,31133566493744192046047270),(1374,3514709),(1375,9297843613625530097688),(1376,64079746868077093224218708),(1377,8560329678483520290951),(1378,1040442026653720711),(1379,812120101569158100485778120709),(1380,127006345175209),(1381,1117015866312695895),(1383,1159778962943774404862602389654696777102917657),(1384,7969952817076222886035),(1385,5030510527697029477226264367079497),(1386,139648245465214),(1387,3121509),(1388,900803494868099159),(1389,8560320691626036068485),(1390,7895855029177391915049),(1391,2535603292888472287334577115463712),(1392,8560320698775009566884),(1393,1071984268623085677),(1394,136903559659584),(1395,1031441424804364421),(1396,7969754636151019479173),(1397,12618144956902162473030),(1398,2576175541550174941234547688718396),(1399,1010196854899879905402200621122),(1400,7822320290747717984280),(1401,136903425425472),(1402,604169449632333145829630550077),(1403,136902620020800),(1404,8412616116498780954676),(1405,547205164254908450115043344416),(1406,139100368904325),(1407,1121530463137751241),(1408,136904768659657),(1409,1724930340235698246),(1410,711652310518341665),(1411,274854729019115366590001463342),(1412,3449175),(1413,3137879),(1414,3449161),(1415,2109610786955935926285395525402656),(1416,2109610786955935926285395525107720),(1417,2109610787560398836092710112460808),(1418,4685909879623765975069),(1419,106389051217826615441072201),(1420,15100788766),(1421,9297861642867715055701),(1422,1121512861085474869),(1423,1116978479696093205),(1424,102765963206876661629493330),(1425,14020592917858611003452),(1426,136901345706132),(1427,14020376745076497219676),(1428,103367843486943064869191750),(1429,8560081976655388745861),(1430,1044962122310926471),(1431,963857191877648518),(1432,118207700779032),(1433,73750083410241861267726360),(1434,14020097521899197399100),(1435,2393564522011669832017055712854048),(1436,1121523312151003272),(1437,8560149530649933635717),(1438,9003056068993060806852),(1439,841837009926003066741935742996),(1440,2535603292888472296343975930331168),(1441,12654903335411828588576),(1442,1044962118485704857),(1444,14093884498192089227295),(1445,102762421323925919114084425),(1446,527425932573040667241065750621),(1447,1031423832416821381),(1448,3121493),(1449,7708157486397560741648699153154068),(1450,314474552673922235021151223861),(1451,136347294294101),(1452,1071986469256953937),(1453,8117553797861740028052),(1454,1098981675319574661),(1455,134153036538020),(1456,136903425753172),(1457,73752444949314404688797829),(1458,14020088509750529646652),(1459,1098977826827509908),(1460,136904768676053),(1461,102762421346446116274118676),(1462,1099004215777730733),(1463,2109610786955935926285395390889992),(1464,136904768659609),(1465,1144051203005816857),(1466,139654687866944),(1467,292183169190877666690479087648),(1468,136902083592256),(1469,136901278285876),(1470,140200686035079),(1471,9371513496330056687701),(1472,963854441890480214),(1473,8458230324885248585012813404741700),(1474,864776896871931929),(1475,7896021699202881994838),(1476,16644759576),(1477,12581075792630986735624),(1478,841834289141892124979080306756),(1479,8560320698775009263749),(1480,2352987321590326626475598363656200),(1481,1121513960731123737),(1482,138555176222784),(1483,4949484888639168088682494141178004),(1484,869298093987987615),(1485,77075994671426125643939976),(1486,959370086871089305),(1487,136901815607460),(1488,8006751665302721077273),(1489,14130498728526183006240),(1490,9335025395928627650713),(1491,136899801382942),(1493,1144051205825085493),(1494,65289853509024612403519621),(1495,1121530463204745369),(1496,117658012532766),(1497,136905573990601),(1498,103367843513964111937658905),(1501,16644841536),(1502,292188911588520834529724375060),(1503,1144019871287582878),(1504,1044962122512515238),(1505,117658348617861),(1506,16443228326),(1507,13171538285660035973180),(1508,136354877857879),(1510,16644759684),(1511,73752444949314401467441285),(1512,38388006855147505354022943),(1515,2576175539735679267542296971943956),(1516,1117026860624420998),(1517,314470321470415540720478142508),(1518,8560302678878136598664),(1519,1071984270167023791),(1520,37783285731457754704044064),(1521,9224471042172816867506),(1522,73752444805181622010978437),(1523,73752887527039391577047172),(1524,9371648634557662142485),(1525,703177750965524787600768081940),(1526,85772175327260),(1528,8486358055704008655001),(1529,7969898751339095335045),(1533,127006345150639),(1534,1117002664724062233),(1535,103366240837765),(1536,10268737622),(1537,7969952822025031950489),(1538,12581242475301330321500),(1540,124806717800596),(1541,14093884496542821785631),(1542,16644251734),(1543,314474553190408551085539557407),(1545,114852565098911130903347229),(1546,9298023808193663434908),(1547,9224493560170953719986),(1548,1031423832416747653),(1551,8301827554674377588872),(1553,15100739608),(1554,12618104422856248696905),(1556,314474552120375782775898505247),(1557,14093884498194169970750),(1558,136349642825769),(1560,9298194926832661831741),(1561,125355601207437),(1562,1117009262330716185),(1563,6493974569610130817105),(1565,564567155771003225575670390932),(1566,9187469459386929922181),(1567,107600485893721058859302980),(1570,1116998822943662096),(1571,314472436869243447634991497248),(1572,16644759582),(1573,102762974748767778006278212),(1574,106390158035981287140098077),(1575,21103847432788343848839105142306635796),(1576,62871780364728738858016908),(1579,981897982156210240),(1580,62871559003799854209179781),(1582,118210385412126),(1583,14130629332913497563162),(1584,106390084249003342833516576),(1586,14020088509750529458235),(1587,14020088509750529450013),(1588,70125667490469417988456581),(1589,125906229428372),(1595,139101174407316),(1596,107598678076773038438522948),(1599,1720444884563615838),(1601,134702322122836),(1603,8781695141208057897161),(1604,9003002018100078477460),(1605,8560194582591139094664),(1607,108312969494662),(1608,1148555359436914878),(1609,76170185763930494244798588),(1610,138548733771806),(1613,37887298265750795507885342006801834129),(1614,7637744768021773295756),(1615,269902968788186869195566759980),(1617,981902380337037398),(1618,519972560299795235629690440237428496515116),(1619,1148548762098712766),(1623,117110941851805),(1624,136354073288905),(1625,604183655912936430039030988932),(1627,9372080983420290474079),(1629,12618036865563303231561),(1630,9187577554024457953446),(1631,2576175539736011349473519827648544),(1632,2576175539736011340464119670374431),(1633,122408425186410819356295234),(1634,119688342092277903713206338),(1635,7969808679346279424133),(1636,117110136447109),(1637,106390084249006641368006681),(1640,547233272554991255436640575520),(1641,959366236432547868),(1642,7674633752568625479820),(1643,2535593383625649662643498954268701),(1644,8560262142083443769477),(1645,73752444949314404689027219),(1647,2352999702804366491168061698342932),(1649,2576168112700718175857000131002400),(1651,14093884498194169970782),(1652,7674633752569565028492),(1653,127005539819679),(1655,16711852233),(1656,102763306749625409193877529),(1657,1117002665260949529),(1658,170161456540424463659548822817798074441760),(1659,108203214755541699263078479),(1660,7084310912915574169664),(1664,1148544913740734662),(1668,12544222866020157857817),(1669,139100368904345),(1670,12986944728738331992096),(1673,7969898762884168753285),(1674,240188780625143527393370308625),(1675,7785431306752970793092),(1678,136904567357641),(1680,130872307921278477994967060),(1681,136904567333017),(1682,292183169117072673797705031709),(1683,12618036868861905264713),(1686,8117540287063193264261),(1689,292183169190877665041144496160),(1691,38388006895680449608409117),(1692,17614238560735380151456110419145769004),(1693,1144031963700273247),(1694,972865490711117959),(1695,314466089898014509989328732192),(1696,1589822351414583366),(1697,8449581680390569533588),(1702,1044928033423761544),(1703,9003056068993060610221),(1706,9187550532977523703905),(1711,52896666541324006669254792),(1712,1121499673456427156),(1713,14093884498192559169598),(1716,16980295766),(1717,1008890438164185184),(1719,8560262141533687939208),(1720,106389051217826615440695321),(1721,8449599694788474871961),(1722,9003002018649833898131),(1726,314470019017617729175188652064),(1729,70126147096801536703266948),(1731,8523301078498788278405),(1732,628942455813101224312129699972),(1734,1121523865933766809),(1735,136904567349401),(1736,138548733771862),(1739,314474552895283167754157989920),(1741,7261830582517546880698291272876038),(1743,1121513417351659677),(1744,2576175540340953888138649257287712),(1745,711647912471830561),(1750,106389051217824415410806801),(1755,2535603292888472296341775363342365),(1756,127006345150633),(1757,106390158035981836895911967),(1760,1098994319703179412),(1761,9187437930889862357145),(1762,881448370657337264749968695332),(1764,8560104494653659848837),(1765,7859258841835083341957),(1767,8301827550826086908040),(1769,1031442526463664276),(1770,1121523864054440089),(1772,136905573990569),(1773,1121523865060606036),(1776,8449599694789079015572),(1778,1103512766160625830),(1782,136904701550745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755731 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4c06887eb002d 0xf3c3b885f70262 0x11fc6d685ef103e 0x20e200bc1930592) (w 0x8ec2fb8039008e 0x2764129880d0526 0xb2428186170a2a 0x2b241b4896b0422)) (q (w 0x1641aa409d92a2 0xc341bc80f11072 0x5c448809d049a 0x272c28c89a909d2) (w 0xda410886c50c2e 0x140c69d89511592 0x14544ec81d511f6 0x144143823a802f))) (q (q (w 0x26a410880170092 0x27fa00bc6170a32 0x164561405196ea 0xd400b89ee813b) (w 0x7bc0f681e70296 0xb8c45b89511376 0x2dcc49a401793fe 0x186c5b44035916e)) (q (w 0xb8c00b80348187 0x2e5c267401793fe 0x81e016845a806b 0x2d2116c3bd1b05) (w 0xa1e0e180bf08d2 0x350a171c61b1679 0x2ae420d422d845a 0xde65d589fe869f)))) (q (q (q (w 0xde61bc896d13fd 0x116e2c184770bdd 0x128c01680290db9 0x22dc17e805088c7) (w 0x5e4dd801706f2 0x15cc2b682870011 0x15cc2b6800880a3 0x14563698cda86f3)) (q (w 0x17de06280cb02cd 0x14520abc53d02ad 0x14445364515894e 0x13ac08f89ca8a7b) (w 0x26ec67789a88dbb 0x203608f88b68ea7 0x1d4c27884fd1396 0x22461df8b628ea7))) (q (q (w 0x22da3a9c75313fd 0x1b763a984f90dba 0x13323a9c56d0999 0x25b636984a701e2) (w 0x31e01480c70745 0x15e23cbc4f50f2d 0x32fa54ac41f0852 0x13e46304ac38b0a)) (q (w 0x2cf65a4883a959b 0x189c4a3822b1279 0x2d1e00189190c1e 0x41a185c3f50615) (w 0x2d442e64b63800a 0x34c1ec840496a3 0x2dce15c8b2a81a7 0x14a219fc68d067d))))) (q (q (q (q (w 0x49c4704b97824e 0x1adc27588bc9753 0x126466f48bd8b0a 0x169a5d5c5510d6e) (w 0x1adc2a88a1d943a 0x2ea62c68ba8976f 0x28225dcc1871a65 0x192c3e04ba39746)) (q (w 0x13c025874a8f83 0x1d2e08f889a809f 0x2f2e0478301126d 0x1c5a160c62b0581) (w 0x345a5e9c58d06c2 0x1a6c12f4bd580d6 0x1a6e50a8dc5151e 0x1c525c6c3ab1719))) (q (q (w 0x11dc2d3465d8cba 0x27dc25c4bef8b12 0xf9432f40dd81ba 0x3bc268465f80c2) (w 0x27de36783bd094e 0x2fd62a88499097d 0x195c501842f0fb9 0x3ec5e7442f8b0a)) (q (w 0x16062c08a98979f 0x2fde0e382bf017d 0xa722c8c7830b21 0x24dc08f86c51bb2) (w 0x4043b34bf9811e 0x301e2c68d708ecf 0x1dfc54c832b06cd 0x1b8c38a8ce70506)))) (q (q (q (w 0x2d8a1b3c7a50f72 0x2fe44a6400b8016 0xa9e2b682a68f73 0x25321a3c347103d) (w 0xe5a3dcc7b90a06 0xf1c6444b638672 0x1c1c26443c78d9e 0x150c3628503187a)) (q (w 0x162a5fcc94d0946 0x1ae431a458b88ee 0xa2231ac6e30ab2 0x1b5c0ec4c11862a) (w 0x16142d68a2f1432 0xc34134828883b3 0x2c92144c23504d3 0x7b410886171b92))) (q (q (w 0x10362ef840c9837 0x194a60ec1a31b6d 0x23740f5841f08ce 0x355435687eb054a) (w 0x7ae3df862916d2 0x194e1ea85851605 0x2c242748a0b1481 0x194c36b858510de)) (q (w 0x1bc6a64c2189d2 0xfa61f486f0984f 0x1ac418980c51555 0x1b4416485b7019e) (w 0x85c6a78252819f 0x30be06786d10b6e 0x7d42eb827105dd 0x31439f82718da2)))))) (q (q (q (q (q (w 0xb242db80cf185e 0xf041ac8c18819f 0x284a39fc6d103ee 0x10a41778253095a) (w 0x175c1f783590c9a 0x1b4400281f70782 0x16dc10c8b2c85df 0x86417783a287df)) (q (w 0x16dc2f985f117be 0xe82177c0cf0592 0x176c015835907d2 0xb242db81f504e2) (w 0x1752138c0cf0da2 0xfbc1d083598ce2 0xbbc06786d10b6e 0xbbe16485b70e7e))) (q (q (w 0xe82118c6630461 0xd621f7c5db171e 0x17d410c83ef191e 0x33c36885b70462) (w 0x7dc1f7423185de 0x17cc2f882190746 0xbbc06786d10b6e 0x8c41de83588433)) (q (w 0x1b442db82ef0432 0x175433885f08433 0xfbc0fb8c8f0746 0x8c636885b7019e) (w 0x22177c3ed0de1 0xd641d083c50cc6 0x85c13882530952 0x1b4416485f50be2)))) (q (q (q (w 0x8641778231019e 0x12a44b943598b6e 0x7dc2ed83c50012 0x1b4416482710746) (w 0x16dc1778231019e 0x181c10c835907d6 0x8665fe89c6819f 0x1b441b487c516d9)) (q (w 0x22240ca88ec8463 0xd6641e843c84e3 0xf1636783c30ba9 0xfae4db80a9138d) (w 0x133c264856d0015 0x3ec21343ed894a 0x1b3c5f140eb81d6 0x16b42a38d3887df))) (q (q (w 0x12ea21ecd0d0b52 0xa0c67340dd81ba 0x15bc46244a99ac6 0x98c04244ad8ad2) (w 0x133e3698a9c810b 0x8122b4c1030ecd 0x6f407942058492 0x15be0828ada81e7)) (q (w 0x215a2edc6bb0c65 0x1b0c17146338c0e 0x1bc63148c2685c7 0x2a3a118c36d0461) (w 0x1aec6e2473f8d76 0x1e5e30087968ecf 0x1da241ec4f71719 0x13ac5d547698c62))))) (q (q (q (q (w 0x116e1e8845a90af 0x260a31ec3af0c79 0x1b641a9439b8736 0x1d6636b875886a7) (w 0x11020d9c6d70365 0x1b3c4964435886a 0x1f9635c87e48883 0x54a120c2410531)) (q (w 0x1542cf41538dae 0x2060c580808533 0x9620c5c6d70bf1 0x13c43ca42418482) (w 0xd9e63f836684b3 0x2fc05b828b014d 0xa2e1dd87c0816f 0x10ea2cfc2bd0fc1))) (q (q (w 0x10ee53788dd0d3e 0x17022fcc2471829 0x3e417345c188fa 0x1f060778d748f2b) (w 0x1da224ac49519a9 0x1edc20e47e1860e 0x126452e8cba8f6f 0x25ce1b08c94925b)) (q (w 0x1b5c4f680271401 0x27420bec54102fa 0x2aa2230c21108c2 0x1cec4fe49838116) (w 0x284e2758a0a93a3 0x25a252ec1f10479 0x22d4547c73d0602 0x18044f189a71302)))) (q (q (q (w 0x2a764fe89330bfe 0x278c067825d129d 0x1f0a4a7ca9d13da 0x37541784a9d99d6) (w 0x269c180825d116a 0x17ec499894f0c06 0x253e4fe8b9513fa 0x1a9a30ac615175d)) (q (w 0xf7c0d18adb8d0e 0x13ac06880f511b2 0x3d458d89d113ae 0x2c6e5ca89fc87bf) (w 0x1ff432b85450d35 0x280c1a9822b0d76 0x186c4f689e30b6a 0x13ac24c898f0c1e))) (q (q (w 0x16144a7893313fa 0x16421a9c9d113ae 0x23e40b488050332 0x1e8409d80251416) (w 0x3d459281170222 0x13ac2a1855311b2 0x27f458d89d113ae 0x45c0c088f882d3)) (q (w 0x1b7c294897302d2 0x12bc26a89a706a6 0x2a2c58d84eb0932 0x130c2c286d705e2) (w 0x5a64e889d713fa 0x14941a9c3011169 0x2a2c0b486270dbe 0xbec58d89fd1266))))))) (q (q (q (q (q (q (w 0x1a420b4c9331636 0x247447c45918c0a 0x12640de81b511b2 0x1a464e889d709d6) (w 0x1814021802b1069 0x149452a84930582 0x1a6e45a86f100de 0x2a5a48ec1111169)) (q (w 0x2fc2fe847512ee 0x4c0f8802513c6 0x27d427581b9131e 0x27444eb84c30b0a) (w 0x22d403782bd047a 0x5a434d89a70c52 0x1bc448e89f313fa 0x1a6e4fe88b502d2))) (q (q (w 0x23640bb852515d1 0x34cc47c85530b92 0x1a6c08887a1022e 0x130c4b486d70b0a) (w 0x275c27584990e7a 0x27f40b488b513a2 0x1e8639389fc8d37 0xdc0bc80990f31)) (q (w 0x11ec47c89730f4a 0x205446c85ad035a 0x15142a9854f0f06 0x282c69988051432) (w 0x1cf44b48691111e 0x1e8450086d70b0a 0x12644c789f50d36 0x27f44e889d709d6)))) (q (q (q (w 0xae44474099916a 0x8ec0cc819712d2 0x1644306804311f2 0x10e03a818717e6) (w 0xa44b48b73111d 0x236408681a30342 0x149452a86050086 0x10e0c380750c5a)) (q (w 0x1832086c21102d1 0x27b42fe89e303e2 0x22d402189a7021a 0x6e425789fd05a6) (w 0x23e427589f502d2 0x27444eb80990332 0x1bc37882bd047a 0x5a445a81ab111e))) (q (q (w 0x2644e889d713fa 0x27f431489fd172a 0x27f45ca82fd02d2 0x26639e89fc8087) (w 0x11ec37582410719 0x17241b087590f8e 0x23e440285450a9e 0x1c6c18d817d1a66)) (q (w 0x12644c78aab16ce 0x28042c286d709d6 0x22d40d482c90e4e 0x1b41fb89d712d2) (w 0x4f42948073111e 0x13544e882f10132 0xc2fd86df095e 0x27f40218a8b13ea))))) (q (q (q (q (w 0x18441a80c502d2 0x1b7c09e852900da 0xc2fd84af09aa 0x10c545816913ea) (w 0x5b2086c9d113fa 0x1f0c18a809103a2 0x2efc1c08415002a 0x11d40c1820f0396)) (q (w 0x16b441a871b0e6a 0x286446c881501fe 0x34cc2a085430aa6 0x1b5c2758499018a) (w 0x4343938a010b0a 0x2644b481a905e2 0x2744096852913ae 0x17ec36f84af09aa))) (q (q (w 0x10c54589f50006 0x90200ac16913fa 0x2f4c3a8838d08b2 0x1f1c43885c906c2) (w 0x1bd447c85450a9e 0x5f438d8d33100a 0x2aac5b389950636 0x6a429483f7002a)) (q (w 0x12bc26a898f025a 0x2644b484eb0932 0x1c9c50085850dae 0xbc416489d113ae) (w 0x27d400185fb0dbe 0x5a44fe80431516 0x2464ca87ac802b 0x5445a897307be)))) (q (q (q (w 0x161436b809912d2 0x5a417887271402 0x275c4fe80431516 0x18441fa401593a2) (w 0x2f3c3578be48087 0x1b4c07e813f0f5a 0x5a655c8412821b 0x17e43738ded13f9)) (q (w 0x81c0b180991036 0x1eb41648b5d1132 0x43436980fd0122 0x2f3c0108dc08123) (w 0x14744fe409981fa 0x546c840918122 0x3702048c0911372 0x161426d410d8d42))) (q (q (w 0x16a20b6c6890d0a 0x2b944e3417d9a76 0x180c5b741b98602 0x143c23f83af00a6) (w 0x6ac4df8301114e 0x3dc09f41cb89d2 0xc562c284a88483 0x24fa1c0c1a91599)) (q (w 0x1b9a1efc55117f2 0xadc54144138526 0x1b7c1088de4856f 0x163435344598c2e) (w 0x13f43a5447b8332 0xf7c1784541927a 0x11ea1efc73b1286 0x1a34337454586c2)))))) (q (q (q (q (q (w 0x23846038545102e 0x1c9c4a886e3024e 0x23c49b873b1286 0x2be417886b707be) (w 0x23822a7c74b0182 0x1b8c36a81270a8a 0xbc439d89430b23 0x2dec1ef808f126e)) (q (w 0x2a3434f8a71128e 0x52c49f45f98c5a 0x1d2a0a5c5f90a9e 0x18b4580893f09f2) (w 0x1cec4a1814b0a82 0x23c14e89368297 0x153e5e589188a83 0x15de20f84290aed))) (q (q (w 0x52c48c8bcb0e95 0x360c0108ae08297 0x1b1454645f98d56 0x33d2306cbcb1232) (w 0x25444a286e30b0a 0x24dc0d487270182 0x154435b84f3011e 0xc39d894305e2)) (q (w 0x52c4a0860d127e 0x18364a48bcb1232 0x1b143618af9127d 0x2f2c48c860d1bb2) (w 0x12e453482248c1b 0x25442a884990b0a 0x37643628727127e 0xbc406089450d6a)))) (q (q (q (w 0x13cc04789370352 0x52c4a0873b1286 0x952112c54f0c1a 0x2cf449f886f09d6) (w 0x226c04789370d8a 0x250c2c286d7044a 0xbc40a589410e76 0x254431386df04ab)) (q (w 0x20ea2a7c93d0e4e 0x37b44a386531816 0x23c49b82f10dc6 0x52c4a0854f09e2) (w 0x226c49f873b1286 0x2d1a112cb7b044a 0x8942a886df0bf6 0x52c4a082f11292))) (q (q (w 0x52e4a2873b1286 0x25f40a5825516f5 0x161c6a085ae8297 0x95635a8ac2844b) (w 0x1b8c36b85451075 0x1544274808f126e 0x24fc39d894305e2 0x52c28889410a3a)) (q (w 0x121c48c454f96f6 0x23c49b889b0602 0x12e43cd83588b5f 0x1c5c346835f1696) (w 0x28bc6aa865519ce 0xc7c195860f14ce 0x365c5a08817102a 0x52c27489491996))))) (q (q (q (q (w 0x24dc39d89430352 0x1b8c49f86b7011e 0x205c2e0435985e2 0x1bf432289448b83) (w 0x299c5108b4b0972 0x24fc35b83df09d2 0x1836178814b0a06 0x140c1ef8ba906b1)) (q (w 0x1cec4a1889b0296 0x159c2d7893d12a2 0x8dc1fd8c3e86b3 0xe6c15e84d90762) (w 0x21bc3ee887f1612 0x2f84513882108fe 0x16143ff855d1ac6 0xd6c22d86e30dae))) (q (q (w 0x8443938db912a2 0x1cec4a189391292 0xbc435a814b09d2 0x2c4a2d7c9410c1e) (w 0xa72322c47707a2 0x250c44d81a90b5e 0x251404789370e76 0x205c346860c8b5f)) (q (w 0x6a42748ccb0d4e 0x23c49b873b1286 0x52c281893f07be 0x23842c682f10dc6) (w 0xa746dc812706b6 0x16dc2d7872712a2 0x24dc1ac86ad0b66 0x24f439d8943011e)))) (q (q (q (w 0x2e5a1acc54f1136 0x1514470854f095e 0xd644a386d50aa2 0xbc4371814b09d2) (w 0x23c49b873b1286 0x170648085c08b5f 0x194c6b1835b14e9 0x24fc3dc89410b0a)) (q (w 0xbc439d89430b5e 0x251c49e814b09d2 0x2c3a2d7c94506b2 0x1032306c47707a6) (w 0x792337c7cf1056 0x1014563804b049e 0x1ad449c866f0f2e 0x6a42fe860d0b6a))) (q (q (w 0x24dc178814b09d2 0x93e39d8943011e 0x1ad423e864109c5 0x15f424f8b3689c7) (w 0x10743c4824e8cdf 0x24e44a4860d09c6 0x1b6433785fd0b6a 0xbc40a584e90352)) (q (w 0x1cec4a1808f126e 0x2c4414c8814849f 0x16d42c184770b52 0x299c06e46918bfa) (w 0xe045b788170096 0x16bc5bd469b8352 0x101441181e48b5f 0x107402583d90f12)))))))) (q (q (q (q (q (q (q (w 0x25241da842501ba 0x17042da86b51272 0x13a40d485fd0c1a 0x23c49b82f10296) (w 0x1792212c73b1286 0x8dc4a882010daa 0x76c34187270caa 0x209c63c85c50c7e)) (q (w 0x10943f787f51056 0xc0448c8629057a 0x1a6c23a847f10fe 0x24fc57c85c10c1a) (w 0x13a44a4850307be 0x153c44d81a90296 0x23c49b873b1286 0x17f42da82f10d6a))) (q (q (w 0xd644a3893d128a 0x16143298366884b 0x1b8c561854506cf 0x24e4348866f049e) (w 0x1ad404789370352 0x16d42fe84e30db2 0x1cec4a1814b09d2 0x2b5c63c424f85e2)) (q (w 0x194c4aa864308de 0x17f435a86e30b0a 0x138c127854716f6 0x52c27482f11272) (w 0x1cec4a1854f1136 0x17f42da808f126e 0x25044bf893d128a 0x93e1ac8947084a)))) (q (q (q (w 0x2554217840308dd 0x1b8c2c28653070a 0x22fc2b4802f16f6 0x150c2a3855909a2) (w 0x24dc4a189391292 0xbc435a84e9011e 0x1a8c1ac89470bfa 0x14a44a085af0d5e)) (q (w 0x153c0a5873b084a 0x93c1d883ad0752 0x2b0a201c93d128a 0x1b6435a81a906ce) (w 0x1a44337822516f6 0x13a417889390806 0x153c44d81a90296 0x23c49b873b1286))) (q (q (w 0x10944a086d912fe 0x93c1d68359128e 0x2caa127c93d128a 0x11fc0f8887f057a) (w 0x49409085ef10a2 0x250c2c2814b09d2 0x9621b3c61b0e76 0xd9c47085450ab2)) (q (w 0x1c9c4a886e30a82 0x25fc36c8529095e 0xbc449c894909aa 0x6a449e814b09d2) (w 0x1cec4a1854f1136 0xd644a3808f126e 0x16444a8424f849e 0x24dc39d894309d2))))) (q (q (q (q (w 0xf7c1ac8947011e 0xbc40a5824f1282 0x17846d0424f8e4e 0x96636c8585070e) (w 0xd6624c85511a65 0x2464001825916f5 0x226c0d489490602 0x28e428689410a4a)) (q (w 0x52c274824f07ee 0x23c49b873b1286 0x7a46c3425985e2 0x9c092812110a2) (w 0xc0448c862d0422 0x1fcc4a88259128e 0x149444d81a90932 0x1544274822511c2))) (q (q (w 0x14344a083f71472 0x250c178814b049e 0x9e04789370e76 0x25442c286d71b41) (w 0x1ab432a82f90e3a 0xf3c1088a6f156e 0x18b412c8947004e 0x226c18081a91232)) (q (w 0x14342928a391282 0x52c274824f07ee 0x23c49b873b1286 0xd6c6b1402785e2) (w 0x52e23b85ac811f 0x1bf2013c0271299 0x93e2aa85a7086e 0x102212cc06d14b9)))) (q (q (q (w 0x2c1a178c47d0756 0x274c60043678a8e 0xf7e3e28026875b 0x324a1a2c345004d) (w 0x154c4dc440381e2 0x109647e80268813 0x266369813d0131 0x34da217c2c91131)) (q (w 0x4cc6b0443789d6 0x26e2271c2c9072a 0x12f22a0c9c9002a 0x1b8c576454f8aa2) (w 0x2b8401480cc8aa7 0x146431383bd1a86 0x16462c288568ad3 0x154424c85851a7d))) (q (q (w 0x17863448d328b5f 0x1a4c35345e59586 0x1042314c5851a66 0xb143ba465387ca) (w 0x18441f38cd8858b 0x1c1c1d184108c23 0x9a348c1290246 0xd9454c469b995e)) (q (w 0x25b410383a48d43 0x4aa351c6d3099a 0x24445a46eb894e 0x4a4091884a8de3) (w 0x15442ac88c88e0f 0x1c6e091884e8e2f 0x9a0a4c5550291 0x14442a0471d84ba)))))) (q (q (q (q (q (w 0x11823a5c6df16e2 0x16dc30484618cea 0x1e2617e80268eeb 0x9723cbc23f1149) (w 0x16dc3048d550eea 0x9723ccc0cf004e 0x33c01387990182 0x1d2e3a588b48f33)) (q (w 0x305a3d0c4fd15e1 0xbbc64782d10956 0x23fa255c6090b6e 0x12ac4ad84990e66) (w 0xf2412484230dee 0x175c3b983a9005a 0x195436186710eb6 0x159c4b586091aaa))) (q (q (w 0x33c01386bf0b6e 0x25a42a8895709ee 0xf2639e89590e62 0x222a211c7750181) (w 0x33c01383c916e2 0x18242db8d550846 0x2cfa1e4c73d0f32 0x12ae27986b901be)) (q (w 0x12ac4ac84a50ad1 0x256c47f886d14ce 0x22744b48c570c42 0xf244c087310516) (w 0x1cf4331896b0846 0x33c01386c30ace 0x18242db8d550caa 0xbec4ae43c98f32)))) (q (q (q (w 0x33c3be8027124e 0x11421e4c3c90e7a 0x121a1e4c3c90846 0xbe43568a6f09ca) (w 0x108e30b86df0422 0x1362228c885132d 0xcac3cd45679686 0x45c3fd88ee8657)) (q (w 0x175e0ed8b248ad3 0xbaa304c37d17f5 0xdb45fd46178f86 0x1b0e27b88488ce3) (w 0x1bb2399c15702cd 0x47c394475b9422 0x116433982c08ee7 0x2d140888a43191e))) (q (q (w 0x183c4cd82130e52 0x1d6c49383c905a6 0x45c24c87088427 0x13a43948b71047e) (w 0xfdc243869f0dbe 0x183c3b989bd0426 0x1c9c4ec8731096e 0x84e376875b124e)) (q (w 0xb0610884610be5 0x2adc55580c50e69 0x1166564867504d2 0x2d242ca83cf1605) (w 0x48c40d89bd0876 0x8ec01c83a7018a 0x29e447682c108b2 0xb241088ac91836))))) (q (q (q (q (w 0x1b7c2748731096e 0x257439389d90d8e 0x29fa230c60f0e7a 0xb241e48be7026e) (w 0x1cf44ae86c70dbe 0x9c23089270c1e 0x303c47647098426 0x144408b855f137a)) (q (w 0xc044548ded047e 0x1c9c4ec86df119a 0x12dc35a873d12ba 0x118449387310c1e) (w 0x8fa230c6c70636 0x4ac3fd8ded0932 0x33ac65e88ed137a 0x10c423087c3042e))) (q (q (w 0xb243848007000a 0x257436386df09d2 0x27641e489cd0e7a 0x1cc430784b70e4e) (w 0x2272003c213004e 0x11444d542139176 0x118640487fc88a3 0x1c2635b86b5135d)) (q (w 0x772003c73b000d 0x1b0a0eec863104a 0x9a361c4990b0a 0x13c4322475b85f6) (w 0x16a451383668c8b 0x1b5c47f831503b2 0x217451786e30b0a 0x7aa0ecc86514e6)))) (q (q (q (w 0x22f44ad41eb8cca 0x154417e80df12d6 0x2cfc52788fe86cf 0xbf406f896b12b6) (w 0x774380477389f2 0x205c436828483bb 0x2f9c6758bc2850b 0x1dd616481030fd6)) (q (w 0x29cc3cccc0718b9 0x1e623cdc4fd10ca 0xc6c5c18799902e 0x15441d7879b0e02) (w 0x1ad42d289590a52 0x4b439889690dc6 0x180c00384fd07ee 0x1b7c1e4873d12be))) (q (q (w 0x183c17f80270d8e 0x1da614187688f37 0x338c3538c670666 0x15640ec8b410c8a) (w 0x161436b88c1170a 0x1e6c5b4895b0eea 0x180c17f80270d8e 0x183c2ef821d00aa)) (q (w 0x257c35a896312a6 0x1cc44b486e30792 0x1c27e812d0e7a 0x4843f58d888c8b) (w 0x8dc2228cf911ba 0x136415e8355079e 0x168458488811182 0x358c40a886f120a))))))) (q (q (q (q (q (q (w 0xd6c179889f0b0a 0x1b145b4842312b6 0x25a4393860f0792 0x1c27e83f70e62) (w 0x1cf4322891b153e 0x14a40ad848685e7 0x56e00385a50c1e 0xbbc33a84450745)) (q (w 0x1c3078d5514de 0x1d7455b42ef8246 0x1b7c09484e50eca 0x56c09182ef0d3e) (w 0x191448d8a9f05e6 0x4b439e860f07ee 0x336433983d685df 0xf9c0918129103a))) (q (q (w 0x1cf4003860f0a1a 0x2fd409288e285e7 0x1cc44b480070dae 0xbbc4ab82f312b6) (w 0xb2454e43e78e7a 0x20740138b850862 0x1c9c09083671a66 0x238c24c84f90aa2)) (q (w 0x1cc44b4800717ea 0x25641f3873d12b6 0x256c36b80070b0a 0x1cf4177895705e6) (w 0x183c17789571602 0x2c8420842ef8e7a 0x2d5443683cf14ce 0x9c275849911fe)))) (q (q (q (w 0x29b44ad86550ce6 0x177c29282f307ae 0xf244af86b50c1e 0x22746f6823f0aa2) (w 0x1cc44b4800705de 0x1f8438042f38e7a 0x21946b188ff0952 0x190c3f78abd145e)) (q (w 0x126423b824b1696 0x1ad42c286d70d86 0x92e27b85510dc6 0x255c125811f12b5) (w 0x22746f6823f05e6 0x177c4af896905de 0x1cf439880070792 0x11ec19f85aa85df))) (q (q (w 0x45c1ad8d3b11d6 0x13dc2a886e305f2 0xb24243871c85e7 0x2da19fc2ef0d5a) (w 0x2c9409d81171866 0x4f40e58887170e 0x198c339825d004e 0x249400385510792)) (q (w 0x183c36f811f0422 0x34ec60e88ca816f 0x2e1c6b081170f86 0x9c19481dc8397) (w 0x2dc6aa85b30396 0x1adc2a887270c1e 0xebc08d800709ee 0x47c1088925042e))))) (q (q (q (q (w 0x2dc363871c816f 0xbbc39382f30422 0x47c19f80070dc6 0xf2408f89bf1332) (w 0x56c0dc8924816f 0x17120adc4af114e 0x2dac34b80d10bae 0x218c53b88251696)) (q (w 0x1b1c0948b330e02 0x15443018301053a 0x2b41d786b7000e 0xb020dcc6e305de) (w 0x306c36f8129074e 0x72e091860f0d8e 0x9c40182fd1661 0x77617780070396))) (q (q (w 0xa7649483011155 0xa7425787a10371 0xbbc05b815b03ba 0x24820dcc3c9000e) (w 0x7740dc88a30602 0x2de17780b702b6 0x248a0adc30105dd 0x2dc307815b16d2)) (q (w 0x56c5b4879682b7 0xbbc3e680b70c1e 0x11c21d881a82b7 0xe43b280f1008f) (w 0x1b7c22884590476 0xb2460d8ac90396 0x1c30780270d8e 0x6e6108873d0e62)))) (q (q (q (w 0x4942118b3b0ec9 0x114447586c50242 0x23a20eec2110c1e 0x7745b4829d824e) (w 0x1c30781b91006 0x8fa0dcc0b705de 0x2dc0dc815b1bda 0x272408f8352816f)) (q (w 0x72c3c4415b8e62 0x47c45a815b1266 0xbbc39880b71392 0x3440238026816f) (w 0x19409882fd106a 0xd5415e809d0092 0x20543568905111e 0x376c24384230eda))) (q (q (w 0x161439e8211113e 0x6a44d384f1002a 0x13542a086c50e96 0xbbc398860f016e) (w 0x1b143a58747000e 0xbbc398860f0a82 0xbba023c0b709aa 0x1944425409d85fa)) (q (w 0x2254090812506ea 0x1544211888516e2 0x21742438b350d3e 0x183c26a8211113e) (w 0x11c19486b91006 0x1c05b84f105de 0x276177825d013a 0x27447381171145)))))) (q (q (q (q (q (w 0x1c02382ef1006 0x7aa04ec2ef05fa 0x1dd46cf87eb03ce 0x1c2d283c90a52) (w 0x1b1c36f82c90e62 0x1514360415b8c1e 0x231c0ad8a3d0aa2 0xf244ce86b5183a)) (q (w 0x1c2c284d505de 0x11c37180b70dae 0x9c36386df09d2 0x15a20dcc60f013a) (w 0x37b43cb84990496 0xbbc1e485df025a 0x13a40238007016e 0x27401386c70dbe))) (q (q (w 0x4c20eec1b90c1e 0x1a5c1d883fb0036 0x13641cd85ad009e 0x2c2453984a109b6) (w 0x21cc43788710ee2 0x116c5f087dd0fce 0x7642378285142a 0x233c46986b5144e)) (q (w 0x16142ef88931186 0x6e46a86e30dae 0x6c2ac85e11839 0x6e40ee815b11aa) (w 0x9c36386df09d2 0x1b5c02386e3013a 0xf2405b84d50b0a 0x6e17780070c1e)))) (q (q (q (w 0x1a2435b8d331355 0x15640d18c1d0d0a 0x210c60d8924808f 0x229c09081250602) (w 0x1c02385851a76 0x150437182ef0e4e 0x11e398801b0f7e 0x13e46480ff1581)) (q (w 0x22f442180ff1195 0x2762a880d1018a 0x34ec5828ccb114d 0x217410b8ceb02a6) (w 0x232a05bc86514e6 0x2dc3e188d51586 0xb24175831b166a 0x2c143e440b78aa2))) (q (q (w 0x2740928a891a76 0xb242a880b701a2 0x2fec0278616813b 0x2de46482c90306) (w 0x401980e50261 0x11543ce83b70ed6 0x1db458484a109b2 0x358c0a9855d10de)) (q (w 0x2f8405b835b05ee 0x161436b81a9144e 0x1e5c4d98971135e 0x11c384809d1356) (w 0x185427485410dc6 0xb4c57f86df0f7e 0x1c30783c90bbe 0xfdc17787270e62))))) (q (q (q (q (w 0x1b5c50940018036 0x229c28786de8067 0x11c2c28032808f 0xbf4380885d1432) (w 0x1c241948b1d0aa2 0x972019c5410dc6 0x4013801b0156 0x183c1e4803305de)) (q (w 0xfdc1778731000e 0x2c0400080270036 0x229a000c01b0c1e 0x217451788ff1702) (w 0x1b8c19485510e02 0x9c1f486b305de 0x1b143cb86550d8e 0x1a7c6aa86730d22))) (q (q (w 0x6c00086db000e 0x1cc434885410c1e 0x19cc36d86c50036 0x1c000869f1aaa) (w 0x2ec445340338c1e 0x15041e7880316aa 0x1e5c019861119b2 0x6c17787310bbe)) (q (w 0x1b1c01386db0d8a 0x434f8d550ce6 0x2c72019c60f000e 0x1a42023c5410ee6) (w 0x19cc01980470c22 0x1b6c6aa80270caa 0x1a7c35986c70d8a 0x183c177801b0002)))) (q (q (q (w 0x1c9c39e8731000e 0x9c0e589348003 0x44b582fd0602 0x1e2200dc73d0e4e) (w 0x44b5860f14da 0x2b52019c73d0e4e 0x1d6c49a8211088a 0xcc45b83d70cea)) (q (w 0x25ac003860f14da 0xce39e87270002 0x11e40b86991369 0x2dfc24c8b4b14ce) (w 0x149411f89cb1352 0x1c36e8ded023e 0x44b583c913ca 0x276019873d0e4e))) (q (q (w 0x274055c301116d 0x1cf4393800112d6 0x268c5e18076816f 0x108c15882bd0072) (w 0x146428182371672 0x1b6c30789bb002e 0x24d4108809d0066 0x1de3938001016e)) (q (w 0x2cbc205843b17d1 0x34ec562823b10ae 0x272c60d81d508b2 0xbf400d8529004e) (w 0x24d41088077095e 0x27445b81a9016e 0x130c4b580330db6 0x169439e87270002))))))))) (q (q (q (q (q (q (q (q (w 0x153a000c60f000e 0x5435b849909d6 0x43426640078152 0x287200dc6c50a3a) (w 0x322019c5470dca 0x12943a940778d6e 0x2de536875a813b 0x1512062cd61004d)) (q (w 0xc6c52240c98dc6 0x1eba072c5511706 0x241d2415b8346 0x4141038dc08373) (w 0xcb446541cb912e 0x13f44cb41d992b6 0x340dc41dd89f2 0x15f42a48b768373))) (q (q (w 0x1464281899883d7 0xa1638c85a8847f 0x12e2160c49b1531 0xbbe24c84eb0aa2) (w 0x34b2179c3bf0c71 0xadc00e433f8aea 0xd0e1a1802686a7 0x9a189c3130ded)) (q (w 0x1a4c67143558bda 0xdd607b8a8486cf 0x9a1d8cb4d004d 0x195457143b796ba) (w 0x146c1de84408793 0xf9e27f802687af 0x19ba081c103004d 0x3d401343e98a8e)))) (q (q (q (w 0x32636a80c881eb 0x2f9a166c2cd004d 0x1abc1fdc6df0b9e 0x6c0e58a490996) (w 0x6e01386c50a3a 0x132c0e583fb0219 0xfee36284cd0d5e 0x102e37285471681)) (q (w 0x9a211ca671079 0xcb462b44318862 0x2d4a21dc9df0f6a 0x110635b87f910ce) (w 0x157c220877b02bd 0xd261a48026888b 0x9a0f3c1e7004d 0xbb401342e985d2))) (q (q (w 0x7ce0f9802685db 0x9a175c2eb004d 0xd040134337866e 0x3f607e80268683) (w 0x9a173c2e7004d 0xb4c0834455940e 0x3fe07f8026820f 0x9a076c0ed004d)) (q (w 0x3c401340e981d2 0x3e607c802681e3 0x9a082c105004d 0x1b3401344598d8e) (w 0x121e369802688f7 0x9a25cc6d1004d 0xb2401341ed83da 0xd5e16983568593))))) (q (q (q (q (w 0x9a165c2cb004d 0xcf4013433b8676 0x7be0f78026867b 0x9a0fac1f5004d) (w 0xb4c0fc41f783ee 0x7f616981fc83f3 0x39a0ffc2d303fd 0xb4c1a840e785a6)) (q (w 0xb96172802686a3 0x9a1a5c34b004d 0x28dc01344e59492 0x15265af802689ff) (w 0x9a2aecb9f004d 0x1f0c013456995fa 0x16ce59280268b43 0x9a2e2ca6d004d))) (q (q (w 0x300c01345cf97fe 0x17b65b380268baf 0x9a301c81b004d 0x2f64013460f8fbe) (w 0x18565f280268c23 0x9a30bcc09004d 0x2284013463994c2 0x194664180268c8b)) (q (w 0x9a331cc77004d 0x168c013466f9556 0x1a4656880268b47 0x9a34bca35004d) (w 0x334c01346af8fd6 0x60e0c180268d67 0x9a360cc3b004d 0x35cc01346c39a26)))) (q (q (q (w 0x1b3644180268d8f 0x9a368c90f004d 0x1f8c01346d3969e 0x1c6644c80268db7) (w 0x9a38ec2d31b05 0x372c01347479322 0x1d6e63580268ea7 0x9a3aecd9f004d)) (q (w 0x331c013422f845e 0x1dae66480268ecb 0x9a347c68f004d 0x274c01347738f22) (w 0x1e2668580268eeb 0x9a3c8c9e9004d 0x267c013414f829e 0x1e764b280268f37))) (q (q (w 0x9a18cc319004d 0x9bc01347498e92 0x1e8654d802684df 0x9a1e0c3c1004d) (w 0x2b2401347ad973a 0xa8e15180268f5f 0x9a3dacaf5004d 0x21ec013456f8ade)) (q (w 0x33616980cc8f73 0x29f23dfc2d31219 0x14e401347c385a6 0x14f629e80268a73) (w 0x9a3e2c96d004d 0x370c01347798ef2 0x145628a80268f93 0x9a267c4cf004d)))))) (q (q (q (q (q (w 0x2d6c01347cd96fa 0x33e06780268f9f 0xfb2118c231004d 0xb4c00543ed85a6) (w 0x1f7e57380268017 0x17e2048c091004d 0x43401345f985a6 0x1e563ca8026821b)) (q (w 0x9a3f0c995004d 0x10bc01343ad875a 0x138e2718026885f 0x9a378c6f1004d) (w 0x100c01340998132 0x13e02780268807 0x8b2351c6a3004d 0x394013422d85a6))) (q (q (w 0x72e0e5802681cb 0x9a169c2d307ad 0x13cc552402787f6 0x494090884287af) (w 0x1e763ce87ae87f7 0x1ebe277849919e1 0x1d163c281430e89 0x27f435a890713c1)) (q (w 0xc7e18f832a8f0b 0xcae2ac8a231211 0x1ad463c8ad70e09 0x1a243498c1c8e0b) (w 0x1f8e2798cd70d13 0x1f8c3f3c72313f9 0x2a8c0d988f68fc7 0x520d9ca2f1432)))) (q (q (q (w 0xcc460940158152 0x34417647eb8d6e 0x27fc12589e08fe7 0xfdc4f5872f089e) (w 0x169a227c01509aa 0x299c40a82ef07fa 0x12644c287fd1432 0x1eac00a855116ae)) (q (w 0xff622789f109da 0xafc339801d1275 0x2f042f8888d0082 0x61c0cb88b30c66) (w 0x2d542d78bf5079e 0x33c3978aa713fe 0x540b985b70c0e 0x92c3d3401d93d6))) (q (q (w 0x13b400e89e1002a 0xd0c25c866e803b 0x544598b1f0956 0x18c446424b81a2) (w 0x6fc09f893b1b5a 0x92c48380e111ae 0x299c40a8b3f01a2 0x26144f087fd1432)) (q (w 0xff4498801d0456 0x16942c385510a4e 0x126426a83f7095e 0x89c5ab84ed002a) (w 0x3861b48396803b 0x5c2125c18f1b75 0x7460643fd8e66 0x192c30e85d4803b))))) (q (q (q (q (w 0x18741a743bb8776 0x113e2538cb2869f 0x1c9c4e588031761 0x256c4f389bd138e) (w 0x1a52255c9c703ae 0x3e460045a783b6 0x16dc3f08c008b6f 0x1cf44e384ab08b2)) (q (w 0x209c48b44ab938e 0x17c66b489c88b6f 0x2b92319c727138d 0x192e25589c704ba) (w 0x1a5627485ab01a9 0x30cc5d180b915b9 0x10c42d980950636 0x3004099813902f2))) (q (q (w 0x171430d867d0cfe 0x21c43c18a730d2a 0x256c1b08a0910e6 0x12ac492812d09c6) (w 0x1b540b98d3b030e 0x18cc4e580011382 0x192c2f889e7137a 0x97204acbb1138e)) (q (w 0x76c3f941338956 0x26ac06a80268273 0x150c2ac85511502 0x12ac4f389bd025a) (w 0x19a42394179938e 0xadc64e8489014a 0x26403c83f31946 0xcec2d0857302ca)))) (q (q (q (w 0x9c09f8d3d0e4e 0x26ac06a8355013a 0x12ac4f38001025a 0x3d44e38459012a) (w 0x27040648bb0804f 0x279c4de89c70002 0x272a03cc13302f2 0x17c44e380790e4e)) (q (w 0x9c4f389bd09ee 0xb22013c13307ee 0x4e43b340798266 0x18543b9409996d6) (w 0x209404c89ab01aa 0x1ad459a886314ee 0x26f409689bf0b6a 0x5e422c809513ce))) (q (q (w 0x12ac49286010266 0xeb44e380011382 0x17c41c181d90266 0x18cc4e58079004e) (w 0x143c3618c00804f 0x4cc04a80271332 0x1e64e38ae5004f 0x21aa04ac0f5027d)) (q (w 0x2663f68bd50a36 0x6e2052c61d05a5 0x264099c4490906 0x29605287ed094a) (w 0x105c22584670371 0xef4367862514d6 0x2f5425286ab0a36 0x29605280990fda))))))) (q (q (q (q (q (q (w 0x26405281330d8d 0x33204cc7ed094a 0x2ac41d3841700ea 0xef42eb87ed0746) (w 0x1b3c28d80991122 0x11420b40998c3a 0x146c30e809900be 0x19241e24099877a)) (q (w 0x1f0a052c5790466 0x2942528d43003e 0x104422484910906 0x187404c83bd082e) (w 0x350c06383ee819b 0x1f0a063c4a50a76 0xaec30e809904b2 0x7c2fc8d428267))) (q (q (w 0x312209cc3bd00da 0x19e42ec41798b1a 0xef400f80290836 0xe8a014cdd30c3a) (w 0xa606680290246 0x8ce20f828b07e9 0xfd454a87410c15 0x22cc01480cd04bb)) (q (w 0x31c052428b8132 0x187414583e3095a 0xa436780cd0466 0x31e04c88b30d92) (w 0x31c0bf879f04b9 0x33404c83bd1166 0x1cc454a40c78052 0x31c00083f50e76)))) (q (q (q (w 0x15e2014c0cd0052 0x1aac03083bb1022 0xfb46a186cb045a 0x1b3c01480050016) (w 0x2e30e8099077a 0x1aac2538505020d 0x1b3c00584c90996 0x2e30e8099077a)) (q (w 0xeec0308d6f0019 0x1aac252871d074a 0x1b3c26486370f82 0xa6005861d077a) (w 0x1c741d284830cbd 0x18741de84a70372 0x342418652818f 0x41e33c85d4819b))) (q (q (w 0x3bc1d183a70822 0x33436780c71a86 0x2c01485730ada 0xd3a063c3bd0c3a) (w 0xa42b680c70272 0x2e30e83bd0016 0x6e406683c1084d 0x2a146a1809d0d56)) (q (w 0x145430e86cf0206 0x292014c3bd0016 0xe9420887790922 0x18741d18421084e) (w 0xa41de800b0a2a 0x3342458ab28053 0xf043558696814b 0xef40528028818f))))) (q (q (q (q (w 0xa630e800b018e 0x145430e80c70e69 0x105a052c3bd0016 0xa421680a50072) (w 0x18740058515018e 0x12940dc400b877a 0xe420a4029894e 0x19340fa85d8814b)) (q (w 0x336081848c818f 0x1b8c67183c91449 0x5fe2bd8ca68273 0x18741de80450149) (w 0x6e669d8a08814b 0xd6c1b489a312d6 0x268c0dc801683eb 0xbb20dcc35b0f02))) (q (q (w 0x8ce356822d81e2 0x294119856f1561 0x2b8400585190d9e 0x18742ec86790c3a) (w 0xc6c1eb40a5877a 0x2ac4078866f02da 0x7dc1de86cf0762 0x120c0148bc9014a)) (q (w 0x16b440a8a190916 0x11d4249888d034e 0x161425783f71482 0x14044e3851313aa) (w 0x2c2748519019e 0x1a3c10a892a82db 0x5b45d081f78592 0x16b440a8a2f0372)))) (q (q (q (w 0x187406384e90b0a 0x271c0678bc9077a 0x27540d384750a02 0x24c4249888d0a26) (w 0x290428c80a503de 0x5b625783f70016 0x15aa066c56d0199 0x1cbc4b341b98ce6)) (q (w 0x6e42bd87e3042b 0x5b44ff80cd11ae 0x12bc1fb8a410d4a 0x1874063851313aa) (w 0x271c0678bc9077a 0x2c28c8cb10a02 0xef430e86cf020e 0xfdc1808a40818f))) (q (q (w 0x2940f78931095e 0x2892066c00b0a32 0x67437185850bc2 0x1a6c46b87a70ab2) (w 0x175431f80cd12ce 0x13a430e83bd0d9e 0x275425783f71482 0x271c0678bc90a26)) (q (w 0x33600585190a02 0x1a3c20982a90d05 0x2e8416480cf0462 0x290406380cd0b96) (w 0x24c430e84af07ee 0x2c28c80a503de 0x3784172870c814b 0x1c2c17540c78d9e)))))) (q (q (q (q (q (w 0x1ab435580c7098e 0x19243cf85d50d4a 0xef436780a513fa 0x29600585190c3a) (w 0x12bc1fb897b1481 0x31e052800b0a32 0x39c066cac30f4d 0x271c4ea8159033a)) (q (w 0xc6c4fe86b90a86 0xaa43348682820f 0x32c4462860b0672 0x41c46b856d0ae6) (w 0x2904274861d0b96 0x140428984af07ee 0x2940058519018e 0x223462888f6820f))) (q (q (w 0x27fc56181a70326 0x231419c82a90e5e 0x15b40b181651962 0xd5a0b6c31b0a86) (w 0xeec531816d061e 0x290427486cf020e 0x144c4ea84af07ee 0x1ae42628501138e)) (q (w 0x2c28c80c713fa 0xd42083c26b014a 0x1bcc1dd857902da 0x41c352853b0626) (w 0x290427486cf04d6 0x144c4ea84af07ee 0x27f435c8501138e 0x2940058519018e)))) (q (q (q (w 0x235c0ce80cc820f 0x27f42a189d502da 0x5fc2d440cd8636 0x23144ff8a730cce) (w 0x15b41868ac310ca 0x39c1a881a911ea 0x18fc32680cd1476 0x41c29f8ae10bb2)) (q (w 0x13a430e83bd0636 0x275425783f71482 0x150c28089c70a26 0x146406389fd0d72) (w 0xe5a066c0a50016 0x223447b82bf06d6 0x28940c381a70326 0x1cbc4ff86e30b0a))) (q (q (w 0x18fc32682fd12ce 0x13a430e83bd0bb2 0x275425783f71482 0x150c28089c70a26) (w 0x146406389fd0d72 0x33606680a50016 0x167c15f848503f1 0x69c0c9888d11ee)) (q (w 0x39e4628cb1030e 0x39c09c82bb0901 0x1b8c3f288d70d72 0x2232073ccb10b0a) (w 0x11c40c381a70176 0x99c049826d0272 0x15cc65888c501ce 0x16143f288d70ada))))) (q (q (q (q (w 0x150c4ff8aa70dc6 0x187404c872f0d72 0x12bc1fb8a4109d2 0x14044e3851313aa) (w 0x146406389fd014a 0x290430580cd0016 0x2c28c84af07ee 0xfdc5314093814a)) (q (w 0x2940058519095e 0x2ac4507864e818f 0x1f9446b89f7043a 0x1cbc4ff86e30b0a) (w 0x290427481f10576 0x144c4ea84af07ee 0x27f40528501138e 0x187404980c70e72))) (q (q (w 0x264240800b0a32 0x336052800b0a32 0x146405280990901 0x27dc29940e78016) (w 0xda409982f904b2 0x1ab4052800b0a32 0x19340498ae1091a 0x18741de80cd0bb2)) (q (w 0x2e06380e70576 0x28bc50c85851221 0x29623f84428127 0x1002063c58d0ea1) (w 0x52066c3ab08fa 0x1adc5eb40e7945a 0x269469389c6820f 0x26842ed89dc8267)))) (q (q (q (w 0x5b651888b28273 0x5fe23d834505d5 0x1fd20dcc1c70c75 0x2dac1d785fd0b6e) (w 0xa2417c41f98d76 0x96600f87f08467 0x9764518a411a39 0x15c2133c79b0159)) (q (w 0x162c2c042898dca 0x17f439f428b887a 0xade2a18c0e8553 0xb4e38b840911b1) (w 0xb962f9866b0be9 0x145c4e38bd1136d 0x337a186c4e90a16 0x317c38a430f86ce))) (q (q (w 0xd4611e80ac869f 0xbaa1aac11f00f1 0x2b21abc69f0d5a 0x7bc05642bb8576) (w 0x3a416682ec83df 0x4740898ab086cf 0xdae3b2888c823b 0x521ddc6630121)) (q (w 0x15445dc43bd85de 0x161455384eb0932 0xfe44d243c193fe 0x29dc0dc8b2905de) (w 0x217443184751432 0x12642758701176e 0x6e637185850d6e 0x28419b83530215)))))))) (q (q (q (q (q (q (w 0x42a177c1b707be 0x26dc177867d0ade 0x223462280a10372 0xcdc18d835513fe) (w 0xd0c46b855907be 0x17920dcc34513fa 0xc6c2c285a51596 0xcde46b81a10ab2)) (q (w 0x1a4408a86c31561 0x26dc11783370a36 0xd0c1aa81b70b4a 0x2b0a08ac34513fa) (w 0x68408a86b709d6 0x27fc18d8355154e 0x27f41a188d70ab2 0x2b2c50e4115868a))) (q (q (w 0x278423a84930d6a 0x45444681b905de 0x27f446b86e30ab2 0x169418d83450686) (w 0x4564ff83550b0a 0x68634e86a905d5 0x247a060c0c10159 0xb9c010813d1a7a)) (q (w 0x149c243866e8373 0x135439e81b9027e 0xf044db41b986aa 0x1eb404882ef93aa) (w 0x1cbc0dc82c902fe 0x1b8c353417f86aa 0x6e4271817e866f 0x124c62c893a82ff)))) (q (q (q (w 0x65c46b888d057e 0x26dc69d8359031e 0x1eb44ea88f705de 0xd5455384d50592) (w 0x1cbc0bf873d022e 0x275427589b682ff 0x5fc1aa82c90f5a 0x5fe3a083bb0e7a)) (q (w 0x132c2668a470219 0x4544ea410d890e 0x150c00d8716822b 0x6e639e89d48037) (w 0x126408b8d2511ed 0xf7c3388bc909d6 0xd0c46b83550592 0x6e438b873d02fe))) (q (q (w 0x5fc1a183450122 0x6e43cb89b68373 0x161c26c41b9825a 0xd54395811711ee) (w 0x156400d88d685df 0x80455d89e08037 0x1b8c4ff8371120e 0xd1404883550d26)) (q (w 0x23da1a9c2c902fe 0xbbc00b81150496 0x21744328a1914e6 0xc6c46b83530e02) (w 0x8bc00d842f095e 0xd0c1a280910372 0xd541ea84f102fe 0x7dc54a830a8037))))) (q (q (q (q (w 0x43452385390c8a 0x4b44d28a410132 0xd0c1a2835509aa 0x10bc1178487095e) (w 0xf7c338834106d2 0x1cf4164817f0372 0x1cf41a287848133 0x1cf44f5801b02fe)) (q (w 0xb240bf83df0ce2 0x1d0439e89d50132 0x6c07c893a8037 0x174056401b8e7a) (w 0x26608b88f080bb 0x29a086c58d0655 0xacc10280bf08d2 0x29e03181c7048e))) (q (q (w 0x330208ac2390159 0x67456f417f8d6e 0x44e041b98ab2 0x183c1048232838f) (w 0x11ec31c83b7003e 0x16820fbc1ed0592 0x81616482f90412 0x2d2117c0991159)) (q (w 0xa34472808700c6 0x2fc417c811b0222 0x17b42d08781040a 0x3d447b8459018a) (w 0xb2408b884110f2 0x21c0108d5e818b 0x16cc2f6884b029e 0x60c17c87910242)))) (q (q (q (w 0x22cc1bf82c908b2 0x314582887511aa 0x61c0d181990356 0x31439688a8818b) (w 0x22c2fb83fc829f 0x2fb2119c2490692 0x8e646488d30006 0x23a4001811f11d5)) (q (w 0x17ec11c818d11e6 0x79c11e87190632 0x1bc1648247055e 0x23a42af82288473) (w 0x1dac37888ef14f6 0x23940fb87750eca 0x61c0c6822f11d6 0x45c088811f0236))) (q (q (w 0x235a0fbc14f018a 0x8be15181ed0b66 0x109c15e80411b9d 0x8ba11ec06f109e) (w 0x4440fb823d01f2 0xb2411c878105f2 0x53c08d8117018a 0xbdc10288d683ef)) (q (w 0x1a43ca85b31736 0x8be16480f903da 0x444429819511c9 0x8be08d8117045e) (w 0x8bc0cf818d10f1 0x7de0a7811703ee 0x23943b2852311ed 0x23b443c811b0222)))))) (q (q (q (q (w 0x3140c3819f031a 0x23b2117c14f022e 0x2ac211cc1170efa 0x7dc3be423d86d6) (w 0xbe42cc86e6848f 0x8cc031878117e2 0x222442780f5010e 0x46c0888247119a)) (q (w 0x8e40ca81170592 0x3140a781f7045e 0x15ec53a40c5830e 0x11644cd8acb0ad6) (w 0x2d432280670d3a 0x7cc20980a1139a 0xb243af821b0da6 0x3fc092837f139e))) (q (q (w 0x49c4de8a79010e 0x53e1bf82c905f2 0xdfc0a7820508a9 0x233444488ed14f2) (w 0x6a40c8819b0e5a 0x3160c380c5034a 0x2c1447681911151 0x7de08f8127029f)) (q (w 0x1cb400081a913a9 0x31400088b3018a 0x32441bb8156840b 0x15dc619853702ce) (w 0x1abc18c81a10d82 0x3d4304879d0b42 0x81408b81110f12 0x31406781870592)))) (q (q (q (w 0x22e2062c72d03ee 0x23320abc1a30332 0x45c0ab87bb031a 0x55e062872d025a) (w 0x68646a894b1151 0x31639680c502ae 0x3a4008818d11c9 0x63447b40e981f2)) (q (w 0x21e20abc52311ae 0x22e4472819f00c6 0x440318876833f 0x4440cf818d032a) (w 0x460c38d3d027e 0x4407e839301d1 0xcb4083401182ae 0x42083c49901d3))) (q (w 0x65411e4011822e 0x4f439d818711ee 0x4f608b811b0222 0x148c47b830d13fd) (w 0x24408b813d027e 0x61c008878901ea 0x11818a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,6235476935654773530676),(3,1531277205459083284),(4,119860593524869),(5,15369674953),(6,119860593524871),(7,119860593524883),(8,1013394033160388641),(10,8322211925),(11,139649050722388),(13,12953264180),(14,9150454339406364483615),(19,117658012532801),(20,117112150016204),(24,2576175540340142186356811485421599),(25,309520072249205631669158674492),(26,604185167070210948325499510932),(27,4685909879624235917343),(32,113260906135695),(33,8597146621932096512134),(35,8438111314905113486207593258590273),(39,7822090597270244720668),(40,4482939943200919493154118489407621),(43,178283314408939000453610389508),(46,84121834545192),(59,2535603288354815978322932972199996),(60,14362550358),(64,386578382959305066761281567924922548912145),(66,1207024624592855044),(70,7563957791726800871560),(71,14094172729670302941271),(72,138548733771828),(73,15237582622516415496279),(74,7969714102104837128244),(75,1843241),(76,126454105686046),(78,9002997515050206601364),(79,315820256148460409418912161102249963167880),(82,106389051217824415411085329),(83,477897147035715376582063341701),(84,16979255381),(85,1143997876692066345),(86,1376296),(89,876630),(91,1121523865060122665),(96,136904567357480),(97,136904567349461),(98,140192095043617),(99,14093884494344469569567),(100,314474552710815725917550682143),(102,812120101421584154493641629766),(103,15504023604),(105,4560948860846965955004340085469353832419074056),(106,1121515609998917656),(110,462803294968578417144156475555498315423750),(112,869298093988085920),(113,2535593389368158013299577647177748),(114,8458074321168365901035524510482484),(115,4685864854623413854237),(116,314474552157359355011633750036),(117,959380530352267398),(118,86321663205428),(120,117107988783156),(121,8117414155484079988869),(124,84122639835188),(126,117108257234996),(127,86321663090740),(129,117108525670452),(130,117107988668468),(131,314474552157368363860155932692),(133,136350113407108),(134,314474552489378214395135647773),(138,1044926384022028328),(142,136353871503492),(153,103372308125991632708026456),(154,1044962122311000230),(156,13135108711154585501781),(162,2150128559605231334346751075393563),(164,2576175538225075449395465035399212),(165,106389051217824415813804064),(167,1008893188150665249),(168,68007944125088694094856325),(169,1022608598670405184976264560727),(173,2352999700990719471290941993885716),(180,65894427067769522454855813),(182,1117002668951937109),(187,9298059812248247607377),(188,1117010913611489375),(189,106389051208817216156344337),(190,871586562342371328102878609440),(191,2576175533993429211837846218080287),(192,292183169117072673797705310239),(193,12751790132),(197,124830114018639879542079575),(208,1008892088639037473),(217,124830741054815997933576257),(220,2535603292888472269315779217039385),(221,725166955476254736),(227,136903559790678),(229,9003002018649833775156),(233,35062427847049946270531604),(234,139648648118398),(235,136903559970902),(236,7896071240446439505981),(238,954873078675611673),(239,107598678045244540498288645),(242,59156568563266547544185103954687098884),(243,95119098552372),(245,35666890756857810747916317),(246,92919806599220),(247,125905154768936),(249,95118292983860),(250,7748509406819473855434179945963584),(252,255046177048816334215395442708),(254,1026913085091250229),(255,1026915284114505781),(257,2150190453584585897409895756611588),(259,990910679572848773),(265,864774695634247721),(266,17114792000),(268,1117010368754556953),(271,59489605696771159777096836939048624165),(272,548888),(274,29319845722928920706687007),(275,16644579424),(276,3800484193329906098249),(277,31133566511758590756855849),(278,9002970472558433034292),(280,125907034955828),(287,1121515618521759816),(288,7969952794534623781000),(289,70125556787483129102409863),(290,7121298999746992775313),(293,106390158035981836895903773),(295,7708187196958725059795520710180941),(296,76775054691296552574107801),(297,12483674284),(298,2576175535202539516909262077394976),(299,14020088513049668231213),(300,73752444958323253210849413),(302,9187509956590545993752),(303,37480722203628425615786021),(306,126034501461787381667758092),(307,125906698272808),(308,12819341489),(311,139102516387892),(312,8264852992934283845665),(315,262474421489161483201370275844),(316,10551960975468025610271),(317,136903425769556),(319,108203214755541699262930991),(322,314470019017617731374748778528),(323,62569032400989367489888392),(324,14020088509750462554172),(325,32154429962150614613394446988229873694625247789087),(329,16040476847),(330,8781442908838572581009),(332,8376892688969767052955846304800777),(334,118211727753246),(339,66196547657539709675143308),(340,13134568225872584286281),(347,547207885371119329798991085599),(349,12953460776),(352,2150145892881844370974055009206316),(354,1032478869355459468289835966483),(355,114852565098911131977089069),(356,1466420),(357,12550823988),(358,12013690932),(361,1135023664799686749),(363,2555846082063747991168796903096350),(364,8458066897759923964227587458506773),(369,1121522216464916676),(370,631419546256495281921452195974),(371,103365100077108),(372,1098981675118133300),(373,1098981675118002228),(374,1098976176620339252),(376,6652887870845617393611912230805529),(377,4706088545755149238312969694134405),(378,136904231075936),(391,172883050861806457100675712488001159561236),(392,544759509646406076895413289100),(393,1144052860663316669),(394,115457101809206639528173615),(395,138555311210687),(399,15089999660526313381934),(405,314474552489441279634735104029),(411,2576175540340474259280834415018016),(412,106115557081245),(413,103916399468596),(414,139100906020916),(415,9335025395928023670917),(416,106115557072948),(417,106115556941876),(418,139101174472756),(419,13023797650400015974408),(421,139100905906228),(422,1139529467276009619),(423,314473646569839809861641297946),(424,1044931881580167208),(427,124807187431476),(435,1098968479300739124),(436,12953575596),(440,140200686010534),(441,108203214782563847118823494),(442,7969952819276588228761),(444,995412629462950021),(448,106390084249001693230407705),(450,314474552969101674194794111049),(451,38388006895679902000398401),(455,136902083346496),(456,981897982155816976),(460,262473514794756239832910438404),(461,983027758704023977209119711236),(463,136903493492889),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(470,125904349741108),(472,527425932572828993108897931316),(474,102762421323925919113617413),(475,1098981675117879348),(476,8560262144832491298952),(478,12544308441011423191108),(481,1031444175731146949),(483,8449599695888791535749),(485,59489605733910268203474826212166672452),(486,1026937276964839556),(495,106115557081140),(499,1013428127953821748),(500,309520676712101926535529283616),(501,139104865665236),(504,14093884496543895789647),(506,1035945575865442438),(509,117658415562838),(511,255046177048825345263880806473),(513,9298118361792853803060),(515,812120101089506725772310945817),(517,309520072249205631669158510624),(518,59485508650031222213458178638443257922),(526,15053020595190753755202),(528,112709740839044),(529,126034796776346090681770057),(530,9408969986661927780404),(531,113809252466820),(533,32947139744644019507281964),(534,120406322233476),(535,117108995465268),(536,136901815214132),(537,37783433336941040001228877),(538,2515281262251981731508037960089628),(539,314474552489409757186122571805),(541,76170370343991461681528893),(544,130568600618777928190623764),(546,309511609325593316669022961676),(547,589330793883514454853947883652),(550,7564052382712339865754),(551,604183655912936424537983180932),(552,1121513969188143188),(556,16712114228),(557,3579064714900919623712),(558,2150170653798176453410861072367660),(560,12655029451596168396860),(561,1121514519010779269),(562,129661352860747545828704270),(565,1148555359906676895),(566,869299194304921745),(567,114852565098911131977130029),(573,16980549684),(579,16443416628),(586,8301823051074750234764),(592,12618104422856315822099),(596,115457101809206639326847023),(603,138555176222816),(604,16443547700),(605,12544200349672429617172),(607,35666890761360860283920409),(608,1117009261793714201),(609,16711139452),(613,990910679573102740),(615,117110606028852),(617,9261364524272049627284),(619,70125556787483128968192145),(620,1540282755513507910),(623,12618009843414641926169),(624,2535568626033715987675235796721724),(626,8117540287063797211188),(627,8191327264453851922564),(639,16442687540),(655,136899398991896),(661,2072672),(666,129661795582611912733114394),(670,1121523864993734708),(672,138552828133500),(674,314473646569853337156956200991),(676,134153036398644),(679,841837009926003066741801500692),(681,314474553264303625318252920892),(683,106389051190796770332639261),(686,136901815468084),(689,2150173130585465956269840052797468),(690,123155570753566),(691,29319919527920164951080992),(692,139098758094900),(711,103367843513966311968006217),(712,38388006895679902000087060),(717,1148548761561579679),(718,5111783781967674704429161278636185),(720,103915527053364),(721,8412688192242478899252),(723,408557995290635720941457809428),(725,871547570167862407739535269919),(727,38388006895680451890552864),(728,8302030247444471775368),(729,136900204724276),(732,15436906723),(736,309515538777355051912716165152),(738,136904768684084),(740,38386973837479377283588127),(742,102762421323924269040902169),(743,103363288014900),(745,990909029500002437),(747,7969952822025031721012),(748,1062977070777794724),(750,1071984270166614182),(753,2251609936497299083896645445173292),(755,66498779238544706290983045),(756,108203546823956623799140390),(757,136349642924085),(758,1098976177224319028),(759,29319919509905216216023072),(769,623995531359238160629116338228),(770,972865490711109768),(772,140203236147375),(773,136352327180313),(774,2109625643747712235351666214862880),(775,139100905914420),(776,1117026860624035892),(778,73752444791660927054290996),(779,124805576818740),(784,136904567349449),(788,314472436869247951234753085472),(794,314474552489441284032781615133),(798,1032473428561973812063675949092),(803,16644251678),(808,134698496589876),(814,945896811412547767347213746254),(822,2072640),(824,127006546477231),(832,103669226351082535891025988),(836,37782510954694210417598493),(837,2535595865248236584062326535585824),(844,106389051208816667205836831),(845,117110941655092),(848,21103644591356310488466181659103166495),(849,66498890031601887407554612),(851,2576168112700238546999185020272672),(855,959364588843016244),(857,959348643239198748),(865,7969898751338826735668),(870,125905692500020),(872,9335011878531736215604),(873,1031422181739896884),(877,689132665597231156),(878,139646433239129),(885,7896165846277399183494),(886,136904230830144),(888,138546787024920),(890,3514711),(891,1144052860663316666),(897,1711436585126035516),(898,20771378191899166632398626289141383188),(899,118207701614616),(900,125358553669749),(904,1022576859644949537476464681022),(907,954848891298914397),(909,1008924523024646240),(911,21104030026474907640352229460342906940),(912,2576175540340474232256487670423605),(914,15237582613719718486078),(916,1008889885857685557),(922,13355860100),(930,88556251396616849887117316),(931,968391031362986036),(932,1098981673708707892),(933,9298280543612818128920),(934,9372080965826292457557),(935,262462633392378466706752110620),(936,14093884494344268242975),(937,7859258841833204129844),(938,9924825742699498405954),(939,15384998937023700566036),(940,38387896174683062895386655),(941,125905088446516),(942,1121513416210751540),(944,7969952794534355206277),(945,16710893632),(946,7969714099905276977204),(948,4095636594410694066220),(952,3547417),(954,125904350126132),(955,3350811),(957,3547421),(958,1843368),(959,14093884494344268259387),(960,17114325164),(961,3547423),(963,3252517),(964,139098758258740),(966,1126034062429560979),(967,3547433),(968,5608481308422950846488),(969,119688268305299409180672066),(971,136903425425432),(972,8438014767369112861276933066326041),(976,139098758209588),(977,3350833),(978,14942340130748496445506),(979,16644579454),(980,3416373),(982,959370086669557812),(983,12544348967910376710169),(984,3252537),(985,126035018123768025208995866),(986,604168542015505107841442095156),(987,11695713173775615361090),(988,4361203381411245748106015319760948),(991,16979787829),(994,990910679572701236),(995,3547457),(996,9187437930889862127668),(997,9298185943824139460677),(998,140200685658164),(999,8117553797861739757620),(1001,129660873218382780596396061),(1002,3481929),(1003,3514697),(1004,126035018231867610875183154),(1005,130568490055422470280331314),(1006,14610298737421724516418),(1007,1031441424602669108),(1008,1098971227744149556),(1010,309521885637935051961304064025),(1011,17114792060),(1012,262470492148165809933201719312),(1013,14020088513048594522141),(1019,12953534641),(1021,38388006855147505152696351),(1025,4686035998006323879967),(1027,1026900988382969956),(1029,900800198816596040),(1030,139652406165528),(1031,16644079646),(1033,954843394345042004),(1038,864771401797632064),(1042,3449189),(1043,3481957),(1045,3383655),(1047,3449191),(1048,3481959),(1049,31133566520766339901628454),(1050,1134987379439861884),(1051,9371648620261259255829),(1052,1143994578694602878),(1055,16712015912),(1057,963850593599782998),(1058,1035908187637710950),(1061,684627416702812184),(1062,124826092412252981700476978),(1063,1008886589873487968),(1066,314473646569853334957396074527),(1067,37782510954693660795731988),(1068,65289410715086706596585536),(1069,3800484190580992712740),(1071,126035128795223068785541180),(1072,105563385004096),(1076,16644841598),(1086,136903627808969),(1112,127007486189734),(1118,38388006895682650913808404),(1130,702645111263600673),(1135,15790984952973837918270),(1138,711649014467035166),(1146,14020088505352482988085),(1151,14093884498193632993367),(1153,8117540287059971965060),(1154,12986944728737324933137),(1155,136354811027508),(1156,14020097521897922011165),(1157,1117003218775326857),(1161,314471832406347149468475039769),(1162,314474553264218049226603929629),(1163,107598678058758090038738980),(1173,106114818867366),(1174,287233222201082117352451506196),(1175,15638257736),(1181,16644251780),(1207,1008889885388103765),(1214,16711983320),(1216,136904567234713),(1217,7416370328338242347144),(1219,9371972920119111884869),(1220,8560262138231931338884),(1222,614086267208168624133937709121),(1233,12819202207),(1250,9039760383413524357277),(1267,15101247574),(1277,9371648620262064889941),(1282,626473226892776360596723966005),(1284,14093884498194169839678),(1285,12618104422856315822165),(1286,14020088513049064284205),(1287,9150490364358582894632),(1290,3416421),(1291,12618104421207048380447),(1292,3383639),(1293,1008916273667170389),(1295,255044061096568090692025655304),(1296,3416445),(1298,2535603292888878138225496202870816),(1299,309521885785522518650746675232),(1300,1540282755513507891),(1301,14020088513050138124341),(1303,3383679),(1305,314474553190408551085338230815),(1311,119307279958088),(1312,119302649348120),(1314,126035128817741066922393660),(1317,126035128930331057606770765),(1318,47522051017484428944849675546907615249),(1320,1022576859644922515328005054495),(1321,136349642924073),(1323,12618144968447303024727),(1324,3137889),(1325,14130642861308324216864),(1327,8265100695865148883040),(1330,1117002668414541833),(1331,3416405),(1337,3514721),(1338,470471015927901549889426481225),(1339,3449173),(1340,123155973701728),(1343,1008889885857685545),(1347,136902083575872),(1351,1135044003616858137),(1352,1116976830227316788),(1353,16980549716),(1354,1135030266232430748),(1356,262470492037476332793191841836),(1360,14093884489946221633567),(1361,16644300932),(1362,20771581045703950444968155034079952928),(1363,139654620700759),(1364,7416370328337436999816),(1366,574473094970082794893887996036),(1367,123154161467422),(1368,136349240836228),(1370,2352999702199755993894608833871892),(1374,3514709),(1375,9297843613625530097688),(1377,2576175539736011340464121482543136),(1381,1117015866312695895),(1382,106390084249001693230137369),(1383,1159778962943774404862602389654696777102917657),(1385,5030510527697029477226264367079497),(1387,3121509),(1388,900803494868099159),(1389,2576158208877692809053328533602336),(1391,2535603292888472287334577115463712),(1393,1071984268623085677),(1394,136903559659584),(1397,12618144956902162473030),(1399,1010196854899879905402200621122),(1400,7822320290747717984280),(1401,136903425425472),(1403,136902620020800),(1405,547205164254908450115043344416),(1408,136904768659657),(1409,1724930340235698246),(1411,274854729019115366590001463342),(1412,3449175),(1413,3137879),(1414,3449161),(1417,2109610787560398836092710112460808),(1418,4685909879623765975069),(1419,106389051217826615441072201),(1420,15100788766),(1423,1116978479696093205),(1425,14020592917858611003452),(1427,14020376745076497219676),(1432,118207700779032),(1434,14020097521899197399100),(1435,2393564522011669832017055712854048),(1440,2535603292888472296343975930331168),(1444,14093884498192089227295),(1445,102762421323925919114084425),(1448,115153910974974218081640473),(1451,136347294294101),(1452,1071986469256953937),(1456,136903425753172),(1457,7121298993149788815517),(1458,14020088509750529646652),(1460,136904768676053),(1461,102762421346446116274118676),(1464,136904768659609),(1466,139654687866944),(1468,136902083592256),(1471,9371513496330056687701),(1474,864776896871931929),(1476,16644759576),(1477,12581075792630986735624),(1480,2352987321590326626475598363656200),(1481,1121513960731123737),(1484,869298093987987615),(1489,2576175540340363448195508410384416),(1490,9335025395928627650713),(1491,136899801382942),(1494,65289853509024612403519621),(1497,136905573990601),(1498,103367843513964111937658905),(1501,16644841536),(1502,292188911588520834529724375060),(1505,117658348617861),(1506,16443228326),(1507,13171538285660035973180),(1508,136354877857879),(1510,16644759684),(1517,314470321470415540720478142508),(1518,8560302678878136598664),(1520,37783285731457754704044064),(1524,9371648634557662142485),(1525,703177750965524787600768081940),(1527,106390158035981836896297033),(1529,7969898751339095335045),(1530,37783285731455555479003161),(1531,7674714813513627435144),(1533,127006345150639),(1534,1117002664724062233),(1538,12581242475301330321500),(1539,106390158035981836895903769),(1541,14093884496542821785631),(1543,314474553190408551085539557407),(1544,105015240130715),(1550,309521886338924840862033125405),(1551,8301827554674377588872),(1552,115762653687042517458673688),(1553,15100739608),(1554,12618104422856248696905),(1556,314474552120375782775898505247),(1557,14093884498194169970750),(1558,136349642825769),(1560,9298194926832661831741),(1562,1117009262330716185),(1563,6493974569610130817105),(1571,314472436869243447634991497248),(1572,16644759582),(1573,102762974748767778006278212),(1574,106390158035981287140098077),(1575,21103847432788343848839105142306635796),(1582,118210385412126),(1586,14020088509750529458235),(1588,70125667490469417988456581),(1603,8781695141208057897161),(1605,8560194582591139094664),(1607,108312969494662),(1613,37887298265750795507885342006801834129),(1614,7637744768021773295756),(1615,269902968788186869195566759980),(1618,519972560299795235629690440237428496515116),(1624,136354073288905),(1627,9372080983420290474079),(1629,12618036865563303231561),(1632,2576175539736011340464119670374431),(1633,122408425186410819356295234),(1634,119688342092277903713206338),(1637,106390084249006641368006681),(1640,547233272554991255436640575520),(1647,2352999702804366491168061698342932),(1649,2576168112700718175857000131002400),(1651,14093884498194169970782),(1652,7674633752569565028492),(1653,127005539819679),(1655,16711852233),(1656,102763306749625409193877529),(1657,1117002665260949529),(1659,108203214755541699263078479),(1664,1148544913740734662),(1668,12544222866020157857817),(1670,12986944728738331992096),(1674,240188780625143527393370308625),(1680,130872307921278477994967060),(1681,136904567333017),(1682,292183169117072673797705031709),(1683,12618036868861905264713),(1686,8117540287063193264261),(1689,292183169190877665041144496160),(1691,38388006895680449608409117),(1693,1144031963700273247),(1711,52896666541324006669254792),(1713,14093884498192559169598),(1717,1008890438164185184),(1726,314470019017617729175188652064),(1734,1121523865933766809),(1735,136904567349401),(1739,314474552895283167754157989920),(1741,7261830582517546880698291272876038),(1744,2576175540340953888138649257287712),(1745,711647912471830561),(1750,106389051217824415410806801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755731 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14743fd84991359 0x27544ec8789096e 0x3140c68199119a 0x23ba062c4e90022) (w 0x1e5c0ed88e710b6 0x16cc292877511e2 0x23dc47280010a3a 0x45c0968137018a)) (q (w 0x47c01381110236 0x213c0cc88e4804f 0x3d66d18270818b 0x31407a80270ec9) (w 0x61c08b811b0222 0x5440b340118022 0x2222013c0870b9e 0x22a2062c8750352))) (q (q (w 0xbe209bc1a50356 0x268c2d080211abe 0x17b417582ed010e 0x1e444258459027b) (w 0x5460ac82c91166 0x29e422c80ff0279 0x4840a881a913aa 0x53c09b80c5024a)) (q (w 0x4f600881870592 0x28605080870929 0x2840a7c73b1545 0x53c07f80268143) (w 0x2c62013c0a10b42 0x9c611813d0322 0x9e0088187027a 0x28647b81911165)))) (q (q (q (w 0x1e4442587e10ef9 0x65444a81250242 0x44459887508b2 0x53e013813d02b2) (w 0x53c0d2873b1119 0x22ca013c13d004e 0x68209ec8d70336 0x44013813d0e76)) (q (w 0x23e439888f68023 0x4f631580ac804f 0x2bc20a7c7311069 0x1acc027415183ba) (w 0x55e09383fa809f 0x3120b3c7af0029 0xe1c00a40c5826e 0x6362c88014826f))) (q (q (w 0xa220c8c4870395 0x215c00a41958d6e 0x67e278845a8337 0x12a20d0c8bd0029) (w 0x1ad423741a58dae 0x7765fa80148397 0xc520fbc2c91255 0x1adc2a742058dae)) (q (w 0x8ce21b8014845f 0x33211cc5590495 0x18bc21540cd89ee 0x29e00280a6847b) (w 0x1ee2123c3290f69 0x13b449642498742 0x9c627b85c08497 0x327a144c631160d))))) (q (q (q (q (w 0x21c02842a38c5e 0xabe2d7801480a3 0x1baa159c6d70c51 0x13ac3e942ef8946) (w 0x1b8c3f588650932 0x1bec16c430b802a 0x16d436c82290552 0x1f5410f80ad0006)) (q (w 0x16ec09c88011062 0x285448b824b07ee 0x12642768cbb0ffa 0xebc00a86b70bfa) (w 0x4e615680ac8007 0x2b210fc2b10159 0x79c05641e983d2 0x8a615080ac83cf))) (q (q (w 0x2b2125c2b90159 0x18b405642a18c46 0xac630f80ac855b 0x2b215cc6250159) (w 0x186405642d98c26 0xaf615e80ac861b 0x2b2152c2a50159 0x1cc056406f80de)) (q (w 0x1d603a80ac80e7 0x2b2034c0690159 0x164056406580ca 0x18603080ac80b3) (w 0x2b20f6c1ed0159 0x82c05642098412 0x83610680ac8417 0x2b2108c2110159)))) (q (q (q (w 0x1b405641f183e2 0x83e10780ac80db 0x2b211bc2370159 0x8ec0564235846a) (w 0x86e10e821a815b 0x7f20fdc21d03f5 0x87403d41fd843a 0x7d63c081f480f7)) (q (w 0x2b20a7c14f1561 0x8442fa421d8576 0x4f40398c8a8477 0x1d409e8416862b) (w 0x201c21d82548633 0x7bc16486af0762 0xe940a786f90742 0xbf4213842d0842))) (q (q (w 0x20e427981a90412 0x1cf4393884f103a 0x20fc5b488430e76 0xb243d642559562) (w 0x291416f8b6a8693 0xebc2a88a670c7a 0xd4406885a685bf 0xaf403781b5027e)) (q (w 0x2194539817b0722 0x154435b8329166a 0x32447285c509ee 0x202c39384f71072) (w 0x1cf440e88450632 0x154441f84270746 0xe94210859d1026 0x421686f90742)))))) (q (q (q (q (q (w 0x53c558873b109e 0x336066840c836b 0xf5409b87271071 0x1494421880b0633) (w 0x167440981b50a22 0x1be41d0873b109e 0x1cf440e8845029e 0x42168421074a)) (q (w 0xc6440941b59562 0x1474421884f1016 0x211428885230a4a 0x2ac439e881d0002) (w 0x1cf417d881c8633 0x2ac42e28ab1036a 0x94427343538632 0x2ac4213842d0e76))) (q (q (w 0x154442742518632 0x944421822b0e76 0x53c3e488130e4e 0x41d288450742) (w 0x202c30d8807036a 0xbec55883530c4e 0x2ac439e881d036a 0x1cf417e881c836b)) (q (w 0x2072128c1b51096 0x94455843198e7a 0xd4e41f8b6884a3 0xc6c175435585fe) (w 0x20e40c68ac301a2 0x94422c82c90e4e 0x53c2a884ef0d6e 0x213c39e881d0352)))) (q (q (q (w 0xd660da884b0e76 0x9342ae821b04a9 0xc5c37b831305f2 0x1c9c1d2842d0d62) (w 0xe9c1ac88130592 0x6d4425814f0df2 0x94455884590002 0x151409388e484ab)) (q (w 0x211437186d50492 0x20e436f84e90002 0x1cf440e814f0e4e 0x116441f873b109e) (w 0x9544218ab104a2 0x212c1808318829f 0x53e0a78ab1036a 0x21c15e81c5183d))) (q (q (w 0x716091814e836b 0x7a41b442498042 0x1a0a12ac11505f2 0x2c7c5f543138562) (w 0x1cf44b1431791ae 0x2a1a1acc9f10633 0x1cf44b0436b8e7a 0xa94129437f8002)) (q (w 0x146c179421f843e 0x4f420c42f3800a 0xebc382438780ea 0x86469343918abe) (w 0xdc21c9c9a5138e 0x46c0a743a18422 0x62a1d2c6050747 0xde4696418b8422))))) (q (q (q (q (w 0xe9e08f89bc86f3 0xe8a1ddc2a11b19 0x20fc5b843a3894e 0xf1610780ac8783) (w 0xd421e4c1ed085d 0x1c9c4ea43d7857a 0xfb615686de87c7 0x9521f7c6ed13a9)) (q (w 0x8a40ff8253059e 0x84405681150272 0x1d841d24139861a 0x1f6c69083508453) (w 0x95618282c3043e 0xf3c556802d082d 0x2b41a882010bd2 0xaf407a838c8403))) (q (q (w 0x15940b98201052e 0xb5448b85fd1336 0x21bc50a87d9105e 0x9545ed871310da) (w 0x12d425984b1032a 0x72c41f8b71135a 0x13a44bc85bb0b6a 0x275400089cf0daa)) (q (w 0x10fc35c832905f6 0x276437183ef1456 0x190c2e340f587c6 0x9544268bdb05aa) (w 0x156c25a84b30962 0x209461587150a62 0x3d442e8863145e 0x1b8c2da86d512f2)))) (q (q (q (w 0x20fc5b889ad0d72 0x276427480c1139a 0xca400089cf07c6 0x3d64ea83ef05f6) (w 0x47c4de85950ac9 0x1b8c36a8a2f0e2a 0x44e783e313b2 0x217407a8b348397)) (q (w 0xf8c4ec81cb0f7a 0x1ae41f7832913aa 0x3d41b0856481eb 0x3d61f783e313b2) (w 0x3d40e5c73113ad 0x7b417340f593aa 0xe8c01a40f981f2 0x171422c80fd085e))) (q (q (w 0x81c15b89bc8403 0x80412388ed08c6 0x13a42578117085e 0x11641f783e313b2) (w 0xe9a103c2c913aa 0x1ad410389ad1436 0x189c30d89d7139a 0x275407a85c50e62)) (q (w 0x4a40a740f589d2 0x41423185b284ab 0x186c2d182550587 0x26f427d89ad0b8a) (w 0x13a44cd89d509ea 0x189c2e242cf9152 0xb3e07a82cf09d2 0x275216ac45907d9))))))) (q (q (q (q (q (q (w 0x22a41f782fd059e 0x8c12c40f581ea 0x8c094871a8047 0x275407a84e90d8a) (w 0x266c18080608047 0x8c4d688a909f6 0x96608f83ef01ea 0x7c03482fb0b65)) (q (w 0x2754089814f0042 0x44e12c80f507de 0x22a412cc30107dd 0xbf41f742cf8226) (w 0x13ec4cd82cf05aa 0x13a408988a913aa 0x2752011c023135a 0x44e12c88a91302))) (q (q (w 0x44c50d8d231359 0x8c4e689d5137a 0x2752089c2591152 0x1ac6b542cf8e62) (w 0xbec103405f80be 0x3d402f8a1b135a 0x9644548023137a 0xb3c4eb86b507de)) (q (w 0x297c227405f8226 0x2b2c50d89ad0d8a 0x17403a8069109e 0x8c4de80f509d2) (w 0x1b141f6411380be 0x13d44d689d51336 0x26f427488a912de 0x2b2a103c05f0046)))) (q (q (q (w 0x81c03a81130182 0x3d401189bd00be 0xc4e7402389d2 0xe06089cd0002) (w 0x266c00183c11359 0x23b45a482f48007 0x32ec37a8871022e 0x257400089cf0046)) (q (w 0x126400a899b0e7a 0xe001851d135a 0x45c47687fb05e9 0xbcc4d680150932) (w 0x1cf44ae84d50046 0xc15680750002 0x1d415685251312 0x2dc4ae40038006))) (q (q (w 0x189c29280030e7a 0x46c088814e80bf 0x125c3fd89d6816f 0x23b40c880350e16) (w 0x45c100842f0692 0x8c5b8851d01fa 0x276402f873d12ba 0x159207ac4590e4e)) (q (w 0x26b400a84990062 0x1cf44ae802301ea 0x17c4cd83d50db2 0x1c9c4ec8001139e) (w 0x1cf44ae800305f6 0x17e0f7875a8063 0x3d610882d90159 0x2752044c089014d))))) (q (q (q (q (w 0x2ed44cd40318062 0x21bc4d68b091602 0x8c3fd8c0b0932 0x27643718001139e) (w 0x2754180883f0e4e 0x29e2053c0311152 0x29c557411383da 0x41e08388cc840f)) (q (w 0x81c08280ff135a 0x23b408985b301a2 0x8c39389d9014e 0x22a417e89d50602) (w 0xab458040a78062 0x275405381ca8227 0xbe41348236814f 0x81e03283d68397))) (q (q (w 0x9661af86591855 0xdcc673827f08b9 0x1b542da8bdb0e26 0x7842e1427f8dc6) (w 0x190c5e386b90c86 0x7da0f0c6b9065e 0x7de1a083df0412 0xaa448b83cb04bd)) (q (w 0x83c10e425f8b6a 0xd42156c061027a 0x82c01d825303ce 0x82e0f382368077) (w 0x4d616c820d0269 0x51c00c87550109 0x176200cc15d02be 0x8da042c2b103de)))) (q (q (q (w 0x240a7403b8076 0x942004c00f001a 0x1522006c05d00d2 0x3e23d834b03ce) (w 0x2202ec0311379 0xf6406e40a38146 0x8360438c3681bb 0x70403a8bf30749)) (q (w 0x70404a42518a42 0x28845b2822e812b 0x8d2117c55114ce 0x912134c2f704d2) (w 0xb7c4b442458496 0x22a2125c95712be 0x87c07a405d80ba 0xbe40888377001a))) (q (q (w 0x198416c82110bba 0xe84356823a859f 0x8ec02282e48477 0x1161d086ad0422) (w 0x43e09f810f0019 0x82a11dc2cb05d1 0xbe41bb8781043e 0x82e16c82c90422)) (q (w 0xd4216fc32118c9 0xae603682b903e2 0x22d2172c101078d 0x1d41dc42f5823e) (w 0x27ec4dd42f7827a 0x28e05180bc860b 0x28a186c58d0539 0x239a051c1af011a)))))) (q (q (q (q (q (w 0x12240044341824e 0x28e15e808d0146 0x3d21a5c11f1145 0x6fc1cb435f857a) (w 0x2f6c5508a9886e7 0xe8608f8b3086ef 0x35f2051c1af0145 0xe8e2c484770cae)) (q (w 0x1cc41d2c2fd1711 0xe941a9827a874f 0x46445243b98aa2 0x200c1a988e905fa) (w 0x4662a883a50772 0xe9c08c82fd05e9 0x1cec08f872905f6 0x227208cc11f0bd6))) (q (q (w 0x464579873d06aa 0x25742a8896885eb 0x1cc417a873d06ab 0x46433642f58232) (w 0xe9e1aa8958874b 0x22921dcc76f0261 0x1d344dd43c1957e 0xf5e39e8b78878f)) (q (w 0x283a1ecc73d1139 0xf8e09c812300da 0xfb623b8a5b07e1 0xf6107803d0439) (w 0x872172c2e51799 0xce405f82090cfa 0x70c2f3808700ca 0x78413f43ef8576)))) (q (q (q (w 0x1b542da85fd0ea2 0xfce517882b0dc6 0x84407a8021046d 0x20541f989eb05b2) (w 0x27c41f7888d120a 0x26945e682bb1316 0xfce4f0812711ee 0x140469682ad029d)) (q (w 0xb9409189d507e6 0x150c0bc89fd136e 0x151c2aa811912ce 0x27f42a8855911ae) (w 0x22cc1d28c2d13aa 0x46410a42e585ea 0xb9617a82e513fe 0x1cec08c89670e82))) (q (q (w 0x1a408e411985ca 0x46608f8118823b 0x1e9a172c3830cd9 0x27f409388f71a6e) (w 0xbd646b89d505ca 0x51c21c80810fd1 0xd940ae815f07e2 0xcac48a877b145e)) (q (w 0x1b542c6886710ba 0x1e9c19889090dc6 0xbd427e812711ee 0x4644f582e513fa) (w 0x27540ce898b13e2 0x20645988d701ae 0x35e11b81290491 0x20416c821101ea))))) (q (q (q (q (w 0x7a45e640818576 0x15b400441e984e6 0xd1c2d642498ae6 0x49c47b81930b1a) (w 0x27fc4468a6508fe 0x7a217ac9a50e5e 0xaec12283690116 0x14bc658868283d3)) (q (w 0xfc467183770caa 0xf8c51389eb0daa 0xaec4c589f113c2 0x18fc660832f0642) (w 0x46437186b9144a 0x2f32122c13d0b1a 0xaec17a82450572 0x7a46038815145e))) (q (q (w 0x16343718a250c7e 0x1cbc4ff8cc10636 0x49c47b81930d72 0x46466082db0232) (w 0x49c47b81930d72 0x5a20f4c72f13fe 0x1b41df842907c2 0x33cc61a8bcd06f2)) (q (w 0xb944fe81e909d2 0x182c4ea88b30102 0x31c10140819166 0x126c1d582a282d3) (w 0x288425e84bb0dfa 0x30b404041e994ce 0x2e2c2e640819776 0xd446478bdc8407)))) (q (q (q (w 0x91609e814f00da 0xbf404042b98246 0x63c08640819166 0x20608f8080821b) (w 0x63e1f88a5917dd 0x205c32c84231531 0xc9418e83a30d26 0x151462385a9050a)) (q (w 0x6642c6803706c2 0x26da16dc6bf0daa 0x64c18742e5803a 0xcbc0f442f58b1a) (w 0x2ad456f8817075e 0x8f20f4c6bf159a 0xc84197865908fa 0x163417a81e91b2e))) (q (q (w 0x63c62e81931982 0x256435c86e301be 0x13f43988b6912d2 0x254c4ab85bb107e) (w 0x1cf44b0896b0daa 0x1cf444e895d0002 0x92c3cc418f8e76 0x13f42fe8b6912b2)) (q (w 0x255c44e896b12be 0xdac37c837f0e7a 0x464040818f107e 0x20439380810ec6) (w 0x84c39e8080831f 0xb6c1d0418f831e 0x22a406188a502a2 0x22bc45688a3116e)))))))) (q (q (q (q (q (q (q (w 0x1cec00082fd0442 0x12ec16e89168187 0x2cd44318a77104a 0xebc39888b50652) (w 0x1af41a988a502a2 0x445688a30bfa 0xbf445b88ab0a3e 0x20408c82fb0186)) (q (w 0x30e0408727031e 0x2020c7c6210101 0xd8c16041e98226 0x337c32b86590c86) (w 0xbd46cb8a27189e 0x49c471858d0326 0x7a44ac80df09f2 0xd6408c818f12be))) (q (q (w 0x1b5437186b912a6 0x1cf44b5800112c2 0x30c17f808106d6 0xbf4040873d071e) (w 0x22dc4018b308187 0x1cf444e8731116a 0x1c9c04080c30a3e 0x134a040c11f0102)) (q (w 0x82414a40c38d3a 0x6c461683970672 0x223432a835b057e 0x21c44828ce71ac6) (w 0x286437a88d7102a 0x259c2c281330fca 0x1b8c5e488b30432 0x271c4f5866d13fa)))) (q (q (q (w 0x259c11389a50102 0x4664b3872f13fe 0x49411b8021029d 0xaec10882d901ea) (w 0x259c08c8121185a 0x63e0d88b628233 0x7a6104806d0439 0x27fc4fe85850c69)) (q (w 0x235c0ce872f0e72 0x271c45984f312ce 0x7a40a742138102 0xdbc1098121031e) (w 0x259c15682bb027a 0x19c208ccc2d0232 0xce433282170bba 0x259c08c8226831f))) (q (q (w 0x190c18989e08233 0x11d419786ff0c7e 0x1b8c06386550292 0x27fc0be8ce70bde) (w 0x19b44fe86b90e5e 0x13cc4b3898b0576 0x23dc2c388b30326 0x2044e383d50232)) (q (w 0x288440a8871185a 0xe4c3fe8a190dea 0x161c45989eb1792 0x26944e3811911ee) (w 0x2c2c32e41498102 0x1f7406d88470736 0x205412781310f4a 0x67c5f0885d0eda))))) (q (q (q (q (w 0x2a9c02486e302a6 0x84402280f513fe 0x27c44c582bb05b2 0x22cc0c984f312ce) (w 0x269408c88f70b0e 0x1efc4fe86b90bbe 0x30b404089c70292 0x52633689fc808b)) (q (w 0xb84063832f06ed 0x1ae44c5872f13fe 0x343413b81e307b6 0x2044e389f10b0e) (w 0x1284686827701b6 0x207c26f8a29142e 0x1dc43d48a19145e 0x13cc4f8876f0eda))) (q (q (w 0x23dc2c388b30326 0x259c4e38bc913d6 0x278404081190292 0x13cc3f288d682a7) (w 0x271c47b85871166 0x78e04081190292 0x7fc0e1826d1551 0x1240268351111a)) (q (w 0x9dc00980db0262 0x136c34981e3144e 0x27c426f8a170942 0x161c459819309e6) (w 0x27ac15d813d11ee 0x5244b389c71792 0x54c4f080810232 0xb1a024c0450016)))) (q (q (q (w 0x23fc0638bdb065e 0x34343d386b90dc6 0x288440a887117c2 0x1243fe8a190dea) (w 0x13cc4c5800b13c2 0x23dc2c388b30326 0x259c4e38bc913d6 0x20408c80450292)) (q (w 0x26dc06f80e28093 0x2f240a486b90092 0x23dc2c388b309e6 0x12604089c70232) (w 0xda4065826d02dd 0xbe407782490672 0xb444db88d70ce2 0x1b450782af1a6e))) (q (q (w 0x3d4458823713fe 0x1efc4fe82110e5e 0x259c09e82bb0092 0x64c04089c709e6) (w 0x11408c88f71166 0xbf44b38227185a 0x3cc49d40459166 0x4fc07d810a8093)) (q (w 0x2c5c144404d836e 0x136452b81a508be 0x28bc0498a730266 0x242442e88651432) (w 0x2b2c4d2898b0ab2 0x27fc2c28aa70b4a 0x112065c081138e 0x44400640db822e)))))) (q (q (q (q (q (w 0x38e39780ca801b 0x36b444683ef1275 0x27aa077ca19102a 0xaec077813301ea) (w 0x161c2d28acb134a 0xa1a077c9c711ee 0xd6c446837302ca 0x9245618a33032e)) (q (w 0x2b2c15d80ef0a86 0x3be47b85a5138e 0x28bc04981a50511 0x17bc40a855507aa) (w 0x36b40198adf033e 0x1b8c2c3847f032e 0x1bc07782e48067 0x1cbc4ff8033111a))) (q (q (w 0x36c47b80e311ae 0x271c4c589a51596 0x1ae42d280450102 0x26dc51f804c8127) (w 0x15442308a0a81c7 0x1b8c07180ef89d6 0x1cbc4ff8aa70b0a 0x2a54075890281e7)) (q (w 0x4e401e83f5077e 0x11d400583870836 0x8cc08684e9136e 0x1be42d288d71a6e) (w 0x27fc09e804500ea 0x90201ec081138e 0x3bc4db40eb8a36 0x1b8c01e81bf01d6)))) (q (q (q (w 0x23dc2c389ff154e 0x24c1fb807501e6 0x2044e380450d72 0x24e3458aa4807b) (w 0x5244b3872f0079 0x27fc553871e807b 0x1a02075c55109d6 0xf5430081330752)) (q (w 0x63c5e289eb09a2 0x11d433e84a50082 0x5c405a828706d2 0x2240288bf70622) (w 0xafc49d8111010e 0x26dc44681bf01ee 0x32c075803311ae 0x1ae4022898b13fe))) (q (q (w 0x161c2d28acb134a 0x2044e380db11ee 0x18c49d40418e5e 0x262c4ff8033111a) (w 0x2b2c4d286b9008a 0x1cbc04089c70b4a 0xce02080db11ee 0x38c020c06b0215)) (q (w 0x11404089c701d6 0xcc39783f70d72 0x6fc5f9893a80a3 0x34dc51f80b591ae) (w 0x2044e389ff01d6 0x1cbc1fb86b9008a 0x146019805111ee 0x14d2020c0410099))))) (q (q (q (q (w 0x33dc13f8145093e 0xd941b1882b145e 0x2454219885d10ca 0x161c2ac810d1212) (w 0x2d437185b503c2 0x27844f8898b0bfe 0x26dc02088f70016 0x2a9c02284e909d6)) (q (w 0x13604089c713fe 0x11d449d806b18d1 0x11402088f7021a 0x1344f5892f016a) (w 0x13ac4db83f713fe 0x114019805109d2 0xf43978081138e 0x2c4a019c9670292))) (q (q (w 0x24ea01ec3d50c02 0x29cc6d6888d0112 0xda46b188f710e2 0x235c1b9835b06de) (w 0x11415d81490662 0x2694019831b12ce 0x27fc2c285a51596 0x382020c081138e)) (q (w 0xd3a026c2bf0116 0x65c2c2819f0d42 0x45c47b804d111a 0x3dc0b581710282) (w 0x15442a38555136e 0x26944f8898b0a86 0xd3a028c1bf0dc6 0x338c2c2819f0ed2)))) (q (q (q (w 0x14c23f8197007a 0x5c40a0804d111a 0x744db80f702d6 0x2b2c4d2811711ee) (w 0x6fc37185850b4a 0xcbc19888d700a2 0x2a9c02081490642 0x259c019831b13fe)) (q (w 0x1ae04089c7008a 0xf46718769066d 0x1614029847f032e 0x163c4f540898dc6) (w 0x7f42dd86070546 0x1bf431f82730d06 0x28845848a73049e 0x358c436886f10e2))) (q (q (w 0xd6c1b4806308e2 0x12241cb82870176 0x22444682bf009a 0x744db824908a6) (w 0x144035811711ee 0xc8419788d7037e 0x52435c86e30662 0x27fc55385850082)) (q (w 0xc6c4b380451316 0x271c56589a50066 0x259c39785a50102 0x4444858228803b) (w 0x13405f40418a36 0x22340388493057e 0x26dc27582af032e 0x27fc08b88f70082))))))) (q (q (q (q (q (q (w 0x7418d8081138e 0x52419888d7037e 0x1cbc02289670066 0x2c54323401d92ce) (w 0xce02289ff003a 0x15d405280491119 0x29444fe831b102a 0x45c47b8803006e)) (q (w 0x741ea8137136e 0x2b2c4d289ff0b0a 0x1142d28081138e 0x2232020c03311ae) (w 0x24ec052806906be 0x1044f5818b102a 0x27fc2c2801d008a 0x2044e38acb134a))) (q (q (w 0x11fc01e40418b4a 0xbec020403d80a6 0x6ac01e4041803a 0x3dc19f89028093) (w 0x235c4db8a3f0aea 0x200c58a82af13fa 0x271c06d88f70332 0x27fc00e80450102)) (q (w 0x90a026c04107ee 0x28141f28cb10cee 0x27406180291562 0x15d45d2834d067e) (w 0x200c01b89fd1526 0x45c1ba80f711ee 0x13ac4db803311ae 0x27fc020804d09d2)))) (q (q (q (w 0x740228081138e 0x15643448b368067 0xf543f380418346 0x11416789eb1792) (w 0x169456589a50066 0x7406d88f70b0e 0x7417d8081138e 0x16945658d14809b)) (q (w 0xcc16789eb07aa 0x45c47b8587134a 0x14604089c7008a 0xaf449d820d0bdd) (w 0x14444681bd00de 0x27ac47b83d50b0e 0x269401982cf022e 0x169404089c71596))) (q (q (w 0xbec022804d11ae 0x664323404d803a 0x13600e8045009a 0xb3c09e82f31275) (w 0x134019808100ea 0x10c26b404d808a 0x174c1df8bad152a 0x132021c4930a36)) (q (w 0x23da026c01d05f6 0xb3c5e481170302 0x13ac24c8033008a 0x1344db80150aa2) (w 0xbec00e8081138e 0xce113801d803a 0x2932026c01d0a55 0x21cc2b0829b0f06))))) (q (q (q (q (w 0x2d242ca8c0f1852 0x27f435c886906c2 0x223446b8327009a 0x8a40c381c90382) (w 0x2044e389f11316 0x23dc28b803312ce 0x11400e89d5022e 0x2752006c045001a)) (q (w 0x259c022801d131a 0x13b400a84990066 0x271c4d2800d136e 0x39c434400d8102) (w 0x259c49d83bf136e 0x2f7446b88f70e82 0x1d409e8251022e 0x2044e3800d0a42))) (q (q (w 0x25c00e89d5008a 0x229a006c01d13aa 0x7656c899909fa 0x22da019c73d12bd) (w 0x229a022c9e51302 0x6b4087404d80f2 0x1b4030814e80a3 0x18e092814e80a7)) (q (w 0x1a629480c11155 0x1ae0928121029d 0x22b424c87fb0131 0xa64202406f89da) (w 0x340408ae480e3 0x22e2c483ec8113 0x19404382a70145 0x22617e8088810f)))) (q (q (q (w 0x53a04ec36b0019 0x22040dd8125010e 0x18a043c8c10242 0x230409080870202) (w 0x13cc0d38d1480c7 0x44b083d50b0a 0x1a0c1978b22810f 0x81406386550516)) (q (w 0x288440a887111fe 0x286437a847508fa 0x64c5da85ef0ffa 0x220403182bd11c6) (w 0x1ae441f83d5010e 0x258436c896312a6 0x1b8c3f2800d0002 0x224279896b0b0a))) (q (q (w 0x44c4ab406392ba 0x1c9c39e895900c6 0x3439d809d001a 0xd540d0895c80c7) (w 0x1c9c39d873d12d6 0x3403180a901be 0x13cc01140638112 0x18e17e8062810f)) (q (w 0x22600483c305c5 0x102a004c48f0011 0xbfc031409d8afa 0x22b45b889b080c7) (w 0x3441f80630002 0x20fc031874a8147 0x2a600687310d8a 0x2d603183d90019)))))) (q (q (q (q (q (w 0x20fc031879716e2 0x2d642f740bb801a 0x21d41c58655057a 0x2945048ce70c7e) (w 0x288440a88711456 0x13643fe8a190dea 0x1342c2800d107e 0x2a4371808100c6)) (q (w 0x18c02683d50db2 0x3441f8b710102 0x2a65b888b6814b 0x1e5c05480a50145) (w 0x34031883f0176 0x29608b80b48147 0xb1443881df02d1 0x20cc3fe86f5142a))) (q (q (w 0xf5436c822109b2 0x204031804d0b0a 0xcc2da81e10b6a 0x25a430d86b90dc6) (w 0x2d439e873116e2 0x2dd430080a5174e 0x343cb831906fe 0x28c17d80a300c6)) (q (w 0x53a051c00d0e4e 0x160c20640a5889e 0x44c45140bb8afa 0x20fc0318b71017f) (w 0x343cb80a3001a 0xe7c44e40c380c6 0xbec063c73d15ee 0x30c03180a3001a)))) (q (q (q (w 0x28c17d89588147 0x28e006873d0186 0x18c061c73b00b9 0x28e051800d0102) (w 0x160c41587d50199 0xffc3f787f50afa 0xcc1ea85fd1696 0x154424c822106fe)) (q (w 0x81411e4033802a 0x21c416f8a0d0dfa 0x1ff437a8a211496 0x1c9c5ba8aeb0dc6) (w 0x154424c86bf001a 0x204031804d002a 0x161401940cb8146 0xf5406585bb07fe))) (q (q (w 0x542a8800d06fe 0x28c0408063009a 0x1c9c03789ee8067 0x20402680a3002a) (w 0x3403180010066 0x17640f880b680df 0x217c47a83a90c7e 0x5419485511442)) (q (w 0x204031804d107e 0x32e00680a30066 0x279406587fd1975 0x1bc1ea81370932) (w 0x18c0348033009a 0x28c25785a507ee 0x34393800d0102 0x1904416840c8197))))) (q (q (q (q (w 0x1384522857d0b06 0x4dc06583af07fe 0xcc194806f07aa 0x542a884990442) (w 0x28c0408063009a 0x1bc17d803280df 0x3404080630186 0x29dc1d483bc8067)) (q (w 0xf3c0628863062a 0x154409b82af166a 0xca445186bf00ba 0x34019873d113a) (w 0x18c02680a3002a 0x18c45b873b0102 0xbec0068727001a 0x3439e8063113a))) (q (q (w 0x28c390801480df 0x30e0408063009a 0x23040c3852510b1 0x1cf4051830b055e) (w 0x1bc040804d0062 0x34031803315ee 0x262062c00d07ae 0xc400089ef006e)) (q (w 0x54062832900de 0x204031804d0146 0x30c0624037801a 0x13436c806f0062) (w 0x11a04cc08100c6 0xca42a886bf045e 0x28c0378031002a 0x3140408063009a)))) (q (q (q (w 0x1440c088fa808f 0x149402380d1106e 0x154401984991352 0x28c00a8031018a) (w 0xdc36c806f001a 0x2640408063009a 0x1c9c06282fb006e 0xc6006873b001a)) (q (w 0x1e5a019c09700b9 0xde27884eb018e 0x134018873b0006 0x3403180b50102) (w 0x13401b800c808f 0xcc018808100c6 0xce0408063008e 0x25bc27880bf1149))) (q (q (w 0x13400680310046 0x3439d808100c6 0x13ac5b88796806f 0x20fc01b873b0006) (w 0x204031804d001a 0xe01982fb0062 0x872006c20905f1 0x84416c82bb01ae)) (q (w 0x330c0a587a48063 0xce0d18557189a 0x2bba01bc58d1541 0x1cc448340478aaa) (w 0x14600180910006 0x2ac2031c12304a9 0xcf407882a50076 0x17c15887df0c1e))))))))) (q (q (q (q (q (q (q (q (w 0xc0f782c904ce 0x72c10784028077 0x7bc164826700be 0x19b2037c0030542) (w 0x144459803b0602 0x2a3c037803b93fa 0x1cc401d8051116a 0xeb4453403b8076)) (q (w 0xb3411640518006 0x1f7c383406f8006 0xc02882c9023e 0x83c01c81148103) (w 0x53c04cc2b10123 0xb243ef84b900de 0x22ca051c00303de 0x2ac205ac003120e))) (q (q (w 0x1bc3ef80c38132 0xc16484b903de 0xb243ef8bcc818b 0x1bc06140c78006) (w 0x1f7c25c830103de 0x30e00180b50592 0x6741ea85850acd 0x27543d380cb8ab2)) (q (w 0x1a6c46b80c5012e 0x271c10c80c312ce 0x33c4f580b5018e 0xc01d800b134a) (w 0x6bc03e8c9c8187 0x22541c482650112 0x302c5048ca50f9e 0x21c431f85cb0ba2)))) (q (q (q (w 0x1ff437a85430d06 0x13642b3847508fa 0xbac155831b0bde 0x1d7408186af03b6) (w 0x195432c88751126 0xe1404580490082 0x1c9c05486e30b0a 0x22bc11084b90c36)) (q (w 0x441ea83e90c02 0x174257825d09e2 0xb243ef8063012e 0x348c45686d90076) (w 0xc0404080c30002 0xf62024c0030146 0x1f602480c31a46 0xb243ef806315c9))) (q (q (w 0x20600180490186 0x2e405e816109a1 0x1ec0a7828d094e 0x22040c182f90556) (w 0x101c48281f508ea 0xea43ea881510e2 0x287c4008a190dea 0x40c36686af09b2)) (q (w 0x1b642c280cb1182 0x25ac30083d500aa 0x1cf43938af712c2 0x401d84b90016) (w 0xb243ef80631a46 0x13cc02480c30146 0x1bb4001807d0102 0x30c05180970092))))) (q (q (q (q (w 0xee33d83508017 0x126001833b0475 0x53a02ac01503ad 0xba202dc05b00ce) (w 0xc17640638006 0x1ee00181f280cf 0xb9a03ec00305d5 0xc08140818006)) (q (w 0x28e00180f08113 0xcd2054c0030209 0xc18140c38006 0x31e0018458818b) (w 0x121a066c00308f5 0xc25c40d78006 0x37e00182c881b7 0xcea070c0030595))) (q (q (w 0xc1a240e38006 0x3be00184e481d7 0x2a42078c00309fd 0xc2a440f38006) (w 0x3de001855c81eb 0x168207dc0030ad1 0xc2d941018006 0x41600184308207)) (q (w 0x175a085c00307bd 0xc2f6410d8006 0x4460018602821f 0x184208ac0030c1d) (w 0xc30a41198006 0x4e60018616826f 0x194209fc0030849 0xc2d141418006)))) (q (q (q (w 0x52e00186ae8293 0x1b0a0a9c0030305 0xc1db41618006 0x5a600186d082cb) (w 0x1d1a0b5c0030da5 0xc3a9416f8006 0x606001875c82e3 0x1e420c1c0030ee9)) (q (w 0xc3a7418f8006 0x6660018748832f 0x241a0cfc0030f41 0xc1f341a18006) (w 0x696001853c8347 0xec20d5c0030f89 0xc26741ad8006 0x6de00187cc835f))) (q (q (w 0x8c20ddc0030f9d 0xc0f241bd8006 0x33e00180ce837f 0x17120e0c003085d) (w 0xc37841c38006 0x13e001804e8393 0x1a6a0efc0030d45 0xc13741e18006)) (q (w 0x3b600180ec83c7 0x3920f2c0030db5 0xc07e40e58006 0x646001819081fb) (w 0x3fa0f4c0030685 0xc0f740ff8006 0x6e001801a83df 0x7b20f8c00306ad)))))) (q (q (q (q (q (w 0xc00841ed8006 0x79e00181e68023 0xd9a0f9c0030401 0xc13341f58006) (w 0x17e001805e83fb 0x3e20ffc0030691 0xc04a40f98006 0x3e001800e812b)) (q (w 0x212100c00305a9 0xc0fb40858006 0x81600182c283ef 0x82a106c0030791) (w 0x3fc0a740038006 0x84e28480c08417 0x302032c0650369 0x26920dac00b0a52))) (q (q (w 0x12dc4fe42178e76 0x126c0a387b28433 0x51e37485930a9a 0x8762a0805507d5) (w 0x2520e3c1c7138d 0x22a204ac50b023a 0x79208ec2130776 0x7bc00588a50132)) (q (w 0xac40e541e580be 0x724113c1150412 0x8a60fe81ef01be 0x37c00582271371) (w 0x27f2116c1fd03de 0x7f40f780df044e 0x151434389128463 0x49c0138cb706c2)))) (q (q (q (w 0x27b446c82d30daa 0x82408a810113ae 0x13a40e587270986 0x8c410980c10542) (w 0x7bc06780df0016 0x874116822903fa 0x53a114c00b045a 0x7bc06d818303ea)) (q (w 0x8b609488b303eb 0x13a4118c0c90741 0x1c9c0e1811d116e 0x63c158855f045a) (w 0x33c09481f5115a 0x47611481e500be 0x7bc459809903e9 0x3a402280688133))) (q (q (w 0x7d40c7873b0e4e 0x30415084e90122 0x47402884990132 0x7bc00585bb03ca) (w 0x116114805f01a2 0x26ec38b80c90539 0x30439389ad09d2 0x2c4d889b70426)) (q (w 0x2440278159019e 0x1a602f81ef0562 0x1c5c2c286891a65 0x1c9c27489ad1376) (w 0x1b644db80c10e76 0x13c0ac80691356 0x2c4d882b10122 0x4402f81ef019e))))) (q (q (q (q (w 0xec04240698452 0x48c084802b003e 0xac40e582090202 0x7f40f780df0016) (w 0xee022812d00be 0x212011c4f90045 0x1ac381802b0c7e 0x12fc55e88f710ca)) (q (w 0x275424c8551000e 0xc6c06789c71792 0xae02f80d103fa 0x1fa4684807f0731) (w 0x1114431843914ee 0x232c59a84570afe 0x2b7c5a080b312ea 0xc6c2dd818d0aa2))) (q (q (w 0x4402f80d103fa 0xec03486b7008a 0x26f203fc2290dc6 0x17c068807f020e) (w 0x4b40da83f70046 0xac0e582090202 0x8a402280690076 0x7f415880df03de)) (q (w 0x1c0c13182a280ff 0x160c1c088650872 0x66c2228817157a 0x236c1178007013a) (w 0x264c4ec89cb060a 0x72c104810100fe 0x16ec158802b0e4e 0xc6c0f780df0016)))) (q (q (q (w 0x4402f80d103fa 0x8c01d82290d6e 0x271a003c04500d2 0xae27484ef0182) (w 0x37c0b580ed029d 0x3a4434407f80be 0xac4048807f11ae 0x3440f789c70932)) (q (w 0xac003822900be 0x1cec02280690076 0x82411b4007800e 0xac4015c2bb0216) (w 0x7f40f7800b12b2 0x89c4b4403b800e 0x7f40f780df03ee 0x330462e4045800e))) (q (q (w 0x7f40fb896680d3 0x1a44b54085800e 0x25745c280850e4e 0x227435b831b0046) (w 0x1fc460855f03ea 0x1c0fe81f70252 0x259a022c03b008a 0x7f40fb80450426)) (q (w 0x6344b54045800e 0x266015896680d3 0x22745c2872700d1 0xac4ad895d010a) (w 0xac404881f500fe 0x17c06881fd03de 0xae022803b000e 0x7bc158873b0131))))))) (q (q (q (q (q (q (w 0x1e015800703fa 0x26da015c3611891 0xc04003403b8016 0x116005803b0f2e) (w 0x17e00381a114a5 0x2605c84890011 0x322034c4e912f9 0x22dc45688a90aa2)) (q (w 0x11406787271b1e 0x1a439881c900be 0x1c18083a100be 0x2b6a03fc05f0e76) (w 0x24a042cc4f0d0a 0x337c068807d0636 0x126427586b70aa2 0x161c05a8797002a))) (q (q (w 0x37c00580db00ba 0x25c03f80510022 0x25c003405d800e 0x1c180805c8123) (w 0x34418d807c80bb 0x1c18080508133 0x2645a0405180fe 0x36c2c2818d0aa2)) (q (w 0x1fe00a86e301be 0x26658f80e911ad 0x1b7c274807f014d 0x4406d861b0e76) (w 0x11400a86b700be 0x13ac03f404580a2 0x22da028c0150d6e 0x23ec1808727022e)))) (q (q (q (w 0x17c02e80070e4e 0x60c4304045808a 0x17e00d88b280bb 0x3ac4fe82d302fd) (w 0x2f3408c816b0636 0x23dc4ea81930252 0x36c0118967138e 0x2d402280df0016)) (q (w 0x275201dc0910076 0x26dc47b821d17ea 0x2f2426a80b50016 0x1c04b80cf0076) (w 0x1143d389668077 0x31244e3403b8076 0x259a048c03b02e6 0x7a4236409d808a))) (q (q (w 0x6740d388d7111a 0x1d044ea8051030e 0x2740de8091016a 0x612028c00b136e) (w 0x157c5de857b072a 0x166c58f88d702aa 0xa3c0b5824d051a 0x484551821b0232)) (q (w 0x1444ff81b706e2 0x26dc10e84ef16ae 0x13545e4809d037a 0x2d4096803b0122) (w 0x33c06f800b01b6 0xbc411e403b800e 0x2c343bf82610506 0x36846cb86a7145e))))) (q (q (q (q (w 0x163440a88191982 0x1adc3718c070326 0xe9c4ae8069113a 0x1cc439d8d8f12d2) (w 0x180400589590b76 0x1c01d862112ae 0x33c02289610daa 0x256c62e804512b6)) (q (w 0x11401d8b79008a 0x77402e889c800f 0x1b6401d873b12ba 0x256400380cf12c2) (w 0x14602288e30016 0x53a02ec04500b9 0x2e14092812102d6 0x13a403f805d113a))) (q (q (w 0x186c39d86df12ba 0x1adc01d80df01b6 0x1144ac8007002a 0xec5bc80510016) (w 0x1e01d873d008a 0x35c0d78165029d 0xee0b281fa8017 0x11605180a9029d)) (q (w 0x2a4028c1ed00cd 0xc045e6805d81ae 0x37c4db811f1166 0x1740e24069938e) (w 0x259a03fc0df0252 0xec024406980d2 0x53a01dc00701c2 0x2692024c19f01f6)))) (q (q (q (w 0x7c45a582d9190e 0x34418d8a6713d6 0x205c064868d0caa 0xcdc14280851682) (w 0x16342d586e30aa2 0x12447b89fd06c2 0x278435d8011024e 0x244a048c0070252)) (q (w 0x24446b802b02f2 0x1aec5c480230602 0x1a44b389e113aa 0x202015c9c7000e) (w 0x7dc005406983da 0x1a2048c0df0252 0x712034c14f0152 0x28e094809d83da))) (q (q (w 0x1d5a034c1af00d1 0x16a451288170b7a 0x2d6076820a8153 0x30d4679816f1799) (w 0x6c45989c713aa 0x301468440b98056 0x156435a83b30c82 0x9fc01889ea8183)) (q (w 0x51c4158a2f0646 0x330432180a911ae 0x34405a8817102a 0x289c66585511b2e) (w 0x16340fb89b70102 0x4a404880a30326 0x22cc4f8898b1892 0x278435a86e30036)))))) (q (q (q (q (q (w 0xc600389d513fa 0x30c01b865b0f6d 0xc240ba4091832e 0x28e2c6819306c6) (w 0x16f42df812f0445 0x312c042827d0502 0x65c0488365006e 0x1e0c5338a2f0146)) (q (w 0x207c40b88150f1e 0x365c6658cc10c86 0x5640f089b70aa2 0x1ad44f8898b0706) (w 0x22cc0c9858d144e 0x1c37189e10036 0x24bc34f8c86806f 0x36844f581190caa))) (q (q (w 0x2a44d2868d04fe 0x2c7c0a385cd19e2 0x28bc094800b136e 0xccc1918a671056) (w 0x330440b88150636 0xdc46b85590472 0x37c0c9858d144e 0x1ad405c80311892)) (q (w 0x27c44c589fd0dc6 0x22cc4e389d513c2 0x2e003802b0036 0x2f32018c5fd04bd) (w 0x33407580df02ca 0x2e01589c70016 0x4a405a809d0205 0x326a01bc00b0057)))) (q (q (q (w 0xa7a042c09f011a 0x154c23f87a304b6 0xd6c42a80471746 0xbe44758d3b1682) (w 0x82404581570636 0x52c11f807d04ea 0x31c387808900ba 0x229c0d489c312ea)) (q (w 0x75c35a86e300f2 0x37c0e386d5137e 0x1f2023c00709d2 0xd6c18d8153016a) (w 0x1b8c06386a71682 0x4140ab408b81be 0x8241bd82f8811b 0x324475808d0202))) (q (q (w 0x13a402389ab0aa2 0x75c0e380df0386 0x2c41f803712b6 0x205c6268030806f) (w 0x11f441587d5104e 0x56c3f787f514ce 0x36468486bb0daa 0x263c4f688d9170a)) (q (w 0xdac3e589e3134e 0x1c00081c916c2 0x33143d880c48063 0x228c4498271183a) (w 0x13a411080d51156 0x4437180b30a1a 0x49c4774047800e 0xb4c00089db0192))))) (q (q (q (q (w 0x17f4072408d800e 0x231c4688817075e 0x1c2460e85a91192 0x1b8c1868091800e) (w 0x27600084e90a1a 0x29dc41283b5037d 0x1e1c18f8b3510c6 0x16242bf8cc5083a)) (q (w 0x230c1968076813f 0x21b412c4077873a 0x16d42fe80e5013e 0x2cd204fc3af0daa) (w 0x30c446880a396a2 0xd041388077013e 0x234048858d013a 0xb4c0008011008e))) (q (q (w 0x1b8c059850d09d2 0x3da023c0070e12 0x2af40ed8865164e 0x230406c85cd03f2) (w 0x25844ac889d15ee 0x1b8c384804712be 0xb4c274850d0062 0x45b481a50dbe)) (q (w 0xdc005883f018e 0x1740ab4031800e 0xd741c6404781be 0x12743bb814d0162) (w 0x1074222815d0fd2 0x30406c85cd19e2 0x31340be80471356 0x70c27481b91982)))) (q (q (q (w 0x28bc53b8a7307e2 0x218c43287c70ef6 0x156459a886710ba 0x235437181d90d6a) (w 0x26fc4e188a71196 0x25d40eb8079038e 0x20fc01b803112b6 0xc6003800b0e1e)) (q (w 0xde005802b1379 0x2334196855f0145 0x22a4286899b006e 0x2da40d286df135a) (w 0x273435a80c7107e 0x12dc003800b137a 0xc6005803112ba 0xc201bc50d0401))) (q (q (w 0x2a018c00b0e62 0x2a018c0310e7a 0xc041a5404790fa 0x1cf4023807792ae) (w 0x952023c0310016 0x2c2818149040a 0x11e02383f7000e 0x2c28680c71765)) (q (w 0x72203bc03100ee 0xfdc0a883c10462 0xc043988001115a 0x1dc08f80310016) (w 0x3943cc408d808e 0xebc398835512d2 0x258444e89590bfe 0x47c0a8808d12be)))))))) (q (q (q (q (q (w 0x11c00580310002 0x1cf4003807707ee 0x47c53f40478016 0x11e023895d0062) (w 0x11a03bc55f0405 0x229a023c00b0e7a 0xc400580791726 0xf940a7400b808e)) (q (w 0xe1c07781ab0052 0xa628d82f70ba6 0x26dc018c20d016d 0x11e00580151166) (w 0x12642a884eb1a65 0x161436b8031136e 0x11c4b380111166 0x19ec05640318016))) (q (q (w 0x454034870d00c2 0x4540344047827a 0x11a034c209041e 0x1342023c2530dde) (w 0x11425381ab081e 0xa94056806100a6 0x366a023c13d008e 0x4ac3c58831005e)) (q (w 0xf542fe80331002 0x14b44d281330292 0x20542d48543008e 0x1b5c2da81b31546) (w 0x262c043812d0b0a 0x259c0d489e113e2 0x235c06f805d001e 0x13541f5806903c6)))) (q (q (q (w 0x2f2019c0070016 0x223401f8039057a 0x26940a489050256 0x150c23a80470a5a) (w 0x205415981cd0b5a 0xbe40c5835b1346 0x78c034803313d6 0xfac0d4800f01be)) (q (w 0x540a0896713fa 0x21c096858509aa 0x3e003800b0062 0x3c018c6f90e85) (w 0x1cc40e4400f8e1e 0x1ba43ac80268067 0x52c21a837b093e 0x2b2013c0df02b2))) (q (q (w 0x444022820f00b2 0xaf440a85a9004e 0xd6c0bb84770e22 0x269c2fe8a75159e) (w 0x6a406f81130b6a 0x278c4fa898f13da 0x31c000858512d2 0x1c41f84d500aa)) (q (w 0xcc00580870e62 0x1cc42a04027801e 0x2c26a8027007f 0x13a40e14027801e) (w 0x30840474047907e 0x2fc06f81c314ea 0x42c288ab115a 0x20fc0238b71000e))))) (q (q (q (q (w 0x1bd41ad88de808f 0x52c10484d905f2 0x276c4ce80df07aa 0x18fc2234059800e) (w 0xe42a982ef035a 0xbe4056835b06f6 0xc6c56182090526 0x1740a5807d054a)) (q (w 0x1ad4044812d0dae 0x37c003858500b2 0x6a441f80c70002 0xf5402040598226) (w 0x1c4ed88cf133a 0xbc4178d9a80c3 0x358c022878b10de 0xfa41ad81110f4a))) (q (q (w 0xf5453a83ed0b6a 0x231c46888d30bfa 0x1ad45138c1d1186 0x44c02c80df00c2) (w 0x42c286d70352 0x11c37186f9018e 0xd6c5818d62805f 0x44c4ab83d514ea)) (q (w 0xbc4af896101be 0x2c2c28047010e 0x9c00780070002 0x22c2928892805f) (w 0x1b8c60e80110386 0x22c0488060808f 0x161436b80470022 0x154438486e30002)))) (q (q (w 0x11e003879709d6 0x1b7c1ff852515ed 0x11c4af889d06fe 0x31c2c287970aa2) (w 0xa4c5714047800e 0x38c0808553043e 0x113202cc0df0636 0xf3415e8c1103a2)) (q (w 0x83c0928415015a 0x13c029873502a6 0x3d403e819903ce 0x16b423a8059020a) (w 0x1b5c6b1887114e6 0x1c24063800b0b0a 0x1c46480df107e 0x9f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,17114652712),(3,229),(4,8043573129395905331336),(5,15033426006),(6,104465551450152),(7,9150593972438108479528),(8,532513),(10,8322211925),(11,139649050722388),(12,212523987742980980700956184073507477238047535863595024),(13,1581209),(14,963880281621405785),(17,123151275696153),(19,8265006105977644916776),(20,8117526773515532050472),(21,136903627350056),(23,8265100717304148926504),(24,1144050659827908733),(25,16711122968),(26,604185167070210948325499510932),(27,136903627710504),(29,9002857887516088049705),(30,2089328377956747197193958306611217),(31,136903560691836),(32,2535593383625649662643498148962333),(33,41875225656878787500975886538978148485),(34,14295408774),(35,5050894459567646913335948154167320),(36,16979828870),(38,14362001432),(39,1526533194769345690407828280448538219866864336014433058844),(40,1098976175546474536),(41,110510717607976),(42,136903559970901),(43,178283314408939000453610389508),(45,110510717673609),(46,117109934825512),(47,16644579352),(49,134153036513444),(50,1013396237553016872),(51,134152365310100),(53,1302660),(54,110510113595432),(55,134154714120339),(56,4605550351244027226047119518618321289208152089),(57,110510650499112),(58,110511187370024),(59,20771236175412418614097309135735521288),(61,11611119749),(62,134153036513428),(63,14430150696),(64,12617810068),(66,21194338637369003116783711645698535446818508120200),(67,123151275712537),(68,14295474325),(69,338947326128847528924702095283133180739616),(73,2535588431865492539137347958571040),(74,9150598488684133294120),(75,1843241),(76,5030423864941738485133655348494401),(80,1116979579207557153),(82,604183655912936424537983074436),(83,123151745474625),(85,1143997876692066345),(90,10537312390),(93,59485508650031222471748629415198269506),(99,2040053),(101,2576175535807002408701627459674137),(102,2072821),(105,4560948860846965955004340085469353832419074056),(107,2007253),(110,31058203380800041039093737742634904971233381089305),(111,179),(113,12685107357),(114,1032479775533247790653750550596),(115,4685864854623413854237),(118,10537312403),(120,2007164),(121,136349710721108),(122,16376103076),(124,103364361756712),(126,14295441557),(127,10537312389),(128,12685000861),(129,16711450772),(133,12953559214),(134,972894631594852505),(135,134152365383828),(137,136903493492776),(138,16980091054),(154,127008761045032),(155,9002983983357046759557),(156,15235055764),(158,15638011944),(159,1148555906574942356),(160,16442687572),(162,2150128559605231334346751075393563),(164,1026939476592099475),(165,117109935161501),(167,9798992004),(169,1556615),(176,972888031169290373),(178,134153036513413),(179,1531271707766267929),(180,1139527817203581081),(182,1117002668951937109),(184,959382182840967301),(189,106389051208817216156344337),(192,136903493189789),(200,120960776315013),(202,1711436583985127484),(205,3579091736499086163988),(209,123709488275613),(210,136904768675993),(213,120960776315027),(221,990912328840544404),(223,7221260810945623479514783197495300),(224,14295531673),(225,16712007896),(226,14429503620),(228,16912449560),(229,8560140528398481260584),(233,35062427847049946270531604),(234,139648648118398),(238,4353868498393769435161),(239,8117540287060777271430),(240,14295769245),(243,11611185192),(244,12953559197),(245,35666890756857810747916317),(246,11074052136),(248,15235252372),(249,9187451443338280116356),(252,255046177048816334215395442708),(253,1026915284114505769),(255,14295728281),(256,136903694819368),(259,1044925283235307560),(260,11745419304),(263,11208286248),(264,15503515688),(266,17114792000),(267,15101132872),(268,16912449632),(271,12483698728),(274,29319845722928920706687007),(277,31133566511758590756855849),(279,1032479775975951629076266450964),(282,792724804889280552),(290,68010047252083025527226408),(291,73751042726502088359551037),(296,1013420427614298152),(299,14020088513049668231213),(308,860291443683557416),(312,37782658542155949306093600),(315,262474421489161483201370275844),(316,10551960975468025610271),(317,136903425769556),(338,11879702568),(340,13134568225872584286281),(347,547207885371119329798991085599),(348,68010047315147166219026472),(349,12953460776),(350,11879456808),(363,2555846082063747991168796903096350),(395,47192624274229453935145075097355943967),(411,2576175540340474259280834415018016),(423,314473646569839809861641297946),(424,1044931881580167208),(448,106390084249001693230407705),(456,20771378191899166632367094494142898196),(463,136903493492889),(467,9298167936027263213632),(476,15348087403687419478024),(478,12544308441011423191108),(482,1044931879701110824),(483,9372081013107238641757),(485,59489605733910268203474826212166672452),(511,255046177048825345263880806473),(526,15053020595190753755202),(544,130568600618777928190623764),(546,309511609325593316669022961676),(552,1121513969188143188),(562,129661352860747545828704270),(565,1148555359906676895),(608,1117009261793714201),(613,990910679573102740),(620,1540282755513507910),(689,2150173130585465956269840052797468),(691,29319919527920164951080992),(727,38388006895680451890552864),(728,8302030247444471775368),(732,15436906723),(740,38386973837479377283588127),(742,102762421323924269040902169),(745,990909029500002437),(753,2251609936497299083896645445173292),(772,140203236147375),(774,2109625643747712235351666214862880),(844,106389051208816667205836831),(878,139646433239129),(886,136904230830144),(900,125358553669749),(914,15237582613719718486078),(930,88556251396616849887117316),(957,3547421),(960,17114325164),(961,3547423),(963,3252517),(966,1126034062429560979),(969,119688268305299409180672066),(971,136903425425432),(995,3547457),(1002,3481929),(1003,3514697),(1012,262470492148165809933201719312),(1019,12953534641),(1021,38388006855147505152696351),(1030,139652406165528),(1031,16644079646),(1043,3481957),(1055,16712015912),(1071,126035128795223068785541180),(1076,16644841598),(1181,16644251780),(1217,7416370328338242347144),(1219,9371972920119111884869),(1233,12819202207),(1250,9039760383413524357277),(1267,15101247574),(1284,14093884498194169839678),(1290,3416421),(1292,3383639),(1299,309521885785522518650746675232),(1312,119302649348120),(1321,136349642924073),(1330,1117002668414541833),(1331,3416405),(1338,470471015927901549889426481225),(1339,3449173),(1347,136902083575872),(1361,16644300932),(1374,3514709),(1381,1117015866312695895),(1382,106390084249001693230137369),(1385,5030510527697029477226264367079497),(1387,3121509),(1403,136902620020800),(1405,547205164254908450115043344416),(1412,3449175),(1423,1116978479696093205),(1444,14093884498192089227295),(1468,136902083592256),(1471,9371513496330056687701),(1474,864776896871931929),(1476,16644759576),(1480,2352987321590326626475598363656200),(1484,869298093987987615),(1497,136905573990601),(1501,16644841536),(1502,292188911588520834529724375060),(1505,117658348617861),(1506,16443228326),(1508,136354877857879),(1510,16644759684),(1524,9371648634557662142485),(1529,7969898751339095335045),(1533,127006345150639),(1534,1117002664724062233),(1543,314474553190408551085539557407),(1550,309521886338924840862033125405),(1552,115762653687042517458673688),(1554,12618104422856248696905),(1556,314474552120375782775898505247),(1607,108312969494662),(1640,547233272554991255436640575520),(1649,2576168112700718175857000131002400),(1652,7674633752569565028492),(1653,127005539819679),(1655,16711852233),(1664,1148544913740734662),(1682,292183169117072673797705031709),(1689,292183169190877665041144496160),(1713,14093884498192559169598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755731 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2d4104810100f9 0x13c1ad815305f2 0x114406f80c71192 0x135460e81a90b5e) (w 0x4b438486e30b0a 0x2c41f8047010e 0x1cc042404f800e 0x69c44082bd0926)) (q (w 0x14a44718187170a 0x25640e181dd0b5e 0x11c0968087009e 0x2c36b84d5107e) (w 0x9c01780070002 0x5a4565400f801e 0x174a013c1c1005a 0x432017c17119a2))) (q (q (w 0x29d2027c4cb19a2 0x37c0dd80090522 0xf4446870b0556 0x26940ff811513c2) (w 0x2b4c2e44009800e 0x33ac5fd88f70276 0x2694027800913d6 0x940108027005e)) (q (w 0x43c08a81fb005a 0x37c00881ff0382 0x7244b388b301e6 0x50400785850dae) (w 0x26003800b002a 0x3c004830112cd 0x260058015136e 0x865f981630321)))) (q (q (q (w 0x2638780310011 0x22013c10f03f5 0x2a1c00783010066 0x33bc004402f8012) (w 0x77c15b88e68063 0x70408d8247022e 0x267407e86b501be 0x135427484f1003a)) (q (w 0x7600384af018e 0x70408d8c8f009d 0x147407e81490022 0x6440fd4033800e) (w 0x358c08785431842 0xd6c04481810116 0x37c60e8a751126 0x22b400888a30d6a))) (q (q (w 0xc400e80331156 0x3c00585850dae 0x1b8c00480c70002 0x64200ec007005e) (w 0xd40fd849715f6 0x37c0638103021e 0x72018c0070386 0x4da00ec00f0602)) (q (w 0x37c0f98031030e 0x3f41cf895709e2 0x31c2c286d70a3a 0xdec5e181fa8063) (w 0x2240c0810f0296 0x32c46080df14ea 0x22740438cef12ae 0x744af89610062))))) (q (q (q (q (w 0x2c2c284d5005e 0x240638001001e 0x135401f401d800e 0xc62758796805f) (w 0xc43cb80110b5d 0x3c005802f0602 0x33a2017c01d0012 0x43c08081fb004a)) (q (w 0x37c063810300fa 0x260c4d14025800e 0x3b405a805b02a6 0x69c4408493004a) (w 0x238c2d78187170a 0x2bdc313804703ba 0x25844b484eb07fe 0x257c3988959074e))) (q (q (w 0x24000801d005e 0x2c2c286d7001e 0x1ce44fe4009800e 0xccc2f1400f8012) (w 0xcdc6718567060e 0x15640f58093144e 0x1b8c2c286d7033a 0x27840f088d70d6a)) (q (w 0x17c043898b13e2 0x1c0058009001e 0x2c7c0ce819a801f 0x271401d401d91ae) (w 0x2e6415d87f7056a 0xdbc00e81e90362 0x17c4db81dd11ee 0x2c2c286d7001e)))) (q (q (q (w 0x2439e80090036 0x3e0a980448013 0x1bb400480a70015 0x2782004c00913aa) (w 0x2e00380090e76 0x1ad437e8ad70551 0x4a40b281c4803b 0x202012c0cd01be)) (q (w 0x53c10f81ed01c6 0x4a409180b5048a 0x122017c0090a0e 0xc62d282190252) (w 0xce04b80951165 0x29dc20283cb01b9 0x190443187d1105a 0x1ad400e870110be))) (q (q (w 0xee200ec5b5075e 0x20a450a87d701a6 0x1e4c20e8787037e 0x152c2da83af0d6a) (w 0x119443840358ab6 0x26c32b83d31412 0x7401a859708f2 0x40409a89eb0daa)) (q (w 0x2044468a650636 0x1944d2816d0272 0xbc00981ed01fe 0x26dc0508361179a) (w 0x68c4f8898b11ee 0xcc08f80310dc6 0x1d044b38009012e 0x7c11a401d8012)))))) (q (q (q (q (q (w 0x8245e681ed00ce 0x3c40128115054a 0xae200fc0df0432 0x173414b89a50a0e) (w 0x218c3e38a77071a 0xcb42af870110ce 0x1fc1b089b70d76 0x4a446b818912ce)) (q (w 0x169404b801f0dc6 0x7e47b87410012 0x24005801d1712 0x2439d89c7024e) (w 0x27ac10881ca803b 0x26940f685fd0102 0x4a40178bcd016a 0x17ec004809701be))) (q (q (w 0x130458f8076805f 0xc646b812d136e 0x49c017801f0011 0x1cec00e800b1712) (w 0x7600489e70012 0x9445848c25042d 0x39c5a488d710de 0x1b5c00488f70b2a)) (q (w 0x54459801b12ce 0x22446b401f803a 0x35c18d832d00fa 0x2040f68aa2805f) (w 0x142019c125016a 0x4041048aa3178a 0x37c0928033016a 0x268c03d8aa28067)))) (q (q (q (w 0x165439240338066 0x9c033403586c2 0x16c40144027800e 0x144c24880fd00ea) (w 0x292014c0971166 0x22cc07e85170236 0x37c02e80d70052 0x2a8a014c007012e)) (q (w 0xf1201dc0df00ba 0xa5c0d5824500a6 0x23dc6078c290a86 0x27f435a802f0076) (w 0x2c09e85130e6e 0x7400880df012e 0x1cdc004403b8012 0xf440a28562807b))) (q (q (w 0x1bfc13c84d90c82 0x217412b87831612 0xd3c439886f093e 0x1fec01a8c0f1852) (w 0x16942ca83611692 0x1b8c00e86d70012 0xbc407800b0d6a 0x2ff44d2803d13fa)) (q (w 0xa44f8898b0076 0x25c00e84af00ba 0x2e00880df0012 0x45c0048097003d) (w 0x7e00588b3136e 0x2643fd803311ed 0x26dc00a849909de 0x74005801f025a))))) (q (q (q (q (w 0x2439d8009012e 0x2c5dd80088017 0x102004c0090e76 0x1e32005c58307b6) (w 0x3200ec14f027e 0x72006c0df06fa 0x3d200ec0d7008a 0xe43c081e704d2)) (q (w 0x52c00e820f05f2 0x3406f80d700ba 0x7e08a8024803b 0x202012c1ed1799) (w 0x271a014c0b50202 0x2bc566402f979a 0x11143b788170262 0x1cb44ea8023045e))) (q (q (w 0x4409e8207111a 0x26dc58f89e10d76 0x235c1968b89025a 0x27f409480250052) (w 0x16e400e89c7003e 0x27fc00683830bbe 0x8e0038009005e 0x209c0ae8745037d)) (q (w 0x1fe43fa804b0ef6 0x17f41d785cd0062 0xbc0098023134a 0x235c58f832d0abe) (w 0x2e2409680250052 0x4a447b801f13fa 0x262c00889c7024e 0x26dc35d800d0b6a)))) (q (q (q (w 0x177c2dc89ff003a 0x1c00489e10706 0x27540048868803f 0x744db84eb0047) (w 0x7c4ff85df0b72 0x9600380090706 0x2f240128d250045 0x157c08b88f70932)) (q (w 0x24ec07c810111ae 0x7c00a800d1166 0x16e44ff801d136e 0x1c00483830bbe) (w 0x77439689d48047 0x8c5e4806b11ee 0x16e44ff801d136e 0x2400f83830bbe))) (q (q (w 0x20c02b4025800e 0x2e4426e827707ba 0x262c4f883170286 0x177c5e489e10d76) (w 0x1fbc50c84ef0932 0x1fe43bd815f02ba 0x5446b855f02ce 0xbe003812d163e)) (q (w 0x11ac09e867506a1 0x244ff87010dc2 0xbc47b8bbd0af6 0x1aec00883f700da) (w 0x4c2778bc913c2 0x157c196812d163e 0x59c55e8865002a 0x140f6802911ae))))))) (q (q (q (q (q (w 0x744db800d004a 0xe0c2ef85b913fe 0x1c0048023003e 0xf541d780708027) (w 0x1f5400989a50bfa 0x235c0b387ef0fea 0x9400281ed0052 0x26dc00f802309de)) (q (w 0x27fc2da800d003a 0x177c2dc898b13c2 0x1600380090706 0x18c0a7803904d1) (w 0x3606f80d700de 0x144ff800313d5 0x149410040038012 0x1c39389e4800b))) (q (q (w 0x44c4d440138012 0x1c9c00480031376 0x7b4081401d8006 0xc09281d5016a) (w 0x2bc5c8401f8012 0x205c1c084390fd2 0x2c0e98a67088a 0x236c5f48167065a)) (q (w 0x1b640ee88fb003e 0x272c45b83c70932 0x1439886dd00aa 0x27bc4c989a9006e) (w 0x12bc008800113f2 0xc009801d0d76 0x1600187270012 0x174081800d001d)))) (q (q (q (w 0xc06f89bb002e 0x2e00187270012 0x219400c819505ad 0xe442208abd0ef6) (w 0x22dc19685cd03f2 0xac0d288db17d2 0x5ec2d480bb1396 0x3943068817105a)) (q (w 0x1cc450083c704e2 0x13dc2578011107e 0xfdc4c3899313f2 0x44f785fd0016) (w 0x2400289e50006 0x160018727000e 0x144ec873b0005 0xe00187270012))) (q (q (w 0x854002c00913fd 0xc5bc800b8006 0x1cf400540038012 0x5c0e040038006) (w 0x2e00488b71376 0x10a006c727136d 0x174c0b181cf02d2 0x47c4cc851b02c2)) (q (w 0x704013802d0236 0x6c07e811703fe 0x22cc00180df01ae 0x4e28d8020801f) (w 0x4dc0098043039d 0x46c52089a50e46 0x3f408b81ff004e 0x135406f80d70036))))) (q (q (q (q (w 0xc005800d001e 0x25c00587271166 0x14645d9400b8006 0x244d480d713fe) (w 0xc180800a801b 0x3e39382148017 0x26da005c00d0016 0x2e004800b04f6)) (q (w 0xc00481c10155 0x1141b68152801b 0x25ac07a80670216 0x35c00b80df001a) (w 0x40446b400d8012 0x24c4f585590c12 0x134278858714ea 0x1e0408f81c90d6a))) (q (q (w 0xc6c39189d513c2 0x7fc393826b11ee 0x4406f81c1022e 0x1c9c4594013800e) (w 0x2e006800b0026 0x2c009c3010005 0x2562005c00d001e 0x26ec3cb83010e5e)) (q (w 0x24001800b136e 0x2e22005c003012e 0x364b389c70026 0xc6c5e481f11a01) (w 0x8940498d33079e 0x126427589e10d76 0x66c06880150aa2 0x23dc003800b0b0e)))) (q (q (q (w 0x259c5298011022e 0x144ea800d134a 0x45c529400f8006 0x299c40b869911ee) (w 0x3400a83bd0aa2 0x27841d789670d76 0xc00589d5001e 0x360018097000e)) (q (w 0xc00483011019 0x32007c00912d6 0x2aa007c00f0e4e 0x70c29280030012) (w 0x2dfc11589a90c4e 0x27944f789cb13b2 0x2c006800f0002 0x1c9c00380090006))) (q (w 0x2de40064001801a 0xc04b80090002 0x439780048003 0x10e7a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h75 h81 h91 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4167,Z936,Z936⟩,Z1839,Z2657⟩,⟨⟨Z261,Z3903,Z261,Z261⟩,(R u21 Z1142 21),(R Z2034 u56 56),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z503,Z3987,Z503,Z503⟩,(R u28 Z1411 28),Z2251,(R Z3181 u64 64)⟩,⟨⟨(R u75 Z762 75),Z4089,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1603,Z2386,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1009 28),(R u101 Z1890 101),Z2687⟩,⟨⟨Z334,Z3927,Z334,Z334⟩,Z1213,(R u57 Z2080 57),(R u121 Z2933 121)⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4022,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1507,Z2267,(R u128 Z3291 128)⟩,⟨⟨Z792,Z4108,Z792,Z792⟩,(R u101 (R u65 Z1692 65) 101),Z2432,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1052 21),(R u37 Z1914 37),Z2770⟩,⟨⟨Z406,Z3946,Z406,Z406⟩,Z1235,Z2142,(R u121 Z2973 121)⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1537,Z2325,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z816,Z4126,Z816,Z816⟩,Z1754,Z2562,Z3616⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u120 Z2837 120)⟩,⟨⟨Z478,Z3964,Z478,Z478⟩,Z1313,(R Z2196 u11 11),Z3105⟩,⟨⟨Z712,Z4072,Z712,Z712⟩,Z1563,Z2349,Z3351⟩,⟨⟨Z901,(R Z4145 u60 60),Z901,Z901⟩,Z1796,Z2600,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z967 91),Z1844,Z2675⟩,⟨⟨Z285,Z3909,Z285,Z285⟩,(R u85 Z1157 85),(R u120 Z2047 120),(R u57 Z2917 57)⟩,⟨⟨Z507,Z3997,Z507,Z507⟩,(R u21 Z1455 21),Z2255,(R u128 Z3188 128)⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,(R u28 Z1611 28),Z2390,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1019,(R u101 Z1895 101),(R u120 Z2691 120)⟩,⟨⟨Z360,Z3931,Z360,Z360⟩,(R u120 Z1217 120),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4026,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1513,Z2271,(R u128 Z3296 128)⟩,⟨⟨Z796,Z4113,Z796,Z796⟩,Z1712,(R Z2458 u64 64),Z3564⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z441 65),Z3950,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2164,(R u121 Z2977 121)⟩,⟨⟨Z630,Z4044,Z630,Z630⟩,Z1543,Z2333,Z3320⟩,⟨⟨Z821,Z4131,Z821,Z821⟩,Z1760,Z2571,Z3620⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u120 Z2842 120)⟩,⟨⟨Z488,Z3970,Z488,Z488⟩,(R Z1336 u92 92),Z2223,(R u57 Z3117 57)⟩,⟨⟨Z719,Z4077,Z719,Z719⟩,(R u91 Z1580 91),Z2356,Z3395⟩,⟨⟨Z921,Z4149,Z921,Z921⟩,Z1801,Z2620,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3752,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 Z971 91),Z1865,(R u120 Z2679 120)⟩,⟨⟨(R Z296 u69 69),Z3917,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R u120 Z2054 120),(R u57 Z2923 57)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4006,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u85 Z1481 85),Z2259,(R Z3232 u64 64)⟩,⟨⟨Z783,Z4100,Z783,Z783⟩,Z1646,Z2395,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z369,Z3935,Z369,Z369⟩,(R u120 Z1221 120),Z2118,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z587 u11 11),(R Z4031 u60 60),(R Z587 u11 11),(R Z587 u11 11)⟩,Z1519,(R u37 Z2278 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z806,Z4117,Z806,Z806⟩,Z1728,(R u128 Z2477 128),Z3583⟩⟩,⟨⟨⟨Z159,Z3840,Z159,Z159⟩,(R u85 Z1073 85),(R u101 Z1938 101),Z2797⟩,⟨⟨Z459,Z3954,Z459,Z459⟩,(R u121 (R u91 Z1277 91) 121),Z2168,(R u121 Z2981 121)⟩,⟨⟨Z648,Z4049,Z648,Z648⟩,Z1548,Z2341,Z3325⟩,⟨⟨Z828,Z4135,Z828,Z828⟩,Z1770,Z2586,Z3653⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z495,Z3974,Z495,Z495⟩,(R Z1340 u92 92),Z2228,(R u121 Z3143 121)⟩,⟨⟨Z723,Z4081,Z723,Z723⟩,(R u91 Z1586 91),Z2368,Z3439⟩,⟨⟨Z925,(R Z4156 u60 60),Z925,Z925⟩,Z1814,(R Z2641 u123 123),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z982 91),Z1869,Z2683⟩,⟨⟨Z308,Z3922,Z308,Z308⟩,Z1190,(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R u75 Z545 75),Z4017,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1496,Z2263,(R Z3236 u64 64)⟩,⟨⟨Z787,Z4104,Z787,Z787⟩,(R u37 (R u1 Z1666 1) 37),Z2408,Z3524⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3811,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R Z1039 u92 92),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3940,Z402,Z402⟩,Z1225,Z2138,(R u57 Z2953 57)⟩,⟨⟨(R u75 Z596 75),Z4036,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1529,(R u101 Z2307 101),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z810,Z4122,Z810,Z810⟩,Z1749,(R Z2537 u81 81),Z3611⟩⟩,⟨⟨⟨Z173,Z3866,Z173,Z173⟩,(R u21 Z1079 21),(R u37 Z1961 37),Z2824⟩,⟨⟨Z472,Z3959,Z472,Z472⟩,Z1296,(R Z2192 u11 11),(R u57 Z3013 57)⟩,⟨⟨Z671,Z4068,Z671,Z671⟩,Z1552,Z2345,Z3333⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4140,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1775,Z2590,Z3661⟩⟩,⟨⟨⟨Z190,Z3897,Z190,Z190⟩,(R u21 Z1131 21),Z2018,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z499,Z3979,Z499,Z499⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2236,Z3158⟩,⟨⟨(R Z749 u11 11),Z4085,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1595,Z2379,Z3452⟩,⟨⟨(R Z930 u81 81),Z4160,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1819,(R Z2646 u123 123),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3722,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1840,Z2663⟩,⟨⟨Z262,Z3905,Z262,Z262⟩,(R u21 Z1144 21),(R u120 Z2043 120),(R u120 Z2908 120)⟩,⟨⟨Z504,Z3990,Z504,Z504⟩,(R (R u28 (R Z1418 u27 27) 28) u60 60),Z2252,(R Z3182 u64 64)⟩,⟨⟨(R u75 Z763 75),Z4090,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1606,Z2387,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1012,(R u101 Z1891 101),Z2688⟩,⟨⟨Z335,Z3928,Z335,Z335⟩,Z1214,(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4023,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1510,Z2268,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z793,Z4109,Z793,Z793⟩,(R u101 (R u65 Z1698 65) 101),Z2433,Z3551⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3822,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1057 21),(R u37 Z1915 37),Z2771⟩,⟨⟨(R u1 Z411 1),Z3947,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),Z2143,(R u121 Z2974 121)⟩,⟨⟨Z619,Z4041,Z619,Z619⟩,Z1538,Z2329,(R u128 Z3313 128)⟩,⟨⟨Z817,Z4127,Z817,Z817⟩,Z1755,Z2563,Z3617⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,(R u21 Z1086 21),(R u37 Z1974 37),(R u120 Z2838 120)⟩,⟨⟨Z479,Z3966,Z479,Z479⟩,Z1319,(R u75 Z2200 75),(R u57 Z3106 57)⟩,⟨⟨Z713,Z4073,Z713,Z713⟩,Z1569,Z2351,Z3372⟩,⟨⟨Z903,Z4146,Z903,Z903⟩,Z1797,Z2615,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,Z968,Z1853,Z2676⟩,⟨⟨Z287,Z3913,Z287,Z287⟩,(R u85 Z1158 85),(R u120 Z2049 120),(R u57 Z2919 57)⟩,⟨⟨Z509,Z3999,Z509,Z509⟩,Z1470,Z2256,(R u128 Z3200 128)⟩,⟨⟨Z779,(R Z4097 u60 60),Z779,Z779⟩,(R u28 Z1612 28),Z2391,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1021,(R u101 Z1896 101),(R u120 Z2692 120)⟩,⟨⟨Z363,Z3932,Z363,Z363⟩,(R u120 Z1218 120),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨(R u75 Z560 75),Z4027,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1515,Z2272,(R u128 Z3297 128)⟩,⟨⟨Z797,Z4114,Z797,Z797⟩,Z1723,(R Z2459 u64 64),Z3566⟩⟩,⟨⟨⟨Z150,Z3830,Z150,Z150⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u120 Z2791 120)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3951,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u121 Z1268 121),Z2165,(R u121 Z2978 121)⟩,⟨⟨(R Z643 u5 5),Z4045,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1544,Z2335,Z3321⟩,⟨⟨Z822,Z4132,Z822,Z822⟩,Z1761,Z2574,Z3635⟩⟩,⟨⟨⟨Z182,Z3881,Z182,Z182⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2849⟩,⟨⟨Z489,Z3971,Z489,Z489⟩,(R Z1337 u92 92),Z2224,(R u57 Z3118 57)⟩,⟨⟨Z720,Z4078,Z720,Z720⟩,Z1582,Z2361,Z3417⟩,⟨⟨Z922,(R Z4151 u60 60),Z922,Z922⟩,Z1808,Z2630,Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z972,Z1866,(R u120 Z2680 120)⟩,⟨⟨(R Z298 u69 69),Z3918,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R u120 Z2056 120),(R u57 Z2924 57)⟩,⟨⟨(R u75 Z542 75),(R Z4011 u60 60),(R u75 Z542 75),(R u75 Z542 75)⟩,(R u85 Z1482 85),Z2260,(R Z3233 u64 64)⟩,⟨⟨Z784,Z4101,Z784,Z784⟩,(R u128 Z1647 128),Z2398,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3791,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z379,(R Z3937 u60 60),Z379,Z379⟩,Z1222,Z2128,Z2946⟩,⟨⟨(R u75 Z592 75),Z4032,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1520,(R u37 Z2285 37),(R u128 Z3302 128)⟩,⟨⟨Z807,Z4118,Z807,Z807⟩,Z1729,Z2488,Z3591⟩⟩,⟨⟨⟨Z160,Z3841,Z160,Z160⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,Z2804⟩,⟨⟨Z463,Z3955,Z463,Z463⟩,Z1288,Z2169,(R u121 Z2982 121)⟩,⟨⟨Z650,Z4065,Z650,Z650⟩,Z1549,Z2342,Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4136,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1771,Z2587,Z3654⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,Z1128,Z2009,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z496,Z3975,Z496,Z496⟩,(R u91 (R u75 Z1379 75) 91),Z2230,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4082,Z724,Z724⟩,Z1587,Z2373,Z3445⟩,⟨⟨Z926,(R Z4157 u60 60),Z926,Z926⟩,Z1815,(R Z2642 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z985 u81 81),Z1870,(R u120 Z2684 120)⟩,⟨⟨Z309,Z3923,Z309,Z309⟩,Z1196,(R u57 Z2070 57),(R u57 Z2929 57)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4019,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1500,Z2264,(R u128 Z3241 128)⟩,⟨⟨Z789,Z4105,Z789,Z789⟩,(R u37 (R u1 Z1672 1) 37),Z2424,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1040 u92 92),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,Z3941,Z403,Z403⟩,(R u120 Z1226 120),Z2139,(R u57 Z2954 57)⟩,⟨⟨(R u75 Z598 75),Z4037,(R u75 Z598 75),(R u75 Z598 75)⟩,Z1532,(R u101 Z2310 101),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z811,Z4123,Z811,Z811⟩,Z1750,Z2541,Z3613⟩⟩,⟨⟨⟨Z174,Z3868,Z174,Z174⟩,(R u21 Z1080 21),(R u37 Z1962 37),Z2826⟩,⟨⟨Z473,Z3960,Z473,Z473⟩,(R u28 Z1300 28),(R Z2193 u11 11),(R u128 Z3090 128)⟩,⟨⟨Z678,Z4069,Z678,Z678⟩,Z1553,Z2346,Z3337⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,Z1782,Z2591,Z3663⟩⟩,⟨⟨⟨Z191,Z3898,Z191,Z191⟩,(R u21 Z1132 21),Z2020,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z500,Z3980,Z500,Z500⟩,(R u28 Z1405 28),Z2238,Z3166⟩,⟨⟨(R u75 Z756 75),Z4086,(R u75 Z756 75),(R u75 Z756 75)⟩,(R u91 Z1596 91),Z2382,Z3458⟩,⟨⟨(R Z932 u81 81),Z4161,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1824,Z2647,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z1842,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R Z270 u5 5),Z3907,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1145 21),Z2044,(R u57 Z2914 57)⟩,⟨⟨Z505,Z3993,Z505,Z505⟩,Z1447,Z2253,Z3183⟩,⟨⟨Z774,Z4092,Z774,Z774⟩,(R u28 Z1607 28),Z2388,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u101 Z1892 101),Z2689⟩,⟨⟨Z336,Z3929,Z336,Z336⟩,(R u120 Z1215 120),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4024,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1511,Z2269,(R u128 Z3293 128)⟩,⟨⟨Z794,(R Z4111 u60 60),Z794,Z794⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3559⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3823,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 (R Z1059 u5 5) 21),Z1931,(R Z2776 u56 56)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3948,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u57 Z1245 57),Z2144,(R u121 Z2975 121)⟩,⟨⟨Z621,Z4042,Z621,Z621⟩,Z1539,Z2330,Z3317⟩,⟨⟨Z818,Z4128,Z818,Z818⟩,Z1757,Z2565,Z3618⟩⟩,⟨⟨⟨Z179,Z3878,Z179,Z179⟩,Z1102,Z1983,(R u120 Z2839 120)⟩,⟨⟨Z484,Z3968,Z484,Z484⟩,Z1331,(R u75 Z2205 75),(R u57 Z3111 57)⟩,⟨⟨Z717,Z4074,Z717,Z717⟩,Z1573,Z2353,Z3388⟩,⟨⟨Z904,Z4147,Z904,Z904⟩,Z1798,Z2616,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,Z1858,Z2677⟩,⟨⟨Z288,(R Z3915 u60 60),Z288,Z288⟩,(R u85 Z1167 85),Z2052,(R u57 Z2921 57)⟩,⟨⟨Z510,Z4001,Z510,Z510⟩,(R u85 Z1475 85),Z2257,Z3209⟩,⟨⟨Z780,(R Z4098 u60 60),Z780,Z780⟩,(R Z1630 u64 64),Z2392,Z3508⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u101 Z1898 101),Z2693⟩,⟨⟨Z365,Z3933,Z365,Z365⟩,Z1219,Z2112,(R u121 Z2943 121)⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,Z1516,Z2274,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z804,Z4115,Z804,Z804⟩,Z1724,(R Z2460 u64 64),Z3569⟩⟩,⟨⟨⟨Z152,Z3833,Z152,Z152⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u120 Z2792 120)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3952,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u121 Z1271 121),Z2166,(R u121 Z2979 121)⟩,⟨⟨(R Z644 u5 5),(R Z4047 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1545,Z2336,Z3322⟩,⟨⟨Z826,Z4133,Z826,Z826⟩,Z1763,Z2577,Z3645⟩⟩,⟨⟨⟨Z183,Z3882,Z183,Z183⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2850⟩,⟨⟨Z491,Z3972,Z491,Z491⟩,(R Z1338 u92 92),Z2225,(R u121 Z3132 121)⟩,⟨⟨Z721,Z4079,Z721,Z721⟩,(R u91 Z1584 91),Z2362,Z3432⟩,⟨⟨Z923,Z4152,Z923,Z923⟩,Z1811,Z2636,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u91 Z979 91),Z1867,Z2681⟩,⟨⟨Z300,Z3919,Z300,Z300⟩,Z1180,(R u120 Z2057 120),(R u57 Z2925 57)⟩,⟨⟨(R u75 Z543 75),Z4013,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u85 Z1487 85),Z2261,(R Z3234 u64 64)⟩,⟨⟨Z785,Z4102,Z785,Z785⟩,(R u128 Z1648 128),Z2401,Z3521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3797,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z3938,Z400,Z400⟩,(R u120 Z1223 120),Z2130,(R u57 Z2951 57)⟩,⟨⟨(R u75 Z593 75),Z4033,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1521,Z2299,(R u128 Z3303 128)⟩,⟨⟨Z808,Z4119,Z808,Z808⟩,Z1732,(R u57 Z2490 57),Z3598⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z2806⟩,⟨⟨Z469,Z3956,Z469,Z469⟩,(R u28 Z1290 28),Z2170,(R u57 Z3010 57)⟩,⟨⟨(R Z669 u69 69),Z4066,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1550,Z2343,Z3328⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1773,Z2588,Z3656⟩⟩,⟨⟨⟨Z187,Z3895,Z187,Z187⟩,Z1129,Z2011,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z497,Z3976,Z497,Z497⟩,(R u91 (R u75 Z1381 75) 91),Z2232,(R u121 Z3150 121)⟩,⟨⟨(R Z747 u11 11),Z4083,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u91 Z1591 91),Z2374,Z3446⟩,⟨⟨Z927,Z4158,Z927,Z927⟩,Z1817,(R Z2644 u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u120 Z2685 120)⟩,⟨⟨(R Z323 u5 5),Z3925,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,(R u57 Z2074 57),(R u121 Z2931 121)⟩,⟨⟨(R u75 Z547 75),Z4020,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1501,Z2265,(R u128 Z3246 128)⟩,⟨⟨Z790,Z4106,Z790,Z790⟩,(R u37 (R u1 Z1677 1) 37),Z2430,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3943,Z404,Z404⟩,(R u120 Z1227 120),Z2140,(R u57 Z2955 57)⟩,⟨⟨(R u75 Z600 75),Z4038,(R u75 Z600 75),(R u75 Z600 75)⟩,Z1533,(R u101 Z2311 101),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z814,Z4124,Z814,Z814⟩,Z1752,Z2553,Z3614⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,(R u21 Z1082 21),(R u37 Z1969 37),(R Z2829 u56 56)⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,(R u28 Z1302 28),(R Z2194 u11 11),(R u128 Z3095 128)⟩,⟨⟨Z694,Z4070,Z694,Z694⟩,Z1557,Z2347,Z3339⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,Z1785,Z2593,Z3665⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,(R u21 Z1133 21),Z2022,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z501,Z3981,Z501,Z501⟩,(R u28 Z1406 28),Z2241,(R Z3179 u64 64)⟩,⟨⟨(R u75 Z757 75),Z4087,(R u75 Z757 75),(R u75 Z757 75)⟩,(R u91 Z1597 91),Z2383,Z3460⟩,⟨⟨(R Z933 u81 81),(R Z4165 u60 60),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1830,Z2650,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z957 u27 27),Z1843,(R u120 Z2674 120)⟩,⟨⟨Z284,Z3908,Z284,Z284⟩,(R u85 Z1156 85),Z2046,(R u57 Z2915 57)⟩,⟨⟨Z506,Z3995,Z506,Z506⟩,(R u21 Z1449 21),Z2254,(R Z3184 u64 64)⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,Z1609,Z2389,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u101 Z1894 101),(R u120 Z2690 120)⟩,⟨⟨(R Z352 u69 69),Z3930,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1216,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4025,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1512,Z2270,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z795,Z4112,Z795,Z795⟩,(R u101 (R u65 Z1704 65) 101),(R Z2456 u64 64),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z440 65),Z3949,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1256 u27 27),Z2156,(R u121 Z2976 121)⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,Z1540,Z2332,Z3318⟩,⟨⟨Z820,(R Z4130 u60 60),Z820,Z820⟩,Z1758,Z2566,Z3619⟩⟩,⟨⟨⟨Z180,Z3879,Z180,Z180⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u120 Z2840 120)⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R Z1335 u92 92),(R Z2217 u123 123),(R u57 Z3112 57)⟩,⟨⟨Z718,(R Z4076 u60 60),Z718,Z718⟩,(R Z1574 u27 27),Z2354,Z3390⟩,⟨⟨Z920,Z4148,Z920,Z920⟩,Z1799,Z2618,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z970 91),Z1859,(R u120 Z2678 120)⟩,⟨⟨Z290,Z3916,Z290,Z290⟩,(R u85 Z1168 85),(R u120 Z2053 120),(R u57 Z2922 57)⟩,⟨⟨(R u75 Z539 75),Z4003,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u85 Z1478 85),Z2258,Z3211⟩,⟨⟨Z781,Z4099,Z781,Z781⟩,(R u128 Z1641 128),Z2394,Z3515⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,Z1027,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z366,Z3934,Z366,Z366⟩,Z1220,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u28 Z579 28),Z4029,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1518,Z2276,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z805,Z4116,Z805,Z805⟩,Z1726,(R Z2461 u64 64),Z3570⟩⟩,⟨⟨⟨Z156,Z3835,Z156,Z156⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u120 Z2794 120)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3953,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u121 (R u91 Z1274 91) 121),Z2167,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,Z1546,Z2340,Z3323⟩,⟨⟨Z827,Z4134,Z827,Z827⟩,Z1765,Z2583,Z3652⟩⟩,⟨⟨⟨Z184,Z3883,Z184,Z184⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2858⟩,⟨⟨Z492,Z3973,Z492,Z492⟩,Z1339,Z2227,(R u121 Z3138 121)⟩,⟨⟨Z722,Z4080,Z722,Z722⟩,(R u91 Z1585 91),Z2366,Z3433⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,Z1813,Z2639,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z980 91),Z1868,Z2682⟩,⟨⟨Z305,Z3920,Z305,Z305⟩,Z1182,Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4015,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u85 Z1488 85),Z2262,(R Z3235 u64 64)⟩,⟨⟨Z786,Z4103,Z786,Z786⟩,(R Z1653 u92 92),Z2402,Z3522⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3939,Z401,Z401⟩,(R u120 Z1224 120),Z2135,(R u57 Z2952 57)⟩,⟨⟨(R u75 Z595 75),Z4035,(R u75 Z595 75),(R u75 Z595 75)⟩,Z1527,(R u101 Z2304 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z809,(R Z4121 u60 60),Z809,Z809⟩,Z1735,(R u121 Z2516 121),Z3604⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,(R u21 Z1078 21),(R u37 Z1960 37),Z2823⟩,⟨⟨Z471,(R Z3958 u60 60),Z471,Z471⟩,Z1294,Z2191,(R u57 Z3011 57)⟩,⟨⟨(R Z670 u69 69),Z4067,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1551,Z2344,Z3331⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4139,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1774,Z2589,Z3658⟩⟩,⟨⟨⟨Z189,Z3896,Z189,Z189⟩,(R u21 Z1130 21),Z2016,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z498,(R Z3978 u60 60),Z498,Z498⟩,(R u91 (R u75 Z1384 75) 91),Z2234,Z3155⟩,⟨⟨Z748,Z4084,Z748,Z748⟩,(R u91 Z1592 91),Z2376,Z3449⟩,⟨⟨Z929,Z4159,Z929,Z929⟩,Z1818,(R Z2645 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1889 101),(R u120 Z2686 120)⟩,⟨⟨Z331,Z3926,Z331,Z331⟩,(R Z1205 u56 56),(R u57 Z2076 57),(R u121 Z2932 121)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4021,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1504,Z2266,(R Z3263 u123 123)⟩,⟨⟨Z791,Z4107,Z791,Z791⟩,(R u37 (R u1 Z1678 1) 37),Z2431,Z3546⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3820,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2753⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,(R u120 Z1228 120),Z2141,(R u57 Z2956 57)⟩,⟨⟨(R Z617 u92 92),Z4039,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1536,(R u101 Z2313 101),(R u128 Z3309 128)⟩,⟨⟨Z815,Z4125,Z815,Z815⟩,Z1753,Z2560,Z3615⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R Z2830 u56 56)⟩,⟨⟨Z475,Z3963,Z475,Z475⟩,Z1305,(R Z2195 u11 11),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z697,Z4071,Z697,Z697⟩,Z1562,Z2348,Z3341⟩,⟨⟨Z899,Z4143,Z899,Z899⟩,Z1788,Z2594,Z3666⟩⟩,⟨⟨⟨Z258,Z3901,Z258,Z258⟩,(R u21 Z1140 21),Z2029,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z502,Z3983,Z502,Z502⟩,(R u28 Z1408 28),Z2250,(R Z3180 u64 64)⟩,⟨⟨(R u75 Z761 75),Z4088,(R u75 Z761 75),(R u75 Z761 75)⟩,(R u91 Z1598 91),Z2385,Z3462⟩,⟨⟨(R Z934 u81 81),(R Z4166 u60 60),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1831,Z2651,Z3719⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
