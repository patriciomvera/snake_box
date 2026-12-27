import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2687977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469269532) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 40136939708425) (lf 110016824868412175078228012)) (node (node (lf 92918464454791) (lf 16107044899) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 62128917192781) (lf 16980599021)) (node (node (lf 46732801155093) (lf 13423370312) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607889) (lf 1117015867118911640) (lf 3457321)) (node (node (lf 102815008776339) (lf 16913358972) (lf 102815008776339) (lf 102815008776339)) (lf 4228243487) (lf 15101304993) (lf 3309933))) (node (node (node (lf 872488965) (lf 16644276252) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 1794253) (lf 132507192058031)) (node (node (lf 9887797121270329483268) (lf 15436415016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 123709085556881) (lf 141303419248833)) (node (node (lf 117110136348821) (lf 123158724870216) (lf 117110136348821) (lf 117110136348821)) (lf 99517749035156) (lf 53332555702301) (lf 3440961)) (node (lf 10537312397) (lf 175926222913568) (lf 1062977070778040484) (lf 3441021))) (node (node (node (lf 1105927) (lf 15771877406) (lf 1105927) (lf 1105927)) (lf 125906229436549) (lf 14027432133) (lf 141303419363565)) (node (node (lf 1187857) (lf 12080472116) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 186923151433796) (lf 3416479)) (node (node (lf 118209782161559) (lf 138552693194836) (lf 118209782161559) (lf 118209782161559)) (lf 16845889723) (lf 139103053652125) (lf 3162443)) (node (lf 8191075032088930599054) (lf 55530505183301) (lf 62129453998121) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 14966989007) (lf 137454121795762)) (node (node (lf 10403111059) (lf 16107618416) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 14430150857) (lf 3424537)) (node (node (lf 1261025489527668744) (lf 15436906596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16980025517) (lf 123710025097375) (lf 3293533)) (node (lf 35736342732817) (lf 8412634141899923931268) (lf 136905372803241) (lf 12215058456)))) (node (node (node (node (lf 9518817198302440767492) (lf 12215091228) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 12101424440460528091144) (lf 139104396091597)) (node (node (lf 84122371432581) (lf 16912449571) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 62127843385361) (lf 1153060609606910172)) (node (node (lf 83418980840616371454885892) (lf 15033983072) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 14967070875) (lf 3309867)) (node (lf 981886983818403986) (lf 106115691372703) (lf 8634112179769926238370) (lf 3408241))) (node (node (node (lf 2483134469) (lf 92369580261406) (lf 2483134469) (lf 2483134469)) (lf 55528894308389) (lf 1925327) (lf 1080995317913600174)) (node (node (lf 95118293082253) (lf 16644374568) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 132506252353681) (lf 1157563658807279808)) (node (node (lf 7822230220957683957892) (lf 15772221512) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019174) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 34636831121431) (lf 141300197744801) (lf 128108608413863) (lf 3359103))) (node (node (node (lf 2617434119) (lf 11274616867) (lf 2617434119) (lf 2617434119)) (lf 8412526040113556504708) (lf 15906480325) (lf 141303419347121)) (node (node (lf 82209907429036952849072136) (lf 138550545711156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 1531274456545656852) (lf 3547567)) (node (node (lf 100615985488007) (lf 1753195) (lf 100615985488007) (lf 100615985488007)) (lf 12953542813) (lf 1826911) (lf 3293515)) (node (lf 8191210140077751713934) (lf 55531042086981) (lf 128108608659657) (lf 123154966773776))) (node (node (node (lf 22541666164743) (lf 1753123) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 13893165199) (lf 16980598971)) (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783057) (lf 16711950551) (lf 3293467)) (node (node (lf 10268876937) (lf 16644866148) (lf 10268876937) (lf 10268876937)) (lf 1135012671697354924) (lf 1008928926708908190) (lf 3408225)) (node (lf 53328528744465) (lf 118211393167559) (lf 9150666052578913616040) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 8265006124671624773784) (lf 14027399367) (lf 139104127590573)) (node (node (lf 110512261111941) (lf 105564391079976) (lf 110512261111941) (lf 110512261111941)) (lf 3288703013) (lf 132505178595529) (lf 141304224751841)) (node (node (lf 117108525670547) (lf 1884355) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 53332555817045) (lf 3391797)) (node (lf 10477894764999764770828) (lf 864796144299327662) (lf 1603340847951945796) (lf 3539313))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 99517413531813) (lf 1679437) (lf 62129856913489)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 14698586323) (lf 3195139)) (node (node (lf 17044108140551) (lf 14363033684) (lf 17044108140551) (lf 17044108140551)) (lf 855784546461073558) (lf 121510733455517) (lf 3227975)) (node (lf 86441664369572614550798350) (lf 565315) (lf 1071984270166999206) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 1490979) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 8707854109071898083468) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850316) (lf 13423263816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605737) (lf 14430134471) (lf 3457297)) (node (node (lf 7895918115861830975622) (lf 16913186940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980074653) (lf 53332689936415) (lf 3391829)) (node (lf 35736342749209) (lf 125908377215173) (lf 136904835915977) (lf 131951059927056))) (node (node (node (lf 22541666164741) (lf 15301640227) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 8781650092566125265038) (lf 208915598770268)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 16711868569) (lf 3490077)) (node (node (lf 50029859676187) (lf 16108011632) (lf 50029859676187) (lf 50029859676187)) (lf 1135012671294636188) (lf 53332689952801) (lf 3514795)) (node (lf 88521357631633) (lf 127007083520135) (lf 1958123) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 15436316700) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 745551) (lf 7584211023)) (node (node (lf 7379454317793297612932) (lf 116559507521576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879686309) (lf 132505178595473) (lf 141304224555201)) (node (node (lf 99516071190661) (lf 2031683) (lf 99516071190661) (lf 99516071190661)) (lf 20669964308) (lf 53332555767885) (lf 3522869)) (node (lf 10537361557) (lf 175926223028272) (lf 128108474425541) (lf 3219847))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (lf 125906229469349) (lf 5436448781) (lf 13577312605488510992432)) (node (node (lf 113810124972175) (lf 14362771508) (lf 113810124972175) (lf 113810124972175)) (lf 11879702671) (lf 14698569875) (lf 3293443)) (node (node (lf 87421443301511) (lf 14227955796) (lf 87421443301511) (lf 87421443301511)) (lf 1532059) (lf 139103322218653) (lf 3424585)) (node (lf 122608365609119) (lf 1728707) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 7449747535) (lf 2056371)) (node (node (lf 1543675923) (lf 15302312036) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 14430036119) (lf 3277079)) (node (node (lf 10330320810210796666888) (lf 15772418144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953428125) (lf 123710025195735) (lf 3539285)) (node (lf 53330676293663) (lf 125907840311429) (lf 132506789388489) (lf 10200834072))) (node (node (node (lf 40134926016521) (lf 876579) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 44535523123217) (lf 208915598770268)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 16711950537) (lf 3227943)) (node (node (lf 102815008792731) (lf 16108052592) (lf 102815008792731) (lf 102815008792731)) (lf 35738356146207) (lf 12986944728738600452128) (lf 3457381)) (node (lf 106113677910161) (lf 7896134315035445444742) (lf 68727060930661) (lf 131951596797976))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (lf 106113677893777) (lf 57729796874309) (lf 139104396091621)) (node (node (lf 110510650499207) (lf 16107462768) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 53331750395921) (lf 141304224653533)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (lf 8855301943827497320616) (lf 1794139) (lf 3506473)) (node (node (lf 120409073868947) (lf 16644964464) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405495) (lf 17248821409) (lf 3211631))) (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 29140078370853) (lf 1925325) (lf 132507191861423)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 15906218149) (lf 132505178579089) (lf 1157563659344281824)) (node (node (lf 117110136283269) (lf 125357748158536) (lf 117110136283269) (lf 117110136283269)) (lf 105015642841255) (lf 68725987057693) (lf 3473729)) (node (lf 14832345229) (lf 12953575585) (lf 1044961022799544484) (lf 3473789))) (node (node (node (lf 1543577607) (lf 131951999451166) (lf 1543577607) (lf 1543577607)) (lf 6641602578041397330052) (lf 15906513101) (lf 141303419363537)) (node (node (lf 26939175837705) (lf 15772057652) (lf 26939175837705) (lf 26939175837705)) (lf 12819226767) (lf 1531274456545656852) (lf 3449251)) (node (node (lf 100615985488019) (lf 15034138720) (lf 100615985488019) (lf 100615985488019)) (lf 12550824091) (lf 8265136760400524181660) (lf 3195211)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 1621357445551784008) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 16040730831) (lf 17249018089)) (node (node (lf 12013723795) (lf 2031798) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 16711868629) (lf 3473689)) (node (node (lf 10268893333) (lf 15301697636) (lf 10268893333) (lf 10268893333)) (lf 16980025501) (lf 122610245099679) (lf 3211615)) (node (lf 53328528777233) (lf 8412670172895966150788) (lf 132506789159081) (lf 105563317338136)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 12101532526851584983048) (lf 139104396091565)) (node (node (lf 92918464454789) (lf 16912769148) (lf 92918464454789) (lf 92918464454789)) (lf 1532067) (lf 62128917192721) (lf 7449862207)) (node (node (lf 86321931657363) (lf 15301640259) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 16846119067) (lf 3326251)) (node (lf 981886983952621714) (lf 106115691307167) (lf 1876069) (lf 3441009))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 55528088969221) (lf 1794243) (lf 1076488969238724782)) (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 8855446076609906966728) (lf 1157561459784024256)) (node (node (lf 7822230220957885309060) (lf 131954818023496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465887019158) (lf 139103322218715) (lf 3178821)) (node (lf 52229017165847) (lf 12953460897) (lf 127008828350631) (lf 3383707))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (lf 1368103) (lf 13758931085) (lf 9445818464107210014896)) (node (node (lf 6493974569610265067656) (lf 12886392896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 1531274456545656852) (lf 3293449)) (node (node (lf 118208171532423) (lf 1925334) (lf 118208171532423) (lf 118208171532423)) (lf 16980123835) (lf 6510338139) (lf 3342667)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 128108608659625) (lf 125353990062096))) (node (node (node (lf 40133852209159) (lf 1753251) (lf 40133852209159) (lf 40133852209159)) (lf 10920940888539839889416) (lf 16040845519) (lf 16846119099)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 15101255833) (lf 3326235)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 1135012671697354908) (lf 1843297) (lf 3440993)) (node (lf 53330676293657) (lf 127007486189767) (lf 893035) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 14362574876) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 13490512009) (lf 9298240007368015970476)) (node (node (lf 92919001391241) (lf 11274838056) (lf 92919001391241) (lf 92919001391241)) (lf 3288702989) (lf 114912858284177) (lf 141304224751809)) (node (node (lf 117110136283283) (lf 1597547) (lf 117110136283283) (lf 117110136283283)) (lf 6863008549520194945170) (lf 68725987057755) (lf 3424565)) (node (lf 85837127537679366701088780) (lf 864796144299262110) (lf 1603340847951945764) (lf 3252619))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 5436448837) (lf 62129856716849)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 14295916691) (lf 3227907)) (node (node (lf 1252017190627065862) (lf 123159530176596) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4228341787) (lf 139103053766813) (lf 3293511)) (node (lf 88521357615247) (lf 581699) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 1491107) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 1695823) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 14228570196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695672361) (lf 14430134423) (lf 3522833)) (node (node (lf 7896026202252887867526) (lf 125359358771296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953493677) (lf 6510338079) (lf 3424597)) (node (lf 53328528793625) (lf 125907571875973) (lf 136904835915945) (lf 16644177936))) (node (node (node (lf 40133852209157) (lf 15302156388) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957412) (lf 1712209) (lf 25502392428)) (node (node (lf 29139004465171) (lf 15436611648) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 16711950549) (lf 3522845)) (node (node (lf 10404224882845128286226) (lf 2031846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564735) (lf 1585320401457348688) (lf 3539297)) (node (lf 106113677910173) (lf 127008023109831) (lf 1925347) (lf 15436283928)))) (node (node (node (node (lf 1597587) (lf 10469859356) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 12175328519692063703106) (lf 7449731119)) (node (node (lf 7379454317793767399558) (lf 14362673192) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1450157) (lf 132505178579145) (lf 141303956250849)) (node (node (lf 117110136316053) (lf 2031811) (lf 117110136316053) (lf 117110136316053)) (lf 169328347742228) (lf 68725987057749) (lf 3350935)) (node (lf 10537361549) (lf 175926223028256) (lf 130307497681093) (lf 3375485))) (node (node (node (lf 13221666949) (lf 125354929586206) (lf 13221666949) (lf 13221666949)) (lf 125905424130181) (lf 6241755205) (lf 13577312605488510795824)) (node (node (lf 96217938911367) (lf 123157382692916) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 8043744303020015894674) (lf 3318163)) (node (node (lf 100615985504407) (lf 15772319828) (lf 100615985504407) (lf 100615985504407)) (lf 2056379) (lf 139103053717709) (lf 3457353)) (node (lf 105014031999119) (lf 1859779) (lf 62129454227529) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 1597475) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 6375989319) (lf 1859795)) (node (node (lf 1812127763) (lf 1884342) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 122609976533143) (lf 3293463)) (node (node (lf 1261025489527685140) (lf 131956428636256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16980123821) (lf 123710025195679) (lf 3359067)) (node (lf 18143888220177) (lf 125908377182341) (lf 132506789388457) (lf 10939990040))) (node (node (node (lf 40134926082057) (lf 1925155) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915941000) (lf 62128917192783) (lf 141304224768237)) (node (node (lf 46731190542357) (lf 16644571200) (lf 46731190542357) (lf 46731190542357)) (lf 106114751733905) (lf 16711950489) (lf 3326247)) (node (node (lf 120407194837147) (lf 2031723) (lf 120407194837147) (lf 120407194837147)) (lf 4362592303) (lf 1585320401457250336) (lf 3506533)) (node (lf 123705863954577) (lf 8486430125394151096454) (lf 62129722662989) (lf 16644243480))))) (node (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 123705863938193) (lf 44535120437257) (lf 132507057823949)) (node (node (lf 92919001325703) (lf 2031651) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 62128917192777) (lf 17249050861)) (node (node (lf 46732801187861) (lf 1753155) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 1558297154291458074) (lf 3522857)) (node (node (lf 837756402579759250) (lf 138554572243056) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3285391))) (node (node (node (lf 2483101701) (lf 10603487262) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 1695939) (lf 131407143362735)) (node (node (lf 95117487743109) (lf 15771959336) (lf 95117487743109) (lf 95117487743109)) (lf 1417357) (lf 123709085524113) (lf 1157563659344281792)) (node (node (lf 7822122132367603810436) (lf 15436677192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 100617327796375) (lf 68725718556749) (lf 3506497)) (node (lf 8117288054694580748428) (lf 17248559295) (lf 1062975421309026468) (lf 3506557))) (node (node (node (lf 4764803079) (lf 16644292638) (lf 4764803079) (lf 4764803079)) (lf 8412526040113757855906) (lf 14027432077) (lf 141303419363505)) (node (node (lf 44533509398541) (lf 131953475846196) (lf 44533509398541) (lf 44533509398541)) (lf 16040583343) (lf 186923151433748) (lf 3482023)) (node (node (lf 118208171532435) (lf 15302574180) (lf 118208171532435) (lf 118208171532435)) (lf 16845856923) (lf 9298167940976811344028) (lf 3244363)) (node (lf 8191210140627843104910) (lf 46734143692805) (lf 132506789404901) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (lf 57727649128457) (lf 14966972615) (lf 17181909224)) (node (node (lf 14161207443) (lf 16912924796) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 14430150809) (lf 3490073)) (node (node (lf 10805780631) (lf 15772450916) (lf 10805780631) (lf 10805780631)) (lf 16979959965) (lf 122609976598687) (lf 3318163)) (node (lf 53330676293661) (lf 1630279) (lf 136904835670185) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 12101532530700077023240) (lf 132507057627309)) (node (node (lf 110510650499205) (lf 98967321215016) (lf 110510650499205) (lf 110510650499205)) (lf 1053944579064430754) (lf 101553901283135817486237712) (lf 210014103650366)) (node (node (lf 99516071190675) (lf 15302418532) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 9224371956933029675162) (lf 3244337)) (node (lf 1286173) (lf 105015911309471) (lf 59930430971941) (lf 3457393))) (node (node (node (lf 9463472261) (lf 12215107614) (lf 9463472261) (lf 9463472261)) (lf 55528894341157) (lf 1925339) (lf 1974385)) (node (node (lf 95118293049477) (lf 12215287860) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 8855378520966094717072) (lf 3162371)) (node (node (lf 1237015) (lf 16644636744) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 123709890977949) (lf 3227973)) (node (lf 34636696870935) (lf 1153027620231053472) (lf 131407143297191) (lf 3408255))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 1324083581831888902) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 7674566190327676371080) (lf 1491011) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 14832804037) (lf 3178765)) (node (node (lf 118209782210711) (lf 16107880560) (lf 118209782210711) (lf 118209782210711)) (lf 12550840477) (lf 53332690034719) (lf 3178833)) (node (lf 18144022470681) (lf 97926681115943859833552900) (lf 136905372803303) (lf 15436218384))) (node (node (node (lf 40134925950983) (lf 15033172003) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 14966972559) (lf 1135045110511911098)) (node (node (lf 15944596496403) (lf 14362869824) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849681) (lf 16711868617) (lf 3391773)) (node (node (lf 1269787) (lf 1884267) (lf 1269787) (lf 1269787)) (lf 1135012671697289372) (lf 53332690051153) (lf 3473761)) (node (lf 53330676293649) (lf 127008023060679) (lf 909419) (lf 14362542104)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 303139) (lf 13490495625) (lf 9298226494919463764140)) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 132506252353743) (lf 141304224686305)) (node (node (lf 86321931657349) (lf 16107044931) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 53332555816989) (lf 3473717)) (node (lf 10478164982626875818004) (lf 1581121) (lf 1603338648727093284) (lf 3449251))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (lf 125905692598437) (lf 6241787981) (lf 62129722499121)) (node (node (lf 87420906365063) (lf 109963242962996) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 14698602707) (lf 3252619)) (node (node (lf 87421443301523) (lf 125358553464916) (lf 87421443301523) (lf 87421443301523)) (lf 1564859) (lf 139103322218701) (lf 3342663)) (node (lf 105014166282391) (lf 1614019) (lf 1071984270166769830) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 5436465223) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 1753270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 14967038151) (lf 3277077)) (node (node (lf 1253401) (lf 15436873824) (lf 1253401) (lf 1253401)) (lf 12953493661) (lf 6375989279) (lf 3473749)) (node (lf 35736342749201) (lf 125908377247941) (lf 128108608430249) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 1884195) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 53331750412361) (lf 25502392412)) (node (node (lf 46732801122323) (lf 12885778496) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 16711852233) (lf 3359007)) (node (node (lf 10404369013426366930962) (lf 16913318012) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3391845)) (node (lf 123705863954589) (lf 118211393151111) (lf 2056427) (lf 10201423896)))) (node (node (node (node (lf 873787397950718084) (lf 15771861020) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466531) (lf 1695949) (lf 13503521126143666798638)) (node (node (lf 7379454317793767399556) (lf 123156577386536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 15906250925) (lf 114912724066449) (lf 141303956250817)) (node (node (lf 99516339626117) (lf 116561655005256) (lf 99516339626117) (lf 99516339626117)) (lf 169328347742228) (lf 53332555767837) (lf 3375425)) (node (lf 88521223348365) (lf 1441187619047604256) (lf 130307497435301) (lf 3391869))) (node (node (node (lf 13221798021) (lf 15436333086) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 5167947789) (lf 13577312605488242360368)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 1744981) (lf 3326211)) (node (node (lf 118208171548823) (lf 131955623329876) (lf 118208171548823) (lf 118208171548823)) (lf 12819325107) (lf 121510330736797) (lf 3490121)) (node (lf 122608365592719) (lf 1613893) (lf 62129454227497) (lf 12214992912))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 7449731143) (lf 1859763)) (node (node (lf 10134659219) (lf 1491051) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 999917328870719638) (lf 3375385)) (node (node (lf 1261021641035644936) (lf 16644833376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16980123805) (lf 123710025162959) (lf 3178845)) (node (lf 35736342732825) (lf 8412670172896167502018) (lf 136904835899561) (lf 92369177608216))) (node (node (node (lf 79791760605864921497911300) (lf 1335403) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 483373) (lf 53331750412305) (lf 17249050875)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 16711753881) (lf 3408169)) (node (node (lf 102814874558611) (lf 2031851) (lf 102814874558611) (lf 102814874558611)) (lf 4362592287) (lf 1585320401323032608) (lf 3539301)) (node (lf 123708011454623) (lf 1646665) (lf 68726792429645) (lf 138548666662936))))) (node (node (node (node (node (lf 286739) (lf 98966515908636) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 12101532530700077023300) (lf 132507057823917)) (node (node (lf 110512261111943) (lf 2031779) (lf 110512261111943) (lf 110512261111943)) (lf 1433763) (lf 53331750363153) (lf 17249050845)) (node (node (lf 46732801122309) (lf 1753283) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 16846135515) (lf 3244331)) (node (node (lf 981886983952629915) (lf 16913465468) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691372719) (lf 15504023779) (lf 3309935))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 1794255) (lf 1080995317913796814)) (node (node (lf 112709673787525) (lf 131952670539816) (lf 112709673787525) (lf 112709673787525)) (lf 1941677) (lf 132505178546321) (lf 1157563659344150720)) (node (node (lf 7822230220957885309074) (lf 13422649416) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642742935) (lf 68725718556701) (lf 3522881)) (node (lf 1302559) (lf 141300197744817) (lf 1062977070777794724) (lf 3539325))) (node (node (node (lf 1543626759) (lf 138549069316126) (lf 1543626759) (lf 1543626759)) (lf 8412490009117514285188) (lf 14832738501) (lf 132507057856721)) (node (node (lf 44533509398537) (lf 16644472884) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 186922681532436) (lf 3514795)) (node (node (lf 118209782145171) (lf 1884374) (lf 118209782145171) (lf 118209782145171)) (lf 12953542837) (lf 9298167940976811278492) (lf 3260747)) (node (lf 8191210140627843072142) (lf 55530236715013) (lf 136904835916005) (lf 14362476560))) (node (node (node (lf 13745036271623) (lf 14228414548) (lf 13745036271623) (lf 13745036271623)) (lf 10920688686960707141640) (lf 16040714439) (lf 16980599003)) (node (node (lf 12013756563) (lf 13087801408) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 15101255881) (lf 3522841)) (node (node (lf 10268893321) (lf 131956697071716) (lf 10268893321) (lf 10268893321)) (lf 864793395117523100) (lf 1008928926708973774) (lf 3375457)) (node (lf 35736342700049) (lf 1468216364241534982) (lf 9150666052579047833768) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 12101532530700077006856) (lf 139104127590605)) (node (node (lf 92919001325701) (lf 12215189544) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 101553901350691461298487312) (lf 141304224751857)) (node (node (lf 99516339626131) (lf 1884227) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 1810525) (lf 3375413)) (node (lf 51129237069845) (lf 105015642808479) (lf 59930162274341) (lf 3482023))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 55528894275589) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 112710479093893) (lf 105565196386356) (lf 112710479093893) (lf 112710479093893)) (lf 4228259887) (lf 14430150867) (lf 3187075)) (node (node (lf 17044108140563) (lf 138551887888456) (lf 17044108140563) (lf 17044108140563)) (lf 104465886920854) (lf 139103053766869) (lf 3211591)) (node (lf 86441664369572614550798358) (lf 1597507) (lf 1071984270166999238) (lf 3539327))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 15906480269) (lf 9445818464107209818288)) (node (node (lf 7674638247921714299016) (lf 1597622) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 990909030104334484) (lf 3293453)) (node (node (lf 118209782145159) (lf 2031830) (lf 118209782145159) (lf 118209782145159)) (lf 16980074677) (lf 6510338127) (lf 3293521)) (node (lf 53328528793629) (lf 125907840344261) (lf 132506789404841) (lf 9664552976))) (node (node (node (lf 13745036271621) (lf 15033720928) (lf 13745036271621) (lf 13745036271621)) (lf 10920940892388331913224) (lf 16040714383) (lf 2072701)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14430052505) (lf 3440925)) (node (node (lf 32437673631771) (lf 1925350) (lf 32437673631771) (lf 32437673631771)) (lf 1135009372759752860) (lf 53332690051105) (lf 3490145)) (node (lf 88521357631641) (lf 118210990497927) (lf 1941739) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 125354795368476) (lf 1597575) (lf 1597575)) (lf 319523) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 7379382255801213173892) (lf 109962437656616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3020201997) (lf 123709085573265) (lf 141304224686273)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 20669964324) (lf 68725718605909) (lf 3506485)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 13134568226422339960868) (lf 3187075))) (node (node (node (lf 13221601413) (lf 14362591262) (lf 13221601413) (lf 13221601413)) (lf 99517145063557) (lf 7315529805) (lf 13577312605488510992464)) (node (node (lf 96217938927759) (lf 116560312827956) (lf 96217938927759) (lf 96217938927759)) (lf 12819243183) (lf 14430134419) (lf 3260675)) (node (node (lf 100615582834835) (lf 15436775508) (lf 100615582834835) (lf 100615582834835)) (lf 1532083) (lf 123709890863261) (lf 3408201)) (node (lf 105014166282383) (lf 1630403) (lf 1071983720075411622) (lf 10939924496))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 6376005711) (lf 2056403)) (node (node (lf 1204243) (lf 15033876576) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 14967038103) (lf 3227927)) (node (node (lf 10330320810210796666888) (lf 15033262176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16980123829) (lf 12913153249393756454942) (lf 3490133)) (node (lf 53328528793617) (lf 117111747289221) (lf 136905372803301) (lf 86871619387416))) (node (node (node (lf 40133852274697) (lf 1884323) (lf 40133852274697) (lf 40133852274697)) (lf 1044928033423917192) (lf 62127843434569) (lf 208915598770268)) (node (node (lf 15944596496389) (lf 15772155968) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 16711852185) (lf 3211559)) (node (node (lf 87421711769747) (lf 16107044971) (lf 87421711769747) (lf 87421711769747)) (lf 4362592315) (lf 1585320401457348640) (lf 3424613)) (node (lf 88521357598865) (lf 127008023044231) (lf 1941613) (lf 15771828248)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 1679555) (lf 132507192058063)) (node (node (lf 15944059559941) (lf 125355600674856) (lf 15944059559941) (lf 15944059559941)) (lf 1417381) (lf 132506252353741) (lf 141303956119745)) (node (node (lf 117108525670533) (lf 14362935368) (lf 117108525670533) (lf 117108525670533)) (lf 169328347742228) (lf 68725987057741) (lf 3408193)) (node (lf 10805813397) (lf 1441187619047604256) (lf 1062977070778040516) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 10604077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 7315628109) (lf 13577312604388730732592)) (node (node (lf 927837191354310790) (lf 15436513332) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 51132995510293) (lf 3350935)) (node (node (lf 100615582834823) (lf 16644735060) (lf 100615582834823) (lf 100615582834823)) (lf 12819325083) (lf 139103053717661) (lf 3539273)) (node (lf 7010483411371519295630) (lf 46734412161093) (lf 57731139051561) (lf 105562780467216))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 14027448519) (lf 1728691)) (node (node (lf 12013707411) (lf 1925302) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 15101255893) (lf 3408153)) (node (node (lf 1261025489527685128) (lf 138553498501216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148121757) (lf 123710025162911) (lf 3277149)) (node (lf 53328528777241) (lf 7822338331541218279556) (lf 136905372803273) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 1925283) (lf 84122371432583) (lf 84122371432583)) (lf 483375) (lf 53331750395977) (lf 139105067180253)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 132503030800529) (lf 1008923978503880856) (lf 3424553)) (node (node (lf 120407060603027) (lf 16912449643) (lf 120407060603027) (lf 120407060603027)) (lf 4228341791) (lf 15101321437) (lf 3228009)) (node (lf 88521223381137) (lf 44535120453701) (lf 68726792429613) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b844c4c7950ed5 0xcaa4c6c5771317 0x1e84338498f860e 0x165c3bb89918d86) (w 0x17e41e185bb1327 0x265e2ea8416932b 0xc624ccc79f0ee9 0x1e7c3ce499b8202)) (q (w 0x19c44cfc769133b 0x2f24d1c5771343 0x19742d849a5858e 0x43408c801c934f) (w 0x26ae3d587a89353 0x26b60ee80fb02ad 0xc624d7c99d0f11 0xc340c449b181f2))) (q (q (w 0x180c45e49b3861e 0x23ba4dac8c51192 0x23f24dbc6930d22 0x26de4db895f0d3e) (w 0xe161c2838b0519 0x1bba376c79f0dd9 0x1c7a4dcc7130f2a 0x1e643a149bb8f3e)) (q (w 0x1ea43d58766937b 0x1e5438949bf8af6 0x270e3cf87509383 0x26e418e49c58ed2) (w 0x9542d949b9832e 0x27261f685b2938f 0x1c944e5c7710edd 0xe744e7c57b139b)))) (q (q (q (w 0x274e4dd871093a3 0x15f24eac7950ea5 0x275e3a886c10ed2 0x18a4ecc9cf0741) (w 0x1eac38e49db84ae 0x277e118828c93bb 0x7024f0c2ef0519 0xdcc1cf49e383de)) (q (w 0x1aee35d86da93cb 0x1d2236dc6c70de1 0xa0420d87090eca 0x279e129832c8de3) (w 0x1c2a4f4c1130039 0x131a385c2810d7e 0x1b5a4f5c6c10ea2 0xa6414646d78f26))) (q (q (w 0x27be3cf871093db 0x246e443891b0039 0x1d5c4f8c7710e2d 0x13bc27e894e93e7) (w 0x24b4278891e93eb 0x9542da49f793ea 0x27ee127832e93f3 0xe823d4c9dd0f51)) (q (w 0x275c26549dd93a6 0x1d5e3b8875693fb 0x27fe10c821b04ed 0x1432500c65f0659) (w 0x1c241404a038cce 0x209c418801c8e13 0x87419688529063 0xfac48f4a058436))))) (q (q (q (q (w 0xa241894a0787e6 0x282e4e087a09413 0x148c506c6750632 0x1e543d04a0f81f2) (w 0xc7c50586749423 0x27a609189e89417 0x8a416d89dd063d 0x284e291867493bb)) (q (w 0xc5a50ac5a11269 0x1c4e3d086c30e26 0x24d434e85f91279 0x19d4339851b11d6) (w 0x28661148316942f 0x1e8436187770b25 0x286e2d087f08b27 0x1f8250ec5f70bf2))) (q (q (w 0x28863ee8a1f84aa 0xe6c511c9bb0f39 0x1c443cf86fc944b 0x1bfc3ca8720944f) (w 0x28ae22486129453 0x6fc23285090acd 0xf442d14567838e 0x28b6335866087a3)) (q (w 0x1f5a517c3ed0fd9 0x72c1d04a3183b2 0xdf41cf4a33838e 0x28ce51987d703b2) (w 0x88411485f71435 0x1bfc3c682690c7e 0x1c8439186c30d8a 0x28d63ca87389437)))) (q (q (q (w 0x28e62068a378ed6 0x1e43d84a3b8af6 0x28fe3c986b2947b 0x1fc2520c0090e0e) (w 0x17e41de8a438b3e 0x1ce433884070bee 0x291636086c30f3a 0x167c2d182a30c25)) (q (w 0xa74151827a948f 0x19b43304a498c26 0x29361b0828c9497 0x2932527c7950dfd) (w 0x28fc3a24a4d869e 0x19b251fc41b0012 0xc3c330832b0682 0x294e27187ec94a3))) (q (q (w 0x19d252ac9a10ae5 0x29663608a578f3a 0x15f452dc99f0ce9 0x277e4ef832094bb) (w 0x1d1252fc3db148d 0xc1c1904a618f26 0xf0c2fb8a4294c7 0x1e7c39b4a43877a)) (q (w 0x286c5194a658ea2 0xc8c19283070fbe 0x28843f082db0496 0x1f8c24285ab0b52) (w 0x198434787f90d26 0xfcc21784b50cce 0x16ac3f683b70fee 0x5ec299850c9437)))))) (q (q (q (q (q (w 0x286c2e08a209467 0xa3250dc68f0ff2 0x290c31f4a218612 0x1f742e082db080e) (w 0x1b1439c878d143e 0xf943b5876d0d86 0x12143f185ab0b52 0x183c2cf4a438ff2)) (q (w 0xef41e187f114cf 0x29ae30785a094d3 0x29b618886690cc1 0xf6411a801d051a) (w 0x29be307859f0b42 0x1ec43ea80ab0199 0x72c0f681e500ca 0x71a538c39f04da))) (q (q (w 0x1f5c2bd814d0396 0x29c41b9837d0d16 0x1e2c381863d0fc2 0x1b0c36387210ed6) (w 0xb6c20387390e7a 0x29a450f87dd0b82 0x16a412583e51436 0x1fb452987eb0b56)) (q (w 0x1fe424286930fc6 0x9643f04a1b8d1e 0xd441b2828d14e3 0x1d44260851d0faa) (w 0x16ec20387370d82 0x110c534859f0fe2 0xf9450d84ab0882 0x16ac2d4821b0ad6)))) (q (q (q (w 0xff452987eb0fee 0x1fe424287ed07e6 0xd941464a1b8d1e 0x29a63ea835186a2) (w 0x14740f28a430af9 0x29a43fc84850fc6 0x1fdc10d8a1b057e 0x1a3c3498a530fd6)) (q (w 0x86c15f83509437 0x29a611485949487 0x71c0e0833f0721 0xe4635f86bc867f) (w 0x28aa35ec30b01d1 0x9ec2d1829d0c92 0x198235fc2390b42 0x1d442604a2b8676))) (q (q (w 0xa7c1464a738d82 0xc1c4c78321071a 0x29de186866094eb 0x10bc14684b50cd6) (w 0x1fc42cf86050c0e 0x13043fb83bd0786 0x19d43d086c30ea6 0x18410d83b704be)) (q (w 0x1fb41f985ab0b52 0x287c52987eb0a36 0x19ae5388a1b0ffa 0x28742fc823f0fe1) (w 0x1fc411f85a2943b 0x1cdc20383bd0786 0x2874338879d0d82 0xc3c186801d051a))))) (q (q (q (q (w 0x28763fb83e5076e 0x15cc3b48a450ed5 0xcac1c487d70aa6 0xf9435484d9143a) (w 0x12143fe851b0ad6 0x1704538825f0ff2 0x18410d866b0ff2 0x1fac3f685ab0b52)) (q (w 0x286c50f87dd14a6 0x16f411482688cd7 0x2876186828c9437 0x13543358a2f0fd1) (w 0x199c330466b8fda 0x147408284c4943f 0x19c44cf857c945f 0x294e2d48664948b))) (q (q (w 0x1d4c260466b8cd6 0x19d4538c7a10d86 0x8a42df859494f3 0x29f61e18a7094f7) (w 0x29fe47883c311d1 0x2382540c9c50aed 0x19d2541c8d90bf2 0x274c1cd4a25944a)) (q (w 0x15f2542c31913a7 0x296c2bb4a87890a 0x2a2e51186729513 0x1c0c546c7710e79) (w 0x9b4548c40d151f 0x2a4e16d85c1090a 0x1b9a54ac25511a5 0x2a5e0b086e78d92)))) (q (q (q (w 0xe1254aca951131 0x2a660f983ad06b2 0x15ea54dc12d02bd 0x2fc0694a9d8916) (w 0x16fc548826a817f 0x2a7e1e184c09523 0x1e82550c0fb100d 0x19c42618aa393aa)) (q (w 0x16842d185f7077a 0x1e943ab84c4954b 0x22554c675154f 0x1022359c6b50d66) (w 0x251235ac4c314ca 0x2aae2fb85f90b3e 0xc6a556c56b09fd 0x26340b04aaf8e22))) (q (q (w 0x2ac603d8a92931b 0x2ace44f88f112ce 0x1cda55ac5bf0815 0x16fc2058ab794e6) (w 0xa143364ab980f6 0x2af60bc81c29577 0x24aa555caab1299 0x20da55fc9230bf2)) (q (w 0x11041ef4ac18aa6 0x2b0e2d0864d007a 0x10bc516c4b51459 0x17bc3038605051a) (w 0x2b0e561859e958b 0x19d255ac07b1569 0xf0c45e4ac78f42 0x4045064ac9916a))))))) (q (q (q (q (q (q (w 0x11cc2fb864c9597 0x2342566c57d0ce2 0x1c7a567c8d90786 0x146c1cf8ad194b2) (w 0x1e743b78acc95a7 0x1c7c39286c10d8e 0x1ec4074acd8a36 0x2b341cd4ad5900a)) (q (w 0x1aa40f58ad30592 0x2b362b5866f072a 0x86c12c8a1d0655 0x1014135888e95a7) (w 0x22b446882390806 0x1bf43b4857d15a6 0x884338879d0d82 0x168c2f785f709b2))) (q (q (w 0x16a4125859f0c0e 0xef428d83ed0b56 0x2b3c26c898e8807 0x2b341b984031592) (w 0xfb42d685a91596 0xe5435481eb0a36 0x227a201c56b0cde 0x2b3c12a88970786)) (q (w 0x2b4c1918ac4880b 0x17bc303821b04b2 0x10842118a50958b 0x168401e801d07be) (w 0x2b365628a518b3e 0x19824c4c9890dfd 0x2b4c1868ad78682 0x2b6612c821b051a)))) (q (q (q (w 0x29e2382c6c90e09 0x2232201c51b0806 0x19aa56dc5910b7e 0x22f2201ca530806) (w 0x130c08088b515b6 0x1e8436187530eee 0x1a744624adb8ce2 0x2b7645e88af0bf2)) (q (w 0x2b7e4958a7b114d 0x1a744748a7b1121 0x259a56fc5f915be 0x1ec34e840b0b82) (w 0x2b7c44f892311e2 0x1b0436287370ef2 0x40426587510eaa 0x294256dcadb15ba))) (q (q (w 0x2b7e1db84d909a2 0x227c34e85f9114d 0x2b7c56d4ae19122 0x1b0c3d086710bee) (w 0x86c1f284c10ea6 0x19bc2d585a900c2 0x2b6e12a84bd07da 0x2b8e36087510989)) (q (w 0x12142e0840d0e6e 0x146c2fc892300f6 0x259c1e1892a95cb 0x17042064ae595ca) (w 0x2ba603d8ae7890a 0x2b94553caa70ce1 0x10140808a7f0d3a 0x2b62572c51b1592))))) (q (q (q (q (w 0x17bc15184d909a2 0xef4572859f0b46 0x16ac2d483e515b6 0x131256dc51b07da) (w 0x2bae4568ae58202 0x2baa576c1790519 0x19c43d086c30ea6 0x2bae28d859f0bee)) (q (w 0x352364c6c90e31 0x112c3de888f05f6 0x7a4032807b0882 0x27f435a83df0396) (w 0x23845528485007a 0x22b4468869d0202 0xedc57583bd1196 0x1ad628d84bd07ca))) (q (q (w 0x1a743a98a831321 0xa0238cc8cb098a 0x40438c49919482 0x1cdc2034a418a36) (w 0x1e742dd84850d82 0x2b2434e8671118a 0x22d445e88af15ba 0xf9456d86b51482)) (q (w 0x146c1f685ab0b52 0x1ad62018a530cd6 0xf9403d8ae711c1 0x1b0c39c888f0d3a) (w 0x263a520c51b158e 0x11241ef4a83874a 0x1afc2d085a30066 0x2b7c12f4aa58472)))) (q (q (q (w 0x1084330866d0512 0x741ef84b70616 0xedc2cf85a1007a 0x33a563c0610436) (w 0x97c3df82bf056a 0xcc01b8a631482 0xf7c239848701d6 0x167422484090986)) (q (w 0x86c1f283b7077a 0x1ec13184bd00c2 0x1d4c3ce86c10e6e 0x17dc33887a10d86) (w 0x1a744654a418a36 0xa243368421148e 0x2b6e337821b04be 0x198456d814715b1))) (q (q (w 0x90400e84b70616 0x2b6e10d85a3047a 0x1a744748a411121 0x298c12f82830c26) (w 0x167422484c301d6 0x1b0c3a98adb077a 0x17dc55286710f42 0x18410d83b70bde)) (q (w 0x12f433585ab0b52 0x294c28d866f07da 0x2b1a2cec6b50806 0xf411c83df0846) (w 0x1ad42ce859f0b42 0x12f42d585a9076e 0x15f22cec66f07da 0x4045574a41946e)))))) (q (q (q (q (q (w 0x22bc54988c4958f 0xef42d14a9380f6 0x2b1c261822115b7 0x101a563c1010ea2) (w 0x1c1c1404add890a 0x1c1e12a88ca8503 0x1cdc3838ab51121 0x23a426587510d82)) (q (w 0xf9434e88f114fe 0x259a265c51b07da 0x2b9c20587078b7e 0xf0c4b34aeb80f6) (w 0x2afc03d8aeb15ce 0x1cdc3d0867115c2 0x1d443a986c10d86 0x1d1420d47538a36))) (q (q (w 0x146c3a984c48e8b 0x2b861a3828c8ea7 0x132c3a982550e31 0xfb433583e50806) (w 0x132e2ce8a530a36 0x101c338899d0e6d 0x16ec24285f90786 0x146c40b881f101e)) (q (w 0x15ac1f286a906aa 0x2ae444847198cde 0x29fc478851b07ca 0xa323a9c69d11d2) (w 0x94455cc35f069a 0x23dc405875315df 0x100c35a87190d3a 0x167452983ed0436)))) (q (q (q (w 0x100e33584cb01f6 0x132e47b8ab91015 0x17d432c833b13bd 0x1ad63c7878c8b3b) (w 0x15f431f87198eda 0x15f451b84068ea7 0x1e3624283c30b76 0x16ec20349df913e)) (q (w 0x5ec2864af18786 0x2bd6032816095e7 0x7414684b714d9 0x27f2536c23b046a) (w 0x266439b4af78a3a 0x286e16d8a1a95f3 0x225c49588b51246 0x1cfc382826a95f7))) (q (q (w 0x2bae57585bf15fb 0x1ec2e08afd15cd 0x2bf6474889111f2 0x1b7c57fc6c1155d) (w 0x404581c1611603 0x33a549c07b1526 0xf4220844b0132 0x277e4ef8896960b)) (q (w 0x2342583c0fb101d 0x2c2649482a315b2 0x40418d8a2715f5 0xc1c00e88b5047e) (w 0x86c4688ad9061e 0x23a449482210496 0x2c140db80d4944f 0x1f0c491859f0882))))) (q (q (q (q (w 0x9a403280750b7a 0x1c8436186ff04ce 0xa841b98393073e 0x96456c832b0532) (w 0xb6c49482210496 0x10bc46888e9112e 0x289c33086670cd2 0x24a447481eb1612)) (q (w 0x2620dbc68f0d26 0x26ec5574a278062 0x223c14f8ad89377 0xf9457e8ab1114a) (w 0x1a3c34982210496 0x294c26c84d1036e 0x16ac33583ed07e6 0x6de1db80610b52))) (q (q (w 0x1ec55983c315d5 0x97c504866095d7 0x167c1208ad90cf6 0x86c006803d047e) (w 0x2a4e1108a929413 0xc2c33ec67d0cc1 0x2bac504801d1526 0x23e4453897903d6)) (q (w 0xf941db81b71256 0x16ac030824b0436 0x1a4c11083ed0cd6 0x134426c8a530d1e) (w 0x95447041b78b52 0x1b043ba85949413 0x23642dd8af10e6e 0x167a202c485080a)))) (q (q (q (w 0x29b421185ef07be 0x101620288d08eeb 0xf941db8a090eea 0x16ac2d480610436) (w 0x98c11083ed097a 0x23823bac25104aa 0x9543ba823b080a 0x294c34781b704c6)) (q (w 0x6de1f683e50442 0x1992202c1010635 0x282647087758d1e 0x1992536c5a904aa) (w 0x237c1464a938d26 0x23c2582c21b06c2 0x1214578840915b6 0xc245824adb91d2))) (q (q (w 0x290c19f4b058cfa 0x74c47b880b105e 0xcfe0e581eb03be 0x1b8c584c78f0e75) (w 0x2b6e0b08adb1617 0x14741de85a3102d 0x1214578857d0812 0x1cec37086c30ed6)) (q (w 0x2c3646886e30d8a 0x582550c1011541 0x722586caa1161a 0x19a43308343067a) (w 0x2c460738312961f 0x9ec03283511619 0xcdc3304b0d85e2 0xf94586828d0cd2)))))))) (q (q (q (q (q (q (q (w 0x9542d585a90436 0xd0c146433784a2 0x19ec308850d0cc2 0x29bc2d0842f0d06) (w 0xcfc19b87bc8cd3 0x16ac12a8251160a 0x58219bc25511be 0x40457887bd9616)) (q (w 0x234445688d900ee 0xcdc24588df0cd2 0x13642688b05067e 0x86c1f283b709aa) (w 0xfcc1f685ab00c2 0x16a4549825104aa 0xcfe53284c6866f 0x2bc4334ca370af5))) (q (q (w 0x121424587c294cb 0x29b40db833694df 0xcde2d486650cd6 0x29b64658ab1111d) (w 0xef436087510985 0x277c2be85a30ed2 0x2ac4402851d01f6 0xe7a4efc48503d6)) (q (w 0x9641a84b058e42 0x16ac1f689df1617 0x2ac410d88a50b52 0xf9453683e50496) (w 0x92c53649df8496 0x12ac06a4a6d87ca 0x29ac1ef8033006e 0xb243df8ab30b46)))) (q (q (q (w 0x9b40e581e90452 0xedc0808adb15fa 0x170431684bd0ad6 0x2b9c39e86c70e06) (w 0x29ae1f2889100f6 0x2b6e33284d10cf9 0x29b453588af060e 0x16ac2d4824b13be)) (q (w 0x6dc33583f307da 0x1dc3dc49df866e 0x1ef45734a6b80f6 0x2a4c4ef4a6d80f6) (w 0x262c2be49df8b52 0x18442d04afd82c2 0x2bfe57f86fc961b 0x248c57d8b138452))) (q (q (w 0x263c45a8b0d0202 0x2c3c4688259051a 0x24a4316824b0436 0x16ac268889711d2) (w 0x19ac19b8a93036e 0x2c3e4ef83ed0b52 0x248c38f879f158d 0x203c28e89dd0742)) (q (w 0x263c45a81011486 0x86c58782bf04be 0x7ac49485ab00c2 0x19ac54988e905b6) (w 0xfb44ef88970b52 0x5344684a43866e 0x97c1918ada961f 0x2b6e030821b057a))))) (q (q (q (q (w 0x2c3c56d84d51485 0xfb44ef85a90b56 0xef42634a43866e 0x2bec08085a315b7) (w 0x14744078363116a 0x1d4437f876f0aee 0x1c9436086c30d8e 0x154c1cf871f0e42)) (q (w 0xb6c521883306fa 0x225c54988e903d6 0x16a4125862d13be 0x6dc33583ed0b56) (w 0x1dd44954751866e 0x19f24efc3ed0b52 0x2bac11488c5060e 0x229c56c8b0d1566))) (q (q (w 0x1994349868f12f2 0x16ac2d4824b07ca 0x202a33ec4d109b2 0x2822521c1eb03be) (w 0xcdc3a889df0cfa 0x6de2d4866b036e 0x2219bc9c30dbd 0x2c0a33ec6af0d5a)) (q (w 0x86c56646ad8452 0x88453188c88d5f 0x58413580eb0202 0x1b1436386e30e06) (w 0x16fc55a873b0e7a 0x1344357896b0786 0x954455807b09b2 0xf941db81eb11ca)))) (q (q (q (w 0x16ac2d480610496 0xfb449783f3097a 0x1a7452946af930a 0x1abe4c286af11fa) (w 0x8a44b582a714a1 0xd4c46446c5897a 0x13642688ad90d8a 0x1cf4363870304d6)) (q (w 0x170403d8ae711fa 0x239412a88ab1562 0x6dc49789810d5e 0xf941db83ed0806) (w 0x16a4030824b0436 0x19820dbc66b0b56 0x1e3c380440381ca 0x2542357c6e309a3))) (q (q (w 0xcdc0ad46c5836e 0xcdc2624701898a 0x1d4610a84048e77 0x19ac4efc51b1595) (w 0x29461de8aaa9413 0x2fa555c1b711a9 0x2fe1c483a9074e 0xdcc05f839b11d9)) (q (w 0x4b403a898f0f8e 0x1b7c38f815b02c2 0x104c0ef83eb15c6 0x226c40984ff0822) (w 0x2aac12a82591572 0x12f4030821b0ad6 0x282445c894b0a36 0x19ac0db86c514a6)))))) (q (q (q (q (q (w 0x86c12c8ab8817f 0x2ace10d8ab89557 0x2b364098aab11a9 0x282445c80bf01f6) (w 0x1b140db866b1296 0x1a4c0db88ec817f 0x8a44a246c5817e 0x28260808ac7155e)) (q (w 0x2824360871f0741 0x16a412a889b05b6 0x1a3c4a681eb0b56 0x1e543704a0991aa) (w 0x56c557c7210dc3 0x2352575c39f158f 0x14744a588131616 0x1c7a504c21b1412))) (q (q (w 0xb6c1cf8afb95c6 0x9544c7889b06e6 0x1b1450488b903d6 0x2fc34781b7129a) (w 0x235433580fb0a3a 0x4b43804b0b836e 0x147436281eb1616 0x252c566866b01f6)) (q (w 0x2fc3628a091172 0x16a4332866b036e 0x6de27188ec817f 0xd9a362c4f507f1) (w 0x1cc0b04367854e 0x12143348ae69413 0x2c2e27a8930959b 0x2fc4694b0f87da)))) (q (q (q (w 0x235258bc255162b 0x95458b8b1989c6 0x2a461148a90962f 0x24c258dcb1911a5) (w 0x2264558891d07da 0x92c1f28b1504aa 0x1a4c475868f127a 0x2c5633580bf14a6)) (q (w 0x247a58ec5531069 0x23b44a6889b1562 0x29da558c4e309ea 0x2ac258fc28d0cf6) (w 0x1a3c349824b07ca 0x9543358a53162a 0x2c86242894c9563 0x2ac458c4b23923e))) (q (q (w 0x86c5264ab1962a 0x133c019801c962b 0xc8413d865f0616 0x8c64f482310536) (w 0x198411b84b30039 0x8c451089e90642 0x109c2148ab30a8e 0x138c27a83f9083a)) (q (w 0x16ac2d482510b3a 0xedc10d806113d2 0x8c4271889a8463 0x168a2a3cab10ad6) (w 0x96446a4a2187b6 0x2c9612c8b189567 0xe84593caaf02bd 0x2ca648f88ed00f6))))) (q (q (q (q (w 0x2ca2595c07b02bd 0x90430a864d0592 0x1aa4259812d003a 0xcd45218661131e) (w 0x2aac14683470676 0xfe420e842908be 0x199414f84e309ea 0x2c9412f830714c6)) (q (w 0xedc4f482310a8e 0x16a4030821b0ad6 0x2ac433585ab0b5a 0x263c1b98a248463) (w 0x24c4469894109b2 0x2504291866b03d6 0x151e55880bf0462 0x234a4f4c21b15dd))) (q (q (w 0x24ec2a388111556 0x234a2a3c0bf0462 0x2aae11880bf04b2 0x77c522c5231489) (w 0x27a449a88110bf2 0x12144a0893b154a 0x2a0c12f49e9923a 0x24c458784d913d2)) (q (w 0x16ac030821b076e 0x1a7449e85a90cd6 0x2ac4529854711d6 0x8c655580bf0462) (w 0x5822a3c2211429 0x17dc33949e981fa 0x9ac114893515be 0x1b1c469879d0e06)))) (q (q (q (w 0x170439b873d0d82 0x1ec4a083e515ce 0x2a4449a46c7923a 0xedc3268ac308e6) (w 0x9aa39ec91d07ca 0x24d250ac2290b7e 0x57c0968a15158a 0x1e7436086df0dfa)) (q (w 0x1ec12585f70ce6 0x28542a382669507 0xe8439086c30dfe 0x234c541873d0592) (w 0x24f434e88eb03d6 0x86c1db807b0d8e 0x16b42d480610496 0x8c445b866b0b56))) (q (q (w 0xfcc558894114a6 0x2fc49883ed123a 0x138c05fc0bf152a 0x1841db86c484cf) (w 0x1b1e13388d48a8f 0xc6239ec0a901a1 0x281a541c6c10e22 0xc62548c3f31642)) (q (w 0x3424f8c6e513e2 0x7414680ad05ea 0x159c0e2814302f2 0x204c41b87c70712) (w 0x2b6030821b076e 0x5e454ac3590519 0xe242b34aa5838a 0x74c0f480ac9557))))))) (q (q (q (q (q (q (w 0x117c23281cb03be 0xedc1fc842908d2 0x204a056c56b00c2 0x9641c4821b154a) (w 0xfe423484650852 0x1b7a552c061076e 0x148c0ad81950dda 0x5b40968aa501f2)) (q (w 0x15ac1c481c51556 0xedc1fc846508d2 0x154c334416d80c2 0x121444d883715d2) (w 0x19a64a683e5140e 0x5b40f98a0f1025 0x13d41fc80ad0cd2 0x1841db869d09c6))) (q (q (w 0x96412a80bf0cd6 0xbe406840ad8d8e 0x2b605688ec82db 0x2b2334ca590dbd) (w 0x2542056c0bf09c6 0x2fc55880ad09c6 0x138c5588950815b 0x2aec56c46ed817e)) (q (w 0x56a32bc6570bea 0x19b2507c12d13e2 0x20a2552c5f50676 0xc5a555c83300f6) (w 0x109c5524abb8442 0x99c05f8ab10a8e 0x8842d1894484cf 0x1c4437f8317142a)))) (q (q (q (w 0x1c7c39086c10d86 0x20dc03d837d0736 0x16a41258a071136 0x151e12a81eb0b56) (w 0x3e40b0807b123d 0x57c09681c68d83 0x1f1c409807b03e2 0xb643608547123e)) (q (w 0xfac1f9846908ca 0x1b7c363866b03d6 0x17dc339879d0f3e 0x1aa42d482c90c9a) (w 0x117c2b58ab1072a 0xdcc44d86ed0b5a 0xfcc0f5839b0742 0x1ec50a45478cd6))) (q (q (w 0x226c48f89450d83 0x1bfc33985f70b3e 0x1c843cf87950f3a 0x16a412585470e3e) (w 0x19ac1f583f30b56 0xc3c33045478dda 0x2a3c50a46c38966 0x226c4a2807b156a)) (q (w 0x1b0c00e83db140e 0x1b1c2a383bd04ce 0xedc1f2821b0496 0xfcc05f85ab00c2) (w 0x5dc07442678cd6 0x99c45c45478222 0x22e2133c3f30462 0xfcc1188267015a))))) (q (q (q (q (w 0x7cc4d940ad962e 0x95444842318392 0x2b452942679196 0xedc27186c4815b) (w 0x1b1654b87728cd7 0x18405f80ad0cd5 0x2fe4e6857c815b 0x2b4335c4f11171)) (q (w 0x1bb627888d48d8f 0xfe42148b1504b2 0x2b403084fd09e2 0x13c43638951076e) (w 0x13c405646c7815a 0x1c4604480cc8dff 0x2c7a3cec6ff12a1 0x342d08b0d0976))) (q (q (w 0xf761ee83df007a 0x344d9c4bb0cc1 0x18441468243061a 0x27362cf85a30cf6) (w 0x25145788a8f1435 0x226c4a68a9111da 0xf744e683e513ee 0x86c3ce868f0d26)) (q (w 0x109c20e8259062a 0x1bfc03083b707f2 0x92c36382550b56 0x1bfc49880ad0b52) (w 0x2b21eec5a90cca 0x13c41fc46c789fa 0x13dc36383dd0852 0xf760568061076e)))) (q (q (q (w 0x34c06584450955 0x1b1e2a9882c888b 0x23523cec09301a5 0x27421eec6ff07ba) (w 0x1a3c32849cd86fa 0x286e0828a0c940f 0xc5a552c1d91511 0x73c54449d393a6)) (q (w 0x2b0e2fc86709563 0x159c0bb83231365 0x159e1db81ef13c6 0x195c2b38a1b1025) (w 0x20dc1fc842708d2 0x1841db84f109fa 0x19bc056856b0b56 0x159e1ee851b097a))) (q (q (w 0x13c432bc4fd07f1 0xedc376856708ca 0x2b22b3c0ad00c2 0x13c449849b389ee) (w 0x2b42b38ac59366 0x292e1898a4a8acf 0xd161a283430cc1 0xd140e2833d15ad)) (q (w 0x4ec09a84bb1496 0xfe42138469106e 0x26cc27884fd02ca 0x16ac03083b70436) (w 0xc541ee866f015a 0x119432b433d8ace 0x119603083b709b6 0x10a4420813d0cad)))))) (q (q (q (q (q (w 0xedc2b38465067a 0x101a19ec0ad00c2 0x1e9439c867114a2 0x1dbc3b587710f2a) (w 0x253454885c10ae6 0x146c55288ed0d3a 0xfe4498891f1136 0x235412a84f709fa)) (q (w 0x16a403083b707ca 0x154c1ee80ad0b56 0xcf605684f1067a 0x119620d89bd0ec5) (w 0x2f21b4c33906d1 0xb641d040bd857e 0x1bfc19e88b889b7 0x159e1a98ae0867b))) (q (q (w 0x86c47688d504b2 0xcf427e83f90852 0x18437f83b7015a 0x195e14f836c8b57) (w 0x2aca3b1cac50159 0xbfc3ce476f8dfe 0x97c09d8a748f3b 0x20dc3e381f70f3a)) (q (w 0x15dc2be8553090e 0x204c3cf81e50ed2 0x146c10d89f714ae 0x1d8c3b78ab90d52) (w 0x117c23485ab072a 0x26a427e83f90852 0xedc10d86ff067a 0x19bc056856b00c2)))) (q (q (q (w 0xa141b840ad87ba 0x2b4529433d86d6 0x168c22485a0815b 0xdc656383a086d7) (w 0x286a1eec1dd0741 0x6040e445ab8a4e 0x58237fc38d0286 0x1ec2e0826d0d5e)) (q (w 0xfcc1f584fe8ec7 0x1e7603d826c8edf 0x540a8479f8b82 0x37409248418032) (w 0x26ce244840c9353 0x13124dec5271551 0x5c43784a1b8a4e 0xcdc0ac417182de))) (q (q (w 0x173434d86649497 0xa0c142839294a3 0x171c2c385b294a7 0x34005815094af) (w 0x210414f82469523 0x292c2634aa59522 0x1dda525c1cd01f6 0x28462cb86731422)) (q (w 0x131a554c33506d9 0x51c48d4ab38786 0x1ec03a87c2958b 0x2a561a48a9495af) (w 0x2b7e02f80610659 0x16c2570c4670c51 0x1e543c54ae78b0e 0xeb41c38a9495df))))) (q (q (q (q (w 0x2c3c1758a94961f 0x1dde3ca8776962f 0x19ca3cac1411409 0xf942db4b1f8bf2) (w 0xf0c2fc8a109643 0xa3417a8b0e9423 0x1de63c78778964b 0x195e19083350cad)) (q (w 0x18fc39ccaef0e71 0x9641944aef881e 0x27b615b89ec9653 0x26be33889af0c7d) (w 0x19c2596c0330b45 0x12242074b2f9546 0xe461c880089663 0x103a14ec29d0b49))) (q (q (w 0xbac2b34b3380f2 0x2cde5948566966b 0x159a59cc25d0659 0x2cf61d68b3b870e) (w 0x34a59fc0b7038d 0xcd41c94b41816a 0xdb6144836c9687 0xca25a2c2410641)) (q (w 0xaf41964b478582 0x2d0c5a4c307131e 0xa7c1904b43931e 0xb6c16c87d09697) (w 0x2d362fc8a8a8fa3 0x71a393c7290e4d 0xafe1c7832f057e 0x3525a7c2b5065d)))) (q (q (q (w 0xa641814b518952 0x2d2453a8b4296a7 0x14c02c80ca96ab 0x7f41c283ac96af) (w 0x4c005812496b3 0x2d7602e832896b7 0x2d7e1ad834b0519 0xdbe141828906dd)) (q (w 0xeb25b0c5870b5d 0x23e25a7c387169e 0x1cb23dfc7bf05ba 0x29861e5841b14c2) (w 0x169259acb351679 0x25aa59ec6890caa 0x91a5b1c92f0786 0x26925b2c0350542))) (q (q (w 0x16405e49a588de 0x2f610c8b6480b3 0x19b2189c21d0625 0x17c4315466d8bea) (w 0x189e2f886268c57 0x16221fdc3b707f5 0xedc1fc45898776 0x12ee1dc84ba87f3)) (q (w 0xf7a1f1c3b507c5 0xed41f043df876a 0x97e10d825e87c3 0x18a2130c21b04c1) (w 0x17bc30946298be2 0x18562f786148c27 0x90a123c219048d 0x86412442438432))))))))) (q (q (q (q (q (q (q (q (w 0x91610c82448493 0x27b21a1c3431621 0x17c457049ed8432 0x18062f5860095c3) (w 0xf32126c2170499 0xec41e543cd8762 0xf9e1d983e68797 0x132a30ec5ed0c39)) (q (w 0x17bc52444cb90ae 0x28462dd8a109493 0x29d2558c5231561 0x80c5924a759692) (w 0x1ae635c80089623 0x22358c6b10011 0x1d0420d40098d6e 0x1d063a1841a8d6f))) (q (q (w 0x106a3a1c7470835 0x1d2c20d47478e92 0x14163ad85048837 0x141237ac7ab0de9) (w 0x1e3c36845058f56 0x1b963b886e48da3 0x1b4a379c7290de5 0x1e5c35b46d38e52)) (q (w 0x1ac63cc86b08d6f 0x1be2394c7990e81 0x1e4c39646f98f26 0x1cc63c987308e5b) (w 0x223a0c7930efd 0x1e143a140098f0a 0x1b2e3b286ca8e87 0x1ba2367c7650d9d)))) (q (q (q (w 0x1d9439946e98eca 0x1d263b2874e8e67 0x1ae23a5c7650ec1 0x1d943a346b98eca) (w 0x1bae38d86ea8e8f 0x7237dc71b0df5 0xee400e4425884a 0xed61da801c8773)) (q (w 0x7238dc85b0039 0xebc00e474f9226 0xede1db801c875f 0x721ddc3bb0039) (w 0x10ac00e441f883e 0x1d6e44a801c8857 0x723b0c90d0039 0x240c00e47659202))) (q (q (w 0x1dfe473801c8ee3 0x723c2c9170039 0x233c00e478f920e 0x1e5e488801c8f27) (w 0x723ccc7e70039 0x22cc00e47ab9212 0x1f063e0801c8fcf 0x10ba00ec80d0039)) (q (w 0x217c217401b8036 0x46008842e901b 0x203200bc017085d 0x87c2c4442f90fe) (w 0xd0e10e83428b13 0x1d3a38dc2130e35 0x21741d7474f90fa 0xeee10f83ba875f))))) (q (q (q (q (w 0x1d823adc84b0eb5 0x218c3b2476190e6 0x1dc643387708ecb 0x1e123bfc8570efd) (w 0x21ac3c747859106 0x1e4e42987928f1f 0x1e623cbc8770f2d 0x21bc3d547998fb6)) (q (w 0x1f9e42787e68f57 0x723dbc7b70f81 0x2b4c197401d9006 0x1afe2ee86be8f83) (w 0x91a406c2290635 0x212e1908b4b0062 0x246a42dc9ef1431 0x25f400880170036))) (q (q (w 0x4fc09b83b490bb 0x21fe541871e90bf 0x225609f81371235 0x8a42fc87130ce5) (w 0x22ce15b83048e27 0xc1c467c2370641 0x24061c383ac91cf 0x1c7a481cb5f05d2)) (q (w 0xcb2483c3a110b6 0x2a1a484c14f16ae 0xb0c065490d83d6 0x2d341d04911856e) (w 0x3ec261491385b6 0x2b4e242840e922f 0x1474592c0fb13f9 0x3ec3de840e969b)))) (q (q (q (w 0x202c03d848514fe 0xd8c47488eb1486 0xf0c56947bd86ae 0x2d5e408880f15aa) (w 0x58419bc3370985 0x2d9e28e80fb16cb 0x1d4a520ca41081d 0x5822fdc5fb0902)) (q (w 0x2bec1d04b698e76 0xb6c28e80fb15f7 0xd8c4768a431026 0x7ac4894b6b86ae) (w 0x204c07d8a1a96db 0x27545b688ed06aa 0x17e428d86790f42 0xa3233ccb6b12a2))) (q (q (w 0x106a17ac2f505d2 0x5825b5c47b0902 0x15342bb4b6d81ee 0x18f4345857a8a9b) (w 0x2dc616d83a096df 0x9a610b821504d1 0x199c2b184b51465 0x2dce37387909467)) (q (w 0x2dd625b814501d1 0x2dde08781770616 0x2dbe3b9879116dd 0x1b6609980090db1) (w 0x3fc0788b798092 0x1b9c0b0815f04da 0x13125bdc70504d2 0x18025bec51d01f6)))))) (q (q (q (q (q (w 0xcaa300c7470f02 0x2dfe0a687818712 0x238c4228b81860e 0xe425c2c1d31707) (w 0x2dec07f80f10262 0x2e1e373816102be 0x15da5c4c5bd12d1 0x2e362888b8b8a96)) (q (w 0x56a2a6c5110a99 0x1da25c7c0f1025e 0x2e4e2bb8b9195c6 0x1c40348b8f0d65) (w 0x15343a28b6b170e 0x2e1e240847b0dce 0x1b522fdc5190bf5 0x14545c540098012))) (q (q (w 0x3b407b8b788dab 0x1b9c0b0815f04da 0x13844964b798e0a 0x15942b1885c9717) (w 0x2e5e07686b8972b 0x4400b801b0efd 0x9bc2c7863e9733 0x2e6e03d8485081e)) (q (w 0x2df45cec4e1127d 0x25a45c48b9b125a 0x270c5278a350d6a 0xe8438f87210e46) (w 0x290c4a788fb1042 0x103a5cfc35706c6 0x3525d0c07b0786 0x2d02046c0a3011a)))) (q (q (q (w 0x143c26240838106 0x290c5c088089683 0x2e044684ba383be 0x2e9e240857c974b) (w 0x2ea6034813102bd 0x23ea5d5c14d105d 0xd5c47d4bad970a 0x1ffa5cfcb9f05b6)) (q (w 0x2e8e0ef81d31746 0x24d25d7c51b0af9 0x15f25d8c941163e 0x253a31ac6710c6a) (w 0xb6c5c2c8fb170a 0x234041891a9767 0x2361aa88208107 0x253c16d8b8311f5))) (q (q (w 0x2ede291808c976b 0x25a2046c08d11f5 0x2e0c4a74bb99586 0x14145b54bbb8aa6) (w 0x26ac346837f0e16 0x12043198bb502e2 0x1e6c5dd857908f6 0x24644bd88851772)) (q (w 0xb34169808d1766 0x261c16d88fb176e 0x23ec5db89a1173e 0x261c4b485f905b6) (w 0x7ac5d6408d973e 0xb36561898682e3 0x23ec169c68b073d 0x18e42bb8b871706))))) (q (q (q (q (w 0x1e9439386b51396 0x1d4c16687a70f46 0x24644bd888502e2 0xb364c385f9129e) (w 0x1d4a1bfc1eb1709 0x52c48d4579890a 0x53c5624633828a 0xdfc2bc8b8a8ea7)) (q (w 0x253c5c482cd127e 0x2e7c4c389690bf2 0x121457742cd811a 0x13841de892d00f6) (w 0x20842578121099e 0x143c28d8523127e 0x261c2fc808d059a 0x2e245cf8969129e))) (q (q (w 0xb360758160811b 0x1d321bfc22104d5 0x1d3624685798d6e 0x1e6e1d983b11569) (w 0x268610b821504d5 0x1642562c3c914e5 0x422577c5fd0866 0x3fc0b040098012)) (q (w 0xd54411410980e2 0x1ec1354b8586ae 0x57c09786b0970f 0x3b42944b9f9752) (w 0x1d0c359875f01e2 0xfb42d740ed8e8a 0x2ece25784ce975b 0x10325dac3750735)))) (q (q (q (w 0x17fc3394bb980f6 0x2efe1bb839a977b 0xed2004c0d90011 0x1ec0b04bc1807a) (w 0x2f1612c83309787 0x15da5e3c0f10989 0xef45d94bc98aa6 0x8ac038826e9797)) (q (w 0x58402480088457 0x2f36134826d02be 0x2f3e0b086af04dd 0x2f462578121099d) (w 0x2f325e0c2191781 0x5341984bd38456 0x2e6647b8b9897ab 0x4ca5d2cba51065))) (q (q (w 0x17ac2c846d78dae 0x187c1f9847097af 0x2f662b280b90932 0x19c25edc01b076d) (w 0x2e3c51f4437886e 0x28fe084854d1752 0x4245d48b8f1321 0xb2c39386e7176a)) (q (w 0x1e9c33a499185a2 0x264628d899117bb 0x1dcc5efc7270741 0x2f8e28d857717c3) (w 0x106a5f2c98b02bd 0x36400483910daa 0xb2c168870881b3 0x188412c85b08dab))))))) (q (q (q (q (q (q (w 0x4400b878e97cf 0x103a5f4c94b0036 0x2fae2bd8a37946e 0x1c843708a4f17a5) (w 0x1c9c5df4bed8742 0x103c5f7c6f10e7e 0x144c28f856d0a9e 0x187630e868c97e3)) (q (w 0xddc5df871d1356 0x1e1e3a386f10f0e 0xb445f88beb08ea 0x1ec55c82ab17da) (w 0x2f441de84e1125a 0x147c289893f1042 0xc54287851b0a46 0x25ec4428887011a))) (q (q (w 0x253c4b4891912fa 0x288c5da4bd191f6 0xbe45764bb58cea 0x221c0f880830386) (w 0x2efc3784aed92fa 0x1da43938ac517db 0x29c43384ac58ee6 0x15f43a685fd0866)) (q (w 0x24b4270893f158a 0x10ce48c897b110a 0x1dcc1e0872717d9 0x152c2a7857d1482) (w 0x19d45118bbe8783 0x1ec23f83c094e3 0xb2c16884330de2 0x24644bd888505b2)))) (q (q (q (w 0xf062a5854f14e2 0x10ce1cf8a2904d9 0x1b9c3828b791799 0x29043b983c70786) (w 0xe82514c07b0afa 0x253c1e08ac595a2 0x25a40468bd11512 0x146c5ce43c191f6)) (q (w 0x1d1c36a8ac495a3 0x16bc30f885d0862 0x53426e865b096a 0x153c2a58553108a) (w 0x25ec442854914e2 0x2b441f688fb1232 0x25cc2dc88e31512 0x25a42df892d15a2))) (q (q (w 0x2344c1894f0782 0x2b16393839a8783 0xf942908bef0819 0x12bc1b184dd1042) (w 0x2b4648c897b110a 0x14745cec3631041 0xb445688bcd927e 0x25a42df88fb0596)) (q (w 0x1372568c92d00f6 0x2e841f2893f095e 0x2b445ef873f081a 0x1ec4b485bf0ada) (w 0x153c47d8549125a 0x28e42be4ad18a96 0x21741f989729473 0xef45d9853b0a5e))))) (q (q (q (q (w 0x28d40b0840b01d6 0xddc1cd87210dc2 0xf9451c847f0de2 0x25ec44284af09ba) (w 0x1ec4b485bf1232 0x362297c2d10596 0x57c0b0826d0092 0xe8439086e1149e)) (q (w 0x1cfc3b9840b078e 0x28a45ef83e508fe 0x12f4257852f09ba 0x21140a68ad10a02) (w 0x15242a7854b0aa6 0x221418a856b02aa 0x261c47d891912f6 0x1ec4b485bf0782))) (q (q (w 0x3664a788e3125a 0x1e1c297c5151739 0xe6a3c3c43508ea 0xb345d94a298e42) (w 0x2fac3b983bd0dce 0x22143c382cd8af6 0x16fc4c3891912f6 0xb2c168850f12d2)) (q (w 0x2f3447d892d00f6 0x1240764787930e 0x57c0b0822b04da 0xe8439086e1149e) (w 0x2214297807b0b7e 0x25a44c3891912f6 0x1dcc2bd843508ea 0x23ec496878717be)))) (q (q (q (w 0x1e0c1bb861c81db 0x25ca115c7290de2 0xdcc1988a4d04b2 0x238c183897d110e) (w 0x1ec373815f025a 0x15dc3b987270736 0x2344a780d901da 0x24b41e0898711f6)) (q (w 0x3b63708a2881b3 0xbb4576838d0519 0x129c0f8808305f2 0x2f32041c97d110e) (w 0x20a297c98709c2 0x64a041c14d16ee 0x1b643a680db0872 0x1bcc3b4815b0afa))) (q (q (w 0x13143ac89c30dce 0x1f4c041882101f6 0x2214038806900ea 0x260c4a7891912f6) (w 0x64e42288e307fa 0x20c3e982d90191 0x3ec36c8821008e 0x57c0b08109178e)) (q (w 0x1da437386d31386 0x2464442857d0ee6 0x187642288e3129e 0x20c1e48b671041) (w 0x24644bd87d30e9a 0x261a041c3fd1306 0x2abc0b046d3973a 0x3ec3c3c3a10f07)))))) (q (q (q (q (q (w 0x187404182d90da6 0x138449f852f0326 0x153c2a58553108a 0x238c4c1894f0a92) (w 0x64e4d5868c8107 0x18761cf87a90d19 0x1b4e2a0853310b9 0x14bc5c980fb1739)) (q (w 0x23ec1e08083130e 0x364270893f011a 0x2112041c969129e 0x272c2be408d829a) (w 0x1b8c584840e81b3 0x14be5dd80828783 0x20c2978bb71511 0x1ea61e18b668a5f))) (q (q (w 0x20c2978357130d 0x147407d8b928107 0x124424d885c8a5f 0x126e05180d08923) (w 0x20e4a781710105 0x154c0b8c99117c5 0x190c2a284509323 0xec00880a50bee)) (q (w 0xee455385af023a 0x137432d84b7096a 0x3ac056825d051a 0x2d2453a832d071a) (w 0x2aac0a68bd9131e 0x2474497851b1322 0x173433284e30d1e 0x218456b82630ad6)))) (q (q (q (w 0x23fc4948863124e 0x26422a2c30700f6 0x1ec47f892710c2 0x3ec370815a9453) (w 0xe6c56a812d0e42 0x24bc1be83631686 0x23a41318aab1452 0x2a44844a2980f6)) (q (w 0x2c17c812503e2 0xe34130828d0026 0x263c5a48a75065a 0x138c48e8a29029a) (w 0x2b5c13181550a8a 0x1ec494886311d2 0x2d245264545860e 0x5c449784d71213))) (q (q (w 0x249c43088e91556 0x24742a488ff10c6 0x98c494854509c6 0x2a456a417180f6) (w 0x2e4c17c851d0196 0x6e40de80eb051a 0x263c5a48a75071a 0x138c48e8171029a)) (q (w 0x19413185450a92 0x1ec494886315ae 0x5c603d808311a2 0x4b439086e11359) (w 0xd8c5a1839b101e 0x20cc1be8991125e 0x23fc493886111d2 0x5820dcc4e3123a))))) (q (q (q (q (w 0x151607581bd81da 0x5344c78a7506e6 0x23440dc892910c6 0x138c58e41b991d2) (w 0x298c0758b649453 0x9ac5d082210ada 0x57c37184d11612 0x263c194812d0496)) (q (w 0x2b461e185bf060e 0x146c1cd8a730e3d 0x2bb62a9884695ab 0x2bb41b185530ffd) (w 0x2d9c568837315aa 0x57a514ca290786 0x2d0c576c12d01da 0x138c41a837d163b))) (q (q (w 0xb44288822a96ef 0x9b43cd85770596 0x2c243b58bd71342 0x1b844cc89ab09a2) (w 0x57c36f86dd0dc6 0x263c194812d0496 0x2fac23f8475060e 0x16d25cec5bf0786)) (q (w 0x173426c8bb78c42 0x2c9e0968b269777 0x18b45ce83731639 0x25aa514ca2916ee) (w 0x21c44b1868f1322 0x1e0c1cf4b1d9216 0x19942e689608f07 0x20ec2718935163a)))) (q (q (q (w 0x151453a4a299452 0x263c1b9893b0a8b 0x2dde357826a963b 0x2d2441189811571) (w 0x29341b1881c973b 0xf0c5b38ad5173a 0x2c744c783731692 0x151256ac14d09c6)) (q (w 0x28141b98ad512ca 0x1516514814d131e 0x1dac1f38a350815 0x4245cf8a3f0e5e) (w 0xb245034a299752 0x1c84346839f0c2e 0x28a436e86e11356 0x11fc23a84730b9a))) (q (q (w 0x1aca503c55317d6 0x28a65d48b8f0212 0x26444728a0711b5 0x138c4698acf06fa) (w 0x23744668851105a 0x6e42a288d90b7e 0x102a503c08302e2 0x17fc4c94ad5877a)) (q (w 0x14143b34225844a 0x1ba42a58b8d02e6 0x11d423f87090de2 0x2d94520822501e2) (w 0x5ce5b385bf0a36 0xb2c5bd87590981 0x16fc28d8a7102e6 0x5cc1b188e482e7)))))))) (q (q (q (q (q (q (q (w 0x234c5678b671012 0x237450381a709c6 0x151446c8851119a 0x89604181710372) (w 0x474268837f14c5 0x92c0af877f0dc6 0xca4096814f028e 0x2a221bfc307131e)) (q (w 0x151628d85058aa6 0x20bc2a2836311f9 0x132a2ffcb671016 0x202c1bf85ff071e) (w 0x138c4758a7f16ce 0x89447888cb0b7e 0x5c604181710372 0x28920dcc01107c1))) (q (q (w 0x2a2c1cd42258a46 0x153c2a5874686ff 0x153c2a587448bff 0x1dfe5bb815e8dd3) (w 0x28d45be835f16ad 0xa3438f87211386 0x2d241b9838d073e 0x16f4131814d131e)) (q (w 0x272c51f499385b6 0x186439087250dc2 0x154c1be861d073e 0x24742fd89931556) (w 0x23442de82db09c6 0x249c431892911fe 0x248c474892b10c2 0x24722fdc26300f6)))) (q (q (q (w 0x1704383499389c6 0x1abe357815e8e0f 0x92c0968a0784da 0x28fe1838329131e) (w 0x2906219824b0659 0xc1c51f837315da 0x24f446982db14e3 0x2a2e4c9870709c6)) (q (w 0x234416d85bd14e1 0x1cfa538c9231256 0x2bb65d08aab97be 0x2d9c0b989091739) (w 0x238442183c3029a 0x25dc44089791106 0x29020b9c967122a 0x2dec183814d16de))) (q (q (w 0x2bb448588d91076 0x1c1c0b982db090a 0x26141b1881e82e7 0x22041e1899116ce) (w 0x210e4b3891512ee 0x210c16d848513a1 0x29c40b9855306fa 0x20c0b885fb1516)) (q (w 0x132e5a484ca82e7 0x1cfc373815f025a 0x23ac53f8ba116ce 0x232c2df848509c6) (w 0x5cc47888f911d2 0x5c60b880830bf6 0x23aa0b9c3bd17d5 0x1ad45cd45fb89c6))))) (q (q (q (q (w 0x1c843918a4f146a 0x24261e18bea9087 0x6d60dd81b50199 0x24920ddc51b0aed) (w 0x5c434e86650b9a 0x138c49b490b8106 0x274634e86650b9a 0x2b445c2851b1511)) (q (w 0x290603d83c316ce 0xd4c40e88030519 0x29041c3838306aa 0x290603d83c316ce) (w 0xbde17b82eb0519 0x2d9c52083551011 0x2584520c07b0786 0x1a7433285cd13a2))) (q (q (w 0x242e04181711216 0x272c2bb85531749 0x2afc28d86710f4a 0x15ea4e8c91d125e) (w 0x16ca538c1611316 0x36253fc4dd0cb6 0x36640887a50a46 0x25042428355142e)) (q (w 0x20c3498395127a 0x20741838b369517 0x200e1aa88091006 0x259c4ce876b0c69) (w 0x2d8c36f86e1147e 0x2d9c0b08acf0786 0x1ec401851d01f6 0x267c50b46358e0e)))) (q (q (q (w 0x25ac242851b0afa 0xe9431a480392ce 0x1a4c27189d11516 0xe9648581710106) (w 0x1ec1e18b671031 0xe9449b880306aa 0xe5434984e313a2 0xe96485808302e2)) (q (w 0xe5449587bd13a1 0x18d633285b909c6 0xd545d880d91281 0x138c49e848506ae) (w 0x1ea440f40d98106 0x146c52e47a992ce 0x1ea42428a4112d6 0x1ec06c835706aa))) (q (q (w 0x20c0b883a50c6a 0x28dc2b940d99216 0xe9655b840e82e3 0x77c465814d0995) (w 0x132e0e981eb105e 0x2e8a31ac51b14e5 0x36606c84cb06aa 0xfbe1f483ef17b5)) (q (w 0xeda265c2ed01a1 0x288c1d047a98226 0x16bc160825e8f7b 0x1b84582425f8b66) (w 0x16262f985889007 0x20be1be85530c39 0x36604184ed01b1 0x242e17680b701a1)))))) (q (q (q (q (q (w 0x204c0908aa514c5 0x20dc5a1837d044a 0xe3c594499f91da 0x263c3738a9a93a3) (w 0x89433a83730f4e 0x2dda50bc1eb0a46 0x884194815f0496 0x2d54531838f025a)) (q (w 0x285c40981211572 0x55418384ff133e 0x21ac4a582630ad6 0x16fc03d88ed03d6) (w 0x235406c8945123e 0x1dd44a8412181b2 0x48606c80830242 0x4844cfc5cd128d))) (q (q (w 0x2f4a090c0d90106 0x2bb4373870516f2 0x210c1cf837d16de 0x4844a6848505b6) (w 0xc5448f807b0b7e 0x7ac4a2890510d2 0x251a090c0d911da 0x6d420b8329015a)) (q (w 0x5240a180bd1782 0x21ac4a58a7514c6 0x2bbc3a64843860e 0x270c3bc87690afa) (w 0x153c2a584c50eaa 0x20dc42180eb1726 0x18b4253851b1322 0x199427a86a91262)))) (q (q (q (w 0x241443482630ad6 0x25441fe81eb1292 0x2514476812111aa 0x1d43e380650106) (w 0x17444a344a781b2 0x20c09084a70eab 0x3ec40944a781b2 0x29d40968ab906e2)) (q (w 0x2bea1b8c86b1296 0x20dc4e8837101d6 0x251c498851b1322 0x21a4253826509ea) (w 0xc1c0f58949120a 0x20c476812111aa 0x57a1b8c0d912a2 0x129e53a812d0cd2))) (q (q (w 0x20dc25380eb16d1 0x21ac4a5851b1322 0x7ac4a4890510d2 0x25441b88b0b11aa) (w 0x20c06c812111da 0x129e05a80ca86e3 0x1a3c49886791299 0x482421c66509ea)) (q (w 0x210c06c80830eaa 0x364090894506e2 0x199404141218106 0x20c090869d133e) (w 0x2914409437181b2 0x1d5648f848506aa 0x1d5427a86791261 0xd5440946798bf2))))) (q (q (q (q (w 0xdc44a6867903be 0x20c06c8121128a 0x20c1ab89508107 0x18a2041c0d90242) (w 0x146c4ca40d988c6 0xdc639a83e68243 0x19e6069802d01a1 0x15ea16ac2d50741)) (q (w 0x93c19447358aa2 0x210e1a0866c8eab 0x26460f484870af5 0x344069802d0161) (w 0x2c63018688805b 0xd2c5af82f71201 0x1dec3ab84c8932b 0x1b2418e44c98b22))) (q (q (w 0x1dee2a98ab0863b 0x18416085ad04c1 0x265634b8994933f 0x15f250bc0ad0659) (w 0xf2a51bc63d0e32 0x91a1e5c67d0e56 0x1682123c3211696 0x1992395c607047a)) (q (w 0x2b42d84a3f8b9a 0x161c2d04a418b5e 0x29ce2eb8664948b 0x2a2e08a808902d5) (w 0x2a6e2e385870b3d 0xad40654aa58bee 0xb145a34ab1816e 0x2afe12e8a56956f)))) (q (q (q (w 0x2b3e1838b5d131d 0x245a568c68f14e5 0x17413049178786 0xd2417a8a9895db) (w 0x171c2c38a4095df 0x2c162e3866495f7 0x240a585c0771661 0x4745a24903841a)) (q (w 0x2cde2c38660963b 0x56a5a3c1df16cd 0x14742614b578dce 0x75c54e4b5d81f6) (w 0x1a54254858496cf 0x2dde2938a2496d3 0xc625bcc6cd0141 0xa8c1214b7b820a))) (q (q (w 0x2e16364831896fb 0x1df2534c3b114d1 0x2e3618d877d8d92 0x15da5cdc4a30ca5) (w 0xb641cf4b9d83b2 0x29a41148b8c973f 0x2e360a584dc94d3 0x168a5d1c6030b41)) (q (w 0x18241f04ba587be 0x1dc0af4ba98c06 0xdcc05981c69763 0xfd61fa84dc8167) (w 0xe6a5e6c1d30aed 0xaa43094bd183a2 0x2f4e2c385a28553 0x184a5ebc5591405))))))) (q (q (q (q (q (w 0x28d43904bdb854e 0x2fb616d863c97c7 0x1a1611c86850b41 0x3524dfc9bf0d19) (w 0x2fc62518bef8156 0xe6a5f9c5490af5 0x95c13b4bf583ca 0x168c5be859e97ef)) (q (w 0x2fe612a827696fb 0x24124f2c9e50661 0x9541964bfb89e2 0x2ffe2e6877497fb) (w 0x9325fdcbfb1231 0xa841214c018df2 0x12e40bf80e89807 0x301611c8a628973))) (q (q (w 0x301e2ea809104ed 0x276a604c4d90659 0x18a24edc3f7016a 0xb8c4f04c0b8576) (w 0x28bc0e78a8093c3 0x146c4d14a818a3a 0x303e01e8242981b 0x1684608c59f053e)) (q (w 0x1a3c30186890caa 0x30561b1880a9827 0x28c260bc587138d 0x41c1c84a3183d6) (w 0x6c3cc410781ea 0x30663fb8011002e 0x1af625981130d79 0x2f5e29584b517ad)))) (q (q (q (w 0x9c260dc3350519 0x9d260ec039005e 0x307e045823305e2 0xc5a60bc5cb182d) (w 0x13c44344c21842a 0x21ec1098b549847 0x309e0a08868984b 0x57c075812d1849)) (q (w 0x148c5444c2582c2 0x239e60e88e69853 0x21a260ec14f10d1 0x239c60e871b028e) (w 0x30ae08c8b4491cf 0xc1c09f81370e36 0x16e45738874985b 0xe7c3908a4f04d2))) (q (q (w 0xb6c61687d903a2 0x21a2134cad11102 0x309c3ec4c2d89d2 0x9a4616886d0106) (w 0x215441288e71092 0x2adc1c782bd056e 0xdcc18383871692 0x239e60e871a84d3)) (q (w 0x2932613c25d10e9 0x9a643d821304d2 0x2c54617c25910e9 0x9a4183832910f6) (w 0x52408e871a84d3 0x7440ee88251002 0x474473482581ba 0x3b40ad48e781ba))))) (q (q (q (q (w 0x1b7c4e18a1a81db 0x1c6c091886502b6 0x20944738801183a 0x9a444480eb01ba) (w 0x244c4384825825a 0x174c2e388811092 0x7ac33288750b9a 0x9a44448c2d10da)) (q (w 0x244e2f086a891cf 0x212403d86af1341 0x7ac1ca85b91226 0xcec53b491390da) (w 0x96438d828d01ca 0x2b3c19482410b0e 0x16fc1b9887110ea 0x1344392826b0736))) (q (q (w 0x1ec0af86e30dca 0x85443d8213042e 0x30b443681eb1696 0x4b44128a63060e) (w 0x1b840328c249343 0xe6c4f6872104f2 0x21ec1948373066a 0x100a50dc395060e)) (q (w 0x95438d859d0b12 0x8dc50d805d049e 0x84c4d08849180a 0x239c489886d03d6) (w 0x4b44128a63185a 0x21a202ec30704d2 0x17602e886109da 0x159a201c4851471)))) (q (q (w 0x215443d8213185e 0x2cec194458980ba 0xc1c43d82130b12 0x1d5202ec05d10aa) (w 0x2ddc4444589870e 0x2ae440081dd06e6 0x159c42a8269131e 0x84c02e8b4910f6)) (w 0xb3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1703885830509216145508482672541700),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,515044718053547161499015979150),(44,113260906021007),(46,9187302806955101544473),(65,1026920227352682521),(70,1117010917370028062),(86,1121523314164293729),(88,9445872513900143747292),(89,8191075032088661450767),(94,125355601207437),(95,1445708812874547232),(108,131957436063918),(118,2398355970353002627092),(131,123615801299355078483943430),(132,10330559509787811454981),(144,37783101282034714451451940),(182,72845455256526777146785932),(184,257520848090887012944982867976),(185,487779811128841541318787465224),(201,227056533880894),(218,62871189992352237745176712),(219,136903493419072),(220,70730573144651400432124101),(221,12987070831177568526368),(222,2398355970353002610696),(274,4612122903329531756573),(277,4259594797033907313970616283948568337359142946),(280,36890498926227297430136111252773191822),(289,810742502202318980),(290,1026919682631073957),(291,8412530547011919970436),(292,1026919682631049348),(294,161631296610310),(303,70126220951332925597876358),(304,1035923583082487942),(307,1040437078246555688),(308,1139547607204798499),(320,14610298719827390726178),(334,8449626707038779580580),(340,1135039063399170189),(351,8191178623676855869590),(358,299484210213223333887750577621363996172296),(361,11806416158963915948064),(362,1441187617906622481),(378,8633945523490613641361),(379,8892384591956164354210),(393,837769598330101906),(398,238047824478228),(411,1265562078530797588),(414,138551351476380),(415,180875367579668),(417,100067639189659),(418,124258908332187),(424,1139539360263454877),(435,1067458677286797468),(436,1135012671294636187),(437,1044961022799618212),(438,1135012670959091868),(439,138550546129052),(440,224305607139334),(447,563009331411796000),(450,8633945526239057166495),(456,15089733908562725355524),(466,31435465893739874790965256),(471,80273342496835),(474,887298196832829572),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(480,10367538587771379154952),(485,2028429149014349121198275170451460),(486,11953940565911115702276),(488,8560320698775009566884),(494,1441187618107924505),(495,954875284611965060),(496,1026932878649892996),(497,1026937276964839556),(499,179225630400518),(503,579421832775745762476176982148),(506,8191322758109539254407),(508,963883583378350214),(509,1035941177416278150),(513,279805884528888644087987830792),(514,1387155418031357977),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(533,986377388634980484),(535,119860593524899),(537,257511175503540295367743766536),(539,1711436584052203597),(546,4868332964281059952614886513688712),(562,12950091770787864870978),(584,1117025213370474697),(589,62870636594536924620898437),(595,53198639737299335484866695),(604,8080475631340185878675),(605,981902380739747986),(612,32644834507276464907911188),(613,72845455265533976401526924),(616,3481897),(621,1441187617638187025),(642,563003285909536799),(663,3579091735396017741849),(674,563003285439774751),(675,64383048328718116948459667),(678,12986944727088862855199),(691,1053948427824906402),(700,12433582936723997425730),(708,869295345343258793),(713,1715930838636208164),(718,9187302806950672359449),(725,68725181423645),(765,1121514517600829504),(767,14942340134597927993410),(768,2515288693821595319438654726225964),(777,1135039063399170220),(778,1135037413527748780),(782,4058707070319363227680),(787,131957436235982),(788,131957436039342),(789,131407076245678),(793,1117010915759415428),(794,1878069770600489028),(811,76169411045732989051043988),(820,18858614876),(821,136901278507060),(822,138555311210682),(828,7674638256168252850309),(830,14351864145614343290884),(834,77682819007702244307411113),(854,30527332484806378459922440),(855,1337586683192983560),(856,14499438098204019703812),(857,14647012050793696116740),(858,3481969),(859,14352044320389790793794),(860,14942159955973048942596),(861,3318039),(862,959366236768223379),(863,5213203265182545509298726564601992),(864,89464237222577360865640473),(865,1126024165952250003),(866,1589788262325714952),(867,100066162122847),(868,3547445),(869,3318025),(871,3318029),(872,3481873),(873,1139547059999326365),(874,122105418783587037975224354),(875,1787945546284154886),(876,19948530537359028045004804),(877,3514653),(880,3449113),(882,3514649),(883,3547417),(884,14610298741271156064322),(885,3350811),(886,16711598233),(888,2150158270771006118241827568320546),(889,3547421),(890,3383583),(892,3252519),(893,3350823),(895,8191196642473344655502),(896,3394583733124747935764),(898,3547433),(899,1080989261941514281),(900,14905446625006743552034),(901,15089914065743839068194),(904,62870046267194771252543621),(905,563012082606710825),(908,3023201),(909,80273342496803),(915,3547457),(916,14499618272979467206722),(917,8892375604550803300525),(918,3252549),(920,3252551),(921,3318087),(922,12986944721041146249247),(924,3023177),(925,154487558414356),(926,62870636653085369849487502),(928,3252585),(929,14794766178158820032578),(930,14610298737421724516418),(931,14942340130748496445506),(932,3318097),(933,3318109),(934,2271892346101135253292025345753104),(935,80273342496875),(936,1387155418031349785),(937,1117010917370028164),(939,3514709),(941,756685010740740136),(944,1026900988382969956),(945,279796513545776008663348224020),(946,900800198816596040),(951,8523404684932469547160),(952,954843394345042004),(954,139104932995304),(955,3449189),(956,3481957),(957,68725986549789),(958,2924853),(959,257503921063124843910433783816),(960,869295345343127702),(961,19647332181193240051089416),(962,1080944183911415920),(963,2398292919958219423752),(966,279804977834523939713378205728),(967,117657543164036),(969,100065357119620),(970,118209782243481),(971,126453636186244),(972,684627416702812184),(973,12101519016052501323801),(974,89464347903039054343880729),(975,89464679944432381115809817),(980,64382642513860942950875268),(981,1008886589873487968),(987,657604719426961424),(990,209461327560736),(991,8855301925678172479529),(992,8634116662475879710870),(1000,1080943079768596521),(1011,810728206269186100),(1025,1265547233580154912),(1030,1387164214124421140),(1047,4058720581117305683999),(1048,711649014467035166),(1056,963859941059395735),(1057,138555311210687),(1061,8412530547011919970441),(1069,229254952820777),(1070,136354073264332),(1071,7268841412844082880644),(1087,21542379540),(1098,1116993323170717828),(1113,8855301951524280041616),(1127,815249400431542405),(1152,9445602261084499468448),(1153,633901773306294968571034615953),(1155,3726535066005388206112),(1156,2109620691987628867296612329979912),(1157,72845455265533977341075596),(1158,106389641527147772022104089),(1160,7047444454062500708488),(1163,102762421323924269040902169),(1165,136349240836228),(1220,2892073),(1221,2892057),(1222,29319919527889374464344072),(1223,104465887043734),(1224,12986944728737324933137),(1225,1121514518137700424),(1226,76473450475217251263070368),(1227,69823140833611887920095368),(1228,3416421),(1229,169330495365145),(1230,3416445),(1231,131404995559591),(1233,4612172460519766851616),(1234,131401304367238),(1235,1071984270166614182),(1236,7822122132367738052740),(1237,3383679),(1238,84627943612266493228793864),(1239,37783101313563760603562032),(1240,169328347684889),(1241,99136086640974748803276808),(1242,8744567407048492089396),(1243,1157562001754161216),(1244,27807249368155464948416524),(1245,176475173322772),(1246,68725181227028),(1247,4058720597062372016160),(1248,3449141),(1249,3416405),(1250,2892117),(1251,8560329705973257527465),(1252,8560329705974398525606),(1253,3514721),(1254,29319919473864322421358623),(1255,1445708813008764960),(1256,1040432131183337631),(1257,292768064196608032),(1258,3449173),(1259,1535780805421957152),(1260,3579091732649453420576),(1261,571993284148365625049220186247),(1262,34155880939179279103819796),(1263,563003285439946777),(1264,8633945523490613698722),(1265,67101249760377172994998414),(1266,792336940066679315466660741152),(1267,824256599686299783),(1268,10330415389651463372805),(1269,229253879201812),(1270,1053947328648847525),(1271,3416373),(1272,18858024980),(1273,2793781),(1274,1646745),(1275,1253448),(1276,8781695141206178586793),(1277,855784546259771542),(1278,29319845709414273399390228),(1279,127554691555464),(1280,116010759012502),(1281,9335052421375286984858),(1282,1335446),(1283,257506036793998641153001570312),(1284,10330505461644010881029),(1285,563000534513254420),(1286,68725651185684),(1287,680072682938769428),(1288,4612194980716322824228),(1289,208915598680093),(1290,89464237222577360865640456),(1291,75264155563089663045582945),(1292,169331569106985),(1294,8633900483645847994530),(1295,1139534965237235890),(1296,8560320698775009263749),(1297,3121473),(1298,563000535318773792),(1299,7379454324941129851014),(1300,8052809884763821792955880461033497),(1301,124258908332210),(1302,1017933926738911410),(1303,1531277205324603421),(1304,711652310518341665),(1305,1139531116677685405),(1306,3449161),(1307,279807698175895011507852148768),(1308,257520848017045989606123896840),(1309,257520848090832965900962103304),(1310,5608458756888971116553),(1311,140754200436967),(1312,9187550532977523703905),(1313,864776896871931929),(1314,1062977070912282788),(1315,623994323983129723818510745796),(1316,76171182140357687318487176),(1317,25692182563632427506515976),(1318,1139539360733315234),(1319,3449129),(1320,136905372786913),(1321,105565935476894),(1322,4612172460519766851664),(1323,1121523316177813670),(1324,27985420380),(1325,23690453084),(1326,563003285909930016),(1327,5111761502069798697521240633606277),(1328,2150183033198643116711202311913476),(1329,100617461989524),(1330,2292162378420493901112137591865376),(1331,9335097462319832735940),(1332,3837377667731147792404),(1333,756683907134595081),(1334,279803768023161506162335227924),(1335,900799097895395409),(1336,29319919473846178935898120),(1337,140754200436965),(1338,70728912771027388083650708),(1339,1126024165750956215),(1340,68725651447876),(1341,13134536684180303421481),(1342,1715926989540073545),(1343,70126220933327874010955926),(1344,3579091735397427044381),(1345,27984830484),(1346,292768064196575252),(1347,12987016787981905764384),(1348,563003286044246048),(1349,5903665252851260727429),(1350,3514697),(1351,2695465),(1352,963857191877664901),(1353,139104932921537),(1354,1053948427355046045),(1355,1950076232515354632),(1356,77379886400854259230040221),(1357,1121526065091354820),(1358,12987016787982039646225),(1359,1531279404817883209),(1360,810733700538114069),(1361,3121493),(1362,1121523316177797229),(1363,563009333223923732),(1364,1135012672032833692),(1365,180874025238560),(1366,963886881912848481),(1367,2629913),(1368,52896666541324006669254792),(1369,1531279404348022804),(1370,99135643779503741924089881),(1371,131403921899695),(1372,1053941830285279389),(1373,20670881845),(1374,67102393593621030745907350),(1375,9187519006128649724039),(1376,117658348167263),(1377,1711436585461653596),(1378,238048629997600),(1379,1445673074249875476),(1380,8412616116498780954676),(1381,563000536660877337),(1382,279803768797938284000541147144),(1383,104465887043719),(1384,139104932995301),(1385,99136086640987943144554504),(1386,12101951378659562012680),(1387,900799093062967305),(1388,579425762190514891342952587414),(1389,186930197864468),(1390,99136086640987943144570948),(1391,109413689344135),(1392,131957435981998),(1393,229254349103124),(1394,1531274456545533977),(1395,1071984270167023782),(1396,99136086609449551411879961),(1397,19647332181193240051105812),(1398,1035923583082487959),(1399,77379886400846562447302801),(1400,99136086627470547662479430),(1401,75566055071195379098968221),(1402,1261083214357930004),(1403,29319587432472643843104788),(1404,2924873),(1405,1121527164602982497),(1406,29319845686869884097691656),(1407,163281033789460),(1408,154484940767252),(1409,1955517018993661739016),(1410,140754200355045),(1411,7379400237759766667285),(1412,3481929),(1413,99136086640974748669124625),(1414,9335097462319832473764),(1415,633896029395829624506663829661),(1416,5192876272810746995954826945470609),(1417,1337624618223345684),(1419,633898146528692003996467200157),(1420,16711852214),(1421,16711598164),(1422,1031423832416821381),(1423,208915598811237),(1424,1071983720075149383),(1425,1080981571735658577),(1426,240188176051521727687804821529),(1427,1445738495661514760),(1428,1040435979809603759),(1429,10330505466592283009046),(1430,8560320698771720708229),(1431,187475122028636),(1432,99136086640974748669059080),(1433,99135754491495030840434705),(1434,633898146528692003997742284960),(1435,1126026915805282482),(1436,1040432131183132807),(1438,77380587570812985120686244),(1439,67102393539577835217404049),(1440,186931808477204),(1441,864791745917075606),(1442,1031423832416747653),(1443,3579051193653321211912),(1444,100617462079638),(1445,99517749108884),(1446,29319587432472643843104793),(1447,9445602261084432236694),(1448,72846082459336082153635976),(1449,8855301943827497287845),(1450,70729244821438359672111252),(1451,1950076232515371028),(1452,633896030576466281221019943071),(1453,954848893111279751),(1454,12544222866020157857817),(1455,1139539361538621602),(1456,1071984270167023814),(1457,9298185943824139460677),(1458,27808430103891370167140360),(1459,12987016787982039638033),(1460,76473450434700800018350225),(1461,123314603042287727034376258),(1462,10330320812410021150725),(1463,1069614349934332331267163815968),(1464,1441214007527940128),(1465,3023129),(1466,7932901679850289528979),(1467,4612068860134003310621),(1468,14315015698960621871108),(1469,169330495365149),(1470,70126147164355531113824388),(1471,968380035039117471),(1472,968380035039142047),(1473,1117010918041362462),(1474,29058572308),(1475,89464347903035205851840537),(1476,1117018059497611305),(1477,136353871994952),(1478,8191322758108935348359),(1479,10330559504839942021139),(1480,194069977014292),(1481,3579091739247865233428),(1482,1117015317564457119),(1483,1002751380351690879196421210116),(1484,981897982156210240),(1485,77380144848956864352092305),(1486,12986944728738600329247),(1487,11806208975237504303121),(1488,812120101569144593535388164121),(1489,9335137996365948010660),(1490,574473397570472581674774593668),(1491,12987016787981905797152),(1492,9335137999112780685444),(1493,7932964743439010234398),(1494,8781695141208057897161),(1495,12987070831176964505632),(1496,10330505461644010897425),(1497,990910129817288852),(1498,4612100385331193577503),(1499,8892375605648435830950),(1500,99135754491495030974652441),(1501,75264524642103917297320087),(1502,208915598712877),(1503,175926223003680),(1504,108312969494662),(1505,10330505466592283009044),(1506,8523251546600273993878),(1507,1531274456545304595),(1508,1585320401322639391),(1509,990910129816895557),(1510,12986944728738600050713),(1511,257506036793989633953746812936),(1512,1441187619047464985),(1513,1044962122512498852),(1514,7932955736241568268447),(1515,1139534415481462938),(1516,8892371093253319286929),(1517,138554573168844),(1518,28992053340),(1519,238048629882912),(1520,194068164771872),(1521,2695489),(1522,1589788262325731336),(1523,8892375605650314944687),(1524,119861130412236),(1525,257520848090832965900827885576),(1526,111225344864159681416273961),(1527,62871706577752443885592712),(1528,72845344589573134576918664),(1529,1585389670891126816),(1530,1441205211435089949),(1531,8560329674634894049415),(1532,8560329682331811217544),(1533,1253443),(1534,1040432131183288470),(1535,139104932995303),(1536,218256145440774),(1537,810740302977540228),(1539,8523301078498788278405),(1540,968383333574000806),(1541,131957436039345),(1542,4612172460519766794272),(1543,887308094182588581),(1544,71335183677961894102368421),(1545,626472924403049034315482955944),(1546,1139516270988230684),(1547,1040457421293019305),(1548,981897982155882520),(1549,1053947327843500194),(1551,8560068465856640852101),(1552,20669964323),(1553,16711360547),(1555,100616522227747),(1556,563003286043754525),(1557,1031423832416788613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687977,get4 s2687977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c0918c270e35 0x2ae432b859d10ca 0x9a443d82130ace 0x263c183832d1692) (w 0xb643c1405d80ba 0x674067421380ea 0x173443a419d81a6 0x167661187d884d3)) (q (w 0x85c5c3405d80ba 0x48c4674217842a 0x1d560a789e68e37 0x165202ec05d1109) (w 0x85610a87838786 0x200611b802f04ed 0x582412c25915cd 0x2044ed487580ea))) (q (q (w 0x233e237862890f7 0x2b82473c5871759 0x11241ef49138576 0x276e243857c9343) (w 0x21424f3c251176d 0x119c1fc405d80ba 0x308442648518b62 0x110c2cf4a1b80ba)) (q (w 0x2c56186832895cf 0x21c259dc519174d 0x167210ac861042a 0x167602e884d0ea2) (w 0x286a438c4350a51 0x146c33a87a70d92 0x13a4436868f1112 0x286e2f0866510d2)))) (q (q (q (w 0x218408081eb1785 0x13c4276886d0fb2 0x174426886909d2 0x286c42487170dca) (w 0x1d4427887d89437 0x17442688691436 0x1d4427188648ea3 0x1784332475190d2)) (q (w 0x19925c3c69d1437 0x1d4442a8ba78d3a 0x2dbc1cf426984d2 0x2eb627188688ea3) (w 0x8525dbc51b1419 0x21942dc85dd0bca 0x1b5c3744215975a 0x56c2bd85190aa6))) (q (q (w 0x7ac0808485121a 0x13b443687d910c2 0x1c00284e909e2 0x174426887910b2) (w 0x2194134888110d2 0x1c5c4e586e5175a 0x13c457287d8800b 0x1a7c444886d0a36)) (q (w 0x21a410a86650d26 0x1744268bad10ca 0x1c5c3ab87150ef2 0x85a002c00510aa) (w 0x13b43ec88610b82 0x9a4440886909e2 0x14424871509a2 0x2eb42ce8864800b))))) (q (q (q (q (w 0xf41ef4005800a 0x182424f8652800f 0x856032840e80bb 0x1f92002c0051109) (w 0x113c154421797f6 0xaa63cd821684d3 0x279a227c14b10f5 0x16fc5d0459d8b9e)) (q (w 0x18062f586008bcb 0x20ba112c1e50449 0x1a6448146d783b2 0x84e0f382128f37) (w 0x1a123ecc1df1699 0x77c29746858bba 0x26c005809c8a5f 0x49c006812a8137))) (q (q (w 0x49e2eb8c12813b 0x1f4a095c525086d 0x246a21bc8a9012a 0x106a3f2c8a9010e) (w 0x2e5a417c5110a32 0x1fa207bc00501ee 0x232a424cad7147a 0x8bc18d484d9756)) (q (w 0xf2e00283ca845f 0x23ca42ac5e10ee9 0x216634786650b9a 0x165618d877d0b29) (w 0x1df6042825304ed 0x6223d4c1230f51 0x6260e381c903de 0x1ffa0e4c4e5129d)))) (q (q (q (w 0x1eca430c7b503c6 0x218643081cf03ae 0x127e24f85370b09 0x306a16ac1e705a9) (w 0x278c0d282c3054a 0x7ec0e042c38386 0x1e9c39383988383 0x15ec21a857690cb)) (q (w 0x19f6002867c886b 0xe42358c0050d61 0x143594391800a 0x1ae600286b88d67) (w 0x1c2a384c0050e11 0x14140470b800a 0x1b6600286d88503 0x1bc2115c0050455))) (q (q (w 0x1436a46f1800a 0x21a60028a288dab 0x41a004c0050011 0x11d43784005800a) (w 0x21b61be8bd0820f 0x1fb20e4c1c90ff5 0x724271887989ee 0x24c427887ea8393)) (q (w 0x42c08a891a90f7 0x1d0e3a1875e9103 0x6bc0d880470721 0x3ce081818f01e6) (w 0x5d40d780470361 0x3cc43880f5000a 0x106c35b86eb0eba 0x15dc2bd843508b2)))))) (q (q (q (q (q (w 0x272c38e86f50bda 0x172447340058e4a 0x3ce0e4887a808f 0x3022081c1d913a5) (w 0x9542e985b5134e 0x2bec49a82291132 0x5d627188d3126e 0x174c3ba84f51645)) (q (w 0x2bec4a282291136 0x5d44a889471262 0xe6c39289cb0af6 0x1a3430b81d913a6) (w 0x40a0bac55306fa 0x102c48e410386fa 0x9dc1f283ed00ca 0x9542e98a350b6a))) (q (q (w 0x2264390858f0b1a 0x884114839b06fe 0x24dc57d89350206 0x1a3430b84e311a6) (w 0x7642a9817506fa 0x194205891e831f 0x16d413b84f507ca 0x163412a85d3146a)) (q (w 0xdfc44d87210b1e 0x274c11082290736 0x251c4988afb128a 0x7640ba818f11aa) (w 0x154c1be868d0c2e 0x1a9c0198ba882eb 0x173c32882750c9a 0x12143e9898305fe)))) (q (q (q (w 0x724270892d1322 0x253c2b582551766 0x181c56c418f88e6 0x4b42e285b10b42) (w 0x1ec242815f1306 0x11c2c3892d0392 0x63c454822912d2 0x272c2bb857b0a1e)) (q (w 0xe6c39087250dc2 0x24fc25781030442 0x253c4b9897d11c6 0x7641ca80eb02ea) (w 0x154c1be868d0c2e 0x5d64d3832c8207 0xdf40ec81031509 0x63e0808a848207))) (q (q (w 0x2bec49184fd0fe1 0x1fcc27e8924835f 0x12143178591035e 0x9f413f822b0c62) (w 0x146c25f8459000a 0x15342bb857b086a 0x1c7c39289991396 0x17b430b839b150a)) (q (w 0x40c0c782170d1a 0x6be1be81d90aa6 0x6c6454822913a5 0xf944c1848514c9) (w 0x19744d385b70b9e 0x238c0d88255065a 0x9542e585b08363 0x9fc115427d8b0e))))) (q (q (q (q (w 0x146c22c8485000a 0x15342bb857b086a 0x274c11187251396 0x9f4454839b150a) (w 0x27d449681b112d2 0x25cc47187fb0282 0x63c10b81af129e 0x17b430b81d90206)) (q (w 0x162a9837d0d1a 0x1eba081c62b0c99 0x7641be8005158a 0x6be242863c800b) (w 0x6c00880170f55 0xe4420d41b192b2 0x9e40188272842f 0x163632c868884ff))) (q (q (w 0x404315c0f91021 0x18c611f85a68c5f 0x1bae12b83f70b65 0xcbc195824f1439) (w 0x85e1df82168deb 0x133a1dfc51b1739 0x8a4090475d8246 0x21c61258b208ebf)) (q (w 0x252a442c0830361 0x16da444c95909d2 0x1541fc48e78496 0x274e114826e9207) (w 0xcb24f1c3f71719 0x17e426449e78282 0x4040ae44c98a4e 0xca4576832a93eb)))) (q (q (q (w 0x28a64ce8b1e943b 0x167a51ec03b07bd 0xfe2532c5a1181e 0xe7a562c4e909f2) (w 0xca256cc37d03a2 0x7ac1cf4aed860e 0x53450084dc9643 0x2c8e03d826e9403)) (q (w 0x25625a6c06107f5 0x290412e85af158a 0x17c42f9842912de 0x10a42d8896e8853) (w 0x10a646f85f10be6 0x3e449d84f70fed 0x13ec2a145f1820a 0x108e216842309ee))) (q (q (w 0x24ec0ef84f312b1 0x1fdc03d891702c2 0x1c5c37287570846 0x24a411485f1063e) (w 0x171c2e888a512ca 0x207428784290ba6 0x10b6110831e8847 0xd5c461842312dd)) (q (w 0x17d4349868906ba 0x13c44a544238bde 0x22942c580828a87 0x17be3fb84290ba6) (w 0x150c2f787131185 0x17344bc85d3114a 0x25bc21189810852 0x171c4b744239112))))))) (q (q (q (q (q (q (w 0x10a421185ef92ca 0x17c60808a828847 0x17ce2c88af9080d 0x10a445285d312dd) (w 0x25e42e6896e8beb 0x17444b7481d8852 0x1c8c3a848a58852 0x230a3a8c4d10e0a)) (q (w 0x9bc2c582290106 0x16e424281eb0ea2 0x17bc16d892900f6 0x108c47b85f50852) (w 0x1fda211c81d114a 0x19c2211c4230a86 0x108c444442994fa 0x150e3628a868847))) (q (q (w 0xfea2f7c72716dd 0xac00445f580b6 0xae2bc848e8013 0x12cc18781430a8d) (w 0x151e5e386d8891f 0x103a2bcc6190c79 0xb6c1cc46c580f6 0xdec1bb87088ea3)) (q (w 0x20761c483ac8fef 0x2dea444c03307bd 0x108c4be48a58d92 0x230e1ab8c148847) (w 0x9ac13782ad0499 0x23de03a826e91bf 0x9b2494c63712ed 0x8b418f493b85b6)))) (q (q (q (w 0x252e12e85b2845b 0xe0c1c3821b0519 0x2566211832b065a 0x18da37bc6f711bd) (w 0xc7a22ac45508ba 0x2d4031445d8446 0x149428b874492cb 0xdd41bc828092df)) (q (w 0x93637d824c86eb 0x1bee301842d1679 0xca24bcc0351805 0x6424bec21d0436) (w 0x17142cf41918142 0x2b1630882429303 0x23144c0c5871301 0x26d645e88bf136a))) (q (q (w 0xe12146c4230519 0x108c52f43858846 0x1f0621187c094bf 0x2a6253ac42314e9) (w 0x108c35f4a998846 0xd4621183508d7f 0x291a55cc4231571 0x108c2b34a478846)) (q (w 0x2a562118a948acf 0x2c4257cc423161d 0x108c59a4b0f8846 0x27b621189ec9623) (w 0x2d7a59ac42316b1 0x108c5264b3d8846 0x2d562118b54949b 0xbd2008c4230021))))) (q (q (q (q (w 0x108c00b42f58846 0x6e211801a802f 0xbda0dcc4230371 0x108c4ca42f78846) (w 0x2c5e2118b16932b 0x2bba1f7c42307dd 0x108c3cd4aef8846 0x278621189e08f37)) (q (w 0x1bd2161c4230585 0x1a8458844238846 0x2d6616d863e8deb 0x2d7e008801b0f25) (w 0x4400d80170f2d 0x8d430385a096f7 0xd2c4f04b8d8bb6 0x2cf44f08900972f))) (q (q (w 0x4043f049018696 0x4044154b9d915a 0x28c01f4ba18fae 0x2eae2e58bd29753) (w 0x2eb63f781011175 0x2f4610e82190641 0x2a843ea81050fbd 0x22f408087f097a7)) (q (w 0x124c1f5899697f7 0x165e2fc859687d7 0xcb24cbc2391755 0xa32420c21b1082) (w 0xa32601c2e705e6 0x20721c6c38f071a 0x5c00e481d972e 0xb0a5cbc0110036)))) (q (q (q (w 0x4743cc42c382ee 0x2ff2602c7d5021e 0x5c5af4c09861e 0x304e1c1828c96bf) (w 0x271a60ac30717f9 0x306e2ea8bfd0cba 0x9e260ec2550651 0x7f440e4c039806)) (q (w 0x4d4161481d8d32 0xb0e1c38c12826b 0x1eaa10bc3c5042d 0xe421e2c1430292) (w 0x4d2609c0f101fe 0xe3c4fd41358032 0x305c570827c9843 0x104c1868c029847))) (q (q (w 0x178c12a8c1b17fa 0x1a5424a85849807 0x30963508b169837 0x2af61c68abd0519) (w 0x309e10e8bfd10ed 0x30b657c82e31529 0x30be10c8a63109d 0x30c60a481431235)) (q (w 0x174c428c8510b65 0x30d657085b09867 0x30de41080fb0ff5 0x1fba31ec7190c79) (w 0x2d5261cc81501f6 0x30ee1838b4b12b2 0x162618385890acd 0xbcc601890304f1)))))) (q (q (q (q (q (w 0xb145708467051a 0xcbc2e989a7138e 0x300e196830d0cba 0x2c3261ec5d30cc9) (w 0x18842d84c3f846a 0x125c250885c9883 0x276e0f689da9887 0x193a622c56110b9)) (q (w 0x12144eb46238c46 0x17545fb49d7953e 0x29f653e867497ef 0x275a623c9a10b41) (w 0x1e424ebc51d03ca 0x271454f4c498e4e 0x168401d89a0938b 0x21c5fb49a18b46))) (q (q (w 0x1c0628d8700810f 0x6a35fc4150d7d 0xe7a5fbc52d0a6e 0xd744574c4b9892) (w 0x200c0af4c4d900e 0xf061e0815e989f 0x1032628c3df148d 0x81c6164c539612)) (q (w 0x315612a8c02985b 0x30ca62bcb850eb1 0x1b7c0ae4c3384aa 0x108e1c6842298b3) (w 0x108a62dcadf076d 0x11a442e442386b2 0x2a961de8aa498bb 0x317e0f4848b0af9)))) (q (q (q (w 0x31864f083a71629 0x1e1a631c6b306e9 0x31960f3807705be 0x1d62633c38f0661) (w 0x17743324a97952e 0x31ae0bd81a498d3 0x31b610c821b04e5 0x9544e3841304f1)) (q (w 0x308c162832e98df 0xe7a638c25504fa 0x7b44e781ed05be 0x14d442e49cf8916) (w 0x310414645358a56 0xe34198865d061a 0x18dc38c857a98e7 0x31de4e2857298eb))) (q (q (w 0x2cca1d2c3bd0749 0x175c4b04c79890e 0x7a443a4c7b8b9a 0x7a454e898b18fb) (w 0x20ec5778816953b 0x295a3e5c8730f96 0x1e6a439c3e50496 0x2b5e03d8ad710c6)) (q (w 0x7e41d6834b05e9 0x25f459e41f98712 0x85e1d8821698ff 0x32063ac86c91019) (w 0xa32641c6250519 0x2b142d14c858176 0x16ec4c14ac58b3e 0x9042d14c8792d2))))) (q (q (q (q (w 0x278413c4c8987a6 0x8ec5d549ff93fe 0x1da42b94bab87a6 0x32362d389689917) (w 0x16ca647c2bb1049 0xe244be4c35986a 0x299e1e78a669923 0x17ca30dc61b0c39)) (q (w 0x17ce23985f707ca 0x2912649c38d038d 0x124c0664a458b8a 0x33415c8302992b) (w 0xe343e042b981aa 0x1d40f38bce992f 0x326638f8398979f 0x326e30785410d11))) (q (q (w 0x32760f5807b14e1 0x319a64fc1eb14d9 0xf7c5624c6784b2 0x1ec0ee87869943) (w 0x328e11f8b0c8f0f 0xdd2547ca8f15a5 0x11421bac3791802 0xf3c2a0849d0156)) (q (w 0x7b44ec43798c1e 0x30060ee89dc893b 0x30aa0c5c5090315 0x1a5402e4509860e) (w 0x25604a83ea80bb 0x26d21e5c3b10795 0x87442043eb8cde 0x26d61038c249083)))) (q (q (q (w 0x2d9a612cbd11571 0x2f4453a4b678aa6 0xec61d88a6094eb 0x2d52530c5d518dd) (w 0x42c09a4b5597a2 0x4d62e089708217 0x30ae0f3807702c1 0x3112637c6590661)) (q (w 0x2cfc55e4c458ab6 0x92c4f24abd871a 0x2cfe0ee815a93cb 0x1f52652c17b0385) (w 0x313a653c1e503d6 0x9ba627c07503ce 0x2e464a4a8f951e 0x2c1e58387e8992b))) (q (q (w 0x1c2a654c4970b09 0x2912167c2d7059e 0x1f52608c5871822 0xb146114cab86c6) (w 0x22342df88bc995b 0x20364f7880c995f 0x2b52658c1d11089 0x18f42bd4ad587ca)) (q (w 0x32ce40686de8c7b 0x15ec65ac98b02b5 0xd740f187d4996f 0x78e3ed81f90f62) (w 0x73c65cc35d0fa9 0x29c20f1c1e30fae 0x2daa65dc07b090a 0x86c1964b6b8722)))))))) (q (q (q (q (q (q (q (w 0x9641464cbd843a 0x325e65e8c96997f 0x300a660c46101a5 0x271a601c255184e) (w 0x309e2e98c3300be 0x1b8a619c2b70519 0x30ac03b848918a6 0x330e3498c3c98a7)) (q (w 0x271a662c2d70fed 0x2fe2663c3bb076e 0x50c663838d0466 0x32b413e4cc98292) (w 0xe6c66283a0995b 0x21066488840998b 0xe82648c6b91989 0x2da2148c31f0522))) (q (q (w 0x8145b44ccb83f6 0x163432389a696d3 0x5c00d83b48c8f 0x33361ed83d5085e) (w 0x6e400d83b9099d 0x6e621780170022 0x2c82217c05f065d 0x1ac437b4ccf8fee)) (q (w 0x24ac2de89228def 0xddc36a47078e0e 0x2762668c3a10736 0x1ee24ecc48505b6) (w 0x30223dcc2db05be 0xc341b34c09826e 0xd9e63783310d12 0x332344ca531165)))) (q (q (q (w 0xb0c3e048b3816a 0x30462e28c1099a7 0x1dc4964cd58c06 0x37c1894cd78fa6) (w 0x2c0a06fc661099e 0x199c0584cd981f2 0x2a6c30f84cd199a 0x188a266c60315f6)) (q (w 0x188e1a58b3d05ee 0x336e0ee822919b1 0x33763e8884904dd 0xf7a09ac1351249) (w 0x71a66fcac5083a 0xbac59e4ce180b6 0x11fc23a841a85d7 0x20640ef87f299c7))) (q (q (w 0x11fc290857c99cb 0xdec165839e99cf 0xbb6176828c99d3 0x14a2461c8c31899) (w 0x1fc0b547438e86 0x2db60388b6c989b 0x179a038c07113d1 0x8842d285a70b0e)) (q (w 0x18fc13783bd0bee 0xff416e80791666 0x27a612e85b48bcf 0x24a62f585ed1251) (w 0x103420380270799 0x3f40778390879b 0x110c220859e9667 0xe0c58a4ceb8956))))) (q (q (q (q (w 0x48c3cc4b1593fe 0x23de16e88f699db 0x3de07b8a090d71 0x1692504c25515d9) (w 0x23ea677c24107b6 0x8aa678c68f0d2e 0x163c1374cf388ea 0x121416d8ad316b2)) (q (w 0x163e35a8b0909a2 0x1ece0f281ed0f65 0x1e7a4e7c37d139d 0x1b94268872513ca) (w 0x18d24f2c2db0dc6 0x12144944b598786 0x146c553492992ee 0x16fc1e18594954f))) (q (q (w 0x13c44bd45958452 0x2524274897a99eb 0x2d8630f8b6099ef 0x33e60e8837d06fd) (w 0x33ee0a3814f0e9d 0x33f643e8b491499 0x1a343d7872710d9 0x154c1ab88f506fa)) (q (w 0x17b467e814d107e 0x25b22f6c9570fea 0x17b44a44cfd97fa 0x154c60689388bdb) (w 0x33ec41f871b03a6 0x20c4518cfd029a 0x1c6e18389490bd6 0x143c25783db0eb9)))) (q (q (q (w 0x154c60689a31272 0x53467d883f03a6 0x3ac553475d8bd6 0x25ec2718c3b1272) (w 0x1c6c3ae887d0bd6 0x25244ab85ed12fe 0x143c26145ed8fea 0x25dc1ff89c3024e)) (q (w 0x32ec538897f0dbe 0x1ec2f58c0d02c2 0x228c080859512c6 0x2edc4bf43ff9182) (w 0x206c47a8aef0d26 0x77c0f5883f0f9e 0x21f41ff81d303d2 0xffe460810112f6))) (q (q (w 0x1c6e4e18b41024d 0x27944bf86df12ee 0x23d40f589df02c2 0x53426e865f0f02) (w 0xffc2a48553107e 0x24e4080859512c6 0x2304451807b09c6 0x174c4e343ff92f6)) (q (w 0x1d7667e865d12da 0x1d724f2c25512d9 0x121465b4b41829a 0x30344bf885512ee) (w 0x4b427189390202 0x20fc0e985530eba 0x23042f583ff1682 0x2bc44b143ff92f6)))))) (q (q (q (q (q (w 0x25b43b58c17146a 0x21544bb84850af6 0x138c49c8c0d12fe 0x2794500475d8bd6) (w 0x27962a48553107e 0x206c47a814d0845 0x74c0ef81eb107e 0x1d7643e89e50eba)) (q (w 0x152428d848514a9 0x1a7426e897f12ee 0x1e04577865f0d26 0x1f3c40d88f5029a) (w 0x7a40ef81eb107e 0x279643e85eb03a6 0x143c28d812712fd 0x2c245748977098a))) (q (q (w 0x58436f86e31386 0x4042ca896313ca 0x228c03d84e31272 0x25ec46083ff0eba) (w 0x4042f58aa687ff 0x258c38d86de8ebb 0x228c03d859502c2 0x24e4080892710aa)) (q (w 0x308c4b6471b9182 0x28d457488a31842 0x2a1c3c6876b12c6 0x30841a8478d92ee) (w 0x279453688a293cb 0x25dc3c6851d1036 0x4043ae897f0e36 0x20fc0a684e31272)))) (q (q (q (w 0x249c460887d0aa6 0x2b344bb475d87ca 0x49e451812700f6 0x95465684d9065d) (w 0x13323c6c85512da 0x4044bb89390d1e 0x1b9c51a816115d2 0x15dc3b9876b12da)) (q (w 0x228c093807b0a1e 0x49e1f288c10f1a 0x133660684e31271 0x49e2f5812712fe) (w 0x1c6a266c5eb0999 0x1c6449445eb89c6 0x25dc24285bb0af6 0x258c266897f0bd6))) (q (q (w 0x49e493875d024e 0xbd4234845f0cf1 0x2b40308b4d0e9e 0x1e04197830f061a) (w 0x1f3c47a814d0712 0x74c0f481eb107e 0x249c1ff81270396 0x56a030c97b10fa)) (q (w 0x13b403041278202 0x33dc4ab85ed12f6 0x23744a48cf50fea 0x257c34d898487ff) (w 0x136456f83f8899b 0x16c42d9832d0c3e 0x2cd41a382f68bd7 0x312431d45ed86a6))))) (q (q (q (q (w 0xa2e14581848e33 0x106c09781310721 0x1d3e4f98ab28e37 0x1d760f381d10f69) (w 0x612145c0190515 0x2f1414641858672 0x13741fd835b0586 0x4c070818301ce)) (q (w 0x81c14580e1830a 0x12d45eb842703fa 0x382073c55909ce 0x2f5c27384b5084e) (w 0x2dc59e40e18ab2 0x269432383308307 0xfec0c184ad00b2 0x5340e384dd00b6))) (q (q (w 0x12d421084270712 0x1641ae80e080b3 0x14ac34c858509ce 0x39c27488870ab2) (w 0x38627c894f00b3 0x334c09689f102ad 0x55e4f8816081cf 0x1fb448f80f900ee)) (q (w 0xd5c45c88130f8e 0x82c10681cb00b2 0x76c0ab40e181c2 0x21243f68bd30307) (w 0x13cc27c84fb1262 0x226c3cd87c7129e 0x21ac45c88131202 0x38402c869906ae)))) (q (q (q (w 0x137c49f405986ba 0x253a0c2c4e901c3 0x6160c2893109e6 0xcac0748383030d) (w 0x7f618784b7028e 0x2cf2145c4e912e5 0x1a6448083a313f6 0x24b41e18b308673)) (q (w 0x2c244b487d31306 0x246a1c1c1590dc6 0x9e21d1c5b904fe 0xe0a295c27f012e) (w 0x335c4b9859d182e 0x93c27384d90746 0x4b40a783ab167a 0x27455081fd0672))) (q (q (w 0x24043cd81cb06ae 0x16434c8c2d103a 0x221c2748185097a 0x119c327405989d2) (w 0x13a402c87fa813b 0x253c661894680b3 0x39c4a3405980b2 0x204c45c8aa103b6)) (q (w 0x21ac1ad835d06ae 0x13e456b879b0f8e 0x21ac02c87ed1136 0x60a073c94f030a) (w 0xd5c463418380ea 0xd744108c370306 0x1f4c07384e9030a 0x16520c1c0e709d2))))))) (q (q (q (q (q (q (w 0x1e6c0c141858202 0x22a407384e9110e 0x16607384e900b2 0x16fc0c1c4e71259) (w 0x13a402c87fa83b7 0x86c65f405981ce 0x225a073c5870b6e 0x253a0feca6b1092)) (q (w 0x16419cc4fb09d6 0x1a321c1c8e300b3 0x130a1d1c54f0c32 0x1b9c07f8161004e) (w 0xeae3b489c30ee6 0x191e0a781470769 0x193e1838c310661 0x1a662c385c70b5d))) (q (q (w 0x3a21c2c35b0709 0x1e3625b830f028e 0x3ca2f3c4890bcd 0x1a74588479b82aa) (w 0xc7618e87a68f6b 0x5d23e7c5c70b45 0xa0c12c87c1058a 0x206e34e8b168feb)) (q (w 0x28741d6830d05ed 0x20fe2438a3a903b 0x136a43ec0dd02a1 0x174c5fc48a383ce) (w 0x9fc179838c91eb 0x249e0198a489203 0x40e20e84410205 0x9dc3be808f198d)))) (q (q (q (w 0x19323becc0904aa 0xcd44f686a90c2a 0x294c45c83210d0e 0x185657d86630652) (w 0x1fb445c80831135 0x117c2798615187a 0xf8426780ad01c6 0x1074006846715f6)) (q (w 0x37427a805f07f2 0x50c27b839501ca 0x86c10f85b28c2b 0x24a62eb8b7c8d0f) (w 0x24e610f821b0b6d 0x3c00c87950f25 0x25264358795802a 0x1f6a4abc2db0eb5))) (q (q (w 0x180c52247db9292 0x86c00a885092c7 0x11942ab4851843e 0x87c10c85a088cb) (w 0x25fe30785a48aaf 0xf424f2c47f0de1 0xf4610f82190bb2 0xdaa2ecc45f07f5)) (q (w 0x1b621b5c21f0432 0x272c5f949fb809a 0x292662581ae948b 0xb6c5748be3073d) (w 0x17fc3fb4a6b83d6 0x255e4ab8a4894db 0x5400c800f0f2d 0xf94535875a954f))))) (q (q (q (q (w 0x642d885b70ba6 0x87c10d8015001e 0x174c4ab4a6b8fb6 0x5400780190b72) (w 0x1a1a4abc7db03d6 0x29ac30b895715c2 0x221c143862d154e 0x1e4c5ea882692af)) (q (w 0x3c10e801906fa 0x1e3c1b9821b002a 0x255c00a8019001e 0xf94574875a843b) (w 0x21dc2d889390ba6 0x26ac51a868d0c2e 0x74c2bd87670ed6 0x87c10d87950f32))) (q (q (w 0x20c42a98373090a 0x87442b897d0712 0x540078793110e 0x322a10ec86b0032) (w 0x1e56242851b16b2 0x86c43b85d11869 0x18b448d8287043e 0x218c00a800f0032)) (q (w 0x27bc117421d843a 0x21bc274886a843f 0x110406a421d843a 0x18a2117c3df0896) (w 0x79c43a4287883a 0x5410e891a904f 0x2af200ac019001e 0x13a448d421d829a)))) (q (q (q (w 0x24e6278891a90eb 0x6c40f589579832 0x107c212842b10ea 0x319c1a84875802a) (w 0x17943ad458d8b1a 0x290434c85d30ec2 0x28d434687970c2e 0x15ec3b3876b1356)) (q (w 0x138c3b28771090a 0xedc1dd855309da 0x20c41be8875002a 0x25f62e98cc68d33) (w 0x13a40d84a6b8f2e 0x10942158699154f 0x29aa34cc015083e 0x3c44fd4a6b802a))) (q (q (w 0x1704574879d02be 0xb6c084807b1976 0x1c1451a8a6b0eb6 0x15ec3b9876b0dce) (w 0x6c43b28771090a 0x13a42a484ed09c6 0x1a640d3814d09ba 0x10941db842b075e)) (q (w 0x21d400a83b9083e 0x1e5c2e985ae875f 0xedc1dd868d0c2e 0xebc3c94699802a) (w 0x109420f89571236 0x1ae21d7c0150856 0x246a43ac0f101fe 0xb0431449578b8e)))))) (q (q (q (q (q (w 0x1e4a4fdc5b30b5e 0x159c3f34a6b84b2 0x2b3627187710202 0x159c3f38b131429) (w 0x17443b2807b159a 0x1e4c12a875b1236 0xebc5cc824b14d6 0x24e43cc841f0856)) (q (w 0x10944fd89570ec2 0x18b41dd8015076e 0x154c0808a7094d7 0x6c43b881cb090a) (w 0x198c27484e3075a 0xcbc03d814d1062 0xebc5cc85d10eca 0x27ec1b9841f0856))) (q (q (w 0xedc53585b71816 0x18b400a84250776 0x246c49c87990eb6 0x6c44be891a8363) (w 0x22120d8c793002a 0x246c2e9875b09d2 0x27ec4ab81b10fce 0x1e6431683bb076e)) (q (w 0x10ac212841f1272 0x27d20d8c797002a 0x17943b0488580f6 0x1e5c30b875b15f6) (w 0x26ac51a868d0d32 0x12142bd87670ed6 0x13b427187650ee2 0x1e64418855303a6)))) (q (q (q (w 0x6c60d88141029a 0xbd406980b71529 0x1d6c04c8a9d0f6e 0x14bc5cb81f30846) (w 0x1e043f3830d0202 0x1e6425587711702 0x13b427185490ad2 0x15ac0d884dd09e2)) (q (w 0x2e641dc83b70c5a 0x107c2158425075e 0x10ac2128aa7002a 0x246c3c98015083e) (w 0x16ec1e184c88363 0x10ac0d88be8875f 0x108e00a841f084a 0x17a214ec2990539))) (q (q (w 0x13262db85af04aa 0xfcc330850b0035 0x240b045e98b0e 0x12cc1a2400982be) (w 0xe3432744b38d7a 0x2b9c523464f910e 0x43408c878e8d33 0x4dc09f878e8eb7)) (q (w 0x19dc5118b70826f 0x119c326467783ba 0x136e0f684da8ec3 0x9ba3b2ca4d0d51) (w 0xfcc5b046af8d5e 0x1ede0ee8cd88ee3 0x167a3f3c69d14e5 0x175e2eb88318c0a))))) (q (q (q (q (w 0x136a174c2e91529 0x57a05fc487017e 0x42024c06b0092 0x123226dc53d0a62) (w 0x12362be857708ae 0x692085c1ef0215 0x161c3e7436986d2 0x24e62b18ccc8f9f)) (q (w 0x1a403d843d0795 0x5840cb84c3178e 0x1b9436d875716da 0x7545cf43cb81f6) (w 0x1b6e28d86688987 0x26744abc51b0ce9 0x15f42a68ce292fb 0x4c41c8897d0ed2))) (q (q (w 0x1b6c5c781091656 0x22e2084c51b03d6 0x25f645a86db89da 0xfa61f783e90021) (w 0xfbe2bd898b1655 0x2d1a4fac37d1449 0xb141464a2380f6 0x2a9e10187ba94d7)) (q (w 0x7ac566c4f10fbd 0x2b9e251890a95af 0x5d2588c12d0781 0x2cc626c87f515c2) (w 0xdcc4158553137d 0x185c5fe8c1d029a 0x2cc44e385b50cba 0x2b5c2e988ad04aa)))) (q (q (q (w 0x22fc4648cc3115e 0x25f446284851172 0x245c1de83ea966b 0x2cd21f5c51d16ba) (w 0xfaa59ac8c910aa 0x25f403d88c9152e 0x18b40ef8b35111a 0xfae403815517a6)) (q (w 0x14741f585431189 0x25f403d815517a6 0x201c0ef8b35111a 0x2a5e27188b887d7) (w 0x22e41f584e3116d 0x22f21f5c8b9159a 0x2a5c45b4acd953e 0x270c57d8acd1683))) (q (q (w 0x15f451b87690c2e 0x121459a888d0b82 0x2a7a566c97d118a 0x2db639b8b479386) (w 0xb6c45c8ad71599 0x2b3659a888d118a 0x1e7425f80490011 0x1ec0f586c502c2)) (q (w 0x12142e088b10fbe 0x1c14373888d05b6 0x13c43c58a350f22 0xfac0c688b917da) (w 0x22344be84850b82 0x1b41f34009966a 0x12142e08af115a6 0x2b5e56b88b896fb))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c3b682d30af5 0x2df2169c73f1612 0x146456487290e5e 0xff446088b10a22) (w 0x2b5c1698b41117a 0x2430b861915f6 0xb6c4be8485159a 0x2ffc59a888d118a)) (q (w 0x63446140099192 0x22fc464800907d6 0xb4e27488b88013 0x19da004c0091176) (w 0x2a8c48b43eb8a4e 0x19441538a6a8cef 0x249a394c3350ca6 0x8ec2d085a30892))) (q (q (w 0x270c1de84c09163 0x22f42fb87691536 0x146c3ca8a550ae6 0x1e5645f84850012) (w 0x230628d8a5b0ae5 0x231a3cac795116d 0x25f446348c3970e 0x249e54b88c69193)) (q (w 0x288c17b8a99100d 0x13c45bf87df061a 0x213c2a988b91056 0x2b24461888d0d3a) (w 0x22dc46388ad0fce 0x206a52dc3fd124e 0x5c44038487154e 0x2234427807b1446)))) (q (q (q (w 0x230c65780090a36 0x231c45687e71592 0x296c1fe8927116e 0x5c433587de82e3) (w 0x5c6463897d118e 0x109c2348231038d 0xcbc26e80ad169a 0x2dfc1c4814d0cbe)) (q (w 0x1e542a485531056 0x22b40b888c509c6 0x232445c83fd118e 0x8c61748af882e3) (w 0x231c0b884e91175 0x1984285866c82e3 0x5c445c4345868a 0x1e5618880e882e3))) (q (q (w 0x333440dc6051301 0x230e65a857c911b 0x1aca464c14d09b9 0x70a493c07300d6) (w 0x1e9a4bec14d03e6 0x296e0ee867516ae 0x29ae2a9837d0d19 0x2a5e2a981d30af5)) (q (w 0x197e32f832509b9 0x161c2e482c10b65 0x189e313862907da 0xf9a3b8c5c50ee1) (w 0x2a8e203840f008a 0x15ca10ec1f10439 0xcb22b9c54f08ea 0x2dd2553c30f028e))))) (q (q (q (q (w 0x154c5e641818302 0x2b362988af29593 0x31ca56bc53118d5 0x2bce12a85cf183e) (w 0x34257cc1e91761 0x138c4634b35816a 0x2d361ed8bb29683 0x28ba39ac4750e69)) (q (w 0x18a25abc7691386 0x172c61f4b75858a 0x112c1ef4b7d8b0e 0x270c5594b97806e) (w 0xcd414d8c329733 0x174c4008a628537 0x239a400c23704aa 0xb6c5f6826d0c2e))) (q (q (w 0x7f60fe815c91cf 0x22e43f680f91025 0x2ec60f28c28973f 0x11425dbc14d17f9) (w 0x318a053c3d7014e 0x1aca228c12f0262 0x252a359c12f0262 0xb141984bc587e2)) (q (w 0x2f5e12c8825179b 0x28ac19a80e5131d 0x260a515c3070b0e 0x23ec3fd88a907d6) (w 0x16825f1c93f1042 0x2fce11e8be9854e 0x642c38259051a 0x2adc1464bf99456)))) (q (q (q (w 0x28ac5fc85b117e6 0x6618385870032 0x90464489a11689 0x544b188829457) (w 0x161c5f94bf98432 0x97456f85b297e7 0x643c783070b0e 0x28ae18385871456)) (q (w 0x5444183d110a1 0x3334418801687a3 0xcc41a086610962 0xc1c2d683f900be) (w 0x161c5f3872b051a 0x16b630f8a2b07a2 0x20c62d18a210769 0x97441882410f1d))) (q (q (w 0x161c00c85ad0b66 0x20c22d6ca2b07a2 0x16bc12e83b70482 0xf4400c85870b62) (w 0x108c3c248519456 0x302e418824115bf 0x16cc02f8bd715c1 0xc1c2c38c0b04ba)) (q (w 0x214451583d10032 0x2f14644878e87a3 0x161c42883d10b5a 0x199448d43d18032) (w 0x167c2d785ad8c82 0x302c1208bc1076e 0x20c62c380191062 0x16c43208665110d)))))) (q (q (q (q (q (w 0x86c00a88830aae 0x252a10dc5871062 0x187c309455787ee 0xf642d08011069e) (w 0xd3e2c383b51782 0x9040d885ad0f09 0x28b41a785a30b3e 0x1a1c12c8bf3051a)) (q (w 0x6418385b30b5e 0xd3e2c383d10aae 0x96462086810c25 0x28b425a828d0cc2) (w 0x168c2d083d90022 0xc1c5f983b70482 0xfcc2c385570032 0x2e9200cc3d1069e))) (q (q (w 0x64007821906d6 0x155c10d834f07da 0x220a00cc58707a2 0x183c3364015802a) (w 0x260a10dc4210682 0xd0600c85c50b8e 0x25fa1a7c4b5143d 0xdae120801107b2)) (q (w 0xdac1dacaa70361 0x16a41838587069e 0xd041f983f70032 0x2a9c58e8c5a86d7) (w 0x16a42e28015060e 0x2f8c4c343d18032 0x16a457645ad8bee 0x171c2d646818032)))) (q (q (q (w 0xf4400c85c50b96 0xf642d243d186d6 0x210c33045ad8482 0xf442d681b1096e) (w 0x10841fb83070b0e 0xf46340834106d6 0xf442d6c3870acd 0x642e280150d02)) (q (w 0xec5ed85a487a3 0x2a9c62d8241168a 0x171400a83070b0e 0x1e1a340c0190b52) (w 0x23ec4108c3705b6 0x1a1e3fd88a9125a 0xdae1b583d10d01 0xd041b585090769))) (q (q (w 0xd0600c85a907ee 0xdae00c85c7129d 0x156c0e043418682 0x50c1db43b582f6) (w 0x8f41c6833100be 0x4211ec3070482 0x2d346778507089a 0x14f411e818687a3)) (q (w 0xf5410d84cf0b4a 0x12cc19885e90a16 0xf441db81470d7a 0xfcc25787a90cc2) (w 0x16a41a0836b07ee 0x171400a83070b0e 0x14ec336421b8032 0x142c25783d5099e))))) (q (q (q (q (w 0x19b41b28186847b 0x6c235856501ce 0x12cc26e850b047a 0x198410d81470d7a) (w 0x61e2c38307095e 0x2f6a0d8c1b10f09 0x2d34677867f089a 0xd062358b74847b)) (q (w 0x97426e85b70662 0x48c11e436b829e 0x6c40898186847b 0x12bc330836b047a) (w 0x642e283070b0e 0x9645e641878436 0x54183828d01ce 0x6c610d80190b8a))) (q (q (w 0x253a073cab701cd 0x61e00c85c7030e 0x8f633684270c51 0xdae44d893b1299) (w 0x39a1e8c13f1671 0xc1c1a3856706a6 0x86c00c85c5002a 0xd1e0a78b3881cf)) (q (w 0xc1c28483d115bd 0x6c2226c0190b8a 0x11320d8c34d06be 0x47456f444d821a) (w 0x11345aa44b3821e 0x642e38509112a 0x6c4343444d81ce 0x260c0c3893f0b92)))) (q (q (q (w 0x171c2e5844d0b8a 0x32c20d8c0e70032 0x88412086af1862 0x16e40d8812d14c6) (w 0x23ec2e2898305b6 0x11343fd807b01ce 0x171c49685cb1152 0x16920d8c0190b92)) (q (w 0x18e406685f7172e 0x185c102805100ae 0x20842db895d0966 0x92c23984850442) (w 0x239c59183dd0fa6 0x1ad439285e70f3a 0x1b8c37284d11612 0xb6c2c3812d02ba))) (q (q (w 0x24b4454807b1306 0xdcc1cc424181d6 0x1c943ce824b0662 0xc1c37186e509a2) (w 0xa721ccc98305b6 0x2a420e80d107be 0x16dc327862901b2 0x474259825d016a)) (q (w 0x1f4c422882118ce 0x30ac0e581d103ba 0x3ac120839902c2 0x11343fd807b0362) (w 0x161c454892d11f6 0x17142e485b9060e 0x86c00c85cb0b8e 0x1efa00cc0e7030e))))))) (q (q (q (q (q (q (w 0x39e424826d0fa2 0x22e44a885ab1025 0x16ac40741879262 0x27b20d8c91d125e) (w 0x44c676421b861a 0x4e609c8c4c8483 0x15dc2bd8513020d 0x5e40e24107886a)) (q (w 0x4de0a08136838b 0x9020c0c3110301 0x14e45b442418236 0xe662e28b60853b) (w 0x1ca21eec4b11599 0xe244be44358536 0x12c65e88c3a889b 0x188a283c1f11579))) (q (q (w 0x1a842f6450b8d2e 0x40e22481028a77 0x2f3a224c00f15e5 0xb64627453d85b2) (w 0x7f60aa81fc8b4b 0x163a05fc1ed017d 0x4044f5458f8b7e 0xedc07183288bcf)) (q (w 0x31c412a8cad178a 0x38e00a8587182e 0x2b7a2f4c4bf14b1 0x30722f6c30f1756) (w 0xf3c40d46238586 0x12e618784b8879f 0x2b7a2cec59d1849 0x5ec0bb86398022)))) (q (q (q (w 0x265c11c8c468c9f 0xa0c1b6467f8b0e 0x1a06274894486db 0x168a343c2c30651) (w 0x27222d1c5c907a6 0x2a522e4c5870b92 0x12a4265438b8716 0x1a8649382808997)) (q (w 0x251a0e0c1770381 0x13a44a346bd8516 0xc345c6828c8e53 0x7bc65247858cba) (w 0x54c6648c1c8f3b 0x274a0a9c00d1522 0x13a44a847a98b7e 0x1ea658987a88f7f))) (q (q (w 0x2b623e8c3f913f5 0x53442381d1158e 0x14b42864831825a 0x29842f5450d82f6) (w 0x2cc448145eb84aa 0x27844ff846714c2 0x197418689a7138e 0x2c628446784aa)) (q (w 0x161c4fd825f083a 0x211e3128a949087 0x1e0a219c2d90865 0x1efc4c347838ef2) (w 0x7dc09c485192be 0x254427889868273 0x220e183832c83ef 0x1b7a44ac4f112a1))))) (q (q (q (q (w 0x240e0b088e79732 0xae28b85250055 0x1de63bc87a3163d 0x2c521b8cc1306e1) (w 0x1ec4c647a384aa 0x252e5a088b69277 0x1642432c8650ce5 0x16462fc85bd0ef2)) (q (w 0x252a3bcc1eb175d 0x2b543e7494b8a36 0x2c8c125822114ae 0x1ec51a8a4f04da) (w 0xbb617c82ec92fb 0x244038bd31379 0x22ec4a58008900f 0x262447b494b85a6))) (q (q (w 0xb443de8bbc91ef 0x2fb44be878a8f7b 0xb6c2428afb0c2e 0x7ac544478b8b82) (w 0x5c445782d31176 0x2a9445e497f8012 0x267454f84c10ce2 0x138c45b894b1386)) (q (w 0x289c2d046718012 0x22f24c6c607171a 0x2a406a898d14fa 0x155c10e81f105f2) (w 0x11cc24385cd0f76 0x1da44868779118a 0x213c40388ad0ce2 0x2445b8171115e)))) (q (q (q (w 0x25fc2a9882b0a92 0x1f7c45c84e31296 0x1eee16988bb116a 0x7ac0dd86710ed1) (w 0x5c445782d31176 0x2600484e3116e 0x22b40a68a171191 0x242a485531056)) (q (w 0x196c32e82d31176 0x1f7c45a87bb1172 0x301a004c8bf0cd6 0x1b6c00441718466) (w 0x5b6054816c8013 0x231a169c0330c61 0x11a42fa40098012 0x18c62b380088beb))) (q (q (w 0x25021abc3570011 0x13d41f0466b8a3a 0x77440143e1899e 0x32b41944671967e) (w 0x2d5c2be46db84aa 0x25323efc51b0f77 0x13b44a648038282 0x91c0868ade900f)) (q (w 0x21043da894c9057 0x218c3da484189da 0x1ed64fb88411256 0x2e1c5398083112d) (w 0x21063f4869d1242 0x2344427c5df174d 0x1ed600487b511c2 0x24aa456c51b0989)))))) (q (q (q (q (q (w 0x44456f4807900e 0xb0c46a48af823e 0xd6c18a8186916b 0x13d41d688b506b2) (w 0x24c20c3c4ed0d3a 0xbdc1a5895113be 0x21ac27684f5030e 0x61e3da880709da)) (q (w 0x20741c4877b1065 0x28fc407836f125e 0xc5458b8a1b132a 0x61c46888630d3a) (w 0x1fb20c3c8070f6a 0x61c1a5c7e909da 0x13b44a1418793ee 0x247a1b7c18709f2))) (q (q (w 0xdbc49087b589d2 0x154c5c94187830e 0x2076271891e86df 0x218e40e85ab1239) (w 0x29cc36f880d1245 0x80c49087c318fa 0x404431880f040e 0x225c34e881d123a)) (q (w 0x49a0c3c187170e 0x2492406c1011966 0x61e0c3892f17fe 0x1c0240ec4ed11a9) (w 0x213c0c347018202 0x19920c3c9f70696 0x13a4420434b8bbe 0x61c004834b123e)))) (q (q (q (w 0x61e40389f70d3a 0x1d121a5c55b0a19 0x51c56f450d8a9a 0x61c4c1455b829e) (w 0x24550862a8bbf 0x14c028832e8c57 0x7de0fb87fc80a7 0x201e28d85231021)) (q (w 0x184a420c69d0c51 0x161c3e785a107aa 0xc7433943d58b8e 0x280c5228716863b) (w 0x2d7c33083430636 0x24307867b0d06 0xd0e12183d48637 0x364314846f0e79))) (q (q (w 0xf2c39243d58506 0x1e2c44743cb96e2 0xa24189834e8d07 0x97c3b78ae116be) (w 0x161c650800d0016 0xa0c532425f91aa 0x97c20e860f0c52 0x171c549425f8b0e)) (q (w 0xd3e5c88a868627 0x198418d83111905 0x88411d8793096e 0x214c54d87cf0cf6) (w 0xc4c4658b9d03d6 0x238424288d30fc2 0x1a3c12f86eb16fa 0x15ac52084f1160a))))) (q (q (q (q (w 0x2c6446a85c70b0e 0x1b1c538431191a2 0x33ac03280d103e2 0xaec16382790a56) (w 0x20241a882510c4a 0xc441de8b970fb2 0x238412f84850dd6 0x214c5ce8b050d1e)) (q (w 0x171c2c38a410ad6 0xc4c46581eb11a6 0x2c6446a84f10fc2 0x1a0c470425f91a2) (w 0x1f842c3868f0d0a 0x232c46888d509e2 0x238212fc25f0626 0x1992188c8cb0f16))) (q (q (w 0x235212fc5c704be 0xc6e46b831389d2 0x71a12fc81d04be 0x1bb43f0468380be) (w 0x8e4004868593be 0x97c47286410b42 0x171c2c3831b1482 0x1afc33f46c7960a)) (q (w 0x19fe2e38587132e 0x2418d868511c9 0x161c36388b10cfe 0x97c4698b050b8e) (w 0x1a1638c83a08cff 0x234233fcb190cfd 0x13c427687e10622 0xc4633f888f0636)))) (q (q (q (w 0x138c3f089df11a5 0x239400488d509e2 0x20b235fc31b04be 0xb1c0e581d3038e) (w 0x13645708a3916ea 0x17041f2876f09aa 0x1a744708843090a 0x29042b5825f0cca)) (q (w 0x138c2e385870636 0x1f8427688d100f6 0x1b1e33f888f09e2 0xef4511834d1011) (w 0xc245168b5f1036 0x187c310872b051a 0x234446986c70622 0x13c427684e30fc2))) (q (q (w 0x161c18d8a4110a6 0x1afc33f888f0b8e 0x146c58d430991aa 0xc6c12f88e50612) (w 0xc262f886de84bf 0x7ac080831182c2 0x1e142f5431b80f6 0x2f9c634864518da)) (q (w 0x2afa1a6c5870b8e 0x3042217c25d085e 0x161c520834d0c82 0x20da33fc0190b8e) (w 0x2c1235fc81303e2 0x1e2c44d467f8cfe 0x15ac3548b048d8f 0x1ff233fc67f072a)))))))) (q (q (q (q (q (q (q (w 0x309c60146eb912a 0x161c11e86c28e33 0x641a182850506 0x184e3098a648687) (w 0x1b0e4c289df1279 0x171c2c388cf1481 0x118e23184aa8e57 0x2904231872b019d)) (q (w 0x12ae2b585c70b0e 0x18ea361c6c30ff1 0xb6c245882716e6 0x7ac16d86848e57) (w 0x26c443486be8d0b 0x1afe48286e70d92 0x1d1435f8759098d 0x1a14240847b0762))) (q (q (w 0x104400885030572 0xff41ca856b0ede 0x1f1c0f58905003e 0x185c49881010e56) (w 0x96424986288573 0x1f1c15c85b3082e 0x1fb449881010e56 0xc42fb84ed1136)) (q (w 0x168c54d8979047e 0x290430b858b07a6 0x161c33f85c714ce 0x204a15cc0190012) (w 0x34403281f10f6e 0x10fc3004411819e 0x122c395854b13fa 0xa6420887c7153a)))) (q (q (q (w 0xa3c586822112f2 0x11ac23786ff051a 0x319c31480d908a6 0x40436b88370286) (w 0x24c448282db03d6 0x161c2c5889b0fda 0x245fc866f0c2e 0xef4276830f0032)) (q (w 0x6415c8ac515be 0x171c5e2867f1482 0x2eac07142b98b0e 0x1c62071c5c70572) (w 0x161c12a8c171662 0x267c59842b98b8e 0x1ad4537863a8823 0x28c41b9839f0e46))) (q (q (w 0x134c3dc8c970f82 0xc0c20bcb370956 0x168458685f70cf6 0x185c5e08033006e) (w 0x155c58283951482 0x3284006856b09fe 0x171c33f82b90032 0x2d4c20b40378b0e)) (q (w 0x184433d89790062 0xdc54d87cf0bee 0x10742358ca10cbe 0x10442d989fb04b2) (w 0x185c2b58b0509fe 0xe542e385871482 0x38c00c82b90cfe 0x24ac18d88a6806f))))) (q (q (q (q (w 0x13b400c80090572 0xdc4a687f9127a 0x337a01bc25f07fe 0x1fd45868629047e) (w 0x1b5c41b813b192e 0xae444d894d05b6 0x6401b84fd09e2 0x171c2c38a410c2e)) (q (w 0x247a01bc25f0cfe 0x1fb44a682b90d8e 0xdc27b84f509c6 0x97c33f8ad104be) (w 0x6442a8cd4806f 0xc3c25b8b3681c7 0x171c2c385571782 0x108433688ed047f))) (q (q (w 0x299401e83df050a 0x2c14320859f0b42 0x642c385c71482 0xd340db87e701c6) (w 0xdc2e385871482 0x23b2071c25f0fce 0x1f9c07183df89da 0xa1c52040e3806e)) (q (w 0xe92143c5c70b0e 0x23ac47e8a470a36 0xe9647c88e9090a 0x17041d28ca31941) (w 0xe9647c88e91122 0x39c0e5849b1485 0x92c373870502c2 0x18dc2d9846f0f22)))) (q (q (q (w 0x17dc6508ae10c52 0xe9453286130606 0x185c2b5828708c6 0x23ac08085871482) (w 0x170400c8009090a 0xae4448807b11f2 0x13c43f184ed11d2 0x2ba2073c5c711da)) (q (w 0x17dc1f286370e72 0xa0c3128a6513f6 0x121444885c101ce 0x6427688e90572) (w 0x23e42c38a410c2e 0x171c47684f10fc6 0x138c01b825f01c6 0x109201bc03711da))) (q (q (w 0x107455f8a5f0686 0x171c2c3884115c2 0x39e5828693002a 0xb1452b842f07f1) (w 0x13d407382590c4a 0x7a438040e789c6 0x104c06789310f8e 0x9a459883f912a2)) (q (w 0x295c217812d0886 0xb1c3fa8a650c26 0x323c12c8625058a 0x2458286930506) (w 0x161c52080e70032 0x2e4c49842698b8e 0x34c43088070c56 0xea41d38ac1108e)))))) (q (q (q (q (q (w 0x1984072832b0f02 0xf4c20a8425061e 0x15ac00c84ff12a2 0x11bc0aa8b050d26) (w 0x3962e385871482 0x8f4072823f17d1 0x2afc3098a47050a 0x210457080d9083a)) (q (w 0x290400c80e704d2 0x38c00a85c70b0e 0xdc12f8b050d26 0x171c23386da81cb) (w 0x154c52a4269802a 0x1f5c28d84850bee 0x3cc3fc87e90b42 0x13c4276823f16fe))) (q (q (w 0xa1411e8a470dd6 0x9a4420841d0c26 0x161c5208ab70032 0x8fe58286930b8e) (w 0x3144143c4fd0fd9 0x198411f84bb001a 0x109c3098285047a 0x6455b8841083a)) (q (w 0x161c520826901ce 0x8f62e38b050d26 0x90c20e800b0fa1 0x2a6c3e78a470546) (w 0x303211fc5c70b0e 0x5ac0c481cb1582 0x11bc2d983250646 0x2104570842708d6)))) (q (q (q (w 0x184c2d082830bee 0xf6401e803b0066 0x171c2c38a410032 0xc3c1348b050d26) (w 0x1fd43144323861a 0xc8c628885f083a 0x6414384ff047e 0x9a407380150ad6)) (q (w 0x1a4c37585871482 0x8fe11e85c7160a 0x16cc4fd846b0cbd 0x8f443d823f0822) (w 0xdc13480e701ca 0x171c2c38a4101c6 0x13c44a1403784be 0x250a072c7ef01c7))) (q (q (w 0x2a52073cb050d3e 0x1f9c00a8b3104b2 0x26dc49985ab102a 0x1a7c00c8009072a) (w 0x8f62e384e3160a 0x8f42d7884713f5 0x20543f380150b0e 0x39c27189330b56)) (q (w 0x241ca89b70b8e 0x39e582869f0032 0x19cc2e0897d0f41 0x1fbc490895f05b6) (w 0x13a444e895b11de 0x13b42fb80e709e2 0x314c3e4423d9536 0x33ac08085c1019e))))) (q (q (q (q (w 0x23bc3f789331242 0xb1c274889d12b6 0x29dc1468c8f104a 0x183c0088667096a) (w 0x39c27880150b0e 0x13b427189790012 0x2a6c15182430062 0xf942e387cf0032)) (q (w 0x14f211ec23d07e6 0x24843e481010b82 0x256c47787ef1266 0x11bc06784e9113a) (w 0x9645a989fb01b2 0x13b411e85b30b5e 0xa8c12184e30062 0x2a6c3e7822112f2))) (q (q (w 0x39c00c80090b0e 0xcfa11ec5c709e2 0x27ac37e423f8202 0xf942d9824b0f3e) (w 0x1ec2e0823f0816 0x24cc49082db0202 0x22744ad88ef0fde 0x161c27484ed09c6)) (q (w 0x13c411e83bd0b8e 0xdc07380190012 0xfac409423d84be 0x253444d89310fda) (w 0x1efc4af423f91da 0xdac439840a84d3 0x1ec2f886fd0e6e 0xa1e4a6889b0b82)))) (q (q (q (w 0xa1a151c4fb1285 0xa1e48f8931077a 0x1f3c1108aff04dd 0x40403d85c1050e) (w 0x13cc27c8931123e 0x226c3f6894305b6 0x8f415188ed129a 0xdc07380190012)) (q (w 0x138c4a1423d84be 0x2eb2143c4f304df 0x1e9c364831f01c6 0x38e00489330ce6) (w 0xc72151ccf90fd9 0x2415188351742 0x11a41cc42a391da 0xcf429681c50022))) (q (q (w 0x4600c85810afe 0x7160048bd30639 0x1eda18ec1f506d1 0x1fac44c891d00f6) (w 0x4418e81c51022 0x13a4151838d11da 0xa3407184f909f6 0x86411089790072)) (q (w 0x24a42eb85f70c0e 0x640048a9b0f9e 0x161c2e38be701ce 0x461438ad104d2) (w 0xda201cca511285 0x38e2d089a10c0e 0xf414c8a27045d 0x1f240e580e3181e))))))) (q (q (q (q (q (w 0x1c7c36f88a302c2 0x24845cb8a8300f6 0x155c27687ef175a 0x29e4287803909e2) (w 0x23bc49985ab102a 0x441de8a51113a 0x6400485c7050e 0x2b44134858701ce)) (q (w 0x4601b825f047a 0xae436d8bc50bd9 0x97c008827d069a 0x2982008c5870b8e) (w 0x174c4e385b11226 0x50c1dd403784aa 0x5c414c8a53010e 0xe632e8c1d04aa))) (q (q (w 0xc1454883e30129 0x546308039071a 0x3074314841d04aa 0x92201cc65d156e) (w 0x21e00a86230eca 0xe413f8273053e 0x13f427a8255156e 0x13b4601866509f2)) (q (w 0xe62e980370cba 0x9e414c82b7010d 0xfc4209815311ea 0x197460e803913f2) (w 0x13e42768c03006e 0x174c00a866509fa 0x136438c403784aa 0xca4197865d138e)))) (q (q (q (w 0x9fa01cc5d304aa 0x95400a855b0536 0x2b844e3865d17fa 0x4401b8039058a) (w 0x16ec52440878ba6 0x25343f6891f03d6 0xb244a1894511da 0xe400a829a812b)) (q (w 0x17e443240e3806e 0xb2401c8373129a 0xdc33286910f7e 0x25447689450ba6) (w 0x199412a801518c2 0xdc01c861706e6 0x21e04385d30022 0x294c15083a901a1))) (q (q (w 0x25419a828c812b 0x14404b8cc70286 0x21c13f827304f2 0x3643328255002a) (w 0x19745fe8b7508de 0xe41628ae1138e 0x21e2e98011006e 0x331c34480350e21)) (q (w 0x59c09f87a304f2 0x1df4604813b02ca 0x271c32e8bfd010e 0x2dd457080d908de) (w 0x174c12a8015058a 0x21e00880370072 0x9e401a80cd0d11 0x5940b38c5b0f46))))) (q (q (w 0x543be8c090276 0x2844498403584aa 0xf8448f8945129a 0xd8c0d186a90f7e) (w 0x1aa2016c02d01a2 0xb42c1821106c6 0x37404a86230492 0x14ac1db82210286)) (q (w 0xd4071827f04e6 0xe43328255002a 0x11a422f841d0cb6 0xdc2e984d907f2) (w 0x2d80be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,53330676457503),(3,954875284611965093),(4,1474612),(8,16711999717),(10,1966243),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,702641815212294172),(21,20771459326487225480858085001590751248),(22,41377089719107598242314589365131878551),(28,9187518990185194250409),(35,1071983720276877513),(36,10330505465492771381255),(41,104465886683271),(44,139103321989303),(46,9335137996365679403184),(48,64987142326173496997847065),(56,10330415394599735599109),(65,1026920227352682521),(67,9187559544025068789929),(70,1117010917370028062),(77,900812294652559497),(78,77380144848943670346965168),(83,71334740884036637108084869),(86,1121523314164293729),(88,9445872513900143747292),(89,8191075032088661450767),(94,125355601207437),(95,3579082721601907925009),(111,5071162016309453935514758474547380),(112,136354543099988),(114,136904230830104),(118,2398355970353002627092),(121,16710795288),(123,8215069157966257656968425051930630),(129,72846340956972236466946222),(131,479138343962291102634094280808997119688736),(132,20771337609743357579739415999789916185),(133,8191345248066774179987),(144,37783101282034714451451940),(147,10330559516384881221654),(149,1711436583582441549),(154,1080990367828746281),(155,100615582834820),(156,716156463324733575),(171,238708374114566152),(182,72845455256526777952116878),(185,487779811128841541318787465224),(186,8781695141205171814550),(192,968376734893375635),(193,136354543099976),(194,3726625148993387438105),(195,136902150586440),(196,4503234731298638596562915014361230),(197,1004404982089474194),(199,3136239260594820349977),(200,47193029724318477471874570610484051972),(201,227056533880894),(206,62870636581021727692275848),(215,111225344864159682557190192),(216,9298113886232248909877),(218,62871189992352237745176712),(219,136903493419072),(220,564567156877952006079993413780),(221,12987070831177568526368),(222,2398355970353002610696),(224,557140118928181498678174949518),(228,1744920),(237,9150598488680643207209),(241,633901771793472780796741034008),(251,16912449560),(252,77380587377132908483698833),(254,84632186827337429963423764),(265,2398355975300804935697),(266,12101681162682389569604),(267,262470492295739760873408970758),(269,860288146155643045),(270,549710363957796167558068674705),(271,1878056573507633157),(274,563003284097843229),(277,519970067997303138912428745599190470869036),(278,1387164214124453908),(280,77378373722796522057474193),(287,4868308207293367790495157367840876),(288,959366236432547864),(289,810742502202318980),(290,1026919682631073957),(291,8412530547011919970436),(292,1026919682631049348),(294,224853215207430),(304,1035923583082487942),(307,1040437078246555688),(308,138555176222816),(311,136904231788640),(319,1044931881915957381),(320,1783483730447679532),(325,15436882135),(326,102266259734690),(328,96725429056282854917668884),(333,12819243170),(334,9335137992517186986129),(340,1477236208014221353),(351,8191178623676855869590),(353,869299743725289634),(358,299484210213223333887750577621363996172296),(359,15089945617330784911409),(361,8707908163810150654085),(362,1441187617906565137),(372,869292045734486161),(373,1139543209829343394),(374,1085469776657268881),(378,869296994543485073),(379,1085473625552068770),(388,154487088390169),(392,3136185200904738340872),(393,16711950518),(397,29319587400945798593454105),(411,1265562078530797588),(412,1843353),(416,131957436178623),(418,1135031365005623451),(419,1040449723704950919),(421,9224385467181551575197),(423,34155733486841473699938324),(424,139099899183261),(427,16980123700),(435,42540427859498684541034913448173207702),(436,5111711971772587458231506138464396),(438,138551351435420),(439,3579082728196763017236),(440,25692551678678227757473798),(442,32038932580268223769075718),(444,9335083938325132976273),(447,563009331411796000),(449,139104865755329),(450,1139516821415936159),(453,869299742315896989),(454,860288145685758111),(456,1842008532686258180),(460,1085494519158923462),(465,1720437186572705854),(469,13023815693936053395461),(471,37783101282028116576018452),(472,262473514794756239832910438404),(474,68010157743385838343037070),(475,896305396087570564),(476,950348591616016516),(477,124804368744580),(479,106390084249006641368277023),(480,257515709381282286892631638024),(482,8264965591174996852832),(485,2292159901028925924346538777354265),(486,6653432566578965862614287772098630),(487,1085494519158907081),(488,1040432131183157383),(490,72544367513273636559757457),(494,9224371956382870790301),(495,136902688112704),(499,179225630400518),(500,8043748802220925706402),(503,240188780329932554224498057238),(506,8191322758109539254407),(509,1035941177416278150),(511,107),(513,279805884528888644087987830792),(514,1387155418031357977),(525,15053020595190753755202),(527,923326993851793540),(529,80273342496881),(530,932334193106534532),(532,4612172462718655832137),(533,986377388634980484),(534,169335864074260),(537,257511175503508768520681955336),(538,9445818460806795747490),(539,1117003217700716560),(546,4868332964281059952614886513688712),(548,596756921153905564072180588677),(550,67103315957858958371430554),(551,8523364128893101547655),(552,2150098845719631791801134525636612),(554,13577312604388730724423),(558,1387137825308483604),(562,262472306053458110236139733022),(582,7140240110045289796707033200984080),(583,959367336615452819),(584,1117025213370474697),(589,62870636594536924620898437),(590,3579091732649453420561),(591,77380144799411770892746909),(595,53198639737299335484866695),(600,100617461874836),(601,1080963426908545158),(604,8080498149338322731155),(609,11806208975237504294929),(612,5030631864864080937448332884230327),(613,72846082454832482526281868),(614,9482761497890326970464),(616,3481897),(621,995412629462950021),(642,563003285909536799),(643,549700692145365843257385468049),(644,1031424932129742981),(645,76473450484232698465886370),(646,65803925462006429012651767039860670495),(663,436900846605934617),(666,1139547060267884750),(669,8892344059559182352543),(670,31434469571377318393446417),(673,279803768724151286813908172808),(674,563003285439774751),(675,6896247071900905226262980759437316),(678,12986944727088862855199),(683,8560329705974398378119),(685,1080982120351064196),(691,106115020210338),(697,1585320401323024457),(700,13577312602188096856112),(708,869295345544536226),(710,42540427899124553931712959405897261206),(711,1052283189273656539128162230280),(712,563012082606833705),(713,1715930838636208164),(714,3726625148993387438100),(715,107599010140684363212816420),(718,72846303919355704953249940),(722,2398355975300804952081),(725,68725181423645),(726,869299743725363362),(740,1040457422434017446),(748,1035942826683719814),(751,131954348261448),(754,99135643833552435346219033),(755,1878047778421514265),(756,1878069769795051541),(757,596757225156504617180370174121),(759,794791661212977910239558238240),(760,229253879078937),(761,71636566447463096423882820),(762,126457260597391),(765,1121514517600829504),(767,14942340134597927993410),(768,307042076661112988414421516332),(778,338959623252596076844355963435869020889140),(781,28412671639275495575904288),(782,4058707070319363227680),(787,8855513641600037798089),(788,131957436039342),(789,954862087518232597),(791,954848886466486293),(792,106114550349876),(793,1117010915759415428),(794,1878069770600489028),(796,8855419053362740609158),(798,279807698175895012607363776544),(803,7932987261437885997188),(807,72543150154257864512987270),(811,76169411045732989051043988),(815,8191322751510859112615),(820,18858614876),(821,9298113844446847803421),(824,19647332181191590783664148),(827,115153910974974218081640473),(828,7674638256168252850309),(830,1751936540138848260),(832,136904500322404),(833,67102725648525156399825031),(835,7121267469051774681250),(844,76171182117838041390915780),(848,2150116177182228783602249391816713),(854,30527332484806378459922440),(855,257506036793989633953746829320),(856,1769950938648330244),(857,14647012049144898576388),(858,3481969),(859,14352044320389790793794),(860,1823994134176776196),(861,3318039),(862,1884385),(864,89464237222577360865640473),(865,76171182027723709994508341),(866,99135754491495030840434713),(868,3547445),(869,3318025),(871,3318029),(872,3481873),(873,1139547059999326365),(874,14905446628855839596585),(876,2435105338364073656324),(880,3449113),(882,3514649),(883,3547417),(884,14610298741271156064322),(886,16711598233),(888,262470492037476332793191841836),(889,3547421),(890,72846082535909922618753184),(891,6003850754157854623380473691291652),(892,3252519),(893,6247616059698279057990599152410644),(898,3547433),(899,1080989268317118505),(900,1819512527466643500),(901,1842030525603495980),(905,563012082606710825),(908,75264155684703896891482281),(909,2150158270771006118226982751887364),(915,3547457),(916,16711991521),(918,3252549),(920,3252551),(921,3318087),(922,12986944720490987782175),(925,154487558414356),(926,62870636653085369849487502),(928,3252585),(929,2515281262251981731506388558430236),(930,14610298737421724516418),(931,14942340130748496445506),(932,3318097),(933,3318109),(934,2271892346101135253292025345753104),(935,1391667815899537428),(936,1441214007528112169),(937,1117010917370028164),(938,968374537145360519),(939,3514709),(941,963869836328476806),(942,711647910324084761),(943,309519165702428380786294431785),(944,72846488539933675336818864),(945,279796513545776008663348224020),(952,1085494519158989007),(954,139104932995304),(955,3449189),(956,106390084249001693230407705),(957,68725986549789),(959,257503921063124843910433783816),(960,869295345343127702),(961,15680200892545407459364),(963,22065294500891888728612884),(966,968374535534575763),(967,117657543164036),(970,7748474768760792842387),(971,126453636186244),(972,684627416702812184),(973,16711360596),(974,67103463518287554891948182),(975,89464679944432381115809817),(980,30528070408621319537197064),(981,1008886589873487968),(985,702640713217089569),(986,136904298790984),(989,29319845709414272392757277),(990,4612140917726900461600),(991,138555177050236),(997,77379665039883584414122000),(1004,3579051200253008257049),(1005,1335320),(1007,37782510914157413711216669),(1010,9150490364358582894632),(1011,136905372770497),(1019,1819512527936544812),(1024,9187518980838741319813),(1025,1080964526151753840),(1027,954848891298914397),(1030,30528513130475239671799830),(1038,16711753910),(1043,10330469437794794242065),(1045,594280134307223653600313000068),(1047,123314344747336099095494722),(1048,5111699589651041382914550118162452),(1055,257520848090801439051752808456),(1060,900803498021822473),(1061,8412530547011919970441),(1062,968379483134885918),(1064,16912449632),(1066,139104932995241),(1068,1139547611097202752),(1069,229254952820777),(1070,136354073264332),(1076,983009019136208714960300400665),(1078,175926222774297),(1080,1071983720074371111),(1082,14942245541958624911366),(1084,136903560699928),(1085,136903425425432),(1086,7895918115861831000198),(1087,21542379540),(1088,1116979029519540358),(1089,100617462005910),(1090,84627943648308485461057558),(1092,954875284611965065),(1094,72846304058987637320040653),(1105,1441187617638129681),(1106,238049972101149),(1110,1531292599292960788),(1111,1080981019094589574),(1113,62870046294216368882516103),(1120,563003286044188752),(1121,29319845686869884097708052),(1124,8191322758108935544991),(1135,89471357805394803795492870),(1139,1265567026333163540),(1147,106691873013548586677510161),(1152,4888635176391241144747968905339013),(1153,30528513220542283947081736),(1155,3726535066005388206112),(1156,2109620691987628867296612329979912),(1157,72845455265533977341075596),(1158,106389641527147772022104089),(1160,7047444454062500708488),(1163,102762421323924269040902169),(1165,136349240836228),(1171,14647043593583743614985),(1180,69219231389185426411004063),(1181,240188780772654411993527296020),(1188,1335449),(1195,208915598680149),(1196,869295345343234198),(1201,1139543212379906212),(1202,59847953106111429574983815),(1207,119688268305299409180672066),(1216,1085497268072390852),(1220,2892073),(1221,2892057),(1223,104465887043734),(1224,12986944728737324933137),(1225,1121514518137700424),(1226,9335137974922383736992),(1228,3416421),(1229,169330495365145),(1230,3416445),(1232,70126147164364328548991125),(1233,4612172460519766851616),(1234,131401304367238),(1235,1071984270166614182),(1236,7822122132367738052740),(1237,3383679),(1238,84627943612266493228793864),(1239,37783101313563760603562032),(1240,169328347684889),(1241,99136086640974748803276808),(1242,8892344059559316570269),(1244,27807249368155464948416524),(1245,176475173322772),(1247,4058720597062372016160),(1248,3449141),(1249,3416405),(1250,1589826199973699657),(1251,8560329705973257527465),(1253,3514721),(1254,29319919473864322421358623),(1255,4169401061503622438929),(1256,1040432131183337631),(1258,3449173),(1259,34155881083312061513474077),(1260,34155733495842075348115488),(1261,12986944727637813633041),(1262,34155880939179279103819796),(1263,563003285439946777),(1265,8523395679382683246727),(1266,17614238560735380225243086713983975468),(1267,968374537145335961),(1268,8781695141206178586759),(1271,3416373),(1272,18858024980),(1273,2793781),(1274,563000535318528031),(1275,1253448),(1276,8781695141206178586793),(1277,8855482117502896029894),(1278,29319845709414273399390228),(1280,8191322751510859006111),(1281,9335052421375286984858),(1282,1335446),(1283,257506036793998641153001570312),(1284,1040435979809628329),(1285,563000534513254420),(1286,68725651185684),(1287,680072682938769428),(1288,4612194980716322824228),(1289,208915598680093),(1290,89464237222577360865640456),(1292,169331569106985),(1293,140754200436905),(1294,8486358058452854882472),(1296,8560320698775009263749),(1298,563000535318773792),(1300,229256563925093),(1303,1531277205324603421),(1304,711652310518341665),(1305,1139531116677685405),(1306,3449161),(1307,279807698175895011507852148768),(1309,257520848090832965900962103304),(1310,954875284611965077),(1311,140754200436967),(1312,9187550532977523703905),(1313,864776896871931929),(1316,2292184663456931848695686485114912),(1317,25692182563632427506515976),(1318,139100369043618),(1319,3449129),(1320,136905372786913),(1321,105565935476894),(1325,37782326356616644642652180),(1326,563003285909930016),(1329,100617461989524),(1332,3837377667731147792404),(1333,1720435537305149471),(1334,262472608284849956900842233900),(1336,29319919473846178935898120),(1338,824258248282652820),(1341,13134536684180303421481),(1342,563005484933226569),(1343,70126220933327874010955926),(1344,3579091735397427044381),(1345,27984830484),(1346,292768064196575252),(1347,12987016787981905764384),(1348,563003286044246048),(1349,5903665252851260727429),(1350,3514697),(1351,2292169806059954773563903186337800),(1352,963857191877664901),(1354,106114550349981),(1355,1585320400517324825),(1356,9445602257235269116061),(1358,34155733495824480477544465),(1359,1531279404817883209),(1361,99143944953953997900292164),(1363,118209782268051),(1364,1135012672032833692),(1365,180874025238560),(1366,963886881912848481),(1367,2629913),(1368,52896666541324006669254792),(1369,1531279404348022804),(1370,99135643779503741924089881),(1372,99517480583325),(1373,20670881845),(1376,117658348167263),(1377,1711436585461653596),(1380,1585320401322631193),(1381,563000536660877337),(1383,104465887043719),(1384,139104932995301),(1385,99136086640987943144554504),(1387,66196547657539709675143308),(1388,1441187618107940889),(1389,186930197864468),(1390,99136086640987943144570948),(1391,131951194325124),(1393,229254349103124),(1394,1531274456545533977),(1395,72845344585069535083765900),(1396,99136086609449551411879961),(1397,19647332181193240051105812),(1399,9445602249538486378641),(1400,99136086627470547662479430),(1402,1261083214357930004),(1403,29319587432472643843104788),(1404,10330613570575056158737),(1406,29319845686869884097691656),(1407,163281033789460),(1408,154484940767252),(1409,1955517018993661739016),(1411,7379400274594278998037),(1412,3481929),(1413,99136086640974748669124625),(1415,633883637647924156426177716369),(1416,373889326887302675329947213832),(1420,16711852214),(1422,1031423832416821381),(1424,11806353092076257017881),(1426,240188176051521727687804821529),(1427,1445738495661514760),(1428,1040435979809603759),(1429,10330505466592283009046),(1430,8560320698771720708229),(1431,187475122028636),(1433,15089733919008555704326),(1434,62870636594538024132509831),(1436,1040432131183132807),(1437,12987016787981436035104),(1438,139101174349986),(1439,10330469431197724491796),(1441,864791745917075606),(1442,1031423832416747653),(1443,1878056576125411401),(1444,100617462079638),(1445,99517749108884),(1446,8449599695888791535749),(1447,9445602261084432236694),(1448,72846082459336082153635976),(1450,864791745917010068),(1451,1589824000480419869),(1452,15385147562959034818633),(1453,954848893111279751),(1454,12544222866020157857817),(1457,9298185943824139460677),(1458,27808430103891370167140360),(1459,1585329197751197713),(1461,2292174757820739162940198124306436),(1462,1481739808916807753),(1463,1069614349934332331267163815968),(1464,1441214007527940128),(1466,131957436039359),(1467,4612068860134003310621),(1468,14315015698960621871108),(1469,126458468614348),(1471,968380035039117471),(1472,968380035039142047),(1473,1117010918041362462),(1474,29058572308),(1475,136905372475561),(1476,1117018059497611305),(1477,136353871994952),(1479,10330559504839942021139),(1481,3579091739247865233428),(1482,1117015317564457119),(1484,1878056575655550996),(1485,77380144848956864352092305),(1486,819754098429173781),(1487,963869286774013973),(1489,9335137996365948010660),(1491,136905372795073),(1492,59243416400319521383055493),(1494,8264952076524132671509),(1496,563003286044024861),(1497,990910129817288852),(1498,4612100385331193577503),(1499,8523364136590958207135),(1500,99135754491495030974652441),(1501,75264524642103917297320087),(1503,175926223003680),(1505,10330505466592283009044),(1507,1531274456545304595),(1508,1585320401322639391),(1509,990910129816895557),(1513,810733705034899477),(1514,7932955736241568268447),(1515,70126220964835477874401430),(1516,8892371093253319286929),(1518,28992053340),(1519,238048629882912),(1520,194068164771872),(1522,1589788262325731336),(1523,8892375605650314944687),(1525,257520848090832965900827885576),(1526,111225344864159681416273961),(1527,62871706577752443885592712),(1528,72845344589573134576918664),(1530,1441205211435089949),(1531,1013431426018943123),(1533,8412526029114077519893),(1534,1040432131183288470),(1535,139104932995303),(1536,279804976653756654418290483220),(1538,6678405983748827086872),(1545,15089819494548301324294),(1546,1040432131384615062),(1549,76473450434700800018735264),(1556,563003286043754525),(1557,10330505479785952739345),(1559,100616253898804),(1560,1116993323573371012),(1562,8855482117502895767718),(1563,1116978479696093205),(1564,8264843990133075779605),(1565,824258248483979412),(1569,1117016417277452433),(1570,1117016417612955807),(1578,75264155630643656852258966),(1579,22884556820),(1580,1873511190358032392),(1581,7342628397935618048132),(1582,1117012568047149199),(1583,12987016787981905371153),(1586,4169292959166962499601),(1591,1130507972356915350),(1593,4888635188480499354405059534512278),(1594,279807698323500492044639010848),(1595,30528956037008634526957641),(1596,99135754568056224505733137),(1597,136905372803172),(1598,10330613552982870097937),(1599,1139516821348999342),(1600,1535783001827647508),(1602,6862963503626974257287),(1603,1117024664284897353),(1606,9150648037628500541540),(1607,8560329707621518287023),(1608,6490650879656382514362219577262084),(1609,549700692145365843807275499662),(1610,62569327476838052316414088),(1611,1040432130780553366),(1612,228702781161520),(1613,9445872513899338244253),(1614,240188780329932567419241570324),(1615,279803768023161519357078741012),(1619,702645111263600673),(1620,77379554490089513927573649),(1621,1139510221727825944),(1628,1139516818797592600),(1629,279803768797938268057018507284),(1630,12282257558),(1632,67405252188283597323616392),(1633,1139547610426122409),(1634,14906410425567597305888),(1635,574474000446768720772995268740),(1637,76473450434700800018342033),(1638,1031444175731146949),(1639,1000352269719303060980098236441),(1640,14906410421716554948640),(1641,8523265057398753345686),(1643,1117002668414541833),(1645,30527775260712291088408584),(1646,6004187514351650867525729707696164),(1648,67102725648525156399890567),(1650,1035913686403522593),(1651,12986944719391476154397),(1652,1441187618040913952),(1656,141304224686144),(1657,34894600577302267257705058428634787009234492309548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb201ac5bb0805 0x27e42d88175134e 0x174c0088255010e 0xb2410a827a805b) (w 0x2d644d782210e6e 0x121409083c30a36 0x138c46888d30b76 0x174c46a85f909da)) (q (w 0x235c472801111b2 0x10a201bc02d11c2 0x1cdc569405f8bf2 0x1cc1e380fd043e) (w 0x146c02f40878b76 0x25e2ff8cc4812b 0x146404b8b990e3d 0x7ac1e1848513fa))) (q (q (w 0x15ec5cc876881b3 0x3660f5848501b2 0x232c46e88cd173a 0x4446c87e11986) (w 0xf0c3ec880906c6 0x1f8446a84e311a6 0x207446884850dda 0x4446c88d7006e)) (q (w 0xb4189802d11c2 0xde2c98ac2805b 0x38e0f68aab18f1 0x2404184e911ad) (w 0xb444788d1030a 0x2c64469801111b2 0x13b446a84f10fc2 0x207446840e791aa)))) (q (q (q (w 0x1d5c3d286728243 0x4dc59c8422827f 0x4de1838119021a 0x165c075822114c5) (w 0x54e1e189991732 0x13ec0b2c4e90fd9 0x5c6274889a82cf 0x4fe2fc813f1565)) (q (w 0xb4340871302e1 0x284447541758022 0x24420d1c8f111d2 0x1c845278cdd040a) (w 0x2ca41b981a30ea2 0x212c11080bd1572 0x541aa830714c6 0x2f627c870709e6))) (q (q (w 0x68455c891103f9 0x1c8437080eb033e 0x2b3c1b980150ea2 0x54c62c419f8966) (w 0x23c447488eb00f6 0x4b4028819f02a7 0x2f407584b31672 0x13e427981710e0e)) (q (w 0x5d4004830706aa 0x55401680e70022 0x159c5a140bd82ce 0x5545ad887d1692) (w 0x67e3c088ec82eb 0x67c096856702a5 0x59c00a817513a2 0x443838307017a))))) (q (q (q (q (w 0x54e07580e709f2 0x5d62938b2f122d 0x68c0a889d10acd 0x884006800b0962) (w 0x13a40a98a63048e 0x59c0aa802d002a 0x39c27c8011060e 0x294c554415189e6)) (q (w 0xc1c5678b390292 0x5542fc823e82a7 0x13cc1ca84e9128a 0xb40b380bd02a2) (w 0x5d444c41518022 0x20142fc84f3112e 0x4427c8151113e 0x54605e8167005a))) (q (q (w 0x5d638985ab1269 0x227c44c83af112d 0x203a0bac4f902ea 0x2014408818509f2) (w 0x13cc3158175102e 0x59c05e81510012 0x1ea205ec02d0022 0x1ec0c288eb05b6)) (q (w 0x13a449841518f6a 0x2402c81510202 0x5940b8868109f2 0x39c27d802d0022) (w 0x204a02cc0bd0f7e 0x1efc02c84e906c6 0x26a41234059817a 0x29345a489d11522)))) (q (q (q (w 0x63427d830709d2 0x24c40c2891e82a3 0x1a04274889b0fda 0x23ac0c288e882cb) (w 0x594004416791e2 0x54008805902a2 0x13e407384fb005a 0x16627980bd0f7e)) (q (w 0xc1c00a89d11571 0x164274894c817b 0x46440184b080b3 0x1fe418383d11056) (w 0x5961c38b2882a3 0x544453808312b5 0x5c63c1871482a3 0x24ac0c284f10ff1))) (q (q (w 0x138c49e417589da 0x24453896702ea 0xb4073805902a2 0x2dc20a8c94d0022) (w 0x251403d858f0e46 0x27720bac1eb123e 0xb6c483419f83d6 0x7162ca87e88347)) (q (w 0x226406c84ed112d 0x2c8206cc893113e 0x2f7c2c78b6f0e46 0xb6c0f5848500f6) (w 0x61440b41fd8b7a 0x138c44c4211901e 0x13b404a8896842b 0x8664558215113e)))))) (q (q (q (q (q (w 0x6bc1c0829505c1 0x18641d1845514d6 0x1ac4386872f07ce 0x1ad45c78af1124e) (w 0x1ac37389ab146a 0x1dac3b6807700e6 0x2a5c5f587730ece 0xf0c24285bb0aa6)) (q (w 0x31fa03bc89303a6 0x40406c88910712 0x1f6440280bd0012 0x20a40a68c970506) (w 0x138c44c83c300ee 0x8642768897090a 0x13c43ee4077913e 0x39c016801100ee))) (q (q (w 0x273203bc3ff02a2 0x31da06cc1d90aa6 0x212458787d50a3a 0xa0c142855317d6) (w 0xf0c3498cd303c6 0x68c00441af8fd2 0x443f881a71686 0x76403b815101ce)) (q (w 0x540d784f10fc6 0x1fc407980770e0e 0x13b43f484850022 0x6be073815109e2) (w 0x1fa40d780950ff9 0x13b427880f30fe2 0x1fa20d7c1510022 0x8663f884ed012a)))) (q (q (q (w 0x7640d1421f81e6 0x5043f881510fc6 0x1dc00880e7035e 0x2d1c28e8cb88347) (w 0x78c2a9857b0ed2 0x21ec24281a30d26 0x1ff427687e90392 0x5043f88151043e)) (q (w 0x68e00880e7035e 0x32ac28e855318ed 0x72443d81a30012 0x1ff427687e9090a) (w 0x6bc0a087f1043e 0x68e0a880e70022 0x90443d83c315ed 0x1f8c3ea8ca701d6))) (q (q (w 0x2f42428b551672 0x1f5c3f4814d1702 0x2f627683070fe2 0x2f40a081371875) (w 0xd445e940bd802a 0x8643fe8009038a 0x325c276828301e6 0x13c43f887d7029a)) (q (w 0x5400881a3017a 0x2f603b815101ce 0x1f0c0fc8aef0361 0x77c3e541a3953a) (w 0x68c0c28a9d1976 0x1bf20d1c1a70202 0x8a403d826b10b6 0x198c0d18935123a))))) (q (q (q (q (w 0x197c2a4856513f6 0x1974197824b015a 0x2e045bf83890012 0x138c00a84ed0e0e) (w 0x1f1447b8b66815b 0x198c1ea8a408347 0x1ab43158b0f0406 0xbd400482830cba)) (q (w 0x2a5a0d7c285002a 0xcb41258a151312 0x2411481a3035e 0x1ec242801519a6) (w 0x54669835303a6 0x20d427184ed123a 0x138c2768707126a 0x15345b541a3815a))) (q (q (w 0x1b944e58b8f152e 0x1ab4534871700d2 0x8a4080801f080a 0xc3c12e80090846) (w 0x74c195832f131e 0x21a459d850c803f 0x26ac37289cb0746 0x1014534870f0e2e)) (q (w 0xc1c00482290202 0xd64108406983a6 0x1ec48441af8a5e 0x2d2c259880f090a) (w 0x154c29781af0012 0x1a459c81d30e0e 0x13b4383801f06e6 0x2f40d1801519a6)))) (q (q (q (w 0x39c0a883ff00ee 0x2ce4259401f8022 0x243ff83071696 0x12140c283c30fb2) (w 0x334c276801f1066 0x2f40d180ad002a 0x44073815100ee 0xd4c5fd8cba803f)) (q (w 0x248c41d855303a6 0x54405681a3003e 0x4427680bd02aa 0x39c00a8cd300ee) (w 0x1a60fe88ea803f 0x2772056c0830011 0x20c0f580090202 0x61405641a391d2))) (q (q (w 0x13b405e81510346 0x6be00f80770022 0x248c041831b0011 0x1dc00881af11e2) (w 0x6be00f84ed017a 0x6bc49a80691239 0x44276801f09c6 0x7e05e807702a2)) (q (w 0x1ec0f582db0d5d 0x4b411485fb00d3 0x138c49a41af8b7a 0x244c981af0363) (w 0x7c05e81510106 0x6be03b801109da 0x281c111804d06e9 0xb6c0348c9f15d6))))))) (q (q (q (q (q (q (w 0x614478883b03d6 0x248a034c10100f6 0x1a405641a38346 0xffc0a881af0346) (w 0x7c0a6812d017a 0x44276870701ce 0x5942b3406980ee 0x154c1f741a3860e)) (q (w 0x20ec0d7c48503a6 0x74c41941c59246 0x25020f1c185101a 0x24720fcc18509c6) (w 0x7140f18835035e 0x13b40a6812d09c6 0x440a88077017a 0x7c03481a30012))) (q (q (w 0x251400fc01501ce 0x1c4c0a840698022 0x8a4580815c80ef 0xd745cf40bd80f6) (w 0x1dc4768951017a 0x7c0aa817500d2 0x2f60088151062a 0x23b44a8835b19a5)) (q (w 0x39c00a80bd025a 0x7c0ba806900ee 0x7c48f801102a2 0x241a03bc0f300d3) (w 0x5ac09d883703b2 0x3ac082881303fe 0x19403c85950f8e 0x1fb447682db151e)))) (q (q (q (w 0x1dc4a282290786 0x7c034891f0e0e 0x1de00880e702a2 0xd7440981050b29) (w 0x21ea05ec75f12a2 0x1dc48f80bd10f2 0x25140a8801f00d2 0x23b2034c01f0022)) (q (w 0x1fb43498101033e 0x25142e884fd0cca 0x13d4498801102a2 0xda03bc01f00d2) (w 0x1dc4a885f90a36 0x8a42de84f51262 0x54400f8069128a 0x7c016889b0022))) (q (q (w 0x2b040ec89cc806f 0x247c09d8485106e 0x1fb409b84fd16aa 0x68c476808305b6) (w 0xdc004889b002a 0x39c0168011003e 0x30e4338401f82a2 0x4b40a083730fde)) (q (w 0x20545a48b2905b6 0x68c1b18a4d11de 0x138c4998307002a 0x164201bc943113a) (w 0x24cc01b82690786 0x250c276892109c6 0x1fba01bc89d12a6 0x13b4490818509e2))))) (q (q (q (q (w 0x22744a9894300d3 0x24ca01bc0370012 0xb4073803704de 0x164008801f02a2) (w 0xb607c8c00803f 0x24ca01bc4ed1241 0x444a9806909c6 0x4044dd88a280b3)) (q (w 0x16602c894280d3 0x113c0a68449198d 0x21b461588390f92 0x2eb42f8871f0dbe) (w 0xdc18a886f0fde 0x138c553893309e2 0x22744a182550b9a 0xde00f88d700b2))) (q (q (w 0x227401b8b8711dd 0x17aa01bc01f00b2 0x16612a85b10c8a 0x250a03bc29b1411) (w 0x9e402883bb028e 0x200460a805900ee 0x1994183886f04aa 0x6743e440bd8b9a)) (q (w 0x15c2da82130c86 0xdf412e815300a2 0x20e43d58c5b0fde 0xf1407580dd02c6) (w 0xc1c4378011048e 0x199434e88ef17fe 0x2405e889d0b9a 0x15e00f88d7006e)))) (q (q (q (w 0x2054499852714b5 0x46408e81230fde 0x5344a140e781d6 0x4b4076837d1072) (w 0x1ec3bf40ed83ba 0x24cc27a89210b7e 0x4b40ee80ed01f6 0x195c194824b01ca)) (q (w 0x199434e88ef102a 0x2f444e8bff0b9a 0x3965318221060e 0x2ae412c8bbb1285) (w 0x4b402b80e701ca 0x254c34e88ef10de 0x173433284cd0022 0xdc0048bff0c5a))) (q (q (w 0x2dda02bc01f11ae 0x1fbc40a893303ba 0x46408e812301db 0x43c08980ec826f) (w 0xdcc09b87ab021a 0xc1c4c78b551672 0x316c4f440ed91de 0x21bc12380dd0f56)) (q (w 0x2ae40724137860e 0x4dc14d80e71652 0x3b409680570c8a 0x1a7426688ef017a) (w 0x24183866517fe 0x21bc46b8953006e 0x7c2e6862d0022 0x15e0b387e2806f)))))) (q (q (q (q (q (w 0x2f61be81d11509 0x7a02bc0571121 0x29ea01bc03714a2 0x2a7a072c7a10eee) (w 0x235427188d30a36 0x234a073c7a113aa 0x236407384e312ae 0x48446a80370022)) (q (w 0x39c3ba88e481cf 0x2512073c01f0b9a 0x1e9c364889b1432 0x7a076c51b0cea) (w 0x27bc18b4121947e 0x1bda0a8c6df026f 0x1ec2df8a150092 0x396072867482a7))) (q (q (w 0x57630f83f30b69 0x7c090869d036d 0x58c02b80ac82c7 0x48434e80370022) (w 0x98c1fe8155003e 0x59e556803680af 0x155c322827f076d 0x7c2e68a41138e)) (q (w 0x39c5538121006e 0x27e4322827e82eb 0x2ff43aa84d9198e 0x59c55381750cba) (w 0x15c448826702c6 0x215c07385cd07fa 0x55400f81210d3a 0x15c1ef88e880af)))) (q (q (q (w 0x15e00f81210d3a 0x15c3f184f111d9 0x15e00f81210d3a 0x2b0441b89c5077d) (w 0x58e28d832d0276 0xc1c38c80ed0011 0xdc07380110cba 0x2b045d8881281db)) (q (w 0x1d6c5aa813b1572 0x4ec07280088277 0x48434e89490a36 0xf0c1e88037003e) (w 0x39c12a889b04b2 0x39c02b816309e2 0x247c27880ed006e 0x39600884f1128a))) (q (q (w 0x2b2076c4bd02cd 0x5c418b413b93be 0x146c53e41638452 0xeec02c4167806e) (w 0x17341838801068e 0x9545538121003e 0x19740ba405981ce 0x1f5c3ed8171976e)) (q (w 0x164004800513be 0x15c073803704aa 0x227c09d87f0833b 0x394076819d02ce) (w 0x225a0b3c011006e 0x6740b387e90276 0xdc00880e501da 0x3944c9891e81cb))))) (q (q (q (q (w 0x1cdc154815281db 0x4dc11486df0dfa 0x8a458180ef01fa 0x6c409bc07b03d6) (w 0x39400880830012 0x39410a803700ae 0x3ce07680e501e6 0x1fb444d81370159)) (q (w 0xdc00880f3128a 0x195a076c0ed00ae 0x331c08986150b3a 0x24c403b827900a2) (w 0x282460a805910d6 0x173400483071002 0x48434e868f006e 0x1460738255003e))) (q (q (w 0x52401c8901198d 0x21ac62a88370286 0x39c12a801f0b9a 0x219c0b888348073) (w 0x144002803909c6 0x15c073803704aa 0x1e6c076403981ca 0x2201cc0e50072)) (q (w 0x444b5808303f2 0x24bc4a884f10ffa 0xdc00f81210d1e 0x20c4164827e80a3) (w 0x1d545fe8101198e 0x2a9c32e80091282 0x9540ba805909c6 0x13c43fe80511156)))) (q (q (q (w 0x173401c888b12a2 0x7c090868f01ce 0x200444d403980ae 0x50c0a4813b0f1e) (w 0x2ec456089310fda 0x254402b80370022 0x1a3c01c80e709ea 0x1fb2028c01f0242)) (q (w 0x315444d89310276 0x440288059997a 0x39c27a8951006e 0x7c090868f0072) (w 0x13f402c803680a3 0x48434784ed12a2 0xe407384f5003e 0x47440940118022))) (q (q (w 0x6ea02cc0dd0f1e 0x272c4e88ac11462 0x2ae440940778f4a 0xc54617867500ee) (w 0x2e4a03bc51b060e 0x1640a48ac11462 0x24c428d807701d6 0x13f44a880510022)) (q (w 0x39c01b84ed09ea 0x15c00f81210d1e 0x27dc3f640118072 0x13b44a8893113be) (w 0x7c090868f006e 0x44004803907fa 0x4fa008c03909ea 0xb7c24e401f8202)))))))) (q (q (q (q (q (q (q (w 0xe65b68c78806f 0x14b400bc0170c71 0x5a028c53717ee 0x115420340178036) (w 0x6e3c4873708ee 0x193c0d280a30959 0xacc52440578016 0x150400b4059855a)) (q (w 0x1ec35640778a66 0x31f44c58c5e8107 0x396008892481bb 0x1fca073c01112e1) (w 0x4446d40ed8022 0x48600888f281e7 0x228209bc01112c1 0xd54004413b8022))) (q (q (w 0x80c1808bee827f 0x59e17583ac82a7 0x26209dc13b1151 0x17620b8c0d30cf2) (w 0x2a439e80cb00aa 0x2b5c0dc40558bea 0x28c5d98b4d07ae 0x22065c1f109b6)) (q (w 0x263c0044117822e 0x676185800882eb 0x67e0ee80f90521 0x2ac0d1c90b06a1) (w 0x2f743798196835f 0xc8400441b18a4e 0x6e61af8008836f 0x220ddc3530011)))) (q (q (q (w 0x474004411b8236 0x4a618a8128823b 0x22087c10f0011 0x44c004410d821a) (w 0x46608c80088227 0x22091c1230011 0xc1c00441c5846e 0x7e611c800883c7)) (q (w 0x9220fec3150485 0xc541224211862a 0x8661b18008842b 0x2210fc3610011) (w 0x2ae4004422394ea 0x8de5318008845f 0x2211ccb4b0011 0x2d54004423d949a))) (q (q (w 0x9065a48008847f 0x22121cb450011 0x2c7400442459706 0x9262848008848f) (w 0x2212cc4b10011 0xc545e9425f8b12 0x9be602800884cf 0x37a13ec6f50011)) (q (w 0xc541b340df862a 0xa1629d800884ff 0xda2030c31500c1 0x16b40044287862a) (w 0x6600c8008852b 0x131a004c8830011 0x4449b4027804e 0x2a52150c93f0533))))) (q (q (q (q (w 0x21c420642a3969e 0x4545d4426d84da 0xab600889468553 0x24b215bc727012d) (w 0x2cc1cf42b99786 0xd5c47d40b38192 0x211405e87fa8193 0xbd60fa849e85c3)) (q (w 0xc16471801912e5 0xc1e03d83c31495 0x25a4183813f1041 0x22a4443825e860f) (w 0x97e18288e3060e 0x97c09681bb12b1 0x14ba12fc8e303c6 0x73c5e443078aa6))) (q (q (w 0xc4e12086308617 0x221c12f87fb0282 0x2a0212fc8e3129e 0xd6441043158aa6) (w 0x2564275895d062a 0xc5e0a0891b061e 0x121c2a98b570ae9 0x1f4c0e5831b8a3a)) (q (w 0x257410088210412 0xc6c3e942098416 0x73c094816b00fe 0x4e00984bd031a) (w 0xcbc094c3590585 0x25ca0e7c8870282 0x4c41081cf04ba 0xc5c10484eb12ba)))) (q (q (q (w 0x15144c340138282 0x1f4c0eb835d039f 0x334c4b941d79516 0xd6c3bd89868413) (w 0x75c18a8820862f 0x4c0a084eb12ba 0x80418b88208027 0x4c104820b12ba)) (q (w 0x5c2009c8870282 0x4c4a741718952 0x17fc083401391c6 0x75e156894e820f) (w 0x59e34b838502cd 0x146c50685e90c69 0x826270894e8403 0x5d2105c6010c7d))) (q (q (w 0x1141c843158ab6 0xc5e24289be808b 0x404615431b83d6 0x40456d859e863b) (w 0xaf615e85b68643 0xc8e25b814709b9 0x14740f2848513f9 0xcf62b08ca8864b)) (q (w 0xcfe42e801116f5 0x1faa1a1c55910b9 0x3342133c62f04ce 0x32a1a3c0710d72) (w 0x33cc2bd40cb823e 0xd4e03c8432869b 0x103c20380230089 0x201c33588228047)))))) (q (q (q (q (q (w 0xd5602586d8808b 0x1e421afc07b0a85 0xb6c5f6863d056e 0x9ee13d813a856f) (w 0x4ea14ac2950629 0x6740db41f983f2 0x394496419d821a 0x97e12f8844862b)) (q (w 0x9021b0c14111c5 0xf0c01c43638282 0x69c12240398b7e 0x13bc496825f03ae) (w 0x13c40eb84e5127e 0x21409d425f83ae 0xd9e27881d6810b 0xda600884e912a9))) (q (q (w 0x1c2a13bc2770275 0xe6c1d0837705a2 0xc5c4c1436b99d2 0x148c0ef8a5c862f) (w 0xe061f9801686eb 0x28c441c81d10fdd 0x1eac0f2801c870b 0xe1e08b823e803b)) (q (w 0x20521c8c14103ad 0x8bc3d987c903c2 0x4640b580890482 0xce40aa87db0396) (w 0xe4412c41198722 0x7459c895483c3 0x78c1c381e1021a 0x4641c88339072a)))) (q (q (q (w 0x7459c881883c3 0xce40f18117021a 0x9640f281190722 0x1f2200ec39103c2) (w 0x1fba086c7b103d6 0x8ba08cc1e703da 0xce643781e18482 0xce40f587db03c1)) (q (w 0xc455883288673 0x6dc051838d045e 0x9bc3cc82398472 0x9be0c681e30fb6) (w 0x21bc1e2811d0471 0x5240a1826f03d6 0xe1408c810d0672 0x43600e81cb03c6))) (q (q (w 0x1284252805100ad 0x28c33c84cb092e 0x5c2028c0b7023a 0x1446188adf09f2) (w 0x50c0a4824f056a 0x78c1c78329016e 0x287404c81b480a3 0x1a6c00881a11436)) (q (w 0x221c61784a909f2 0x144117800f002a 0x20f2007c1e30292 0x1fea00ac8450022) (w 0x20f2028c84503a2 0x3c028801103a2 0x15e00e81cb021a 0x3c02b80ed00a1))))) (q (q (q (q (w 0x3e0e5801d021a 0x7402bc0ed0ff5 0x1d740a687c6821b 0x3e007810d03ce) (w 0x3e0078cbd03c1 0x14c62280ab1165 0x2d40b6838d0a0e 0x1fea029c4a9110e)) (q (w 0x206208cc82103ba 0x464008810d03ba 0x15ea007c01d001e 0x4443b401d812e) (w 0x221c0088796821b 0x43608688868287 0x107c212842b067d 0x178c09d41438286))) (q (q (w 0x5c642a813a8293 0x22320d0c1ff1515 0x128c0a941b5883a 0x22604482a882a7) (w 0x8c20e8c1fb0679 0x78c34341dd8406 0x7ee00884c883c3 0xaa118c3b306e1)) (q (w 0x122c01b402b8a36 0x1661588058806f 0x38a013c0ff004d 0x178409d40e385b2) (w 0x9be177813a8473 0x4ea154c2f10275 0x8cc09d42b185e6 0xad6171813a8467)))) (q (q (q (w 0x4ea171c2fb0275 0x177409d42ef85fa 0xbce2ed813a85e3 0x4ea17dc5cb0275) (w 0x175409d42fd8b9e 0xbfe17f813a8673 0x4ea173c2e70275 0x24c09d42e585ca)) (q (w 0x23e047813a8127 0x4ea045c08b0275 0x71409d40818102 0x93e127813a838b) (w 0x4ea128c2510275 0x95409d425784ae 0x8d611a813a84ab 0x4ea11dc23b0275))) (q (q (w 0x94c09d40918122 0x9ce139813a84a7 0x4ea138c2710275 0x9d409d427984f2) (w 0x98613182608277 0x8520fec26303f9 0x98c04d421584c6 0x9d613183028137)) (q (w 0x16ca04cc2630131 0x93c54a426384aa 0x5341c48a05065e 0xcf61028b508607) (w 0x4ea1b8c0a305fe 0x50a1c2c25505fa 0xe460188387954e 0xb0a1c3c08f070d))))))) (q (q (q (q (q (q (w 0xe8e13b83290466 0x294154808b01a9 0xe9643a84c4814b 0xe9e364899b0431) (w 0x65c21c843d1649 0x8436c43a98a32 0x1bcc0ca80db032e 0x58402188210a3a)) (q (w 0x5541d38c3702b6 0xe5c47d43ad8dce 0x28415580c3167a 0x84443897b0e12) (w 0xe5c18f80c88143 0xea40508293052e 0x1b341d681ad02de 0x8406d867d0d72))) (q (q (w 0x10c28e8197032a 0x208461b816102b6 0x1b9c36486f3074e 0x1b62050c1550e4e) (w 0x2b8c36f81610086 0x26e2061c0db0202 0x28ba010c0250042 0x30c0ca86ef13aa)) (q (w 0x2b8c36f81610042 0x153c41740218202 0x1312012c57d0af6 0xd9c3f940c39902) (w 0xb9c14640c98022 0x16fc0b1416f8562 0x72449f89f702c7 0x15741a141ad82aa)))) (q (q (q (w 0xf5c08f84ce8527 0x1b4c49f831f895e 0x335c4d94343883a 0x2cd21cbc92d0fa6) (w 0x13c06842e985d2 0x2a4161404f81aa 0x94c0a7832e81a3 0x5f60be8794874f)) (q (w 0xbec2c3823b1441 0xa3418683a28753 0x9dc13782b50422 0x84619c825504f2) (w 0x279c13c830d02dd 0xce612a838684df 0xcbc196821b04f1 0x5e464281428437))) (q (q (w 0x5e60e181c702ee 0x9e21c3c1f9046d 0x129a1d1c25505fa 0x86c13b43ad8102) (w 0xca414d82728437 0x27622f809c84ef 0x6ec318824f03c1 0x78623084dc8377)) (q (w 0x167c5d1805d000d 0x2c419d865502de 0x1e1798603021a 0x16d432585f30ca1) (w 0xbf4128862105ce 0x5be01e81fc80bb 0xcee17981f90b4d 0xebe30882350b41))))) (q (q (q (q (w 0x23e042808f0285 0xece129814f0011 0x8a167c2cf0835 0x332011c0f5097e) (w 0x1f82066c0a30116 0x11421dbc1eb001e 0xcfa16bc2d700e6 0x270c45643bb8172)) (q (w 0xc9c14d8270877f 0x50419c821a8537 0xbec2c3855704aa 0x1fe404a87f08437) (w 0xaa406a43278fd2 0x9e21e2c1f10152 0x9e617e82e704a2 0x95c040814b12c9))) (q (q (w 0x5040ba42e787ee 0x1b60368216878f 0xfd21e8c2011931 0x22c56f414b8296) (w 0x2ac1d643d38102 0xeb6065833f0286 0x1a0c1fd43d583e2 0x4445d943d98bea)) (q (w 0xfdc56e8143077a 0x12bc2ad84dd07ca 0x2940d980ce87bf 0x6ce08f8b4c819f) (w 0x2eca02ac0551191 0x2a9c04743e1999a 0x9be17e825504de 0x34a0b5c14102d5)))) (q (q (q (w 0xeee0f88bf10776 0x126419f43e385fe 0xf9e17f8bf10776 0x23c0a1811502d5) (w 0x23e1d3832b061e 0x2cf208ac14d0fad 0x159410e43eb849e 0x183c3088a33002e)) (q (w 0x4342c64017821a 0x66c573833e87e3 0x2dc10e81bf0aca 0x5341a88365071e) (w 0x66e0868a3303e2 0x2e40b685651925 0x4340f8814d0932 0x15bc1b5882e87eb))) (q (q (w 0xdac20d43f98a9e 0xdae2a5847f0ae2 0x1b6203806d0819 0x161c2e28be706a1) (w 0x8840444403821a 0x10402683b904d6 0x13041de82170802 0x1b41f284dd0646)) (q (w 0x5042a4854b06d6 0x186418d4217821a 0x21fc662426b8a9e 0x243c0f5826b0e8e) (w 0xcbc12783508637 0x72191c10d06e6 0x1b9437387250ee6 0xc6c191812d024e)))))) (q (q (q (q (q (w 0x4042428011121e 0x7ac542401d83d6 0x74422814d0646 0x1fca00ec3ff0202) (w 0xee6008831b89e2 0xd4208ac1410229 0x21140f7808f071e 0x7408a83b90ff6)) (q (w 0x1408685190a22 0x23e0738982803b 0x7ac0c7401d803a 0xc8e0a68322871f) (w 0x2843b944019066 0x24640f584058af6 0x8b41bc8968880f 0x1c7c10e89ef172a))) (q (q (w 0x1bc43e98cc5051e 0xffc23d848b0e8e 0x17ba116c10d1232 0x101c2a78097059e) (w 0x13b448c8845045a 0xe3c1bb837b0802 0x741ff85190a22 0x2a12167c1eb0202)) (q (w 0x4040f582cf06fa 0xe3e27787fa859f 0xb3c18a840189da 0x13b44c142cf803a) (w 0x7600e82cf1256 0x74167c0f311c5 0x1c9c3648290803b 0x1940f883e6862b)))) (q (q (q (w 0x24c51983e6881b 0x7b40ec87d3108a 0x5c447143e78396 0x10343e9440f803a) (w 0x92206cc2b02c2 0xa44378870b08ea 0x1b9c4f787250ee6 0x28cc20686df0dca)) (q (w 0x25ec1bb837d108a 0x960c781011232 0x12f42b581550a01 0x9ba148c01d02e2) (w 0x10364b9826f821a 0x1fec00e8171081e 0xa4600e81710522 0xf9e0f583e70ff5))) (q (q (w 0xb2421b83bb0fa5 0x2a0c38f83a105aa 0x25ec28c85110de2 0xb5624881011232) (w 0x10dc3e983c518e5 0x15ec4b9847d04aa 0x4342a781490ee6 0x28cc24882d50142)) (q (w 0xdf41bd8845029a 0xa44200891906ee 0x103c00e817107ce 0xa442008101150a) (w 0x7600e817107ce 0x100408083e71509 0x52615583508143 0x1444012840d0ff5))))) (q (q (q (q (w 0x9647183e70a32 0x92148c10d06a1 0x1f4a012c10d0292 0x526248843707c6) (w 0x153c0a4847d0809 0xdf44228a3305aa 0x10041f3891906ee 0xf9c5428025125a)) (q (w 0x9449684010202 0xaac1bd80a08557 0x326a012c025125a 0x238c42e814d18de) (w 0x154c050c8451466 0x15ac1ca86ab062e 0xaac1be80a08557 0x16c41f9861716ea))) (q (q (w 0x1aac1a882510b66 0x161c2dc856b072a 0x744968973190e 0x1112050c10d004a) (w 0xb1c3e987fb0126 0x7b40f583f30576 0x2842d985b10396 0x25cc2c3829104a2)) (q (w 0x16e42b5892d190e 0xcc2012c025003a 0xfb412a82630cba 0xdf4422814d12e6) (w 0x10040808a8506e6 0x9400e85b911c6 0x740f5838e803b 0xc8c41e401d804a)))) (q (q (q (w 0x13c43f9818f06fa 0x9600e801101e6 0x7401281eb0771 0x335c58884dc803b) (w 0x2e5442e8bd907e6 0x31ca012c92d1466 0x21143fb814d051e 0x4344bd80050736)) (q (w 0x25cc17e809384aa 0x1d2c2bd87730e4e 0x1d0c294854f08ea 0xf52050c91912f6) (w 0x72e24782ff07ea 0x1f4c66b84870599 0x144224263925a 0x152c13181cb0557))) (q (q (w 0x13943fd81eb0a06 0x9415542bb927e 0x10c421d847f12e6 0x24b447182bb0142) (w 0x7ac257818d0cde 0x7449f84e50ff6 0x24c4b940a18a1e 0x1d2c2bd87730e4e)) (q (w 0x14a4471854f08ea 0x24e48c897b0e86 0x57442e8a330555 0x10c4471897304aa) (w 0x24fc27080a10b72 0xa0c1a842bb803a 0x1d4c002884518e6 0x9540ae885d0686))))))))) (q (q (q (q (q (q (q (q (w 0x24c28188e312e6 0x24b405085b90576 0x7ac0c6866f09c2 0x7449f84e50ff6) (w 0x2e541554093821a 0xe0446440a18862 0x144228a3302bb 0x9ac3a184310142)) (q (w 0x12bc48c897b031a 0x1fec4c18973125a 0x286337893f09ca 0x50c2a782e704c5) (w 0x143c21883430e86 0x24644bd818d0cde 0x63649f84e50ff6 0x123c0c68b9502b9))) (q (q (w 0x2841be88451466 0x7ac257897311c6 0x7449f84e50ff6 0x11b42b440a18126) (w 0xb9c04083df00c6 0x22bc08f814f07ee 0x2a8c12a83bd1766 0x28d4662873311c6)) (q (w 0x1dcc3b589730e4e 0x140c2a5857b04c6 0x24b424280a10832 0x7ac4bd856b0a1e) (w 0x7449f84e50ff6 0x280a050c0931306 0x50c1f0817f09aa 0x16cc1f983f7115e)))) (q (q (q (w 0xea42c3829104a2 0x2842dc8c8712e6 0x12bc04984e1125a 0x24e00e850f127e) (w 0x24c271801d0541 0x24e27182a0803b 0xc3c54283730655 0x20412989648143)) (q (w 0x53c0508142829f 0x98c30484a3014e 0x15245ca84d509ae 0x238c002884503ca) (w 0x28641081c901f2 0xdcc0a1830f17a9 0x98c54284a3014e 0x17fc3fb8a84814f))) (q (q (w 0xa9404580ce829f 0xc3c4d381430c86 0x217413f8bd51406 0x98c54280a706e6) (w 0xa3c158860b029e 0x9544f183f318e6 0x534464897305fa 0x72407c88e30142)) (q (w 0x12bc0f2891912f6 0x20840028845072a 0x26c2050c4e1021a 0x36c0c840a78d92) (w 0x33140ad80f70d9e 0x1c9c37386f3062a 0x29c43b9806b00e6 0x3e463281e50af6))))) (q (q (q (q (w 0x21fc04b40cf890a 0x138407c892d019e 0x79448c897b0392 0x20840508983127e) (w 0xdec1a64097927e 0x29c54287730f5e 0x954639828f029e 0x24b4471814d12e6)) (q (w 0x25ec0e484e101f2 0x18b42dc81e51232 0x4344108005108a 0xe3412a827e8143) (w 0x1442288e30c66 0xea42c383af0d56 0x13844968973190e 0x4342dc856b072a))) (q (q (w 0x145449f80970142 0x143c410851d0a42 0x147440c4097803a 0x25c00e82a10022) (w 0x2eca00ec09709c6 0x128c66b8a7101d6 0x183432984730882 0x2eca04bc549172a)) (q (w 0x47c11983850066 0xac404b89e30286 0x954247814d18e6 0xbf40e481eb11c6) (w 0x1442284af12e6 0x1a9c2708033821a 0x20842b583950a1e 0x261c28d893f0a46)))) (q (q (q (w 0xc7c42e4097803a 0x1f4c17381428143 0x15245ca8037063e 0xfcc0508142806f) (w 0xdc46489e307ba 0x53424784af18de 0xbec2d0403784aa 0x17e44b48587046a)) (q (w 0xdcc1c6837f0bee 0x238c4b9810d006e 0x7240f58005108a 0x208404b8983127e) (w 0x143c4c3851b0a46 0xbc43324037803a 0x138c28d82a0812f 0x4400e8975006e))) (q (q (w 0xc34195401d806e 0xde086838d051a 0x29e3b881b510b9 0x50c3608b4d12d1) (w 0x3bc36c80410092 0x1c4595816101d6 0x1ec48c8a4f0dc2 0x33a4168810680e3)) (q (w 0x1dac5df83a119a2 0x238c24780710e42 0x25ec0f58005108a 0x13840e4892d1232) (w 0x147c049893f1042 0x143c00e851b0a46 0x3de2b28938819f 0x7c405584a30345)))))) (q (q (q (q (q (w 0x29c4b485bf04c6 0x24b40f589d91306 0x260a083c10d1466 0x16fc2e08969014e) (w 0x21140838b94829f 0x15244b98821000a 0x143c00e80cf130e 0x121406c415d89c2)) (q (w 0x2aac36240d985b6 0xb6c2428bb3077a 0x5fe0f58983115e 0x98c5ec8107067d) (w 0x28cc0a7817f03d6 0x138449684af13c6 0x10c421d8024820f 0x152c2b6854f0e86))) (q (q (w 0x278c0a7817f020e 0x24b400288451466 0x143c4b9815d09c2 0x7ac48c897b003a) (w 0x33c4c384af097a 0x1b9c1a340259042 0x2dc44c141078e4e 0x1b944b18725029f)) (q (w 0x336c0b0822112d2 0x7ac496807b1606 0x944b984e101f2 0x960678987003a) (w 0x161c2e286030641 0x25a44e18725029e 0xae40c286df0dca 0x53e08081eb125a)))) (q (q (q (w 0xdec471822d1089 0x2a14203837706fa 0x14440f580cf130e 0x147441081010a32) (w 0x53c4c18025127e 0x33c4c38025127e 0xada0aec01d12e6 0x24644bd8a850d16)) (q (w 0x5742b689830a32 0x9449f810103d6 0xb041a8415d803a 0x5745c480470b92) (w 0x53c28e88211306 0x261c012893f12e6 0x576086801d019e 0x7c45ec81af10b9))) (q (q (w 0x1244114853d0fa6 0xcfa0bfc10d1466 0x5fc4b483cf0732 0x40415583ed1466) (w 0x8a4034417f829e 0x7c40d7833e80d3 0x434519849117b2 0x11f43a08744831b)) (q (w 0x1d40348a710b86 0x14422818d0fa6 0x4040f5891912f6 0x5fc0a7862d07fa) (w 0x209c3e9406992e6 0x1c8442286e1031a 0x57403483f90aa6 0x1464288891912f6))))) (q (q (q (q (w 0x53c28e88210202 0x261c012893f12e6 0x24fa012c01d019e 0x1d601280698392) (w 0x24b20a7c1631259 0x50a0aec01d13b2 0x6940bb81390342 0x4e609e81ff0156)) (q (w 0x6241f986250579 0x4e45ca885d0216 0x4f41a88289016e 0x42e08685871466) (w 0x15444178aab0045 0x42c42281d902ba 0x38c3e9814f12d2 0x25ec28780eb097e))) (q (q (w 0x1fec06789871232 0xb6c28e8821004a 0x121400e85c100ea 0x260a011c983125a) (w 0x117410540e393b2 0x1c7c39189ef0d6a 0x15445b8813985b6 0x144448c81d901c6)) (q (w 0x260c24285c10a32 0x153c09c414f8b2a 0x144448c897b07f2 0xd4209cc9830a32) (w 0xfdc03f896504b6 0x7b43e9810b1102 0x211409e813901c6 0x8c2ca8969029e)))) (q (q (q (w 0x143c49685c1090a 0x1fec0678987003a 0x1d428e8821004a 0x1fec277810d1306) (w 0x7f2011c973004a 0x180c4c0803d06ca 0x261c0d6896912c6 0x943fd80cf003a)) (q (w 0x8c03a851d1042 0x40418d402392e6 0x93441740258022 0x327422d8059009a) (w 0xb6c0f58c9f0ec6 0xa84012831b090a 0x74492813509c6 0x444b8890f12da))) (q (q (w 0xf601184ed0046 0x19545d1816f0b3d 0x258463d86030162 0xd4414180250b2a) (w 0x138c150851d1032 0xf434784ed124a 0x33c00e850f12ea 0x7608680230022)) (q (w 0x7400886bd12a9 0x9655788a28047 0x94413403d863a 0x158c02a821c804b) (w 0x13608681f1096a 0x63a02ac1010179 0x3844ae405986fa 0xcfa03ac01d0046))))))) (q (q (q (q (q (q (w 0x157c0fa82f51836 0x144188407f8d2a 0x25a4058866700fe 0x139c496807b030a) (w 0x1fe34a87fb0202 0xa4c5f8805115e9 0xa7410282ff0abe 0x1fec080831d0fa6)) (q (w 0x33c2f386de819f 0x24b400389690786 0x1fec34a807f09ce 0xd9464b407f897a) (w 0x2abc15c40e3829a 0x38c471410b873e 0xdf408540e392e6 0x38e071884500a2))) (q (q (w 0x1fec08082db09ce 0x257403a807f1306 0x4d6011850f003a 0x1c94059814d11c5) (w 0x2ce37186e50da2 0x323c11d8b2d0275 0x161c2ab8c350286 0x50a09cc25505f6)) (q (w 0x33606686330382 0x33209dc02312e5 0xd42066c1f50abe 0xb9c62180cd016e) (w 0x2ca05bc10d1466 0x79c16f831d0912 0x7d405b87d319ae 0x2ce49689830abe)))) (q (q (q (w 0x211205bc2e506a1 0x2cc02cc05100b2 0x1fc09a84e70276 0x143c00e895d0ff6) (w 0x2802066c02300ea 0x14c1fa826107f6 0x157c0a682bf09ce 0xb4c04c405383ea)) (q (w 0x181c05a833d0b8a 0x5b417c80a900a6 0x1f4c47184a9043a 0x24b40c2803d12d2) (w 0x25742af81f509ce 0x8c03a87fb003a 0x1fec08082e1021a 0x1a62029c02300ea))) (q (q (w 0xfec1968a3d0b52 0x195432c81a5016a 0xd2c0bd83b51192 0x2a40e884a1096a) (w 0xdc01e87d31886 0x161427382bf125a 0x12f42af81f5029a 0x261c4c1871312d2)) (q (w 0xdf4273810a806f 0x238c01b884500a2 0x14c4c186a505b6 0x744ae83950a1e) (w 0x3343fd80750202 0xc2418e40378046 0xaa01ec92d0fa6 0x1eb4204868d08ae))))) (q (q (q (q (w 0x3232029c5f10e6e 0x185c02983bd0786 0x2f541b982a70c9a 0x1940a183e5061e) (w 0xf140528a7f0722 0x25ec0a6821d04aa 0x304496855f1232 0xb9c17e82ff0952)) (q (w 0x7d4273803d0276 0x261c316801d12ba 0x8c3fd8075019a 0x8c471810d006e) (w 0x1d43fd810105c2 0xbec4d0403d8046 0x8d432a81a5009a 0xd2c0bd82a90152))) (q (q (w 0x238c621821d096a 0x7c63289690fa6 0x7d42738585125a 0x744ae850f0abe) (w 0x1fec03a8101097a 0x1a944c18037130e 0xe5401180cd007a 0x1fec03a8059021a)) (q (w 0xb5c0b0401f8046 0x1b7c1cd83a102b6 0x13ac00f40378e3e 0x7e00e802312ba) (w 0x157c01ec0bd1089 0x13641087fb01f2 0x1f4c66580551089 0x261c2f886df063a)))) (q (q (q (w 0x139c49f892d0a4e 0x13441087fb09be 0x8c00e895d003e 0x1e1c496404d8a1e) (w 0x20843fd80f909ce 0xb6c00e895d003e 0x14e011804d1306 0x161c1878bd71869)) (q (w 0x25cc12a813905f6 0x156471814d12d2 0x16607c874f0631 0x24b402c80550079) (w 0x3e426f84e7127e 0x257400f88210ff6 0x14c011804d003a 0x74011895d09d6))) (q (q (w 0x7e3648a18803b 0x1992011c9910ee6 0x25d201ec69d0472 0xa844aa80110a36) (w 0x154c0e98cba809b 0x441ae881880a7 0x138c09082a10a3a 0xfac1974055803a)) (q (w 0x255202cc389029a 0xa8a02ac01100aa 0x1d6086814d03e6 0x2964ba851b126d) (w 0x4402a84e30099 0x741ae88fa809b 0x2740f0850a80ab 0x199c1ed8ccd0c8e)))))) (q (q (q (q (q (w 0x180c17580b10df6 0x27608684af0a1e 0xf942a488c91089 0x260c5748cbb00a6) (w 0x1b8c4f78b09013a 0x24b403d81610dbe 0x12bc00e88fb0412 0x1384041892c813b)) (q (w 0x77c07c809d12d2 0x1fec4ae80551042 0x20e02688e3009a 0xf3204ec04d00a9) (w 0x23243968b0907ca 0x21142a486e90dc6 0x12140298cbb02c2 0x824496807b0b82))) (q (q (w 0x12f448c897b0b16 0x1ec58140b1895e 0x138449680f903be 0x77c05889690452) (w 0x238c3fd882101f2 0x260c04e88210a42 0x257400e808319e2 0x9545534083809a)) (q (w 0x2d64b9809d8272 0x2f64578b4d0285 0x238a05ac0b511c5 0x25ca02cc10d00b2) (w 0x283c19740c184aa 0x77c47182c3049e 0x15441080f912ba 0x2cf41ad87fb0106)))) (q (q (q (w 0x43400e804d11f6 0x2a9c04887e480ab 0x20e08682550422 0x2082048c92d12e6) (w 0x42e28e80cd86ba 0x23ec4ae8055127e 0x70a02ac01d009a 0x238a090c1770716)) (q (w 0x23ec2a9884500ea 0x4d62918821003a 0xbec2c385570179 0x24b464382628273) (w 0x95455381390106 0x77442281d312e6 0x143c09a88e300ea 0x146c49f801d11f6))) (q (q (w 0x261c08685231042 0x7cc0a2812080eb 0x17e44b44121821a 0x71c02d80bd0ce6) (w 0xe240a688c90f42 0x24b409088e300e2 0x154c42281f309c2 0x23ec28785490ade)) (q (w 0x12bc2918821003a 0x260c4c3851b127e 0x1fec02a86a300ea 0x6fa02dc04d12ba) (w 0x2ecc31480bb0332 0xfdc2b280f70b6e 0x25cc4f1858704ba 0x7cc257850f017a))))) (q (q (q (q (w 0x24fc2918821091e 0x7447d83890a36 0x1c4c4b440bd829a 0x2eca05ec983017a) (w 0x1ec2e0848502e6 0x824058892d01d6 0x1acc30c87448163 0x121404383ef18ea)) (q (w 0x2e242fc84e1125a 0x21140e980b112d2 0x143c02d88e3017a 0x144c28f891912f6) (w 0x260c4c3851b127e 0x1fec02a86a300ea 0x20fa02dc04d12ba 0x1d649687d319ae))) (q (q (w 0x176403a82030935 0x21e00583e50bea 0x9541d1803104e5 0xc6177897305fa) (w 0xc40a18129074d 0x2a9a018c10d11c6 0x23ec47180310182 0x261c2918821003a)) (q (w 0x52c1ec403192ba 0x238c464838913c6 0x12bc10481b30286 0x1cfa058c12103e6) (w 0x23241f28bb9003e 0x211425785bf11c6 0x211405889691716 0x143c2a4856d0aa6)))) (q (q (q (w 0x146c49f801d11f6 0x278a00fc5231042 0x2c625780a70ac6 0xba205ecce11191) (w 0x4340f984a30156 0x2c605889728253 0x44409080f71765 0x2c60d980b10286)) (q (w 0x71c0bd84690141 0xe240a688c9089a 0x2860f984af11c6 0x2840a189e312e5) (w 0x24fc2918821095e 0x143c00e88fb0a36 0xfc573809a8143 0x138454a8359042a))) (q (q (w 0x7cc08f80af07ae 0x8c5c5403f821a 0x50c094809b8fa6 0x25a40508b95007e) (w 0x16c018801f0162 0x146c49f85231042 0x23ec3fd8055130e 0x134287895d003a)) (q (w 0x2e5422580de807f 0x4840d286590cba 0x123c0bb818101d2 0x7cc01f8111028a) (w 0x208400e88fb0a1e 0x146c49f84af0a46 0x1344ae8055130e 0x2861fb8972807f)))))))) (q (q (q (q (q (q (w 0x16642cd85d90ec1 0xd1417b80a707c2 0x1e340be84b91766 0x2840a18111061e) (w 0x8240d9875309ba 0x21a053c10d095e 0xd641fe84dd19a6 0x5445954087821a)) (q (w 0x1f4c1808087025a 0x7447d85bf0046 0x8a442281d3095e 0x208428d893f12d2) (w 0x24fc5c589870a46 0x34a043c9870a36 0x44425c815318ba 0x264101830108e6))) (q (q (w 0x16fc03a8a3b0286 0x24b41f280a100f6 0x21c3a984e109ba 0x23ec28780a712d2) (w 0x12bc2918821003a 0xc400f851b127e 0x211447181d300b6 0x261c4ae87fb007e)) (q (w 0x155a03ac04d00aa 0x238c4b985c50b0e 0x11ac230864c810f 0xbdc1f085990b36) (w 0x5f425c8bb3068a 0x50c088830f0f1a 0x12bc0d98753010e 0x692043c10d11c6)))) (q (q (q (w 0x80c05183490316 0x3604d811f001a 0x106c38189cb0e69 0x3f40778b330dee) (w 0x24644bd80410d5a 0x16fc03d822903a6 0x15a42368cc08137 0x50c04c81110972)) (q (w 0x1f4c10183010136 0x238c3a983fd0046 0x2e2c4ae87fb108a 0x1d40438969001a) (w 0x7447d850f007e 0x148c41085130a3e 0xc400f851b127e 0x1fec02a898700b6))) (q (q (w 0x382006c04d12ba 0x261c410801f8a4e 0x3400e88fb0706 0xe9c068804e8047) (w 0x2a8a018c10d05c6 0x28c04580d508e6 0x2a9c0188142807f 0x25cc551825508e6)) (q (w 0x1f4c39882e3007e 0x1cdc00d8b0b12de 0x17e464383c31452 0x260c49f88e312d2) (w 0x7447d897b1232 0x81c05a88e30122 0x261c3fd802309be 0x3400e88fb0706))))) (q (q (q (q (w 0x4044f888848037 0x1344584826c8063 0xfc38a8318807f 0x1f4c4d282dd0912) (w 0x1362e0807b0202 0x2c02683590439 0x81c0a68389038e 0x2114471801d11f6)) (q (w 0xd640bc400b821a 0x21141c4814d0016 0x8c103801b1306 0x238c006801d11f6) (w 0x2e086893f0ff6 0x18644b786b30061 0x1be457f88de8063 0xc44b78001044e))) (q (q (w 0x170403d81010c32 0x1a345c287ae8003 0x221415c81ab0352 0x41fe81010612) (w 0x24644bd800b0003 0x24fc3fd89830036 0x7447d8383130e 0x161c26f8183001a)) (q (w 0x2005c00d12e6 0x649f891912f6 0x24b4313804712e5 0x157c26f88450002) (w 0x6c3fd800b0aba 0x23ec1c189871306 0x382000c00d003a 0x44b48183030a)))) (q (q (q (w 0x600d800d0ff6 0x238c005c10d1369 0x7447d800d0046 0x600684e90002) (w 0x2112006c15500d1 0x34000401b8026 0x7408588fa801b 0x364ae800d130e)) (q (w 0x2574006851b00d1 0x4275800102aa 0x600081550192 0xb8c1e9842d04e1) (w 0x19741a081fa801b 0x4b426e832d065e 0x335c1cb815907ca 0x344968c871306))) (q (q (w 0x28d448b893f095e 0x1dac37386c91386 0x24b454387730ed2 0x404e89690106) (w 0x3e44ae81df1306 0x95455387fb1042 0xd74006c97311c6 0x25a42fc89a2803b)) (q (w 0x44c1809d0aa6 0xc0c422897303a6 0x3400e898711c6 0x65a006c95d0ff6) (w 0x11fc24386b716f2 0x29742a5854f0de6 0x765098c290f4e 0x9cc10780810721)))))) (q (q (w 0xbbc12a83a3132a 0x164471810d05fa 0x9ca011c00d12e6 0x1b244718255085a) (w 0x8c4c38a130f4e 0x208407c897305fa 0x34177895d0ff6 0x2bf2011c35d001b)) (w 0x24b43e98cd7090e 0x63 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429167669),(2,53330676457503),(3,5192923329040936284947638702899240),(4,100616455241780),(5,1085491218207924381),(6,614085967264416267779046809640),(7,100609676443681),(8,2040039),(9,74960521948416937849954335),(10,1294366),(11,5132043912580033989117679601164433),(12,127008962437172),(13,74960521970972320187621429),(14,170158797699034916453775196613587469762564),(15,9150598488681985318941),(16,16118755641045396822674955363160367127),(17,626472621544328251162625482792),(18,292756517445337105),(19,1531270604227944453),(21,2535578531065224425210870703341584),(22,34155880939179279103795225),(24,614078711089628540780589293588),(25,2854832985567361368584321217242763839230353448),(26,279804977834523933116106801160),(27,69122147955566191689727427734732480532),(28,30528956027997586175893521),(30,136905372475432),(31,70620065061555931141512658512138018824),(34,1135023664799686749),(36,10330505465492771381255),(40,1116979579207557153),(41,34155733401248888705458196),(43,1245208),(46,5192893615455686093423522372681768),(47,4612194980716792684617),(48,64987142326133364151984153),(54,446468079780808867878734050117595882135570),(56,4694644460956812871805581199450174383695577113),(59,1139542661952815261),(63,344406966280476911413578999939820088205365),(66,84121834545192),(68,7231862353554964619397),(69,79723788017704),(70,1117010917370028062),(71,1966192),(73,16711868500),(74,4612194980717128228937),(75,140754200338472),(82,1135033564162433117),(86,1026874044844417049),(89,189339732045078351527272994469790233179020428952535065),(91,9334849727502056824872),(94,4503227309703179664397241121161351),(95,3579082721601907925009),(96,136351724134440),(97,3726656680787848798228),(100,2039832),(101,532378599793567362925697572997),(102,139104865493020),(103,25579100035158570735410387681700452446760174264360),(108,4169401049958750429215),(110,34155733486817281222803473),(112,136354543099988),(113,344406965753072345673764936831406417584148),(114,16711745608),(115,16712073328),(118,16711352344),(121,2039990),(129,72846340956972236466946222),(131,71946615370704290883761966548881915910),(132,20771337609743357579739415999789916185),(134,163),(135,86321663205428),(137,117107988783156),(138,968374535332282392),(139,86321931657268),(140,1116978479695929377),(141,117108257234996),(142,86321663090740),(145,117107988668468),(147,10330559516384881221654),(148,72845344666133778486403207),(149,1711436583582441549),(155,16711975012),(159,12953296948),(161,9798992004),(164,614091105309866124841918464016),(171,238708374114566152),(177,454910296507981865),(178,1040437629077045423),(179,9335137974920974434463),(181,7932924198398115086472),(184,139104932995112),(186,104465886789684),(190,7748474770410060284051),(192,968376734893375635),(194,3726625148993387438105),(195,136902150586440),(201,227056533880894),(205,76473450389643359174238353),(206,90170222338100),(207,96725429056282854917644313),(214,1116976827005837353),(216,4612068841989846761484),(219,97867541938228),(220,11611119668),(221,869295344268509224),(222,2398355970353002610696),(226,90718635196456),(229,40047415470692786307509481039243386920),(231,9298275959189220360223),(235,214),(237,9150598488680643207209),(241,12282388532),(251,16912449560),(252,125905154768936),(256,1878069770600489013),(260,16644743369),(265,2398355975300804935697),(267,629983153593400689165586200675555561234244721766132588394874483127695212324134930),(268,16979828788),(269,8523427204578262851624),(270,549710363957796167558068674705),(271,16979959860),(273,824246153050751028),(274,563003284097843229),(277,519970067997303138912428745599190470869036),(279,95668384538676),(280,3136297812335899353094),(282,125905692565544),(283,100616321007668),(284,136905372803112),(286,139099899183156),(287,864791743836618804),(288,100617059221556),(289,1031422181135917108),(290,1117010918040305694),(291,1031422181739896884),(292,1031424930250530868),(295,100617059360808),(298,127005875298344),(299,127004801294376),(300,100615381483572),(303,12953264180),(304,1035923583015108649),(307,954848893110493205),(308,138555176222816),(311,8892371093251708624936),(313,1044931881714614312),(314,8855301943827497320489),(315,70124449847711473973084200),(316,1085494515534463016),(317,1044931881580167208),(318,72846082535909921343668276),(320,1783483730447679532),(322,8892344059557907259444),(323,5111711971772292256281481385705525),(325,15436882135),(326,102266259734690),(328,16979968157),(330,72543482146124789858730036),(332,16711843924),(333,57732960133608930253275176),(336,1736788),(342,2040022),(344,132503030833192),(346,106114751782952),(348,84633957858827069777190932),(359,182),(374,1085469776657268881),(375,132504104607784),(376,136904835899432),(377,132506789388328),(383,132503030603816),(385,7932969247039175237672),(386,16644874292),(387,436895895179730969),(388,154487088390169),(389,1585320401322631197),(393,869295344269312052),(394,15975173130948329078804),(397,136904634458136),(398,84627943648315083336130577),(402,279803768465896889575868178452),(403,594280135008082811167705833496),(411,1265562078530797588),(412,69823399006939383589814312),(413,8892393618947298459688),(423,34155733486841473699938324),(425,257513593465923039463133675537),(426,2619734912536380850180),(427,16980123700),(431,279803768724151291762180300820),(432,136353871503511),(433,968374536943902772),(435,2039961),(436,16711868512),(437,53171270007003704591520702441665863721),(438,138551351435420),(439,3579082728196763017236),(440,72846082373759442292351016),(442,563003285104205849),(444,9335083938325132976273),(447,563009331411796000),(449,139104865755329),(451,1031424929914322984),(453,869299742315896989),(454,860288145685758111),(456,7932924201697455186054),(466,122416283436329225825755142),(468,1040457422299242536),(469,13023815693936053395461),(470,2431073904870263988886923507941674731149860904),(472,262473514794756239832910438404),(473,968374534258720808),(475,684600474036764705),(479,1878069770600488980),(480,257515709381282286892631638024),(483,968378385771470900),(485,2292159901028925924346538777354265),(488,37782510914149167978160176),(500,8043748802220925706402),(504,5192923327529852774867304413634710),(506,72845713664078841734471825),(511,107),(513,9335137995816191844509),(525,15053020595190753755202),(538,9445818460806795747490),(562,262472306053458110236139733022),(582,7140240110045289796707033200984080),(583,959367336615452819),(609,11806208975237504294929),(642,563003285909536799),(643,549700692145365843257385468049),(663,436900846605934617),(666,1139547060267884750),(673,279803768724151286813908172808),(675,6896247071900905226262980759437316),(683,8560329705974398378119),(685,1080982120351064196),(697,1585320401323024457),(700,13577312602188096856112),(722,2398355975300804952081),(725,68725181423645),(751,131954348261448),(754,99135643833552435346219033),(760,229253879078937),(767,14942340134597927993410),(781,28412671639275495575904288),(782,4058707070319363227680),(792,106114550349876),(820,18858614876),(827,115153910974974218081640473),(848,2150116177182228783602249391816713),(857,14647012049144898576388),(858,3481969),(860,1823994134176776196),(861,3318039),(865,76171182027723709994508341),(868,3547445),(869,3318025),(874,14905446628855839596585),(876,2435105338364073656324),(880,3449113),(882,3514649),(883,3547417),(889,3547421),(898,3547433),(909,2150158270771006118226982751887364),(915,3547457),(916,16711991521),(925,154487558414356),(932,3318097),(934,2271892346101135253292025345753104),(937,1117010917370028164),(945,279796513545776008663348224020),(952,1085494519158989007),(956,106390084249001693230407705),(974,67103463518287554891948182),(975,89464679944432381115809817),(989,29319845709414272392757277),(990,4612140917726900461600),(1004,3579051200253008257049),(1007,37782510914157413711216669),(1011,136905372770497),(1062,968379483134885918),(1064,16912449632),(1068,1139547611097202752),(1070,136354073264332),(1076,983009019136208714960300400665),(1078,175926222774297),(1085,136903425425432),(1088,1116979029519540358),(1092,954875284611965065),(1106,238049972101149),(1120,563003286044188752),(1121,29319845686869884097708052),(1139,1265567026333163540),(1153,30528513220542283947081736),(1157,72845455265533977341075596),(1158,106389641527147772022104089),(1163,102762421323924269040902169),(1165,136349240836228),(1181,240188780772654411993527296020),(1207,119688268305299409180672066),(1230,3416445),(1237,3383679),(1238,84627943612266493228793864),(1248,3449141),(1249,3416405),(1253,3514721),(1255,4169401061503622438929),(1258,3449173),(1259,34155881083312061513474077),(1261,12986944727637813633041),(1263,563003285439946777),(1266,17614238560735380225243086713983975468),(1271,3416373),(1273,2793781),(1274,563000535318528031),(1278,29319845709414273399390228),(1285,563000534513254420),(1286,68725651185684),(1298,563000535318773792),(1305,1139531116677685405),(1306,3449161),(1307,279807698175895011507852148768),(1313,864776896871931929),(1319,3449129),(1326,563003285909930016),(1334,262472608284849956900842233900),(1347,12987016787981905764384),(1348,563003286044246048),(1350,3514697),(1354,106114550349981),(1356,9445602257235269116061),(1363,118209782268051),(1370,99135643779503741924089881),(1373,20670881845),(1380,1585320401322631193),(1381,563000536660877337),(1384,139104932995301),(1388,1441187618107940889),(1393,229254349103124),(1394,1531274456545533977),(1399,9445602249538486378641),(1404,10330613570575056158737),(1411,7379400274594278998037),(1427,1445738495661514760),(1431,187475122028636),(1437,12987016787981436035104),(1439,10330469431197724491796),(1451,1589824000480419869),(1453,954848893111279751),(1454,12544222866020157857817),(1457,9298185943824139460677),(1458,27808430103891370167140360),(1471,968380035039117471),(1476,1117018059497611305),(1482,1117015317564457119),(1485,77380144848956864352092305),(1491,136905372795073),(1496,563003286044024861),(1498,4612100385331193577503),(1503,175926223003680),(1507,1531274456545304595),(1509,990910129816895557),(1514,7932955736241568268447),(1516,8892371093253319286929),(1518,28992053340),(1520,194068164771872),(1522,1589788262325731336),(1523,8892375605650314944687),(1530,1441205211435089949),(1545,15089819494548301324294),(1563,1116978479696093205),(1579,22884556820),(1583,12987016787981905371153),(1586,4169292959166962499601),(1608,6490650879656382514362219577262084),(1610,62569327476838052316414088),(1611,1040432130780553366),(1634,14906410425567597305888),(1639,1000352269719303060980098236441),(1641,8523265057398753345686),(1643,1117002668414541833),(1650,1035913686403522593),(1651,12986944719391476154397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21140e980010a09 0x8c4c388e30606 0x364ae87fb001a 0xabc19980db0d41) (w 0x6541d088c302c2 0x7ac07c8bf5033e 0x159405b83ac8047 0x7c45198365043a)) (q (w 0x19d44c34047821a 0x35c0978845008e 0x24644bd8cc50d72 0x26743b9872703d6) (w 0x260c496890d0ed2 0x1cc00088fb12ba 0xc446181610086 0x1bcc011882103d6))) (q (q (w 0x1dcc39386e70d92 0x24b44c18485121a 0x25ec48c895d11f6 0xea40a140478002) (w 0xd4247896912e6 0x57c098804b108a 0x3bc648804100d6 0x238c0f5804701fa)) (q (w 0x1b2437980231042 0x24343b987270dce 0x23ec4968983090a 0x44bd891912ba) (w 0x8c572893e8047 0x24b448687691386 0x257447d89830002 0x24fc62b8ae48047)))) (q (q (q (w 0xd600080f909c2 0x331459d85ff0aed 0x1b9437387250ee6 0x270c3b48c5e8083) (w 0x4cc0018bc700fa 0xe02186cb0d76 0x1c7c4e180270a8d 0x49c0218003198a)) (q (w 0x4040f5804102c2 0xe08081eb06de 0x1da41d589c30a8d 0x824001893e804f) (w 0x44c1802307fa 0x3447d891912f6 0x29b2001c95d0ff6 0x67c5fa857719ce))) (q (q (w 0x1b9c4f787250ee6 0x8e0f586df0dca 0x65437789c10631 0x10c03986d901b6) (w 0x140118b3f02c2 0x25ec00080f903d6 0x3447d88211232 0x8e496895d0ff6)) (q (w 0x2792021ca330395 0xddc18a854b0a9e 0x1e9c5448a5d06f6 0x10c4c38675144a) (w 0x40188005108a 0x24b40f5891912f6 0x2be41aa84088063 0x1dcc3b586e7146a))))) (q (q (q (q (w 0x1f4c66b89db090e 0x24b448c81a70086 0x10e29f8bcb11c6 0xcc3e985310395) (w 0x261c3538a5d090e 0x3bc00288450086 0x401880eb01fa 0x24b44ae88fb03d6)) (q (w 0xc011850111c6 0x333a011c7fb001a 0x31c39383150bfe 0x15dc2be87590906) (w 0x1bc36c8027178e 0xc24093816100ce 0x40d38a330292 0x4040f5891912f6))) (q (q (w 0x2112013c9df130e 0x404013803186de 0x7ac00084e1127e 0x8c01a882111f6) (w 0x344ae87fb0006 0x13841af892c8007 0x441081df01f2 0x260c001895d0ff6)) (q (w 0x8e2428a5c801b 0x2bbc3e94027925a 0x9c0e981e9108a 0x41ae89870d46) (w 0x1fec4ae800d1306 0x49a006c4e1021a 0x40457180210dbe 0x404571402183be)))) (q (q (q (w 0x2464010893e804f 0x2d5c18540338002 0x257449f80010066 0x23ec00680cd0067) (w 0x30c4b440358ff6 0x11e0868aee8087 0x11c42281d306dd 0x3743e980350d46)) (q (w 0x260c000893f0202 0x34019882112ba 0x363fd800311f6 0x7ac4968be11219) (w 0x34270803385b6 0x1fec4ae80031306 0xb41e540358002 0x2a41628274805b))) (q (q (w 0x11c464a81c701a6 0x2e541f480b90926 0x12e08681f110ba 0x12a021c3790085) (w 0x19402180311466 0x1040938161025a 0xcc1ca891912f6 0x3743e989df130e)) (q (w 0x7ac01688210202 0xc000898312ba 0x343fd8035127e 0xb603d8156801b) (w 0x25740ef8003125a 0x208427087fb01f2 0x2f40948b948067 0x5341c480cb0286)))))) (q (q (q (q (q (w 0x7cc257848f07ea 0x7a43e988e3006b 0xcc496802d0083 0x1fec4ae8003001a) (w 0x21140e9802c8087 0x25743fd892d0086 0xb647d84e10006 0x10e2be847506d5)) (q (w 0x1b9437387250ee6 0x1ec025c93b02c2 0x24644bd8001125a 0x1fec01684e103d6) (w 0x2972016c00312ba 0xd43e9404d8002 0x24b4471804d090e 0x10447d835d130e))) (q (q (w 0x74c282403591f6 0xd4422835d130e 0x2b2201ac8fb0002 0xd2020c1d317ca) (w 0x15da01ac95d09c2 0x1c4390876b0086 0x429f88e3091e 0x24b40f5891912f6)) (q (w 0x1c9c1b54043834e 0x297454487a708ea 0x402189870cea 0x24b40f5891912f6) (w 0x1dcc09881068087 0x21140f58ac90082 0x4496807b0086 0xd4270891912f6)))) (q (q (q (w 0x1fec019802d01de 0xb6006800312ba 0x82019c73b0571 0x25740008919034e) (w 0x86016893f0ff6 0x257401083071089 0x86016893f0ff6 0xd608681f302cd)) (q (w 0x3401a89df130d 0x1fec016893f12ba 0xd647d80211042 0x211456480270ed1) (w 0x24fc4ae8001006a 0x1f4a013c7fb005a 0x261c01288e30336 0x7ac018810113be))) (q (q (w 0x4040108821004e 0x4006802d127e 0xe001895d0ff6 0x2b2c3fd400d89be) (w 0x261c006893f0002 0x8647d80030706 0x2a62012c10d0519 0x4341174027821a)) (q (w 0xc60868630805b 0x8f201ac10d1529 0x4341c64041821a 0x136086827c8087) (w 0x334a027c10d0a0d 0x43410e4055821a 0x16e086843480b3 0xe2a033c10d05d9))))) (q (q (q (q (w 0x4341424069821a 0x1c6086831280df 0xa6a039c10d0529 0x4340dd4075821a) (w 0x206086827680fb 0xe92041c5ab127d 0x1c7c662831913e6 0x1b7c0b0806b15c6)) (q (w 0x426f893f15c6 0x24b4001891912f6 0x1fec07c81191306 0xa035c0211042) (w 0x157c02c408781c2 0xdc3e9884506ca 0x25ec0008ae318ca 0x40401080031232))) (q (q (w 0x2cc4b940378ff6 0x84001806b0ff6 0x260c01b88e280b3 0x144496806b010e) (w 0xde010808700b2 0x137c02ccacb127d 0xc0008037130e 0xbfc3e940378ff6)) (q (w 0x1b7c24a831d0ca6 0x24fc00385f10a6a 0xc34a860309be 0xbcc49687fb0042) (w 0x3402c4007806e 0x40038059930e 0x22943ac40078ff6 0x21c3fd892d122e)))) (q (q (q (w 0x4410800712d2 0xf0c19b80ce80d7 0x426f893f0202 0x16401080030ff6) (w 0xdc035800712d2 0x1e49687fb0002 0x3e40068033127d 0x8400088210232)) (q (w 0x38a006c7fb000e 0x343fd80870202 0x1c010898305b6 0x137c03f893e800f) (w 0x840018539000e 0x1fec0008059001a 0x152001c00309ce 0x238c0a0897306b6))) (q (q (w 0xa003c8fb0006 0x2084041800d89ca 0x24fa010c007130e 0x12143dd803389ca) (w 0x260c0018001125a 0x2574010882103ca 0xdc2778002806f 0xdc2758002806f)) (q (w 0x15cc38f836a806f 0x2d5c57187bb0aee 0x7202ac10503ca 0x6c450582970052) (w 0xa613788e2803b 0xde4b980370006 0x246400080550065 0x2084010892d12f6))))))) (q (q (q (q (q (q (w 0x13ac001803712ba 0x8600184ef0006 0x1a8c01382b50069 0x2e543ce885c804f) (w 0x23ec00380268067 0x24fc47d801b0042 0x1e496800309ca 0x21143e98553139d)) (q (w 0xa4200dc1ef03fe 0xfdc12b80630176 0x238a013c1691102 0xce4471403782d6) (w 0x1564b98003010a 0x9c42281d906dd 0xdc272893f01d6 0xc010801b12e6))) (q (q (w 0x260c00380550002 0x86c4b4400792ba 0x1c4c3809511c6 0x25cc00184e5127e) (w 0xd844c1895d125a 0x25cc00180290006 0x238c1ac8c96800f 0x6e01088fb12e6)) (q (w 0x6a013c01311f5 0x24fc0138845027a 0x6e496800309ca 0x1dc2b28365009d) (w 0xfa00bc01707e2 0x276c51b876d0c2e 0x1704242807903da 0x1aac00b402785b6)))) (q (q (q (w 0x1f4c1ca802111c6 0x6b44b48587004e 0x44b9895d1306 0x85a00bc003027a) (w 0x1c9c38289d5146a 0x23043d387a10a9e 0x283407a88e30cea 0x25ec48c8017130e)) (q (w 0x24fc2e084850042 0x161c01387d309ca 0x260c00181ad12d2 0x5e000897312ba) (w 0x257400b80d91089 0x1c496801b1306 0x6e09e8032802f 0x242c01a402780d2))) (q (q (w 0x2f6401384a30156 0x2f9c01a402783de 0x25a447185870b8a 0x24fc01387d30072) (w 0x25cc001800109ca 0x84003895d125a 0x100c4714027802e 0x8400b897312d2)) (q (w 0x24b40b180068053 0x139449f80290067 0x99420440298006 0xf941de847300da) (w 0xa7c26e85a70ca6 0x13c28184b50c0e 0xb244bd8b9510ba 0xd43028b9a806b))))) (q (q (q (q (w 0x2aec04440358592 0x604143891b088e 0x2ac329806705f2 0xdcc00d86050946) (w 0x1e9c364803507a2 0x7bc33a85730d4e 0x1cdc3b880f5027a 0x238c2ab82010ed2)) (q (w 0x283407580bf0fa6 0x24fc000895d11f6 0x261c001802109ca 0x25a44b985c50b0e) (w 0xa4272893f0066 0x1c4968003004e 0x4c0014007802e 0x211447d800d127e))) (q (q (w 0x2572006c92d000e 0x340038845000a 0xc277800309d6 0xf0c67289fc8007) (w 0x25844b88925090a 0x444aa8267126e 0x1a4c04b84e909c6 0x23ca002c01111e6)) (q (w 0x16002801106ba 0xd3a003c0930005 0x1fcc006c10103d6 0x4449280138022) (w 0x44000800712e2 0x13a400889550006 0xc00080050006 0x20643ef8974800b)))) (q (q (q (w 0xc008848519ca 0x1e0018011124a 0x207c4c281df0039 0x23e448a89770bbe) (w 0x24dc13380070ff2 0x4001801109c6 0x5e080834e800f 0x74c41e830311b5)) (q (w 0x1fcc00888f3002e 0x249400884e3126e 0x400389710022 0x8a003c0030022) (w 0x1fac48e894103d6 0x1fa4565892e802f 0x1c36180170026 0x1400184e30002))) (q (q (w 0xc274801112aa 0x1e0088ce4800b 0x20f43e68693008d 0x34003801111e6) (w 0x1ec2a180dd00a6 0x1e27182990202 0x4040088a0d12e9 0x1fcc2718299000e)) (q (w 0x25c400889250022 0x4427489550022 0x160018001000a 0x1e4b0805f126d) (w 0x1600184f10009 0xa006c3bf0ed1 0x9a2002c00509da 0x40c44440139596)))))) (q (q (q (q (q (w 0x181c11a827b0b4e 0x23ca00bc2830562 0x1411c8011174e 0x61449b401b8006) (w 0x44064801d92c2 0x8e27180028043 0x6c27187e70041 0xc002862d030e)) (q (w 0x860c288d88037 0xc008801b11e5 0x8601088d28037 0x24dc4ef817112e9) (w 0x4a013c4e30022 0x138c013893302e2 0x4e00887f309d2 0x243c49b81010095))) (q (q (w 0xffc014c07b03d6 0x4e27180130022 0x24744ef8ad1125d 0x1fcc1b484e30026) (w 0x9c1b440138022 0x184014402781da 0x9c00980110042 0xc00d80230002)) (q (w 0xc0088925000a 0x4426f89548043 0x72010c0210006 0x249401380130022) (w 0xc00280210022 0x443f9801b0002 0xd9c00184ed0006 0xe4a780018006)))) (q (q (q (w 0x600180010559 0xe0af83550815 0x2f52002c71b08c9 0x51c0a140138086) (w 0xcac12783928037 0xc3c25b8aa702fa 0x860a08258803b 0xc12011c01112e9)) (q (w 0x41ab40278002 0x408d80208053 0x9c27182ac8043 0xd6324827a8067) (w 0x23a454380fb0019 0x3628d8a431016 0x6e201bc001036d 0x408940398002))) (q (q (w 0x11e0008122807f 0x862025c00103c5 0x40ba404f8002 0x156000822280a7) (w 0x8da016c0010059 0x401840598002 0x10600080408063 0x90a030c0010481)) (q (w 0x412240638002 0x1a600080ac80cf 0x922035c001048d 0x412c406d8002) (w 0x136000804c80ef 0x6203cc001047d 0x400440198002 0x1fe000810e8013))))) (q (q (q (q (w 0x4fa041c001022d 0x408e40858002 0x1be000806e810f 0x97a044c00103f1) (w 0x403840918002 0x24e00081c480e3 0xd8a007c001001d 0x40ce40958002)) (q (w 0x26e00083868133 0x87a039c00100e5 0x419d409d8002 0x28e00083b28143) (w 0xeda03ec00100f9 0x41e340a78002 0x2a60ea83528003 0x25a043c0870285))) (q (q (w 0x22c1b840978d36 0x2ae01984fe8117 0x2b62056c4770af1 0x93c04040af85b6) (w 0x260c4c382f30082 0x2c616780890096 0x204127804112e9 0x6402580b105e2)) (q (w 0x50a058c2cf0112 0xb3c044806d0132 0x6405187f300db 0x24da04cc1d7059e) (w 0x2ce16780190066 0xec01780350141 0xcd40298147024a 0x19942768017004a)))) (q (q (q (w 0x204127802d004e 0x64025803305e6 0x2640aa809b0112 0x1aa43324035859e) (w 0xe5401a898305e2 0x9a01ac0b10cde 0xec201ac03509d2 0x27543a68b5d013e)) (q (w 0x152c0d887a10872 0x2414409867508ae 0x146c52e8a8907fe 0x3c04d80eb0b16) (w 0xd40598099059e 0x2ac1fe89430162 0x204127802d02aa 0x12c0448099006a))) (q (q (w 0xd44a682cf05e6 0x1ac03f81428077 0x1ae167809b0096 0x253204cc035129d) (w 0xd401d8099012e 0xc41278272806b 0x23ac179803b85de 0xb3c0448033127a)) (q (w 0x16c1954097806a 0x1a9c52e884d08e6 0xbcc337804b0a0a 0x2c4405852711f2) (w 0x1ac4778a43012e 0x28c036807d0fc6 0x14a02dc035059e 0x942828335109a)))))))) (q (q (q (q (q (q (q (w 0x290c02d84ed002e 0x1f8c00c803311de 0xbcc337836d00da 0x1ac405852711f2) (w 0xd4167807d0146 0x23ea00bc0970162 0x1f400b802589d2 0x23b200bc035059e)) (q (w 0xb3c04482f30076 0x644b88017006a 0x1043544017859e 0xbc43328081049e) (w 0xbe0178074806b 0xee195837d0119 0x2240258035004d 0xb3c1ca80170c5a))) (q (q (w 0xee1b9803a806b 0xb3c00c828b0069 0xbc2ad403583ae 0x12c12780610652) (w 0x13b400688ee805f 0x10447e88fb09d2 0x1ac3f188eb005e 0xcc051807d00da)) (q (w 0x18b4167809b0112 0x251a006c035002e 0x3600682cf0032 0x12c031855b00f1) (w 0x4ac2464017859e 0x1b9c4ce87730ef2 0xa043a488690dbe 0xb44165851b0daa)))) (q (q (q (w 0x146c5da810905b2 0x9c00c831a805f 0xe40214035859e 0xcc3eb8b5b00b7) (w 0x18413084f1059e 0x2b444ba406b8012 0x25c401382cf0032 0x2552036c2cf0032)) (q (w 0xd41ff800f005e 0x2cc036890f001a 0x2552017c2cf0032 0x2b244aa40898a36) (w 0x272c04482cf0032 0x640178ad90e4a 0x1b401a80b3059e 0x98401c8b5a805f))) (q (q (w 0x14c00480610086 0x64019814d00aa 0x5401cc2cf001a 0x13a401a8155005e) (w 0x364492402f804e 0xb3c01384ed0032 0x644aa800d005e 0x1ac0294035859e)) (q (w 0x18b41ca8017022a 0x9c00c800d005e 0x20f200bc035059e 0xd400b81550072) (w 0x9c27482cf0032 0x244479401783ae 0x1fcc00b82cf0032 0x1412017c2cf0032))))) (q (q (q (q (w 0x5c4794035808a 0x25d200bc2cf0032 0xb3c00b80190052 0x19bc0e980348073) (w 0x1ec3348158806b 0x205449081cd0a4e 0x1cc03180eb006a 0x34025803309da)) (q (w 0x5c038812d0fce 0x644a382cf004e 0xbc1678017010a 0x6441e80390166) (w 0x9c00c8729059e 0x2dfc4a3400d859e 0x12c00b8019001a 0x24c01b400d859e))) (q (q (w 0xfc03c4017808e 0x28c00b87530286 0x24fc01087fb00d2 0x253c00688e30096) (w 0xfc0a380788033 0x12c05180170286 0x6600c895c802f 0xcaa010c0950081)) (q (w 0x9e025814d00b6 0x1fec0a0808300ed 0x89401081f6805f 0x41b9802f1042) (w 0x2112000c8fb0ff6 0x3c013804f039e 0xbe025803a8043 0x21140a680c10011)))) (q (q (q (w 0x84410852f0aa6 0x23ec4ae800100d2 0x253c006801911c6 0x2603f80868003) (w 0x2d7200cc07d11c5 0x148c1e485fd165e 0x257403480188043 0x3400080910ff6)) (q (w 0x1dc049801a8003 0x66051800900b2 0xab4000801b81e6 0x3409b40338002) (w 0xde5d88818806b 0x1c9c1b980c50739 0x2f7401080530e9a 0x203c0a683750362))) (q (q (w 0x23fc41988d1160e 0x19dc33a4021814e 0x153c15080211032 0xd401b85530a96) (w 0x13b4022801101da 0x8c479802187fe 0x18b400884e309e2 0x415680330002)) (q (w 0x6e00d82ac8047 0x208c4c280fb0649 0x7dc4a08b63125e 0x1c4924037801a) (w 0x11400880370042 0x13c427688f3001a 0xab400d801109c6 0x444aa80010046)))))) (q (q (q (q (q (w 0x3cc000401b8002 0x8600082ad002e 0x25c440c89d7126d 0x5c42768011124a) (w 0x6c1568021006a 0x4447980330002 0x400889550002 0x8601e80e68037)) (q (w 0x2944b0805f12e9 0x6407284e311a6 0x6c01084ed0022 0x200cc00d0002) (w 0xc9c43d402389c6 0xce006809103ee 0x25045b187d91045 0x12140198007001a))) (q (q (w 0x640118045124a 0x8401e84ed0022 0x255400680010036 0x6c01480010022) (w 0x1fca003c001055a 0x44278800d00d2 0x6f2003c001000e 0x149428b841b1826)) (q (w 0x4400389548033 0x13ac000c1d70002 0x3409b8968800f 0x75c00380568023) (w 0x4c1278040800f 0x4e025809d002a 0x240a00ac4e70001 0x24b461b811900f6)))) (q (q (q (w 0x216447d401b82aa 0xf0c02e89728043 0x238c00b8041127e 0x4427484e7125a) (w 0x42b588510d2a 0x6c49f4023872a 0x13c26f84e90022 0x139c011856b10a2)) (q (w 0x13a41c1401b8002 0x2144003801b0042 0x20200dc0010ad6 0x10413c82550722) (w 0x12c2df80a312e6 0x13a427388e3125a 0x21440eb801b0b72 0x6e00880010ad6))) (q (q (w 0x50a010c3c316c9 0x28c0048753003a 0xe6c59380608013 0x240458cd7005a) (w 0x21447d8015005e 0x11e42f240098002 0xacc4d58a350456 0x130c30e871d0e42)) (q (w 0xdf400882d90152 0x24b447382b8803b 0x3fc2aa80048047 0x15ac2d28213003a) (w 0x761be80070002 0x28d434684590bc9 0x2efc38e87211356 0x4c435980190502))))) (q (q (q (q (w 0x661be87bd00f6 0x1b7401584590325 0x441e1815f0782 0x25bc165861a8053) (w 0x4401486b30032 0xf0200cc37d00f6 0x642aa802b000a 0x149400e802301fe)) (q (w 0x2464000856b0a2e 0x24b41e1800700f6 0xdf451280110f7a 0x23ec0288009002a) (w 0x426f893f0016 0xffc00d800702aa 0x27d2002c84511c6 0x82005c001003e))) (q (q (w 0x55449f8c370a4e 0x83466b84df1042 0x24b400588fb009a 0x1441081cd002a) (w 0x4400088e3108a 0x4274801b000e 0x6601388e2800b 0x76293802f1449)) (q (w 0x24fc00780191042 0x238c03384df11f6 0x142748001034e 0x22002c01b0002) (w 0x55402888e303b6 0x1404288fb000e 0x2600c80010022 0x2c47d81db00f9)))) (q (q (q (w 0x442281cd11c6 0x7449f400b9042 0x23ec08c88e309be 0x24410800b00de) (w 0x6c00381550002 0x427480050022 0x4a002c08f03ae 0x2a34001400990da)) (q (w 0x1c0c07f80f10dca 0x1ec3cf83c30ec6 0x24fc1258015125a 0x21141b984df17aa) (w 0x2e2416d80af073e 0x12c00380050012 0x24644b488e3001e 0x34000856b10a2))) (q (q (w 0x24c03280748007 0xca40968753135a 0x104410824f00c2 0xe5400b804f127e) (w 0x137c00040098096 0x1241188ab48017 0x2c49f82b90786 0x2b4006892d12d2)) (q (w 0xb6c00a892d0f3e 0x1b8435a80091712 0x1c843918a35149e 0x42b588510006) (w 0x238c0078007000a 0xbc1bf4003801a 0x144b485f9001e 0x13a44718003001a))))))) (q (w 0x238a001c1d70002 0x92002c00109d2 0xc2001c0010006 0x12c001828b02ca) (w 0xeb8001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h28 h59 h63 h64 h92 h94 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3941,(R u1 Z3 1),(R u1 Z3 1)⟩,Z815,Z1822,Z2778⟩,⟨⟨Z173,Z4009,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u94 Z3193 94)⟩,⟨⟨Z475,Z4080,Z475,Z475⟩,Z1228,(R u108 Z2275 108),Z3512⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,(R u63 Z1573 63),(R u108 Z2474 108),Z3816⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3958 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,(R u101 Z1891 101),Z2839⟩,⟨⟨(R Z270 u5 5),(R Z4027 u51 51),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),Z2052,Z3310⟩,⟨⟨Z504,Z4105,Z504,Z504⟩,(R (R Z1338 u92 92) u122 122),Z2344,Z3616⟩,⟨(R u94 Z714 94),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2589 u122 122),Z3876⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,Z929,(R u101 Z1932 101),Z2887⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,(R u85 Z1168 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3331⟩,⟨⟨Z548,Z4122,Z548,Z548⟩,(R u85 Z1488 85),Z2375,Z3661⟩,⟨Z772,Z1724,Z2666,Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z985,(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),(R Z4061 u27 27),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1203,(R u108 Z2251 108),Z3434⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4141 u51 51),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u94 Z1544 94),Z2417,Z3747⟩,⟨Z791,Z1761,Z2691,(R Z3924 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3945 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z820,(R Z1840 u44 44),Z2793⟩,⟨⟨Z178,Z4013,Z178,Z178⟩,(R u85 Z1066 85),Z2030,(R Z3205 u122 122)⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3524⟩,⟨(R Z669 u69 69),Z1585,Z2537,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3963,(R u1 Z41 1),(R u1 Z41 1)⟩,Z898,(R u101 Z1896 101),(R Z2856 u127 127)⟩,⟨⟨Z287,(R Z4031 u60 60),Z287,Z287⟩,(R u85 Z1112 85),Z2057,(R Z3314 u127 127)⟩,⟨⟨Z510,Z4109,Z510,Z510⟩,(R (R Z1389 u92 92) u123 123),Z2354,Z3620⟩,⟨Z730,Z1642,Z2630,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z934,(R u101 Z1937 101),Z2900⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,Z1182,(R (R Z2142 u41 41) u58 58),Z3339⟩,⟨⟨Z555,(R Z4127 u43 43),Z555,Z555⟩,(R u94 Z1529 94),Z2382,Z3668⟩,⟨Z776,Z1729,Z2676,Z3909⟩⟩,⟨⟨⟨Z149,(R Z3997 u43 43),Z149,Z149⟩,(R Z1011 u28 28),(R u101 Z1997 101),(R u121 Z3138 121)⟩,⟨⟨Z455,Z4067,Z455,Z455⟩,Z1216,(R u108 Z2255 108),Z3447⟩,⟨⟨(R u108 Z606 108),(R Z4145 u60 60),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u94 Z1548 94),(R Z2432 u127 127),Z3759⟩,⟨Z795,Z1796,Z2699,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z826,(R u108 Z1849 108),Z2797⟩,⟨⟨Z183,Z4019,Z183,Z183⟩,(R u21 Z1077 21),Z2043,Z3302⟩,⟨⟨Z492,(R Z4090 u51 51),Z492,Z492⟩,(R u121 Z1280 121),Z2330,Z3564⟩,⟨(R Z692 u30 30),(R Z1601 u127 127),(R (R Z2562 u49 49) u58 58),Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,Z920,Z1905,Z2865⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3319⟩,⟨⟨Z517,(R Z4114 u43 43),Z517,Z517⟩,(R Z1393 u123 123),Z2362,Z3645⟩,⟨Z748,(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3985 u27 27),(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z1957,Z2910⟩,⟨⟨Z403,(R Z4053 u27 27),Z403,Z403⟩,Z1193,(R u108 Z2198 108),Z3395⟩,⟨⟨Z560,(R Z4131 u43 43),Z560,Z560⟩,(R u94 Z1536 94),Z2391,Z3708⟩,⟨Z783,Z1752,Z2681,Z3914⟩⟩,⟨⟨⟨Z155,Z4001,Z155,Z155⟩,(R Z1036 u92 92),Z2009,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4071,Z463,Z463⟩,Z1220,(R u108 Z2259 108),Z3456⟩,⟨⟨Z622,(R Z4150 u51 51),Z622,Z622⟩,(R u94 Z1552 94),Z2444,Z3763⟩,⟨Z805,Z1801,(R u101 (R u85 Z2742 85) 101),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3954 u51 51),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R u63 Z2814 63)⟩,⟨⟨Z191,Z4023,Z191,Z191⟩,(R u85 Z1103 85),Z2047,Z3306⟩,⟨⟨Z499,(R Z4097 u60 60),Z499,Z499⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2340,Z3570⟩,⟨(R u94 Z703 94),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2570,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z924,(R u37 Z1909 37),(R Z2881 u64 64)⟩,⟨⟨Z335,(R Z4040 u43 43),Z335,Z335⟩,(R u85 Z1158 85),(R u121 Z2109 121),Z3325⟩,⟨⟨Z543,Z4118,Z543,Z543⟩,(R u94 (R u85 Z1481 85) 94),Z2371,Z3654⟩,⟨Z760,(R u101 (R u65 Z1703 65) 101),Z2647,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z408 1),(R Z4057 u27 27),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R u108 Z2205 108),Z3427⟩,⟨⟨(R Z587 u44 44),Z4136,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u94 Z1540 94),Z2409,Z3715⟩,⟨Z787,Z1757,Z2685,Z3920⟩⟩,⟨⟨⟨Z160,Z4005,Z160,Z160⟩,(R Z1040 u92 92),Z2018,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z471,Z4075,Z471,Z471⟩,Z1224,(R u108 Z2266 108),Z3501⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,Z1561,(R Z2459 u64 64),Z3780⟩,⟨Z811,Z1813,Z2764,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3942,(R u1 Z5 1),(R u1 Z5 1)⟩,Z817,Z1830,Z2790⟩,⟨⟨Z174,Z4010,Z174,Z174⟩,(R u85 Z1060 85),Z2026,Z3198⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,Z1230,Z2276,Z3514⟩,⟨⟨Z663,(R Z4162 u60 60),Z663,Z663⟩,Z1580,(R u108 Z2480 108),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,Z894,(R u101 Z1892 101),Z2842⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,(R u85 Z1109 85),Z2053,(R Z3311 u127 127)⟩,⟨⟨Z505,Z4106,Z505,Z505⟩,Z1378,Z2345,Z3617⟩,⟨(R u94 Z717 94),(R u94 Z1635 94),(R Z2591 u122 122),Z3877⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3977,(R u1 Z90 1),(R u1 Z90 1)⟩,Z930,(R u101 Z1934 101),Z2893⟩,⟨⟨Z365,Z4045,Z365,Z365⟩,(R u85 Z1169 85),(R (R Z2139 u41 41) u44 44),Z3333⟩,⟨⟨Z550,(R Z4124 u43 43),Z550,Z550⟩,(R u85 Z1490 85),Z2377,Z3663⟩,⟨Z773,Z1726,(R (R Z2668 u51 51) u60 60),Z3906⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z989,(R u101 Z1987 101),(R u108 Z3095 108)⟩,⟨⟨(R u65 Z446 65),(R (R Z4062 u27 27) u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1213,(R u108 Z2252 108),Z3436⟩,⟨⟨(R u108 Z595 108),Z4142,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u94 Z1545 94),Z2421,Z3752⟩,⟨Z792,Z1763,Z2692,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,Z822,(R Z1842 u44 44),Z2794⟩,⟨⟨Z179,Z4014,Z179,Z179⟩,(R u85 Z1069 85),Z2031,(R u63 Z3231 63)⟩,⟨⟨Z486,Z4087,Z486,Z486⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3525⟩,⟨(R Z670 u69 69),Z1587,Z2541,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,(R u101 Z1898 101),(R Z2858 u127 127)⟩,⟨⟨Z288,Z4032,Z288,Z288⟩,Z1129,Z2058,(R Z3315 u127 127)⟩,⟨⟨Z511,Z4110,Z511,Z511⟩,(R (R Z1390 u92 92) u123 123),Z2358,Z3632⟩,⟨Z731,(R u94 Z1646 94),Z2636,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R u101 Z1938 101),Z2907⟩,⟨⟨Z400,(R Z4050 u27 27),Z400,Z400⟩,Z1187,(R (R Z2143 u44 44) u58 58),Z3357⟩,⟨⟨Z556,(R Z4128 u43 43),Z556,Z556⟩,(R u94 Z1530 94),(R u63 Z2385 63),Z3670⟩,⟨Z777,Z1735,Z2677,Z3910⟩⟩,⟨⟨⟨Z150,(R Z3998 u43 43),Z150,Z150⟩,(R Z1013 u28 28),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨Z459,Z4068,Z459,Z459⟩,Z1217,(R u108 Z2256 108),Z3449⟩,⟨⟨(R Z612 u92 92),Z4146,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u94 Z1549 94),Z2435,Z3760⟩,⟨Z796,Z1797,(R u37 (R u21 Z2710 21) 37),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3951 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R u108 Z1853 108),Z2803⟩,⟨⟨Z184,Z4020,Z184,Z184⟩,(R u21 Z1079 21),Z2044,Z3303⟩,⟨⟨Z495,Z4093,Z495,Z495⟩,Z1282,Z2332,Z3566⟩,⟨Z693,(R Z1603 u127 127),(R (R Z2563 u49 49) u58 58),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3969,(R u65 Z65 65),(R u65 Z65 65)⟩,Z921,(R u37 Z1906 37),Z2869⟩,⟨⟨Z300,Z4037,Z300,Z300⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z3321⟩,⟨⟨(R (R Z538 u27 27) u43 43),Z4115,(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R u21 Z1461 21),Z2365,Z3649⟩,⟨Z752,(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z1958,Z2911⟩,⟨⟨Z404,(R Z4054 u27 27),Z404,Z404⟩,Z1195,(R u108 Z2200 108),Z3399⟩,⟨⟨Z562,Z4133,Z562,Z562⟩,(R u94 Z1537 94),(R u63 Z2392 63),Z3710⟩,⟨Z784,Z1754,Z2682,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,(R Z1037 u92 92),Z2011,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z465,(R Z4072 u51 51),Z465,Z465⟩,Z1221,(R u108 Z2261 108),Z3458⟩,⟨⟨(R Z639 u5 5),(R (R Z4151 u51 51) u60 60),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1553,(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨Z806,Z1808,(R u101 (R u85 Z2745 85) 101),(R Z3933 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u63 Z2826 63)⟩,⟨⟨Z192,(R Z4024 u43 43),Z192,Z192⟩,(R u94 (R u85 Z1104 85) 94),Z2049,Z3307⟩,⟨⟨Z501,(R Z4098 u60 60),Z501,Z501⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2341,Z3613⟩,⟨(R u94 Z705 94),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2573,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,Z925,(R u37 Z1910 37),(R Z2883 u64 64)⟩,⟨⟨Z343,Z4041,Z343,Z343⟩,(R u85 Z1159 85),Z2112,Z3326⟩,⟨⟨Z544,Z4119,Z544,Z544⟩,(R u94 (R u85 Z1482 85) 94),Z2372,Z3656⟩,⟨Z767,(R u101 (R u65 Z1704 65) 101),Z2659,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,Z981,(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4058 u27 27) u51 51),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1200,Z2214,Z3428⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4137,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u94 Z1541 94),Z2412,Z3733⟩,⟨Z788,Z1758,Z2686,Z3921⟩⟩,⟨⟨⟨Z161,Z4006,Z161,Z161⟩,(R Z1041 u92 92),Z2019,Z3186⟩,⟨⟨Z472,(R Z4076 u60 60),Z472,Z472⟩,Z1225,(R u108 Z2268 108),Z3506⟩,⟨⟨Z648,(R Z4156 u60 60),Z648,Z648⟩,(R u63 Z1562 63),(R (R Z2460 u44 44) u64 64),Z3782⟩,⟨Z812,Z1814,Z2765,(R Z3937 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z818,Z1831,Z2791⟩,⟨⟨Z175,(R Z4011 u60 60),Z175,Z175⟩,(R u85 Z1062 85),Z2028,(R u94 Z3199 94)⟩,⟨⟨Z478,(R Z4083 u43 43),Z478,Z478⟩,Z1232,(R (R Z2299 u41 41) u61 61),Z3515⟩,⟨⟨(R Z665 u69 69),Z4163,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1582,Z2485,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z896,(R u101 Z1894 101),Z2851⟩,⟨⟨Z285,Z4029,Z285,Z285⟩,(R u94 (R u85 Z1110 85) 94),Z2055,(R Z3312 u127 127)⟩,⟨⟨Z507,(R Z4107 u51 51),Z507,Z507⟩,Z1381,Z2346,Z3618⟩,⟨Z719,(R u94 Z1636 94),(R Z2592 u122 122),Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z931,(R u101 Z1935 101),Z2894⟩,⟨⟨Z369,Z4046,Z369,Z369⟩,(R u85 Z1170 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3335⟩,⟨⟨Z551,(R Z4125 u43 43),Z551,Z551⟩,(R u85 Z1493 85),Z2378,Z3665⟩,⟨Z774,Z1727,Z2674,Z3907⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z1008,(R u101 Z1995 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4063 u27 27),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,(R u108 Z2253 108),Z3437⟩,⟨⟨(R u108 Z598 108),Z4143,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1546 94),Z2426,Z3756⟩,⟨Z793,Z1765,Z2693,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z823,(R Z1843 u44 44),Z2795⟩,⟨⟨Z180,Z4017,Z180,Z180⟩,(R u85 (R Z1075 u69 69) 85),Z2034,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z488,Z4088,Z488,Z488⟩,(R u121 Z1274 121),Z2325,Z3547⟩,⟨Z671,Z1591,Z2554,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3965 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,(R u101 Z1901 101),Z2859⟩,⟨⟨Z290,(R Z4034 u27 27),Z290,Z290⟩,(R u21 Z1130 21),Z2060,Z3317⟩,⟨⟨Z512,(R Z4111 u60 60),Z512,Z512⟩,(R (R Z1391 u92 92) u123 123),Z2359,Z3635⟩,⟨Z736,(R Z1657 u92 92),Z2639,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z962 u27 27) u51 51),(R u101 Z1939 101),Z2908⟩,⟨⟨Z401,(R Z4051 u27 27),Z401,Z401⟩,Z1189,(R u108 Z2154 108),Z3372⟩,⟨⟨Z557,(R Z4129 u43 43),Z557,Z557⟩,(R u94 Z1532 94),Z2386,Z3689⟩,⟨Z778,Z1737,Z2678,(R Z3911 u51 51)⟩⟩,⟨⟨⟨Z151,Z3999,Z151,Z151⟩,(R Z1014 u28 28),(R u101 Z1999 101),(R Z3155 u127 127)⟩,⟨⟨Z460,(R Z4069 u43 43),Z460,Z460⟩,Z1218,(R u108 Z2257 108),Z3452⟩,⟨⟨Z618,(R Z4148 u51 51),Z618,Z618⟩,(R u94 Z1550 94),Z2437,Z3761⟩,⟨Z797,Z1799,(R u37 (R u21 Z2716 21) 37),(R Z3930 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z836 1) 21),(R u108 Z1859 108),Z2804⟩,⟨⟨Z186,Z4021,Z186,Z186⟩,(R u21 Z1080 21),Z2045,Z3304⟩,⟨⟨Z496,Z4095,Z496,Z496⟩,Z1288,Z2333,Z3568⟩,⟨(R Z694 u30 30),Z1606,(R (R Z2565 u49 49) u58 58),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,Z922,(R u37 Z1907 37),Z2875⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,(R u85 Z1156 85),(R u121 Z2102 121),Z3322⟩,⟨⟨Z539,Z4116,Z539,Z539⟩,(R u94 (R u85 Z1475 85) 94),Z2369,Z3651⟩,⟨Z756,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123),Z3897⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z971,(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z405,(R (R Z4055 u27 27) u43 43),Z405,Z405⟩,Z1196,(R u108 Z2201 108),Z3417⟩,⟨⟨Z565,(R Z4134 u51 51),Z565,Z565⟩,(R u94 Z1538 94),(R u63 Z2402 63),Z3712⟩,⟨Z785,Z1755,Z2683,Z3918⟩⟩,⟨⟨⟨Z158,(R Z4003 u51 51),Z158,Z158⟩,Z1038,Z2016,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z469,Z4073,Z469,Z469⟩,Z1222,(R u108 Z2263 108),Z3460⟩,⟨⟨(R Z643 u5 5),(R Z4152 u51 51),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1556,(R Z2457 u44 44),Z3776⟩,⟨Z807,Z1809,(R u101 (R u85 Z2746 85) 101),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R Z2829 u51 51)⟩,⟨⟨Z193,Z4025,Z193,Z193⟩,(R u85 Z1106 85),Z2050,Z3308⟩,⟨⟨Z502,Z4103,Z502,Z502⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2342,Z3614⟩,⟨Z708,(R (R Z1630 u30 30) u64 64),Z2586,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u51 51),(R u65 Z71 65),(R u65 Z71 65)⟩,Z927,(R u37 Z1912 37),(R Z2884 u64 64)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),Z2117,Z3327⟩,⟨⟨Z545,Z4120,Z545,Z545⟩,(R u85 Z1484 85),Z2373,Z3658⟩,⟨Z770,Z1712,Z2660,(R Z3902 u27 27)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),(R Z4059 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R Z2222 u123 123),Z3432⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4138 u60 60),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u94 Z1542 94),Z2413,Z3742⟩,⟨Z789,Z1759,Z2688,Z3922⟩⟩,⟨⟨⟨Z164,Z4007,Z164,Z164⟩,(R u21 Z1046 21),Z2020,(R u94 Z3188 94)⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,Z1226,(R u108 Z2269 108),Z3509⟩,⟨⟨Z650,(R Z4157 u60 60),Z650,Z650⟩,(R u63 Z1563 63),(R (R Z2461 u44 44) u64 64),Z3783⟩,⟨Z813,Z1818,Z2770,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3944,(R u1 Z15 1),(R u1 Z15 1)⟩,Z819,(R Z1839 u44 44),Z2792⟩,⟨⟨Z177,(R Z4012 u60 60),Z177,Z177⟩,(R u85 Z1065 85),Z2029,(R u94 Z3200 94)⟩,⟨⟨Z479,(R Z4084 u43 43),Z479,Z479⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3521⟩,⟨⟨(R Z668 u69 69),(R Z4165 u60 60),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1584,(R u121 Z2516 121),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u101 Z1895 101),(R Z2853 u127 127)⟩,⟨⟨Z286,Z4030,Z286,Z286⟩,(R u94 (R u85 Z1111 85) 94),Z2056,(R Z3313 u127 127)⟩,⟨⟨Z508,Z4108,Z508,Z508⟩,Z1384,Z2348,Z3619⟩,⟨Z724,Z1641,(R Z2593 u122 122),Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3979,(R u1 Z99 1),(R u1 Z99 1)⟩,Z932,(R u101 Z1936 101),Z2897⟩,⟨⟨Z372,(R Z4047 u60 60),Z372,Z372⟩,(R u85 Z1171 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3337⟩,⟨⟨Z554,(R (R Z4126 u43 43) u51 51),Z554,Z554⟩,(R u94 Z1527 94),Z2379,Z3666⟩,⟨Z775,Z1728,Z2675,(R Z3908 u43 43)⟩⟩,⟨⟨⟨Z146,Z3996,Z146,Z146⟩,(R Z1010 u28 28),(R u101 Z1996 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z449 65),Z4066,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1215,(R u108 Z2254 108),Z3439⟩,⟨⟨(R u108 Z600 108),Z4144,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u94 Z1547 94),(R Z2429 u127 127),Z3758⟩,⟨Z794,(R (R Z1791 u43 43) u51 51),Z2698,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z825,(R Z1844 u44 44),Z2796⟩,⟨⟨Z181,(R Z4018 u27 27),Z181,Z181⟩,Z1076,Z2035,Z3301⟩,⟨⟨Z491,(R Z4089 u51 51),Z491,Z491⟩,(R u121 Z1277 121),Z2329,Z3563⟩,⟨Z678,Z1596,Z2560,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨Z291,Z4035,Z291,Z291⟩,(R u21 Z1131 21),(R u121 Z2093 121),Z3318⟩,⟨⟨Z513,Z4112,Z513,Z513⟩,(R (R Z1392 u92 92) u123 123),Z2361,Z3644⟩,⟨Z747,Z1659,(R Z2641 u123 123),Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3984,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,(R u101 Z1941 101),Z2909⟩,⟨⟨Z402,(R Z4052 u27 27),Z402,Z402⟩,Z1191,(R Z2168 u122 122),Z3378⟩,⟨⟨Z558,(R (R Z4130 u43 43) u60 60),Z558,Z558⟩,(R u94 Z1533 94),(R u63 Z2390 63),Z3694⟩,⟨Z781,Z1750,Z2680,Z3912⟩⟩,⟨⟨⟨Z152,Z4000,Z152,Z152⟩,(R Z1015 u28 28),(R u101 Z2000 101),Z3158⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,Z1219,(R u108 Z2258 108),Z3454⟩,⟨⟨Z621,(R Z4149 u51 51),Z621,Z621⟩,(R u94 Z1551 94),Z2439,Z3762⟩,⟨Z804,Z1800,(R u101 (R u85 Z2736 85) 101),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z842 1) 21),Z1867,Z2806⟩,⟨⟨Z189,Z4022,Z189,Z189⟩,(R u21 Z1082 21),Z2046,Z3305⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2335,Z3569⟩,⟨(R Z697 u30 30),(R (R Z1627 u28 28) u30 30),(R Z2567 u58 58),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3971 u43 43),(R u65 Z68 65),(R u65 Z68 65)⟩,Z923,(R u37 Z1908 37),(R Z2880 u64 64)⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,(R u85 Z1157 85),(R u121 Z2106 121),Z3323⟩,⟨⟨Z541,(R Z4117 u51 51),Z541,Z541⟩,(R u94 (R u85 Z1478 85) 94),Z2370,Z3653⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3988,(R u65 Z125 65),(R u65 Z125 65)⟩,Z972,(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨Z406,(R Z4056 u27 27),Z406,Z406⟩,Z1197,(R u108 Z2203 108),Z3425⟩,⟨⟨(R Z586 u28 28),Z4135,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u94 Z1539 94),(R Z2404 u43 43),Z3713⟩,⟨Z786,Z1756,Z2684,Z3919⟩⟩,⟨⟨⟨Z159,(R Z4004 u51 51),Z159,Z159⟩,(R Z1039 u92 92),Z2017,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,Z1223,(R u108 Z2265 108),Z3500⟩,⟨⟨Z645,Z4154,Z645,Z645⟩,(R u63 Z1557 63),(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨Z808,Z1811,Z2753,Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2838⟩,⟨⟨Z258,Z4026,Z258,Z258⟩,(R u94 (R u85 Z1107 85) 94),Z2051,Z3309⟩,⟨⟨Z503,(R Z4104 u43 43),Z503,Z503⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,Z3615⟩,⟨(R u94 Z709 94),(R (R Z1631 u28 28) u64 64),(R Z2588 u122 122),Z3875⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,Z928,(R u37 Z1913 37),(R Z2885 u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z4043 u51 51),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),Z2135,Z3328⟩,⟨⟨Z546,(R Z4121 u60 60),Z546,Z546⟩,(R u85 Z1487 85),Z2374,Z3660⟩,⟨Z771,Z1723,Z2663,Z3903⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z440 65),(R Z4060 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R u108 Z2250 108),Z3433⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4139,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u94 Z1543 94),Z2415,Z3746⟩,⟨Z790,Z1760,Z2690,Z3923⟩⟩,⟨⟨⟨Z172,Z4008,Z172,Z172⟩,(R u21 Z1050 21),Z2022,Z3192⟩,⟨⟨Z474,Z4079,Z474,Z474⟩,Z1227,(R u108 Z2271 108),Z3510⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R u63 Z1569 63),(R u108 Z2462 108),Z3795⟩,⟨Z814,Z1819,Z2771,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
