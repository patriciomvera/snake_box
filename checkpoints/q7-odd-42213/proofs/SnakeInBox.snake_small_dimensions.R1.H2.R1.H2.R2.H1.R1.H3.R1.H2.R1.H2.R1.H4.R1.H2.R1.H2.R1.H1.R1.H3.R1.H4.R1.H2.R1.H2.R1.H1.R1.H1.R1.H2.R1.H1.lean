import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2379550 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532067) (lf 6510338141) (lf 3178845)) (node (lf 82209907429028706310520840) (lf 99517749035156) (lf 1941739) (lf 15771828248)) (node (lf 10330428900450345598984) (lf 4362477601) (lf 2072701) (lf 123157382692916)) (node (lf 1466531) (lf 123709085524113) (lf 3162407) (lf 138553766936676))) (node (node (lf 4630585349) (lf 15906218125) (lf 107598678076773038304034852) (lf 3178861)) (node (lf 46730922074131) (lf 31339772813353) (lf 974931) (lf 10940039198)) (node (lf 51131384569883) (lf 11953868503918561476612) (lf 991345) (lf 12214730806)) (node (lf 125906229502117) (lf 12618104419007622332438) (lf 3277107) (lf 125906229502117))) (node (node (lf 11208351879) (lf 26941055115281) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 99516071190661) (lf 8254890043) (lf 8121131093) (lf 12886237248)) (node (lf 122606352326811) (lf 745551) (lf 3383707) (lf 15033983072)) (node (lf 127005338443943) (lf 6376104027) (lf 3162431) (lf 127005338443943))) (node (node (lf 110512261177481) (lf 12282405043) (lf 66528037642281) (lf 136349106503696)) (node (lf 47832446984199) (lf 34638307647519) (lf 16712130791) (lf 13087604776)) (node (lf 123705863954589) (lf 14832738445) (lf 3490073) (lf 117661971955796)) (node (lf 89464347790445215167578120) (lf 139103322218709) (lf 3293515) (lf 89464347790445215167578120)))) (node (node (node (lf 9518817198302440767492) (lf 4094042157) (lf 15101305041) (lf 3318163)) (node (lf 7674638256168252850312) (lf 34638307581975) (lf 1941613) (lf 86871887822876)) (node (lf 10805780629) (lf 106115624206496) (lf 16980590812) (lf 12080513076)) (node (lf 29139809902597) (lf 6107586579) (lf 3375401) (lf 138553901154406))) (node (node (lf 4630814725) (lf 4228243495) (lf 1062977070778040484) (lf 3482023)) (node (lf 46731190542357) (lf 31339772715033) (lf 811059) (lf 105563719991326)) (node (lf 85837127663781805736280076) (lf 7822338331541218279556) (lf 925761) (lf 13423345728)) (node (lf 8412526040113556504708) (lf 16711950551) (lf 3506485) (lf 8412526040113556504708))) (node (node (lf 1122313) (lf 106114751783057) (lf 9076843046387410583718) (lf 3383707)) (node (lf 7822230218758660702340) (lf 8254873627) (lf 7852564533) (lf 15033720928)) (node (lf 18144022437905) (lf 1794255) (lf 3211535) (lf 16643981379)) (node (lf 100617059360903) (lf 104576584825608357357961242) (lf 3227973) (lf 100617059360903))) (node (node (lf 918828892453707908) (lf 1482805) (lf 136904835915977) (lf 10939990040)) (node (lf 100615985488019) (lf 96111964126363120197550110) (lf 2039929) (lf 125355600674856)) (node (lf 106113677910161) (lf 7449731143) (lf 3522845) (lf 123159664394326)) (node (lf 1044931881915957412) (lf 53332690034775) (lf 3375445) (lf 1044931881915957412)))) (node (node (node (lf 1597573) (lf 4094009357) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 3422724115) (lf 93696104703966975552176150) (lf 139104127590573) (lf 105563585773596)) (node (lf 10404368998033204142098) (lf 581699) (lf 8255299679) (lf 13087719478)) (node (lf 88255274378863047984037892) (lf 12544308438262509879364) (lf 3162411) (lf 16644923512))) (node (node (lf 1105927) (lf 11879702671) (lf 61029942616103) (lf 3539315)) (node (lf 46731190509573) (lf 31339638497305) (lf 2023651) (lf 126454441230366)) (node (lf 990878240020267148) (lf 56630687883271) (lf 3195139) (lf 126456722931776)) (node (lf 30239321546759) (lf 16711852233) (lf 3473719) (lf 30239321546759))) (node (node (lf 22541666164741) (lf 797232803100295312) (lf 62129454243941) (lf 98965710602256)) (node (lf 30238650343447) (lf 1126004372998078618) (lf 8121147479) (lf 1335408)) (node (lf 53328528777241) (lf 5436448837) (lf 3490067) (lf 14362935382)) (node (lf 8486285992611741450374) (lf 51133398294557) (lf 3211591) (lf 8486285992611741450374))) (node (node (lf 9961593105864873598982) (lf 93091568025198314593337380) (lf 136904835899561) (lf 105563317338136)) (node (lf 7895918115861830975622) (lf 106115691372703) (lf 1024123) (lf 11275206696)) (node (lf 123708011454617) (lf 16040730831) (lf 3211553) (lf 125359358771296)) (node (lf 385069) (lf 6376087639) (lf 3539285) (lf 385069)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 57731139018789) (lf 3539301)) (node (lf 10403094675) (lf 1107989974220161174) (lf 131407344681134) (lf 10469859356)) (node (lf 102815008792731) (lf 1630403) (lf 1024121) (lf 125356540198966)) (node (lf 99517145063557) (lf 52232641372183) (lf 3309867) (lf 16912449648))) (node (node (lf 2617434119) (lf 16040452263) (lf 61029808136231) (lf 3449251)) (node (lf 99516071190675) (lf 66524816023593) (lf 1859763) (lf 138549069316126)) (node (lf 52231030448159) (lf 127007083520135) (lf 3293443) (lf 136352327729216)) (node (lf 56628540137479) (lf 16711753881) (lf 3178813) (lf 56628540137479))) (node (node (lf 110510650499207) (lf 3557187603) (lf 62129454243881) (lf 13422952464)) (node (lf 47832447000599) (lf 1564735) (lf 974903) (lf 98967321215016)) (node (lf 87046201075363972919787536) (lf 5167947789) (lf 3277079) (lf 1638507)) (node (lf 26940786663433) (lf 68725718556701) (lf 3162443) (lf 26940786663433))) (node (node (lf 113810124955783) (lf 93091568025198314593222676) (lf 893035) (lf 123155503644696)) (node (lf 13745439023113) (lf 864796144299262110) (lf 1007675) (lf 105565196386356)) (node (lf 417827) (lf 8781650092566125265038) (lf 3195173) (lf 136354475212896)) (node (lf 10994736881380318609442) (lf 6376054815) (lf 3473751) (lf 10994736881380318609442))))) (node (node (node (node (lf 155653) (lf 1053944579064430754) (lf 53332690051105) (lf 3277149)) (node (lf 82209907429036952849072140) (lf 12148048020) (lf 1958123) (lf 10201464856)) (node (lf 10330428900450345582600) (lf 106115624206496) (lf 8389501021) (lf 125356405981236)) (node (lf 1351717) (lf 5839167571) (lf 3211559) (lf 15435915366))) (node (node (lf 4630618117) (lf 3288719399) (lf 128108474425509) (lf 3342701)) (node (lf 46731190509587) (lf 31339772813337) (lf 974899) (lf 92369580261406)) (node (lf 33537319477269) (lf 11953940561512599404548) (lf 991329) (lf 136351656640566)) (node (lf 125906229436549) (lf 12618104422856248573974) (lf 3309875) (lf 125906229436549))) (node (node (lf 11208417415) (lf 62125695639569) (lf 9076870068535266394310) (lf 3219847)) (node (lf 99516339626117) (lf 4228341811) (lf 8121131061) (lf 1638435)) (node (lf 8191210140627843072142) (lf 876635) (lf 3178761) (lf 1925315)) (node (lf 100616656707719) (lf 8255152219) (lf 3350935) (lf 100616656707719))) (node (node (lf 110512261243017) (lf 12550840499) (lf 136904835916005) (lf 138548129792016)) (node (lf 84022336846697872777953286) (lf 4228309039) (lf 16712130743) (lf 13423149096)) (node (lf 88521357598865) (lf 15906480269) (lf 3522841) (lf 123159530176596)) (node (lf 89464347826474012186542088) (lf 139103322218701) (lf 3342667) (lf 89464347826474012186542088)))) (node (node (node (lf 1106053) (lf 7315267629) (lf 15101304993) (lf 3514795)) (node (lf 7674638256168252833928) (lf 93694038668630720082395158) (lf 62129722662957) (lf 92369446043676)) (node (lf 10268876937) (lf 106115624206496) (lf 16980476124) (lf 136351522422836)) (node (lf 55528894308389) (lf 8043744303020015894674) (lf 3408169) (lf 917611))) (node (node (lf 11074117765) (lf 7449600047) (lf 1044961022799544484) (lf 3359091)) (node (lf 29138736029701) (lf 66524279136297) (lf 679987) (lf 13087522846)) (node (lf 121506840682645) (lf 8412670172895966150788) (lf 794689) (lf 117660629778496)) (node (lf 1368103) (lf 16711868617) (lf 3522869) (lf 1368103))) (node (node (lf 13745036271623) (lf 106114751766697) (lf 9076870068535266164902) (lf 83572547584016)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 7852433461) (lf 15436374118)) (node (lf 53328528793625) (lf 1925339) (lf 3244303) (lf 16644595832)) (node (lf 127005875364007) (lf 1810525) (lf 3260741) (lf 127005875364007))) (node (node (lf 1171471) (lf 29140480991253) (lf 136904835915945) (lf 92369177608216)) (node (lf 118209782145171) (lf 106115691405495) (lf 13872496543863466164280) (lf 126455112319016)) (node (lf 123708011454623) (lf 5302181903) (lf 3440927) (lf 14362214486)) (node (lf 1044928033423917192) (lf 53332690001999) (lf 3391829) (lf 1044928033423917192)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 15504023779) (lf 3375461)) (node (lf 3422740499) (lf 93696104730989123407757334) (lf 1067481769849749676) (lf 13423050780)) (node (lf 10404369013426501156891) (lf 680003) (lf 8255168575) (lf 13423263798)) (node (lf 88255274414894044026257412) (lf 12544308438262509879316) (lf 3195179) (lf 16912449643))) (node (node (lf 1543577607) (lf 16040468655) (lf 57731273252903) (lf 3252619)) (node (lf 46732801187861) (lf 66524279119913) (lf 2023603) (lf 10604077086)) (node (lf 990879889489035404) (lf 12027736546106338197510) (lf 3227907) (lf 12885778496)) (node (lf 56628540153895) (lf 16711950537) (lf 3506487) (lf 56628540153895))) (node (node (lf 22541666230281) (lf 1466419) (lf 66527500755045) (lf 100065222246416)) (node (lf 47830836387863) (lf 33539064504349) (lf 8121147447) (lf 16643981347)) (node (lf 53328528744465) (lf 6241787981) (lf 3522835) (lf 15034024032)) (node (lf 1384489) (lf 53332555767885) (lf 3227975) (lf 1384489))) (node (node (lf 87420906365063) (lf 93091568025198314593337364) (lf 128108474212521) (lf 10201096216)) (node (lf 7896026205551489900690) (lf 106115691307167) (lf 8389615707) (lf 136350717116456)) (node (lf 123708011454609) (lf 16040714439) (lf 3244321) (lf 126458870415456)) (node (lf 483373) (lf 52232909938719) (lf 3359063) (lf 483373)))) (node (node (node (lf 1597587) (lf 15906250925) (lf 107598678076773038304280644) (lf 3359079)) (node (lf 12013723795) (lf 1107986125593821334) (lf 62129856946225) (lf 10469900316)) (node (lf 120407194837147) (lf 1613893) (lf 1024113) (lf 126456051843126)) (node (lf 125906229469349) (lf 12618104422856248672326) (lf 3326251) (lf 138555109113976))) (node (node (lf 4764917767) (lf 16040583343) (lf 108203214782563847118798918) (lf 3473785)) (node (lf 99516339626131) (lf 66524279021593) (lf 1126035161941164210) (lf 11275624488)) (node (lf 86441664234464075638292494) (lf 13490512069) (lf 3326211) (lf 138551351017536)) (node (lf 88859811120685952352403462) (lf 1117015867253227720) (lf 3244349) (lf 88859811120685952352403462))) (node (node (lf 110511187370119) (lf 3959873587) (lf 66527500754985) (lf 123154966773776)) (node (lf 47830836371475) (lf 34638576148511) (lf 7986798679) (lf 100066832859176)) (node (lf 88521357631641) (lf 7315628109) (lf 3375385) (lf 1638512)) (node (lf 57727112241161) (lf 105181121531399715726917660) (lf 3195211) (lf 57727112241161))) (node (node (lf 927828394321764486) (lf 12148162724) (lf 909419) (lf 125354526933016)) (node (lf 10330320810210796666888) (lf 860289795624386718) (lf 8255135803) (lf 12080144436)) (node (lf 811043) (lf 12396716473473078771788) (lf 3227941) (lf 138553498501216)) (node (lf 1433773) (lf 123710025195679) (lf 3490135) (lf 1433773))))) (node (node (node (node (lf 548869) (lf 1417261) (lf 53332555735073) (lf 3293533)) (node (lf 7674566190327676371080) (lf 1499191) (lf 1925347) (lf 136349643374616)) (node (lf 10268893333) (lf 12953567408) (lf 139105000063196) (lf 126455917625396)) (node (lf 29140078370853) (lf 6107603027) (lf 3260711) (lf 15435956326))) (node (node (lf 2483200005) (lf 4228259887) (lf 130307766132901) (lf 3285391)) (node (lf 46732801122323) (lf 66524279136309) (lf 1007667) (lf 98966650126366)) (node (lf 51131384602653) (lf 125907840344261) (lf 991297) (lf 138550679928886)) (node (lf 8412490009117514285188) (lf 15101255893) (lf 3375413) (lf 8412490009117514285188))) (node (node (lf 13355901063) (lf 91882494649641645491191824) (lf 9076870068535266394278) (lf 3416479)) (node (lf 117110136283269) (lf 4228341787) (lf 8389566549) (lf 1638563)) (node (lf 1318945) (lf 12175328519692063703106) (lf 3227913) (lf 917571)) (node (lf 127005875314855) (lf 6376087635) (lf 3547567) (lf 127005875314855))) (node (node (lf 86321394720901) (lf 12148170899) (lf 128108608659657) (lf 85772107743256)) (node (lf 100615985504407) (lf 4228309023) (lf 16577781943) (lf 117659019165736)) (node (lf 106113677910169) (lf 5436465223) (lf 3277083) (lf 14227996756)) (node (lf 89464347826477860678582280) (lf 139103322218653) (lf 3457359) (lf 89464347826477860678582280)))) (node (node (node (lf 1204357) (lf 4094009381) (lf 1013431976714698912) (lf 3162467)) (node (lf 1204243) (lf 93696104730989123407855654) (lf 110016824881924623630434348) (lf 98966515908636)) (node (lf 720660063086346376) (lf 12953452704) (lf 1007711) (lf 138550545711156)) (node (lf 55528088969221) (lf 1744981) (lf 3457321) (lf 1925232))) (node (node (lf 11074183301) (lf 11879702695) (lf 1892455) (lf 3391859)) (node (lf 46730922074117) (lf 66524279136281) (lf 111830139851395718072385586) (lf 13423067166)) (node (lf 720662262378037388) (lf 1630279) (lf 3162371) (lf 123158187999296)) (node (lf 30239724216359) (lf 15101239497) (lf 3359031) (lf 30239724216359))) (node (node (lf 22541666164743) (lf 106114751766673) (lf 9076870067985174806694) (lf 85771570872336)) (node (lf 30238247673875) (lf 12819325083) (lf 2023543) (lf 1335403)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 3326223) (lf 16913031292)) (node (lf 127005338427527) (lf 53332555817045) (lf 3293509) (lf 127005338427527))) (node (node (lf 43432789811215) (lf 33538661720085) (lf 128108608430249) (lf 98966247473176)) (node (lf 100615985488007) (lf 106115691405471) (lf 16712122600) (lf 11275165736)) (node (lf 123705863938201) (lf 7449862223) (lf 3522847) (lf 136353804124246)) (node (lf 1044931881915957384) (lf 6510338135) (lf 3473749) (lf 1044931881915957384)))) (node (node (node (lf 1335431) (lf 7315234829) (lf 1876069) (lf 3391845)) (node (lf 82814444134824463330082835) (lf 855784546461073558) (lf 7584211047) (lf 123155772080156)) (node (lf 10404369013426501148690) (lf 811075) (lf 7449862207) (lf 117659958689846)) (node (lf 99517413531813) (lf 12544308434414017740820) (lf 3244331) (lf 16913358972))) (node (node (lf 2617319431) (lf 12819226791) (lf 61029808365639) (lf 3375481)) (node (lf 46732801122309) (lf 66524279119897) (lf 2056419) (lf 10604118046)) (node (lf 1302559) (lf 127007486189767) (lf 3252619) (lf 15772155968)) (node (lf 56627600613383) (lf 15101141145) (lf 3522871) (lf 56627600613383))) (node (node (lf 9739988966106397196292) (lf 3691421747) (lf 57731273498665) (lf 105562780467216)) (node (lf 30238247673863) (lf 33538661785629) (lf 974951) (lf 16644333688)) (node (lf 87046201075363972919820312) (lf 6241755205) (lf 3178773) (lf 15302459492)) (node (lf 22542605918217) (lf 53332555767837) (lf 3293511) (lf 22542605918217))) (node (node (lf 96216999387271) (lf 93091568007182266614972436) (lf 136904835670185) (lf 13087473688)) (node (lf 1253401) (lf 105015911309471) (lf 8389615675) (lf 138549740404776)) (node (lf 303139) (lf 16040845519) (lf 3326241) (lf 15033262176)) (node (lf 483375) (lf 6376054863) (lf 3408215) (lf 483375)))) (node (node (node (lf 873787397950718084) (lf 11611185293) (lf 107598678076773038304280612) (lf 3457383)) (node (lf 14161207443) (lf 1107989974220062870) (lf 958563) (lf 136349911810076)) (node (lf 981886983952621714) (lf 55531042086981) (lf 1024097) (lf 12214689846)) (node (lf 125905424130181) (lf 12617996332616565440534) (lf 3522861) (lf 125905424130181))) (node (node (lf 4765048839) (lf 1450033) (lf 108203214782563847118798886) (lf 3506553)) (node (lf 117110136283283) (lf 4228358203) (lf 8389599349) (lf 12080930868)) (node (lf 86441664369572614550798358) (lf 8560226109437932765320) (lf 3350935) (lf 1638467)) (node (lf 100617059377319) (lf 1008923978503880856) (lf 3277117) (lf 100617059377319))) (node (node (lf 110512261111943) (lf 3691405331) (lf 66528037642341) (lf 9664552976)) (node (lf 47832446984211) (lf 4228341815) (lf 7986798647) (lf 105564391079976)) (node (lf 88521357631633) (lf 15906480325) (lf 3408153) (lf 16644636792)) (node (lf 57727112224777) (lf 139103322218715) (lf 3244363) (lf 57727112224777))) (node (node (lf 927837190414786694) (lf 12148162708) (lf 876643) (lf 126454038577176)) (node (lf 10330428900450345598996) (lf 1581121) (lf 16980599003) (lf 13423247412)) (node (lf 1351843) (lf 123709085573321) (lf 3309861) (lf 15301738596)) (node (lf 1532077) (lf 123710025097375) (lf 3539287) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 3288703013) (lf 6510321697) (lf 3342685)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 2056427) (lf 138548666662936)) (node (lf 10805780631) (lf 12953567392) (lf 16980590828) (lf 12080472116)) (node (lf 55528357437477) (lf 5704933395) (lf 3326247) (lf 136354877866086))) (node (node (lf 4630683653) (lf 7449485359) (lf 1062977070778040516) (lf 3342703)) (node (lf 29139004497941) (lf 35737953558553) (lf 811091) (lf 100066161770526)) (node (lf 85835946946058649289785356) (lf 125907571875973) (lf 925793) (lf 13087801408)) (node (lf 8412526037914533249156) (lf 15101255881) (lf 3391797) (lf 8412526037914533249156))) (node (node (lf 13356032135) (lf 106114751783081) (lf 8781695141208057757862) (lf 3359103)) (node (lf 7822122132367603810436) (lf 3959840795) (lf 7852564565) (lf 15033172003)) (node (lf 18144022470681) (lf 1695949) (lf 3326217) (lf 1597552)) (node (lf 127004935774343) (lf 8255135771) (lf 3178821) (lf 127004935774343))) (node (node (lf 918828891648401540) (lf 12550856883) (lf 128108608659625) (lf 86871619387416)) (node (lf 100615582834823) (lf 4228243487) (lf 16577650871) (lf 123156577386536)) (node (lf 123705863954585) (lf 6375989319) (lf 3326235) (lf 136353669906516)) (node (lf 89464347826477860678565896) (lf 1826911) (lf 3178833) (lf 89464347826477860678565896)))) (node (node (node (lf 1335429) (lf 3020201997) (lf 6913040483) (lf 3309923)) (node (lf 1543675923) (lf 93696104730989123407855638) (lf 139104127590605) (lf 100066027552796)) (node (lf 17044376608787) (lf 565315) (lf 778303) (lf 105565330604086)) (node (lf 55528894341157) (lf 51132995510293) (lf 3522857) (lf 16643981419))) (node (node (lf 13221666949) (lf 12819243183) (lf 57731273482279) (lf 3506547)) (node (lf 46732801155093) (lf 35737953542185) (lf 2056439) (lf 123155906297886)) (node (lf 990879889489084564) (lf 56630687948871) (lf 3187075) (lf 125357211287616)) (node (lf 56628003282983) (lf 16711950549) (lf 3408183) (lf 56628003282983))) (node (node (lf 13745036271621) (lf 106114751733905) (lf 1908841) (lf 10939924496)) (node (lf 47830433718291) (lf 16845889723) (lf 8121147495) (lf 917539)) (node (lf 35736342732825) (lf 1679437) (lf 3522833) (lf 14228717652)) (node (lf 6715398561535624495238) (lf 68725718605909) (lf 3342661) (lf 6715398561535624495238))) (node (node (lf 9961448981879765196806) (lf 93089501971846011145191444) (lf 136904835899593) (lf 100065759117336)) (node (lf 118209782145159) (lf 106115691372719) (lf 2056315) (lf 15771959336)) (node (lf 123708011454621) (lf 100949364644900102929432590) (lf 3178785) (lf 138552827412566)) (node (lf 1044931881915941000) (lf 53332690001951) (lf 3490133) (lf 1044931881915941000)))) (node (node (node (lf 1597575) (lf 90673421238059478307602444) (lf 55531981545509) (lf 3457381)) (node (lf 10134659219) (lf 1107989974220161190) (lf 110620845065368920025317422) (lf 125354795368476)) (node (lf 87421711769747) (lf 1614019) (lf 14093861976347205419070) (lf 123157516910646)) (node (lf 125905692598437) (lf 1761367) (lf 3260715) (lf 16643981424))) (node (node (lf 4764803079) (lf 11745419407) (lf 56631493189671) (lf 3408249)) (node (lf 83417800140907063963435012) (lf 35737953443865) (lf 2056371) (lf 136350046027806)) (node (lf 52229017165847) (lf 127008023060679) (lf 3260675) (lf 12885819456)) (node (lf 56628540203047) (lf 16711950489) (lf 3359035) (lf 56628540203047))) (node (node (lf 9740061023700435124228) (lf 3959857203) (lf 66528037642343) (lf 13087408144)) (node (lf 47830433718279) (lf 95509714830349899919622172) (lf 974935) (lf 16912769148)) (node (lf 87046201075363972919820304) (lf 7315497029) (lf 3211543) (lf 15436677222)) (node (lf 57727112241189) (lf 51132995575837) (lf 3342663) (lf 57727112241189))) (node (node (lf 113809185431687) (lf 93091568025196665124454420) (lf 1117020816129425576) (lf 13423018008)) (node (lf 18143619768341) (lf 105015642808479) (lf 1007707) (lf 100067638165556)) (node (lf 319523) (lf 16040714383) (lf 3178789) (lf 15033303136)) (node (lf 876603) (lf 52232641437727) (lf 3424599) (lf 876603)))) (node (node (node (lf 1409359877) (lf 15906218149) (lf 107598678058756990325784612) (lf 3539303)) (node (lf 1220629) (lf 9076653868811560468630) (lf 958515) (lf 138548935098396)) (node (lf 1286173) (lf 55531042021381) (lf 1024065) (lf 15772074038)) (node (lf 99517413499013) (lf 12618104422856248672278) (lf 3178801) (lf 99517413499013))) (node (node (lf 10134610055) (lf 26941189333009) (lf 108203214755541699262988326) (lf 3539321)) (node (lf 99516339658901) (lf 4094124083) (lf 8121131109) (lf 12215148598)) (node (lf 86441664369572614550765582) (lf 647245) (lf 3547567) (lf 15033172035)) (node (lf 96218610196615) (lf 1117010369560772760) (lf 3309885) (lf 96218610196615))) (node (node (lf 92919001391241) (lf 92484965266054652776169490) (lf 66527500738601) (lf 9664593936)) (node (lf 47832447049751) (lf 4228341791) (lf 7986667575) (lf 11274838056)) (node (lf 106113677910173) (lf 15906611405) (lf 3473689) (lf 16913072252)) (node (lf 89464347826477860678582308) (lf 139103053766813) (lf 3260747) (lf 89464347826477860678582308))) (node (node (lf 82208726765350394861289480) (lf 99517749035156) (lf 1007723) (lf 10201423896)) (node (lf 10330428896601853558792) (lf 35738221944865) (lf 16980598971) (lf 117659824472116)) (node (lf 1368227) (lf 123709085556937) (lf 3326245) (lf 136354743648356)) (node (lf 1532079) (lf 1843297) (lf 3359067) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5614a84b30539 0xa0a14ec2610531 0xe7a3cec0c30332 0x1141bc479f8706) (w 0x8cc08e83fd0286 0xcf208ec1ff045e 0x191430a41ff88da 0xe8c250839c86f3)) (q (w 0x132c0578272873b 0x19242f943a384aa 0x185632485ac8943 0x95407e828f0ab6) (w 0x6b414647a1815e 0x16540c881f905c6 0x14cc29785350aee 0x64626c80090a5a))) (q (q (w 0x156a3d1c0d901f9 0x12ac1cf47a58942 0x95414747a78946 0xe0c1c947a981be) (w 0x2e4060801c8f57 0x191e32486468f5b 0x1e6a2c2c6250b09 0x5ac35c47af8a0a)) (q (w 0x80a3d8c77b0e76 0x1d4a176c2ed05e6 0x1d72179c3b9076e 0xbce1798779076a) (w 0x1ece33b83b30cf1 0x17a23dac2f30d0a 0x1ce23dbc5f30c92 0x1ee63bc86b702d6)))) (q (q (q (w 0x1eee0b881650d5d 0x13041cd87b70729 0x18ac25647bd8706 0x18a42fc462b8a82) (w 0x19142f547bf8c3a 0x1f0615282748bd7 0x4561e382c90229 0xb2639483b50e59)) (q (w 0xf1e35683b50d5d 0xb423dec4d10f79 0x155c07142d189fe 0x1f16259827c8f87) (w 0xa323e3c24b0405 0x9543e045ad8b5a 0x9e424f826e8f83 0x9e60cd827a84df))) (q (q (w 0xd142cc86090bc1 0x99413e47c983f2 0x1f3629386828f97 0x142205ec0bd0039) (w 0x14f42cd47cf8796 0x70c14a459b83f2 0x13fc10141c385e2 0x1f4e10c82028fa3)) (q (w 0x722d3c6450b4d 0x17b23eac6d50e96 0xe543ebc6170c52 0x117433d47d9883e) (w 0x182c2f747db8d06 0x5b40ad86ae8bdf 0x5f40bf81ea82b7 0x1f76244850a82db))))) (q (q (q (q (w 0x186a3efc5eb0c6d 0x14843bb461b8c92 0x1f8e29087368fc3 0x7e23f2c5290f2d) (w 0x14a43ad45998b32 0x1b7429486f08fcf 0x11b40e381ec8fd3 0x1fb61f285088fd7)) (q (w 0x723f7c4af0a11 0x9f2350c6a10d56 0x31405e46ab84c2 0x3161168302817b) (w 0xfb41cd47f1846a 0x1fd631985328fe7 0x17723fbc0090b2a 0x1fd61a280090fea))) (q (q (w 0x17723fcc4e109d9 0x98413f47fb8c66 0x1fce26b87f28ffb 0x14ea3ffc2550519) (w 0x182c2fd453b8a7a 0x1f2a2fdc5b30a7b 0x2ec35547cb8176 0x99e13382029003)) (q (w 0xe4a401c0c30d55 0xf5626583d50166 0xa8c3d4c4df0f51 0x17ee2fd8290900b) (w 0xc322b1c53f0ac5 0x2a4346480782be 0x14d429980089013 0x14d62a085ac8a67)))) (q (q (q (w 0x150611a822d0609 0xa622d6c0530201 0x72e0bf81cb04ce 0x163a133c26104f5) (w 0x14fc2da458f8a7e 0x7060e082028b6b 0x2bc151825504e9 0x14fe29f85aa9017)) (q (w 0x7e22d5c31f0ea9 0x16540fc47f78fee 0x17762ee83448b2b 0x9f2406c5270eb5) (w 0x2bc13a480f805a 0x2bc40448118996 0x204e12982809013 0xa4a40ac4910851))) (q (q (w 0x1572068c4d901a2 0x14b400448178bd6 0xb94068452d8a5e 0x14be314858c81a3) (w 0x1e941d0458d8abe 0xe0c26f80d90f46 0x1fce1c187f29033 0xc1a40dc5fb0741)) (q (w 0x205c07e481d85e2 0x354080481f8726 0x1c3c15b86da81ab 0xa9c15486dc8203) (w 0x200c00e41018202 0x128c14542a79002 0x149c384428b8526 0x128e29387368527)))))) (q (q (q (q (q (w 0x1b92055c0ab0205 0xe2c25d46e587da 0x200e26f881a9003 0x1f5e20e87d70725) (w 0xe2a03ec23700f9 0x12a420e409d813a 0x8640d2438b84ea 0x9f413d830d0186)) (q (w 0x5ac17d481b82de 0x7ec0fe830d060a 0x9f401681a50432 0x208615886fc85f7) (w 0x25c0d0881b018d 0x80c13e8267005a 0x27425d482384c2 0x121c1a584850e86))) (q (q (w 0x6400a80f0813b 0xebc04e8823090b 0xbc417582ef0752 0x1ca404ec26109c6) (w 0x2084130829b052e 0xecc07a81d309c6 0x1d0e28d87208977 0x9ea3d5c3d90f55)) (q (w 0x31a410c507084a 0x86413d4825812e 0x209e10d8507096e 0xaa41d984bb0e25) (w 0x20a628d87968977 0x203c133482b8f36 0x3b400e880f84c2 0x1b54178829501d2)))) (q (q (q (w 0x5bc183474b8e96 0x203c04b882d818e 0x20be130829504fa 0xe4c1e585030f5d) (w 0x103c22a84c7083a 0x87c0d0809f0efe 0x12bc133827d0306 0xf641c9450384c2)) (q (w 0x140c411829a87b3 0x17cc32485e90c26 0xbbc10183f9073e 0xe341c1882f05d6) (w 0x1b543c880f503a6 0x1adc06984db04c2 0x21a281c7390e96 0x1ac3ae86610702))) (q (q (w 0x3ec09f804900a6 0x192431c855b0ad6 0x1e5a035c5f30bee 0xeb43ae4087892a) (w 0x17ce28d879a8ad7 0x1d9c2fbc2bb0ad5 0xac438587870a06 0xaa415d84bb0e46)) (q (w 0x80c0cf82668c27 0xbac17787d50c73 0xa6c14b80ef01d6 0x984309876d09ce) (w 0x1b5439c870b0e46 0xaec15884bb0f22 0xeb441140eb8552 0x1e7a077c6d50f22))))) (q (q (q (q (w 0x3d4077406b80d6 0xbac177829b03a6 0x1ce413084e5052e 0x3be38587230eba) (w 0x98425dc09d052d 0x3261d780c88c27 0x7f417c474b84c2 0x104c22442f983f6)) (q (w 0x99a3d7c4e108c6 0x32404e82f9034a 0x54005874b052e 0x74c04b80f301e2) (w 0x4d41cb84e101ea 0x9fc13280f2813b 0x3d41d986fd0ffa 0x3c2064c3970562))) (q (q (w 0x3ca006c00d0016 0x69c13e826504c2 0x1bf2006c00d090a 0x3406440f38766) (w 0x4d43d781d3013a 0x1aa2006c0f5072e 0x27635386a50c26 0x1be4064c16b060d)) (q (w 0x4d6270829704c2 0x74c09a80c90201 0xecc38941358562 0x7217cc2a9034f) (w 0x1b0437c87350c72 0x3b417a82f70e4e 0x4d417c82f101d2 0xaa4270800d013a)))) (q (q (q (w 0x360e980f50562 0x98422484690df9 0x69c270829b0972 0x3615482b1001a) (w 0xa6a04ec3a90e29 0x1bfc09ac2610976 0xea439542f58752 0x27427080f505ea)) (q (w 0x340e982b10552 0xaec15880eb01de 0x25c13e400d8552 0x27606480f501e2) (w 0xea4075c3b30ea1 0xbd61d3875c81df 0xaec07782f98eda 0x1ac0a2830c890b))) (q (q (w 0x86404f85f70ece 0xfe4133827d043a 0x1adc10180d309ae 0xb6411a82f105d6) (w 0x1c2c130879102fe 0x27225dc2bb0562 0x1ee204ec04304c2 0xe5c04e45f787f2)) (q (w 0x27613082990e72 0x4c005882d04f9 0x1edc1c9461384c2 0x150439c46398f3e) (w 0x15ac30986ff83a2 0x1c2c25d809d09ca 0xac407a81d30e72 0x1214006817f0576))))))) (q (q (q (q (q (q (w 0x12ee0298658813b 0x3ea309c09f04f9 0x12ec06981e10b1a 0xbc40a281730d5a) (w 0x25c10c829d061a 0x203c13e80c7034a 0x6ac07a86930152 0x118c40d83b3089e)) (q (w 0x744133818304c2 0xebc2a084ed03a6 0xebc3a7817f09c6 0xd2c40041e18766) (w 0x6842118203090e 0x99c13e80c71036 0x138c1d784ed04c2 0x10c0e4829d05d6))) (q (q (w 0x784009800b002e 0xe5c0bf80f503a6 0xac407941c989c6 0x1ca21a5c1c903c3) (w 0x2741a584238766 0x1c8a006c00d090a 0x27615482bb034e 0x7f413181a504f5)) (q (w 0x36006809c83fb 0x3ba09ac4e30269 0x3d40e981350392 0x4d617d827a81df) (w 0x11602280470535 0x99c04b802d0fa9 0x12620e4c26104fa 0x72414d42fb86e6)))) (q (q (q (w 0x2740778261008a 0x129c21f434b8576 0x121622c879686e7 0x51c10e821900d5) (w 0x80c26b80d307f2 0xbc4175876d0d6e 0xa743b3833705b2 0x1a7404f80bd03a2)) (q (w 0x9f413385410392 0x1143ae834b054e 0x1e44130831903a6 0x3404e80ef0daa) (w 0x11c37f40458576 0x1e1c36a81d30a06 0x1d7407783ad0ece 0x139427380ef0eda))) (q (q (w 0x3404e82bb008a 0x340f0870a801b 0x1ce2006c2bb0562 0x3415d80458846) (w 0x11e27487b4801b 0x146c341409d87fe 0x3be1ff87b4817b 0x272153c6290c39)) (q (w 0x146c3ad409d801a 0x1dbc1fc86b88633 0xd2e3148616866f 0xc1c186824d05d9) (w 0x142425b827c894f 0xdce1b983a089cf 0x18d2281c5190d0d 0xbac10145418942))))) (q (q (q (q (w 0x187629086828c2f 0x3604e800d0d0a 0xc1a37fc7df0725 0x864186472b82e2) (w 0x1dbe29087208e97 0x121c24085070f29 0xc3410c8203090f 0x5c428c879584ce)) (q (w 0x3bc155876f05d6 0x99a077c72b046a 0x1e523a5c2030e96 0x146417782eb02e2) (w 0xbac3c8874a8f6f 0x1d2e0b887b705de 0x9f23dbc5190ebd 0x9843a58295020a))) (q (q (w 0xaac38f40ef81de 0x1dc04241058f22 0x10240348251069a 0x42c3d6848f07ba) (w 0x4d428385090182 0x80c13182cf04fa 0x1c94186822f104e 0x1a638881710a32)) (q (w 0xc3403bc22f0fa5 0x21613e828304c6 0x74c1558069017e 0x4141ff87b502e2) (w 0x1e52034c0ef0e56 0x3be17782eb0a02 0x22082c4b904f5 0x31414b410b8a76)))) (q (q (q (w 0x117c3be40c585de 0x3bc183413588c2 0x3d403440ef8f36 0xc32034c2fd013a) (w 0x1a411e82cf82e2 0x1c8406f86b480d3 0x14ee0d1827e8813 0x98414e82350535)) (q (w 0x1cae3f28738846b 0x13fc11ac2350405 0x146439d474b895e 0x1f4e207843c8f5b) (w 0x1ce2400c4e50539 0x1a41db881b8fc6 0x208e207843e80d3 0x1a415c83b70fc9))) (q (q (w 0x192c121868280d3 0x8f4186864b82e6 0x3415d8671105b 0x116022882f80d2) (w 0x1cda418c23d0609 0x20a407748338a36 0xfe426b806b028a 0x9ec10e827d013e)) (q (w 0x1d9a035c26101a6 0xb6411e806b0ad6 0xbac10182f10d6e 0xbe43c8883105de) (w 0x90c32c406b8d0a 0xc340b980ef8eb6 0x8f4022806b0766 0x1164178069001a)))))) (q (q (q (q (q (w 0x1c8a035c1010ce1 0xc2a080c6850552 0x90c39042f985da 0x8f418681730ca6) (w 0x114035882d0552 0x3603481d3001a 0x3415b85290d05 0x12f43d5400d80d2)) (q (w 0x5f40c0827a808b 0x1c22006c00d00d3 0x34159806b8a42 0xc2e28c870c856f) (w 0x18e225ec3b50df9 0xffc17946398706 0xbc414a42b7856e 0x15b62e2856c85e7))) (q (q (w 0x1eae33682bb0e15 0x1eac15982b10d09 0x1eac0f0866c8f57 0x2720f0c00d056e) (w 0x1eac15786710c96 0xadc0f082b1001a 0x19c404e823d061a 0xac400687ab055e)) (q (w 0x1722006c1e1056e 0x27619183450ff6 0x141a0f0c4610eb5 0x9f404284b70902) (w 0x8740d24085860e 0x10403e42af8056 0xabe0be82ae80fb 0xca215bc3170655)))) (q (q (q (w 0x5fc0e74329862e 0x7460bf81d0839f 0x124a195c4830931 0x5f40d244818902) (w 0x6a60be81a8834b 0x1da249c4e309d9 0x120c17d407782fa 0x2fe05f827c85f7)) (q (w 0x6ea241c4790919 0x5e412f417782ee 0x6ee187832282f3 0xc8212fc3110665) (w 0x11ec24b4321861e 0xcce23e84108647 0xe8a0c9c1750325 0x130c3e043a38546))) (q (q (w 0x70e07681c28823 0x202a246c05d0fd5 0x13141ec44978996 0x72e27281ca87b3) (w 0x129a0fec20103f9 0xa8c3d0420182d2 0x476118811c8933 0x220bac1750321)) (q (w 0x14c400441918a72 0x2629b80088463 0x252253c5510129 0x16440fc40958aa6) (w 0x14c62c981f8898b 0x85a0fcc59703f1 0x16840bc42178b3a 0x5e62d181788a6f))))) (q (q (q (q (w 0xd12165c5b70595 0x176c1a245398bb2 0x154e2ef83448aa3 0xd122c8c5e10689) (w 0x17941b743458bc6 0xf262ff83c886df 0xcca2c9c6110665 0x183419945978c1e)) (q (w 0x167631684ac8667 0x12b22d0c6310959 0x192416544ad8c5e 0xf2632483c88597) (w 0xdba2cec6450b39 0x182c2b0436f8c52 0x129e30584a68ac3 0x153a2b4c5c50ad1))) (q (q (w 0x171404a454f8b8a 0x85e2e28216812b 0x16022d1c6410b81 0x190426245818c82) (w 0x14e63208538898b 0x15e2199c6410665 0x190c11845798c86 0x14c632185308463)) (q (w 0x15122a8c6430aa1 0x18cc2bd45458c66 0x16de31985c88af7 0x172a2e0c6330ba5) (w 0x189400445c58c4a 0x7e631281f88013 0x17322a9c6250aa5 0x18242ea45c98c12)))) (q (q (q (w 0x173630486048b97 0x16420c8c6090321 0x170c2a645918c12 0x15fe2e1857e8a9b) (w 0x161a2b3c5c30acd 0x170c2a345878b86 0x15d62e185748a8f 0x7218bc3170039)) (q (w 0x1c9c00e45c38dc2 0x17563a6801c8ba7 0x722ecc7470039 0x19d400e45db8e22) (w 0x17863a0801c8bbf 0xd3200ec6570039 0x441a6401b8036 0x5e00b834c8023))) (q (q (w 0x165a1a6c17b0b25 0x5ec199459382f6 0xcce35d85c282f7 0x17522cbc6c10ba5) (w 0x1b442ec45c38dae 0x175635f85da8ba7 0x17822ecc6690bbd 0x193c00e45db8d92)) (q (w 0x72e0e58294803b 0xe2a08ec0130239 0x62c210438b8316 0x5c00d87d48bbf) (w 0x11222f0c7910022 0xa3a2f1c1c509ca 0x8640d445e58b6a 0x71c236848d03d6)))))))) (q (q (q (q (q (q (q (w 0xb9415287a88353 0x82c1ab87c88bff 0x181620e841f08f2 0x18261fb83f30b21) (w 0x182e38484950e09 0x185a306c4d10f3d 0xc341838249049a 0x1846016827a8c1f)) (q (w 0x80c0fec1fd04c6 0xc341838827045e 0x171c1904617810a 0x18a615781328c4b) (w 0xe143fa462d8506 0x87c240462f870e 0x141c284827b06be 0x1f421afc4af0966))) (q (q (w 0x86e28585090436 0x9f4016821f0349 0x142c28484b704f6 0x98c0fe827c8c63) (w 0x934124820283fb 0x12540d9843c849b 0x6cc3e94633881e 0x1c7c35f824c8c83)) (q (w 0x97414746438ca6 0x1f72066c0cd0c8b 0x136431946498796 0x5c00d859689b3) (w 0xbc418146338022 0x193e0c182668c97 0x120a32bc2d90611 0x19d623c85390c42)))) (q (q (q (w 0x91612284c50b3d 0x120a2cfc2dd0519 0x96c2cf46e18416 0x1c460c188128b3f) (w 0xa2a38fc47d0839 0x10fa393c2250446 0x88c3e947418076 0x2b40814227844e)) (q (w 0xd2c31d474780a2 0x133c20784eb083a 0xdb421d463b897e 0x1d0601c87408e9b) (w 0x10823c8c5630c7d 0x1422210c35506b6 0x1ea614087a1896e 0x208a1adc35b0835))) (q (q (w 0x122428244cf899e 0x1c7e23c871e8f83 0x78a06ac04d01a9 0x14bc0f24025804a) (w 0x16340f347d18abe 0x18ce39a86328fbb 0xc1239ac2ef0609 0xe141c847eb85e2)) (q (w 0x202e26e86408ff7 0x11543208369087d 0x19060d984dd081e 0x204e29385230f2d) (w 0x208e133880f0349 0x16222c6c58d03c5 0x4ac06345358a6a 0x20be2938764905b))))) (q (q (q (q (w 0x20c6293851d0f31 0x20d63c682010cbd 0x1e3400d80170ba5 0x110c11c81ce8ba7) (w 0x184413e41cf8892 0xdc61b8832a8473 0x22c03980650b2d 0x60c13f40658112)) (q (w 0x22e26086388113 0x1bcc308c5210de1 0x20e628c86f4906f 0x1bc241bc3b7106d) (w 0x20dc373883b8a4e 0x20fe37286e6907b 0x2106374845d0de1 0x6ea421c0df0c19))) (q (q (w 0x742422c52d0b8e 0xcca11bc23709ca 0xcca076c0e901da 0x136c3cf40bb8176) (w 0x25c0218332908f 0x10ea199c299052e 0x18e21cec39d0f7e 0xccc35547bf89ae)) (q (w 0x1b8a424c2610472 0x20ec425c6e70766 0x13fc10f8234909b 0x99c284850b095e) (w 0xab436d840b1072 0x20f4335884d0de6 0x20ec37386ef0d76 0x1b9c0b780c7012e)))) (q (q (q (w 0x1aac13082391076 0x213437982ad0db6 0x1da11ac83d0cd6 0xc1c186884f85d6) (w 0x1b6c13386ef046a 0x19ac42686f3055a 0xebc3734235907a 0x99a428c2351076)) (q (w 0xebc379484f909e 0x20f433586db055a 0x142a429c83b0dce 0xebc379883907c2) (w 0xbbc1758203043e 0x1aec377885304ce 0x87e41d86e7046a 0x1bd442483e10fdd))) (q (q (w 0x1bcc15685190db6 0x20f4335821f10a2 0x87e11a883b0dce 0x8d614a80410285) (w 0x1b6415a884d0de5 0x87e41e866b043e 0x1fa21f0c1730c1d 0x30c05d421f843e)) (q (w 0xf041e283928177 0x1bbe06c83a0878b 0xc3418382cd00ed 0x29e05380fc859b) (w 0x1bba3f4c44f09d9 0x1fbe26f83130622 0xa0a41ec19b0505 0x13c431542cd859a)))))) (q (q (q (q (q (w 0x2126290874489e3 0x18622f2c5e50bf9 0x17c086484d8a7e 0xdd4195405f82c6) (w 0x58e2248443039a 0xc4c26580af0729 0x11a427641cd861e 0x1126277859c86eb)) (q (w 0x13aa428c2550b39 0x214e26982ab08be 0x205242ac4c109d5 0xecc39e48578432) (w 0x1cfa42cc8490e92 0x1cfe3a288590a4e 0xe8242cc1ab03c9 0xc4c18884eb0a82))) (q (q (w 0xee439e431389a2 0x1f02424c8490e92 0xa6a20dc41b0796 0x98430947c1838a) (w 0x1e9e3d382908c27 0x9ea195c2330655 0x1fca42dc19b04c6 0x91c3e347f3865e)) (q (w 0xa5e27282968f8f 0x217605280b50215 0x4400b801b0bb1 0xdfc00b401b8d02) (w 0x130c275401786fa 0x442e944c3856a 0x51c05345d38f1a 0xfc072807a814f)))) (q (q (q (w 0xe8201fc07d052a 0x16d42508291007a 0x1ee070863f0c6a 0x13aa03ec36504bd) (w 0x14ea1b2c0fd0f22 0xecc36140c18182 0x1484367453b8d8e 0x14c08145d98da6)) (q (w 0x1b0e153843c8d03 0x120428345b18b62 0x68440a46c787c6 0x1e460b283068da7) (w 0xca20b1c163039d 0xcec21541cf86ba 0xbe60b282f88653 0xc2219dc23d0619))) (q (q (w 0xa94275435d847a 0xd8c110848089d7 0x43403183ba8903 0x21862e8825e90bf) (w 0x176429d85270d9d 0x176629f861e8a77 0x1d603a82f70285 0x164a17bc8490ce5)) (q (w 0xc541a64593862a 0x5ee18a817a869b 0xbda339c7ef05ed 0x114c26741cd839a) (w 0x1b3e2688854899f 0x136225fc4bf10a5 0x13242ef44d988b2 0x18ee229863a8bbf))))) (q (q (q (q (w 0x1bba06ac2a901a9 0xd2408e46ef89be 0x6a600581a8823b 0x20d2045c4d10115) (w 0x137c03d43498da2 0xe2e264838a80f7 0x1e9a032c15d00c9 0x12c4225415d89be)) (q (w 0xae410f4447888e 0x112e22a880a8573 0x1f520d4c05d0351 0x99a3d3c6f300ba) (w 0x4c41647ef832a 0xf4c1a2400b8016 0x12ec33b4013879a 0x177e32485de9017))) (q (q (w 0x120628584810265 0xaf404787410fed 0x77c13a8271044a 0x163c29f87ff0522) (w 0x6cc26e82550b6a 0x82413846498a76 0x163c29f864903be 0x77a324c1b304aa)) (q (w 0x1154113822b0a6a 0x89e22581b309ba 0x9c3a0808f0321 0x185413a841f0522) (w 0x162c2c485a706f2 0x103c39f82550992 0x6cc22a818b09ba 0x7c13a422b8a76)))) (q (q (q (w 0x1cfc12a853f0c92 0x13cc1c385a08a6b 0x126c37081910642 0x1074302802106ae) (w 0xdc29a8619083e 0x188411581e303be 0x13242cc84c50b92 0x115421f86410e7e)) (q (w 0x89c20784dd0366 0x112c23d818b04aa 0xe242d042278a76 0x18bc2d0422b89f6) (w 0x19d42db84f50642 0xc8629d83570bba 0x168429683850c49 0x89c19084fb0456))) (q (q (w 0x10741ab849b0416 0x132429a8619083e 0x112c23d86410e7e 0x10fc0f1803703be) (w 0x103c26e81b308aa 0xd34315420b8a76 0xc8629d88448457 0x14221c2c4af09d9)) (q (w 0x5721c3c4fd07be 0x107a0aec6150942 0xe262648275109a 0x3f607e87a50f3d) (w 0xf7e15680d901fd 0x10fe29085190f31 0x1fd2240c3e50901 0x211c1cd80cf065e))))))) (q (q (q (q (q (q (w 0x974148449b8a76 0x155405b44c981ba 0x64a05bc53b0a5a 0x57431a44dd840e) (w 0x13ce15580d9097e 0x13d630685410d9d 0x13ee26884d30e29 0x13ec39184df0ed9)) (q (w 0x14d628c877a89f7 0x36406e80e1016d 0x14fc1bc838a8a83 0x2bc261863f0c6e) (w 0x122c3e445558566 0x14ec20f841d06ae 0xb9406f828a8b43 0x18662eb825e8b6f))) (q (q (w 0x14ec1f883f50f91 0x181629d86048c43 0x22296c53b0a59 0x14ec11840098a76) (w 0x42e29d810a8463 0x642299c53b0a65 0x14ec2cc41918a76 0x166e29d859a8b33)) (q (w 0x13122cac53b0b29 0x14ec29844c58a76 0x7e629d81f88a63 0x912312c53b0f91) (w 0x14ec42e42458a76 0x18be23a875a8a77 0x13fc14d81bd0405 0x150a0dec4af096e)))) (q (q (q (w 0x36407e45438a5a 0x14ac3bb464189be 0x42c1a2452b8a52 0x19d6254843c8c93) (w 0x4c609881410265 0x87a0a0c4d309d5 0x11b422244d38f56 0x4ca275c4b90966)) (q (w 0x5fc0e047158442 0x1d0611887c28383 0x17723d2c0d301f9 0x1f021f4c3eb07d2) (w 0x36414747c189ca 0x1f0e12a84df0546 0x97a3e4c18304f5 0x1ffa3fac5dd0b82))) (q (q (w 0x158c07f47f78366 0x13ce0d984f28fff 0x9c416e8213044d 0x169c26a82550fee) (w 0x10742c4861b0c2a 0x103c0c5858b06f2 0x14543e9422788aa 0x185430d815d0516)) (q (w 0x36402981e50b12 0x13560d984d508aa 0x18622c4c50f0515 0x12ac377458b8216) (w 0x3410f44ab8522 0x186623587f88c2b 0x20b626783990515 0xdca2a1c54300a9))))) (q (q (q (q (w 0x13ca1b9c33101c2 0x18fc2da81b3105a 0x9ea279c6350c36 0x146c243482d8966) (w 0x28407f44878f1a 0xc7c20f478d819e 0xcc4267418d831a 0xfd41a241b5836a)) (q (w 0x33c06b810a899f 0xdc01a84aa906b 0xe041df403581b2 0xb1408944ab881a) (w 0xb16272829e8227 0x3fa422c3e50a15 0x792424c04d01ae 0x97c01b884d807a))) (q (q (w 0x42c1d085d710a7 0x8c242ac04d01f2 0x21542e881e50362 0x2843cf836710a6) (w 0xe0c06c86ef015a 0xf043fd48558ce6 0x1fee2e783450376 0xe421e4c2c70791)) (q (w 0x18aa1adc31d06b6 0x7de23f81f70a6e 0x11ec38f81d50fa5 0x126c197874c8a6f) (w 0x2429981f70bba 0x126e30d84a10706 0x1d362a9860307b5 0x20d41e2860707b5)))) (q (q (q (w 0x18d425083a10736 0xe4c1ca8355061e 0x217631b85eb0706 0x133a431c34107b5) (w 0x1344264865906a 0x213641a810b0742 0xe420fbc47d03ed 0x11ec3244867863a)) (q (w 0x21a60d9844b0992 0x17440ea871f0aa1 0x21a42c5825f0992 0xf141aa831f006a) (w 0x13041c9839507be 0x17ac31f85630b6a 0x19cc30d863706f2 0x1e7c1c186ef06ce))) (q (q (w 0x1b3c31a84a101b2 0xd9c2c5467389a2 0x2162434c0a1015a 0x192c1788295047a) (w 0x2166392873b0d72 0x10e60f284390a2d 0x90c37087c90c75 0x55c12986230872)) (q (w 0x18c2081c2bb0206 0x11dc19e4157882a 0x1dec331875f0702 0x40c024805302ae) (w 0xc6c31581790586 0xf341e183d1079e 0x13a41c983950796 0x158c292841504d2)))))) (q (q (q (q (q (w 0x33c323863f0b1e 0x10b419684f501a6 0x18d425084d10736 0x17ac1bc840f06b6) (w 0xe0c15d86cf0c6e 0x1c4431541038982 0x18d41c783c3083e 0xb0e04f863706f2)) (q (w 0xc6e25283c902f1 0xb0c18d84f70c55 0xe0c26882690982 0x2162161c6cf0c6a) (w 0x1cec35c869f02be 0x15c416181028637 0x20d411881910936 0x1304207818d06b6))) (q (q (w 0x18d4134838309a2 0x1b3c31b83790bd6 0xaec27a80d7019e 0x1394178829c8207) (w 0xe4c1e581568587 0xe0c26086370bd6 0x1ae20abc2bb0d9e 0x1e24392873b0586)) (q (w 0x14940ab85190587 0xaec27a80d30196 0x88c0bb41578206 0xa0a19ec1e303ce) (w 0xcf41e4c183013e 0x33c05682310b06 0x35c081815701f2 0x1b3c31f858f09ea)))) (q (q (q (w 0xb406341038576 0x10320abc6ab04ce 0x194c38b84398702 0xf6c08f81570e26) (w 0x11de1e5838d0a02 0x100c252c51907b5 0x198c21c877a89ef 0x11dc27b83d90ebe)) (q (w 0x100c29b85390c02 0xd940298367028a 0x234067878d0742 0xe4c1e283cb0936) (w 0x158c13480f509a2 0x40c1f384a10c7e 0x63431a861b036a 0x17ac1bc840f06b6))) (q (q (w 0xe0c15d86cf0c6e 0xfc424d44778982 0x6341ad84770142 0x1344260840f036a) (w 0xde42f582690706 0x1b3c31a861b0c6e 0x14e20c6c1030576 0xf6c42e860106ce)) (q (w 0xe4c1ca8355078a 0x11de31b85eb0706 0xd9427bc8350025 0xe4c268840307d6) (w 0x18dc2f583830982 0x13407f45378d9e 0x97a329c8350216 0x194c2e883a1000e))))) (q (q (q (q (w 0xfd41a28551106a 0x1c7c327871c8f13 0x18fc2b184d10f12 0xf1431a84a106f2) (w 0xe5418f839306aa 0x1b3c31b85eb0706 0x78a327c4c10576 0x1341d0803d807a)) (q (w 0x3e419e471f81ae 0x21a411883a10b06 0x18fc2c783830e3e 0x28405686350942) (w 0x40c0c6864f0792 0x40e26882bb0d9e 0x12dc3f683ed0e2d 0x636355868f0502))) (q (q (w 0x129629c86010949 0xc541ca83c9083d 0xc561bc85eb061e 0x186c27985150895) (w 0x18d425080d90f3e 0xf2615d84d10d9e 0x61c112835b0c41 0xa2c254825b03ca)) (q (w 0x6c403d804d0e3e 0x16d426083c910d2 0xde42f5863f0b1e 0xe0c37786730c6e) (w 0x18d425080d90f3e 0x89626882bb0d9e 0x8f40a286570515 0x21a442a80d50362)))) (q (q (q (w 0x89423d87330896 0x36437786730f3e 0x128430d83150206 0x18d42da85630b1e) (w 0xaec367863f0c6e 0x14941c184d10982 0xf3c28486f481ab 0xe541e5831f0936)) (q (w 0x1b7c13483830726 0x103c25780d7019e 0xbc414e84e50dd6 0x1b6c06580d30d46) (w 0x103c1ad86130207 0xbc414e84e50dd6 0x13d406580d30d46 0x1b741c184d10982))) (q (q (w 0x18dc1bc85eb0a4a 0x1b6c10f86cf0c6a 0x3b411a422581aa 0x15c0a486a305e2) (w 0xd941b383450a8e 0x126c067878d0742 0x18b406180bb0062 0x105413484d102de)) (q (w 0x18d4250863f0ac6 0xf9c29286dd0db6 0xe4c1aa83cb078a 0xe5418f85370dce) (w 0x1b3c31b85eb0706 0x1b7c11286ed0982 0x30e20780d5043e 0x154401888610741))))))))) (q (q (q (q (q (q (q (q (w 0x18b41fa80bb0206 0x114345816f0186 0x14dc37386310dea 0xf141e58355063e) (w 0x13442608393072a 0x1bb436f84150706 0x18d425086370bd6 0x35436e821f0d9e)) (q (w 0x4b2018c2250a4a 0xa0c157816f059a 0x1a2c41f8487082a 0x894018809f0152) (w 0x35429286dd072e 0x52408984a68063 0x15c066825d029a 0xd142b385470216))) (q (q (w 0xf141aa831f006a 0xe4c1ca87a307be 0xe0c37783670982 0xd626880d90f3e) (w 0x20fc022c16f0901 0x2a43458839072e 0x18dc2f58035013e 0x18f431f85b50ac6)) (q (w 0x3643cf86df0dda 0x87c36786350942 0x1b74018841509a2 0x192018c52501aa) (w 0x5e202cc59700b2 0xc82032c19303e6 0xc4406b80bb819e 0x30e1aa84a10736)))) (q (q (q (w 0x64c0f281f102ed 0x1f8a066c33d09ba 0x51419d40d58a4a 0xa43a380ed83ce) (w 0x163c2b183210042 0x13d406b80cf0c7e 0x1284268839b0622 0xe4c1ca83550c6a)) (q (w 0x18dc2f583830982 0x1ae2081c2bb0d9e 0xcf2089c72505e6 0x190c18441778b0e) (w 0x98c03882ed00fe 0xa0410281f10302 0x60c26e8193041e 0x57c31f854f04d2))) (q (q (w 0x1fe24386ab0d4e 0x57c03f833b03cd 0x152435586a70d1e 0x6442be80cd065e) (w 0x163c18882310b06 0x13441cd82690c7e 0x1b3c31a84a10706 0x2a405680f701f2)) (q (w 0x34c06a8103013e 0x13d406c80cf01ae 0xc8203fc2bb0062 0x14e2067c0cf061e) (w 0x1804180873307ea 0x1eb4201850107b6 0x10e432a40f78602 0x53c0a6872d0e52))))) (q (q (q (q (w 0xc3c1e583e701ee 0x842c7802903ce 0x33c3a38403028a 0xe541e2884906aa) (w 0xe4c31f85630062 0x18dc2f583830982 0x3de03f82bb0d9e 0x1b3c31f858f01d9)) (q (w 0x84014874701ee 0x158c4248031019e 0xe4c1ca83550c7e 0x18dc2f583830982) (w 0x1972076c2bb0d9e 0x2743ac87750872 0x14402981450806 0xe8407f836506ce))) (q (q (w 0xf2c187835501da 0x13041c98395078a 0x158c018838309a2 0x128431b85eb0c7e) (w 0xf9c15d86cf0c6a 0xfd43fd40ed80fe 0x7dc08586370bd6 0x13441c186350012)) (q (w 0x35c05680a10982 0xaec367826901b2 0x80c03a806681ef 0x87408b81190b2e) (w 0x4cc141812f0056 0x1aa4396869102c2 0xae24386c10e1e 0x3dc1a783d30a4a)))) (q (q (q (w 0x27c03f83e70796 0x3b406980cb0152 0x33a03ac03101b2 0xf9439d40d781ae) (w 0x149439686910056 0x32c04f83e70a32 0xd3c1f680d901a6 0x130403a839101ae)) (q (w 0x18dc2f580310706 0x2a403f82bb0d9e 0x1aba015c0ed015a 0xd7203ac15f02de) (w 0x6840af81e705da 0x1a9c347817d0306 0xc6c355818d0e32 0x163c28c848705fa))) (q (q (w 0xc401586cf0c7e 0x2a404f807f0576 0x3e406980d90196 0x1c7a015c73f01da) (w 0x15fc426810b09ba 0xe0408e805881af 0x19c2cb82030c66 0x68413182650236)) (q (w 0x9f409781330346 0x1cb439481610506 0x1cbc36086a90d22 0x146439d83e5090e) (w 0x1ccc1f88345069e 0x2a404f872d0d22 0x35c03f83a106ce 0x2b4050802b0626)))))) (q (q (q (q (q (w 0x163c31a84a101da 0x134413480310c7e 0x13041c182bb0d9e 0xfb403f40598a4a) (w 0x16603f83f900b2 0x1a5c3b880450f01 0x103400b85d481af 0x5e243812f022e)) (q (w 0x163c03d87110e3d 0x3de31a84a10c7e 0xa2c14885150ce9 0x3de07b858b0366) (w 0x57c1f281a3002d 0x1c5c389818d070e 0xf9c39286a70d1e 0x146406b80f70d56))) (q (q (w 0xe841b3861b0b6a 0x18fc31a84a10626 0xe0c15d86cf09a2 0x14843c540178982) (w 0x2a404f801681af 0x79200bc0ad0142 0x5a050c1e309ba 0xac02c83ed07f2)) (q (w 0x5e018807f01da 0x272015c0210641 0xe8407f83670042 0xd543cf83c50063) (w 0x1661c18393072a 0x16f200bc0170c21 0x9ba03fc2d703f2 0x149437c40ed824a)))) (q (q (q (w 0x148424140f7815e 0x15540c5826f0426 0x188c31f853f00d6 0x13441cd8311106a) (w 0xd5427a86350942 0xe0c2608393072a 0x30c36786370bd6 0xe5427a863509a2)) (q (w 0x17ac1c184c10726 0x30e28c86cf0c6e 0x30e06180af00d5 0x51437b864b0d49) (w 0x17341a183da81f3 0xb5c2dc85bf098a 0x9bc12b81250412 0x8f417e80f91022))) (q (q (w 0x78c0f382230a32 0xe4c1ca83550052 0x30c05680510e8e 0x13d406c80d301aa) (w 0x163c2b183830982 0x18dc2f5863f0a7e 0x3d400b84d30d9e 0x194c26740c389d2)) (q (w 0x62c408847904b2 0x33c01841038aaa 0xc3c42484a10e0e 0x11f412c862a8063) (w 0x3fc02c802b08fe 0x45e3838864819f 0x33c18788490175 0xf1442484a10062))))) (q (q (q (q (w 0xe4c1ca8355061e 0x10e432840318706 0x3fc1b28053028a 0xf9c38086fd022e) (w 0xd5418783cb078a 0x17ac1c18393072a 0x1b3c31f85630c6e 0x14fc08184c109a2)) (q (w 0xe541aa830f078a 0x17ac01883830726 0x18d431f85630c6e 0x134c26084d10d9e) (w 0x30c27480f5002e 0x2ee1f884ce8063 0x149437c80450615 0x1c04404809f082a))) (q (q (w 0x5c07b40cf815e 0x4403340f78062 0x13f41df837d0702 0x10340998221091e) (w 0x5bc1f288450a12 0x3dc1858011890e 0x202438080cf0e06 0xe34018809f015e)) (q (w 0x13a407a8017072e 0x1be2018c0c307ce 0x4dc1ef80f90602 0x158c07f80c30e8e) (w 0xe5401481e7047a 0x18dc2f58383015a 0x1b3c31f858f0982 0x13a407a801709a6)))) (q (q (q (w 0x1882067c03100a2 0x10ec19e40f78e66 0x1894298836d0b06 0x3e60f181e70446) (w 0x10ec17882c50f05 0x3e423d871d0d66 0x95c17f820901ee 0x204413782530952)) (q (w 0x79c0d58223019e 0xa4065839903c6 0xf7c07f813706aa 0x1d1c1c98395078a) (w 0x1400080ad00a2 0x134426080c30062 0x14fc2c785630706 0x186c31b85eb0c7e))) (q (q (w 0x5c26986cf0c6a 0x1629184e901ea 0x1fc414f40178c22 0x142418484af0436) (w 0x13c423b4031890e 0x97c0a68259081e 0xd9401b80570216 0x20d42e083a101fe)) (q (w 0xfd41a285dd0a8e 0x128431f856309a2 0xf141c983550c6a 0xe0c0578395063e) (w 0x130436786370bd6 0x19b4318868680af 0xed43af40ad882a 0x18c43bd40c38c62))))))) (q (q (q (q (q (q (w 0x2b403584150186 0xe4c1e58519002e 0xe0c36786370bd6 0x5dc1a640ad8982) (w 0x164a067c1e3086e 0xf0c12f862b0b96 0xa40f140f78682 0x3e601581b30642)) (q (w 0x18ac2bf84370141 0x6ec04983c30b9e 0xec1aa8321013a 0x145c16c83048207) (w 0x1dda08bc4d10786 0x8f4290811b859e 0x40c08ec02903ce 0x13d431f858f0982))) (q (q (w 0x18d4250839b065e 0x40e1c184d10d9e 0x64c0f981f105d1 0x45c28b823d03be) (w 0x168c2bf8437086a 0xf0c2e385cf0c56 0x2740dd809301b6 0xcbc08180210056)) (q (w 0x191c31f858f0982 0x12841cd803b06aa 0xe0c26886cf0c6a 0x332081c2fd09ea) (w 0x171c2e785810afe 0x18fc2c7811d0376 0x33601d83550d9e 0x45e17e85090585)))) (q (q (q (w 0x13bc08b84bd0e01 0x36c2e3817b0c56 0x8401581bb0126 0x32c2608103019a) (w 0xe6c01d83550796 0x134436786350942 0x10fa066c4f50706 0xda428b84ef0a12)) (q (w 0xa2414380f70fea 0x1344190802903c6 0x3e401583cb0c8e 0x3341aa803b01ba) (w 0xe6c31f858f0982 0x134436786350942 0x146417b84f50706 0x5c30e80d5002e))) (q (q (w 0x18dc2f58393072a 0x2b41c186cf0982 0xc1c27f80768057 0x1424186807784f6) (w 0x2fc34c83d90f26 0x94c292873302e2 0x19fc3ba87070c56 0x5c015847f08fa)) (q (w 0x18dc2f583930796 0x134436786350982 0x1892015c4870706 0xaa056c32f035e) (w 0x148c3f0402b8a46 0xae015800d017f 0x80a066c4870e95 0xa6c17582ef02fe))))) (q (q (q (q (w 0x192206dc4870532 0x2c605883d107ae 0x15200fc01f0049 0x11f431540258106) (w 0x1aac392405588fe 0x5c4034808481ef 0x3e6355866f0e2e 0x1652081c0170c39)) (q (w 0x16c2ed4117847e 0xbe4086819f0776 0x1a416786af02ca 0x121c13e82650506) (w 0x4340b8877280b7 0x8b402481b3089a 0x9440f381df0466 0x16c11e8219049a))) (q (q (w 0x60c25984b904c6 0x40c034828304fa 0xe3427480f91086 0xac04f8017072e) (w 0x163c27a80cb04d2 0x12841cd832d0c7e 0xe0c26886cf0c6a 0x1eda02dc48701aa)) (q (w 0x4762818535076a 0x14d202dc01700b6 0xae4155872d01f2 0xac04f805b001a) (w 0xc82015c01704d2 0x14fc06e84110316 0x12841cd803b0c7e 0xd5427a84d10c6a)))) (q (q (q (w 0xe0c2608393072a 0x16e36786370bd6 0x145c0d983690645 0xb7412d84f9051a) (w 0xac035413783ea 0x9bc1098482829f 0xc20b0c18b0716 0x62402d40318f42)) (q (w 0x584190405b8822 0xde431f853f0a42 0x13041c9839506aa 0x42c31186370bd6) (w 0x18d4250839b0076 0x13d41c184d10d9e 0x12dc06d417785ee 0x12442848721095e))) (q (q (w 0x14840bdc50b0efa 0x96413a818b0303 0x14fc27a80cb02ee 0xe4c1e585010c7e) (w 0x18dc2f583830982 0xc7c0c041778d9e 0xe5427a80cb02ee 0xe0c26083930796)) (q (w 0x16c36786370bd6 0x1b3c31f853f05ee 0x4360b8810c80b7 0x79c31d85210dc1) (w 0xc740868049067a 0x188c367863f0b1e 0x4342ef8390821b 0x17ac1c184c10316)))))) (q (q (q (q (q (w 0x1404367863706f2 0x1a6c1f2817a821b 0x160c08680b30a42 0x14ec05280b50462) (w 0x12841cd803b013e 0xe0c26886cf0c6a 0xbdc02d84f50196 0x79c0418542821b)) (q (w 0xbdc10482110107 0xb7427c851682ef 0xda41b5817705ae 0x14cc2dd807d0b16) (w 0x62c105827105ee 0x1f612a85010982 0x1c40c2817704e1 0x1fdc17182dd0b2a))) (q (q (w 0x6ec19f83510b16 0x14cc2a5853b0b9e 0x15417b80a5016a 0x4da0bdc38304aa) (w 0x6140ba41378a42 0x13bc284418184aa 0xd340c9c62b031b 0xb5c10481df0366)) (q (w 0xf2c09b818104e2 0x15403e817b0722 0x434421825502aa 0x175c31385730b76) (w 0x2d4052853b0a66 0x1304081805b0166 0x163c2da801705ee 0x17ac31f854f0a7e)))) (q (q (q (w 0xec323861b0c6e 0x1b3c31a84a10736 0x140427a838309a2 0xee0a780d505fa) (w 0x1f8202dc18b0301 0xee00b811d0076 0xec00682b30e01 0x1aac337402b8056)) (q (w 0x148c015403b8cda 0x180c2e281ba8057 0x1dda03ec35507b6 0x1d6c341810d876a) (w 0x45e1208116826f 0x53e3b883e50d2d 0x6063a983e50d25 0x45c111854303c5))) (q (q (w 0x67e17b85330b2a 0xc820d1c33f10c5 0x7ce1c9839506aa 0x2d605a81890821) (w 0x4a2041c2f70105 0x59c344418982b2 0xf601b803c83eb 0xe8401c803303c5)) (q (w 0x1eec40e403d807a 0x1a0c39b87210d6a 0x5c29283ed07f2 0x129a0fbc5210056) (w 0xb4c090805b01ba 0x15405a85b50c7a 0x9cc03d84d10c6a 0xe0c260839304aa))))) (q (q (q (q (w 0x14fc20886370bd6 0x16e15986cf0c7e 0xf1402d83ed00f9 0x18dc2f58393072a) (w 0x130431f853f016a 0x16e15983830d9e 0x1f614881b30b15 0xe0c06f83f70742)) (q (w 0xb2a0fcc0a504aa 0x9b40ba82dd09f2 0x1102102c255030a 0x83e0d987f70a2a) (w 0xb5c0f8807102ed 0x83c1a6862b0582 0xd44102827102ef 0xfc41fa8111068a))) (q (q (w 0x12840fc815502f6 0xe0c12a80550c36 0x16e42b7853b0166 0x152400485650a5a) (w 0x5ee17b80a50462 0xa3c0d985130455 0xe640bb41f18522 0x444102827103e2)) (q (w 0x68c1a983f902aa 0x5ec1c883c107b6 0x153c2c785b50a4a 0x15430d86370bd6) (w 0x2cc26084d10c6a 0x16e42b7853b0c0e 0x152400485650a5a 0xac02d80a50462)))) (q (q (q (w 0x1ec31f853f016a 0xacc1c186cf04aa 0x16e00b82f703ee 0x16a03ec39900f9) (w 0xf6a02dc02b07da 0x2ea088c4210782 0x1540888391063a 0x2cc0c5838304aa)) (q (w 0x2ee17b853b0c0e 0xfac1f4801310cd 0x29429d85330176 0x1ec02d818b0822) (w 0x7dc12a80b500aa 0xbdc1c184d10982 0x14fc31a802b002e 0x18dc1bc85eb0c7e))) (q (q (w 0x4e28c82b30d9e 0x1a0a02dc1b30881 0x8f429087370236 0xf6c093830103ce) (w 0xbdc0f385530c06 0x5e416382bf0802 0xc01480210046 0x164429c85c70376)) (q (w 0x18fc2b4858f05ee 0xe4c1ca8355078a 0x130436786370bd6 0x161419e40a58706) (w 0x1d042ac80290042 0xe8421d809301c6 0x2941b3836d07ee 0x128425482f709a2)))))))) (q (q (q (q (q (q (q (w 0xe5431f858f0c36 0xe0c36786370bd6 0x15f403240938982 0x1942e481ba80cb) (w 0x24c0038001007a 0x17ac1c9839506aa 0x1b3c31f86370b1e 0x12841c184d10982)) (q (w 0x1c5c133870080cb 0x2961f6802a8127 0x50c0398079007d 0x39c35787bb05e2) (w 0x1aac05c85db07f2 0x19e438b872d0e02 0xac1f38017014a 0x30415c800d0026))) (q (q (w 0x5c33c87710e02 0xfb401fc00d0026 0x4c015801700ca 0x29401f406584a6) (w 0x35c03286350d9e 0x17242be406584a6 0xcc01c80a10376 0x27400083670742)) (q (w 0x213c18640018002 0x1cdc0ab87bb060e 0x14843848721090e 0x47c1c6810b011a) (w 0x41a2874d07f2 0x18d4250805506aa 0xf141c984d105ee 0x130431b85eb072a)))) (q (q (q (w 0xe0c367863f0b1e 0xe8406781928067 0xc014802101c6 0x15441fc85570066) (w 0x128402a83550002 0xf2c26882f70c6a 0x17ac1ca83c50726 0x18fc2c784c10c6e)) (q (w 0x8da019c3830d9e 0x50c089829d0082 0x1cec3d882f101ca 0x1c3434387250d72) (w 0x14941f383f90066 0x5c015801300ca 0x1c02019c02b07ea 0x3401f871704c2))) (q (q (w 0xac1f680130066 0xe625a84268067 0x19b201fc0a30161 0x1963808041897a) (w 0x19407c82c90ce1 0x1c32039c525013e 0x5c04f807301ee 0xac1f680330026)) (q (w 0xce289862a802f 0xcc039c0dd0c89 0xa1c1d0403384ba 0xa401081e304be) (w 0x164c019862b0216 0x1e61fa84a10706 0x42c014802103c5 0x63403c408d8992))))) (q (q (q (q (w 0xd142e8808d0366 0xe0c00085910aa2 0x2c61fa84a105ee 0x59c2848077059d) (w 0x1dd4359873304a6 0x1494058867f00aa 0x163c2da84d100ca 0xf2c1e286350c7e)) (q (w 0x13041c9839506aa 0x1b3c31b85eb0706 0x15624383f90556 0x8241208159024d) (w 0xa4010802303ce 0x454292810b0c42 0x164c03c803309f2 0x159404681ad0366))) (q (q (w 0x154c1a285710ba2 0xfd43a685910aa2 0xfe402a87930002 0xe4c1ca83c506aa) (w 0xbdc1c184d10982 0x18fc2b4858f0b6a 0x18d425086370bd6 0x162a000c2ab0d9e)) (q (w 0xdc0504023804e 0xe8203bc1b100ab 0x8c407081b100aa 0x121c10140558af2) (w 0x23624382ec80f3 0x802058c4870395 0x121c30b40b5890e 0x2ee243860e8173)))) (q (q (q (w 0xf82060c4870435 0x121c3e340cf890e 0x39e24381c081c7 0x21207bc4870379) (w 0x1dd4359873302ce 0x912088c6cd0cfe 0x15ec3938117040e 0xf403b885304b6)) (q (w 0x1542e8802300f6 0x18fc2c785b50706 0x8e01386350942 0xcc2c985cb04bd) (w 0x1c240888023000e 0x16d431a82f70706 0xe641fa809f0c7e 0x1b3c00083f90a42))) (q (q (w 0x8e26084d10556 0x404f84e700c9 0xf2c01580050026 0x1b3c31b85eb0722) (w 0x74c28080170556 0x45a019c4c10706 0x14cc2a181d90b3e 0x8240c4407785ee)) (q (w 0x13e408a819f022e 0x1dc05082870c56 0x242b2853309ba 0x44e17b852d0aee) (w 0x16640418123042d 0xa340d681d500e2 0x16d431584f90a26 0xbdc0c8854f0b1e)))))) (q (q (q (q (q (w 0xa1c04481de8107 0x2040ac408984a6 0x6b410680710252 0x4540f381e502ea) (w 0x224315808309f2 0xd441ab83590226 0xaac2608111068a 0x153c2b4858f0b6a)) (q (w 0x1594085838f013e 0xbdc013808f0012 0x15242b8834d00d6 0x3842a080550216) (w 0x9c01183a1011e 0xbdc26883830066 0x18d4250863f0b1e 0xfe400082ab0d9e))) (q (q (w 0x14940028013002e 0xac1fa83f10a02 0x145402d400983a6 0xa04129807d051a) (w 0x44403b81df0306 0xfd404f852507f2 0xdcc29685770142 0xbdc31a84a10c36)) (q (w 0x6cc26885b50992 0x4c00080270012 0x18fc2c780050056 0x140400b82ab0d9e) (w 0x74c009806b03a6 0xfc08887068047 0x8c1c8801f016e 0x240d984c906e6)))) (q (q (q (w 0xfe4292809f07ea 0x134426083830002 0x1417b80130056 0x17ac31f858f0b6a) (w 0x18d430d84a10c6e 0x140400b82ab0d9e 0x74c01583ed03a6 0x260e980a48003)) (q (w 0x40e980050239 0x5ac33340018012 0x1fd200bc7bb0cf2 0x3e4380401f87e2) (w 0xfe43dd40238ef6 0x1b2438080b9004f 0xfb43bd872d0cf2 0x4c0158005001a))) (q (q (w 0x1464000841503a6 0xdec01281e68067 0x18ec2d08605042a 0x6bc0568071030e) (w 0x167428884f90fa6 0x15d42f3840f02aa 0x14e43fa85450a9a 0xfe41f885dd068a)) (q (w 0x23c1d0836707da 0x186c1c980a30122 0x153c2f583790942 0x18fc31b86350b1e) (w 0xe0c00380330d9e 0x1417b84d10982 0xc7418f81d30056 0x9c3ca40258002))))) (q (q (q (q (w 0xb40fe81a503f6 0x19e436487010046 0x2439687170126 0x4c0158005001a) (w 0x1464000841503a6 0xcdc07282c28013 0x10407c86870e4a 0x1be4355870e801b)) (q (w 0x6d40c18093001a 0xfd42ee8533007a 0x941f683f907e2 0x13441cb831f063a) (w 0x1417b80130056 0x163c28c800103a6 0x18d430d84a10c7e 0x18dc2f58393013e))) (q (q (w 0xe0c26080090d9e 0x1b3c31b85eb0722 0x2626083830012 0xe840d98367003d) (w 0xe0c00380dd0992 0x1e15582f709a2 0x1882006c0690171 0x96c145818705c6)) (q (w 0x38403d81b1007a 0xfc41fa85dd0a66 0xe4418f831d000e 0x16d42c785eb0942) (w 0x12fc31f86370c6a 0x13041c180090556 0x1417b802b09a2 0x1dea003c00103a6)))) (q (q (q (w 0x19431886870186 0x4c00283ed082a 0x146400081d30056 0x629280070796) (w 0xfb43ba83b50eb1 0x1401580010cfe 0x43c04a400183a6 0x2bc37f84c2800b)) (q (w 0x954152807a800f 0x1a540b586888013 0x114404401380ea 0xc0a00fc09f0e02) (w 0x1b1a012c08d01c6 0x38c060885b09fe 0x9e1868247104e 0xc3418382eb01c5))) (q (q (w 0x19e405787008057 0xce0df81ea805b 0x202433280b30cd9 0x56c0fa8694807b) (w 0x6400786a0807f 0xd406c80588033 0x170a01ac4d10982 0x1bd435c873b0386)) (q (w 0x1560b586a68083 0xaa02dc19b04cd 0xd8c033406582de 0x1de25b87ec80e3) (w 0x13d2003c4c1000d 0x1203dc0d9055a 0xbac03c400584b2 0x20613087c080fb))))))) (q (q (q (w 0x11b43e084b90bc5 0x22600086108107 0x92047c4890839 0xab401a40258232) (w 0x246012812e806b 0xc0c1b0824f00cd 0x940468091025a 0x1abc0228336804b)) (q (w 0x21434f4025804a 0x5f40ca8199004a 0x96009883d0506 0x19a434380170109) (w 0x9604f80250152 0x1a44033c07704f9 0x1cb4338873b0152 0x1c5a012c09f004a))) (w 0xab41b2405580aa 0x1aac02ac05501b2 0x1de2688145002e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,1072080858955935917306779172883),(3,299617156656077803318294257689),(4,113945723002602888676941831),(5,8154415732221512163463),(6,9335079428127093751968),(8,344406966037087996774185218892144567320724),(9,869283245211238428),(11,869283245211238424),(12,89620801962014),(13,981897982155882520),(14,657604719426961424),(15,5132014188719098807328698655776789),(17,554655473731441513964490883096),(18,291311783295831552715590780651342022295573),(19,76472859994752709825937568),(21,869295344739172512),(22,8264952076524132671509),(24,626464157919780220700839903382),(25,8560077473055761301639),(26,321047155025504792638101754159215139189909801022988308),(28,1130533264413204676),(29,684628510845075480),(30,810733705034899477),(31,725163659088871452),(32,623977093543122840681919610910),(34,9335079445720085012628),(35,16710893592),(42,17631393087279034001670012123618687116167004495892),(43,11053788213384723531845610159441991285306841956377),(44,255945842735248666623579901933974877940053347114598420),(45,125906363785385),(47,6235715653377287422097),(50,8301904128514037399709),(51,1139534412930850964),(52,1482915),(53,12080586804),(56,1067447679351627908),(57,93696104843582412694151187),(58,869283249305419806),(59,262728064312203540529183212783718294077460),(60,102266259734690),(61,36573843389496063554936857),(62,7121303500597706981538),(63,307041168638452088749129302044),(64,1040432131384615062),(65,8523301094442847772822),(66,9334921795541790883988),(67,136347495817319),(68,756671264831758421),(69,36573474445607390108893204),(70,869299742987010207),(71,107603142224867673034735652),(73,1008896482927362100),(78,262473514794756239832709087236),(83,84626873647068122326442006),(85,84626873647068671813681157),(88,1040435979809554582),(90,106113745019025),(92,76472970675217152016138400),(93,869295344269394065),(94,10201571352),(95,1835129),(96,1139531663883485346),(98,9076667379610442653856),(100,123708011692191),(102,76473819180408546650243222),(103,1013416031312691345),(104,11437233557518174904345),(106,1572985),(107,991339),(109,9076667379610442629270),(113,869296994543542434),(115,1040433780048076967),(117,136904298905686),(118,762599173791374336295316987924),(119,109960826855465),(121,136904298627124),(123,76473819180403598646591638),(126,2393557092255555536847344857432084),(128,9150404799263056273449),(129,6198790622437203173461),(130,15235195044),(133,1842008532686258180),(134,110511187165280),(152,8228238736214193242252),(154,125352446599209),(155,7516979224),(160,13872496542763148828725),(167,9335079443514820132892),(171,7822243745500931227794),(174,124825059254940277282226198),(176,4059220239400861961971591082811895098812735508),(177,609136625549358441920936198312),(182,127554691555464),(192,1139532215182163996),(200,1823994134176776196),(210,1026915284316102788),(211,136904298643510),(212,8523422693281852891271),(225,869295344739147911),(228,9150409318807683252344),(230,186922681524277),(231,1067469673342738564),(232,1035923583082487942),(240,109959283810345),(248,37729560787594175271162140981191099420358994108438),(249,56494542827986648748487120452948377604),(255,69823140833611887920095368),(261,487333532955966191557898434356806246760452),(271,11274756136),(275,735371445984768881072695320617),(284,12148162693),(307,12282405028),(316,125906229543081),(325,11437260579666835849238),(329,12080390196),(330,104465886920854),(331,1040435979809603750),(339,3481959),(347,1026937276964839556),(359,123708011577497),(360,1139515171880190106),(377,869295344537821334),(378,136354543100024),(381,16040648878),(395,887298196832829572),(396,1638525),(400,30225949706249592599789572),(404,8560320698774204244132),(405,16040706225),(409,609123930057148854216512536616),(414,49187399129987718734583325122975825926),(418,15053020595190753755202),(420,106113543307280),(421,3481957),(431,139104798671029),(439,128452427041132916653998094),(440,16040730798),(442,136905708331209),(444,3416421),(450,16846364904),(451,16980336797),(452,2109620692288900960889202582781972),(462,2393596711475411674350242536931350),(465,11363577188362450542617),(483,86871687036958),(490,12544222866021097578525),(516,819742001116930071),(525,7221164292122016912313637610954820),(529,136904298725440),(543,2064505),(547,1071984270166769830),(548,126039777491838627939500082),(578,1116958685332824105),(582,1040442026653720711),(585,16712007863),(587,11363577185613537116185),(588,292179541232660548004851425302),(592,3383639),(593,12885696576),(594,2454434034347831792431558707134492),(597,5030594721826793206153853552230545),(598,129359564235807841105625138),(605,900799093062967305),(609,13872496543862660440089),(612,93696104843579114092019731),(618,2089338279360260560160907061305361),(620,13208377720165559099433),(627,139102986346644),(629,8781690621112601616550),(634,36573843389496063554945046),(635,17614238568164834107961725334996574212),(637,136353804632183),(661,1835073),(663,3481897),(664,1769972931565568044),(670,3514711),(671,3547445),(680,14499618272979467206722),(688,3514649),(689,3547417),(693,136354543083640),(694,3547423),(708,11437409198454539075606),(710,84930876002919152781393928),(716,1819512527466643500),(717,1842030525603495980),(718,126035018231867610875183154),(723,3416373),(725,1026930671908069381),(726,84626873593025476285349905),(728,93998336402091954316001318),(730,3547447),(731,11437373169657520111647),(745,119860593524848),(748,2941237),(749,1008886589873487968),(752,1117012568181407864),(754,103669742742809814099181590),(757,3416405),(759,3514709),(761,138555109081201),(763,74959341208183481526050880),(765,103669742715787666243502102),(767,11437526309087281061919),(772,122407650373614628820762655),(773,126455917699124),(774,12618117933655130808342),(776,11275280424),(778,15100870713),(780,16711999657),(781,3383655),(782,10201538584),(788,68916889042121753007202452),(791,136904835407984),(792,1139536064815734952),(796,292188911588520833979833827348),(800,232759024658426834214059188244),(804,262470492037476332790507159556),(811,106114684551231),(832,84626873593025476285333521),(853,12282405012),(865,128452722261108885795127334),(871,13872496536164938457144),(873,9335097462319832539309),(882,963862685744357416),(887,12617964804669589348377),(906,8744747577974843482260),(911,465555461777269710961424467821238409175047),(917,16644571256),(922,106115154444463),(927,67),(929,12214837302),(934,2515281263158786803703400460992540),(951,12214804534),(968,106115624067225),(974,99517144998021),(975,12618104422856248696854),(977,84628017358724685541613588),(978,2393557092255555536847345260109844),(979,74960817064825511073480744),(980,1139531664151838868),(981,1116991673835397161),(983,1121523316177813670),(984,9297884160865784561694),(985,136899398991896),(986,8053850136),(988,9150310206077084893214),(990,36573474423088291454156820),(991,35062317171089103640510484),(992,1040432131183288470),(993,11437373172956055117849),(994,16577372308),(997,12147990675),(998,10201341976),(999,16980590685),(1000,84930876002923001273434120),(1001,108203214782563847118823462),(1002,1116972980930379896),(1003,19275996696640531701791571590420660244),(1004,2353017036080758018233946767392788),(1005,1026904286045216792),(1006,84930876002923001273417736),(1007,3088725),(1008,15033376864),(1009,12885893184),(1010,16643981377),(1011,1638465),(1012,16712122473),(1013,106115154444447),(1014,139104999973021),(1015,100617462063273),(1016,106114617499808),(1017,12618036870511105581135),(1018,262474119257666047147430658054),(1020,16712007911),(1022,100617461989524),(1023,15975132583156976353288),(1024,1040435979809628310),(1025,215426352397754669868924583958),(1026,93694961032856003525468185),(1027,106114684543133),(1029,900803498021822473),(1030,1638497),(1031,12282404997),(1032,93090424309049696622772249),(1033,2031713),(1034,9335097462319832473764),(1035,2793753),(1036,215427259092119380839597547540),(1037,16644571200),(1038,106115154313375),(1039,2352987320683521464206593913700372),(1040,9335178529312349790386),(1041,1026921332502528168),(1042,7822122132367738052740),(1043,139100369068205),(1044,16644022392),(1045,16913465464),(1046,16577372324),(1047,14227873876),(1048,2064481),(1049,12885925952),(1050,15089828501747556081668),(1051,123706333667368),(1053,11275083816),(1056,1026913082138239016),(1058,139104060448925),(1059,12618036868861838139414),(1061,136900472733736),(1064,1032478869355459468289500438581),(1067,9335097462319832506541),(1069,125906632220841),(1071,5030592243528567645568295047970964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2379550,get4 s2379550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2379550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19e433480270d0d 0x25635587168123 0x98406d80e90081 0x66404286b90e4a) (w 0xa0c3e2817d032a 0x17ac25080348083 0x18d431e85b50ac6 0xd6367863f0c6e)) (q (w 0x104050c2ad0e7e 0x426080770122 0x25c1af80da8083 0x9843f7815700b6) (w 0x1ec402a8075071a 0x13442608145002e 0x38c04c82d080ab 0x98418681990bb6))) (q (q (w 0x1dec04981c305e2 0x1d636486af0e2e 0x1de35f80270e49 0x99a049c027087d) (w 0x1dc049809982fa 0x1d6020805500ea 0xfe428c8397004a 0x24405080890a46)) (q (w 0x94000804100aa 0x22429183f90a32 0xab401a4025872e 0x943f140358002) (w 0xf4008801e804b 0x19b4380838d013e 0xd401586f6803f 0x1c34352816b003e)))) (q (q (q (w 0x1af438086f90cda 0x13a41cb80250df6 0xfe41f385230112 0x1aac347401f8a32) (w 0x5bc0158076804b 0x2a4141817d004a 0x9604f803b012a 0x9401ac07b0c39)) (q (w 0x22400f85230a32 0x2242918074804b 0x10fa020c0250a32 0x34c3df83cb09ce) (w 0x1f5a01dc4c10076 0x103c02ac3cb0912 0x19f403ac5090a0e 0x25c33d808101ee))) (q (q (w 0x1fbc0ab805b0306 0x1a1c337806504ce 0x1de1c686790cd2 0x13fc03c80e30e69) (w 0x26421f87ef0a12 0x1efc29083cb0e42 0x10401d807701a6 0x148c04484c10706)) (q (w 0xd400f80250a32 0xaa00fc7e3003e 0x7c035402582d6 0xd6125808c803f) (w 0x2fa01dc791061a 0xbbc03e404182e2 0x7e020801e80ef 0x10fc020c069004d))))) (q (q (q (q (w 0x1f8c044801f017e 0xed4389401f80d6 0x149400f407d8e2e 0x2260578682803f) (w 0x59c292803b0e1d 0x24635f86a70e2e 0x14843bb83b50eb5 0x94338409387da)) (q (w 0x2863348667012b 0xe542f586370986 0xe0c29285210112 0xfe400f84d10982) (w 0x1f7c26140898126 0x13040168679072a 0xe0c049808904d2 0x1dbc1f6801f09a2))) (q (q (w 0x40c41b86e6805b 0xfb4000802d0113 0x1b440128736805b 0x1ad2049c5250a42) (w 0x24e04983f90a42 0x1f82051c5210eb5 0xfb404883ed0126 0x19a404a409187f2)) (q (w 0xa407680aa8127 0x15c02c88350042 0x426884c1056a 0xd141c783ed003e) (w 0xc3c1fa83f106aa 0x17ac31f853f0ac6 0x130c31a84a10c6e 0x19e2010c01f09a2)))) (q (q (q (w 0x1d3429280210142 0xfc41fc83ed06aa 0x244016830f07ea 0x149404940578a32) (w 0xfe433383ed0cf2 0x134400f8057000e 0x129202bc0910706 0x19bc003802106aa)) (q (w 0x13441c1809100ae 0xfd41f883ed003e 0x1b72003c02d061e 0x149436d8167103a) (w 0x1c08186e70d46 0x1e00083ed07f2 0xaa010c5230eed 0x148406a81710da2))) (q (q (w 0x5fc1798018805b 0x9435a4015802a 0x1cdc34180d3002a 0xad434140158196) (w 0x1494290801509ea 0x2fc003801f005a 0x1e00086110ede 0xf4008c0110089)) (q (w 0x217a00ac38d013e 0x3c0384019807e 0xec02f87150266 0x1ca43af8181108a) (w 0x641da86930d5a 0xd8c00d400f807e 0x21141fe83fb0262 0xf4343801507ca)))))) (q (q (q (q (q (w 0x3c33c86670ce2 0xc82007c09f071a 0x9d41aa8029082e 0x3c3784015872a) (w 0x13a41cb80150166 0x1cfc00482690002 0x14942ff85eb0a7e 0x167429185210a32)) (q (w 0x1cc31b83830a1a 0x143c14780cb0f86 0x16d42688255054a 0x130400381410c7e) (w 0x3c0444009803e 0x32c00483930166 0xe5c287828f0f86 0x9a400084d109d2))) (q (q (w 0x17ac1c18255054a 0x18fc2da85ff0c6e 0x1c00f84c10282 0x629185190a4a) (w 0x1ec2918521026d 0x606b80070002 0x1e0be87fd0d79 0x2634e80a90d09)) (q (w 0x13ac14a823b05f5 0x3e0e280830f82 0x205200ac3550e99 0x205c3d14019832e) (w 0x16200dc383072a 0x16cc2f585610a7a 0x205403c401f8b5e 0xf60b88026805b)))) (q (q (q (w 0x8b442d81050059 0x11cc016c1eb03de 0xca01fc19b00c6 0xbc18b80790f4e) (w 0x9ec215881504ca 0x74c42d8283020a 0xce239819b0daa 0xb60cd816d0059)) (q (w 0x17f2022c1ab03d5 0x19c34940578ffe 0x73a02fc09f0152 0x9fc2158429005e) (w 0x7fa017c4b10966 0xcac1b88347056e 0x123419c84470466 0x152033c05d038e))) (q (q (w 0x141c2848183013e 0x12bc41687c5081e 0x131c30c84ed0ee6 0xe1428440558ee2) (w 0x19343e5801c80e3 0x11200ec15102a6 0x106c1c840458306 0xf43954073898e)) (q (w 0x4414407b8f36 0x1a143bc807b0107 0x1dda03dc0010daa 0x2f428d8089876e) (w 0x8c084802a8123 0x8e1db86c90e5a 0x1c5c387803d0e49 0x22429480230d7e))))) (q (q (q (q (w 0x8e03d80910f66 0x33203dc3f90f7d 0x8e428480c7012e 0x1f92044c2610d56) (w 0x19404440918002 0x24439c40898fde 0x1b5407a838d0112 0x23a049c0010f36)) (q (w 0x1e1c283834b081e 0xe4c04080cd0bda 0x65406384c7012e 0x99c11c877f0306) (w 0x1b541c6805b0d56 0xf2c1f2800904c2 0x1de4041879b0126 0x3d400083830e46))) (q (q (w 0x124c23a831880b7 0x1f9a040c74300b6 0x222047c49308ea 0x1d7c39480270816) (w 0x3d41c68397077a 0x23c04c849308ea 0x66c01784ec811f 0x69c38b402f88e2)) (q (w 0x16c040808f0127 0x149c3cb40238046 0x2032040c00100b7 0x23e040849308ea) (w 0x23c04ac5270e41 0xf2c03d40238046 0x43c036864880f7 0x4f409f804f0096)))) (q (q (q (w 0xf5c2b1856d01f6 0x1e7c3df85fd07a2 0x1cfc26f82e507f2 0x1dfc263808f81b2) (w 0x24330875d0066 0x1ee40b781730d3a 0xf40138685028a 0x20c3cd80910e72)) (q (w 0x43bc86d50046 0x1e62041c00100b6 0xecc3ad40998a52 0x20c294852b0143) (w 0x2ae23a83bc814b 0x20a056c3190ebd 0x146c3bb40b3876e 0xecc05640b78ef6))) (q (q (w 0x2de04180ad816e 0x20c1dc80b30ea5 0x1ab404786588167 0x5bc0b581730d26) (w 0x17c2638041028a 0xbc33b87290eaa 0x20b2017c38d0766 0x13b402a80418336)) (q (w 0xe0c017875308ea 0x29404180230166 0xbe4188023816e 0x11d4276804106bd) (w 0x8c01785270eb6 0x3cc38540238106 0x149c380402f8002 0x232017c709005e))))))) (q (q (q (q (q (q (w 0x10628383070922 0x149c02ac0f30e01 0x8e011802e80bf 0x16741ca826b083d) (w 0xbe26585eb06f2 0xe841fa80370fe9 0x15742fa80ff0f3e 0x17bc02c40378706)) (q (w 0x16942d484a10ac2 0x20e06c83a300b3 0x67419384b10855 0x11ac23a8756814b) (w 0xa4402284968167 0x1dfc00f805908ce 0xa8c05787490996 0x524330404584aa))) (q (q (w 0x2f6000882a816f 0x17c409c85b51009 0xe0c1c98639103e 0x2fe06980af0996) (w 0x20ca061c4710925 0x132c04140cd8a3e 0x26439d4083815e 0x2b405e4099819a)) (q (w 0xecc3aa40ad8a3a 0x149c3cc40cd8ee2 0x1a1c1db80d58ef6 0x1d7a06bc0ad017a) (w 0x2b405e80dd8766 0x3a623a849281cb 0x52c33180b50d71 0x36415180fd02a6)))) (q (q (q (w 0x1c92076c0af0dae 0xfb43af80ed01d2 0x135c06b80e50ef6 0x2b405e80990046) (w 0xcc419786488133 0x7cc0148394815b 0x132c2d385eb04ea 0xc1e9809c8053)) (q (w 0x17ac01483950726 0x17943cf40038996 0xe4c18f84f68053 0x200a04ec383072a) (w 0x1ed205ec1b90662 0x20604080d78002 0x50a01dc1650075 0x91c06040e586ee))) (q (q (w 0xfcc1fb801481db 0xc9401c8504802b 0x122c3cb4039891e 0x63c13b84a9083a) (w 0xb7c17381210b32 0xd14036813f0276 0x12c027810b0322 0x14fc002837901f6)) (q (w 0x17f42fa85630ada 0x1efc3cf83d707a2 0x1d24265838309ae 0x19434e8023015e) (w 0xac0a280cf0cc2 0x1adc1fc808101a6 0x24439c86d5004a 0x13c190406d8002))))) (q (q (q (q (w 0x17ac07d83950096 0x17f42fa8563000a 0x135c3df879f07ae 0x34c05784cb0706) (w 0x1d24011806d0097 0x1984032869d0102 0xfe40158145019e 0x1ce436a80250d6e)) (q (w 0x1422027c0010122 0xb541d1406d89fa 0xdf403685e081e7 0xe3420683bf06fe) (w 0x5ac1f380f5072e 0x93c32b406d8ef2 0x5342da86610f86 0x207c1c9869d0be2))) (q (q (w 0x5ac03683cb07ca 0x1de405784cb0706 0x6a036c2a301b2 0x5bc00a84ab016e) (w 0x1d241cb838d023e 0xf2c1f3877901ea 0x169c0798598802b 0x157430482db05c2)) (q (w 0x51c05383d70932 0x1adc05f80150d3a 0x1d2428084cb00da 0x5615180d9015e) (w 0x49415e820d00fd 0xa441d184970452 0xa42fe85b50a7e 0x54320879f0c72)))) (q (q (q (w 0x13ec12a80d90546 0xe5c3bc804f0e46 0x2bc04c85010996 0x24439c80230102) (w 0x6e000805b0002 0x1dda027c4930e41 0x124c049406d8142 0x13bc039407f8166)) (q (w 0xbe2f58379005e 0x2032039c5270f09 0x23418340818772 0x20604087cc8123) (w 0x1fb418684ff01c5 0x204023409982de 0x2061db872c808f 0x7ac18384750e51))) (q (q (w 0x125c0d580490306 0x158c29f829101fe 0x5142fe82d90b6a 0xe0c07e839f0052) (w 0xa8c06c8255015e 0xd601a8306814f 0x29a059c15f100e 0x2fe26d80b787da)) (q (w 0x13e293862f009d 0x3a634780e90d25 0x2da027c0bf009d 0x2ac24940b789be) (w 0x13c05b871a8157 0x3d41ff80ab0c32 0x18e205bc38d072e 0x137c05784cb0f9e)))))) (q (q (q (q (q (w 0x53405a865a817f 0xa8c05784cb103e 0x1abc34a87cf0d92 0x3ce1fc80d90706) (w 0xd60b580350619 0xecc07bc6c50d5a 0x1abc05980f281f3 0x13b425780f90d92)) (q (w 0x3dc3a940b387f2 0x2ce1fc80b308ea 0x108c39640f38046 0x29c05b80f301ef) (w 0x29e011804709be 0x1401785ab0159 0xf5c1e885fd0bea 0x18e41cf839d01d2))) (q (q (w 0x103c06983f90132 0x125407c873d0d8a 0x1b40558475019a 0xe3404984930186) (w 0x3d42658383072e 0x1626b8023015e 0x12017c0ab0e2d 0x11c01180b7014e)) (q (w 0x29c01783b30e52 0x11c07a8023016e 0x29c03f838d072e 0x160118047016e) (w 0x169418f861b0415 0x103c11382750712 0xa8412a84cb0316 0xbe2fd839e8047)))) (q (q (q (w 0x200a036c0e10179 0x111422181ab065a 0x19c4251808080ff 0x1c5c3f6868e8103) (w 0x18c204cc4af09c6 0x2082053c0b90816 0x209c03c84ff04c6 0x101c3df407980d2)) (q (w 0xfb406c86410157 0x16b2056c0af0996 0x52c07e40b782a6 0x2b439040bd81a6) (w 0x1ba2061c5270e12 0x125c1ca81d5082e 0x158c29f85eb01fe 0x17f42fa853d095a))) (q (q (w 0x2fc3cf802f09de 0x132c1c180d904aa 0xdd41de40bf815e 0x11c07a8397071a) (w 0xa8c05640cd87fe 0x135c05580fc815b 0x2ae05784cb07da 0x3862d3837902c1)) (q (w 0x17b429f834b02c1 0x17d43f9809d0be2 0xc7c41a862301c2 0x103c0c587d9063a) (w 0x149c05784cb0706 0x1a0204ec2b10156 0x2743be40ab82a6 0x149c3a287850de2))))) (q (q (q (q (w 0xac410f409d8a02 0xef4237809c81c3 0x141cb838d09da 0x3341ff804701ea) (w 0xd242db86b4813b 0x156c2fe80b70b6a 0x6cc06c815d0f3e 0x135c29387850e42)) (q (w 0x1b0c2fc40b787da 0x364017879f0952 0x1c1437b860b0366 0x20ea074c4d70706) (w 0xaa404a40b7816e 0x2de05b821f01e7 0x31c0e880970535 0x18c4095800b03f6))) (q (q (w 0x1aac05c8823101e 0xa4c005c06904c2 0x2dc27683bd08de 0xe341ff80cd013a) (w 0x11c07a8005072e 0x2de05f8712813b 0x17bc01b831d0729 0xde24b85a90b4e)) (q (w 0x7c2d3818b092d 0x3643e180c78b5e 0xda066c0af0996 0x132c26b83830316) (w 0x1d5401bc0d9015e 0x3e639f871307e2 0x2fc05b83b30e2d 0xc2411980c08207)))) (q (q (q (w 0x1fc16c81450796 0x95406686410f7e 0xe0c364871701b2 0x1cfc05784cb09ae) (w 0x158c0ea80fe80ff 0x16401785fd092e 0xe0c06c82550f3e 0x1e7a082c0af0996)) (q (w 0x414389405780ae 0x1054209807f0766 0x1fe39f84d70206 0xecc38b80370ee1) (w 0x40e1f8873f01f2 0x6ac0c183290f5d 0x7c02c8291092e 0xecc38b80d904aa))) (q (q (w 0x105439f80af0996 0x7c42ad41098826 0x6140ea859b01fe 0xb741718291092e) (w 0x954066801f00b2 0x132c26b838301b2 0x424389810b815e 0x135c03f8103082a)) (q (w 0x2da03fc73f085a 0x1fc234846301f2 0x1fe425842d09ae 0x2de25d86c5019d) (w 0x1ab4064c2f10191 0xcf2081c0d301f3 0x62c3aa41098e3e 0xd542a885830212)))))))) (q (q (q (q (q (q (q (w 0x14bc0e683950726 0xfd41f885eb0942 0x15c2ae855b0abe 0xe0c05b810301fe) (w 0x10b405784cb09ae 0x118c1de86e3050a 0xe3403f84ed08d2 0x1fe07080f5072e)) (q (w 0x8c081c10b0209 0x2bc26b87170ee6 0x8c01b41058e7e 0xecc0824037815e) (w 0x1d5a084c0e100fe 0x40a011c7130046 0x42e389810389ae 0x38405781090046))) (q (q (w 0x8e425873f00fe 0x14c0a280bb0cb5 0x1b24057805701fa 0x20442ec87d28213) (w 0xa6414a82530356 0x32c06986af05e2 0x4460b480ba821f 0x14c12187dd01fd)) (q (w 0xfe435781110cb6 0x12540c5810f0212 0x1b243b987770ee2 0x2bc26b83b308de) (w 0xfe402b410989da 0x3e4087c4d701a6 0xe3408483bd016e 0x38405780f5072e)))) (q (q (q (w 0x8e425802300fe 0x16d405480d10025 0x5141e5861f103e 0x2e431884d9098e) (w 0x6cc23787770ee2 0x1c5c3b984ed01b2 0xdd41c187010d92 0x29a009c0230766)) (q (w 0x1bf403484ed08c6 0x21420584e680ff 0x2e604f86fd00d2 0x5cc186824900f1) (w 0x3bc3e880fe80f3 0x1c4c3ab80d90366 0x29c03c80f51016 0x2e437e806909da))) (q (q (w 0xe3400983bd00fe 0x212c01180f5072e 0x185415487168027 0x4e009821f00f3) (w 0xef41ba846f0015 0x1fa05cc4ed0e02 0x314060407f8766 0xf940b7830d096e)) (q (w 0x1aac003868d0fda 0x1a92003c09f0152 0x211441240c58192 0x203c0d0842501b6) (w 0x98435582670016 0x2dc03f810f018a 0xecc27680f5071a 0x68403b4007800e))))) (q (q (q (q (w 0x99c053880f0666 0x1b6435d82610d56 0x2c30a80068017 0x27401180130172) (w 0x3d40028397071a 0x9a40614007808e 0x138c023800501c2 0xfb4074400b800e)) (q (w 0x19040a280408027 0xba011c71b0d62 0x3640d98639093e 0x8c04a807f8706) (w 0xd7c1e5809f017a 0x4c034850904fa 0x138425984af09ae 0x11c07983ed09c6))) (q (q (w 0x4e005800709c6 0x8e0a280410d45 0xd7c04f80fd017a 0x1aec36d827d01b2) (w 0x2c00986d9043e 0x135c023800507da 0x1c27184b3095e 0x2fc1f880368017)) (q (w 0x4e07084d70206 0x1c6c38c818b00e9 0x132c39f83830026 0x51c07e4013815e) (w 0xde26b80d307f2 0x10541d9873f0215 0x138425781050026 0x384005800709c6)))) (q (q (q (w 0x144258005008e 0xd7c02a40138016 0x14c2c687a280ab 0x2d4020865b028a) (w 0x60c03f83f90d5e 0x9f413d83cb013e 0x1dcc38081b30a12 0xa203ac4d70d92)) (q (w 0x1ab204ac3f905ca 0x27c03f804107f2 0x142413e83cb0816 0xecc3ab86fd00d2) (w 0x12bc26b805500ea 0x1a9a02ac4e10966 0x2a401b840b0082 0x1c5c35f850906be))) (q (q (w 0x11c02a86f70132 0x2c00384e3095e 0x11c00280790026 0x156005800709c6) (w 0x27c02080370d45 0x9f41af840b0d16 0x1aec37385090fda 0x4c02a86d9043e)) (q (w 0x1c25784b30016 0x2f2002c047000a 0x31c148400787de 0x2e06c84cb04aa) (w 0x1600284a301ed 0x1e2a005c0af0015 0x1d62009c0050a4e 0x1400987750766)))))) (q (q (q (q (q (w 0x4e2658850800b 0x242020c3b90eb1 0x1fa4002405582d6 0x125c20c839480eb) (w 0x17f42fa853f0bd6 0x132c1c180d90f3e 0x15240374079815e 0xc106836f0a62)) (q (w 0x17d42fc83cd092e 0x101415e81b70866 0x1e7c3df805902a6 0x20c036802f0052) (w 0xe0c12a80d90c82 0x2bc00384cb07da 0x1154425400389ae 0x1640eb849680db))) (q (q (w 0x132c26f80d90016 0x1384039400b815e 0x2b41af870480b3 0x1be27184e10e36) (w 0x1ce3b983b30ead 0x11c03a84e100de 0x2b436c406f882a 0x20e27186db06be)) (q (w 0x13c1af84510e11 0x1bc22a84150106 0x20e0028075008e 0x1b603680b300f1) (w 0x24c036835f0e11 0x105403784510106 0x1d427184cd000a 0x164039406d808e)))) (q (q (q (w 0x2c390405989c2 0x74c39f80e10017 0xecc1f6877680df 0xf2c04f875b00fe) (w 0xaa4384807104fa 0x1bc39084cd0966 0x164271844f08b2 0xc1c0a2881880df)) (q (w 0x1f0c14882d90866 0x36412a82a3003e 0x24a038c0af0996 0x133403886db009e) (w 0x1bc02c84e30e7e 0x1403a804700da 0x1c0118640809f 0x1b8c1d986e70dca))) (q (q (w 0x1aec36c827d013e 0x12bc1cb821f0dd2 0x1c0a011c4cd0966 0x17c384405986be) (w 0x12cc011805904f2 0x1bdc13c87188047 0x1bc02780230db6 0x12cc002804700da)) (q (w 0x1cda023c07509c6 0x11c040404f88a2 0x1422c873680b3 0x1d402384e10e62) (w 0x1cc4027800480bf 0x13e023807509c2 0xa8c0018431005d 0xfb406c838304aa))))) (q (q (q (q (w 0x27c00e80fa8007 0x9fc024806100ba 0xc37c819b005a 0xfb43cf85fd0ac6) (w 0x1ca41d980a50e5a 0x17c36e804f0e5e 0x1cc4387805901b2 0x1384271873f008e)) (q (w 0x113c03a84b3099a 0x11443c54003800a 0xa4421986ee803b 0xa8c00985af0bea) (w 0x36426d838304aa 0x8c22c878a8027 0x138c38e801d0026 0x19fc3fc878309da))) (q (q (w 0x11fc23e87330082 0xe002844f0006 0x16a002c0df0129 0x7600080138006) (w 0x35a011c2550009 0x215c03b401d803a 0x104c016c307061a 0x4e00987b48083)) (q (w 0x1de2023c0670fa9 0x1184341404f80b6 0xa9401140598cd6 0x1874009402389a2) (w 0x1a2c1f286e680bb 0x210202fc14f08be 0x7843714061826a 0x148c290810c80cf)))) (q (q (q (w 0x74009806700ba 0x5b401d83c680cf 0x1f2036c44f00c6 0x5b4015806d0046) (w 0x3a036c44f00c6 0x5c0118717020e 0x1c4a00bc06d02e2 0x5c4356802b0046)) (q (w 0x5c36287530076 0x4c02e80670a46 0x38c0f64017803a 0x148c3b9406782da) (w 0x1be230878480db 0x5c403640718dd6 0x1ac4011871b0056 0x5c36580710076))) (q (q (w 0x5e02e8013003a 0x1763bb845d0ee1 0x18e362806302d9 0x1c638484610db1) (w 0x27c204807b0181 0xc1c020822f0d6a 0x5c41678055010a 0x148420986d30eee)) (q (w 0x18422784c10a46 0x7402c807100d2 0x7a2020c0170026 0x66c00c80e301ce) (w 0x17200cc41310b6 0x643ed803d0a46 0x19a200cc44f00d6 0x64009405980c6))))))) (q (q (q (q (q (q (w 0x113c0208059002e 0xf40364019803a 0x1b2c382806f0dd6 0x4c00e80190cfa) (w 0x11843c54017802e 0xac0b880208033 0xfc38480230e42 0xec3ad877d0d6a)) (q (w 0x113c34186f100b2 0x116c22b84530002 0x4e00b80130002 0x57c3bc80070d6d) (w 0x158c055401782de 0x5a41ea86610be2 0x1a7401b86b70f72 0x1eac0578383002e))) (q (q (w 0x7626b80f504d2 0x198435b8053021d 0x33439180bb05e2 0x135c00e830705b2) (w 0x2bc36a87490f1e 0x7607a82690f56 0x52010c0030026 0x5626b878f07da)) (q (w 0x1e402b80490089 0x2bc06c82a3002a 0x8e26b878f0036 0x12414b82eb00cd) (w 0x3c07d80f10136 0x17f420a85630352 0x1a74330879f0096 0xd40b980d307f2)))) (q (q (q (w 0x1de40a287b902de 0x1c8c02d802b038a 0x3d41cb84d70046 0x9a400186d50e92) (w 0x1bcc2368013015e 0xc3c3875d0042 0x19041f685f6801f 0xcd42234021828a)) (q (w 0x3042f087f10466 0xe1c42283e5091e 0x1ada011c4650daa 0x4040af8253000a) (w 0x1aac042827d0e46 0x135c36a809f0012 0x200417886b6800b 0x207c39180cb01a6))) (q (q (w 0x131c0a280210796 0xe0c3bf800d0c62 0x2c2006c0130006 0x1c8c3558157012e) (w 0xe3418380170042 0x135c00980f50006 0x1de4011869c802f 0x840038037061a)) (q (w 0x1dc04687230d6e 0x119420986d3002e 0xc36a8013001a 0x34c35b400789ae) (w 0xf2c41387bf0fd6 0x1dfc31881a5098e 0x10c0e4400d84ce 0x68403b80db052e))))) (q (q (q (q (w 0x13941f68239001a 0x4043bc826104ce 0x3d400280070c2a 0x1e1c3ae86d50026) (w 0x74c001800f0e16 0x1f2c3ce8046800f 0x198200bc03308da 0x5cc0a287b9011e)) (q (w 0x4c02d8779004e 0x131c00186d50f1e 0x1fbc03b82968043 0x82011c261038a) (w 0xe3400b869d0012 0xcc3bf801301ea 0xc36a80230e46 0x3c38580070de6))) (q (q (w 0x1e00187870eba 0xc009801d0e15 0xa9c043843c801f 0x211c01785f90952) (w 0x36426d80030706 0x2200bc1b30026 0x261c6809f0022 0x186c14585150879)) (q (w 0x762f885e90b6a 0x19843cb824309a9 0x741c983cb0956 0xe5c1c684c7081e) (w 0x36426d80f50706 0xfb43bc83e70366 0x12742d88290803b 0x7c2c44021893e)))) (q (q (q (w 0x743cb84950042 0xfe43bc87b90012 0x6cc00b83e707da 0x4c07a839701b2) (w 0x121426d87490f1e 0x1e943dc40098006 0x149c1838017828a 0x340d0879700ee)) (q (w 0x1413381d30daa 0x8e4001801301ea 0x1ee440e400584c2 0x141f683f90d6e) (w 0x136c00180090e46 0x18540274005801e 0x1600181d3000a 0x17d421784490a11))) (q (q (w 0x1efc423802f0796 0x136c1c180d904aa 0xaa004c0af0996 0x24391805b002e) (w 0x1e3c00d84db0daa 0x2600980af0006 0x1de435b80250e45 0x241f683f9002a)) (q (w 0x2600186d50026 0x1dfc006c4510f2d 0x24007c70b0066 0x1e3c00286f30036) (w 0x3402540098006 0x33c1fc869d0cc2 0x1de43dc814500ca 0xa8c391805b0056)))))) (q (q (q (q (q (w 0x6c36a87490026 0x2400780030f1e 0x1e3c00286f30036 0x1c001875d0006) (w 0x73412c81f2800b 0x77429f85eb1022 0x17f42fa8051009a 0x13441c1860d00ae)) (q (w 0x422f82bb0982 0x3942214007815e 0xf742e9833507fa 0x5ac178803107c6) (w 0x13943be86b50826 0x118422f844f00de 0xc3c3de400988b6 0x243bb400d8622))) (q (q (w 0x1b42007c4610013 0x148c004401588c2 0x364069872103c2 0x5423080070196) (w 0x118438440078002 0x1ea40b786288013 0x117c0e9805f0d2e 0x174c19a8162802f)) (q (w 0xf943f68039095e 0x104c34d83870022 0x11840e9844f00de 0x5c0f086ab08b6) (w 0xe5c1c685230eee 0x27c054800108c2 0x4003800901ea 0x1c84016877c800f)))) (q (q (q (w 0x14240f984b50992 0x1340ed85b50bd6 0x17d41e5814500a2 0x22c07e80570bfa) (w 0x130426883830c1a 0x118422f82bb089e 0x360068001002a 0x11843bb800f01f1)) (q (w 0x3643908523002a 0x3406580d308c2 0x2a003c0070002 0x5ac016400b8e7e) (w 0x2c3be86b50826 0x641fc83ed0eee 0x117c15d844f00de 0x400a845b08c2))) (q (q (w 0x1b4c02a400b800e 0x1bc3be8413089e 0x117c230877708b6 0x2c00486b5002a) (w 0x118400383ed07f2 0xdc35a40018002 0x1e03280250d36 0xf2c16c80ed0611)) (q (w 0x19040458029028a 0x1c39080d904aa 0xad405786f10eee 0x148c384800109a2) (w 0xf2c0448720800f 0x34c054808b011e 0x51435a865f0d36 0x9c01a817302de))))) (q (q (q (q (w 0x148c3c586f10eee 0x130407a838d000e 0x1e29086d10002 0x1bc43bb80350d69) (w 0x1c1f683f90002 0x148436840018a42 0xc00980050002 0x14ac000c0031036)) (q (w 0x41d987e68007 0x1f9400040038006 0x149400040038006 0xec43ad40018006) (w 0x1de2001c8130a4e 0x1d6a002c0030fc2 0x1e0028521075a 0x16003856b0009))) (q (q (w 0x1400183b10ea5 0x1d8a001c005075e 0x160008003105e 0x1e3b385210ec9) (w 0x1d3a004c0030002 0x22001c0030002 0xe00280030766 0x1a002c5210ed5)) (q (w 0x1e00187610752 0xebc00283a50ed9 0x160018007074a 0x1db2003c00101d5) (w 0x1c3b580010a42 0xbd2002c0050002 0xe9c05180050752 0x421f4005800a)))) (q (q (q (w 0x35406e879b000f 0x1ddc3b580010a3a 0x1d92000c3b30756 0x63ad80010762) (w 0xeb43b580070ec9 0x44094007874e 0x400387968013 0x243bb40078eb6)) (q (w 0xea43a84007800e 0x146c06e83b30006 0x149c00040098142 0x146c001877a8017) (w 0xeac3a940038ed2 0x2400580010006 0xe29080068003 0x1e5c02780050be5))) (w 0x30002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h36 h63 h64 h92 h94 h108 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2379550 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1069 85),(R u64 Z2438 64),Z3742⟩,⟨Z376,(R (R Z1339 u94 94) u122 122),(R u101 (R u85 Z2736 85) 101),Z3935⟩,⟨(R Z590 u44 44),(R u64 Z1626 64),Z3158,Z4041⟩,⟨(R u85 (R u65 Z873 65) 85),Z2055,Z3498,Z4146⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2567,Z3810⟩,⟨Z463,Z1396,(R u57 Z2921 57),Z3962⟩,⟨Z681,(R Z1734 u36 36),(R u64 (R u63 Z3269 63) 64),(R Z4061 u120 120)⟩,⟨Z927,(R Z2194 u44 44),Z3559,Z927⟩⟩,⟨⟨(R u65 Z126 65),Z1194,Z2619,Z3866⟩,⟨Z499,(R u21 Z1456 21),(R u57 Z2949 57),Z3988⟩,⟨Z754,(R u37 Z1879 37),Z3341,Z4086⟩,⟨Z969,(R u37 Z2278 37),Z3606,Z969⟩⟩,⟨⟨Z186,(R u121 Z1265 121),Z2665,Z3915⟩,⟨Z532,Z1570,(R u121 Z3027 121),Z4021⟩,⟨Z807,(R u101 Z1940 101),Z3437,Z4114⟩,⟨Z1012,Z2367,Z3668,Z1012⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1078 21),(R u108 Z2472 108),Z3756⟩,⟨Z404,Z1358,Z2753,Z3940⟩,⟨(R u108 Z604 108),(R (R Z1656 u94 94) u128 128),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4046 u120 120)⟩,⟨Z897,(R u57 Z2083 57),Z3508,Z4152⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R Z2589 u122 122),Z3830⟩,⟨Z472,Z1402,(R u57 Z2927 57),Z3966⟩,⟨Z695,Z1760,(R u64 (R u63 Z3273 63) 64),(R Z4067 u36 36)⟩,⟨Z934,(R u108 Z2255 108),Z3569,Z934⟩⟩,⟨⟨Z141,Z1216,Z2644,Z3881⟩,⟨Z509,(R u21 Z1467 21),(R u57 Z2955 57),Z4000⟩,⟨Z782,(R u101 Z1895 101),Z3384,Z4097⟩,⟨Z979,Z2299,Z3635,Z979⟩⟩,⟨⟨(R Z298 u69 69),Z1288,Z2681,Z3921⟩,⟨Z550,Z1574,Z3052,Z4026⟩,⟨Z811,(R u37 Z1970 37),Z3458,Z4124⟩,⟨(R Z1037 u92 92),Z2383,Z3707,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1084 21),Z2511,Z3774⟩,⟨(R u1 Z414 1),Z1365,Z2797,Z3946⟩,⟨(R Z640 u5 5),(R u37 (R u1 Z1672 1) 37),(R u63 Z3225 63),Z4052⟩,⟨Z906,(R Z2138 u44 44),Z3517,Z4157⟩⟩,⟨⟨Z88,(R u85 Z1158 85),Z2601,Z3841⟩,⟨Z477,Z1408,(R u121 Z2936 121),Z3974⟩,⟨(R Z722 u94 94),Z1785,Z3319,Z4072⟩,⟨Z944,(R u108 Z2263 108),Z3577,Z944⟩⟩,⟨⟨Z155,(R Z1231 u120 120),Z2648,Z3901⟩,⟨Z518,(R Z1496 u94 94),(R u57 Z3002 57),(R Z4010 u120 120)⟩,⟨Z790,(R u37 Z1906 37),Z3408,(R Z4104 u36 36)⟩,⟨Z985,Z2336,Z3644,Z985⟩⟩,⟨⟨(R Z326 u5 5),Z1310,Z2688,Z3925⟩,⟨Z560,Z1585,(R u63 (R u57 Z3106 57) 63),(R Z4030 u120 120)⟩,⟨Z822,(R u101 Z1987 101),Z3470,Z4133⟩,⟨(R u21 Z1044 21),(R u63 Z2394 63),Z3715,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),Z2557,Z3783⟩,⟨(R u65 Z437 65),(R Z1390 u92 92),(R (R Z2856 u120 120) u127 127),Z3955⟩,⟨Z647,(R u101 (R u65 Z1698 65) 101),(R u64 (R u63 Z3265 63) 64),Z4057⟩,⟨Z923,Z2188,Z3524,(R Z4163 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),Z2613,Z3861⟩,⟨Z488,Z1412,(R u121 Z2943 121),Z3979⟩,⟨Z734,Z1801,Z3325,Z4076⟩,⟨Z956,(R u108 Z2269 108),Z3598,Z956⟩⟩,⟨⟨Z174,(R u57 Z1245 57),Z2654,(R Z3906 u36 36)⟩,⟨Z522,Z1553,(R u63 (R u57 Z3012 57) 63),Z4017⟩,⟨Z802,(R u37 Z1912 37),Z3427,(R Z4108 u36 36)⟩,⟨Z995,Z2348,Z3661,Z995⟩⟩,⟨⟨Z344,Z1314,(R u37 (R u21 Z2710 21) 37),Z3931⟩,⟨Z567,(R Z1603 u127 127),(R u63 (R u57 Z3118 57) 63),Z4035⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,Z3489,Z4138⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u63 Z2401 63),Z3721,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R Z1075 u69 69) 85),Z2439,Z3746⟩,⟨Z377,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 (R u85 Z2742 85) 101),(R Z3936 u120 120)⟩,⟨(R Z591 u44 44),(R (R Z1653 u92 92) u94 94),(R u64 Z3172 64),Z4042⟩,⟨Z883,(R u57 Z2067 57),Z3500,Z4148⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1130 21),Z2571,Z3817⟩,⟨Z466,Z1397,(R u57 Z2922 57),Z3963⟩,⟨Z683,(R Z1735 u36 36),(R u64 (R u63 Z3270 63) 64),Z4062⟩,⟨Z929,(R Z2195 u44 44),Z3560,Z929⟩⟩,⟨⟨(R u65 Z128 65),Z1201,Z2641,Z3868⟩,⟨Z502,(R u21 Z1458 21),(R u57 Z2950 57),(R Z3993 u36 36)⟩,⟨Z775,(R u37 Z1885 37),Z3351,Z4094⟩,⟨Z970,(R u37 Z2284 37),Z3613,Z970⟩⟩,⟨⟨Z187,(R u121 Z1268 121),Z2675,Z3916⟩,⟨Z533,(R u63 Z1571 63),(R u121 Z3029 121),(R Z4022 u36 36)⟩,⟨Z808,(R u101 Z1941 101),Z3439,Z4115⟩,⟨Z1013,Z2369,Z3670,Z1013⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),(R u108 Z2474 108),Z3763⟩,⟨Z405,Z1362,Z2766,Z3943⟩,⟨(R u108 Z606 108),(R (R Z1657 u92 92) u128 128),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4047⟩,⟨Z898,Z2112,Z3509,(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R Z2591 u122 122),Z3833⟩,⟨Z473,Z1403,(R u57 Z2928 57),Z3968⟩,⟨Z710,Z1763,(R u64 (R u63 Z3274 63) 64),Z4069⟩,⟨Z936,(R u108 Z2257 108),Z3570,Z936⟩⟩,⟨⟨Z146,Z1219,Z2645,Z3895⟩,⟨Z512,Z1470,(R u57 Z2956 57),Z4004⟩,⟨Z784,(R u101 Z1901 101),Z3385,Z4098⟩,⟨Z980,Z2329,Z3637,Z980⟩⟩,⟨⟨Z300,Z1296,Z2682,Z3922⟩,⟨Z554,Z1580,(R Z3076 u44 44),Z4027⟩,⟨Z813,(R u37 Z1971 37),Z3463,(R Z4129 u120 120)⟩,⟨(R Z1039 u92 92),Z2387,Z3708,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u121 Z2516 121),Z3775⟩,⟨(R u1 Z420 1),Z1366,(R Z2802 u120 120),(R Z3949 u36 36)⟩,⟨(R Z642 u5 5),(R u37 (R u1 Z1677 1) 37),(R u63 Z3227 63),(R Z4053 u36 36)⟩,⟨Z908,(R Z2140 u44 44),Z3519,Z4158⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),Z2604,Z3854⟩,⟨Z478,Z1409,(R u121 Z2938 121),Z3975⟩,⟨(R Z723 u94 94),(R Z1788 u36 36),Z3321,Z4073⟩,⟨Z945,(R u108 Z2266 108),Z3578,Z945⟩⟩,⟨⟨Z158,Z1235,Z2649,Z3902⟩,⟨Z519,Z1506,(R u57 Z3003 57),Z4011⟩,⟨Z795,(R u37 Z1907 37),Z3410,(R Z4105 u36 36)⟩,⟨Z989,Z2340,Z3645,Z989⟩⟩,⟨⟨Z331,Z1311,Z2689,Z3926⟩,⟨Z561,Z1587,(R u57 Z3111 57),Z4031⟩,⟨Z823,(R u101 Z1996 101),Z3471,Z4134⟩,⟨(R u21 Z1046 21),Z2395,Z3716,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1106 85),Z2562,Z3784⟩,⟨(R u65 Z446 65),(R Z1391 u92 92),Z2863,(R Z3957 u120 120)⟩,⟨Z648,Z1712,(R u64 (R u63 Z3266 63) 64),Z4058⟩,⟨Z924,(R Z2191 u44 44),Z3525,Z4165⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2615,Z3862⟩,⟨Z491,Z1414,(R (R u121 Z2945 121) u122 122),Z3982⟩,⟨Z746,(R u108 Z1846 108),Z3327,Z4077⟩,⟨Z962,(R u108 Z2270 108),Z3601,Z962⟩⟩,⟨⟨Z176,(R u57 Z1248 57),Z2656,Z3909⟩,⟨Z525,Z1565,(R u57 Z3013 57),Z4018⟩,⟨Z804,(R u37 Z1913 37),Z3432,(R (R Z4110 u36 36) u120 120)⟩,⟨Z999,Z2353,Z3663,Z999⟩⟩,⟨⟨(R Z348 u69 69),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 (R u21 Z2716 21) 37),Z3932⟩,⟨(R Z587 u44 44),(R Z1605 u127 127),(R u57 Z3124 57),Z4036⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2032 u36 36),Z3491,Z4139⟩,⟨(R u85 Z1060 85),Z2412,Z3722,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1076,Z2450,Z3747⟩,⟨Z401,Z1341,(R u101 (R u85 Z2745 85) 101),Z3937⟩,⟨(R u108 Z595 108),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z3205 u122 122) u128 128),Z4043⟩,⟨Z894,(R u57 Z2070 57),Z3503,(R Z4150 u120 120)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1131 21),Z2580,Z3823⟩,⟨Z469,Z1398,(R u57 Z2925 57),Z3964⟩,⟨Z687,Z1750,(R u64 (R u63 Z3271 63) 64),Z4063⟩,⟨Z932,(R u108 Z2250 108),Z3563,Z932⟩⟩,⟨⟨(R u65 Z129 65),Z1206,Z2642,Z3875⟩,⟨Z505,(R u21 Z1461 21),(R u57 Z2952 57),(R Z3994 u36 36)⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z3353,(R Z4095 u120 120)⟩,⟨Z971,(R u37 Z2287 37),Z3620,Z971⟩⟩,⟨⟨Z284,(R u121 Z1271 121),Z2676,Z3918⟩,⟨Z544,(R u63 Z1572 63),(R u121 Z3040 121),Z4024⟩,⟨Z809,(R u37 Z1959 37),Z3446,(R Z4120 u120 120)⟩,⟨Z1014,Z2371,Z3684,Z1014⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1081 21),(R Z2485 u128 128),Z3765⟩,⟨Z406,Z1363,Z2777,Z3944⟩,⟨(R Z612 u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u64 (R u63 Z3214 63) 64),Z4048⟩,⟨Z899,Z2117,Z3512,(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),Z2594,Z3835⟩,⟨Z474,Z1404,(R u57 Z2929 57),(R Z3969 u36 36)⟩,⟨(R Z718 u94 94),Z1765,Z3317,Z4070⟩,⟨Z941,(R u108 Z2260 108),Z3572,Z941⟩⟩,⟨⟨Z149,Z1222,Z2646,Z3896⟩,⟨Z515,(R u85 Z1487 85),Z2999,Z4007⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),Z3390,Z4100⟩,⟨Z981,Z2330,Z3639,Z981⟩⟩,⟨⟨Z309,Z1305,Z2683,Z3923⟩,⟨Z555,Z1582,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4028⟩,⟨Z816,(R u37 Z1972 37),Z3467,Z4130⟩,⟨(R Z1040 u92 92),(R u63 Z2388 63),Z3712,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1086 21),Z2541,Z3776⟩,⟨Z429,(R Z1388 u92 92),(R u63 Z2811 63),Z3952⟩,⟨(R Z644 u5 5),(R u37 (R u1 Z1678 1) 37),(R u63 Z3231 63),Z4055⟩,⟨Z920,(R Z2141 u44 44),Z3521,Z4159⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2606,Z3858⟩,⟨Z479,Z1410,(R u121 Z2939 121),(R Z3977 u120 120)⟩,⟨Z724,Z1797,Z3322,Z4074⟩,⟨Z946,(R u108 Z2267 108),Z3579,Z946⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1239 57),Z2651,Z3903⟩,⟨Z520,Z1517,(R u63 (R u57 Z3010 57) 63),Z4012⟩,⟨Z800,(R u37 Z1910 37),Z3412,(R Z4106 u36 36)⟩,⟨Z992,Z2342,Z3649,Z992⟩⟩,⟨⟨Z332,Z1312,Z2693,Z3927⟩,⟨Z565,Z1591,(R u57 Z3112 57),Z4032⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),Z3475,Z4135⟩,⟨(R u21 Z1050 21),(R u63 Z2399 63),Z3718,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1108 85),Z2563,Z3789⟩,⟨(R u65 Z447 65),(R Z1392 u92 92),(R u57 Z2916 57),Z3958⟩,⟨(R Z670 u69 69),Z1729,(R u64 (R u63 Z3267 63) 64),Z4059⟩,⟨Z925,(R Z2192 u44 44),Z3534,Z925⟩⟩,⟨⟨(R u1 Z104 1),Z1182,Z2616,Z3863⟩,⟨Z495,(R u21 Z1449 21),(R u57 Z2947 57),Z3984⟩,⟨Z747,Z1867,Z3328,(R Z4079 u36 36)⟩,⟨Z967,(R u108 Z2271 108),Z3602,Z967⟩⟩,⟨⟨Z177,(R u57 Z1251 57),Z2658,Z3912⟩,⟨Z528,(R u63 Z1566 63),(R u57 Z3014 57),Z4019⟩,⟨Z805,(R u101 Z1937 101),Z3433,(R Z4111 u36 36)⟩,⟨Z1005,Z2358,Z3665,Z1005⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 (R u21 Z2719 21) 37),Z3933⟩,⟨(R Z588 u44 44),Z1606,(R u121 Z3137 121),(R Z4038 u36 36)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2042,Z3495,(R Z4144 u120 120)⟩,⟨(R u85 Z1062 85),Z2417,Z3724,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1077 21),(R u64 Z2451 64),Z3749⟩,⟨Z402,Z1355,(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨(R u108 Z598 108),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4044⟩,⟨Z896,(R u57 Z2074 57),Z3506,Z4151⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R Z2588 u122 122),Z3825⟩,⟨Z471,Z1400,(R u57 Z2926 57),Z3965⟩,⟨Z692,Z1754,(R u64 (R u63 Z3272 63) 64),Z4066⟩,⟨Z933,(R u108 Z2254 108),Z3564,Z933⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2643,Z3880⟩,⟨Z507,(R u21 Z1464 21),(R u57 Z2954 57),Z3999⟩,⟨Z778,(R u101 Z1889 101),Z3359,(R Z4096 u120 120)⟩,⟨Z972,(R u37 Z2296 37),Z3632,Z972⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1274 121),Z2677,Z3919⟩,⟨Z546,(R u63 Z1573 63),(R u121 Z3041 121),Z4025⟩,⟨Z810,(R u37 Z1969 37),Z3449,Z4121⟩,⟨Z1015,Z2382,Z3689,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1082 21),(R u57 Z2490 57),Z3773⟩,⟨(R u1 Z408 1),Z1364,Z2796,Z3945⟩,⟨Z619,(R u37 (R u1 Z1666 1) 37),(R u64 (R u63 Z3221 63) 64),Z4050⟩,⟨Z901,Z2135,Z3515,Z4156⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),Z2598,Z3840⟩,⟨Z475,Z1405,(R u121 Z2935 121),Z3972⟩,⟨(R Z720 u94 94),Z1782,Z3318,Z4071⟩,⟨Z943,(R u108 Z2261 108),Z3574,Z943⟩⟩,⟨⟨Z152,Z1225,Z2647,Z3899⟩,⟨Z516,(R u85 Z1488 85),(R u57 Z3001 57),(R Z4009 u120 120)⟩,⟨Z789,Z1905,Z3399,(R Z4103 u36 36)⟩,⟨Z983,Z2335,Z3641,Z983⟩⟩,⟨⟨(R Z321 u5 5),Z1309,Z2687,Z3924⟩,⟨Z558,Z1584,Z3105,Z4029⟩,⟨Z819,Z1983,Z3469,Z4131⟩,⟨(R Z1041 u92 92),Z2389,Z3713,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1102,Z2551,Z3780⟩,⟨(R u65 Z434 65),(R Z1389 u92 92),Z2829,Z3953⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R u63 Z3237 63),Z4056⟩,⟨Z922,Z2170,Z3522,(R Z4162 u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2610,Z3859⟩,⟨Z480,Z1411,(R u121 Z2941 121),Z3978⟩,⟨Z731,Z1799,Z3323,(R Z4075 u120 120)⟩,⟨Z954,(R u108 Z2268 108),Z3589,Z954⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1242 57),Z2652,Z3905⟩,⟨Z521,Z1524,(R u63 (R u57 Z3011 57) 63),Z4014⟩,⟨Z801,(R u37 Z1911 37),Z3424,(R Z4107 u36 36)⟩,⟨Z993,Z2347,Z3651,Z993⟩⟩,⟨⟨Z333,Z1313,(R Z2695 u120 120),(R Z3928 u36 36)⟩,⟨Z566,Z1596,(R u63 (R u57 Z3117 57) 63),Z4034⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),Z3488,(R Z4137 u120 120)⟩,⟨(R u21 Z1057 21),Z2400,Z3719,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1109 85),Z2565,Z3792⟩,⟨Z459,Z1393,(R u57 Z2918 57),Z3959⟩,⟨Z671,Z1732,(R u64 (R u63 Z3268 63) 64),Z4060⟩,⟨Z926,(R Z2193 u44 44),Z3545,Z926⟩⟩,⟨⟨(R u65 Z125 65),Z1188,Z2618,Z3864⟩,⟨Z497,(R u21 Z1452 21),(R u57 Z2948 57),Z3986⟩,⟨Z749,(R u37 Z1873 37),Z3339,Z4085⟩,⟨Z968,(R u108 Z2273 108),Z3603,Z968⟩⟩,⟨⟨Z184,Z1256,Z2662,(R Z3914 u120 120)⟩,⟨Z531,(R u63 Z1569 63),(R u57 Z3015 57),Z4020⟩,⟨Z806,(R u101 Z1939 101),Z3436,(R Z4112 u36 36)⟩,⟨Z1011,Z2365,Z3666,Z1011⟩⟩,⟨⟨Z374,(R (R Z1338 u92 92) u122 122),(R u37 (R u21 Z2720 21) 37),Z3934⟩,⟨(R Z589 u44 44),Z1620,(R u121 Z3138 121),Z4040⟩,⟨(R u85 (R u65 Z868 65) 85),Z2048,Z3496,Z4145⟩,⟨(R u85 Z1066 85),Z2435,Z3733,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
