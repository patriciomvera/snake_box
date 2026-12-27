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
private def s2695509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664552976) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 15906480269) (lf 111830139851395718072385586)) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 9076798001593970114710) (lf 8255168575)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 35737953443865) (lf 6376054863) (lf 3375401)) (node (node (lf 53330676293657) (lf 138552827412566) (lf 53330676293657) (lf 53330676293657)) (lf 46734143692805) (lf 66528037642281) (lf 3342685))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 53331750412361) (lf 8389566565)) (node (node (lf 82209907429036952849072140) (lf 15033720928) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3691405331) (lf 16711950489) (lf 8389533761)) (node (node (lf 7896026205551489900690) (lf 15772155968) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12550840477) (lf 1859683) (lf 3506485)) (node (node (lf 123708011454617) (lf 15435956326) (lf 123708011454617) (lf 123708011454617)) (lf 47833655336967) (lf 893035) (lf 3457383))) (node (node (node (lf 2617434119) (lf 105563585773596) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 5704933395) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517749035156) (lf 1810525) (lf 3383707)) (node (node (lf 10404368998033204142098) (lf 1925315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228341815) (lf 1044961022799544484) (lf 3211591)) (node (lf 55528088969221) (lf 57729259986953) (lf 139104127590573) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 100066161770526) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 102762974726246480931749908) (lf 1007675)) (node (node (lf 117110136283283) (lf 109963242962996) (lf 117110136283283) (lf 117110136283283)) (lf 1107986125593821334) (lf 123709890928845) (lf 3490073)) (node (node (lf 86441664369572614550765582) (lf 138551887888456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12953575601) (lf 66527500755045) (lf 3391829)) (node (lf 56628540153895) (lf 1925325) (lf 7584211025) (lf 3342721)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 31338833158153) (lf 7449747535) (lf 2023603)) (node (node (lf 9887797121271134789636) (lf 12215148598) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 15101255881) (lf 1024113)) (node (node (lf 84022336846697872777953286) (lf 15772074038) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254873627) (lf 123710025195679) (lf 3522857)) (node (node (lf 88521357631641) (lf 15772418144) (lf 88521357631641) (lf 88521357631641)) (lf 97926090784102505085681668) (lf 128108608659657) (lf 3539297))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 62127843418185) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 15436374118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 1117010369560772760) (lf 14167657960940944228416)) (node (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12953493661) (lf 1876069) (lf 3473719)) (node (node (lf 319523) (lf 1925232) (lf 319523) (lf 319523)) (lf 98531217785703672605851654) (lf 1941739) (lf 3309933))) (node (node (node (lf 10134610055) (lf 117658213859356) (lf 10134610055) (lf 10134610055)) (lf 1417381) (lf 14430150867) (lf 16577781975)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 93694038668630720082395158) (lf 51133398294557) (lf 3326223)) (node (node (lf 120409073868947) (lf 16644595832) (lf 120409073868947) (lf 120409073868947)) (lf 4228243487) (lf 108203214782563847118798918) (lf 3408201)) (node (lf 88255274414894044026257412) (lf 12101532526851584983048) (lf 7584211047) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 109961766567966) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 990909030104334484) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 125356405981236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813353) (lf 121510330736797) (lf 3440925)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (lf 565315) (lf 62129454243913) (lf 3539285)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 974965) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (lf 57728186064937) (lf 14027448519) (lf 1859795)) (node (node (lf 9961593105864873598982) (lf 1597603) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751733905) (lf 16711868569) (lf 991329)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 1532059) (lf 1008928926708908190) (lf 3326251)) (node (node (lf 123705863954585) (lf 126459138850916) (lf 123705863954585) (lf 123705863954585)) (lf 125908377247941) (lf 128108608430249) (lf 3375461))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 62128917192721) (lf 8121147495)) (node (node (lf 3422724115) (lf 16643981347) (lf 3422724115) (lf 3422724115)) (lf 29140480991253) (lf 6376087635) (lf 3227907)) (node (node (lf 10330428900450345582600) (lf 14362001475) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16980123805) (lf 107598678076773038304280644) (lf 3211583)) (node (node (lf 1368227) (lf 16913358972) (lf 1368227) (lf 1368227)) (lf 127007486173319) (lf 1941613) (lf 3457393))) (node (node (node (lf 13356032135) (lf 10469859356) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 8043744303020015894674) (lf 13872496543863466164280)) (node (node (lf 46731190542357) (lf 15771959336) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730989123407757334) (lf 68725987057693) (lf 3522835)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 106115691372719) (lf 128108608643239) (lf 3162443)) (node (lf 125906229436549) (lf 14027399367) (lf 7449927727) (lf 3441021))) (node (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 12618104422856248672326) (lf 16980599021)) (node (node (lf 1237015) (lf 12080513076) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 6510338139) (lf 3244321)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 1614019) (lf 57731273269289) (lf 3473751)) (node (lf 127005875314855) (lf 6241787981) (lf 974931) (lf 105562780467216)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582280) (lf 13893165199) (lf 8389599349)) (node (node (lf 96217938911367) (lf 14228414548) (lf 96217938911367) (lf 96217938911367)) (lf 3691421747) (lf 16711852233) (lf 794689)) (node (node (lf 100615985488007) (lf 123158187999296) (lf 100615985488007) (lf 100615985488007)) (lf 16845856923) (lf 12986944728738600452128) (lf 3375413)) (node (node (lf 123705863938201) (lf 136354743648356) (lf 123705863938201) (lf 123705863938201)) (lf 1630279) (lf 136904835670185) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 10940022812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 123709085524113) (lf 974935)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (lf 11363716797751741530132) (lf 14967087323) (lf 3326211)) (node (node (lf 720660063086346376) (lf 15301640259) (lf 720660063086346376) (lf 720660063086346376)) (lf 16979959965) (lf 130307766132933) (lf 3178821)) (node (lf 29140078370853) (lf 8486466154191170060422) (lf 68726792429645) (lf 3391859))) (node (node (node (lf 40133852209159) (lf 138548935098396) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 12544308438262509879364) (lf 1024123)) (node (node (lf 46732801187861) (lf 100067638165556) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322647) (lf 105181121531399715726917660) (lf 3375385)) (node (node (lf 10537312397) (lf 13422649416) (lf 10537312397) (lf 10537312397)) (lf 105015642808479) (lf 9076843046387410583718) (lf 3293515)) (node (lf 1368103) (lf 12175328519692063703106) (lf 131407344681134) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 10604118046) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 12618104422856248573974) (lf 909407)) (node (node (lf 47830836387863) (lf 12214362166) (lf 47830836387863) (lf 47830836387863)) (lf 35737953542169) (lf 6510338127) (lf 3326245)) (node (node (lf 53328528777241) (lf 14362173526) (lf 53328528777241) (lf 53328528777241)) (lf 1613893) (lf 66527500738633) (lf 3440987)) (node (lf 6715398561535624495238) (lf 5167947789) (lf 1007667) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 15771762704) (lf 155655) (lf 155655)) (lf 57727112241189) (lf 1695823) (lf 2056439)) (node (node (lf 24740957921293) (lf 12080021539) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446953) (lf 15101255893) (lf 7449862207)) (node (node (lf 47830836371463) (lf 125356540198966) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023593) (lf 52232641437727) (lf 3408169)) (node (node (lf 87046201075363972919820312) (lf 125359358771296) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 55530236715013) (lf 62129453998121) (lf 3318163))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 62127843434569) (lf 8389566549)) (node (node (lf 82209907429036952849055752) (lf 15301640227) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 92484965266054652776169490) (lf 16711753881) (lf 8389402689)) (node (node (lf 1253401) (lf 12885819456) (lf 1253401) (lf 1253401)) (lf 16980074677) (lf 6913040483) (lf 3522869)) (node (node (lf 123708011454609) (lf 136354877866086) (lf 123708011454609) (lf 123708011454609)) (lf 56629748359175) (lf 909419) (lf 3506535))) (node (node (node (lf 4764917767) (lf 10469531676) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 6107619411) (lf 16712130791)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 53332555817045) (lf 3227913)) (node (node (lf 10404369013426501148690) (lf 917571) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341791) (lf 1062975421309026468) (lf 3227975)) (node (lf 55528894341157) (lf 44535120437257) (lf 1067481769849749676) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 105563719991326) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 12544308438262509764628) (lf 8255135803)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (lf 1107989974220062870) (lf 139103322218709) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 117661971955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953575585) (lf 57731273498697) (lf 3424597)) (node (lf 56627600613383) (lf 1695939) (lf 62129722499121) (lf 83572547584016)))) (node (node (node (node (lf 1335429) (lf 85772107743256) (lf 1335429) (lf 1335429)) (lf 57728185999397) (lf 6375989319) (lf 2056419)) (node (node (lf 918828892453732493) (lf 12885426211) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783057) (lf 16711950551) (lf 1024097)) (node (node (lf 84023517546408279781031942) (lf 12214730806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11585104751532957909018) (lf 123710025162959) (lf 3162411)) (node (node (lf 106113677910173) (lf 15033303136) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3228003))) (node (node (node (lf 4630814725) (lf 10201423896) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 62128917192777) (lf 7852433461)) (node (node (lf 7674638256168252850312) (lf 1925283) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 6376104027) (lf 3162371)) (node (node (lf 10330428900450345598996) (lf 13423370312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16980123829) (lf 57731139264549) (lf 3506487)) (node (node (lf 417827) (lf 16643981419) (lf 417827) (lf 417827)) (lf 127007486189767) (lf 1958123) (lf 3285391))) (node (node (node (lf 11208351879) (lf 123155772080156) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14295916691) (lf 16577781943)) (node (node (lf 46731190509587) (lf 125355600674856) (lf 46731190509587) (lf 46731190509587)) (lf 93696104730989123407855654) (lf 53332555767885) (lf 3375377)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 96111964126363120197550110) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 125905692598437) (lf 12101532530700077023240) (lf 62129856897103) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 116558836432926) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745419407) (lf 1761367) (lf 68727732019293)) (node (node (lf 7822230220957885309074) (lf 126455917625396) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 31339772813337) (lf 8265136760400524181660) (lf 3522845)) (node (node (lf 18144022470681) (lf 15772319828) (lf 18144022470681) (lf 18144022470681)) (lf 581699) (lf 62129454243881) (lf 3359063)) (node (lf 88859811120685952352403462) (lf 1925339) (lf 958563) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 92369177608216) (lf 1597575) (lf 1597575)) (lf 89464347826477860678582308) (lf 16040730831) (lf 1859763)) (node (node (lf 87420906365063) (lf 13422362659) (lf 87420906365063) (lf 87420906365063)) (lf 864788446912544936) (lf 15101239497) (lf 991297)) (node (node (lf 118209782161559) (lf 109964048269376) (lf 118209782161559) (lf 118209782161559)) (lf 2056379) (lf 1843297) (lf 3178801)) (node (node (lf 106113677910161) (lf 15301697636) (lf 106113677910161) (lf 106113677910161)) (lf 125907840311429) (lf 136904835899593) (lf 3391845))) (node (node (node (lf 11074183301) (lf 138548666662936) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 101553901350691461298487368) (lf 8121147479)) (node (node (lf 1812127763) (lf 16644333688) (lf 1812127763) (lf 1812127763)) (lf 31339638464533) (lf 6376087579) (lf 3252619)) (node (node (lf 10268893333) (lf 14362894422) (lf 10268893333) (lf 10268893333)) (lf 12148121757) (lf 107598678076773038304280612) (lf 3244351)) (node (node (lf 1466531) (lf 16643981424) (lf 1466531) (lf 1466531)) (lf 127008023044231) (lf 68727060930661) (lf 3482023))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1744981) (lf 16712130793)) (node (node (lf 46730922074117) (lf 11275206696) (lf 46730922074117) (lf 46730922074117)) (lf 93696104730988573316399126) (lf 68725718556749) (lf 3178773)) (node (node (lf 10477894764999764770828) (lf 123158724870216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 106115691372703) (lf 128108608413863) (lf 3195211)) (node (lf 6641602578041397330052) (lf 8560226109437932765320) (lf 110620845065368920025317422) (lf 3473789))) (node (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 12617996332616565440534) (lf 16980484317)) (node (node (lf 30238247673875) (lf 136351522422836) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136297) (lf 53332690001999) (lf 3326241)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 66528037642341) (lf 3490135)) (node (lf 100617059360903) (lf 7315529805) (lf 974899) (lf 13087408144)))) (node (node (node (node (lf 1089541) (lf 10201096216) (lf 1089541) (lf 1089541)) (lf 89464347826477860678565896) (lf 14966972559) (lf 8121131109)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 3959857203) (lf 16711852185) (lf 8389599345)) (node (node (lf 118209782210711) (lf 125357211287616) (lf 118209782210711) (lf 118209782210711)) (lf 12953542837) (lf 15101321437) (lf 3391797)) (node (node (lf 106113677893777) (lf 138553766936676) (lf 106113677893777) (lf 106113677893777)) (lf 47834058006599) (lf 1117020816129425576) (lf 3539301))) (node (node (node (lf 1543577607) (lf 92369446043676) (lf 1543577607) (lf 1543577607)) (lf 1532067) (lf 941365585509941392) (lf 974903)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 93091568007182266614972436) (lf 16846135515) (lf 3350935)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 1135012671697289372) (lf 130307766132901) (lf 3227973)) (node (lf 55528357437477) (lf 1646665) (lf 110016824881924623630434348) (lf 3539315))) (node (node (node (lf 40134925950983) (lf 10940039198) (lf 40134925950983) (lf 40134925950983)) (lf 3154436111) (lf 12544200348022960848916) (lf 8389615707)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 855784546461073558) (lf 105181121517887267174711324) (lf 3408153)) (node (node (lf 1302559) (lf 15772221512) (lf 1302559) (lf 1302559)) (lf 864796144299262110) (lf 9076870067985174806694) (lf 3342667)) (node (lf 30239724216359) (lf 1695949) (lf 7584211053) (lf 3408255))) (node (node (node (lf 7379382255801213173892) (lf 136350046027806) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605737) (lf 14430134471) (lf 909375)) (node (node (lf 30238247673863) (lf 109963377180726) (lf 30238247673863) (lf 30238247673863)) (lf 31339638497305) (lf 6510338079) (lf 3211559)) (node (node (lf 53328528777233) (lf 15772336214) (lf 53328528777233) (lf 53328528777233)) (lf 46734412161093) (lf 66527500738601) (lf 3178845)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 811091) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9664593936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 31339370061863) (lf 5436465223) (lf 2023651)) (node (node (lf 42333143965709) (lf 12080930868) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 16711868629) (lf 14093861976347205419070)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 66524279021593) (lf 6376054815) (lf 3457321)) (node (node (lf 87046201075363972919820304) (lf 126458870415456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55531042086981) (lf 66527500509225) (lf 3408225))) (node (node (node (lf 4630618117) (lf 123155503644696) (lf 4630618117) (lf 4630618117)) (lf 1044931881915941000) (lf 53331750412305) (lf 8389566517)) (node (node (lf 6493974569610265067656) (lf 15302156388) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 1117015867253227720) (lf 8121098337)) (node (node (lf 31337759301641) (lf 136352327729216) (lf 31337759301641) (lf 31337759301641)) (lf 16980074653) (lf 106993846205060452603936802) (lf 3359031)) (node (node (lf 8264866511433774596240) (lf 138553901154406) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 56630687948871) (lf 876643) (lf 3539303))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 7315234829) (lf 5839151123) (lf 16712130775)) (node (node (lf 15944596496403) (lf 116559507521576) (lf 15944596496403) (lf 15944596496403)) (lf 30239992635415) (lf 53332555816989) (lf 3326217)) (node (node (lf 120407194837147) (lf 1597552) (lf 120407194837147) (lf 120407194837147)) (lf 4228309039) (lf 1892455) (lf 3342663)) (node (lf 55528894275589) (lf 12101532530700077023300) (lf 1135037413930401964) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 10603749406) (lf 40133852274697) (lf 40133852274697)) (lf 11879702671) (lf 14832804051) (lf 16980599003)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 9076653868811560468630) (lf 139103322218701) (lf 3277083)) (node (node (lf 8191210140627843104910) (lf 123159530176596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12953460897) (lf 57731273498665) (lf 3473749)) (node (lf 56628540137479) (lf 1794255) (lf 7583965233) (lf 85771570872336)))) (node (node (node (node (lf 1597573) (lf 86871619387416) (lf 1597573) (lf 1597573)) (lf 57727112224777) (lf 7449731143) (lf 2056403)) (node (node (lf 918828892453707908) (lf 12886237248) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 15101255833) (lf 1024065)) (node (node (lf 100615582834835) (lf 136351656640566) (lf 100615582834835) (lf 100615582834835)) (lf 1564859) (lf 123710025162911) (lf 3244331)) (node (node (lf 123705863954589) (lf 136354475212896) (lf 123705863954589) (lf 123705863954589)) (lf 125908377215173) (lf 136904835915977) (lf 3309923))) (node (node (node (lf 9463472261) (lf 15771828248) (lf 9463472261) (lf 9463472261)) (lf 876591) (lf 53331750363153) (lf 2023543)) (node (node (lf 7674638256168252833928) (lf 917539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 8255152219) (lf 3187075)) (node (node (lf 10330428896601853558792) (lf 14227767363) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953428125) (lf 55531981545509) (lf 3522871)) (node (node (lf 811043) (lf 16644923512) (lf 811043) (lf 811043)) (lf 127008023060679) (lf 1925347) (lf 3342703))) (node (node (node (lf 11208417415) (lf 125354795368476) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 14698602707) (lf 16577650871)) (node (node (lf 46732801122323) (lf 126455112319016) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407855638) (lf 68725987057749) (lf 3522833)) (node (node (lf 981886983952629915) (lf 16913031292) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691405495) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 125906229469349) (lf 12101532530700077006856) (lf 62129856897071) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 117658348077086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 65427317907527) (lf 14020088513050675347548)) (node (node (lf 7822230218758660702340) (lf 12080472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524279136309) (lf 1826911) (lf 3522847)) (node (node (lf 18144022470673) (lf 14227996756) (lf 18144022470673) (lf 18144022470673)) (lf 680003) (lf 66527500755017) (lf 3408215)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 958547) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 89464347790445215167578120) (lf 14027448463) (lf 1728691)) (node (node (lf 96217938927759) (lf 13423108168) (lf 96217938927759) (lf 96217938927759)) (lf 797232803100295312) (lf 16711950549) (lf 925793)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 53332690051105) (lf 3277107)) (node (node (lf 123708011454623) (lf 15772450916) (lf 123708011454623) (lf 123708011454623)) (lf 125908377182341) (lf 136904835899561) (lf 3424613))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 123709085573265) (lf 8121147447)) (node (node (lf 82814444134824463330082835) (lf 16912449571) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363446580124630417428) (lf 8255135771) (lf 3260675)) (node (node (lf 10805780631) (lf 15033172035) (lf 10805780631) (lf 10805780631)) (lf 16980025517) (lf 107598678058756990325784612) (lf 3350935)) (node (node (lf 1859747) (lf 16912449648) (lf 1859747) (lf 1859747)) (lf 7896134315035445444742) (lf 62129722662989) (lf 3506545))) (node (node (node (lf 13745036271623) (lf 10469900316) (lf 13745036271623) (lf 13745036271623)) (lf 3288719399) (lf 51132995625029) (lf 16712122600)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 100617327796375) (lf 51132995575837) (lf 3211543)) (node (node (lf 10478164982626875818004) (lf 125357748158536) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691307167) (lf 9076870068535266394310) (lf 3244363)) (node (lf 8412490009117514285188) (lf 745551) (lf 131407143362735) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 10604077086) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 12618104422856248672278) (lf 139105000063196)) (node (node (lf 47830433718291) (lf 138550545711156) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 6510338135) (lf 3178789)) (node (node (lf 18143888220177) (lf 125358687682646) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 62129454227529) (lf 3539287)) (node (lf 127005875364007) (lf 6241755205) (lf 1007715) (lf 109960827043856)))) (node (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (lf 792726454291169416) (lf 8781650092566125265038) (lf 8121131093)) (node (node (lf 927828394321764486) (lf 14362632278) (lf 927828394321764486) (lf 927828394321764486)) (lf 3557187603) (lf 16711950537) (lf 8389599297)) (node (node (lf 118209782145159) (lf 126456722931776) (lf 118209782145159) (lf 118209782145159)) (lf 12953542813) (lf 15101304993) (lf 3424565)) (node (node (lf 123708011454621) (lf 15435915366) (lf 123708011454621) (lf 123708011454621)) (lf 56630151028807) (lf 1049465172316979368) (lf 3359079))) (node (node (node (lf 2617319431) (lf 98966515908636) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 5839167571) (lf 7986798679)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 11363716796102272647188) (lf 16846119067) (lf 3416479)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 1564735) (lf 1062977070778040516) (lf 3260741)) (node (lf 29139809902597) (lf 44535120453701) (lf 110016824868412175078228012) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 92369580261406) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 12544308438262509879316) (lf 8389615675)) (node (node (lf 83417800140907063963435012) (lf 12080144436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1107989974220161190) (lf 123709890978005) (lf 3424537)) (node (node (lf 52229017165847) (lf 13422690376) (lf 52229017165847) (lf 52229017165847)) (lf 1581121) (lf 1908841) (lf 3178833)) (node (lf 56628003282983) (lf 1679555) (lf 62129856946257) (lf 3441023))) (node (node (node (lf 7379454317793767399558) (lf 138549069316126) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 26941055115281) (lf 14967038151) (lf 778303)) (node (node (lf 47830433718279) (lf 116560447045686) (lf 47830433718279) (lf 47830433718279)) (lf 66524279119913) (lf 6376087639) (lf 3227943)) (node (node (lf 35736342700049) (lf 14362214486) (lf 35736342700049) (lf 35736342700049)) (lf 55530505183301) (lf 57731139051561) (lf 3244381)) (node (lf 1384489) (lf 15906480325) (lf 811059) (lf 125353990062096))))) (node (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 31338833174537) (lf 6376005711) (lf 2023635)) (node (node (lf 9887797121270329483268) (lf 12214255651) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 91882494649641645491191824) (lf 14430150809) (lf 1024121)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 3959840795) (lf 123710025195735) (lf 3506473)) (node (node (lf 87046201075363972919787536) (lf 15033262176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 55531042021381) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 53331750395977) (lf 7852564565)) (node (node (lf 7674638247921714299016) (lf 15435874339) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 1008923978503880856) (lf 8121098305)) (node (node (lf 84626873552489231146975240) (lf 138551351017536) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953493677) (lf 15504023779) (lf 3408183)) (node (node (lf 303139) (lf 917611) (lf 303139) (lf 303139)) (lf 56630687883271) (lf 1007723) (lf 3178861))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (lf 1450157) (lf 6107586579) (lf 16712130743)) (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 34638307581975) (lf 68725718605909) (lf 3178765)) (node (node (lf 120409073901723) (lf 16643981379) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 57731273252903) (lf 3375433)) (node (lf 88255274378863047984037892) (lf 99135754491495030974873608) (lf 1957999) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 14832804037) (lf 1135045110511911098)) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (lf 35737953558581) (lf 139103322218653) (lf 3391773)) (node (node (lf 8191210140627843072142) (lf 125358553464916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115624206496) (lf 66528037642343) (lf 3490133)) (node (lf 88858040197222780681601030) (lf 1925327) (lf 111225344864161882050265136) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 10200834072) (lf 1204359) (lf 1204359)) (lf 31339370061833) (lf 7449862223) (lf 2056371)) (node (node (lf 43432789811215) (lf 1335363) (lf 43432789811215) (lf 43432789811215)) (lf 106114751766673) (lf 16711868617) (lf 991345)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 1532083) (lf 123710025097375) (lf 3309867)) (node (node (lf 106113677910169) (lf 138553498501216) (lf 106113677910169) (lf 106113677910169)) (lf 125907571875973) (lf 136904835915945) (lf 3342691))) (node (node (node (lf 10000343173) (lf 10201464856) (lf 10000343173) (lf 10000343173)) (lf 876603) (lf 62127843385361) (lf 991351)) (node (node (lf 1543675923) (lf 1335408) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 6241869851) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 14228676692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16980123821) (lf 57731139018789) (lf 3359035)) (node (node (lf 1351843) (lf 16912449643) (lf 1351843) (lf 1351843)) (lf 127008023109831) (lf 2056427) (lf 3408241))) (node (node (node (lf 13355901063) (lf 126454307012636) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 14430134419) (lf 2039929)) (node (node (lf 29139004497941) (lf 11275165736) (lf 29139004497941) (lf 29139004497941)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 3358995)) (node (node (lf 981886983818403986) (lf 116561655005256) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3539273)) (node (lf 125906229502117) (lf 13490512069) (lf 7449927759) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 52232641372183) (lf 139105067180253)) (node (node (lf 7822230220957885309060) (lf 15772057652) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737953558553) (lf 53332690034775) (lf 3211553)) (node (node (lf 18144022437905) (lf 136353669906516) (lf 18144022437905) (lf 18144022437905)) (lf 811075) (lf 66527500754985) (lf 3424599)) (node (lf 127005338443943) (lf 5436448837) (lf 958515) (lf 100065222246416)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 89464347826474012186542088) (lf 16040714439) (lf 1126035161941164210)) (node (node (lf 113810124972175) (lf 14227767331) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 15101239449) (lf 925761)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 12550824091) (lf 6510321697) (lf 3309875)) (node (node (lf 106113677893785) (lf 15301738596) (lf 106113677893785) (lf 106113677893785)) (lf 7822338331541218279556) (lf 128108474212521) (lf 3457381))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 123709085556881) (lf 974951)) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (lf 11363716797751741530148) (lf 104576584825608357357961242) (lf 3293443)) (node (node (lf 10268893321) (lf 15033983072) (lf 10268893321) (lf 10268893321)) (lf 16980025501) (lf 107598678076773038304034852) (lf 3547567)) (node (node (lf 1351717) (lf 138555109113976) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 62129722662957) (lf 3359091))) (node (node (node (lf 22541666164743) (lf 136349911810076) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 51132995510293) (lf 2056315)) (node (node (lf 46731190509573) (lf 138549740404776) (lf 46731190509573) (lf 46731190509573)) (lf 105015642742935) (lf 68725718556701) (lf 3277079)) (node (node (lf 10478164982626875768844) (lf 126457259802696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015911309471) (lf 9076870068535266394278) (lf 3260747)) (node (lf 8412526040113556504708) (lf 876635) (lf 131407344877774) (lf 3359103))) (node (node (node (lf 110511187370117) (lf 15771877406) (lf 110511187370117) (lf 110511187370117)) (lf 26941189333009) (lf 12618104419007622332438) (lf 1007711)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542185) (lf 53332690001951) (lf 3309861)) (node (node (lf 35736342732825) (lf 126458199326806) (lf 35736342732825) (lf 35736342732825)) (lf 1859779) (lf 62129454227497) (lf 3359067)) (node (lf 127005875298439) (lf 7315497029) (lf 1007699) (lf 116557896908816)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957412) (lf 1712209) (lf 8121131061)) (node (node (lf 82209907429028706310520840) (lf 15033172003) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3959873587) (lf 15101141145) (lf 8389533793)) (node (node (lf 7895918115861830975622) (lf 12885778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16980123835) (lf 1013431976714698912) (lf 3473717)) (node (node (lf 106113677861009) (lf 15772467302) (lf 106113677861009) (lf 106113677861009)) (lf 56630687899719) (lf 1117020816129196200) (lf 3408231))) (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 6107603027) (lf 7986798647)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 11363716797751741415444) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 50029859676187) (lf 1925187) (lf 50029859676187) (lf 50029859676187)) (lf 4362592311) (lf 1062977070778040484) (lf 3293509)) (node (lf 55528894308389) (lf 40136939708425) (lf 139104127590605) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 98966650126366) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 12544308434414017740820) (lf 1007707)) (node (node (lf 99516071190675) (lf 13087703092) (lf 99516071190675) (lf 99516071190675)) (lf 1107989974220161174) (lf 139103322218715) (lf 3473689)) (node (node (lf 52231030448159) (lf 136352864600136) (lf 52231030448159) (lf 52231030448159)) (lf 4362477601) (lf 62129454243941) (lf 3375445)) (node (lf 30239321546759) (lf 1794253) (lf 62129856946225) (lf 3506559))) (node (node (node (lf 7379454317793767399556) (lf 11274616867) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 62125695672361) (lf 14430036119) (lf 8255299679)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119897) (lf 52232909938719) (lf 3309863)) (node (node (lf 53328528744465) (lf 136353804124246) (lf 53328528744465) (lf 53328528744465)) (lf 55531042054213) (lf 66528037642313) (lf 3277149)) (node (lf 31338833174565) (lf 15906611405) (lf 679987) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8a4dcc39f08e1 0xb7a16dc2db0c12 0x10f423a42e3854a 0x26f63e787929377) (w 0x11ce23c85f108e5 0x4bc36c86c10ed6 0xae24dfc4f708f3 0xa6431589c181aa)) (q (w 0x27163ec876a9387 0x15c41e484730e8e 0x1f6439249c7873e 0xb344e5c6d91393) (w 0x273606a82990256 0x8c41a281db0595 0x1acc37a870d038e 0x1435586b10d5a))) (q (q (w 0x3fc09549cf8c76 0x274e4e286d893a3 0x2756287850907d9 0x275e2f985ff08e9) (w 0x276608282990599 0x1f5a4edc43d08b9 0x41423b47d78fb2 0x53a4eec43d0c82)) (q (w 0x1a124efc2ab0552 0x65443e49e18bea 0x8f24f1c98f124e 0x15221a7c34f06aa) (w 0x12844a949e58a46 0x127c4af49e78946 0x20924f4c9e7131a 0x20c44f5c81f093a)))) (q (q (q (w 0x1f3c37349ed93d2 0x1dac3ec875e8dcf 0x21ec0ca892493df 0x27842a449f1931a) (w 0x1c743e186e893c3 0x6840c7886e93e7 0x27de4f7845e93eb 0x27e621e861d08e2)) (q (w 0x1ede36087b70c01 0x1dc238ec7c30e39 0x27f63d089fb8f66 0x14d24ffc9c90e31) (w 0x1f3c3b04a018bf6 0x246a502c7851407 0x281e45e89250b2a 0xaf2504c2ed0575))) (q (q (w 0x50a505c15713e6 0x1d8a184c4b50612 0x118437484b58f86 0x281428c476382ae) (w 0x244c24f8918940b 0x27e631989f8941b 0x422507c1971069 0x12bc28c41098daa)) (q (w 0xa3411e44af8966 0x1b5639282ca8967 0xad2392c2991411 0x1d6215ac2bf0bde) (w 0x8c41ec870f0f06 0x282634589b6857f 0x62508c695105d 0x17b42314a1381c2))))) (q (q (q (q (w 0x1aec388445b88b6 0x1f3c3e044638462 0xaac16f47118e36 0x285e3e7871a942b) (w 0x286645989490031 0x1d9c50dc7870e41 0x287e22f82bb143b 0x28863cb87b30ec9)) (q (w 0xb6a511c53508be 0x17fc2304a2583da 0x1e1c3b34a27857a 0x28ae3158a1e9453) (w 0x6260cc818910dd 0x6660d781b10441 0x1e44516c7d90f39 0x12fe33284be945f))) (q (q (w 0x248a518c68f1315 0x1a5c4d94a338d1e 0x28de2ff845e946b 0x2572387c70f0461) (w 0x1a5c4694a398d2e 0x1c9a51ec8bd1477 0xa6438d82cd0d7a 0x18d430f872505da)) (q (w 0x216c4338018947f 0x444086801890b7 0x284e0738a1290cf 0x290638d87cf0e05) (w 0xae2521c4f508e1 0x1c6c15a4a458bfe 0x1f8a523c6bd036e 0x1ef43584a4980ce)))) (q (q (q (w 0x2936002870d1497 0x293e19183350479 0xf640028a4b0ea9 0x294632186549497) (w 0x1ef43aa4a538aa6 0x295e15282c094ab 0x1dac52cc6391485 0x1f3c3a44a5b8d82)) (q (w 0x16fc29f4a5d8ec2 0x298614c82ca94bf 0xc9619283390479 0x30219cc6bb0d71) (w 0x17ec29846b9854e 0x1d843c984590d77 0x92411e46bd8d7a 0xa9417182c106ae))) (q (q (w 0x29963c3877294c7 0xaa411e4a678e56 0x205c171881494d3 0x29b6332861694d7) (w 0x18ac26780d908b9 0x6fc2be853494df 0x246c1bf891294e3 0x29d6320847094e7)) (q (w 0x29de48185b31215 0x11ca53ac43d14e9 0x19044ec4a7994ce 0xb3a53dc2eb13b3) (w 0xa642398a7d94ce 0x3e44df4a7f81fe 0x2a063c3874c937f 0x1afc3714a838e0e)))))) (q (q (q (q (q (w 0xd3a542c1310dc7 0x2a1e0c58367065a 0x20f2544c37f08b1 0x12d43e84a8b81a2) (w 0x1acc3588004951b 0x1ace36086d48d63 0x290a360c6db0261 0x10f431c845d13de)) (q (w 0xaec2ff845c8dab 0x1a42be83c89487 0x23841bf88e8951f 0x240c1bf88fa9523) (w 0x7d453482de9527 0xc5430b4a958362 0x6c411e8a950552 0xa944774a9783ea))) (q (q (w 0x1c2635f87089533 0x8f2396c6bf0e59 0xa6415d4a9b83de 0x1c8a54ec0d505d6) (w 0xe044aa46bf8d7e 0x29341184a9f870e 0x2a8621583c4949b 0xf22386c70d0461)) (q (w 0x15f44cb4aa380d2 0x1d563aa83d8954b 0x8f2553c31b0479 0x1ec2190c3330642) (w 0x15d41e247b18f66 0x1f3c36d4aa986fe 0x26f43a4471b8e36 0x2ab634a895c9557)))) (q (q (q (w 0x2abe31580d50575 0x18ec07b83471399 0x2ac619b8854939b 0x1b7c559c7b30e95) (w 0x2a2e06a8a8a956b 0x117a55bc0bf0559 0x1943f54ab994ba 0x170429f4abb80d2)) (q (w 0x2afe50186da957b 0x1aae35686ab0009 0x1b7c356c7b30e09 0x27444e984769583) (w 0x2b0e21e864101fe 0x11da562c43d14b1 0x1afc5574ac794fa 0x117455f812a9593))) (q (q (w 0x69c0d58aae9597 0x23dc18088ba959b 0xbbc17888bc959f 0x150448d4acf959e) (w 0x26fa568c1b7037e 0x5141f649bf82e6 0xb442f982c8828b 0xb4634a88f08593)) (q (w 0x248a569c69512f9 0x1c6c15d4ad58d2a 0xa641674ad78262 0x2b6e3e586f495b3) (w 0x150253fc64114fd 0x154c32a4add872a 0x93c189833a95bf 0x1b8450d82b88677))))) (q (q (q (q (w 0x18ac26786d49437 0x2b8622886168dab 0x1c0236ac0d90da9 0x19045634ae38fb2) (w 0xc6418b8616958f 0xb4c53384768633 0xc9c55342d38c82 0x2a9e05e845094cf)) (q (w 0xae2572c1690a3d 0xbac53f4ae793fe 0x58c20c814494ff 0x5161b989d502ce) (w 0x10662a083fd0a7d 0x14ca4eac7d90f21 0x1e54574c2bb0bfa 0x1f4439b87c30e46))) (q (q (w 0x2b0409847238faa 0x1e5603485830432 0xeae1d783ab094d 0x160c3e8c0690431) (w 0x2bae344890e8fab 0x1532576c68911e1 0x1e643d1853503fe 0x148c313874d0f0e)) (q (w 0x15c454888e90792 0xd4c42f474d91c2 0x2bbe07880f905b6 0xa2c147830f0479) (w 0x2782187c36705ba 0x2bce2828af18b92 0xc3c19e835310be 0xf2c21787ed0346)))) (q (q (q (w 0x1e1c3a387dd0f46 0x1dbc3b987d90f86 0x23c457784770ed6 0x238c31e843d073e) (w 0x1a4245849511ca 0x236c47588e10ae2 0x191c17d888511de 0x2504553861695eb)) (q (w 0x2a9e2d783eb0b5a 0x2bde00a8011023d 0x122c24a8aa714ce 0xa94323835306a2) (w 0xbc0b480ac95f3 0x30c05b80e90252 0x295c1908247049a 0x2b60788123039e))) (q (q (w 0xd5c579caf310c5 0x8f257dc63d067a 0xd6457940ad815a 0x10bc3f88afb015a) (w 0xf2c539841f1246 0x1d1c3ee87a30792 0x1f643e187870db2 0x11dc3b5876f0ee6)) (q (w 0x245431e843d073e 0x3c42458495122e 0x244c490888d067a 0xe7c2828472815b) (w 0x2bee2fd854895e7 0x1a40564afd88ee 0x2be448e89130ae2 0x2bd415282e105ba))))))) (q (q (q (q (q (q (w 0x2bfe24e81230c8e 0x299a580c6891215 0x20fa581c3670516 0x135c4ed4b0581a2) (w 0x3a2584c0d1160f 0xcac4874b0b816e 0x274c0944b0d9602 0x2c4621783ca961f)) (q (w 0x2bfc46c8b0d159d 0x2bfe17882fb03fa 0x26dc589c6891365 0x117258bc32b162b) (w 0x10e40534b1989ae 0x2c6e249895e814f 0x2c7609e813f057d 0x107258fc689136d))) (q (q (w 0xfb41b3826504ce 0x138426e851b0a3a 0xf2c061841f08d2 0x1f6436c87470252) (w 0x2bcc4e3876b06f2 0x3e40348571073e 0x2c5220ec50502d6 0x23cc492832b060a)) (q (w 0x13761828aff05f6 0x299a270cabf0251 0x192c16e851b86a2 0x2494479890d054a) (w 0xb7257fc9ad1166 0x2c8e1528b2195f2 0x5bc05287ed0fe2 0x3b2052c12302d2)))) (q (q (q (w 0x2c9615280ed892a 0x18c48980a70fe1 0x1f6436c812900d2 0x125448a89bb0ed6) (w 0x141431c80f1014a 0x2be402480470186 0x1c0768b2505ba 0x11ac05b8121023e)) (q (w 0xa4a024c12302b6 0x296131835b046a 0x190c2c385270ab1 0x56424a80e8814f) (w 0x3b457c80a50092 0x47c0038b2505ba 0x48c0fe80b70242 0x1260ad846b0c86))) (q (q (w 0x29646d8a57159d 0x295c16082a70241 0xd341a8823c81db 0x2a2c3f6819d061e) (w 0x1d7c1e6845f085e 0x1a43b587d90e8e 0x10f44dd8a910c4e 0x23a447888e311c2)) (q (w 0x157407688ef11b2 0x29432a8495093a 0xbc417d812303fa 0x486078846b0c86) (w 0x5660048007023d 0x56457b824903a9 0x117c1968a8a846b 0x189c3b587d90ebe))))) (q (q (q (q (w 0x238c21e89bb1522 0x23a424a849d0527 0x3c417d80a501da 0x7f4091846b046a) (w 0x7f402482350242 0x56c57b80a705f6 0x141431c812308d6 0x1f3c36d81288093)) (q (w 0x217c59188628243 0x91c14a42a790c2 0x654187836704ce 0xa942ad88ef11b6) (w 0x190c16e81b30c26 0x1f3c3a483cc852b 0x2c243f78761085e 0x20fc145862700d2))) (q (q (w 0x23f447d8a93121e 0x1274195832914ce 0x6542bb8367092a 0x2b3c48489031216) (w 0x7f414a888911b2 0xa5605382f105f6 0x117c3f7ca5d0799 0x2c96193834e9647)) (q (w 0x222446c8acf1212 0x2c9e17882fb03fa 0xcd4594c689124d 0x236c4908923047a) (w 0xd4c1ab8359111a 0xa9c14ac295164e 0xbec17886430092 0xbec14a40498246)))) (q (q (q (w 0x18e42828292852b 0x1634137823d092a 0x236c57788e910be 0xaa42ac855b11de) (w 0xb840d98613054a 0xa4e053864305b6 0x5ac06884e108bd 0xa9c194883e854f)) (q (w 0x2a4c21e862700d2 0x125424e88fd11f6 0x2b3c481886101f2 0x12414a829311b2) (w 0x29c17882fb03fa 0xa4e24588fe8093 0xa561528b2105c1 0x245a590c48b11ca))) (q (q (w 0x48c5908b278916 0xbec17882930c86 0x137457f80491643 0x1376178830505f6) (w 0x4a257fc48b11c9 0x5ac06887b30dbe 0xca410a88490e0a 0x47c05b80ed036e)) (q (w 0x2cae078812310da 0x6541b3826114cd 0x76402682d71656 0x19542ae897b0362) (w 0x2544034849512c6 0x2cae2458647093a 0xb8c596c26914cd 0x122c4bd8b2b165f)))))) (q (q (q (q (q (w 0x2c9c595c6470362 0x2cc626e82fb15fe 0x14d41bf848312dd 0x85438187cf0f26) (w 0x148c2b2895f00d2 0x7444cc84890c42 0xb7c4d181171432 0x26dc0f9826903ea)) (q (w 0xb040db832b14ce 0xa944d681b103b2 0x2b6c3854b338c9a 0x90c1bf82310392) (w 0x55410a845b027a 0x1ba4383876102ae 0x1b6c3e187870f9e 0x15c409486dd0dc2))) (q (q (w 0x257a09ec16b00d2 0x21ec09e82438912 0xb7c4d180f10236 0x94c13481f509ae) (w 0x215c1958a67136e 0x6c07380e512de 0x26b44d581b103b2 0x30c32682a51162)) (q (w 0x2cba09ec8f31666 0x1b7632689ad0362 0x13456dc1171431 0x25fc479813d0dba) (w 0xc1417d8b31124a 0x6c4596413d89ba 0xc1417d88f3135a 0xd9c28289f08dbb)))) (q (q (q (w 0x1d843e7876d1376 0x135c4d1845d0c7a 0x9840fa862301a2 0xca453389b710ae) (w 0x6c4289843d0656 0xb7c0788925135a 0x10744af4b2d854a 0x47c225841d8926)) (q (w 0x48c289819513e2 0x24944a489ad08d6 0x9840fa89a306ce 0x25bc1948a6710ae) (w 0x6c416f804d165a 0x2cb61528925135a 0x25244d6841d10f5 0x6541b3441d90ae))) (q (q (w 0x7ec1308329083a 0x10764d181b103fa 0x299a597cae30ed5 0x6c420e8b3183e6) (w 0x6c4598441d935a 0x26ec4f7845c9663 0x3e428289ba9667 0x1f3c3b6836713e2)) (q (w 0x34426b845d0ec2 0xca44db88570c46 0x2cc40fd82610656 0x192c20e896f087a) (w 0x1b7459686070c5a 0x144c4d6892511e6 0x6c418282fb03fa 0x1fd220ec13d09ba))))) (q (q (q (q (w 0x20d2303c06900c6 0x18e44dd80d10a0a 0x253c57989688dbb 0x2c2236ec6dd10d6) (w 0x1b740944b098c46 0x1c143d986df0ee2 0x3b40db8607042a 0x68c078811f016e)) (q (w 0xb7c1948169032a 0x98413481f506ce 0xa9423581d90246 0x127424a86550aba) (w 0x2e422840ed8c8e 0x16bc1f589410c2e 0xa943238a5714ce 0xcac4d88a668173))) (q (q (w 0x299a4a0cb090dbb 0x1ecc3b2894110a6 0x76403482150e0a 0x2e40db83290aba) (w 0x19540fe81fb0aa2 0x11ac323849501da 0x256c53340b98362 0x6c4076849d0172)) (q (w 0x2e44b58a668173 0x2e624a81b101da 0x16bc1f585ad15c1 0x3c00981f314ce) (w 0x6c415284950172 0x1e8a05cc64708d6 0x3b63b9854f0f0e 0x217c07c8af30b92)))) (q (q (q (w 0x1c161cf863d06a6 0x188c42f80f9054d 0x150c47a819506f2 0x93c197883d06ce) (w 0x8f4124832d048e 0x1c1416f86130552 0x1a41cf874d11e2 0x127447188e1087a)) (q (w 0x76432a855d092a 0x13447786470362 0xbec0fb88eb0c7a 0x1d3657688f48e0b) (w 0xd3411e8941865e 0xcb441e4ae191de 0x189c21e82a7047a 0x238c034837f0626))) (q (q (w 0x1254470861711d2 0x19542c685510b0e 0x8f22a8c8ef0362 0x1542196c31d065a) (w 0x48c0ad811f017a 0x6c40fe81fb08d6 0xc7c3a6415b81e2 0x6541b38247047a)) (q (w 0x191c16f815b10be 0x2e40d888ef15c2 0xb544a08a9682b7 0x7ec0ad86130c2a) (w 0x191c0d881fd0e0a 0x56e17d80b911de 0x238c4dd8a8b161d 0x3e403184950a0a)))))))) (q (q (q (q (q (q (q (w 0x68c31e885f0fda 0x23ac0b4819d032a 0x98413481f506ce 0x56e05c82fb02b6) (w 0x29cc2a8c62708bd 0x17242a747059236 0x85459784769283 0x2474034839f01e2)) (q (w 0x9a40fa891305c6 0x195411e855d093a 0x6c40ec8323066a 0x2ca421e89210c8e) (w 0x2a5e17d815b11b6 0x7d43448a4f124d 0x11da596c9210362 0x3c4597c54f13fa))) (q (q (w 0x9a448982e3073e 0xc8c19a823d093a 0x248432381b103b2 0x24742e48b29066b) (w 0x236c54b820b165a 0x248c21e82fb02b6 0x2452105c63902b6 0x10740ad820b092a)) (q (w 0x236209ec4dd027a 0x2b3c17d820b961a 0x4f609e82f103fa 0x2caa14ac6470529) (w 0x2e609182950172 0x10761e58ab50251 0x13763a589fb08ed 0x82e17d82f10415)))) (q (q (q (w 0xb823a5c7cf0f3d 0x1762028c04f00a2 0x2aac1e44a97882e 0x2ad605c8b129557) (w 0x26ca586c5fb0a99 0x2ad41054b2b8ad6 0xcac4db4ab5860a 0xc1410580b9156a)) (q (w 0x2bfc0ad8af48173 0x2e4479820b093a 0xf2255ac30505f6 0xdfc21e84dd89ba) (w 0x125457788e911c6 0x19540ad855d0b0e 0x82c323839915fe 0xbec05c88f3027a))) (q (q (w 0x56e0348ab5060a 0x2b861a8888515c1 0x1634470863902b5 0x191c55a8aff0caa) (w 0xbec10580b911e6 0x29cc26e40b9860a 0x8f20adc3bb087a 0x8d4186824906b2)) (q (w 0x56c48a8a13014a 0xb74490888d0246 0x236c15282e101e2 0x2962358acf0c8e) (w 0x161c0adc5270aad 0x160c1da8417014a 0xdcc1cc83bb00d2 0xbec46d82a500a2))))) (q (q (q (q (w 0x2b3c18289250c8e 0x248c31c846b03fa 0xc14492849d1226 0x29618289251642) (w 0xc14492864715be 0x4f40fe80b9159e 0x122c24e83b88417 0xa94028820b06e6)) (q (w 0x249446d8acf0c8e 0xbec182813d0172 0x27bc23b40b983fa 0x10f431e839f13b6) (w 0x2e42508818827b 0xcac34488328417 0x1e1c3d1854c846b 0x20ba1dcc7730bfa))) (q (q (w 0xba440a8235846a 0x128426ec647102e 0x17242a44a138caa 0x36426b8a26956b) (w 0xd9c1a8832c944f 0x2bbe344882e95bf 0x135c17180f10279 0x30c419880b06a2)) (q (w 0x295c195832914ce 0x11c257ac82d1022 0x203428285c901da 0x147a076c63d06a6) (w 0x130427687e30346 0x1174238841f085e 0x1d1c3af87710796 0x1e743d087d90f66)))) (q (q (q (w 0x20541598941087a 0x6dc0ff820915ea 0x144c32789ed073e 0x208424588230c7a) (w 0xa3c11e41ff892a 0x1f8c0d1836704c2 0x1c04154821500ce 0x3c43ec82df05b6)) (q (w 0x17242a78b2f0f3a 0xe7c416881101da 0x68c18740ed8c7a 0x1d1c1e5842f0fc6) (w 0x3c423b876b0fb2 0x826416881105b6 0x1e1c3ee87a315e1 0x11c43b787730f86))) (q (q (w 0xcf41a9880d0a0a 0x81c104430f8c7a 0x18ac535420783b2 0x3b459781ff01e2) (w 0x20bc18785c9040e 0xe7c509855d0586 0x18f4289864f13da 0x20842458823087a)) (q (w 0x9940b340ed892a 0x29d41b384ed14ce 0x1ecc4068771032a 0x2cbc3d080f1020a) (w 0x18f441688110a9e 0x2bbc41941ff887a 0x8262e4882e840f 0x27b41cf855d03fe)))))) (q (q (q (q (q (w 0x125441085130c9e 0xee416941ff83c2 0x2032132c63d08ee 0xcf41328105164a) (w 0x784174881503fe 0xe7c21e80ed102e 0x12544f688231042 0x157432785130916)) (q (w 0x3b641688111426 0x7fe2ae82090a9d 0x22da076c4dd01d9 0x2a3433642098d12) (w 0x288429842d388c2 0xee63d987a0861f 0x1d8226ec4d70279 0x1a24457474b8e96))) (q (q (w 0x10f4548845e8edf 0x2b8c3ce47738776 0x2e425080ec8f3b 0x1a244d040ed8416) (w 0x1f0e25088288417 0x156a076c0b901da 0xf1c0ec85c70732 0x19c21782150bce)) (q (w 0xf1e344895c842b 0x171e4c0850510f9 0x26a23eec68912f9 0x1c7c5134a138d12) (w 0x1a244cb4a278eca 0x2a363d9879694d7 0xd3c571c26106cd 0x9ca578c32714ce)))) (q (q (q (w 0xd3c1458af5812a 0x2bc61938a6715e2 0x2bfe0ec83990ab1 0x17f4590c7210579) (w 0x1e5c3b38a710f0e 0x135c06c87b308b2 0x1e5e0df837f144e 0x8523d9c1f505b9)) (q (w 0x1ebc16e87e30c26 0x7d414587030e92 0x2b7c19687cf06c2 0x14dc4058793033a) (w 0x20b440885b30f2e 0x8561bf81bf0c4e 0x1d9c14b87871641 0xd440fa845f05ba))) (q (q (w 0xc7c405823d01b2 0x854419832f0662 0x209c31381bf06fe 0x15742c38821087a) (w 0x195424a89ed1046 0xba440b882f0916 0x20b440c8235102a 0x3b432184a11022)) (q (w 0x3b605c85130c9e 0x1efa10acb0d08ed 0x1a3c4174767938a 0x2e43cbc8310f27) (w 0x1a1c4d647af81da 0xd9c1308a670dba 0x15bc4ab4a278342 0x26b45334a718b0a))))) (q (q (q (q (w 0x242a590c269161b 0x1a1c36e4b258d1e 0x25f41cf895c9663 0x2cde2e4854a966b) (w 0x289c1348b311641 0xcac3438980944f 0x2ce62468b2192fe 0x2cee195868712e1)) (q (w 0x25ba598c3511661 0x125c59c843d1676 0x2cc41a88b0c9673 0x14d44ea876a961b) (w 0x148c1cf837f08ee 0x2754343896093ab 0xb743168b3b0c36 0x2cc616d80f1054a))) (q (q (w 0x269259dc6871335 0x1a1c4a64b3d8d0e 0x2cc459d81d110ce 0x6dc16d8a71167a) (w 0x188c4ea899894e3 0x28644db857103a2 0x29c44f6896f1346 0x434160832b036e)) (q (w 0x18b407881110266 0x144c58682dd05b6 0xa9459c849f092e 0x2a9c5334a71944e) (w 0x192c16e82e106a2 0x125c51382a514e2 0x1a1c4874a27891a 0x29c61958b1505e6)))) (q (q (q (w 0x289e2468b21144e 0xd9a586c42f0799 0xce40024b2184ce 0x55c0418b1c8673) (w 0xf32041c16d02aa 0x2b8c16e4b1d80ce 0x15ec4cb4b3186a2 0x7dc1704b398b02)) (q (w 0x2cf634789b49677 0xd740768123144d 0x146e28d8366944f 0x9d40d084a1135a) (w 0x1a1c4d84b3f944e 0x2d060d0851b0656 0x2d025a1c2850ff1 0x289e59f8a2704ea))) (q (q (w 0x289e51384a114e1 0xb021adc30d06b5 0x9b416e4a7183a2 0xb8c13482e0967f) (w 0x28d44924b41854a 0x2d1e3438926968b 0x1eca5a4c5230a95 0x192c1714b4b8c96)) (q (w 0xb8c5a0835a969b 0x92612482c086b7 0xf225a7c6971215 0x9ac0b34b519572) (w 0xb6a5a9c35905b6 0x28cc4924b5584c2 0x289e51384a116af 0xe7c5acc5230a99))))))) (q (q (q (q (q (q (w 0xc0c2508a3496b7 0x298c1ad4a27944e 0x18f45ad435b9682 0x1f8c142882e96b7) (w 0x146c5afc1a316bb 0x206440b882d04ea 0x289c3d7830505e6 0x126052804896c3)) (q (w 0x2cb448e85c90669 0x2472052c639087a 0x29416e8049015a 0x2cba024c647054a) (w 0x29631c85c9073e 0x83c49180491651 0x289c40c87af0422 0x245c24a8915093a))) (q (q (w 0x1265b089250916 0x14143d089fb1375 0xe7c406882103fe 0x208c24a89ed0c6e) (w 0x122c32a8829032a 0xa5432381f50a36 0x144c416883114ce 0x202414289b4815b)) (q (w 0x257406884dc83ff 0x1fd219ac62310aa 0x10f419a8285014a 0x268414287fe866b) (w 0x1fdc142896c89bb 0xcd45a1897c8a37 0x7d40ff84dd0a36 0xd9c55381a314ce)))) (q (q (q (w 0x122c24a849d15f2 0x2b458b82950c8e 0x84413a832b0652 0x2d8451387af040a) (w 0x12602480f1054a 0x249c056c6891245 0x24843238b41149e 0x7fe0248b61124a)) (q (w 0x5ac06880f909c1 0x25ec4b588771612 0x299c36e882d10a6 0xa143fe42058652) (w 0xd4c1024211932e 0x122c1718b41092a 0x1240ff8b170c8e 0x2d8451387af041e))) (q (q (w 0x7fe56788188093 0x81641882f11219 0xa560ca834f06cd 0x1d8407c816b0241) (w 0xa540688b0910c2 0xca4193890f107e 0x125447e89090656 0x8d4178829304ea)) (q (w 0x2d8402481ff040a 0x289c0fe87af041e 0x3c00380e88093 0x48602682dc81d3) (w 0xc040ffc697105d 0x1f8a024ca270092 0x18645834205885e 0xcac3b788b6841f))))) (q (q (q (q (w 0x204211ac049111a 0xc04149c8b30942 0x12602482350606 0xbf411ac68f11e1) (w 0x1a1c47a43038092 0xcbc18f823c866b 0xe7c2ad89a289c3 0x1f643a383cb0732)) (q (w 0x257c4dd842f0ed6 0xe203bc05300ee 0xf3404081b706f2 0x1c643a380a3057a) (w 0x10bc3b587d90d96 0x27a409989bb00ce 0x26cc403816d00ee 0xb5413a82670516))) (q (q (w 0x3641b382970c26 0x138442b83511662 0x26b428989b70662 0x3c417b89250342) (w 0x23cc315894910ce 0x21ec28286390092 0x2c6203bc303021e 0x28e315808181b2)) (q (w 0x5b621e89bb13de 0x1de1818b1300ed 0x26cc2ab856b1345 0xd9c30982d504ce) (w 0x99e2ae83511662 0x138442b816d136d 0x26b403b8267065a 0x23cc17b89250342)))) (q (q (q (w 0x141431c80f10092 0x1de181810f10f6 0x25ba0b6c5270aa9 0x1de1818077092e) (w 0x99e1a88b5506cd 0x1dc13384e11629 0xbdc49289ad0342 0x1de181804911e6)) (q (w 0x2c4216ac43d1665 0xa2c4d9880700ce 0x215c04089b68c33 0x1d7c30c832d09c2) (w 0xd9c3b587d90e8e 0x26b407882d908ee 0x268c1cf85710c5a 0x20621e862b0c96))) (q (q (w 0x76416cc35305b5 0x19e4282854f10f6 0x1f3c3b6879f08e2 0x215c4db80a30ec2) (w 0xe7c4d6832d09c2 0x18b40408267087a 0x25bc32589a30ae2 0x144c03b849713d2)) (q (w 0x23cc17b89250342 0x25fa03bc3030092 0x12841818077091a 0x20639b86ec80ef) (w 0xc0e47982f311b1 0xc0c17e82e91219 0x1de02480770942 0xc0e40a830511e5)))))) (q (q (q (q (q (w 0xc0c17e82fb1061 0x1fb414288f08607 0xc0446d80b90346 0x2b841b346198092) (w 0x2e413a82f111b2 0x1dc40a830111b6 0x1dc40a86190092 0x2d7c07640b98092)) (q (w 0x12418182f71032 0x186603b80b905f6 0xd9c1a884e1040d 0x3b413a882d0c32) (w 0xbdc40c82e9102e 0x1dc17d80490606 0xbec14940778172 0x12403b888505fa))) (q (q (w 0xf6452a873a8093 0x1a9c4da40778716 0x16044ae40b98d3a 0x182c2a140ed8b0a) (w 0xdfc4cd42078cea 0x6cc156429392c2 0x18662d78666855b 0xeda2ebc5ab0bad)) (q (w 0xdcc1da43b786e6 0x11461ba8450876b 0x7e21cbc371072d 0x6c40fd41f98362) (w 0x17662d585d883f7 0x17122e1c5a90b85 0x6bc0ea45c58b52 0x74e0d781d283ab)))) (q (q (q (w 0xb8a0ebc1af03ad 0xc5c55b46678c8e 0x19e63238654862f 0x2a5a19dc6710675) (w 0x16842de469d8b56 0x16ee2d085ba8b7b 0x7aa0f3c1a903cd 0x6a40f441eb8352)) (q (w 0xa8e0d582a283d3 0xea21c5c3690715 0xda41c443a986d6 0x174e2d185d28713) (w 0x71a292c5a50a49 0x69c0e441c7834e 0x1b2e17589c28393 0x2a72376c61f0e49))) (q (q (w 0x158c5ad47258c56 0x1dae31e89b88ec3 0x2c623d0c0f915e5 0xbac4e647af8c46) (w 0x25263258a9490cf 0x512391c6290e45 0x18f45974145831a 0x26e631b89e0831b)) (q (w 0x2bc2052c5690149 0x2d0453149c38326 0x275631e89d4939b 0x124e7c1a7139d) (w 0x1abc00246b78d6e 0x1635a80048d5f 0x2d235ac6cf0169 0x1c2c11840b58da2))))) (q (q (q (q (w 0x1b3e38a82a28463 0xc2a151c7170545 0x1d441ec430b8e5e 0x1c2e3a983d88da3) (w 0xf6238ac75707b1 0x1d6c1ec47178eb2 0x1cbe3bb84b687b3 0x149225bc779096d)) (q (w 0x1e3c29247518f16 0x14963c685248ea7 0x18023abc7b90c01 0x1f6435a46018f76) (w 0xc2e3ec830a8d6b 0x1d5a397c7d90e5d 0x1e1c37047578f9e 0x1bae39b86ea8dc3))) (q (q (w 0x2d2366c7370d99 0x1f2c11840b58e6e 0x1b463e586d08463 0x1c2a357c7cd0d5d) (w 0x1ef4361470b8f9a 0x1bf63de86fc8d87 0x1d0a39bc7bd0e75 0x1ef43a8473b8f7a)) (q (w 0x1cf63d5873c8e87 0x1c52002c7ab0009 0x1e0c39f47158f56 0x1ade3c186b68e7f) (w 0x1b2238bc7830e2d 0x1cd437c46c98e6a 0x1b1639a86c48df3 0x62379c7350de5)))) (q (q (q (w 0xdd400c43e387c6 0xdc61b8801886eb 0x621b9c3730031 0xf7400c437786ee) (w 0xfa61f4801887bb 0x6239ac8c10031 0x24ac00c47519276 0x1d6e49780188eb3)) (q (w 0x623bbc94d0031 0x24cc00c4779928a 0x1e1e40e80188f07 0x623c5c9370031) (w 0x1fcc00c478d91be 0x5e00b83ec8033 0xfb23c7c89107d9 0x4c1f6400d801a))) (q (q (w 0xfb6455878e8027 0xdda18bc1b3062d 0x6b43a94377836a 0x14960d685248ea7) (w 0x1cd23a1c1ad0e85 0x22943a847359102 0x1d6644a87588ea3 0x1dda3adc8990eb5)) (q (w 0x22bc3bc4777916e 0x1e0e44e87828ef3 0x1e2a3c3c8110f0d 0x22143c6478b9142) (w 0x663f480188f1b 0x27523c7c94905b5 0x6fc57447ab8ac6 0x1eee0df85368f73))))))))) (q (q (q (q (q (q (q (q (w 0x1ef62c2857b12a9 0x1f2e14e829b1499 0x1f3615a82b9037a 0xb04124803103a9) (w 0x4c00b8a188f9f 0x15623ecc9ad001a 0x1fce0f887e98c96 0x170a40ec72d0599)) (q (w 0xbb44ec45c3849e 0x1c4415c4891868e 0x9041fb82be8e23 0x22ae29985350b42) (w 0x2306470839f11d5 0x11cc22283a10d61 0x172447548df88ea 0x15cc485492b91e2))) (q (q (w 0x15fc4aa492f9206 0x18cc4dd49338ae6 0x170e2e18674926f 0x24ee30d861f11d1) (w 0x1ad614e813b0d69 0x17d438f8a8d0a65 0x25261a88366928b 0xe224a6c4e10516)) (q (w 0x10fc52549d58e72 0x34422d49e18882 0x4c455f845a93d3 0x289e26780d113f7) (w 0x285c5018a370571 0x7740f18a4c946f 0xa3c145823c949b 0x295607986b0851f)))) (q (q (q (w 0x201a531c1e11691 0x2a5645989ad051e 0x42e08580050dad 0x1b5e38b87a90b79) (w 0x3cc3d4c2a10599 0x2a5e1a982de81e7 0x19341528a9d8236 0x1a41bf83cc954f)) (q (w 0x2b860ef82ce956f 0x2952574c5231569 0x1a40974a5581f6 0x2b6e08e8ada95e3) (w 0x2bce1b6836908b1 0x168436887a70b75 0xa1c118871295f3 0x16ee12085ba850f))) (q (q (w 0x14ca389c35915e9 0x17f42a64af58b4a 0x16e41c286bc960f 0x2c5e021854c8b73) (w 0x2c6612c82551691 0x2ca602f80d30261 0x19442998a8d0f89 0x1f1630d86310a46)) (q (w 0x117422d838513c1 0x103c2a44af395e6 0xcac1948858881f 0x2c5e0208b16965b) (w 0x14c2597c6e30f91 0x1a410b4b338a46 0xfd41fd85369687 0x31c06284da96ab))))) (q (q (q (q (w 0x1d5438a86b10efe 0x136e1fd8530818b 0x2d625adc44908d1 0x16c433a4b598c62) (w 0x2d8603483ca96bf 0xdc257ac5a115e9 0x7d41724b63806e 0x9e013821696cb)) (q (w 0x3400b80130ea1 0x2b06560821a8ea3 0x22dc36e4b678262 0x6bc5b146dd8656) (w 0xfbc1f986bc96c7 0x16842d2853087df 0x34009878287e7 0x153235ec97b002e))) (q (q (w 0x10fc22c4b6983c6 0x2db631f8a6296d7 0x2dbe36f8ab30799 0x289a5b8c1e1042d) (w 0x10342a64a2786fe 0x18fc291856514c6 0x1a444d94a6383c2 0x1cb43d24b738d2a)) (q (w 0x4bc4e582c896eb 0x13e427887549397 0x13e6359870089e3 0x2a92359c9bd07e5) (w 0x1a6456a4aa58b06 0x2c0c1378a6696ef 0x25b24e1c1931386 0x2dcc2428b798d2a)))) (q (q (q (w 0x2df634589b496f7 0x1a544cb4b7f8d2a 0x265c51388549703 0x1a45bd83290d2a) (w 0x1462513cb77155a 0x60456a4b7b8f0a 0x21a44e187f49707 0x20e25c2c89512b6)) (q (w 0x1a5443c48398652 0x270c4024b8782e6 0x2e1c34a8b899352 0x5e40bf8b831072) (w 0x3841b94a27944e 0x155413681f89707 0x123c51341f98ab2 0xd643d94a2796e6))) (q (q (w 0x289e5138ad28f67 0x1eba5c3c4130bb1 0x7941674b8b81a2 0x10242028548971b) (w 0x2e3e0f682dc8813 0x232228c0bd08a1 0xb605480ab005a 0x236195868911ad)) (q (w 0x2354055c68f11a5 0x43c13384e09723 0x2e562508b909727 0xb4a59dc64b1675) (w 0x19b2169c5f50bf6 0x28a43e984610bee 0x11862988799151a 0x231a2fac3291075)))))) (q (q (q (q (q (w 0x1a2446947d38916 0xf225ccc8d7172f 0x234a5cdc39f06fe 0x2e544648b9d8d2a) (w 0x232c2b988d2972b 0x172c1ce8548973f 0x1aac39c838a8b97 0xb0412481d49743)) (q (w 0x2e8e34a88c883ab 0x26ea5d2c57f11a5 0xacc29a4ba7938a 0x294c2ab42b388be) (w 0x26f41594a538aaa 0x2a22159c6271406 0x149c29e4a898c4e 0x9bc59f4ba98b0e))) (q (q (w 0x2eae31e89ba967f 0xa9432381210ccd 0x27a61bf89e88243 0xc7618e828f150d) (w 0x190c2c3852714a5 0x2eb62c38654950f 0x3f419c4baf8c86 0x1d541ec88df01ea)) (q (w 0x11cc4fe85489763 0xf2c09284729767 0x19d25daca8114ca 0x27f42a64bb78c1e) (w 0x2eee31c82d49773 0x158c5dec37f1445 0x2c325dfc6270a46 0x28b457e4bc180ca)))) (q (q (q (w 0x2344694afd938a 0x2e9e2828ba6811b 0x161c465837f1645 0x1d1c1e54b23919a) (w 0x220446884e09787 0x22e417588bb06a2 0x235c5ca8813011a 0xc3c22f4bc5972e)) (q (w 0xf240928476978f 0x1d7c3b289c51566 0x25025e4c43d08be 0x11dc07882db03b2) (w 0x250631e89c5145a 0x2532588c0651621 0x25045e1494d8346 0x1942178b23073e))) (q (q (w 0x157421e894d0fd6 0x195446188c711a6 0x2e5c46b849d0916 0x231431580d5178a) (w 0x235445d8647092a 0x23445c82ff05d6 0x2e54409888111a2 0x23651e8b9d1192)) (q (w 0x117a4a0c43d0149 0xdfc22d46bb8d76 0x12ac258845c9647 0x6a40d582ca8963) (w 0x2e5e07f8476972b 0x185a5e2c9f708ed 0x33c0954bcb8a4e 0x2f3e20f851e979b))))) (q (q (q (q (w 0x116a5e8c55d0ca9 0x250a5e9c0d1099e 0x2e5a5eac3c50856 0x2f5e320836d06d6) (w 0x1b2a5ecca1d0571 0x2f763b48bdb8d7e 0x1d1a5efc0d90571 0x92c0e94a5b94b6)) (q (w 0x2f8634789428497 0x1e6a40ec81d0ee9 0x3445614be38d7e 0x1edc38c82b897cb) (w 0x3dc17582cc97cf 0x1a344a54be98532 0x22fe55188be97d7 0x27da5f4c34717d1))) (q (q (w 0x24c44968bd701aa 0xda41b6848b092a 0xda41b58aa097db 0x2fbe19b88429543) (w 0x250a5f8c6450ca9 0xe5c2a04bf38ad2 0x117c0688bee97eb 0xda41b68bed11ba)) (q (w 0x2f5c3b68a031296 0x2fb649a84a11036 0xdb431580d508bd 0x163432a4bef86d2) (w 0x2ad62b48ab497ef 0x14f25fcc065025d 0xdac52c438d871a 0xdac5ea4bfb86da)))) (q (q (q (w 0x1dc45598bf306d2 0x88a5eac92917f6 0x1614328407180e2 0x2fee14b861697e7) (w 0x52a5fecbe1128d 0xa643ab43118622 0x300614c82b897ff 0x2374421c3291085)) (q (w 0xdb422f8bef01a2 0x194246ec92d06d2 0x300e31a82f30af6 0x1502602c61d0ca1) (w 0x141c25f4c078a4e 0x302e5ec845e9813 0x2442574c55f15d1 0x252c31188dd17d6))) (q (q (w 0xdb45cb876d1406 0x122c498864106d6 0x24b4250881b11f2 0x23765f08947092a) (w 0xdac3218ab51279 0x165445f4ab586de 0x250c55a86550aba 0x19a45f686271272)) (q (w 0x1dc455983b911ba 0x206c4948641172e 0x128424e8931125a 0x2f844a3848b092a) (w 0xda41b6836b0a26 0x1a5449a48bf91f2 0x4b245fc943117e 0x92c29e48dd957e))))))) (q (q (q (q (q (q (w 0x1942125c6110a82 0x192c5d646118f82 0xb9247ccbfd117e 0x2f54498492d8c9a) (w 0x128424884a3126a 0x23e449e8be1128e 0x15d452d8aa091f3 0x24e649c836d06d6)) (q (w 0x23e449c84a31251 0x23e4352894691f3 0x14c42608b5e91f3 0x24f615887569273) (w 0x144247cc8f91285 0x12444a344b98972 0x144647c89310d22 0x2ff428884a11269))) (q (q (w 0x23e60e68a568a23 0x25c2421c0d11085 0x26da52dc9150d42 0x2a864d989250d42) (w 0xb3a55ac0d513a1 0xe945624b5f93ae 0x12ce14484b2958b 0xf225eac64b05b9)) (q (w 0x2f863b0839f0402 0x21025f5c03703a5 0x9740f34bed866e 0x1fca5fec5490a9a) (w 0x15a42e54c0d8a4e 0x17bc2f482cc8b97 0x33406d83388bd3 0x4c00b8786981f)))) (q (q (q (w 0x1ae23c3c82d001a 0x3022070c44b01c2 0x268235cc4df089a 0x1942604c56d0afe) (w 0xb32608c2ff0c3e 0x272407f864113ae 0x5ac5e64c13938a 0x1f2e3e582b8982b)) (q (w 0x11da606c58b1819 0x1cb44e282cf008a 0x305e08387c90f7e 0x4143958a651375) (w 0x194260cc64113b2 0x1eaa60dc12b165e 0x27f423947ab887a 0x22b260ec39f0ec2))) (q (q (w 0x1a5c4564c1f8d12 0x308e0718a709843 0x222a610cc211115 0x222e456832b0d2e) (w 0x222e4458c1f1169 0x3096034839f137d 0x15325c7c351171d 0x6b40d4863d073e)) (q (w 0x30a61bf8534984f 0x22b2615c1ad034e 0x1942616c8b10d1e 0x2cbc0984c2f8c5e) (w 0x56e0fa815a965f 0x30c62a585c91159 0x152a619c0630261 0x6a46184c358772))))) (q (q (q (q (w 0xb3a618c55d035a 0x125444b4c3781fe 0x30ee24d88969873 0x2e5a1fec3fd072d) (w 0x2cda61ec7570eda 0x150259bc1ad0352 0x5d409843cf879e 0x69c0d48b42987f)) (q (w 0x163c43f82fb1687 0x222c4418c27114e 0x6a41758c369883 0x30de44588830356) (w 0x1942517ca2f1855 0x27fc61b4c4385da 0x222c44181a70e4a 0x4e403c84a493ff))) (q (q (w 0x30de6208892894b 0x31064498c2b1145 0x36441bc331106d 0xdfc3cc8a2908be) (w 0x222c441862b1856 0x2e543408a749857 0x1e8c396875714ca 0x309c17487a50f3e)) (q (w 0x1654453887f073e 0x6ac61588a30b0e 0x220c315855d035a 0x22d421e8c2d1116) (w 0x1afc15b41ad983e 0xba40d381ab172b 0x30c2615c88b1106 0x21fc4538c2b0f4a)))) (q (q (q (w 0x6b444985990b1a 0x30b444588830c56 0xe7c36a8836835b 0x1284251889f1126) (w 0x6b432a8643114e 0x22d4616888b1106 0x6b64ff880f183e 0x228c4498a2f184d)) (q (w 0x163c2ca8599114e 0x222c441862b0aba 0x308241bc6470caa 0x1a5445641ad835a) (w 0x12742ae8c36916b 0x1c7c51686ad0caa 0x1244078acd0e32 0x21fc45a889f0942))) (q (q (w 0x6b44438647106e 0x6b64458883185a 0xe7c53f48379872 0x229c449880f09ea) (w 0x190c24c849b110e 0x220c0d486550c8e 0x227c0d688971116 0x1afc3d24837906e)) (q (w 0x22d60d68c3a910f 0x18a43b08b950f49 0x163c44988a3114e 0x6ac0d485990b2a) (w 0x20dc4458883034e 0x228c31482b693ff 0x28b461388a70b0e 0x2d0c3818701142e)))))) (q (q (q (q (q (w 0x27fc43f84991126 0x222c44181a70356 0x20dc2ae81ad112e 0x2ed20d3c8b5101e) (w 0xe7c3b087a309ea 0x22b4453889f0856 0x163c24a88931146 0xbec43f85990b2a)) (q (w 0x6a445a880f034e 0x6b444b888b1106 0x1d5a0d3c8370aba 0x69c61641a98cbe) (w 0x56e325815a834f 0x226a0d3c639034d 0x2b320d5c1a717e2 0x6b6445888305f6))) (q (q (w 0x10ae0d384851135 0x20de0d384911135 0x15742ca85991881 0x220c21588970c56) (w 0x2a340d5889f9116 0x160c5a148b58e3e 0x123c407889305f6 0x226c44588830922)) (q (w 0x1c7c35688ad034e 0x2cda0d3c8b510fe 0x28a41bf845f0be2 0x228c44988a7145a) (w 0x16642c787910f32 0x6b443f889f0b2a 0x157441b880f01aa 0x10ac44b862b115a)))) (q (q (q (w 0x6ac0d3888b1106 0x69c34788b0834f 0xdc1cb41a7915a 0x6ae3178c10806f) (w 0x14920d6c5111035 0xdbc3a1442b86de 0xdbe1b787528a23 0x6b2292cbd70359)) (q (w 0x15845ac45f197de 0x1d4e3218a528e87 0x30123d9c64b0f65 0x186c601480f8c66) (w 0x206e3218bca8c37 0x1eea35ac0c90d69 0x15843e247bb8c52 0x20de3208b968f8b))) (q (q (w 0x28da43fc2eb1569 0x15f455b48838c56 0x1b5e2d086d69117 0xfba2dcc6230b71) (w 0x17ac16943ef8c4e 0x224e4578b8885a7 0x305a44bc63d15f9 0x18a43dc489b8c82)) (q (w 0x227e3208b5e8f73 0x1f603e800700fd 0x1fe075800901dd 0x2ba2075c56516d9) (w 0x189c3d540ef8c6e 0x16e626985b88f57 0x28621f7c3f107dd 0xf62451c8d500e6))))) (q (q (q (q (w 0x207a261c4c30996 0x117a453c6071492 0x220c3e048ad927a 0x1c42458cc1105fe) (w 0x1c4630f8c1105fe 0x84a45ac2991729 0x159458c825f09f2 0x97e07581e10c7e)) (q (w 0xa458b80af0d6d 0x272415d8535059e 0x1c0c3808a17137a 0xb0c45f82990c52) (w 0x15940df863f0a46 0x180227cc1a703c2 0x1adc1c4865b0882 0xefc1fb85df0b76))) (q (q (w 0x14d429988ab0046 0x84c01f88b50f36 0x1cfc3d384f9042e 0x22fc314870f0462) (w 0x15942a68a630586 0x97c291863f03c2 0x3ac2d181bf0532 0x111c3004231834e)) (q (w 0x2784300425f8cc6 0x2be439b865d0712 0xe260d383f70eaa 0x1804355843f13a9) (w 0x8c41c4866304be 0xefc1fb85df0482 0x22d43cd85350a66 0x298c16188bf0c52)))) (q (q (q (w 0xfc10980eb0b46 0x7842b2854d042e 0x84e0d385230c7e 0x2e82118c36f0f6d) (w 0x287415a4241834e 0x97e33a84c108ba 0xe264e489c5113d 0xe7c09689d3106d)) (q (w 0x11da223c0ff00d2 0x18f41cf844501ea 0xaec5f1853489f3 0x274c4dd45bb8c52) (w 0xe7c2a445df8256 0x4b2331c5230cbb 0x227e17a873781fe 0x22d634786871369))) (q (q (w 0x79a3a8c9950ea1 0xe9452549d5807a 0x69c5d5847101ea 0x18f41cf847693ff) (w 0xdf42da8530945f 0x2e0a2dac5fb0bda 0xa8416740e781ce 0x1b4c06e4a378202)) (q (w 0xf2a06ec1a70d56 0x1b4e1cd8a75080e 0x1efa11fc23f0391 0xbcc07f861b0712) (w 0x24dc3b3880e9493 0x1a1c35289b48ecf 0x265c2bc895c8d4b 0x18d447f49339266)))))))) (q (q (q (q (q (q (q (w 0x19044bf4a4b8c66 0x2572525ca4b121a 0x62218c431085a 0x200c009800d002e) (w 0x1ee64de87b88033 0x30443e487c10d7e 0xafa401c2fd01aa 0x14d429983f70b6e)) (q (w 0x1d141d443f7834e 0x13f428082be94a7 0xa6c4e04a63834e 0x170c2e086749383) (w 0x3e40b8812e94ff 0x20e0d38082956b 0x29323e6c1a70f99 0x69c4554a4d834e))) (q (q (w 0x1aae0d386aa9157 0x1aba002c1a70009 0x69c4f046af834e 0xce60d3833893c3) (w 0x1ada358c1a70d61 0x69c38746b7834e 0x118e0d384628e1f 0x237a386c1a70e19)) (q (w 0x69c57948df834e 0x42e0d3810a956f 0xa1a15fc1a7057d 0x69c0624287834e) (w 0x29560d38a54818b 0x1f2a566c1a71761 0x69c60747cb834e 0x20c4243897e834f)))) (q (q (q (w 0x121424d8822890f 0x16544c84487890e 0x12444104ae98b1e 0x126c4b64af392c6) (w 0x1bfc0f44afd905e 0xbdc0464b198d6e 0x1adc37f81e685ef 0x15320f3c0af162e)) (q (w 0x121c5794b378746 0x2cd44d044878c9e 0x1e7a579c58f0b32 0x148c331837f0566) (w 0x148c5de42b38c7a 0x190407f85de9687 0x2d7e34c898a96b3 0x4c3c54b6d8d2e))) (q (q (w 0x2e0e4c48017001a 0xf125c4c33907b1 0xbf45f94b958736 0x2e860df82ba972f) (w 0x87a5d8c6351885 0x207a018c2230062 0x219a102c82f040a 0x21144a78bb582d6)) (q (w 0x2ef647d88e110d2 0x2f2e0b781751069 0x1c425ebc3030119 0x33c4234bef8c5e) (w 0x6c454d4bf181aa 0x2aae55585309537 0x18bc280839b08e1 0xe840d3836e97e7))))) (q (q (q (q (w 0x1abc0844c03873e 0x5c407c85de8213 0x13cc277875482e3 0xb7c0f68a6889df) (w 0x22a534c64705b6 0x18ac5ef425184a2 0x1a9c34d8926980b 0x303e1bd8b888d37)) (q (w 0x190417580ff0599 0x3e423a4c178532 0xd4c43b86390a0a 0x1cb44e28c171212) (w 0x21de19e87690ebe 0x1f0435f8a031485 0x290e0df8c2f0f92 0x86a01bc0370a7d))) (q (q (w 0x26a2541c3cd1506 0x6fc10d4c1f8d1e 0x1d5439d83a89843 0x135c2d98460984f) (w 0x1a3c4d644618c56 0x30b60f08a609857 0xe325c1c6951705 0x26c21c6c5ad0b52)) (q (w 0x5bc0974c319426 0x30e606a812c986f 0x26a261dc6e30259 0x17f432e4c2b9856) (w 0x1d7c35f8a2d0572 0x10f406c845d0ed2 0x12744b5895b0c56 0x16a433a84c109c6)))) (q (q (q (w 0xf845c14c418b5e 0x3102621c3eb07ce 0x18dc2b58c430092 0x13aa620c8530b92) (w 0x310435e848b090a 0xcc4195867511de 0xf842d78a131362 0x23442d483eb07ce)) (q (w 0x2922509cc2b1352 0xa6415b4a4983c2 0x31060df8703142e 0x305211cc2390db9) (w 0x310e39086dd8dc2 0x13aa622c4e312d5 0xfac1f08c478942 0xcc42d785a90cea))) (q (q (w 0x31264d88c1f135a 0xf8462484e31705 0x19d44d483eb07ce 0x31264d885af0b52) (w 0x256c24e838d09d5 0x15742af8569132a 0x13aa1c6c3eb07c2 0xfac1f0849d0932)) (q (w 0x276c52e83ca9897 0x18ac245897b073e 0xfac1f0896b09d6 0x12545c14c4d8982) (w 0x256c2178065189a 0xfac1f383e11896 0x1e1c1c68853019e 0x8e419888ef1892)))))) (q (q (q (q (q (w 0x26c460f89ad0cea 0xa4400c85a90b5e 0x26a41f083eb07ce 0x664d486891426) (w 0x7640df8a9917a9 0x2e0a509c2190436 0xf841f589a90092 0x2a662c788d107ce)) (q (w 0xad2624c019133e 0x6fc4298c4d819e 0x26c411c88ef0662 0x284c3818a170d12) (w 0x15741b082751892 0xfac2c387511352 0x234403483e707c2 0x256c00c899f0b1e))) (q (q (w 0x86c52082b686c3 0x23bc31481bf0532 0x242417886890472 0x1d44468806906c2) (w 0x15742c3858f1352 0xfac1f383e104ea 0x1d4c4ad8019133e 0x644cf85ad0b56)) (q (w 0xd842c6875286c3 0x644cf85ad0b56 0xf9c1f587871856 0x3fc1c4401987c2) (w 0xf9e07f847286c3 0x20da2d5c33914a5 0x26223a9c2cf0bfe 0x284e4d486950942)))) (q (q (q (w 0x6600c8c1f135a 0x26b629f8beb0a79 0x11d2520cc451311 0x1240464a538202) (w 0x132426a875497d7 0x294260fc6b101ba 0xa9416e4c458b1e 0x1d0c23782c89893)) (q (w 0x248434b89a8989f 0x293200cc01918a3 0x13c2629c29b053a 0x41c10a4c558d62) (w 0x313c5244215874e 0x28b43e4872d03c2 0x17743314a498f7e 0x1a410d4c4f9552))) (q (q (w 0x1f4618087d098af 0x2902490c6971241 0x1c6409586cb02f2 0x172407f88970db2) (w 0x256c1c6897b073e 0x312c4cf8645019e 0x23bc528865510a6 0x26c411c86750662)) (q (w 0x1a242d489a90b5e 0x24844d48a13105a 0x19e4484438d9352 0x191c484438d871a) (w 0x8e4477865505d6 0xe7c5e4438d871a 0x1a241c6490986fe 0x24844d48a13105a))))) (q (q (q (q (w 0x1adc37f438d9352 0x126c416492197fa 0x364067896b1427 0xf8424d8c469483) (w 0x12544c44c4787d6 0x27a4098896b02f2 0x28a4623882d00d2 0x290415a87210dc2)) (q (w 0x23444ca895b037e 0xe342c785870b1a 0x248262cc8530982 0x164030806901fe) (w 0x1b8427c81310256 0x1c6439089c5145a 0x18f41cf82970572 0x1214232897b0c2e))) (q (q (w 0x16bc289817909d6 0x24fc2d683eb07c2 0x214c520838d0aba 0x311c4168c4b12b6) (w 0x31644cf85230c52 0x10f443b89e888cb 0x14744b5897b06ce 0x11944c484950916)) (q (w 0x23bc42984c10032 0x20b4625895b0656 0x16a433a8331188e 0x6dc15a44658b5e) (w 0x1b6c5238542927f 0x5e4275813108ce 0x16a41f583e10a26 0x276a233c8530b5a)))) (q (q (q (w 0xd9c21e862b10ee 0x122c28e896b12f6 0x1a42338989092a 0x11944ca859511a2) (w 0x312c623895b105a 0x13041c680191482 0x214c2d785a90cea 0x6619588ef0662)) (q (w 0xe32232c6951351 0x6661880190ca6 0x2502233c39f01dd 0xe322d6c1e101fe) (w 0x284a329c0191532 0xcc447784eb05f6 0x16bc4d882390cea 0x23442d483eb07c2))) (q (q (w 0x10f415943e197d6 0x138c4bd896b0b92 0x8e433a88ef0922 0x15742d485af1362) (w 0x26a4329899f0032 0x16644ad8595132a 0x1a242328989071a 0x18f448442b39352)) (q (w 0x18a44bd896b019e 0x23bc24584e310a6 0x26c411c86750662 0x642ae85a90b5e) (w 0x16544ca8653133e 0x26241c6859912b6 0x1a24159882d08ca 0x641f082399352))))))) (q (q (q (q (q (q (w 0x8e45f589890d3e 0x86a00cc9a90032 0x646284239836e 0xace52a870c8033) (w 0xf9a019c03303a5 0x14c111438d89ea 0xdfc44143e183b2 0x131c5b543e781aa)) (q (w 0x9ec10d43eb86fe 0x31c096427b8376 0xe1c29a446581ea 0xe9c3a145a98382) (w 0x14043aa45af83c6 0xf62329c6b109fa 0x35445847438a02 0x6600c8c2a905b))) (q (q (w 0x214e07a80fd0671 0x3fc01f803d0ea5 0x147c21c84a8807b 0x21de1a983668ea7) (w 0xad43e6c1b90f99 0x1f3e3e781389163 0x4b2468c37f1401 0x862477c05701fa)) (q (w 0x24261d4803f008a 0x214c19c83a708ed 0x12c13581fa92b7 0xc1e183872e92d7) (w 0x136e1c284db08b1 0x169c11786cf0f6d 0x2bd41008b48845f 0xe9420746cf8b46)))) (q (q (q (w 0x5f4036440f93fe 0x8bc207875480db 0x271421e80050d62 0x1dfc26c417d945a) (w 0x214c3a1440f8e2a 0x25ee0348b9a8e5f 0x312117c5a5045d 0xe841f783f30956)) (q (w 0x10f4445837f1512 0x2a043e089bd1406 0x31620580d30f8e 0x1d141ec83eb0751) (w 0xe1422c47458672 0x28dc2d18b889313 0x1c2a4cac1e101d6 0x28dc3a0820115ea))) (q (q (w 0xf44ca85ab0752 0x12c41fa837f070e 0x187422e845f113e 0x280c3e486e30e5a) (w 0x149451687c1137a 0x26ec21e88370816 0x203c3df89c501fe 0xfcc3a2403d8c66)) (q (w 0x222c1bf80c507de 0x1f044de8a030b56 0x34c20587c71502 0x2cb449340c5818e) (w 0xcdc596884087df 0x166c1e9452587de 0x131c29243d38872 0x280c349845d0992))))) (q (q (q (q (w 0x10f4182880f0f82 0xcac5f645258c3a 0x17e418382a28b37 0x17e632f87b6860f) (w 0x131c32d83070f6d 0x1494068859b07de 0x16a426d86b702fa 0x10f4319861d0a46)) (q (w 0x280c3df8693055e 0x3d440787c1137a 0xc1e182876701fa 0x1a3c263c32b1245) (w 0x192c1a982e28a4b 0x149634985248cb7 0x243c493865b10f9 0x1494343865b934a))) (q (q (w 0x1d9c07c80f10d26 0x7aa183c307060a 0x149610b821b04aa 0x1c143f883d31231) (w 0x1d1621c851e87a7 0x13621e9c32b07a5 0x263a4cac5150d0e 0x1ebc4b088090e8a)) (q (w 0x1b443bd83d3132a 0x102c0b485150d9e 0x306c02980630732 0x5f407a846508ee) (w 0x117c25884c106f2 0xabc319864f08ba 0x1f2437186930a52 0x151418384ed138a)))) (q (q (q (w 0x25ec3df8a2d0b5e 0x136c2d487c71502 0x1f0450189bd0a46 0x187421e8305101e) (w 0x1b3e031821a87a7 0xf4c06384fd02f9 0x148c2d785a909b6 0xabc21e86330c3a)) (q (w 0x28b43e089bd1406 0xc1c182880f0f7e 0xf4e42984c282fb 0xce42d4c0570259) (w 0xc1d447af90a6 0x214c3d7874108ee 0x25ee28083d90e16 0x1f243718633123e))) (q (q (w 0xfd425887bf138a 0x10f430e845d08be 0xc1440787c11406 0x117c1c3837f0656) (w 0x203c3e08a03087a 0x26ba4cac61d060a 0x26544bd899f8d0e 0x12c41fa837f070e)) (q (w 0x18cc30e845d08be 0x280c3e486e3087a 0x203c3df89c50f82 0x11410b497b860a) (w 0x3f402b8477132b 0x3442cd8b469353 0xc1c0be869312f6 0x27fe3438b2c9363)))))) (q (q (q (q (w 0x5f44d8897b01a2 0x117a0bec693060e 0x280c1b489111086 0x292434180ea860f) (w 0x271407f89bb145a 0xc14319880f0f7e 0x95c26d8a6281d7 0x17f414f82190376)) (q (w 0x226c02b89a90592 0x187407580c503be 0x280c3e487090e5a 0x20dc01e87c1137a) (w 0x271407f89bb087a 0x18cc182880f0f7e 0x3ae1948850818b 0xf406880c5123e))) (q (q (w 0x203c3e0830702fa 0x1a4c21e861d060a 0x31606885f4807b 0xcac46b820f0be9) (w 0x23440787c11406 0x314349803d117a 0xf601e8693117a 0x1edc0e482290545)) (q (w 0x1bec37b84ad0a4a 0xdbc034839b159a 0x214c12086af0d6e 0xdac07e80f501fe) (w 0x8bc1fa89c508e2 0x3f407a80ff000a 0x3164e2847106d6 0x9020bec6931465)))) (q (q (w 0x3f407a80c5073e 0xfd44e2847106d6 0x72634383ee818b 0xb6443e425786ba) (w 0x83c12b42a3921e 0xac10b81d90546 0x117c19580c50046 0x1c24157861d08ba)) (w 0x3c43e08a030f92 0x18cc3b380f901fe 0xc1440787bf087a 0x41f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,235),(19,732891937394475107831146151941),(22,515044718053547161499015979150),(24,1044931881915957381),(25,810742502202318997),(27,584377824689863854081204355269),(30,448185073570311969668955021337),(36,15099961385),(40,1107994922022486151),(54,5354734418376218543577812869103620),(56,8560081976655523029127),(59,2150183033198643116711202311913476),(62,900812294652559497),(63,954862087519273109),(64,3547423),(65,386578382959305069783817477890380000296977),(70,11274756136),(81,12544348966810663952413),(82,34155954825250710810312726),(83,1121523316177813670),(85,11275280424),(86,12885925952),(90,130869245464505973024653331),(92,16912425025),(98,169913210443748625807369037252077847435640076649126226625531404292),(110,163423802254450952530827460612),(112,959366236768223379),(115,7859209291242790887558),(116,954848893111279751),(117,106115019661340),(118,109959283810345),(119,1612350795918647366),(121,93696104730989123407650835),(132,163424406791147737239764647940),(133,212945636025492529259076435972),(144,1121500773102297223),(158,287233222348656069942127542292),(162,579423947990079194407487381654),(172,963857191877664901),(173,8781695141208258961583),(182,9076870068535266418886),(184,2393557092255555577392936045977620),(190,1572985),(196,725165861937872926),(198,272378244514514778272773226518),(204,127554691555464),(211,15089819494550180372486),(212,126034870648897925869617202),(213,1693419987324543001),(214,548888),(227,10773348923201055662084),(228,1135006620020375580),(233,810742502202318980),(234,8412530547011919970436),(235,1026919682631049348),(243,32702415020820246538968495897277609186466591842308),(244,10847144907794660253702),(245,10847144912193109417990),(252,609136625549358428175966994566),(253,1035923583082487942),(255,10201079832),(258,900803498022150168),(259,9335115476717939490980),(260,16912769137),(261,15436062822),(263,262728063500798211311986996078346665926676),(264,1026899886588960809),(265,487333532955966191557898434356806246760452),(266,7261949424761318277198633268199431),(279,8377625554007159994497039079997458),(280,8377645362256788207715756328763442),(282,12080586804),(284,89466598545432033873960968),(287,10773348927599706152964),(288,247610980104290664207699984388),(289,1117016417075396680),(292,99517749108884),(293,70126147096801536703266948),(296,1067465272343003277),(303,42041906553441637925973017582591311892),(306,2109625640725028670359478737354774),(307,869295345141809302),(317,732891939054790170753278222344),(323,277330607695589446404865884176),(327,8633945523490613641361),(329,9298185943824139460677),(330,70730462351580472668340383),(337,76169447826614099730939934),(339,2352969988615760482746069625782280),(342,837769598330101906),(345,2150098843603716468584700197396484),(346,1387139475112755220),(351,262470492037476332793191841836),(356,11437260579666835849238),(360,12080390196),(361,37782916805584029322084372),(362,292188911588520833979833827348),(364,869295344537821334),(365,104465886920854),(369,1107989974220185750),(379,92363339276341),(385,1116991673835397161),(388,1270082716897075218),(389,15237560078127449128986),(391,103065206253218178899132484),(392,86871888846994),(395,100067639189659),(396,1108009767241474203),(398,8633945510295266107537),(400,1053941830285279389),(402,1139539360263454877),(406,1053948427355046045),(410,138550545686580),(412,1842008532686258180),(413,138004615659676),(423,8633945526239057166495),(429,609137228573228533610041229460),(432,124825059254940277282226201),(439,224307217989731),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(452,124825059254940277282226198),(453,11953940561512800755716),(454,12618009843414642122777),(459,954875284611965060),(468,12027736546106405347334),(469,8523404684932469547160),(474,963883583378350214),(475,1035941177416278150),(476,3481959),(483,13422796872),(487,8560320698774204244132),(489,17614238568164834107961725334996574212),(492,15053020595190753755202),(494,923326993851793540),(496,1044931881914916873),(497,932334193106534532),(499,126034243319974085051981849),(500,986377388634980484),(501,102763306875734995457712201),(502,119860593524899),(505,13134604256868827963460),(507,32519705027659348935003224510071125509804759826468),(510,1067469673342738564),(516,108203214755541699263078479),(519,2515281263158786803703400460992540),(524,1044961022799618212),(526,2109568691251538281200733216997384),(533,222108194734179),(536,109957673000977),(547,2089303615528630488800877460267028),(552,981902380739747991),(557,1531274456545656852),(560,20771479603946580317128939724305834004),(561,1842030525603495980),(562,84628017489329624021360648),(563,13208377720165559361609),(569,1540282755446259734),(572,232759024105024499357919133704),(579,136894969708568),(594,5030592243528567645568295047970964),(599,12986944727088527310875),(600,12544308439912179998740),(601,8633945523490613698722),(602,3449173),(603,126941712488478997090025498),(604,1008928926910234782),(607,9335052421375286984858),(609,123314344747336099095494722),(611,139100368535616),(622,1035907085977919529),(624,1139539361538621602),(631,119687567288493311217205314),(632,14610298741271156064322),(636,12618036865012607426579),(648,218259904036963),(653,954842291477291049),(658,49187399129987718734583325122975825926),(680,12544240880419607183380),(717,139100368142364),(724,84626873593021627793309703),(725,252563344724350999821138575364),(726,279805581928467333758104969241),(727,108203325431501441642864647),(730,107598567378292547061915721),(732,15385147564608570695757),(733,2109620692288900960889202582781972),(734,13429788191944442740780),(737,1139548159980830924),(738,138554371571884),(739,1135024764445753439),(741,108203214796074095909396553),(745,13503521126143398363182),(747,16040902862),(748,16040706222),(751,2393557092255555536847344857432084),(756,11437508280944943357974),(760,186922681524277),(762,869294245159436316),(764,124825944829283296694911026),(768,130568490055422470280331314),(771,900799093062967305),(776,15348236069760230293560),(780,138555311210682),(781,1693419987123232809),(809,262472003526792244403747471364),(813,623976489227750945065361915934),(814,886400735498763035597200875593),(817,886400735498763035597402202185),(819,1121500773102297238),(828,16712007863),(845,138551350993009),(846,16040648878),(850,16912425057),(853,1751936540138848260),(854,3481897),(855,1769950938648330244),(856,1787965337157812228),(857,15385107033861393260612),(858,124824616379946375282081811),(859,1823994134176776196),(860,1139534415481462938),(861,7221379653189542463486212480466964),(862,981902380337037398),(863,3547445),(864,15347943288499343622152),(865,3252489),(866,3350793),(868,3350799),(869,1387155418165714969),(870,3547409),(871,732891937394506634678811959313),(872,14352044320389790793794),(873,6937396204549923920748881704837128),(874,3579060210201176481821),(875,307042076661112988414421516332),(878,129659360427713059084247062),(880,3514649),(881,3547417),(883,3416349),(885,3547421),(886,11363739315200122454036),(889,3350817),(892,3350821),(894,3252519),(898,841868142865338988141386137620),(900,3547433),(901,14499618272979467206722),(902,1783483730447679532),(903,1819512527466643500),(904,36574359943347429649358868),(905,71937838568131166416920721),(906,14794766178158820032578),(907,14942340130748496445506),(909,2531609),(910,3449141),(913,943342954769967026144683524116),(914,11363577185613537116185),(918,3547447),(919,2150170653798582304298478604574724),(922,756685010740740136),(923,84628017358724685071810568),(925,3252551),(926,3285317),(927,3318085),(929,123314344738327250707513410),(930,8302034753246343725201),(933,2941269),(934,16912908340),(936,1026940575633997924),(937,5030594721826793206153853552230545),(938,14610298737421724516418),(939,126035018231867610875183154),(940,900800198816596040),(941,954843394345042004),(944,13208332683068834390054),(945,2352987320683521518249789710565388),(947,36573843389496063554945046),(949,12618036868861838114889),(951,1335421),(953,6896583820305423996690734640431124),(955,1134987379439861884),(956,80273342496880),(961,963850593599782998),(963,981897982155882520),(965,1008886589873487968),(966,810728206269186100),(967,8634116662475879710870),(969,10201538584),(970,2292093041385106970130536821104660),(971,16644243480),(974,2941225),(976,12618036865012607475737),(980,93696104730989123407626259),(981,31133566489239492302766102),(983,67962460574614362647825647986452611076),(984,3481969),(985,1040432131183337631),(987,124826092412252981700476978),(988,8458527408431780868292013197697044),(989,107598382910851808959569961),(990,1026930674324283433),(993,1121522766152777752),(994,4464598511229094789156),(997,419247152002633911266214393359402937663492),(998,419247152002633911266214393357754811187206),(999,564555368375268550273353826452),(1000,732891938021772498227228360729),(1001,1121520013548372008),(1002,732894658104826098746225115161),(1003,3383679),(1004,1117012568181407864),(1006,14362320982),(1012,8560329705973257527462),(1015,12581147876616525348872),(1017,8560329705973257527465),(1025,2454463748535957978315108068433945),(1031,13872496536164938457144),(1037,9224493560170953719986),(1038,103669742742809814099181590),(1046,36574359943365023043592217),(1051,12617964804669589348377),(1052,106115020120092),(1065,15089828501747556081668),(1069,711649014467035166),(1075,3136194219649335025689),(1083,869295345208918175),(1087,84628017489329076144701465),(1089,15384967400829246414868),(1091,2941237),(1093,99135643833552435346219033),(1096,11437526309087281061919),(1097,869294244556046352),(1099,124825649627337670324174870),(1101,113944468601473584639393799),(1103,84629271876933285769805832),(1105,74960817064825511073480744),(1107,900803498021822473),(1109,3969690553638714945877731433676775144420655140),(1110,567647482688692376538747111976438147227685),(1112,51177630859696522371364061689178914822),(1114,2064505),(1119,1491011),(1120,8486403092793753395252),(1128,881448370657337257603008897060),(1134,12580931673594418855944),(1135,8052963399303364416785811996065796),(1143,84628017358716988490416135),(1148,1031424932129874068),(1156,54172044679000361373051270024059551785),(1168,3991994021096221501340137090413146846458331140),(1173,126455917699124),(1174,7932955736241568268438),(1175,1026920778719633462),(1177,125357748330601),(1179,12618117933655130808342),(1180,7221164292122016912313637610954820),(1181,125356406153333),(1182,8458066897759923964227587458506773),(1183,1387199398697934868),(1184,34155954825252360077754390),(1186,93394057986749173678776356),(1188,869295345209041056),(1190,76473192180267822683013265),(1197,67963718160773255194799747774682382340),(1205,126455112851599),(1220,102762974766782726070222925),(1226,732891937947944985687117332487),(1231,16912425067),(1236,465555461777269710961424467821238409175047),(1238,71335183677961894102401192),(1244,945894392933638166542572634174),(1245,12618104422856248696854),(1246,3416421),(1247,29319661174406345270697992),(1248,93091568137789954746392601),(1249,8633945520740827914385),(1250,3383639),(1251,255044061059611549399232200712),(1252,3383607),(1253,153521491862174761383691993096),(1254,609137228241178122638452768916),(1255,28317776298905680239081928889019472716925268705284),(1256,84628017358724685541613588),(1257,2810137),(1258,10846928735012546469897),(1259,1540282755446104086),(1260,93694961032856553415680031),(1261,12544308438262644121620),(1262,12617964806318856790047),(1263,981885336094474395),(1264,262468981064678267941168398340),(1265,9297884160865784561694),(1266,108203214782563847118823494),(1267,136899466100808),(1268,102762421323924269040902169),(1269,1121479876542005272),(1270,65977140707352),(1271,2810197),(1272,9150310206077084893214),(1273,2531613),(1274,869283249036984350),(1275,12654988898856275050516),(1276,36573474423088291454156820),(1277,227806659411186194648897060872),(1278,2941271),(1279,106115019776028),(1281,3416405),(1282,12581116359116990316576),(1283,8597047495454515265576),(1284,138555109081185),(1285,2352987311010934225596850825756684),(1286,864775247537700928),(1287,7121168378863580069916),(1288,10201341976),(1290,1107989974219931795),(1291,3416373),(1292,1116972980930379896),(1293,10367592617771425742868),(1294,2793781),(1295,2352969988615760595349256127414292),(1296,2924885),(1297,2353017036080758018233946767392788),(1298,855784546259771542),(1299,68915449876284992429301785),(1300,3514709),(1301,210474592166826171374978236436),(1302,3383655),(1303,12618036865013211799574),(1304,15033376864),(1306,16643981377),(1307,93696104843579114092019731),(1308,13422362689),(1309,11274821672),(1310,12886278184),(1311,36572293687334791498874900),(1313,20106926453282933114327372554335232020),(1314,11363716812595349856276),(1317,136353804632183),(1318,2150190453584585897409895756611588),(1319,1139539360733315234),(1320,16712007911),(1321,103367511432038389123571731),(1323,100617461989524),(1324,1540284404713799750),(1325,1135023667215736916),(1326,2793801),(1327,9335097462319832735908),(1328,93696104730989123407880230),(1329,262472003526792244406432153644),(1330,3514711),(1331,1053948427824906402),(1332,616564868735153834017265303702),(1333,15301845092),(1334,9335160511064878760114),(1335,12544222866021097578525),(1336,1031423832416747653),(1337,8412616123095850721344),(1338,12617996332616766767159),(1339,1026920778988101686),(1340,1400671166997774358),(1341,93694961032856003525468185),(1342,103669742715787666243502102),(1343,1139548159443828909),(1344,3514697),(1345,2109568691251464602323475094601736),(1346,15975132587005468377096),(1347,136905171460325),(1348,12544240884268099321929),(1349,810733700538114069),(1350,3481957),(1351,99135643779503741924089881),(1352,8412616116498780954676),(1353,8412616117598292582454),(1354,9150454357554480742416),(1355,9076667379610442522774),(1357,8634116660276118233255),(1358,9076766464300138512543),(1359,1026930671908069381),(1360,138555109671032),(1361,99135754459968184181399577),(1362,125351372595241),(1363,968380035039142047),(1364,99136086627470547662479430),(1365,2353026940507877404993407586697224),(1366,13422567496),(1367,93090424309049696622772249),(1368,139100368535580),(1369,3481929),(1370,84628017399257631876653064),(1371,56494542842846765292210624021519187972),(1372,12138480064792407605268),(1373,756683907134595081),(1374,9335097462319832473764),(1375,2793753),(1376,84930876002923001273417736),(1377,215427259092119380839597547540),(1378,12618036870511105581135),(1379,215426352397754669868924583958),(1380,130869356172006858332340249),(1381,2352987320683521464206593913700372),(1382,3813588059840100953665745196412329075820142596),(1383,864791195288018969),(1384,574472489769213077312093102117),(1385,14362091606),(1386,12885696576),(1387,2352898179328105678217057820377096),(1388,93696104703966975753502742),(1389,9150553435095270719608),(1390,8560320698775009263749),(1391,70729281714923758312226973),(1392,767558489734897463723628347399),(1393,869299193432563872),(1394,1013431976714698785),(1395,11474397262193998839828),(1396,1121524411662123108),(1397,138550679838774),(1398,12080619572),(1399,10201571352),(1400,84627500849882925092773910),(1401,9187528005079620517959),(1403,963859941059395735),(1404,307042983687519092713074475052),(1405,108203214782563847118676038),(1406,136896714539032),(1407,9076843046387409543207),(1408,12214837302),(1409,70729281746451704482889873),(1410,6715317451105014849557),(1411,108203214755541697383784486),(1412,12544348967910376710169),(1413,7822122132367738052740),(1414,99136086640974748669059080),(1415,12654610563498200170504),(1416,99136086640974748803342353),(1417,16644022392),(1418,16913465464),(1419,108203214755541699262603271),(1420,252559716987521837668862312452),(1421,1117016416941178952),(1422,99135754491495030840434705),(1423,138555109081201),(1424,1076466426565746848),(1425,12544240884268099248148),(1426,12214804534),(1427,1121520015158984768),(1428,84627943571740694122012677),(1429,1116958685332824105),(1430,106115019800604),(1431,13909097250749998596104),(1432,9076667379610442653856),(1433,107598678076773038438522948),(1434,963880278937100359),(1435,886400735277397600362601693191),(1436,125352446599209),(1437,1040432131183132807),(1438,16912449657),(1439,1108016912255041711),(1440,1107986125795221654),(1441,2353017036685331608505703947599892),(1442,16644571256),(1443,138551350992960),(1444,108203214782563847118823462),(1445,1040435979809603759),(1446,1040435979809628310),(1447,12214345782),(1448,2353017031244464389915278764572680),(1449,8191178623676855869590),(1450,107598678058756989990314020),(1451,16644571200),(1452,232759024658426834214059188244),(1453,990910129817288852),(1454,684626311486185496),(1455,15033303105),(1456,99135754491495030974652441),(1457,108312969494662),(1458,74357461157846294518423702),(1459,2109509262572796317218077564633096),(1460,886400735277397600362400391175),(1462,1835073),(1463,10367538587771379154952),(1464,732891939128536614101445804040),(1465,2031713),(1466,2941239),(1467,1572961),(1468,14227873876),(1469,15348127970173423058976),(1470,16912351329),(1471,2064481),(1472,15301640289),(1473,1008926177124515953),(1474,7379566923722537549840),(1475,16040730798),(1476,262470492037476332790507159556),(1477,12544348966810663755801),(1478,767558491468895913001336619015),(1479,9076667379610442653865),(1480,16644374568),(1481,626468389160117335160553463961),(1482,99135754523024077261185092),(1483,113643491687329512737382441),(1484,16912810024),(1486,11275083816),(1487,1026913082138239016),(1488,762606126775057607192803090452),(1489,123156577525800),(1490,756671264898752552),(1491,15237542077474579669014),(1492,1121526065091354820),(1493,12618036868861838139414),(1494,136905708331237),(1495,16711999717),(1496,13872496542763148828725),(1497,2393596711475411674350242536931350),(1498,3136194219649267900441),(1499,139104060407987),(1500,103669742931986839857840166),(1501,35062317171089103640510484),(1502,524947029663407545651055624217),(1503,31133566480230643780583444),(1504,99136086640974748669124625),(1505,15200585535083281694728),(1506,2393611561617284210693924337139732),(1507,2353026940507877405000005461770260),(1508,160632553102207862073846506903507935895572),(1509,711654505246302225),(1510,84626873647068672082255894),(1511,1013431976714305617),(1512,16712122473),(1513,12544222866020157857817),(1514,1040435979809603750),(1515,1116991674909917241),(1516,12581201906616571936788),(1517,1950105371587026969),(1518,1535774205868941337),(1519,93091568137788305277599773),(1520,59489605699247644798192750719882567717),(1521,2924853),(1522,215427259092119380839597580313),(1523,2474746160557239841455093315944468),(1524,11437512780696078508057),(1525,15100870713),(1527,4464580469339371806740),(1528,954848886466486293),(1529,12618117929806504517705),(1530,574473397570472581674774593668),(1531,136905708331209),(1532,84627500849877976820662289),(1533,1126035161941164083),(1534,59488916131983744046680402108340305926),(1535,1032478869355459468289500438581),(1536,11363716797751875772436),(1537,2028486098790218399601680219283477),(1538,11363577186163293044765),(1539,1044962122512498852),(1540,126451958227017),(1541,287227781813447338299469742100),(1542,1040457421293019305),(1543,17614096571487847391846150224063021060),(1544,13872496543862660440089),(1545,124825059254943575884357657),(1546,84626873647068122326442006),(1547,11437373172956055117849),(1548,232759024658453856363122958367),(1549,2454463750953809414853244248834068),(1550,31133566520765789206003734),(1551,144295177574126863061208438789530416365572),(1552,732891939054749636707565772808),(1553,1031423832416788613),(1554,255044967753976253774043537433),(1555,2150187984958800258232302042628102),(1556,881448370657337264749968695332),(1558,767558491468922935149192454185),(1559,1693419988130267192),(1561,84626873593025476285333521),(1562,128452722261108885795127334),(1563,84626873547985631519580168),(1564,84627943571747290721992712),(1565,15975132583156976353288),(1566,20273120547284908965784668117808857113),(1567,84626873538978432130621448),(1568,89767022205905669219328041),(1569,93391585839274183843061782),(1570,16711999657),(1572,1107989974220185766),(1574,11363446580123690835993),(1575,3992279860610786933614043718385138235538481222),(1577,2150190453584401461496005454520324),(1578,262472608284849956897687650308),(1579,732891938021731965830582009881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695509,get4 s2695509 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695509 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83c068832b0391 0x72601e817d06ba 0x8bc5b0840707b1 0xda442980050482) (w 0x83e23780f501fe 0xd7c48f85010da1 0x145433484d90ef6 0x1fc2117c35f168e)) (q (w 0x5d448c89130e8a 0x1304276822f02ee 0xac10d838106d2 0x14540b480230e12) (w 0x23bc1fa820f1652 0x1f1c540845f0962 0x18cc157803d0f7e 0x187422e87c90dc6))) (q (q (w 0x203c3e08a03087a 0xa8a117c1c9060a 0x85c0ec832b0d0e 0x8bc40787c90e12) (w 0x3e410780230056 0xabc31980f101fe 0x1f1c54087bf007a 0x1b8c47781c90962)) (q (w 0x117422f83f50f92 0x1f04501843d0c3a 0x2002117c305101e 0x1dc4ac89870e8a) (w 0x17c03181690a2a 0x4b460d840b00d2 0xda41fa822f08ee 0x117422f84b10982)))) (q (q (q (w 0xf421e86330c3a 0x1f0450187c90dc6 0xc1440787bf138a 0x249a01ec1c909da) (w 0x1a4c42081c9866e 0x27fc01e80d10d0e 0x269a01ec03d01a2 0x8fc10c422f8d1e)) (q (w 0xefc1204257842e 0xefc03b43078046 0x11dc096840b0046 0xfd44dd84b1077f) (w 0xfbe21e845d08be 0x86201ec03d0155 0x1a4c46d44db84ba 0x5c3c6451581aa))) (q (q (w 0x20060df82b48fe3 0x203c3e486bf046a 0x86412d809e9087 0x1edc14d870f04ee) (w 0x2240c283d7095a 0xd2c342408989b2 0x27042d3822d0b46 0x6e404484c9159a)) (q (w 0xef41cd842b0a4a 0xc1c1208131073e 0x1c243718843018a 0x1f5c3e486cd0d7e) (w 0x1adc1ae80f901fe 0x1bec37788530f02 0x1aac36386af0e62 0x18cc238836b01ea))))) (q (q (q (q (w 0x1d9c07e87bf138a 0x187422e845f07ea 0x203c3e08a03087a 0x35411a40898d0e) (w 0x14243f840898112 0xb428f841b0126 0x81c3f685bf0872 0xcbc41e81d302ea)) (q (w 0x238447488f50662 0x640b4885f11ce 0x9d426082b50127 0xe1c015821b0d0e) (w 0x117422f83790702 0x6c069805f1652 0x1d9c07c817d0112 0x1c24371843d0c3a))) (q (q (w 0x1f0450187c90d7e 0x48c01e8bd7101e 0x1ebc3a140898c9e 0x6fc55785a1053a) (w 0x83c1df409f9006 0xda447789c511da 0x169414e87b6818b 0x4b41f783070b4e)) (q (w 0x23b4397420f88ee 0x96e1dd84a8845b 0x48c23580f50482 0x314107836911de) (w 0x12c447789c508a6 0x117422f83f506d2 0x1d143f640c5887a 0x4b460d806302d2)))) (q (q (q (w 0x13b44738a91045a 0xfd41b484c10962 0x14a421e845d08be 0x280c3e38a81018a) (w 0x1efc3e486e30f82 0x193c30e8633101e 0xda425886bf013e 0x10f422e845f07ea)) (q (w 0x280c3e38a81018a 0x1efc3e486e30f82 0x193c30e8633101e 0x193c091803d17ae) (w 0x13f43a1409f8112 0x83e1988334818b 0x83c04f803d0a29 0xf404f80d51516))) (q (q (w 0x83e1af88da813f 0x6c10786870125 0x13040448b2902ba 0xe1c1c0845d06f2) (w 0x86c13a86e3025a 0x10f4069845f0056 0x1c2430e87c11406 0xf45eb880f0f92)) (q (w 0x27c02f864f0246 0x34c22f802b056a 0x1afc21e861d013e 0x203c3e08a030f92) (w 0x193c091803d17ae 0x2261cd83d8807b 0x2ac01ec6910079 0x1b601f806c8127)))))) (q (q (q (q (q (w 0x27e195849f0525 0x784120802b042d 0x2e220aec307073e 0x22d2107c3810736) (w 0x8b60be82350656 0x9de1d281dd057d 0x156215fc6911461 0x6c411e435f83ee)) (q (w 0xb7c170834d06a2 0x13545c443bf8032 0x9a1ebc0d70992 0x2840354027803e) (w 0x169c2d287b680d7 0x106e157822c8143 0x174a21cc49f12c1 0xf5432f86850d1e))) (q (q (w 0x14563498b468953 0xad2397c0930f25 0xd0425447318372 0x5744e7820f0456) (w 0x6fc0dc87ad0482 0xa6408086ed0672 0x1f2435f87090e5a 0x271423880430fae)) (q (w 0xfd43b386330f7e 0x10f430e845d08be 0x12a640787c11406 0xdec1078c030bf1) (w 0x17e6066843d06fe 0x1a140f0840d0ba5 0xd0414f86610596 0x6f4254422b8456)))) (q (q (q (w 0x136a206c6ed0597 0x1c341a4868504b2 0x12b40dc87b70536 0xe7c107852506de) (w 0x1c244008241060e 0xfd43eb87c90d7e 0x280c30e845d08be 0x1bec19c86b10f82)) (q (w 0x271423880430d5e 0x10f4319880f0f7e 0x10c0d681090ece 0x203c3df89c508e2) (w 0x4263b3843d0c66 0x426084829d0571 0x8bc30e87c90d7e 0x6f415a4259901e))) (q (q (w 0x1f2435f8259060f 0x2841654259901e 0x187412c82990dda 0x1efc0d6843d0c66) (w 0x96640787c90d7e 0x1a3c165c33110a9 0xe7c29244a981b2 0x9662548258895b)) (q (w 0x273a115c68f0455 0x962254c2990372 0x966116817d0126 0xcd2254c1bf0951) (w 0xc1a19ac2590836 0x42440787c90d7e 0x267c3e486bf0c3a 0x197c3aa4109901e))))) (q (q (q (q (w 0x11641e687b707e2 0x25841cd85f91806 0x68409c849f00a6 0x30c21e898f1066) (w 0x6b406d80cd0d62 0x18740df82b10d0e 0x1f1c5408a0301e2 0x42428a8043133e)) (q (w 0x1f043df89c508e2 0x18cc21e8767101e 0x14c2568960860f 0x20cc0d08139093e) (w 0x14541838687131e 0x36c06686af0df6 0x3c40d681090186 0x11c402187c90e12))) (q (q (w 0x1efc3b3843d138a 0x1032084c633101e 0xc1e40787c90d7e 0x1eb411584a9056d) (w 0x40418380db034e 0xcd44cf81090532 0x1f5c238804304b2 0x1efc39686bf138a)) (q (w 0x187440787670f92 0x24c0d6843d0c66 0x12417e88e68087 0x2052021c41b0086) (w 0x1a4402141098656 0x86412e85e68087 0xe6c1c5422b84f2 0x1dec3bf86d10e7a)))) (q (q (q (w 0x10aa12cc3f509b2 0xc1e1cd839f0e2e 0x262a19ac42b0f6d 0x2574417840d893e) (w 0x20fc19888f68837 0x9fc13c870c895b 0x136e1fd85bc84f3 0x117422f83f50481)) (q (w 0x36c0de86ec8a2b 0x174e49f82068b7b 0x83e1bd83a1041d 0xf6423b8103034d) (w 0x33421e837b041e 0x20d2081c50309fe 0xfc4ca473d8322 0x10401d82168e8b))) (q (q (w 0x2e4a3a2c74508ee 0x248c485887913ea 0x26d400c882f115e 0x24c34984f50a0a) (w 0x6c416e477b8086 0x1a3c3bd477f8366 0x1afc30e8c008ef7 0x1eb617e880f0f92)) (q (w 0x11dc16781e10b55 0x10f408285030206 0xc2a081c0cd0532 0x6e44e783410cc2) (w 0x1a0c2a7430b8532 0xada2d5c1e1185a 0x13f40a0c1410616 0xa6405089c50206))))))) (q (q (q (q (q (q (w 0x1437280d9087a 0x8c2081c1ad019a 0xb3c16681e10d02 0x12ac28281408463) (w 0x280c396810308b2 0x18cc3df80a10f82 0x1437280d90c3a 0x16f402187ad019a)) (q (w 0xa6444d87c90d7e 0x1dec17e843d101e 0x1362081c093035a 0x3120a0cb550956) (w 0x2840a08459070a 0x3640df843d0532 0x3160d681a70f02 0x13cc27784c31311))) (q (q (w 0x3340d386b1018a 0x226c08181bf0dda 0x1dec14c85bd0142 0x6b421e86330c3a) (w 0x1afc3df80430126 0x1f044de8a030f92 0x24e34382fd101e 0x2861d0805b0791)) (q (w 0x239a062c1e10a9d 0x263c48c81038656 0xbf627a80428283 0xc2e02480930282) (w 0xcd633f85c90669 0x95c1c5873f0ded 0x11dc01d80410796 0x16f6000840b080e)))) (q (q (q (w 0x16c12b804108ed 0x1c5c03b86f70742 0x23c2000c0010b7a 0x1de347805b898e) (w 0xf5a2dec32b11e1 0xcac48c43d78196 0x1a0634087b68d07 0xa8423b82cd060e)) (q (w 0x14041ec83390202 0x424f88e10702 0x18cc473881511da 0x1f24384872d035a) (w 0x1f1c54087bf138a 0x117422f83f50962 0x1f04501843d0c3a 0x1ea237bc2f3101e))) (q (q (w 0xa84340873f8202 0xea416284768543 0xac1c08023042e 0x10ac15087b70672) (w 0xb1628089c5087a 0xce40158023042d 0x9fc26343a9946e 0x298c01580230436)) (q (w 0xb1415086610672 0xea40ed81e10856 0x1c5c38583d90e82 0x27140d6843d0002) (w 0xcac48f427f8a02 0x18cc37b869304fe 0x1efc3e487090e5a 0xfd425887c71502))))) (q (q (q (q (w 0x10f430e845d08be 0xbcc40787c11406 0x9f40c3815284ff 0xac01180250436) (w 0xc24349833914c6 0x10ac16282a10cc2 0x1b941d481db03c2 0x1c541ec86ef0e82)) (q (w 0x140420787170e16 0x141413f89af0002 0x117422f84b107ea 0x6b421e86330c3a) (w 0x1f2437587090e5a 0x1efc4e287c11406 0xbcc40787c71502 0x54e00f83cc804b))) (q (q (w 0x8f20c3c5c103a5 0x641a7423d8032 0x9fe00c878e84fb 0xc92162c0191399) (w 0x6419043098032 0xc9600c8a668643 0x512196c0190659 0x6456f41458032)) (q (w 0xa5600c8294869f 0x293a1d4c01909c1 0x641ad442b8032 0x138600c8b0286b7) (w 0xa3a006c0190019 0x64009428f8032 0x5e00c80168027 0xc72340c0191385)))) (q (q (q (w 0x644a6431d8032 0x12ce00c84b28dd7 0x2a6a377c01914d1 0xfc40a940198032) (w 0x2841eb840f01ba 0x24c03b40dd835a 0xbf203bc1fd0d26 0xec12b415383fa)) (q (w 0x8fc48484770082 0x1a1c3bd40418e8a 0x192c162423f83fa 0x144415042fd821e) (w 0x41ec87550672 0x1a1c4d784fd0a02 0x24c319861d087a 0x7f4021803d035a))) (q (q (w 0x1f24384872d00ee 0x1f1c54087bf138a 0xa411f82f3101e 0x20cc21c898e8003) (w 0xf4000837b0d0e 0x60a9807703fa 0x35c1eb80dd0081 0x103c37c873b0196)) (q (w 0x24c31983d90eaa 0x1f24384803d035a 0x1f1c54087bf138a 0x1f0450184590956) (w 0x10c30e843d101e 0x2cb447a402983fa 0x1a1c493802909aa 0x54c03b81fd0126)))))) (q (q (q (q (q (w 0x1f04501800108b2 0x10f411f82f3101e 0x7f402185010c3a 0x247c26b80ea8053) (w 0x116401488ed135e 0x203c3e08a030002 0x187421e823f05e6 0x603b81fd0126)) (q (w 0x27d441281951019 0x65c0d0884a8053 0x3c451789608083 0x95c0298139093e) (w 0x9c10a86ab0dea 0x1c244e28a2d146e 0x203c3e487bf0e5a 0x14144f182f303c2))) (q (q (w 0x1a1c3bd8833131e 0x10f4061800102a6 0x6b404980430c66 0x603b81fd007a) (w 0x1dea013c00d0f19 0x427a8687004a 0x7f40498043007a 0x13f461340018d26)) (q (w 0x1a1c0fe830a804b 0x10cc035821a80ef 0x1f141fb88ab048a 0x77413b80910376) (w 0x1d5c33f86611692 0x1bcc3ae85230306 0x1b4461386c30d92 0x141427e875507b2)))) (q (q (q (w 0x2bc23b840b09ea 0x28b422e80cb0162 0x1b3450189bd138a 0x1f243e087bf0e12) (w 0x10f40018077101e 0xf40d686330c3a 0xdfc1c381fd0086 0x196a035c001070a)) (q (w 0x20cc48785c7021e 0x127c54840918656 0x24604880af902a 0x23dc43182fd1239) (w 0x24446d8819111a 0x1d5435885af0282 0x13d428284fd0a02 0x11ac1c3838500d6))) (q (q (w 0xf40d680930086 0x1a1c000852903fa 0x117406187bf145a 0x1dc40787c11406) (w 0x280c22c843d0c3a 0x10f403b880f0f82 0x102c012406b8c3a 0x40451b847703c2)) (q (w 0x6b4319843d0006 0xd14531400385e6 0x1d1414f82c90376 0x96083889b03be) (w 0x13f428087550d62 0x11641c383850006 0x1c2450189c51512 0x1f243e087bf0e5a))))) (q (q (q (q (w 0x10f403582f30c36 0x6b402186330c3a 0xe00081fd007a 0xcac419809f131d) (w 0x1ac05788e680d7 0x1ac506881880d7 0x25aa035c52906fe 0x196c15181670a8a)) (q (w 0x243c43e810f06a6 0x1de014832b1066 0x99c16d81b10751 0x236442f810f06a6) (w 0xa403b881511ea 0x117c06187ce80ef 0x64440787c11406 0x218c1528beb021e))) (q (q (w 0x236c40c88f71232 0x13d4282806b00ee 0x24c01e861d087a 0x14a40fe804309da) (w 0x117a035c6870002 0x941eb407787ae 0x135404f845f004b 0x20cc4c7832910b2)) (q (w 0x6b4319861d087a 0xbcc00186870a52 0x280c3e487090e5a 0x186c3df89c50f82) (w 0x10c280800100d6 0xcac0fe803d02a6 0x103c1008b548123 0x1dcc06e83d7146e)))) (q (q (q (w 0x238454880a1079a 0x205428f849f083e 0x1874014809111ce 0xf40d680930c66) (w 0x1304343852909da 0x1cb417980030956 0x1f044de8a030f92 0x1ac30d87c71502)) (q (w 0x140428281530002 0x2832048c1fd0086 0xf440c800106fe 0x27e0a9809103fa) (w 0x6b43198025081d 0xc2558687007a 0x1f24384872d05e6 0x14040a987bf138a))) (q (q (w 0x27c22f81fd0086 0x186c3e08a03087a 0x9630e800100d6 0x249c01284d50b35) (w 0x24c001809111b6 0x26d2001c68703fa 0x1a4c00140258506 0xdfc24f89588007)) (q (w 0x203c3e089bd07e6 0x20ac27a898717d6 0xf402180010006 0x2d2000c61d03fa) (w 0xbb444d40038276 0x101c1e2403d8532 0xf40d340438816 0x2464f78a2e80d7)))))))) (q (q (q (q (q (q (q (w 0x9e00b8013004d 0x24e0d981af0581 0x12ca04fc3311515 0x5c39a40af863e) (w 0x12cc1b340b1801a 0x32e0c78a0e816b 0xc7c1d484b31291 0x1ae21e806a81af)) (q (w 0x11da06ecb1717f9 0x162c60340eb807e 0x209406a88e68277 0x60e291853482a7) (w 0x6ee41780d511e1 0x2a2c40580d91029 0x23a406a8826842b 0x62439e884a847f))) (q (q (w 0x54005885a8313 0x95e2d98536848b 0x9de0d88af705c1 0x306a14fc19510c1) (w 0x18cc17f80f902d6 0xd641ab823c8547 0x2be057887685e7 0x1d9a17ec74b08bd)) (q (w 0x260a185c0ff05ea 0x205a1abc8e711f2 0xaac3c643d7960a 0xe6c10780768867) (w 0x1de264861d087a 0xada001c29d0005 0x11c10e44398386 0x16fc2e0808a8a23)))) (q (q (q (w 0x4c05845378072 0x16be1a6823c8163 0x166a2e3c2670751 0xa7c480461b81a2) (w 0x19fe19588b6853f 0x2cb2361c33d02cd 0x65405746c981a2 0xc7c2598294815f)) (q (w 0xd442d746cd865e 0x7a612e81e88b5f 0xe0422f801f0791 0x1bce1c08c0e84bb) (w 0x31e06380d30671 0x2a043e08a0304b9 0xd5c48040d38f8e 0x6a61b781a884bb))) (q (q (w 0x24744d288a9015d 0x1bde06a882e86af 0x1a1c47b86cd121d 0x222443089010d26) (w 0x3640c481388df3 0x2bc49147158186 0x1a4c34789b5115e 0x1a3c43c47358d0e)) (q (w 0x28c439a85050e77 0x141427a86f909ea 0x1cd65a983a88df3 0x43c0c88881117a) (w 0x1a1c46b86931176 0x1be439788c910ba 0x427684f50a0a 0x1be6348898a8323))))) (q (q (q (q (w 0x85441983311031 0x1d0615780d50e7b 0x68445780d71169 0x9123a5c68f02fa) (w 0x91600881b105b2 0x9143aec0af10f1 0x248c41780f9136a 0x75c10f424581e2)) (q (w 0xbfc417477b8062 0x1a4c34782450ece 0x1a1c0c8822d0e96 0x40558b25057e) (w 0x1bcc19c81a88323 0x8520d4c38106fe 0x62425242458662 0x244c19889608313))) (q (q (w 0x1cf40c4849f108a 0xf620c4c0c308a6 0x34c1e2833907e2 0x34e3e38a810de6) (w 0xfd4015852d0481 0x234a252c45f0576 0x34c25280d90312 0xabc000864f08d6)) (q (w 0x1afc16188bf007a 0x1a1c34988911406 0x140427e86910d1e 0x1f0421e86770eae) (w 0x11bc0788c170e7e 0xa64176867d059a 0x2ec43e4872d0c66 0x34e116861d0322)))) (q (q (q (w 0x230c397849f1191 0x117437980d90312 0x305c07880d308b2 0x140433e873f059a) (w 0x18cc327846b09fa 0xa6417682af0002 0xb0c45f843d007a 0x1cb444887c11406)) (q (w 0x8b430e8bb10f92 0x1a4434386930322 0x29840f4868481a7 0xd0421c870c83d3) (w 0x1d5c0f4836f068a 0xf341f8840f0cbe 0x1abc37d871500a6 0x36c03584570d62))) (q (q (w 0x1afc14c80010c66 0x1a1c3e38a810fae 0x1dc1cf8bf301e2 0x271453a87c11406) (w 0x40421e803d0f7e 0x22fc17680d30ece 0x1cb444886910586 0x8b430e8bb10f92)) (q (w 0x6a422f882f0322 0xa643198bf3073e 0xb0c45f843d007a 0xc2c34787c11406) (w 0x2ec43df89c514ea 0x34c3b381010c3a 0x1ae0c8822d05da 0x1de15780d90311)))))) (q (q (q (q (q (w 0x1a44347806b0835 0x1ae0c880d30616 0x11742fc807711a5 0x1d9c078806b08b2) (w 0x1a44069830b14ea 0x224434986870d1e 0x1efc3968a03138a 0xf445f87c90f82)) (q (w 0xb0c17682991762 0x10f4235822d0322 0x4319861d0c9e 0xa241964001845e) (w 0x1ae0cb803d869e 0x1de42b80d11061 0x18f44f289fd145d 0x34e1dd88eb1182))) (q (q (w 0xd6a0c4c68d136d 0x6461528249077e 0xc920d4c19d0079 0xfd420741e9971e) (w 0xc2e288811e845b 0x22321f8c6f308bd 0xa940f4441b9072 0xfc650183f083d3)) (q (w 0x117a0e5c1cb1579 0x2afc4e8443991ba 0x20da24fc43d08be 0x143c3ec44a59772) (w 0x14b61c2840e8a23 0x24621e80911511 0x280c3708a6507dd 0x10aa386c7270e56)))) (q (q (q (w 0x896110822504c2 0x165e0e680790b2e 0xf12397c39f1585 0x7c60f473d8bba) (w 0x29d41e48a890086 0x1e644e28a811452 0x14d408081070f22 0x148c1cf8b430f56)) (q (w 0x7e1bf8627087a 0x10e0e681990449 0x26d441786591879 0x20dc41942258c72) (w 0x1e8c3ab8a650cb2 0x18e411280ef0f3e 0x3bc41742258a46 0x1d7c4e28a2d106e))) (q (q (w 0x10f41bf839f08be 0x2acc58646598c4e 0x8823a5c76500ca 0x189c5e3422183b2) (w 0x7e00f88288ecf 0x20da3c0c7270599 0x2994095812d00da 0x1b617780ff0dc2)) (q (w 0x1eaa3c6cc3b0ee9 0xcdc1eb478f81fe 0x28b45598c4e8f23 0x1d9c22f875f0eca) (w 0x148c1cf890b0f22 0x10f462289050c7a 0x127a3c8c37f0c4e 0x1ea606882ef02ee))))) (q (q (q (q (w 0x1eb606883371089 0x1ebe06883371099 0x150429f803507f9 0x181430482c107fb) (w 0xe9c0f282648f6f 0x1b439580f283cb 0x166a132c2ef0672 0x6dc110459b82f2)) (q (w 0xc3e18784588443 0x1efe313893908b1 0x994022872b0591 0x1b140bb8be500da) (w 0xe1c22b83d9081e 0x1b607f843d070a 0x1bca132cb6f025d 0xe9c0c6440f8a02))) (q (q (w 0xee43ef89b8831b 0x173c238877114ca 0x2d1222bc3a50a02 0x2c4a2e7c9b70656) (w 0x173e00085cf0002 0x1a24362c4a11315 0x20940d4880a8f8b 0x106c3e28819102e)) (q (w 0x50220dc4d70d1a 0x50636286970942 0x20bc34b832b1031 0x106e20d81411066) (w 0x10aa3e7c7c515dd 0x1fc607887d79682 0x165440f88270122 0x20cc33c8647093a)))) (q (q (q (w 0x205c40888251052 0x311420d87cf0282 0x451a41418b9e 0x200e34b89248837) (w 0x1a240f4c1e91245 0x1dbc2e786470d1a 0x3c45e2476f9602 0x10ac42a8b4101a2)) (q (w 0x265c313837f066e 0x26d44578af312ba 0x10f423586390d2e 0x19e42cc85950c8e) (w 0x1d7c51689e4901f 0x3443b3845f0bb6 0x21641cf863d0a46 0x10f44b089a50526))) (q (q (w 0x6a40e445db8c4e 0x3bc06882fc8393 0x29cc48e8841073e 0x3be313843d1226) (w 0x266a17ec5db0656 0x72417e8a070656 0x31140fe800103d2 0x19e42cc84a70b2a)) (q (w 0x191c091845308d6 0xbf633f888c8393 0x19520e4c80f0392 0x176e2ca81cd0f6e) (w 0x127447d87911206 0x1dbc0e48901121e 0x114c0a081230b9e 0x72634a89b28283))))))) (q (q (q (q (q (q (w 0x22bc0f4467f8002 0x7a2351c6a30d3e 0x1a8c34c82fd0d2a 0x242a0f4c67f0c8e) (w 0x5040f482fd8d2a 0x7a634b89b48283 0x12845b646a38d1a 0x13f4036476f8b9e)) (q (w 0xdfc3d48ab080db 0x1e442ed89968f23 0x28bc3ba872d0bd2 0x127407f82ef12ba) (w 0x1dbc5b689a1105e 0x10f4229833f0d2e 0x5042e786a3188a 0x1cbe0bb872e8d47))) (q (q (w 0x26923b7c599094d 0xf1c4b047918416 0x203e535899a878f 0x262a41ac4a10b9d) (w 0x21064c788398d12 0x1e3c00f4843906a 0x30c14b82c1036e 0x10f43138659044a)) (q (w 0x203c1cf82c3117e 0x210424e85db078e 0x173c62284530f22 0x1a0a00fc8430282) (w 0x506351801f106a 0x248a32cc32b1239 0xcac19b881901de 0x3bc195891a81df)))) (q (q (q (w 0x311424e84530bb6 0x1a8c2e781410d06 0x194153401f803e 0x5065bf801e81df) (w 0xa9e34c8695098d 0x1d3400fc01f0282 0x131e34b88f08283 0x173e46c80af10bd)) (q (w 0x34c40a80ff01f2 0x1274470892b0942 0x31144748885087a 0x239a069c00111e6) (w 0x236c06986838d2a 0x9a069c8f1098e 0x26e2013c4df09ca 0x1b3442f8505068e))) (q (q (w 0x1dc453283b90fbe 0x12844608815106e 0x24ac34a88e7093a 0x1a5c46d8c4511d6) (w 0x34c2ca867911b2 0x23cc442814111e2 0x34e000843d003e 0x1eac3b68a031159)) (q (w 0xdfc315843d145e 0xac429a41418a46 0x280c4de875708be 0xfc61342b18c56) (w 0x4b44dd84770a02 0xfe21e86db0eda 0xfc4dd895b0e85 0xe6423846a3887a))))) (q (q (q (q (w 0x1d3642983d88e87 0x8fe15784a1047d 0xfba3c7c3a11711 0x1c844e286e11452) (w 0x203e36583ef8e32 0x203a377c2f30ddd 0x18142a0480f81fe 0x163c2cc8956906b)) (q (w 0x216e38d812a9087 0x1441b94863856a 0xdfc4fb876a90ef 0x7641674891887a) (w 0x130e26184589137 0x17241cf88971785 0xb3c11087249157 0x266438683ef0b16))) (q (q (w 0xbac06a89470c56 0x1cb460b42218532 0x22b61558a188b17 0x504048866b0a61) (w 0x26f4315852306fe 0x230621e8a2f0eda 0x281247cc62b1815 0x215c4038a6f085a)) (q (w 0x24260b48197033e 0x162a49cc16f100d 0x458a458b8cfa 0x57c3968a7a927f) (w 0x117416a8acb0ed2 0x3e406a862b087a 0x23e41bf83ee82bf 0x354315843d0d96)))) (q (q (q (w 0x252607f82990c82 0x1b2a4a6ca850ed1 0x165433c495b8e36 0x2b634680ac92d7) (w 0x24124bdc10d05c1 0x1c524c4c63d0c82 0x1c563b38aab00a6 0x203e06a862b101d)) (q (w 0xe7c331873d0ecd 0x31144d2863d0a46 0x1d7c3b28a2d1566 0x266c149896108be) (w 0x1cf621e896b093a 0x265605681e9124d 0xc3a4cfc5950ca9 0x16cc06c84d705a6))) (q (q (w 0x255c4d0884f06fe 0x2614454849d0352 0x118441742d38c56 0x20440d482151016) (w 0xdfc29182af0942 0x10401e884a861f 0x11844c5403d9142 0xc3c412803d01b2)) (q (w 0xb4a01ec52306fe 0x10f44f6803d188a 0x31143c8403d8002 0xe7c21e82248083) (w 0x18ac25088170532 0x1c52112c041007a 0x262a169c37f0c56 0x240408282d30b66)))))) (q (q (q (q (q (w 0x23040788225104a 0x18f401e843d073e 0x44f680410a46 0xf649f899501a6) (w 0xf2020c58f1341 0x6a4427403d8d16 0x21e2112cc451152 0x7642d98a7705b2)) (q (w 0x1d9c41b80f101f2 0x148c1cf88c10ec2 0x28b44e285290c7a 0x10f41bf845f0ebe) (w 0x82a169c0d50c56 0x24fc4ca82d3188a 0xf61e380d3007a 0x24fc01e849d1081))) (q (q (w 0x1ac426403d8d16 0x2bbc25088408417 0x229410542d3927e 0x1a2c169420b9206) (w 0x2c04175894885a7 0x24fc535896b117e 0xb6606982d3007a 0xc3e4c1849d12a9)) (q (w 0x1186480849d11f5 0x118438ac2eb101d 0xb64187896b117e 0xb4c01e893f0c72) (w 0x269201ec68b01a6 0x1a544da42d3988a 0x12843c8c98f05b3 0x230601e893f1066)))) (q (q (q (w 0x243a39ec73d1369 0x1da435f873d0d96 0x2aba39ec0d50c56 0x3fc17581b707de) (w 0x195448788350532 0xa4c1bf859512d6 0x258439e845f06f2 0x24fc315843d093a)) (q (w 0x35431c803d1296 0x129a39ec0d31182 0x26c623584530776 0x21f24e1c5990cf1) (w 0x5cc42c8809063a 0xb542ef84cf02fe 0x22dc31580ff05d6 0x270c487431d81aa))) (q (q (w 0x13d44d88961063a 0x2304091873d131e 0x24fc4ca80d30c72 0xe945c4403d807a) (w 0xac22f431d874e 0x285c50182bb0a2a 0x14b422e43a58c56 0x285c5018c0508be)) (q (w 0xac12c43a78c56 0xaec22f845d08ee 0x285c5018a65180a 0x10f416687270e56) (w 0x26ea12cc2990c56 0x3ac096452d903a 0x3ae07e86db0eda 0x1cf61cc8c0d1345))))) (q (q (q (q (w 0xf2421480610e99 0x117c3b28ab3078a 0x10a607a843d0de6 0x117c22e838707a5) (w 0x141443d43d3887a 0x288c2fe82bc8e9b 0xe9c3c0481d8c56 0x10f428084fd067e)) (q (w 0x1f621d3c2e70532 0x1d323c0c4df09ca 0x1d3645989250d9a 0x401e898d0836) (w 0xed42ad47d989ea 0x24fe19888569183 0xdfc4f6499581b2 0x1db4501899508be))) (q (q (w 0x106c49286391376 0xf4069862b087a 0x24323ecc0010fb2 0x1b342e3887b020a) (w 0x3c420d89250342 0x22cc01e898d0fb2 0x19fe33f80011062 0xcbc18f827d0169)) (q (w 0xcfc12c40b5831e 0x63e173864109fa 0x268c2e4831d1371 0xaf40db802b0276) (w 0xfd426483791366 0x3640018bbb08be 0x18ac21e833110ae 0xa6433f8999128e)))) (q (q (q (w 0x1dd435f834701a6 0x1dc41dc876d1406 0x4144dd8a650fbe 0x1b3443d80d7121a) (w 0x22cc41881a10c72 0x263420d874d124a 0x40e48001007a 0x18e4282817084b3)) (q (w 0x13fc281822c82e3 0x26ec5ed877485cf 0x140e07f864109ff 0x17f429985b71365) (w 0xd2438781c3057a 0xf6404781610686 0x15402e83390d6e 0x1afc00189bd0252))) (q (q (w 0x1dd43b686e30102 0x2eec4dd84d50992 0x251c315843d0c72 0xcc442b80d301aa) (w 0x35c0b486eb100e 0x21ec282825901f2 0x106c49288b3015e 0x902040c001007a)) (q (w 0x117c02a805d00ca 0x1b8c0018a030252 0x26ec26a87750eda 0x18ac21e86391776) (w 0x20402ac0f901aa 0x215c12c894701a6 0x5a437588070662 0x2bc43d850501ae))))))))) (q (q (q (q (q (q (q (q (w 0xf420d89251166 0x256c43f405d8002 0x201c198885702ea 0x48c23584530ea6) (w 0x2064c6819509da 0x1304047cbdd08b9 0x354315843d0102 0x1d4c49c849e8103)) (q (w 0x114c0a8819d05ce 0x2634091894708d6 0x30520b0c4c109da 0x57c0b0885712b6) (w 0x19a4315808110f6 0x20617580ff01aa 0x243452580ff09fe 0xf4235898d00ba))) (q (q (w 0x106c49280d304b2 0x17600081c90002 0x3fc0afc3a7031d 0x63e21683ca82c3) (w 0x261212cc6c5105d 0xd0e62282e78942 0x3541a4c25900b9 0x311441443a781a6)) (q (w 0xe9e34b83a68837 0x127e02086791209 0x242a1d3c699074d 0x10602085b78cf2) (w 0x5dc116467f80ba 0x280c09585f108be 0x4f43ba876d0dc6 0xbe4315843d145e)))) (q (q (q (w 0x1c3e2fe82b88d8b 0x18435b86ff17fa 0x1afc5168ab30792 0x117c3b4875f0eca) (w 0x3f417c862b0de6 0x19fc1cf86c501ea 0x19a406981fd087a 0xf44a183a70c72)) (q (w 0x5841a484fd0a02 0x18e433480d30692 0xf601e8943074e 0xe041bf833906dd) (w 0x58631588f917ce 0x265a020c5030081 0xdfc48582f992d6 0x11c43b68a0308be))) (q (q (w 0xd242818041073e 0x34c315843d007a 0xf61d3863900ba 0x1064c5849d12b9) (w 0x127a01ec05d007a 0xce662282f91122 0x205a01ec6990079 0x106a1a4c8fb0946)) (q (w 0x19e4230436f8686 0xf220dc843074f 0x26f43df403d8d2e 0x5043b686571406) (w 0xdfc31e843d145e 0x195c3df41418a46 0xac650189bd0562 0x1d844f285cd03cd))))) (q (q (q (q (w 0x148c0a082b10f3e 0xe7c31e843d06fe 0x8fc4c141e781b6 0x17744f2423f92d6) (w 0xac43a4879f1552 0x17761bf85230ece 0x1adc3cf86ff01b9 0x71415880f501fa)) (q (w 0x2d0c1bf85230282 0x18f406a862b087a 0x128448040dd873e 0x7f40f3823f0caf) (w 0x267c250898283cf 0x8fc3238656847f 0x6b421e81e70bba 0xdbc1cf863904b2))) (q (q (w 0x209a0f3c00113da 0x205c4b587410bba 0xdbc31c839f03ce 0x421e89ed04b2) (w 0x82c48d41e78cd2 0x148c1bf82b08417 0x82c4b582fc847f 0x1dac36a876d047e)) (q (w 0x18e427a843d073e 0x82c34a849e8417 0x114c1dd84a7188a 0x34c0f3851308d6) (w 0x280c2188b7a8417 0x133c53787f509ee 0x21140b4819f10d2 0x225403580d7016a)))) (q (q (q (w 0x19e42cc84a71226 0x79c289820b0692 0x34c21e846b08a6 0x1a54198892280d7) (w 0x34c36a869510aa 0x1a544d0419f873e 0x67e622819f03cf 0x2844105c4a31559)) (q (w 0x193c4f6419f833e 0x132400183f08693 0x79422b87750eda 0x4141a389dd027a) (w 0x854366880d03cb 0x18ac157843d1016 0x204432081ad01a6 0xcc46228829073e))) (q (q (w 0x67c1a48819104a 0x79443743f180d6 0x228442580b501b2 0x34c315843d0942) (w 0x7961cf8641035a 0x794218c4a11231 0x1ac0cf834907e2 0x1ac198843080d7)) (q (w 0x67c1a183f1033e 0x3fc27f406b87e2 0x18f40f2c4f5033f 0x1a5457985b68687) (w 0x21121f8c46b0daa 0xcc422bc83f1386 0x270c48943f187e2 0xfc61a183f111ee)))))) (q (q (q (q (q (w 0xfc434a83391215 0xd0c06a862b09ea 0x79632081e48673 0x24121a1c76f0cf1) (w 0xd0c622833903ca 0x114c23581230a26 0x354315808e8673 0x271415086a2811f)) (q (w 0x285c29183871392 0x1b2c40788f90e32 0x10f4425808f09aa 0xa6432080d50c56) (w 0xb0c45f82eb01fe 0x1b34434408f89fa 0x23a24fc49d112a 0x23e282849f0662))) (q (q (w 0x22fc06982eb1292 0x252448944ff8586 0xce427f8919093a 0x1ac320819f05d6) (w 0x67e16188bf01a6 0x261424e894912ad 0xb0c17588bf033e 0x3114069806b0672)) (q (w 0xac454f831c833f 0x13243ba876d0006 0x11d45d9845709aa 0x3e4282833105aa) (w 0x172424f89290a46 0x1041a18599061e 0x114c230867912d6 0x48c315843d08d6)))) (q (q (q (w 0x10631c80d301aa 0x1aa2158c3431201 0xf2c1a589b90bc2 0x71c0928229044e) (w 0x2ff42fe82bd0572 0x1f8439986f50df6 0x214c35886ab0d5e 0x18e407e80f501f2)) (q (w 0x25ac4384125873e 0xf8405241c790c2 0x16540b5890b0252 0x1ff2052c903095a) (w 0x1bac426816900aa 0x71c052896b01ae 0x1dd437186cd0966 0x11c43b68a030be2))) (q (q (w 0x35421e8639073e 0x229202ac331063e 0x152052c88912d6 0x7f43278669024a) (w 0x11ac09183390562 0x2acc3ba86bf08a6 0x29943ef87710772 0x280c22f83810be2)) (q (w 0x8fc052862b01aa 0x18e41cf84710eda 0x3740e34055887a 0x292092c1fd10ca) (w 0x1b340fe888f01ba 0x10402a8505024a 0x34c19c819f0562 0x114c235806b0246))))) (q (q (q (q (w 0x19e406e8a068083 0x10447b89111226 0xac424e81fd0c9e 0x48c0698339033e) (w 0x106229846b00d6 0x1ffc07c837f01dd 0x19e4375887315d2 0x241420d8357044a)) (q (w 0x19a421e891d1152 0x11ac09182b1188a 0x18ac0cf804108a6 0x106069806b0672) (w 0x1c641c38a2d0425 0x148c62082bb0b76 0xba414c862b037e 0x28a4265845c80ab))) (q (q (w 0xae447c872102ba 0xba414c862b087a 0x2960de84a880d7 0x1c0c3b6806b14b1) (w 0x10f40808107074a 0x1ae02a82e90532 0x211206eca7d08e9 0x36419882150946)) (q (w 0x78417480dd00d6 0x6b421e84f5173a 0x27b414c8639055e 0x30b2035c0410c9e) (w 0x234c17480c50cf6 0x1dd43b8872d0772 0x18e421e869514b2 0x128446440c5873e)))) (q (q (q (w 0x16ac23840ef9026 0x18e44e489c5145a 0x18ac15c412585d2 0x67e198884a82bb) (w 0x202a0e3c0d90942 0x57406c81c70662 0x3bc17481250e32 0x10f4035839f018a)) (q (w 0x287a035c2990082 0x31631581bf06fe 0x5764c28baf1305 0x12844138baf1051) (w 0xa6421e80c502ba 0x912109c0ef05d2 0x71e1578213038e 0x197c4e2820f14b1))) (q (q (w 0xae447c81610e32 0x41c31c862b087a 0x58614c82e90202 0x26ec3ba86bf0571) (w 0xa6431c862b02c2 0x130a0b0c2e909ea 0x28a452c86d30bf2 0x1c7c39089c51566)) (q (w 0x18e4315843d0e32 0x2132109c1a70532 0x364198884f175e 0x14c10982b6844b) (w 0xa6431580cb0272 0x6fc06c80c305d2 0x3c40828107044a 0xeec28984a7035a))))))) (q (q (q (q (q (q (w 0xada065c45308d6 0x77c39686bf014a 0x26ec06e83410eea 0x58406680cb0a5a) (w 0x71c27a8b9d05d2 0x18ac0d68041087a 0x32e03582990c72 0x33646184a31025)) (q (w 0x207c414858d14a1 0x32c1a4820b0273 0x2b54218406b80d6 0x1ae03580cb9032) (w 0x229c5ae82051505 0x6fc1bf80490dd6 0x161c2c68827094e 0x204422988290272))) (q (q (w 0x91209cc6470caa 0x6fc5a14161855e 0x13f436b41c78c56 0x179c0dc837b0a02) (w 0x1ed410d845f08e2 0x2a043848a03138a 0xf2c3a787490e8e 0x20bc5ae82050b92)) (q (w 0x1bac1cf88a7038e 0x20944f68049093a 0x205c09c81611422 0x10f423588111026) (w 0x18ac0d6864f0cd2 0x191c48241398c72 0xb2a0b0c65514a2 0x67c06c82058d2a)))) (q (q (q (w 0x10409c80d90942 0x19c586421380d6 0x89e2168b1c844b 0x1da435f81bf1039) (w 0x18ac11fc37f08be 0x916105843d173a 0x1a544cb85871341 0xaf2122c161048a)) (q (w 0x8fc4c142b78d7e 0x128c2c384a112a6 0x84c12280ef05ce 0x4e4315843d02c2) (w 0xb2a077c04100d6 0xe7c34a823f8daa 0x10403581390416 0x14ec29b424581de))) (q (q (w 0x2edc3c58367051e 0x43409a81330552 0xb6c16e81370222 0x13041bc81d9067a) (w 0x117422f854f1372 0x299450183b90fbe 0x10f4238876d0ee2 0x1cd2099c8a10c72)) (q (w 0x14144378029021e 0x67c0a8813309da 0x71c4c1898b0b92 0x191c45088c90caa) (w 0xd241cf86570942 0x4e40778213048a 0x1ac3158041087a 0x1ae56a89188053))))) (q (q (q (q (w 0x1eea014c0290195 0x128447340ef9442 0x42419588f10d2a 0x29a014c0cb0052) (w 0x32e2ec83b504da 0x2d64084c5171775 0x35431584f501fe 0x3e40b985de8267)) (q (w 0x23c4099890a826b 0x2fdc25341338d2a 0xa4091846b08a6 0x4242ef41378a26) (w 0x35431584f50c72 0x4e650b88008213 0xf4c3b486bf1001 0x18ac09c876d158a))) (q (q (w 0x42617d810901aa 0x265a0e3c17f1865 0x250c4d088d30212 0xbec04641098d2a) (w 0x129c2c981088427 0x10423584530caa 0x4dc28980290246 0x17f461a87708213)) (q (w 0x78407f80dd1376 0x10f447588d91256 0xbc417e41378c72 0x42419582d0848b) (w 0x3142fe8a2285ab 0x2a4c47d81bf05cf 0x10f428182fd9206 0x117a18ec0d50c56)))) (q (q (q (w 0x285c514803f070a 0x1c9201fc7250e42 0x1c9c3868a17037e 0x18ac07f8c170673) (w 0x31401f434381aa 0x18ac31c843d037e 0xfe14c80ff01aa 0x6e436c84630461)) (q (w 0xfbc0348725025a 0xd1401f89550e1a 0x3fc14c83430682 0x3543158639087a) (w 0x18ac21e82fd09fa 0x2402062c8bf01aa 0xbf6281831d093a 0x22fc31c880f1201))) (q (q (w 0x1b8c100812c8693 0xfbc06e87750e4a 0x10f407f82991376 0x26ea06ec0d50c56) (w 0x764053434b8f1a 0x1ab423882170732 0xd5e38c871f138a 0x149410d86fd04f1)) (q (w 0x10f41ab82b4874b 0x1d0a1abc0d500d2 0x1c3af81f9138a 0x297c1bc839708be) (w 0x23ec1ab81b70a82 0x149c1a4849d01ba 0x10f422982fd0a52 0x22fc06a862b0c72)))))) (q (q (q (q (q (w 0x240401f898285fb 0x13f445f80c5093a 0x6dc1e780a68693 0xfbc167872503b2) (w 0x240407f82990e1a 0x22fc06a862b093a 0x1b621e7c5270a52 0x804231812d0462)) (q (w 0xd1416787250372 0xd0c38683ef0682 0x18e421e80ff0532 0x2e1a100c0d50c56) (w 0x147c053855504da 0x276c23b84c10732 0x1b6c36c8a03138a 0x18ac31c843d025a))) (q (q (w 0x10a2118c52701aa 0x1a411880fd08de 0x80447d890b053e 0xd2429483cf094e) (w 0x13b4282850109fa 0x48c235845305fa 0x151406a862b0c72 0x31418e4231917e)) (q (w 0x1514118858d0b0e 0x12744a488c2818b 0x314118c8c91176 0x225437540c5917e) (w 0x9fa14fc0690c0e 0xb9a17ec353065e 0xb9e31581bf06fe 0x3e417e886910e2)))) (q (q (q (w 0xbf606a843d01e2 0x1e5218ec9a90a49 0x1ff410881eb02ea 0x1bac1d083bd0456) (w 0x265c45289550dae 0x1cc437d831d037e 0x11dc1fa822d0e16 0x1ec42f8845f08ba)) (q (w 0x285c50189c50d5a 0x1b6436f850109fa 0xbf4096834b0db6 0x18e4334843d053e) (w 0xb0c2a280d50c56 0x1fac3a5845e83d7 0x230c46586eb06fe 0x129c0f5888111a6))) (q (q (w 0x31432a858d0b0e 0x48c21e846b08a6 0x31610980d50c56 0x15406ec20101b9) (w 0x35431c8901130a 0xa6c13c41eb917e 0x1c2435f821b155e 0x35402a803e8403)) (q (w 0x31424e81ea807f 0x1544ab42118426 0x37202ac2e711f6 0x1e3451740dd8c72) (w 0x153c4e08a4c8457 0x8041dc85c90372 0x1dd43b8890b0d7e 0xe04358863908e2))))) (q (q (q (q (w 0x3f4315839f16a2 0x23ec034822b01ea 0x10f406a88bf01ba 0x140427e86f28403) (w 0x3f407a8b510402 0x23ec1cf80690456 0x15406e89050403 0x354315843d0422)) (q (w 0x8c445f80c50426 0xad202ac213117e 0x26ec3ba82118d7e 0x2d22118c0d5045b) (w 0xa5c0ec8aaf110e 0x21bc1a982df05b6 0xa3a13cc0f101f2 0xd4c0c98367063e))) (q (q (w 0xa14560812c85fb 0x21bc17e87fb00c6 0x6fc13c82310a0a 0x26144c589830b92) (w 0x18e424e85931142 0xd2a118c65501aa 0x9e631c80f90a0a 0x171a18ec5290b39)) (q (w 0x22a44398343832a 0x22541a188688693 0xf3e3bf83a88687 0xd4c4dc85c910f1) (w 0x5a413383cf067a 0x1b8c1dc87df0262 0x11c43ba877114ca 0x3c41a48343073e)))) (q (q (q (w 0x9e431c843d0696 0xa7419a85e68693 0x1bac10783bd09ba 0x10f445489571342) (w 0xcd627e862b0c72 0x45408c801b0eb1 0x8ac43483430716 0x1ce43d384db066a)) (q (w 0xfd436887170e62 0x17c422f845d08ee 0x285c50189c50f62 0x4b436d86d90dbe) (w 0x18ac31c8669087a 0x140406a829f04f2 0xda4379411989fa 0x11bc1a18b51066b))) (q (q (w 0x46407880fd01ea 0xc741a4850109fa 0x8c4253829f04f2 0x48c21e846b08a6) (w 0x31410980d50c56 0xf3a08cc0550caa 0xd4c0ca823184ce 0x9e4078885d063b)) (q (w 0x1fac46180650456 0x220446486eb093a 0x31402a8119119a 0x15621e80d50426) (w 0x31602a849d0205 0x1dca04fc32b013d 0x238407f806911ba 0xcac313852911b2)))))))) (q (q (q (q (q (w 0x12c36182c88233 0x29c0fc81d9009a 0x27244e284770732 0x217c27686d9032a) (w 0x149c13c834b025a 0x23a407f80690b0e 0x18e421e88d911c2 0x12e04f81190656)) (q (w 0x236447085ad11e1 0x8aa026c32b11d6 0x12c026411980d2 0x11ac22980c5094e) (w 0x22e2025c0550246 0x15402580c58656 0x2fac17889008097 0x892025c04b011a))) (q (q (w 0x117c3f687651566 0x2a4447886eb0c4e 0xcac44288e111d2 0x127432a809f0b0e) (w 0xcac198883c813f 0x3c4118422581a2 0x217c1158353032a 0x9e419588eb11c2)) (q (w 0x127421e829f013e 0x40c0628beb044a 0x10416a80550096 0xabc099404b8052) (w 0x191c01480410426 0x13d409b40558096 0x91432386430656 0x15402586470052)))) (q (q (q (w 0x1560208055018a 0x37428184fd007d 0x8443cd403f8426 0x148c12f85b10a66) (w 0xfc4828903037e 0x35431588bf087a 0x5ac2ef403f8426 0x27e31c80f90a0a)) (q (w 0x354315843d0401 0x241424e88bf01ba 0x7ac01f852901ba 0x191c45f86430c06) (w 0xa410980550096 0x1274461403f8082 0x203c07f81410267 0xfc46488bb119a))) (q (q (w 0x18e401480410426 0x12c32388bf0c86 0xd1c296403f80aa 0xcac47541378a0a) (w 0x40c24e804c8283 0x12c01486470c86 0xfc062803f00aa 0x13dc09a403f8082)) (q (w 0xa6419c82ce8097 0x22c2026c0ff0c56 0x18ac1a583ef00ae 0x18e4116405581aa) (w 0x127448940c5837e 0x22f421e82e70207 0x104014821301aa 0x4d601f81091232))))) (q (q (q (q (w 0x18e41a580690205 0x2b4414e8aae83d7 0x117c23b8379041e 0x280c4e285870a4e) (w 0x8ac36d86d9123a 0xfbc0f584fd025a 0x3543158911087a 0x806034891b0c72)) (q (w 0x11c41cf8bad1239 0x1274489875f138a 0x149c56883568423 0x84422f83790b0e) (w 0x246c45e849d1226 0x42448c8639026a 0x35401f80410426 0x84621e862b0052))) (q (q (w 0x1afc1dc870f0a91 0xe7c23887750ee2 0x248c108891d0b92 0x244c31c862b087a) (w 0x84c0848919093a 0xfc01480d50082 0x11bc3798b508423 0x3d4108850109fa)) (q (w 0x244c034820101fa 0x22f421e8135093a 0x84c06a862b1222 0x42448c80410052) (w 0x186c0144109807e 0x4d601f810911b6 0x244c382806911b9 0x23da100c43d093a)))) (q (q (w 0xdec10783070542 0x161c22f84770cf2 0x1b6448e8a03138a 0x1a4096822b0db6) (w 0x14a424e870d1226 0x24640f584fd0402 0x18e4488843d15aa 0x23dc44d80a683d7)) (q (w 0x161c23b86790732 0x1b6448e89c9138a 0x244c034812d0456 0x246c34a8919093a) (w 0x4d40f585ef0c4e 0x10445e8029087a 0x4d631c803f1246 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1072080858955935917306779172883),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1040433780048076967),(15,54710128814497624928985140),(18,1134975280180764713),(19,9335065932723052249140),(20,626472919421851595587214376984),(22,515044718053547161499015979150),(24,1044931881915957381),(25,810742502202318997),(27,584377824689863854081204355269),(30,6235476935654773530689),(31,626472922631594080957914325056),(32,626472921746150365419855847488),(33,9335097462316812542088),(36,15099961385),(37,292183168932591705215874572308),(38,1315888260893959865661398535260104221452869652),(40,1107994922022486151),(42,10779756650939498106884640454923639562640233275414),(45,139095737630772),(46,9150346227178059522133),(53,15033958464),(54,3423663890832403366268146429415362658114092778468041095432117272527044633),(56,8560081976655523029127),(59,9150287705672744869909),(62,900812294652559497),(63,954862087519273109),(64,23112760195417448267853389915161342317425229996057),(65,386578382959305069783817477890380000296977),(68,1010191111911895880212456988738),(70,11274756136),(71,189339822864778762741701020947957818088119753001836569),(72,31133566511758590756855830),(73,12148039828),(79,26297272775329338682974228),(80,99135754523020228232028167),(81,12544348966810663952413),(82,421967748591690496642458695917587398803462),(83,1121523316177813670),(85,11275280424),(86,1572989),(87,76472859994753809337565343),(88,981897982156013608),(90,9334921788944721109145),(92,16912425025),(98,2048756128993477139651787531403284),(99,15089819494548301324294),(101,616566381405268555023003484294),(102,1121488671024152600),(105,6235476935654773530676),(107,9334921796641772290208),(110,17614299400537759427563266525173719065),(112,959366236768223379),(115,7859209291242790887558),(116,954848893111279751),(117,1030001779207217815059635011591),(118,109959283810345),(119,103064911087296949554421801),(121,93696104730989123407650835),(129,1121520015158870080),(132,5132066198216285821101070715715637),(133,212945636025492529259076435972),(140,2089303615528630488793179805106196),(144,1121500773102297223),(146,8376892688969361202066576552402985),(153,1121520013548257320),(154,42041886295787813446459971303142522902),(155,292180146544125087410425159702),(156,15385039451826013151252),(157,1040457421158686884),(158,287233222348656069942127542292),(160,1139537162514776116),(162,68009604521225754697244822),(169,8264952076524132671509),(172,963857191877664901),(173,8781695141208258961583),(174,1121519459363487840),(175,11327953577576887160315575165728235127092264747028),(176,136904767750198),(182,9076870068535266418886),(184,26297272815875479358873620),(190,1572985),(193,107598678058758090038738980),(195,76473302878739515617616004),(196,138555109081153),(198,272378244514514778270625611783),(199,99135754568056224639754248),(200,9076622342513583374484),(204,127554691555464),(207,1139533863979843612),(211,15089819494550180372486),(212,8301904128514037399709),(213,1693419987324543001),(214,548888),(221,810731503327289365),(227,84628386293598462681448465),(228,16643981409),(229,9335097462319832473769),(233,810742502202318980),(234,8412530547011919970436),(235,1026919682631049348),(242,3579060210200169848857),(243,15435874401),(244,16912449601),(252,609136625549358428175966994566),(253,1035923583082487942),(255,10201079832),(258,139101173719068),(259,9335115476717939490980),(260,16912769137),(261,136899466109000),(263,2150158273491421285300415744196626),(265,92362802372633),(266,810733705034899477),(272,185596734216215796676968820583131038639578124019507222),(275,99135754568056224505733137),(277,2089303615528630488784383510741000),(279,991339),(282,12080586804),(284,89466598545432033873960968),(286,102266259734690),(287,626455994681706394465891565621),(288,247610980104290664207699984388),(289,1117016417075396680),(292,99517749108884),(293,70126147096801536703266948),(296,1067465272343003277),(299,881451091183207301929778053156),(300,136896714637336),(301,1117010369560379465),(302,67706081564503874487107636),(306,2109568691251464602314677927723016),(307,869295345141809302),(315,74356833937019841216233624),(317,732891939054790170753278222344),(318,869299742987010207),(319,1040435979809554582),(323,277330607695589446404865884176),(327,869296994543485073),(329,9298185943824139460677),(330,8301904124665948029087),(335,626465669335322666810002841609),(337,2454458795566247611678402633998356),(339,16980025441),(342,837769598330101906),(344,616561847306179115721171927094),(345,2150098843603716468584700197396484),(346,1387139475112755220),(347,15975402814529660551188),(351,1835129),(354,74355690229871275607769236),(356,11437260579666835849238),(357,139101173841948),(360,12080390196),(361,1135044006637437030),(364,16912449633),(365,104465886920854),(369,1107989974220185750),(371,2109620688360408632538564766539796),(377,860288145685758111),(379,92363339276341),(380,1121496923871510628),(382,9334921796641302503569),(385,1116991673835397161),(388,139099899183261),(389,4340871461158526861009240978546834),(391,1121521658252492872),(392,86871888846994),(395,100067639189659),(396,1108009767241474203),(398,76473634902125591712227478),(400,99517480583325),(402,106115020210338),(406,106114550349981),(410,262470492295739760873408970758),(413,138004615659676),(421,2393557092255555536843496365391880),(423,7121267467951591915677),(429,74356022280282247196229780),(431,74357498236005667501957255),(432,124825059254940277282226201),(439,1121489222793691160),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(452,124825059254940277282226198),(454,12618009843414642122777),(459,954875284611965060),(466,3300664114626761056438986344254592105171714054),(467,1121523857007116342),(468,139101174349986),(469,8523404684932469547160),(474,963883583378350214),(475,1035941177416278150),(476,3481959),(479,9076667379610442629270),(483,16913072200),(491,6715317487940734992405),(492,15053020595190753755202),(494,923326993851793540),(497,932334193106534532),(499,126034243319974085051981849),(500,986377388634980484),(501,102763306875734995457712201),(502,119860593524899),(503,3445625765726124080235595550005454488379506708),(504,344407130973340798516365565668553331744793),(505,13134604256868827963460),(507,32519705027659348935003224510071125509804759826468),(510,70126147164364328548991125),(516,108203214755541699263078479),(518,110511187165280),(519,17614197995917986568886079444981268486),(524,1044961022799618212),(526,2109568691251538281200733216997384),(533,139100369043618),(537,6752319077325906935860),(540,2352969988615760595333861085446152),(547,2089303615528630488800877460267028),(552,981902380739747991),(557,1531274456545656852),(560,1121496369216421942),(562,84628017489329624021360648),(563,13208377720165559361609),(569,1540282755446259734),(572,232759024105024499357919133704),(579,136894969708568),(594,19608222563471558884526942178773352473),(599,12986944727088527310875),(600,12544308439912179998740),(601,869296994543542434),(602,3449173),(603,126941712488478997090025498),(604,1008928926910234782),(607,9335052421375286984858),(611,12080128052),(624,7121298995897762578577),(631,119687567288493311217205314),(632,14610298741271156064322),(636,12618036865012607426579),(641,3468379745757912539161),(648,74961702855362755492569208),(650,462803294846866626547828058846120799944708),(653,954842291477291049),(658,49187399129987718734583325122975825926),(680,12544240880419607183380),(709,15975308257629519126553),(715,76473007604734096521314457),(717,9334867706160196362265),(724,84626873593021627793309703),(726,279805581928467333758104969241),(727,869299743725289634),(730,107598567378292547061915721),(732,15385147564608570695757),(733,2109620692288900960889202582781972),(734,139101173841972),(737,1139548159980830924),(738,138554371571884),(741,108203214796074095909396553),(743,5132006761078863423852153391185950),(745,6247608626919665849943406554816532),(747,16040902862),(748,16040706222),(749,9187509989583680348329),(751,2393557092255555536847344857432084),(756,11437508280944943357974),(760,186922681524277),(762,869294245159436316),(768,130568490055422470280331314),(776,15348236069760230293560),(780,138555311210682),(809,262472003526792244403747471364),(812,1139537161709469760),(813,623976489227750945065361915934),(814,886400735498763035597200875593),(817,886400735498763035597402202185),(819,1121500773102297238),(828,16712007863),(832,869294244757758097),(833,123157382832180),(845,138551350993009),(846,16040648878),(849,20892291117574544490986855679350802303471782098905333760147460),(850,16912425057),(853,1751936540138848260),(854,3481897),(855,1769950938648330244),(856,1787965337157812228),(857,15385107033861393260612),(858,124824616379946375282081811),(860,1139534415481462938),(861,7221379653189542463486212480466964),(862,981902380337037398),(863,3547445),(864,15347943288499343622152),(868,7121258432159866363925),(869,1387155418165714969),(870,9335065917327406284959),(871,732891937394506634678811959313),(874,3579060210201176481821),(878,129659360427713059084247062),(880,3514649),(881,3547417),(883,3416349),(885,9335065917328345809041),(886,11363739315200122454036),(887,75262384554053699334561942),(891,684608721716158485),(892,15033376880),(900,3547433),(902,3467926510924654703377131268278102849885487124),(904,36574359943347429649358868),(905,71937838568131166416920721),(906,2393586806745581217320864997351449),(909,2531609),(910,3449141),(913,943342954769967026144683524116),(914,11363577185613537116185),(918,3547447),(919,17115575225838181532014974427151409172),(920,11363446580124294914068),(923,84628017358724685071810568),(925,10604191774),(926,74961850249144416401670215),(927,93696104843582412694151187),(930,56830500705233119013845760232084766727),(934,626472621581014533591186202688),(936,1026940575633997924),(938,14610298737421724516418),(939,126035018231867610875183154),(941,954843394345042004),(942,626465669077023206093334904862),(945,2352987320683521518249789710565388),(947,267426484283635822124312592404),(949,12618036868861838114889),(955,1134987379439861884),(956,80273342496880),(957,70126110063690805182537894),(959,135252682399907),(960,9335169517714511872120),(961,963850593599782998),(963,981897982155882520),(967,17614096576439607659686152916426702852),(968,16913268860),(969,10201538584),(970,2292093041385106970130536821104660),(971,16644243480),(974,2941225),(976,12618036865012607475737),(980,287228386387037615004250775577),(981,31133566489239492302766102),(982,76471937603453045751095317),(983,76472970621129420695609365),(985,1040432131183337631),(987,74659729681894429093699748),(988,8458527408431780868292013197697044),(989,107598382910851808959569961),(990,1026930674324283433),(993,1121522766152777752),(994,136899466338400),(997,419247152002633911266214393359402937663492),(998,419247152002633911266214393357754811187206),(999,136897587052568),(1000,732891938021772498227228360729),(1001,1121520013548372008),(1002,732894658104826098746225115161),(1003,9335160487422828232854),(1006,14362320982),(1012,8560329705973257527462),(1015,12581147876616525348872),(1016,9335160487422828232727),(1017,8560329705973257527465),(1025,136352327729265),(1031,19608263120859801332292526608193331225),(1037,9224493560170953719986),(1046,36574359943365023043592217),(1050,1112516666678870180),(1051,12617964804669589348377),(1052,15033409632),(1056,16913268832),(1069,11400340056725499592724),(1073,16926916991623802107641876),(1075,3136194219649335025689),(1083,74356280534697629862477956),(1089,15384967400829246414868),(1093,99135643833552435346219033),(1097,869294244556046352),(1099,124825649627337670324174870),(1101,93697912764109926076661782),(1103,84629271876933285769805832),(1105,74960817064825511073480744),(1107,900803498021822473),(1109,279805884750227058822857539592),(1110,9150409317707030757496),(1112,51177630859696522371364061689178914822),(1114,2064505),(1119,1491011),(1120,4990062091780815740251610734182534),(1128,881448370657337257603008897060),(1134,12580931673594418855944),(1135,8052963399303364416785811996065796),(1143,84628017358716988490416135),(1148,25692699239114522872922132),(1156,2765555129358877155019942786788499660527444021),(1168,3991994021096221501340137090413146846458331140),(1174,7932955736241568268438),(1175,1026920778719633462),(1177,125357748330601),(1179,12618117933655130808342),(1181,125356406153333),(1182,8458066897759923964227587458506773),(1183,1139547058119573532),(1184,34155954825252360077754390),(1186,93394057986749173678776356),(1190,12580931677442910879752),(1197,1265558228226711577),(1205,136904567087273),(1213,9076622340864584392851),(1220,126456051982423),(1231,136905708314793),(1238,71335183677961894102401192),(1245,12618104422856248696854),(1246,3416421),(1247,29319661174406345270697992),(1250,3383639),(1251,255044061059611549399232200712),(1252,3383607),(1253,153521491862174761383691993096),(1257,2810137),(1258,10846928735012546469897),(1259,1540282755446104086),(1260,93694961032856553415680031),(1261,12544308438262644121620),(1263,981885336094474395),(1264,262468981064678267941168398340),(1267,136899466100808),(1268,102762421323924269040902169),(1269,1121479876542005272),(1270,65977140707352),(1272,9150310206077084893214),(1273,2531613),(1275,12654988898856275050516),(1276,36573474423088291454156820),(1277,227806659411186194648897060872),(1281,3416405),(1284,138555109081185),(1285,2352987311010934225596850825756684),(1288,10201341976),(1290,1107989974219931795),(1291,3416373),(1292,1116972980930379896),(1293,10367592617771425742868),(1294,2793781),(1297,2353017036080758018233946767392788),(1298,855784546259771542),(1299,68915449876284992429301785),(1300,3514709),(1301,210474592166826171374978236436),(1302,3383655),(1303,12618036865013211799574),(1304,15033376864),(1306,16643981377),(1308,13422362689),(1309,11274821672),(1310,12886278184),(1311,36572293687334791498874900),(1313,20106926453282933114327372554335232020),(1314,11363716812595349856276),(1318,2150190453584585897409895756611588),(1320,16712007911),(1321,103367511432038389123571731),(1323,100617461989524),(1325,1135023667215736916),(1326,2793801),(1327,9335097462319832735908),(1328,93696104730989123407880230),(1330,3514711),(1334,9335160511064878760114),(1335,12544222866021097578525),(1336,1031423832416747653),(1340,1400671166997774358),(1343,1139548159443828909),(1344,3514697),(1347,136905171460325),(1349,810733700538114069),(1350,3481957),(1351,99135643779503741924089881),(1352,8412616116498780954676),(1354,9150454357554480742416),(1355,9076667379610442522774),(1358,9076766464300138512543),(1360,138555109671032),(1361,99135754459968184181399577),(1362,125351372595241),(1363,968380035039142047),(1366,13422567496),(1367,93090424309049696622772249),(1369,3481929),(1370,84628017399257631876653064),(1371,56494542842846765292210624021519187972),(1372,12138480064792407605268),(1373,756683907134595081),(1375,2793753),(1379,215426352397754669868924583958),(1380,130869356172006858332340249),(1381,2352987320683521464206593913700372),(1383,864791195288018969),(1385,14362091606),(1386,12885696576),(1387,2352898179328105678217057820377096),(1388,93696104703966975753502742),(1389,9150553435095270719608),(1390,8560320698775009263749),(1392,767558489734897463723628347399),(1393,869299193432563872),(1394,1013431976714698785),(1395,11474397262193998839828),(1397,138550679838774),(1398,12080619572),(1400,84627500849882925092773910),(1404,307042983687519092713074475052),(1405,108203214782563847118676038),(1406,136896714539032),(1407,9076843046387409543207),(1411,108203214755541697383784486),(1412,12544348967910376710169),(1413,7822122132367738052740),(1414,99136086640974748669059080),(1415,12654610563498200170504),(1416,99136086640974748803342353),(1417,16644022392),(1418,16913465464),(1419,108203214755541699262603271),(1420,252559716987521837668862312452),(1421,1117016416941178952),(1423,138555109081201),(1424,1076466426565746848),(1425,12544240884268099248148),(1426,12214804534),(1427,1121520015158984768),(1429,1116958685332824105),(1430,106115019800604),(1431,13909097250749998596104),(1432,9076667379610442653856),(1433,107598678076773038438522948),(1434,963880278937100359),(1435,886400735277397600362601693191),(1436,125352446599209),(1437,1040432131183132807),(1438,16912449657),(1439,1108016912255041711),(1440,1107986125795221654),(1442,16644571256),(1444,108203214782563847118823462),(1445,1040435979809603759),(1446,1040435979809628310),(1447,12214345782),(1448,2353017031244464389915278764572680),(1449,8191178623676855869590),(1451,16644571200),(1452,232759024658426834214059188244),(1453,990910129817288852),(1455,15033303105),(1456,99135754491495030974652441),(1457,108312969494662),(1458,74357461157846294518423702),(1459,2109509262572796317218077564633096),(1460,886400735277397600362400391175),(1462,1835073),(1464,732891939128536614101445804040),(1465,2031713),(1466,2941239),(1467,1572961),(1468,14227873876),(1470,16912351329),(1471,2064481),(1472,15301640289),(1473,1008926177124515953),(1474,7379566923722537549840),(1476,262470492037476332790507159556),(1477,12544348966810663755801),(1478,767558491468895913001336619015),(1480,16644374568),(1482,99135754523024077261185092),(1483,113643491687329512737382441),(1484,16912810024),(1486,11275083816),(1487,1026913082138239016),(1488,762606126775057607192803090452),(1489,123156577525800),(1490,756671264898752552),(1491,15237542077474579669014),(1492,1121526065091354820),(1493,12618036868861838139414),(1495,16711999717),(1497,2393596711475411674350242536931350),(1498,3136194219649267900441),(1499,139104060407987),(1502,524947029663407545651055624217),(1503,31133566480230643780583444),(1504,99136086640974748669124625),(1508,160632553102207862073846506903507935895572),(1509,711654505246302225),(1510,84626873647068672082255894),(1511,1013431976714305617),(1512,16712122473),(1513,12544222866020157857817),(1514,1040435979809603750),(1515,1116991674909917241),(1516,12581201906616571936788),(1519,93091568137788305277599773),(1520,59489605699247644798192750719882567717),(1521,2924853),(1522,215427259092119380839597580313),(1523,2474746160557239841455093315944468),(1524,11437512780696078508057),(1525,15100870713),(1527,4464580469339371806740),(1528,954848886466486293),(1530,574473397570472581674774593668),(1532,84627500849877976820662289),(1533,1126035161941164083),(1535,1032478869355459468289500438581),(1536,11363716797751875772436),(1539,1044962122512498852),(1540,126451958227017),(1542,1040457421293019305),(1544,13872496543862660440089),(1545,124825059254943575884357657),(1546,84626873647068122326442006),(1547,11437373172956055117849),(1548,232759024658453856363122958367),(1549,2454463750953809414853244248834068),(1550,31133566520765789206003734),(1552,732891939054749636707565772808),(1553,1031423832416788613),(1554,255044967753976253774043537433),(1556,881448370657337264749968695332),(1559,1693419988130267192),(1563,84626873547985631519580168),(1564,84627943571747290721992712),(1567,84626873538978432130621448),(1569,93391585839274183843061782),(1570,16711999657),(1572,1107989974220185766),(1574,11363446580123690835993),(1577,2150190453584401461496005454520324),(1578,262472608284849956897687650308),(1579,732891938021731965830582009881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695509 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23da0f5c6951231 0x4d407880ff0fae 0x42446d888d0052 0x2fac0f54109807e) (w 0xfc49180410212 0x4d601f8ad48213 0x40a026c0d50099 0x4d448c89230b5a)) (q (w 0x190c323891d11ee 0xa401f88bd0212 0x1a544d340298082 0xdfc3b3403f8052) (w 0x2672081c9930083 0x267c2c388cf0232 0x12744ac80411326 0x16942d0843d0caa))) (q (q (w 0x426250882b01aa 0x3e4483831d10e9 0x128441580f101fe 0xcac08488ec8233) (w 0x247c01f89870232 0x34402041098052 0x20ac4ac88511326 0x128424e8331133e)) (q (w 0x42401f898717d6 0x247c2d285a1087a 0xb1c342403f8052 0x1e7c3ed84750a96) (w 0x18ac5ff40418eda 0x46619588ec8213 0x10f427a80410212 0x18b42d285a30b4e)))) (q (q (q (w 0x191c4838643133a 0x197424e89588083 0x169c21e81090f3e 0x261c08c85a50b46) (w 0x191c4ce89070082 0x247c01f862d0c86 0x29415d40298052 0x1065e88028807f)) (q (w 0x280c392852f08bd 0x26ec3ba876d0d7e 0x354315843d01fe 0x4d631c880e8233) (w 0x7ae09683c1106d 0x15942b181331191 0xfbc10187248267 0x18ac32080ff009a))) (q (q (w 0x15d44d0420181aa 0x190c41484a312ae 0x157c105882e8407 0x10401482030ac6) (w 0x8463e189848407 0x80c108856313d9 0x10432180290c9e 0x79e32181e68407)) (q (w 0x15c441784a312b9 0x15a446942258ad6 0xa443f140cd819a 0x5ee0b4817b06ce) (w 0x15a41cf823f11e1 0x128c5c085db0416 0x79c11280cd1422 0x80c020802908a6))))) (q (q (q (q (w 0x27b42b48258819b 0xa432780cd0422 0x502066c0410c86 0x191c321890503ca) (w 0x271417581ea8283 0x1da43af88eb0dc6 0x255c1bf845f0cb2 0xcc442780d1093a)) (q (w 0x241407f8141130a 0x191c3218029087a 0x50631380cd0082 0x22ec19581e51171) (w 0x157c47841e58c8e 0x15940f283f10656 0x10406681410ac6 0x23c08c41e58052))) (q (q (w 0x11842de81330ac6 0x5042b1855f03ca 0x104323862d0052 0x2ed4475408f819a) (w 0x233436685db10e6 0x12744ab89a10b06 0x79c4c28331109e 0x114c48288a91322)) (q (w 0x242a099c6470c86 0x7f445f82130402 0x4cc323856b0b7a 0x15a41f884608283) (w 0x18b438a88bb1216 0x5040998647117e 0xa402080cd011e 0x238424e86828283)))) (q (q (q (w 0xa419588f10ad2 0x23c099814103cb 0x23e0208029019a 0x248a066c55f1245) (w 0x128c099c9130ad2 0x190c48e80291032 0x248a0a0c041011e 0x190c48e80290ad6)) (q (w 0xa20f3c041011e 0x104321891d019a 0xbac09a40cd811e 0x30c2cd8128826b) (w 0x73402182c100a6 0x1dd4371813511b6 0x127448c84f51376 0x22f4066891b0266))) (q (q (w 0x23dc0a080ff03ce 0x191c45f808f123a 0x104304862d0c86 0x269a020c0290aba) (w 0x267425189590ad2 0x20da021c55d14a2 0x1c9c3b682cf0a8e 0x10f414c82eb0212)) (q (w 0x241c0f280ff0c7a 0x29444ce86550c8e 0x169448f80431056 0xa42ae80410b4e) (w 0x10608281368053 0x10e166867d1375 0x4047c0290391 0x65c2678856819b)))))) (q (q (q (q (q (w 0xa6402041099212 0x56a099c6410083 0xcbc1d485af1642 0x10c080820e826b) (w 0x28a41e589db0992 0x1c844e489c51566 0xae447c87190e3e 0x215c033842f01b2)) (q (w 0xc7c1988295152a 0x10414c887b065e 0x235402488b3087a 0x10e315800100ba) (w 0xae443d8ba70e31 0x364078810f052e 0xea442b82671662 0x10c486864b0662))) (q (q (w 0x18e4459862b1366 0x402e88d50092 0xcac47940438342 0x26344f680430203) (w 0x268c41881ad019a 0x1502021c0290002 0x27b2066c53d030e 0x6dc09d408f811e)) (q (w 0x117c1bc82bd026f 0x280c198885701b2 0x26ec3ba876d0d7e 0x21ec48681050532) (w 0x266405a80d70e9a 0x26cc2c1857511aa 0x10f40e4898d0342 0x18ac01488b31062)))) (q (q (q (w 0x15d44d9413b8c72 0x4ec04741419332 0x4ee01489a30086 0x61e1c781d10a81) (w 0x26320cbc5831365 0x4ec08041ad8392 0xbb4020413b8052 0xaac5ea40418c66)) (q (w 0x1e4c09d41e58b5e 0x7ae59c8b9e83cf 0x1032100c0ed1185 0x8040f386910d1e) (w 0x88a101c0430276 0x23ea105c1990966 0x21a40d08041026a 0x225405a869112a6))) (q (q (w 0x6410580791266 0x1574101832f063e 0x4d60f3813b0086 0x2682101c6911309) (w 0x80a108c8cd0b02 0x10448280d70342 0x22a410880b510e6 0x79c09d8043026a)) (q (w 0x225403c8198826b 0x79e19582348333 0x4ea0ccc1991021 0x9fa09ac13503ce) (w 0x242a0f3c5af021a 0x1c43bc81e70082 0x2d4259803110f2 0x6441788af11e2))))) (q (q (q (q (w 0x3024195831f065e 0x4d42c2857f11a6 0x10e09d80430aba 0x269a038c0190415) (w 0x1c209ac8cf0b02 0xcbc18f813500f2 0x15744ce882b12b2 0xa402189ab0002)) (q (w 0x1c42bf89a680e3 0xa402189ab0002 0x35c0d086f88087 0x165c47880411216) (w 0x2d44ae899710f2 0x157441788d30332 0x15bc2b385610002 0x106021808f0002))) (q (q (w 0x1c60ab80850105 0x6844c684f50211 0x141460c4079887a 0x9f42d7887b121a) (w 0x26ca041c33d1166 0x21646a805d0ad2 0x1d1c13381251219 0x10bc45583cb01e2)) (q (w 0xd9c54a89b300ce 0x1b544c68beb0106 0x15c40fe839f087a 0x215c04288f300f2) (w 0xc7c198832b0752 0x26ac0208043065e 0x1e601488b31062 0x10403c856d0001)))) (q (q (q (w 0x12c43d40418086 0x10e0ce818b131a 0x201c3b486e3038d 0x21ec4f8819314de) (w 0x10f40218857013e 0x48c157830301aa 0x13d404040438c72 0x882025c6391356)) (q (w 0x12c08c834b00a6 0x17406a80ff05d6 0x1eca025c6391356 0x1b2c15c890d052e) (w 0x5d409886db142e 0x9f41b38a9500c6 0x268c021809f10f6 0x22cc1d4831f065e))) (q (q (w 0x18ac19888571516 0xa4195830311e6 0x228a03cc0410246 0x82c018890d03ca) (w 0x164400c84b30096 0xcac479807911aa 0x22cc020832f063e 0x12e01489a312be)) (q (w 0x13631e81e10099 0x99a02ac0c500a9 0x18f402a807981e2 0xea4129804d121a) (w 0x26ac4a388f31166 0xcac18183311516 0x19845f340558246 0x2a3435183f7053a))))))) (q (q (q (q (q (q (w 0x1c6438f8a17138a 0x288c15a8387070a 0x18f421e8523037e 0x78c0c640818c56) (w 0x10f404083ef1162 0x1e42e4862b0c7a 0x15428084fd1366 0x2cac026890d0086)) (q (w 0xea412981230606 0xcc454588f31166 0x1044d589470656 0x6b2021c0290096) (w 0x2a2c04f887b0d9a 0xcac19888570082 0x177a026c0291166 0x35c512816901e2))) (q (q (w 0x14c5878baa80ab 0x27c411180f10a0a 0x16bc0f68a2502d2 0xbac48681c901ae) (w 0x174259855d009a 0x12c4d5804311aa 0x22cc1d4831f065e 0x23cc02083311516)) (q (w 0x1452021c0290656 0x280c55785f1053a 0x17c02b820d0d7e 0x24dc1a587750eda) (w 0xc1430e8633087a 0x12e06a80010af6 0x1361b5836913f1 0x265a029c581115d)))) (q (q (q (w 0xde400d81d3180e 0x1c84514845f0a2a 0x4d407e80f51162 0x187421e804b0422) (w 0x16042bd81fd0aba 0x42b7804d04a6 0x42c088f1060a 0x147c1e885588037)) (q (w 0x242c339864b03ea 0x149c4078195135a 0x265c4a188791316 0x15743198211026a) (w 0x2a2c04f83a9065e 0x416583310656 0x6c27684f511e2 0xcac1d480ed1516))) (q (q (w 0x15bc029832f0662 0x7f4182857b0b02 0x11c03d401b8002 0x1c9c29587568097) (w 0x19f433b8c17147e 0x10f414c80ff0c66 0x1dfa029c61d0002 0x1a3c457405786a6)) (q (w 0x17e29481ea80bb 0x24ba03cc1ed0ef5 0x15cc31988f10232 0x42ae852900f2) (w 0x23c4029892e8103 0x17c25980790102 0x42ae85290ae6 0x269c40740539516))))) (q (q (q (q (w 0xbd402fc68f11e2 0x16bc02a40798c66 0x2f5202ac633164a 0xc411180470866) (w 0x16bc0f68a2511d6 0xbfc47888d90ace 0x1574026807900aa 0x22fc02f404d8002)) (q (w 0x15631982c305ea 0x218a02fc71b0569 0x87c0b480f1036e 0x16bc0f680d7144a) (w 0x1e6000855d164a 0x1e2040c5cf04b9 0x13d402a808105fe 0x2ac259804d0a0a))) (q (q (w 0xc7c19783a900a6 0x2a2c229812300fe 0x6c02e832b0662 0xb9a00dc0430082) (w 0x114c12d40438afa 0xa400d812308d6 0xbb4600401b8082 0xa400d8b568083)) (q (w 0x260a014c6990037 0x194c238404d8d32 0x1b8c4e280eb08ca 0x10f43b4875f1406) (w 0x5dc4a640538c72 0x11c407e840e80ab 0x83c31c843d08ee 0x285c4e282b9053a)))) (q (q (q (w 0x132409886db0db2 0x6a03cc62b02ee 0x1a5c00d408196da 0x6c24e8a388107) (w 0x20c46940858102 0x19d430589ac811f 0x1a5c24e898a813f 0x512055c0290036)) (q (w 0x175405380cb009e 0xbcc0ad81f50b7e 0x8cc43c890b013e 0xc242c3817101ba) (w 0x269c4a18997105e 0x6c17b846b115e 0xe5c06640b589ce 0x2d2065c007018b))) (q (q (w 0xbdc02183bb0106 0x1284040843d0036 0x1e44ed40438102 0x4c436d8a031106) (w 0x2154417806902ee 0x1a5c31589a71286 0x10c03cc01b0942 0x10e040801b05ee)) (q (w 0x1c6427e89c50ed5 0x1df44ed88b109b2 0xdec1c086b100a6 0x8ac5a880fd01ea) (w 0x15c41cf806904a6 0x250c4d0882f0612 0x19a421e88af134e 0x6c34b81510c56)))))) (q (q (q (q (q (w 0x10c03c84a10a26 0x10e00d82f70102 0x14e00d86970375 0x28ec04084a10086) (w 0xde406640438036 0x21402184c680f3 0x28d400d40438036 0x26413888c08107)) (q (w 0x100412840998136 0x2d61528c228137 0x1cfa066c5750b69 0x187c02040dd8c82) (w 0x3ae1b689e08083 0x902084c63d0cc5 0x187c5cb411986d2 0x4d631383ea824b))) (q (q (w 0x95a09dc1b304ed 0x32400141458c42 0x32604982c48007 0x2620b8c36b041d) (w 0x24c1ad409984d6 0x63631e8bb28317 0xa8a0ccc6271445 0x5e40bd41bb819e)) (q (w 0x71e3138ab682f7 0x2920e4c56317c1 0x158c08440a585d2 0x74e03487368213) (w 0x20920f2c37f0aa1 0x7920f3c82f0d2a 0x1a5c4cb885500aa 0x1a421e8587066e)))) (q (q (q (w 0x15633c801b0602 0x268445787f10455 0x10f402a86970c8e 0x2d3c00d830100d2) (w 0x29c4ce40558036 0x117c1cc81711326 0x3742f4883703b2 0x27244e281e50592)) (q (w 0x1b6c36c84fd1406 0x3fc0e984470696 0xc040348055067e 0x15631c801b087a) (w 0x15400d84a103fd 0x15c44d040558102 0x15404740dd8b06 0xf202ac043010a))) (q (q (w 0x2162ae859912b2 0x11ac22980290561 0x144c1d3408f8246 0x21600d8085011e) (w 0x214047c02913d9 0x1694300408580aa 0x305c0af872d0b4e 0x10f414c862b0a06)) (q (w 0xb0c45f833f0c72 0x23820afc0ff0d32 0x1a640af88e7093a 0x214047801b0cd2) (w 0x2b2c205806c82e3 0x5dc3d48be516b2 0xc3c3138337108a 0x1a6405589590bb6))))) (q (q (q (q (w 0x114c33480ff05de 0x22fc32081fd087a 0x23c00d833f0586 0x1b602a8171010a) (w 0xf42d085a50205 0x23e1f9803c810b 0x271454688370782 0x79421c875f0eca)) (q (w 0x3fc21e837f0c4e 0x158c0b040ab85de 0x5842b4890a8207 0x5c600d803d0cf2) (w 0x5c60b88679120d 0x10f42ae85950109 0x5c40af84c6810b 0x57e00d80850cd2))) (q (q (w 0x40e00d80850205 0x5c64d38695130d 0xdba0f5c569105d 0x20ac01e81eb0a26) (w 0x1b40af80810942 0x262a0afc01b00aa 0x2a3404785750052 0xdfc31381e50eca)) (q (w 0x176c026801b087a 0xa600d84530776 0x40c2b180ab1051 0x1d94546808f0036) (w 0x10f41bf862703ca 0xbbc397404d8036 0x240c4138991109a 0x12846228337009a)))) (q (q (q (w 0x57c2ed80290cf2 0x15403683bb010a 0x1fd2014c4530036 0x2f8c15e404d886a) (w 0x1b6284851080ab 0x1532014c0290105 0x17f4563408596ea 0x23e07f8641094a)) (q (w 0x2152055c7af104d 0x7fc00d80d10d2e 0xa419b84a10036 0x147a021c0430102) (w 0x7fc40c4103886a 0x7ae51c891282bf 0xa2021c0430105 0x1284040405380a6))) (q (q (w 0x12844f5405380a6 0x127428980290f5a 0x213a0ffc08100a6 0x20aa101c82901a2) (w 0x158c3d5803d01fe 0xf5c0db82030156 0x19e430483370582 0xa406184a10caa)) (q (w 0x127422985db0036 0x10c0298081188a 0x1acc3cf402983fe 0x264c084862706fe) (w 0x157401e85a3133a 0x176c62281ff0052 0x114c00d8081093a 0xa6041804300a6)))))))) (q (q (q (q (q (q (q (w 0x6a01ec7bd1185 0x232a00dc0290d26 0xf63de803d0af2 0x10e0768ba50401) (w 0x14e4ae856712ad 0x239c03481bf15ad 0xaea040c8c91306 0x20e14e80f510b6)) (q (w 0x262a055ca170f71 0x4264b680ed892a 0x12544b641ff9366 0x245424a89188403) (w 0x226437542038036 0x6fc14f8b670a36 0xe92106c96712ca 0x1b7c4e286ad0e8a))) (q (q (w 0x17cc2ff829b0db2 0x6fc03480810262 0x260c4c389530c52 0x20600d820d092a) (w 0x23ec03481390d81 0x1baa040c0811206 0x5ac3fb886b00ae 0xcc4423420d82ea)) (q (w 0x8364b2820d041f 0x5ac3fd82fd10dd 0x67c108c8a102ea 0x2402106c20d092a) (w 0x20410688fd092a 0x20600d81090406 0x1eea084c1391331 0xe0c54683cd0bc6)))) (q (q (q (w 0x1bec15d86af0e3e 0xe9429280f50536 0x1d24477812d0436 0x18a40df86db0e06) (w 0x251c4d589990212 0xb82084c58300d2 0x8f2101c1b30362 0x25c0b3420d83ea)) (q (w 0x98c11e40978a1e 0xc402388ac8443 0xd941058a2505ba 0x192c18f83a906c6) (w 0x311445980d703e2 0x110c0668754808f 0x4ea066c47511be 0x111458c405780ae))) (q (q (w 0x304c1c48475068a 0xb0c45f8641138a 0x18a45d0413b81fe 0x1b840e98b1a83e3) (w 0x6c4b782130e56 0x111401f420b91aa 0x13d41a084750bda 0xb3c0ef82c3117e)) (q (w 0x1e201fc2990c82 0xed42c183c9000e 0x7fc2ab8399082e 0x260c2938587014e) (w 0x2b9203cc3bb0c86 0xdf43c741ff883e 0x11ca112c3cd0796 0x3fc1c4813b008a))))) (q (q (q (q (w 0x15dc4aa4045938a 0x245209dcaa512ba 0x294a115c8470662 0x76c530422d888a) (w 0xa1410c41db868a 0x41e0838ae08463 0xae211fc5af04fd 0x271423a89d70bda)) (q (w 0x90636d86d9142e 0x2f5c07c80cf182a 0x4aa122c2af1062 0x131411242418482) (w 0xf2c28c83830736 0x15f4033842d044e 0x3e4067824080cf 0x1b74395422585fe))) (q (q (w 0x89e0828c1705d6 0xd1c0828a7913b1 0x90609c86da820b 0x946403806512bd) (w 0x89a12bc2e90119 0xfc6094227868e 0x1b6450b89c9138a 0x954143403f8db6)) (q (w 0x1cc410b80670536 0x1ab4559878903e2 0x1b6c36f86e3142e 0x7c65598b6080cf) (w 0x19a02fc05f0261 0x33c0988b670106 0x1a42be81bf0c52 0xb3c2fd808480cf)))) (q (q (q (w 0x9040e94083958e 0x90644d8558810b 0x74a12ac01b15f9 0xfe07f84f5007e) (w 0x257401f80cf0595 0x269c12b82550932 0x19a01fc8d31246 0x269c4a182cb02f2)) (q (w 0x7c436f40679246 0x5e44028131085a 0x21e416582fd019e 0x161c4d08b35184a) (w 0x25740348067132e 0x20bc24c855d0426 0x242c323849b0caa 0x22bc49188d3007e))) (q (q (w 0x2dcc23584f50d2a 0x1bba01fc51316da 0x5ec5e64067865e 0x305c198833d10aa) (w 0xe343ba872d0dc6 0x126459a80ff05d6 0x48c62289a108d6 0x144c5b6892304aa)) (q (w 0x2dcc168803f0d2a 0x3e4033887882f7 0xa033c8af01e2 0xbf43578879088a) (w 0x1944ea88050df6 0x33c094805900c2 0x1b8c48588af1286 0x2014032818e8007)))))) (q (q (q (q (q (w 0x2acc00188550336 0x6343ba87710ba2 0x148c0338473183a 0x19e417c81690aba) (w 0x9540bd890b01ae 0x12644d0895d166a 0x1a544578923188a 0xb4401f81fd09ea)) (q (w 0x2dcc289846b16da 0x23c2ff80828007 0xe1538002807f 0x1b8c35f88ef1161) (w 0x5ac11240598f92 0xcc23440678a0a 0x1a455a40338a86 0x19e31980668107))) (q (q (w 0x102047c17517f1 0x14140824041819e 0x5ee1cf818c820b 0x263201fc0ff007d) (w 0x7c6001818f9462 0xfe0f0839f007d 0x33c30f80591821 0x2154478804304a6)) (q (w 0xcc419584930752 0x250c4698beb0c66 0xca02cc8af134e 0xcbc195860b0c1a) (w 0x16441740338cea 0x7c40be84970d1e 0x215402088f080b3 0x8962218b888083)))) (q (q (q (w 0x23c448581bb0eb9 0x14a0ddc8af10aa 0xcc402040539812 0x242c0d481ba84ab) (w 0x6ee157861f0d1e 0x6ec3e486bf04a9 0x18cc34788f11822 0xcac02e84970f26)) (q (w 0x25720ddc1f100b2 0x19f424984730782 0x27143708c17113e 0x33c38c87211392) (w 0x23c419888550082 0x3fc19581bb0d1e 0x1060f884970f26 0x215448580670eb9))) (q (q (w 0x1a3c47883310082 0x125c3c9805d0656 0x1060be805903e2 0x215a02cc17b12bd) (w 0x214033c331019e 0x2fac418895f11e6 0x1e920bdc32b11aa 0x172423380590b16)) (q (w 0x6ee4af80ff0a46 0x5ee24b817b1331 0x11437080610259 0x33c15c87190e42) (w 0xa6407f833110ae 0x9565738c16808b 0x11442b867d019e 0x6ec17582990662))))) (q (q (q (q (w 0x20c44af89990c52 0x124c0bd81fd092e 0x1044d98697124a 0x1a5c492810103e2) (w 0x2d82022c0411366 0x1c24540821b0bca 0x119c1cf87a50f46 0x19c084417b80d2)) (q (w 0x1144cc81bf02f6 0x249424b883112be 0x7c45f589b30d2e 0x2494080804111aa) (w 0x19e02089b30d2e 0x2acc06683831619 0x1b7c1cd89bd138a 0x4a420e86db0db2))) (q (q (w 0x10bc19588f3019e 0x201c28280f900ca 0x5a40d189f110ae 0x257c03380d70352) (w 0x22cc4d589470006 0x125c41889990c72 0x7c44d98697124a 0x124c0208045121a)) (q (w 0x8b4052404583e2 0x271433e8341056a 0x1b6460b8107142e 0x33c0e9820b0db6) (w 0x251c14c833110ae 0x20c44af86391356 0x26cc34b8925092e 0x23cc46a81f117d6)))) (q (q (q (w 0x8e42a040678082 0xde429085e50e02 0x271c02c88ab112e 0x13b4036887b01f2) (w 0x172446a806917d6 0x10ea02cc95f073e 0x1054052c3a9012a 0x107c45580f102ce)) (q (w 0x27c443d851f06a6 0x257c49289b31166 0x22ac0ff8478819b 0x164066850501f2) (w 0xc2a2839f0b3e 0x1a45f5804509c6 0x26cc34b84971062 0x10446a895f03e2))) (q (q (w 0xcc4122885680b3 0x18e4276806d10f6 0x336282824480db 0x53c1f286eb0875) (w 0x2640b281670176 0x147c1a983a9063e 0x215c06689f110f6 0x149c325806d0662)) (q (w 0x19c48680591346 0x138c001846b11e6 0x125c02286391166 0x7c44d98697124a) (w 0x1a5c492832b0082 0xca02cc0411366 0x138c02c85bf0722 0x26cc34b892503e2))))))) (q (q (q (q (q (q (w 0x21ea019c0450082 0x89c49f40598d9a 0x20c4459805980b2 0x249419588f3092e) (w 0x1074455873c80cf 0x3e40678065085e 0x68c4f88857100e 0x22cc06b81a902d2)) (q (w 0x19c486406d924a 0xcc19588f300da 0xc4af84971062 0x26cc34b892503e2) (w 0x7c424980450082 0x23cc02c890c8067 0x23544d1832b008e 0x125c2c185691062))) (q (q (w 0x24944d988b312be 0x1a5c01984930aba 0xce0f880411366 0x632020c0cf033d) (w 0x11607f8c170cfa 0x126c41280410109 0x232419588e704ae 0x11e00189830066)) (q (w 0x1cb424d80451049 0x1724233839f0f4a 0x311447389850a46 0x262c01980470656) (w 0x11600189531306 0x151417d80410101 0x2324195859d11ce 0x126c412865506ba)))) (q (q (q (w 0x1fea023c9010c8e 0x1e8443782fd1622 0xe7c3d18a8114ca 0x11c622898508ce) (w 0x114480849b104a 0x254c45080331316 0x2462022c0031306 0xc022804796da)) (q (w 0x16624d8824808b 0x7640f080791309 0x1b7c4e48ab3059e 0x193c00d846b0db2) (w 0x239c14c86411192 0x19c02081d280cf 0x2324034852901fe 0x21ba020c8e70426))) (q (q (w 0x1fec44b82fd01f2 0x2acc5b0842f0bc2 0xe7c45086d90dbe 0x33c108813080cf) (w 0x24040ae8067033e 0x84c46480690082 0x114294898b00b2 0xc473803312a6)) (q (w 0x10600189190656 0x9f40c9829106cd 0x1b64047886f0ff6 0x225c42582eb044e) (w 0xcc40e588e70b92 0x1814195839f01fe 0x19540ae8901104a 0x1042ca896b0936))))) (q (q (q (q (w 0x254c45080331232 0xc4c580450a52 0x106019849916da 0x10400185751315) (w 0x262c2b4815c808b 0x1040198003008a 0x10424c89528083 0x246a001c0330006)) (q (w 0x15ac4ab40418d2e 0x2332022c0dd12ba 0x11446988c30ad2 0xcc24a800280b3) (w 0xce5bc89648007 0x25b2033c01b0006 0x1e64b7806d8d1e 0x28ba047c0030036))) (q (q (w 0x190401f40998bfe 0x214067820e807f 0x231400d800312ce 0x2165f580030036) (w 0x2084042832b11c5 0x216001801b0942 0x33648a869712d9 0x6c047894f010a)) (q (w 0x202042c0670006 0x16742a2822b019e 0xd7432a832b11c6 0x23142be8beb0a26) (w 0x1284410864712ce 0x23c033808511fa 0x33400d8003129e 0x2452040c0030036)))) (q (q (q (w 0x128441040858d2e 0x1e8c53287a101bb 0x2264366886b08ce 0x25b4622896912ce) (w 0x25b404280030036 0x253c033808f0102 0xfa040c01b0006 0xfc06e41078ae2)) (q (w 0x23c4b6858317d6 0x6c462894f00ce 0x2ebc4b4403f8006 0x6c040808f007e) (w 0xc74435403f8006 0x10bc45580f101f2 0x1bac03489690fee 0x12843238821175e))) (q (q (w 0x25b42c1803f11fa 0x19c040894f1132 0x23c001801b118a 0xfe00d8003019a) (w 0x376001801b00d9 0x25a4435839f0209 0x6c44c8c450d9a 0x23f441082eb019a)) (q (w 0x176c4b588e30942 0x19c01f80dd12de 0xc00d894f0102 0xc24e808e8007) (w 0x934016400380ce 0x11bc120402d8152 0x15fc42a403f8732 0xe7c5514067908a)))))) (q (q (q (q (q (w 0x23e1bc82068103 0x2a617f80cf1835 0x3361cf84f91241 0x312206ec2850d9d) (w 0xe542a141058c96 0xc04513410983a2 0x16ec2ff8198829f 0x5760df857d06fe)) (q (w 0x5c20b2c22f1355 0x2cbc32841718916 0x5960b8816482f7 0xfca0b8c11b012d) (w 0x5944bc418d86fe 0x67e522845c82cb 0x2c520ddc63b17d1 0x2f6405140298052))) (q (q (w 0x2b8a051c62301b2 0x1a5c4be41cb84d2 0x170a0ffc91703e3 0x52a103c66507be) (w 0x1a3c4be414b8476 0x5ea107c01b0417 0xc4b142118c5e 0x8b600189168457)) (q (w 0x23a2117c57f12f9 0xb7a11cca910d76 0x6d430b423b86b2 0x68c06b41b38366) (w 0x1a403288b90fda 0x20f40b5862f02f6 0x906470885f110a 0x8f20a5c0150295)))) (q (q (q (w 0xcbc122c5af16ca 0x52405f8481076e 0x52c188800f0176 0x1ae41f28195033a) (w 0x141c244844d0c9a 0x2fc12283b68177 0xc441f2800f0292 0x19341ef847f14fe)) (q (w 0x137c35c84890cca 0x120408b8310817f 0x113432686b9017e 0x2940b340bf8a0e) (w 0xf7c1f283530236 0x29419880be814b 0x141c26f851f0912 0x113432686650366))) (q (q (w 0x6c47240a58176 0x14ec0eb40bb91c6 0x12c05fc223043a 0x7b451281590cea) (w 0xcbc1b183650752 0x29433284df0656 0x2fac0d081a3032a 0xbfc32388b28097)) (q (w 0x15e4088057110a 0x1cc04e85d704e5 0x7b45128159017e 0xcbc1b183650752) (w 0xcac1f2864b0cea 0x654052866509be 0x47a04ec1a10346 0x56415580bf00e6))))) (q (q (q (q (w 0xea40f68a2505ba 0x19d4197836306ca 0x12c04e80738656 0x137c1958beb00ae) (w 0x6840ca80a50cca 0x15e14b8a1a8097 0x7d407882dd024e 0x15bc0bd4127847e)) (q (w 0x49c4bb86310293 0x231c067861f00c6 0x21243fc882312fe 0x68c0b4832b11ca) (w 0x684039849d0096 0xd8c19780a5032a 0xc33284df0752 0x33c031814880e7))) (q (q (w 0x25fc46389770c3e 0x239442487f91046 0x18b4325809d0006 0x294195849d00e6) (w 0x12c0d081a302d2 0x187c117821080e7 0x7641428794813b 0x165416e897d118e)) (q (w 0xf9c15c8975052e 0x18ac09886db142e 0x191c32a896306c6 0x19404e897f092a) (w 0x1fe44118951019e 0x29419588e51092 0x12c0d081a302d2 0xc44e404b8006)))) (q (q (q (w 0x12e052804b00e6 0x4c2039c0a50415 0x8540ba8b3100ae 0x229c41183a90c56) (w 0x127432384a112c6 0x1fe4039897f092a 0x35c5f588c70dd6 0xcac44e88e51092)) (q (w 0x12e001804b014a 0x15e44e801b1131 0x1e2025c3310095 0x1ce00189630916) (w 0x1254105848312fd 0x1ce00180730906 0xc04ec20b12fd 0x532052c483092a))) (q (q (w 0x45c16f80c1069a 0x52632682ab089e 0x52e1b18a250751 0xdfc586416781ae) (w 0x266440389b312be 0x2acc3e382390356 0x1b7c3708a03137a 0x1fb20d0c1290db6)) (q (w 0x2fbc47041ab97de 0x6ae12881ab00ca 0x68449d86271331 0xc40298a188343) (w 0x2fa018c55d0fe6 0xbfc15c407b80f6 0x68205fc61d046a 0xdfc59941a1981a))))))))) (q (q (q (q (q (q (q (q (w 0x115435a83348367 0x107403883a30992 0x342178b0d0806 0x6cc4cc85bf1366) (w 0x257c31581a11346 0x23cc4f88857100e 0x2acc03d80bf128e 0x1b7c3738a17137a)) (q (w 0x6ac09486db0db2 0x16c4244847f0062 0xa5c309851d176e 0xea412981ed05ba) (w 0x474197836306ca 0x2a2c0a4816701e2 0x1bac0b4832b00fe 0x144c0d480af01ae))) (q (q (w 0x594229804b06ba 0x122c32680730036 0x15fc032817a8063 0xc402e88b280e3) (w 0x122c3cb40318916 0x157410f40318062 0xad42f981b70152 0x4ac36d8a170572)) (q (w 0xaac185407b85fe 0x191c4b582dd03ae 0x3c40ac807b12fe 0xd941d4814b03da) (w 0x2394315832f06c6 0x21240b480d10656 0x208c0d480af01ae 0x1cc00d8031113a)))) (q (q (q (w 0xe8c2f98b068063 0xae415a802b18a6 0x220c51687311162 0x1b6c36c8977142e) (w 0x5d43158131024e 0x21244728a8b04a6 0xcc419583a90b5e 0x6c498889d065e)) (q (w 0x19542ae86eb0ff2 0x231c24e8951053e 0x5940188beb1046 0x1cc00d889d0c8e) (w 0xae039801b013a 0x67a03dc3510751 0x2be50b80a99406 0x268c0f182311365))) (q (q (w 0x59431581271162 0x251c32680730036 0x285c03d802b0916 0x4c436f86ad0db6) (w 0x18c0188beb02ea 0xcbc1d4810104a6 0x1cc198885700ee 0x122c403802b0916)) (q (w 0xd4c0b840638056 0x22cc375806280ef 0xc446a802b0916 0x90a031c02b0916) (w 0x1ee46a89b30b06 0x18a05fc19712bd 0x122c018883100f6 0x1dc43840638056))))) (q (q (q (q (w 0x5a40ba816b0ffa 0x213431780d102f6 0x1f0461740778c3a 0x2a2c22d807b9406) (w 0x290c54840d78c3a 0x35e545861d01ae 0x1de4aa806900ed 0x1ec4f4410181ae)) (q (w 0x40441d88c31196 0x1ee01e861d17d6 0x8544098a43104d 0x18745f5807b102a) (w 0xc4039832b007a 0x139c26080630056 0x1d4419580d680f7 0x139c03d80b10f0e))) (q (q (w 0x2fac02584c109ca 0xc4031803d00e6 0x18bc09c861080f7 0x2c64098827102a) (w 0x222c2868195179d 0x4e4540824111c2 0x85405887c10f8e 0x187401e807b0656)) (q (w 0x2fac015806300e6 0x18745f58c2f0062 0xc40398063007a 0x10dc286851e81af) (w 0x5d40b587fd10e2 0x18bc034817b02d2 0x35c4aa884d0ea2 0xcac10a80b10096)))) (q (q (q (w 0x1cc30e803d00f6 0xc45f5802b00c6 0x18bc1bf882c80f7 0xf445c88c31196) (w 0x35c03b807a8203 0x2fac10a80b10202 0xf4039861d0056 0xcc4018832b00c6)) (q (w 0x1f9460a87e6807b 0x1f243718c1b1796 0x46c31787930ca2 0x83203bc48101e2) (w 0x1ee293855b0362 0x6dc01c824b00ed 0x1afc44182b506f2 0x18bc32887c90f82))) (q (q (w 0xcbc045807b0b3e 0x104c208807d063e 0x2fac28f8043086a 0x18c30e848b0c9a) (w 0xcc410a845300fe 0x1cc018803d0656 0x1de015850b07b6 0x22e55d88a71185)) (q (w 0x18bc021879302f6 0x2fac03b81690346 0xcc410a80630c3a 0x1de03980310656) (w 0xad444181b7011d 0x16fc3e487c10d7e 0x204c40f8787024a 0xde435f85d2811f)))))) (q (q (q (q (q (w 0x1574328882d0f92 0x27e30e832f013e 0x1c42058c62f00c5 0xdd41bb867117f6) (w 0x4c00b800d0086 0x23c04f85bf07da 0x2fac02580770162 0x854031802b0c9a)) (q (w 0xc401e832b0662 0x8ec1d4403d80e6 0xd4c08d816313be 0x1614120850d032a) (w 0x205444288b911c2 0x12c1988215007a 0x1874015864d17d6 0x1cc018832b00c6))) (q (q (w 0x5d404b87ec807b 0x5ec0ca83530236 0x18bc2c280690482 0x22e401388e1107a) (w 0x18740158beb102a 0xf4273821500c6 0x9e03980310656 0x1f243e086bf0151)) (q (w 0x10c30e862f0ca2 0x139c10a802717d6 0xc4195803d0982 0xac244807300c6) (w 0x1e400d809c804f 0x9c015c4a1091a 0x2432013c027092e 0x8d44794031964a)))) (q (q (q (w 0x12e0018a08807b 0x113c15581170181 0x23fc00d88fc80c7 0x1de001897080e7) (w 0x259409184870d16 0x2dc08f40798942 0x25e14c8254811f 0x2760ae85fb03c9)) (q (w 0x27e0d881b50ab1 0x15e24a848b00ad 0x2a6204839d0789 0x822058c5bf0a85) (w 0x15e34a88a100ae 0x1062060c3b70901 0x27206bc1b5035e 0x2874392409d81aa))) (q (q (w 0x2862080c1bf013a 0x54005805700ba 0x1a3c50c40118022 0x155413685d880af) (w 0x1a243bb405d8ab2 0x49e0348c38824b 0xfa41f1848b1705 0x15e02b801107ba)) (q (w 0x15c35e80030249 0x441f483dd07c6 0x74c55f81e4824b 0xbec0934129887a) (w 0x185c25e8016824f 0x150a0a4c527075e 0x112c18c414b8676 0xc0c4416381c2))))) (q (q (q (q (w 0x26da0b3c97f124a 0x234422c41718006 0x6263138a03137a 0x65e279839b08f1) (w 0xcb20cfc1e115b1 0x8cc2ec41a18516 0xefc154823c8353 0x1bb407b8c428357)) (q (w 0x2dc20d8c0cf05fe 0x111411241b580d2 0x26f429a87570382 0x75e10a89fa8383) (w 0x27141b08aff08e5 0x139c0eb420981fe 0x122c05d41d78982 0xb4447388f508a6))) (q (q (w 0x2ec24a88e28177 0x2bb405dc2d111ce 0x8463238a9c841b 0x276a0d0c1a1069d) (w 0x5b210fc1d3157e 0xe7419a416d8c92 0x2c5c5c642238746 0x64c04a802c844b)) (q (w 0x45c170402d8516 0x2fe204ac64d0556 0xe545ad419382fe 0x8c65228a6e845f) (w 0x280c3c486bf01b2 0x4343ad40d98f0a 0x91c110410d8222 0x22c0964221861a)))) (q (q (q (w 0x208c06788488117 0x2e600180b8846b 0x8e60e7824f0a7d 0x7d40ad826f05c9) (w 0x2f45a6423b8c96 0xc4c30b40bd861a 0xa94293864b017a 0x8fe45a8aa0817b)) (q (w 0x149c0fa82390479 0x8f2120c0bd002a 0x9042ab8239167e 0x149c3258015017a) (w 0xff45384015854a 0x176205ec1d1030e 0x8ee02783b10476 0x192c0fb87e90aae))) (q (q (w 0x1e0a120c527054a 0x54120875b0036 0x4600888ae8487 0x1fa2122c6871431) (w 0x7d40ad85d5076a 0x90c00381870856 0x149c11c415b8a4e 0x1ddc33c8244830f)) (q (w 0x2f40ad80150482 0x2f600882a50a4e 0x56e2a08add06e1 0x15540fb837303a2) (w 0x4400a85270aae 0x1de211cc64b017a 0x56c0e88125824a 0x7dc11d87e882b7))))))) (q (q (q (q (q (q (w 0x54152852702b6 0x2f611c80bd0022 0x44293801502b5 0x192c1d9835e82b7) (w 0x14fc19185c483ef 0x149c1b88b630726 0x74402b87788473 0x61c11e82390a82)) (q (w 0x192c2ac809f03ea 0x149c05e81f7002a 0x185c33885c4813f 0x14fc1c9800d089a) (w 0x61c1b981d10a82 0x7dc00a82a50c96 0x2f404f83af0a4e 0x6bc06b8bf4802b))) (q (q (w 0x27c1d680150016 0x149c05e81f702b6 0xc542df86188017 0x2541b9401587be) (w 0x2c1d985530022 0x161c45a89b2813f 0x113453640bd8016 0x341c980b081af)) (q (w 0x74405e80d70163 0xa94293864b013e 0x744058409f875e 0x2c404a80568163) (w 0xa94293864b01ae 0xebc1d9800b0aa6 0x1a6c5504057813e 0x2c2a98104812b)))) (q (q (q (w 0x2c2c380948163 0xc9202bc09f00ae 0x2c402b809586a2 0xd4c08f40578022) (w 0x192c5ea805105c2 0x2dc124409f854a 0x27c5ea82e10b5e 0xa9432586a7122a)) (q (w 0x2d408682e08163 0xa94325896f0162 0x2c2a980110b0e 0x25ec43b40b180ae) (w 0x25fa05ac2a5016a 0x16bc30c801b02fa 0xc5400882a50492 0x39401a814a817b))) (q (q (w 0x2dc04f837303a2 0xf942288617017a 0x2f5402882e1076a 0x161c2c482a50a4e) (w 0x2c0088553016a 0xd605880570c96 0x25b44be80011365 0x161c2ae8057006a)) (q (w 0x4541b940018016 0x73c17982e5009e 0x26ca01ac2a503a2 0x13e00585870172) (w 0x146152809517a9 0x1444be804f1245 0x13e00580110aa6 0x1442c386a702cd))))) (q (q (q (q (w 0x2c2a9804f0022 0x2494116869a80af 0x161c028804f00ae 0x13e00580110aa6) (w 0x42425d83ff0019 0xd40a64051845e 0x54234854309d2 0x24b40a484bd0722)) (q (w 0xdcc08b80e102c6 0x1124073861700a2 0x402783b3075e 0xa94293864b0aa6) (w 0x1ea000c00b0022 0x20c4ae4015967e 0x2cea01ac97d11a6 0x5f45a2404f8222))) (q (q (w 0x14600585870656 0xc6c19283270029 0x400882a50c96 0x161c028823e8003) (w 0x208a000c0010016 0x231a005c8210036 0x235200ac8c50036 0x25fa021c043017e)) (q (w 0x30fa028c96f0036 0xabc00f4057819e 0x1ee1788106803f 0x2a5a041c6270319) (w 0xba40ed409f8c8e 0x2d617881008163 0x27205bc6270365 0x189c614409d85f6)))) (q (q (q (w 0x2062b880808173 0x74a049c0930321 0xbac04b40bd85e2 0x2fe2b881b4812f) (w 0x4a2070c37f0311 0x18fc11240e585e2 0x22e091808a81cf 0x75a01fc46d007d)) (q (w 0x18f406641018246 0x41600d88b4819b 0x41e41980d511e9 0x42614c870d059d) (w 0x436434857f10f1 0x259a006c00d0249 0xae2088c9750036 0x45614c82eb0c4a))) (q (q (w 0x193400781170181 0x3062d782dc801f 0xada094c01b078d 0x60c5df879b0bfe) (w 0x27dc517414981aa 0xfc41b414b887a 0x79201fc9c50412 0x19e4487415b887a)) (q (w 0x2604250883301fe 0x1db43cf80cc82c7 0x2f240a483e7038a 0x20cc08380ff01fa) (w 0x18f4291839f1296 0x26bc00f80d30c4e 0x258414984a111ae 0x12544b8401f9336)))))) (q (q (q (q (q (w 0x163c2ca89a5003e 0x235c0b1855d0b32 0x6dc392401f9302 0x25ac4cf8835121e) (w 0x117c1bc82930b2a 0x1afc501862b01aa 0x15a43ba876d01a6 0x258421e89af145e)) (q (w 0x127441988d705a6 0x260400f89710942 0x7e2458495136a 0x28aa066c57d1841) (w 0x2602083c15d0bfa 0x1284419807b0916 0x12744b04149803e 0x149c01f41498292))) (q (q (w 0x266c38686d90b0e 0x2d406a862b024e 0x190c4a589af0532 0xfe21e80ff0c82) (w 0x2ebc4cd86c901c9 0x26044b8803f0176 0x12744b0848b092a 0x7a44938149134a)) (q (w 0x1284419801f0092 0x1eac3d989a4807f 0xc840c580f1023e 0x6dc0048007165a) (w 0x34452b81d510b2 0x191c41988b70186 0x266c05d82a51302 0x76401287d0800f)))) (q (q (q (w 0x3c407c82e10cb6 0x1c24559812d0102 0x56c3b487650dc6 0x266c149857d000e) (w 0x1a4323804903fa 0x1284419801f12c2 0x12544b8848b1302 0xfc48780bb054a)) (q (w 0xbcc19980e8800f 0xb8443e81fb0192 0x3c407c82e31682 0x41528833116e) (w 0x2024389887c804b 0x9d414081d9156a 0x86c10b8927167e 0x21640db8b2d0642))) (q (q (w 0x4b406180d114ae 0x28bc4e286d90e02 0x44d28571004a 0x22dc05d82a5000e) (w 0x243c323804903fa 0x7c4b08069007e 0x260421e84a11066 0x1e24a89710916)) (q (w 0x10f451789d3024d 0x12c42038334804b 0x2acc22f876b16c2 0x1b6436f8a03138a) (w 0xe7c2b8843d0db6 0x10f455c8080816b 0x12ac28083348103 0x280c4e289db0ed6))))) (q (q (q (q (w 0x2ee21e87490e8e 0x280c0c284c913b5 0x13f4238876d0d2e 0x26d4211842f066a) (w 0x10f428980bb16c2 0x4c41cf863d0ae2 0x12403489af016a 0x2041c086b10de2)) (q (w 0x252c00f84a11066 0x9407a80fd01f2 0x122c4c0801f134a 0x18ac250883301aa) (w 0x582040c49512e2 0xfc04085450b0e 0x41a01fc00712c2 0xfc4cd8293037e))) (q (q (w 0x25c421e800701aa 0x12424584951302 0x25842508833003e 0x1da42fe8ac8800f) (w 0x3540df809d02ba 0x28ac2fe8198803f 0x1e24e8006807f 0x2060038695131d)) (q (w 0x2760038105136d 0x18f407f81e10211 0x2743c840b58c56 0x2ee0038790813b) (w 0x30e352849b136d 0x30e0618497131d 0xcd2064c491136d 0x116c22e843f0882)))) (q (q (q (w 0x260445a80c881d3 0x30e0618971013a 0x116c0f283fb01d5 0x1a5c57c40c986fe) (w 0x2a3c2fd84050a62 0x2acc0f2827b1116 0x132450189bd0d5a 0x27ec36d86df09aa)) (q (w 0xcac48b81770262 0x189c2be89311302 0x7c472806906fe 0xeec09184a717d6) (w 0x224a07ac1fd08a6 0x5ac48b886d0d12 0x135c4fd817502ee 0x2394034837f01ea))) (q (q (w 0x48c2538beb003e 0x3d60fe84530776 0x245a083c6a112f9 0x239408381098652) (w 0x7f42538beb003e 0x41e1dd84530246 0x239408383371301 0x48c2538beb003e)) (q (w 0x41e0fe84530776 0x3d608380f51091 0x212406a810911c9 0xcdc424410781a2) (w 0x1a344c080f501a2 0x426180801f11ca 0x47e0fe8213003d 0x3d607a8109020d)))))))) (q (q (q (q (q (q (w 0x41e2e681dd0a95 0xf2030c0610799 0x344417403d841a 0xc9401e410990aa) (w 0x586195803c8293 0x26da07ac0f512c5 0xcb20b1cb3d0176 0xc4a8416786aa)) (q (w 0x6c345809c830b 0x626345898a830f 0x37e0ea80df0249 0x21e20c5c3290211) (w 0x27e07880f9013e 0x6364c0809d12e1 0x123c4c5818712f9 0x12644b64191893a))) (q (q (w 0x25b20c8c95d0322 0x1224249897d020a 0x6be0c88b728333 0x25740c881991365) (w 0x6640d7898a8333 0x47408b81248333 0x4760618832822f 0x3ba0d7c0030415)) (q (w 0x56c2d9837f0aea 0x254c4b989831192 0x6ce52e845a81df 0x263a03cc0791041) (w 0x6c4b941b5800e 0x74634f890e839f 0x24020e9c6a1121d 0x1cc00d848b029e)))) (q (q (q (w 0x7c01e81d308a6 0x23dc45d8baf1206 0x123c03941d3959e 0x74c47d86a1121e) (w 0x5820e9c45311ee 0x1cc24788fb023e 0x114c5d789031176 0x242c6228aeb03a6)) (q (w 0x6c344809c80e7 0x124447f41d39216 0x1ce039881703a6 0x121447f800303a1) (w 0x1cc47e890b1202 0x1ce03988fd092a 0x25420e8c9450cd9 0x1c0c06641d38916))) (q (q (w 0x47c48a82830272 0x212066c1d300d2 0xf401380cd01aa 0x9c020849d0006) (w 0x3342458014819b 0x122c00540cd97d6 0x31145d780cd0273 0x1a2400380730942)) (q (w 0x211c00d8848819b 0x334245833703a7 0x752066c689000e 0x2d043d981591616) (w 0x190c152848b0856 0x25420a8c1510942 0x25d40058963023e 0x47c0f54015802a))))) (q (q (q (q (w 0xf451e80850082 0x2ebc066815102be 0x9c2508c450022 0x1a24003849d00e6) (w 0x12844174041892a 0xf44ae811f010b 0x25b424e88d3132e 0x5dc4fd40cd892a)) (q (w 0xc820a8c4d701a2 0x56615280110f66 0x28454780c70111 0x16e4559813508be) (w 0xd436d86df1406 0x54442a815910f2 0x25f400d843d000e 0x269c4a18beb0916))) (q (q (w 0x265c1bf86270276 0x12744ae88d300d2 0x1e24a896d019a 0x25f40ad809f11b9) (w 0x1c491848b0316 0x265c5f5812300d2 0x12744ae82a511a6 0x21424a896d019a)) (q (w 0x1cc6228baf0082 0x1db426680e0800f 0x18e400d89bb023a 0x234c09d899715fa) (w 0x25740788a57036e 0x44c4be84f70946 0x24c08788791316 0xa9402780df01c6)))) (q (q (q (w 0x2d2a01ac82f0c86 0x248c020c32506a2 0x234c4c58011029e 0x2df201ac035054a) (w 0xd601a898b0006 0xc4da80070311 0x47c248882e809f 0x25b2042c48f12ba)) (q (w 0x234c4cb8085090a 0x1cc0038035007a 0x13c4be8baf188a 0x102027c695006b) (w 0x17ec01f4041854a 0x104023403f82ba 0x108c5ca40418022 0x4d40d384d307b2))) (q (q (w 0x3bc21e80a108b2 0x2a04514849112e6 0xeec1bf81450f32 0x6fc2bb8987126a) (w 0x279c4c188c90c52 0x742042c041007a 0x2263148c4d09ae 0x224425819b0341)) (q (w 0x1c8c38180dd0ff6 0x20940a982130156 0x1a842d98919010a 0xf40df85770022) (w 0x21646489830082 0x254c08f84911049 0x263c00d8973091e 0xf44648983010a)))))) (q (q (w 0x1c41c40418082 0x12144b94085809e 0x2594042898f0006 0x2ebc01a80730082) (w 0x1e6228007009e 0xd6001868d0369 0x106311862112cd 0xdfc2be81bf007d)) (w 0x13e0c28960807f 0x17640fc83db0195 0x39c5270d3a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127008962437301),(1,2072663),(2,1805979735667294212),(3,16711999542),(5,1139528367697231896),(6,981897982155833478),(7,569519521387309359252769267859),(8,163),(9,119860593524871),(10,5132014195067140420346216924758069),(11,119860593524883),(12,1040433780048076967),(13,16979255381),(15,30528513220555479965835289),(18,255041945365640239257001074710),(19,139103321989303),(20,136347495620693),(21,139103322144921),(22,62871669760833736603304081),(24,16644489270),(25,15034122324),(26,136895640821825),(27,584377824689863854081204355269),(30,1474612),(31,30528513220555479965835284),(32,125358553669749),(33,136352864993385),(34,126457259827241),(35,15033958496),(36,15099961385),(37,136347495702615),(38,8301976199304294498320),(39,117661166960712),(40,1139547059529613432),(41,126457259958377),(42,13171497715325808705556),(43,84626873647067022546313224),(44,126457260343401),(45,139095737630772),(46,9076843046387410649286),(47,16926916991623802107625480),(48,99135754491495030840303621),(49,968374535534575763),(51,900805695502098460),(53,15033958464),(54,14228070484),(56,20106967047816327436869298547765444625),(57,2821379145178566495952242187982254048210698408),(59,116556554756180),(60,136903425425432),(61,3800421132487614603289),(62,900812294652559497),(63,954862087519273109),(64,138555176222833),(65,13134563722822712729673),(69,693306874489548243302999048212),(70,11274756136),(71,7895918115861831000198),(72,31133566511758590756855830),(74,869299743725363362),(75,35062058781546488552169492),(76,12618036865012607639574),(77,130302598054029),(78,138546787311701),(81,37782068178775651660480541),(82,16980386005),(83,1121523316177813670),(84,7261914762440218286556985017573444),(86,1572989),(87,126034796753828090799890452),(88,11437512780696078639145),(90,1182079708474409180565062106234448201705005076),(91,107598382910852910686052425),(92,107598235323386772274618404),(93,16913473660),(94,84628017435285879810891796),(95,732891635790277066021579030553),(96,74356059173768746019111074),(97,16912687228),(98,42041541452770861791971978035911262340),(100,56494400865979539472231711412655800324),(105,6235476935654773530676),(107,9335160511064878801074),(108,106691983662512022141444125),(114,250090185208498719256916205588),(115,7261870192367526728186649626689543),(116,6896306499370610955911931900362758),(117,32039670540121858879045636),(118,136903492763744),(121,93696104730989123407650835),(122,64685353223780759960363033),(128,42041399456082688268701794324938170376),(129,8302034753246746378385),(130,8120885333),(131,886400735609443500039457857577),(132,702645112270397461),(133,212945636025492529259076435972),(134,900806795013726238),(136,1139536064413335652),(138,11363757329598631845908),(139,118209782145156),(140,30225949719762040749342724),(144,1121500773102297223),(146,9798992004),(147,84627943648308485461057558),(148,109957001945160),(153,3210116305583805472799),(155,1040457421158686757),(156,9335174021313534820376),(158,287233222348656069942127542292),(160,1117018059967373385),(164,106114550349876),(165,287233222164179615408371974164),(169,8264952076524132671509),(176,16980123700),(177,2064508),(178,876630),(179,869299742315896989),(182,8781695141208259223750),(184,136347764326487),(189,2454463750953809414853244248817672),(190,1572985),(193,107598678058758090038738980),(195,6510272597),(196,15033409648),(198,138552828133500),(199,16644833376),(200,16711024712),(201,84628386370167902683971601),(203,1967609157000026101533576614035464),(204,917576),(207,767558491468895913001538101270),(212,16040706221),(213,74356059173766546995822742),(214,16644833400),(215,16980295801),(216,36572035423901214126088217),(217,1481734860644581396),(218,138555176222816),(221,1396146124611641369),(224,20941159335382589571854621911774299336481496424048079925485574),(227,6896281739058667973788143892611076),(228,7261914757906635710466344683380773),(229,106114617499808),(231,1139533865389129813),(233,1139528367697264668),(243,15033630744),(248,14362001473),(253,1035923583082487942),(255,14362869846),(256,136904298070100),(257,135252212474006),(258,139101173719068),(259,139103523537115),(261,14362288214),(263,139102583201877),(264,9187446928742395822239),(266,810733705034899477),(271,19275672135992075313584050803642146836),(272,12819243170),(273,262474421489152474352848510994),(275,3209981195944106106905),(277,139102583947348),(280,6896781871368195558402707226337300),(282,7895909108658213396501),(287,16913465536),(306,2109568691251464602314677927723016),(307,869295345141809302),(327,869296994543485073),(330,8301904124665948029087),(342,837769598330101906),(345,2150098843603716468584700197396484),(346,1387139475112755220),(351,1835129),(357,139101173841948),(364,16912449633),(365,104465886920854),(369,1107989974220185750),(382,9334921796641302503569),(388,139099899183261),(395,100067639189659),(406,106114550349981),(423,7121267467951591915677),(468,139101174349986),(469,8523404684932469547160),(476,3481959),(499,126034243319974085051981849),(533,139100369043618),(557,1531274456545656852),(579,136894969708568),(599,12986944727088527310875),(602,3449173),(603,126941712488478997090025498),(604,1008928926910234782),(607,9335052421375286984858),(624,7121298995897762578577),(631,119687567288493311217205314),(632,14610298741271156064322),(724,84626873593021627793309703),(727,869299743725289634),(733,2109620692288900960889202582781972),(741,108203214796074095909396553),(748,16040706222),(749,9187509989583680348329),(762,869294245159436316),(819,1121500773102297238),(832,869294244757758097),(853,1751936540138848260),(854,3481897),(856,1787965337157812228),(860,1139534415481462938),(863,3547445),(869,1387155418165714969),(870,9335065917327406284959),(880,3514649),(881,3547417),(891,684608721716158485),(900,3547433),(904,36574359943347429649358868),(909,2531609),(910,3449141),(914,11363577185613537116185),(918,3547447),(925,10604191774),(945,2352987320683521518249789710565388),(949,12618036868861838114889),(960,9335169517714511872120),(969,10201538584),(974,2941225),(987,74659729681894429093699748),(994,136899466338400),(997,419247152002633911266214393359402937663492),(998,419247152002633911266214393357754811187206),(999,136897587052568),(1001,1121520013548372008),(1002,732894658104826098746225115161),(1006,14362320982),(1015,12581147876616525348872),(1025,136352327729265),(1037,9224493560170953719986),(1052,15033409632),(1056,16913268832),(1075,3136194219649335025689),(1097,869294244556046352),(1107,900803498021822473),(1112,51177630859696522371364061689178914822),(1114,2064505),(1119,1491011),(1177,125357748330601),(1182,8458066897759923964227587458506773),(1183,1139547058119573532),(1184,34155954825252360077754390),(1197,1265558228226711577),(1205,136904567087273),(1220,126456051982423),(1238,71335183677961894102401192),(1246,3416421),(1247,29319661174406345270697992),(1250,3383639),(1252,3383607),(1253,153521491862174761383691993096),(1259,1540282755446104086),(1268,102762421323924269040902169),(1272,9150310206077084893214),(1273,2531613),(1277,227806659411186194648897060872),(1281,3416405),(1284,138555109081185),(1285,2352987311010934225596850825756684),(1290,1107989974219931795),(1291,3416373),(1293,10367592617771425742868),(1299,68915449876284992429301785),(1300,3514709),(1302,3383655),(1303,12618036865013211799574),(1306,16643981377),(1318,2150190453584585897409895756611588),(1320,16712007911),(1323,100617461989524),(1325,1135023667215736916),(1327,9335097462319832735908),(1328,93696104730989123407880230),(1335,12544222866021097578525),(1343,1139548159443828909),(1347,136905171460325),(1350,3481957),(1363,968380035039142047),(1366,13422567496),(1369,3481929),(1381,2352987320683521464206593913700372),(1385,14362091606),(1389,9150553435095270719608),(1400,84627500849882925092773910),(1404,307042983687519092713074475052),(1405,108203214782563847118676038),(1412,12544348967910376710169),(1417,16644022392),(1418,16913465464),(1423,138555109081201),(1425,12544240884268099248148),(1426,12214804534),(1427,1121520015158984768),(1435,886400735277397600362601693191),(1440,1107986125795221654),(1444,108203214782563847118823462),(1449,8191178623676855869590),(1455,15033303105),(1456,99135754491495030974652441),(1460,886400735277397600362400391175),(1462,1835073),(1465,2031713),(1467,1572961),(1468,14227873876),(1470,16912351329),(1471,2064481),(1472,15301640289),(1474,7379566923722537549840),(1477,12544348966810663755801),(1480,16644374568),(1484,16912810024),(1486,11275083816),(1489,123156577525800),(1492,1121526065091354820),(1495,16711999717),(1498,3136194219649267900441),(1499,139104060407987),(1502,524947029663407545651055624217),(1504,99136086640974748669124625),(1513,12544222866020157857817),(1516,12581201906616571936788),(1519,93091568137788305277599773),(1525,15100870713),(1528,954848886466486293),(1545,124825059254943575884357657),(1563,84626873547985631519580168),(1570,16711999657),(1578,262472608284849956897687650308),(1579,732891938021731965830582009881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695509 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21641184a112e5 0x128424881cf12c9 0x114c09c40898936 0x24c24a88208127) (w 0x1f3c0da8089104a 0x121a049c68b0113 0x2b4a03bc49b00ee 0x1dc229818d0036)) (q (w 0x1de04984910112 0x1dc41786950111 0x190c2ea807280ef 0x1ce2c380070586) (w 0x21e2044c1a91359 0x24e4c5897d137e 0x3204fc03512e5 0x1a240da400d8026))) (q (q (w 0x25d2050c98b0027 0x5c00640ab81ea 0x34426b821e801b 0x245400d8916802f) (w 0x122c01a8962818f 0x246201ac91512ca 0x2ac4a840cb964e 0x3362458b6c8157)) (q (w 0x7c206ec0cb12e6 0x37606580dd0916 0x37400d80ad0369 0x121404f4035806a) (w 0xd601a84951232 0x6d204fc3290079 0xf401a88390656 0x5c194884c81bb)))) (q (q (q (w 0x259c4aa89751196 0x2fac2458077000e 0x5e5d78041188a 0x39419486890211) (w 0x5c03b8123000e 0x125424e832b036a 0x17d401e803501ba 0x4a401e8035188a)) (q (w 0x211a00bc0dd093a 0xf424a80170652 0x4a00bc0dd006a 0xd401e896d0656) (w 0x2172009c0dd092a 0x2e1405e808b0d02 0x1da40ba816b0dc6 0x34426b8b8b1596))) (q (q (w 0x3fc00b8013087a 0x2fac24e8077000e 0x311419581b50082 0xf401a8baf0022) (w 0x231a009c0dd092a 0x31145d780130156 0x3742458495093a 0x2ebc513401380ee)) (q (w 0x4c03b800705e2 0x2e740094017807a 0x23200bcc45002e 0x13843f2403585e2) (w 0x1060b4817902fe 0x1b8c3c484f50a31 0xd407f842d0326 0x4c03b8017000e))))) (q (q (q (q (w 0xef40e0408b988a 0x14642fb85fb084e 0x27143c489d708ea 0x1b6437184f70742) (w 0x21e404981970db6 0x224c0348af10c42 0x144c4d388d3132e 0x22c34f808d88d6)) (q (w 0x3fc32082c3117e 0x161c2ae8007006a 0x5c528800302c6 0xf4622801300ee) (w 0x24e34f88548117 0x44020808b09a2 0x1dc00b800302c6 0x58a020c03d0026))) (q (q (w 0x4c00b80030126 0xc34f81628117 0x1ac2049c013002e 0x272460984ef01e6) (w 0x1b640ef838306fa 0x2bc421689cb04ca 0x234c4cb808d00d2 0x5e42688093134e)) (q (w 0x22fc020833d0116 0xd407f86410586 0x58c2c3855d000e 0x1dc00b8a510006) (w 0xca401e8c450026 0x2ddc0094035807a 0x1060c88035806a 0x22e0c6848f12c1)))) (q (q (q (w 0x4e009869f0081 0x10624c848512a1 0x1044a7848f12c5 0x22c00d80168083) (w 0x5e01a801308a6 0xc4b8849912c1 0x4c01a80170082 0x13c24e89728027)) (q (w 0xab200bc0030cd2 0x2ab44a940358012 0x642020c48b091e 0x5e02080170d2a) (w 0x52020c00315a5 0x1044b98495188a 0x48c00180170776 0x2ea200ac01300ee))) (q (q (w 0xde2c38527006e 0x29a00acbaf0029 0x31423e85c10032 0xeec1ef84bf006e) (w 0x149c00a8485002e 0x2418b86150b0e 0xb0c00982af055a 0x16fc33a4009800e)) (q (w 0x263078009001a 0x342df8c450111 0xabc321800901ae 0x161c2938a870026) (w 0xd440d4009802a 0x26b42df866f018a 0x176402e823308f6 0xabc00382c30c86)))))) (q (q (q (q (q (w 0x121400b83bb0026 0x31142c38527002a 0x2a1a004ca870012 0x2600482370bb2) (w 0xeac2aa8c4500e5 0x190c03b81230916 0x5c1dd85870a4e 0x2400982af090a)) (q (w 0x122c0194009802a 0x234a00cc015090a 0x1a54019c997003e 0x1c00982eb188a) (w 0x64004801700ee 0x7c62288c8806b 0xbac00c80351306 0x5c03b80070026))) (q (q (w 0x2600480150916 0x25ca00ac68b05b2 0x1c6c08a401795a6 0x20200cc2eb0256) (w 0x802004c0090d12 0x163c2c3898b0066 0x1dc00982eb14a2 0x64400a8009000e)) (q (w 0x6c5cc40078012 0x2424a88c48013 0x264698ba30fa6 0x4e1c381c50b75) (w 0xf2004c0091721 0xb8c01e40158cce 0xce193803c803f 0xf201ac2a50079)))) (q (q (q (w 0x295c01e4037839a 0x13e15783168083 0xf202ec42b0079 0x2a9c01e40739682) (w 0x226090803c80ef 0x2ef203fc2af00fd 0xabc0a9408b855e 0x24e1578214811b)) (q (w 0xf2053c7b70079 0xabc08040ab8bb6 0x25604a803c818b 0x25a2000c0010079) (w 0x25fa01ec96f000e 0xa645ef40298052 0x37e07d85a881bb 0x15a070c2670659))) (q (q (w 0x2c415940e380ca 0x25ca058c299059e 0x1a244c040e58d2a 0x29841a080b081df) (w 0x2c60de81b905d6 0x17ac19882350571 0x2c439483b90a96 0x25e42e486891302)) (q (w 0xa6431f81231262 0x25dc2b581e105d6 0x5a079c97d000e 0x3cc3928963092a) (w 0x39624a80e481e7 0x129c3668bb510d9 0x3d6091889d12c6 0x272435680b1017d))))) (q (q (q (q (w 0x78407987190e3e 0x25dc31f893112f2 0x129a07dc2eb000e 0x22744c086cd01ca) (w 0x254407d88c70246 0x27240dd886d0d12 0x3d2072c97d0e32 0xcc44248495093a)) (q (w 0x3cc24e80e481eb 0x2604072c0f5118e 0x3ce56989730fba 0x23fc04284950156) (w 0x1274289897512d6 0x21ac00d886c810b 0x3d634781988157 0x27201ec1af0079))) (q (q (w 0x9c592409d8036 0x4061ce80e881f7 0x2ba084ca1b0255 0x12844bf40af8c56) (w 0x44e5468182821f 0x82c087c10f002d 0x47e001897e823b 0x6f42fe81070f95)) (q (w 0x41e15a82b90372 0x25fa090c003021d 0x3fc00c404b8096 0x48e0ee88b08033) (w 0x6ba094c2990e21 0x1274028412b8912 0x4ae24984890256 0x4d63c9848d035d)))) (q (q (q (w 0x2c09cc48b1061 0x48209dc135014a 0x4d609a813b091a 0x14409a800301e5) (w 0x2c43924051814a 0x201c273810281e7 0x5a40b5816f10ae 0x256c071410390ce)) (q (w 0xea209dc2eb01c7 0x201c016c435005a 0x215c081887b0276 0x25bc4af88b30662) (w 0x4ac028850b0916 0x14609a80a507b6 0x40e00d848b01c9 0x4ee052806d00a1))) (q (q (w 0x18d414c857f0e21 0x4d409d80d500a2 0x15740b68052828b 0x2014032817502f6) (w 0x215421a84130822 0x1c920a7c50b0a3e 0x234c0298379026e 0x5ec0628a170b0a)) (q (w 0x19402b81750db6 0xbac0958855100a 0x354028861f0c6a 0x53c01681350276) (w 0xf6c0958331028a 0x35430f863505d6 0x14409d820f026a 0xb602880110e76))))))) (q (q (q (q (q (q (w 0x6543f3807110f1 0xbac01681690346 0x354028861f0c6a 0x4a2016c1350276) (w 0x4d402bc0d50c6a 0x24cc038c0510276 0xb6028812b005a 0x156403381ef0611)) (q (w 0x19241d7852702d6 0x24cc008805310ce 0x15742c2857f11a6 0x4ec10781350256) (w 0x354094802d00a2 0x14431a81350276 0x193c3668042805b 0x13428f40c5912a))) (q (q (w 0x219c273819d02de 0x1c406288690116 0xb44a7820f0a16 0xb0c052813500a2) (w 0x3d44af402d8256 0x4ac00d89510916 0xc2418950809b 0x144026894e80a3)) (q (w 0x13c06b404d8256 0x6c4086404f8d72 0xcc40db86cd00ce 0x1924027800d14be) (w 0x4449980530a4e 0x1574016812b0586 0x20bc02685850012 0x13e026857f091a)))) (q (q (q (w 0x15b4027820f0079 0xc4be403d809a 0x1342bf803d0906 0x215c5da887a807b) (w 0x20c402183310d9a 0xf4241848d12de 0x10e24580110256 0x2c2ba810312d9)) (q (w 0x50425084950222 0x136021803d009a 0x2c055822703a5 0x21424a86cd0662) (w 0x4ac00384a100b2 0x13429480110086 0xf601e8043023e 0x2082021c0e310ad))) (q (q (w 0x264a026cbf10126 0x25ba027c9590106 0x5a44f8805190ce 0x14e1ae85130916) (w 0x21ec028816b127d 0xa52028c48b014a 0x10ec147866514fe 0x122c3c0851f0256)) (q (w 0x51c28680a500a6 0x144016800d0d72 0xcc4021400d8022 0x147c0068437100e) (w 0x122c4af878112de 0xbac02980510a1a 0x4e4052802d0256 0xcc406e880a801b))))) (q (q (q (q (w 0x19443e486bf1042 0x187c31a82ed014a 0xf402b402d807a 0x34036800d005a) (w 0x3944bf400d814a 0x34005801b041e 0x294006822b014a 0x2c24b802b0017)) (q (w 0x44c3b2400b82c2 0x189c591837f0ac6 0x41c5268b36801b 0x17f414d829d037a) (w 0x15c415c82b50be6 0xae2b180b68037 0xb61ed83e509d5 0xf6005802711fd))) (q (q (w 0x2c4a00bc1ff002e 0x12440c740438d0e 0xdc0044051823a 0x4742468050806f) (w 0x4742488b7280a3 0xa44b7405180a2 0x125c028846b0d0e 0xa625081610186)) (q (w 0x21040b0869f0185 0x30c0c4802902c2 0x1f12014c02902c2 0x12440874051830e) (w 0x146327805100a7 0x144327809d00a5 0x193c248812080a3 0x1444b640538176)))) (q (q (q (w 0x144344805280a3 0xc00b40518936 0x15e584809c80a7 0x30202cc2f1017d) (w 0x113c0074067806a 0x1b610181aa801f 0x362038c2f101bd 0x36c00940838c56)) (q (w 0x2162d080c88027 0x24f2045c2e90169 0x18f4048802b0cd6 0x72400480d30a46) (w 0x13c3b883b91566 0x60c0a583bb0a52 0x10f4517876d137a 0xdfc04e86230ac6))) (q (q (w 0x2461468008809f 0x22049c2890011 0x165400440ab8522 0x2de2cc8008816b) (w 0x2203ac0750011 0x7b4004406f80de 0x2610e8008817f 0x1f2060c1fd03f5)) (q (w 0x7f42ce407d83fa 0x7e04a801e8187 0x12bc0e383c30231 0x14372814307aa) (w 0x21a002c0b30076 0x13c41148519084a 0x29bc1fc80eb000a 0x1b1c3908a2917a6)))))) (q (q (q (q (q (w 0x42c35586b10d96 0x2bc36d81310076 0x1605980d50106 0x42c0ab89f30d95) (w 0x1b6c098803b000a 0x1605980d5015e 0x7450585ff0ec5 0x7631580210046)) (q (w 0x1ba425a871d0461 0x4c400e800502aa 0x35431580af0db6 0x1607b82eb02f2) (w 0x2d44a9802b1305 0xdc020401d816e 0x52405f80668043 0x9c47e40238066))) (q (q (w 0x3ea015c9150016 0x22d415f817d0016 0x1ffc0328c368077 0x1964ab882910e6) (w 0x19e16b82210011 0x6741b380930659 0x1bc03a81248107 0x45c50a812480df)) (q (w 0x21e05f83a880eb 0x28d2059c0b50ca9 0x2c402c40b7819a 0x1c6438f89c90d5a) (w 0x81202cc1e10c6e 0x12140358b79099e 0x30c32a40b1816e 0x30e3228007091e)))) (q (q (q (w 0xd4c08d808705b5 0xe403a40878022 0x26c29c853b03e6 0xbf45db82db00fa) (w 0x195424782110236 0x19141d483510662 0x28b400d40398022 0x6e436d86d9142e)) (q (w 0x21bc0b5805f0262 0xcc403f884b0072 0x261c247895300d2 0x2340038985126a) (w 0xbec4b2862b1316 0x164365401b904a 0x6c480848f12a6 0x26144b28935130e))) (q (q (w 0x6e0618825000e 0x2400e81b700a9 0xa5c5db806f0b62 0x18c1b382dd034a) (w 0x53404980bf06a2 0xcc403f831f0752 0x2340038985010e 0x2d410389650c56)) (q (w 0xe600886450caa 0x39c2e580850039 0x1c9c3cf8a8d1452 0x1b2c1f3871f0e42) (w 0x240414c82eb0026 0x2d44c185230072 0x123c32a89530aba 0x2344c586370036))))) (q (q (q (q (w 0x2c4412898512ca 0x2dc260848500d6 0x2dfc009c645000e 0x4e0d680130142) (w 0x6e00580271219 0x2c7a00ec38100c1 0x15649280278036 0x1664d98013016e)) (q (w 0x441a780910b5d 0x4c245805880bf 0x4c24681ac8027 0x88a009c0130922) (w 0x42202cc441087e 0xbac14c80cf02f2 0x6cc00e40618c56 0x1540d6401d8702))) (q (q (w 0x4414a40559366 0x1ae00883a880c7 0x25202ec01100b9 0x440b340758022) (w 0x1fe00880e080fb 0x20a00fc011003d 0x4403340838022 0x46008802280cf)) (q (w 0x182011ca3500a9 0x25b44d38855000a 0xb0c45f8695105e 0x27a43158bd8800b) (w 0x254c4b2884b1306 0xa640268005104a 0x15417581e680ab 0x242c34a890080ab)))) (q (q (q (w 0x122c2358055010e 0x15632280b3090a 0x25944258bb510dd 0x12da002c005104a) (w 0x2be432f843f027e 0x2a42988519084e 0x28b45598a8d0f0a 0x1d9450184b50386)) (q (w 0x341bf84fb0ebe 0x5cc4f486370a46 0x250c0cc885510f2 0x2e0434a882f1342) (w 0x360268b790c56 0x6dc055806f0011 0x2f0405c81d90ff6 0x2acc546800f1692))) (q (q (w 0x1d9401684b9145a 0x18dc29180390ebe 0x24044f4837f0b92 0x26144c5884b1306) (w 0x34412895312ca 0x19a42458485000e 0x191432a855d0166 0x122c2358055000a)) (q (w 0x2ddc0654005890a 0x1623580050013 0x36002833116ed 0x122c00683311231) (w 0x122c0098b6d000a 0x21045bf80058046 0x1600280230916 0x146422083a318a9)))))))) (q (q (q (q (q (q (w 0x2acc3c4845d16c2 0x1b6c36f86e31406 0x1a44fd813106f6 0x5e4165400d803a) (w 0x3a42fd8b68801f 0x10845018a2d08ba 0x341de86db0db2 0x18dc03489fb0262)) (q (w 0x248c0078b7c801b 0x1bdc17d800d0302 0x26844a189a712ba 0x2de43158695105e) (w 0x360038045090a 0x1172007c7ef08b5 0x1b645018a2d15f6 0x27ec09883bd0db6))) (q (q (w 0x117402c8b60803b 0x1b6c36f8a031566 0x3ca007c069001e 0x1afc396863703c2) (w 0xe6133806a805b 0x1d3c3b4810116c1 0xe44808071005a 0x49c09880f102d2)) (q (w 0x26144c38935001e 0x1a417d80d5000e 0x1e743ea402d8c56 0x3a41de81e30a9e) (w 0x1f3201cc42308b6 0x86462b81dd03c6 0xe43b487090d7e 0x1a5c48c802d0bca)))) (q (q (q (w 0x3544c38935008a 0x254c412806905f6 0x172424289650c56 0x344c286371316) (w 0x3442080070916 0x8c00980050916 0x3600e800e800b 0x3e0ce805f0105)) (q (w 0x36034800d0261 0x1600284910045 0x16002848f0045 0x4e1dd86890331) (w 0x20a00ec0050095 0x9c4c6402380fa 0x7649289b3003a 0x72013c17112fd))) (q (q (w 0x153200ec9b30d2e 0x17f43cf86bf0246 0x15c05180af0ed2 0x10f406a862b09ae) (w 0x26415c402d813a 0x1b6c36c8a17138a 0x6c4924039825a 0x14029404b936e)) (q (w 0x1345bf8840809b 0x1402981b4809b 0x25f400b80ee80ab 0x144c02a4059800a) (w 0x17e00e804d00ab 0x1b840cf80bd12ad 0x45438c87211392 0x125447e406181fe))))) (q (q (q (q (w 0xe7c01c80fd005a 0x241c47d890500d2 0x33c024804500c2 0x1c02c8989117e) (w 0x2012016c625003a 0x5a40ba83670156 0x248c04b8019067a 0x189401686891216)) (q (w 0x13402c80cf00be 0x6d424a802a8033 0x1a24015c513013a 0x1b2016c01d00b2) (w 0xd4c5a98367048e 0x1dac43c84ed032a 0x4f44e280f101f2 0x10f402b84d70ebe))) (q (q (w 0x664491849512da 0xac312802d1342 0x33c02c80190c8e 0x66026801d000e) (w 0x13434480550039 0xb6028882e8057 0x6600e80190056 0x4c00c868d00bd)) (q (w 0x2940e9401380be 0x6434488588033 0x1340098855000a 0x5e00b89808027) (w 0x207a00cc6470165 0x1254026403980a2 0xbac0994051803a 0x3c011890b10f2)))) (q (q (q (w 0x242c078807e801f 0x12401f808b004a 0x26844d38943001e 0x6740cc80d5000e) (w 0x1444b6868d1246 0x134015800512fa 0xb400e801300be 0x245a002c01d0056)) (q (w 0x12007c981007a 0x12144db40058076 0x120c02340138076 0x140b0401d96ee) (w 0x7400d81ac8047 0x4e242803b0026 0x2ec009803b004d 0x740098052803b))) (q (q (w 0x4a00ec68b0027 0x1a2400940258086 0x94009c01d01da 0x208c0148916803b) (w 0xec4d94025800a 0xae00e896c804f 0x26d434c800500b5 0x5a01ec6950d16)) (q (w 0x1401a4017813a 0x560028014806b 0x17201fc0050081 0x140394041800a) (w 0x11e00280888087 0x1d2026c005014d 0x140004051800a 0x156002809e8003)))))) (q (q (q (q (q (w 0x1da019c0050065 0x1401b4057800a 0xa60028028806f 0x8200fc005003d) (w 0x140084021800a 0xec24589b2800b 0xf44c5897d0023 0x16e015809d00b3)) (q (w 0x16c41780290159 0x17601e898a80b7 0x2d402640118022 0xeec03d80b3006e) (w 0x26cc00389a10332 0x25f400e896d020a 0x46485805b0022 0x8c48c404d8d2e))) (q (q (w 0xf44c7803d009a 0x200a026c0110d12 0xec34489b70016 0x2e026848b0022) (w 0x632026c1b5136d 0x2c00e868900a6 0x135c006400b8022 0x24042458030801b)) (q (w 0x42018c03d0016 0xc447e80170d12 0x26ca005c00b003a 0x46005803b0032) (w 0x2b6c017c02f00cd 0x10405f804305ba 0xdc01a8693136e 0x1a84005864d0042)))) (q (q (q (w 0xc600580190022 0x7452d801d0456 0x5a01ec35d0022 0x42018c03d0062) (w 0x45a018c0310d42 0x2fc02182dd005e 0x8fa017c64d006a 0x1401780410032)) (q (w 0x2c01080370c9a 0x7401180c6800b 0x4200cc0050062 0x1400c818d0d12) (w 0x1a5c0134005803a 0x442458b5e8023 0x1a3400b40118d2e 0x1a5c008c0110056))) (q (q (w 0x26340118a088033 0x8600c803b124a 0xec492801b1629 0x258a00dc0190042) (w 0x2c00e891500ae 0x5ac00640218032 0x64004801a801b 0x24056809c8013)) (q (w 0x2600e8019122a 0x2402e80230101 0xae02e86890036 0x18dc2e480d10019) (w 0x21244a880450c46 0x258c4bb897d10da 0x12740078055004a 0x74015848b0092))))) (q (q (q (q (w 0x6c00c80050002 0x3600581650012 0x84401087dd002d 0xd400d8009001a) (w 0x6240c6400d8016 0x3423580090046 0x8c0c68689003a 0x74006846b0012)) (q (w 0xb44a08038802f 0x1b84097806500f2 0x68c45382170e0e 0x127402281cb02d2) (w 0xfc0db80170092 0x3c4014801d011e 0xb7406081d9003e 0x1400080350c8e))) (q (q (w 0x6c0048051008e 0x36006846b0016 0xcc0068063002d 0x191c16e80c104c2) (w 0x11c0028001006a 0x2c00d800900a2 0xc0264001932e 0x9a001c02b0a26)) (q (w 0xd4c00a40058026 0x3fc07c890b10f2 0x664016804f01e2 0x144b680111246) (w 0x16401380071342 0xec02540018002 0x3c24580190056 0x4344802b0032)))) (w 0x4344803b0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h63 h64 h92 h94 h108 h120 h122
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3912,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R u101 Z1941 101),(R u57 Z2929 57)⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,Z1199,Z2222,(R u63 Z3227 63)⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,Z1411,(R u63 Z2399 63),Z3508⟩,⟨⟨Z796,Z4131,Z796,Z796⟩,Z1727,Z2665,Z3749⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1039 u92 92),Z2016,(R u57 Z2951 57)⟩,⟨⟨Z377,Z4000,Z377,Z377⟩,(R u57 Z1251 57),(R u108 Z2268 108),(R u64 Z3279 64)⟩,⟨⟨Z561,Z4074,Z561,Z561⟩,(R u94 Z1532 94),Z2488,Z3569⟩,⟨⟨Z822,(R Z4150 u120 120),Z822,Z822⟩,Z1774,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3946,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R (R Z1338 u92 92) u122 122),Z2329,Z3341⟩,⟨⟨(R Z640 u5 5),Z4094,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u63 Z1566 63),(R Z2591 u122 122),Z3644⟩,⟨Z899,Z1828,Z2797,Z3859⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,(R u85 Z1156 85),Z2142,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z495,Z4038,Z495,Z495⟩,(R Z1391 u92 92),Z2366,Z3437⟩,⟨⟨Z749,Z4112,Z749,Z749⟩,(R u94 Z1634 94),Z2649,Z3708⟩,⟨Z945,(R u101 Z1892 101),(R u64 Z2867 64),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨(R Z272 u5 5),Z3986,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,(R u108 Z2254 108),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z533,Z4060,Z533,Z533⟩,(R u21 Z1467 21),Z2412,Z3515⟩,⟨⟨Z804,Z4136,Z804,Z804⟩,Z1734,Z2676,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),Z2023,(R u57 Z2955 57)⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,(R u121 Z1274 121),(R u108 Z2273 108),(R u64 Z3290 64)⟩,⟨⟨(R Z587 u44 44),Z4079,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u94 Z1538 94),Z2541,Z3577⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4155 u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1788,(R u101 (R u85 Z2736 85) 101),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3951,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u85 Z1107 85) 94),(R u121 Z2093 121),(R u121 Z3039 121)⟩,⟨⟨Z465,Z4025,Z465,Z465⟩,Z1362,Z2336,Z3390⟩,⟨⟨Z663,Z4098,Z663,Z663⟩,(R u63 Z1573 63),Z2615,Z3653⟩,⟨Z908,(R Z1842 u44 44),(R u63 Z2811 63),Z3864⟩⟩,⟨⟨⟨Z161,Z3969,Z161,Z161⟩,(R u85 Z1166 85),(R Z2168 u122 122),Z3158⟩,⟨⟨Z507,Z4042,Z507,Z507⟩,Z1396,Z2373,Z3454⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3715⟩,⟨Z959,(R u101 Z1898 101),(R u57 Z2914 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3921,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1007,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨(R Z326 u5 5),Z3992,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1225,(R u108 Z2259 108),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,(R u94 (R u85 Z1481 85) 94),(R Z2432 u127 127),Z3525⟩,⟨⟨Z810,Z4141,Z810,Z810⟩,Z1755,Z2683,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2031,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z414 1),Z4011,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1296,(R u37 Z2287 37),Z3321⟩,⟨⟨(R Z591 u44 44),Z4083,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u94 Z1542 94),Z2562,Z3608⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4159,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1810,Z2753,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),Z2112,(R Z3076 u44 44)⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,Z1366,Z2345,Z3410⟩,⟨⟨Z671,Z4104,Z671,Z671⟩,Z1584,Z2624,Z3661⟩,⟨Z929,(R u108 Z1849 108),(R u63 Z2824 63),Z3876⟩⟩,⟨⟨⟨Z175,Z3973,Z175,Z175⟩,(R u85 Z1171 85),(R Z2191 u44 44),(R u94 Z3193 94)⟩,⟨⟨Z512,(R Z4046 u120 120),Z512,Z512⟩,Z1402,(R u63 Z2385 63),Z3471⟩,⟨⟨Z783,Z4122,Z783,Z783⟩,(R u101 (R u65 Z1692 65) 101),Z2657,Z3721⟩,⟨Z971,(R u37 Z1907 37),(R u57 Z2921 57),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3925,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1014,(R u101 Z1997 101),(R u57 Z2947 57)⟩,⟨⟨Z343,Z3996,Z343,Z343⟩,(R u57 Z1239 57),(R u108 Z2263 108),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z555,Z4070,Z555,Z555⟩,(R u85 Z1493 85),(R Z2457 u44 44),Z3563⟩,⟨⟨Z816,Z4145,Z816,Z816⟩,Z1765,Z2693,Z3782⟩⟩,⟨⟨⟨Z87,Z3942,Z87,Z87⟩,(R u85 Z1068 85),Z2055,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u65 Z441 65),Z4017,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1311 u30 30),(R u101 Z2304 101),Z3327⟩,⟨⟨(R Z612 u92 92),Z4087,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u94 Z1546 94),Z2579,Z3632⟩,⟨Z894,Z1815,Z2770,Z3835⟩⟩,⟨⟨⟨Z150,Z3959,Z150,Z150⟩,(R u21 Z1133 21),(R Z2138 u44 44),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,Z1386,Z2353,Z3432⟩,⟨⟨(R u94 Z714 94),Z4108,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1596,Z2644,Z3668⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R (R Z2856 u120 120) u127 127),Z3881⟩⟩,⟨⟨⟨Z187,(R Z3977 u120 120),Z187,Z187⟩,Z1189,(R Z2195 u44 44),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨Z519,Z4051,Z519,Z519⟩,Z1406,(R u63 Z2390 63),Z3496⟩,⟨⟨Z790,Z4127,Z790,Z790⟩,Z1712,Z2661,Z3737⟩,⟨Z983,(R u37 Z1912 37),(R u57 Z2925 57),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z993,Z1958,(R u121 Z2935 121)⟩,⟨⟨Z261,Z3983,Z261,Z261⟩,Z1200,(R u108 Z2250 108),(R u63 Z3231 63)⟩,⟨⟨Z530,Z4057,Z530,Z530⟩,Z1412,Z2400,Z3509⟩,⟨⟨Z800,Z4133,Z800,Z800⟩,Z1728,Z2666,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u92 92),Z2017,(R u57 Z2952 57)⟩,⟨⟨Z379,Z4001,Z379,Z379⟩,Z1256,(R u108 Z2269 108),(R u64 Z3280 64)⟩,⟨⟨Z565,(R Z4075 u120 120),Z565,Z565⟩,(R u94 Z1533 94),(R u57 Z2490 57),Z3570⟩,⟨⟨Z823,Z4151,Z823,Z823⟩,Z1775,(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1341,Z2330,Z3353⟩,⟨⟨(R Z644 u5 5),(R Z4095 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u63 Z1569 63),(R Z2592 u122 122),Z3645⟩,⟨Z901,Z1831,(R Z2802 u120 120),Z3861⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,(R u85 Z1157 85),(R Z2143 u44 44),(R u57 Z3124 57)⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,(R Z1392 u92 92),Z2367,Z3439⟩,⟨⟨Z773,Z4114,Z773,Z773⟩,(R u94 Z1635 94),Z2650,Z3710⟩,⟨Z946,(R u101 Z1894 101),Z2875,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨(R Z297 u69 69),Z3987,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1216,(R u108 Z2255 108),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z538,(R Z4061 u120 120),Z538,Z538⟩,(R Z1470 u30 30),Z2413,Z3517⟩,⟨⟨Z806,(R Z4137 u120 120),Z806,Z806⟩,Z1735,Z2677,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),Z2028,(R u57 Z2956 57)⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3317⟩,⟨⟨(R Z588 u44 44),Z4080,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u94 Z1539 94),Z2545,Z3578⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4156,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1797,(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3952,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨Z466,Z4026,Z466,Z466⟩,Z1363,Z2340,Z3392⟩,⟨⟨(R Z665 u69 69),Z4099,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1574,Z2616,Z3656⟩,⟨Z922,(R Z1843 u44 44),Z2812,Z3866⟩⟩,⟨⟨⟨Z163,Z3970,Z163,Z163⟩,(R u85 Z1167 85),Z2170,Z3166⟩,⟨⟨Z508,Z4043,Z508,Z508⟩,Z1397,Z2377,Z3458⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,(R u37 (R u1 Z1672 1) 37),Z2654,Z3716⟩,⟨Z962,(R u101 Z1901 101),(R u57 Z2916 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3922,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1011,(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z331,Z3993,Z331,Z331⟩,(R Z1230 u120 120),(R u108 Z2260 108),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z548,Z4067,Z548,Z548⟩,(R u94 (R u85 Z1482 85) 94),Z2435,Z3545⟩,⟨⟨Z811,Z4142,Z811,Z811⟩,Z1757,Z2687,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3938,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z2032,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z417 1),Z4012,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1302,(R u37 Z2291 37),Z3322⟩,⟨⟨(R u108 Z595 108),Z4084,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u94 Z1543 94),Z2563,Z3609⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4162 u120 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1811,Z2764,Z3830⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,Z1129,Z2117,(R u108 Z3086 108)⟩,⟨⟨Z474,(R Z4030 u120 120),Z474,Z474⟩,Z1367,Z2346,Z3412⟩,⟨⟨(R Z692 u30 30),Z4105,(R Z692 u30 30),(R Z692 u30 30)⟩,Z1585,Z2630,Z3663⟩,⟨Z930,Z1867,Z2829,Z3877⟩⟩,⟨⟨⟨Z177,Z3974,Z177,Z177⟩,Z1180,(R Z2192 u44 44),(R u94 Z3204 94)⟩,⟨⟨Z515,Z4047,Z515,Z515⟩,Z1403,Z2387,Z3475⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,(R u101 (R u65 Z1698 65) 101),Z2658,Z3722⟩,⟨Z979,(R u37 Z1908 37),(R u57 Z2922 57),Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3926,Z35,Z35⟩,Z1015,(R u101 Z1999 101),(R u57 Z2948 57)⟩,⟨⟨Z346,Z3997,Z346,Z346⟩,(R u57 Z1242 57),(R u108 Z2265 108),(R u64 Z3275 64)⟩,⟨⟨Z557,Z4071,Z557,Z557⟩,(R u94 Z1527 94),(R u108 Z2462 108),Z3564⟩,⟨⟨Z817,Z4146,Z817,Z817⟩,Z1770,(R Z2695 u120 120),Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1069 85),(R Z2060 u120 120),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u65 Z443 65),Z4018,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1312,(R u101 Z2310 101),Z3328⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,(R u94 Z1550 94),Z2580,Z3635⟩,⟨Z896,Z1818,Z2777,Z3841⟩⟩,⟨⟨⟨Z151,Z3962,Z151,Z151⟩,(R u21 Z1141 21),(R Z2139 u44 44),(R u57 Z3111 57)⟩,⟨⟨Z479,Z4035,Z479,Z479⟩,(R Z1388 u92 92),Z2354,Z3433⟩,⟨⟨Z724,Z4109,Z724,Z724⟩,(R Z1603 u127 127),Z2646,Z3670⟩,⟨Z941,(R u101 Z1889 101),(R u64 Z2861 64),Z3882⟩⟩,⟨⟨⟨Z189,Z3978,Z189,Z189⟩,Z1193,(R u108 Z2198 108),(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,Z1408,(R u63 Z2392 63),Z3500⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,Z1723,Z2662,Z3742⟩,⟨Z985,(R u37 Z1913 37),(R u57 Z2926 57),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3914 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z994,(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨Z262,Z3984,Z262,Z262⟩,Z1201,(R u108 Z2252 108),(R u63 Z3237 63)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,Z1414,(R u63 Z2401 63),Z3512⟩,⟨⟨Z801,Z4134,Z801,Z801⟩,Z1729,Z2667,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3931,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1041 u92 92),Z2020,(R u57 Z2953 57)⟩,⟨⟨Z400,Z4002,Z400,Z400⟩,(R u121 Z1265 121),(R u108 Z2270 108),(R u64 Z3281 64)⟩,⟨⟨Z573,Z4076,Z573,Z573⟩,(R u94 Z1536 94),Z2511,Z3572⟩,⟨⟨Z825,Z4152,Z825,Z825⟩,Z1782,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1086 21),(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨⟨Z460,Z4023,Z460,Z460⟩,Z1355,Z2333,Z3359⟩,⟨⟨Z648,(R Z4096 u120 120),Z648,Z648⟩,(R u63 Z1571 63),Z2594,Z3651⟩,⟨Z903,(R Z1839 u44 44),(R Z2803 u120 120),Z3862⟩⟩,⟨⟨⟨Z159,Z3967,Z159,Z159⟩,(R u85 Z1158 85),(R u108 Z2144 108),(R u121 Z3137 121)⟩,⟨⟨Z502,Z4040,Z502,Z502⟩,Z1393,Z2369,Z3446⟩,⟨⟨Z774,Z4115,Z774,Z774⟩,(R u94 Z1646 94),Z2651,Z3712⟩,⟨Z956,(R u101 Z1895 101),(R u64 Z2879 64),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3919,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1005,(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨(R Z298 u69 69),Z3988,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,(R u108 Z2256 108),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z541,Z4062,Z541,Z541⟩,(R u94 (R u85 Z1475 85) 94),Z2415,Z3521⟩,⟨⟨Z807,Z4138,Z807,Z807⟩,Z1752,Z2681,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3935,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1052 21),Z2029,Z2999⟩,⟨⟨Z405,(R Z4009 u120 120),Z405,Z405⟩,Z1282,(R u37 Z2284 37),Z3318⟩,⟨⟨(R Z589 u44 44),Z4081,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u94 Z1540 94),Z2551,Z3579⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4157,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1799,(R u101 (R u85 Z2745 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3953,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u85 Z1110 85) 94),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1364,Z2341,Z3399⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1580,Z2618,Z3658⟩,⟨Z924,(R Z1844 u44 44),Z2813,Z3868⟩⟩,⟨⟨⟨Z164,Z3971,Z164,Z164⟩,(R u85 Z1168 85),Z2187,(R Z3183 u30 30)⟩,⟨⟨Z509,Z4044,Z509,Z509⟩,Z1398,Z2382,Z3467⟩,⟨⟨Z779,(R Z4120 u120 120),Z779,Z779⟩,(R u37 (R u1 Z1677 1) 37),Z2655,Z3718⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1012,(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,(R Z1231 u120 120),(R u108 Z2261 108),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z550,Z4068,Z550,Z550⟩,(R u85 Z1488 85),Z2439,Z3559⟩,⟨⟨Z813,Z4143,Z813,Z813⟩,Z1758,Z2688,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3940,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2046,(R u57 Z3003 57)⟩,⟨⟨Z429,Z4013,Z429,Z429⟩,(R Z1309 u30 30),(R u37 Z2296 37),Z3323⟩,⟨⟨(R u108 Z598 108),Z4085,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1544 94),Z2565,Z3613⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4163 u120 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1813,Z2765,Z3831⟩⟩,⟨⟨⟨Z146,(R Z3957 u120 120),Z146,Z146⟩,(R u21 Z1130 21),Z2122,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z475,Z4031,Z475,Z475⟩,Z1381,Z2347,Z3424⟩,⟨⟨(R Z694 u30 30),Z4106,(R Z694 u30 30),(R Z694 u30 30)⟩,Z1587,Z2641,Z3665⟩,⟨Z932,(R u37 Z1879 37),Z2851,Z3879⟩⟩,⟨⟨⟨Z179,Z3975,Z179,Z179⟩,Z1182,(R Z2193 u44 44),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z516,Z4048,Z516,Z516⟩,Z1404,(R u63 Z2388 63),Z3488⟩,⟨⟨Z788,Z4125,Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),Z2659,Z3724⟩,⟨Z980,(R u37 Z1910 37),(R u57 Z2923 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3927,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1036 u92 92),Z2009,(R u57 Z2949 57)⟩,⟨⟨(R Z348 u69 69),Z3998,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1245 57),(R u108 Z2266 108),(R u64 Z3277 64)⟩,⟨⟨Z558,Z4072,Z558,Z558⟩,(R u94 Z1529 94),(R u108 Z2474 108),Z3566⟩,⟨⟨Z819,Z4148,Z819,Z819⟩,Z1771,(R Z2696 u120 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1313 u30 30),(R u101 Z2322 101),Z3331⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1553,(R Z2588 u122 122),Z3637⟩,⟨Z897,Z1819,Z2778,Z3854⟩⟩,⟨⟨⟨Z152,Z3963,Z152,Z152⟩,(R u21 Z1142 21),(R Z2140 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z480,Z4036,Z480,Z480⟩,(R Z1389 u92 92),Z2356,Z3434⟩,⟨⟨Z731,(R Z4110 u120 120),Z731,Z731⟩,Z1606,Z2647,Z3689⟩,⟨Z943,(R u101 Z1890 101),Z2862,Z3883⟩⟩,⟨⟨⟨Z192,Z3979,Z192,Z192⟩,Z1194,(R u108 Z2201 108),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z521,Z4054,Z521,Z521⟩,Z1409,(R u63 Z2394 63),Z3501⟩,⟨⟨Z794,(R Z4129 u120 120),Z794,Z794⟩,Z1724,Z2663,Z3745⟩,⟨Z989,(R u101 Z1937 101),(R u57 Z2927 57),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,Z997,(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R Z270 u5 5),Z3985,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1206,(R u108 Z2253 108),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R u21 Z1464 21),Z2409,Z3514⟩,⟨⟨Z802,Z4135,Z802,Z802⟩,Z1732,Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),Z2022,(R u57 Z2954 57)⟩,⟨⟨Z402,Z4003,Z402,Z402⟩,(R u121 Z1271 121),(R u108 Z2271 108),(R u64 Z3282 64)⟩,⟨⟨Z586,Z4077,Z586,Z586⟩,(R u94 Z1537 94),(R u121 Z2516 121),Z3574⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4154 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1785,(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u94 (R u85 Z1104 85) 94),(R u57 Z2083 57),(R u121 Z3029 121)⟩,⟨⟨Z463,Z4024,Z463,Z463⟩,Z1358,Z2335,Z3372⟩,⟨⟨Z660,Z4097,Z660,Z660⟩,(R u63 Z1572 63),Z2604,Z3652⟩,⟨Z906,Z1841,Z2806,Z3863⟩⟩,⟨⟨⟨Z160,Z3968,Z160,Z160⟩,(R u85 Z1159 85),(R u108 Z2154 108),(R Z3155 u127 127)⟩,⟨⟨Z505,Z4041,Z505,Z505⟩,Z1395,Z2371,Z3452⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,(R (R Z1657 u92 92) u128 128),Z2652,Z3713⟩,⟨Z957,(R u101 Z1896 101),Z2882,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3920,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨Z309,Z3991,Z309,Z309⟩,Z1222,(R u108 Z2257 108),(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R u94 (R u85 Z1478 85) 94),Z2417,Z3524⟩,⟨⟨Z809,Z4139,Z809,Z809⟩,Z1754,Z2682,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3936 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1057 21),Z2030,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4010 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R u37 Z2285 37),Z3319⟩,⟨⟨(R Z590 u44 44),Z4082,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u94 Z1541 94),Z2557,Z3589⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4158,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1808,(R u101 (R u85 Z2746 85) 101),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3954,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u85 Z1111 85) 94),(R u121 Z2106 121),Z3052⟩,⟨⟨Z471,Z4028,Z471,Z471⟩,Z1365,Z2342,Z3401⟩,⟨⟨(R Z669 u69 69),Z4103,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1582,Z2619,Z3660⟩,⟨Z927,(R u108 Z1846 108),(R u63 Z2823 63),Z3875⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,(R u85 Z1170 85),Z2188,Z3192⟩,⟨⟨Z511,Z4045,Z511,Z511⟩,Z1400,Z2383,Z3470⟩,⟨⟨Z782,Z4121,Z782,Z782⟩,(R u37 (R u1 Z1678 1) 37),Z2656,Z3719⟩,⟨Z969,(R u37 Z1906 37),(R u57 Z2918 57),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3924,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1013,(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z335,Z3995,Z335,Z335⟩,Z1235,(R u108 Z2262 108),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z554,Z4069,Z554,Z554⟩,(R u85 Z1490 85),(R u64 Z2451 64),Z3560⟩,⟨⟨Z815,(R Z4144 u120 120),Z815,Z815⟩,Z1760,Z2689,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),Z2052,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u65 Z434 65),Z4014,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1310 u30 30),Z2299,Z3325⟩,⟨⟨(R u108 Z600 108),Z4086,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u94 Z1545 94),Z2567,Z3620⟩,⟨⟨Z883,Z4165,Z883,Z883⟩,Z1814,Z2766,Z3833⟩⟩,⟨⟨⟨Z149,Z3958,Z149,Z149⟩,(R u21 Z1131 21),Z2135,Z3105⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,Z1384,Z2348,Z3427⟩,⟨⟨(R Z697 u30 30),Z4107,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1591,Z2642,Z3666⟩,⟨Z934,(R u37 Z1885 37),(R (R Z2853 u120 120) u127 127),Z3880⟩⟩,⟨⟨⟨Z182,Z3976,Z182,Z182⟩,Z1188,(R Z2194 u44 44),(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,Z1405,Z2389,Z3495⟩,⟨⟨Z789,Z4126,Z789,Z789⟩,(R u101 (R u65 Z1704 65) 101),Z2660,Z3733⟩,⟨Z982,(R u37 Z1911 37),(R u57 Z2924 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3928,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u92 92),Z2011,(R u57 Z2950 57)⟩,⟨⟨Z376,Z3999,Z376,Z376⟩,(R u57 Z1248 57),(R u108 Z2267 108),(R u64 Z3278 64)⟩,⟨⟨Z560,Z4073,Z560,Z560⟩,(R u94 Z1530 94),(R Z2485 u128 128),Z3568⟩,⟨⟨Z820,Z4149,Z820,Z820⟩,Z1773,(R Z2698 u120 120),Z3786⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1314 u30 30),Z2325,Z3339⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R u63 Z1560 63),(R Z2589 u122 122),Z3639⟩,⟨Z898,Z1822,Z2796,Z3858⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,(R u21 Z1144 21),(R Z2141 u44 44),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z488,Z4037,Z488,Z488⟩,(R Z1390 u92 92),Z2358,Z3436⟩,⟨⟨Z734,Z4111,Z734,Z734⟩,(R u64 Z1626 64),Z2648,Z3707⟩,⟨Z944,(R u101 Z1891 101),Z2863,Z3885⟩⟩,⟨⟨⟨Z193,Z3981,Z193,Z193⟩,Z1195,(R u108 Z2205 108),(R u63 Z3225 63)⟩,⟨⟨Z522,Z4055,Z522,Z522⟩,Z1410,Z2395,Z3505⟩,⟨⟨Z795,Z4130,Z795,Z795⟩,Z1726,Z2664,Z3746⟩,⟨Z991,(R u101 Z1939 101),(R u57 Z2928 57),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
