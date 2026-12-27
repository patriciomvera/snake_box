import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2612746 : Store4 := (node (node (node (node (node (lf 57349) (lf 123708011454617) (lf 14832738501) (lf 141304224522429)) (node (lf 110512261243017) (lf 7449485359) (lf 118761551593620) (lf 3424565)) (node (lf 117108525703317) (lf 4228358203) (lf 6510338127) (lf 3457393)) (node (lf 103914386186381) (lf 1153027620096835744) (lf 68727060930637) (lf 103914386186381))) (node (node (lf 11074084997) (lf 12148056197) (lf 16040714439) (lf 141304157569248)) (node (lf 43432789811215) (lf 1450033) (lf 1794139) (lf 3522881)) (node (lf 1677910023) (lf 68723839311901) (lf 1843297) (lf 3441023)) (node (lf 86441664369572614550798350) (lf 598087) (lf 909359) (lf 86441664369572614550798350))) (node (node (lf 13355786375) (lf 89464347790445215167578120) (lf 62127843385361) (lf 3547567)) (node (lf 7674638247921714299016) (lf 132504104607919) (lf 53332555767837) (lf 3375445)) (node (lf 88520954929301) (lf 103915996946589) (lf 123709890896033) (lf 123155906297886)) (node (lf 53328528793625) (lf 12101532530700077023240) (lf 9445818464107210014928) (lf 53328528793625))) (node (node (lf 79791760605864921497911300) (lf 12483674284) (lf 123709085524113) (lf 3326235)) (node (lf 29139004497941) (lf 4094074901) (lf 139103053766813) (lf 3408225)) (node (lf 10404369013426501148690) (lf 106115691307167) (lf 15839297700) (lf 10404369013426501148690)) (node (lf 106113677910173) (lf 181425459019852) (lf 8389566517) (lf 106113677910173)))) (node (node (node (lf 1106053) (lf 1351717) (lf 15906480269) (lf 140754468700348)) (node (lf 15944059559941) (lf 7449468943) (lf 188022797254726) (lf 3211577)) (node (lf 99516339626117) (lf 12819341499) (lf 6510338079) (lf 3252619)) (node (lf 121508719730829) (lf 1459208065542299652) (lf 16980517101) (lf 121508719730829))) (node (node (lf 13221601413) (lf 11745435815) (lf 16040714383) (lf 3162371)) (node (lf 113810124972175) (lf 35737416605737) (lf 8255135771) (lf 3375433)) (node (lf 87421443301523) (lf 106115557187765) (lf 12986944728738600452128) (lf 85771570872336)) (node (lf 105014032031895) (lf 113812943986823) (lf 62129856946257) (lf 105014032031895))) (node (node (lf 13356032135) (lf 128104984289447) (lf 132505178595529) (lf 3440913)) (node (lf 1204243) (lf 132503030833321) (lf 68725718556749) (lf 3490133)) (node (lf 119307280490633) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 116561118134336)) (node (lf 18143888220177) (lf 128106595147913) (lf 9445818464106941382832) (lf 18143888220177))) (node (node (lf 92919001325703) (lf 11879686309) (lf 8855446076609906966672) (lf 3359007)) (node (lf 29139004465157) (lf 12617949348) (lf 139103322218701) (lf 3514795)) (node (lf 120409073885339) (lf 35738356260897) (lf 1612349146718060582) (lf 120409073885339)) (node (lf 123705863954585) (lf 14631420108) (lf 8389615707) (lf 123705863954585)))) (node (node (node (lf 1089541) (lf 99517413531813) (lf 5436465167) (lf 210014909087806)) (node (lf 86321394720901) (lf 16040468655) (lf 1540282755110715414) (lf 3244351)) (node (lf 6641530511650192507012) (lf 1548349) (lf 778271) (lf 3375485)) (node (lf 8117414157133615939724) (lf 112713432342661) (lf 16980484301) (lf 8117414157133615939724))) (node (node (lf 7231862348606289805445) (lf 95668787273862) (lf 44535523123217) (lf 3252619)) (node (lf 927837191354310790) (lf 62126769446953) (lf 53332555817045) (lf 3490121)) (node (lf 10268893319) (lf 139100906021045) (lf 141302345490653) (lf 1179664)) (node (lf 8191210140627843104910) (lf 1646665) (lf 111225344864161882050265136) (lf 8191210140627843104910))) (node (node (lf 40133852209159) (lf 1044928033423917192) (lf 132505178595473) (lf 3211543)) (node (lf 10403094675) (lf 106114751733905) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 972861642219094152) (lf 4362592287) (lf 9445746396616225063072) (lf 1835104)) (node (lf 53328528777233) (lf 128107132035209) (lf 958547) (lf 53328528777233))) (node (node (lf 92918464454789) (lf 12684992677) (lf 1744981) (lf 3227941)) (node (lf 86321931657363) (lf 1564823) (lf 121510330736797) (lf 3457383)) (node (lf 981886983818403986) (lf 106115691323553) (lf 7047028777) (lf 981886983818403986)) (node (lf 88521223381137) (lf 5436448781) (lf 2072701) (lf 88521223381137)))) (node (node (node (lf 4630618117) (lf 11342749829) (lf 14966989007) (lf 141304224686305)) (node (lf 918828892453707908) (lf 12819226767) (lf 123709622395033) (lf 3408193)) (node (lf 7822230220957885309060) (lf 35738221977645) (lf 123160269373646) (lf 3506557)) (node (lf 17044242358287) (lf 14295867589) (lf 925807) (lf 17044242358287))) (node (node (lf 4764917767) (lf 3288670245) (lf 44535388905489) (lf 3350935)) (node (lf 82209907429036952849055752) (lf 106114751783081) (lf 51133398294557) (lf 3260747)) (node (lf 18143619768341) (lf 139101174472885) (lf 123709890961617) (lf 105563585773596)) (node (lf 18144022470673) (lf 44535120437257) (lf 141303419347153) (lf 18144022470673))) (node (node (lf 22541666230281) (lf 163831125229612) (lf 132506252353741) (lf 3424537)) (node (lf 29138736029715) (lf 8855234388183685070992) (lf 139103322218715) (lf 3178845)) (node (lf 17044376608787) (lf 12953575611) (lf 15839592644) (lf 17044376608787)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 811091) (lf 53330676293657))) (node (node (lf 110512261111941) (lf 15906349229) (lf 12544308434414017740820) (lf 3309867)) (node (lf 117108525670547) (lf 4362510361) (lf 9298154428528259072156) (lf 3285391)) (node (lf 85837127537679366701088780) (lf 869299194305052832) (lf 15638012073) (lf 85837127537679366701088780)) (node (lf 123705863938193) (lf 7315496973) (lf 14020088513050138345532) (lf 123705863938193))))) (node (node (node (node (lf 155653) (lf 123708011454609) (lf 13758931085) (lf 139104127525053)) (node (lf 6198790635083801870468) (lf 4228243495) (lf 120960574849172) (lf 3473717)) (node (lf 99516071190661) (lf 8254906427) (lf 794719) (lf 3482023)) (node (lf 121508719730843) (lf 1613893) (lf 68727060930605) (lf 121508719730843))) (node (node (lf 13221568645) (lf 810742502202318980) (lf 13893165199) (lf 141304157569216)) (node (lf 9961593105863934074886) (lf 35737416622121) (lf 6376104027) (lf 3547567)) (node (lf 2080563219) (lf 33538661785629) (lf 1585320401457348688) (lf 3473791)) (node (lf 86441664369572614550765582) (lf 4899528711) (lf 132507191861423) (lf 86441664369572614550765582))) (node (node (lf 11208351879) (lf 97318121824421) (lf 62128917192721) (lf 3383707)) (node (lf 7674638256168252850316) (lf 132503030849681) (lf 68725987057741) (lf 3391829)) (node (lf 119307280507029) (lf 139100905971885) (lf 141302345474209) (lf 1294366)) (node (lf 35736342749201) (lf 12101532530700077006856) (lf 9445818464107210014896) (lf 35736342749201))) (node (node (lf 84122371432583) (lf 1417261) (lf 132505178546321) (lf 3375389)) (node (lf 46731190542357) (lf 93091568025196665124454420) (lf 123709890928845) (lf 3440993)) (node (lf 87421711769747) (lf 12819325087) (lf 1612349146718289990) (lf 87421711769747)) (node (lf 123705863954589) (lf 1695949) (lf 7852433461) (lf 123705863954589)))) (node (node (node (lf 1204357) (lf 29140078370853) (lf 8707854109071898083468) (lf 139104060407996)) (node (lf 24740152582149) (lf 11879702695) (lf 188022797254678) (lf 3391803)) (node (lf 117108525670533) (lf 12685107355) (lf 778331) (lf 3449251)) (node (lf 6936696433977169445004) (lf 1459212463857246212) (lf 16175177933) (lf 6936696433977169445004))) (node (node (lf 11074183301) (lf 96218610196615) (lf 8781650092566125265038) (lf 3187075)) (node (lf 113810124955783) (lf 62125695672361) (lf 14967087323) (lf 3408201)) (node (lf 10268893331) (lf 106115557187741) (lf 1585320401457250336) (lf 86871082516496)) (node (lf 7010483411371519295630) (lf 13826064583) (lf 62129856716849) (lf 7010483411371519295630))) (node (node (lf 7305658333200028598407) (lf 97318121808009) (lf 114912858284177) (lf 3457297)) (node (lf 1543675923) (lf 106114751766673) (lf 51132995575837) (lf 3539285)) (node (lf 720660063086346376) (lf 9298010295745849426076) (lf 9445746397716005191840) (lf 1572928)) (node (lf 35736342732825) (lf 128106595131529) (lf 9445818463007429755056) (lf 35736342732825))) (node (node (lf 110511187370119) (lf 12685025453) (lf 696403) (lf 3440927)) (node (lf 46731190509573) (lf 12617949332) (lf 123709890863261) (lf 3539297)) (node (lf 102815008776339) (lf 11806208975238779502624) (lf 1908841) (lf 102815008776339)) (node (lf 106113677910161) (lf 5436448837) (lf 8389615675) (lf 106113677910161)))) (node (node (node (lf 2483101701) (lf 11611218085) (lf 7449731143) (lf 210014908956734)) (node (lf 95117487743109) (lf 12819226791) (lf 123709622493385) (lf 3309887)) (node (lf 7822122132367603810436) (lf 33539064504349) (lf 6375989279) (lf 3391869)) (node (lf 8117414157133615890572) (lf 14295834821) (lf 16980484269) (lf 8117414157133615890572))) (node (node (lf 1105927) (lf 1384489) (lf 62128917192783) (lf 3260675)) (node (lf 1187857) (lf 62125695639569) (lf 68725987057755) (lf 3162443)) (node (lf 10671546515) (lf 139100906021021) (lf 123710025212065) (lf 1245208)) (node (lf 8191210140627843072142) (lf 44535120453701) (lf 13577312605488510795824) (lf 8191210140627843072142))) (node (node (lf 13745036271621) (lf 1044931881915957384) (lf 123709085556937) (lf 3326231)) (node (lf 10403111059) (lf 132504104607913) (lf 105181121531399715726917660) (lf 3473751)) (node (lf 972865490711134344) (lf 4228341791) (lf 15906709669) (lf 1966192)) (node (lf 53330676293661) (lf 128107668906121) (lf 1007715) (lf 53330676293661))) (node (node (lf 110510650499205) (lf 11611185293) (lf 12544308438262509879364) (lf 3375401)) (node (lf 99516071190675) (lf 1368215) (lf 139103053717661) (lf 3506535)) (node (lf 1286173) (lf 141300197744817) (lf 62129453998121) (lf 1286173)) (node (lf 106113677893785) (lf 6241755205) (lf 14020088513050675347548) (lf 106113677893785)))) (node (node (node (lf 4630814725) (lf 99517413499013) (lf 16040730831) (lf 141304224686273)) (node (lf 1171471) (lf 16040583343) (lf 123159866671304) (lf 3440961)) (node (lf 1237015) (lf 35738221977629) (lf 123160269373598) (lf 3359103)) (node (lf 34636696838159) (lf 14295801989) (lf 7584211023) (lf 34636696838159))) (node (node (lf 9597689991) (lf 2751766537) (lf 62128917192781) (lf 3416479)) (node (lf 114910844690577) (lf 97318524493969) (lf 68725718605853) (lf 3293515)) (node (lf 2214797335) (lf 106115557073053) (lf 141302345474265) (lf 116558702215196)) (node (lf 35736342749213) (lf 12101532530700077023300) (lf 141303419347121) (lf 35736342749213))) (node (node (lf 40133852274697) (lf 1433773) (lf 123709085556881) (lf 3522841)) (node (lf 29139004465171) (lf 3959857203) (lf 123709890977949) (lf 3277149)) (node (lf 32437673631771) (lf 106115691405471) (lf 15839592612) (lf 32437673631771)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 811059) (lf 53330676293649))) (node (node (lf 92919001391241) (lf 15906218125) (lf 121510599237781) (lf 3178801)) (node (lf 117110136283283) (lf 3557105689) (lf 1826911) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 1153027620231151792) (lf 132506789159081) (lf 85837127663781805736280084)) (node (lf 123708011454621) (lf 14832771277) (lf 114852565098911132447113276) (lf 123708011454621))))) (node (node (node (node (lf 155655) (lf 8264866511433774596240) (lf 15906611405) (lf 140754468831452)) (node (lf 7379454313395251101828) (lf 4228243471) (lf 990910679573102740) (lf 3506485)) (node (lf 117108257235077) (lf 8254873627) (lf 6510338079) (lf 3539313)) (node (lf 121506572181645) (lf 46734412161093) (lf 1639371844329504812) (lf 121506572181645))) (node (node (lf 10000375941) (lf 1368103) (lf 16040845519) (lf 141304157438144)) (node (lf 87420906365063) (lf 62125695688745) (lf 6241869851) (lf 3178821)) (node (lf 2080563207) (lf 68723570810925) (lf 12986944728738600452128) (lf 3506559)) (node (lf 105014166282395) (lf 647239) (lf 16040706222) (lf 105014166282395))) (node (node (lf 13355835527) (lf 92919941079177) (lf 101553901283135817486237712) (lf 3227913)) (node (lf 7674638256168252850312) (lf 106114751766697) (lf 53332555702301) (lf 3424597)) (node (lf 119307280507017) (lf 139100905971869) (lf 141302345441489) (lf 1376296)) (node (lf 53328528793617) (lf 128107132035271) (lf 8892402629997261095088) (lf 53328528793617))) (node (node (lf 92918464454791) (lf 7315267629) (lf 132506252353681) (lf 3391773)) (node (lf 29138736029701) (lf 103915996881045) (lf 139103322218709) (lf 3473761)) (node (lf 102815008792731) (lf 12819226783) (lf 1612349146718289958) (lf 102815008792731)) (node (lf 88521357598865) (lf 1794253) (lf 1675407238955171892) (lf 88521357598865)))) (node (node (node (lf 1204359) (lf 29139809902597) (lf 1695823) (lf 1153060608667254972)) (node (lf 24740957921293) (lf 12819243183) (lf 188021991850006) (lf 3440955)) (node (lf 117110136348821) (lf 12819325083) (lf 778319) (lf 3187075)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 16175177901) (lf 8117288054694580748428))) (node (node (lf 13221666949) (lf 11342766215) (lf 1712209) (lf 3195139)) (node (lf 113811198828687) (lf 35737416605713) (lf 122060556427418) (lf 3424585)) (node (lf 87421443301511) (lf 139101174472891) (lf 1585320401323032608) (lf 105562780467216)) (node (lf 8191075032088930599054) (lf 13423403142) (lf 13577312605488510992464) (lf 8191075032088930599054))) (node (node (lf 1122313) (lf 792726454291169416) (lf 132506252353743) (lf 3522833)) (node (lf 82814444134824463330082835) (lf 132504104607917) (lf 68725718556701) (lf 3359063)) (node (lf 7969714099905612644488) (lf 1564735) (lf 9445746397716005126304) (lf 1638472)) (node (lf 53328528777241) (lf 128107668971721) (lf 1007733) (lf 53328528777241))) (node (node (lf 110512261111943) (lf 11879686285) (lf 745555) (lf 3473695)) (node (lf 46732801187861) (lf 12148048020) (lf 139103322218653) (lf 3359079)) (node (lf 120407194820755) (lf 106115691421873) (lf 7584161865) (lf 120407194820755)) (node (lf 123705863954577) (lf 6241787981) (lf 1007707) (lf 123705863954577)))) (node (node (node (lf 4630585349) (lf 99517145063557) (lf 7449731087) (lf 210014103650366)) (node (lf 95118293082253) (lf 11745419407) (lf 123709622493337) (lf 3350935)) (node (lf 7822230220957885309074) (lf 68723570860085) (lf 123710025195679) (lf 3416479)) (node (lf 1302559) (lf 117111478853765) (lf 1135039063399170220) (lf 1302559))) (node (node (lf 1006706695) (lf 3288670247) (lf 53331750395977) (lf 3293443)) (node (lf 82209907356971112272592904) (lf 62126769446929) (lf 53332555816989) (lf 3195211)) (node (lf 10671546503) (lf 106115557138605) (lf 141302345490649) (lf 86871887822876)) (node (lf 1318945) (lf 40136939708425) (lf 13577312605488242360368) (lf 1318945))) (node (node (lf 22541666164741) (lf 1044931881915941000) (lf 132505178579145) (lf 3375385)) (node (lf 84672462880915) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3490135)) (node (lf 972865490711117960) (lf 4228243487) (lf 15637979301) (lf 2064508)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 1007699) (lf 35736342700049))) (node (node (lf 92919001325701) (lf 15906218149) (lf 12544200348022960848916) (lf 3195179)) (node (lf 117108257235091) (lf 12752044182) (lf 139103053652125) (lf 3178861)) (node (lf 51129237069845) (lf 141300197728433) (lf 16175145161) (lf 51129237069845)) (node (lf 123705863938201) (lf 7315497029) (lf 14020088513050675347516) (lf 123705863938201)))) (node (node (node (lf 9463472261) (lf 12148121765) (lf 14027448463) (lf 141304224555201)) (node (lf 17043571204103) (lf 16040452239) (lf 123159866671256) (lf 3473729)) (node (lf 1677910035) (lf 68723839311925) (lf 123160269275294) (lf 3383707)) (node (lf 86441664234464075638292494) (lf 1630279) (lf 7584210991) (lf 86441664234464075638292494))) (node (node (lf 10134560903) (lf 3288670217) (lf 62128917192777) (lf 3449251)) (node (lf 6493974569610265067656) (lf 132503030849705) (lf 53332555767885) (lf 3342667)) (node (lf 1677910025) (lf 139101174472877) (lf 123709890961569) (lf 123155772080156)) (node (lf 53328528793629) (lf 99135754491495030974873608) (lf 132507057660081) (lf 53328528793629))) (node (node (lf 40134926016521) (lf 1532077) (lf 132505178579089) (lf 3277083)) (node (lf 46731190509587) (lf 3557187603) (lf 139103053766869) (lf 3318163)) (node (lf 50029859676187) (lf 12953575599) (lf 129757942939812) (lf 50029859676187)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 679987) (lf 88521357631641))) (node (node (lf 110511187435657) (lf 1433647) (lf 120960776315076) (lf 3375413)) (node (lf 86321931657349) (lf 4362412057) (lf 6510338139) (lf 3408241)) (node (lf 85837127663781805736230924) (lf 1153027620231151776) (lf 131957033337000) (lf 85837127663781805736230924)) (node (lf 106113677861009) (lf 15906513101) (lf 14020088509751603462204) (lf 106113677861009))))) (node (node (node (node (lf 141838207991812) (lf 8265006124671624773776) (lf 14832738445) (lf 140754468831420)) (node (lf 1155085) (lf 7449600047) (lf 6375923735) (lf 3522869)) (node (lf 117110136316053) (lf 94905178124558541550665754) (lf 6510338127) (lf 3309941)) (node (lf 121508719730837) (lf 46734143692805) (lf 1639378441399271468) (lf 121508719730837))) (node (node (lf 11074117765) (lf 2751782919) (lf 14966972559) (lf 141303352131776)) (node (lf 96217938927759) (lf 35737416622097) (lf 6376087579) (lf 3227973)) (node (lf 10256524826167014998022) (lf 68723570810909) (lf 1585320401457348640) (lf 3539327)) (node (lf 122608365609119) (lf 581639) (lf 1974385) (lf 122608365609119))) (node (node (lf 13355901063) (lf 97318121824393) (lf 123709085573321) (lf 3293455)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 68725987057693) (lf 3473749)) (node (lf 119307817394325) (lf 139100905906333) (lf 141302345375905) (lf 1474612)) (node (lf 53330676293663) (lf 128107668906183) (lf 9445818464107209818288) (lf 53330676293663))) (node (node (lf 110510650499207) (lf 3020201997) (lf 8855378520966094717072) (lf 3522845)) (node (lf 46732801155093) (lf 103366241058964) (lf 123709890928797) (lf 3490145)) (node (lf 120407194837147) (lf 1581121) (lf 1612345847780524070) (lf 120407194837147)) (node (lf 106113677910169) (lf 1794255) (lf 1024123) (lf 106113677910169)))) (node (node (node (lf 9798992004) (lf 1315075283132653572) (lf 7449747535) (lf 210014909087838)) (node (lf 42333143965709) (lf 11879702671) (lf 188022797156374) (lf 3211583)) (node (lf 117110136283269) (lf 104466222637210) (lf 6375989279) (lf 3219847)) (node (lf 8117414157133615939732) (lf 13758963909) (lf 139104396091565) (lf 8117414157133615939732))) (node (node (lf 13221798021) (lf 11745419399) (lf 53331750412361) (lf 3227907)) (node (lf 927837190414786694) (lf 35737416572945) (lf 1810525) (lf 3457353)) (node (lf 10671562903) (lf 103916399665309) (lf 123710025212121) (lf 123154966773776)) (node (lf 8191210140627843104918) (lf 13826056326) (lf 13577312605488510992432) (lf 8191210140627843104918))) (node (node (lf 13745036271623) (lf 1044931881915957412) (lf 123709085573265) (lf 3522835)) (node (lf 10134659219) (lf 132503030833297) (lf 68725718491165) (lf 3408215)) (node (lf 972865490711134356) (lf 4362592315) (lf 9445746397715736690848) (lf 1736788)) (node (lf 35736342732817) (lf 119311039013001) (lf 958563) (lf 35736342732817))) (node (node (lf 84122371432581) (lf 15906250925) (lf 679955) (lf 3522847)) (node (lf 46732801122309) (lf 1564839) (lf 139103053717709) (lf 3424615)) (node (lf 981886983952629915) (lf 141300197744829) (lf 7584161833) (lf 981886983952629915)) (node (lf 123708011454623) (lf 7315529805) (lf 1007675) (lf 123708011454623)))) (node (node (node (lf 2483134469) (lf 12148088997) (lf 14027448519) (lf 1720442135247568958)) (node (lf 112710479126669) (lf 16040452263) (lf 119311307448473) (lf 3375425)) (node (lf 7822230220957683957892) (lf 68723570860061) (lf 123710025097375) (lf 3441021)) (node (lf 34636831121431) (lf 13490495621) (lf 1957999) (lf 34636831121431))) (node (node (lf 1543626759) (lf 2751782921) (lf 62127843418185) (lf 3326211)) (node (lf 82209907429036952849072136) (lf 91882494649641645491191824) (lf 68725718605909) (lf 3244363)) (node (lf 1253401) (lf 106115557138589) (lf 141302345490641) (lf 98966515908636)) (node (lf 18144022470681) (lf 44535120453641) (lf 13577312604388730732592) (lf 18144022470681))) (node (node (lf 40133852209157) (lf 483373) (lf 114912724066449) (lf 3408153)) (node (lf 1220629) (lf 132504104607889) (lf 123709890978005) (lf 3539287)) (node (lf 1269787) (lf 11732417495893935505438) (lf 15906414757) (lf 1269787)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 1007667) (lf 53328528744465))) (node (node (lf 110511187370117) (lf 12684992653) (lf 12544308438262509879316) (lf 3244331)) (node (lf 99516339626131) (lf 4362510377) (lf 9298167940976811278492) (lf 3309933)) (node (lf 85835946946058649289785356) (lf 141300197728417) (lf 16175145129) (lf 85835946946058649289785356)) (node (lf 106113677893777) (lf 6241755149) (lf 14020088513050675216444) (lf 106113677893777)))) (node (node (node (lf 10000343173) (lf 11611185285) (lf 14966972615) (lf 141303419248833)) (node (lf 25840603766799) (lf 8781505959783715618958) (lf 119311240331416) (lf 3506497)) (node (lf 2080579607) (lf 68723839311917) (lf 122610177917086) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 5302198343) (lf 909391) (lf 86441664369572614550798358))) (node (node (lf 11208302727) (lf 7046832169) (lf 53331750363153) (lf 3514795)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 68725987057749) (lf 3211601)) (node (lf 10330320810210796666888) (lf 139101174472861) (lf 141302345474257) (lf 1277980)) (node (lf 35736342749209) (lf 12101532526851584983048) (lf 141303419314385) (lf 35736342749209))) (node (node (lf 40134926082057) (lf 1532079) (lf 132506252353737) (lf 3293467)) (node (lf 46732801122323) (lf 1482805) (lf 121510733455517) (lf 3375457)) (node (lf 10404369013426366930962) (lf 12953575583) (lf 15570862244) (lf 10404369013426366930962)) (node (lf 88521357631633) (lf 8560262142083443753096) (lf 8389566549) (lf 88521357631633))) (node (node (lf 110512261177481) (lf 4228259887) (lf 120960776315028) (lf 3391797)) (node (lf 99516339658901) (lf 171528109326360) (lf 6510338139) (lf 3441009)) (node (lf 86322065875085) (lf 1153027620231053472) (lf 1941613) (lf 86322065875085)) (node (lf 123705863905425) (lf 14027432077) (lf 141304224653533) (lf 123705863905425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12223abc3a10911 0x3a3acc3a50a02 0x1b8a3adc06300de 0xb9a32cc6590e16) (w 0x1d76084821b0682 0x122a3afc5e70c25 0x1754309476188d6 0x1ac03b800e8ec7)) (q (w 0x1d9e282848e8ecb 0x1b323b4c33705d5 0x1db6354876b8e3a 0xe842b883bf091e) (w 0x1dc638a87128edf 0x149c2f987738dc2 0x1dde2cc86108eeb 0x19523bcc5890c09))) (q (q (w 0xabc3a2477b8ed6 0x1df603180690e62 0x1dfe28b851507d1 0x3a3c0c46b08ed) (w 0x1c6a3c1c0f30206 0x1e1e38887858e3a 0x179c28885f70c26 0x1bf63b886fc8f13)) (q (w 0x54a3b3c11f0ecd 0xd84130478b83d2 0x79c0a9436186b6 0x1d3424b874e8f1b) (w 0x1d323c8c7330f1f 0x1ccc3c9c7510932 0x1b8438a86648f2b 0x1b3438e86c08ccb)))) (q (q (q (w 0x1d0c0f7874a8f2f 0x173c2b147998ea2 0x1e7638a86988f37 0x1c6c3cfc71d0dbd) (w 0x11e23d1c52b0f43 0x1d0a3d2c4890f2e 0x1c0c36947a783d2 0x1c5436147a98de2)) (q (w 0x15623d6c6e10f57 0x15e42ac47af8b12 0x1e7e3cf86cc8f63 0x1ba437347b38912) (w 0x12a418281608dcf 0x12a638586c4860b 0x14923dac5d50c1d 0xe3423e47b78f5a))) (q (q (w 0x11d62358474871b 0x49a3dcc71d0d2d 0x7740d546518ca2 0x129c25285248f77) (w 0x1ef61628260894f 0x1bea3dfc1dd0359 0x41c3a747c18e3a 0x1b7435d47c38e8e)) (q (w 0x9641f087c58cf2 0x1f2607d82ea8f8f 0xbd23e5c0fb001d 0x1f3e1af87cd845a) (w 0x18223e8c22d0095 0x18e432947d3868a 0x1f5613482608ca7 0xbaa33fc7150cfd))))) (q (q (q (q (w 0x8a417a47d7868a 0x1ee63dc871a8fb3 0xfa23edc6e90d91 0x7743a047dd888e) (w 0x135c1f447df83ea 0x1c7437647e189c6 0x1f962f686128fc7 0x9623f3c5890b85)) (q (w 0x1f0438d46798cf2 0x12ac20083e88f83 0x10062a78551083e 0x172a3f4c2d306fd) (w 0x3a3f5c58f0592 0xe023f6c1310256 0x1f2a3f7c1f3067e 0x131c2fb47cb821e))) (q (q (w 0x1fce1c984808fe3 0x17da3fac07d02a5 0x1e1c2fa47f7895e 0x1fe61cc847c8f0f) (w 0x1fee149828b06f1 0x3f43fec0f1001d 0x200607e81548fff 0x200e09587ed0eca)) (q (w 0x54c0a780f10ec9 0xe4c2af48039006 0x201e38586d0900b 0x202e24488098e42) (w 0x1b8c406c70b0d59 0x2046295880f8782 0x204e1a9835504b1 0x1c33b87090c5d)))) (q (q (q (w 0x157c13a8594902b 0x9d412a48178ab2 0x98240cc59504de 0x17da40dc3310686) (w 0x17da31dc63b0e26 0x86c17647138ee6 0x207e2818488903b 0x1aae36187150d55)) (q (w 0xba2410c26f0ab5 0xd1c1304823843a 0x1e8430943338666 0xd44284852b068f) (w 0x18de31c8636904b 0x1b5231cc76b0e21 0x1a941c446d58dd2 0xf8435983898c56))) (q (q (w 0x209e07b82ea8d4b 0x149c2fb83690ebd 0x18f436f87110e42 0x122436686d10c86) (w 0x12fc2ef85e708d6 0x1304076847686d3 0x179c2fb46438bc6 0x20ae1ac837c9053)) (q (w 0x149a3d9c7b30a4d 0x1c5c2f9482d8f5a 0x20be23b86c50c7a 0x149a418c7130a4d) (w 0x190432d48338f3e 0xdfc19d83608cb7 0x14aa41ac1e10702 0x38c39b48378886)))))) (q (q (q (q (q (w 0x20e625487168e6f 0x1b242fb85d508ed 0x1a1431e863f0e2e 0x18bc003463f8d02) (w 0x177c31f462f8c62 0x18f436284768c63 0x11dc3cb881e8c7b 0xa2c1bd463f88d6)) (q (w 0x5940d746818526 0x20ee2bf85c48d93 0x1612121c2430ab9 0xf84359862b0dea) (w 0x18ae1a686108b0b 0x1a1a37ac1650321 0x205412c46418c82 0x19de33b82588d0f))) (q (q (w 0xf8240ac5d50be5 0xca413046b78d6e 0xd041978260907b 0x20fe2ea85f6865f) (w 0x1b94420c7030e01 0x21160b384ac9087 0x1aba423c27105d5 0x39c39b46af8e06)) (q (w 0x212604881928e6f 0x11e2425c5930c15 0x175c309484d8706 0x195e3d58656909f) (w 0x18a2428c35f06f1 0x149a1c4c0070712 0x73429346298982 0xda6281836890a7)))) (q (q (q (w 0xde232bc65708ed 0x140c3d9485583d6 0x2166235881e90af 0x157a3cec79d0d85) (w 0x58c0c7439b8736 0x21763cf852a90b7 0xe4c1ef485f891e 0x218e1c9847c90c3)) (q (w 0x3e4432c16301a9 0x178c260863e90cf 0x21a603780be8c7f 0x52a31fc0ed0c7d) (w 0x1c74339486b8236 0x21be06881ac90db 0x178419381bd1061 0x160c19285f490e3))) (q (q (w 0x21d6403848890e7 0x2ba434c09110d1 0x2040aa40af852a 0x21e615a836a90ef) (w 0x20f243dc12f02a5 0x884176487d866a 0x22062bf85ae90ff 0x220e28883510c25)) (q (w 0x1e04442c8390bed 0x178419380ed099a 0xbac40e883c910f 0x158c2e98616903b) (w 0x21f44118260907b 0xe84288848e9113 0x12342ec85629117 0xdf415f887c911b))))) (q (q (q (q (w 0x1dec09f488f86fe 0xf02448c88b0ef7 0x35c09f48938882 0xe0c38e84810caa) (w 0x1444445876f0d9a 0x225602f811f036e 0xfa40b880ad0361 0x120c27184d70a5e)) (q (w 0xbc12f83370902 0x1f2c176881d05d6 0x11da40ec00f03de 0x225e2668885910a) (w 0x226e2ef88998bce 0x38c18883390eaa 0xba401582ea913b 0xcdc44e873e913f))) (q (q (w 0x1d3c235889f113b 0x4cc09a800f103a 0x122a450c35f05ea 0x1b0c38a85110d9e) (w 0x177c26680e308ee 0xce419b87550e7e 0x183a361c46b023e 0x22962f388a38b32)) (q (w 0x187c39087550ea6 0x1b441be870b0c3a 0x1444089848b03f6 0xbd4175889f019e) (w 0x22a62668476914f 0x22261ac835d1111 0x11c423586c3114e 0x22843a1811f026e)))) (q (q (q (w 0x118406048a78e96 0x16404d874d0e62 0x4fc0d1804d00be 0x1c7438586550cd6) (w 0x1f1a04dc6cd0da2 0x16ba455c15b02ba 0x16d2456c71d0df6 0x87413048af8f82)) (q (w 0x22c6174835906ba 0x1f72459c2fb0e8e 0x11f41eb84e309ae 0x22423eec4930726) (w 0xf43ee874d00be 0x1cfc0db88b305ea 0xbac06b810d0f96 0x1d1c4508743023e))) (q (q (w 0xa44215489185f6 0x14f41f4837f051e 0x138c26b853b0a5e 0xf0406b842d0906) (w 0x1c7432a86a9027e 0x22543b786cd0706 0x17c2b883a11116 0xa3e28881b7023e)) (q (w 0xe4c01e87cb0901 0x183a148c4930fba 0x1f14409452f915e 0x23c046853d87c2) (w 0xa3c148874c8f8b 0x21f439f835d05ea 0x229c3a78891066e 0x1d1c3a588a10e86))))))) (q (q (q (q (q (q (w 0x1aac1e1481385f6 0x2246110800e8d57 0x1d1c149887d1165 0x14c423f48af85f6) (w 0xa3c3a648b38a6a 0x207424087430926 0x1cfc176800b005e 0x20763e582eb066e)) (q (w 0x135c3a6849308fd 0x97c3a1816f051e 0x22cc0d948b58e7e 0x35445a81ef06fe) (w 0xbac19b881d001e 0x8c43e5828b052a 0x1fe43bf481d8466 0xdf40d985350a62))) (q (q (w 0x21b436647f983de 0x17c2b8888b0482 0x1d0c08f87dd0e9a 0x21f417482090ff2) (w 0x207401f8043045e 0x116c1f447dd844a 0x5a405f87f9889e 0xb64130830f02fe)) (q (w 0xdf41bc861f04d2 0xba4175811303f6 0xfc021822f10fa 0x11da0b4c00d0012) (w 0x1334459c7610f2e 0x1cfc08f85110bbe 0x18740fd87990eaa 0xbac34087fb01ae)))) (q (q (q (w 0x22d6235874b0a42 0x22de38587171051 0x38c44c48b98d8a 0x227445a48998bbe) (w 0x1d3c23581690462 0x1d1c45782f30fba 0xbec09b82330e96 0xcec13041699026)) (q (w 0x195c09f433b8656 0x15a43d4848c8caf 0x204e17d87468fbb 0x22762cf85a10f8d) (w 0x22be3e584930fe5 0x1cfa45dc5d90acd 0xce419b87551136 0x12411888b50622))) (q (q (w 0x22f611988a708d6 0x1d3a45fc88905e9 0x22d617588b50f96 0x22bc3a780e31179) (w 0x8c445a83370e7e 0x22d611988bf0092 0x9a439f81b70135 0xba406b810d04e6)) (q (w 0x222c130887d05d6 0xd641ae811f0a22 0xbd43a1874f069a 0xeb402488a1114e) (w 0x1d3a04dc8b50e9a 0x229c1d688af915e 0x5a404d82f3008e 0x1bfa04dc2fb0e8e))))) (q (q (q (q (w 0x26c3a541698e16 0x1e043cb848c8137 0xbb237fc46b0742 0x229e08181550042) (w 0xdfc1c0835d0675 0x98419d882a916b 0x20ae45a82cd0582 0x154245ec4cd0bed)) (q (w 0x17ea460c4e908a6 0x179c29745fb9072 0x20e638186f08a5f 0x1692436c86d0dd9) (w 0x230e2a785c7084a 0xe4400483af07ad 0x61c27c811707c6 0x54c0aa84ab019e))) (q (q (w 0x118403e854f0aa2 0xe4603b8800830f 0x12ae19384cd0f11 0x56404e809f0d0d) (w 0x6e40cf81a302b6 0x54c00f814e813f 0x53c079875a82b7 0x1ab227cc1ff02a6)) (q (w 0xa2c1bf416982d2 0x231619a887d06c2 0xdf41c082cb06c1 0xa7e053829e918f) (w 0x21f44628361057e 0x982462c8c7066a 0xe041ac835d059a 0xb0419d48c986fa)))) (q (q (q (w 0xd6413048cb916a 0x233e0b2830e919b 0xb9a468c38307ad 0x1cca469c01f0042) (w 0x10242ac409b8136 0x2fc2be80990806 0xfc27c85450932 0xb6411881310086)) (q (w 0xbac13480ff0206 0xdf430f823305d2 0x235610087fb06f2 0x40c007822f10f9) (w 0x15a246bc8d501e6 0x1341d0824110da 0x1fb40a7814b0f2a 0x8242b785990442))) (q (q (w 0xdfc30f875305da 0x235446b887d0516 0x21b611282010a42 0xe0246ac5890c0d) (w 0x235e43e82e90faa 0xbb2436c2ef10d9 0x4c40a1812b1122 0x21b444482f51123)) (q (w 0x1f5614687d490db 0x35c07f88a90e7d 0x187446b48d98bbe 0x120246bc35d06b2) (w 0x102404c48db820e 0x18de31b800691bb 0x5ec0be808d1155 0xb0443e408d8372)))))) (q (q (q (q (q (w 0x54c01f88be9157 0x80408187830fda 0x53c45387ec917f 0x4dc4368201117e) (w 0xce446b837c90db 0x98245fc7550c3a 0xdfc194833506ba 0x1d6c0aa48d78702)) (q (w 0x13e4098812b0f06 0x1d4c159873111bf 0xa8410088d70c3e 0xbb401380c691c3) (w 0x50e0a181450fda 0xe843a181250fb9 0x3ac0d980070b32 0x226c17a82950192))) (q (q (w 0xc441b7887d0eb6 0x1da4175814b0e7e 0xc5c44d40c988d6 0x32406b80ff0e7e) (w 0x22fc46b846b0286 0xacc155873104b2 0x151429a8753054a 0x1e543a788d70c3e)) (q (w 0x19d431688e1092a 0x148417f86890e1e 0x8041b3813705be 0x21b411a823f0542) (w 0x50e3c487428193 0x3120a2c3a10ad1 0x1c6c441423f814a 0xd441b586970e3a)))) (q (q (q (w 0x1d0c3a582a58bce 0xc840f481b505ff 0x3243a581f50e7e 0x1a261a88788862f) (w 0x1fb2436c25f0691 0x21fa0a0c14110fe 0x22fe09887ed0f06 0x22e626688b90f01)) (q (w 0x3fc3e1873f0bbe 0xc4445f814f01ae 0x234c0aa48e185be 0x234e09887ed0f06) (w 0x1cfc2ef83211171 0x53c06b80ff0f86 0xb7c18b88e111a6 0x10aa18bc0c90e96))) (q (q (w 0x168c00780410076 0x14cc0b783e901aa 0x181427484d90a82 0x1ee430a416f8b12) (w 0x5ba215c59906d6 0x7a40a882ed0042 0x171a0b7c26103ea 0xa6c2c486050a82)) (q (w 0x1e0c11782f5051a 0x1444215875302de 0xcc413083510282 0x3243a583110686) (w 0x1d0c0da83170eaa 0x163c303414183d2 0x16bc3e0861482df 0x15fc2b785990a22))))) (q (q (q (q (w 0xd4446a87530c0e 0x7a40a087430e96 0x50618b87550192 0x10c42a884af0119) (w 0x1aa41e0842d0872 0x1224366871d0cc6 0x9f41b287430a22 0xc441a1833104c2)) (q (w 0x16d40b483c0811b 0x1d4c0b4c4410b32 0x11ac04686070b12 0x1d3417a83a10ae2) (w 0x1cc439f8765007e 0x3cc3c187c3009a 0x54c27c80d701fe 0x50445387ed029e))) (q (q (w 0x23616f83170eaa 0xabc39881ff11bd 0x236064874b011a 0x10aa0a0c84705d9) (w 0xbd218bc51106a2 0x1d4a218c225069a 0xbfc18b87550c32 0x1d0c0da82eb0622)) (q (w 0x22b221cc14f03d2 0x1854305871b0afe 0xc5c2cc856f0622 0xd4428886190ea6) (w 0x1d5419082fe8a67 0x7a42a187430a66 0x10e407f873f039e 0x22fc27c8731055e)))) (q (q (q (w 0x1e741b545338e96 0x18643aa832111b2 0xe841a681690ea6 0xfc3a682f50ae2) (w 0x14cc0a9804d0eca 0x1f0c235878301e6 0x3fc39f81cf05be 0x13e439882af0872)) (q (w 0x1d3221cc74b117e 0x32421c44f991a2 0x177c344408d811a 0x21fa21cc321099a) (w 0x1a8c35045338206 0x150e1a8836a8a83 0xbd4350c2950365 0xa2c17a471b86ca))) (q (q (w 0x1ee6064874a8f3b 0x162430285390b8d 0xa5e14b828b0a73 0xbd4146829b0a71) (w 0x1e9c0a54297852e 0x904244804d0a22 0x1c7438186730da6 0x14e62b486ed0de2)) (q (w 0xd943a181bb062d 0x14e411286f185ea 0xa5a3d3c2b10b32 0x15c43d387530c32) (w 0x824188881b0742 0x1f5c17682eb0e7e 0x1d3c3aa889108d6 0x4dc2908795092a)))))))) (q (q (q (q (q (q (q (w 0x153430185c6852f 0x12c1d58417083e 0xbd414c828d0536 0x235430c881b045e) (w 0x8bc37847a78c32 0x1e02378c3111036 0x1c7436386ed0f36 0x16bc38086fb0e06)) (q (w 0x12bc2bf83a10b32 0xbd23cdc6090c0e 0x158c11285d30c56 0x1c7439186ed0ad2) (w 0x16bc38086fb0e06 0x182c2bf83a10b32 0x15cc378879b0a76 0x1cfc3d387530562))) (q (q (w 0x51c07f81490f06 0x1d54448829701ae 0x4dc29087950932 0x122a0a3c4950e9e) (w 0x179c28888831012 0x16be448808c852f 0x7fc17f82af0e61 0xabe18881b503d2)) (q (w 0xd943a181c305fd 0xbd4398830904c2 0xc443be803f00c6 0xa5414c82f485ff) (w 0xd2416181810186 0x119406a830b04c2 0x8417f8085001e 0x17c411982af0296)))) (q (q (q (w 0x18ae17582ed0282 0x1d0c21685110a5d 0x1f541b281810186 0xbd413083490532) (w 0x14e406a82250616 0xe842cc8085001e 0x8417f82b10ae6 0xabc315814b0ea6)) (q (w 0x50417682eb0412 0x1e5424c85f10466 0x51c23581370a42 0x22da0c0c4950e9e) (w 0x1cfc3628321099a 0x16bc0c080ff11b2 0x1d3c23581470bbe 0x32404684950f72))) (q (q (w 0x16641d087dc811b 0x1f2c02382908193 0x1d3c44a874d0fe6 0xbcc45087430d86) (w 0x1d2c39983370e7e 0x11c1d64147811a 0x1d3c249874d051e 0xbcc45087430d86)) (q (w 0x21f41ae83370e7e 0x1d2c0468733028e 0x1cc41598752828f 0xde41bd82030c3e) (w 0x51c17881818542 0x51e3a5808d0136 0x22bc147c46b1131 0x2074147874e8523))))) (q (q (q (q (w 0xbd41178291075a 0x21f43aa873f06ba 0x1ccc1888339066e 0x8bc4588180845f) (w 0x23404d81470e96 0x7bc1b0837e8137 0x60638586ee828f 0x26c117c2fd0e65)) (q (w 0x139423f408d811a 0xa4601f800e8137 0xabe19e832d04c1 0xbce0a9815b0521) (w 0x82c05c87c5013d 0x124417183a50476 0x1b4c33686830c9a 0x1c1425087030d46))) (q (q (w 0x10642d8851f0e02 0x180c2a58551085a 0x178c2cc85610afe 0x6e4076851108d6) (w 0x1d2c19f873f0ea6 0x1d1c3a1831105ee 0x22a2105c755011a 0xbfe2f1823b81da)) (q (w 0xd2e12d825f0695 0x11ac3b0879705fd 0x46c10088cb0e7e 0xeb609787430a22) (w 0x12dc2c1859b0a79 0x17d43af860f0992 0x1c2c38887211052 0x1d4c36686d10e3a)))) (q (q (q (w 0x18743aa85e70c3e 0x178c08d848b0a73 0x4bc3a1851108d6 0x1c7436087808a7b) (w 0x1d840c986cd095e 0x1fb408d8155003a 0x9822d7c1310ffe 0xdfc2e3835904f2)) (q (w 0xd743ce837e8c57 0xd341af81428cdb 0x27c10682e28287 0x1c2c374866b0d0a) (w 0xef2341c6ad0d62 0x11f421683830742 0x18aa1dec74d0aa2 0x1096226854f084a))) (q (q (w 0x23c0cc83071139 0xb8c11c80b9016e 0x1a3439086850c2e 0x1a0c38586e90c92) (w 0x15ac1de86ad0d62 0x147c21684a10ab6 0x10943f0854b0aa2 0x1d542f385e10622)) (q (w 0x1d0c0dc8511055e 0xbdc3a5833b0e7e 0x22ca05bc08d0e8e 0x1784255419988d6) (w 0xc4429c87568473 0x2e2255c51108d6 0x15941d287c5046e 0x193437684910c2e)))))) (q (q (q (q (q (w 0x1a8c38e86d30e46 0x1c1437d84a10e06 0x10642d883e90e02 0x180c2a58551085a) (w 0x15842eb85db0afe 0x554015802d0416 0x1d2c10087651182 0x44046874705ee)) (q (w 0x15bc3aa846b0a22 0x1d0c0dc87530b32 0x1743b683c08417 0x1d341d087610882) (w 0x1d4c398856f0416 0x1d5415782c1057e 0x2343a382f70e96 0x82e15087430a22))) (q (q (w 0x1bfc16c81870e99 0x17c41d684cd0696 0x8cc39f80ed0416 0x1fb4095812f0236) (w 0x8041be837f04d6 0x11c417882f70e96 0x61e04687470bc6 0xe8402681690e61)) (q (w 0x1d340aa82bf0ade 0x200c3ff833b0ea6 0xdf409881871196 0x1d2c100837f0542) (w 0xbc4046874705ee 0x5540118480830f 0x16bc39f4023820a 0x1d54188832705c2)))) (q (q (q (w 0x178c0c3861d0a7a 0x1d0c28880230e9e 0x1d2c100812f0fda 0x8e046874705ee) (w 0x1334118814305e9 0x1cfc08b8755001a 0x19b4188833b055e 0x50e3a385e308e2)) (q (w 0x156c2b083cb0e99 0x181c3aa852f0882 0x1444165826f0e62 0x9843ea856f0b32) (w 0xd7c1ac87530e86 0xe041be88c90542 0x8d404780b8830f 0x1bcc30b8567113a))) (q (q (w 0x1c2c37486490e42 0xef425086ad0d62 0x1f841f485db05b6 0x109405b842d08b2) (w 0xabc3aa85e71186 0x14443a683a10ae2 0xcec39f87430372 0x2343a382f70e96)) (q (w 0xacc220852e816f 0x2dc3a985990373 0x1444131827104f2 0xdb42b8874304c2) (w 0x1d341a6835f06b2 0x1d6c3b282f50e62 0x1d543a780f505e6 0x19b40c382af0286))))) (q (q (q (q (w 0x53c06b815b0466 0x8040118153009a 0x2343a382f70e96 0x3c41a58230816f) (w 0xdbc17a82f3007e 0x8c20a1c153029e 0x1d320adc7fb007e 0x1cfc40181878eae)) (q (w 0x82e288846b0472 0x1d9439881b90e99 0x82c3a780f50eb6 0x1c84288870b0da2) (w 0xd341af86110e86 0x16640a1815b05ea 0x1d543a985e70ade 0x54c05b861d0c3e))) (q (q (w 0x8041198023029e 0x2343a382f70e96 0x1cc402e88928047 0x2de16082bf0ea6) (w 0xabc39f823b0ea9 0x1aa436080b70676 0xdf41bf86cd0e3a 0x15c408d82f1091a)) (q (w 0x2de23585e30742 0x221a0a1c35f05e9 0xabc39f87550bce 0x1f54410415b8676) (w 0x23241ac857d04c2 0x19b40ad838106fa 0x183a05bc233016e 0x1b44288870b0e42)))) (q (q (q (w 0x46c097848d0e86 0xbd4350874282b7 0x6e61b784ab0676 0x1d0c39085110c1d) (w 0x10c37781b30e16 0x8943fd82310ad2 0x144443a420b85ea 0x18443a182358e42)) (q (w 0x6e4105834d06be 0x1664443873f02b6 0x14d43aa87530bce 0x11ac05b861d0c3e) (w 0x1d3c2b883a10bc6 0x8c24a84990f26 0x1d2c10082330a42 0x8e046874705ee))) (q (q (w 0x1d7a05bc6a30cdd 0xbec399415b8f0e 0x8c105c7470373 0x179c4414023811a) (w 0x235c45588c8811b 0x8ee19c82ea8473 0x2ba178c5110ebd 0x3fc3b440af8086)) (q (w 0xd2e09a87ce85e7 0x222a1b6c1f110d1 0x177c454436f823e 0xef60f588c6875b) (w 0x20ba1e5c4c710e1 0x15b406444258bbe 0x11660f588c48193 0x1a0b4c56d02d1))))))) (q (q (q (q (q (q (w 0x18b400344918c6a 0x1e31980068943 0x962066c64f0199 0x1a2c18342598cea) (w 0x12ae35983e0860f 0xf8228fc6b507c1 0x1aec1f045398d72 0xf8635e83e08a7b)) (q (w 0x19a22bec7070bc9 0x1c5418345af8e3a 0x16c6381864a860f 0x19322f2c6a30ccd) (w 0x1a8c066462b8d46 0x12ae38684aa819b 0x962250c70f0941 0x1c3c28f42598e1e))) (q (q (w 0x18b638486448a3f 0x1a9a319c7090ce1 0x1be400346358e12 0x14e637c8538800f) (w 0x197a322c6dd0c8d 0x1b7424846478dba 0x14f636e853c8923 0x2092324c6950cc1)) (q (w 0x15d4430464b838e 0xe5c1ef464d88be 0xbb2327c57508be 0x414007465f842e) (w 0x15ec1ee466181ea 0xe8c317466788be 0x19a6245848f08de 0x2332337c21505d9)))) (q (q (q (w 0xe041be82bf0596 0x19d61ae837e8ce3 0x1a0e33882af057e 0x1a2e14682990179) (w 0x1a3616582bf04c1 0x1f9234ac34d06f1 0x10ec1f046a189fe 0x1a34398443b8866)) (q (w 0x14f437b85868d47 0x1a843d085268b0f 0x11da27fc4b109fe 0x1b7c3d587850ec6) (w 0x262353c5270dc2 0x77c39c44038806 0xea41eb46ad8e5a 0xe36277838c8d63))) (q (q (w 0x1ace0488073018d 0x11da11fc067047d 0x31a35ac60b095e 0x24403983e90896) (w 0x1aee04a80bc8d73 0x67a1a9c3530c25 0xe0235ec727016e 0x17ac2fb46c38c42)) (q (w 0x1acc11f800e8d8b 0x9fc1408614847f 0xa7e1b2829e84ff 0x184a359c33905d1) (w 0x3a1a7c34f0bde 0x10fc1e1402f805e 0x2a422880c28787 0x1b462bf85ca8d9b))))) (q (q (q (q (w 0xa8e15182a90cf1 0xdea154c35d06f5 0x77c11f46dd86be 0x1ba607d87f2847f) (w 0x1f1a376c80f0a59 0x434175434f869e 0x11541f446ef866e 0x179c41846f18892)) (q (w 0x21f237cc5090def 0xef422c888f0536 0x12fc29343bd83d6 0x1c0625f86a688b3) (w 0x982381c4c70a4d 0x30a166c2cd0582 0x210c29447058586 0x1c2607d84808e0f))) (q (q (w 0x149c385c7ad08ed 0x149c3d0860e8e1b 0x1c562f3860e8e1f 0x1c76086832f05d5) (w 0xeb21e1c05b0785 0x74061472d81c6 0x14144184739818a 0x1df621e85228ed3)) (q (w 0x1f5a3c3c4970fe5 0x10fc295479381fe 0x7404c479783ae 0x18a200ec0c3018a) (w 0x17543ab462983a6 0x1e7608d82f48f37 0x9420381850131 0x61605f80c504da)))) (q (q (q (w 0x181a3d0c41f075d 0x40c0aa46078b26 0x186430247a780ee 0xb3433a47b98b12) (w 0x1f16464832d055e 0xdf23e5c7250c29 0xe840b447cf86be 0x1f5e3b9852882d3)) (q (w 0x122a3eec5d50915 0xb8a3f2c5270f3e 0x179c1e5480381ae 0x175441843cb8a12) (w 0x1eac2f182ff064e 0x203e25f85270dc2 0x54a3e2c61b0f89 0x166430a481d825a))) (q (q (w 0x20961a885091043 0x8c2417c42d07b1 0x2540634843852a 0x218621180b0908f) (w 0x210a434c7ed0295 0x10e0d982f50086 0x312421c8bb0ead 0x1f2a438c0a7085a)) (q (w 0x1d5c3e5c5990daa 0x222e3b5848a90eb 0x224607e806f0295 0x1f942e885d50ed1) (w 0x43e087887e8ed3 0x192c36f85d51115 0x10b42e3464b8a56 0xe84247488b8afe)))))) (q (q (q (q (q (w 0xd1e1a38526912b 0x123c3d4c7a90ac5 0x1f063e085ac9143 0x218a43fc10910fd) (w 0x16c0b448a78926 0x1dac3f1888c9153 0x22ae1458230911b 0x172a456c6a90781)) (q (w 0x80c34148af88be 0xd061a088228d07 0x1f92411c46b0191 0x22c625984fd08da) (w 0x18a2400c0751001 0x71441b46298a06 0x42c1ca84849167 0x22de10b82e6890b))) (q (q (w 0x52a45cc33f0c11 0xdfa45dc1e500f6 0x16242ad48bf869a 0x230e0eb88369183) (w 0x172a462c36106f1 0x193a463c58905a6 0x9ec2ca464f80ee 0xad422085b49197)) (q (w 0x234e13c859491a3 0x170a34dc80d0d35 0x149a20dc5cb0836 0x212c130480d8a0a) (w 0x3cc32f48d79036 0x237e22f83de91b3 0x54a470c0f50fe5 0x1fca471c13100d6)))) (q (q (q (w 0x41c17648e5820a 0x182a474c21711cf 0x2040a948eb895e 0x9cc11148ed8932) (w 0x23c60b5830e91df 0xba2479c07307ad 0xe9442c48f5842e 0x1ef615c87bc91ef)) (q (w 0xf7c2108041075d 0x6f441648f987aa 0x1c3a47dc4c10c86 0x23fe25f88fd8bce) (w 0x24060ed81c70e55 0x18da481c3330c15 0x21ba482c0df01de 0xd8c46b486f819e))) (q (q (w 0xc340b848d786ca 0x111c22983e882e3 0x111e1848260861b 0x114e015801f0499) (w 0x1fc20b8c1710359 0x14aa3f8c5e7064e 0x126a483c43f038a 0x24260a5814f00fa)) (q (w 0x242e26383211061 0x19ba486c26b0499 0x7c128490f8206 0x1ed42454215842a) (w 0xb9e08182e68f6b 0x24462f385030c1d 0x2312489c4bf0f01 0xca447a48c583ce))))) (q (q (q (q (w 0x245e1c98482922b 0x95248cc1c11019 0x126443b491b8432 0x52c040849a90ef) (w 0x13b4304491d829e 0x5ae0b580d4923f 0x13520a6c0810299 0x137423e44d587da)) (q (w 0xe3624b838c9243 0x2382204c4091195 0x124c32648cb892e 0x193e24c864e8c9b) (w 0x1a0a3f8c5e10fe1 0x140c32546838c3a 0x45400581188c97 0x146c1f3851c8017))) (q (q (w 0x4662818874822b 0x146e3a2807f0e61 0x14763a2806d001d 0x21d625884bd07c1) (w 0x172a355c6ab08e5 0x1542470c58f059e 0x117c24f455188c2 0x158a2a5c54b0a9a)) (q (w 0x47424545638742 0x1a411682509247 0x249e1d0848c924b 0x24a624a820102a9) (w 0x1cae39581d10e69 0x1cac0de81c50e51 0x1e7e3cf87608e57 0x16b42da82650b0d)))) (q (q (q (w 0x16b63d188a28b0f 0x63c14c8277088d 0x111e0d787bf031a 0x183a1cac39511e5) (w 0x6b22f6c5ed0a16 0x14443da41ad83da 0xfb429347bf823e 0x1d5c22248f38a56)) (q (w 0x147c3e386bf055a 0x14ac47985ab081e 0x8b412944458502 0xdaa2d5c0690a3f) (w 0x1dac3738699088a 0x71c33e86850cfe 0x17bc35086150ec6 0x11161a885090c26))) (q (q (w 0x241a33fc5770ea5 0x209433f46858a12 0x1d5a33fc2f70e8a 0x209636f86bf8ed6) (w 0x204398874d0d0a 0x1d8c150825500f6 0x1a16399850906a2 0x2e41fb82670f8d)) (q (w 0x2043a6843f0a52 0x1ffc10340b9809a 0x122a133c15102a6 0x148413383f78236) (w 0x48c00d862e84cf 0x122c23c86b70072 0x99c3c888f3103e 0x167c2d080b90eae))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc4928509032a 0x95205cc0b30412 0x1d4c398807b05aa 0x16c437385990172) (w 0x1a7434f876b0f56 0x1a141b586970d32 0xb8c10487330cfe 0xbe417b8745088a)) (q (w 0x213c3b181c706ce 0x17bc2e686a10c2a 0x2e61a885090c26 0x20439889070e99) (w 0xdc31b426780f6 0x5d406d819f0342 0xdc0d040db81d2 0x37c482815f033e))) (q (q (w 0x192436c80db09aa 0x23cc20783e10956 0x16bc01bc5270a56 0x36e34f86e70d2e) (w 0x12440af809d0341 0xab4398409d8c8e 0x52c31781f10cee 0x1cfc245811b024a)) (q (w 0xab404e867881d3 0x1ec3758731016e 0x37c07780e904ce 0x27606b81c701da) (w 0x3a63998081030d 0xfdc0a887570f21 0xdac140809d01d2 0x71c403873301b6)))) (q (q (q (w 0x1a843af86150ec6 0xbe405c80d70bde 0x2761a885090c26 0x27433586e3006d) (w 0x1a843af8615038e 0xd4428486130bde 0xbdc3a240378172 0x1cfa01bc037013b)) (q (w 0x13042ab87551206 0xf741ec8791097e 0x1ccc04083b1095e 0x174440181508173) (w 0x207c3c7811b0bba 0x2e41ce8859091e 0x95412982090452 0x2e639983b10102))) (q (q (w 0x171404c84290181 0x36e1f185891206 0x17842f386d10be9 0x1712074c7550c4a) (w 0x8642c480db0b4a 0x94c11480e90426 0x1cc43a9807b04aa 0x2e43a68907087a)) (q (w 0x149c29584af085a 0x1904284852106ce 0x1c84403871f0ee2 0xdac15087250dce) (w 0x150417c8733013a 0x71c1a880370e4e 0x1d3421e87528173 0x14ac06dc5790aee))))) (q (q (q (q (w 0x1c94373809d0172 0xde0e38509006e 0x2e613a82690b89 0x1cc40f8807b02a5) (w 0x1a9a074c73f0e66 0x140c30a415f8a06 0x3c034815282eb 0xf82133c8010fda)) (q (w 0x74c38142818c6e 0x82e105874487ef 0x103e25586d909a1 0x1bc34680930179) (w 0x87e10f855c888b 0x122a250c4a10ca1 0x552268c511023e 0x1dda26ac153019e))) (q (q (w 0x160c3e345578bce 0x16be08289288b4b 0x52a2d8c10502a9 0x8c3a2464781fa) (w 0x194607a814e8c93 0x1264335c12f0f15 0x4bc17a46778102 0x644012818e8cff)) (q (w 0x1a661d088428d0b 0x8c234ec34d0f39 0x1a62123c03f048e 0x90a34cc76b0fc6) (w 0x12cc44e42438492 0x1d5c2ec85628493 0x244439088070302 0x140c291469f8a06)))) (q (q (q (w 0x1b46080814e8d43 0x228a36cc34d0cfd 0x6042b146e39016 0x228c37187210bb2) (w 0x183a0c0c3a10b32 0x219a2ecc5070b3e 0x48431b47038266 0xc542fa479d823a)) (q (w 0x131c42945eb8bd6 0xc1e16d83069003 0xdfa401c0d70cbd 0x10b4355484386be) (w 0x213e23285c68d57 0x166445185d30ac9 0x191e03a864690a7 0x1592433c07d0189))) (q (q (w 0x5422b2c283050e 0x7cc368489d820a 0x18641a2891e8da3 0x122420987149207) (w 0x1b6c26944138a1a 0x2941d744d38a72 0x1b6e1ec80c50846 0x8ec359802b0225)) (q (w 0x541da8388923f 0x24a60b281aa876b 0x1e741c4839f07c1 0xa02495c121023a) (w 0x49a1c3c387073e 0x21d435286530006 0x2082093c4b107e6 0xd4a218c8530862)))))) (q (q (q (q (q (w 0x164c2b043538bde 0x17bc18086128ca7 0x132425b86b68603 0x16242ba855c90eb) (w 0x11e41f98388925b 0xe8c1c3492f88ee 0x7a439a4387870a 0xfd61fa85b68747)) (q (w 0xf8239ac02711dd 0x14b21fac43b07ea 0x4bc0a548ef83a2 0x32e06584a09263) (w 0x10a11cc61f0471 0xbd2021c12f06be 0x7843944933826a 0x210a356c6ad03d6))) (q (q (w 0x564066472985a6 0x2042bd88de819b 0x24de114887c926b 0x157249cc11b029d) (w 0x16362bb82130b1a 0x172c1c1804d0d55 0xde22c6c58d04aa 0x24ee1b086ab8f7a)) (q (w 0x95249ec32d0f79 0x1ef249fc8c50426 0x25061c0837d06b2 0xcb415787bd0ce9) (w 0x250e10086759282 0x4b405581710365 0x53624c814c82e3 0x251624c80810ccd)))) (q (q (q (w 0x24d245bc345116d 0xe8c39e49358932 0x1ec0aa43a38fbe 0x1f7e1a288f48e7b) (w 0x1f324a3c0a70179 0xb2413047cd8262 0xcdc47a4949857a 0xd941b182609297)) (q (w 0x7ec19f8940929b 0x24f649e8842929f 0x32a355c1650d55 0x84417440cb81de) (w 0x111e0b1844692a3 0x17224a9c4990f15 0x3324aac45f0af6 0xabc1bd40cd85ba))) (q (q (w 0x24ee0b2893a92af 0x25661bc82c5031e 0x50c187822904c1 0x23e44aa495b86c2) (w 0x24ca47cc2d30af6 0x24f44a04933845a 0x214a49ec61d03de 0xc3c130495d844a)) (q (w 0x206c4a687d892bf 0x18744a743438686 0x15e43de8254929f 0x52a4b0c217122a) (w 0x111a4b1c069025a 0xd7446644478252 0x23362bb825286bb 0x25424b2c49911c5))))) (q (q (q (q (w 0x1c6c4a8c94d065e 0x19fe4a6867e92cf 0x1dda4b4c81b11e9 0x1f624b5c5630ba6) (w 0xa34126496d86ca 0x2044a9496f9036 0x20ae30f882a92a7 0x1b264a686c904c1)) (q (w 0x1fa61af861f0fd1 0x20d2355c33b0d55 0x21d24b8c61f05a6 0x11cc06f80ef0c5e) (w 0xd8c3ea487588f2 0x1f563e689250b56 0xeea0a6c1f50299 0xae419d497387da))) (q (q (w 0x7cc4bac941116a 0x133419385fa92ef 0x197c3a345fb85fe 0x4bc0f4814e92f3) (w 0x4d4099800e92f7 0x1cfc071873292fb 0x25fe06b897881c7 0xc24c0c38307b1)) (q (w 0x243c3f640318812 0x243e08f82968813 0x78c4be89671265 0x259e27d85110e86) (w 0x105425283f309a5 0x68c0cf84790c2a 0x6fc05b87ab0e4a 0x1b3c36a829706a2)))) (q (q (q (w 0x6643b087430dae 0x1296235811b12fa 0x1d4a269c36512a1 0x240c41c87250862) (w 0x1d843aa86d30daa 0x134c3a1811f121e 0x14844b384a505ea 0x5ce116817308d6)) (q (w 0x4fc23c83b909f1 0x192c32d87ab085a 0x1d843a186d70d9e 0x46c4be803d008e) (w 0xee60ec850308d6 0xd3438087df0ea9 0x140c0ec83b905ea 0x8b40b98751093a))) (q (q (w 0x3dc0848733001e 0x25fc238865f01fe 0x18a4260870a82e7 0x243417443b988d6) (w 0xb944b7449d8422 0x1d0c21c875511ea 0x1f34116849d129a 0x40c079800f00d2)) (q (w 0x179c1908896893b 0x22a42bc874c894b 0x252415d87530e62 0x8a410a84530542) (w 0x25f444f881b0662 0x12943aa849d0e66 0x1f644af44d388d6 0x44c10880d1129a))))))) (q (q (q (q (q (q (w 0x134c1a1889f05d2 0x12943aa849d08e2 0xa02252c46b0e7e 0x540ac8415006a) (w 0x67c0d184790c2a 0x2dc3d58725027e 0x1b5c36786d50cb6 0x6643b084cb0972)) (q (w 0x1d0c2888351023e 0x127439981cb094a 0x11ac0b9873f0cbe 0x4c4089403592fe) (w 0x1d2a0b9c0cf0012 0x20a220ac0351296 0x1c64175849d8622 0x1d5426683ad0fb6))) (q (q (w 0x127447a44a58476 0x13341d687db0e32 0x3c081891f0eaa 0x129423880cf02e6) (w 0x5ce235874b0e7e 0xcd443e835d0fb1 0xc3c068800e875b 0x1f6417a8261045a)) (q (w 0x227c174821106ba 0x1cfc2528173075a 0xd420a846b0e96 0x12fc0cc403592fe) (w 0x20e4392885282e7 0x232174c6d30daa 0xd43a34235846a 0x1d4c4548730806b)))) (q (q (q (w 0x114c2bb82a10576 0x33c3998113042a 0x44e114865f0812 0xe84288880b1105) (w 0xd1408983430e86 0x1acc3a588f51036 0x33c17a4113842e 0x93c128828d0a3a)) (q (w 0x197c1198579042a 0x1d3210ac229042e 0x23d440d82150226 0x173423584710eaa) (w 0x85440d41138bbe 0x8563aa874d11ea 0xd601a81130e8d 0x44e094812d001d))) (q (q (w 0x1f9215dc2d10e61 0x171a1a1c505038e 0x180c15e83ad8b46 0x1a400744099036) (w 0x13043e9873e882b 0x1d400744a5895e 0x156a25cc9630296 0x25a2269c5890aee)) (q (w 0x13e612882550516 0x197e10b80810af2 0x1bec46847018e9a 0x13e610b84f88e17) (w 0x1dda3e9c2b5062d 0x217a3efc9271012 0x202e2808433074a 0x169244bc1c10fc9))))) (q (q (q (q (w 0x9c41c045a58b02 0xfa2138c1ef028e 0x225a481c4db09d6 0x7ec4ba48978a0a) (w 0x10262268408921b 0x1002487c2d30ea5 0x24d44a2820108be 0x134e10b84d2923f)) (q (w 0x1d4a4a5c3a10e99 0x10e439f495189a6 0x254c476874303ea 0xf7c20b83ae92bf) (w 0xe94450496387b6 0x111c25c48a18a1a 0x1f563ea800e92cf 0x4bc4b380f101fa))) (q (q (w 0x1c84403875692d3 0x25be3a68511011a 0x7d429d853512d1 0x99c078897a92d3) (w 0x7d44b7874312d2 0x179c23588870e7e 0x193c3f649698aee 0x1572327c96912be)) (q (w 0x8641cb82550b76 0x1cca2ddc57700f2 0x188c327896985f2 0x193e3aa8367006a) (w 0x15e410c83970ab9 0x14ec29a844692df 0x78e0f1814f0972 0x111e06b80e70e66)))) (q (q (q (w 0x8641cb803112dd 0xd342e987de8063 0x89441c82f50ac6 0x11ac49388230da6) (w 0xe5c4b144b98b32 0x2042bc87ed0262 0x3b40a6873e8fbf 0xd9c312414d81ae)) (q (w 0x18e43b0464f8c9e 0x18e625f85031052 0xe438b80cb0c79 0x11ac1b480371052) (w 0x18e425f831d0bc6 0xee231ec31d0bc6 0xeea1dcc5e301da 0x1c94451476d8eda))) (q (q (w 0x1d0c28887610daa 0x208e2f3811b025e 0x191c1a587fd03c5 0x14440c041e38402) (w 0x221c39f81e30e86 0x179c41188ed0e9a 0x1d2c30f82010ea6 0x63a0f1c0350ea2)) (q (w 0x78a0d4c9590352 0xdd412641e38c9e 0x32425782250352 0x86408d846b0dfe) (w 0x179c443873f0bc6 0x16d20d4c97d006a 0x1524229842d0542 0x13ec25782250df6)))))) (q (q (q (q (q (w 0xe8437f80c9111a 0x32623585990302 0x16641d0888d1159 0x13403887310882) (w 0x178c4be80c90352 0x7ec30f87530236 0xd42f388870e7e 0xec424f873301ce)) (q (w 0x1f1a064c03508e2 0x183c1a983550b36 0x1dc4392887305e2 0x1b3c36a84c9096e) (w 0x178c28887610332 0xc20d4c5e701ce 0x642018c97d00f2 0x64616283751276))) (q (q (w 0x114c1bc82290675 0x6c421183d685e3 0x14c429f853b1206 0xb141ba81911276) (w 0x2c016802505e2 0xd7c4be80790062 0x1d3430f82df08e2 0x6a43a187990192)) (q (w 0x1d2c399861f0ea6 0x46c0f1864f006a 0x145c057400b8ea2 0xde40d781ab05a2) (w 0x2262016c33b0d56 0x1f640164031864e 0xb60fd835f0286 0x1d0a064c11f0351)))) (q (q (q (w 0xc439f80c9005a 0x1d2c399861f0ea6 0x1d44327803508d6 0x2e3aa81e30016) (w 0x17dc3af83110d29 0x1b543b88725005b 0x1d8416981b50d9e 0x179c28186210fca)) (q (w 0x1d2c29085e308d6 0xd408d8755097e 0xb2018c00b0c9e 0x1b043ed87850e32) (w 0x11c448e80d708ee 0x1cfa016c5e708d6 0xb40da81f3101e 0x178c310850305a6))) (q (q (w 0x1ccc3aa84bf0a42 0x193c3a5800b006a 0x6d41bc402d8062 0x17dc22c834d0622) (w 0x179c281875f05a6 0x1e143a585210c42 0x1c643d586e10d82 0x12fc07384770fb6)) (q (w 0xb42f1846b0eaa 0x2e32780350016 0x179c48885a90849 0x1b8429184bf08d6) (w 0x11dc36087ab0f0a 0x1ea2016c4bf08d6 0x6041d087570ba6 0x3262cc85030063))))) (q (q (q (q (w 0x14b2016c5030059 0x1a920c8c1d70886 0x1c9421841a98866 0x78e36986d51072) (w 0x190c26081cd1059 0x4bc14b874285e3 0x252446644238236 0x3c3e6822d06c6)) (q (w 0x7d4323814b01e2 0x21921b1c7430ea2 0xd8c034800f01e2 0x1d0c3a881f50c8e) (w 0x1cc442088d086c7 0x16643bb82c70e46 0xd344a68213049a 0x3c400787cd045a))) (q (q (w 0x10ce3a986470296 0x1ec39882b502d1 0x1d4c2198169809a 0x1cfc0fa874306c6) (w 0x108c4af874d110e 0x1d542f3875108d6 0xe7c1c3887486c7 0x12dc3d588070912)) (q (w 0x48c092871f0e42 0xa5c04685110d12 0x108c4af874d06c6 0x1d5418e85e308d6) (w 0x1d2c3998751006a 0xd43aa874b0c7a 0xa5e01a874b05f2 0x9e426685770b19)))) (q (q (q (w 0x25c40a382710e7e 0x51e16983810bc6 0x9c617f86bf0d81 0x1444235882b0e7e) (w 0xd8e23581470e86 0x179c44389770e7d 0x10fc3db43878e66 0x7f439f87310c86)) (q (w 0x247a219c1b503e6 0x1d3439987510f2a 0x114e076889a8883 0x24344a0873f0622) (w 0x1eb429144b78eaa 0xe1c01a44c988ee 0xe1e14b87550016 0xd8a0a3c1ef028d))) (q (q (w 0x664266873f03f6 0x51c3a1811f0a22 0x51e07385e308d6 0x17cc29185971115) (w 0xd8e2f385031222 0x129c09f892b0781 0x10fc1e1808f0112 0xc9c0be817b00b6)) (q (w 0x7840f5873f0e62 0x179432d8729036a 0x1b8436386af0d96 0x11ac07384770f56) (w 0x178c0a38751097e 0xedc2924089806a 0x14140e087670cae 0x1b840448743023e)))))))) (q (q (q (q (q (q (q (w 0x11dc36087ab0ed6 0x11ac0a38751097e 0x22601a80e70bc6 0x145428b858b07d1) (w 0x152c2578424828f 0x39c09b8471028e 0x179c2fd873f03f6 0x51e23585e30afe)) (q (w 0x1b5439288bf0c2d 0x1d0c08f85110ec2 0x17ec39f81fb028e 0xb4c2f1846b0bce) (w 0x255445785970afe 0xd8a0a3c57b05a6 0x1eac37087db0e32 0x39c23b86c10f0a))) (q (q (w 0x51c3a884bf08d6 0x1d3416985e30eaa 0xa5c3aa800b0112 0x12da044c035070e) (w 0x2c01a846b03de 0x11ac25b4147852e 0xf84287819886c7 0x5ec31b808f02ba)) (q (w 0x334027805302fa 0xc9c36586570bca 0x1cfc39882ff099a 0xd8c0da81fb0406) (w 0x11ac0a38743023e 0xa5c3aa800b0bc6 0x23e01a838701ce 0x1cc416881eb1085)))) (q (q (q (w 0x1b8448c81910e86 0x1d4425f84770f56 0x39c0448753011e 0x178c2358297070e) (w 0x2e3aa800b006a 0xa02044c79f106d 0x1cfa047c3a7074a 0x212a0a3c0ed088e)) (q (w 0x1c6c29d86c90666 0xa5e0f4812f0a6a 0x174c11286d90eed 0x1f8c3c285630ad2) (w 0x93217fc5990742 0x1ec33f8213058e 0x164c13b860a86c7 0x45c06881af129a))) (q (q (w 0x22041214025804a 0xd8c01280c70542 0xe0c398807b1176 0x1b0437d847911a2) (w 0x14d42cc829705fe 0x11ac23885450a76 0x18643a9861d0e96 0x1e2a012c1e9025e)) (q (w 0x4bc0a3802502d2 0x18743a585e305be 0x1222012c6190ea6 0x45e3a983a103c6) (w 0x45c08d87cb0ec1 0x943a1851106a2 0x187430c874b0ea6 0x10fc42e402588d6))))) (q (q (q (q (w 0xee4074875703b6 0x4bc08b861b0e96 0x943a8850308d6 0x23ac3d940e98e66) (w 0x189c18885890742 0x1d341b381c7006e 0x51e3a8846b0a06 0x7cc08b812b04cd)) (q (w 0x1cfc0a3874b0c36 0x140c074874311f6 0x9424d875108d6 0x9623887330e9a) (w 0xd2009c013077d 0x1f4a012c00b004a 0x7fc39f87310636 0x3c43ea40e983ea))) (q (q (w 0x4bc0ee891d0c8e 0x1044144834e82d3 0x2dc39281a30c2a 0x1d841f686d70daa) (w 0x140c235864b0686 0x68e1a881c709fe 0x1f7a121c4430b69 0xe0c3d242678932)) (q (w 0xf7c2888289873a 0x254c2a3874307ba 0x1264133814d11da 0x15e404085e308d6) (w 0x189c2dd87ec852f 0x8644ae82508687 0xd0c30d87530fda 0x1b4c36a88390e4a)))) (q (q (q (w 0x15e4040811b0ec2 0xd0e14b87510a06 0x138423986f11301 0xe7437087ab095e) (w 0x182c257852710ae 0x1d0c0e380370622 0x178c235847102d2 0x162428185790102)) (q (w 0xd3e3a883b90e7e 0xd8e14b874b0c4e 0xe1e3e683730b55 0x7cc48e86470ff9) (w 0x1f8c3c28430874b 0xe9439f86430d82 0x140c2358471070e 0xd8c30d87530ea2))) (q (q (w 0xd42bc82970686 0x9639980250016 0x1d421a1c0a90189 0xd8e3a5861d0a06) (w 0xd4012800b05f2 0xf0e17c874a876f 0x9400587510c3a 0x1aac18743dd806a)) (q (w 0x7841bc87d90f7a 0xb4442843e186be 0x75c0e087310e86 0x10f40d443ed836a) (w 0xfb409f852b002a 0x196c3d586df08f2 0x12c436b86cf0ed6 0x6643a98761097a)))))) (q (q (q (q (q (w 0xbe43a5861b067e 0xbc439f80e70bc6 0xcfc1f0401588d6 0x47c3a182f90e96) (w 0xbc439f80150236 0x11ac01283b707ba 0x259a012c00b006a 0x13ec2888743025e)) (q (w 0xfa20d4c1f509da 0x68a1dbc4d909d2 0xda0d1c0370632 0x1cfc0ee874305c2) (w 0x7cc39f42e18772 0x11c406b80ed123a 0x3b40d4873e8633 0x2c01a81a981ae))) (q (q (w 0x1d0a1eec7510e66 0x104609783e18a22 0x111e3bc84b90ea5 0x1b3c3d58477095e) (w 0x23b43a6846b124e 0xf860f483e0894f 0x9401a85e3094e 0xf74208800b0e66)) (q (w 0x161a1eec7510e66 0x1aa437d83bb070a 0x1ee43a982ff0b32 0xe162f8854d085a) (w 0x17044a684290365 0x15dc2c4844d0fd6 0xeec17f87528777 0x13a423b83e90d82)))) (q (q (q (w 0x1d0c1c284af09b2 0x11ac28685110a16 0xf84476874d09f6 0x121c08d85e30352) (w 0x1ccc012803507ba 0x20f20d4c7510016 0x1ee43a983510b32 0x1cfc3ca84ed0742)) (q (w 0x1d4406b80ed02aa 0xd4441042ff8e66 0x12bc3dc83858ea6 0x1d8436a87250332) (w 0xbfc0fa873e87bb 0x20e439283dd01da 0x1d43b086d30daa 0x178c09787ed0e86))) (q (q (w 0x111a17fc7330ea2 0x3b439f83dd89da 0xf863a886770e9a 0x6642578779022d) (w 0x11ac33b874d07c2 0x1d321f0c7510bc6 0x3b40a6873f07ba 0x12bc3bc8384829b)) (q (w 0x1b54392814d0332 0xf843a185e30ec2 0x536399875105fe 0x13b423b80ed0e7d) (w 0x1b3c30287ab095e 0x45c2c483a10912 0x178c23586770e9a 0xc6c15a842a85ff))))) (q (q (q (q (w 0x7d40ff873f0e62 0x45c3a688ed036a 0x25140c343858ea6 0x170436084210ed6) (w 0xfa4076844d08ee 0x13b426c84e90e7e 0x15dc2c487b9095e 0x178c2358351070a)) (q (w 0x53408d82ff0e86 0xd40d487510e66 0x1d2a0a6c00b004a 0x2c3a8814d1286) (w 0x140c0a6c733004a 0x15e408b874c830f 0x45e09781690aee 0x35c0d4c2e11239))) (q (q (w 0x12bc3f2815f0236 0xdc1a883110c12 0x1cfc08b8743038e 0x178c23584710772) (w 0x1484012800b006a 0x45e3998187029a 0x36c22188c70ea5 0x36e3708525085a)) (q (w 0x1d0c39887ab0a0a 0x79c0fe86430982 0x25dc33a873f036a 0x45c3a5815f88d6) (w 0x2c01a8733029a 0xd417c8117804a 0x14c02d8388829b 0x1eac09f8479009e)))) (q (q (q (w 0x1b5c367865b019a 0x11ac0cc87610996 0x13e08f80e70bc6 0x253c39f8117006a) (w 0x19d40da86830e62 0x24f43a18511004a 0x1d44005814d0e96 0x13043d580da819b)) (q (w 0x784398873f0c86 0x19d40da846b03d6 0xd741bd40db8a06 0x1834169858f030f) (w 0x66404484af0ea6 0x6d419f81f70e62 0x662044c5030cea 0x47c044873f0982))) (q (q (w 0x178c28180db0e86 0x1d2c066808981ce 0xd40128117029a 0x1fc12a400b8016) (w 0xc62cc8030804b 0x10c2066c7db0c85 0x1f8c3c2848b0236 0x6d429240db8ed6)) (q (w 0xcb4346411786fe 0xd7c0f5867106fe 0x9c2ff819285c3 0x1f3a013c55f0ab2) (w 0x130439f42ff83ce 0xe2621981f3070b 0x1d0a1eec8b30e61 0x7cc0f3873f11f6))))))) (q (q (q (q (q (w 0xe5c07e802687c3 0x18742208648804f 0x19243a844118ea2 0x10c610087508857) (w 0x157a219c06b001d 0x94a220c3970442 0x35c11d44478f7a 0x121e3708522889b)) (q (w 0x1bec15082430e61 0xf8406d83810ce2 0xd72121c59908d6 0x1d44100837d0c0e) (w 0x144446a87530486 0x90e39982ff0e86 0xbd40fe868105b1 0x8741ae837b06fa))) (q (q (w 0x8ec35981030fda 0x2c46a82430e8e 0x23543a942438e66 0x57c21842d98ade) (w 0x1d1432f87470cea 0x1d34399824305b2 0xe7441785b482bf 0x1fec40f82a1048e)) (q (w 0xd7c17a81e306f2 0x36c37d8599025e 0x11dc09384788487 0x207c24583a70196) (w 0x1d0c09781e311ee 0x36c36085e30e66 0x9c3f6412788d6 0x35c426402783c6)))) (q (q (q (w 0x91c216814b07b2 0xbd415087fb0b6a 0x35c35a443186f2 0x10c4484835d0b26) (w 0x207c245839d0236 0x18743a88471004e 0x36c37d86c10b32 0x9e235861b0ea6)) (q (w 0x664239890507e9 0xde445084af0542 0x89c1a685d30326 0x17b430780fd0122) (w 0x1c943f688531042 0x1b4c36a81e31072 0x2c3a285990ec2 0x1cfc37d83e10bc6))) (q (q (w 0x11ac06d86c10c86 0xa8411282408333 0xd72113c37905ea 0x8341138373108e) (w 0x11e449784bd076a 0x207c06b83cd08ee 0x48c0f1890902a6 0x9c0cc811b024a)) (q (w 0x49c459873100fa 0x1b0436f86430e7e 0x178c1f080db0ce6 0x1d34399846b08e2) (w 0x2c3a2861d0ea2 0x182a013c61b0ea6 0x90c0528553030a 0x74421687430e62))))) (q (w 0x1ac1c181b5037a 0x130423a85270a46 0x1cfc36086df001e 0x36c06b810301e6) (w 0x1d1c11d86b30f26 0x1d34399846b004e 0x18743a8861b0ea6 0x4f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,11342250069),(9,99135754459968184181366789),(10,5213205716879052671827022595694614),(14,515044718053547161499015979150),(17,1843241),(18,8560194570494699405457),(19,5213205724135964941977159006224408),(22,4612208498113080107028),(23,108312969494662),(24,508963938806415433),(26,92915712565300),(27,436884902009806879),(33,8191223655824838877337),(39,232758419014817306596662779921),(68,633901771793409700164582940697),(70,210015110045727),(71,405365752670076932),(77,1139534415280119956),(78,11274821685),(79,5801001898111737049873366395265028),(87,113260906021007),(91,3547423),(92,8892402627796626940069),(100,508963939007742025),(101,25691629156803867679301638),(102,15827743311141397766173),(109,1860048775491076178),(113,85772108210197),(116,557121682587873241579588419615),(135,14295670917),(137,87421443301508),(138,15034212510),(139,7140042064123183455770915153608784),(140,508960089710338110),(160,12148121748),(161,106114013454486),(162,1612349146718085158),(163,636377653015818198274409930783),(166,92915712565313),(173,37783433390988083551780924),(175,77380587377135652094672920),(180,70125962633849554418770073),(181,842260551560233107),(183,1153060609002537133),(184,4503234736435614099234905578946695),(185,37783211944483108931420180),(186,210014103674942),(192,549501283926261833),(194,66800826099900788803485832),(195,1153027620096835756),(200,12987016787981905371153),(209,3579051192005664432150),(212,304928228731155241543148135847475886333973),(214,68010268423848631332905102),(220,10200981545),(241,1544817143144317022),(261,12080971928),(266,99517144727624),(271,1062977068563013765),(275,49185350819569432415432775791267840008),(279,10201079849),(282,562995038096203807),(284,1085491218207908000),(285,139101174407316),(287,62871559003799304453374097),(291,97318457368713),(292,37783027477041821476405292),(300,216057927548972),(307,1013420428419604631),(312,37782400233694072307884061),(319,210013029539887),(320,3320765255821304053764),(324,60151328065462082531377172),(327,562996686692261913),(328,91819019935876),(331,77681785850389537875468341),(335,8781442908838572581009),(337,1819489987478298665),(338,4611978785391737307167),(340,1153027620096835759),(343,139101174472878),(349,106114751733776),(358,132504104681649),(364,1153060605445087273),(368,1153060605781074065),(371,846776246755074181),(372,1544796801575141414),(376,29319919496391666742566937),(377,106115020071065),(383,1153027620096696473),(384,210013029638203),(386,1270082716897075218),(387,126035017979635242799374362),(390,123709689569481),(395,4169256927622708068383),(396,554655474506335399138380128277),(407,103915996954781),(409,139100905914525),(413,106115557081245),(416,12148121757),(417,62871780364728738858016904),(419,4501442454832206561312),(421,106114214781063),(423,5132046384530070421280476346458165),(425,210013029621791),(430,12953575596),(432,106115691282591),(433,141304223490112),(436,563003285440086081),(438,7674552683927042113669),(439,188021387550745),(450,85768417288277),(451,9482671395114474217607),(452,3914903716442413976265302322257973),(454,1139527817472057497),(456,7969898751339095335045),(458,65289853509024612403519621),(461,127557644353669),(465,725163659088871452),(466,554661217789494345611911282822),(470,77380144848943670346776751),(475,139103322218702),(476,436895897461628957),(477,42540427911502141009732406745379365014),(478,1153027619626934417),(481,12885336089),(485,563003283292282909),(494,12987156408366782988319),(496,477893520073536862337073037365),(502,7121289982097074954265),(507,12987070831177568362525),(512,77379554463061318557016224),(513,887303695062114436),(516,5192923329040788692973502147764393),(519,29017651170518961356374044),(520,9335137974916544528408),(521,1720563082533158991),(522,761192459464155268),(525,9445818463007429746864),(529,689133764504862785),(530,37783433354950489835978772),(533,1376352),(537,905307647540011140),(540,562996687027822621),(541,1837530776884428881),(544,127556839186565),(546,477901076598062975933941399685),(547,8560158547195238596744),(550,139101174407189),(553,4612068869479718101021),(556,12987070831177568526368),(570,1531274456545656852),(578,8117540287063193264261),(579,1873550777609060432),(584,222652312633348),(590,1711471770639171676),(592,1106912743459221716996),(594,9445872475957327798357),(596,3449173),(597,213861052039244),(612,287231409033736142291944996884),(616,188021991530521),(617,139104395632809),(618,972865490711109768),(636,1139538261221646472),(653,110510112833552),(654,905303798645293096),(655,1044931881915711623),(663,37783101322570959992520752),(665,12147957893),(668,220458121805900),(670,222657145061452),(672,3547457),(673,11806208974138462437407),(680,77379554481080115246923921),(683,210015110438974),(689,1612349146718289993),(690,1612345847780466735),(702,1819522427031027764),(706,4132561614353581309996),(722,37783101318059662709833774),(725,1044931881915850887),(726,4501514514075646296096),(727,8301994206003068993669),(728,7969952794534355206277),(748,210014908981327),(754,3547421),(757,14020088509751603191861),(758,25636487259),(765,309521886338974375509729124381),(788,1585320400853147677),(789,3547409),(790,3252489),(791,218254266122244),(792,11400650838089163833364),(793,3252517),(794,3252549),(795,224851335888900),(796,4612208489316181573654),(797,15385147574505182036028),(799,436895897797173277),(800,3547445),(801,12544222866021097578525),(802,3318031),(804,1843368),(806,1085491219550249096),(808,7969952794534355320979),(809,139101375668388),(812,2892057),(813,3547417),(815,1139521218791415961),(816,117108257235078),(818,2892061),(819,72846082639502610793832584),(820,14648255077279890325508),(821,1013428674085724296),(822,1153027619224289430),(823,99517144924293),(824,1153027620096704657),(826,1153060605781156000),(827,1013420428419653785),(828,222105241501740),(831,94569141362841),(834,8117414157133615939717),(835,2140029502323630850052),(836,4612208486566060326943),(837,7047444454062500708488),(838,106115355779217),(844,1860043827017490470),(845,2695489),(846,11140587543),(847,563010433540956233),(848,193520556802128),(849,106115355779088),(851,287231409033736142290602426388),(854,725166955476254736),(856,65289669037080275546341511),(857,139101174407332),(859,217709342736460),(860,539803519761609985081052635269),(861,53199119357155448965939336),(862,115758115495227372037423126),(865,76171182081789450612244640),(866,14020088509750529458235),(868,67101803230256677629698198),(870,72845418376549429549342860),(872,7969952812676565639318),(874,3514711),(877,4706034071859284608583636526178440),(878,1153027620096835743),(881,549501283255074886),(883,3514721),(884,972894630990749843),(886,257520848017045989606123896840),(887,117110941851805),(888,132505782591689),(890,66497856896837421320347788),(891,37783211944483109401493536),(892,37783211944482007742152735),(894,3121521),(895,4280059003000477368340),(896,1139510222869700680),(897,117108659953811),(898,72845455265533976401526924),(899,13614134027244725207072),(900,972894630655205523),(901,124523528879920601868279825),(902,287231409033736142291944603668),(903,4501501003276764282912),(905,13023964333070359429180),(906,210015110414430),(909,999895335282401430),(910,117110136488093),(917,711654512695975969),(918,12544348966810663755801),(922,98967322140813),(923,810733700538114069),(924,7674638256168252850309),(926,7969754636150751002769),(939,188022797254729),(940,188022998581327),(941,84122438606985),(942,99517413433477),(943,210015110283326),(944,188022797279254),(945,210013029818430),(946,110511187443849),(948,309514329740872973492878041110),(949,3383639),(950,12654934852911363571780),(951,3468316686016340738056),(952,3416445),(953,3121505),(954,309521886338974382107604516896),(956,140754468872412),(957,12654610563498200170504),(958,12987016787982040137801),(959,123710025072799),(960,1531287651155091476),(961,99516071190662),(962,3383679),(963,117111478493332),(964,4612208486565859000351),(966,7969862721992052097160),(967,119307279958088),(968,119302649348120),(969,139100368904345),(970,119303454654488),(971,12986944728737324933137),(972,88517129011230),(973,188024743510089),(974,224851805790212),(976,14966907014),(977,1724931989905735712),(979,7969898762884168753285),(981,3416405),(983,139104396050628),(984,129755862565033),(985,3579091739247664218144),(986,1720563081526624278),(988,139104395993308),(989,57429843203460139597349006),(990,106115355779241),(991,1720563081526108185),(992,14130714927699797540944),(993,84122639433780),(994,139104395731104),(995,3320765255823988736044),(996,117110606307475),(998,104464947290247),(1000,7305671843998910709895),(1003,14056855885013754445856),(1004,104465350074518),(1005,3514709),(1006,188024743510038),(1008,123709890928846),(1009,3383655),(1010,3579091739247663906838),(1011,9445872508952140120240),(1012,8892344059558377029791),(1014,10268893316),(1015,9445872482559699689625),(1016,1711436584387518493),(1017,118761551634580),(1018,7969898751338826875025),(1019,14020520860264573075516),(1020,123709689569425),(1023,86321931657350),(1024,12987070831177568067609),(1025,12148088853),(1026,127557644656804),(1027,3449175),(1028,3137879),(1029,508960089508675606),(1030,1585320401322639391),(1032,257520848090832965900962103304),(1033,12079931417),(1034,14020088509751603462227),(1035,1135039063063625924),(1036,76171182140357687318487176),(1037,139100905971886),(1038,7969714103204348756103),(1039,188022998581318),(1040,210014304976958),(1042,194070111207497),(1043,103366241001619),(1045,1085491218207735965),(1048,309521886338924840862301519904),(1049,1544788004811014176),(1050,1153027619291390109),(1051,12987016787982039646225),(1052,3481959),(1053,8892402627796626964589),(1055,14020088509750529646652),(1056,3481969),(1058,999920078253449373),(1060,66497856775238581375606917),(1063,77380144857966263972266129),(1064,869298093987987615),(1066,7121298999746992791697),(1067,436899746893316128),(1068,188022998605894),(1069,66497856775239681491239059),(1071,3579091732649788833814),(1072,896311993962717318),(1073,120960776315081),(1074,716158662482231443),(1075,62871559003799853940744334),(1076,720660062952030340),(1077,720660062952030231),(1078,9298023808193663434908),(1079,8191075032088595030158),(1080,53199193144132843315724369),(1081,114852565098911132782338093),(1083,8301940149613870915732),(1084,96718234826099057001496593),(1085,972865491113812104),(1086,106115557138606),(1087,12147990661),(1089,210014908719135),(1090,309521886338902317915691253780),(1091,563017029335293981),(1092,12953575605),(1094,1860047126223437846),(1095,9445602264933125587089),(1096,5903665252851260727429),(1097,99136086640974748803276808),(1098,188022797180950),(1099,3579082726547428417558),(1101,4612068869479717904404),(1102,7969952790685863182469),(1103,12617949317),(1105,210014909112414),(1106,210015110439006),(1107,123709823819977),(1108,508946893288710161),(1109,97318054715526),(1110,15200585535083281694728),(1111,77380144848956865694474416),(1112,563003285842427926),(1113,12987016787982039638033),(1114,1153027619291398301),(1115,1139510222869733524),(1116,1153060607593291933),(1117,6235715653377287422097),(1118,114852565098911130903347229),(1120,139104396050596),(1121,12987016787982039588881),(1122,7121289985950399848601),(1124,1153054008711544992),(1125,117111478493331),(1127,855787295844065437),(1129,1135039063399170237),(1130,140754468872380),(1131,1139531664823066783),(1132,99517144965267),(1133,972894630655205529),(1134,1067447680156934276),(1135,72846340934460285912645768),(1136,77380587593332631719485585),(1137,972888031169290375),(1138,972894630990520453),(1139,117110136406169),(1140,117110136447129),(1142,8301940149613870915734),(1143,12986944727638283100177),(1144,855787295844065427),(1145,1585320401457225760),(1146,12617949353),(1148,5192893613643810465444967877189801),(1149,29319919496391666742583325),(1150,4612181467719021592608),(1151,4612181467719021535264),(1152,711647912471830561),(1153,123709890871453),(1155,12986944728737324982289),(1156,67707668038566549719777425),(1157,309521886338924840860489351197),(1159,106114751733872),(1160,210015110414433),(1161,12544348983854101078036),(1162,106115422920873),(1163,120960574890132),(1165,1044931881915711621),(1168,1139531116745236676),(1169,1540282755110346771),(1170,1044928033289609351),(1172,57430876234641815261855886),(1174,1139543210366369956),(1176,720663361822556296),(1177,104464947339399),(1178,8892344063958235553945),(1179,869298644079419559),(1180,972865490711117847),(1181,477901681024119831346986328219),(1183,574462515835981351579485937800),(1186,8892344063958369771673),(1187,53199193144132843315757192),(1189,1638471),(1190,12819202207),(1192,139100369002608),(1195,9445872482560639369390),(1197,58337607546889627782824086),(1200,905329640121639048),(1201,8560262138234817020038),(1202,1013420427815624839),(1204,10201079861),(1205,115465624150921100235710526),(1206,96218610131094),(1207,129755862343813),(1209,99135754550044025355288644),(1212,11342610484),(1213,1013428674085724308),(1214,10671546500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612746,get4 s2612746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde43a182d107b9 0x208439f834d02d2 0x1eac36f87250c86 0x11c4367876b0daa) (w 0x49e235875107c2 0x1d0c0e882bb127d 0x1cfc26088fb0e1a 0x122c08d8319074a)) (q (w 0x1d1c2f18387024e 0x15bc3a280810cbe 0x1d4c3a880270ad6 0x57c30d861d06c6) (w 0x11ac23887330e9a 0x79c097866c804f 0x144447d842a824f 0x1ccc23581270e86))) (q (q (w 0xcfc39f82af0016 0x57e01383390e8e 0xa6c21686e1022d 0x190c2e185cb0f56) (w 0x10442c485030982 0x11ac2b78753059a 0x8a422341178ad6 0x45c3a280810333)) (q (w 0x57c2b5874d0e66 0xcfc39f82af065a 0x45e01383390e8e 0x1cc4291807d10e1) (w 0x1c343d581d10dc2 0x23ec26086430e86 0xd8c1ba83770ea2 0x3b42f181170c3a)))) (q (q (q (w 0x1d3439f8747055e 0xce419f846b0e66 0x6641574027804e 0x1d442818388822f) (w 0x10aa0afc46b0402 0x23241a687530232 0x8cc235815f06fa 0xe042b6890e8233)) (q (w 0x57c08c87450016 0x10aa08cc733004e 0x11ac46a87530192 0x25420ccc5710466) (w 0x6643a280350ada 0xd601381190e8e 0x8cc1d0863f0855 0xa6c3f341198e8e))) (q (q (w 0x15ac2b6837f0ea6 0x4643a2800b0f7a 0xabc39f874702be 0xd4196833f0672) (w 0x32201ac733004e 0x18743a987510ada 0x9c23580350c36 0x1cfc0278730804f)) (q (w 0x1e640fd82030a22 0x22433a8751036a 0xd7c3a14035804e 0x3264098026809f) (w 0x6d436f84a50a4d 0x1d4c1ae837d01b6 0x1acc28188d5043a 0x8cc23586490ea2))))) (q (q (q (q (w 0x1d1a08cc0c905b2 0x1d1401a815f91ea 0x7043a140358232 0x78c11b897d027e) (w 0x36c32a876105d2 0x89a08cc46b0ade 0x1d0c26086ad06be 0x4ec08f8527106e)) (q (w 0x1b7c08c811b027a 0x36c44f82090ce6 0x15bc064844d0d66 0x1d4c1b1802708d6) (w 0x46630e87510c36 0x7842c9893b12b5 0x47c25787430c16 0x54386873f0236))) (q (q (w 0x178c07382f107da 0x4643a288f50e8e 0xd430e83630ea2 0x32200ac02708d6) (w 0x1d8201ac0150672 0x46c288804d0ef6 0x1f640da879904a6 0x22433a835d0452)) (q (w 0x1d1400587bd0ad6 0xabc196833d006a 0x1d1c013833f0e6e 0x1d4201ac0150672) (w 0xd430e836305e2 0xcfc19c873f0e8e 0x1d2c013846b002a 0x9e4678260802b)))) (q (q (q (w 0x9a01ac09d0e8d 0x9e3058593129a 0x22638685cd0e1d 0x102a064c3330c11) (w 0xe3c27a8457012e 0x13b42a841198b22 0x70c3ca873f0e62 0x1d340da81bf0376)) (q (w 0x3f4424413d8ea2 0xd601a801481fb 0x91a014c0290805 0x178443941998516) (w 0x90e0fd882a844f 0x22ca065c0e70195 0x340b842478a12 0xa6e2f085fa82e3))) (q (q (w 0xc20c0c56d0301 0x186420440318ada 0xb660fe84448577 0x10a0b8c3e702e1) (w 0x47c44b404383ce 0x9e199802685e3 0x5218cc46b0e19 0xcce3a3873305f2)) (q (w 0x1d440b483b90e7d 0x5342b5874708e2 0xcf61998035002a 0x13a43bf83bb07d1) (w 0x1d4c3dc861909b2 0x7a433b874d0ada 0x534199812f067a 0x24d219ec015006a)))))) (q (q (q (q (q (w 0xa2623589450512 0x1824313834f028d 0xdc3538311095e 0x178c1b38751038e) (w 0xd419983510a22 0x1d1c00a833d0e86 0x11dc2578778828f 0x1d343ab86cf0f56)) (q (w 0x178c23586190512 0x1d0c01a83330a22 0xa260a38747067a 0x23b414b813d01d1) (w 0x1d4c29083b104ce 0xc43a640e9802a 0x51c144875301d2 0xd43a3846b0a22))) (q (q (w 0x3a619e87430666 0x1eba09ec22f0029 0x16643a687530aea 0x1dac23a83830eae) (w 0x22437086df0f56 0x1cfc26081d30c52 0x140c074846b0f26 0xec410a4089802a)) (q (w 0xd141c28856828f 0x76423588f51296 0x3a400a80890e66 0x22409e8745028e) (w 0x22607485f10ea2 0xaec1db413d8c92 0x3a409e88f50f72 0x854324413d8112)))) (q (q (q (w 0x22407485f10762 0x19242b6814c81d3 0x4f43a98089002a 0x1d12044c0e90e9a) (w 0xdaa074c015045e 0x12441a883530546 0x15043c280390942 0x1bac36f88570fca)) (q (w 0x18a40e984c10622 0x1cfc17580eb01ba 0x22406b846b0f26 0xd409b80150a06) (w 0x19243a2875101d2 0x3760b48742806b 0x35c238811b0351 0x3a63a880e70e66))) (q (q (w 0x11c407481a301b9 0xd4005856b002a 0x1ccc076873f0ea2 0x56044874701ce) (w 0x5401a88030111 0x3762698034802b 0x1ee2074c56d0ea5 0x54076873f09da)) (q (w 0x3a43a640eb8112 0x1cfc0fa887701d6 0x54073873301da 0x22406b80350016) (w 0x35c45b40158e8e 0x3a600a80350112 0x1c0206ec0dd0029 0x38c06e87530ada))))) (q (q (q (q (w 0x224005801501d2 0x113c2a44015806a 0x2262498550806b 0x376048810b0325) (w 0x3a628b80a90365 0x3ae26e84ef07d1 0x19e2085c28d04c1 0x229a09ec3130646)) (q (w 0x3e442d414789ca 0x28e32280a2829b 0xfa20b4c07f0685 0x13cc42241a38732) (w 0x18bc09286688353 0x99e05280be842b 0xaba144c0750829 0xa361bf83810526))) (q (q (w 0x82a149c4ad07d1 0x79c3e2420b85be 0xa8e22885c6852f 0x16e398805b0e99) (w 0xeb215dc4f31171 0xc4e19682af059a 0x442191c4e50ef1 0xb041574333819e)) (q (w 0xd0e0fe87c4867b 0xd1621a84c50a59 0x7606182770039 0xd5a1a7c2c304c1) (w 0xc0e41088a30606 0x36e45185d501b5 0xc60c085d50061 0x6061c9849708f9)))) (q (q (q (w 0x8521b1c1070905 0x52a10ac6690246 0x1d8c3ab437380c6 0x149c25a843a86eb) (w 0x16642f643778a56 0xe1e3f68150870b 0x125c040857907bd 0x1e141ba43898726)) (q (w 0xe4c1ec43758ed6 0x15e427c438f8af2 0x36e3c280da874b 0xfa21d6c5791009) (w 0x24841ed8417071a 0xe4c24b80810712 0x68e0d18558876b 0x1e6a103c67f040d))) (q (q (w 0x1e143b588830a22 0xf7c02083d4876f 0x4841d3848e8083 0xee62378922874f) (w 0x16643f1878512d5 0xc3e1ac830e8777 0x1d2a1e6c2d110a9 0x1dc44e43dd8c36)) (q (w 0xfb6193883087c3 0xd21fac1cd098e 0x76c29540358a2e 0x187433a86488807) (w 0xc8c01887528813 0x14440a3874d0c3a 0x10241b385210f32 0x1d3a0a3c0150e9e))))))) (q (q (q (q (q (q (w 0x15e43244323802a 0x17e42e685fc8813 0x104619688f08817 0xd221cdc2210735) (w 0xc20c1c1830616 0xc6c01b44158a06 0x10c6042814a8857 0xdf2222c31d006d)) (q (w 0x1d5a226c1fb0676 0x1fa2228c46d0a16 0x40410341ef83de 0x54410983710176) (w 0x1f3449285ab11c6 0xf6c4b18049008e 0x2042bc83930712 0xdc61f98972840f))) (q (q (w 0x22321f9c5751009 0x1e142cc85570d3a 0x1286053833a88eb 0x5c2252c5990ac5) (w 0x1d520b8c51703d2 0x99a253c0150bbe 0x177444244b180ce 0x177c31882e30bae)) (q (w 0x31c20e80bc896f 0xafc19d40bd83ee 0x1404217885e8973 0x137c05e83e8897b) (w 0x9cc01444c189e2 0xfae1f5838a8053 0xf9e1f183e709ed 0x2c2265c5030ded)))) (q (q (q (w 0x24088429d853a 0x134e15a88a88223 0xc6625f85df0631 0x12fc26cc7130a45) (w 0xaac2db44e18bbe 0x12e433842ab8ae6 0x10a414e44b9916a 0x15c028862e853b)) (q (w 0x13b61af83cc89d3 0x12861bc84a10361 0xafc0f580a70039 0x13be07c8916803b) (w 0x13d625f846b05e1 0x13e616b861f109d 0x13fe0fe82d7018d 0xc043e3831f06ad))) (q (q (w 0x179c3098715050e 0x442180c53d0d26 0xfac1df4111801a 0xcec37a431f8782) (w 0xfb21e0c2bf0d1a 0xfae2f384c70bc2 0x33c00f803d001d 0xc24135810a819f)) (q (w 0x9ae22b84b08217 0x77c346835b1251 0xc260e9890a83bf 0x2260fc84e70111) (w 0x6b60b385150359 0x1d2a1f6c2fd0e89 0x424007445785fa 0x87432940f781ee))))) (q (q (q (q (w 0x12c604e874a843b 0x143e39781c30e81 0xf8228bc7710fed 0xf9428c43e1892e) (w 0x4b41b943e587c6 0x1d7c1438714825b 0x6c60b281b086e7 0x3f216cc25d05b1)) (q (w 0x7b407440fd83e2 0x14c62f085ea81d3 0x21ea1adc35b0821 0x186c46a441183ce) (w 0xaee30d82ba8a7f 0xc4a252c56d0949 0x15b41dd43138c36 0x150630d87788777))) (q (q (w 0xf021cfc39f0979 0x125c10343c183ee 0xfd62f083f4840f 0x5a225ec59b0e29) (w 0x59c1f4416985aa 0x151e12d886c8a8b 0x1c8409c88070915 0x140c2cc88a30e1e)) (q (w 0x25e04b826a8273 0x1c12135c0f908fd 0xb44012447f88ca 0xa0c1438568804b) (w 0x152e0ff873c8507 0x1212200c40111bd 0x136c256454d89ce 0x135c45344ad82ce)))) (q (q (q (w 0x24543de824e89af 0x35c43544db842e 0x101e20380c28aa3 0x149a2a9c1e50259) (w 0x4040aa45638a06 0x161e0fe87f48ad3 0x1eca167c2cf069d 0x14aa1a7c4fd08da)) (q (w 0xfbc2f944fd885e 0x246a1f7c4c30a46 0x47c247452380f2 0xaae2c182aa8b17) (w 0x26213dc27b11b9 0xafc34580c507fe 0x21f43a343ff84b6 0x163622f88f88b07))) (q (q (w 0x251a2c7c3390e8d 0x121a1e0c33b0782 0x11dc21287ab0b52 0xd840d84425897e) (w 0x20720d8c68d0596 0x12fc23b448780d6 0x56e2f3815a8b37 0x1a1a18cc5030631)) (q (w 0xc9418a82870072 0x1f9406f80ef068e 0x215c2f384cb11fe 0x11ac2f185030632) (w 0x145425640df897e 0xa1e1d483d481df 0xf021a3c93709b5 0x6aa1e0c0730122)))))) (q (q (q (q (q (w 0xbd20d7c1af084e 0x1922213c03f007a 0x7bc32444ad8cce 0x136e377874683df) (w 0x1f1a1a3c34711e9 0x86c173435586aa 0x12fc263873a8437 0x1456257891685cf)) (q (w 0xd5a124c4c30491 0x244a12cc2590d1e 0x24422d4c5e101ce 0x20cc24745ab8f0a) (w 0x3740a6800e891f 0xce437c8754829b 0x7441f543398622 0x1b0421285aa8b6f))) (q (q (w 0x11ac2f185a901ce 0xb2212c5e70a06 0x18ec367402d8bbe 0x100622f84008b57) (w 0x244a01cc0390195 0x32e00a87550bbe 0x136625985e909b1 0x2622ddc321051d)) (q (w 0x2fe06280bf04da 0x15140c6809108cd 0x119e15a8542831b 0xb2135c4e704d5) (w 0x179c25f846b0272 0x11ac25f84728273 0x1216279848488e7 0x1ce210fc26f043d)))) (q (q (q (w 0xcdc3a3426f859e 0x150e0808786866f 0xdf22a2c89f0e8d 0x20ea19ec37f067a) (w 0x4343a345c18b2e 0xd3e259834e821b 0x1d1a27ec50109f9 0x8443a340ff81fe)) (q (w 0xbb617687468423 0x1d1a280c75d0e8d 0xca43a342eb85d6 0xcd619a87468653) (w 0x1d1a083c1070e8d 0x3cc3a341098212 0x3ee07d874681e7 0x1d1a081c1030e8d))) (q (q (w 0x85c3a343318662 0x8861108746842f 0x1d1a111c2df0445 0xcbc3a342e585ca) (w 0x170e46d8746865f 0x1d1a0a0c1410e8d 0x223c3a345c79036 0x8ee11d87468b97)) (q (w 0x1d1a2f4c6b30e8d 0x1c743a345eb8dd2 0xef61de87468bf3 0x1d1a2fdc7a70e8d) (w 0x21fc3a343418682 0x18163c187468bfb 0x1d1a303c8d70e8d 0x23a43a3460991b2))))) (q (q (q (q (w 0x14ce29987468c1b 0x1d1a307c7930e8d 0x25843a342f385e6 0x185e41387468c2b) (w 0x1d1a11cc2390e8d 0xe943a344418882 0xe6e1cd8746874b 0x1d1a199c2df0665)) (q (w 0x1c243a3436386c6 0x18763e487468c33 0x1d1a314c2df0e69 0x3dc3a346319112) (w 0x44616f811081ef 0x1d1a087c10f0e8d 0x19bc3a3421d843a 0x18ee473874685bf))) (q (q (w 0x1d1a1a3c3470e8d 0xce43a3421b8436 0x137c27883e88673 0x19c1ca800e8c7b) (w 0x18fe235872c872b 0x7e414582950189 0x742c141f9865e 0x79c3668430803b)) (q (w 0x2641a483e90582 0xc2c0b1816d04c2 0x266007811301aa 0x174428188250d41) (w 0x1cfc26385df0f22 0x12d429e857c8517 0xfdc3d984fd068a 0xe8423885d103a6)))) (q (q (q (w 0x1fb214ac76b0dbe 0xd7417a82c18a66 0x15c42b382250282 0xa543a5860d0e8a) (w 0x20e41d087510b9e 0x1f5c3f842958da6 0x1754184430b898e 0xf0c39943098ba2)) (q (w 0xd2600a8754868b 0xfde2ef83271179 0x38c2d4833705d5 0x38e06b83490e66) (w 0xbac39f81bd0671 0x1bc39842f385e6 0x53c0aa87ed120e 0xbcc076873f03e6))) (q (q (w 0x1b7c48980d701c6 0x1d5c367876b0f56 0x148428284bf0936 0xd2423583b108e2) (w 0x144401840e3894e 0x90c218c7530673 0x9c225ac0e30ea2 0xd2425a873f08d6)) (q (w 0x8e421842718a22 0x38c3a8820104e2 0x2c2b583468863 0x1d4413886490017) (w 0x6f440640e381c6 0xd1e3ff814a84e3 0x97439886a30d75 0xcf630d833c84bb)))))))) (q (q (q (q (q (q (q (w 0x12d62bc82170ab9 0xf7a27ec10705d5 0x16d229ec5750de2 0xacc2cc85030e0e) (w 0x1d4c398873f03a2 0xfa2159c7450ea2 0x135c271830d0d62 0x3c03581810726)) (q (w 0x159e24b88e51196 0x1161eb80450309 0x11a40a980bb04a5 0xf9c1fd80470092) (w 0x15e41da838907b6 0x232c007856700d6 0x150c0c0849711ca 0x3ac40b40498726))) (q (q (w 0xfec1c983c5082e 0x161c3a540bb8302 0x125c234809d0fda 0x112c159438987f6) (w 0x2ec1ed856b0712 0x1ac25785c3085a 0x2394465800f0ace 0xe4c2a18181092e)) (q (w 0x1ac20840bb8092 0x6f418587548567 0x1d443a185050e7e 0x1cc40fe80448713) (w 0x1d2c15983890886 0x1d443a980eb013a 0x12405d83d70752 0x232c007806b0ace)))) (q (q (q (w 0x23942a183930b86 0x1160c084970fe6 0x3a024c43307bd 0x27624b88e51196) (w 0x7443a185050615 0x2ee39f87510e62 0x1d5405d878d0961 0xf6c26e8047040e)) (q (w 0x170c04e806b07d2 0x6041fd842d0a86 0x124224846308be 0x232c24b88e50aea) (w 0x68a022c0450726 0x132a023c4f70b12 0x1cfc0e685e1064e 0x11439987550ea2))) (q (q (w 0x112402384dd08be 0xe4c1ea83fb08be 0x1632023c4af0aea 0x7c04140498c3e) (w 0x1242a782030fe6 0x117c02283930f42 0x1fca024c61f0c9a 0x92c111406b803e)) (q (w 0xf9c02483c2813b 0x1ccc0238049875e 0x2742e240bb808a 0xac21089630172) (w 0x1fcc2c480eb0de2 0x15d41c980bb1242 0x24b4024409d808e 0x1141c98733013a))))) (q (q (q (q (w 0x4443f94047808e 0xe4c23e8045008e 0xfa42248286808f 0x1fcc07c800e8093) (w 0x218c27884df0092 0x2761c98575008e 0x137c04e806b0a79 0x11e1c9804710c6)) (q (w 0x276023810d0fe5 0xe4c0238619001d 0x12422a80408177 0x11c22083930176) (w 0x1b743a140498aea 0x4fc17e811f0e96 0x16429686eb0cb6 0x1cc43a281cd0e66))) (q (q (w 0x16639f87330ea2 0x85c17285bd0b72 0x10b423188050ab2 0x11f406b84af0082) (w 0x12426b800f0fe6 0x11c30c809d0882 0x11e2ba80450726 0x179c38785c10ee9)) (q (w 0x27607d82ec8093 0xb9439f84c700b1 0x1663a880d7021a 0x1dc4205831105d5) (w 0x245c257852d0dc2 0x15fc2de85b900b2 0x118c39881d70ab2 0xec43c88045085a)))) (q (q (q (w 0x11c249875108e2 0xfcc10b83930aea 0xec417e879080b3 0xfcc10b874508e2) (w 0x187414840bb808e 0xe7418882f507b2 0x1f9442b840b0236 0x1dd437085d10ee2)) (q (w 0x7342f385031002 0x136c318873f098e 0x15642bf80bb0e96 0xec43c885750726) (w 0x884249875108e2 0x16602c804707e6 0xe4c02c87af0ea9 0x14fc1e140598aea))) (q (q (w 0x2ec18983c28177 0x1e442c480eb0892 0x16402384710762 0x4461e187908177) (w 0x88a0c0c1cd0995 0x1d0c0b482d70d72 0x6d40eb81c10e62 0x82a0b4c3e90de2)) (q (w 0x17840b4804905a6 0x140c2f383f50e7e 0x30c39841698de2 0x12421481b503ae) (w 0x5a413480b904e6 0x137c27886f107d2 0x179c28183f50e7e 0x15d402285e1095e)))))) (q (q (q (q (q (w 0x1d4423883b10f22 0x2ec3aa80590926 0x1e441e183f3008e 0x16402384710762) (w 0x11c41d881108093 0x147a05cc059008e 0x2ee119800f0a3a 0xfd439f811189de)) (q (w 0x86416985e70a06 0x1d4423883b10f22 0x15043aa80590926 0x11c2ba80490172) (w 0x201402c80450416 0x46431140478aea 0x139c044803507d2 0x1cc43a1849309ae))) (q (q (w 0x7540df87510e7e 0x11c3a581d90396 0xd60da80450e66 0x9ac00784090081) (w 0xc3424983930a9a 0x1d42020c75109ae 0x6143f94049914e 0xc3424981b500e6)) (q (w 0x1243f080a909ae 0x1d0c0e487310ea2 0x1ccc020873f036e 0x21bc3f94059808a) (w 0x16405f8067001e 0x138c3f0877f0152 0x7243a187310092 0xc34020873f036e)))) (q (q (q (w 0x1ccc3a8849309ae 0x1fca020c1b5008a 0xe541eb404981f2 0x2a411f81b1083e) (w 0x18f423e40598896 0x6d41c9804900b2 0x1d0c0eb8731006a 0x1040e6873f0382)) (q (w 0x1ed2024c0450e66 0x6aa02cc76b0f0a 0x9740b38361026a 0x29404b806707d2) (w 0x75c3988035036a 0x73439f81c10e86 0x19e02287330082 0x1ce00783c10299))) (q (q (w 0x112c11f813503bd 0x6d403980a500ce 0x1d0c0eb8731006a 0x1040e6873f0382) (w 0x136a033c0450e66 0x5942b0818b0c52 0x1a3416885950656 0x13cc225823f0596)) (q (w 0x19c31e847b09e2 0xd40da80470726 0x7043a181d70e62 0x1ccc02081cd0e7e) (w 0x1cfc3818049008a 0x1040e08743039a 0x136a01ac0450e66 0xe4c40b85790416))))) (q (q (q (q (w 0x10602384f3008a 0xbaa024c0450689 0x11c1c984b511a6 0x13bc27884f307da) (w 0x4343a580450e66 0xbf428e40678092 0x1ccc1e980670882 0x1fcc024874b008a)) (q (w 0x102024c049021a 0x1e400784ef09e2 0x136c022820b00da 0x14540c840418092) (w 0x1d4c02287330a36 0x29c2034049808e 0x7ac2c1801d057e 0x1ce31882f480cf))) (q (q (w 0x18c4044c4270105 0x12043a58395003e 0x1d1410582fd0c32 0x205c1e885790792) (w 0x11439980470726 0xd740878088803f 0x186410e874b072a 0xf243a2820b05fa)) (q (w 0x1ccc1c983d10af2 0x1cc3a54089808a 0xbf40dc803d007e 0x114399851d001e) (w 0x17fc1258186807b 0x11f41e1820b0c06 0x8413a803d0c32 0xe4c04488050ab2)))) (q (q (q (w 0x7e00f80450e66 0x11f410584050f61 0x22602283930c32 0x7c044806b0079) (w 0x1e4105839a803f 0x1964024406b808a 0xd408d8333027e 0x1ac2498751009a)) (q (w 0x1cfc070801f07a6 0x11439982fb0082 0x50c12283ac8093 0x4fc32c88c28113) (w 0x2243a1811f0a0a 0x82c17d851b0092 0x11439983c301c2 0x10439f804d006a))) (q (q (w 0x1d4c00f84930ea2 0x14143b44049808e 0x19c3aa8743023e 0x12bc17e874b0476) (w 0x25e448b87450106 0x12430e80fb0622 0x1d44035803d001a 0x7c24983d3079e)) (q (w 0xd402287330082 0x1d542638768801b 0x47c175823b0622 0xee431b401f8a0a) (w 0xddc11b805505d2 0x16432a86df027e 0x3ec00780330b32 0x47c282801f01ae))))))) (q (q (q (q (q (q (w 0x7e2b784db0e7e 0x214410482a10481 0x1540f5858f0bd2 0xddc31b87310eaa) (w 0xe9c1dc88c31002 0x36c0f186730dbe 0x25f403982250a06 0x19243a8801f0e86)) (q (w 0x15bc08784db0e7e 0x1ccc02387530e8a 0x3430a8035008a 0x157c10b83ec803f) (w 0x1d2c1c9847d078e 0xf60228733003e 0x7c3a5857907d9 0x2062020c0450e66))) (q (q (w 0xe4c25a83a507fa 0x115c3a24049808e 0xe4c02083d90092 0x7c00680450e66) (w 0x114117403d807a 0x206200fc01f0e96 0x15e425a83a5080a 0xe4c01e801f0e8a)) (q (w 0x23f200fc00d008e 0x82a01ec5030b32 0x135c18683df0af2 0x1141c987510926) (w 0x1d4a020c01f001a 0x1d540208035007a 0x7a01ec047095e 0xe3a024c0450416)))) (q (q (q (w 0x20641f183fd075e 0x1ec402ac579008e 0x1ccc1c983c30696 0x12400f800d008a) (w 0x160440a82f08093 0x18b403040678986 0x1b7c35b813f1166 0x1b5c3b584c30cb6)) (q (w 0x11bc06c83b90fca 0x22c42828003000a 0x1dcc0334003823e 0x2292002c50511e6) (w 0x1d5436f80618f0a 0x1d0c28280470ea6 0x442033c0410092 0x2004398873f05a2))) (q (q (w 0x1d5400880671166 0x1d0c28280470ea6 0xf0c01e80410092 0x1ccc00f820b0af2) (w 0x13bc0074067808a 0x131c02a873f12de 0x23c317848f0066 0xc1058505001a)) (q (w 0x1435b83b105f6 0x22c4405801f0bc2 0x1d540248743023e 0x1ccc02080470ea6) (w 0x19c01a803d008a 0x1cc416880ba8007 0x4442f83c30886 0x122c2ea85ac800b))))) (q (q (q (q (w 0x10b429586df0ed6 0xd4002839d071e 0x11c3a98041001a 0x13bc0228733003e) (w 0x162bc800309e6 0x25b41a586270191 0x1408d811f0e86 0x14840228733008e)) (q (w 0x13cc277800f0082 0x7c10580110006 0x13b43a54005808a 0x45a019c3110636) (w 0x84c130403d865a 0x1ef422382550452 0x149c332817a8093 0x175c2e682e280ab))) (q (q (w 0x1e140bb88a3002e 0x1bac36f86410bca 0x3041168860802f 0xf341c7806784a6) (w 0x14ac398842d05a2 0x182c13d80171186 0x3940088055095e 0xc3c0ab835904be)) (q (w 0x82c2bc803d0092 0xd402080050e7e 0x3400180470ea6 0x114399801f0786) (w 0xe3c13d8066802f 0x10b4305803305a2 0x230c29584af0e62 0x1ccc00f80350a4e)))) (q (q (q (w 0x11c3a98041008a 0x12412f803d0e7e 0xce001800d0af2 0xd64499835b001d) (w 0x14c051813c80ab 0x67c405813f050a 0x1543a1811f033a 0xcc375865b016e)) (q (w 0x1241878157002e 0x82c2bc83c3007a 0x3401a80050e7e 0x10407280010022) (w 0xc00f80470ea6 0x10428180450e66 0xb4410c80ba8003 0x1b7c4618731004a))) (q (q (w 0x34c281859900b2 0x15e401e8049061e 0x10400683c30416 0xc00f80470ea6) (w 0x1608d80450e66 0x11439983c3003d 0xc3c0688916802f 0xf402485230176)) (q (w 0x1cc4105857905a2 0x140c29388c3095e 0xc00f800d006a 0x1d4c02080450e66) (w 0x9600b86df008e 0x6cc1f480ad004d 0xd342c881a903c2 0x1efc0ba860b0e86)))))) (q (q (q (q (q (w 0x1d4c279833f0b32 0x5e2013c7850ed6 0x1adc2d984c507f2 0x9fc3ac85e51082) (w 0x175418286eb0dca 0x228c1bb83030876 0x197428185990bda 0x1244003862f0d26)) (q (w 0x48408e811f0f3a 0x166402c400786ce 0x1cfc07080070a06 0x1040008035004e) (w 0xc00f80470ea6 0x1dac00280450e66 0x7c1e180250f0a 0x11a2002c0450e66))) (q (q (w 0xf643a28419079a 0x1594157856b0ade 0x12241ab839d04fa 0x174c2ea85ef069a) (w 0x16643df88a302ea 0x1d4c29083e5022a 0x1e143f1876b09f6 0x18bc348801706ce)) (q (w 0xe4c3b583a70772 0x11c0208001001a 0x13ec02287330006 0xb4436d4001800a) (w 0xf0c10581eb0af2 0x1cc400f800d0726 0x1b7c295842d1186 0x1d4c02287330002)))) (q (q (q (w 0x45427d8035008e 0x60208521000a 0xd4a002c43f0805 0x10e41a440078a12) (w 0x5e055804a801b 0x1cc2012c8950e99 0xac415a87450a96 0x3c20c836c804f)) (q (w 0x6cc0b381630a32 0x7f443340338356 0x185c2a2800e806b 0xf6499896d065e) (w 0xf44be810905bd 0x1060af8744807b 0x1eea024c44311dd 0x12e0ee81af015e))) (q (q (w 0x1842029c2170e89 0x2840d040558f82 0x1af430940598a26 0x1ae12a874480cf) (w 0x86a041c0f305d9 0xa2412a4089866a 0x23e30482170aee 0x207c23983b30e99)) (q (w 0x10b43b584a9006a 0x17dc27087110e2e 0x179c28185df08d6 0xf9408981b2806b) (w 0xca419b801d04de 0x172c3108583014e 0x26200ec58f03ce 0x7422e85bf0736))))) (q (q (q (q (w 0x1d3c3e18045025a 0x29c310808f006a 0x148439886a30b96 0xca4188836103ce) (w 0xcdc39f84c70b06 0x1f9200ec58f0eaa 0x132c2e8828b1272 0x140c09b874d087e)) (q (w 0x1cfc0e884c70622 0x121c2fd800e806b 0x1f0c01a84970bd6 0x1d5419b81e70e9e) (w 0x177c26540358b1e 0x131c18881d1006a 0x163c3aa83370e7e 0x3a00ec335003a))) (q (q (w 0x44c09689090c3a 0x35c06587c2806b 0x184c38f87ab006a 0xde42f38089069a) (w 0x186c16b8755118a 0xef428181e70a42 0x543e182ea806b 0x14841de80350c42)) (q (w 0x2dc04f4035803a 0x23e022874c8113 0x1d3a00ec01d0ea1 0x743a140978002) (w 0x1d543a882e705e6 0x177c17583370b1e 0x1d3c175858f0eaa 0x27e263873e8133)))) (q (q (q (w 0xbac2c785e70ea9 0x7413887428143 0x2842fb87190dce 0x1d5404f83110e7e) (w 0x7617583370b1e 0x207a047c08f0131 0x1cfc2e88503052a 0xbac04c83a1066e)) (q (w 0x763a8801d011e 0x7600e89790c91 0x23e10082390ea5 0x2c27d80430e85) (w 0x25943a680310862 0x23c00782010f86 0x2e00e810301e6 0x6f439880350e85))) (q (q (w 0x1f0c3aa831903a2 0x35c3a883230e7e 0x2c00e810701fe 0x7603487448017) (w 0x2c201ac5e707ed 0xb2c16c80c7083a 0x10e03781fd04b6 0x1d0a034c2510e89)) (q (w 0x1cc2037c73f0376 0x18e031873f039e 0x1922047c3211135 0x73c39880a50fa2) (w 0x25941d580630e7e 0x1bc09781b502e2 0x1cc445d864880c7 0x18c302873f039e))))))))) (q (q (q (q (q (q (q (q (w 0x2532031c06f025e 0x25e2037c4270282 0x18e324806301fe 0xbb204cc9010a1d) (w 0x6d4081814b0042 0x219400740218582 0x1d42050c06f013f 0x3fc39f40a380c6)) (q (w 0x74c39f40a983a6 0x29c01940ab8146 0x1d0c398806f06ca 0x52c0ed80630bf2) (w 0xb0405180a9036a 0x28404c40338156 0x52c05580331212 0x18c0da80a30152))) (q (q (w 0x1d42010c0210582 0x860318021038e 0xfa40bf845b04cd 0xbbc01f80e90356) (w 0x2532019c0a501de 0x76439940638682 0x632037c0210ea2 0x113c22d84611206)) (q (w 0x424048873908fe 0x17f44be4099814e 0x1d0c0df87328143 0x1cc2050c0210142) (w 0x28e010873303aa 0x3a054c0210e65 0x253419785010c2e 0x26400740ab86ca)))) (q (q (q (w 0xf411888ab10ca 0xf607b80ab05ea 0x109c01981f905d5 0x6b43fc806305ea) (w 0x6fc3a1803d014a 0x1bc05080a30152 0x72c3994033836a 0x8601080330e7e)) (q (w 0xd22019c57b0e89 0xda41a4403d8c7e 0x1be0f8889080c7 0xd2204cc13310c9) (w 0xc641a440a18b52 0x2a644383488147 0xd22055c28f0691 0x7dc25c40ad88b2))) (q (q (w 0x2c62128348815f 0xd2205cc5df0b35 0x16ec1a440bb8796 0x260048042817f) (w 0xffa021c0910981 0x70c23340c18532 0x34e06f834881a3 0x33206cc1eb0941)) (q (w 0x179c1fb871908d6 0x177c23b40cd8692 0x1d1206dc46b0692 0xb1c3a240df858a) (w 0x3a6164874481cb 0x1d12077c2110e89 0xb443a240f38572 0x40e169874481f3))))) (q (q (q (q (w 0x1d12084c5770e89 0xb543a2410d8af2 0x45615e87448223 0x1d1203dc07b0e89) (w 0x2043a2407f80fe 0x1d603a87448103 0x1d12038c0710e89 0x1b43a2406580ca)) (q (w 0x45e114874480db 0x1d1208cc22b0e89 0x8643a2411d8426 0x1e603c87448243) (w 0x1d12096c22d0e89 0x9343a24133849e 0x4de1298744826b 0x21209ec2330461))) (q (q (w 0x163c46a40858466 0x53608181368287 0x4d20afc10306fd 0x4242e24169823a) (w 0x1d341d0858a82e3 0x1cc402d889282eb 0xc5c3a141798e9a 0xbd409a897d0542)) (q (w 0x30a0bfc12d084e 0x16ba01dc0c70076 0x4c4007418580ea 0x1942098c4d502a6) (w 0x7400741878256 0x42409b418b8262 0x6362d88130826f 0xbb20c8c0530c75)))) (q (q (q (w 0x24c004419d80a6 0x24e08187ee8013 0x1b4019812d0299 0x984077806a80db) (w 0xfe0998119007e 0x8040c381850315 0x4742ad40ef892a 0x1d400741198b26)) (q (w 0x19409a4075803a 0x8940a24065825a 0x2041c88130828b 0x2e2098c49903ea) (w 0x12fc3d58771107e 0x3e403f806a8173 0xdfc079844c830b 0x4340c2418b83f6))) (q (q (w 0x80420084ac830b 0x67e01980810932 0x71426485510fc9 0x686282846b0886) (w 0x1aa0d1c3150d89 0x1e603c810d0242 0x6a612b85850a61 0xaba049c61b0125)) (q (w 0x59402541ad822e 0x6be0f983788097 0x142400384bd0f8d 0x6ce000874c8363) (w 0x1520dbc2630b09 0x3cc15440558b32 0x6fe1ee8778837b 0x176200dc01b0715)))))) (q (q (q (q (q (w 0x5320e5c42f0f46 0xcec06381170b7e 0x2bc06e809100e2 0xd72038c10303ee) (w 0x3aa06ec8b501be 0x6fc08485890836 0x6fe1b383dd0206 0x6b617a81ad06f5)) (q (w 0x238408b835d12ad 0xcc231807f029a 0x87c2ca407f8206 0x48408680790aba) (w 0xa7427c4121872e 0x9dc13c803b0186 0x19c41bf835f06ba 0xee30f84650406))) (q (q (w 0x1d2061c0e30e9d 0xac060414d81ea 0xe040a58135055e 0x7f403d828d067a) (w 0xd841be402b8206 0x53c07880748183 0x1bc00741cf82a6 0x37c060406f8aa6)) (q (w 0x62a060c83503c2 0x1d4a06ec1fb01ba 0x1e620c5c74d082a 0x11d20e8c74d0672) (w 0x16640a2c7e3028a 0x6c00941d58742 0x4ec0bb4013841e 0xc7c36a8019091a)))) (q (q (q (w 0x13a40b086f3077e 0x177416d82dd094a 0x197400982e30bb6 0x38419386330c6a) (w 0xdc420786b70a72 0x198c33e86a9044e 0x754251850d0e22 0x1d342b683a10062)) (q (w 0x51c3aa85e70bc2 0x362009c4710ea2 0x152439f87f902ce 0x1d3c24f80f9007a) (w 0x1d0c009817906be 0x13ec28886a90d82 0x15b41d0803103aa 0x1d54399874d095e))) (q (q (w 0x1d4c0c58751028e 0x16c0e4813e8027 0x74400940198e62 0x4e3a587530316) (w 0x6e0a384150ea1 0xc8a009c1b90025 0x1a1201ec7550002 0x1b24130897d02ca)) (q (w 0xd7c19d837901be 0x1c6c03c897c80b7 0x14443a1805b01e6 0x14dc1ea407989f6) (w 0xbd408b805b0a6a 0xe0c08d874306be 0x201c23c876109a2 0x1c7c390839d0f56))))) (q (q (q (q (w 0x37403c88a50dc6 0x13343a8873f03f6 0x1d3c07380b108d6 0x17c42578003021a) (w 0x1d2c39985e70bc2 0x4e3a98013007a 0x144426888091149 0x6e400940d988d6)) (q (w 0x3e62f880028027 0x4e39982f90025 0xc8c3a5801b0365 0x1ccc17c87530eaa) (w 0x17dc0a287108037 0x15b42cc85e70bc2 0x152086c74d0742 0x1f1c12c85a5086e))) (q (q (w 0x6e402d40558bce 0x10543a884fb09ce 0x9f401885110e86 0x1e1414185568277) (w 0x39c06d86c10fc6 0x1cfc02a813b0e9e 0x4341938315064a 0x142c28685110f32)) (q (w 0xc42b684150742 0x1563a587330e9a 0x3e43a780e70f01 0x36e2f087170952) (w 0x37c364812112f9 0x13ec03c837909d6 0x16941a6827d0372 0x1e142098557114a)))) (q (q (q (w 0x1d0c3cc86c10ed6 0x11ac06c84770ea2 0x1cfc3a780e70162 0x17cc18883270006) (w 0x1ccc06d81a30bee 0x1d2c2f385e10be2 0x1d4c009801b00aa 0x1d3c073847680f3)) (q (w 0xe1438f87ab0006 0x1ccc02a807908da 0x6c2f085f10026 0x1cc2001c9690ea6) (w 0x1d3442f843f05c2 0x73428181470ea2 0x51c15d87510e7e 0x1d2c001873307ba))) (q (q (w 0xcec08b829e8027 0xb5c0f081b906f2 0x1d7c3988597069a 0x1b7c39287970e2a) (w 0xfd43b586d50e7e 0x1d2c0018503004a 0x4c3aa85e70e66 0x1d42009c74d0742)) (q (w 0xc009801b83de 0x12fc37f40138e96 0xd2439980e70bc6 0x187c17d815e80ab) (w 0xd7c02a87510f32 0x1d2c00180130e9e 0x4e399874d032a 0x15608183dd0359))))))) (q (q (q (q (q (q (w 0x1e60f0833b06f1 0x1cfc19384c70301 0x1543aa85e100f2 0xc08182f5022e) (w 0x1ccc009835f0236 0xc00d81b90e96 0x11c3a740138e96 0x2c616b83788037)) (q (w 0x4e00980470005 0x36e3a780cd0e7d 0x36c0f0849d06f1 0x12fc05087db0e32) (w 0x4c3a785e30692 0xd7c00187330206 0xa009c1b90e96 0x1d2c009875103de))) (q (q (w 0xfc421782808027 0x5f4292815d02b2 0x1d5419384c702f6 0x4fc0288057037e) (w 0x47c3a5800301c2 0x1d0c28287330382 0x6f406440518026 0x15e1ee833f09e6)) (q (w 0xc942fa857f02e1 0x1c2cb8249085a 0x158c38a885f0bce 0x1cfc02b87550bc2) (w 0x1d2c001810300a2 0x141439981c1023e 0x1d3c1d080130e86 0x1b7c39280a10372)))) (q (q (q (w 0x196c2f287ab0ee2 0x1b5c367876b0daa 0x1d0c282873302ea 0x812003c74d0026) (w 0xf7402b87c500fe 0x1463a587550646 0x15e0018047000d 0x15c3a780e702e5)) (q (w 0x47c00180510bc2 0x1d0c28287330a42 0x1e0dc80070026 0x6432a876b06dd) (w 0x90c01d873f01c2 0x1ccc0098743023e 0x40c3a680070ea2 0x4e0dc80030e96))) (q (q (w 0x179c00d846b0535 0x22bc2bf81470eaa 0x40c30f80130066 0x1d2c00182430e7e) (w 0xbe40dc80070ea2 0x11c19140038e66 0x118c088823e800f 0x5e1d480168027)) (q (w 0x6603d80fd10d1 0x1e340aa81050225 0x40c5403b83ce 0x217a023c7550646) (w 0x1cc421f80518742 0x1d343e28343036a 0x11c00385030006 0x1df2003c74b0eaa))))) (q (q (q (q (w 0x11e26387f10ee6 0x20d406080f30675 0x1dac3ee85f680af 0x1df437086df0ee2) (w 0x1240c2873080ff 0x2e425b86e10412 0x1d3c25f85e101da 0x188402b40498002)) (q (w 0x12439f85f10a42 0x1d2c00387530316 0x68405787308143 0x1d3c3a985210c42) (w 0x1cfc050874303e6 0x43a784bf0092 0x1d2c3a9818b0102 0xc00385e10be2))) (q (q (w 0x1c443b580248143 0x24c205cc5030fe2 0x2e439f80c18202 0x2192064c00303ce) (w 0x40406480750252 0x32600180b90e7e 0x32424d812f039d 0xc0f380b90e7e)) (q (w 0x1c43f640c98a42 0x1dac36f89070e62 0x1d0c282874d004a 0x1c60f981010296) (w 0x1cc40d781890179 0x132c3c481c5069a 0x40c03884af0c7a 0x71402840718e86)))) (q (q (q (w 0x30a028c505087e 0x144398807b00e2 0x3243a180b90e7e 0x1c62f080030e9a) (w 0x2f63a7878f0075 0x30e25f85ab0ec1 0x32628185e7017a 0x2ee39f80bb012d)) (q (w 0x1d3a06dc4970ad1 0x2ec0f980db0186 0x3243a185050bce 0x178403883b10102) (w 0x1c3a580a10006 0x89c37e82aa80e3 0xbfc093833a8143 0x1b7c3c281b08187))) (q (q (w 0x1cc429782470b3a 0x22d405787430542 0x1cfc26181f30186 0x11c03f84d90142) (w 0xc31085030bce 0x10f429085e10be2 0x1d2c3a9874d0ae6 0x25a03fc071000e)) (q (w 0x1cfa04bc5e10c72 0x2863a7878f0da2 0xc31c85030b6e 0x25c03f40c98bc2) (w 0x3043a7407f800e 0xc05c86390e7e 0x25e00181e70bc2 0x15c401283830ed9)))))) (q (q (q (q (q (w 0x13fc21684830742 0x52c3f680910086 0x1cc40f9810105ae 0x18e4028873f0e9e) (w 0x1d342f080030172 0x10e04b87430a0a 0xe842b886991159 0x1bc1128731087e)) (q (w 0x1461af870305ea 0x1cfc3a78101025e 0x178400180b90c72 0x1d342818043009a) (w 0xe0c28b848280df 0x1d34012876f0d9e 0x179c39f874f0202 0x178400180b90c72))) (q (q (w 0x1bc3a18505009a 0x44c06440438086 0x2f403e80770e62 0xec42f080030c72) (w 0x1fb4368406f8086 0x1e3c39f81f30722 0xc31c83cb0e9e 0x1bc3a183b10bc2)) (q (w 0x194400740438086 0xec15980770226 0x10c03f403b83ce 0x1e3a5800700e2) (w 0x52a021c6610295 0xd341ba406f80ea 0x1cc448380550dbe 0xa5c04987430056)))) (q (q (q (w 0x1d54281818b07ba 0xc003811b0e96 0x15c39f402b8e9a 0x14843108503008e) (w 0x1d2023c7530be2 0x1cfc080814b10ca 0x79c25f84c70e9e 0x1ec02140558006)) (q (w 0x16dc3a787310087 0x1e439f8503019a 0x4b408b80470206 0x1d2c0f3835f05ea) (w 0x1d3400180070236 0x22c05a40478056 0x8541b9819b0f8e 0x1dac3c283750352))) (q (q (w 0x130c35b862b0ee2 0x72c37586e10dbe 0x71448384d90996 0x13403d8731087e) (w 0x1cfc0f981010296 0x178408d85e70796 0xc071874f0a0a 0x11c3a1818b0b4e)) (q (w 0x1c3a5874d0056 0x52c06b802c8057 0x1243a7873f03e6 0xc040811b0002) (w 0x35c25b4047807a 0x79c05e80550296 0x7cc1a340498006 0x1243a1806d0176))))) (q (q (q (q (w 0x40c019806b0412 0x20401e80470ea6 0x1d2c001802b0762 0x2042015c0070236) (w 0x10fc019c3a10ae2 0x6d4398804780ba 0x1d2c3aa87c50686 0x13402840498a06)) (q (w 0x1460f981010296 0x17d41208265056d 0x1a6405987110ce6 0xbd42138225010a) (w 0x56a02ac571009a 0x1541a6835d036e 0x18bc33d8011041a 0x167c2d086b70956))) (q (q (w 0x178428185710d3e 0x1d0c09181250bce 0x7cc080814b00a2 0x12fc263874f0e7e) (w 0x140c2d384b30986 0x1d340c5874b0092 0xc003811b0056 0x8942b8869880ab)) (q (w 0x1e143af834d05ea 0x179c02a85f70e22 0xc28180490bc2 0xac0c5874d0236) (w 0x131c050402b800e 0x1cac2654055897e 0x125c2c386d10076 0xc08d83b100aa)))) (q (q (q (w 0x65c01c403b8bc2 0x1d3c06980cb10b2 0x1e14254875f0076 0x17dc38887170ed6) (w 0xf42f085e700aa 0x46c3a580030a06 0x1e01583b1000e 0xf741bd816f06b9)) (q (w 0xae3a581030eaa 0x1cc403d800910d1 0x1b9c3a789070202 0x1d7c3a1872501c6) (w 0x6bc1a6835f06ba 0xac193873f03e6 0x1d2c001818b0206 0x140c3a680070622))) (q (q (w 0xae024874c8013 0xe63a6812f00a1 0xb5c04a835d06f1 0xe7c1aa80668077) (w 0x66c3af403d8a06 0xf43158785016a 0x71448386eb0dbe 0xec398805d087e)) (q (w 0x55c04380390e86 0x1d3c080818f0326 0x12bc25f84b30986 0x7cc2f385030e9a) (w 0x126c0cc878c807b 0x4bc01c82f506f2 0xe60f9852106be 0x17421f81c50065)))))))) (q (q (q (q (q (q (w 0x64c01d87310093 0x1d0c071874f0202 0x7cc281874d0072 0x62c01583270e7e) (w 0x1d2c00383110012 0x12c16640398006 0x4bc17a837905ae 0x122025c1f306be)) (q (w 0x11442c240498a06 0x201c37383ef0be6 0x1c7c39087250ee2 0xb5c1bc834d0ebe) (w 0x18f420680490e62 0x12c3a180e30e9e 0x1cfc0f9803d0072 0x179c1938315064a))) (q (q (w 0x62c2d3802b0bc2 0x1d2c00185030012 0x263a680070622 0x63aa83230002) (w 0x1d2c29086210185 0xc9c39f85f10006 0x64a015c0070002 0x14a43a784af0202)) (q (w 0x9b439286e7015a 0xd7422181c50ebe 0x2bc1be8731069a 0xc4429086210d86) (w 0xac3a185030ea6 0xc9c39f81f30be2 0xc3a580070002 0x61c3b2818c8057)))) (q (q (q (w 0xec0634039892e 0x1cc403e846305ae 0xe43a780d3038a 0x24188804b0e86) (w 0xc9c39f81f30056 0xc3a580070002 0x52c05286608003 0x10b40f2807b018a)) (q (w 0x1429582a10e62 0xdd434b86df06d6 0x5aa003c74d0a06 0x1564130802f01ea) (w 0x15ac2c481191182 0x45c09682250d32 0x10a004c12f05ea 0x1b7c002873103ca))) (q (q (w 0xd3417a812d0012 0x1d3c3aa812f000e 0x10ac06683eb0e86 0x140c00081d30636) (w 0x1e001818b0e9a 0x4bc0ee870300dd 0x7c400c40098202 0x1b7c27980050e62)) (q (w 0xdc1db87550622 0x4040048743088a 0x41d080630e9e 0x1cfc001874d0a06) (w 0x1600082f7000e 0xa4a003c1db008d 0xbd40d381a5071a 0x1d54096801701d6))))) (q (q (q (q (w 0x1cfc07a85b7001e 0x241f0818d02a2 0x76c069874f0f1e 0x2041d885030002) (w 0x26001812f000a 0x1d4c39f80f10025 0x1e3c1a4802d019a 0x7940a5815301ae)) (q (w 0xec409780090e62 0x2600180050102 0x1e3c0808485070d 0x34c3aa873f0e9e) (w 0x1d0c0e384450856 0x400180810012 0x417b80050762 0x131c18487b28003))) (q (q (w 0x5340c6400583a6 0x2624a81e912f6 0x1d4c34b83510775 0x1d0c077874b0e9a) (w 0xc00087510012 0x1cfc18d875301a2 0x3bc3a580090e86 0x43a880030e9e)) (q (w 0x5e15287548027 0x6340ff80130e61 0x1d44001874f092a 0x26c00b40138002) (w 0x4c03a80f5004e 0x1d4c39f831b0376 0x1d0c077874b092a 0x43a8874f0012)))) (q (q (q (w 0x4ac03a40138006 0x4c0fa81cf031a 0x43a8874f092a 0x14ec0e740138006) (w 0x13ec39f805b01ba 0x45c2f380310152 0x1d0c1af812f05ea 0x43a8820101c6)) (q (w 0xd243a687530006 0x11ac22940178026 0xd2400b874b063a 0xeec38540138026) (w 0x15ac07287310b32 0x253408e8069026a 0x1ffc09682f5069a 0x43a881f50296))) (q (q (w 0x26200cc003025e 0x73c00c80750292 0x43a881f5025e 0xce43a140198006) (w 0x1d2c009873f0032 0x4e3a9874d002e 0xc00087510ace 0x14440308710802f)) (q (w 0x1d3c1a48753006a 0x1d0c098873f002e 0x43a884990822 0x6600180130102) (w 0x204335800d0e85 0x4c098873f0932 0x1d2c00180010ea2 0x4e00b874f0032)))))) (q (q (q (q (w 0x1d3c0af80e3009d 0xc10080ef0c3e 0x5e00980010ea2 0x544330812d026d) (w 0x22436b4019892a 0x46c3f680250022 0xdac15082ad0032 0xd4428883750d2e)) (q (w 0x6d400487430026 0x1cfc18d81ff0e62 0x1d4424a818d03ea 0x5c3a580030002) (w 0xc1c3e340118e9a 0xa9c15680b700b2 0x1c9c38f84bb099e 0x23434485e7054a))) (q (q (w 0xc742f081c306a2 0x1d540ab81f50e7e 0x1cc404d80d5029e 0x1d403d80f50256) (w 0x125400487430022 0x1d2c00180010ea2 0x5a2004c74d002e 0x4b417a894d01d2)) (q (w 0xe8c39f814b0ffe 0x179c11a80a90e86 0x11ac00b874b0002 0xe84004874f0692) (w 0x108c3a680030026 0x11ac00b874b0006 0x1d34004874f0692 0x58c3ff80d48023)))) (q (q (q (w 0x8d405487430e7e 0x11ac00b874b0bce 0x74004874f0692 0x4403a812b0742) (w 0x67a004c74d0006 0x3400d40118c3e 0x19ac3a181310e7e 0x20424c80110e96)) (q (w 0x2400087510006 0x43a880230026 0x130c21a86ec8003 0x2628381ca8007) (w 0xefa006c0010321 0x1a5c354836b047a 0x15c41d08351076e 0x6ac0b683e88023))) (q (q (w 0x29c0f286cd001e 0x443a186070aa6 0x120c1c183990052 0x84307874d001a) (w 0x1fb431d85c70622 0xb3c08380450a66 0x4600084fd0662 0x3ac30085a30545)) (w 0x1c39882cf0022 0x1d3427e85c70662 0x140c00680450b12 0x118002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,309516445471670216691156254728),(2,4612122919272987500573),(3,3579091728801162666001),(4,549492486155345952),(5,12953264180),(6,14295441448),(8,9335137985915486216257),(10,2072661),(14,84121834545192),(15,14295834676),(16,4362502177),(17,1843241),(24,7584071753),(25,29319919473868719998107656),(31,70124560519167615516966952),(32,12616892456),(34,14295834777),(41,11073388584),(50,792723704102576168),(52,1044926384022028328),(57,106114013380660),(65,90170222338100),(70,210015110045727),(71,4612068869480053448724),(78,117108995416116),(79,5866771763054439874692),(81,53332018462740),(85,46733270949913),(86,1585320401457291296),(88,8892199942722308800657),(95,46733606494233),(103,10134659209),(108,563012081532788761),(121,106114751782952),(123,86321663098932),(125,117107988783156),(127,86321931657268),(129,132504104607784),(131,117108257234996),(132,16175145000),(133,12819341489),(135,14295277620),(137,87421443301508),(138,132503030849576),(139,11745419304),(150,11208286248),(153,1044931881714614312),(154,792724804889280552),(156,563012082338537497),(158,95668719894569),(160,11611045940),(161,1153060609002577972),(163,16980385985),(188,99139296554609551874768921),(191,3854063909832819846651834672676896),(193,9298154414233064145051),(197,16107765857),(206,9932537896),(247,132506252222623),(373,12617678900),(384,945823972414286739894553780254),(401,2072788),(407,103915527053364),(408,139100906020916),(411,106115556941876),(420,1015893),(423,563003285842739232),(433,990909029164458036),(494,141304224686144),(522,7584096329),(531,12751806599),(583,3579091739246858600470),(595,958549),(617,508946894429560849),(621,117110941655092),(634,563003285439766553),(638,117110606078004),(665,10268745780),(675,1135012671898640540),(705,106115557081140),(739,139100905914420),(764,117109666586676),(766,10537181236),(792,12953575476),(797,117108995465268),(845,2695489),(847,563010433540956233),(883,3514721),(909,999895335282401430),(941,84122438606985),(962,3383679),(988,139104395993308),(1014,10268893316),(1024,12987070831177568067609),(1048,309521886338924840862301519904),(1067,436899746893316128),(1084,96718234826099057001496593),(1190,12819202207),(1214,10671546500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x4600880450315 0x3400880230ea1 0x400587550e96 0x45401f800e801b) (w 0x43c2e3833101f6 0x1d4c020819d0212 0x14c00f874d082a 0x25f438d40118002)) (q (w 0x1040f6810f0b8e 0x1cc427d85110e86 0x7c3a684d30062 0x427287b90ea6) (w 0x1d2c1ee81428027 0x10543a9801105fa 0x1d343aa800d0e66 0x1d2a008c001003e))) (q (q (w 0x1d4401181470026 0x1d5400687330022 0x46000809c801b 0x4cc034810b084d) (w 0x3cc09a4013825a 0x14c3188583084e 0x5e000812d0082 0x60c2e4855506c5)) (q (w 0x1d6c01980d5085a 0x17e40a582c3009a 0x165c398873f03e2 0x1a7c00380050ea6) (w 0x1d443128503082a 0x15c401083a10046 0x1fb40ce81410e96 0x2c31d853309fa)))) (q (q (q (w 0x342f88733020e 0x16000801f0e9a 0x1cc40bc869b10f1 0x5fc1a6810b00ca) (w 0x4c2b581090ea6 0x1040088311001e 0x43c17e802100a6 0x7c3a683a1000a)) (q (w 0x4400740078002 0x1d2c0878053002e 0xc02008c001000e 0x1b7c08f88310f0a) (w 0xc400848f0ba2 0x140c42b8009069e 0x131c0e683a10bce 0x17c2b880230ea2))) (q (q (w 0x1d2c26d873f0022 0x7c3a68005000e 0xbaa001c001001a 0x419740058002) (w 0x260008582800f 0x17f2006c0010281 0x429940118002 0x660008630802f)) (q (w 0xcda00dc00101fd 0x407b401f8002 0x9e0008072804b 0x2a014c00100a5) (w 0x4010400b8002 0xae00080828043 0x672016c0010081 0x44c04f40018002))))) (q (q (q (q (w 0xc8c3aa402f8036 0x3a019c0030063 0x3e01480170056 0x2015c0030e9d) (w 0x23c39f4035804a 0x4240098035006f 0xb4014875308d6 0xac019800101ae)) (q (w 0x2408b81328027 0xa4084874b0206 0x4e3a98013005a 0x4b40bf810b0269) (w 0xa400b800f003a 0x84009802d0622 0x941b2817e801f 0x1cfc3a18011000e))) (q (q (w 0x401480bf01b2 0x84009802d0622 0x3c39980330056 0x4d40678026800f) (w 0x1d2400480f3022e 0x401680290006 0x4e43a84001800e 0x1ccc055873e8013)) (q (w 0xc443a5800b003e 0x60008007005a 0x1c9437380ad0e9d 0x14140108003011a) (w 0x401180330ea2 0x35c1888004800f 0x140c05184bf1062 0xda007c3490bce)))) (q (q (q (w 0x151a008c0d70036 0x109c17a813d005e 0x14006814b129a 0x1d0c3f681e90022) (w 0xd9c000800f0ea2 0x541a480070042 0x1ccc00b84a708d6 0x1600082fd0056)) (q (w 0x1e1a485df001d 0x14399800b0e95 0xc427a87508017 0x2c001874f0e86) (w 0x1d2a006c0010046 0x7c0584005800a 0x7340eb873f0e62 0x7bc3a88007036a))) (q (w 0x1400c800d0016 0x22002c0030e9e 0x400287530046 0xc3a7800b0062) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h60 h64 h91 h114 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2612746 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z822,(R u101 Z1936 101),Z3200⟩,⟨Z187,(R u21 Z1133 21),(R (R Z2167 u105 105) u122 122),Z3566⟩,⟨Z498,(R u21 Z1449 21),(R u43 Z2387 43),Z3829⟩,⟨Z705,(R Z1658 u92 92),Z2767,Z705⟩⟩,⟨⟨(R u65 Z64 65),(R u114 Z929 114),(R u101 Z1996 101),(R (R Z3311 u124 124) u127 127)⟩,⟨Z309,Z1182,Z2276,Z3619⟩,⟨(R u43 Z521 43),Z1516,Z2435,Z3883⟩,⟨Z748,(R u51 (R u43 Z1773 43) 51),(R u63 (R u51 Z2824 51) 63),Z748⟩⟩,⟨⟨(R u65 Z118 65),Z1012,Z2030,Z3339⟩,⟨Z402,Z1217,Z2342,Z3707⟩,⟨Z592,Z1543,Z2476,Z3972⟩,⟨Z784,(R Z1843 u44 44),Z2906,Z784⟩⟩,⟨⟨Z164,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2055,Z3449⟩,⟨Z471,(R u28 Z1300 28),Z2365,Z3759⟩,⟨(R Z644 u5 5),Z1587,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z644 u5 5)⟩,⟨Z806,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2953 57),Z806⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z883,(R u101 Z1941 101),(R (R Z3207 u122 122) u125 125)⟩,⟨Z258,(R u21 Z1145 21),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3582⟩,⟨Z502,(R u85 Z1475 85),(R u63 Z2392 63),Z3854⟩,⟨Z717,(R (R Z1735 u33 33) u50 50),(R u114 Z2790 114),Z717⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z967 91),(R u101 Z2000 101),Z3317⟩,⟨Z335,Z1193,(R u37 Z2296 37),Z3652⟩,⟨Z539,Z1527,(R Z2459 u64 64),Z3896⟩,⟨Z762,Z1798,Z2862,Z762⟩⟩,⟨⟨(R u65 Z130 65),Z1022,Z2043,Z3394⟩,⟨Z406,Z1221,Z2346,Z3713⟩,⟨Z606,Z1550,Z2483,Z4068⟩,⟨Z788,Z1854,Z2910,Z788⟩⟩,⟨⟨Z175,(R u85 Z1103 85),Z2061,Z3460⟩,⟨Z476,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2369,Z3763⟩,⟨Z654,Z1609,(R (R u51 Z2619 51) u59 59),Z654⟩,⟨Z810,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3111 57),Z810⟩⟩⟩,⟨⟨⟨Z35,Z920,(R u37 Z1962 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z284,(R u85 Z1159 85),(R (R u43 Z2196 43) u59 59),Z3609⟩,⟨Z506,Z1500,(R u63 (R u43 Z2401 43) 63),Z3873⟩,⟨Z721,Z1751,(R u114 Z2796 114),Z721⟩⟩,⟨⟨Z87,(R (R Z985 u81 81) u115 115),Z2018,Z3322⟩,⟨(R Z352 u69 69),Z1200,Z2330,Z3658⟩,⟨(R u91 Z546 91),Z1533,Z2464,(R (R Z3915 u60 60) u124 124)⟩,⟨Z774,Z1818,Z2882,Z774⟩⟩,⟨⟨Z150,(R Z1039 u92 92),Z2047,Z3424⟩,⟨(R u65 Z437 65),Z1225,Z2351,Z3719⟩,⟨(R Z615 u92 92),(R u63 Z1563 63),Z2487,(R (R Z4138 u60 60) u124 124)⟩,⟨Z792,Z1863,(R u57 Z2917 57),Z792⟩⟩,⟨⟨Z179,(R u85 Z1107 85),Z2117,Z3491⟩,⟨Z486,(R u123 (R u91 Z1386 91) 123),Z2373,Z3789⟩,⟨(R Z669 u69 69),Z1640,(R u51 Z2657 51),(R Z669 u69 69)⟩,⟨Z814,(R u37 Z1909 37),Z3158,Z814⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u114 Z925 114),(R u101 Z1986 101),Z3304⟩,⟨(R Z298 u69 69),(R u85 Z1169 85),Z2267,Z3615⟩,⟨Z511,Z1511,(R (R Z2429 u107 107) u127 127),Z3878⟩,⟨Z735,(R u114 Z1755 114),(R u63 (R u51 Z2811 51) 63),Z735⟩⟩,⟨⟨(R u1 Z103 1),(R u28 Z1000 28),Z2024,Z3328⟩,⟨Z379,Z1213,Z2336,Z3666⟩,⟨Z566,Z1539,Z2472,Z3946⟩,⟨Z779,Z1831,Z2899,Z779⟩⟩,⟨⟨Z158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2051,Z3434⟩,⟨Z462,Z1231,Z2358,Z3742⟩,⟨Z619,(R u91 Z1580 91),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z619⟩,⟨Z796,Z1867,(R u57 Z2926 57),Z796⟩⟩,⟨⟨Z183,(R u85 Z1111 85),(R Z2141 u44 44),Z3524⟩,⟨Z492,(R u28 Z1406 28),Z2380,Z3823⟩,⟨Z693,(R Z1653 u92 92),(R u114 Z2689 114),Z693⟩,⟨Z818,(R u37 Z1915 37),(R Z3182 u64 64),Z818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z823,(R u101 Z1938 101),Z3204⟩,⟨Z188,(R u21 Z1140 21),(R (R Z2168 u105 105) u122 122),Z3568⟩,⟨Z499,(R u21 Z1462 21),(R u63 (R u43 Z2388 43) 63),Z3830⟩,⟨Z707,Z1712,Z2768,Z707⟩⟩,⟨⟨(R u65 Z65 65),(R Z930 u81 81),(R u101 Z1997 101),(R (R Z3312 u124 124) u127 127)⟩,⟨(R Z323 u5 5),Z1187,(R u37 Z2278 37),Z3620⟩,⟨(R u43 Z525 43),Z1517,(R (R Z2456 u44 44) u64 64),Z3884⟩,⟨Z749,(R u43 Z1774 43),Z2842,Z749⟩⟩,⟨⟨(R u65 Z126 65),Z1016,Z2031,Z3341⟩,⟨Z403,Z1218,Z2343,Z3708⟩,⟨Z595,Z1544,Z2477,(R (R Z3978 u60 60) u124 124)⟩,⟨Z785,(R Z1844 u44 44),Z2907,Z785⟩⟩,⟨⟨Z172,Z1076,Z2056,Z3451⟩,⟨Z472,Z1313,Z2366,Z3760⟩,⟨Z645,(R u91 Z1591 91),(R (R u51 Z2615 51) u59 59),Z645⟩,⟨Z807,(R u101 Z1889 101),(R u57 Z2956 57),Z807⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z894,Z1957,(R (R Z3209 u122 122) u125 125)⟩,⟨Z259,(R u85 Z1156 85),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3591⟩,⟨Z503,(R u85 Z1481 85),(R u63 (R u43 Z2394 43) 63),Z3861⟩,⟨Z718,(R (R Z1737 u33 33) u50 50),(R u114 Z2791 114),Z718⟩⟩,⟨⟨(R u65 Z69 65),Z968,Z2009,Z3318⟩,⟨Z344,Z1195,(R u101 Z2304 101),Z3653⟩,⟨(R u91 Z541 91),Z1529,(R (R Z2460 u44 44) u64 64),Z3897⟩,⟨Z771,(R (R (R Z1812 u97 97) u107 107) u115 115),Z2869,Z771⟩⟩,⟨⟨Z139,Z1027,Z2044,Z3395⟩,⟨(R u1 Z408 1),Z1222,Z2347,Z3715⟩,⟨(R Z612 u92 92),Z1551,Z2484,(R (R Z4076 u60 60) u124 124)⟩,⟨Z789,Z1860,Z2911,Z789⟩⟩,⟨⟨Z176,(R u85 Z1104 85),(R u57 (R u43 Z2067 43) 57),Z3463⟩,⟨Z477,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2370,Z3764⟩,⟨Z656,(R Z1630 u64 64),Z2647,Z656⟩,⟨Z811,(R u37 Z1906 37),(R u57 Z3112 57),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u114 Z922 114),(R u37 Z1970 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z285,(R u85 Z1166 85),Z2260,Z3611⟩,⟨Z507,Z1506,(R u63 Z2402 63),Z3874⟩,⟨Z723,(R u114 Z1752 114),(R u114 Z2797 114),Z723⟩⟩,⟨⟨Z88,Z989,Z2019,Z3323⟩,⟨Z353,Z1201,Z2332,Z3661⟩,⟨(R u91 Z550 91),Z1536,Z2465,(R (R Z3937 u60 60) u124 124)⟩,⟨Z775,Z1819,(R Z2883 u64 64),Z775⟩⟩,⟨⟨Z152,(R Z1040 u92 92),Z2048,Z3430⟩,⟨(R u65 Z443 65),Z1226,Z2353,Z3721⟩,⟨(R Z616 u92 92),(R u63 Z1569 63),(R u114 Z2580 114),(R (R Z4162 u60 60) u124 124)⟩,⟨Z793,Z1864,(R u57 Z2923 57),Z793⟩⟩,⟨⟨Z180,(R u85 Z1108 85),(R Z2138 u44 44),Z3508⟩,⟨Z488,(R u123 (R u91 Z1387 91) 123),Z2374,Z3791⟩,⟨Z671,Z1641,Z2666,Z671⟩,⟨Z815,(R u37 Z1910 37),(R Z3179 u64 64),Z815⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z926,(R u101 Z1987 101),Z3305⟩,⟨Z300,(R u85 Z1170 85),(R (R Z2270 u107 107) u124 124),Z3616⟩,⟨Z512,Z1512,(R (R Z2431 u107 107) u127 127),Z3880⟩,⟨Z741,(R u114 Z1758 114),(R u63 Z2814 63),Z741⟩⟩,⟨⟨(R u65 Z115 65),(R u28 Z1003 28),Z2025,Z3331⟩,⟨Z399,Z1214,Z2339,Z3668⟩,⟨(R u28 Z571 28),Z1540,Z2473,Z3950⟩,⟨Z780,(R Z1839 u44 44),Z2900,Z780⟩⟩,⟨⟨Z159,(R u85 Z1060 85),Z2052,Z3439⟩,⟨Z465,(R u57 Z1242 57),Z2359,Z3746⟩,⟨Z621,Z1582,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z621⟩,⟨Z797,Z1868,(R u57 Z2927 57),Z797⟩⟩,⟨⟨Z184,(R u85 Z1112 85),Z2156,Z3545⟩,⟨Z495,(R u28 Z1408 28),Z2382,Z3826⟩,⟨Z694,(R Z1654 u92 92),Z2692,Z694⟩,⟨Z819,(R u101 Z1933 101),Z3183,Z819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z825,(R u101 Z1939 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z190,(R u21 Z1143 21),(R Z2169 u122 122),Z3569⟩,⟨Z500,(R u21 Z1467 21),(R u43 Z2389 43),Z3832⟩,⟨Z715,Z1723,(R (R Z2776 u50 50) u53 53),Z715⟩⟩,⟨⟨(R u65 Z66 65),Z936,(R u101 Z1998 101),(R (R Z3313 u124 124) u127 127)⟩,⟨Z331,Z1189,(R u37 Z2285 37),Z3632⟩,⟨(R u43 Z530 43),Z1518,(R Z2457 u44 44),Z3885⟩,⟨Z753,(R u51 (R u43 Z1782 43) 51),(R (R (R Z2858 u115 115) u117 117) u127 127),Z753⟩⟩,⟨⟨(R u65 Z127 65),Z1018,Z2034,Z3353⟩,⟨Z404,Z1219,Z2344,Z3710⟩,⟨Z600,Z1545,Z2478,(R (R Z4031 u60 60) u124 124)⟩,⟨Z786,Z1850,Z2908,Z786⟩⟩,⟨⟨Z173,(R u21 Z1080 21),Z2057,Z3452⟩,⟨Z473,Z1331,Z2367,Z3761⟩,⟨Z647,(R u91 Z1596 91),(R (R u51 Z2616 51) u59 59),Z647⟩,⟨Z808,(R u101 Z1891 101),(R (R Z2972 u50 50) u60 60),Z808⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z897,Z1958,(R Z3210 u122 122)⟩,⟨Z261,(R u85 Z1157 85),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3593⟩,⟨Z504,(R u85 Z1487 85),(R u63 (R u43 Z2399 43) 63),Z3866⟩,⟨Z719,Z1749,(R u114 Z2792 114),Z719⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z970 91),Z2011,Z3319⟩,⟨Z346,Z1196,(R (R Z2325 u105 105) u125 125),Z3654⟩,⟨Z543,Z1530,(R (R Z2461 u44 44) u64 64),Z3903⟩,⟨Z772,(R (R (R Z1815 u97 97) u107 107) u115 115),(R Z2880 u64 64),Z772⟩⟩,⟨⟨Z141,(R Z1036 u92 92),Z2045,Z3399⟩,⟨Z429,Z1223,Z2348,Z3716⟩,⟨Z613,Z1553,Z2485,(R (R Z4111 u60 60) u124 124)⟩,⟨Z790,Z1861,(R u57 Z2915 57),Z790⟩⟩,⟨⟨Z177,(R u85 Z1105 85),(R u57 (R u43 Z2076 43) 57),Z3464⟩,⟨Z478,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2371,Z3784⟩,⟨Z657,Z1634,(R u51 Z2653 51),Z657⟩,⟨Z812,(R u37 Z1907 37),(R u63 (R u57 Z3117 57) 63),Z812⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z923,(R u37 Z1974 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z287,(R u85 Z1167 85),Z2262,Z3613⟩,⟨Z508,Z1507,Z2412,Z3875⟩,⟨Z724,Z1753,(R Z2803 u117 117),Z724⟩⟩,⟨⟨(R u1 Z89 1),(R u28 Z994 28),Z2022,Z3325⟩,⟨Z375,Z1202,Z2333,Z3663⟩,⟨(R u91 Z555 91),Z1537,Z2467,Z3940⟩,⟨Z777,Z1822,(R Z2884 u64 64),Z777⟩⟩,⟨⟨Z155,(R Z1041 u92 92),Z2049,Z3432⟩,⟨(R (R Z455 u89 89) u105 105),Z1227,Z2354,Z3722⟩,⟨(R Z617 u92 92),(R u63 Z1573 63),(R u114 Z2583 114),(R (R Z4165 u60 60) u124 124)⟩,⟨Z794,Z1865,(R u57 Z2924 57),Z794⟩⟩,⟨⟨Z181,(R u85 Z1109 85),(R Z2139 u44 44),Z3519⟩,⟨Z489,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2375,Z3810⟩,⟨Z678,Z1647,(R u114 Z2685 114),Z678⟩,⟨Z816,(R u37 Z1911 37),(R Z3180 u64 64),Z816⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u114 Z927 114),(R u101 Z1988 101),Z3306⟩,⟨Z305,(R u85 Z1171 85),(R (R Z2272 u107 107) u124 124),Z3617⟩,⟨(R u43 Z516 43),Z1513,(R (R Z2433 u107 107) u127 127),Z3881⟩,⟨Z746,Z1765,(R u63 Z2815 63),Z746⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1006 28),Z2028,Z3333⟩,⟨Z400,Z1215,Z2340,Z3670⟩,⟨(R u28 Z573 28),Z1541,Z2474,Z3952⟩,⟨Z781,Z1841,Z2901,Z781⟩⟩,⟨⟨Z160,(R u85 Z1062 85),Z2053,Z3446⟩,⟨Z466,(R u57 Z1245 57),Z2361,Z3756⟩,⟨Z622,(R u91 Z1584 91),(R u114 (R Z2590 u113 113) 114),Z622⟩,⟨Z804,Z1869,(R u57 Z2928 57),Z804⟩⟩,⟨⟨Z185,Z1129,(R (R Z2164 u105 105) u122 122),Z3563⟩,⟨Z496,(R u28 Z1411 28),(R u43 Z2383 43),Z3827⟩,⟨Z697,(R Z1655 u92 92),(R (R Z2698 u115 115) u124 124),Z697⟩,⟨Z820,(R u101 Z1934 101),(R Z3184 u64 64),Z820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z827,(R u101 Z1940 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z247,(R u21 Z1144 21),(R u43 Z2188 43),Z3570⟩,⟨Z501,Z1470,(R u63 Z2390 63),Z3848⟩,⟨Z716,Z1727,(R (R Z2778 u50 50) u53 53),Z716⟩⟩,⟨⟨(R u65 Z67 65),(R u51 Z946 51),(R u101 Z1999 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z334,Z1190,(R u37 Z2291 37),Z3635⟩,⟨(R Z533 u27 27),Z1519,(R (R Z2458 u44 44) u64 64),Z3886⟩,⟨Z760,(R u51 (R u43 Z1785 43) 51),Z2859,Z760⟩⟩,⟨⟨(R u65 Z129 65),Z1021,Z2042,Z3388⟩,⟨Z405,Z1220,Z2345,Z3712⟩,⟨Z604,Z1546,Z2481,(R (R Z4047 u60 60) u124 124)⟩,⟨Z787,Z1852,Z2909,Z787⟩⟩,⟨⟨Z174,(R u21 Z1082 21),Z2060,Z3458⟩,⟨Z475,(R (R Z1335 u89 89) u92 92),Z2368,Z3762⟩,⟨Z648,Z1606,(R (R u51 Z2618 51) u59 59),Z648⟩,⟨Z809,(R u101 Z1895 101),(R u63 (R u57 Z3106 57) 63),Z809⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z906 u17 17) u50 50),(R u37 Z1961 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z262,(R u85 Z1158 85),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3608⟩,⟨Z505,(R (R Z1496 u89 89) u125 125),(R u43 Z2400 43),Z3868⟩,⟨Z720,(R u114 Z1750 114),Z2794,Z720⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z979 91),Z2016,Z3321⟩,⟨(R Z349 u69 69),Z1199,Z2329,Z3656⟩,⟨(R u91 Z544 91),Z1532,Z2462,Z3909⟩,⟨Z773,(R (R (R Z1817 u97 97) u107 107) u115 115),(R Z2881 u64 64),Z773⟩⟩,⟨⟨Z146,(R Z1037 u92 92),Z2046,Z3410⟩,⟨(R u65 Z434 65),Z1224,Z2349,Z3718⟩,⟨(R Z614 u92 92),(R u63 Z1557 63),Z2486,(R (R Z4121 u60 60) u124 124)⟩,⟨Z791,Z1862,(R u57 Z2916 57),Z791⟩⟩,⟨⟨Z178,(R u85 Z1106 85),(R u57 (R u43 Z2080 43) 57),Z3467⟩,⟨Z479,(R u123 (R u91 Z1385 91) 123),Z2372,Z3787⟩,⟨(R Z668 u69 69),Z1636,(R u51 Z2654 51),(R Z668 u69 69)⟩,⟨Z813,(R u37 Z1908 37),(R u63 (R u57 Z3118 57) 63),Z813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u114 Z924 114),(R u101 Z1985 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z288,(R u85 Z1168 85),Z2264,Z3614⟩,⟨Z510,Z1510,Z2417,Z3876⟩,⟨Z730,(R u114 Z1754 114),Z2806,Z730⟩⟩,⟨⟨(R u1 Z99 1),(R u28 Z997 28),Z2023,Z3327⟩,⟨Z378,Z1206,Z2335,Z3665⟩,⟨Z565,Z1538,Z2469,Z3944⟩,⟨Z778,Z1825,(R Z2885 u64 64),Z778⟩⟩,⟨⟨Z156,(R u21 Z1046 21),Z2050,Z3433⟩,⟨Z459,Z1228,Z2356,Z3724⟩,⟨Z618,(R Z1574 u27 27),(R u114 Z2586 114),Z618⟩,⟨Z795,Z1866,(R u57 Z2925 57),Z795⟩⟩,⟨⟨Z182,(R u85 Z1110 85),(R Z2140 u44 44),Z3521⟩,⟨Z491,(R u28 Z1405 28),Z2379,Z3816⟩,⟨Z692,Z1648,(R u114 Z2686 114),Z692⟩,⟨Z817,(R u37 Z1914 37),(R Z3181 u64 64),Z817⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u114 Z928 114),(R u101 Z1995 101),Z3310⟩,⟨Z308,Z1180,(R (R Z2273 u107 107) u124 124),Z3618⟩,⟨(R u43 Z519 43),Z1515,(R (R Z2434 u107 107) u127 127),Z3882⟩,⟨Z747,(R u43 Z1770 43),(R u63 (R u51 Z2823 51) 63),Z747⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1007 28),Z2029,Z3337⟩,⟨Z401,Z1216,Z2341,Z3690⟩,⟨(R Z587 u44 44),Z1542,Z2475,(R (R Z3958 u60 60) u124 124)⟩,⟨Z783,(R Z1842 u44 44),Z2902,Z783⟩⟩,⟨⟨Z161,(R u85 Z1066 85),Z2054,Z3447⟩,⟨Z469,Z1288,Z2362,Z3758⟩,⟨(R Z643 u5 5),(R u91 Z1585 91),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z643 u5 5)⟩,⟨Z805,Z1870,(R u57 Z2952 57),Z805⟩⟩,⟨⟨Z186,(R u21 Z1131 21),(R (R Z2166 u105 105) u122 122),Z3564⟩,⟨Z497,(R (R u28 (R Z1417 u27 27) 28) u60 60),(R u63 Z2385 63),Z3828⟩,⟨Z702,(R Z1657 u92 92),Z2753,Z702⟩,⟨Z821,(R u101 Z1935 101),Z3198,Z821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
