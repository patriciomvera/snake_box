import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 13423370312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794255) (lf 136905372803301)) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62126769446929) (lf 17047576702) (lf 62126769446929) (lf 62126769446929)) (lf 132505178546321) (lf 9372022478413690945710)) (node (node (lf 14429642899) (lf 10469269532) (lf 14429642899) (lf 14429642899)) (lf 12550824091) (lf 6510321693) (lf 16712114357)) (node (node (lf 86441664369572614550798350) (lf 16644333688) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1441187619047702560) (lf 9445746397716005126304) (lf 115457101795695841518534718))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 1433763) (lf 17046683715) (lf 1433763) (lf 1433763)) (lf 14832738501) (lf 876643)) (node (node (lf 783713206245908614) (lf 3441009) (lf 783713206245908614) (lf 783713206245908614)) (lf 3691421747) (lf 565269) (lf 9445818464107210014928)) (node (node (lf 1237129) (lf 138548935098396) (lf 1237129) (lf 1237129)) (lf 95509714816837451367415836) (lf 1135030266232406172) (lf 17114800375)) (node (node (lf 53330676293661) (lf 1925288) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 130307497435301) (lf 141304358772929))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 12684992677) (lf 15772336214) (lf 12684992677) (lf 12684992677)) (lf 14966972615) (lf 110016824868412175078228012)) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (lf 12685058213) (lf 1108007568553853078) (lf 811059)) (node (node (lf 837756402579759250) (lf 131951999451166) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738356244511) (lf 123710025162959) (lf 8523849851)) (node (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 98530627489893313900199942) (lf 131407277777095) (lf 3252619))) (node (node (node (lf 11342520455) (lf 3227993) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122137102) (lf 136354743648356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 62128917192721) (lf 69826572574767)) (node (node (lf 10537312403) (lf 10939924496) (lf 10537312403) (lf 10537312403)) (lf 2039991) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 121508719763613) (lf 13422362659) (lf 121508719763613) (lf 121508719763613)) (lf 140200551866551) (lf 53332690051153) (lf 14020088509751603462204)) (node (node (lf 125905424130181) (lf 138550679928886) (lf 125905424130181) (lf 125905424130181)) (lf 128107132035271) (lf 66528037642341) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15637749927) (lf 15033983072) (lf 15637749927) (lf 15637749927)) (lf 1053962173398220994) (lf 128108474212521)) (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849705) (lf 138555109113976) (lf 132503030849705) (lf 132503030849705)) (lf 1728595) (lf 62129722499121)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (lf 68723839311931) (lf 68725718491165) (lf 1135043461982748852)) (node (node (lf 122606218076303) (lf 17046986878) (lf 122606218076303) (lf 122606218076303)) (lf 12953575585) (lf 6913040483) (lf 9445881521099734106302))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 1053944579064430754) (lf 125357748158536) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 15906480269) (lf 1925347)) (node (node (lf 927837191354310790) (lf 3359091) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 6376054855) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 11275583518) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 69825498701903) (lf 17114783975)) (node (node (lf 123705863954589) (lf 17047027838) (lf 123705863954589) (lf 123705863954589)) (lf 6778626117) (lf 8707908163813707907236) (lf 141304224686305))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 15906349229) (lf 139652339056726) (lf 15906349229) (lf 15906349229)) (lf 16040714383) (lf 139104396091565)) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (lf 11437512784544503578662) (lf 991319) (lf 2056437)) (node (node (lf 981886983952621714) (lf 1376291) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956087) (lf 123710025097375) (lf 8523833403)) (node (node (lf 417827) (lf 105565330604086) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 9076870068535266394278) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3211615) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040468655) (lf 15772467302) (lf 16040468655) (lf 16040468655)) (lf 114912858284177) (lf 110620845065368920025317422)) (node (node (lf 12147990677) (lf 9664225296) (lf 12147990677) (lf 12147990677)) (lf 1581225) (lf 14832853147) (lf 8389599349)) (node (node (lf 8117414157133615939724) (lf 15033172003) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833759) (lf 141302345490653) (lf 9445872513900345131228)) (node (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (lf 1044945627757707400) (lf 13282196226605860044872) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 876611) (lf 15637815465) (lf 15637815465)) (lf 6241755205) (lf 136904835670185)) (node (node (lf 17043571204103) (lf 3178861) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833321) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 118208171532423) (lf 109961632350236) (lf 118208171532423) (lf 118208171532423)) (lf 35738221977629) (lf 139103053766813) (lf 8121147479)) (node (node (lf 8191210140627843072142) (lf 1376323) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 565315) (lf 57731139264549) (lf 9408965512754617893054))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 131954818023496) (lf 3288702989) (lf 3288702989)) (lf 7449747535) (lf 62129722662989)) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 122609976631495) (lf 958515)) (node (node (lf 10404369013426366930962) (lf 10603749406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100905906333) (lf 69825364451359) (lf 16577781943)) (node (node (lf 123708011454623) (lf 13087703092) (lf 123708011454623) (lf 123708011454623)) (lf 125907571875973) (lf 1892455) (lf 141303419248833))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 3288719399) (lf 15772418144) (lf 3288719399) (lf 3288719399)) (lf 62128917192783) (lf 8855504637150434525356)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 794697) (lf 2056439)) (node (node (lf 85837127663781805736230924) (lf 12214255651) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705591) (lf 140202699579599) (lf 17114816731)) (node (node (lf 1466531) (lf 117659958689846) (lf 1466531) (lf 1466531)) (lf 118211393151111) (lf 9076870067985174806694) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819226767) (lf 139653412798566) (lf 12819226767) (lf 12819226767)) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 1237015) (lf 123154966773776) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 16846119067) (lf 8389566565)) (node (node (lf 18144022454295) (lf 15435874339) (lf 18144022454295) (lf 18144022454295)) (lf 9371810785588751548574) (lf 141302345490593) (lf 9335178535360133824700)) (node (node (lf 100617059377319) (lf 126456722931776) (lf 100617059377319) (lf 100617059377319)) (lf 745549) (lf 128108608659657) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 1433773) (lf 16643981379) (lf 1433773) (lf 1433773)) (lf 14027432133) (lf 9150666052579047833768)) (node (node (lf 113809185431687) (lf 3285391) (lf 113809185431687) (lf 113809185431687)) (lf 7084346957107568115856) (lf 761939) (lf 141303419363537)) (node (node (lf 10805764245) (lf 126454307012636) (lf 10805764245) (lf 10805764245)) (lf 68723839311901) (lf 139103053652125) (lf 8523800631)) (node (node (lf 35736342749213) (lf 15033761888) (lf 35736342749213) (lf 35736342749213)) (lf 1614019) (lf 107598678058756990325784612) (lf 141304358969585))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 14027448519) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764785700) (lf 1108007568553951430) (lf 1007715)) (node (node (lf 120407060603027) (lf 123155906297886) (lf 120407060603027) (lf 120407060603027)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 17249018101)) (node (node (lf 123705863938193) (lf 125356405981236) (lf 123705863938193) (lf 123705863938193)) (lf 1026930679425286276) (lf 108203214782563847118798918) (lf 9482761497348356702400))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 139653010145376) (lf 3154436111) (lf 3154436111)) (lf 62128917192781) (lf 69826572574823)) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (lf 12953510057) (lf 1794139) (lf 2056419)) (node (node (lf 86322065875085) (lf 548899) (lf 86322065875085) (lf 86322065875085)) (lf 69823216607263) (lf 9371954918371161129118) (lf 14020088513050675347516)) (node (node (lf 55528894275589) (lf 12214689846) (lf 55528894275589) (lf 55528894275589)) (lf 8486430125394151096454) (lf 57731273498697) (lf 3457297))) (node (node (node (lf 13490266249) (lf 3424613) (lf 13490266249) (lf 13490266249)) (node (lf 1450033) (lf 16644923512) (lf 1450033) (lf 1450033)) (lf 123709085556881) (lf 140203773255855)) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (lf 12819341499) (lf 8389369947) (lf 7852564533)) (node (node (lf 34636696870935) (lf 1925283) (lf 34636696870935) (lf 34636696870935)) (lf 35738356260913) (lf 141302345375905) (lf 14093884496544902529086)) (node (node (lf 127004935774343) (lf 136352327729216) (lf 127004935774343) (lf 127004935774343)) (lf 1679555) (lf 132506789404841) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 14362001475) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1925327) (lf 132506789388489)) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 136355548954736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 132506252353681) (lf 1974385)) (node (node (lf 10671546503) (lf 10940022812) (lf 10671546503) (lf 10671546503)) (lf 16845856923) (lf 68725987057741) (lf 16980549861)) (node (node (lf 88521357615255) (lf 16912449571) (lf 88521357615255) (lf 88521357615255)) (lf 11806208975238779502624) (lf 1153045214564843680) (lf 141304358887647))) (node (node (node (lf 4630618117) (lf 3473719) (lf 4630618117) (lf 4630618117)) (node (lf 1532079) (lf 17047249022) (lf 1532079) (lf 1532079)) (lf 15906480325) (lf 1007723)) (node (node (lf 927828394321764486) (lf 3457393) (lf 927828394321764486) (lf 927828394321764486)) (lf 3959857203) (lf 6241689621) (lf 9445818464107210014896)) (node (node (lf 1220745) (lf 139648446742556) (lf 1220745) (lf 1220745)) (lf 139101174472891) (lf 1826911) (lf 16712130791)) (node (node (lf 53330676293649) (lf 16107503728) (lf 53330676293649) (lf 53330676293649)) (lf 5167980613) (lf 134705543946405) (lf 141304224751857))) (node (node (node (lf 4764917767) (lf 3211591) (lf 4764917767) (lf 4764917767)) (node (lf 11611185293) (lf 131955757547606) (lf 11611185293) (lf 11611185293)) (lf 16040714439) (lf 139104396091621)) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 679987)) (node (node (lf 981871590655615122) (lf 136350046027806) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956091) (lf 140202833862871) (lf 8389615707)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 118211393167559) (lf 128108608413863) (lf 3260675))) (node (node (node (lf 13490004103) (lf 3391835) (lf 13490004103) (lf 13490004103)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 101553310987325458780586000) (lf 69826438291535)) (node (node (lf 12147925139) (lf 11275468816) (lf 12147925139) (lf 12147925139)) (lf 1581237) (lf 14967087323) (lf 1728691)) (node (node (lf 6936696433977169445004) (lf 13423108168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866527) (lf 6510321745) (lf 141304224653501)) (node (node (lf 125906229436549) (lf 139650191573046) (lf 125906229436549) (lf 125906229436549)) (lf 114912455614601) (lf 62129454227529) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 11879653541) (lf 15301640259) (lf 11879653541) (lf 11879653541)) (lf 1679437) (lf 136905372803273)) (node (node (lf 918828891648401540) (lf 3260777) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607919) (lf 139654620758136) (lf 132504104607919) (lf 132504104607919)) (lf 712787) (lf 13577312605488510992464)) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 2023543)) (node (node (lf 8191075032088930599054) (lf 12080971828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12953559201) (lf 15504023779) (lf 9445881521099733975230))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (lf 8707854109071898083468) (lf 2056427)) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 6376054807) (lf 9445818463007429755056)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472861) (lf 53332689936415) (lf 17114783959)) (node (node (lf 10805829777) (lf 100067638165556) (lf 10805829777) (lf 10805829777)) (lf 6778560517) (lf 9003056068993060733092) (lf 141304224686273))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 125359358771296) (lf 15906218125) (lf 15906218125)) (lf 8781650092566125265038) (lf 132507057627309)) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (lf 11437512784544503578646) (lf 6510272585) (lf 2007267)) (node (node (lf 1286173) (lf 1376419) (lf 1286173) (lf 1286173)) (lf 35738356146207) (lf 140202833862815) (lf 17114833147)) (node (node (lf 811043) (lf 12214362166) (lf 811043) (lf 811043)) (lf 118210990497927) (lf 8781695141208057757862) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3318163) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 132506252353743) (lf 140203907735783)) (node (node (lf 12147925125) (lf 13087408144) (lf 12147925125) (lf 12147925125)) (lf 2040001) (lf 14967070931) (lf 8121131109)) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200551768223) (lf 123710025212065) (lf 9445872513900345131196)) (node (node (lf 56628540137479) (lf 117660629778496) (lf 56628540137479) (lf 56628540137479)) (lf 1044949476249747592) (lf 13282196226605860028488) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 8560081976655523119240) (lf 1925187) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7315497029) (lf 9150666052579048063176)) (node (node (lf 43432789811215) (lf 3309933) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607917) (lf 14430134419) (lf 13577312604388730732592)) (node (node (lf 118209782210711) (lf 117658213859356) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311925) (lf 139103322218701) (lf 8121147447)) (node (node (lf 8191210140077751713934) (lf 1597608) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 581699) (lf 59930430971941) (lf 141304359002361))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 6375989319) (lf 62129722662957)) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 135804653068487) (lf 1007735)) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (lf 7084401006900703232156) (lf 69825364418639) (lf 16577650871)) (node (node (lf 10805813393) (lf 109963242962996) (lf 10805813393) (lf 10805813393)) (lf 125907840311429) (lf 57731273482279) (lf 9482770506747171700928))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 4228259887) (lf 131956428636256) (lf 4228259887) (lf 4228259887)) (lf 53331750412305) (lf 9298240007368015970476)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 991329) (lf 2023651)) (node (node (lf 88521223397525) (lf 12215148598) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705567) (lf 122609976598687) (lf 17114816699)) (node (node (lf 1859747) (lf 123157516910646) (lf 1859747) (lf 1859747)) (lf 127007486173319) (lf 1908841) (lf 3547567))) (node (node (node (lf 11342585993) (lf 3539297) (lf 11342585993) (lf 11342585993)) (node (lf 16040583343) (lf 16107044971) (lf 16040583343) (lf 16040583343)) (lf 132505178579145) (lf 132507191861423)) (node (node (lf 30238650327059) (lf 125353990062096) (lf 30238650327059) (lf 30238650327059)) (lf 4094124083) (lf 9224371956933029675162) (lf 1024117)) (node (node (lf 52229017165851) (lf 15436374118) (lf 52229017165851) (lf 52229017165851)) (lf 9371810785588751483038) (lf 141302345474257) (lf 9445872510601273245884)) (node (node (lf 96218610196615) (lf 12885778496) (lf 96218610196615) (lf 96218610196615)) (lf 745551) (lf 128108608659625) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 1417379) (lf 16644595832) (lf 1417379) (lf 1417379)) (lf 14832771277) (lf 1925227)) (node (node (lf 96217938927759) (lf 3342703) (lf 96217938927759) (lf 96217938927759)) (lf 8855301943827497320616) (lf 679957) (lf 132507191877809)) (node (node (lf 1237141) (lf 15771861020) (lf 1237141) (lf 1237141)) (lf 68723570810925) (lf 1008927827197264028) (lf 7986798679)) (node (node (lf 35736342749201) (lf 15302197348) (lf 35736342749201) (lf 35736342749201)) (lf 1630403) (lf 107598678076771388835266596) (lf 141304358969569))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879686309) (lf 125358687682646) (lf 11879686309) (lf 11879686309)) (lf 14966989007) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950764785684) (lf 999917328870719638) (lf 1007699)) (node (node (lf 120409073885339) (lf 125354929586206) (lf 120409073885339) (lf 120409073885339)) (lf 9298023808193998979228) (lf 123710025195735) (lf 17249018089)) (node (node (lf 123708011454621) (lf 126455917625396) (lf 123708011454621) (lf 123708011454621)) (lf 1026932878448541828) (lf 108203214782563847118798886) (lf 3162371))) (node (node (node (lf 9731907719) (lf 3424599) (lf 9731907719) (lf 9731907719)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 53331750395921) (lf 62129856897103)) (node (node (lf 3557007381) (lf 3539327) (lf 3557007381) (lf 3557007381)) (lf 1581239) (lf 6376104027) (lf 2056403)) (node (node (lf 103914386186389) (lf 1597475) (lf 103914386186389) (lf 103914386186389)) (lf 96111964126363120197550110) (lf 9371950412022486253726) (lf 14020088513050675216444)) (node (node (lf 10773348923200854310916) (lf 15772074038) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8486466157489704943750) (lf 66528037642343) (lf 3391763))) (node (node (node (lf 15944059559941) (lf 3457381) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416622097) (lf 16912449643) (lf 35737416622097) (lf 35737416622097)) (lf 132505178579089) (lf 9372026984762366017742)) (node (node (lf 47832446984199) (lf 136349106503696) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 68725718605853) (lf 958517)) (node (node (lf 52228882882575) (lf 16107044899) (lf 52228882882575) (lf 52228882882575)) (lf 35738221944865) (lf 1153045214564942032) (lf 14093884496544902398014)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 1794253) (lf 136904835915977) (lf 3227943))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 14362894422) (lf 11879653543) (lf 11879653543)) (lf 1794243) (lf 132506789388457)) (node (node (lf 112710479126669) (lf 3424615) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 138554572243056) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 12282224791) (lf 11275567132) (lf 12282224791) (lf 12282224791)) (lf 1548349) (lf 8389369933) (lf 16980549813)) (node (node (lf 105014166282391) (lf 16912769148) (lf 105014166282391) (lf 105014166282391)) (lf 1441187619047604256) (lf 1153045214430625952) (lf 141304358887615))) (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (node (lf 1925295) (lf 117661166649416) (lf 1925295) (lf 1925295)) (lf 13758931085) (lf 1941739)) (node (node (lf 927837190414786694) (lf 3482023) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 12544308438262308438036) (lf 8892402629997261095088)) (node (node (lf 1319049) (lf 10603487262) (lf 1319049) (lf 1319049)) (lf 139100906021045) (lf 69825498701915) (lf 16712130775)) (node (node (lf 10805829789) (lf 16644374648) (lf 10805829789) (lf 10805829789)) (lf 55530505183301) (lf 9003074085041039229124) (lf 141304224751841))) (node (node (node (lf 4765048839) (lf 3227975) (lf 4765048839) (lf 4765048839)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 13893165199) (lf 132507057823949)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 794711) (lf 111830139851395718072385586)) (node (node (lf 981886983952629915) (lf 138549069316126) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356211759) (lf 123710025162911) (lf 8389615675)) (node (node (lf 303139) (lf 138550545711156) (lf 303139) (lf 303139)) (lf 127007486189767) (lf 131407143297191) (lf 3293443))) (node (node (node (lf 110512261111943) (lf 3277149) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 98965710602256) (lf 99516339626131) (lf 99516339626131)) (lf 1482921) (lf 14832853203) (lf 9224480056518695862450)) (node (node (lf 8117288054694580748428) (lf 14362001443) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015642808479) (lf 6510321697) (lf 141304224522429)) (node (node (lf 6641602578041397330052) (lf 12885450816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1044949476249747652) (lf 66527500738633) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 15435874371) (lf 11342749833) (lf 11342749833)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 918828892453732493) (lf 3309929) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849681) (lf 139654889193596) (lf 132503030849681) (lf 132503030849681)) (lf 745555) (lf 13577312605488510992432)) (node (node (lf 118208171532435) (lf 10469531676) (lf 118208171532435) (lf 118208171532435)) (lf 68723570860061) (lf 139103322218715) (lf 8523817079)) (node (node (lf 8191210140627843104918) (lf 12215189558) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248559293) (lf 8634112179769926238370) (lf 9445881521099197104318))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 13422649416) (lf 3288703013) (lf 3288703013)) (lf 1695823) (lf 1941613)) (node (node (lf 82209907429036952849072140) (lf 3424627) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12148170899) (lf 5839052823) (lf 974965)) (node (node (lf 32437673631771) (lf 100066161770526) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 69825498701855) (lf 17114783927)) (node (node (lf 15100813471) (lf 105565196386356) (lf 15100813471) (lf 15100813471)) (lf 125907840344261) (lf 9003074083391570215076) (lf 141304224555201))) (node (node (node (lf 13355786375) (lf 3260747) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488437388) (lf 126458870415456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1712209) (lf 139104127590605)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 11437512780695877238806) (lf 8120967255) (lf 2007251)) (node (node (lf 51129505521685) (lf 12080021539) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956079) (lf 140202699612375) (lf 16980599003)) (node (node (lf 1351843) (lf 13087719478) (lf 1351843) (lf 1351843)) (lf 127007083520135) (lf 9076843046387410583718) (lf 3416479))) (node (node (node (lf 11342520453) (lf 3375457) (lf 11342520453) (lf 11342520453)) (node (lf 11745419407) (lf 136354877866086) (lf 11745419407) (lf 11745419407)) (lf 123709085573265) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 109960827043856) (lf 99516339626117) (lf 99516339626117)) (lf 2039977) (lf 14967070875) (lf 991349)) (node (node (lf 8117414157133615890572) (lf 15301640227) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7084410014100092207262) (lf 141302345490641) (lf 9445872513900345000124)) (node (node (lf 10846928735012479320070) (lf 123158187999296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1044949476249731208) (lf 132506789404901) (lf 3490079)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 385069) (lf 16107044931) (lf 385069) (lf 385069)) (lf 5167947789) (lf 9150666052579048063144)) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 14698569875) (lf 141303419363565)) (node (node (lf 118209782145159) (lf 123155772080156) (lf 118209782145159) (lf 118209782145159)) (lf 35738221912093) (lf 123709890863261) (lf 8523800679)) (node (node (lf 1318945) (lf 13423149128) (lf 1318945) (lf 1318945)) (lf 680003) (lf 107598678076773038304280644) (lf 141304359002353))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 7449731143) (lf 68727060930637)) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 122609976533143) (lf 974931)) (node (node (lf 120407194837147) (lf 109961766567966) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401697964) (lf 69825364418591) (lf 2039929)) (node (node (lf 12953329821) (lf 117659824472116) (lf 12953329821) (lf 12953329821)) (lf 1026932878649893058) (lf 61029942616103) (lf 9482770506746634698944))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 53331750395977) (lf 9298226494919463764140)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 991305) (lf 2023635)) (node (node (lf 103914654638235) (lf 12885426211) (lf 103914654638235) (lf 103914654638235)) (lf 69823216672815) (lf 140202699579551) (lf 2072701)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 127008023044231) (lf 62129454243941) (lf 3383707))) (node (node (node (lf 13490069641) (lf 3375461) (lf 13490069641) (lf 13490069641)) (node (lf 16040452239) (lf 16108052592) (lf 16040452239) (lf 16040452239)) (lf 114912724066449) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 126453501706256) (lf 47832446984211) (lf 47832446984211)) (lf 4228341787) (lf 1810525) (lf 8389566517)) (node (node (lf 34636831121431) (lf 1925155) (lf 34636831121431) (lf 34636831121431)) (lf 9371810785588483047582) (lf 123709890896033) (lf 2089087)) (node (node (lf 127005338443943) (lf 15772155968) (lf 127005338443943) (lf 127005338443943)) (lf 12175328519692063703106) (lf 136905372803303) (lf 3260709)))) (node (node (node (node (lf 873787397950718084) (lf 3359031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1532077) (lf 16912449603) (lf 1532077) (lf 1532077)) (lf 15906513101) (lf 893035)) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320592) (lf 761925) (lf 132507057856721)) (node (node (lf 10805764233) (lf 131951865233436) (lf 10805764233) (lf 10805764233)) (lf 68723570810909) (lf 1135030266232520860) (lf 7986798647)) (node (node (lf 53330676293663) (lf 15436415078) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 130307766132963) (lf 141304358904033))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 12685025453) (lf 126458199326806) (lf 12685025453) (lf 12685025453)) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 11363716796102272647188) (lf 1108007568553951382) (lf 1007667)) (node (node (lf 120407194820755) (lf 126454441230366) (lf 120407194820755) (lf 120407194820755)) (lf 1564735) (lf 140202833862875) (lf 1153058410315284712)) (node (node (lf 15100813457) (lf 12080472116) (lf 15100813457) (lf 15100813457)) (lf 1630279) (lf 108203214755541699262988326) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 3490135) (lf 92918464454791) (lf 92918464454791)) (node (lf 4228243471) (lf 15772450916) (lf 4228243471) (lf 4228243471)) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 3556941829) (lf 86871082516496) (lf 3556941829) (lf 3556941829)) (lf 1499305) (lf 8255168603) (lf 2056371)) (node (node (lf 121506572230805) (lf 1335363) (lf 121506572230805) (lf 121506572230805)) (lf 140200686117051) (lf 1843297) (lf 14020088513050138345532)) (node (node (lf 125905692598437) (lf 131953610063926) (lf 125905692598437) (lf 125905692598437)) (lf 1646665) (lf 62129454243913) (lf 3490067))) (node (node (node (lf 24740957921293) (lf 3506533) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446959) (lf 16913358972) (lf 62126769446959) (lf 62126769446959)) (lf 132506252353737) (lf 8855513644349823500462)) (node (node (lf 10256777031044682629126) (lf 138548129792016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16845873339) (lf 6510321741) (lf 16980582645)) (node (node (lf 86440483642843358226989070) (lf 16107462768) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 11806208975238779502624) (lf 1013431976714698912) (lf 14093884496544365527102)) (node (node (lf 127005875298439) (lf 139650862661696) (lf 127005875298439) (lf 127005875298439)) (lf 1925325) (lf 136904835915945) (lf 3309863))))) (node (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 15033172035) (lf 11342766217) (lf 11342766217)) (lf 1925339) (lf 136904835899593)) (node (node (lf 112710479093893) (lf 3457383) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318524493969) (lf 139654083887216) (lf 97318524493969) (lf 97318524493969)) (lf 8855446076609906966672) (lf 62129856913457)) (node (node (lf 14429708439) (lf 98966515908636) (lf 14429708439) (lf 14429708439)) (lf 35738222026805) (lf 8389369885) (lf 16443547829)) (node (node (lf 87421577519247) (lf 17046683683) (lf 87421577519247) (lf 87421577519247)) (lf 1441187618913386528) (lf 1859683) (lf 9445881521099734106334))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 1532067) (lf 123158724870216) (lf 1532067) (lf 1532067)) (lf 15906611405) (lf 1958123)) (node (node (lf 927837191354318991) (lf 3539313) (lf 927837191354318991) (lf 927837191354318991)) (lf 3959873587) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 87970997764232) (lf 10940039198) (lf 87970997764232) (lf 87970997764232)) (lf 139100906021021) (lf 53332690034719) (lf 16712130743)) (node (node (lf 88521357631633) (lf 16912810108) (lf 88521357631633) (lf 88521357631633)) (lf 6778593349) (lf 9003074085041039229092) (lf 141304224751809))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 12684992653) (lf 138552827412566) (lf 12684992653) (lf 12684992653)) (lf 16040845519) (lf 139104396091597)) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 712777) (lf 2023669)) (node (node (lf 981886983818403986) (lf 139648580960286) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356211743) (lf 140202833862863) (lf 8523833435)) (node (node (lf 319523) (lf 139650057355316) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 9731907717) (lf 3293533) (lf 9731907717) (lf 9731907717)) (node (lf 11879702671) (lf 15435915366) (lf 11879702671) (lf 11879702671)) (lf 132505178595529) (lf 69826438094895)) (node (node (lf 10537312389) (lf 100065222246416) (lf 10537312389) (lf 10537312389)) (lf 2039989) (lf 16846135515) (lf 2007157)) (node (node (lf 8117414157133615939732) (lf 14362632278) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551833775) (lf 12986944728738600452128) (lf 139104127525053)) (node (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (lf 936859236700815496) (lf 66528037642313) (lf 3326235)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 11879653513) (lf 15436636262) (lf 11879653513) (lf 11879653513)) (lf 7315529805) (lf 132506789159081)) (node (node (lf 918828892453707908) (lf 3342697) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 679955) (lf 13577312605488510795824)) (node (node (lf 118209782145171) (lf 13087506460) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977645) (lf 123709890977949) (lf 8121147495)) (node (node (lf 8191210140627843104910) (lf 12886278208) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1597507) (lf 1876069) (lf 9445881518900173848766))) (node (node (node (lf 10000375941) (lf 3277117) (lf 10000375941) (lf 10000375941)) (node (lf 4094042157) (lf 15772221512) (lf 4094042157) (lf 4094042157)) (lf 6376005711) (lf 68727060930661)) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550856883) (lf 103367511432038389123694614) (lf 1007733)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 139100905971869) (lf 69825364451415) (lf 16577781975)) (node (node (lf 123705863954577) (lf 12080144436) (lf 123705863954577) (lf 123705863954577)) (lf 112713432342661) (lf 9003074085041038983332) (lf 141303956250849))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 15033262176) (lf 1433647) (lf 1433647)) (lf 62127843434569) (lf 139104127590573)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 11437512784544503480342) (lf 8120885321) (lf 2007219)) (node (node (lf 85837127663781805736280084) (lf 12080930868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956063) (lf 122610245099679) (lf 16980598971)) (node (node (lf 1368227) (lf 109963377180726) (lf 1368227) (lf 1368227)) (lf 127008023109831) (lf 9076870068535266164902) (lf 3449251))) (node (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 16040452263) (lf 138553901154406) (lf 16040452263) (lf 16040452263)) (lf 132505178595473) (lf 140203907735759)) (node (node (lf 810733704834072708) (lf 117657408552976) (lf 810733704834072708) (lf 810733704834072708)) (lf 1116998272919437480) (lf 14698569883) (lf 8121131061)) (node (node (lf 1302559) (lf 15302156388) (lf 1302559) (lf 1302559)) (lf 9371810785588751548590) (lf 123710025113761) (lf 9445872513899808129212)) (node (node (lf 10847144907794593103878) (lf 125357211287616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 647245) (lf 136904835916005) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318609442) (lf 16107724912) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 96216999387271) (lf 3211631) (lf 96216999387271) (lf 96216999387271)) (lf 132503030800529) (lf 981902380672499858) (lf 132507192107217)) (node (node (lf 7896026205551422750854) (lf 125354795368476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311917) (lf 139103322218653) (lf 8523800663)) (node (node (lf 18144022470673) (lf 14362673238) (lf 18144022470673) (lf 18144022470673)) (lf 811075) (lf 107598678076773038304280612) (lf 141304359002337))) (node (node (node (lf 13221666949) (lf 3408193) (lf 13221666949) (lf 13221666949)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 135804116066455) (lf 974899)) (node (node (lf 102814874558611) (lf 117658348077086) (lf 102814874558611) (lf 102814874558611)) (lf 9298023808194401697948) (lf 69825364353055) (lf 1693419988264583272)) (node (node (lf 15100813469) (lf 123157382692916) (lf 15100813469) (lf 15100813469)) (lf 918844288368394372) (lf 61029808365607) (lf 9482770504547611443392))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 4228243495) (lf 138553498501216) (lf 4228243495) (lf 4228243495)) (lf 62127843418185) (lf 1957999)) (node (node (lf 3556941843) (lf 3473791) (lf 3556941843) (lf 3556941843)) (lf 1499317) (lf 1549304248956272712) (lf 2023603)) (node (node (lf 121506840682651) (lf 12886237248) (lf 121506840682651) (lf 121506840682651)) (lf 69823216672799) (lf 140202699514015) (lf 14020088513050675347548)) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (lf 7896134315035445444742) (lf 66527500755045) (lf 3293453))) (node (node (node (lf 110512261177481) (lf 3391845) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 16643981419) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 30238650327047) (lf 15771762704) (lf 30238650327047) (lf 30238650327047)) (lf 94905178124558541550665754) (lf 6510321755) (lf 958565)) (node (node (lf 52229017165847) (lf 1335403) (lf 52229017165847) (lf 52229017165847)) (lf 1581121) (lf 141302345474209) (lf 14093884496544902529118)) (node (node (lf 127005875314855) (lf 131954281152576) (lf 127005875314855) (lf 127005875314855)) (lf 1695949) (lf 132506789404873) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3408183) (lf 1089541) (lf 1089541)) (node (lf 1925293) (lf 16913031292) (lf 1925293) (lf 1925293)) (lf 14027432077) (lf 909419)) (node (node (lf 96217938911367) (lf 3408241) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 761877) (lf 141303419117745)) (node (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (lf 68723570745373) (lf 1135028616763637916) (lf 7986667575)) (node (node (lf 35736342732817) (lf 1376363) (lf 35736342732817) (lf 35736342732817)) (lf 1859779) (lf 130307497681093) (lf 141304358904001))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 15906250925) (lf 14362173526) (lf 15906250925) (lf 15906250925)) (lf 14027448463) (lf 110016824881924623630434348)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (lf 11363716799950764670996) (lf 1108003719927611542) (lf 811091)) (node (node (lf 120409073868947) (lf 15771877406) (lf 120409073868947) (lf 120409073868947)) (lf 35738356244535) (lf 123710025195679) (lf 2056315)) (node (node (lf 15101075617) (lf 15772057652) (lf 15101075617) (lf 15101075617)) (lf 56630687948871) (lf 108203214782563847118569510) (lf 3227907))) (node (node (node (lf 110510650499207) (lf 3539287) (lf 110510650499207) (lf 110510650499207)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 62127843385361) (lf 69826572574799)) (node (node (lf 10182836931262867980292) (lf 9663963152) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711606441) (lf 6376087579) (lf 1859795)) (node (node (lf 103914386186381) (lf 1597603) (lf 103914386186381) (lf 103914386186381)) (lf 140200686117039) (lf 6510338141) (lf 114852565098911132447113276)) (node (node (lf 125906229469349) (lf 136351656640566) (lf 125906229469349) (lf 125906229469349)) (lf 114912455614661) (lf 66527500755017) (lf 3178773))) (node (node (node (lf 42333143965709) (lf 3539301) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446957) (lf 17046683755) (lf 62126769446957) (lf 62126769446957)) (lf 123709085524113) (lf 9372026984762365821102)) (node (node (lf 10671546515) (lf 86871887822876) (lf 10671546515) (lf 10671546515)) (lf 12819325083) (lf 8389402717) (lf 16712114405)) (node (node (lf 86441664369572614550798358) (lf 16643981347) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1441187619047702576) (lf 1153045214564941984) (lf 14093884494345342271550)) (node (node (lf 6715398561535624495238) (lf 13422362691) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1695939) (lf 128108608430249) (lf 3162411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a3e0cc83470701 0x2a464eb85db13b9 0x2a4e26984c91471 0xd5c54ac7410ef5) (w 0xd7c1144a978e32 0x1aec3bd435d86ba 0x231443b435f8d6a 0x22a43bc89f0d6b)) (q (w 0x1b243b74a99884a 0x154425c476f8ee6 0x234440e47738e56 0x2a7646288c29537) (w 0x2a7e212842102d5 0x16a62d486cb0b5d 0x1eec3de87f103b5 0x9d405245af8012))) (q (q (w 0x1ef632c87788f77 0x2a8636a86db0f0d 0x54e0a980c50281 0x5940b682fb0291) (w 0x2a9635e82ca9547 0x23544128aa78ef6 0x216c42e87cf0fa2 0x216e15082ca8f9f)) (q (w 0x1d2c3b44aa981f2 0x2ab639584bc9557 0x23444674aaf820e 0x72559c8c11563) (w 0x130255ac0ff0206 0xf0c25dc4bb0daa 0x2a7444f4ab78a82 0x263a55cc68b0eae)))) (q (q (q (w 0x2aaa55dc9f905da 0x1da2555c6fd0f26 0xb8c4c74abd8da2 0x16242dc4abf85ca) (w 0x233c46888b09583 0x2b16176898a9587 0x231441b4ac79386 0x2b2e1758aba9593)) (q (w 0x2692566c8bf1091 0x2aee55d8acb05d2 0x1db2565c47d0af5 0x22a43624acf8e96) (w 0x1bf439e47d58faa 0x2b463d0857e9153 0x2b4e17282e71349 0x205256ac7930e79))) (q (q (w 0x176c3484815916e 0x2b661e5805895af 0x204256dc89d0d21 0x231442a4add9536) (w 0x27a430489ee90ab 0x190c2d24adf931e 0x2b8e1e485cc95c3 0x204a437c87110dd)) (q (w 0x2b9e1be8ae59592 0x2ba646c886f0acd 0x1dda575c3c9097d 0x22dc42b4aed8e82) (w 0x2bbe2a284bc90af 0x2b1a578c7410ef1 0x1d2c3b54ad395a6 0x15541e584c095e7))))) (q (q (q (q (w 0xf2c25d44c18e56 0x2bde1a4877a95eb 0x20d257cc54315e9 0x1e5c5674afb91a2) (w 0x2bfe2eb8a4a95fb 0x20d2580c6ed0949 0xbb44824b039536 0x9641644b05923e)) (q (w 0x6940c5425984ba 0x2c1e23e858484bb 0xada584c2a10579 0x292215bc2bf0d62) (w 0x227215fc7210e4a 0x2c364408b0b91a2 0x1f8a587c6430edd 0x1f443f447c78f8e))) (q (q (w 0x26b4174898a8fa3 0x2b5a3f4cabf0fc7 0x21ac4274abf8cb2 0x2c4610b83f5100e) (w 0x2022589c3cb0039 0x1292404c2170f96 0x1b3425f435f86be 0x204c46288b2962b)) (q (w 0xcbc382876c962f 0x2c6e38b8a8a9633 0x2aba58ec2e9132d 0xb944da4aaf8aaa) (w 0x6940934b1f932e 0x2c8e0d289289643 0x2c964c582dd1355 0x2c9417282d71319)))) (q (q (q (w 0xfa420c83ea85af 0x2c9e4628812964b 0x286e4c08a1b0039 0x27664cf82dd13b1) (w 0x2ca616e82ed13bd 0x1dba595c2e11319 0x2cbe28c8b2d8c8e 0x2cc64ca82ed1465)) (q (w 0x2cce42c88711031 0x233a1b0c3610451 0x21c442c4afb95f6 0x2cd60df89ac90b3) (w 0xe6c5894b37936e 0x28e40df89ea9627 0x12ec2b783ea9673 0x6dc0da89ec9677))) (q (q (w 0x2cfe2b8876c967b 0x2d060db81a51271 0x20e45a1c8b71169 0xe145a3c737168b) (w 0x2d2e29d8af49693 0x22025a6c5450975 0xbb44d4488191a2 0x2d463a3877a969f)) (q (w 0x13ca5a9c6430d41 0x144c3b64b558e9a 0x2d66289857a96af 0x201c10b4b5b88ee) (w 0x2d760708126900f 0x2d7e0d6854b0b05 0x2d864cc82ed14a9 0x2cea467cb0b119d)))))) (q (q (q (q (q (w 0x15fa585c3c90bfe 0x145c58c4b3b89d2 0x2d8e22186809633 0x110427184210811) (w 0x1da25b2c5830b0a 0x4e427946cf8d9e 0x1f3440f4495892a 0x2c2415088130596)) (q (w 0x725b3c7130dde 0x404499c9271266 0x24da5b4c1070212 0x2da44b38a05156a) (w 0xf3c1e28a24956b 0x2db6581838096d7 0x231a5b7c815118d 0x2dbc3ad4b71916e))) (q (q (w 0x2dd6317876096e7 0x265a5bbc075024d 0x2dee1e48b7985da 0x2df613c8195070d) (w 0x23025bfcab30eb1 0x15943ad4b819536 0x234441a88c10702 0xd2438c82c9103a)) (q (w 0x2e0416445658e82 0x1d041a487190eb6 0x2e0e1a482c8903b 0x1c641a48b6d0591) (w 0x1cd42688b30970b 0x2e1e26889949663 0xe04564cac91185 0x13145bd8b309713)))) (q (q (q (w 0x12bc3e9885e9663 0x1bd42b2485f904e 0x2dcc15c45658626 0xfd4566889696f7) (w 0xd3c1c24b8b8cd2 0x1d2c3c34b8d833a 0x235445b8820971f 0x2e463bd82c91043)) (q (w 0x2440188af0f7d 0x16ac12286529727 0xcb41144b958b4a 0x230c3ad4b97864a) (w 0xa8415c4b998f9a 0x2e7635c85969737 0x2e7e09a851109e5 0x169a5d0c64d0b49))) (q (q (w 0x1d3c3724ba38c9a 0xa841644ba58562 0x8a25d4c719174f 0xdba5d5c3270662) (w 0x2eb60c8818b05fe 0x1b923e4c7cb0f91 0x21c442e42af855e 0x21763a087568f97)) (q (w 0x1b925d4c3491751 0x1d043ad4baf8e9a 0x2ece460875a9763 0xaec5dacae50701) (w 0x10e43258408976f 0x2ee61cd86a90d46 0x8fe354823f0d41 0x2eee3c486c90e79))))) (q (q (q (q (w 0x1952554c71f1551 0x8a25dec6a1047e 0x2b243ac4bbf8ea6 0x2f0e31b87589783) (w 0x231a5e2c6850eb1 0x1efc004485790ae 0x1bfc2d247bf8f82 0x104e20987568f83)) (q (w 0xb24413c7d3104d 0x2f260fa8228978f 0x85a40dc7d31035 0x200c10b4b939726) (w 0x2f2e36082c89007 0x2f364ca81f7139d 0xfd25e7c6b90b29 0x2b243b0484b9096))) (q (q (w 0x228e45288a297a3 0x8a40ff874f055d 0x1aa411f8263040a 0x124c5d242af839e) (w 0x1a4c3e988a6974b 0x1c645c147d3907e 0x2f4e06682b29707 0x2f5622e846111d9)) (q (w 0x1dea5ebc64f0b4d 0x20dc1c34bd98d7a 0x2efe3158bbe97b7 0xb1a5eec74b0f11) (w 0x1e42163c2cf0d6e 0x2db45d342cf86d2 0x3c429184bc96db 0xaec35e875a97bf)))) (q (q (q (w 0x1f3440988c317c3 0x204e317899a8f9b 0x1bd4465881917c1 0x232e39a8ad29187) (w 0x59a5f1c0670165 0xbb44d34be5826a 0x2fa61a38ba697cf 0x1d5a5f5cbb50571)) (q (w 0xc043724bed8c5e 0xc6c3ac4bef8606 0x2b344344bf18c6e 0x20c5f14acd87ea) (w 0x2fce17d833497c7 0x62a5fac26d0149 0x1bc45ba4bf78266 0xcdc10e833a96eb))) (q (q (w 0x1ddc467868c866f 0xb8417681fe8677 0x73c5a78bbb04d6 0x2b7415d4bbb80ae) (w 0xe1458182c695bb 0x170c2e28bba97f3 0x15142be45c38e46 0x2fee21c857c9777)) (q (w 0x2cc45fec73516c1 0x170e2e18b4f0f36 0x289a5ffc1950701 0xd3c3bd4c01898e) (w 0x10743514c038a6a 0x9b40544c058d52 0x16e435c8780980f 0x26e04d80b88f03))))))) (q (q (q (q (q (q (w 0x2c42604c6590eed 0x1a42097c12d025e 0x11f430a4c0b919e 0x2352606c3e707d2) (w 0x8741b94c0f916e 0x162c2e643738432 0x21e2608c7230bde 0x150425c487996e2)) (q (w 0x124429d84b89827 0x43c24984be982b 0x152c3c54c178e66 0x306e30383ea9833) (w 0x2c4260ec4430cfd 0x2a5a60fc6630cca 0x21dc3464c218a6a 0x308e35c85b890ef))) (q (q (w 0x309628984710b09 0x215e25288570ebd 0x221a607cc0f1109 0x309e2de8887914a) (w 0x160a614c5450b05 0x1612615c46b0a82 0x15fa616c4770a2a 0x1d62617c53b0a1e)) (q (w 0x2ccc2524c318c5e 0x21ee452887a9867 0x1d6c45acb711169 0x30d632b85c696e3) (w 0x9ac169805303fd 0x30de321876a85a7 0x1e2261cc04d0b99 0x10742c24c3b8db2)))) (q (q (q (w 0x30fe214808e987b 0x4ba3e4c7c90011 0x65c0a7815100fa 0x4be29d84ba80fb) (w 0x2902620c5430975 0x1c5c6014c438992 0xd861b38360988b 0x1dfa1b3c5070eb5)) (q (w 0x311e32c838315f6 0xfaa624c5890b75 0x150c5564c4b879a 0x340058116989b) (w 0x313e32c868c822f 0x314619e86570f21 0xe0a41fc841107d 0x117c3494c53869e))) (q (q (w 0x315e24180ba98ab 0xfaa62cc5890b79 0x221262dc47d0bee 0xc8c1144885916e) (w 0xef461a43238652 0x30d62c585c68653 0x1fba62ec3a107c9 0x2dfc54a47ef9082)) (q (w 0x2c6e3888b1a96ff 0x300a62fc3cd18b5 0x19c45df4c038e82 0x1e2a630c78f0f16) (w 0x1cfc1658c63867a 0x1b642d64c658d7a 0x1e34368878e98cf 0x1e3e22487ba8f1b))))) (q (q (q (q (w 0x301a3ddc0331531 0x13c5fa4a99809e 0xb4e0e782d297eb 0x1a02159c1d10565) (w 0x189c33d46818c4e 0xf6e1cd83da8cf7 0xf6233ec6270cf9 0xe7c2c643d98736)) (q (w 0xf5e1cd83d68b1b 0x125a1dac3990769 0xe641dd4497873a 0xede1cc83b68777) (w 0x7fa1dcc3990771 0x73c10141ff839e 0x8060e782008407 0x194233fc6270cfd))) (q (q (w 0x189432946518c4a 0x195631286548ca7 0x2d8a0f2c1cd03c9 0xc045e94b638c4e) (w 0x301e3138c1c97a7 0x18fa320c61d0c81 0x187431e463f8c3a 0x7b60e381ec8c7b)) (q (w 0xf020f7c1c703dd 0x187c33443c18726 0x76e0e281da8cd3 0x1302584c6ef1611) (w 0x1c0c5d144c18222 0x2f5e3818bd69747 0x1ef25f1c1b317c5 0x1c343bd4c1d8e2a)))) (q (q (q (w 0x2bde38c8af698d3 0x1f3a38bc7171805 0xe645b247cf8e32 0x2ee610f8bb896cb) (w 0x1e025c8c7191721 0x1c5462347818e2a 0x307e30f8c1e9807 0x16ba623c6b318c9)) (q (w 0x1f1400445af838a 0x263e180088f8b 0x30a3e1c7db0185 0x1ffc10b40c38fba) (w 0x1f7640082168fb7 0x98210bc805042d 0x20a417b42619016 0x200641582f68fff))) (q (q (w 0xfd217bc82d05ed 0x21341fa48059092 0x20a642783f49017 0x13821fac85107e9) (w 0x22ac36244e190c6 0x1b1645686c49057 0x1ffa3f5c8d10fd5 0x23143e147ff91a2)) (q (w 0x200646288008f87 0x20aa270c8c509c1 0x22943ec482b918a 0x98645282608fb3) (w 0x1fb2362c8b70d89 0x21c406147ed90e2 0xbde42082f68187 0x1f723edc8bd0fb5)))))) (q (q (q (q (q (w 0x22fc40247dd917e 0x1fce45787f2900b 0x21123fdc8af0ff5 0x22bc430482d915e) (w 0x1fd644c87f49083 0x22422c8991115 0x226410b40099132 0x202e44c880a842f)) (q (w 0x211a3ebc86b0fad 0x21ac433484790d6 0x1f1643587c49093 0x1f9a414c86b1051) (w 0xffc00e47e79066 0xe761ce801c87ff 0x721ccc3990039 0xe3c00e483392b6))) (q (q (w 0xe6e1cd801c871f 0x721cfc39f0039 0x101400e43f987f2 0x21364c9801c880b) (w 0x72427ca010039 0x287c00e485193ce 0x218e511801c90c3 0x72433ca170039)) (q (w 0x273400e486b940a 0x222e507801c90e3 0x7244cca090039 0x23ac00e48a59362) (w 0x76487801c9157 0x102200dc01b0811 0x4420448ad92be 0x5e00b84088023)))) (q (q (q (w 0x1632204c9791159 0x7445e9458d83a6 0x70e0e1883283a3 0xe7a1c7c95d071d) (w 0x252c426439f83a6 0x21364b1884e9067 0x2182427c95710a1 0x26244314851930a)) (q (w 0x218e4be886690c3 0x21c2433c96710d5 0x25cc445486b92a6 0x222e4b5889890e3) (w 0x22aa44cc94f1149 0x240c00e48a591c2 0x22ae5a38386803b 0x317a456c34f1691))) (q (q (w 0xc4c49048af80c6 0xa8c5c948b78622 0x6c50d42a5854a 0x22f653c8011002e) (w 0x180c23e83b107d9 0xe1c3e68836917f 0x36c37d83110a0e 0xd1c07c82ca918b)) (q (w 0x23863788c3091a3 0x23ae0fb87310b99 0x1aac3a782910665 0x1c0c321876f0ed2) (w 0x9243b6490f8c0a 0x2c5c15d49538ca2 0xe024adc2a10e6e 0xd3c4afc737168a))))) (q (q (q (q (w 0xa043178c549327 0x11f430783ea9363 0x1e2c139836c939b 0x26ea4f3c74b171e) (w 0x278a500c9c10cb2 0x2d22502c34f068e 0x2d1c5474a098502 0x27042f089b8941f)) (q (w 0x28dc2f28a64942f 0x24ec2f28934943f 0x17842f38a289447 0x27542f289ce962f) (w 0x175c2f08a6a968b 0xc4c18c8906968f 0x254e4a987689693 0x151c5c9c46b0af5))) (q (q (w 0x24d41a389ce97a7 0x1bac37789b89863 0x26cc2f289b898ab 0x298c2f28a3498bf) (w 0xa8456e8aa898cb 0x1de2635c34715bb 0x113405d4c6d8cae 0x31c63a5878a98df)) (q (w 0x1a2a5a8c52516a1 0x1b6c25f4c738c62 0x153c2488b9e98eb 0x4340684b9f8e9a) (w 0x4cc1568c778926 0x224c32040e581ca 0xaa41654c799052 0x31f63958c7098f7)))) (q (q (q (w 0x194263fc62d15e5 0x153445e4c81884e 0x32163a7876c9907 0xc861908217105d) (w 0x12e2417c425011d 0x14b43bf4c878aaa 0x3c45534c8986ae 0x1c6425c84bf0a46)) (q (w 0x3236213876c9917 0x22f2647c3c30ee5 0x213a648c5530a9e 0x324e00880170036) (w 0x2ea64ac6bd0591 0x16e264bc08300d6 0x326e2c48c998cb2 0x1ac00884690175))) (q (q (w 0xd4c3bd4c9d8106 0x72c2cb896c993f 0x44457a4ca1838a 0x209c5588aa69947) (w 0x1652436c87310da 0x282c50e88738c5e 0x29ea553c391072e 0x29ee30e86230eb2)) (q (w 0x12ea652c74111c1 0x1d143ad4ca78aa6 0x32ae39587909953 0x32b608681111435) (w 0x32be12982550ef1 0x32ba658c113097d 0x32561298251192a 0x32ce39783c90971)))))))) (q (q (q (q (q (q (q (w 0x31f265ac795171d 0x1d2c3c84cb78f2a 0x32ee1848ca89973 0x3122021c0430b79) (w 0x22e265ec25504a2 0x1040214cbf90f6 0x330633586a88087 0x1dda661c5890b29)) (q (w 0x31a2662c6230c3e 0x171a663c3430e92 0x19ac2fb8cc98792 0x1c3c2c480429997) (w 0x31663878c58999b 0x333e31d822f0eb1 0x1d62668c3430701 0xe41cc4cd3979e))) (q (q (w 0xc241a0838099ab 0x18ec5ce8cce8683 0x31263878c48973b 0x333e395866b0b9d) (w 0x12ea66ac1cd19a9 0x44c16a4cd781e2 0x336e29184ba99b3 0x336a649c9f51925)) (q (w 0xd2c1c24cdd877a 0x337e3a487788697 0x22e2670c66f171d 0x6c1cd4ce3910e) (w 0x20a4449863c99cb 0x226e44d86689127 0x3342673c82d1095 0x5c4334cd18612)))) (q (q (q (w 0x33a6520801b0022 0x1dec3be87150cd1 0x130c36f85c699d7 0x33b62fb83c90cd6) (w 0x171c16986d90f21 0x1cbc3358ccf19da 0x1d246754ccf8792 0x201458888970686)) (q (w 0x1dfc359877c99d7 0x1dfe1c28afb0efb 0x33b628c85111179 0x1df2677c74f0ee1) (w 0x324425d4c0f981e 0x1af457b4cad995a 0x33c654d8ab10596 0xd763cf835d18c1))) (q (q (w 0x333a679cab10ef5 0x1d3445e4ccf8bee 0x33de43c859499eb 0x17dc67cc3c907d5) (w 0x119c23988bc99f7 0x2e265c48bb099fb 0x209c4444cff8692 0x2f065e083809a03)) (q (w 0x340e29485251051 0x149629485251095 0x1df2682c7190ef1 0x195c3be4d0791b6) (w 0x342e3c98af29a13 0x343626186df0b99 0x33961e183cb19c9 0x29d400d801710c5))))) (q (q (q (q (w 0x20d454d82ca9a1f 0x33c638c8cf09a23 0xfb2436c71910d9 0x345623a8d13875e) (w 0xc5c31b8bd1070d 0x345e1e484ba97a3 0x346659283bb07d1 0x7fa678c34919e1)) (q (w 0x7fe2e685c704de 0x121a035c06b1a29 0xfaa68ac3eb164a 0x163268acd150876) (w 0xb41f2458d8c52 0xeec1f2402d87d6 0x3476139867c9a37 0x342a63ecc7d171e))) (q (q (w 0x45425d4c8d991a 0x124c1ce4d1f8796 0x348e1dd83e69a43 0x1dfa692c66f1779) (w 0x1cf2693c52d069e 0x19fa694c7210f32 0x9ec1a54d2b887a 0x32f665e83848697)) (q (w 0xf02696c3470595 0x7a416443c1808a 0xb32697c71d068a 0x153425c4d3183d6) (w 0x19ac2fb85c69a67 0x332e3958cca9a6b 0x1dd42e385c30b91 0xc4c3ac45c38e42)))) (q (q (q (w 0x34e622183d89a6f 0x12d41eb45c18b82 0x147269dc0550882 0x265228ec52107f6) (w 0x11942c14521898e 0x2ae269fc5491a7b 0x2926a0c6590e82 0x350e0c6818b04e2)) (q (w 0x234a6a2c4010a7e 0x1d0419d4d479056 0xdd219dc7150cb2 0x266a1b8c3710446) (w 0x18c41943758c0e 0x352e26489969a93 0x31a26a6c72d17b9 0x15ac59f4d4f8a46))) (q (q (w 0x35463d48768967f 0x265a6a9c4d51349 0x190c3b44d55898e 0x356626a89949aaf) (w 0x1afc42b4d5b934a 0x216425246bf8d72 0x1d7c2ca86bb10fa 0x1e1a35fc6f10d7e)) (q (w 0x1341ec45c18b82 0x215e0838aee8ebf 0x1aaa43ec04b1871 0x36c4824aef8c8a) (w 0x18bc67b87609873 0x263267bc6f90626 0x42c25e4d5d8216 0x266c2f089a29abf)))))) (q (q (q (q (q (w 0x1d045cc88d29ac3 0x358e26989989733 0x15c13785c50401 0x359626289968b8b) (w 0x1a4a6b3c4d31349 0x18c1ce4d6988c2 0x12f422083d89ad7 0x35b63928493097e)) (q (w 0x14b46b7c6590ef9 0x177c4ce4d71869e 0x13344d24d73932a 0x26742ed89a2899b) (w 0x38407388329aeb 0x2cc659885c69aef 0x1f026bcc58b0b4d 0x2cc26bdc5ef0b16))) (q (q (w 0x35f639185ef0b16 0x21ca604c7151811 0x146a439c5890de2 0x233c345451b87ee) (w 0x35fe23e86aa919f 0x36062c485d50b2d 0x28726c1c47d0b05 0x1e843d68a210e82)) (q (w 0x2a6c4584d858afe 0x362617689909b0f 0x362e48681351261 0xdfc5e2cbc50ef1) (w 0x1f5441b88d31182 0xe5415083131056 0x36361a48741072e 0x26426c7c1ad0afd)))) (q (q (q (w 0x32cc5064d9185d2 0x1f5445887370bb6 0x280c17189af0542 0xe5426a84c913fe) (w 0x28743748713072e 0x36143d887ad142a 0x134c50381bf0afe 0x286427484ed09de)) (q (w 0x1652171c9cb1b12 0x13544ff4cbf997e 0x1ea42bd847d1b0b 0x365627484ed1b27) (w 0x178465fccbf0e6d 0x365e1cb83910dd6 0x7844d780eb0585 0x4fc486838f0622))) (q (q (w 0xb0a09fc3010276 0x26bc06280cd03be 0x3360a583110282 0xc0604180e702d9) (w 0x13a409c81b9071e 0x15f423f8d849b33 0x243406681af1b37 0x23a44c8813f1b32)) (q (w 0x28841a483811412 0x1c4c27484ed15fa 0x134c5038d95142a 0x24c2066c83f143a) (w 0xa041a388e9035e 0x1d8c45583810afe 0x13a427680cd060a 0x28543168d971416))))) (q (q (q (q (w 0x28742698a071b2a 0x280a066c83f0e26 0x28344ff84c91966 0x22ea09fc5db0bce) (w 0x1c4c09f8737019a 0x281c50e8d95142a 0x33627784ed09a6 0x20e45a1813f0e6d)) (q (w 0x1e5c51083490702 0x3343b88769060a 0x13b427784f10dda 0x365450a871309d2) (w 0x33650e84d3140e 0x4fe0cd819f1b15 0x13c627484ed1b35 0x3340ca813f11d2))) (q (q (w 0x24c2066c4d3140e 0x12f442b80f11a5a 0x32ce38984c91406 0x178439b88bb104e) (w 0xa8438984ed09de 0x362c6c98a149b17 0x1c0c3828a0b135e 0x281c06686c70dce)) (q (w 0x13b44e58a1d09a6 0x27946c48a1909d2 0x22fc50a40cd85c6 0x1cdc03786e78bb6) (w 0x31c4588a0d071e 0x12e425e8a9b0792 0x13244ff8a031966 0x2864389870909aa)))) (q (q (q (w 0x1c2615082b50d8e 0x1c22659c62f1b2d 0x13bc50c86e90eaa 0x279406689cb09da) (w 0x283a384cd8905c6 0x283448685d70632 0x15f449883c9036e 0x280c23e88570972)) (q (w 0x285426a84c913fe 0x26bc3838a0b1966 0x13b427786c70e12 0x1ba44e5871309d2) (w 0x286417189e5019a 0x1b9c2c647099b12 0x50418c8bef141e 0x24c43748713121a))) (q (q (w 0x176c504458d941a 0x23a450a813f0dcf 0x6dc2be84f108fa 0xe3c506806f0b1a) (w 0x12f425c80c70792 0x135426489ff1406 0x1c4c27484ed09de 0x4fe49883470dd2)) (q (w 0x272a278c2e51321 0xb8c4f280cd027e 0x4fe3848d891432 0x215c2c6c4c91405) (w 0x362450c84ef027e 0xc642838b88827f 0x1c260ca81b7121a 0x15fc2be847d0f65))))))) (q (q (q (q (q (q (w 0x1cac51083490e12 0x132426a8a0313fe 0x1d544f284e909da 0x272c09f8a190dd2) (w 0x3366c482e3019a 0x33409fc4d3140d 0x171a066cd891432 0x1ca433a82e3878a)) (q (w 0x1ca4335878689d3 0xc4c3ea8bb297df 0x2ece1cb83950542 0x2a8a5fdc54117f5) (w 0x50c0088d8b810e 0x50a6c9ca13071e 0x426cac1b7035a 0x151455b857d08e2))) (q (q (w 0x11942be4d99820e 0x39c6c94d9b8a82 0x284c1c78d990286 0x1cbc6644d939b36) (w 0x367603c89909b33 0x364c06280c7024e 0x365c50a4d939b0a 0x1c0c31686471416)) (q (w 0x15c62b88b3f0ede 0x1cbc50a86e71419 0x15c42bd84bd0f52 0x6c3848471143a) (w 0xd1c6268ab71442 0x33c06382fb0606 0x36540a288e91262 0x6540db81bd035a)))) (q (q (q (w 0x284c3768d851b26 0x1e417741458e26 0x5142c646e7824e 0x4fc4e589e5019a) (w 0x1c262a3878c828b 0x31c25e4b3f8cde 0x1cac2c18d95019e 0x364e2648a030a86)) (q (w 0x367e00d8011071d 0x3686509841b08d6 0x26ba6c9c79d1b25 0x2ccc5804da389e2) (w 0xa8406d83110576 0x2cce3768391072a 0xb26d1c90d1b46 0x174c50189ff0786))) (q (q (w 0x369639b84c909aa 0x369e37686b51166 0x28326d2c6ed1b49 0x1bc3ed8c5b0cca) (w 0x280c4ff87df0786 0x132426a80df062e 0x2c0465d875b0ef2 0x22c442a8a9d1562)) (q (w 0x1d045d98da51166 0x145c28a8a1d0022 0x284c1c78da30296 0xc5088959072a) (w 0x1c4c27a8391000e 0x36846c98a210692 0xc645d840038dda 0x144c28a8a1d121a))))) (q (q (q (q (w 0x280c4ff8ab70036 0x284c54e84c909aa 0x23a2003c6ed09ea 0xc6403a8b89033e) (w 0x108450e890d07da 0x2adc00d85130a2a 0x13542e98a0313fe 0x1c45987370992)) (q (w 0xd243768003018e 0x284c6d08d931442 0x279409f814509ea 0xe06689cb0e26) (w 0x283403c8b0b024d 0x176c50189ff1322 0x37e39b84c909aa 0x28842648c4d1405))) (q (q (w 0x31c06f88b3000e 0xec41f34007819e 0x11941e18a0b01bf 0x145450e80111966) (w 0x49c08381430a2e 0x135450189ff00de 0xe3c6ca8a130992 0x279409f8145000e)) (q (w 0x285406689cb0e26 0x2ccc4d740038006 0x5741c7890d01d6 0x13d43768003018a) (w 0xe4e589e5028a 0x27fa003c43f0321 0x132426a8a03156e 0x51606d82ba819b)))) (q (q (q (w 0x1cda3efc72f097d 0x364400148e99166 0x25663978aea8007 0x346a508c3c907d1) (w 0x11f43238aeb805a 0x1c645104b0b9afe 0xe5439f874b0faa 0xa40934c5b872e)) (q (w 0x2862014c0e702da 0xe0018cb39b12 0x21fa68dc46d0b05 0x110425f4d939036) (w 0x6ac5bb4da1897a 0x34a63058d289b47 0x36963ea88110575 0x17ec6d4c7230e79))) (q (q (w 0x36c61982ba9b57 0xe461c883950df6 0xe02619c2970175 0x17ec5924dad9a22) (w 0x195c2dc4daf8792 0x36ce3a08af69b63 0x3e4554871f10bd 0x150c4988a03068e)) (q (w 0x148c1ca83930a96 0x1d046a38db290bf 0x148c42f8a210e32 0x1bd41508397072a) (w 0x318e39f8c6290bf 0x36d639185f50e79 0x15f26dbc5ef1b51 0x16026dcc44d09ea)))))) (q (q (q (q (q (w 0x15425e41bb8376 0xf4425d4dbb8972 0xe126dec11107a3 0x5a6dfc347033a) (w 0x12fc25d843b0922 0x14c39283eb164a 0x1ebc39e4dc18096 0x190c2d34dc38e4a)) (q (w 0x371e02984be9b8b 0x15fa6c6c6f51b19 0xb042d34dc98352 0x373639f882a9b97) (w 0x13b421d8477002d 0x1e2a6e7c57f0b0a 0x1c846e8c7871a3a 0xaea6eacd3f1ba7))) (q (q (w 0xaea6ebc2a10dea 0x175c5054dd98622 0x134c50c4ddb941a 0xf341f44ddd9b12) (w 0x355e3818d569bbf 0x36246f0c4c91431 0x13b42a281429bc7 0x19346cb8a0a8287)) (q (w 0x1b4436d8dba9417 0x373e3d48dce9b2f 0x282a61ecc3d0edd 0xf2c6c24a0b8c5a) (w 0x1b1c36684bf1bcb 0x4243898a0b0ee2 0xbec1818dcf142a 0x36540a480170a2e)))) (q (q (q (w 0x13b42a285410286 0x1cda181c0131426 0x1c4c1a48c1d0d5e 0x1eb40df857e9417) (w 0xc0c6f284ba9b9f 0xc6f18a030212 0x281c4e58d891432 0xa8441543039bba)) (q (w 0x4246f2812e9bc7 0x37946f08a029bcb 0x15146514de19432 0x50c07489ae9bcb) (w 0xf2c09384bb10be 0x163403180130212 0x286450e80131b2a 0x377450383031bc2))) (q (q (w 0xe4e580031b12 0x36120a1c2a10575 0xe6c48a190006 0x2792181c4ed1675) (w 0x15f2001c0031b22 0xeb41f3458d88e2 0x36741f6485f88e2 0xab424980d09677)) (q (w 0x5a6c2c10101c6 0x15ea5a5cab71696 0x5c6cf4d918a86 0x22c439b4d959426) (w 0x377613286a69b3f 0x15041e8c10907a1 0x379e03788be9bc3 0x4241e5885f1695))))) (q (q (q (q (w 0x92c329485f80c6 0x338e67187369697 0x16aa6f4c50d09e5 0x15242be4deb8b16) (w 0x2d5629d8b549bdb 0x365261bc703186d 0xdfa6f7c53b0a82 0x1d442794df18692)) (q (w 0x2ccc4f24df38a7a 0x37d60db81bf121a 0x279450e87411765 0x1e743d887a91442) (w 0xe4618e83909767 0x144c28a8a1d121a 0xec45534df789ea 0x1bc50a85d307ce))) (q (q (w 0xe3c5d98da7005a 0xf0c08481010b06 0x143c6ca80cd0a82 0x1c4c50e8391121a) (w 0x280c26a89ff0dde 0x37dc27a8df50992 0x1eb42c1438f8542 0x3654599854113ca)) (q (w 0xe3c28b850d121a 0x13245018df51bee 0x27fa1c7c4f50542 0x14346ca84d508ca) (w 0x143c6ca4aa78836 0xe444ff890d08ca 0x287420d84f509aa 0xe3e150838f154e)))) (q (q (q (w 0xe543a08d47152d 0xb2a1c8c713072e 0x24c4078881f06ae 0x1cfc42b84bd1056) (w 0x37cc2798a210da2 0xc1cb83950922 0xe3c37782a10e26 0x280c4e584f1135e)) (q (w 0x174c4ad40038992 0x279448683eb0622 0x6fc0db811d093e 0x11941e18d9b1bea) (w 0x1c4c0018d95019a 0x13c44d7838f0dde 0x280c26a89ff1396 0x13245018def0992))) (q (q (w 0x33603783e68007 0x15c424f830512b5 0x1cdc4588c5b1bea 0x28841c88a1d0e26) (w 0x280c2a289310a86 0x1bbc15085230992 0x1cbc1e485ce8ae3 0x196450685ff154f)) (q (w 0x1eb43d482ef142a 0x79c32b85710b0a 0x209c5588ba70efa 0x1cd439b88bb1162) (w 0xe4450e83570e26 0x1bbc29185451262 0x280c2a18a210542 0x27fc00184710992))))))))) (q (q (q (q (q (q (q (q (w 0x13c44d7838f09aa 0xf246ed43919396 0x174c59d83eb075a 0x11c42648a030722) (w 0x367426a89ff0006 0x2eda1c8c4d513fe 0x24c448683470622 0x6b40db849f13ca)) (q (w 0x15f40ca8df5037e 0x27fc00184710722 0xa84377838f09aa 0xe4e584f1135e) (w 0x36321c7c1ad0ab5 0xc65943918e32 0x13c618b8bc28007 0x14542b8c1a90af9))) (q (q (w 0xa841a482ca921b 0xa0422f86909263 0x27962488dba9397 0xae250ec8a30d1d) (w 0x209c6834a218626 0x2cee24989589667 0x1c940ff8dc10b99 0x162c5d9c5fb0792)) (q (w 0x316e04280ba9787 0x1bcc5c44cb388f6 0x351e33986a29a0f 0xe026c6c3c507d5) (w 0x10ec1f34d958342 0x367608484bb00c6 0x12e26d3c063024d 0xc09f4dc187b2)))) (q (q (q (w 0xe02001cd891432 0x124425e413f833a 0xc16e89909b13 0x37be23e83ec9bb7) (w 0x2c3a6fac1bd0b05 0x1ccc16a4df78f52 0x37ee03c83ec9bf3 0x15626fec2f90edd)) (q (w 0x150c3c34dff87f6 0x33862a38ce09c03 0x32661cb83931931 0xb3a701c24303c9) (w 0xda416a42cf8e5a 0xc4c1c04e058e5a 0xfdc2358d249c0f 0xf546904d258f3a))) (q (q (w 0x348639784bb097a 0x171a704c2690cfd 0x1cbc1eb4e0b8e52 0xfd2706c5c90b96) (w 0x173a707c41709b6 0x792708c66b0e52 0x1f041208e138072 0x2c3c3b486d90b4e)) (q (w 0x23aa70ac7a30c86 0x67446e4e178b16 0x1ab416548dd8346 0x2eac67746ad8d62) (w 0x3743e446b18452 0x12445aa4cef81ae 0xbfc0a34b558a1a 0x1194238801685ff))))) (q (q (q (q (w 0x177c2f38a6a9c33 0x35361b08d4c9c37 0x92470ec2f90451 0x343a70fc76d0ed2) (w 0x383a687ca750022 0xaec3ac80250f92 0xaea710c2b90eb6 0x124469942a5854a)) (q (w 0xbfc0c54d338e56 0x389608584ba9c47 0x1d8270bc5f31c2d 0x112433e4e27846e) (w 0x389c15c4e2984ea 0x389e54e8b270636 0x38ae10c82230669 0x28860e281c91441))) (q (q (w 0x253437a8313176a 0x38b61768948976b 0x2882717c0791291 0x42c25f4a218dea) (w 0x38ce30789489c63 0x16ea71ac0630385 0x150c7124e378cb2 0x7141d385989c73)) (q (w 0x13544b04e3b8396 0x38fe0cc83809c7b 0x2592720c47d0d49 0x1c3438889871996) (w 0xf2462c89709c87 0x25a262cc1c7077a 0xb944a44e4589a6 0x392654d8d9e9c8f)))) (q (q (q (w 0x392e00b801b0385 0x1ca45ee4e4d8022 0x71c5c14e4f8cd6 0x124c0e14e518392) (w 0x33262c58cc89ca7 0x1de2607cc0f0b75 0x1b6c2614e559042 0x393272cc7911caf)) (q (w 0x396e4ba854f0aa6 0x38de0e581c71c6d 0x5a72ec4c912fd 0x17fc4a44e5f888e) (w 0x25b43178ca09cc3 0x172c21c8e0c9cc7 0x399617489489c1b 0x28844a64e6792aa))) (q (q (w 0x1bd47314e699c8e 0x25b42f08e47129a 0x25fc16f89489cc7 0x39ae16e894885bf) (w 0xfb2736c2cd12a1 0x10742d24e6f883a 0x39ce17589549ce3 0x71c39089871752)) (q (w 0x306273ace47129a 0x1cfc26289690f36 0x261c19e88110faa 0x2ea45d38a21124a) (w 0x72c0e481c717d2 0x122c723894d0dea 0x170a73ace731cea 0x39d472e4e778cd6)))))) (q (q (q (q (q (w 0x25345108e729ceb 0x25fc40f8b271c8e 0xb7a510ce750992 0x288651089510992) (w 0x39ce214824b0ca1 0x20ac4c3881f1751 0x7240e3873f0e96 0x20ae723894d0396)) (q (w 0x240473ac5170ed9 0xaf415c80db060a 0x253437d81c50392 0x1c8460c4e799c8e) (w 0x2fa44c3833d124a 0x204454d8ba9174e 0xbac4aa882b1cf2 0x25a43d282e112a2))) (q (q (w 0x1bec24581c7098a 0x397437e8e47129a 0x26a415ca211306 0x1e4093409b850e) (w 0x306621d85849443 0x254272ec34f0701 0x20ac38f871105be 0x20ae2fa8e7685bf)) (q (w 0x16125dace471769 0x25425becd7f16fa 0x252441382dd1ca2 0x1bbc38687371176) (w 0x38b44bf8e47129a 0x1cdc6c38be89ca3 0x25fc37781c70e26 0x39de723894d1c5a)))) (q (q (q (w 0x39dc735ce6b12a1 0x39444c38aaf124a 0x25fc2f082df12ca 0x11f44b44e519c5a) (w 0x25844b884d319f6 0x25242f285d700da 0x40449281c31cee 0xb7c4b28109020e)) (q (w 0x39ee716897f12a2 0x175c4b0895912e1 0x396c4928e770bca 0xb7c4b28e7b097a) (w 0x39ee4a88e2d12fe 0x6dc29d80291c95 0xb7c4b289750a2e 0x12fc2208e450053))) (q (q (w 0x2cbc73d810b097a 0xb7c4b28e5112f6 0x1c0c4b686cd0d8e 0x36c48082b9060a) (w 0x38b44bf86ef057a 0x391c4a681c50392 0x25d47264e4b9cce 0x1bbc2f28e3a9c9b)) (q (w 0x391c4a68e2d12fe 0x38b4269897e9c77 0x3c40858e6c9ca3 0x7240e389591c86) (w 0x38b44bf82df12ca 0x3172721c6cd0d96 0x25c42eb859918b2 0x72c0e2847d1c86))))) (q (q (q (q (w 0x25fc37782df12ca 0x3176723894d1c5a 0x150429d84711c99 0x31641d084b907ca) (w 0x31744bd85e10b32 0x38ec4b08e5112d2 0x205c54d888110f6 0x72c0e28e4b1022)) (q (w 0x25fc37782df12ca 0x1b1c723894d1c5a 0x3176381896d0d9a 0x38ee1d8806f07d1) (w 0x397a59dc1011675 0x256425d8b250922 0x2cec0e1810910fa 0x162c1e485c71c76))) (q (q (w 0xb7c4b289750e5e 0x261c4408e369c87 0x5c39b8d331162 0x12ec1f58b250876) (w 0x25d408483cb00c6 0x253437782df12ca 0x25c42ed870f1c8e 0x392e716897f1c86)) (q (w 0x25343778ce31c6d 0x25fc2ed870f1c8e 0x1bbc6714e379c5a 0x391c4a68e2d12fe) (w 0x38ec72984be9cbf 0x71c72f85bd077a 0x25fc2ed870f0396 0x261c3958e4b1c5a)))) (q (q (q (w 0x259472189711c6e 0xef461345bd85be 0x70c1668e3b1046 0x3c4085810112a2) (w 0x1c3c2ed8e4b0b7a 0x7240e38e4312e2 0x25fc16f89650396 0x38bc59241c39c5a)) (q (w 0x34cc5c785511c9a 0x71c6248c590cae 0x25fc0e1896d0bc2 0x38dc4c3872b1c5a) (w 0x31fa2dec2df12ca 0x1ad415c8ca1060a 0x16f444488831036 0x7140e48e37130e))) (q (q (w 0x3174723894d0dde 0x25fc0e1896d0bc2 0x1c4c16645bd9c5a 0x71c078810b12a2) (w 0x25fc16f89650392 0x10ec72648899c5a 0x22244ac84bb0922 0x209c71783eb164a)) (q (w 0x309e16f89650792 0xe841f4806f1c69 0x2cec613887f0b32 0x17842de89710792) (w 0x72c0e281c312da 0x25fc37782df12ca 0x70e723894d1c5a 0x16f671684d512fd))))))) (q (q (q (q (q (q (w 0x6dc2a08c3d0051 0x1b6c48084bd0a2e 0x259473c80db0da2 0xae418282bd05be) (w 0x38b44bf86ef038a 0xa60e48e47129a 0x70c43fc5bd12c1 0xa472241c392f6)) (q (w 0x30a2014ce2d12fe 0x66446f89250906 0xc441c08195033e 0xb7c4b28e47129a) (w 0x6dc5838e3c91bf 0x25a446f89010a2e 0xa459388371ca2 0x39944aa8e2d12fe))) (q (q (w 0x3912014cc5d0386 0x25fc16f89650a86 0x6845ed48df9c5a 0x1aac4808b2704f2) (w 0xc1420d85190572 0x7140e4876b0ed2 0x2534716897f0dde 0xa625edc6471c8e)) (q (w 0x11ec131876f047a 0x17141578c050836 0x12fc16a82dd00ae 0x2f6c36c86db0dba) (w 0x396c39989690c8e 0xd2449289510a8a 0x25d446f8987069e 0x70c62e82df12ca)))) (q (q (q (w 0x39944aa8029067a 0x261c1a48e6a855f 0xa419e82af196e 0xb7c4b28e6512aa) (w 0x373473c40298386 0x2c9c15e81cb0936 0x38b44bf86ef038a 0x39140e48e47129a)) (q (w 0x207c3898e2d12fe 0xa4085888912a2 0x25fc16f896518ba 0xe41db40299c5a) (w 0xabe324876e8387 0x171632384770d55 0xa42de8e6112c1 0x15342a88e4c8b7b))) (q (q (w 0x1db45798787084e 0xae42dd83050cae 0x22ec458881b1102 0x72c0e281c9038e) (w 0x174c723894d0dde 0x38b44bf870f0052 0x1d2c16f89650e56 0x391c4a686ef0e6e)) (q (w 0x25fc38780290ba6 0x25c471b89871c5a 0x25a246fc97b0b7a 0x323c63e85431ca2) (w 0x237c36687030c26 0x259471b89870e56 0x25ec0148e2d05be 0x30f22dec5bd12e2))))) (q (q (q (q (w 0x38cc01446138a26 0x120c2c140298b7a 0xa443f45bd837a 0x318c3ad40299306) (w 0x15ec0ca84f5176a 0x259439585431b06 0x253418986ef05be 0x39a440d88cd1c8e)) (q (w 0x11f40148e2d12fe 0x1f5243fce5112d2 0x237e3a08bb10932 0x177c4b0887f130e) (w 0x72c0e4870f0e6e 0x391c4a683130dde 0x233459388b31022 0x38b44bf8e691036))) (q (q (w 0x1c3446f487f8052 0xc4c37781cb0392 0x23344088e47129a 0x38b44bf8e691036) (w 0x222462641cb8052 0x261c2a1866b1542 0x259443f89710396 0x39a44088a9b05be)) (q (w 0x72e72889690052 0x27943c3866b07b1 0x11dc72687511a66 0x360c39585831856) (w 0x21fe16f89650a86 0x161429d84771c99 0xb7c4b28c2b0afe 0x240418e8b7a91bf)))) (q (q (q (w 0x360c29d8e4d0a2a 0x237c27a84d512c2 0x21fc61589870e82 0xb7c4b281c50392) (w 0x2534716897f0dde 0x39444b480291c8e 0x25547288969037e 0x176c39b41cb8396)) (q (w 0x237e4b8870f10ff 0x237a4bac5430971 0x398c4a486091c86 0x205c593887b1166) (w 0x258473289551cd2 0x391c4a686ef09aa 0x25fc01481cb12f6 0x390c4b640299c5a))) (q (q (w 0x258471b85e112e2 0x25a43d484d512f6 0x39a42e989831ca2 0x207c4a88b271cee) (w 0x41c444810b124a 0x25fc01482df12ca 0x6dc51041cb9c5a 0x13544b4896111bf)) (q (w 0xae4188890109a6 0x1bbc0e281c91022 0x38b44bf8e47129a 0x72e17489550396) (w 0x2a6c5c182dd12a1 0x7240e381cb1203 0x72e06982e912aa 0x72c15e89011021)))))) (q (q (q (q (q (w 0x7240e382e912aa 0x38b44bf86ef038a 0x25c20e2ce47129a 0x1cdc62085db0792) (w 0x2c9c54d88b31112 0x25ec4aa8e691022 0x1e5c3ce87a11306 0x134c26a896912c2)) (q (w 0xa437782df12ca 0x391c4a681c5130e 0x25fc16e89510e26 0x2d2a014c9491c5a) (w 0x1bf468541c58852 0x7263ca8e4e838f 0x33320e5c79d17a5 0x1c8c59842df8bae))) (q (q (w 0x240638a8c989113 0x3222492c61d1c1d 0x175464d49498e32 0x234638f88d0929b) (w 0x35b24a8c5e31361 0x1d2c64649558026 0xd2e0cd834a92c3 0x256a4b2c4031a49)) (q (w 0x187463c495b8e26 0x25b638c8c9492d3 0x349a4b8c72b18f9 0x176c505497b833a) (w 0x260e37f8e1492ff 0x283a4c3c70d1325 0x1c3445649938e26 0x26c63788cd2915b)))) (q (q (q (w 0x2f42505c22d1739 0x1ea45854a0f84fe 0x172c36985ce95e7 0x173e38a894c8b97) (w 0x256a4a6c79312c1 0x18044c1495b8dde 0x260e3788a0a92c3 0x282e1f480371a31)) (q (w 0x2c2e4d2807711f5 0x23ce47985d711e9 0xfd2598c715181d 0xaf25a5c4f709fa) (w 0x1e5c5c74b9d83b2 0x2f4621081c2976b 0x1be415e8d930b31 0x2f2e5e585ba97a7))) (q (q (w 0x1dba129c25504a6 0x16f2196c649065a 0x4044304bdb8a86 0x361c1654c0f8212) (w 0x4c00580ee984f 0x1cac24884c2987b 0x64c0d281469893 0x1c4c4f141478322)) (q (w 0x17945184c598e1a 0x274262ecb1714be 0x2912631c7110e26 0x318e63189df0e3e) (w 0x159263cc65704ed 0x30642bf45658542 0x31f628b87709833 0x31fe23b85150b01))))) (q (q (q (q (w 0x3226128825b0d21 0x1c641508d1106fd 0x91c70e4c8d8692 0x9740b2816704e2) (w 0x10407e425d831a 0x12ea138c2cb0592 0x12ea64ac05300ae 0x1cda026c049009a)) (q (w 0x1c3454b8ac39586 0x15140868d209933 0x1df264dc019001a 0xf2460a4c0b9816) (w 0x17c6914ca18e5e 0x14cc5884cb78016 0x1da2666c0290a5e 0x22a2669c9530c9e))) (q (q (w 0x1f2454c7250f46 0xa460f407d8052 0x260148008983f 0x1efa3e4c0290f91) (w 0xa43e247bf8052 0x201e01488068f8b 0x200a404c0291011 0xa43ed48038052)) (q (w 0x1f7601487dc8fb7 0x33aa10bc029042d 0xa45884ceb8052 0xc8601483209623) (w 0x3882152c0290549 0xa46774d0b8052 0x2f6635b8bd88053 0x33be32f866314d5)))) (q (q (q (w 0x159c34984171621 0x28cc530845d03ae 0x197c53685ff0be6 0x174c30f8c030cc2) (w 0x20f4437883b1146 0x105c2b34c038706 0x2c441d284550b2a 0x2984331866503ae)) (q (w 0x183c3028a6d1466 0x21bc6018a830bf2 0xe0c41b883d0d6a 0x286a1c1c5d30c3e) (w 0x2eda1d2c0e101ce 0x1dec3578bd9033a 0x28ca22ac34f0a5a 0x344603c8c0389a2))) (q (q (w 0x159c0e084f50d61 0x169c22d81d3024e 0xa5c144864311f6 0x84c3818a8307ea) (w 0xe0c53086590cc6 0x8ac11681d703de 0x1f143e488030ffa 0x3dc0f3825b0f7e)) (q (w 0x33c45d480f1017e 0x29e45448d111652 0x187c2ae816f06ee 0x1abc5a88a950efa) (w 0x14b43bd87490d72 0x2a6c01281d501a6 0xe0441e886f106a 0x376c0ce834f08aa)))))))) (q (q (q (q (q (q (q (w 0x1f143fe81ee8383 0x27542eb89d68457 0x70626981c08707 0xfe0bf803f0301) (w 0xae23fec0290262 0x1dec35781c1102a 0x7061a7852d17b2 0x6740e088390701)) (q (w 0x138c2ac41c1869e 0x33262f88cc8902b 0x201a0e0c1c11acd 0x181c4544d118f8a) (w 0x266c4cb8b871346 0x3040bf4d2385da 0x1fc40ed40c1817e 0x76c2f4859482ff))) (q (q (w 0x348a10ac2150cca 0x85410b4d2383ae 0x4c43f287f5108a 0x85201fc61f007e) (w 0x1f1440187f7111a 0x103c691803f0f7e 0x1cd430f852d08b2 0xfd43f387fc807f)) (q (w 0x36c2b38431007e 0x1344262849f0942 0x1ae4357861f17ce 0x2d443bd8749004a) (w 0x1fac060877d152a 0x376c1a7852d033a 0x20dc41e86b510de 0xd3c0ce8381106a)))) (q (q (q (w 0x6745f581c108aa 0x14b43bd86af17b2 0x17cc2e4403f869e 0x2692060c58b03ee) (w 0x1c6459441319652 0x4c4595803f0e1a 0xfe01f870d0e32 0xfc46d883f0701)) (q (w 0x1a9201fc19d069e 0x7b20e0c2450476 0x1a420f6c8030ff6 0x5c445421588ba) (w 0x85e528801b0022 0x10c632384730d41 0x19941aa8e55174d 0x43c25e445583d2))) (q (q (w 0x1b3a3f2c4930e66 0x1c3c53846cf8dba 0x6fc2c246dd8e1a 0x92c124816c8fcf) (w 0x1fae0e78bc88493 0x13409347f58b96 0x13456c47f78212 0x16ba3fdc109192a)) (q (w 0x16be15c82bb004a 0x197c3bb842f0d15 0x22e445188b11562 0x86411183328ffb) (w 0x7e41ea85cc908b 0x36c5f04ad98e5e 0x2f2654e8b270a0e 0x2f86213841d0af9))))) (q (q (q (q (w 0x2a3a046c24b0119 0x32561a382cb1606 0x348e37d83110289 0x349626484d51449) (w 0x1894313847d0d41 0x35b62f685c89a4f 0x1cda3dec7410f79 0x14c460f4d939686)) (q (w 0x1cda6e6c779152a 0x1b925b8c74116e2 0x18dc5884e0f8566 0x387617489a09c2b) (w 0x1692710c1d50b4d 0x256a709c5a71c26 0x13545174e2d81a6 0x38ce3a083669c5f))) (q (q (w 0x36642fb85ff0535 0x132426a8a41145e 0x18a41128627043e 0x6644564e359c3a) (w 0x38ee10285c89c6f 0x38ea71ace3514f1 0x1c8c31486270bfa 0x120c35045fd9c6a)) (q (w 0x17d44448a510f5e 0x38d42fe82990536 0x18941128627043e 0xe6a14cce1d0c52) (w 0x6cc09380e701c2 0x2ac45ec82c88537 0x17f645d88b1104e 0xa7423f807707d9)))) (q (q (q (w 0x87c28b876f0f52 0x87e70e8625044a 0x89654085550f21 0x189c31585430f21) (w 0xd24112893e853b 0x189c315833d068e 0x8d411c8596844b 0x37c43958a80846b)) (q (w 0x38744fa8279044a 0x89416e89da844b 0x38744fa827906fe 0xcc01b8aa2844b) (w 0x1c0c42b83bb001a 0x31f428b86c70d9a 0x246c53e81b7043e 0x18ac18283110626))) (q (q (w 0x27d4312840707fa 0x6dc5ae421f9c3a 0x4045d885071236 0xf2c1cd8a8114fa) (w 0x27343ce88bf0f52 0x175c53a8a5d1a4e 0x2a745a187370bb6 0x87c11288371072)) (q (w 0x134c5178a5100f2 0x26fc3778c4309aa 0x29a4387897905ca 0x1cac700421f8532) (w 0x2b52112c6270c56 0xff639082998dfa 0x87e10f82ed14f1 0x101e183830f1011)))))) (q (q (q (q (q (w 0x165e0b4802f02cd 0x24924bccae506fd 0x7ac3318ad58052 0x2bdc15d87591762) (w 0x2c9c54e8ba70ef2 0x20d441b8a9b1562 0x1c541a482a106fe 0x2d7618987410df6)) (q (w 0x3702621c07507d5 0x87c4d04d279b76 0x87c10889a0843f 0x38063758736843f) (w 0x38d63a184f90ead 0x49a71dc1070975 0x371a3afc4bf0ebe 0x15c1ec4dc780ae))) (q (q (w 0x197632e8b109c7b 0x1d62721c2ed1341 0x2fc2d74e458e82 0x7ac15082bb0596) (w 0xc4c5d484f111c2 0x206c41387410dea 0x1ef44698a9d11b6 0xde460e44f18692)) (q (w 0x227446b88e10d1a 0x220c4408887153a 0x220e3a086590c5e 0x2c42723c07311ed) (w 0x1da2318c6330c62 0x392e312862b0a2e 0xf62278c71509e1 0x198c3bb4e4d80a2)))) (q (q (q (w 0x2fc68847778a52 0x1f6c4484e4f804a 0x39461a18cde9123 0x18ac382832f18f9) (w 0x11fc2be4e538c4a 0x246c72989be9cab 0xa76395829c9ca7 0x396e3a184db0ead)) (q (w 0x397e3a2830b0eb1 0xc5618783151ca5 0x2c42729c7970449 0x1d046044e61845e) (w 0x1c345618a949cc7 0x9fc1bf4e658dd2 0x2c42734c3171ccf 0x1f743fc4e6b84fa))) (q (q (w 0x39de19e83809cdb 0x18d43ab840d0d15 0x22e445188b3153a 0x39b673681ee8eaf) (w 0xd0c4034e798cc2 0x2fd40c84e7b869a 0x39fe6118c1c9cfb 0x2682740c2e51341)) (q (w 0x132453c4e8385ba 0xa044564e859c86 0x6b40de893f11ee 0x3a044df86ef032a) (w 0x49a47bce4314f2 0x37c406982811c8e 0xb2c078883f12b6 0x1cdc45d88270692))))) (q (q (q (q (w 0x390c53c870d0dde 0x39e43be4e478542 0x29741de85230b9e 0x1b343818c8b097a) (w 0xc1c48d8c7d0d8e 0x391c18283150622 0x2204312861b0c56 0x10407888b11562)) (q (w 0x2ea415083490596 0x1bbc39b88bb104e 0x26fc7218a790e1a 0x27d44d088f71d02) (w 0x38b218ace8313b6 0x1b1c366875f060a 0x145c72585f90ede 0x348c48d89a1036e))) (q (q (w 0x1ea435186a708fa 0xb2c078831514ea 0x3a0c4ed82a10692 0x189c53e8e851482) (w 0x209c10f86250806 0x27d439b88bb1036 0x294474089bf0dde 0xc567218a790e1a)) (q (w 0x10dc49280410051 0x36cc4ad82cb0ef2 0x276c15083491752 0xc4c3ac8bb11d06) (w 0x2a7455883150e82 0x22ec45988b1104e 0x1c3450989f50e6e 0x29e474089bf0dde)))) (q (q (q (w 0x16fa014ce1d1c86 0xc64547431583ce 0x6b40db893f1236 0x8b46dc86928807) (w 0x23822dfc2371c4e 0x16fc2d788030e8a 0xae454e8a130c36 0x1efc7218a790dde)) (q (w 0x2e9c16582510082 0x209c4598a1306fe 0x20fc20188b91146 0x22ec40d82b9004a) (w 0x256c37782a10e6e 0x35c7218a790626 0x3a0c4ed871312b6 0x29e474089bf0626))) (q (q (w 0x394c53e85431c86 0x29d44fa829d067a 0x290411287a10f3a 0x29440148a811d0a) (w 0x29d47208a2e8053 0x189431385db0bbe 0x29447218a79043e 0x38ba10fc0290ba6)) (q (w 0x189c7428a411b32 0x174c10f8a690c52 0xa67218a790052 0x302410fc6b90b75) (w 0x97c2dd42258cb2 0x243f0425f84ae 0x134c53c400984e2 0x2c42014c0291c86))))))) (q (q (q (q (q (q (w 0x169a138c34b08a6 0x3743df429d8e06 0x10dc21786908807 0x16fe3cb8c7088a7) (w 0x186e40588650a15 0x324a1f9c3f30a15 0xada285c50f0a2a 0x2c1a312c30f03ae)) (q (w 0x11f41f246278f52 0x180c35546298bee 0x34242e5462b8c86 0x7f60fe85cc8d47) (w 0x188631186210fa9 0x327a3f0c5f71c21 0x1d1c1fa480b8e92 0x10d63be877b086a))) (q (q (w 0x382a432c6610ef9 0x23de2f6866b0b16 0x190248dc1b7160d 0x13e44254925882e) (w 0x145c488493f8a0a 0x180c2d449a1944e 0xfbc1f949bf8c86 0x5d40b887fe87e7)) (q (w 0x5d628b891a82e3 0x27b24edc1ad11fd 0x380a4fac7a90f56 0x284e2d680318062) (w 0x35b2517c2a30fa9 0x2906394858b0cd6 0x29464db87a91381 0x29764e987a913b9)))) (q (q (q (w 0x31ea534c5ed0b49 0x193c0f240f581ea 0x29a62c58a6894eb 0x2d92114c0290451) (w 0xa45d54a798052 0x2a060148b9494fb 0xd825b2c0291779 0xa419143618052)) (q (w 0x2e560148b968647 0x5a008c0290021 0xa400d40178052 0x2e5e0148c9c8037) (w 0x33921aec02906b9 0xa442f4bab8052 0x2ef60148e1e90bf 0x35325d9c0291765))) (q (q (w 0xa45e14c7b8052 0x322e0148e189787 0x972358c0290d61 0xa43fa425d8052) (w 0xa601487ea8feb 0x1fae3a282a70fa9 0x201a64ec0111131 0x6c4354c9f868a)) (q (w 0x6c4284ce58022 0x6c00b88709a13 0x183c6f74d4d8022 0x5c64e4d6d80f2) (w 0x6c4194c9d8036 0xdac1144db98022 0x384671181909c07 0x1d8270cc0830075))))) (q (q (q (q (w 0x17cc6f54e1d8626 0x4400b8d089bd7 0x16bc116837e9a13 0xc3c4034e1f8572) (w 0xc644824e23860e 0x273603c89cc9c5b 0x30ca2ccc5890b31 0x642619c1bd0906)) (q (w 0x276c48a4e2f9c52 0x183c6bf49db9682 0x2c8e59189049c83 0x61c53e82870161) (w 0x61e041816502da 0x222a721c7970afd 0x8a2723c0e101ce 0x242a725c2890522))) (q (q (w 0x2652729c1bf036e 0x16273cc8e31caa 0x7204fc1f3013e 0x76008801b002e) (w 0x13820f9c13304b9 0x75c15c425d8e86 0xc1c40344e1861e 0x5c6dc4e818b5e)) (q (w 0x3392741cc251b73 0x95c0f74ce5802e 0x7ce07f81f29d0b 0x7ca743c6610ef1) (w 0x301c06041f38032 0xae2060c7311c2e 0x11ac2c04e17846e 0x1ea44fd4e898f52)))) (q (q (q (w 0x32bc1bf4e8b8f62 0x3a3e330868c9d1b 0xea603cc070b91 0xf9a748c5a9038a) (w 0x2b3a749c471075e 0x1e9473a4acf8f26 0x3a5600f87c49ceb 0x286a5ebc1dd17ad)) (q (w 0x22f207fc0ff0206 0x11e445e4e978a1e 0x120c2c24e9988da 0x15247444e9b8f52) (w 0x3a7e09e8d449d3b 0x355a750c21d13cd 0x19646114ea38f52 0x3a9613281909847))) (q (q (w 0x3a9e2ff83cd1415 0xfb25e7cbcf17d9 0xe3c2bd4ea98742 0xfdc1fd841d0b0a) (w 0x229a1c7c9530ed2 0x19440e34eab907e 0x32bc74741c7929a 0x3abe330822a9d5b)) (q (w 0x15f2758c6bd0ef1 0x18d470a4eb39916 0x143c28a801a9c2b 0x1c843cd873c9d6b) (w 0x3ae60f083b69d6f 0x2b4a75dc5171b91 0x1ca45da4ebd8992 0x145474b4ebf8cea)))))) (q (q (q (q (q (w 0x19141d685a89d2f 0x14f42a388bc9d83 0x14342898c9c9d87 0x3a361a68e8c9d8b) (w 0x3b1e15d849f0eb5 0x1e42747c27d1d1d 0x16a2764c1911c52 0x3b2e30481e10762)) (q (w 0x387a766c4711179 0x247a767c83f1036 0x3b4606980db11be 0x57409a8eb31435) (w 0x57606281ad01ce 0x3ace36386d30b55 0x2dbc70e4ed38762 0x3b5637d85071a46))) (q (q (w 0x3b5e28284f91621 0x35b231ec8910c79 0x224623e89cd14f2 0x161216ac36505a9) (w 0x11cc3554ed988ee 0x3b7629e88bc9db7 0x372276fcb271a45 0x152c6ea4dc98a96)) (q (w 0x3b860f58d109bab 0x1a4276fcedf103d 0x3b9644e8ee388c2 0x9e41408c9711f5) (w 0x61c2888b96992f 0xa0464b88fb08ea 0xe120c3c98104f2 0x3b9e0d18c978502)))) (q (q (q (w 0x423e9c7d306fd 0x1194238830517ca 0x145c0c3857d191a 0x3b4448f80f101fe) (w 0x6b403c80d301b6 0xa3c143822897cb 0x143428988bc9dd3 0x34fc28688bc9dd7)) (q (w 0x3bb65198c250afe 0x3bbe52a8c251465 0x3bc669f853f1179 0x327a6b4c2811ad1) (w 0x6b47764c9f867e 0xd3c6b74eed94aa 0x3bb47778ef09de7 0x3bb652a81ad1466))) (q (q (w 0x186a3c0cc1f0f01 0x1b5c068445788ae 0x3bd60ca8d3e9de3 0x1d2c3c4844718e1) (w 0x3be62868db89def 0x37a277dc6070e79 0x378a181c53f0606 0x6c44944de38df6)) (q (w 0x169453a85aa9bd3 0x78c2d54a758e06 0x14c2e64efd8762 0x37163818dc49dff) (w 0x3c0628885191b71 0x3c0e52985e11495 0x37aa33bc6770b91 0x892782c3b103c2))))) (q (q (q (q (w 0x1f2112c8811562 0x173203ec15100fe 0xf142e5407f980e 0x3c1e23288bc980f) (w 0x18aa784c70314c1 0x5c426462b88fa 0x2672785c01b0022 0x176c52d4f0d8bae)) (q (w 0xa433b4f0f94be 0x2e8233bc7290452 0x1947534ba1875a 0x192632482289d4f) (w 0x1b34364813b09e5 0xb8e33682e29e23 0x29f4198867118f5 0x19ce33986a08663))) (q (q (w 0x250a63dcafb17b1 0x14443b84f1398d6 0x309477c4f158e9a 0x380e1b18e029df3) (w 0x3c5e32b81e70b95 0x39da78cc51715f9 0x17b46bc4e77832a 0x2f7633e8bdc9af3)) (q (w 0x36e243bc8771b01 0x3aec6128c190a7e 0x375275dc5170352 0x15242bd4dd5835a) (w 0x1f147114f1b88ca 0x193428c87689e3b 0x3c8620789689e3f 0x11942a38b5f13cd)))) (q (q (q (w 0x71c57e821d1d8a 0x2bf637e87211df6 0x16124a9c41d12a5 0x125c7074f23836e) (w 0x279c2ce853d0036 0x6dc75b8dc91832 0x145c3b4872105c2 0x1d2c78f8e75064e)) (q (w 0x3bdc5ee4dc98dfa 0x383e17c833297bb 0xb52792c9530ed1 0xedc53a41fb83f6) (w 0x348a793c00d05ab 0x9f47114f298542 0x197632d865c9e57 0xda40828e2f059d))) (q (q (w 0x11d4042842a820b 0xb3e32683ad0a32 0x49a717cedd0afd 0xd42d54edd874a) (w 0x3cb603783b1024e 0x3bbc3b68c1919e9 0x33d652a81b70a2e 0x7ea63dcc7b176d)) (q (w 0x13bc24b41fb8e62 0x2f6415d40cf819e 0x20d441b8ab1164e 0x25e415d449786fe) (w 0x20ba4bcc2a10692 0x10a4046482f8066 0x10a637e894c811b 0x33224a6c54d1891)))))))))) (q (q (q (q (q (w 0x180c7604c498e5e 0x36de37f8db69993 0x2f6a670c79719c1 0x1ea42e24bdb8f3a) (w 0x2176374885c8b8b 0x3d20bac7a902e9 0x6f472a40f58e3e 0x39d637e8e749d83)) (q (w 0x3bea619c0731865 0x1c644984efb8dfe 0x3bf63838efc9263 0x50a315c7a90c55) (w 0x17dc1714f2f8dde 0x3c7e3818f1e85c7 0x313a5cec6f91739 0x17544414c4f8bb6))) (q (q (w 0x1ef638a87bc9107 0x2fc2686c72f1a19 0x1c543bb4bf18dea 0x138637c84e08eef) (w 0x387269bc6f51a6d 0x1bc45f64e1d8dea 0x3a7e0098e9e97db 0xcc20e3c6fd038d)) (q (w 0x1bd471343318f2a 0x2f2637a8bc89c4f 0x17f222ac71908a9 0x187470a45fd8e32) (w 0x18c630e86309c2b 0x1972112c7150449 0x18ac579465d8c3e 0x32663778c9895e7)))) (q (q (q (w 0x21da129c1e904a5 0xe4c21a48778baa 0x10d637a8d0a8727 0x7ca5e4c31d1791) (w 0x1c7412941f381c2 0xe4e662839284a7 0x331637e87a51b55 0x342e29f850d0af5)) (q (w 0x2f1a798c1ad1a7d 0x35bc59888db0d82 0x13144cc4b318cb2 0x3cce21c85c6978f) (w 0x192279ac46d1b71 0x19263b6876f0e9e 0x241279bceb71351 0x31ac18283111e32))) (q (q (w 0x37544c586f71252 0x331430589a90e96 0x265459587a50dfa 0x3c6626386fd1e6e) (w 0x265279cc6fd1e6d 0x266478c8f3906ea 0x3bca78cc4c5098e 0x33144ce4f398a6a)) (q (w 0x34fe69f8e829e77 0x31ac49481ad1a16 0x5d423e8b050622 0x2edc77a89289a17) (w 0x2c146dc831118d6 0xe3c28b850d0a26 0x2cac1a482a11a16 0x1bdc2c78775094e))))) (q (q (q (q (w 0x1bf43d2873d0da2 0x342e78c8bc71316 0xe3e3a6850d071d 0x3ce269fc1ad1a7d) (w 0x24a4741caa91042 0x26344d183491a7e 0x1e942c7838f05c2 0x262c25386fd0eea)) (q (w 0x2f1c685860b1e76 0x342e26389951e32 0xc141888e751209 0x6541818d3e9ceb) (w 0x39d46358bb71252 0x1bec4c683490542 0x1cf436a86d105c2 0x1bf478c8bc70f4a))) (q (q (w 0x265468583751316 0xbac4c74303898e 0x20d41be43038606 0xc0e173830286eb) (w 0xc0a685c3491d05 0x22c0b4430385da 0x172c21f867e9ceb 0x7e402c809f07d6)) (q (w 0x180c570409f879a 0x3a0e18189a495c3 0x3bd623884650021 0x247a78cc1350319) (w 0x33d6182831119ea 0x34f2717cc191c5d 0x38bc7758f398a8e 0x29543cb8a331dde)))) (q (q (w 0x31ee63d83809c5f 0x1b1c36583290ef9 0x33d446d84af0bfe 0x31ac41387cf14da) (w 0x2c6c51989311a16 0x3e454583570a6a 0x277c55d8eed1286 0x122c4488a8305ba)) (w 0x1bec5198e8314aa 0xc0c26384c51386 0x653 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(3,67103094659984316997820566),(4,421969742839352174943318742096617521856516),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155915292),(20,1040433780048076967),(22,1044949476249747589),(24,98967322140813),(31,4685909879624235917343),(33,108203214755541699262603271),(38,122060220211335),(53,1044947826981871749),(62,3166850113202627106908418604445470220431294481),(63,628947897750361596845895303334),(70,130302598054029),(77,62870599741582824055120008),(79,42207857218949956476449127281749721223),(96,76775645023141753464930473),(97,129660319644891343849947155),(102,936859236700815493),(103,14363025563),(111,8449545644995674964101),(114,968373436358566035),(122,1396163717401862163),(127,1116980128896811128),(130,631424986754742959874925396127),(139,963870386419851397),(151,1013430327111630998),(152,16643981366),(159,11806353092076257116191),(161,11363716799950899027988),(162,11363716799950764785693),(163,549711270910478344306795102350),(169,837758051981418645),(174,5030594721826091982150836178559096),(184,1022575346901097381969671741463),(186,1139543211977023645),(191,1747451633954234372),(195,1551071081350180203133469190679734575750804542765188784177),(221,77379554490089513994952861),(224,8892402627796626940069),(225,112163609419941),(226,138554573168781),(227,77078356174462170833584300),(228,1148557009375518910),(229,1148550411231920335),(232,100067639189659),(237,1315106069726666756),(242,810742502202318980),(246,32038674285319895036256262),(247,1324114368627269638),(249,8191345248616664244371),(253,8523220018653901873302),(254,74357498236005667501957255),(255,609136625549358428175966994566),(256,1035923583082487942),(257,1035927981531652230),(266,111225344864159682557190192),(267,1008926177124515936),(271,108203399286036679835312166),(274,124826276857169123925016614),(276,102266259734690),(277,30830043577577798159613956),(282,107598678058756990325727277),(287,9445818464106941382829),(292,8744747577974843482260),(297,108210298305266000844955695),(300,11437512780695877312527),(302,126035128804232467466305562),(303,108203214755541699262930991),(304,128452426897000134244352014),(312,3568263527607189246879915393821370851401130001),(332,1148557009912512744),(333,60150036978055297937506438),(334,9335115478367811158180),(338,419247152002633912475140212974032112369668),(343,9445872508950931800237),(345,837769598330101906),(347,1387141674136010772),(351,136905774579798),(355,1396149973036613654),(359,9335083938325132976273),(361,105014636109975),(362,5132024103121443053809331965591684),(363,442420),(367,13208413748962577801223),(369,9076883578784056991945),(379,130870721258093759498174490),(383,981889732597473426),(384,8117414157133615865989),(385,1139547602976170004),(394,108205022599515166275854406),(400,307041168527758110209454997532),(401,1139516821281816738),(404,633902076238523466899889250324),(406,9445872508950931742893),(408,77078356138405333248000157),(411,1135012671898681500),(413,314474553079800153585719427120),(416,11806479192865621934111),(421,1441187618040832017),(430,77078097884006443927306402),(431,7748722306209327001313305380241428),(432,1148522920622260386),(435,14020088513050674954269),(440,1144019871287656606),(441,1144019871287582878),(442,15200409884801336999968),(449,8486529194685113376822),(455,5192925808548345784432680641454294),(456,38388006967726499579748405),(457,1010274529158647972564272996414),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(466,1116979029250982008),(474,125358017413317),(475,112163609419908),(476,125357748953220),(477,125358017388676),(480,12027664488512367419431),(488,122060220784775),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(505,12839492374438441771036),(506,15053020595190753755202),(508,923326993851793540),(510,140204713124072),(511,932334193106534532),(513,14647012061239258005510),(514,986377388634980484),(515,15089914069593136472110),(516,119860593524899),(521,114852565098911131373248581),(532,1148557009912176828),(536,77380587593335931865243849),(538,34714098371530974360876913147404806476809793323014),(553,13577312602189103489072),(554,4686022490505305563183),(555,168798831488399070400004514319924462108700),(586,9224371956933029240979),(587,2576153250165031468994611160416276),(605,122060220711062),(608,1148536115969646727),(614,136350716928087),(624,11363649248705133297709),(628,9408884439714182586569),(632,314474553079777614694311190581),(645,8302030241949530955840),(653,1008927827197288604),(654,138553499295900),(656,13423149143),(658,119688342092277903713206338),(690,38388006895667805359087654),(696,8302034753246813479069),(710,8302034753246612496544),(715,8117414157133615939717),(716,107598678058758090038738980),(724,1062977070777794724),(727,51177630844841242047513453179290402822),(734,1153054010859307153),(735,9408979023552627589310),(736,5192928283521803745930055792517254),(737,9408961004756541432034),(738,9335137996365679403184),(741,1071984270166769830),(743,13208440776058035019846),(766,13909417040410885677094),(777,9445872500153832145056),(781,2515281263158786803703400460992540),(784,15237542093418975084594),(786,11363649248705133256724),(787,9335137992517053128864),(788,8892371098750475092164),(789,9335137994716411928752),(792,279807395833728110513388732462),(798,277331515939669825596911108140),(799,13429788193594314162220),(800,13429788191944442740780),(804,633901773675301922483006193826),(808,1080994217999302828),(809,1135039063399170220),(810,1135037413527748780),(814,279808000370424893023302664236),(820,13503521126143398363182),(825,77380144848956864553672879),(827,631419546256495266526410383522),(829,1144046262788341966),(830,1080995317645164718),(831,1144046262788145326),(832,1144045712428351662),(849,945856316234855744563084771390),(854,1396180210076278806),(856,626471413061253001856599474333),(858,3416421),(863,7707625167042290613445144036737044),(866,127243944051482240049889330),(871,1153060608667254963),(878,139653412757623),(883,614079015092353729869428998292),(900,9445881514501254799550),(907,14093884498192089227295),(939,933444573054567718107344601165),(943,4990042279903893563866238705385620),(951,1153060608667254972),(953,1148536116574019782),(955,14093884496543895789647),(958,1720444884026638398),(959,38387453479834795660148768),(960,34897343597546568602758202727556978092987017281580),(966,1153061708313116862),(967,131401304367238),(989,108313439240333),(990,14093884498193834369086),(991,1787965337157812228),(992,9187541525778134745284),(993,126033542186047456325828627),(994,1823994134176776196),(995,3318039),(996,1842008532686258180),(997,3514711),(998,126035128903311657187844116),(999,12655038443398636167190),(1000,3514653),(1001,279807093712908628154984661040),(1002,124826092412252981700476978),(1003,3318029),(1004,3481873),(1005,1751958533056086060),(1006,1769972931565568044),(1007,1040449725517054102),(1008,9408924972109151125670),(1009,12080119860),(1010,122060220588179),(1011,1153045214430625985),(1012,524340),(1013,1022576255735541137062188507191),(1014,3514655),(1015,3547423),(1017,3252517),(1018,71939646596761015184359593),(1019,999917325514866823),(1021,999917328266281095),(1022,933445177517486532621052477519),(1023,124826092160020613624643610),(1024,126035017979635242799349786),(1025,1783483730447679532),(1026,14499618272979467206722),(1027,1819512527466643500),(1028,1842030525603495980),(1029,14093884494344268242975),(1033,1026913082406740077),(1034,9371954918371362455710),(1037,3547445),(1038,2576175539735826751410799137669158),(1040,3137847),(1043,3547447),(1044,14942340130748496445506),(1045,1148554810352263394),(1046,3252551),(1047,108313439338637),(1049,92368775725188),(1055,3547457),(1056,3252569),(1058,864795044384989340),(1059,3318087),(1060,3318109),(1061,14610298737421724516418),(1062,900800198816596040),(1063,864771401797632064),(1064,1134987379439861884),(1066,3416405),(1067,1108009217821393055),(1068,3514709),(1069,11437512784544503603222),(1070,14020097521899533074524),(1071,1031448024156020871),(1072,1143994578694602878),(1073,1080944183911415920),(1074,14093884491595489198127),(1075,963850593599782998),(1077,819735405523927094),(1078,13023973324872827199510),(1079,3514721),(1080,1035908187637710950),(1081,107599010140684363347304516),(1083,287236245327382478658266857508),(1084,3121509),(1085,3481957),(1086,9076843046387410083975),(1087,13872496543863466238055),(1088,3383655),(1089,108505778346419773397311553),(1090,3449191),(1091,3481959),(1092,9187550532977523703905),(1093,1008886589873487968),(1096,9445818456958035108000),(1097,2271899778577775274351287710793772),(1100,810728206269186100),(1101,15053047628335000698926),(1105,3481969),(1106,657604719426961424),(1108,1139547611097530583),(1109,299617157098853693286259228704),(1110,314473344264642967556124311583),(1111,1085494518890438791),(1114,3121529),(1115,1134992872366907445),(1118,1117012568181407864),(1119,8892362091551219843205),(1121,15790975927630359339028),(1122,4611978781543446609949),(1125,2039860),(1127,14130714927699797540944),(1128,11437373174605322534943),(1134,711647912471830561),(1135,8301940149613669564564),(1136,14020088513050473963580),(1140,1873563973359403112),(1141,8560329705973257527465),(1145,8486529173794392449040),(1147,1148550411634647238),(1152,13208440776058102145091),(1158,8302034746649542385821),(1159,42540427911503349861769561325069213852),(1165,9445818456959310438557),(1170,13429788191944442880044),(1176,11437553318590417379350),(1177,711649014467035166),(1183,14610384314611744227394),(1188,14093884489946423025695),(1190,1148538315932745878),(1192,111225787599526599590420497),(1193,5192923331761572848966106965835985),(1194,9187514494832574906515),(1196,1040449725517078678),(1197,4464580473187998277652),(1199,299617157098853693286393544736),(1200,76473745654667421699965096),(1202,77078319244940828349309135),(1204,307042076661112988414421516332),(1206,14094708658021262041135),(1208,633902378470248625024578281678),(1210,9408947486809692717254),(1212,314471831225602389870454898708),(1213,4685968444011913281567),(1215,945899833727092297571810943031),(1217,114861087508177387602190381),(1219,314473344264642967556929617951),(1225,299616552193046385068060434461),(1232,9335047906772287815708),(1240,940942028867007175288410374204),(1247,9335137994714801275044),(1253,111225344864159680946511889),(1254,1085491218744918185),(1260,876598),(1261,88517128732700),(1266,1108007568822427783),(1267,5192928284428498061084938158391454),(1274,1157564208629153856),(1280,8855473082259450224692),(1282,1144014365272825887),(1284,2454463750954141672437497559515153),(1285,8560316181430479790216),(1287,37783212016539602115731488),(1288,8560329699926145007752),(1289,604186074244249544311061151885),(1291,8855464075059792781364),(1293,1116972980930379896),(1294,15680241429891399680048),(1295,9371972920119112179817),(1296,905316444572663956),(1297,8412616104406569263134),(1303,1022575349041176426090307477557),(1312,1148550411634647206),(1320,9482765963555997745204),(1326,9482765964655509372982),(1332,9003096605238333579460),(1338,626467786025566774630070681732),(1340,9445746390018014355616),(1341,1711506404651393084),(1342,1139514621251829917),(1344,623995533130310267332200071364),(1351,11806208974138932191261),(1352,8855473083358559150134),(1353,15034138745),(1354,14093884498194169839678),(1355,14093884498192558907423),(1356,113260906135695),(1357,3383607),(1358,3416445),(1359,7564052382712138514580),(1360,1153061708313116883),(1361,544759509646406076895413289100),(1362,11437535333329435811862),(1363,8781695141207319584934),(1364,11437373172956055117855),(1365,1148557009912430812),(1366,1148539965200285846),(1367,140202162667679),(1368,3383679),(1369,3137917),(1370,83021986971678),(1371,1013428127551529110),(1372,2535603292889062664220725840937040),(1373,983104),(1374,9445872512251077689564),(1375,111225861422538290530746416),(1376,108203214782563847118823494),(1377,1724945185656176744),(1378,16711581748),(1379,12080578612),(1380,3121473),(1381,9445818456959444811977),(1382,12950091770787864870978),(1383,9408979025203170083004),(1384,9408852909568585900192),(1385,983092),(1386,269899643983874462139260510214),(1387,111225640025578959729721392),(1388,8560329705974398263431),(1389,15200626083974682902576),(1390,287228385538451353318900097044),(1391,1049444273005068352),(1392,76473561187226685007274180),(1393,74357498236005668642955430),(1394,2629941),(1395,11400380605617169367072),(1396,14130642861308592652320),(1397,8560316185279173566662),(1398,14093884498194169970782),(1399,77380144830940816776732848),(1400,14093884498194169970750),(1401,76473450466227645402628272),(1402,999917328266346631),(1403,14093884496543291547703),(1404,9408852905719019782279),(1405,3137857),(1406,2854842515468065400317806678308798791937327156),(1407,8412724170455587283040),(1408,12544330956260445290516),(1409,2629943),(1410,10469965852),(1411,9445818456959310438560),(1412,11363739315200122454036),(1413,1117003217701371920),(1414,3023207),(1415,9445872508951536042172),(1416,262470492037476332793191841836),(1417,7933005284632488460420),(1418,1108020212937572502),(1419,1026930674324349033),(1420,9445872513899069612189),(1421,139654620700759),(1422,14362878038),(1423,14362001460),(1424,716158662482231432),(1425,92369781506076),(1426,1044947826982305928),(1427,3416373),(1428,11342381110),(1429,16711483446),(1430,9445872508950931939516),(1431,9445872508949925167261),(1432,2576158207669025284389225705693222),(1433,1400689310483333182),(1434,1013408883009912884),(1435,810736450055700532),(1436,963858837386477632),(1437,127008023060627),(1438,88521222914112),(1439,9445881516150522241214),(1440,88521222914078),(1441,3449209),(1442,8412616117600708796470),(1443,1080990362527146085),(1444,810733703222796349),(1445,15053020599040051101762),(1446,1013428126947205270),(1447,17047691390),(1448,14093884494344469831742),(1449,77380587593335931865440464),(1450,1139534415481462938),(1451,77380587633871626576699580),(1452,9445872500154973159629),(1453,9445872508951267623117),(1454,314474552710676099483480530992),(1455,1153061707440586911),(1456,15033368672),(1457,1144045712428294318),(1458,633901471333153050184327495884),(1459,36572293687334791498874900),(1460,118207634505758),(1461,1040445326731427912),(1462,292173496603584993958035767328),(1463,3121461),(1464,314474553374993101358482817084),(1465,11400650854583918886972),(1466,14020088508101866258492),(1467,905311496099233937),(1468,16711860310),(1469,309521886338902304169849667620),(1470,435603969843311442845647254387574379651132),(1471,2576175541550174941234547688718396),(1472,3121463),(1473,11437553318590417354790),(1474,38385793119740276106379296),(1475,13423149153),(1476,314474553190408538990710325280),(1477,2271904730338006202848682145497134),(1478,11806488217657465503775),(1479,9445881522749001547998),(1480,38387896201690914952200230),(1481,9445818456959444811983),(1482,1139514621721690274),(1483,539803519761609985081052635269),(1484,14130777986341454708796),(1485,11363716799950899028004),(1486,11363649242107861958661),(1487,1139531116677685405),(1488,76473561146694288360972489),(1489,9335097462319832735908),(1490,76473634987712128721838227),(1491,11437512784544503603238),(1492,11437553318590417379366),(1493,65894390187793823386845316),(1494,5152281742740121736583994464714894),(1495,76473634987712128990462130),(1496,14020097521899197399100),(1497,75264155684704446714396840),(1498,9408979023553500029150),(1499,287221736446443471758726266900),(1500,633898146676441616215547707565),(1501,8302025743298779676831),(1502,633901773896676362166604251298),(1503,1148555905367113890),(1504,309521886338974364513270726688),(1505,75264155698215245596508328),(1506,520014597561169297226174272228399463759921),(1507,15033761879),(1508,229256563433501),(1509,7261870196599025378302320429162534),(1510,1040441476293132342),(1511,63145550647122476797166260155119796292),(1512,121509458256037),(1513,257522057164172478927826354196),(1514,900799097895395409),(1515,9335097462319832473769),(1516,1720444882952634419),(1517,1148550411231879313),(1518,633902378470275652120437309614),(1519,1108003719926767639),(1520,1067476821644779680),(1521,936835043887792261),(1522,189339731877810508384467087406316076206307179669921813),(1523,16913473660),(1524,93696104744499372399837215),(1525,287221736446443471758726299680),(1526,14020088513050473963612),(1527,9445881521099398504670),(1528,14020088513050473570349),(1529,9298023808193998979227),(1530,113260906021007),(1531,67101286662874168734933134),(1532,19647332212727234408218646),(1533,8302025743298712887456),(1534,16711942240),(1535,1441240395807178812),(1536,123158724870231),(1537,136352864600161),(1538,9445818464106941358256),(1539,8781695141206782714022),(1540,14093884496544566927454),(1541,314470926191642825358326612016),(1542,5030607103040759198264794079887496),(1543,1144032512986611838),(1544,1121523316177813670),(1545,9076811512392852299974),(1546,1108009218089869510),(1547,118210789040275),(1548,1153045214430617760),(1549,9187509987384724340872),(1550,14093884496544566927422),(1551,314470321470415540720478142508),(1552,14093884498192089145375),(1553,886403456061535570322036416582),(1554,9445872500153832251552),(1555,13909376490421583495190),(1556,9445746393866908729503),(1557,9445818456958974943392),(1558,9445818456958303469725),(1559,9445746396066401747101),(1560,7379517371482253041727),(1561,1085491216597000332),(1562,9076870068535266418886),(1563,9445872513900143747260),(1564,92369446150165),(1565,9445881518900173889726),(1566,98966516703367),(1567,1067447680156934276),(1568,1148541614467629206),(1569,1044949476249747601),(1570,14093884496542821785631),(1571,767600205018338591858888204310),(1572,1071983720276877513),(1573,8560329696077853819015),(1574,1148541614467727510),(1575,111225861422538290866479152),(1576,9408965512753543241791),(1577,96718751334932020552007711),(1578,125356406153333),(1579,72846082459336082153635976),(1580,139650191532151),(1581,62871706577752443885592712),(1582,1080989268317249641),(1583,8412616116501197168692),(1584,633902378211998707192077582498),(1585,136353804632183),(1586,9298185943824139755625),(1587,9261364533069014925476),(1588,14093884496545103724606),(1589,287228385649131817761157406740),(1590,14094388902452215595070),(1591,6493974569610130817105),(1592,9445881522749001416894),(1593,111225344864159682825683021),(1594,1130538760830238870),(1595,7932901679850289528979),(1596,7010555477762455486575),(1597,2576153250165031468994611160285204),(1598,76473782561670216627486877),(1599,77380144799411770892746909),(1600,1080994217999442092),(1601,77078171589914098054824056),(1602,9445872510600199241915),(1603,9408947481311798935711),(1604,13577312602188096593959),(1605,1013429776953188487),(1606,38385793119740276307787798),(1607,1148536116574019785),(1608,9150589481488032718968),(1609,981897982156210240),(1610,292173496529775496914805170198),(1611,11806425149670294814737),(1612,314474553374930038865783070751),(1613,1040455223410417811),(1614,981897982156111924),(1615,14905446628856175190060),(1616,1040455223679312073),(1617,999917328266420359),(1618,14020097521898996146236),(1619,968387732626989206),(1620,14020088509750529458235),(1621,9408965508355497582782),(1622,74961333834901890245099640),(1623,14093884496544902029359),(1624,9076766473646994022559),(1625,72845344589573134576918664),(1626,9408979023553701462238),(1627,68916446482413364322640007),(1628,9408979023553500004542),(1629,14020088509750529499195),(1630,59489443474633438990124932787513712672),(1631,299617157098871729127997325380),(1632,77380661380308928101482672),(1633,107598678076773038438522948),(1634,1139547610426384585),(1635,14093884495993535733819),(1636,1085493418036633764),(1637,9408924972110828986569),(1638,2576128491667288936085707345477676),(1639,77077913371529712034717864),(1640,11806488233050628382752),(1641,633901773896676373163666931885),(1642,108312969494662),(1643,122060220710935),(1644,74356870862035935812698271),(1645,118210788769887),(1646,118207567093831),(1647,14093884494345342009403),(1648,9408979023553701355727),(1649,1616858794599284840),(1650,981897982156128310),(1651,12064648055249806393410),(1652,981902380337037398),(1653,4259615214973086965939501976721855834537443372),(1654,9335169515514481582200),(1655,1080990362929848399),(1656,15237582613718174720022),(1657,15237582629114894598206),(1658,42540427928839040193735156154470211637),(1659,2535581006341135292622127065735221),(1660,8560329699926614810760),(1661,8892371093253386739848),(1662,9150670547930928717944),(1663,314474553190408538990576066592),(1664,2941239),(1665,122408425186410819356295234),(1666,14093884496544365264951),(1667,38388006873149807692054560),(1668,1135026966690889852),(1669,314470925933311831188131192863),(1670,70126220933327874010955926),(1671,1080983771162443888),(1672,262463237744553761983627837444),(1673,8560226111637156855941),(1674,594281344819665938696702656648),(1675,1040453574143320214),(1676,8560316181430479683716),(1677,9445746397715132317841),(1678,1080995317645164735),(1679,999917328266616967),(1680,8523395679379461947524),(1681,1387144422915194909),(1682,14362935417),(1683,74357424408490929508958408),(1684,1148554810553671881),(1685,1144046262788169902),(1686,93696104744499372198453270),(1687,11437445232199360462895),(1688,93696104915636158038458375),(1689,140202431144134),(1690,77078097884011393944461510),(1691,14020088513050138124341),(1692,1076486768202145926),(1693,122608969900183),(1694,9445746397715132653728),(1695,77380587521267340630360223),(1696,2576175539736601708340871393149008),(1697,549707643026093256057979797638),(1698,557139212270719285252192338054),(1699,77380144848956864486310063),(1700,905315893877219460),(1701,14362673273),(1702,1035947774888738918),(1703,14094316844858177691710),(1704,76473782561672966145056988),(1705,16644374601),(1706,14362673225),(1707,9445872513900143747292),(1708,13423149177),(1709,16644636840),(1710,118208775512118),(1711,1108007568553951415),(1712,1080989266169765993),(1713,15033761913),(1714,14362673249),(1715,16644374625),(1716,111225344855152483302383633),(1717,7785431311700773118084),(1718,1085491218744901801),(1719,14093884491596093440062),(1720,115457101755155197662339103),(1721,1035937876733272169),(1722,1080990365681393769),(1723,92369514045574),(1724,9003096605238333579428),(1725,1121526065091354820),(1726,1121527164602982497),(1727,77380144848956865694474416),(1728,107598678099293235598630948),(1729,9445818456959444656288),(1730,118209647952019),(1731,3088695),(1732,1108007568822427798),(1733,4462669916623847844076646281920645),(1734,8560329696078257004680),(1735,1153045214564941983),(1736,9445881507354093740240),(1737,1896081971496255592),(1738,11806353092076257116189),(1739,138003609215111),(1740,8781695141208057897161),(1741,8302025743298712903840),(1742,7933032307332180639879),(1743,1855549574849921128),(1744,1108003719927685270),(1745,905310946343420049),(1746,2474746160557239841457292339200020),(1747,905311496099233927),(1748,1153058410180968679),(1749,1153058410180960457),(1750,292173496603584993957834391574),(1751,9187518998432538239112),(1752,108207678930658481849253958),(1753,14093884498192558989367),(1754,1153058410181042407),(1755,140754200355045),(1756,119860593524904),(1757,1108007568553951367),(1758,999917328669073543),(1759,11806353092075787255839),(1760,609136020754357694537387278470),(1761,9187577559523157352663),(1762,9335137996365948010660),(1763,1108003719927357575),(1764,42540468506039163069175575578894827677),(1765,73753182904656193364926645),(1766,4259615217133407037068699517697311712884391967),(1767,1139534415682830529),(1768,633902378359595187678180262094),(1769,633902378359608698477062373582),(1770,5192928283521914457924095165669535),(1771,11363757332347545362452),(1772,93091568047714663261249556),(1773,67),(1774,77380144857966262831538351),(1775,8560329692229227577479),(1776,123709488226439),(1777,126035018231857714196570165),(1778,1013428127148531847),(1779,1085493419378811013),(1780,1013416030306050078),(1781,9003051565391419875492),(1782,8302025739450421870751),(1783,8892375602350102446216),(1784,11806488200064943972400),(1785,9408852908469007302810),(1786,1153045214564843665),(1787,9335137994716412084412),(1788,7932955736241568268438),(1789,1044949476249731241),(1790,9445872506202152755387),(1791,9371954918370355814558),(1792,1693419988264484965),(1793,1148522919883980959),(1794,9408663734191356371094),(1795,11806479192865823432736),(1796,1144046262788145329),(1797,9408911461862038323398),(1798,589329584920792349826102902918),(1799,7084410015749225414812),(1800,549711269803552101045015560334),(1801,604186074354943536044875022504),(1802,309519165997544756919495245870),(1803,93091568245876895357747245),(1804,59243416400319521383055493),(1805,1080990362527146057),(1806,14020088505352482988085),(1807,3568538478916780642102079643193135147400708102),(1808,9003074085041039228965),(1809,14905446628856040955950),(1810,122060220711095),(1811,15385147558008279416877),(1812,131957436235919),(1813,1135012671898681519),(1814,756690507694350397),(1815,77078356169914583492591688),(1816,1108003719927611575),(1817,14020097521899197136925),(1818,1711436585663037531),(1819,314473344264642967556124303389),(1820,1148541614467629239),(1821,122060220711071),(1822,1035941177416278183),(1823,11806208975238779363357),(1824,77380144848953015792959657),(1825,9408979012007554154656),(1826,14020097521899197530172),(1827,1008892638194090080),(1828,1400686012485501032),(1829,1085469776657326242),(1830,1035941177416278159),(1831,2150098843603384418180325745795078),(1832,14093884494345342033979),(1833,123705863176220),(1834,8302034753246343725201),(1835,9261373532570748764310),(1836,631423777755100336306609701014),(1837,14020088509751603486811),(1838,11806488200064943783967),(1839,14020088509751603191861),(1840,2150158270771006118243477641109550),(1841,14093884498193834369118),(1842,4686036011203080994878),(1843,11806425149670295044141),(1844,11806479219254303899693),(1845,18777495598732707710884520403124232236),(1846,32040297616812779986280454),(1847,8744801638765309755528),(1848,73753035317191154398240964),(1849,131957302001805),(1850,4462635249165255850931743800557700),(1851,1441256894924070972),(1852,68010268698575905854390288),(1853,14905541226988472623148),(1854,549707644132933932576710770832),(1855,63477898215840277688793395428265082942),(1856,36906350815274504951270823806374788791695585722374),(1857,1139503072755245076),(1858,1324114369768120326),(1859,115457101795695841719599151),(1860,76473450434700800018735264),(1861,1157557610485874752),(1862,945882908765622199109221318703),(1863,111225861386506744799698991),(1864,5111761501465224958596606862622853),(1865,8301958181607116439685),(1866,1824030971037630470),(1867,9150598491985956544632),(1868,9150598490336890331256),(1869,9335137992517052792977),(1870,76473450434699699634307231),(1871,68010157747890537482051728),(1872,5192928284428498061084937889882270),(1873,9335178533710396661980),(1874,67101913924231918769062030),(1875,8523422693281114529927),(1876,1044949476249239621),(1877,3023169),(1878,7748791630851748451635522859499567),(1879,2576145827664095567139441553227780),(1880,14093884494345342009395),(1881,1112516666678870180),(1882,1013431426018943123),(1883,1148554810553598177),(1884,8449527630047342829733),(1885,77380587521257992566857885),(1886,712756),(1887,9408979015306290381007),(1888,1013431976714641553),(1889,9408956494009484279928),(1890,9335065932723052249140),(1891,940927521757234856727415267378),(1892,42374213577184149730500987348122329238),(1893,1062975419631083653),(1894,74961702832839809687953528),(1895,589388335341408688096406873113190549569542),(1896,614086268979254247680733782037),(1897,9113736533433640059013),(1898,4612172442924828999709),(1899,309517049787010571166598676524),(1900,9445818456959310471328),(1901,77380144848956864352297136),(1902,74959304481358209885454456),(1903,1400655221797306397),(1904,17614360195764928077432756408097587204),(1905,111225344864159682556985361),(1906,124523528879920603478753297),(1907,11806425167262682431505),(1908,837766848812695697),(1909,9335169517714511872120),(1910,77380587624817691030454344),(1912,9113637413006729183379),(1913,115457101755155197461012511),(1914,1013429776953188485),(1915,9445881522749001294014),(1916,633901772974235567993786794144),(1917,1153058410315161801),(1918,8560320698774204096645),(1919,74357498236005667501695111),(1920,1139532215585407133),(1921,8855464099249048592480),(1922,9003051565391755419781),(1923,74961702832839809553735800),(1924,1139547061609234532),(1925,981897982156275784),(1926,1035920281392980069),(1927,8855473108647326589028),(1928,9039904516195933970589),(1929,41209272787190440511231328546531483668),(1930,9335151509363181977757),(1931,1044962120431427623),(1932,67103463518288104782012566),(1933,9445746396615621025951),(1934,2150098845719558045365482201071620),(1935,9445872513899338244253),(1936,307042076661112990063823175724),(1937,1153045214430625949),(1938,633901773896676373164203933905),(1939,5132024103121443053809331965591699),(1940,1387144423049437213),(1941,122105677222655503727239217),(1942,604184865318429932429323190405),(1943,11363739317949035880468),(1944,1153045213558153375),(1945,74357719601440902302277839),(1946,8302016732800721682577),(1947,9187577554574884798590),(1948,9445881507353221210272)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bbe1888c6b1651 0x6fc79dc91f13f2 0x3bb44a18329036e 0x131c74184c514aa) (w 0xca618189c30df6 0x4d40438f0707d9 0x5b40b380ff0066 0xe92783c0791442)) (q (w 0x3a9e2ff8f071d4e 0x221449884ad0b9d 0x12b646d88d5104e 0x12ac2dc8d011261) (w 0x17542568d6f0952 0x12b61a485890cb2 0x282c68c81171441 0x3e43e784af077a))) (q (q (w 0x122c25389430a6a 0x277c58d8a8b00f2 0x247c28b8ea6822f 0xeea680c3050622) (w 0x109605d84250066 0xa0447d847f07da 0x45c680897904f2 0x1bec03c84c514aa)) (q (w 0x17fc4ef8a8b0692 0xc0c2638a331d06 0x2edc188891e9d4f 0x29b47538195036e) (w 0x277c1508349095a 0x1eb454189f905ba 0x29542c783290f52 0x2c6c5458e83098a)))) (q (q (q (w 0xca618189c30df6 0x12b67768cf51e25 0x3c1c07f809f0749 0x1254202409f80f2) (w 0x15b42e588bd03f2 0xfac39f865708ca 0x236c1de8c450efa 0x23443e78827095e)) (q (w 0x27c4a1853501f2 0x2604782858b1742 0x18243818b1b00f2 0x2a2c16e89df0692) (w 0x2c4204fc5170f52 0x16cc2068de30e8e 0x24941f9868d0d1e 0x9c44a8279094a))) (q (q (w 0x20240ea82131092 0xaf40f38e810f8a 0x228c5d480f51a5e 0x235c413881b10aa) (w 0x1bec24588db11a6 0x9e32c83490542 0x574326864f1ce9 0x1cfc2918c7d1d82)) (q (w 0xf40138c1d1ade 0x250c78383a501ce 0x145c04f8a6d1a16 0xc1c1878311123e) (w 0x29dc2458755060a 0x182458d80791432 0x2a0c54583490542 0xb744ef84ad0f52))))) (q (q (q (q (w 0x29843818a331d06 0x131c4e186fb0652 0x9e18184c514aa 0xa6c04782430425) (w 0x79c07883b1075a 0xfb41f580bb012a 0x11fc05c8ba91262 0xa0440888fb1536)) (q (w 0x25e415d894304f2 0x1ea4541802718d6 0x2a2c03c8981095a 0xa8430487030df6) (w 0xca453082dd13be 0x29542638a331d06 0x2aec18189c3098a 0x6fc79d8942804f))) (q (q (w 0x1bec01381ad036e 0x3a0c2628a551386 0xad475e40278606 0x3bba013c027013f) (w 0x250c74189c30df6 0x6dc48f87971dda 0x9c71781bf13f2 0xc0c2628a55098e)) (q (w 0x181c1f44027813e 0x1314600409f8762 0xca603381268607 0x2c1c75d838f0ab5) (w 0x6dc2bf8c19132a 0x1bf43d284a70a2e 0x36c4d9438f898e 0x36c48c43f39222)))) (q (q (q (w 0x241406d8ac6881b 0x2f1c013838f095b 0x3c8c34e8952871f 0x1d2c3d285170ed2) (w 0xdb23e7c6fd1d6e 0x21264228bdd05f2 0x37544248c3915f9 0xb841758dab0c16)) (q (w 0x1c8475b87cf07e6 0x2f1c3d2838f0e96 0xb9c01384c70dfa 0x1f3e2768164871f) (w 0x2aec4948d0b1345 0x26344ce8ac71d76 0x25843d28db71352 0x12b44ca82e10a2e))) (q (q (w 0x2f1c1c78027098e 0xbac6e483f2895b 0x129c25687211df6 0x131c5e387a5004e) (w 0x1dfa1c7c2e7071e 0x3a945d644ad8cc2 0x254e318859491a3 0x34ba1c7c38f1349)) (q (w 0x2bf61a486651666 0xe3a599c7a31b69 0x148c5f24bad85da 0x2f96413893097bb) (w 0x3fc68081871919 0xb7403c80d3022e 0x247c0ba8a8301e2 0x38bc545834901b6)))))) (q (q (q (q (q (w 0x29545698ed1023e 0x13142638a33004e 0x2eb41c78b291576 0x35bc5ee8942822f) (w 0x247c0ba8a831a16 0x209c46d834901b6 0x47c7178a8b1262 0x295476880f11652)) (q (w 0x131c5198027098a 0xe3c5d68ad31576 0xc9c3dd816c830f 0xfa41f587f508fe) (w 0x12bc3be83bd0cae 0x3fc5eb89430a6a 0x45c3818f050b16 0x236c0c38a6d0bfe))) (q (q (w 0xd2441288270f96 0x145c7178a8b1262 0x3b4448f80f1023e 0x2b4c55d8c6301b6) (w 0x122c25382dd1652 0x131452a802701a6 0x2eb42638a3300f2 0x3c344cd4027871e)) (q (w 0x26542f2899a822f 0xf7c20c83b6830f 0xede2328dec871f 0x2632245c4c9004d) (w 0x2ee433b44af8692 0x175c53846779c96 0x175c4dd47bb94ca 0x2bfc52647cb9372)))) (q (q (q (w 0x2bfe06e8f1c8feb 0x1c145ca8c850451 0x25bc2eb89729653 0x17942eb8a2a975b) (w 0x28a42ef8a5a9773 0x2d1c7874bb99772 0x1b64365876c968f 0x27042ed89ba97bb)) (q (w 0x311607889309803 0x321651885db1455 0xc3c73d84ad100d 0x76415244ad860e) (w 0xa9637c8625056e 0x201a256cf2b0959 0x1e5452c46258fae 0x3cac1c247d78f52))) (q (q (w 0x9941144cf58702 0x342e15182ba9a03 0x25e26e4c47f07d9 0x17126eac30f04fe) (w 0x125400d4ded9c96 0x39d61988b2e892b 0x16273dc28111c5 0xf4e1e985d10892)) (q (w 0x262a740c2c505ad 0x2540594e8385ba 0x3a96242857c812b 0x5a753c2e91065) (w 0x339275dc419087a 0x202444d4ebd88ee 0x35e63818d789137 0x3b4610c821d06d9))))) (q (q (q (q (w 0x11ac74484470d4d 0x3bbe29e8bee9ddb 0xfaa191c3230c91 0x351c114464988ce) (w 0x1b643a78bd71c96 0x15ea6a3c6050c86 0x386c6424f0788ee 0x386e232857a990b)) (q (w 0x372a786c43d0b8d 0x355c58789610db2 0xdd24b0c6010c86 0xe721baca9b060a) (w 0x17744ce4dcb8812 0x160a787c9a3132a 0x151c75f4f138a92 0xcb61968b289d7f))) (q (q (w 0x8a2448c1bf1121 0x9fc64f428d851a 0x2b02594c3870702 0x36e21dfc65b077e) (w 0x1f7264fc47508d2 0x11a46c64f2b867e 0x20a47118b2888d3 0x36362f38a369653)) (q (w 0x3cee4ee85e7139d 0x3cf620e84190b49 0x3cfe4f885d713dd 0x3d064f785e513d1) (w 0x2a1a7a1c5e5122d 0x179c48e4d8d9b1a 0x177c4f44f459222 0x441ce4f4793e2)))) (q (q (q (w 0x29c42ef8a369e93 0x26ec2ef89b29e97 0x27dc2ed89f09e9b 0xd3433287789e9f) (w 0x37a66f4898e9ea3 0x25027a9c1bd0af9 0x38fa78dcd0f1e36 0x12a46b74e3f8622)) (q (w 0x9fc6274f558b9e 0x22045588f549eaf 0x119c23980109eab 0x39560dc8e549eb3) (w 0x313a480c9011429 0x285613f830f1c2e 0x7fa7adc2791be1 0xcb27aec6d70dc2))) (q (q (w 0x26a2196c2270446 0xd443bd44af895e 0xc1c15c477b8e92 0x8ac3fc81d90fba) (w 0x3ec27086f903de 0x206c5d380f50596 0x173207dc2a1104e 0x2f020f7c3c90bfe)) (q (w 0x22d439b4f5f8626 0x26f469b89f29ec3 0x30d63368c349ec7 0xe627b2c6cd0971) (w 0x1a040e04f67805a 0x70610c83f708e6 0x34da295c52b0acd 0x195c3bf4f698c5a))))))) (q (q (q (q (q (q (w 0x376c3df893e9ed7 0x1de43428d36927f 0x204440d8ab1119a 0x1bd415082bb12f2) (w 0x38827b6c7190e82 0x18b44cd8beb0b16 0x2ec469b88e1029a 0x8aa0a6c7410dea)) (q (w 0x24c45d48e870082 0x233446088271562 0x3db406a80d9029a 0x1d042788719133a) (w 0x1e6c3d789a91346 0x376c4d389051332 0x22dc39d873905da 0x26620a6c8cb0542))) (q (q (w 0xbb40a684af1d6e 0x536170873b0e72 0x1e2a480070af9 0xb84176814d1319) (w 0x1b1c3698a80829b 0x38863cb89708a93 0x31c17d81550281 0x54c01d41558306)) (q (w 0xe6c10e824b048a 0x36ec32883df07c6 0x1dbc36387030972 0x31c0c181550eda) (w 0x60e755868e82a7 0x19641408349070a 0x290c4778a3d13a2 0x1c9439382bf13d6)))) (q (q (q (w 0x36ac23e8f251df6 0x1bf43b4862d089a 0x9dc00a8228843b 0x12ec3978e3d07b2) (w 0x363a122c4011b12 0x89c0a042778a1a 0xcca0a9c0c702a6 0x334c17d85ab0582)) (q (w 0xf7c1f0876d1e4a 0x12f425d86c70da6 0xfec2488b5502a6 0x15ec23e82770e9a) (w 0x54e286857f036e 0xafe19982e5132d 0x1b1c3b68cd305f6 0x4941f442c186ee))) (q (q (w 0x162c2ce859f07b6 0x10043b48f250dca 0xb744cb41258e9a 0xc444ad83db93a2) (w 0x28ec4da85e101b6 0x167624587030e0a 0x50415680130249 0x1db466982fb0666)) (q (w 0x1674277874d07f6 0x14343a683fb0582 0x290c0db891306ee 0x265a092c47d0916) (w 0x27442ed8a3d0182 0x292406d8979115a 0xbe41928c71136a 0x122c52186ed0446))))) (q (q (q (q (w 0x3c9466982bf060a 0x13cc36a86cd0eda 0x24dc5218281024a 0xddc0db81531226) (w 0x15fc0ca874d07f6 0x15ec23e848b04ee 0x54c59c40c18a1a 0x14342bf855d1b9e)) (q (w 0x54a060c48b0182 0x11fc06088ef1b9e 0x306245850d0af6 0x50425d801307b1) (w 0xf62092c2fb02aa 0x1b1c69342ad9b76 0x26ca092c1250eda 0x30c45e683f316ce))) (q (q (w 0xec0ea84d513d2 0x1a7434b84051c1a 0x1dbc113832d011a 0x46408e814117ba) (w 0x3c406381550216 0x4943978d891b76 0x373c13b849116aa 0x121475183b5036e)) (q (w 0x10042bd857f037a 0x3041fd850d0e9a 0x1db2046c0c11a4a 0x65437e821d0716) (w 0x54c52240c188fe 0x15ec2bf874d0182 0x14346e7808d0916 0x4665bc8a448183)))) (q (q (q (w 0x277c1508edf1261 0x50608f8d88823b 0x12445aa81250e5e 0x2340db80c10232) (w 0x15fc3a684010916 0x261a046c2770a1a 0x1b345de40c18622 0x2063128080824b)) (q (w 0x26d20a9c53b0119 0x9c52241558916 0x8761e184b8804f 0x330a13bc5411c35) (w 0x174c47442bf8d6a 0xc961d38cc28583 0x265a199c70d1491 0x150410e438b8916))) (q (q (w 0x1f94016839c843b 0x11941e1821d1a3e 0x3a1a277c5410e66 0x150469e459d86b2) (w 0xe645d586288b3f 0x6c0088d0f1a9a 0x1ccc7184625802e 0x1a5e2458ce88ca3)) (q (w 0x1cbc25c86df0ba1 0x2ce636f84b88d3b 0x2f3638185ab1d66 0xf625eec72b1769) (w 0x2aea638c439002e 0x26ca669c3771ab2 0x11e46dc4d0f89aa 0x346e2a08d1a9a3f)))))) (q (q (q (q (q (w 0x273a55ec6c71579 0x1bbc39b4d2789aa 0x3d92613c2a1184e 0xba46694d3d8d8e) (w 0x25d639589749b1f 0x54c61282e91b71 0x1eb40df8d8f0b3e 0x31d63688c749b1f)) (q (w 0x31d455e8b150ed1 0x1d743578760962b 0x12fc27585588d5f 0x197c3be475d8976) (w 0xf3c7054dab8a52 0x43c1cc4dcf8cea 0x18bc2d74e0d822a 0x32ec4014e1b8c6e))) (q (q (w 0x1cac2a185be9c63 0x1dc43a587b68b7f 0x1d44d94edf8ede 0x15c5204f2591ca) (w 0x353c25e405791ee 0x290636886db0e7e 0x2d6e0a98b5b1e15 0x1b5c6a7c6e30971)) (q (w 0xe6c1ce84b89ecb 0x3dc617688329edf 0xcf41a485bf10c1 0x3dd624589d09ee7) (w 0x1cda7bbc4c913d5 0x20e454d8b430d5a 0x225432046ad906a 0x116463946419012)))) (q (q (q (w 0x33ce679883498e7 0x16aa7bcc311007d 0xc4c01f4f7b8bde 0x1d143a18e149efb) (w 0x73c0e985cc9eff 0x74e4b3872f0792 0x3e062a8854d1939 0x2cec1f28dc71ecd)) (q (w 0x36d27b3c3c90e5e 0x143c2044f838f5e 0x3c00c8f709f0b 0x941154f87802a) (w 0xdfa7c4c041017e 0x3e1c4c04f8b8626 0x35e63218d789f0f 0x5400780191065))) (q (q (w 0x3e3e26a884c9f1b 0x3e4600a8019001e 0x1de27c2c5151f09 0x1ba43a0870d1586) (w 0x2b3656685389f27 0x2f727cac2e51065 0x11e42be4bdd8a86 0x3e6616e88329f2f)) (q (w 0x647cdc5ff1065 0x74a7cec015001e 0x3e444b98f9d0992 0x3e762648f869f23) (w 0x540078f95129d 0x19342d64f9f8032 0x15342a884089f43 0x3c00c8f989f47))))) (q (q (q (q (w 0x14542c64f99802a 0x3e96269896a8b1b 0xf6451080ef0b1a 0x5400780190976) (w 0x3be1fb82b50b62 0xa8406b80dd0011 0x3e340778f909f4f 0xdb41b78555020e)) (q (w 0x8847cf8f99044e 0x647c38f9d10ce 0x3e92077c015001e 0x8841b680ef035a) (w 0x3be7c38f99044e 0x22dc4998347176d 0x25ac2df81ad036e 0xa84376819509a6))) (q (q (w 0x6400a800f10d6 0x258c664886286df 0x642ef85db175a 0x16c40e68015001e) (w 0xe4c5a88780975b 0x26244b583491a06 0x257459787950f52 0x2c421c9c40b12ee)) (q (w 0x1ae43a385b90866 0xd2460e86591ade 0x22923c0c97712ba 0xd1c0b48ee7010a) (w 0x25ac2aa89330292 0xdbc3a585bf0f22 0x19f43c088610e56 0x388c404839312fa)))) (q (q (q (w 0xc3c4c289030a32 0xc141898311060e 0x25dc113822112b6 0xfec20583f70b62) (w 0x22c45588881107e 0x1cdc45d88271a5e 0xa84376870f175a 0x6400a800f10d6)) (q (w 0x15543958cb88293 0x2fa45d4892710c2 0x1f141c981eb0cfa 0xc3c71189851012) (w 0x641828313060e 0x25741108015001e 0xdbe1fb85b112ee 0x76c0f582df0599))) (q (q (w 0x257440187f30f7e 0x395a16fc70f12ee 0x28842aa8ec907b2 0xd1c0ca8927156a) (w 0x219c395837f070e 0xe4e00a8019001e 0x7ac054816f1f4d 0x1cc0428ba70162)) (q (w 0xb7c452833f0366 0x88413c822d0502 0x2e6c7c683f712ba 0x374691890306de) (w 0xa84697814901ae 0x209c45888811562 0x2eb439b88bb1036 0x219c7c8870f01de)))))))) (q (q (q (q (q (q (q (w 0x3e6443586ed109e 0x3c7c38f9d1f3e 0x218233ec019002a 0x25f433e8df10726) (w 0x20fc7c683f70b62 0x348c481836f01a6 0x52406b80dd1036 0x220455882a11a5e)) (q (w 0x1cdc45d88271162 0x21ac0778bad0dda 0x3e744338f9f1f32 0x213c7c38f910e1e) (w 0xe4e00a800f0032 0x3e9c16f874902e1 0x37c41c081eb045a 0x25741a489311752))) (q (q (w 0x240c1b78b9b107e 0x52406b80dd1a46 0x220455882a11a5e 0x22ec40d88271162) (w 0x1c3c0778bad0e6e 0x1bb442788671f22 0x3e747cf8f9910d6 0x6400a800f1f0e)) (q (w 0x66c407828482e3 0x7ac7d387bf0cfb 0xb7c19f8ba70702 0x2e6c41f895d045a) (w 0x374691890306de 0xa84697814901ae 0x209c45888811562 0x2eb439b88bb1036)))) (q (q (q (w 0x219c7c8870f01de 0x3e6443586ed109e 0x3c7c38f9d1f3e 0xe4c3418019002a) (w 0xa5c03982128f03 0x51c4b780a50c0a 0x249c55a84e10aaa 0xdfc19f834705be)) (q (w 0xe4c0b888610f02 0x374481836f1736 0x34bc0a48d2301ae 0x209c40d88811562) (w 0x1cdc45d88b1107e 0xfec7c680ef175a 0x8840e781cd07ee 0x219c7c8870f044e))) (q (q (w 0x21ac15086ed109e 0x3c7c38f9d1f32 0x3be7cf8019002a 0x1cac22284491cb1) (w 0x5c66c484088293 0x1cac7d181910292 0x6544308927156a 0xe1c6f8833d068e)) (q (w 0x64007886706fe 0x1cac0b842df802a 0x5240a341719f46 0x21847d181710802) (w 0x3c00c833d0692 0x6420a3c227002a 0x1e410941498292 0x34c4ad85d31296))))) (q (q (q (q (w 0x65426a89630dce 0x249c55a81470702 0x219c39a81cf039a 0x3bc16f8279056a) (w 0x3e747cf8f9910d6 0x3c00c884f1f0e 0x18241774147802a 0x111462183e70776)) (q (w 0x11fc03a80b90152 0x5c61108015001e 0x66c4b588a51f1e 0xd1c1c08195033a) (w 0xb7c13c814702de 0x21ac15a884f0e6a 0x3c7c38f9d1f32 0x3bc7cf8019002a))) (q (q (w 0x3c46968ab4828f 0x258c4a5896b11be 0x240c06985df09a6 0x2d0c6918f2f0e6e) (w 0x20dc41c8a9b164e 0x3e443878147106a 0x21ac15086ed109e 0x3c7c38f9d1f32)) (q (w 0x51e7cf8019002a 0xa0412281711149 0xb2c56b80f104f2 0x22ec45c88271146) (w 0x25f432c85db0e6e 0x1ea422689890d02 0xdb4054857d0f2e 0x10245cf853b02a6)))) (q (q (q (w 0x1cd411382210436 0x3dcc7c8870f0b62 0x54007886b109e 0x5c60db85170032) (w 0x321425d80f1184d 0x366c2a08e8917f6 0x3dcc28b81b702e2 0x3e4438785b1109e)) (q (w 0x21ac15082b50dda 0x5c600c8015001e 0x3e920e6c0d70805 0xc444c2890302e2) (w 0x3e6407781470626 0x3e1c7ce88671f3e 0x540078019109e 0x350c222818a81df))) (q (q (w 0x10e41ec41478976 0x3c00c8ea682e3 0x160a007c0ef002a 0x337a00ac7a10a86) (w 0x19644bd401986a2 0x16ec1e085b88437 0x74e7cd81d28443 0x15fa0d8c1b11851)) (q (w 0x2f146f842278836 0x91637487410692 0x12e216fc47f1775 0x41c5a6436f8e4a) (w 0x309c7ca88988727 0x3164078884d0bce 0x12ec7608a1b10d6 0xe741cd836f1c4a)))))) (q (q (q (q (q (w 0x100e28b8775001e 0x179c785847f07c9 0x33c445887370ba6 0x22f22ddc7190dda) (w 0x21ac2dd87819ee2 0xe6c20280f10216 0x3c1cc83f907fe 0x2b0c779480f8a46)) (q (w 0x21c437685db109f 0x1c2c392872f1436 0x100c291880f097e 0x6640cd801d114a) (w 0xe6c20283931266 0x3c1ce83f907fe 0x203e2a18f6e8807 0x3c20188610e56))) (q (q (w 0x176c32c8f928807 0x1cac438886110cf 0xdbc50d84b90e5e 0x2144007839d0736) (w 0x176c6c949038806 0x286c43888d50dd2 0x1c2c392872f152a 0x16ec17388bc924f)) (q (w 0x236c41389311132 0x3c4085886b1b66 0x66c4528927097e 0x150c2a288611266) (w 0x100c42889030a46 0xffc1cd8399080a 0x100e007839d07f2 0x3c1ce839b097d)))) (q (q (q (w 0x1c942698a1a9207 0x85c0ce8ab51206 0xfe41ff84050806 0x2182201c4a7001e) (w 0x1ccc395886b0692 0x21ac65889329207 0xe6c4308349069e 0x100c481800f073a)) (q (w 0x2ad42aa84c2924f 0x24ce253819d1266 0x85a4aec4f90eb5 0x240c4938933101e) (w 0xffc1cd84050806 0x100e007839d07f2 0x203e395800f101d 0x249e15083131b59))) (q (q (w 0xffc40784d3042d 0x203e007840507f2 0x24ce35984ff0eb5 0x10141ff880f0f01) (w 0x3dba407c00f07f2 0x16ec45249638aaa 0x33c441a83850502 0xffc1cd8399080a)) (q (w 0x2184201800f07f2 0x15644358781101e 0x12fc07881070216 0xfe4407839d0736) (w 0x148c007840507fe 0x2d0c37687368807 0x176c6b785bb91aa 0x1c943978a1b10e2))))) (q (q (q (q (w 0x218429184030e16 0x335c1654403901e 0x307445d86bd104e 0xe6c2ed85bb12fe) (w 0x21843868403001e 0x1c9445e45bb901e 0x1cbc43588710b76 0xfe42018f6f0e66)) (q (w 0x100e007840507fe 0x240c1a78ab5097d 0xe6c40788610806 0x100e253800f073a) (w 0xffc2018ea71925 0x16ee00783f9080a 0x17342e3826f0cfd 0x203e41682208f03))) (q (q (w 0x7fa328c65110d5 0x1324674486b8bf6 0xffc20285bb10e3 0xfa2452c00f07f2) (w 0x229445e861100f2 0x3c2c1cd83991066 0x3c1fc83ff080a 0x21ae391886a914b)) (q (w 0xc3418f8ead1621 0x286a186c50909f6 0x33a44528f71099e 0x10141ff83f90b76) (w 0x14ec6dd43ff801e 0x13ee0df8ad0899f 0x1d443a986771c15 0x2fbc33585f90db2)))) (q (q (q (w 0x1e5c04645098f3a 0xf947388a808b77 0x1ff418688e08cef 0x2a74317874110ba) (w 0x228c4588ab11166 0x97c65e430d9172 0x447b8425f8b12 0x14f42388c8b0036)) (q (w 0x1e6c2bf8c190b0a 0x17e02f80948ea7 0x30d2452c3c515d5 0x10fc0584903879e) (w 0x153c6c4443f8176 0x1bd41898bea92df 0x25f635e88e092ef 0x25fe22184470975))) (q (q (w 0x304a4c2ceff03fd 0x19fa4c4c72f079e 0x18dc3574a2184ea 0x90c417431f863e) (w 0x7ce0d281f28487 0x2a060b28bf302d9 0x2b4618c819f070d 0x1c0c6bc8eb914d1)) (q (w 0x113e2278456969b 0x3dea22bc53b1b11 0x18a25d6c6ff0b16 0x182c45446298792) (w 0x2fce37e8f08978b 0x24fc6d984370ef1 0x9406a80411562 0x25dc5db8dad106a))))))) (q (q (q (q (q (q (w 0xa845c28cff0702 0x1bd41a487190e82 0xd1c554493f8632 0x304e3ce8cc09553) (w 0x12fa613c64b1db5 0xf0c0084c358202 0x2e940144bab9756 0x1cbc5eb81ef1132)) (q (w 0x1c0c2c58f0515b2 0x174c50b898b1802 0x1a0c0aa8ad30053 0x10ec20d8c9c83df) (w 0x11b464e4ba589c6 0x10e425d4bd788f2 0x150460c857b023e 0x32e637188569963))) (q (q (w 0x32f61fd85151b15 0x2a2660c0e7024d 0x47c55b4cd784ea 0xbc05d4d2d8b3e) (w 0x382e1a78b889b17 0x1d0454b8ab317d9 0x1f4e1a387d29caf 0x396608481011131)) (q (w 0x159a738c8830b9d 0x181c1fe4ea790da 0x14943a38c089d73 0x1496421882d100a) (w 0x3dba407c80f1005 0x4466908111021a 0x20b641388851795 0x30ac7628ed91939)))) (q (q (q (w 0x11dc64e4bcb82a6 0x6e42c24eff88d6 0x161429d8bd69e13 0x145464e4f0b8afe) (w 0x6e4785850f1a36 0x161429d8efe9e17 0x1b2c4154f6f8afe 0xddc3f4482b9b6a)) (q (w 0x1a8414586809b6b 0x313c1168d808517 0x26ea6c0c6eb0c66 0x3dc61de83c90b9e) (w 0x22263908c3b1111 0x2352145c28b0d55 0x1c643bc88db105a 0x14962928220905b))) (q (q (w 0x63a61dc8811562 0x2cdc00a4f73826a 0x22b27bdc377136e 0x134c4db4f878336) (w 0xac615880d09f1b 0x29a2481c72f1205 0x3e045564f8f8c8a 0x34cc4f283d89f03)) (q (w 0x3e4654b892a93cb 0x300266bc44919ad 0x27027cacf4d08fa 0x3e327ccc9b30bce) (w 0x357a7cdcd0f08ca 0x2d344c54d5f8e66 0x2d367a68c5f0c86 0x3e6e7cd8ec51f19))))) (q (q (q (q (w 0x15e47b805707ad 0x32721ebc4c91369 0x343c47bc4651942 0x106c7c68f9507ae) (w 0x3e7e76589b89f3b 0x13244da88f71f19 0x264a7d1cd0f0836 0x3e4a7d2c6e91692)) (q (w 0x24ac4e383571402 0x357c4d58d330726 0x18bc7cf898a9f53 0x37444e38d410c5a) (w 0x26ec37484b71cb2 0xc344dc44b79382 0x36244e385490e6e 0xf7c1f084b7189a))) (q (q (w 0x143c27289071f52 0x11944e08c9d09ce 0x13544da89b31b06 0x26dc2b985750992) (w 0x11344de89af09a6 0x1ba420d8ba509ea 0x1c3c7ce8f9b138a 0x1fda25bcfa31376)) (q (w 0x2a843b944e5987a 0x12de25b8ac689cf 0x152621e843909cd 0x3622563c3491a09) (w 0x22825d2c725020e 0x341634988a19b26 0x19644408ab11cfd 0x1ba43868b709b27)))) (q (q (q (w 0x52c7d282d696e3 0xd4774824c85af 0xbbc6a18229005e 0xbfc1b186e717c2) (w 0x3b240828bab06d6 0x1b6c2498491073a 0x24ac0d68aaf020e 0x253c395854305ae)) (q (w 0x52c19b86830e6a 0xf2c1e183770eaa 0x271a082c4c9136a 0xc64082824d96e2) (w 0x2e6473141058a0e 0x389471c8523138e 0xe4c4958fa51356 0xc640a586e9020a))) (q (q (w 0x26ec26489b50a0e 0x38e412641059f1a 0xe4c4958fa51356 0x4141e484d3136e) (w 0xc6428384c9136a 0x19742dc41058296 0x4160828d0e849b 0x37ea16bcac31add)) (q (w 0x183c4c542ff8c1e 0x10e0218d3086c7 0xf244c589cd1f19 0x270c3e581550052) (w 0x1a543b6436b958a 0x18ac7c64b998ee2 0x554014836b1a63 0x54a73fcac51386)))))) (q (q (q (q (q (w 0x3ba60aa89b714a2 0x3e6e56284d31385 0x144c4a78bab1399 0x7bc4db8ee91d46) (w 0xdac4c58e4b0e9e 0x270c0aa8029129e 0x270c2698e7f158a 0x2adc7624029958a)) (q (w 0x26da0f7c1551d46 0x1d3c0f7836b9f36 0x253c7658e4b1cb2 0x34c44c5864302aa) (w 0x28020f7cac51386 0x26da698c6571892 0x39fe0aa8f9b1b1e 0x41c6d14ecb935a))) (q (q (w 0x3d7478283fe9b47 0x1b9402980c905a2 0x2e8464e8491129a 0x162c2f885cd0cea) (w 0x270438183c91892 0x1d2c0aa872b03de 0xb465d584ba8193 0x34c44e38bdd1f19)) (q (w 0x2b144e181550cae 0xef42dc494d83de 0x6f450488e49e0b 0xcf468e859f032a) (w 0x26dc5ee85bf0f2e 0x26ec376870f09a6 0x2b144e181550192 0x3b2c0f789c10052)))) (q (q (q (w 0x3e1c1c9892a8193 0x2b144e181550dda 0x3244e380290786 0x7bc4e0828102aa) (w 0x9bc2e64f5d9d96 0x1cbc1e4858b0be2 0x37a33dc67b0cfe 0x2adc7ae8e591e4a)) (q (w 0x5541ee83c308ca 0x1514427892a9e4b 0xa44728ec10a46 0x271c38689c11d96) (w 0x31244dd8ec50dda 0x5540f780c90cf6 0x2eea427cac51386 0x3e1c4954f5d835a))) (q (q (w 0x3244e380291eba 0x2b144e181550dda 0x270442782811d8a 0x1a427cececb03de) (w 0xa047ce844d1142 0xa43768f25109e 0x25340f789c11d96 0x270c06489c70e1a)) (q (w 0x18c1f340c9958a 0x270c0648f8c83df 0x38940aa40c9958a 0x22865528ac6909f) (w 0x2ac442789ab0692 0x12ec078870d1536 0x367c56289c302aa 0x1c340648c550052))))) (q (q (q (q (w 0x213e2918ac51386 0x213c4a6cce31ee1 0x31544dc802902aa 0x2b144e1870d0192) (w 0xa44a68154909f 0x1c340648c551372 0x3e324a6cac51386 0x1df41a7892b0726)) (q (w 0x253439b88b11562 0x32462a80290e1a 0x2b144e18155109e 0x253602281ec909f) (w 0x79c2e585ff1315 0xf2432b85fd154b 0xd240aa884f1402 0xa438687371356))) (q (q (w 0x270c0648c550d06 0x345c50045fd958a 0x148c3418155109e 0x2a9416345fd8bfa) (w 0x22ec41385fd01e2 0xa44d583490e6e 0x195c38680c918aa 0x1a0c4278a010792)) (q (w 0x3a0c56289c302aa 0x23943cb8f0a8bfb 0x6640cd89b7120e 0xfa2427c155033a) (w 0x262c2ff821319aa 0x79c427838504f2 0x1ab445d8827058e 0x1bc38983470e6e)))) (q (q (q (w 0x396408489ab1256 0xf2408581071676 0x32462a802902aa 0x17f44e38ac51386) (w 0xaa46884aa581e2 0xb1c16581eb054e 0xe14413827f04fa 0x1cdc42786ad1176)) (q (w 0x26ac495801f068e 0x26bc08581071cb2 0x31540148155137a 0x3c42fe89c70192) (w 0x270c55289bb0e1e 0x150c71046ad958a 0x26be0378d6a909f 0x313476282730249))) (q (q (w 0x2f742df8797156e 0x5544a78f9b136e 0x1ab42fe89c70e96 0x363c0aa41259d96) (w 0x1ab61fb8dfe8bfb 0x26f61d780870855 0x15ea552c72b1969 0x26dc528847d1d8a)) (q (w 0x3e6c65ac1251382 0x34460aa83c319c7 0x554688854506d5 0x26b418289869a23) (w 0x65432385fd0ede 0x11f476285851756 0x3e6c4db8a511dd2 0x32462a8029129e))))))))) (q (q (q (q (q (q (q (q (w 0x24ac1e181251382 0x2b144e181551a22 0x271c2a1836a9a23 0xf0c67181551a22) (w 0x261c4954ce382aa 0x1dbc4d68545060a 0x191c2fe8513196a 0x32462a802907ee)) (q (w 0x27045288bcb032a 0x270c0aa89b7024a 0xd8c5754029958a 0x11f467180c90052) (w 0xa64db81251382 0x1cac67085431969 0x5544db8029138e 0xa67cd81251382))) (q (q (w 0x32633785511549 0x252092c5ed1205 0x3bfc2bd409580b6 0x55476285430b76) (w 0x12dc2bf43638f2a 0x1cac1ae45ed8b06 0x17f61ea87de86bb 0x227a3efc3571cc9)) (q (w 0x254431782bf857e 0x241a2ecc6f10bb2 0x1e842f6489f9f4a 0x1a2a528c5431207) (w 0x150464e4aa5961a 0x1ba47224ac58a76 0x32d63a88dd0961b 0x1e2c5de8273171d)))) (q (q (q (w 0x6e42be4bbd8e96 0x2e40d9808e99c7 0x2a744d8408f816a 0xafc34640b58d6a) (w 0x32f215fc6590baa 0x26c60db800d01ce 0x386a688c1091b4d 0x1d6c3b086b90086)) (q (w 0x209c40d8a9d1102 0x22ec45988b101aa 0x1ba42ed873712b6 0x1d8618e82a10e26) (w 0x8f617c823d1a01 0x10aa02fc47500bd 0x2c6c1994a139426 0xef418a8cd88667))) (q (q (w 0x44c25e84bb0dc6 0x2c6e2628a44862b 0x7f21ffc3ff10c5 0x2eba0fec73107aa) (w 0xecc7d047318922 0x218e38381e30022 0x24e2076c0ed0075 0x26925d7c8f10336)) (q (w 0xf5c4e14d019a96 0x123427c825c9ad7 0xe541cb8a2e84bb 0x19a444b88050fba) (w 0x95434384170466 0x34dc53d843709b6 0x1de41bf87371762 0x20dc45988cd18d2))))) (q (q (q (q (w 0x2044593881b1562 0x1d0437487550e1a 0x136c5c543958626 0x1de412a8685086e) (w 0x20fc386837f18d2 0x29ec4588ab11176 0x1d0469b84170eaa 0x2a7437483131762)) (q (w 0x17dc1f442559166 0xe5e1cd839907fe 0x35e2334c47307d9 0x1a163218a6917a2) (w 0xd5c39b8d87058d 0x2efa44bc7130dd2 0x9966098bef04ca 0x28be1658e850599))) (q (q (w 0x1d62534c4931131 0x29ee18b837f0466 0x2f4615083571721 0x2cca199c7350665) (w 0x1e644154b338dfa 0x16ee29e85ba9057 0xc025d2c54f1749 0x1c0c5d043018366)) (q (w 0x22463d888909743 0x397a6bcc1bf0029 0x1c643bd4d878dea 0x133e24884ce8ef7) (w 0x30d216fc1af05bd 0x1c6400c4c358926 0x15262a885488033 0x38d266cc73319b1)))) (q (q (q (w 0xe442784da78de6 0x13c60078d468723 0x2582191c7ab0645 0x1c6c1df47ab8dfe) (w 0xc9637b8324877f 0x19020a4c5570291 0x3465e45578c3a 0x4463978110801b)) (q (w 0x139a320c47111ed 0x187c44d44e78aa2 0x23de3d48eec9137 0x3d9a312c4090c49) (w 0x1c546c941cf839e 0x2d6e3d48b5a92c3 0x1d7a021c71d0085 0x1c74598475f9b42))) (q (q (w 0xc362f0830c9663 0xcda122c70d0489 0x65c03e43379092 0x21266ed8fa680fb) (w 0x3ea65ec6f51c35 0x99c05440fb8e3e 0x27aa133c0bb0166 0x351e52489d11be2)) (q (w 0x24ee49e85d71275 0x298e53785d714c5 0x275a6c9c47d1825 0x29ba6d0c9cf0bbe) (w 0x9040b64dff8bb6 0x2a02018c0311502 0x2a12120c1c50492 0x18747b142499bfe)))))) (q (q (q (q (q (w 0x37fe1d68f8e9503 0x386e2ae89db0af9 0x38863ce87511ddd 0x3186396836118c1) (w 0x1722712c5910fa9 0x1ca436c8bbf04c6 0x112e235844a84c7 0x2efe48885df1231)) (q (w 0x25020ddc7a10375 0xffa71ac9350bce 0x4d40998e458022 0x2c3411b8b9a9cbf) (w 0x22ec40d86e90636 0x1892742c8b3153a 0x18a40928ca1075a 0x2d7a092c6830b62))) (q (q (w 0xe7432846258f3a 0x34f45de46518736 0x27e2762c5430f2e 0x1d045f64ecb9eee) (w 0x3bb626a8a269dd3 0x3bbe2f883b10b55 0x3c2e08081091115 0xbce17982f10595)) (q (w 0x1cbc2c585f115c5 0x17e042805e95c7 0x36ea721c5431c85 0x1a92792c72b0a86) (w 0x174c3168ab118da 0xe044af8bc1106a 0x370a636c6e90e82 0x89c61446018c02)))) (q (q (q (w 0x11e46a642278a8a 0x3d9e26a8a2a9ec7 0x15f43d2847f14da 0x28f428b853b185e) (w 0x3d8a7b8c1b90916 0x118c6824f6388da 0x2c44318885304fe 0x1d1c3308cef100a)) (q (w 0x28346638c690efa 0x29ac055855d14ce 0x1b74538893d069e 0x296c5a38ac307ba) (w 0x1bb436e8f67059e 0x1eb44f887a514da 0x15042a28d4d0816 0x3d8c2be85850a46))) (q (q (w 0x145c74d8e431ee2 0x2ae2458a3d0372 0x118e23685410af9 0x125a318c48b1479) (w 0x26ec140834f0df6 0xcac1978a6b13e2 0x184c23b893d060a 0x3534291854514e2)) (q (w 0x161460c857f1c86 0x23d428b80d3036e 0x18c43d281530156 0x5940638954865f) (w 0x20162a2856f1546 0xdbe6cb83d906dd 0x11c43b486db100a 0x1bf428b841d083e))))) (q (q (q (q (w 0x107e1fb87a502a6 0x20163d285171e45 0x201420f8cb11a99 0x18c43d281530a2e) (w 0x6dc309432f865e 0x12e423883d8883f 0x1b441fb857b1b2e 0x2bec63448058db6)) (q (w 0x27c40cd834f1cba 0x24f420f83050656 0x29c440285230a8a 0x23d428b873f0e96) (w 0xcbc53686310156 0x2d1c6f6811690a7 0x66c1a7895f0ba6 0xc14195832713e2))) (q (q (w 0x24f453886dd083e 0x23d44b985450a86 0x3c7c62a86310156 0x214c58c832f14da) (w 0xc9c0db857e864f 0x6dc60c43278a2e 0x145c0a983271a9a 0x1bb47c343278c62)) (q (w 0xcbc5368465190a 0x23d43d48a6b0502 0x29c43d689f10156 0x237a195c3270f2e) (w 0x26ec42d80e701e2 0x217c1728a9b080a 0xe145a38d75106a 0x357c4eb86ed115a)))) (q (q (q (w 0xcbc53686dd12e6 0xd3c3d48a6b0502 0x27c40cd879714e2 0x4e405588f50f5a) (w 0x107e318849116aa 0x214e19786ed14d9 0xcac6a6841f0909 0x1ea428b81b70afa)) (q (w 0xe4a195c0ab064e 0x2e7c2be8d4d0872 0x145c195893d0352 0x14ec6a6432b8c62) (w 0xcae318832b0a82 0x32146ba83ad1bf5 0x66c45685d3168e 0x18c42b68545127a))) (q (q (w 0x29c4429832f14da 0x1ea453582810f2e 0x23d419387ad13e2 0x22b220fc32b0156) (w 0x66c0db858d190a 0x29c4429832f14da 0x1ea453582810f2e 0x23d419387ad13e2)) (q (w 0x2ae20f832b0156 0x24f40d4858d1ecd 0x29b4195841f0156 0x40406840ab865e) (w 0x2eac1e5839b0272 0xcae0d28f18864f 0x160a197c60b1b85 0x1b6c1b7441f8a92))))))) (q (q (q (q (q (q (w 0x15fc20d858286df 0xab61568d3c90a7 0x330246fc2a1176d 0x3840b348f580de) (w 0xf942108aea92e7 0x283653c8dee9377 0x13ca53cc58d1755 0x28d209ac1350a1e)) (q (w 0x13245444ac389aa 0x19ac4444afb97ce 0x11cc1f248898f32 0x4044284b19875a) (w 0x65445548518212 0x4042498c4c98ab 0x33be1e383ea9963 0x32fa407ce51101d))) (q (q (w 0x32fe37585d70b12 0x1892682c5231b65 0x8d4586462588fa 0x8d654e86b50c76) (w 0x18ee0d6854b0bd9 0x232c4e1854307ad 0x8fc1324d4d936e 0x19ac710878d1dfe)) (q (w 0x3e02132c79d129e 0xf2c6588e59073a 0xbfc4e689b5075a 0x1f2c6f3898b0992) (w 0x174c1328f4d1f2a 0x99646589c3129e 0xbfe26783d11939 0x1f2e64e83d91829)))) (q (q (q (w 0x26dc4d68b371205 0x26de1408ad09207 0x1802146c2950519 0x1b3415642958dfe) (w 0x11b426787ca855b 0x33fa300cbd708f2 0x1c41f647cb8a0e 0x10742d44ad18762)) (q (w 0x37b60388d1297af 0x100441583d91a65 0x170639d85c09bf7 0x39661e580750535) (w 0x11cc6894e9b8976 0x236c41f8cd09dff 0x1b92668cceb1622 0x270a067c0cf03a2))) (q (q (w 0x2262372c8cb09aa 0xa46874ceb81c2 0x35b40f24f19938a 0x33241d68de70382) (w 0x39c19441c18c06 0x3c7e0d485ec8653 0x16942d681e10c31 0x3d8e1a287da9e9b)) (q (w 0x30fa7b8c1e715c5 0x150c2f6424b8496 0x232c4e184c9136a 0xd8a61fc36b0f3a) (w 0x227c4e281550192 0x35340db892b04ca 0x232c4e18c3f035a 0xdac2ae8e831356))))) (q (q (q (q (w 0x26ac7d28f1884cb 0x232c4e189071d06 0x11dc289890e86c7 0xa43d48b4d18be) (w 0x243e1b588cb1386 0xd8a5a6cb490f95 0x1bb45a689c5121e 0x9944e38e831356)) (q (w 0x65446589c3135a 0x6dc48381ad1256 0x2d344d5436386d6 0x241c13289c71d06) (w 0x243e46589c30dd2 0x33ec1258b630d49 0x135409389b3005e 0x2dc41c981070ba6))) (q (q (w 0x26c2648507136a 0x120c6198073052e 0x6640cf892b11ca 0x271c1b58b49121e) (w 0x241c46589c304ca 0x5543d48bca805f 0x29e44e6409b86d6 0x14542878ac51a1e)) (q (w 0x232c4e1836b129e 0x55604d89c5005e 0xf2c09388f519d5 0x273403c857d096a) (w 0x55437289b308fa 0x26c4e2802f06d6 0xd8c46589c307ae 0x343a017c98b135a)))) (q (q (q (w 0x39942e9828b0c52 0x109c210892b06ae 0x30ac5628545096e 0x26ac26489b51ede) (w 0x1ec42f685231d06 0x232c4e1809b138a 0xddc59b8c3f138e 0xbe1b5855d005e)) (q (w 0x1c4c1a3819b1411 0x5564658d6a8137 0x17b449581b7113d 0x232c4e189030c76) (w 0x150c2ae8e831356 0x92e1b589c702aa 0x444177806d1981 0x19046874265820e))) (q (q (w 0x232c4e1815506d6 0xdac23f860086c7 0xf5e4e381550e56 0x380c4c581dd0b59) (w 0x1b7c64e8ec90832 0x10e46c486db0d9a 0xe4c08388571372 0x1a4c495862d0c5e)) (q (w 0xf5c47282810136 0x253c481824b0af2 0x1cac1b585430aba 0x228c22689c702aa) (w 0xd8c60087371172 0x1ba474189ab0e26 0x232c4e1802f1382 0xd8e2008cb48497)))))) (q (q (q (q (q (w 0x271c0aa85431be9 0x285a1ebc24b06d6 0x174c4c58f9915a2 0x241c27281051132) (w 0xbc4e088cb1386 0xdac4e38cb10a86 0x169c1da441982aa 0xb4329803b0dbe)) (q (w 0x82c10887731a7a 0x2ec22282ef051e 0x19c073808317c6 0x143c17f8c9d1132) (w 0x6f42be84190a2a 0xbc74188cb1962 0x554395836b0a86 0x1e844d68755138e))) (q (q (w 0x92c1b589c707ae 0x150c12585708417 0xf5e1b589c702aa 0x300450b8f7117f1) (w 0x66c21cc3471f32 0xa041eb892b0136 0x3a0c4d581bb135a 0xdac4e381550a86)) (q (w 0x270c01789c10dd2 0x82c472824b1196 0xa0421c8fa48377 0xbc4e08e831356) (w 0x241c0cb88cb1386 0x150c3d0857a832f 0x92c1b589c702aa 0x285c568811087af)))) (q (q (q (w 0x174c4c58f991802 0x67c0cb88ab1256 0xf5c4d682811692 0x1c4c4a781bb120e) (w 0x5542a18e831356 0x2704374836b138e 0x92c46589c3005e 0x24aa0ddc20b11ca)) (q (w 0xdac0cb8419035a 0x82c472824b02aa 0x24ac2e9809a832f 0x2eac44c8393005a) (w 0x65c28a850f05fe 0x3a0c4d5894f1962 0x1cac2a1802f1382 0x232c4e186e9138e))) (q (q (w 0x6ec10588e50496 0x270c687815506d6 0x3dec4d641979196 0xdac2ae824b032e) (w 0x27120cbc155138e 0x23920ddc1971cfe 0x1bb449581bd0136 0x6ec4d6863b0bda)) (q (w 0x150c4e08e831356 0x270c0148f990f2e 0x65c4e2802f1196 0x65e4e3836b02aa) (w 0x26ca0ddc1b706d5 0x29e4620420b8dca 0x253c0dd820b1b12 0x554395836b0a86))))) (q (q (q (q (w 0x6ee0cb80f1138e 0x294460081051359 0x270c01483c9138a 0x55401789c11196) (w 0x6ec483836b138e 0x92e46589c31a1e 0x82a17fcb3506d5 0xf24600420b8052)) (q (w 0x82c4e281051f32 0x232c4e1824b05fe 0x241c0aa802f1382 0x65c07884bb0376) (w 0xdac4e381550a86 0x232c78c89c2820b 0x79c0788896832f 0xe4c34e84bb1256))) (q (q (w 0x3a0c4d588cb1386 0x195c0cb810506d6 0x3e646988a168377 0x41401788cb1386) (w 0x15145588f908417 0x1cdc0dd88b10a46 0x3a0c4d587130416 0x65c374810506d6)) (q (w 0x8720ddc8cb1386 0x19043c08ad114d2 0x13244da872f15b2 0x262c7cc8a170b16) (w 0xdac46589c30ba6 0x82e0828775005e 0x270c5008c011f25 0xd240cb802f1196)))) (q (q (q (w 0x41474189ab0fc6 0x2d2478f892a8497 0x2ac44da82451842 0x6ec291883f153a) (w 0x399445d88b31162 0x92c10587371f26 0x1f8c1bb83490f66 0x1c4c0cb87550dd2)) (q (w 0x1dd41b58e831356 0x270446589c3020a 0xf246874197805e 0x232c4e1819702aa) (w 0x3e4c1a487e882ab 0x1b944d98029138a 0x4145008e831356 0x270c01781551802))) (q (q (w 0x111472640299196 0x4163d48b52805f 0x1e340aac23d0d4d 0x33a42a3866f08d6) (w 0x190c61b850d0a26 0x65e3a589671d46 0x55632381550edd 0x6ee06d831d1e5d)) (q (w 0x552105c4330b71 0x2fbc674856f0ad6 0x724710866b1d7e 0xaea0aac74b12ce) (w 0x36c150831115ce 0x14342898ce88393 0x9162088412847b 0x92e29e854719d1)))))))) (q (q (q (q (q (q (w 0xbfe39487510f15 0x1d2415383511001 0xf5e3d48b5886d7 0x1046093807305dd) (w 0x3022209c5511905 0x4242fe44199846 0x111657d8a468873 0x2dfa25bc54d06c5)) (q (w 0x80a272c6f50e82 0x14fc09a426b84d6 0x7a41298260826b 0x9661aa82590cca) (w 0x2cec1e481ef07fd 0xb3412b8ee083df 0x986150871310b6 0x15ae395854d1b11))) (q (q (w 0x6ec18e850716e5 0x3841ff41bb8dde 0x45408783fe8ae3 0x17b67b08b0c8af3) (w 0x18062fb83c90059 0x18ee388870f1479 0x1612149c293184d 0x2922320c58309c6)) (q (w 0x132448946538992 0x38341cd83e48dcb 0xf9208ac115021e 0x2eac00b801b0732) (w 0x1ccc277811508ae 0x305c22b8baa822b 0x28f2087c733021e 0x361c58844ef8992)))) (q (q (q (w 0x2c3411b82b68e23 0xd6458842378636 0x2eac26142b786a6 0x1d262458a388987) (w 0x1f8e7c58ac91a6d 0x384a400c2ed1319 0x64244bc67f0432 0x60c1c3405580aa)) (q (w 0x200617088008307 0x4244cc7a502a5 0x1af469b489f8766 0xbfe29e82fe9157) (w 0x3452472c4790b09 0x1b7c25c84bf0242 0x240e3918bb30792 0x24a2455c8ab0575))) (q (q (w 0x1b7c4ac49079ef2 0x14542878010921f 0x253e5b78bb09257 0x2df24c5c47d1419) (w 0x2ec469b84f50c5a 0x2c9c40d8837119a 0x26ae189874108fa 0x26b633683cf0b95)) (q (w 0x12c1f586991a55 0xb14608886b04de 0x36a2025c58b1002 0x3c22137c6fd0f4a) (w 0x16c1ce46998a2e 0x2f3a02dc1270652 0x18bc37886b5153a 0x172c75d83ea90d7))))) (q (q (q (q (w 0x155408849b387d2 0x172432b8ac68223 0x207446081e71562 0x1c424dac7411762) (w 0x13d44da471197e2 0x27061a48f6c9373 0xaf4424c0411091 0x209c40d89311752)) (q (w 0x1bec15083490e32 0x1df441089309387 0x12e425f852301e2 0x270c46d49c58692) (w 0x209c4248930938f 0x159401f8bb1119a 0xc4c37d87190692 0xb2c42482c89403))) (q (q (w 0xe040ce88498542 0x2bfa504c83f104e 0x24c415c82bd01ee 0xc413881b1386) (w 0x283637d82a1058a 0x2ea407881e71a19 0x4241ff4a179262 0x29a639a8aba94a3)) (q (w 0x1d1c330865f12a5 0x2bdc3be877b0d72 0x20d455882c50006 0x263a3bdc8370d6a) (w 0x254e4008b4f0692 0x24a2384c6750e11 0x214c6dc4ac58a96 0x2b1449481ad1593)))) (q (q (q (w 0xbfc384898f068e 0xbfe19e88010f36 0x64400583290f1d 0x2662384c1070222) (w 0xbac176895305fe 0x254e691891685ff 0x20dc5938d231209 0x6f40db8e7b070a)) (q (w 0x36e2562c2a1032a 0x66468d8929044e 0x25e45db88991cf6 0xa843d280db0716) (w 0x39ec1bf4ad18622 0x184c23c877b060a 0x30642bf8db90a46 0x226458285171e46))) (q (q (w 0x1be41c583a715a2 0x1e9439a89951336 0x33145a789a3158a 0x9bc2e98db71666) (w 0x9be40087a51196 0x5c00d84030d2d 0xe2a201c5130022 0x1bf42018bbd0a86)) (q (w 0x16ec75f87230f4a 0x9be599826f1346 0x226c5c584df0ffd 0x209c55444df886e) (w 0x14fc46d89971252 0x148c6dc8db30a76 0x3c8c60c857f08ee 0x141c27a8b05036e)))))) (q (q (q (q (q (w 0x3e0c5a786cb136a 0x268c2fa87af1056 0x1cd415083130dea 0x9bc5f388010e46) (w 0xbac07782ff17fa 0x2944690461385da 0x1c047c189a28df3 0xbb45fe86130052)) (q (w 0x5340db80308c27 0x162c2f78db70b4e 0x18b427a899b0dfe 0x1d0469b875b194a) (w 0xb9c01486f50626 0x3a1c7c4403197ce 0x2ac44988ba90572 0x233446088271036))) (q (q (w 0x1bd47b680d30062 0xb9c01482a10626 0xc2d887190e82 0x2f9c3098801058a) (w 0x3bc17f8bfd04de 0x30e2018c2ed05d6 0x346c2bf88331256 0x34c2a18cb10fee)) (q (w 0x206c07d82bb132e 0x233473d827d032a 0xc47087e31782 0x1bd418982a1058a) (w 0x393a07dc62f133e 0xae415d827d0082 0xdfc7348ba70596 0xc41f88271036)))) (q (q (q (w 0x1bd418982a1058a 0x306429e8d1e8ef7 0x1f8e0de857f0b0a 0x1d4c0db8ed51209) (w 0x1f8c4718951132a 0x229c4668e1d09ea 0x3ec35987450ef6 0x16c44cf899b0c5e)) (q (w 0xb9c01482a11b6e 0xc45a788010f36 0x3bc1378be70c26 0x2ff417682ff05d6) (w 0xc617682eb131e 0x17ec48180751421 0x15741768801058a 0x40469040fb8062))) (q (q (w 0x48425f426f8df2 0x2ecc1e48daf0dbe 0xbfe40082c50e46 0xc2309c107194d) (w 0x268a37cc99509a2 0x4416a474585da 0x2ecc3658da885ab 0x1dee2fd8801058a)) (q (w 0x266a04ac1ab0129 0x21f462547e385da 0x2c9c0ea8b9a8fff 0xe1c31688370b4e) (w 0x226e73d8bd50d1e 0xcf41a48889169d 0x17d453480311002 0x2de426280309113))))) (q (q (q (w 0x28464158b4e92a3 0x204a528c2ed1251 0x1c641a484e51b6e 0x4442918b4f0f6a) (w 0x3bc018855d04de 0x1d5440082ed06ee 0x4464a88a690626 0x65417683291209)) (q (w 0x238c0188a690342 0x254417681070222 0xa453480310346 0x1b7c64387b489cb) (w 0x1c8c5d983c90ef6 0x15741768801058a 0x1d5453483770062 0xb9c272477b92a2))) (q (q (w 0x13961768a511346 0x20dc3178b2712a5 0x39ec5ea83870306 0x60e18981ab034a) (w 0x230c3e8814f1209 0x4a4033812701a6 0x1c240c6878f09fe 0x195c3c281830322)) (q (w 0xddc077873b0b86 0xa84083803105da 0x2c53483131002 0x254455786df0aaa) (w 0x307 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(3,68010194853064910488985750),(4,421969742839352174943318742096617521856516),(6,68009641239055924328562821),(7,163),(8,119860593524869),(10,9408852905719489896608),(11,119860593524871),(12,1720444884026351671),(13,119860593524883),(14,981897982155915292),(19,139104865665144),(20,1474612),(22,1044949476249747589),(23,126457260597391),(24,16711999584),(31,4685909879624235917343),(33,886458763716739102561779728391),(37,42706601713196131383493543029011693736),(38,122060220211335),(42,67102725648525156399825031),(43,77077913371533560258347208),(45,522459663977790119690865098897),(47,61964864567030738534408327),(53,1044947826981871749),(62,386578382959305066761281567924922548912145),(63,628947897750361596845895303334),(64,262466260059102798556430442500),(70,1153060607929073883),(71,515044718053547153251739172996),(74,936836143399403655),(77,299616552525263421529078882321),(79,9187509983536231809157),(85,1139537164662710374),(90,126035128867289459990233148),(96,2576165636215955190222519139557405),(97,129660319644891343849947155),(100,1148557009375387855),(102,936859236700815493),(103,619044377583625476289812922523),(111,8449545644995674964101),(114,968373436358566035),(118,59244043621148172366184581),(119,1573027),(122,1396163717401862163),(125,9187559539625948684484),(127,1116980128896811128),(130,76473450493253093336817872),(135,68010010372119423368839315),(136,616566683636408161620967956533),(138,4706076166052303528145285402607748),(139,1035953269896061033),(140,14362280022),(142,614073270296354544392610226198),(146,8892371100951109099721),(151,1013430327111630998),(152,16643981366),(154,9224385467181551575197),(159,11806353092076257116191),(160,1108007568822427809),(161,11363716799950899027988),(162,11363716799950764785693),(163,549710363109187388973622886534),(164,77076954032733892203765910),(166,9482761497892474323009),(169,1153060607929049303),(170,5192928284428313634194741529944150),(174,5030594721826091982150836178559096),(184,1035942826683719814),(186,1139543211977023645),(191,1747451633954234372),(193,2865992887402351600905132591911621153241079840),(195,1026930677478531177),(203,633902378470253128074651156566),(216,9445746393866908999839),(221,4612235524106072006685),(224,628946386224138682986409828532),(225,112163609419941),(226,138554573168781),(227,77078356174462170833584300),(228,287221736446420953760455196701),(229,1148550411231920335),(230,1787965339506745350),(231,70126220901799928511668391),(232,100067639189659),(233,69822882408029478682918998),(237,1315106069726666756),(242,810742502202318980),(246,32038674285319895036256262),(247,72544072541028086879649924),(249,999920074226901139),(253,8523220018653901873302),(254,8560329705974398378119),(255,609136625549358428175966994566),(256,1035923583082487942),(257,1035927981531652230),(261,886400735498763035597200941135),(266,111225344864159682557190192),(267,1008926177124515936),(269,38387564200849226951163935),(270,9076811512392852299977),(271,108203399286036679835312166),(272,59489565169092874325779411905010057288),(274,124826276857169123925016614),(275,9445746393866707402911),(276,102266259734690),(277,30830043577577798159613956),(282,8458079279276121550873565743300653),(283,940927521831035346569444827156),(286,9335065932723589333078),(287,9445818464106941382829),(288,5111761502976050173715964948095124),(289,108312969576589),(290,14020088513050675093573),(292,9298240003512342618217),(293,9408852910117939150934),(294,3991994022591623291395634858234270115495886892),(297,108210298305266000844955695),(298,7646782895130054670844387771531317),(300,70622499146272975151635090492348579887),(302,1878069770399211546),(303,7261894955399589720474234959290400),(304,3456780220052196516919280683034774613589639172),(305,631425288912419899384035377314),(306,337598493947176549464216022717710839570589),(307,515045321926098099812703469702),(309,1035932929870848134),(311,8855477608954727776388),(312,3568263527607189246879915393821370851401130001),(315,9445746396616157946057),(325,5192925804921273141655915116216513),(326,1085469776657268881),(329,77380144830927622167339181),(330,1121528813736173783),(332,1148557009912512744),(333,60150036978055297937506438),(334,9335115478367811158180),(338,51177428023221085793878941840464576518),(342,74357977846845786440712392),(343,9445872508950931800237),(344,7748474768760792842387),(345,837769598330101906),(347,2576128490155799620174094440693791),(351,314471832996706020120186093616),(352,1873625546211901556),(355,1396149973036613654),(359,9335083938325132976273),(360,67103426737414140121596054),(361,105014636109975),(362,42041541452770862013341916320046153896),(363,2576165636820861038088427181686846),(367,8302025743298309906577),(369,9076883578784056991945),(377,11437512783995016241174),(379,130870721258093759498174490),(383,9187518998432538239144),(384,990895282651799685),(385,15034024023),(390,62642445476905408454064726708182335517),(394,487325227694881569500936433706974923522151),(399,14020088508101261893661),(400,307041168527758110209454997532),(401,76473561187221734990135458),(402,13134568226422474448969),(403,35727262197876672828555502083728638084),(404,720662262109577349),(405,8191340761509711290518),(406,9445872508950931792053),(407,9187577559522687508681),(408,77078356138405333248000157),(409,139652339015799),(411,348491517859473674017431342529031705968796),(413,314474553079800153585719427120),(416,11806479192865621934111),(421,1441187618040832017),(430,77077913330993465621053602),(431,7748722306209327001313305380241428),(432,1148522920622260386),(433,77380661402831324217852123),(435,14020088513050674954269),(437,15385156547615750807578),(439,75869282695316662585508040),(440,1144019871287656606),(441,1144019871287582878),(442,11474726029915203174432),(449,8486529194685113376822),(453,16980295848),(455,114912321380484),(456,38388006967746290789048373),(457,123709488152735),(458,765085332285368784425711026229),(459,69822882403525879189782660),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(466,1116979029250982008),(474,125358017413317),(475,8302025738900263403679),(476,125357748953220),(477,125358017388676),(479,108203030288100962368938063),(480,12027664488512367419431),(488,122060220784775),(489,609136323133350497794323972231),(491,9335137992517187403981),(492,1035941177416278150),(493,14362001462),(505,900818891990171669),(506,15053020595190753755202),(508,923326993851793540),(510,140204713124072),(511,131951194325124),(513,76472860120873842840051777),(514,986377388634980484),(515,15089914069593136472110),(516,119860593524899),(518,1035913683047718933),(520,614076294640315697284552753297),(521,9408956492909435781240),(524,7748766872050815147554488925798470),(527,77380661308245835431665824),(530,68916446450874420485562504),(532,1148557009912176828),(536,77380587593335931865243849),(538,34714098371530974360876913147404806476809793323014),(540,127008023134343),(543,7637744768020833730696),(546,16913186940),(549,72846562295392469364818062),(551,20605326109423714648438051064108302364),(553,13577312602189103489072),(554,4686022490505305563183),(555,1108009218089869462),(561,8302025743298712567953),(564,8560329695528098078856),(581,2072663),(586,75566055071188231870718099),(587,2576153250165031468994611160416276),(598,8194407950801318875095517702299680),(599,1144014372185055295),(603,77380661402831324217827543),(605,122060220711062),(608,1148536115969646727),(609,4990022473770143847950149580243094),(614,136350716928087),(615,1108009218089869447),(623,309054435422420889709397460848769041859487946475159596),(624,11363649248705133297709),(626,9187559539619907510302),(627,9445881514500583710918),(628,9408884439714182586569),(631,126458199482470),(632,77380587638373577205080233),(637,1148541614937571521),(644,77077913371531361771659426),(645,8302030241949530955840),(653,1008927827197288604),(654,138553499295900),(656,13423149143),(658,19185017531999678667649133965369652763422021286116640177061954),(661,106389051208812818512216095),(676,1153061706769506511),(683,37480722248663321169739820),(690,38388006895667805359087654),(693,140202431144086),(696,1080950232232018052),(700,1080982120351064196),(710,8302034745000006516893),(715,8117414157133615939717),(716,107598678058758090038738980),(718,115457101795695841719476255),(719,9445746393866841956512),(724,1062977070777794724),(727,51177630844841242047513453179290402822),(733,140204712927451),(734,1153054010859307153),(735,1148557008301646014),(736,5172633494215527766799702256312454),(738,9335137996365679403184),(741,1071984270166769830),(743,13208440776058035019846),(748,309519165776233364882236907537),(758,314474553374993101358751350844),(766,1040449725516660871),(768,8892371093253386739845),(777,118211393142943),(781,2515281263158786803703400460992540),(784,15237542093418975084594),(786,1148550411231764639),(787,9335137992517053128864),(788,8892371098751414640836),(789,9335137994716411928752),(792,139103657705574),(797,126458199482487),(798,277331515939669825596911108140),(799,13429788193594314162220),(800,1153045214363517088),(804,8892375592454497812616),(808,7932829615108083712054),(809,139652339056761),(810,1135037413527748780),(814,279808000370424893023302664236),(820,8892375591354986168456),(825,77380144848956864553672879),(827,5111771407403501709985382783303876),(829,76775645059170552631640265),(830,980482363435267818592701521951),(831,1144046262788145326),(832,1144045712428351662),(834,76473561187227784720392392),(843,1139530566855147724),(844,9445872500154033217681),(846,8781690632659889864870),(849,945856316234855744563084771390),(854,1144037465621373086),(855,1711436585126035516),(856,626471413061253001856599474333),(858,3416421),(863,7707625167042290613445144036737044),(866,127243944051482240049889330),(871,1153060608667254963),(878,139653412757623),(882,117658214146076),(883,614079015092353729869428998292),(892,136904701444264),(904,4237311749177297981555786200275051154778791982),(907,14093884498192089227295),(920,76473634987712128990503090),(930,16712073328),(932,139103255052384),(937,9408960997608910299296),(939,933444573054567718107344601165),(942,628947897159989211547749826710),(943,609136020496080754006671147156),(944,2535600816101920712779843645120541),(951,1153060608667254972),(953,1148536116574019782),(955,14093884496543895789647),(957,9187559539625008816253),(958,1720444884026638398),(959,38387453479834795660148768),(960,628947897750361596845895565510),(966,1153061708313116862),(981,77380587629366377950445736),(989,9371981942711529709673),(990,14093884498193834369086),(991,1787965337157812228),(992,9187541525778134745284),(993,126033542186047456325828627),(994,1823994134176776196),(995,3318039),(996,1842008532686258180),(997,314474553190286939051522261021),(998,126035128903311657187844116),(999,67405731997284298554245260),(1000,3514653),(1001,2292179711696147481844534496067615),(1002,124826092412252981700476978),(1003,1157564208629399648),(1004,3481873),(1005,1751958533056086060),(1006,1769972931565568044),(1007,38388007003775639509983263),(1008,9408924972109151125670),(1009,16711975012),(1010,122060220588179),(1011,1153045214430625985),(1012,524340),(1013,1022576255735541137062188507191),(1014,3514655),(1015,3547423),(1017,3252517),(1018,8486529217774857560160),(1019,999917325514866823),(1021,999917328266281095),(1022,933445177517486532621052477519),(1023,74357498236005668173193351),(1024,2039862),(1025,1783483730447679532),(1026,633901168695811224612172914893),(1027,1819512527466643500),(1028,1842030525603495980),(1029,14093884494344268242975),(1031,2341921085449179520775460365890587072368473954476378931244),(1033,1026913082406740077),(1034,9371954918371362455710),(1037,3547445),(1038,2576175539735826751410799137669158),(1040,3137847),(1043,3547447),(1044,14942340130748496445506),(1045,140204444623079),(1046,314473646274736963220564008998),(1047,108313439338637),(1049,92368775725188),(1055,3547457),(1056,3252569),(1058,864795044384989340),(1059,3318087),(1060,767558490841733636093177479189),(1061,14610298737421724516418),(1062,900800198816596040),(1063,77078356133924276428005582),(1064,1135025313731870844),(1065,1153045214564819104),(1066,3416405),(1067,1108009217821393055),(1068,3514709),(1069,11437512784544503603222),(1070,14020097521899533074524),(1071,1031448024156020871),(1072,1143994578694602878),(1073,76473007717344430653874309),(1074,14093884491595489198127),(1075,4686036011203685048382),(1077,126035128889807458127282244),(1078,13023973324872827199510),(1079,3514721),(1080,981902380337037433),(1081,107599010140684363347304516),(1083,287236245327382478658266857508),(1084,3121509),(1085,3481957),(1086,9076843046387410083975),(1087,13872496543863466238055),(1088,3383655),(1089,108505778346419773397311553),(1090,3449191),(1091,3481959),(1092,136905372786751),(1093,1008886589873487968),(1096,1085491218744877225),(1097,2271899778577775274351287710793772),(1099,345767431113915030363275158746652990668968),(1100,1139547610023682263),(1101,151398673598465671392567737030665744433308661141828314987680407584),(1103,1031444175261311109),(1104,7748648029807043737515856499236886),(1105,3481969),(1106,70126220960345624088772809),(1108,1139547611097530583),(1109,7708078258235046549356053585633300),(1110,314473344264642967556124311583),(1111,1085494518890438791),(1114,3121529),(1115,1134992872366907445),(1118,1117012568181407864),(1119,8892362091551219843205),(1121,15790975927630359339028),(1122,4611978781543446609949),(1125,2039860),(1127,14130714927699797540944),(1128,5152281742740121750094793346826382),(1134,711647912471830561),(1135,287221736446443472858439221268),(1136,14020088513050473963580),(1138,9445746396615486472337),(1140,1873563973359403112),(1141,8560329705973257527465),(1145,8486529173794392449040),(1146,905311496569012357),(1147,626470506366910834173971660960),(1152,13208949690512576405571),(1153,41377089721584384904641663934464852112),(1155,50780714166952200908480541),(1158,8302034746649542385821),(1159,1040456322922389654),(1165,9445818456959310438557),(1170,13429788191944442880044),(1171,309520675531379683284700364822),(1173,1013431426018943109),(1176,11437553318590417379350),(1177,14020088511401407815740),(1181,8486529181490973843486),(1183,314474552821352054828417941533),(1188,14093884489946423025695),(1190,32039153918684608174850087),(1191,11400659863432441069628),(1192,16711999702),(1194,9187514494832574906515),(1196,1040449725517078678),(1197,4464580473187998277652),(1198,14020088513050675208252),(1199,299617157098853693286393544736),(1200,124826276857169123924820030),(1201,631423776906279862148512399492),(1202,77078319244940828349309135),(1204,307042076661112988414421516332),(1206,14094708658021262041135),(1207,1108005919286091926),(1208,633902378470248625024578281678),(1209,8117414157133615939731),(1210,1148541614467727558),(1211,37781330218939061262123040),(1212,314471831225602389870454898708),(1213,4685968444011913281567),(1214,14020088508101865996339),(1215,131406069620886),(1217,114861087508177387602190381),(1218,609136625549358428175966994583),(1219,314473344264642967556929617951),(1220,1040455223410835663),(1221,633898146455049152787792527496),(1225,299616552193046385068060434461),(1232,9335047906772287815708),(1237,420631545698780244816438441696837488877621),(1238,8892375605649576943782),(1239,950370033166598281),(1240,1013422626704695429),(1241,574474001738184940913291231367),(1242,2743307479841811794637411657193225081097478194),(1243,11806479219254303629329),(1244,2743307479841812027370743837904003794549006386),(1245,8560316192426267582662),(1246,71334740861516989435453573),(1247,9335137994714801275044),(1248,314474553079606474609265123348),(1249,1072094460589044827432887287838),(1250,4990005140191114650248081272397877),(1251,948300456660506799942974865438),(1253,111225344864159680946511889),(1254,1085491218744918185),(1260,876598),(1261,88517128732700),(1266,631423777459952433327421112520),(1267,5192928284428498061084938158391454),(1274,1157564208629153856),(1280,2576175533993429202819651511689237),(1282,1144014365272825887),(1284,71946858836378164442870056519190618133),(1285,8560316181430479790216),(1286,71947041400347518015009187946350018578),(1287,37783212016539602115731488),(1288,136905372786814),(1289,40546241087151246336802813209816236200),(1290,500946821961624773695481621470613831303213),(1291,51512290927688938728386912515430735925),(1293,1116972980930379896),(1294,15680241429891399680048),(1295,9371972920119112179817),(1296,1144046262788145295),(1297,8412616104406569263134),(1303,767611684758568444479169282054),(1312,115461677007078480159907902),(1320,16711401502),(1326,9482765964655509372982),(1329,9298194966416557285481),(1332,2039872),(1338,626467786025566774630070681732),(1340,4564091872093458728512109260570781),(1341,940931148534693700615275003949),(1342,1139514621251829917),(1344,14020390286112150470763),(1351,11806208974138932191261),(1352,8855473083358559150134),(1353,15034138745),(1354,14093884498194169839678),(1355,14093884498192558907423),(1356,113260906135695),(1357,3383607),(1358,3416445),(1359,7564052382712138514580),(1360,1153061708313116883),(1361,544759509646406076895413289100),(1362,13245271212161739063376),(1363,8781695141207319584934),(1364,11437373174605322559519),(1365,1148557009912430812),(1366,1148539965200285846),(1367,140202162667679),(1368,3383679),(1369,3137917),(1370,83021986971678),(1371,1013428127551529110),(1372,2535603292889062664220725840937040),(1373,983104),(1374,1153060609405583580),(1375,111225861422538290530746416),(1376,108203214782563847118823494),(1377,138551887888505),(1379,14093884496544365289527),(1380,77379554490088414348902560),(1381,9445818456959444811977),(1382,2150173131189928875084353894891550),(1383,9408979025203170083004),(1384,23112771389354166718932996381883076780527544868893),(1385,983092),(1386,269899643983874462139260510214),(1387,111225640025578959729721392),(1389,15200626083974682902576),(1390,287228385538451353318900097044),(1391,1049444273005068352),(1392,76473561187226685007274180),(1393,1040457422434017446),(1394,2629941),(1396,14130642861308592652320),(1397,8560316185279173566662),(1398,14093884498194169970782),(1399,77380144830940816776732848),(1400,14093884498194169970750),(1401,76473450466227645402628272),(1402,999917328266346631),(1403,14093884496543291547703),(1404,9408852905719019782279),(1405,16912449623),(1406,38387195225417763256680495),(1408,12544330956260445290516),(1409,2629943),(1411,9445818456959310438560),(1412,11363739315200122454036),(1413,1117003217701371920),(1414,14020097521899533074492),(1415,9445872508951536042172),(1416,262470492037476332793191841836),(1417,7933005284632488460420),(1418,77380587570808036982833302),(1419,1026930674324349033),(1420,8892375604549394178246),(1421,136353804124257),(1422,14362878038),(1423,14362001460),(1424,716158662482231432),(1425,92369781506076),(1426,1044947826982305928),(1427,3416373),(1428,3568273057008844520987282489614878585668354080),(1429,16711483446),(1430,9445872508950931939516),(1431,9445872508949925167261),(1432,314470925970277392872976605222),(1433,139104932995303),(1436,1108010317802823878),(1437,127008023060627),(1438,88521222914112),(1439,9445881516150522241214),(1440,88521222914078),(1441,3449209),(1442,8412616117600708796470),(1443,1080990369707925609),(1445,15053020599040051101762),(1447,17047691390),(1448,14093884494344469831742),(1450,1139534415481462938),(1451,77380587633871626576699580),(1453,626470505961068951004633432136),(1454,314474552710676099483480530992),(1455,1153061707440586911),(1456,15033368672),(1457,1144045712428294318),(1458,633901471333153050184327495884),(1459,36572293687334791498874900),(1460,118207634505758),(1461,1040445326731427912),(1462,292173496603584993958035767328),(1463,3121461),(1464,4686036011203080978492),(1466,14020088508101866258492),(1467,905311496099233937),(1468,16711860310),(1469,309521886338902304169849667620),(1472,3121463),(1473,11437553318590417354790),(1474,38385793119740276106379296),(1475,13423149153),(1476,314474553190408538990710325280),(1478,11806488217657465503775),(1479,9445881522749001547998),(1480,38387896201690914952200230),(1481,9445818456959444811983),(1482,1139514621721690274),(1483,539803519761609985081052635269),(1484,76473782561672966346342588),(1485,11363716799950899028004),(1486,11363649242107861958661),(1487,1139531116677685405),(1488,9335097462319832735945),(1489,9335097462319832735908),(1490,136903896260767),(1491,11437512784544503603238),(1492,11437553318590417379366),(1493,8043748802220925706402),(1494,1121523316177797284),(1495,8264852992934283845665),(1496,14020097521899197399100),(1497,75264155684704446714396840),(1498,9408979023553500029150),(1499,287221736446443471758726266900),(1500,1035953272043544681),(1501,8302025743298779676831),(1502,633902378470275654318923940002),(1503,8486403079601895841820),(1504,309521886338974364513270726688),(1505,75264155698215245596508328),(1506,1139547611097391305),(1507,15033761879),(1508,229256563433501),(1510,626467786025548770678129852580),(1512,38387896201687066527186975),(1513,257522057164172478927826354196),(1515,8560320689428623818916),(1516,1720444882952634419),(1517,1148550411231879313),(1518,1148557009174143191),(1519,1108003719926767639),(1520,1067476821644779680),(1522,15975452360722967076886),(1523,16913473660),(1524,93696104744499372399837215),(1525,287221736446443471758726299680),(1526,14020088513050473963612),(1527,9445881521099398504670),(1528,14020088513050473570349),(1529,139104663568484),(1530,113260906021007),(1531,67101286662874168734933134),(1533,8302025743298712887456),(1535,1441240395807178812),(1537,136352864600161),(1538,9445818464106941358256),(1539,8781695141206782714022),(1540,14093884496544566927454),(1541,314470926191642825358326612016),(1542,5030607103040759198264794079887496),(1543,1144032512986611838),(1545,77077913376038260135559344),(1546,1108009218089869510),(1547,118210789040275),(1548,1153045214430617760),(1549,9187509987384724340872),(1550,14093884496544566927422),(1551,314470321470415540720478142508),(1554,9445872500153832251552),(1556,9445746393866908729503),(1557,9445818456958974943392),(1558,9445818456958303469725),(1559,9445746396066401747101),(1560,7379517371482253041727),(1562,135254360244371),(1563,9445872513900143747260),(1565,2531777676972748915800324392997263833619170441431098130498),(1566,98966516703367),(1568,1148541614467629206),(1569,1044949476249747601),(1570,11437661439067005837365),(1571,767600205018338591858888204310),(1572,1071983720276877513),(1574,1148541614467727510),(1575,111225861422538290866479152),(1576,9408965512753543241791),(1577,96718751334932020552007711),(1578,398653267009889867181249232944),(1579,72846082459336082153635976),(1580,139650191532151),(1581,62871706577752443885592712),(1582,1080989268317249641),(1584,77380661380303427321823394),(1585,136353804632183),(1586,9298185943824139755625),(1587,9261364533069014925476),(1588,14093884496545103724606),(1589,287228385649131817761157406740),(1590,328066765209693651387457608235826188615712),(1591,6493974569610130817105),(1592,8486484173537817460935),(1593,111225344864159682825822285),(1594,138003139313814),(1595,7932901679850289528979),(1596,7010555477762455486575),(1597,2576153250165031468994611160285204),(1598,76473782561670216627486877),(1599,77380144799411770892746909),(1600,1080994217999442092),(1602,1080990367828877417),(1604,13577312602188096593959),(1605,1013429776953188487),(1606,38385793119740276307787798),(1607,1148536116574019785),(1608,9150589481488032718968),(1609,981897982156210240),(1610,292173496529775496914805170198),(1611,11806425149670294814737),(1612,314474553374930038865783070751),(1613,1040455223410417811),(1615,981899631222128785),(1616,1040455223679312073),(1617,999917328266420359),(1618,14020097521898996146236),(1619,968387732626989206),(1620,14020088509750529458235),(1621,9408965508355497582782),(1622,74961333834901890245099640),(1623,14093884496544902029359),(1624,140202833797267),(1625,72845344589573134576918664),(1627,68916446482413364322640007),(1628,1108009217821139103),(1629,14020088509750529499195),(1630,51177813418727112107920468847133605894),(1631,4464643549974282149956),(1633,107598678076773038438522948),(1635,14093884495993535733819),(1636,1085493418036633764),(1637,9408924972110828986569),(1638,2576128491667288936085707345477676),(1639,77077913371529712034717864),(1640,11602063195353064635482031636171409722402805219360),(1641,13423354024),(1642,108312969494662),(1643,131402243891334),(1644,7932955736241568268447),(1645,118210788769887),(1646,118207567093831),(1647,14093884494345342009403),(1648,9408979023553701355727),(1649,8302034753246813462673),(1650,981897982156128310),(1651,12064648055249806393410),(1652,981902380337037398),(1654,9335169515514481582200),(1655,8560226112736668483719),(1656,15237582613718174720022),(1657,11843381719552337100862),(1658,1000352269977598010409617891360),(1659,2535581006341135292622127065735221),(1660,8560329699926614810760),(1661,8892371093253386739848),(1662,9150670547930928717944),(1663,314474553190408538990576066592),(1664,16644751528),(1665,122408425186410819356295234),(1666,14094316844858378559543),(1667,38388006873149807692054560),(1668,1135026966690889852),(1669,11363716799951167463444),(1672,968384431541878919),(1673,8560226111637156855941),(1675,1040453574143320214),(1676,8560316181430479683716),(1677,9445746393866841620625),(1678,1080995317645164735),(1679,8302016732800855900305),(1680,8523395679379461947524),(1681,1387144422915194909),(1682,14362935417),(1683,109963377582134),(1684,1148554810553671881),(1686,1153045214095073481),(1687,11437445232199360462895),(1689,140202431144134),(1690,77078097884011393944461510),(1691,14020088513050138124341),(1692,1076486768202145926),(1693,122608969900183),(1694,134705074331846),(1695,77380587521267340630360223),(1696,2576175539736601708340871393149008),(1697,549707643026093256057979797638),(1698,557139212270719285252192338054),(1699,792358399828260159625506553904),(1700,905315893877219460),(1701,14362673273),(1703,1108007568553853107),(1704,76473782561672966145056988),(1705,16644374601),(1706,14362673225),(1707,9445872513900143747292),(1708,13423149177),(1709,16644636840),(1710,118208775512118),(1711,122060220809399),(1712,1080989266169765993),(1713,15033761913),(1714,14362673249),(1715,16644374625),(1716,111225344855152483302383633),(1718,1085491218744901801),(1719,14093884491596093440062),(1720,115457101755155197662339103),(1721,1035937876733272169),(1722,1080990365681393769),(1723,92369514045574),(1724,1148541614467711169),(1725,1121526065091354820),(1726,1121527164602982497),(1727,77380144848956865694474416),(1728,911231467998003576728762228781),(1729,9445818456959444656288),(1730,118209647952019),(1732,1108007568822427798),(1733,62870636594532526574338181),(1734,9372026963314640625769),(1735,139103322169537),(1736,9445881507354093740240),(1737,77077913376038260135502000),(1738,11806353092076257116189),(1739,138003609215111),(1740,8781695141208057897161),(1741,8302025743298712903840),(1742,7933032307332180639879),(1743,1855549574849921128),(1744,8486403093895547002934),(1745,968384431474770065),(1746,2474746160557239841457292339200020),(1747,208915598770267),(1748,1153058410180968679),(1749,14093884491595690663998),(1750,292173496603584993957834391574),(1752,108207678930658481849253958),(1753,14093884498192558989367),(1754,1581108),(1755,140754200355045),(1756,119860593524904),(1757,1108007568553951367),(1758,999917328669073543),(1759,11806353092075787255839),(1760,609136020754357694537387278470),(1761,9187577559523157352663),(1762,9335137996365948010660),(1763,1108003719927357575),(1764,8560302670631463428232),(1765,65894242622850078675615876),(1766,4259615217133407037068699517697311712884391967),(1767,9408884439714182652111),(1768,633902378359595187678180262094),(1769,633902378359608698477062373582),(1770,314471832996512338944708681748),(1771,11363757332347545362452),(1772,93091568047714663261249556),(1773,67),(1774,77380144857966262831538351),(1775,8560329692229227577479),(1776,123709488226439),(1777,126035018231857714196570165),(1778,1013428127148531847),(1779,1085493419378811013),(1780,1013402285940146206),(1781,9003051565391419875492),(1782,8560226111637157126277),(1783,8892375602350102446216),(1784,11806488200064943972400),(1785,9408852908469007302810),(1787,9335137994716412084412),(1788,7932955736241568268438),(1789,77078208564469238393798790),(1790,9445872506202152755387),(1791,9003096602489420095689),(1792,1693419988264484965),(1793,1148522919883980959),(1794,9408663734191356371094),(1795,11806479192865823432736),(1796,1144046262788145329),(1797,314474553190408538990575878175),(1799,7084410015749225414812),(1800,549711269803552101045015560334),(1802,309519165997544756919495245870),(1803,93091568245876895357747245),(1804,59243416400319521383055493),(1805,8302034753246812422172),(1806,14020088505352482988085),(1807,3568538478916780642102079643193135147400708102),(1808,1148550411634614491),(1809,14905446628856040955950),(1810,8376937259345317314067443151683621),(1811,15385147558008279416877),(1812,131957436235919),(1813,1135012671898681519),(1814,756690507694350397),(1815,77078356169914583492591688),(1816,8032775075259130361906439567818796),(1817,14020097521899197136925),(1818,8855337962175598501918),(1819,314473344264642967556124303389),(1820,1148541614467629239),(1821,122060220711071),(1822,1035941177416278183),(1823,11806208975238309601309),(1824,77380144848953015792959657),(1825,9408979012007419895968),(1826,8855419053362740609158),(1827,1008892638194090080),(1828,1400686012485501032),(1829,1085469776657326242),(1832,14093884494345342033979),(1833,123705863176220),(1834,8302034753246343700625),(1835,314474553079768622890031177759),(1836,64987179291709346206105745),(1837,14020088509751603486811),(1838,11806488200064943783967),(1839,72543150154257864512987270),(1840,2150158270771006118243477641109550),(1841,14093884498193834369118),(1842,4686036011203080994878),(1843,11806425149670295044141),(1845,18777495598732707710884520403124232236),(1846,32040297616812779986280454),(1847,8744801638765309755528),(1848,38388006967746293205090369),(1849,131957302001805),(1850,633902378470253114877692625053),(1851,1441256894924070972),(1852,68010268698575905854390288),(1853,756683909819277361),(1854,549707644132933932576710770832),(1856,1499188),(1858,113945944534689999508381741),(1860,76473450434700800018735264),(1861,1157557610485874752),(1862,945882908765622199109221318703),(1863,111225861386506744799698991),(1864,5111761501465224958596606862622853),(1865,8301958181607116439685),(1866,1824030971037630470),(1867,9150598491985956544632),(1868,9150598490336890331256),(1869,67103315993876210384027793),(1870,76473450434699699634307231),(1871,68010157747890537482051728),(1872,5192928284428498061084937889882270),(1874,4868335444997579806729083160887440),(1875,2576106208444534829790038247866390),(1876,1044949476249239621),(1877,3023169),(1878,7748791630851748451635522859499567),(1879,2576145827664095567139441553227780),(1880,14093884494345342009395),(1881,1112516666678870180),(1882,1013431426018943123),(1883,1148554810553598177),(1884,1148557009912373449),(1885,1076480171736342663),(1886,72846082648514208632062006),(1887,1148557008704381135),(1888,1013431976714641553),(1889,9408956494009484279928),(1890,631425893670446080635820359842),(1891,940927521757234856727415267378),(1893,136353804714048),(1894,74961702832839809687953528),(1895,589388335341408688096406873113190549569542),(1896,864796144030818462),(1897,9113736533433640059013),(1898,4612172442924828999709),(1899,309517049787010571166598676524),(1900,9445818456959310471328),(1901,77380144848956864352297136),(1902,74959304481358209885454456),(1903,5132063721736688662495436910100668),(1905,111225344864159682556985361),(1906,124523528879920603478753297),(1907,11806425167262682431505),(1908,14020097521898996146268),(1909,9335169517714511872120),(1910,123158725075040),(1911,73752998423703006441930885),(1912,9113637413006729183379),(1913,115457101755155197461012511),(1914,1013429776953188485),(1915,9445881522749001294014),(1916,633901772974235567993786794144),(1917,1153058410315161801),(1918,8560320698774204096645),(1919,8892375591354985676933),(1920,1139532215585407133),(1921,8855464099249048592480),(1922,108206203191135883687157858),(1923,9445818456959444811981),(1925,1008924524165496928),(1926,74357498236005668240351430),(1927,1080990367829262441),(1928,9039904516195933970589),(1929,9445746390018550923423),(1930,9335151509363181977757),(1931,1044962120431427623),(1933,5192891137763879513674653631381534),(1934,2150098845719558045365482201071620),(1936,307042076661112990063823175724),(1938,1148541614467727495),(1939,5132024103121443053809331965591699),(1940,1387144423049437213),(1941,118780872779649556926545964),(1942,604184865318429932429323190405),(1943,11363739317949035880468),(1944,1153045213558153375),(1945,74357719601440902302277839),(1946,8302016732800721682577),(1947,9187577554574884798590),(1948,9445881507353221210272),(1949,8855337975369738035254),(1950,9003056068993060839629),(1951,8486529200182671515712),(1952,8412616123098266935360),(1953,8412417925680925843484),(1954,8855337961076086874140),(1955,8486403099393105141824),(1956,65894242622850079749456006),(1957,9371981927318366920809),(1958,41211017371558237034474979550190665861),(1959,8855473088856117289024),(1960,115457101795695841048535087),(1961,1013431976714698897),(1962,124826276857168574034927678),(1963,911162256773433678778197352493),(1964,1085487370991116421),(1965,11806713414131508543543),(1966,1013430876867526815),(1967,309521886338974364513270669344),(1969,117571946960034927953240108),(1970,122060220711091),(1971,126457259958374),(1972,14020592917858610585653),(1973,72238003618342918676676640),(1974,2576175538828136249009048058765332),(1977,67103463518288104782012558),(1978,139102583701558),(1979,117660630065216),(1980,4685909879623765975069),(1982,4686035998006323879967),(1983,37783470270965980770877486),(1986,1013431426018992285),(1987,314473344264642967556124303377),(1989,11806479192865823432752),(1991,9003096602489420095684),(1993,4686036011203483729982),(1995,8302034753246612160657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8c0c185c11b51 0x1b3436d800b0052 0x41c2aa84bb155e 0x228c44d418392a2) (w 0xae409388170356 0x2eb40ea80350056 0x17bc6be889f0cae 0x1b7c25d83cf0306)) (q (w 0xbb455785550d9a 0x25440838ba50062 0x29a418988010542 0x2f0201ac0290dea) (w 0xd243a08db71026 0x44401a8b4f0f6a 0xa43a283130dea 0xddc2ae877b05ce))) (q (q (w 0xc43aa880105da 0xd62728a5114d2 0xb140018cbd1c39 0x20dc54e8b270542) (w 0x3dc27f83130702 0xc4c1a38bb7017e 0x4460ce86f50542 0x2a740888933124d)) (q (w 0xc4c37a8381106e 0x67440083470052 0xb9c0188a69006a 0xb144878bb2806b) (w 0xd44d141839002 0x1b844dc403585da 0x6240708c7702ca 0x348404a80b707f2)))) (q (q (q (w 0x36e4194847b010a 0x24144d68ba5020e 0x15940f3892911c6 0x25441bb80ef0e46) (w 0x365415086f10bea 0xe040d1819d032a 0xc4c018837f04f2 0xd444482e70052)) (q (w 0x62640082ed14d2 0x137a0d5c82b0069 0x1de4270840b04b6 0x2ac45938db9152a) (w 0x20d441b89ad174a 0x6240f3899f1252 0x1c643a0803f0aca 0xa8418981ab169e))) (q (q (w 0xc2d882e70052 0xc440082ed058a 0x17d4341895114d2 0x26d20c4c0351112) (w 0x1bd44cd858b09fe 0xb9c01482a10626 0xc440082ed0e46 0x62401a85f514d2)) (q (w 0x2f9a01ac0351422 0xd43f185ef07fa 0x132c25d89968313 0x26542c585ef130a) (w 0xbb416287231336 0x110c22380311002 0x6ac6be899a8357 0x225a0d5c03105da))))) (q (q (q (q (w 0x162c37f82e71666 0x271a265c64d0bde 0x148c356877d02de 0x169c42881d51a42) (w 0x1ed47c786950766 0x3bc2ae82ed0996 0x20041a4803506ee 0x1bfc5348189169e)) (q (w 0xc46be86570b16 0xb9c0148db7094e 0xb5468443b38bde 0x17bc4a882e70766) (w 0xbb40d587e30b16 0x1a5c68441ab806a 0x2e846ff87b485ab 0x36dc025844305aa))) (q (q (w 0x1bfc2c58d7d1786 0x15741768801058a 0xd453483770062 0x6240d5899b0bf6) (w 0x3c9c159404b85da 0x2ccc398867f0446 0xfec20081890e46 0x35f42c586ff0096)) (q (w 0x20041628bc30062 0x25442f782e705da 0x70c6bd41ab8fc6 0x6ac3da86950b4e) (w 0x35f44a88bc31b6e 0x1f8c37f858b0bde 0xb140c4804b07f6 0xc42ae82ed1002)))) (q (q (q (w 0x2f9a025ca6906ee 0xbb437c4035806a 0x6ae28c8aa28313 0x2ef2111c3a71329) (w 0x240c1c542b38f26 0xb1459980310aba 0x6242fd82ed1002 0xf3414d42d5806a)) (q (w 0xb9e03a811b1416 0xcc25c85110f9d 0x3ec36f8d191b72 0xe2c5d983c905fe) (w 0x163c07781b305ce 0x1d42348b330096 0xb14391803505aa 0x29a41bb82ed1002))) (q (q (w 0x241a025c1890bf6 0xe2c4828183020e 0x2d3c53482ed0062 0xd40c485fb07fa) (w 0xe6a018c8cb0096 0xb201ac92b1d6a 0x1194649404b9dea 0x9d405b40fb88e2)) (q (w 0x3d220c1ce090cfe 0x62623884651916 0xb561e6887d07d1 0x269a173c0111b95) (w 0x14c4d942ff9c5a 0xbfc4c740498092 0xece00b8e4480a7 0xff628a8eb50a1e)))))) (q (q (q (q (q (w 0x23921d9c01b0765 0x346c1d944698372 0x132e0dc8469185e 0x12ea26fc47919c5) (w 0x27aa272cb39130a 0x208456345658916 0x19d42a88b8e8b83 0x17be46488e08b87)) (q (w 0x10a43b684e30765 0x10a63a587930dfa 0x17d628885190765 0x1fa2fdc307176d) (w 0x16c40f38e6d049e 0x1d042e0893080ff 0x1a563d789aa8b83 0x270234bc4710765))) (q (q (w 0xd1c49346f98626 0x306429e83b28e13 0x1d6229ec4690afe 0x1c8e37a831b1c2e) (w 0x1e6c3a98f3907f9 0x398c5598ca48e8b 0xb9617280288ea7 0x2d415d84a30d5d)) (q (w 0x2d637a8b27153a 0x35fa251c26916c5 0x2d8c13482190caa 0x86623e8aeb16ca) (w 0x15ec2c181b70a3d 0x314a134c40107ee 0x175467b46558502 0x25f405a47598b12)))) (q (q (q (w 0x12f205ac62f153a 0x249a086c493021a 0x1e9439e477b8692 0xd245db473d8dfa) (w 0x322c67747858542 0x116461d478f8766 0x17545f68ab91182 0x162438a86590c5e)) (q (w 0x2a9429247b58e82 0x1ddc3da85030ac2 0x17542c487151cc6 0x140e32c862f0e82) (w 0x9fc31981d710ed 0x36ac63985248c67 0x205c4408ab11146 0x162432c87151022))) (q (q (w 0x236c00c45258baa 0x7344248803104e 0x1c9424889c48eef 0x1f3e79b89988f6b) (w 0x268a19fc33f1ec5 0x11fc23e88e3136e 0x20063928c148fc7 0x30bc6dc851508d1)) (q (w 0x14ec6dc44699a36 0x167c2c2857f08e2 0x205e39583629027 0x236c41389311195) (w 0x41c4c689291292 0x268c4cc86590216 0x1e8c3d2898f1352 0x26744d387a70f26))))) (q (q (q (q (w 0x358a3d3c0f10062 0x13444cc48218a76 0x21461bb8aba9057 0x21ca43bc827174d) (w 0x2acc77448738baa 0x140e378850310fb 0x2f4a428c73510a1 0x2e3a444c3ab03b2)) (q (w 0x1cac2a887730886 0x226e4288d66912f 0x26a444d80151331 0x5642889a51a96) (w 0x36e425b8ca11ab1 0x1a0c3d0841b0a92 0x13244cb872b002a 0x21444d2889b1332))) (q (q (w 0x265c2a1857f1352 0x1e8442889a50992 0x6fc4d4889b1332 0x352a00ac89b1332) (w 0x26a442889a51af2 0x544d18cd308fa 0x340200ac89b1332 0x174c14548c990a2)) (q (w 0x109c2108e650c52 0x3be42918db9134e 0x1dd42c186410b0a 0x11f40d8892906ae) (w 0x263400a88c90f62 0x6fc42889a505b6 0x6c40df8c2a8363 0x358c0d8c8c90f62)))) (q (q (q (w 0x184a145c851134a 0x17dc55346298786 0x239618a89288c83 0x1392481c3c31b39) (w 0x111c39783c90ba6 0x35846ba8c490cf6 0x1dd41458851134a 0x124c41944e5802a)) (q (w 0xb44a585790986 0xfdc20084e503fa 0x162c33d8447087a 0x35d41e4872f1892) (w 0xa2c3ba85d31ac2 0x7f642889a5002a 0x130e4ce80311349 0x2282272c5f71b25))) (q (q (w 0x22ec45888271562 0x38022bcc7190692 0x33fa450c99b022e 0xd44828053033e) (w 0x1d544c7894b09ea 0x241402987ca920f 0x33423e5c755131e 0xd2c0c08a7b0126)) (q (w 0x97441f87ef153a 0x4a446d88d30816 0x24a46c28db31b72 0x2eec37385231042) (w 0x1f2c0db80e10afa 0x1bb4162899f1322 0x2adc4c78349134a 0x24a2049c7410202))))))) (q (q (q (q (q (q (w 0x24c0ca819b1776 0x263c4d286ed120e 0xbba049c101156e 0x4040de8b7701c6) (w 0x18ac251810481c7 0x11f43ba8093134e 0x217c41980e311c6 0x24e162828b1bce)) (q (w 0x24c58c812f1b71 0x379c4198101156e 0x13244cc899710be 0x174c6ba85db09a6) (w 0x22844ce86ed0e6e 0x26946ac8719134a 0x263c02989928127 0x38e48289a70dd2))) (q (q (w 0x1fa20c0c199127d 0x26941bb87410376 0x336c64c425d90a2 0x13544ca81fd0796) (w 0x20cc26489970212 0x38407480e70052 0x21444d2825d120a 0x1cd416282ef04bb)) (q (w 0x182c34a44a3856a 0x3df415d89a31332 0x26744c783130722 0x128c4d2803110a2) (w 0x128e15086f301a6 0x66c3d7846911c5 0x1e144d18905032a 0x267c18983910302)))) (q (q (q (w 0x21444c78031133a 0x24140cc87ca8303 0x3a4315c6f3131e 0x131c4cb81810052) (w 0x21444ca80d30de6 0x26544cc84d5134a 0x3a401484a31efa 0x60612e898f0c56)) (q (w 0x5416280e905dd 0x3c457c425d8302 0x1af40758c951066 0x265c3ad80291962) (w 0x2a745e489951332 0x20dc26a84d30992 0x24140298a8f0a0e 0x1d544d2871304ba))) (q (q (w 0x60400a898f1352 0x237c465825d8de6 0x1d5448280530332 0x544c7834701a6) (w 0x31c2251c6f30302 0x2be4620858310a6 0xc40db85430f36 0x266234ac1090ad6)) (q (w 0x2c9c41b8695027e 0xc4c56e82bb132e 0x3a46bb80290542 0x26a4069825d0946) (w 0x60400a898f068e 0xc44ce413f8de6 0x26a44d187b30cb2 0x37ec2a18ac88303))))) (q (q (q (q (w 0x131c4cb81091856 0x26ea12ec11f132a 0x2c1c305847d1316 0x47c090825d1df6) (w 0x6e423441218e42 0x36e42898ed884bb 0x11dc1eb44699856 0x150c0648db907af)) (q (w 0x19c46ee87888947 0x1efc69788028d2b 0x20d407b87eb1536 0x37405f849b03ae) (w 0x2edc5f583811b5a 0xa84494819d068e 0xc4c55785890e3a 0x2b4c366899b131a))) (q (q (w 0x26546948efb05c2 0x1cd44cf899109a2 0x21444c78031133a 0x75e37987990e4a) (w 0x35dc4198b7712a9 0xca423d8085012a 0x6840d1890511c6 0x21444c78031032a)) (q (w 0xb842574095820e 0x13fc04a8b8908f7 0x3df418986f51252 0x75c4d48851131e) (w 0x2d204ac8cb134e 0x266c41b87998baa 0x39ec3e081a3070e 0xfb4035841d11c6)))) (q (q (q (w 0xe444d48dd10e76 0xb84569898d0626 0x263c018899d0e6a 0xebc4d183f710a2) (w 0x12ec1e5806b9066 0x26bc36f86db0e4a 0x1aa1c3c4931296 0x124c4d783870212)) (q (w 0x1c944a586db0dbe 0xd1c4938ad280d7 0x2634494871d033a 0x12f46af80f1020e) (w 0xc44ce873500d6 0x1ae3928851131e 0xd1c088c111124d 0x26a45578929033a))) (q (q (w 0x2b4c4c683910e3a 0x267439a89a705c2 0x268c428898f0062 0x1c740888ad2870f) (w 0x24a44c6819d068e 0x140c4d4855505c2 0x26bc59286071336 0x1ac1c384930962)) (q (w 0x264427f84d1132a 0x1cd44d3894b133e 0x21444c78031133a 0x1ae04a89a3094e) (w 0xa204ac6f50f99 0x1ac6b240e981d2 0x2e943148db880d7 0x24a409f8b2a8223)))))) (q (q (q (q (q (w 0x265c26889950222 0x4fe4d3806b098a 0x25bc6dc8bab194d 0x16c3af45039296) (w 0x238c083811112aa 0x6840d18929120a 0xc44a58195033a 0x16e3928851131e)) (q (w 0x21444c78f7d1195 0x1ac5c381111252 0x1c74384475f934e 0xb8425d898d01e2) (w 0x252c6dc8bab0aa2 0x21444c78031133a 0x1f3424883868f9b 0x16c08889291196))) (q (q (w 0x26a40eb806b027e 0x16e4d38b870ebe 0x1ae200854d13c9 0x319a09fc05b1ac9) (w 0x32bc34841d78d92 0xe6c25d43878cc2 0x5c008801b16d2 0x35e43d085488d93)) (q (w 0xecc0c489bc8ebf 0x31342b583fd07fe 0x1f360078ab715f2 0xa2161c2c30051) (w 0x1c0401440eb81d6 0x1c1638280288e03 0xa2383c7070051 0x77c01442ab8556)))) (q (q (q (w 0x78e0f1802883bf 0x792177c2b505dd 0xad419a41e5856a 0x74615a81d0866b) (w 0xa23f5cb950051 0x361401440e581ca 0x208615a8e2a8fdf 0x2112450c2b51879)) (q (w 0xad453a4845856a 0xfce15a83f2920f 0xcda487cefd0051 0xad47074337856a) (w 0xcb619680289257 0x2a02373c2b50dcd 0x3b40144933856a 0xa6431802881db))) (q (q (w 0x902431c2b51425 0xad40e04241856a 0x33e15a80ce8383 0x1042132c2b504c9) (w 0x3e438442b5856a 0x51615081448823 0x3bba0d8c8910361 0x17c448388918b16)) (q (w 0x882483cdeb0b16 0x1c424a4c5890cb2 0x18bc3fe8da71d5a 0x2ac44598a9d0e82) (w 0x1c4645c88a31162 0xade29b8531056d 0x1de454a84371599 0x39c70c44378e82))))) (q (q (q (q (w 0x3b5c1a98acc92a3 0x34c37d82ba92a7 0xbc46578e6092fb 0x17b43fe868d1cb6) (w 0x22e445188b3153a 0x22c45588aed1f26 0x1ba438687370eae 0x1bbc06045ed8e82)) (q (w 0x19642548ac08183 0x122c49b46e98ea6 0x1a5e23286968ea7 0x2b723fec3050585) (w 0x261637980db063a 0x360c34b8ca1102d 0x161240bc5430b06 0x167c74b8c2f1d9a))) (q (q (w 0x87e359821e9367 0x7be1e480cd03dd 0x1e424dac5551c75 0x19d42ff869d05a6) (w 0x1b7c36d84bb09d2 0xb4e1e4872f0972 0x63c17d815f0671 0x91c70187911c52)) (q (w 0x16b436986e10586 0x224401d81c503ae 0xee1d8870703c6 0x1bc466188790d7d) (w 0xc64379875a831f 0x2c9c54e88aa838b 0x164c4bb41d78dea 0x1bc41a482a11782)))) (q (q (q (w 0x1942123c3130e82 0x4bc00b40ef81de 0x22ca17dc3cb156e 0x373219cc737012a) (w 0x115c00845ad8e82 0xec40158cc91d66 0x144c5d54651917e 0x6a463f46bf8a1a)) (q (w 0xcbe380832e8de3 0x31341de8db11541 0x1c063ce85431882 0x1cac3a8854d0f0d) (w 0x22ae15082cc90f3 0x269a4dcc48b15f5 0x26f64fd89e105b2 0x274a4e0c2db1319))) (q (q (w 0x2341d942d985b2 0x2c724e3c59f184a 0x26e44e082d91b1e 0x13544f442d9937a) (w 0x8041048dec93cb 0xb9c1e486e31bf2 0x12ec25e839d01f6 0x379455b87e51b12)) (q (w 0x1514399811313ca 0x24bc4e4856513da 0xd544de82d912ae 0xcf4127834d06b2) (w 0x1ccc65c8cd881f7 0xc42a282648403 0x1bcc18e836684cb 0xb9e2a1841e85b3)))))))) (q (q (q (q (q (q (q (w 0x324a1b3c70d0b39 0x107e4ab8bab0c92 0x2e9a2b2c6e5123d 0x5e615082cd02f2) (w 0x150c6bc841b09f5 0x30ac77585848837 0x191430185a489f7 0x3841fc459d875a)) (q (w 0x1bf456743f981ce 0x24c417983208c8b 0x1c6441f88270702 0xc446d642f38692) (w 0x3d641f643218542 0x221c10f49578c06 0x1964411882d110f 0x2fa2416c3491752))) (q (q (w 0xaea4deca8f1606 0xa841898a01129e 0xcfc0bf4a0189fe 0x37440d8a091736) (w 0xcfe1768a4482ff 0x2db21a0c3410cb9 0x221c4114a118626 0x221e58e89ea9047)) (q (w 0x284e16d8dd713bd 0x2a3a528c5f11bbd 0x1341f44a69906e 0xd843c44a758796) (w 0x1d9433987ea86c3 0x266409f84cc8ce7 0x1b1c15644cd932e 0x1d963ce8b3e855b)))) (q (q (q (w 0x3bca3f5c6ef1bb1 0xe445694a8195d2 0x2a9e1708aa5931a 0x15ea559c79b1351) (w 0x3e41904ab98d2e 0xb844d240f9868e 0xace39082b29583 0x7ac41380f51d9d)) (q (w 0xa846d98b9111b6 0xe4459540f58626 0x21fa564c8cb158b 0x2b244d24acf8e2a) (w 0x2d0c379898f159e 0x269256cce6311aa 0x2d0c56c885110fe 0x1c543798e6311aa))) (q (q (w 0x2b666c78d6290ff 0x2b764cb8851134a 0x33640f68a150555 0xcf42578349008a) (w 0x79c12b89290d7a 0x3bcc604877d0832 0x2ac411288a3198e 0x22c445c881b1102)) (q (w 0x1bb42ed8acf1176 0x196438a8775133e 0x1dd423d877c83db 0x265c0f689a50cb2) (w 0x7b456042259372 0x269c56e898f132e 0x342a12bc87f1372 0x8e41bf42ab860e))))) (q (q (q (q (w 0x44220cc27f0d1a 0x265449486071742 0x232a088c215171a 0x159c4928895080e) (w 0x2664088837b0d12 0x1dbc3b887a50db2 0x265c2c7899f0c5a 0x10644d387031372)) (q (w 0x13646dc4111860a 0xfb459483c3075a 0x181c03a88cb1886 0x116422e8451132a) (w 0x11662268991133e 0x26643d281bd0b09 0x113473d837b08b2 0x269c088868b0d1a))) (q (q (w 0x2412088c9b9132e 0x1e9446584cb1e52 0x1bec0bf814286f7 0x39ec1bd89991196) (w 0x163c4cf811106fe 0x26e44cb89a70d06 0x7a441f84191036 0x95c4c684af1662)) (q (w 0x235c46c88a310de 0x1c543ba822511b6 0x263c0f689a50cb2 0x26e44cb89a715ba) (w 0x327c621411190fe 0x3c44828e590f6a 0x3b9c4988f2911c6 0x236c41f88271036)))) (q (q (q (w 0x232c4c684af1ade 0x3c3c39e899905c2 0x269439281110ba6 0x265c56e898f03da) (w 0x196443f89b9134e 0x1dd42d8894b0d06 0x50e3d187aa8223 0x232c4c684af01e9)) (q (w 0x266414a82e1132e 0x269c09f86f30e82 0x1dd42c789910286 0x45207ac1111346) (w 0x24c4c68e810382 0x235423e8de71686 0x399454a85d31ae6 0x13244cb87751296))) (q (q (w 0x62471e4115934a 0x215c003857d0fca 0x6b41c985450402 0x1ccc085892908ae) (w 0x45419e84af069e 0x1dd44a584c9132e 0x4564d28d63134a 0x24a41a78cf31cb9)) (q (w 0x1cfc2348857032a 0x54c55e83050db6 0x26643d48df71aa2 0x265c381864309a6) (w 0x269408a89b9134e 0x268c38a85b101ea 0x16c4cc40f58222 0xa2c6ad405b852a)))))) (q (q (q (q (q (w 0x3d408ac98f10a2 0x140a07ac1111346 0x19346dc4111820e 0xe2c55585510a9a) (w 0x269437f813f0566 0x3d44d4894b09a6 0x1cac2a18bbc82ff 0x252c1c587030f2e)) (q (w 0x37444028db88313 0xa5425b857b0a92 0x712100c5430e56 0x20146e841c58a0e) (w 0x3c1c1fb85430e56 0x3562112c5b10a86 0x356212bc5431596 0x95c25b8db904ee))) (q (q (w 0x16c410089a5044a 0x118c6dc42258e56 0x1cac76081bd00d6 0x6f47cb82578a86) (w 0x263c48289b711c6 0x12e213bc543134e 0x3cf436f8f2502e2 0x6dc2c6857d0c32)) (q (w 0x20fc13b85430e56 0x269c37987371176 0x1e744d18d750e1e 0x624112879b134a) (w 0x26a400a817f1332 0xd021bdc5b101ea 0x1a5c49484d90336 0x4464d189910222)))) (q (q (q (w 0x1b7c55180331e99 0x1dcc3098d771066 0x1ac2428c7107a2 0x18b431b86350222) (w 0x39ec2268ad70d26 0x6dc12b857d11c6 0x228c13b837b1962 0x1cdc45d88b9107e)) (q (w 0x26944d18d750e1e 0x16c4112879b0f3a 0x269c3798015131e 0x26a42a1872b0312) (w 0x4460bf899901ea 0x2634494819b0e11 0x31340788d5f10ae 0x1c3c36685430e56))) (q (q (w 0x35642a18ec0844b 0x1bfc4d2822511c6 0x544c781110e0e 0x5fc4cc8189134e) (w 0x1482088c0f51352 0x626390879b1df6 0x4444cb84c9134a 0x3d44d4817f1332)) (q (w 0x4461a6886481eb 0x5fe3a08d8f134d 0x24a2112c22d1735 0xc46ad422d8726) (w 0x340212bc0f5133a 0x12c41943418062 0x266442f8b3b1942 0x17c401889a509a6))))) (q (q (q (q (w 0xeb4087437b8792 0x1ffc1f2883303fe 0x328409286970096 0x1cbc2f8858b1296) (w 0x305c0ff410f8792 0x121a092c72f0026 0x10f47ac802b17ae 0xec401683e9193e)) (q (w 0xb5475d87fe83ff 0x162c09281ff1066 0xf24624872f0be2 0xdec1a04125821e) (w 0x3d607a899d04ae 0xc44d2837b1ab1 0x200426783d883ff 0xc5425742578e4a))) (q (q (w 0x1dd44408961067a 0x3e5a16ac6590e2a 0x22744e588e3035e 0x24a412b8db905aa) (w 0x148c21684330a6e 0x267432c85dd07ba 0xd06428898f0e4a 0x13642be84631a3d)) (q (w 0x148c4948539035e 0x15ea0d7c999094e 0x102c3d288991e6a 0x14c470a8b11134e) (w 0x8cc3ee8869035e 0x272c348868b11c6 0x26642918991133e 0x2ffa0d7c851131e)))) (q (q (q (w 0x1e943b6857f060a 0x1ef43bc89a70e7e 0x21444c786590e2a 0x227455888a7107e) (w 0xd3c47284ae86f7 0x2274440837b067a 0x1c9432c87150eea 0x3d4a1bdc851131e)) (q (w 0x272c0d788e3089a 0x1bfc4c7834106f6 0x13444cc8d5310a2 0x19642ee80f50a46) (w 0xe020d7c1ff133a 0x6540dc87a500a6 0x21444c7857d0af6 0x11b412b8db88683))) (q (q (w 0x272c471834108f2 0x13544d28851131e 0x236c46b883f1146 0x17741ee871519be) (w 0x263a1a0c99d0cb2 0xd441a1898d05b6 0xd06291882b0682 0x22744b083bd1c75)) (q (w 0x263c1a6827d042a 0x85632c85dd10a2 0xd0e1c38c89043d 0x14b449482151acd) (w 0xd0a10ac99d0a46 0x2ac444086590e2a 0xd0e45c88a31162 0x113422f8f5311c5))))))) (q (q (q (q (q (q (w 0x6bc10a89990a46 0xd4607a81ff0682 0x263c1bd827d0d21 0x13544d288510dfe) (w 0x6bc10a899906a2 0x148c2ee86590682 0x6be0ff899d01ea 0x354c02dc14300b5)) (q (w 0x15f20a1c1af1346 0x2664291847d036e 0x6be283890509fe 0x36e472f81071a89) (w 0x24a46f281a90b1a 0x148c72a842d0a6e 0x8560a1899501ea 0x854566836712a5))) (q (q (w 0x19642f687bd0c6e 0x266448281af1346 0x13fc28284db0a0e 0x129c07a8991133e) (w 0x22c45588143132a 0x267438a86ed0e6e 0xc520d7c74103fe 0x24a44c682158e66)) (q (w 0xcf438a835906aa 0x1d8419589048683 0x2eec34b87e9020e 0x148c4c88de906b6) (w 0x1f74418833d0d06 0xcae4948999133e 0xcac10ac215095d 0x22c444085231252)))) (q (q (q (w 0xcae19e86ed0e6e 0xd46298853707e9 0x201c4048d030656 0x1d5c3de82f10682) (w 0x148c4c8899f0cb2 0x22c455888810eea 0x21743a0875b0472 0x1bb439b88b3153a)) (q (w 0x9e47c3432b8e2a 0x195c72a86a511c6 0xd3c4cc8f9308fa 0x263c37685230a5a) (w 0x134c29c43418516 0xfbc1aac3f110d2 0x129c4cf863d0fba 0x268c145898f1976))) (q (q (w 0x3d4437688b3153a 0xa2c4c780530682 0x18b419589a30c06 0x6bc3ad885d0472) (w 0x3d42c787550e82 0x22cc54e8143132a 0x1bb439b88b11562 0x6be0ff899d0e2a)) (q (w 0x6bc4d38df71ac5 0x12e41de82d48473 0x268c3b886d10db6 0x210c1e0821e85ab) (w 0x10bc3ee877912c2 0x1a2c7478f5706f2 0x394416a862d189e 0x22042538523133e))))) (q (q (q (q (w 0x22e445188b11562 0xc1438a86ed0e6e 0x88216ac9a30cb2 0x1de43ee86b91086) (w 0x87a195c71519be 0xd0638a8caf04a2 0xa0c2308d8f1331 0xcac17887dd101a)) (q (w 0x1a2c117842f0682 0x2204253899f189e 0x22e445188b11562 0x269c38a86ed0e6e) (w 0x358a117c98f0cb2 0x8bc316876f0f5a 0x8e44d182d5131e 0x26740a180f5060a))) (q (q (w 0x6bc4d3870303fe 0xd542ab422f9252 0x644e042398fba 0x2eea16ac8b11562) (w 0x11844cc82f19bd2 0x313c3458283089a 0xb543ee8239101a 0x24a445c88a3131e)) (q (w 0x1c5437687370cb2 0xcf410a899f094e 0x129c291899f0656 0x22c455888810eea) (w 0x24a438a86ed0e6e 0xb544c742158cb2 0x1a2c16f85571cf6 0x14a421784531332)))) (q (q (q (w 0x228c4ca821507de 0x1c5437687371172 0x24a210ac6591252 0x2eec62a823985e2) (w 0x2b5c22684d31332 0x228c32c89290466 0x1c5437687371172 0x113411c8d628467)) (q (w 0x228c119868b1eae 0x1c5437687371172 0x3ec3bc42338cb2 0x103c4b484d309ba) (w 0xd0c1a0842f189e 0x264432c8233042a 0x228c4588ab11102 0x1c5437687371172))) (q (q (w 0x8563d48aca81f7 0x8bc07d89a31ac6 0x267407a85230b1e 0x269c0a1899503fe) (w 0x3c8474740fb835e 0xd3c20c832b0686 0x2ac444088bb107e 0x196445c88a31162)) (q (w 0x1de41ab898c845f 0x8bc4c7817f05b6 0x266410a89a30cb2 0x3ec29685310a6e) (w 0x22c455881af134e 0x163c4c8899f0e6e 0x1c5425380f50a46 0x50c4ca81ff133a)))))) (q (q (q (q (q (w 0x6dc02940fb8dda 0x141c0db890482ff 0x15f40ca817f1712 0x266410a847d134e) (w 0x3d4291852d069e 0x263c0ff8d750dda 0x50c4ca80fb03fa 0x358c23e8f5c82ff)) (q (w 0x3ec6ba817f1252 0x3ee0a1899503fe 0x5fe39287a70979 0x2b4c4288ac5131d) (w 0x148c36f81af82fe 0x268c0ff899d01ea 0x50c4ca8efb00b6 0x85607d89a50e4a))) (q (q (w 0x267407a8523035d 0x3bec02d89a303fe 0x26943928143132a 0x14b44cc41af81f6) (w 0x1341d689290f1e 0x1362918a751946 0x27c33b802b1799 0x8be1d886070dfe)) (q (w 0x16ac5d5802b1cdd 0xe741d887c1045e 0x6bc2498491009a 0x1bfc02d8607042a) (w 0x50c4ca80fb134a 0x13607a85231296 0xacc303813f0f9d 0x26a407a85231296)))) (q (q (q (w 0xfb479e8baa80b7 0x1b342d5802b07d2 0xae1d884910dbe 0x68c56b8c510709) (w 0x1a5c4718e7b1332 0x3ee4d1844d193e 0xa632688630051 0x1ee413b890d1361)) (q (w 0xf0c5d58dd10052 0x3ec4d183b10dbe 0x22ec41f88b91146 0x1c3c37685d30e6e) (w 0x26944a5802b0c06 0x1b6c24886cd00b6 0x26a43958015131e 0x148c0ff899d009a))) (q (q (w 0x228c07d80cd01ea 0x1cdc45d88b9107e 0xec401585d30c06 0x1cac07a85231296) (w 0x1b6c00a898f1352 0x269438786ed0922 0x267402686cd00b6 0x42425d402983fe)) (q (w 0x124c014839d0796 0xa607a85231296 0x243c54d85d31b3d 0xb0c14f86e10596) (w 0x36e43a884f302be 0x1c1c0f180ed010e 0xec437680f50a46 0x3c464780e705de))))) (q (q (q (q (w 0x404419806f0e6a 0x2ab40ff899d0e1e 0x26341a3872b1b76 0x263c07a85231abe) (w 0x26a45578929002a 0x2662015c029009a 0x1cdc2698d75117e 0x404419806f0dda)) (q (w 0x2ab40ff899d0e1e 0x3d429180291b76 0x21e02689a90e56 0xb2c182829f0585) (w 0x22ec41f88270702 0x1c1c0f180eb010e 0xac48281990642 0x357c494898d068e))) (q (q (w 0x1c3c0808833155e 0x544c781ff133a 0x2ab4078872b1b76 0x148c02689a90052) (w 0x1bfc02d402981ea 0xa60268029134a 0x1e6c100402b970e 0x266402689a903fe)) (q (w 0xa44ca8d530056 0x265a015cd4b0053 0x269409f89990312 0x136014838b0056) (w 0x1ebc1708aa51345 0x26e429181a90afe 0x21444c78031133a 0xac4d2813f1332)))) (q (q (q (w 0x26a429a89290716 0x3d40148997009a 0x35047288e1480b7 0x1f8c4d18f0f0302) (w 0x15fc2be87af089a 0x20fc5588e8d035a 0x141c3ad88cd1182 0x24a402d890500a6)) (q (w 0x14d429785330e82 0x266438d804d1352 0x214409f899d131e 0x1bcc01589a50062) (w 0xa44cb838b1372 0xa64c880f50a46 0xe4c249802f1c21 0x1c945d28857020e))) (q (q (w 0xc44ca84c7132e 0x232c37d8ad08057 0xb844c6862b134e 0x21444c7834f120a) (w 0x3552015c02b1252 0xb9c4cb404d852a 0x214c1b184c71b72 0xac4d487210f36)) (q (w 0xc44ca804d1346 0xc420082568057 0x269c0298d0680b7 0x26a4201834f0332) (w 0x15142a185411252 0x138c02689a31aaa 0x263c482802909ea 0xc41b7408790a2))))))))) (q (q (q (q (q (q (q (q (w 0x24a4440831481db 0x382c4c688c1067a 0x19643e58bb11712 0x3b46e989a90e2a) (w 0x1bcc18c851f07ee 0x267448284f50eaa 0x3c3c4d18851131e 0x3b602d87250062)) (q (w 0x36c07ac3110f09 0xb84465898d01f7 0x2b4a0a1c851131e 0x1cd448281430df6) (w 0x47c4bf415f832a 0x100c0af89a917ba 0x263c02d80ed134e 0x268c2bb819510a2))) (q (q (w 0xac02689951aaa 0x354c4ca8029010e 0x2b244d1402b932a 0x26940188295133a) (w 0x145c4d3899509aa 0x354a026c02b0052 0x143c6dc82e70f36 0x26a40db80290a2a)) (q (w 0xac2638997009a 0x10442d402b932a 0x21446a9404d974e 0x20ac4ca802b131e) (w 0xb846b3402b932a 0x3946888832810f 0x41c0d288f501d2 0x280478089a681cb)))) (q (q (q (w 0xa431480e50df6 0x21c4c684c5132e 0x27c17740e58056 0x1c9437340ed80de) (w 0x3b44198c350202 0x40477840ed8056 0x26920afc493186a 0x255c04f89a303da)) (q (w 0x4944ce83b100de 0x306c177409f8056 0x49603183d10876 0x3b4419815702bd) (w 0x3b60158029024a 0xac07681251aed 0x14642fa8bab013e 0x4fc5e288cb0a22))) (q (q (w 0x24a429684d3134a 0x21c262899701ca 0xddc01580291296 0x263437d80fa810f) (w 0x6846b382e11196 0x4fa043c087120a 0x26a426989a51d72 0x263a043c02b010e)) (q (w 0x21e043809f9136 0xc44ce8aa71371 0x181c3e78851131e 0x13244d286ff0056) (w 0x7ac76740e5810e 0x375c40e88cd01ae 0xc4c15089ab1762 0x26342578ad30de6))))) (q (q (q (q (w 0x268c3d78efb0e4e 0x263c75b87cf01ca 0x214437f8607133a 0x26e426489a50062) (w 0xa427a858f1322 0x39604389990056 0x3b630387250e79 0xa428a850f1b71)) (q (w 0x263a092c0871332 0x1c940768efb029a 0xac072899710a2 0x24a076c0871332) (w 0xa427a8bb1116a 0x26640728997021e 0x2694376802b010e 0x38c01d8928829b))) (q (q (w 0x20cc6ba806f01d6 0x5344d48cb10f3a 0x43c4a5898d05de 0xac072899710be) (w 0x14c4d380ed134a 0x21c4cc85770ad2 0xb04796403b8052 0x1b3436f839d1792)) (q (w 0x357c08587e51d02 0x252c2b485770076 0x1bb4482885f0052 0x267407689a50e1e) (w 0x26640728997021e 0xee4d3802b010e 0x35fc328823b03c9 0x1cdc2e98d750b52)))) (q (q (q (w 0x147c45984270842 0x42c74084571792 0x1c3c37689050052 0x43c4ce80ed134a) (w 0x21c4cc8d2d134e 0x3ae01580e5132e 0x379c4948d7501c5 0x32c440b8833035a)) (q (w 0x217c087814d1352 0x3944cb80871332 0x269c07689a50056 0x1ccc07540e380a6) (w 0x265c01d80e3131a 0xec4066403b81ca 0x119455b81011066 0x143435f8db9019b))) (q (q (w 0x217c014894b0a26 0x3944cb80871332 0x2f2445940e38056 0xec0fe8db50e6e) (w 0x3b44d286ed0e1e 0x265c087899d120a 0xac043899901ca 0x33201dc0e3134e)) (q (w 0x145428781251756 0x3944cb885f0076 0xa401580871332 0x1ff45b840299296) (w 0xa2c3ce82ef1352 0x3804459886b1346 0xe8466a89a50e26 0x263403783e70e76)))))) (q (q (q (q (q (w 0x3d946bb85d31066 0x34f44dd81010216 0x2adc2a083d10b3e 0x269c6dc8bab08ca) (w 0x13d428b85150a1e 0x6dc014899b1296 0x269404d898e8057 0xf7c0b68801071a)) (q (w 0x175440986f70066 0x14ec2be847d1346 0xa44cd8ca1133a 0x32844008c0c8077) (w 0x22042e78014810f 0x380404d88b1131e 0x266c2ea871d0dee 0xe443e740cd8052))) (q (q (w 0x2b4c55d817f0e72 0xef41f080cd134a 0x11f44d1803b010e 0x124473c857d133a) (w 0x346dc853b1942 0x24a4419898d00de 0xa408381010216 0x204c6cd855d07ba)) (q (w 0xee6bb81b70056 0x268c4d383911319 0x1ebc3d282e11576 0x21e4ce87351196) (w 0x269c1a782350b59 0x268c14587a9131e 0x220455885cf1016 0x45c70088b31162)))) (q (q (q (w 0x36e42058087134a 0x2eec291853b1252 0x26441de83e30afa 0x16244098d9b0dee) (w 0x267438a80291336 0x35bc31389a2810f 0x22c47328ab1134e 0x26940498357022e)) (q (w 0x24a42918725131a 0xe4c25d84bf182e 0x32c44ce89a9010e 0x49c41984931676) (w 0xa46bb803b11ea 0x31a201dc02b036e 0x263c4d3834f0e82 0xa92043c28b0f52))) (q (q (w 0x1dc44c783050222 0x25644d386cd0f5a 0x21c4d186150e22 0x22ec458881b1562) (w 0x2694211870d1c02 0x1cec291840b07ce 0x3a44d48c8b0ba6 0x31d417d892901a6)) (q (w 0x2be40978d190976 0x4240318de51a22 0xec005803d0796 0x267c0db802b1026) (w 0xae014899b1322 0xa461a8d491a31 0x2cbc34a8a7c8077 0x266201ec4730c8e))))) (q (q (q (q (w 0x238a043c02b1ace 0x3c44538b771ad2 0x2edc6d680d31412 0x1c741508347033a) (w 0x18b4182898d1252 0x191446582e10aaa 0x1bdc4a582b31556 0x1bf4428898f094e)) (q (w 0x4fc5e289a30baa 0xa44cd8031133a 0x7ac3bb82ba8127 0x12bc150882d0a4a) (w 0xfc170824f131a 0x252c4cf830514fa 0x1c542ea813f1322 0x26744d486590c66))) (q (q (w 0x1bdc428898f0062 0x1db2066c0291336 0x42401d8c750e76 0x5b46bb80e70796) (w 0x129c0148e73019a 0x268c37e872507ba 0x21c049813f178a 0x3572066c02b1332)) (q (w 0x173c1de84bf138a 0x148c60488d5110a 0x1dbc36d873f02fe 0x1c94014899b0ee2) (w 0x1bf43aa8851131e 0x38e018899d0cb2 0x396392873b0075 0x238c73d88811dc9)))) (q (q (q (w 0x252c1de8e590b9e 0x266c2ea802b1332 0x2c52074c6590052 0x41c47a80e901ca) (w 0x38c182803f1252 0x263c018899d019a 0x4fc5e289a310a2 0x266404380931352)) (q (w 0x21c39a8ad30056 0xc143e9898c810f 0x2aac32282e10c5a 0x39ec230821b1352) (w 0x26745e289a30baa 0xa44cd8031027e 0x2c8c4c78d6711c6 0x52c04381b50366))) (q (q (w 0x4fa043c02b1332 0x134c4d28093978a 0x71c2a88ea0819b 0x86c4d482e10f26) (w 0x4fc392899d0bea 0x134c73d89a50062 0x2c8c4c780cd1346 0x6d40d98161034a)) (q (w 0xac4cc814b0052 0x29f40e340e3810e 0xb8477b86791da2 0xa44a5879309ce) (w 0x4fc2fa83c30e4a 0x396043802b1332 0x327c5cb8cb71065 0x26a410d82791cf6))))))) (q (q (q (q (q (q (w 0x14641e18c3501ca 0x1c944ce85f50a22 0x26640148031027e 0x268c07180870056) (w 0x26646b3816f06ee 0x4fc6b340e38056 0x38c49486290bea 0x27c043802b1332)) (q (w 0x2664066802b1332 0x19bc273402b8056 0x185457540879756 0xf0c1fb802905a6) (w 0x35842ea84c2813f 0x3364d180291336 0x3562071c45d089d 0x2b2455940e58056))) (q (q (w 0x269c2ec88e304ba 0x266c11189950e7a 0xc430b899d0e4a 0x263c01580290d06) (w 0x20ac07289a510a2 0x2e1a072c02b132a 0x54c23440e98056 0x30ac6168db881d7)) (q (w 0x16c07289a30f5e 0x6dc07489990056 0x3a44cc84d5134a 0x862015c02b132a) (w 0xc43d7860b12ca 0x3d541bc85ee81cb 0x21cc15f887510f6 0x39ea074c7410c5e)))) (q (q (q (w 0xe841f3833b00ea 0x3a406683bd0952 0x1d1431789a91ce2 0x36e423280e51346) (w 0xe2c014899b0dee 0x263c018899d1372 0x265426489a510a2 0xac4cb81b7098e)) (q (w 0x2bb424e887c81cb 0x6044d489a301d2 0x1614291879b0f5e 0x1bdc28a84710b1a) (w 0x26e41c580291336 0x267438d8851131e 0x265426489a50062 0xac4cb81b7098e))) (q (q (w 0xc24735833a81db 0xefc25483a9062e 0x220c73880e90dd2 0x3343a2862f1352) (w 0x1bdc4c8899f1346 0x263c4dc80291336 0xc44ce871b10a2 0x131c4ca84c9134a)) (q (w 0x13640158997036e 0x246a074c0ed01ca 0x39428780e90f5e 0x2694263899501da) (w 0x2f1c01589970992 0x26a2015c02b132e 0x31ac4d589290c4a 0x265430588cb028a))))) (q (q (q (q (w 0x1bdc3d782ff098e 0x13244d280291336 0x26e424584a7099a 0x232a072c02b120a) (w 0x269407280e981b6 0x2cac01589050992 0x263a072c4c9134a 0x39625380e51192)) (q (w 0x206c46581451655 0x214402986af119a 0x268c3178d4b134a 0x122c4dc850701ca) (w 0xa44cd86f7094e 0x512072c02b120a 0x1abc46688cb1036 0x1bdc4d380530c5e))) (q (q (w 0xac48280291336 0x2c9c53440ed90a2 0x34fc18881451252 0x1bdc3d288991196) (w 0xac48280291336 0x3944cb8851131e 0x269c28380ec821f 0x2cac0158905021e)) (q (w 0x146c15940ed9346 0x1e4c25b86fd12e2 0x232a087c7250062 0x15442148555066e) (w 0xc44a58793021e 0x4fc07289970e4a 0x49601588511332 0x12bc2928f291195)))) (q (q (q (w 0x26644c689a91322 0x2674428898f07ba 0xac48280e50062 0x4944cf80291336) (w 0x3b617080ed1346 0x49601580e91209 0x14c283862f031d 0x13444cc873d134e)) (q (w 0x26541118617024a 0x266c4d180cd01da 0x1c9401589050052 0xc44ce80e5132e) (w 0x2dbc16c40ed90a2 0x129436186bb1a46 0x232c092c8c310b2 0x241437b89a700a6))) (q (q (w 0x88c428898f0056 0x26a209fc0291336 0x3ac25181950286 0xac48286f7027e) (w 0x265c02d80291336 0x4fe07687af01ca 0xb8446580f51319 0x2414014899b0dee)) (q (w 0x654428898f0056 0x265c07687af01d6 0x269c25189a901ca 0xac482813f0a0e) (w 0x3944cb805b01da 0x20ac015890501d2 0x484626405b932a 0x182c6e186cd0f5e)))))) (q (q (q (q (q (w 0x265c02d80931332 0x2caa074c0ed01ca 0x3a44d489ab1e52 0x26644d3832f0f5e) (w 0x16c049860b178a 0x1bdc428898f01da 0xac48280291336 0x36e202dc0e5132e)) (q (w 0x269455b8a4116ae 0x3944cb815300b6 0xc143828ab1023e 0x38044c380c11162) (w 0x2414014899b0dee 0x16c4d2870d0056 0x34fc494834f032a 0x24e072899702a6))) (q (q (w 0x1cbc1e486010075 0x265c01485d3022e 0xee02d89a501ca 0xa2c4c7809301d5) (w 0x3944cb847d0076 0x269c0298e328127 0x38044598a9d0126 0x266c37b870d0076)) (q (w 0x269401589050052 0x24e145847d00b6 0x1d6c0858c471319 0x266c37b89a700a6) (w 0x265c395802b0052 0x128a029c0f101ca 0x2204380805302a6 0x22cc4588827153a)))) (q (q (q (w 0x16243878e011176 0x2b2c4ce811709ea 0x24c4d48543199e 0x265c014899b0516) (w 0x356402d89a501ca 0x26946b1805b134a 0x11f401d405380b6 0x26a42838b71030e)) (q (w 0x1ea43ce89a705fe 0x269401589050052 0x358c08a805300b6 0x359a01dc05b134a) (w 0x10cc407405380b6 0x360412f85cf0cb2 0x266c4cf858903da 0x268c07289970052))) (q (q (w 0x22ec41f803b019a 0x2ac444088b30d6a 0x1c3445c88a31162 0x3a4a049c05b134a) (w 0xb4c1378db900de 0xec4a58ca10792 0x3a607289970a86 0x266c4d382ff16e9)) (q (w 0xec4d1802b0052 0x265c21e809e81d7 0x27e01d805b01ca 0x150c3cb85bb1571) (w 0x6f403a842481db 0x24a471b82791cf6 0xf2434b839303de 0xa44cd86f71942))))) (q (q (q (q (w 0x3344d1802b120a 0x265c02989990076 0x1d602d89a501ca 0x24c1de81990459) (w 0x220403a899d0b9e 0x1bdc38687371162 0xac48280291336 0x3344d180e5132e)) (q (w 0xf7402989990076 0x3aa03ac05b134a 0xac48289a70a0e 0x2f7404f884e8127) (w 0x38044598a9d0126 0x150c074899d0e1e 0xa44cd80751352 0x16c4d280e5132e))) (q (q (w 0x14c4cc803b019a 0x1d6286840280a7 0x16c4d280531ab1 0x39456c899680a7) (w 0x334700830d134e 0x267c4c880291336 0x14c4c780150e1a 0xec4d1805b134a)) (q (w 0x2cb200ac02b120a 0x122c58e40298a26 0xba400a402b9b1e 0x2d540e887308077) (w 0x16e29d88bc80a7 0x3caa049c43d1e65 0x28bc42d87f9068a 0x1c4c1508005017e)))) (q (q (q (w 0x122c26a833e800b 0x1bbc70f409f802a 0x2fe16280030542 0x3e2066c2dd0029) (w 0x28ca072c71f0332 0x1db2074c10915ea 0x286a075c76b1902 0x2c400a806900ba)) (q (w 0x41c01340f584f2 0x10041fd848481f3 0x45e1d08b00822b 0x2204558821f1839) (w 0x77400a41218cb2 0x50e3028014827f 0x2d20a6ca790975 0x1d0c4ae41578626))) (q (q (w 0x73402285b882bf 0x25440186b9043e 0xc4c54e8cbb0eb6 0x2560fb8014808b) (w 0x5fe2a185090029 0x27420c0c34904a9 0xf244ba41878992 0x1ce03980148313)) (q (w 0x8f20c7c48b11dd 0x6be4b387670ce6 0x6d65bc84d51489 0x6f63a587970ed1) (w 0x160a092c0db0249 0x261c2e98105088e 0x2de4522802b13d6 0xc143d481971492)))))))) (q (q (q (q (w 0x24da0e3c23d08d6 0x8f423581c71e26 0x2de452286ed0f52 0x7463d48c18838f) (w 0x33a40eec59d1a49 0x355c36c874d03a2 0x29143d48703038e 0x1c0c0ee41c796f2)) (q (w 0x355c36c8b79148a 0x66c47741d18f52 0x23dc74e828d126e 0x1d343a781d119d2) (w 0x27ac3d489671aae 0x7460e386430056 0x66449b8f311a49 0x74428b823d1226))) (q (q (w 0x1ea401589eb038e 0x2eda0e3cb79148a 0x2ac432b80db1d62 0x174c41a8105035e) (w 0x24dc4c3834f1cba 0x15d448986ed035a 0x292401589eb02c2 0x29143d481970666)) (q (w 0x71c0ca830516f2 0x392c2e28ce8820b 0x1d3c4cb84f10c0a 0x259c0828d570e9a) (w 0x13c400a41058f52 0x4146fb8c37047a 0x6d451241058f52 0x38dc489817502c3)))) (q (w 0x9e45228a3b0dd6 0x2de401589eb020a 0x28944528630835f 0x6bc2e985e50bae) (w 0x2de452281051476 0xd7c46b07ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,51510039270701650262369069227596488723),(3,68010194853064910488985750),(4,421969742839352174943318742096617521856516),(6,68009641239055924328562821),(7,163),(8,119860593524869),(10,168),(11,119860593524871),(12,1720444884026351671),(13,119860593524883),(14,981897982155915292),(19,139104865665144),(20,9445872508951267483836),(21,16980385985),(22,1044949476249747589),(23,126457260597391),(24,2040039),(26,68010231742054406217244806),(29,193),(30,42540468506039465927891830389152694429),(31,4685909879624235917343),(33,886458763716739102561779728391),(34,2556470460987716264446707545583881933803497544588328288300),(36,70126220915305778919956615),(37,8560302679977648242821),(38,11437512784544503603207),(41,5132058769976014962597928430387253),(42,67102725648525156399825031),(43,77077913371533560258347208),(45,74961702855361106359713912),(47,61964864567030738534408327),(53,9408947489558740263112),(57,1187977),(58,9335065932723051700289),(62,386578382959305066761281567924922548912145),(63,345767763420896643920314199892274473918470),(64,262466260059102798556430442500),(67,5192928280800687553055973053112482),(70,1153060607929073883),(71,515044718053547153251739172996),(73,9076843046387410673871),(74,15503646887),(77,299616552525263421529078882321),(79,16980295753),(85,1139537164662710374),(90,126035128889807458127020085),(95,435612607391058122191267726686163176669190),(96,314473343821745462803484106781),(97,129660319644891343849947155),(100,1148557009375387855),(102,183),(103,619044377583625476289812717621),(111,8449545644995674964101),(113,2515298597341651348065471051612188),(114,3210026233041367851037),(116,9150584977883774517320),(117,633901773896676373164203671724),(118,77078356133921527313391817),(119,7932964723096904826934),(122,614066621905435571060833452081),(124,1139547055838126200),(125,38387674710153792818774045),(127,1116980128896811128),(130,9335137994716412035158),(134,1108007568553533587),(135,5172640921855542077620071496433820),(136,14093884491595489222703),(138,1080984321119551632),(139,12544673245775715254292),(140,14362280022),(142,614073270296354544392610226198),(144,124826276857169123924754470),(146,309520072064621083046221094941),(151,1013430327111630998),(152,16643981366),(154,9224385467181551575197),(159,15369347237),(160,1108007568822427809),(161,16175145189),(162,11363716799950899027997),(163,549710363109187388973622886534),(164,77076954032733892203765910),(166,4564091872093458728491768161214614),(169,1153060607929049303),(170,5192928284428313634194741529944150),(171,126035128889807458127061045),(174,5030594721826091982150836178559096),(175,1711436585662898236),(176,14362935382),(184,1035942826683719814),(186,1139543211977023645),(188,93696104699462275607814171),(191,9408924972110761877666),(192,7646782895130054670844387771473973),(193,628946084324630586615332479116),(195,117659958976566),(196,9408879932815282159817),(199,139102583390224),(203,633902378470253128074651156566),(213,5131989433544352968066905574359180),(215,5132046384832781662680032886833183),(216,132506252288193),(221,4612235524106072006685),(222,9408979022453854183644),(224,628946386224138682986409828405),(225,112163609419941),(226,1711436586065338397),(228,287221736446420953760455196701),(229,1148550411231920335),(230,1787965339506745350),(231,70126220901799928511668391),(233,69822882408029478682918998),(235,126035128867268016761905172),(237,1315106069726666756),(239,125905424130100),(249,999920074226901139),(253,8523220018653901873302),(257,1035927981531652230),(261,886400735498763035597200941135),(267,1008926177124515936),(270,9076811512392852299977),(272,59489565169092874325779411905010057288),(274,93091568025197764837515309),(275,9445746393866707402911),(276,102266259734690),(277,30830043577577798159613956),(283,940927521831035346569444827156),(286,9335065932723589333078),(287,9445818464106941382829),(288,5111761502976050173704969630416949),(289,108312969576589),(290,14020088513050675093573),(291,314474552784620701765276704800),(292,9298240003512342618217),(293,9408852910117939150934),(294,3991994022591623291395634858234270115495886892),(297,108210298305266000844955695),(300,70622499146272975151635090492348579887),(304,3456780220052196516919280683034774613589639172),(305,631425288912419899384035377314),(306,38386022452822519503342351345656242229),(307,515045321926098099812703469702),(308,9445867996555345789135),(309,1035932929870848134),(311,8855477608954727776388),(312,3568263527607189246879915393821370851401130001),(329,77380144830927622167339181),(332,1148557009912512744),(333,60150036978055297937506438),(334,9335115478367811158180),(341,11363716802699946532884),(342,9039940546092196282568),(343,9445872508950931800237),(344,7748474768760792842387),(346,614076294640225619794312962101),(347,314468810017930061362114166815),(355,1396149973036613654),(359,9335083938325132976273),(360,67103426737414140121596054),(361,9408879931166014693577),(363,2576165636820861038088427181686846),(364,1711436586065240093),(367,8302025743298309906577),(369,9076883578784056991945),(370,1384500),(371,9445881507353758130336),(377,589390163516779758046256718972248668733462),(379,130870721258093759498174490),(381,8302003219252859027591),(384,990895282651799685),(385,15034024023),(399,14020088508101261893661),(401,76473561187221734990135458),(402,13134568226422474448969),(403,35727262197876672828555502083728638084),(404,720662262109577349),(405,34897343597547565584627032955580259486736526458924),(406,9445872508950931791924),(408,77078356138405333248000157),(409,139652339015799),(410,9298023808194401632309),(412,2535600817613557656701536076996628),(417,113945944480637461352546351),(421,1441187618040832017),(424,123315119551120690450546719),(430,77077913330993465621053602),(431,7748722306209327001313305380241428),(432,633902378359595186575514108066),(437,15385156547615750807578),(440,1144019871287656606),(441,1144019871287582878),(442,11474726029915203174432),(449,8486529194685113376822),(455,114912321380484),(456,38388006967746290789048373),(457,123709488152735),(458,765085332285368784425711026229),(459,69822882403525879189782660),(460,887298196832829572),(461,896305396087570564),(462,950348591616016516),(463,124804368744580),(466,1116979029250982008),(473,131956026753228),(474,125358017413317),(475,8302025738900263403679),(476,125357748953220),(477,125358017388676),(488,122060220784775),(489,609136323133350497794323972231),(491,1139543211977195725),(492,1035941177416278150),(493,14362001462),(505,900805692213338133),(506,15053020595190753755202),(508,923326994590113926),(510,1080987620459790493),(511,131951194325124),(514,986377388634980484),(515,15089914069593136472110),(516,119860593524899),(518,1035913683047718933),(520,309520676343049933326802747423),(521,9408956492909435781240),(525,1148541614467686593),(527,4888635184552671176412663670440000),(536,77380587593335931865243849),(538,34714098371530974360876913147404806476809793323014),(539,4259615217133325877717608864581077478777798686),(540,127008023134343),(543,7637744768020833730696),(546,16913186940),(549,72846562295392469364818062),(554,4686022490505305563183),(555,1108009218089869462),(561,8302025743298712567953),(581,2072663),(586,75566055071188231870718099),(587,2576153250165031468994611160416276),(598,8194407950801318875095517702299680),(603,77380661402831324217827543),(605,122060220711062),(608,1148536115969646727),(613,77380107905922524633079953),(615,1108009218089869447),(623,8302034753246612136081),(624,11363649248705133297709),(626,9408924972110761762992),(628,9408884439714182586569),(631,126458199482470),(637,5192923331156999191128259740041336),(645,8302030241949530955840),(654,138553499295900),(661,106389051208812818512216095),(670,633902377990565719612000018577),(676,1153061706769506511),(683,37480722248663321169739820),(690,136353804419100),(693,140202431144086),(696,1080950232232018052),(700,13909417049207180025878),(710,8302034745000006516893),(715,8117414157133615939717),(716,107598678058758090038738980),(724,1062977070777794724),(727,51177630844841242047513453179290402822),(733,140204712927451),(734,1153054010859307153),(735,1148557008301646014),(736,38388006954214600514904086),(737,77380661434359820211380431),(738,9335137996365679403184),(741,1071984270166769830),(743,13208440776058035019846),(765,287221736446438968159098896404),(766,1040449725516660871),(768,8892371093253386739845),(781,2515281263158786803703400460992540),(784,15237542093418975084594),(786,1148550411231764639),(787,9335137992517053128864),(788,118211393167519),(792,139103657705574),(797,126458199482487),(799,13429788193594314162220),(800,8892402627247341117606),(804,8892375592454497812616),(809,139652339056761),(810,792320012706673068033370742801),(814,279808000370424893023302664236),(820,8892375591354986168456),(829,76775645059170552631640265),(830,980482363435267818592701521951),(831,1144046262788145326),(832,1144045712428351662),(834,76473561187227784720392392),(843,1080987620258488521),(844,9445872500154033217681),(846,8781690632659889864870),(849,945856316234855744563084771390),(854,1144037465621373086),(856,626471413061253001856599474333),(858,3416421),(863,76472860120872193237770402),(866,127243944051482240049889330),(868,67103426737415239834550302),(871,1153060608667254963),(878,139653412757623),(882,117658214146076),(883,614079015092353718873641615413),(888,77380144799411770892738717),(892,38388006967725399397015572),(898,16980549684),(907,14093884498192089227295),(913,114859316620756203868667949),(932,139103255052384),(937,139102583504926),(939,933444573054567718107344601165),(940,309519165776233375327597371445),(942,628947897159989211547749826710),(943,1148541614467702977),(946,1148550411231813822),(951,1153060608667254972),(957,314474553264073912597447180310),(958,1720444884026638398),(959,38387453479834795660148768),(960,628947897750361596845895565510),(962,314471831225602389870454767636),(966,1153061708313116862),(972,126035128889806908371206197),(989,9371981942711529709673),(991,1787965337157812228),(993,126033542186047456325828627),(994,1823994134176776196),(995,3318039),(996,1842008532686258180),(998,5172608731484958301119222604021906),(1000,3514653),(1002,124826092412252981700476978),(1003,1157564208629399648),(1004,3481873),(1005,1751958533056086060),(1006,1769972931565568044),(1007,38388007003775639509983263),(1008,9408924972109151125670),(1011,1153045214430625985),(1013,93091752515155400356765716),(1014,3514655),(1015,118207835955252),(1017,3252517),(1018,8486529217774857560160),(1019,999917325514866823),(1021,999917328266281095),(1023,74357498236005668173193351),(1025,1783483730447679532),(1028,1842030525603495980),(1029,14093884494344268242975),(1034,9371954918371362455710),(1035,9445881507353758081184),(1037,3547445),(1038,2576175539735826751410799137669158),(1040,1135012671898640437),(1041,11474428817081627369510),(1043,3547447),(1044,14942340130748496445506),(1046,314470925970277376929588224038),(1047,108313439338637),(1055,3547457),(1056,3252569),(1058,864795044049289269),(1059,3318087),(1060,767558490841733636093177479189),(1061,14610298737421724516418),(1062,900800198816596040),(1063,77078356133924276428005582),(1065,1153045214564819104),(1066,3416405),(1067,1108009217821393055),(1068,3514709),(1069,11437512784544503603222),(1070,14020097521899533074524),(1071,1031448024156020871),(1072,1143994578694602878),(1075,4686036011203685048382),(1078,13023973324872827199510),(1079,3514721),(1080,981902380337037433),(1083,15975411826677053300774),(1084,1153061708313092311),(1088,3383655),(1090,3449191),(1091,14362001472),(1092,31435797993665151767838725),(1093,1008886589873487968),(1096,9003051565391755378821),(1097,2271899778577775274351287710793772),(1099,9445881522746920943823),(1103,1031444175261311109),(1104,85771907293237),(1105,3481969),(1108,1139547611097530583),(1109,11437512780696078565398),(1110,314473344264642967556124311583),(1111,1085494518890438791),(1115,1134992872366907445),(1118,1117012568181407864),(1121,15790975927630359339028),(1122,4611978781543446609949),(1127,14130714927699797540944),(1128,5152281742740121750094793346826382),(1134,711647912471830561),(1135,287221736446443472858439221268),(1136,14020088513050473963580),(1140,1873563973359403112),(1141,8560329705973257527465),(1145,8486529173794392449040),(1146,905311496569012357),(1152,13208949690512576405571),(1153,968387732828618887),(1155,626471412876826108361167896629),(1165,9445818456959310438557),(1171,309520675531379683284700364822),(1173,7084410015748688412725),(1176,11437553318590417379350),(1177,14020390255875379257397),(1181,8486529181490973843486),(1183,314474552821352054828417941533),(1188,487338518047770322670398552373074110038088),(1190,32039153918684608174850087),(1191,11400659863432441069628),(1192,7231862353554427674757),(1194,9187514494832574906515),(1196,1040449725517078678),(1197,4464580473187998277652),(1199,299617157098853693286393544736),(1200,124826276857169123924820030),(1201,631423776906279862148512399492),(1206,14094708658021262041135),(1207,1108005919286091926),(1209,8117414157133615939731),(1211,37781330218939061262123040),(1212,314471831225602389870454898708),(1213,4685968444011913281567),(1214,1387190602873348146),(1215,131406069620886),(1217,114861087508177387602190381),(1218,37782141875679404195307549),(1219,314473344264642967556929617951),(1220,1040455223410835663),(1221,633898146455049152787792527496),(1225,299616552193046385068060434461),(1232,9335047906772287815708),(1238,8892375605649576943782),(1239,950370033166598281),(1240,1013422626704695429),(1241,633900261816934025358023565432),(1242,140202162569375),(1243,11806479219254303629329),(1244,1015895),(1246,292173496529775498564542390301),(1247,9335137994714801275044),(1249,1072094460589044827432887287838),(1251,633901773527655913400615641248),(1253,111225344864159680946511889),(1254,1085491218744918185),(1260,876598),(1261,88517128732700),(1266,109964048670784),(1267,5192928284428498061084938158391454),(1274,1157564208629153856),(1280,314474553190431068533920555061),(1282,1144014365272825887),(1285,8560316181430479790216),(1286,71947041400347518015009187946350018578),(1287,37783212016539602115731488),(1288,309520675531379683284700413984),(1289,762646024721616584726725173268),(1291,51512290927688938728386912515430735925),(1293,1116972980930379896),(1294,15680241429891399680048),(1295,9371972920119112179817),(1296,1144046262788145295),(1297,8412616104406569263134),(1320,8523427196882553733255),(1326,9482765964655509372982),(1329,9298194966416557285481),(1340,4564091872093458728512109260570781),(1341,940931148534693700615275003949),(1342,1139514621251829917),(1344,21103786600415720133422095515993243679),(1351,11806208974138932191261),(1352,8855473083358559150134),(1353,15034138745),(1354,14093884498194169839678),(1355,14093884498192558907423),(1356,113260906135695),(1357,3383607),(1358,3416445),(1359,7564052382712138514580),(1360,1153061708313116883),(1364,11437373174605322559519),(1366,1148539965200285846),(1367,140202162667679),(1368,3383679),(1370,83021986971678),(1371,1013428127551529110),(1373,983104),(1375,111225861422538290530746416),(1377,138551887888505),(1379,14093884496544365289527),(1381,9445818456959444811977),(1386,269899643983874462139260510214),(1389,15200626083974682902576),(1391,1049444273005068352),(1392,76473561187226685007274180),(1393,1040457422434017446),(1394,2629941),(1397,8560316185279173566662),(1399,77380144830940816776732848),(1400,14093884498194169970750),(1401,76473450466227645402628272),(1403,14093884496543291547703),(1406,38387195225417763256680495),(1409,2629943),(1411,9445818456959310438560),(1412,11363739315200122454036),(1413,1117003217701371920),(1414,14020097521899533074492),(1415,9445872508951536042172),(1416,262470492037476332793191841836),(1417,7933005284632488460420),(1418,77380587570808036982833302),(1419,1026930674324349033),(1421,136353804124257),(1422,14362878038),(1423,14362001460),(1424,716158662482231432),(1426,1044947826982305928),(1427,3416373),(1437,127008023060627),(1438,88521222914112),(1440,88521222914078),(1441,3449209),(1442,8412616117600708796470),(1443,1080990369707925609),(1445,15053020599040051101762),(1448,14093884494344469831742),(1450,1139534415481462938),(1453,626470505961068951004633432136),(1454,314474552710676099483480530992),(1455,1153061707440586911),(1456,15033368672),(1459,36572293687334791498874900),(1461,1040445326731427912),(1463,3121461),(1464,4686036011203080978492),(1467,905311496099233937),(1468,16711860310),(1469,309521886338902304169849667620),(1472,3121463),(1473,11437553318590417354790),(1474,38385793119740276106379296),(1480,38387896201690914952200230),(1481,9445818456959444811983),(1484,76473782561672966346342588),(1485,11363716799950899028004),(1486,11363649242107861958661),(1487,1139531116677685405),(1488,9335097462319832735945),(1489,9335097462319832735908),(1491,11437512784544503603238),(1492,11437553318590417379366),(1493,8043748802220925706402),(1495,8264852992934283845665),(1496,14020097521899197399100),(1498,9408979023553500029150),(1499,287221736446443471758726266900),(1500,1035953272043544681),(1501,8302025743298779676831),(1502,633902378470275654318923940002),(1503,8486403079601895841820),(1504,309521886338974364513270726688),(1508,229256563433501),(1512,38387896201687066527186975),(1516,1720444882952634419),(1517,1148550411231879313),(1518,1148557009174143191),(1519,1108003719926767639),(1520,1067476821644779680),(1522,15975452360722967076886),(1523,16913473660),(1524,93696104744499372399837215),(1525,287221736446443471758726299680),(1527,9445881521099398504670),(1528,14020088513050473570349),(1529,139104663568484),(1530,113260906021007),(1531,67101286662874168734933134),(1533,8302025743298712887456),(1537,136352864600161),(1538,9445818464106941358256),(1539,8781695141206782714022),(1540,14093884496544566927454),(1541,314470926191642825358326612016),(1543,1144032512986611838),(1545,77077913376038260135559344),(1546,1108009218089869510),(1547,118210789040275),(1551,314470321470415540720478142508),(1554,9445872500153832251552),(1556,9445746393866908729503),(1557,9445818456958974943392),(1559,9445746396066401747101),(1560,7379517371482253041727),(1562,135254360244371),(1568,1148541614467629206),(1569,1044949476249747601),(1570,11437661439067005837365),(1572,1071983720276877513),(1574,1148541614467727510),(1578,398653267009889867181249232944),(1579,72846082459336082153635976),(1580,139650191532151),(1581,62871706577752443885592712),(1582,1080989268317249641),(1584,77380661380303427321823394),(1585,136353804632183),(1586,9298185943824139755625),(1588,14093884496545103724606),(1590,328066765209693651387457608235826188615712),(1591,6493974569610130817105),(1592,8486484173537817460935),(1594,138003139313814),(1596,7010555477762455486575),(1597,2576153250165031468994611160285204),(1598,76473782561670216627486877),(1602,1080990367828877417),(1606,38385793119740276307787798),(1608,9150589481488032718968),(1610,292173496529775496914805170198),(1611,11806425149670294814737),(1612,314474553374930038865783070751),(1613,1040455223410417811),(1616,1040455223679312073),(1617,999917328266420359),(1618,14020097521898996146236),(1620,14020088509750529458235),(1621,9408965508355497582782),(1622,74961333834901890245099640),(1624,140202833797267),(1625,72845344589573134576918664),(1629,14020088509750529499195),(1630,51177813418727112107920468847133605894),(1631,4464643549974282149956),(1637,9408924972110828986569),(1638,2576128491667288936085707345477676),(1643,131402243891334),(1646,118207567093831),(1648,9408979023553701355727),(1650,981897982156128310),(1651,12064648055249806393410),(1652,981902380337037398),(1654,9335169515514481582200),(1656,15237582613718174720022),(1657,11843381719552337100862),(1658,1000352269977598010409617891360),(1660,8560329699926614810760),(1661,8892371093253386739848),(1662,9150670547930928717944),(1663,314474553190408538990576066592),(1665,122408425186410819356295234),(1666,14094316844858378559543),(1673,8560226111637156855941),(1675,1040453574143320214),(1676,8560316181430479683716),(1678,1080995317645164735),(1680,8523395679379461947524),(1681,1387144422915194909),(1682,14362935417),(1683,109963377582134),(1687,11437445232199360462895),(1689,140202431144134),(1690,77078097884011393944461510),(1691,14020088513050138124341),(1692,1076486768202145926),(1693,122608969900183),(1694,134705074331846),(1697,549707643026093256057979797638),(1699,792358399828260159625506553904),(1703,1108007568553853107),(1707,9445872513900143747292),(1711,122060220809399),(1716,111225344855152483302383633),(1718,1085491218744901801),(1719,14093884491596093440062),(1720,115457101755155197662339103),(1729,9445818456959444656288),(1733,62870636594532526574338181),(1734,9372026963314640625769),(1735,139103322169537),(1736,9445881507354093740240),(1739,138003609215111),(1740,8781695141208057897161),(1741,8302025743298712903840),(1744,8486403093895547002934),(1745,968384431474770065),(1746,2474746160557239841457292339200020),(1749,14093884491595690663998),(1750,292173496603584993957834391574),(1758,999917328669073543),(1759,11806353092075787255839),(1760,609136020754357694537387278470),(1762,9335137996365948010660),(1763,1108003719927357575),(1764,8560302670631463428232),(1767,9408884439714182652111),(1768,633902378359595187678180262094),(1770,314471832996512338944708681748),(1771,11363757332347545362452),(1773,67),(1776,123709488226439),(1777,126035018231857714196570165),(1778,1013428127148531847),(1779,1085493419378811013),(1783,8892375602350102446216),(1784,11806488200064943972400),(1785,9408852908469007302810),(1788,7932955736241568268438),(1790,9445872506202152755387),(1792,1693419988264484965),(1793,1148522919883980959),(1794,9408663734191356371094),(1795,11806479192865823432736),(1796,1144046262788145329),(1797,314474553190408538990575878175),(1805,8302034753246812422172),(1806,14020088505352482988085),(1808,1148550411634614491),(1809,14905446628856040955950),(1810,8376937259345317314067443151683621),(1811,15385147558008279416877),(1812,131957436235919),(1815,77078356169914583492591688),(1816,8032775075259130361906439567818796),(1818,8855337962175598501918),(1820,1148541614467629239),(1821,122060220711071),(1823,11806208975238309601309),(1824,77380144848953015792959657),(1825,9408979012007419895968),(1827,1008892638194090080),(1828,1400686012485501032),(1829,1085469776657326242),(1832,14093884494345342033979),(1833,123705863176220),(1834,8302034753246343700625),(1835,314474553079768622890031177759),(1836,64987179291709346206105745),(1838,11806488200064943783967),(1839,72543150154257864512987270),(1842,4686036011203080994878),(1843,11806425149670295044141),(1846,32040297616812779986280454),(1850,633902378470253114877692625053),(1851,1441256894924070972),(1854,549707644132933932576710770832),(1858,113945944534689999508381741),(1860,76473450434700800018735264),(1861,1157557610485874752),(1864,5111761501465224958596606862622853),(1866,1824030971037630470),(1867,9150598491985956544632),(1868,9150598490336890331256),(1869,67103315993876210384027793),(1871,68010157747890537482051728),(1874,4868335444997579806729083160887440),(1875,2576106208444534829790038247866390),(1876,1044949476249239621),(1877,3023169),(1879,2576145827664095567139441553227780),(1881,1112516666678870180),(1886,72846082648514208632062006),(1887,1148557008704381135),(1888,1013431976714641553),(1889,9408956494009484279928),(1890,631425893670446080635820359842),(1891,940927521757234856727415267378),(1893,136353804714048),(1895,589388335341408688096406873113190549569542),(1896,864796144030818462),(1897,9113736533433640059013),(1898,4612172442924828999709),(1899,309517049787010571166598676524),(1901,77380144848956864352297136),(1902,74959304481358209885454456),(1903,5132063721736688662495436910100668),(1905,111225344864159682556985361),(1907,11806425167262682431505),(1909,9335169517714511872120),(1910,123158725075040),(1913,115457101755155197461012511),(1919,8892375591354985676933),(1921,8855464099249048592480),(1922,108206203191135883687157858),(1925,1008924524165496928),(1926,74357498236005668240351430),(1928,9039904516195933970589),(1930,9335151509363181977757),(1931,1044962120431427623),(1933,5192891137763879513674653631381534),(1934,2150098845719558045365482201071620),(1938,1148541614467727495),(1940,1387144423049437213),(1942,604184865318429932429323190405),(1943,11363739317949035880468),(1944,1153045213558153375),(1949,8855337975369738035254),(1950,9003056068993060839629),(1951,8486529200182671515712),(1952,8412616123098266935360),(1953,8412417925680925843484),(1954,8855337961076086874140),(1955,8486403099393105141824),(1957,9371981927318366920809),(1959,8855473088856117289024),(1961,1013431976714698897),(1964,1085487370991116421),(1965,11806713414131508543543),(1967,309521886338974364513270669344),(1971,126457259958374),(1972,14020592917858610585653),(1973,72238003618342918676676640),(1974,2576175538828136249009048058765332),(1977,67103463518288104782012558),(1978,139102583701558),(1979,117660630065216),(1980,4685909879623765975069),(1982,4686035998006323879967),(1983,37783470270965980770877486),(1986,1013431426018992285),(1989,11806479192865823432752),(1993,4686036011203483729982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c354866d0c61 0x17e400a41b58ba6 0x6bc33686a9038f 0x520e8c7a908d6) (w 0xc9451281dd8c1e 0x380445986b50c5a 0x1ea423581af036a 0x2de452281d10c62)) (q (w 0x520f1c1051476 0x6bc0f18d251c82 0x78e5bc8a450f52 0x1d1c11083a919cd) (w 0x18b43bc8325197e 0x78c35486ab0cae 0x2ac40e886310b12 0x22cc45886b51102))) (q (q (w 0xd3c0d781b51c02 0x27ac3d48a03147e 0x28ec5bc8a450056 0x6be235842d020a) (w 0x1ea435084431399 0x35b20dac60f08d6 0x18b437585950742 0x380445986b5036a)) (q (w 0x2de452281051476 0x79c5c189d0836b 0x19b42e58a4911d6 0x16243188ebf078a) (w 0x183c0da86c10b0e 0x28ec70088bb104e 0x291401589eb020a 0x2a3c1ed41b596f2)))) (q (q (q (w 0x24dc0ba89130622 0x175c70041d1835a 0x2c7a0f1c6310c76 0x8f20f2c83703a2) (w 0x2c1c6128aeb0882 0x11f42fb81e51b06 0x28ec45981e30f52 0x4646928119020a)) (q (w 0x22ec41f81d083cb 0x5540de81e30e0a 0x8f467486270c8e 0x41451d87a90232) (w 0x520aac1610b76 0x1c2c31885d7036a 0x28ec0aa8ce11d7e 0x5560b08119020a))) (q (q (w 0x1ea479881af126d 0x5541998a4902c2 0x348c19641af8232 0x1df432b86a91c96) (w 0x174c4cb8ab117b2 0x259c72e8987106a 0x4640828a3b0dd6 0x5d448981e5164e)) (q (w 0x1ea42bd8523032a 0x6b449b834f08fa 0x55452481610c4e 0xc44382876c820b) (w 0x156c3a68105060a 0x8f4313857b035a 0x5d4489847d0f52 0x4160d7815502c2))))) (q (q (q (q (w 0x52030c0610029 0x180c1dd411983f2 0xf9a0aac90307d6 0xf4a0b0c423083a) (w 0x77c00a41af8dbe 0x174413a80a6836b 0xe5a053c05907a6 0x3d0c48841bd83a6)) (q (w 0x4040848a1a83a3 0x77e0fa801483a7 0x520f1c6b50b31 0x1d0416c41e585da) (w 0x145423b87e683db 0xc4080895483df 0x7de308801483eb 0x6f20fcc6b90499))) (q (q (w 0x8aa0dec4a71676 0x179451341fd84a2 0x2b8c51341ff9496 0x176c2f38f03149a) (w 0x2c9410b420194a6 0x13ac4d782e3042b 0x8662fb896b0dbe 0x86e2a9854f042d)) (q (w 0x87e271842719d1 0x8862ee85e714d9 0x88e47784c911f5 0xa2115c8dd175d) (w 0xfec0d540298f52 0x8b63818ae08357 0x3642117c00f0731 0x84c00a42338f3a)))) (q (q (q (w 0x8d630680148427 0x1cac4b142399152 0x8f623e86968477 0x36f2125c5430495) (w 0x151410d424d8aa6 0x95631189328437 0xca212bc71310b5 0x69c02f425d8366)) (q (w 0x97e39584b680bf 0x1aa13ac7290b85 0x3e1401a406b8e56 0x9de28a84de806b) (w 0x2542141c55105a5 0x1c4c455406780ce 0x57e379815e8517 0x32fa146c7030d09))) (q (q (w 0x1e5c0cb42958e1e 0x51637d8144832f 0x132137c00f04dd 0x360c4e3404d8e26) (w 0xa963968360853f 0x3b12159c703120d 0x187444942bf8e56 0xb0e20486c88583)) (q (w 0x2222169c1b90a79 0x26144dc42d581ba 0x3060cc80c085b3 0x19520ebc31303ad) (w 0xc4c7b642db8336 0xb8638f841085bb 0xb5a171c2eb1425 0x1c5412c42d78e1a)))))) (q (q (q (q (q (w 0xba62ea894884b3 0x31b2092c31d0249 0xa3c00a42eb8e1a 0xa461488014851f) (w 0x52176c5f30029 0x17fc00a42ef8c12 0xa5e14b801485e3 0x52107c20f0029)) (q (w 0xa1c00a42898512 0x8461088014850f 0x52102c2050029 0x1e400a407780ee) (w 0x1b6036801480f3 0x52034c0690029 0x19400a405d80ba 0x826104801480cb))) (q (q (w 0x520f8c1f10029 0x1c400a41e183c2 0x81e103801480e3 0x52106c20d0029) (w 0x1e41f4401585ca 0xffc17fc1dd05cb 0x8be117839b109a 0x8ba184c7291a69)) (q (w 0xd5c12b430d89aa 0xc36007830c862b 0xc3618681e51435 0x19ac007839b0b8d) (w 0x71c430839f07fe 0xc5e430872907fe 0x20c14b81b918ad 0xa4409f82128633)))) (q (q (q (w 0xc9623e8cf88643 0x38141b481491cf9 0x14fc0c641138226 0xa241144149827a) (w 0x6ac1da43298522 0x74c080808300ce 0x28ca0d5c1b301f2 0x10041fb898105a2)) (q (w 0x1fc400081da85a3 0xc3c3e387db01fa 0xaec15e8e23060e 0xb2442482cb03d6) (w 0x206c41382a10e3a 0x13fc70e40018df6 0xb3c2098e9a81fb 0x2a2447d80f11516))) (q (q (w 0x381c77382cb1ae2 0x227441f88271562 0x1c740ce8981114e 0xaf2164c3470542) (w 0x84c40181d5039a 0x9fc18381e703d6 0xe046978be904f2 0x20fc413881b1b7e)) (q (w 0xa8438e819d0df6 0xec4033432d868e 0x104c74d81d303c2 0x35c45448a8b059e) (w 0xcb446688db01fa 0x29dc4c0807905de 0x2a6c5f440fd9432 0x3b9c34788350b6a))))) (q (q (q (q (w 0x23ec23082811ad2 0x1c741a382c901fa 0xb26228852a81fb 0x49a167c3131bad) (w 0x124c11d432d80f2 0x26040138aaf0982 0x41c590423b9512 0x9c48f80e700de)) (q (w 0x9e54485010476 0x8ee0f083b11d21 0xcbe03c81dd07d5 0x39d202dc54100b5) (w 0x1c6416543338f2a 0x11c05b43378692 0x2f7c3ef40478176 0x274c52b835704ae))) (q (q (w 0x1ae478284ba816f 0xb5c3bc80f10a46 0x22ec413835704ae 0x1cdc4588ab11102) (w 0xb5e32c870d0dde 0x399a19dc4d51221 0x3c342be433f861e 0x19ec21e802c8683)) (q (w 0x312408c81bd0792 0x3c0c1008079149a 0x80634185d30bb6 0x10f43ff802d0619) (w 0x31242f8858b0cf6 0x274a016c3c90e5e 0xc56078810b062a 0xd16377870d1c92)))) (q (q (q (w 0x25fc36f82f11b31 0x8041a289590eba 0x1cbc0b7877514a6 0x29f40b543558792) (w 0xc8c4f68e3f122a 0x19042e381df0d96 0x1d0452b877d0cae 0xd5c41a88db18d2)) (q (w 0x209c291881509da 0xc5425c89d31536 0x124401b80330216 0x119c7ac83e90eba) (w 0x5bc3ba860100de 0x17dc1e4872f12d6 0x864690403786aa 0xd5401b8f0b12b2))) (q (q (w 0x25ac39783c91676 0x26bc2338154806f 0x30d425f875d1116 0x27b2037cf0b12d6) (w 0xeec17f41558076 0x77e3ba816f0d5a 0x27d4182822b17d5 0x37146ab877103aa)) (q (w 0x2cf40b442198c86 0x126c2d782cf060a 0xc8424787230116 0x7ac6f1881b153a) (w 0x245446d88d303ce 0x6ec54a8bd10b66 0x86452b87410fbe 0x1b4c291881509da))))))) (q (q (q (q (q (q (w 0x1bc25d8c750d8e 0x12041d882171e16 0xcbc17f8b2508ce 0x1c340b7877500f2) (w 0xdc5268a070dde 0xd5c15086030b1e 0x1d744d7864880df 0x1ccc0858c17097e)) (q (w 0x1dd4301806f13a6 0x59a037c96b02de 0x5a61828313167a 0x2cf40d9809b11e1) (w 0xd1c12b42199682 0x22ec49c8827062b 0xcb439b80f1020e 0x8640aa89d30e26))) (q (q (w 0xc8e06689d314a6 0xf241418d330429 0x174c2ed8079149a 0x1bb41918014842b) (w 0xc8e5498a53042a 0x23c423a8085008d 0xec10889ed0136 0x2c9406689d30432)) (q (w 0x12ec49c8551002e 0xf2c03184c10ad6 0x8541918e470212 0x18e3768a9314a6) (w 0x1aaa10ac1370561 0x85419486a50f06 0x3c2c1868493155a 0xfb41fc83af0846)))) (q (q (q (w 0x25ac59284730796 0x30d210cc1dd00f2 0x3c2c186856b1756 0xcba158c72b12d6) (w 0x58a191cbab1eb2 0x8ac09d825706ea 0xa5c1948015023e 0xcc01c821304f2)) (q (w 0x1a6c43c403981e2 0x12840f1411f8d3e 0x2d9c52587f5103e 0x540ea81e104ae) (w 0xe41f6811f0426 0x24e452689d3068e 0x2abc1e480f10216 0xc8c2488d330ad6))) (q (q (w 0x25ac72381550562 0x8640ee80790dda 0x85a01cca9300c6 0xf2c2b5832f08ce) (w 0x2a4c10c80390212 0x1554089403980c6 0x2eac233832e8213 0x47e4b58113842e)) (q (w 0x80c13586711955 0x1d446e383c90216 0x1244699856b0a9a 0x18c01c8219023e) (w 0x5201cca930e56 0xe47764063924e 0x47e1a388de8073 0x2eac10b85510975))))) (q (q (q (q (w 0xc320b1c56b12d6 0x2c94249807100ca 0xe45b04065897e 0x128424f87588073) (w 0x141c377833883c7 0x2a82101c31101b6 0x1ee45498aaf0aaa 0x25fc6e8421994aa)) (q (w 0x2abc2aa81070db6 0x1ee410c8a930e56 0xddc34181e514aa 0x2c4a10cc7550b62) (w 0x124c4d781631dfe 0x2abc08389b5144e 0x79452a8a9309aa 0x3bb452a416392d6))) (q (q (w 0x58e0b1823503ba 0x8660b1821914a5 0x36c188895b13a5 0x43c52a8015019a) (w 0x86452b87490aaa 0xe448a896b02c6 0x86613c8212821f 0x294a087c10f1271)) (q (w 0x43c5b085db02c6 0x4642e5410f9272 0xf245134163879a 0x295454984d5136a) (w 0x24e40878a4d0062 0x33408f89d28063 0xc40cc86fb01b6 0xc600a8039122a)))) (q (q (q (w 0x245401883110029 0x24e2018c1550072 0xe6291821b0fbe 0x43e25d802f0321) (w 0x8d61d686030cd1 0x6544ed831112bd 0x1fac48a42b18dde 0x9e405d8d428647)) (q (w 0x90c3c28979032a 0x8b46e28311071e 0x34c723851d122a 0x4f43f780d109e6) (w 0x29640aa896b1626 0x174c37680cd13a6 0x1b442488ca30976 0xb0c4b786d70da6))) (q (q (w 0x8d410d816f0c52 0x289c018820114a6 0x3b4a068ca9309aa 0xb0c4b780d103c2) (w 0x174c0b786290436 0x2a4c1008a53046a 0x34626a8a270062 0x295c3a08f5f0029)) (q (w 0x7842d489bf0c5a 0xec41f684810456 0x296406689d30692 0x294c2e986ed02aa) (w 0x13545138a930402 0x1fba116c0d10062 0x295c27687411ebe 0x16a44df84bd0c5a)))))) (q (q (q (q (q (w 0x5540188a591d66 0x3c5448a42438922 0xc4438186430587 0x25dc5f58a57060a) (w 0x90c0ea81b50542 0xfb458984810456 0x274c1a4896b07d2 0x1bb40aa8a59019a)) (q (w 0xc41008a530ba6 0x289c549822d01a2 0xc44161424389aa 0x25dc5f58a57060a) (w 0x8ac72c89148587 0x1bc16183398332 0x6d42d085a30542 0x29641a4896b03aa))) (q (q (w 0x24e454981550062 0x24e44b583388587 0x295c0b482ea8673 0xca425e8dc509c6) (w 0xc9c10a86d70dc2 0xc452c8e470272 0x2c4c1e5849102aa 0x24520b4ca9312d6)) (q (w 0xe3c19c816901f6 0xc452c834900de 0xb0c49c8a9302aa 0x5437684d5144e) (w 0x3344e9824300df 0x80452982350ba6 0x135451380311526 0x8d4089822d01a2)))) (q (q (q (w 0xc44b5820114a6 0x34626a8a271526 0x25ac10b8bab0c91 0x295c1618dc481f7) (w 0x12fc01c821b0da6 0x274c06884bb07d2 0xc452c86ed019a 0x180c11a80fb0922)) (q (w 0xe626a8a271526 0x8d407d83b100dd 0x2a4c26a8a270c06 0x52037c0cd13a6) (w 0x209c75989bf016e 0x8d407d84911176 0x289c38687370c06 0x29640668a9309aa))) (q (q (w 0x34437689390062 0x35c506406f80de 0x1bc0ea81b51612 0x24e419c88ad04a6) (w 0x206c41384a7149e 0xe445888811176 0x3ec2488959149a 0x289c5498603046a)) (q (w 0x1c34068873709aa 0x5540188a590dda 0x6d2037c0cd13a6 0x1fba05bc1d51386) (w 0x2c4c3a0813d1a6e 0x169c1d88a570c5a 0x1b4c05b8eb31b8a 0x1bc0b7896f0d8e))))) (q (q (q (q (w 0x180c11a80fb0072 0x289c54984a712d6 0x22cc54e88bb09aa 0x274c38680d10e6e) (w 0x29640aa86ed019a 0x33744b040398062 0xb2037cab11ade 0x294c0378a4d1676)) (q (w 0x34439b88b10072 0x1c3437684d5144e 0x296406689d30692 0xb654981550062) (w 0xc452c83450029 0xe654981071272 0x7844df806314ad 0xfb452984810456))) (q (q (w 0xd2438683b10402 0x3c40aa803114b2 0x174c54981071e16 0x3344e9802d0072) (w 0xdc00a402d9dda 0x12444ac81071272 0x289c67d847301f6 0x174c2f28f030fea)) (q (w 0xb4525803114b2 0x15e478b82c6806f 0xe645d88270692 0x12ec248843b042d) (w 0xfac01c80f112b2 0x5540188a59164a 0xdc70082f10792 0x292c38680cd13a6)))) (q (q (q (w 0x3bb40188a59005a 0x34c72383228073 0x257c0798f1c80c7 0x18c09381950562) (w 0x24c4026825901e2 0xd245278a070542 0x206c41388b90dd6 0x380445888811176)) (q (w 0x292c38680cd13a6 0xc452c8155005a 0xe45268015016f 0x2e01b800b003e) (w 0x10e41ea81af0eb9 0x77c77640398e5e 0x1bc52989390976 0x2ea40f38039149a))) (q (q (w 0x380445888bb104e 0xdc0168a4b0e1a 0x274c1a4800b1e16 0xc452c8155019a) (w 0xe41e58eec8073 0x2c540ee87b68073 0x289c5898d1902c2 0x2e7c10b84d50a32)) (q (w 0xb3c3f58a57122a 0x934158812701a6 0x25ac009803902de 0x206c1a4873506ee) (w 0x1c3401b8e011176 0x29640aa802d1496 0xa840058f0b0062 0x2e72009c0cd13a6)))))))) (q (q (q (q (q (q (q (w 0x25b473680b701ba 0x6544af8385060e 0x13840098063024e 0x293c1508ba9009a) (w 0x209c41f86eb0692 0x22c455888bb1036 0x3344e980371c02 0x5540168a4b0e1a)) (q (w 0x2c785803114b2 0x9142ca400b802a 0xa9c12d8ccd0c72 0xcdc1638a7b0d82) (w 0x20fc41386b5153a 0x3e4c45d88b30956 0xd243868e011cca 0x2332009c7410dd6))) (q (q (w 0x49c69b80f117ca 0x2e6c0ca80d30b26 0xe541238313059e 0x1d0400985d7002a) (w 0x2c51c874914ae 0xd240168a4b0dd6 0x293c50380cd13a6 0x2d840aa803114b2)) (q (w 0x79c0ea82128017 0xb614b8cb28027 0x2a01bc0790015 0x1b4186403980c2) (w 0x135452a81f500c7 0x1e401c800b144e 0x1e418140398016 0x2e01c8a390016)))) (q (q (q (w 0x2bc201cc17712bd 0x2ef2036c34d0cca 0x14445cf89e71e22 0x58a05bc72b0a9a) (w 0x3b6a068c1dd0cd6 0xbe4075411383ba 0xc32075c36d1da2 0x124c3fd89af01be)) (q (w 0x5c00d830c81bf 0x144c286801b8022 0x37142e281c2827b 0xbf436c83290b4a) (w 0x190c0078b0f1aae 0x2e4a0aac1430e06 0x9b405041698a82 0x16f41e883930d3a))) (q (q (w 0x2862a083cf0896 0x44c35082890d01 0x10746fe411383ba 0x54c2bd801113ce) (w 0x363c13788571abe 0x4f45de86cd0b7e 0x150c007872b04ea 0x38e406f80ea835f)) (q (w 0x1524139874b0ebe 0x2f7409e8449112e 0x31040c285431a7a 0x16fc00780ed0d7e) (w 0xabc63040df902e 0x3b6235826881d7 0x1cac2a18f251b81 0x379c42f830c830b))))) (q (q (q (q (w 0xebc0a0851e836b 0xcbc03c8b131bde 0x11f4395854303ba 0x98a0a0c1b71962) (w 0x70e3358c13047e 0x1d7c12f841b0765 0x1d7c035801a83bf 0x1d4400d41f58836)) (q (w 0x1cac2a187650f16 0x11dc32586a68403 0x51618e8144842f 0x30ac61781ef0035) (w 0xe2410041ef837e 0x3c2a1835d0526 0x4fc2d3420183ba 0x18a10dc7030c9e))) (q (q (w 0x134c018406380c2 0x365c69c84b88063 0x1cac3c5878d0db6 0xd1c0f580be8457) (w 0x275205fc70f17d2 0x1602116c9dd016a 0x213c5ee8517087a 0x2462121c5430f2e)) (q (w 0x145c16942458156 0x38fc15842478f2e 0x110c15f82e71342 0x213c2df8bdd067a) (w 0x3c2ae8a350f2e 0x22ec41f84c9144a 0x321437689e90e6e 0x1972129ca2b0e1e)))) (q (q (q (w 0x387471380450c6a 0xb3c697849f1976 0x57c06689cf0542 0x2a7444082530626) (w 0x22cc45888271036 0x28c438787371176 0x27fc4f48a2d1456 0x1bb40188c8509aa)) (q (w 0x21404c83b2808b 0xeca023c0470172 0x11e023847908da 0xb9a022c0450029) (w 0x1e5c42785bf1cee 0x94e1eb801a8133 0x135451a8ce116b5 0xc402285430e56))) (q (q (w 0x214c00d425b9a4a 0x1e7403580ed036e 0x67c5db425f8a86 0x23b448883f3067a) (w 0xa845ed825f0456 0x98e2a186ed0f3a 0x135413180cd139d 0xc4c3aa8031008a)) (q (w 0x11600a8d2504b6 0x279204ec09d0035 0x7d40184045808a 0x6a022cd25008a) (w 0x1e5406480b7007a 0xfe41d9403d8e96 0x1304083832d0ad6 0xf205bc00f0c52)))))) (q (q (q (q (q (w 0x15ac00d403d8e56 0x9820fac629020e 0xa04771425b81e2 0x153428880ea84c7) (w 0x32419983310036 0x1e5c06f40eb8f2a 0x3bc073823a81bf 0x2424116885f05de)) (q (w 0x3c474d40ef80f2 0xd1c04d825711fa 0x2a140db80b7128a 0x1bbc79782cf116e) (w 0x8b606f8543001e 0x1b9c4a280f10629 0x1cd449081b7016e 0x8ba134c0df058a))) (q (q (w 0x8f45dd42738476 0x326064813c84eb 0x7c130848f0f85 0x37cc0788b130252) (w 0xecc2488457182a 0xa84395800f1b36 0x3ca406982688513 0x206c06689e1045a)) (q (w 0x1c3c39b88bb104e 0x8b606f86ef14de 0x275c077870f11d1 0x3be377814b019a) (w 0x275c484870f0405 0x24f2077c31301de 0x3c412b8261068e 0x32c40db87cd016e)))) (q (q (q (w 0x24740218cbc84c3 0x1ae43168261081a 0x22043ad8cbb1c3a 0x389c413881b153a) (w 0x22ec45988b10c42 0x35c06e849b093e 0xa844ad87370406 0xc4c06680ef0e26)) (q (w 0x32c46ed86ef045a 0x46c22b404381be 0x8ec1d883ed047a 0x174c5a3885f045e) (w 0x1e465880df0086 0x10e395800f07ba 0x32423e81410b05 0x3262a1879d1596))) (q (q (w 0x114018800f0086 0x34c42f82728087 0x2d44ad89ef15be 0x27244fb800f07ba) (w 0x3be03c89fb019a 0xf0c244811707cd 0x13d42b9850b043a 0x21544f9872b0512)) (q (w 0x45e2a1858d102e 0x35c06e825b0dcd 0xc6c185811701a6 0x394c06689c901de) (w 0x22cc4138bc91216 0x37c4fd87371176 0x1e465880c91e9e 0x10c4f989f10e1e))))) (q (q (q (q (w 0x11439a80311bb6 0x2a4c021c00f0dde 0x45e0db86e481df 0x8ec09380bf1569) (w 0xa844ad897d01ae 0x91c1114141830e 0x61c794809b0dca 0x8f45af8937019a)) (q (w 0x206c02287350b76 0x18ec37787371176 0x8763cb84c91486 0x6dc06682ef0281) (w 0x80c0ab86e51476 0x1e410e84450626 0x132427780451486 0x206c413883f1166))) (q (q (w 0x18ec37787371176 0x262c10181168283 0x1e4082832f088a 0x1e740ee847d0992) (w 0x50631d80450282 0x15ec2b284f50249 0x262c1d0824b036e 0x1e41978def046a)) (q (w 0x1e7423e86ef0e6a 0x28ec2648197088a 0x174c2ed85d71486 0x3bc27784c90282) (w 0x10c7bb8043008a 0x3be177823a8087 0x6a021c0430029 0x3c28a850f010e)))) (q (q (q (w 0x21e2a1879d1596 0x122c31885db1485 0x13240ef8b1c8283 0x65e02180310f42) (w 0x275a0efc4c91639 0x205a10ec70f0e26 0x11401881df0402 0x10e02181970f3e)) (q (w 0x17242e683d519ad 0x227c2d540459532 0x65e626856b0d9a 0x2c20d7c797035d) (w 0x23b47c5808304f2 0x2a6c0ca819b106a 0x325412b89270676 0x41c49a8c31008a))) (q (q (w 0x7846e7819701e2 0x10c394858b05da 0xa843898cb100c6 0x22ca022c313139e) (w 0x31745148737016a 0x28d43898313008a 0x9bc0d78a31139e 0x150c376804309aa)) (q (w 0x33469289e50062 0xb941d881bc808b 0x4641e482f100f2 0x78444840b595c6) (w 0x77e59283b2832f 0xbc403c8d330506 0x1241ce42018792 0x624620804b0926))))))) (q (q (q (q (q (q (w 0x21c2024cca10792 0x21c20c4c5bb1742 0x32c06383ad1be6 0x90409383170b52) (w 0x7541fe81b70476 0xb3c15c86e501a6 0x1e437687751a46 0xc4c06681870542)) (q (w 0x162c2748189088a 0x11417880310092 0x88a063c00f0086 0x47c372819b0536) (w 0x32e0078735151e 0xff40f988f5062d 0x11fc75441f3835a 0x141c11186bb094a))) (q (q (w 0x7cc48989b70376 0x1cd406589370a96 0x132452186ed0eea 0xc4c066818700f2) (w 0x162c2748189088a 0xf3400782f10092 0x45c09340cb8086 0x12406580d301b6)) (q (w 0x1e4007804305e2 0x78408d8e908197 0x95c1a38ab50762 0x216441b80cb01e2) (w 0x204440c8b271536 0x1ca42e683cd018e 0x3340c380790992 0x1242c584e90312)))) (q (q (q (w 0x10c1788031001e 0x11fc5fa4117808a 0x152c0d683eb0322 0x3c419e89370196) (w 0x20dc1458ba717d2 0x20645938a9b10b2 0x79c08c80c71022 0x13242c584e9022e)) (q (w 0x61c39a8c6300f2 0xbc40188049019a 0x31e0078043008a 0x6dc065c23d0b09) (w 0x1e5c75f80750b76 0x55c69184450dca 0x380445d88b31036 0xa840638a3b0bc2))) (q (q (w 0x1cd40668c63030e 0x11417880491486 0xc4264800f0086 0xbc401880491d96) (w 0x10c0078735008a 0x6f46998f58808b 0x3440e38079039e 0x1b7c1e4866b0c82)) (q (w 0x11dc00d40759996 0x1b640e18dcf018f 0x38843ce854317de 0x92c148821681a3) (w 0x172436c8787054a 0x71c3358729012a 0x34469240958f3a 0x246c3724117801e))))) (q (q (q (q (w 0x24dc0cd81c9043e 0x380c477833d0a8e 0x9e414b87890f0e 0x13940e1823f0d42) (w 0x1bb4394811708fa 0x2544e8879d0cd6 0x71c01880d10992 0x3b2c0078043008a)) (q (w 0x1140e3803101a2 0xc6021800f0e6a 0xc2022c2f10091 0x31ba018c0150076) (w 0x126346868b04f2 0x2e8204ac1a5016d 0x53205bc58b0be2 0x1f52068c5430ad6))) (q (q (w 0x94a08bc2a9091e 0x1cac3ce8ce1011a 0x1acc763408d8a86 0x2a745a187370d6e) (w 0xdfc41b8839164e 0x32a20a6c6ed0626 0xc4c5bd41878616 0x247418889928313)) (q (w 0xffa0dec6ef1282 0xf6202ec05d00d2 0x2c202ac02f00aa 0x3c0bf4069851e) (w 0x5fe0a18aee8163 0x7ce07080e710c1 0x69c659809d0171 0x274237801a813b)))) (q (q (q (w 0x276205cc2971966 0x69e311861f158e 0x85e0c6813300c5 0x37e210fc1e10b51) (w 0x644136802f1a9e 0x646085873306ca 0x98a111c2a30bf5 0xa62116cee71d56)) (q (w 0x273c4f1872503ee 0x7345db41f793be 0x2fa469781eb080e 0x212c67a88351536) (w 0x13dc37d8b4b1052 0xd1c0ce82a109fa 0x1b343b8422f8e3a 0x39642098161097e))) (q (q (w 0xc1418081d31d36 0x8b424f88fb176e 0x6741a3822f0cb6 0x1e4100894314da) (w 0x28cc04a872b0e96 0xa840f28a8b14ee 0xc37d84f503ee 0x7de00784d1019a)) (q (w 0x18b46d5865f119d 0xc14256876f1052 0x127c2b1855f0f0a 0x13f427b86fb09ea) (w 0xe92116c34914ee 0x18a46d188bd00be 0x67447d8943173e 0x277c3db822d0346)))))) (q (q (q (q (q (w 0x7dc3ba81e51466 0x334001855d06ee 0x794541400389a2 0x2c0c42440038006) (w 0x1c641a4803f0702 0x7de2c482d480bf 0x1dfc46d825110ed 0xd2429486670efa)) (q (w 0x208c22a422d8e32 0xa8460f8d2f03d2 0x1cc5cf80b8845f 0x68c0ce88fb1286) (w 0x32443ae40b9832a 0xf243978d1700ca 0x5ac27684b88477 0x282c67e80330922))) (q (q (w 0x2d467d82ff1a32 0x1e40ee872f0792 0x2ea400982bc8067 0x5ae13c88271036) (w 0x340c3be877f11b6 0x29b460f822f1c46 0x88c182830f0066 0xa8450c8a770f0a)) (q (w 0x127c03c81dd0692 0x1bec05c84d11466 0x13dc27e80030472 0xf4601403389ea) (w 0xddc4ef80331516 0xe00780030472 0x9ec585809d11f5 0xce5cf8cfd04f2)))) (q (q (q (w 0x2ea2001c0cd0005 0x209c35a859b0026 0x236c46982790b12 0x1df43bf85eb0c7e) (w 0x101c60f888f112a 0x157c3c28223061e 0x13dc37d849f093a 0x286453b85d309fa)) (q (w 0x28cc03c83490d06 0x1bec02f8784813b 0x223c04e85e880bf 0x17c3418a77080e) (w 0xcc1c2409d894e 0x2a6c29688351286 0x22342f48d2f15fa 0xd2404e822d1052))) (q (q (w 0x277c01e82a11516 0x29dc27e84f70eaa 0xc05c86831432 0x3c2688a3306ee) (w 0x127c08f4033819a 0x3f43168edf060a 0x1bec2ae837709ea 0x17545f98a611806)) (q (w 0x2760198a830006 0x1d5404e80271285 0x80453640279806 0x4c46018033004e) (w 0x1dfc24f816a804f 0x340c6d5865f11b6 0x13dc37d8e231622 0xc3c1a482a109fa))))) (q (q (q (q (w 0x158450e409d860e 0x19841c2877f1076 0x1e4316809d04fa 0xd2402f83050ede) (w 0x4c450c8a7709ea 0x129c0138a8b0f6e 0xc2e9855d06ee 0x9e60180331506)) (q (w 0x39645cf862903bd 0x2c2c47d894301f2 0x300c01381a3033a 0x3c00185d30066) (w 0x1e14098400383ca 0xc280891e804f 0x1a04602400383ca 0x37e40f88209040a))) (q (q (w 0xc27f8a888067 0x27427f8be6813b 0x3ac01e40038006 0x6cc5bb403d801e) (w 0x2ae0558a4c813b 0x1c25d823d00a9 0x311403740078afa 0x186a05cc3491536)) (q (w 0x33cc1c040eb882e 0x2e44088f2881f3 0x1bc4744801a82d7 0x68e3d485450352) (w 0x2c2c47d81b918b5 0x1dfc11e82790502 0x6a6291853b00b6 0x10fc02380830619)))) (q (q (q (w 0x7c602e81df8372 0x7c405d80850035 0x17602e81b91d32 0x2bc20dcc47d1775) (w 0x1b4409a41f19562 0x642111c49108ae 0x1ecc3b88a7d03f6 0x1b6c36686e30212)) (q (w 0x42600781071abe 0x2a241678ae51f15 0xcf4069815b18fa 0xab43fb8d970316) (w 0x277c0b8802f00aa 0x2a0c140810904ca 0x6c47d847717c2 0x2fec111823d1d32))) (q (q (w 0xe4c083857f0afa 0x3c0db83770a8a 0x15fc23b805a80ab 0xb2084c7a909f6) (w 0x1c64098402d80e6 0xb447d819b01f2 0x16c5458741069e 0x250c0db85230a86)) (q (w 0x14dc56a415b8626 0x1dec5e080f90082 0xa8438c8785170a 0x12440cd8d5f13be) (w 0x22f447d8741069e 0x11ac23b84831516 0x56c2bf857d0f3a 0x1bec0848a890626))))))))) (q (q (q (q (q (q (q (q (w 0x1544a181b71432 0x79427a800314aa 0x155c2c48de28083 0x38c024848d0e8e) (w 0x2e460588d3113a 0x88432c8ef315fa 0x172c1838a3314da 0x375415087191886)) (q (w 0x8441028051092e 0x99c06989df04f2 0x49c06680bb0166 0x60c3aa86fb00e6) (w 0x132c74c80850f66 0x52c50c8a7706ee 0x14ec2a08523036e 0x2a2c4a1834f0816))) (q (q (w 0x74c0208a830a86 0x13d402a805b1362 0x2ce0f2800314aa 0x2bdc3a38a970c35) (w 0x1dfc41a865f1562 0xa0406689df070a 0xd3c05988fb0336 0x150c02d8a8b0816)) (q (w 0x52c50c8a770a46 0xc52a80551286 0x7940208a8309ea 0x56407a8ada8167) (w 0xad402886590172 0xc3453682210976 0x2a0c1bb826f03a6 0x163c0ed405193be)))) (q (q (q (w 0x200c0ea87f30356 0x9fc593836b1736 0x24c4646824f103e 0xc04078830514fa) (w 0x14400f80e704ba 0x33424a812913be 0x11e4519874d16aa 0x29dc72a84631d32)) (q (w 0x1bec2be844d1506 0x15fc1bb87750f66 0x3aa028c00f036e 0x3bcc34784db0a6e) (w 0x26c424240e38cb2 0x38c536826f1a2e 0x24c407884bb17f6 0x20ec54d8ab11146))) (q (q (w 0x66c1408385106a 0x1ecc3aa805111f6 0x29dc1bb8775069e 0x1544a1814b1432) (w 0x11342bf80411506 0x277c27a80b30afa 0xc52a81b7019a 0x2a403440e383ca)) (q (w 0xc040418821066a 0x1ac267813b04de 0x118c74c84911be6 0x390c395857d1caa) (w 0x1a66588063036e 0xbb42c58dcf0909 0x23845368a61008a 0x26c449386b30e3a))))) (q (q (q (q (w 0x1fdc093830d01e2 0x47c41b80d3153a 0x23ec0cd8281070a 0x2a2418986f500d2) (w 0x2a2c6588e4300c6 0x3344ef80e3068e 0x10454180b30afa 0x13d40db80551286)) (q (w 0xc0f28a5506ee 0xdcc4954041801e 0x54c0b4801a808b 0x2a22054c7a907ae) (w 0x9e40e440b38a0e 0xcc34089df0d4e 0x72409840338df6 0xcc0e386ab04f2))) (q (q (w 0xce37d86470d9e 0x38e078810b0239 0xd3c42280450066 0x6542b789430052) (w 0x1ea42a0854500b6 0x247c1bb80a90212 0x1bec63d40338eea 0xd3c0cc85230622)) (q (w 0x9a022c5451286 0x22840b840278622 0x115c6af872f056a 0x23ec23f8e990922) (w 0x9c0ca819f0afa 0x11437d80e30976 0x247c1bb84f501b6 0xc0f28a550082)))) (q (q (q (w 0x6c710806a804f 0x8cc0e5847d08ee 0x6bc2218d1c81d7 0x1cac5da85bf057e) (w 0x2cc00780eb0a86 0x10448f80271516 0x13d400181e514aa 0x1ec40f740039576)) (q (w 0x41c1118274804f 0x2ce0bf8a608083 0x3d6185831b1005 0x42e18986f519fd) (w 0x47655b82231179 0x4ee55b84570035 0x8a2038c07101dd 0x3c20240ef801e))) (q (q (w 0x56e0078baa82b3 0x1ac20b8c00f1a41 0x3c701417f801e 0x64600789ae8307) (w 0x29e20d5c00f1cb1 0x3c35f41cb801e 0x7be00783f883b7 0x2c4a0fdc00f04c9)) (q (w 0x3c0644205801e 0x8a600783288193 0x3420e1c00f0385 0x1ea40aa400f801e) (w 0x56c57940d18a2e 0x8b63d481530b8a 0xbd401184150101 0x1f441c0814f02a2)))))) (q (q (q (q (q (w 0x230c140827d106e 0x283c46281251792 0xc4437d8a771506 0x38ec4a140239512) (w 0x2952040c5230a5a 0x129c02f422f9806 0x64a119c3110342 0x1e440a78e290252)) (q (w 0x1cac3e881070aaa 0x20644a1874b067a 0x47c0118bb71516 0x1bec06d805f1e52) (w 0x68400184a70542 0x1544168405f8622 0x2aec02f81308327 0x38ea02fc91f14aa))) (q (q (w 0x2a2c7bc89431922 0x1e41788201164a 0x2aec117805f0792 0x247a02fc91f14aa) (w 0x7e20b5ca8302d6 0x61c0af83bd0746 0xe4c092831f038a 0x2a3c04c89431512)) (q (w 0x206c4408837119a 0x1bec7948811164e 0x8841888a190006 0x1c7455d8a831466) (w 0x2aec0b58a8b14da 0x884536891f00be 0x2660988a831466 0xad474c8d8b04dd)))) (q (q (q (w 0x9e447d804500e6 0x25e422b8195033e 0x1bec06d80e30f0a 0x277c397831106ee) (w 0x2984176821e82d7 0x3b541d083a70c5a 0x9bc54486f5024a 0x5ac5458543035e)) (q (w 0x277c1508a330006 0x17c04c80cd1576 0x1e8440b4099923e 0x233440d82e282d7) (w 0xc740b58a8b03da 0x27e46c781bf1512 0x3b0447d416b81b6 0x2adc0cf80451dd6))) (q (q (w 0xe4407187851512 0xc4406d86fb1506 0x2104401404582d6 0x2a240c3831f09ae) (w 0x34bc0228a8b01be 0x2a0c53b8003094e 0xa8437d83dd0aba 0x206c46688111536)) (q (w 0x17c04c816b1e52 0x2a3c4a14045923e 0x11453683c90726 0xc447948b27106e) (w 0x247c02f809902d6 0x36400440458262 0xb3c004c2a101aa 0x23340f588271036))))) (q (q (q (q (w 0x24fc5d8881d0332 0x1c7415083110692 0x1f44a1405f8dea 0x30ac2de81ad11f6) (w 0xcc775842d0a82 0xc3d4808d1516 0xc440228a1914ee 0xe9c059407d923e)) (q (w 0x12240e484a504f2 0x61419e819f08ee 0x3b411588fb0a3e 0x1e745ed806b01d6) (w 0x2a2402f8a8b0a86 0x1f4442c8d2f00fa 0x3ca440888191536 0xc25386fb01b6))) (q (q (w 0x11448f8a1914ee 0x295455d82a11466 0x17e0988a6d1806 0x26b4019ceeb0065) (w 0x2e0c5d881e71512 0x204440d8a9b119a 0x2a2c1508f290df6 0x3340e380b113be)) (q (w 0xc44022800300be 0x17e117891f1576 0x247a03ec66d0141 0x2360988a8b0466) (w 0x20343df807b0509 0xdf411887dd1006 0xd1c096812b03d6 0x34bc38e831102f2)))) (q (q (q (w 0x344c50d407b8542 0x13040fa810d08e6 0x1e40ee872b0aaa 0x53c03d81508133) (w 0x2c9c54d87d1106e 0x36c79488111032 0x1a0c53b8a190006 0x247c0d08311008a)) (q (w 0x11404c89430262 0x2aec0468a6d00be 0x64467d407b94aa 0x41c4b7895919fa) (w 0x2aea046cb3b0e5e 0x295448f8a8b1ef2 0x17c03d808d1286 0x33f40e74099808a))) (q (q (w 0xc243f08d330dbe 0x1ec2fb83c90132 0x11203dc05f008a 0x26602f807b0362) (w 0x38c55b80330089 0xce02f807b123e 0x1e46f783a10249 0x1bec022800303ba)) (q (w 0x2a2402f807b123e 0x2a2c04c89f90066 0x17c03d80450192 0x6742968a808067) (w 0x8140b08b14808b 0x23d467688bd01c2 0x41c3148b9f024e 0xba4530405f834a))))))) (q (q (q (q (q (q (w 0x1a24423888501fa 0x25ec25688d508a2 0x14b401f8d71008a 0x2a2402f8943033a) (w 0x1e406689df0722 0xcc53b8003094e 0x1edc38a865907ba 0x29545458abb06ee)) (q (w 0x843e440459506 0x149c05780ad07ea 0x159c0f580f302f6 0x21bc5f482cb0592) (w 0x20ec41e8a9b0fb2 0xa047738461106a 0xd1c0ce871d0542 0x19410880ba8043))) (q (q (w 0x6cc0d58475010a 0x22f4205802111f6 0x286400181930ad6 0x1e439583dd14ee) (w 0xcc06689df1576 0x33b44938a888043 0x6cc0418301087e 0x36fc773827911f6)) (q (w 0x36b454d8305106a 0x8407881d30596 0x2544a1819d068e 0x2aec4ef82a10e3a) (w 0x2a0c0198079019a 0x8bc52a8a6d008a 0x8145928cac8043 0x41c37388f501c2)))) (q (q (q (w 0x3c52022c033034a 0x33f4381805f8c86 0x39c102832f1a32 0x19603c81dd01c2) (w 0x1ee23383c3065d 0x20e07b80f30f7d 0x159c41a845b04e1 0xd240ce886d19e2)) (q (w 0x2fcc02f40958a5a 0x21641af405f94c2 0xeac40888191562 0x20c0e6805f173a) (w 0x286426c809501ee 0x14b41a482a114ee 0xfc183830f060a 0x17e37d8f7d1512))) (q (q (w 0x1a9436386d11731 0x4dc2498229097a 0x3a41d78a9f1436 0x22f42ac83ed0c8e) (w 0x27447d805f19fa 0x1944ef83dd0006 0x1ec676803f060a 0x1144a18f7d1512)) (q (w 0x77403c8033019a 0x17e52a8a8b06ee 0x23ec22d8b5104e1 0xc042b3883511b6) (w 0x74c4368cf105e6 0x200c676805f01e2 0xc1418783071512 0x14b401f8f7d15fa))))) (q (q (q (q (w 0x28640018a8b0692 0x1c74150814b14ee 0x1144a1819d13be 0x77403c8033019a) (w 0x17e03d8a5506ee 0x20c54e8e271c61 0x2edc01281e9106e 0x25dc50889271c0e)) (q (w 0xf454483130dea 0x250c0ce805f068e 0x277c150871d008a 0xc0ee8079019a) (w 0x29540198a771432 0x8bc0108abb06ee 0x1c0c1dc402194da 0xa1c316817f0856))) (q (q (w 0x21405d8049051e 0x132c02d856d1362 0x15447d807300a2 0x2a2444e85171396) (w 0x2aec32c83910172 0x840db80cd13be 0x29b454185dd0066 0x9341d240259466)) (q (w 0x1540838e97024e 0x23ea01ec033036e 0xf4400b819b04ee 0x2aec06983a5023e) (w 0x5e01980cd13be 0x20d40ef82791f15 0x66c54d88bd11f6 0x74c49382cb1362)))) (q (q (q (w 0xd1c00b812701e2 0xc4c37a803d1286 0x150c12180631512 0x94545806b1962) (w 0x277c38e8abb0542 0xcc01081b7019a 0x2fdc031401794da 0x15141c9803d005e)) (q (w 0x2aec01981b7020e 0x253c16740258042 0x3a5c0848a890626 0x34c1d286fb1bc2) (w 0xcc0db8003024e 0x12628b8108807b 0x1cc18c81d30079 0xc085819b11f6))) (q (q (w 0x2a2455d80cd13be 0xf601981b70092 0x12401e825f1515 0x6dc00b80251286) (w 0x47200bc0330042 0x6dc08385450b1a 0x66c02388fa804b 0x4bc59281a90422)) (q (w 0xe9410282fb01d2 0xf7447a86e701c2 0xd1c0db807906ee 0x944a180cd13be) (w 0x2aec0198021002e 0x11e5368a830cb2 0x3b0447d819b192d 0x26c454d805b106a)))))) (q (q (q (q (q (w 0x11c07881d3066e 0x26cc54587b30a2e 0xd1c15081b706ee 0x944a180cd13be) (w 0x2aec0198021002e 0x1e6453040479506 0xc4c1658071103e 0x2a2407881d30236)) (q (w 0x2a0c02380df001e 0x29b438e82a1036e 0x250c06689df068e 0xcc0108017004a) (w 0xf4545400f9576 0x250c0078087007b 0xcc0108017004a 0x5e2968ea6801f))) (q (q (w 0xd02010c3cf1d2d 0x9639783cf0a82 0x2e8c0e9820d1db9 0x1e0445e83d51362) (w 0x162c1768053004a 0x3343978a6117e6 0x6bc0198517036e 0x3dc1654047801e)) (q (w 0x2ec446688271d9e 0xc4c1a382a10e32 0x17e0348ea48093 0x373c1378e971362) (w 0xbb40248a8b0a86 0x28640018a610b16 0x7ec4a189df0df6 0x6dc0078377019a)))) (q (q (q (w 0xe4a032c22f0066 0x3c01980550042 0x10f4104869c8043 0x150436f857d004a) (w 0x1560db8989079e 0x9e436f805d014d 0x25e42fe83d50232 0x34c07083a50246)) (q (w 0x115c06689df0042 0x176019800f0e5e 0x2e1406e80f71d5d 0x66c4bc8c8d1816) (w 0x23ec05e828108be 0x17409382b500c6 0x1bec1bb85b11432 0x3344ef83470542))) (q (q (w 0x6bc5458943036e 0x2a0c51980470bc6 0x22f44d881710a46 0x145c02a872f08ae) (w 0x8bc0198abb0042 0x25c33f405d801e 0x16436f85d1014e 0x48c2fe83d50232)) (q (w 0x302a034c72f074a 0xa0422f80ef18f2 0x28c0448493042a 0x184107820711f6) (w 0x49c15a816d00c6 0x148c02e830500d2 0x115c45e89b102e2 0x250c4ef83470e5e))))) (q (q (q (q (w 0x3340d783711516 0x11c2f18377036e 0x145c02a8a831466 0x3c1178abb0042) (w 0x4542be40478066 0x26c402d88bd00a2 0x2a2c02a804703a6 0x6dc0078517035e)) (q (w 0x8bc55d80210066 0x395c0bb8930808f 0x35c4668065104e 0xc16e810b1762) (w 0x277c1a386fb1506 0x8bc0108943019a 0x2aec0238a890626 0x171c10485d0808f))) (q (q (w 0x262433a83cf0dbe 0x3a5c02f40518e5e 0x150c13789b100a2 0x6dc00780471516) (w 0x2aec01083770066 0x2c401e4047845e 0x27e40108943001e 0x8bc0198047004e)) (q (w 0x3cc74a8d188043 0x67400b84ad01ee 0x28640018081007e 0xf241f5844d14ee) (w 0xce1a48021001e 0xcc52a8ca10479 0x277c1bb80451286 0x33455d83eb1516)))) (q (q (q (w 0xbc403c80b50402 0x2a0c00780210792 0x113407880168067 0x277c502819d0476) (w 0x2aec03d832f1516 0xf240018075019a 0xcc04689430bee 0xe52a8021001e)) (q (w 0x3284457804b1435 0xf2401985f70006 0xe00780211676 0x31c2007c42d1efd) (w 0x6b41c98c29044e 0x7b45b78144802f 0xce03b8dc88043 0xa01ec1ab097d))) (q (q (w 0x193c045400383ca 0xc58d403f8c9a 0x29142638a32808b 0x844dc40478006) (w 0x277c0018a451516 0xbbc0194051923e 0xe840cf8a6111f6 0x3b5409280230c5e)) (q (w 0x2a2437a80db0a0e 0x14402383dd1c5e 0x247c0728943035a 0xa840228a55148a) (w 0xc55d8a8313be 0xce1408f8a8047 0x1c2028c217024d 0x4fc10c405581ce)))))))) (q (q (q (q (w 0xcf40c1804f1f16 0x152c0ae818d0316 0x2c9c41b86f91516 0xcb406983a5059e) (w 0x2a0c177805501fe 0x122c0228a55036e 0x8c02380791372 0xc52289df1576)) (q (w 0xcf401988fa809f 0x57427a818d1caa 0x20dc466854b1c3a 0x1be40eb881b1516) (w 0x277c19680d3059e 0xce0228a55036e 0x16e6528b81066d 0x3dcc2cb88210149))) (q (q (w 0xedc72a88bd1cbe 0x11452a81b70b1a 0x75c24f8e1c80bb 0x19d4603405f953a) (w 0xb3c0f18a6d05e2 0xff470e88cd1036 0x79c19e805d09ea 0x17c40f82cd0596)) (q (w 0x40c02d8a8b0a96 0x18bc01980f101fe 0x11452a804f14c2 0xddc54182a118c6) (w 0x11c4dc83130916 0xc52289df0046 0x3c3ad40339576 0x395427a83fd1c3a)))) (q (q (w 0x2a2c05d80851d86 0x1c5c23f827904fa 0x20d446d88fb1f16 0x2a6c413819b153a) (w 0x2aa41a382e1103e 0x26e418980331286 0x6dc02380790df6 0x291450c8a830046)) (w 0x2aec0228a550006 0x141c092400f93be 0x238dea 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,589386673867345372032163402934444485885982),(1,14429388853),(2,51510039270701650262369069227596488723),(3,38219868970689029378366282296011776150),(4,421969742839352174943318755607417142288390),(5,1835104),(6,68009641239055924328562821),(7,1117024661198012469),(8,119860593524869),(9,1044931879700324389),(10,52),(11,77379738971039950930772127),(12,1720444884026351671),(13,14631420108),(14,981897982155915292),(16,572025875844210717),(17,562987341179166749),(18,574474002033440944581617770656),(19,1085491219684401309),(20,1139543211977056444),(21,16980385985),(22,1085480220876841105),(23,126457260597391),(24,2089081),(26,8302030241950000717958),(27,15034032224),(28,20106967047813608165472453767012278295),(29,193),(30,74356870952117822555340945),(31,9335119980312466137220),(32,68010194889099754821902493),(33,17114644601),(34,136347495702581),(35,136352864600117),(36,172884213936278008589088381911932690751506),(37,8560302679977648242821),(38,11437526295343385714695),(40,67102393472023290916814996),(41,5132058769976014962597928430387253),(42,9298240002967754481797),(43,77077913371533560258347208),(49,1196169),(51,882795697455374469),(54,115457101809206639930646575),(55,1022603457747123634779745738814),(57,1187977),(60,1646729),(61,132505581248713),(62,9445818460258180980943),(63,345767763420896643920314199892274473918470),(65,14647012062339440762884),(71,515044718053547153251739172996),(73,9076843046387410673871),(77,299616552525263421529078882321),(79,16980295753),(84,9335137992517187502295),(85,1139537160098857056),(90,127008962699465),(91,1139537714687353033),(92,8377167518912596803964546518016053),(95,3568541233077613930667586103680500830335918098),(96,38387859353240412939870237),(97,129660319644891343849947155),(99,1085491219885859022),(101,9445746396616359223456),(102,183),(103,619044377583625476289812717621),(104,9335137994716411920541),(122,14610384314609596538926),(124,314473646569839811512922243104),(125,4888635186366170635840295462305888),(130,9335137992516649533505),(135,569519521387264314457717989526),(136,14093884491595489222703),(137,5192925804921273132636621099344073),(139,124826092412252981700255763),(140,15503515783),(144,124826276857169123924754470),(154,9224385467181551575197),(157,9076811512392449597590),(158,139103322218702),(160,9335133491665801519209),(161,16175145189),(163,549710363109187388973622886534),(164,68010157882999076662984851),(166,37783396443433098956677168),(169,1153060607929049303),(170,77380587593330983593279688),(171,126035128889807458127061045),(172,120406322233476),(173,981902929958609095),(175,208915598630972),(177,1071984270166794375),(180,9445818456959310553295),(186,1139543211977023645),(192,7646782895130054670844387771473973),(196,309521886338902306918628737060),(199,139102583390224),(203,1099005318040985733),(209,626470505961059945455249776797),(211,210015244607553),(216,132506252288193),(218,8892362091552159899794),(220,72846082657524706085961887),(221,4612235524106072006685),(222,4868169541081386663410921189597237),(224,628946386224138682986409828405),(225,633902378396466153429483135184),(227,16175145191),(229,557140121105158536195325821085),(230,1787965339506745350),(232,8412616103307057635356),(237,9335065932723656401095),(238,16175145161),(240,15369281669),(242,249),(247,112710479159430),(248,15237582630764162170942),(249,1144000627015204990),(251,3837386693622100279301),(253,4685793756448061462809246044495925),(254,30830043591088597041725444),(255,8412724213887370338400),(257,37783396506504934417932317),(258,968384434159108228),(261,886400735498763035597200941135),(262,1351817),(265,1044931881714614408),(269,1139538264443338925),(270,126456051998839),(273,8302021239695863947414),(274,93091568025197764837515309),(275,9445746393866707402911),(278,76473450466227646342176944),(282,1085493418036633736),(283,940927521831035346569444827156),(286,123709689569481),(290,1139537164662259740),(292,9298240003512342618217),(298,1711473419906539573),(299,11437526295343385714710),(300,8620910540316525224013882622099503),(302,86321730297989),(309,1035932929870848134),(311,1080990919061856388),(314,68010194902618253036880031),(326,9335137995816192155848),(330,544994935452770372),(334,9335115478367811158180),(335,77380587521269540593410208),(341,11363716802699946532884),(345,76473081517822177854128181),(346,614076294640225619794312962101),(347,314468810017930061362114166815),(352,277331515718263861816842534956),(359,11363757335096324431892),(362,3837377684773578096645),(363,4361032538129263103672664084357151),(364,3210012722242485739549),(365,96718751551107552250159121),(367,8302025743298309906577),(373,40047212550011432054132979680590397472),(374,15638257893),(376,15638257865),(379,130870721258093759498174490),(390,9798992004),(400,8892375604547246407816),(402,72846340961486832418758792),(405,34897343597547565584627032955580259486736526458924),(406,110511657238676),(407,132505111437510),(411,11437553318590417354774),(413,109961632751644),(415,11806425149670294986797),(417,113945944480637461352546351),(421,1441187618040832017),(424,123315119551120690450546719),(449,8486529194685113376822),(456,38388006967746290789048373),(457,123709488152735),(458,765085332285368784425711026229),(466,1116979029250982008),(493,14362001462),(518,1035913683047718933),(527,4888635184552671176412663670440000),(536,77380587593335931865243849),(538,34714098371530974360876913147404806476809793323014),(539,4259615217133325877717608864581077478777798686),(546,16913186940),(554,4686022490505305563183),(555,1108009218089869462),(561,8302025743298712567953),(586,75566055071188231870718099),(624,11363649248705133297709),(645,8302030241949530955840),(696,1080950232232018052),(715,8117414157133615939717),(736,38388006954214600514904086),(738,9335137996365679403184),(743,13208440776058035019846),(786,1148550411231764639),(787,9335137992517053128864),(797,126458199482487),(809,139652339056761),(830,980482363435267818592701521951),(844,9445872500154033217681),(849,945856316234855744563084771390),(858,3416421),(866,127243944051482240049889330),(878,139653412757623),(883,614079015092353718873641615413),(892,38388006967725399397015572),(907,14093884498192089227295),(937,139102583504926),(939,933444573054567718107344601165),(958,1720444884026638398),(960,628947897750361596845895565510),(962,314471831225602389870454767636),(989,9371981942711529709673),(994,1823994134176776196),(1003,1157564208629399648),(1013,93091752515155400356765716),(1014,3514655),(1018,8486529217774857560160),(1025,1783483730447679532),(1028,1842030525603495980),(1029,14093884494344268242975),(1037,3547445),(1038,2576175539735826751410799137669158),(1043,3547447),(1046,314470925970277376929588224038),(1047,108313439338637),(1055,3547457),(1060,767558490841733636093177479189),(1066,3416405),(1067,1108009217821393055),(1070,14020097521899533074524),(1071,1031448024156020871),(1075,4686036011203685048382),(1088,3383655),(1091,14362001472),(1096,9003051565391755378821),(1105,3481969),(1111,1085494518890438791),(1128,5152281742740121750094793346826382),(1145,8486529173794392449040),(1146,905311496569012357),(1152,13208949690512576405571),(1176,11437553318590417379350),(1181,8486529181490973843486),(1190,32039153918684608174850087),(1197,4464580473187998277652),(1200,124826276857169123924820030),(1209,8117414157133615939731),(1212,314471831225602389870454898708),(1214,1387190602873348146),(1217,114861087508177387602190381),(1219,314473344264642967556929617951),(1221,633898146455049152787792527496),(1232,9335047906772287815708),(1244,1015895),(1246,292173496529775498564542390301),(1261,88517128732700),(1266,109964048670784),(1274,1157564208629153856),(1280,314474553190431068533920555061),(1282,1144014365272825887),(1291,51512290927688938728386912515430735925),(1295,9371972920119112179817),(1296,1144046262788145295),(1297,8412616104406569263134),(1320,8523427196882553733255),(1326,9482765964655509372982),(1329,9298194966416557285481),(1341,940931148534693700615275003949),(1352,8855473083358559150134),(1353,15034138745),(1355,14093884498192558907423),(1356,113260906135695),(1357,3383607),(1358,3416445),(1364,11437373174605322559519),(1368,3383679),(1370,83021986971678),(1371,1013428127551529110),(1373,983104),(1375,111225861422538290530746416),(1377,138551887888505),(1379,14093884496544365289527),(1400,14093884498194169970750),(1403,14093884496543291547703),(1412,11363739315200122454036),(1414,14020097521899533074492),(1416,262470492037476332793191841836),(1419,1026930674324349033),(1422,14362878038),(1427,3416373),(1438,88521222914112),(1442,8412616117600708796470),(1443,1080990369707925609),(1450,1139534415481462938),(1454,314474552710676099483480530992),(1461,1040445326731427912),(1464,4686036011203080978492),(1480,38387896201690914952200230),(1485,11363716799950899028004),(1487,1139531116677685405),(1489,9335097462319832735908),(1491,11437512784544503603238),(1492,11437553318590417379366),(1500,1035953272043544681),(1501,8302025743298779676831),(1503,8486403079601895841820),(1504,309521886338974364513270726688),(1508,229256563433501),(1519,1108003719926767639),(1524,93696104744499372399837215),(1527,9445881521099398504670),(1528,14020088513050473570349),(1540,14093884496544566927454),(1543,1144032512986611838),(1557,9445818456958974943392),(1559,9445746396066401747101),(1578,398653267009889867181249232944),(1580,139650191532151),(1582,1080989268317249641),(1585,136353804632183),(1586,9298185943824139755625),(1602,1080990367828877417),(1606,38385793119740276307787798),(1612,314474553374930038865783070751),(1613,1040455223410417811),(1616,1040455223679312073),(1650,981897982156128310),(1660,8560329699926614810760),(1666,14094316844858378559543),(1676,8560316181430479683716),(1682,14362935417),(1683,109963377582134),(1687,11437445232199360462895),(1691,14020088513050138124341),(1693,122608969900183),(1699,792358399828260159625506553904),(1734,9372026963314640625769),(1735,139103322169537),(1741,8302025743298712903840),(1744,8486403093895547002934),(1746,2474746160557239841457292339200020),(1770,314471832996512338944708681748),(1773,67),(1777,126035018231857714196570165),(1778,1013428127148531847),(1779,1085493419378811013),(1783,8892375602350102446216),(1784,11806488200064943972400),(1795,11806479192865823432736),(1796,1144046262788145329),(1797,314474553190408538990575878175),(1805,8302034753246812422172),(1809,14905446628856040955950),(1810,8376937259345317314067443151683621),(1818,8855337962175598501918),(1823,11806208975238309601309),(1832,14093884494345342033979),(1833,123705863176220),(1834,8302034753246343700625),(1838,11806488200064943783967),(1842,4686036011203080994878),(1846,32040297616812779986280454),(1858,113945944534689999508381741),(1861,1157557610485874752),(1867,9150598491985956544632),(1871,68010157747890537482051728),(1886,72846082648514208632062006),(1888,1013431976714641553),(1895,589388335341408688096406873113190549569542),(1899,309517049787010571166598676524),(1913,115457101755155197461012511),(1921,8855464099249048592480),(1930,9335151509363181977757),(1933,5192891137763879513674653631381534),(1940,1387144423049437213),(1942,604184865318429932429323190405),(1949,8855337975369738035254),(1950,9003056068993060839629),(1951,8486529200182671515712),(1952,8412616123098266935360),(1954,8855337961076086874140),(1955,8486403099393105141824),(1957,9371981927318366920809),(1959,8855473088856117289024),(1961,1013431976714698897),(1965,11806713414131508543543),(1971,126457259958374),(1972,14020592917858610585653),(1973,72238003618342918676676640),(1978,139102583701558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506472 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3a5c5588d051c35 0xe9416783c71022 0x247c0228a5501a6 0x2a747b486a48067) (w 0x170440f82790cae 0xcb40788337191a 0xc4c3a080230066 0x262c54587a91512)) (q (w 0xa840b781ad0c4a 0xe8419789df1576 0x77403c847d07da 0x11452a8047001e) (w 0x6dc3ce898a8067 0xb6438b891f1516 0xd1c41388db1372 0xcbc01989431552))) (q (q (w 0x11c23e807903ba 0x29144ef8abb001e 0x3340228a550006 0x134736400383ca) (w 0xce2698002801f 0x14c79e80930035 0x116381858b05da 0xbda015c02b13d5)) (q (w 0xa8c405835302e6 0x22c455888bb0616 0x11e3a080030e1a 0xa015c02b148d) (w 0x2e7c0d1404f89aa 0x17601889e280b7 0x55202fc03114e1 0x6a030c7a9051a)))) (q (q (q (w 0xc454640658a76 0x1ae018894680d3 0x2962038c03113f9 0xc453f40758062) (w 0x2067ba89e080ef 0x21600186ef0555 0x24c457b80391091 0x2ac445d88270692)) (q (w 0x1c3437787371162 0x8946f840398006 0x21e18780030dde 0xc4c3a08039059d) (w 0x29bc05589188113 0xae0158a388117 0xc1a4800f1751 0x23611e8cf8801f))) (q (q (w 0xc453240939942 0xbb42c5829c812b 0x2660188a86812f 0x285c0f385230d45) (w 0x22ec41383491752 0x292204ec8b11562 0x1ae410540a18062 0x69c563832b0efa)) (q (w 0x34451840a38692 0x28da052c9111452 0xc449140a78062 0x240415b8c088157) (w 0x2a744408ab117e2 0x1cdc45988b10eae 0x1a0c32c85db10ce 0x1d04001870d0dde))))) (q (q (q (q (w 0x2be24780c2815b 0x2c9c54e82370581 0x105c27c849f0a6e 0x2f0470580f9106e) (w 0x1d0438686ef1cba 0x28a058c34f0006 0x2ce001870d010e 0x28ea061c4c90005)) (q (w 0x2c32064ca250bca 0x164c24d86c5118e 0x35615c82bb0b22 0x1d041898349072a) (w 0x274452488870542 0xc462c86ef1476 0xc9400540d98006 0x1e42e980d901bf))) (q (q (w 0x41401540d9819a 0x37c071c00b148e 0x36603c85d301b2 0xf24650804b1a31) (w 0x1e406c8a4314a6 0x3894460404b8ba6 0x127c06b875b0092 0xc4c16782b90936)) (q (w 0x3d045118349072a 0x7440db802703f6 0x376c37787410376 0x2d1438982a118ba) (w 0x9e0018031143e 0x1a8413c81951ed5 0x191c2e285230b0a 0x4f400d80a908ee)))) (q (q (q (w 0x3d040a9834900fa 0x9c6328d8f0f52 0x3345a28c5d0ba6 0x12c0648031143e) (w 0xc02581ff0006 0xe5418980d4804f 0xc15086ef0e82 0x9e44bc404b8692)) (q (w 0x22c11680db0622 0x6c44f8804b14c6 0x296c535821d13ae 0x293402f8a3d1772) (w 0x174c00186ef004e 0x12455a4027819a 0x6dc24f804b824e 0xe5448982bb12fa))) (q (q (w 0xc341a481bb017a 0x221c15087410626 0x38c52488af1bce 0xc40058a4313a2) (w 0xc3778079016a 0x2fba05ec58f1bb6 0x349400140c98386 0x3560668027017a)) (q (w 0x49a027c04f139d 0x41c0d68c9b00c6 0x35c024893481b3 0x34c06c84d5093e) (w 0xc4c1a483950576 0xc1508ddb0dde 0x37e001803b13ca 0x396502804d1d9d)))))) (q (q (q (q (q (w 0x37c053c4d5014d 0x39e001858f009e 0x2a074c4d51461 0x35401380bd01ce) (w 0x18456140d5819a 0x195c00c40618006 0x1fe0f3807f0b92 0x39e0438ba9009a)) (q (w 0x186001806101d1 0x33405e80d50016 0xd424a40bd804e 0x29bc13c822c806b) (w 0x1034188802312f2 0x14ec36880351232 0x40400d83a10276 0x8d46f783eb13e2))) (q (q (w 0x6c442f81b500f6 0xc377807908fa 0x28f453589d71ece 0x9c05e8a4d00be) (w 0x9e06685d30006 0x3c0c51d80790125 0x178434185d3162e 0x15402540938006)) (q (w 0x34c24f80d7036e 0x1d5401086f91226 0x1e43418ddb0dde 0xc0188653110e) (w 0x1a1c00c800e8043 0x25e454d8ab104fa 0x36c18888111baa 0x6600186ef1e52)))) (q (q (q (w 0x2ea4026833f00fd 0x2c9c54d8ab1106e 0xd2434180031022 0xc3406789728097) (w 0x1e0400d83cd0e9a 0xfaa03fc0030062 0x1a6205ecb6b08ca 0x224401f83df0ec6)) (q (w 0x59c0b282b3012e 0x1bbc5cd897d03aa 0x6dc38182a10006 0x165c03f403f8a2e) (w 0x1e04067803f060a 0x28fc2c586830096 0xc4329888713a2 0x145c0db87030006))) (q (q (w 0xfe05b801b0e9a 0xf340b18a2100b1 0x23d419680e1061a 0x2ea449881e701e2) (w 0x2a64047404b80f2 0x63c448821308fe 0x351c16d81d504f2 0x1e44e886ef1736)) (q (w 0xc43298887163a 0x86c05b87030006 0x59a02cc7530b16 0x84a03fc0e10272) (w 0x58c5288e090b42 0x65c186408f8232 0xc1478a807f011e 0x2a6c593883500b2))))) (q (q (q (q (w 0x1b5409a804b103e 0x2f400d874d007e 0x6448981b70a2e 0x845238703016e) (w 0x1e401888870ca6 0x28fc0058a2513a2 0x178434180cd0ba6 0x9c04980030bce)) (q (w 0x127c06b80488043 0xc6ed86ef0df2 0x7bc1068126807f 0x6c1ea8d3b1746) (w 0x26842be80250f02 0x28d43818053008a 0x6dc0fd8e35007e 0x174c1bb80191e8a))) (q (q (w 0x3634397858b0bc2 0x289c79d8a2d0062 0xc2f380b50d06 0x9401d89e8804b) (w 0x3340498021016a 0x8600180270bce 0x6dc0698ab50dcd 0x246437c803f00aa)) (q (w 0xddc00c808b048a 0x17c5268a670e6a 0x1a0c64280cd13ae 0xc01385e114b6) (w 0xec7a740198042 0x9c34180210032 0x60405040198006 0x3344e88c630e6e)))) (q (q (q (w 0x1cd40d889eb0043 0x966ed80030dde 0xc37787350041 0x290c07188871bb6) (w 0x1e419240218032 0x6046934027838e 0xc01380cd1bb6 0x3340138d26807f)) (q (w 0x243f540458006 0xa8440d8ddb0182 0x22ec4138349009a 0x2600186ef0e6e) (w 0xa42e283051eb5 0xf3c22b801b1586 0x114498809d01e2 0x9c0e3872f007e))) (q (q (w 0x1cdc45d8827107e 0xc40668c590dde 0x7f41bf40458006 0x251c5028be9009a) (w 0x34c00281d901b2 0x1bbc18982cf1736 0x13840188c591bb6 0x3152002c0030542)) (q (w 0x17142c2830504f2 0x6c09e84770052 0x1a43eb815300fa 0x1dc04a805d000a) (w 0x20fc413881b008a 0x6437787371176 0xc40668c59038e 0x2f7c12b40058006))))))) (q (q (q (q (q (q (w 0x215c4978357152e 0xec4f240298006 0x1401380458006 0x60406689dc800b) (w 0x232013cddb0006 0x3a4024c07905e2 0x277449880f108ae 0x1cdc45d8827019a)) (q (w 0x264386872f0dde 0xec4fb40538006 0x8400c800500a6 0x224004808a800b) (w 0x22ec40d80cd13ae 0x17c00c86ef0e6e 0x8600180310dba 0x844f881b11ecd))) (q (q (w 0x2c001800514d6 0x18bc69b8886800b 0x2f402540538e82 0x1e417881b70097) (w 0x27c0048a251226 0x291c01580cd13a2 0x22cc4138a9d00a6 0x1dd438687371176)) (q (w 0xc00586830dde 0x28f400180a11476 0x122015c0050032 0x33402740499942) (w 0x14e01580210092 0xc38680090675 0x135449a40558032 0x44400740598006)))) (q (q (q (w 0x9bc0698523010a 0x1a0c39a825d056a 0x24c4078800306ee 0x3c26a88ec801f) (w 0x6dc0fd80590136 0x124029808700aa 0x206c55881a7019a 0x22ec458883f104e)) (q (w 0x1bbc1bb80210e6e 0x1c3401580050032 0x279400140058006 0x140248044801f) (w 0xec4f840458056 0x16002804500a7 0xc02f8049014d 0x16005802b000a))) (q (q (w 0x1e7423585470191 0x221c0c08a4900ae 0x944e88c630e6e 0x290c07182ed019a) (w 0xc3778735147a 0x9600280191bb6 0x1bbc39b803f004d 0x2722013c0030e1a)) (q (w 0xec05a858f01be 0x33405a8061004e 0x9e01280050032 0x251a010c02100a5) (w 0x34c06b80d901ca 0x209c40d8313059e 0x1cdc01d88bb13fa 0x316402e80610542))))) (q (q (q (q (w 0x8406680b5004e 0xc37780250062 0x142c780191bb6 0xf7403c804a804b) (w 0x244c69281b70eea 0x22ec41382ed0012 0xc377870d0e6e 0x28f406689d10032)) (q (w 0x28400280250d06 0x13a013c003110e 0x39a015c0cd016a 0x2ac40d3802b0692) (w 0x22c441f88271036 0xc437787371176 0x1cbc17680030e1a 0x2d4007402b8b16))) (q (q (w 0x9434180270056 0x8401d8019000a 0x17c05a80a6801f 0x140018027001e) (w 0xc26480058016 0x3e00185b109a6 0x256a00cc0cd0101 0x2072010c0030072)) (q (w 0x1d0437781890026 0x4e18982a10006 0x369429185b31721 0x13d424f84990afa) (w 0x11f40ee80210026 0x9e40db8d2500f2 0xe445ae8a391486 0x1bbc50083130692)))) (q (q (q (w 0xa8451e863b1bb6 0x29243a081bb1226 0x30c001800f0086 0x2022010c0c3110e) (w 0x261c1a8804714f6 0x1d046ed86ef069e 0x22ec41f83130006 0xf6a012c8b3153a)) (q (w 0x2ca010c0c30042 0x20fc40d88811562 0x1cdc0f488bb1162 0x290c0a08659105a) (w 0x1bbc54984d5020a 0x28f40218a490c76 0x84222800f0186 0x221c01080190006))) (q (q (w 0x9473240198186 0xc4c3ad8417069e 0xc3a08d370dde 0x812010c8b3153a) (w 0x1b9c47a832f01c2 0x248454281b708fa 0x9600c80030e6a 0x217c3e282d514bd)) (q (w 0x3844ad830d1c46 0x5d437388f501a6 0xc6ed8735036e 0x10c400e40278542) (w 0x6f43d481dd02a6 0x195c2db8025004e 0x69c1ee8ab70146 0x20fc04380091562)))))) (q (q (q (q (q (w 0xa8412c8ba91036 0xd2402688b91102 0x24c4079816f01e2 0x2e400588bb104e) (w 0x1b7437787371162 0x14001800f0062 0x7600c84a70066 0x30ac0a980c70b09)) (q (w 0x145c26a8a310f52 0x7419d81b71586 0x14458800b0172 0x1cdc25380090066) (w 0x6401886dd0dde 0xa5200ec003001e 0x2c441d484a5082e 0x1f1424781170e8e))) (q (q (w 0x2140008e2305aa 0x34c33185b712b6 0x1cd41ee86e70146 0x69c45988551bb6) (w 0x206c41f80871562 0x1415082591752 0x13445c88b11102 0x209c49880f10692)) (q (w 0x276c37787371176 0x1b740048033003a 0x129c001800f0062 0x2b0c00140278032) (w 0x28c402d89348057 0xcec26a80b90a2e 0x9c01580030016 0xcc0028009003a)))) (q (q (q (w 0x1b7437787371162 0x64253800f0062 0xd2c47340098006 0x3944291894d1caa) (w 0x3bcc4b08121067e 0x145c0ba89dd0cb2 0x20fc060834f1212 0x22c455881a71176)) (q (w 0xc436e86ef0e6e 0x2afa005c003001e 0x239c52e844d0502 0x76c760829f0afa) (w 0x24b41c981ad0a8a 0x1cdc45c88a30016 0x3c01886dd0dde 0x274c25380050006))) (q (q (w 0x5a475e400b8032 0x277452e81530b0a 0x11341a1401d93a6 0x3944291894d0afa) (w 0x3bcc4b08121067e 0x145c0db801d0cb2 0x20fc060834f1212 0x2ac40d380051176)) (q (w 0x1b7437787371162 0xc253800f0062 0x5a00ec01913a6 0x1bc52e801782a6) (w 0x6b42a2810f067a 0x2c00e892d020e 0x22c400489e113a6 0xc436e86ef0e6e))))) (q (q (q (q (w 0xcc0028003001e 0x44a004c019094e 0x1ec1f6841f0846 0x279403c847d03ba) (w 0xb5c4fb8e8b02a6 0x129c00289ed13f6 0xc00780190062 0x3cb42e789ee8017)) (q (w 0xf844fb86c70da6 0x189c062845702b2 0x3b040a382751776 0x1cd46f281db0dce) (w 0x15140d681070006 0x24bc4f28393077a 0x27244f689fb0016 0x1cdc45888810012))) (q (q (w 0x3c01886dd0dde 0x129c01980050006 0x7dc3e240098032 0x256c42f8e23012a) (w 0x1cd437380d303e6 0x1c40188a7f1bb6 0x6dc001805d0542 0x13407880f3014e)) (q (w 0xa8469783470596 0x3ca40558827000a 0x1cdc45d881b00e2 0x3c01886dd0dde) (w 0x24019807500ba 0x2e0018019094e 0x41c1118275014d 0x145c0db800b00d6)))) (q (q (q (w 0x1a403a8f290156 0x206c004805d00e2 0x1b7437787371176 0xcc001800f0062) (w 0xcf400340098032 0x242408385450446 0x13d449689db086e 0x57c01084170406)) (q (w 0x1b469b89d316e2 0x206c6ed80890626 0x2ac44598a9d1176 0x1b7437787371162) (w 0x14001800f0062 0x1e3a08019094e 0x27bc0ea81430b4d 0x2c2436386d30c5a))) (q (q (w 0x734014885d05aa 0x3d42448ed70106 0x16dc21a8de30616 0x2bc429b89f701e6) (w 0x2b41658ba7009a 0x209c6ed83571932 0x22c455888bb1036 0xa844598a9d04aa)) (q (w 0x1b7437787371d0a 0x115400780190062 0x2792005c7410006 0x41c2a282230396) (w 0x394c005892f0726 0x27244f68bc91216 0x129c0198005000e 0x22cc54e800904aa)))))))) (q (q (q (q (q (q (w 0xc436e86ef0e6e 0x1e001800f0032 0x55c4c180830cf9 0x2fc1658e07029a) (w 0x1ad441f8ddb068e 0x34bc18988b3153a 0x37406b88270542 0x1cdc45d881b059e)) (q (w 0x3c01886dd0dde 0xcf4028400b8006 0x1ac42481070a8a 0x2ac06981b70016) (w 0x1c403a8f29059e 0x14004800700ba 0x22ec413881b0066 0x1b7425386ef0e6e))) (q (q (w 0xc00780190062 0x9408081b4800f 0x3c52b8a630492 0xc00380050bb6) (w 0xcb2004c019094e 0x2ba005c8f50ae2 0x24440187c5039a 0x39740be83071c46)) (q (w 0x23e4094834b0336 0x44033808716aa 0x78459387ed106a 0x2a6c00f800d0762) (w 0x24c4186881f104a 0x2c07881010236 0x366c5398b4710be 0x376c28b81b702ea)))) (q (q (q (w 0x1c0018019001e 0x2e0b783490542 0x8d40a9815b065d 0x247448b87a908fa) (w 0x1e400480370016 0x1c00285db0bae 0xcc00c84a70006 0x28d40528a268017)) (q (w 0x176c2ef85d70016 0x642538033000a 0x1e12005c003000e 0x2c188819901b6) (w 0x3ea005c0030dde 0x294c49c8235173e 0x362e987f5122a 0x145c0ba80411281))) (q (q (w 0xe4c0ed81b88023 0x3400888ff123a 0x176c00780790012 0x129c0018007000a) (w 0x289a004c9db0032 0x2efc51a8c8501a2 0x177c00780091772 0x1c00c84a7000a)) (q (w 0xc8441740098006 0x3a7c13c826b0176 0x6b400d89790292 0x1ec6f780db020e) (w 0x7040da885f08fa 0x295c5318249128a 0x174c018800f0dde 0xc440a580190006))))) (q (q (q (q (w 0x4f416f400d80f2 0x3c44a088f9156e 0x67c13c8931045a 0x20443c289791536) (w 0x3401b8f2901b6 0x142ed85d30dde 0xc440018019094e 0x24d43d48016801b)) (q (w 0x3451a8c85144e 0x142ef800b0012 0x129c00780030066 0x54a004c0070032) (w 0x339401989d314ba 0x176c03c823500f6 0x27846d083831522 0x3c001800913ae))) (q (q (w 0x54a004c0070032 0x6c01989ed13ea 0x3d3c03c807b046a 0x244fd8f3f1e8e) (w 0x1c0018019001e 0x129c3778a008013 0x2e00480030032 0xf409d81c111e5)) (q (w 0x12c4259819b096a 0x11f419782eb0afa 0xc00c8031001e 0x32a006c1b70626) (w 0x6dc00687b3185e 0xc00c80310e6a 0x14ec2be400d8eaa 0x8d4058801b032a)))) (q (q (q (w 0x247448b807b08fa 0x9e400984f5001a 0x376c03c803716ba 0x175c1a483130ba6) (w 0x129c00180050bb6 0x1947a9400d8032 0xb400984f508c6 0x66c47680730906)) (q (w 0x6dc5ae82790162 0x345df8c85144e 0xc4c2e9800f1bb6 0x142ef85db0bae) (w 0x3600c84a70006 0x26f441a85b503e1 0xc436e800d1c7e 0xd241898003001e))) (q (q (w 0x3600c84a7000a 0x24ec29d82350035 0xc23e81b91c36 0x646cd8079001e) (w 0x3c6c617891c8023 0x443d98941044e 0x2d7413c801309ea 0xc46ed873513b6)) (q (w 0x142ed87550ba6 0x1e400c84a70006 0xc3a081bb006e 0x141427c84368023) (w 0x18c000801311b6 0xc436e8ddb0266 0x129c00283490006 0xe4c017818b145a)))))) (q (q (q (q (w 0x289c2a281ad001e 0x600c8935020e 0x234400081bb177d 0x41c0d68545005e) (w 0x4451389350726 0x175c2ef8455001a 0x129c007800b000a 0x174c00180190062)) (q (w 0x60048741000e 0x8c36880351211 0x40419783a1097a 0x217c23e8def0a76) (w 0x134c24889d3036a 0x1e411a807b19ca 0x46d083831522 0x174c001800f0032))) (q (q (w 0x15f2000c009000e 0x2cf423e853b0a16 0x107c485803313da 0x1e403d82350376) (w 0x272479f8f471e9e 0xc00487410002 0x1c2e98019001e 0x1a409e80a88003)) (q (w 0x1b4401a80ab0046 0x303c19783a1097a 0x217c23e8def0a76 0xcc03a8de7036a) (w 0x8d403d801b0922 0x3d2c2ed80790132 0x453880710f76 0xc400780070ba6)))) (w 0x33401d80030032 0x2a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h42 h44 h64 h76 h92 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,Z4080,Z985,Z985⟩,(R u101 Z1895 101),Z2684⟩,⟨⟨(R Z270 u5 5),Z3784,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1202,Z4161,Z1202,Z1202⟩,Z2056,Z2858⟩,⟨⟨(R u76 Z542 76),Z3941,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u85 Z1490 85),(R u42 Z2342 42),(R u121 Z2976 121)⟩,⟨⟨Z748,Z4012,Z748,Z748⟩,(R (R Z1629 u28 28) u64 64),Z2485,Z3237⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1065 85),Z4101,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1936 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z347 u69 69),Z3828,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1239 57),(R u44 (R u42 Z2132 42) 44),Z2906⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z3959,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1525,(R Z2381 u106 106),(R u121 Z3026 121)⟩,⟨⟨Z793,(R Z4029 u20 20),Z793,Z793⟩,Z1712,Z2586,Z3300⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1107 85),Z4128,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1995 101),Z2778⟩,⟨⟨(R u1 Z411 1),Z3873,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1325 92),(R Z2221 u108 108),(R u57 Z2927 57)⟩,⟨⟨(R Z665 u69 69),Z3977,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1556,Z2413,(R u57 Z3106 57)⟩,⟨⟨Z827,Z4046,Z827,Z827⟩,Z1787,Z2626,Z3322⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3727,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1154,Z4145,Z1154,Z1154⟩,Z2031,Z2815⟩,⟨⟨(R u76 Z486 76),Z3899,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2299,(R u121 Z2943 121)⟩,⟨⟨Z713,Z3993,Z713,Z713⟩,Z1592,Z2437,(R Z3184 u64 64)⟩,⟨⟨Z925,Z4063,Z925,Z925⟩,Z1850,Z2658,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u92 Z1024 92),Z4086,(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2689⟩,⟨⟨Z293,Z3792,Z293,Z293⟩,⟨Z1215,Z4165,Z1215,Z1215⟩,Z2064,Z2875⟩,⟨⟨(R u76 Z547 76),Z3945,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1504,Z2349,(R Z2998 u106 106)⟩,⟨⟨Z765,Z4016,Z765,Z765⟩,(R u92 Z1638 92),(R u57 Z2490 57),Z3259⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4106,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1941 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3833,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R u44 Z2175 44),Z2910⟩,⟨⟨Z618,(R Z3963 u20 20),Z618,Z618⟩,Z1541,Z2390,(R u121 Z3036 121)⟩,⟨⟨Z807,(R Z4033 u20 20),Z807,Z807⟩,(R u42 Z1729 42),Z2590,Z3304⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1111 85),Z4132,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z2000 101),Z2794⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1363 u28 28),(R u44 (R u42 Z2226 42) 44),(R u121 Z2931 121)⟩,⟨⟨(R Z670 u69 69),(R Z3981 u20 20),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1560,Z2417,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4050,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1799,Z2642,Z3327⟩⟩,⟨⟨⟨Z179,Z3752,Z179,Z179⟩,⟨(R u85 Z1159 85),Z4149,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2044,Z2829⟩,⟨⟨(R u76 Z497 76),Z3904,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 (R u76 Z1437 76) 92),(R u101 Z2311 101),(R u57 Z2947 57)⟩,⟨⟨Z721,Z3999,Z721,Z721⟩,Z1598,Z2464,Z3205⟩,⟨⟨Z954,Z4067,Z954,Z954⟩,(R Z1868 u108 108),(R Z2672 u20 20),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1033 92),Z4091,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u37 Z1910 37),Z2693⟩,⟨⟨Z305,Z3810,Z305,Z305⟩,Z1221,(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z556,Z3949,Z556,Z556⟩,Z1512,Z2365,(R u57 Z3002 57)⟩,⟨⟨Z775,(R Z4020 u20 20),Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),Z2545,Z3263⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1079 21),Z4110,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u37 Z1961 37),Z2765⟩,⟨⟨Z400,Z3858,Z400,Z400⟩,(R u121 Z1280 121),Z2207,(R u57 Z2918 57)⟩,⟨⟨(R Z643 u5 5),Z3967,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1546,Z2398,(R u121 Z3040 121)⟩,⟨⟨Z813,Z4037,Z813,Z813⟩,Z1754,Z2594,Z3310⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1130 21),Z4136,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2019,Z2802⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,Z1381,(R u44 (R u42 Z2234 42) 44),(R u121 Z2935 121)⟩,⟨⟨Z697,Z3985,Z697,Z697⟩,Z1566,Z2425,(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4055,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1809,Z2646,Z3337⟩⟩,⟨⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u85 Z1169 85),Z4153,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z2048,Z2841⟩,⟨⟨Z512,Z3909,Z512,Z512⟩,(R u21 Z1449 21),(R u101 Z2322 101),(R u57 Z2951 57)⟩,⟨⟨Z725,Z4003,Z725,Z725⟩,Z1602,Z2471,Z3209⟩,⟨⟨Z967,Z4072,Z967,Z967⟩,(R u37 Z1875 37),Z2676,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1060 85),Z4097,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1932 101),Z2698⟩,⟨⟨Z333,Z3823,Z333,Z333⟩,Z1229,(R u44 (R u42 Z2118 42) 44),Z2893⟩,⟨⟨(R u76 Z592 76),Z3954,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1516,Z2375,(R u57 Z3012 57)⟩,⟨⟨Z780,(R Z4025 u20 20),Z780,Z780⟩,(R u101 (R u65 Z1692 65) 101),Z2565,Z3295⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1085 21),Z4124,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1985 101),Z2770⟩,⟨⟨Z404,Z3862,Z404,Z404⟩,(R Z1310 u28 28),(R Z2217 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z651,Z3972,Z651,Z651⟩,Z1550,Z2404,(R u92 Z3091 92)⟩,⟨⟨Z818,Z4042,Z818,Z818⟩,(R Z1762 u106 106),Z2615,Z3316⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨(R u21 Z1141 21),Z4140,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z2025,Z2811⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,(R u92 Z1425 92),Z2276,(R u121 Z2939 121)⟩,⟨⟨Z702,Z3989,Z702,Z702⟩,Z1573,Z2432,(R Z3180 u64 64)⟩,⟨⟨Z903,Z4059,Z903,Z903⟩,Z1814,Z2650,Z3395⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3778,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1182,Z4157,Z1182,Z1182⟩,Z2052,Z2852⟩,⟨⟨Z531,Z3914,Z531,Z531⟩,(R u85 Z1475 85),(R u42 Z2335 42),(R u57 Z2955 57)⟩,⟨⟨Z736,Z4008,Z736,Z736⟩,Z1608,Z2481,(R Z3233 u64 64)⟩,⟨⟨Z972,Z4076,Z972,Z972⟩,(R u101 Z1890 101),Z2680,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z988,Z4083,Z988,Z988⟩,(R u101 Z1896 101),Z2685⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,⟨(R Z1203 u20 20),Z4162,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2057,Z2859⟩,⟨⟨(R u76 Z543 76),Z3942,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u85 Z1493 85),Z2343,(R u121 Z2977 121)⟩,⟨⟨Z751,Z4013,Z751,Z751⟩,(R Z1630 u64 64),(R Z2486 u108 108),Z3245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1066 85),Z4102,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1937 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3829,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1242 57),(R u42 Z2135 42),Z2907⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3960,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1530,Z2382,(R u121 Z3027 121)⟩,⟨⟨Z797,(R Z4030 u20 20),Z797,Z797⟩,(R u42 Z1723 42),Z2587,Z3301⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1108 85),Z4129,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1996 101),Z2790⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,Z1339,Z2222,(R u57 Z2928 57)⟩,⟨⟨(R Z666 u69 69),Z3978,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1557,Z2414,(R u57 Z3111 57)⟩,⟨⟨Z830,Z4047,Z830,Z830⟩,Z1796,Z2630,Z3323⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3735,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u85 Z1156 85),Z4146,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2033,Z2823⟩,⟨⟨(R u76 Z488 76),(R Z3900 u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1432 76) 92),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨Z718,Z3994,Z718,Z718⟩,Z1595,(R u44 Z2446 44),Z3199⟩,⟨⟨Z929,Z4064,Z929,Z929⟩,Z1851,Z2659,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1026 92),Z4087,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1905,Z2690⟩,⟨⟨(R Z296 u69 69),Z3797,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1217,Z4166,Z1217,Z1217⟩,(R u57 (R u42 Z2067 42) 57),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z548 76),Z3946,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1507,Z2353,Z2999⟩,⟨⟨Z772,(R Z4017 u20 20),Z772,Z772⟩,(R u92 Z1644 92),(R u121 Z2516 121),Z3260⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z4107,Z1076,Z1076⟩,Z1957,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z3835,Z353,Z353⟩,(R u121 Z1265 121),(R u44 Z2177 44),Z2911⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1542,Z2391,(R u121 Z3037 121)⟩,⟨⟨(R u76 Z808 76),Z4034,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u42 Z1732 42),Z2591,Z3305⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1112 85),Z4133,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2009,Z2795⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1364 u28 28),(R u44 Z2228 44),(R u121 Z2932 121)⟩,⟨⟨Z671,(R Z3982 u20 20),Z671,Z671⟩,Z1561,Z2418,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4051,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1800,Z2643,Z3328⟩⟩,⟨⟨⟨Z180,Z3756,Z180,Z180⟩,⟨(R u85 Z1166 85),Z4150,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2045,Z2837⟩,⟨⟨(R u76 Z499 76),Z3905,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 (R u76 Z1439 76) 92),(R u101 Z2313 101),(R u57 Z2948 57)⟩,⟨⟨Z722,Z4000,Z722,Z722⟩,Z1599,Z2465,Z3206⟩,⟨⟨Z956,Z4069,Z956,Z956⟩,(R Z1869 u108 108),(R Z2673 u20 20),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z4092,Z1038,Z1038⟩,(R u37 Z1911 37),Z2694⟩,⟨⟨Z309,Z3816,Z309,Z309⟩,Z1223,(R u121 Z2106 121),(R Z2885 u64 64)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,Z1513,Z2369,(R u57 Z3003 57)⟩,⟨⟨Z776,(R Z4021 u20 20),Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),Z2554,Z3291⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1080 21),Z4111,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1969 37),Z2766⟩,⟨⟨Z401,Z3859,Z401,Z401⟩,Z1282,Z2213,(R u57 Z2919 57)⟩,⟨⟨Z645,Z3968,Z645,Z645⟩,Z1547,Z2399,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z814 76),Z4038,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1757,Z2598,Z3312⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1131 21),Z4137,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z2020,Z2803⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,Z1384,(R u44 (R u42 Z2235 42) 44),(R u121 Z2936 121)⟩,⟨⟨Z698,Z3986,Z698,Z698⟩,Z1569,Z2426,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4056,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1810,Z2647,Z3339⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3764,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1170 85),Z4154,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z2049,Z2842⟩,⟨⟨Z524,Z3910,Z524,Z524⟩,(R u21 Z1452 21),Z2325,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z728,Z4004,Z728,Z728⟩,Z1603,Z2475,Z3210⟩,⟨⟨Z968,Z4073,Z968,Z968⟩,(R u37 Z1879 37),Z2677,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1061 85),Z4098,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1933 101),Z2700⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,Z1230,(R u44 (R u42 Z2121 42) 44),Z2895⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z3956,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1518,(R Z2377 u106 106),(R u57 Z3013 57)⟩,⟨⟨Z785,(R Z4026 u20 20),Z785,Z785⟩,(R u101 (R u65 Z1698 65) 101),Z2566,Z3296⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,⟨(R u85 Z1103 85),Z4125,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1986 101),Z2771⟩,⟨⟨Z405,Z3864,Z405,Z405⟩,(R Z1311 u28 28),(R Z2218 u108 108),(R u57 Z2924 57)⟩,⟨⟨Z654,Z3973,Z654,Z654⟩,Z1552,Z2409,(R u92 Z3096 92)⟩,⟨⟨Z819,Z4043,Z819,Z819⟩,(R Z1763 u106 106),Z2616,Z3317⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3719,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1142 21),Z4141,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2026,Z2812⟩,⟨⟨(R u42 Z478 42),Z3886,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u92 (R u76 Z1426 76) 92),(R u37 Z2278 37),(R u121 Z2940 121)⟩,⟨⟨Z703,Z3990,Z703,Z703⟩,Z1574,Z2434,(R Z3181 u64 64)⟩,⟨⟨(R Z906 u20 20),Z4060,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1817,Z2652,Z3403⟩⟩,⟨⟨⟨Z258,Z3780,Z258,Z258⟩,⟨Z1190,Z4158,Z1190,Z1190⟩,Z2053,Z2853⟩,⟨⟨Z532,Z3915,Z532,Z532⟩,(R u85 Z1481 85),Z2339,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z742,Z4009,Z742,Z742⟩,Z1620,(R Z2482 u108 108),(R Z3234 u64 64)⟩,⟨⟨Z980,Z4077,Z980,Z980⟩,(R u101 Z1891 101),Z2681,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u92 Z1020 92),Z4084,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1898 101),Z2686⟩,⟨⟨Z288,Z3787,Z288,Z288⟩,⟨(R Z1205 u20 20),Z4163,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2060,Z2863⟩,⟨⟨(R u76 Z544 76),(R Z3943 u20 20),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1500,(R u42 Z2346 42),(R u121 Z2979 121)⟩,⟨⟨Z756,Z4014,Z756,Z756⟩,(R (R Z1631 u28 28) u64 64),(R Z2487 u108 108),Z3246⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1068 85),Z4104,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1938 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3830,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u42 Z2142 42),Z2908⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3961,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1533,Z2385,(R u121 Z3028 121)⟩,⟨⟨(R u76 Z804 76),(R Z4031 u20 20),(R u76 Z804 76),(R u76 Z804 76)⟩,Z1724,Z2588,Z3302⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1109 85),Z4130,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1997 101),Z2791⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R u44 (R u42 Z2224 42) 44),(R u57 Z2929 57)⟩,⟨⟨(R Z668 u69 69),Z3979,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1558,Z2415,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4048,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1797,Z2639,Z3325⟩⟩,⟨⟨⟨Z177,Z3746,Z177,Z177⟩,⟨(R u85 Z1157 85),Z4147,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2042,Z2824⟩,⟨⟨Z491,Z3901,Z491,Z491⟩,(R u92 (R u76 Z1434 76) 92),(R u101 Z2307 101),(R u121 Z2945 121)⟩,⟨⟨Z719,Z3997,Z719,Z719⟩,Z1596,(R u44 Z2448 44),Z3200⟩,⟨⟨Z930,Z4065,Z930,Z930⟩,(R Z1865 u108 108),Z2661,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1029 92),Z4089,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u37 Z1907 37),Z2691⟩,⟨⟨(R Z297 u69 69),Z3799,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1218,Z4167,Z1218,Z1218⟩,(R u57 (R u42 Z2070 42) 57),(R Z2881 u64 64)⟩,⟨⟨Z551,Z3947,Z551,Z551⟩,Z1510,Z2358,(R u57 Z3000 57)⟩,⟨⟨Z773,(R Z4018 u20 20),Z773,Z773⟩,(R u92 Z1645 92),Z2537,Z3261⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1077 21),Z4108,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1958,Z2753⟩,⟨⟨Z377,Z3837,Z377,Z377⟩,(R u121 Z1271 121),(R u44 Z2179 44),(R u57 Z2914 57)⟩,⟨⟨Z621,Z3965,Z621,Z621⟩,Z1544,Z2392,(R u121 Z3038 121)⟩,⟨⟨(R u76 Z810 76),Z4035,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1750,Z2592,Z3306⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z4134,Z1128,Z1128⟩,Z2011,Z2796⟩,⟨⟨(R u65 Z449 65),Z3879,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1365 u28 28),(R u44 Z2229 44),(R u121 Z2933 121)⟩,⟨⟨Z684,Z3983,Z684,Z684⟩,Z1562,Z2420,(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4052,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1801,Z2644,Z3331⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3758,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1167 85),Z4151,(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z2046,Z2838⟩,⟨⟨Z502,Z3906,Z502,Z502⟩,(R u92 (R u76 Z1440 76) 92),(R u101 Z2317 101),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z723,Z4001,Z723,Z723⟩,Z1600,Z2469,Z3207⟩,⟨⟨(R Z957 u20 20),Z4070,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1870 u108 108),Z2674,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),Z4095,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1912 37),Z2695⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,Z1224,(R u121 Z2109 121),Z2887⟩,⟨⟨Z558,Z3952,Z558,Z558⟩,Z1514,Z2370,(R u57 Z3010 57)⟩,⟨⟨Z777,(R Z4022 u20 20),Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),Z2562,Z3292⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1081 21),Z4112,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1970 37),Z2767⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,Z1288,Z2214,(R u57 Z2921 57)⟩,⟨⟨Z648,Z3969,Z648,Z648⟩,Z1548,Z2401,Z3052⟩,⟨⟨(R u76 Z815 76),Z4040,(R u76 Z815 76),(R u76 Z815 76)⟩,(R Z1759 u106 106),Z2601,Z3314⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1133 21),Z4138,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2022,Z2804⟩,⟨⟨Z465,Z3883,Z465,Z465⟩,Z1393,(R u44 (R u42 Z2237 42) 44),(R u121 Z2937 121)⟩,⟨⟨Z700,Z3987,Z700,Z700⟩,Z1571,Z2427,Z3158⟩,⟨⟨Z883,Z4057,Z883,Z883⟩,Z1811,Z2648,Z3341⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3775,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u85 Z1171 85),Z4155,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z2050,Z2849⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,(R u21 Z1461 21),Z2329,(R u57 Z2953 57)⟩,⟨⟨Z730,Z4006,Z730,Z730⟩,Z1604,Z2476,Z3211⟩,⟨⟨Z969,Z4074,Z969,Z969⟩,(R u37 (R Z1888 u5 5) 37),Z2678,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3572,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1062 85),Z4099,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,Z1232,(R u44 (R u42 Z2128 42) 44),Z2897⟩,⟨⟨(R u76 Z596 76),Z3957,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1519,(R Z2378 u106 106),(R u57 Z3014 57)⟩,⟨⟨Z787,(R Z4027 u20 20),Z787,Z787⟩,(R u101 (R u65 Z1703 65) 101),Z2568,Z3298⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨(R u85 Z1104 85),Z4126,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1987 101),Z2776⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,(R Z1312 u28 28),(R Z2219 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z657,Z3974,Z657,Z657⟩,Z1553,Z2411,(R Z3099 u108 108)⟩,⟨⟨(R u76 Z821 76),Z4044,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1765,Z2618,Z3318⟩⟩,⟨⟨⟨Z173,Z3722,Z173,Z173⟩,⟨(R u21 Z1143 21),Z4143,(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z2028,Z2813⟩,⟨⟨(R u42 Z479 42),Z3897,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u92 (R u76 Z1428 76) 92),(R u37 Z2290 37),(R u121 Z2941 121)⟩,⟨⟨Z704,Z3991,Z704,Z704⟩,Z1583,Z2435,(R Z3182 u64 64)⟩,⟨⟨Z922,Z4061,Z922,Z922⟩,Z1818,Z2653,Z3408⟩⟩,⟨⟨⟨Z261,Z3782,Z261,Z261⟩,⟨Z1191,Z4159,Z1191,Z1191⟩,Z2054,Z2855⟩,⟨⟨(R Z534 u12 12),Z3916,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1482 85),(R u42 Z2340 42),(R u121 Z2973 121)⟩,⟨⟨Z745,Z4010,Z745,Z745⟩,(R Z1627 u28 28),(R Z2483 u108 108),(R Z3235 u64 64)⟩,⟨⟨Z982,Z4078,Z982,Z982⟩,(R u101 Z1892 101),Z2682,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u92 Z1023 92),Z4085,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1901 101),Z2687⟩,⟨⟨Z291,Z3789,Z291,Z291⟩,⟨Z1214,Z4164,Z1214,Z1214⟩,Z2061,Z2866⟩,⟨⟨(R u76 Z545 76),Z3944,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1501,(R u42 Z2348 42),(R u121 Z2981 121)⟩,⟨⟨Z761,Z4015,Z761,Z761⟩,(R (R Z1632 u28 28) u64 64),Z2488,Z3258⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1069 85),Z4105,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1939 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z350 u69 69),Z3832,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1248 57),Z2170,Z2909⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3962,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1536,Z2386,(R u121 Z3029 121)⟩,⟨⟨Z805,(R Z4032 u20 20),Z805,Z805⟩,(R u42 Z1726 42),Z2589,Z3303⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1110 85),Z4131,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1998 101),Z2793⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1362 u28 28),(R u44 (R u42 Z2225 42) 44),(R u121 Z2930 121)⟩,⟨⟨(R Z669 u69 69),Z3980,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1559,Z2416,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4049,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1798,Z2641,Z3326⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3747,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1158 85),Z4148,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z2043,Z2826⟩,⟨⟨(R u76 Z496 76),Z3902,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1436 76) 92),(R u101 Z2310 101),Z2946⟩,⟨⟨Z720,Z3998,Z720,Z720⟩,Z1597,(R Z2459 u64 64),Z3204⟩,⟨⟨Z936,Z4066,Z936,Z936⟩,(R Z1866 u108 108),Z2664,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1032 92),Z4090,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u37 Z1908 37),Z2692⟩,⟨⟨(R Z298 u69 69),Z3800,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u57 (R u42 Z2074 42) 57),(R Z2883 u64 64)⟩,⟨⟨Z554,Z3948,Z554,Z554⟩,Z1511,Z2359,(R u57 Z3001 57)⟩,⟨⟨Z774,(R Z4019 u20 20),Z774,Z774⟩,Z1659,Z2541,Z3262⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1078 21),Z4109,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1960 37),Z2764⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,(R u121 Z1274 121),Z2196,(R u57 Z2915 57)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,Z1545,Z2394,(R u121 Z3039 121)⟩,⟨⟨Z812,Z4036,Z812,Z812⟩,Z1751,Z2593,Z3307⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z4135,Z1129,Z1129⟩,Z2017,Z2797⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1366 u28 28),(R u44 Z2231 44),(R u121 Z2934 121)⟩,⟨⟨Z694,Z3984,Z694,Z694⟩,Z1563,Z2421,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4053,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1808,Z2645,Z3333⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3762,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u85 Z1168 85),Z4152,(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z2047,Z2840⟩,⟨⟨(R Z510 u106 106),Z3908,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u92 Z1442 92),(R u101 Z2320 101),(R u57 Z2950 57)⟩,⟨⟨Z724,Z4002,Z724,Z724⟩,Z1601,Z2470,Z3208⟩,⟨⟨(R Z959 u20 20),Z4071,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u37 Z1873 37),Z2675,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4096,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1913 37),Z2696⟩,⟨⟨Z332,Z3820,Z332,Z332⟩,Z1227,(R Z2112 u106 106),Z2888⟩,⟨⟨Z564,Z3953,Z564,Z564⟩,Z1515,Z2371,(R u57 Z3011 57)⟩,⟨⟨Z779,(R Z4024 u20 20),Z779,Z779⟩,(R u37 (R u1 Z1678 1) 37),Z2563,Z3293⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1083 21),Z4113,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1972 37),Z2768⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,(R Z1309 u28 28),Z2216,(R u57 Z2922 57)⟩,⟨⟨Z650,Z3971,Z650,Z650⟩,Z1549,Z2402,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u76 Z816 76),Z4041,(R u76 Z816 76),(R u76 Z816 76)⟩,(R Z1760 u106 106),Z2607,Z3315⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1140 21),Z4139,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2023,Z2806⟩,⟨⟨(R u42 Z469 42),Z3884,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u92 (R u76 Z1423 76) 92),(R u44 (R Z2248 u12 12) 44),(R u121 Z2938 121)⟩,⟨⟨Z701,Z3988,Z701,Z701⟩,Z1572,Z2428,(R Z3179 u64 64)⟩,⟨⟨Z901,Z4058,Z901,Z901⟩,Z1813,Z2649,Z3378⟩⟩,⟨⟨⟨Z186,Z3776,Z186,Z186⟩,⟨Z1180,Z4156,Z1180,Z1180⟩,Z2051,Z2850⟩,⟨⟨Z529,Z3913,Z529,Z529⟩,Z1470,(R u42 Z2330 42),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z731,Z4007,Z731,Z731⟩,Z1606,Z2477,(R Z3232 u64 64)⟩,⟨⟨Z971,Z4075,Z971,Z971⟩,(R u101 Z1889 101),Z2679,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3574,Z35,Z35⟩,⟨(R u85 Z1064 85),Z4100,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1935 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z343,Z3827,Z343,Z343⟩,Z1235,(R u44 (R u42 Z2130 42) 44),Z2905⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3958,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1520,(R Z2380 u106 106),(R u57 Z3015 57)⟩,⟨⟨Z791,(R Z4028 u20 20),Z791,Z791⟩,(R u101 (R u65 Z1704 65) 101),Z2573,Z3299⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1106 85),Z4127,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1988 101),Z2777⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1314 u28 28),(R Z2220 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z663,Z3976,Z663,Z663⟩,Z1554,Z2412,Z3105⟩,⟨⟨(R u76 Z822 76),Z4045,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1782,Z2619,Z3321⟩⟩,⟨⟨⟨Z174,Z3724,Z174,Z174⟩,⟨(R u21 Z1144 21),Z4144,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z2030,Z2814⟩,⟨⟨(R Z480 u12 12),Z3898,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 Z1429 92),(R u37 Z2291 37),(R u121 Z2942 121)⟩,⟨⟨Z705,Z3992,Z705,Z705⟩,Z1588,(R u44 Z2436 44),Z3183⟩,⟨⟨Z924,Z4062,Z924,Z924⟩,Z1845,Z2655,Z3412⟩⟩,⟨⟨⟨Z262,Z3783,Z262,Z262⟩,⟨Z1197,Z4160,Z1197,Z1197⟩,Z2055,Z2856⟩,⟨⟨(R u76 Z539 76),Z3940,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1487 85),(R u42 Z2341 42),(R u121 Z2974 121)⟩,⟨⟨Z747,Z4011,Z747,Z747⟩,(R (R Z1628 u28 28) u64 64),(R Z2484 u108 108),(R Z3236 u64 64)⟩,⟨⟨Z983,Z4079,Z983,Z983⟩,(R u101 Z1894 101),Z2683,Z3517⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
