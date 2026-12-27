import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2664629 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 548869) (lf 548869)) (lf 10773348923200854310916) (lf 745549) (lf 132507192107217)) (node (node (lf 918828892453732493) (lf 1597608) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751783081) (lf 51132995510293) (lf 991297)) (node (node (lf 47832447049751) (lf 876611) (lf 47832447049751) (lf 47832447049751)) (lf 8254873627) (lf 8255135771) (lf 3424565)) (node (lf 846764701413228684) (lf 1597507) (lf 108203214782563847118569510) (lf 3391859))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (lf 11342766217) (lf 5167947789) (lf 679987)) (node (node (lf 7674566190327676371080) (lf 109963242962996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 122610110881943) (lf 3252619)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 6510338139) (lf 3227973)) (node (lf 8191075032088930599054) (lf 117111747322053) (lf 132506789404901) (lf 3383707))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 16040714439) (lf 974951)) (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 11437512784544503480342) (lf 53332287332377) (lf 3277077)) (node (node (lf 50029859676187) (lf 136353804124246) (lf 50029859676187) (lf 50029859676187)) (lf 4362592303) (lf 122609976598687) (lf 3490133)) (node (lf 87046201075363972919820304) (lf 118211393167559) (lf 893035) (lf 123154966773776))) (node (node (node (lf 110512261111941) (lf 15302156388) (lf 110512261111941) (lf 110512261111941)) (lf 3154436111) (lf 132506252353741) (lf 8389369917)) (node (node (lf 7822230220957885309074) (lf 15772155968) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148088985) (lf 123709622493337) (lf 3490079)) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (lf 864796144299327646) (lf 1876069) (lf 3342691)) (node (lf 123708011454621) (lf 99135164195684672269221896) (lf 139104127590605) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 1695949) (lf 1085498367919587504)) (node (node (lf 96217938927759) (lf 15033761888) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 12544200348022960848916) (lf 8389599329)) (node (node (lf 118208171548823) (lf 16107724912) (lf 118208171548823) (lf 118208171548823)) (lf 104466222637210) (lf 68725718605909) (lf 3408183)) (node (lf 18144022454295) (lf 811075) (lf 1071984270166769830) (lf 3375481))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 11879653513) (lf 15906513101) (lf 2040021)) (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 122060287959190) (lf 3350935)) (node (node (lf 10330573015638421454868) (lf 123159530176596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 139101174472885) (lf 6376087639) (lf 3457353)) (node (lf 1318945) (lf 7822338331541218279556) (lf 136904835915977) (lf 3244417))) (node (node (node (lf 13355901063) (lf 1597475) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 53331750412305) (lf 7986798647)) (node (node (lf 29139004465157) (lf 131953610063926) (lf 29139004465157) (lf 29139004465157)) (lf 104465886920854) (lf 53332287234073) (lf 3473689)) (node (node (lf 87421711769747) (lf 15033262176) (lf 87421711769747) (lf 87421711769747)) (lf 34638307647519) (lf 106389051217826615441096736) (lf 3473751)) (node (lf 123705863954589) (lf 127007083520135) (lf 1941739) (lf 131951059927056))) (node (node (node (lf 7379382255801213173892) (lf 1335403) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 16980476092)) (node (node (lf 17044108140563) (lf 13422362691) (lf 17044108140563) (lf 17044108140563)) (lf 16711688361) (lf 123709622395033) (lf 3326245)) (node (node (lf 51131384569883) (lf 16643981419) (lf 51131384569883) (lf 51131384569883)) (lf 1581121) (lf 59930162274341) (lf 3506533)) (node (lf 7084274890716363292816) (lf 114912455614661) (lf 1957999) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 125354795368476) (lf 1597575) (lf 1597575)) (lf 10847144907794593103878) (lf 1794255) (lf 1085497268139327664)) (node (node (lf 783713206245908614) (lf 1925288) (lf 783713206245908614) (lf 783713206245908614)) (lf 132504104607917) (lf 65427317907527) (lf 8389402689)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 53332555767837) (lf 3522871)) (node (lf 86441664369572614550798350) (lf 46734412161093) (lf 66527500755045) (lf 3506553))) (node (node (node (lf 1543577607) (lf 131951999451166) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 1695823) (lf 2072757)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 53332287348821) (lf 3383707)) (node (node (lf 88520954929301) (lf 15772319828) (lf 88520954929301) (lf 88520954929301)) (lf 139100905906333) (lf 6376054815) (lf 3260747)) (node (lf 35736342749209) (lf 47834058006599) (lf 132506789388457) (lf 11275468816))) (node (node (node (lf 40133852209159) (lf 13423108168) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 123709085573321) (lf 1693419988264484952)) (node (node (lf 83418980840616371454885892) (lf 13087801408) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953510057) (lf 119311441764553) (lf 3277083)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 123709958062288) (lf 3277149)) (node (lf 106113677910161) (lf 8486430125394151096454) (lf 62129722662989) (lf 86871619387416))) (node (node (node (lf 15944059559941) (lf 16643981347) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 5839167571) (lf 778303)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 1116998272919437464) (lf 9150562459341049888920) (lf 3195179)) (node (node (lf 85837127537679366701088780) (lf 136355548954736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 11806208975238779502624) (lf 13134568224772871192612) (lf 3457383)) (node (lf 417827) (lf 128106595131529) (lf 7449731119) (lf 15771828248)))) (node (node (node (node (lf 1089541) (lf 11275583518) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 6241787981) (lf 1007699)) (node (node (lf 26939175837705) (lf 100067638165556) (lf 26939175837705) (lf 26939175837705)) (lf 132503030800529) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 125357748158536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 33538661785629) (lf 68725718556701) (lf 3506497)) (node (lf 122606352326811) (lf 55530236715013) (lf 66528037642341) (lf 3416479))) (node (node (node (lf 4764917767) (lf 1376419) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 14027448519) (lf 991351)) (node (node (lf 46730922074131) (lf 13087719478) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579116744491030) (lf 53332287348761) (lf 3244301)) (node (node (lf 14563877015) (lf 123159664394326) (lf 14563877015) (lf 14563877015)) (lf 4362592315) (lf 123710025162959) (lf 3375445)) (node (lf 53328528777241) (lf 56629748359175) (lf 132506789159081) (lf 13087408144))) (node (node (node (lf 9740205138888510980100) (lf 14362632278) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228259887) (lf 132505178595473) (lf 1007707)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 16711606441) (lf 136903762043081) (lf 3440925)) (node (node (lf 120409073868947) (lf 131956697071716) (lf 120409073868947) (lf 120409073868947)) (lf 106115691307167) (lf 1013431976446263456) (lf 3490145)) (node (lf 106113677893785) (lf 57729259986953) (lf 132507057823917) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 12080971828) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 5839151123) (lf 1024097)) (node (node (lf 47832447000599) (lf 15301640259) (lf 47832447000599) (lf 47832447000599)) (lf 4228358203) (lf 8255152219) (lf 3326251)) (node (lf 88521223397525) (lf 12953559201) (lf 57731273252903) (lf 3244399)) (node (lf 1351717) (lf 8560262138234951729288) (lf 131407143362735) (lf 86871887822876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 647235) (lf 132507057856721)) (node (node (lf 1171471) (lf 13423149128) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 12544200349672429731908) (lf 925793)) (node (node (lf 47832446984199) (lf 1925187) (lf 47832446984199) (lf 47832446984199)) (lf 12819341499) (lf 14967070875) (lf 3506485)) (node (lf 846763051944411276) (lf 565315) (lf 131407143297191) (lf 3506547))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (lf 15637749927) (lf 7315628109) (lf 13651140118577370775602)) (node (node (lf 7674638247921714299016) (lf 116560312827956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 119311441649815) (lf 3260675)) (node (node (lf 18143619768329) (lf 136352864600136) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472891) (lf 53332690001999) (lf 3227975)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 136905372803303) (lf 3441023))) (node (node (node (lf 11208351879) (lf 12885426211) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 16040845519) (lf 974935)) (node (node (lf 29138736029701) (lf 125356540198966) (lf 29138736029701) (lf 29138736029701)) (lf 12819292327) (lf 66526426865737) (lf 3277079)) (node (node (lf 10404369013426501156891) (lf 138552827412566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362592287) (lf 1004422578034032798) (lf 3539285)) (node (lf 88521357631641) (lf 127007486189767) (lf 909419) (lf 125353990062096))) (node (node (node (lf 110511187435657) (lf 15435874339) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 7822230218758660702340) (lf 131954281152576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711590057) (lf 136903762026697) (lf 3211553)) (node (node (lf 981886983952621714) (lf 138553901154406) (lf 981886983952621714) (lf 981886983952621714)) (lf 864796144299262110) (lf 57731139264549) (lf 3375461)) (node (lf 123705863905425) (lf 99135754527523827993837576) (lf 139104127590573) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 1679555) (lf 8892402629997261095088)) (node (node (lf 113810124972175) (lf 15302197348) (lf 113810124972175) (lf 113810124972175)) (lf 106114751766697) (lf 12544200349672429617172) (lf 8389599297)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 51133398294557) (lf 3424567)) (node (lf 34636831121435) (lf 1614019) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (lf 15637815465) (lf 15906480325) (lf 2039989)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 1387141674136125476) (lf 118761685827734) (lf 3416479)) (node (node (lf 10330573011789929414664) (lf 125358553464916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106115557073053) (lf 52232909938719) (lf 3490121)) (node (lf 18144022470681) (lf 8412634141899923931268) (lf 136904835915945) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 53331750363153) (lf 7986667575)) (node (node (lf 46731190509573) (lf 136351656640566) (lf 46731190509573) (lf 46731190509573)) (lf 12953510069) (lf 66526963769369) (lf 3490073)) (node (node (lf 102815008792731) (lf 15772418144) (lf 102815008792731) (lf 102815008792731)) (lf 4228309039) (lf 123710025179297) (lf 3490135)) (node (lf 88521357598865) (lf 127008023109831) (lf 1958123) (lf 136349106503696))) (node (node (node (lf 7379454317793767399558) (lf 1925283) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11879702695) (lf 132505178546321) (lf 1007711)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 16711688345) (lf 136904298930329) (lf 3211559)) (node (node (lf 51131384602653) (lf 16644923512) (lf 51131384602653) (lf 51131384602653)) (lf 35738356260897) (lf 13134568226422340206660) (lf 3539301)) (node (lf 1335331) (lf 119310502125765) (lf 7584211047) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 1794243) (lf 974931)) (node (node (lf 927837190414786694) (lf 16107503728) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 52232641372183) (lf 8121098305)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 35738221977645) (lf 68725987057693) (lf 3277117)) (node (lf 86441664369572614550765582) (lf 55530505183301) (lf 57731273498697) (lf 3539321))) (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 5436465223) (lf 1876181)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 48934106603593) (lf 3178761)) (node (node (lf 84122774184073) (lf 131955623329876) (lf 84122774184073) (lf 84122774184073)) (lf 7084401006900703232156) (lf 6375989279) (lf 3293515)) (node (lf 53328528793625) (lf 56630151028807) (lf 128108474212521) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 14227767331) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 132505178595529) (lf 2040041)) (node (node (lf 86321931657363) (lf 109964048269376) (lf 86321931657363) (lf 86321931657363)) (lf 12953510041) (lf 123709622509769) (lf 3326235)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405471) (lf 1013431976446263456) (lf 3342685)) (node (lf 123705863954577) (lf 8486466157489704943750) (lf 110016824881924623630434348) (lf 10200834072))) (node (node (node (lf 42333143965709) (lf 16644333688) (lf 42333143965709) (lf 42333143965709)) (lf 16040452263) (lf 6107603027) (lf 14093861976347205419070)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 1116992775226982552) (lf 9150593986187708924056) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575613) (lf 13134568226422339960868) (lf 3539303)) (node (lf 811043) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 131951596797976)))) (node (node (node (node (lf 872488965) (lf 98966650126366) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 5436448781) (lf 1007667)) (node (node (lf 44531361882121) (lf 105565196386356) (lf 44531361882121) (lf 44531361882121)) (lf 132504104607889) (lf 103367511405016791359471638) (lf 3187075)) (node (node (lf 7896026205551489900690) (lf 126457259802696) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 87421577519247) (lf 55531042086981) (lf 62129454227529) (lf 3441021))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 14966989007) (lf 8121147495)) (node (node (lf 46731190509587) (lf 109963377180726) (lf 46731190509587) (lf 46731190509587)) (lf 11437512784544503578662) (lf 66526426882121) (lf 3522833)) (node (node (lf 7969714099905612644488) (lf 125358687682646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738356211759) (lf 123710025162911) (lf 3391829)) (node (lf 35736342700049) (lf 56630687948871) (lf 9150666052579048063176) (lf 109960827043856))) (node (node (node (lf 9740205143286557491204) (lf 15033172003) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 3288719375) (lf 123709085556937) (lf 2072701)) (node (node (lf 117108257235077) (lf 125357211287616) (lf 117108257235077) (lf 117108257235077)) (lf 12953493673) (lf 119311441666201) (lf 3490077)) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911309471) (lf 123709555343520) (lf 3514795)) (node (lf 123705863938201) (lf 44535120437257) (lf 139104396091597) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 12215189558) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 1744981) (lf 1024065)) (node (node (lf 47830836371475) (lf 15302418532) (lf 47830836371475) (lf 47830836371475)) (lf 4094124083) (lf 6241869851) (lf 3457327)) (node (lf 103914654638235) (lf 106115557105825) (lf 108203214782563847118798918) (lf 3285391)) (node (lf 55528894341157) (lf 8560262142083443769480) (lf 1080995317913600174) (lf 10469269532))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 8412526040113757855906) (lf 745551) (lf 132507057660081)) (node (node (lf 25840603766799) (lf 14228455508) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783057) (lf 12544200349672429731860) (lf 925761)) (node (node (lf 84023517546408279781031942) (lf 1597547) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12685107355) (lf 14899962010) (lf 3522869)) (node (lf 846764701413179532) (lf 581699) (lf 130857454854342) (lf 3539315))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (lf 11879653541) (lf 7315496973) (lf 2072825)) (node (node (lf 7674638256168252850316) (lf 117659824472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 122060287959238) (lf 3293443)) (node (node (lf 48929945346057) (lf 138551887888456) (lf 48929945346057) (lf 48929945346057)) (lf 139100906021021) (lf 6510338135) (lf 3342663)) (node (lf 8191210140627843104910) (lf 117111478853765) (lf 132506789404873) (lf 3506559))) (node (node (node (lf 13355835527) (lf 12886237248) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 8781650092566125265038) (lf 974903)) (node (node (lf 46730922074117) (lf 126456051843126) (lf 46730922074117) (lf 46730922074117)) (lf 12819292311) (lf 48933972287513) (lf 3375385)) (node (node (lf 10404369013426366930962) (lf 125359358771296) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34638576148511) (lf 1843297) (lf 3359063)) (node (lf 88521357631633) (lf 127008023060679) (lf 876643) (lf 9664552976))) (node (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 4228243471) (lf 132505178579089) (lf 14020088513050138345532)) (node (node (lf 7822230220957885309060) (lf 136352327729216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711590041) (lf 119311307448473) (lf 3178789)) (node (node (lf 1286173) (lf 16107044971) (lf 1286173) (lf 1286173)) (lf 864796144030826654) (lf 55531981545509) (lf 3391845)) (node (lf 123708011454617) (lf 99135754527527676485877768) (lf 8855504637150434525356) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 1794253) (lf 1085498367919390896)) (node (node (lf 113810124955783) (lf 15436415078) (lf 113810124955783) (lf 113810124955783)) (lf 132503030833321) (lf 118761551593620) (lf 8389533793)) (node (node (lf 118208171532435) (lf 16644595832) (lf 118208171532435) (lf 118208171532435)) (lf 35738222026805) (lf 53332555767885) (lf 3473719)) (node (lf 52231030448159) (lf 1630403) (lf 1908841) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125354929586206) (lf 13221666949) (lf 13221666949)) (lf 15637749897) (lf 13758931085) (lf 2072805)) (node (node (lf 1812127763) (lf 12080472116) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125460) (lf 122060220711062) (lf 3514795)) (node (node (lf 10330573015638421454856) (lf 126458065109076) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 139101174472877) (lf 6376054863) (lf 3162443)) (node (lf 18144022470673) (lf 8412670172895966150788) (lf 128108608430249) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 1597603) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 62127843385361) (lf 2039929)) (node (node (lf 46732801187861) (lf 138550679928886) (lf 46732801187861) (lf 46732801187861)) (lf 12282405033) (lf 66526426767385) (lf 3522841)) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (lf 4228309023) (lf 123710025113761) (lf 3539287)) (node (lf 106113677910169) (lf 127008023044231) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 7379454317793767399556) (lf 16107044899) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16040468655) (lf 132506252353681) (lf 1007679)) (node (node (lf 47830433718291) (lf 14227767363) (lf 47830433718291) (lf 47830433718291)) (lf 16711491737) (lf 136903761928345) (lf 3309863)) (node (node (lf 51131384569869) (lf 16912449643) (lf 51131384569869) (lf 51131384569869)) (lf 4362592317) (lf 13134568226422340206628) (lf 3359079)) (node (lf 303139) (lf 114912455614601) (lf 7449927759) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1053962173398220994) (lf 974899)) (node (node (lf 927837191354310790) (lf 16644374648) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751733905) (lf 103367511432038939215151174) (lf 8120967233)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977629) (lf 68725718556749) (lf 3350935)) (node (lf 86441664369572064459407374) (lf 55531042054213) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 7449747535) (lf 1876149)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 66526426882133) (lf 3326217)) (node (node (lf 88520954929289) (lf 136353669906516) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 123710025195735) (lf 3342667)) (node (lf 18143888220177) (lf 56630687899719) (lf 136905372803273) (lf 105562780467216))) (node (node (node (lf 40133852209157) (lf 14228414548) (lf 40133852209157) (lf 40133852209157)) (lf 8707709976289488437388) (lf 132506252353743) (lf 2040025)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (lf 16711688375) (lf 136904298930391) (lf 3375389)) (node (node (lf 120407194820755) (lf 15301697636) (lf 120407194820755) (lf 120407194820755)) (lf 106115691372719) (lf 123709958062240) (lf 3318163)) (node (lf 123708011454623) (lf 1646665) (lf 139104396091621) (lf 10939990040))) (node (node (node (lf 9887797121270329483268) (lf 16912449571) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226767) (lf 5704933395) (lf 1024121)) (node (node (lf 30238247673863) (lf 15033172035) (lf 30238247673863) (lf 30238247673863)) (lf 1116998272785121432) (lf 1794139) (lf 3260715)) (node (node (lf 85837127663780156267462668) (lf 138555109113976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12953575601) (lf 1062977070777794724) (lf 3178861)) (node (lf 1351843) (lf 7969930299079227113608) (lf 132507192058063) (lf 136349643374616)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 6241755205) (lf 811091)) (node (node (lf 82209907356971112272592904) (lf 12080144436) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3691421747) (lf 103367511432038939215052822) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 13422649416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570810909) (lf 1826911) (lf 3547567)) (node (lf 105014032031895) (lf 55531042021381) (lf 66527500738633) (lf 3539325))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 16040730831) (lf 8121147479)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503578646) (lf 48934106505241) (lf 3391763)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 123710025097375) (lf 3424597)) (node (lf 53328528744465) (lf 56630687883271) (lf 9150666052579048063144) (lf 116557896908816))) (node (node (node (lf 110512261111943) (lf 15033720928) (lf 110512261111943) (lf 110512261111943)) (lf 7449485359) (lf 132505178579145) (lf 8389615677)) (node (node (lf 117108525670533) (lf 126456722931776) (lf 117108525670533) (lf 117108525670533)) (lf 12953493657) (lf 123709622493385) (lf 3522845)) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642808479) (lf 6913040483) (lf 3539297)) (node (lf 106113677893777) (lf 57729259970569) (lf 139104396091565) (lf 105563317338136))) (node (node (node (lf 95118293049477) (lf 12886278208) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 51133264076883) (lf 991345)) (node (node (lf 47832446984211) (lf 15435874371) (lf 47832446984211) (lf 47832446984211)) (lf 8254890043) (lf 6376087635) (lf 3375413)) (node (lf 720662262378037388) (lf 12953460897) (lf 108203214782563847118798886) (lf 3482023)) (node (lf 55528894275589) (lf 8560262142083443753096) (lf 1076488969238724782) (lf 10940022812))))) (node (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 1085498367919587536)) (node (node (lf 43432789811215) (lf 14362673238) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607919) (lf 12544182333624451366932) (lf 794689)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 53332555817045) (lf 3359031)) (node (lf 1302559) (lf 680003) (lf 130857454854310) (lf 3252619))) (node (node (node (lf 10000343173) (lf 116558836432926) (lf 10000343173) (lf 10000343173)) (lf 11342749833) (lf 14027432133) (lf 2040037)) (node (node (lf 7674638256168252850312) (lf 123157382692916) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 999917878962077846) (lf 3326211)) (node (node (lf 10330320810210796666888) (lf 117661971955796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557138589) (lf 6510338127) (lf 3408201)) (node (lf 8191210140627843072142) (lf 8412670172896167502018) (lf 132506789404841) (lf 3539327))) (node (node (node (lf 11208417415) (lf 548899) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 1712209) (lf 7986798679)) (node (node (lf 46732801155093) (lf 12214689846) (lf 46732801155093) (lf 46732801155093)) (lf 12282290327) (lf 66526426865689) (lf 3408153)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341815) (lf 6510338081) (lf 3408215)) (node (lf 106113677910173) (lf 118210990497927) (lf 1007723) (lf 15771762704))) (node (node (node (lf 110512261243017) (lf 1925155) (lf 110512261243017) (lf 110512261243017)) (lf 7449468943) (lf 132506252353737) (lf 16980484285)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 136904298930377) (lf 3309861)) (node (node (lf 51129505521691) (lf 16108052592) (lf 51129505521691) (lf 51129505521691)) (lf 860289795624386718) (lf 57731139018789) (lf 3457381)) (node (lf 123708011454609) (lf 99135754527527676485861384) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 10846928735012479320070) (lf 1695939) (lf 1085498367650955440)) (node (node (lf 113811198828687) (lf 1376363) (lf 113811198828687) (lf 113811198828687)) (lf 106114751766673) (lf 1761367) (lf 8389533761)) (node (node (lf 118209782145171) (lf 16912449603) (lf 118209782145171) (lf 118209782145171)) (lf 33539064504349) (lf 68725987057749) (lf 3506487)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 62129454243941) (lf 3473785))) (node (node (node (lf 7231862348606289805445) (lf 10604077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 15906480269) (lf 2072789)) (node (node (lf 82814444134824463330082835) (lf 131953475846196) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387137825643986964) (lf 1777753) (lf 3547567)) (node (node (lf 10330573015638421438472) (lf 14227955796) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 139101174472861) (lf 52232641437727) (lf 3244363)) (node (lf 18144022437905) (lf 1630279) (lf 132506789388489) (lf 10939924496))) (node (node (node (lf 13745036271623) (lf 13422362659) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 101553901350691461298487312) (lf 8121147497)) (node (node (lf 46732801122309) (lf 12885450816) (lf 46732801122309) (lf 46732801122309)) (lf 12282405017) (lf 123709622509781) (lf 3244315)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 4228243487) (lf 123709622460577) (lf 3178845)) (node (lf 123705863954585) (lf 7896134315035445444742) (lf 68727060930661) (lf 85772107743256))) (node (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 8855378520966094717072) (lf 909375)) (node (node (lf 17044108140551) (lf 14228676692) (lf 17044108140551) (lf 17044108140551)) (lf 864791196094234776) (lf 9150593986187843240088) (lf 3162411)) (node (node (lf 85835946946058649289785356) (lf 16913358972) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4362592289) (lf 13134550210374361710628) (lf 3408231)) (node (lf 319523) (lf 114912455598217) (lf 7449927727) (lf 10201423896)))) (node (node (node (node (lf 873787397950718084) (lf 10940039198) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1679437) (lf 1007715)) (node (node (lf 1187857) (lf 16912810108) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 103366625961301253300994070) (lf 14167657960940944228416)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311925) (lf 51132995575837) (lf 3408193)) (node (lf 88521357615255) (lf 46734143692805) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 2617434119) (lf 1376291) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 6375989319) (lf 1745077)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 34638307581975) (lf 48934106603545) (lf 3178765)) (node (node (lf 10805780631) (lf 138552693194836) (lf 10805780631) (lf 10805780631)) (lf 35738356244535) (lf 123710025195679) (lf 3293521)) (node (lf 35736342732825) (lf 47833655336967) (lf 136905372803241) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 123709085573265) (lf 1024123)) (node (node (lf 117108525670547) (lf 117660629778496) (lf 117108525670547) (lf 117108525670547)) (lf 12282306713) (lf 123709622509721) (lf 3391773)) (node (node (lf 120409073901723) (lf 15772450916) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372703) (lf 123709957996704) (lf 3408225)) (node (lf 88521223381137) (lf 40136939708425) (lf 132507057823949) (lf 11275534360))) (node (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 6107619411) (lf 1024113)) (node (node (lf 47830433718279) (lf 15033983072) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 6376104027) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 12953559217) (lf 1892455) (lf 3342701)) (node (lf 1368227) (lf 8560226109437932765320) (lf 132507192058031) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 105563719991326) (lf 2483101701) (lf 2483101701)) (lf 11879653543) (lf 7315497029) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 13087703092) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 103367511432038389123694614) (lf 3227907)) (node (node (lf 7896026205551489900678) (lf 15772221512) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 95509714830349899919622172) (lf 53332690034775) (lf 3178821)) (node (lf 105014032031887) (lf 97926681079912863791333380) (lf 66528037642313) (lf 3359103))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 14966972615) (lf 8121147447)) (node (node (lf 29139004497941) (lf 117659958689846) (lf 29139004497941) (lf 29139004497941)) (lf 11437512780695877238806) (lf 66526426882073) (lf 3490067)) (node (node (lf 32437673631771) (lf 131955757547606) (lf 32437673631771) (lf 32437673631771)) (lf 4362592311) (lf 122610245099679) (lf 3473749)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 9150666052578913616040) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 15301640227) (lf 92918464454789) (lf 92918464454789)) (lf 4228243495) (lf 114912724066449) (lf 8389501021)) (node (node (lf 6641530511650192507012) (lf 12885778496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688373) (lf 136904298930389) (lf 3408159)) (node (node (lf 981886983952629915) (lf 131956831289446) (lf 981886983952629915) (lf 981886983952629915)) (lf 864796144299327662) (lf 106993846205060452603936802) (lf 3228003)) (node (lf 123705863938193) (lf 99135754527527676485877828) (lf 132507057627309) (lf 10201096216))) (node (node (node (lf 918828891648401540) (lf 1376323) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622097) (lf 51132995625029) (lf 991329)) (node (node (lf 47830836371463) (lf 15436636262) (lf 47830836371463) (lf 47830836371463)) (lf 4228341787) (lf 6376087579) (lf 3391797)) (node (lf 846764701413228692) (lf 869299194305052832) (lf 108203214755541699262988326) (lf 3359091)) (node (lf 10773132750418740527108) (lf 630851) (lf 1974385) (lf 11275567132))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda4bbc4710931 0x1e643b249798b5a 0x127430984968ecb 0x1b143588745092f) (w 0x10b403f449d825a 0x25f606382ac92f7 0x1e843a2497f853a 0x1c1e3d087069303)) (q (w 0xa7409482bd0d8a 0x8024c2c0c71307 0xc34c869b0dca 0x3e425b8128930f) (w 0x5e4059815a9313 0x262e4c086c482f3 0x188424c498d8932 0xa7415e498f8c2a))) (q (q (w 0x12124c9c1011323 0x1e7a4cac4710966 0x40424d479f8f42 0x11c432584b3132f) (w 0x14e41e084a69333 0x267605f82ac9337 0x267e47282ed10f9 0x2686315863112e9)) (q (w 0x254447381d51069 0xb8416e887c9347 0xd4c1ac8242934b 0x26a62ae857a934f) (w 0x13b627684eb122d 0x13b44a784e91245 0x1f8c27387e889db 0x1b5a276c4ed0fea)))) (q (q (q (w 0xbb443c46d78f32 0x1e8439c49ab9162 0x75447247458e8a 0x1b624d6c94f1066) (w 0x1c5a4d7c7010f1a 0xbac4cf49b18f32 0x26cc17388949367 0x734415499f933e)) (q (w 0x119c2a849b383ca 0x26de3a28486936b 0x26e623884b5092a 0x1ac6358877f0c45) (w 0xb9617082e51129 0x24e2380c78d0e01 0x24523bfc91709b6 0x1dfe3bf84d709d2))) (q (q (w 0x26ee3b8877d0e91 0xaec4dec7070df9 0x270630e856e937f 0x236a39dc7990e75) (w 0x16ce43e88d30b66 0x270e43e82d71169 0x270c16982e710f5 0x271616887dc9387)) (q (w 0x271e4e187db0fae 0x27260bb89af0561 0x1bfa3acc75b0eb1 0x51a4d8c3711362) (w 0x12aa180c5010602 0xba43fa4501878a 0x272e4cf87d70fba 0x1b6439ec78d0e79))))) (q (q (q (q (w 0x12a2244c1770912 0xb6c3ee49cd8a76 0x23624e7c9a50fae 0x26aa4e8c8d309d2) (w 0x18f44dc42e585ca 0x26e62c889449357 0x274e27f84fb0a91 0xaea4eac28b0485)) (q (w 0x1232130c26504c2 0x70c0d042658742 0x2766233855a93af 0x22ca4edc29d055d) (w 0x277e31589dd8c4a 0x1b6a4f0c5d50cd1 0x18bc49a46ad8d5a 0x21e24f1c6250db7))) (q (q (w 0x26964d2889b05ce 0x2796318862f1145 0x101c37b87550e65 0x1aa437c49e7846a) (w 0x26fc4ed46f9846a 0x1bfc3cc878a937f 0xa7431f89be93d3 0x27ae30f856e937f)) (q (w 0xfea4f6c1c31031 0x1bfa4f7c3f9084e 0x243400b49f18f32 0xbb4465490d90e6) (w 0x176c33449f385ae 0x27de3ad870293eb 0x121c15789f98e82 0x1cfa4fec29d13f7)))) (q (q (q (w 0x121c4ffc7670efa 0x1a1c4e54a018ade 0x1d063ad87409407 0x281645381e51135) (w 0x281e49481e511a9 0x7660ed81d911b1 0x70e0ed81c31055 0x1e2a504c5cd0cd1)) (q (w 0x1e843b64a0b8e76 0x1c0c356816e8edb 0x1e86342897082df 0x8d2506c621090d) (w 0x11042fe46f78dee 0x28462158606941f 0x183a0a7c14f0a09 0xa343084a13852e))) (q (q (w 0x1aac3844a158bba 0x276c14e86ff057a 0x208c00b46ab8c7e 0x144c0bb4817902e) (w 0x285e380879a9047 0x221a031c0630275 0x1abc3a64a1985da 0xab250dc711093e)) (q (w 0x1e343854a1d8c42 0x1e363c3869e8e17 0x1cba50fc0030de6 0x1e3620380030f1a) (w 0x1252510c7870e5d 0x1412511c6430a4a 0xa7415d4a25829a 0x90a514c645144f)))))) (q (q (q (q (q (w 0xd7a515c3250662 0xd7e0d381a1060e 0x15aa353c6a90d4d 0x1d6c3a546a98c3a) (w 0x28a2516c70f0e97 0x3342424a29867e 0xe544694a2f8a22 0xba443d4a3191b6)) (q (w 0x28d632584949467 0xdfa51bc2e9110d 0x11c451a4a398616 0x183c1258606946b) (w 0x28f651684969477 0x179a4c9c64b1325 0xafa51dc6071476 0x1d6c3954a2d945a))) (q (q (w 0x1b3635786cc8e57 0x200251fc3950905 0x1cf43cd4a418182 0x1a8434f80028f37) (w 0x1a86363812e8d3f 0x9ae137826b06fd 0x182430784290bcd 0x22841ca88a884df)) (q (w 0x291607381289487 0x291e46183951175 0x90a388c6af0e21 0x31c4ed4a49842a) (w 0x1abe35787049497 0x1c161ce83971231 0x21e250fca1f0469 0x1bcc11a4a4d85d2)))) (q (q (q (w 0x293e30f82ba8de7 0x101a528c1a9025d 0x134097472f8e5e 0x1bfc3cc86c694a7) (w 0x29563b287268dff 0x261252bc0c7055d 0x296632280f1069a 0x1b24394c77d0e51)) (q (w 0x29060638a4094b7 0x296252eca5b025d 0x15c3d84a5f8366 0x298e39d86c694c3) (w 0x1a6634d86990005 0x1a6e47382e9112d 0x19e43128a658d0e 0x29a64c086fc94cf))) (q (q (w 0x3e44c4898b0935 0x126a535c4710c96 0x298c0944a2d945a 0x7c452b4a6d890a) (w 0x85c43e4a6f83da 0xb0430a82b894e3 0xb0634388d48573 0x126a30ac679112d)) (q (w 0x30c0974a738c42 0x1b2c4fb82ac94eb 0x1f603e818493ef 0x5fa538ca711169) (w 0x192c5164a77829a 0x29e61388092945b 0xab253dc4e71111 0x10a43044a7d937a))))) (q (q (q (q (w 0x9c404a4a7f8c1e 0x29ae25b8a6a9503 0x2a0e2bd86170ce5 0x12f41da8531092d) (w 0x126c30e857a950b 0x2a2628c8484950f 0x2a2e09f814113cd 0xfd41fc84670b79)) (q (w 0x8ec1b14a8d89a6 0x14e42524363846e 0x2a4629a84a4951f 0x152e256854b0955) (w 0x2a4e4bb87450909 0xc86190832b0485 0x279a54aca31090d 0x126a54bc5ed0bde))) (q (q (w 0xed425989950e8a 0x156a4cac4710c8e 0x1e6c3324a9988b6 0x27fe4ff856a8f37) (w 0x15623b8c77d0ee1 0x14e42ac4a9b8a76 0x14d42aa4a9d88aa 0x2160428a8a953f)) (q (w 0x1d9a545c61b0ce5 0xebc2c547678efa 0x26043c44aa18412 0x2a960a583089547) (w 0x1212553c4cf0951 0x19d449b4a0b9416 0x2aae020858a9553 0x156a226c44d07cd)))) (q (q (q (w 0x119c3074aad8852 0x1a9c0014aaf8b5e 0x2ac622a860e8d4f 0x1c6a559c55d0af9) (w 0x16941fd471b8e3a 0x12f44914ab588ce 0x47c006811a956f 0x47e25989768237)) (q (w 0x90a55cc3d7090d 0x2a2255dc32d0646 0x11c45494a89819a 0x2ad61e48ab49527) (w 0xe7c2038a210e41 0x24941ca895c8e43 0x25ee015897a9443 0x29e2540c0431501))) (q (q (w 0x172c2fe4a798086 0xf4e1c683d28bfb 0xf3a1e8c38d07a1 0xe2c1d343cf871a) (w 0xeb61c583ac874f 0xeaa1d4c38b0751 0x134c4cd43ab8716 0x8760fb821c9337)) (q (w 0x17922fdc5cb0bf5 0x17242f345e58b92 0x81e0fa82068bcf 0x283a102c1f50409) (w 0x17042e94a0f8b96 0x83e0f7820e8ba7 0xe7a108c1ef0421 0xe141df439f8706))))))) (q (q (q (q (q (q (w 0x7fe0f681fe877f 0x157a2f9c5c30be5 0x7b4100455f8b8a 0x2a160798a848403) (w 0x2a5a541c6411505 0x7b44c345c38b86 0x1a963528002930f 0xa34ec69d0005)) (q (w 0x1af405740038d46 0x2be35f80ae8d47 0x8d235ec6ef0469 0x1bd411a46bf8de2) (w 0x9a637d8268846b 0x101a377c72d080d 0x1ccc20346f18e62 0x101e39a84068deb))) (q (q (w 0x157a37dc75f0abd 0x1e04311455f8ec2 0x1cc63c286228e5b 0x1a8a311c7830c45) (w 0x1e6439646a38f32 0x9a63be82688e5b 0x1b82365c75b0d95 0x1d6c05746e18eb6)) (q (w 0x1b7638e86dc815f 0x1af235dc71d0d75 0x1e5437746bd8f2a 0x1a763cb869c8ddf) (w 0x1c8a35fc7970d7d 0x1e1c37d471d8f0e 0xe3bd80028df7 0x1bc211ac77b0469)))) (q (q (q (w 0x1d5439b46f18ef6 0x1a963aa86a48e47 0x1ba237ac7550de9 0x1c5436946e98e2a) (w 0x1ad638a86b48da7 0x5a207c40f002d 0x212400b438b8716 0x1cce48280168e2b)) (q (w 0x5a1c0c381002d 0x102c00b438d871a 0x104e20980168817 0x5a39ac881002d) (w 0x23ac00b473791f6 0x1d6e47780168eab 0x5a3afc8d1002d 0x242400b47619222))) (q (q (w 0x1df647980168ef7 0x5a3c0c8b9002d 0x1f8400b478391fe 0x1e1e47b80168f0b) (w 0x5a3cac89f002d 0x201c00b47978f72 0x5600a8414802f 0x10523ccc84d0829)) (q (w 0x4420a400b8016 0x105643587988023 0x1cca38ac1eb0e29 0x212c1c0473390d2) (w 0x157e0f9855e8703 0x1cd237dc1f30df5 0x218439b47359072 0x1d5642887548e6f))))) (q (q (q (q (w 0x1d7a3adc8550eb5 0x21dc3b0475f908a 0x1dee437877a8ec3 0x1e023bec8590ef9) (w 0x21943c147819082 0x1e163ea87848f07 0x1e523c3c85d0f0d 0x1ebc3cb4795907a)) (q (w 0x5e3fe80168f2f 0x1e6618a83171029 0x1ebe150829f143d 0x2c00880151219) (w 0x85c2c547b992d6 0x201e38882bc8fc3 0x21262eb84610c0d 0xab2426c34d1325))) (q (q (w 0x16e41fd486593d2 0x12ec489486988ce 0xedc34f486b896a 0x220624c849708f2) (w 0x227e297852b0de9 0x22e645785991151 0x234646185991191 0x23ae416859d1049)) (q (w 0x23be2cc859f1231 0x23ce461859d1175 0x23de495859d1225 0x23ee31e84b512ed) (w 0x23fe49585991265 0x22a2482c4550aa1 0x2492484c8a10b3a 0x1222488c95d0b3a)))) (q (q (q (w 0x64a038c39d00e2 0x64c043818f010a 0xa7453e8992810b 0x130449a4087867a) (w 0x11d4239878c8327 0x2a5e060848a943f 0x122a52eca5d07cd 0x2afe0978abd94c6)) (q (w 0xab2560c5110182 0x2b0e4f8873b141a 0xa1614782850485 0x2892562c0eb0d3d) (w 0x7443e14ac78a7e 0xc3614ac9905a 0xa9415e4105820a 0x2912565c0eb0d87))) (q (q (w 0x3a40944a458352 0x184c15e4acd8172 0x1cec38384850c42 0x3c409486c70d8a) (w 0x2b4631082bc959f 0x1ee2360c0030d81 0x15ea569c5410a7e 0x25842ae85eb0c82)) (q (w 0x1d7a56ac3af078a 0x2b5e0058011002a 0x15ea56cc0770151 0x217a2f5c55d0bd6) (w 0x7ce0f681f30ada 0xaf2562c0f51589 0x173c2b54adb81e2 0xe0c1c488f9121e)))))) (q (q (q (q (q (w 0xe1c1c184828b9f 0x1bbc3ba85d295bb 0x269c1bf47758b82 0xf142524adf8bba) (w 0x34636080d095c3 0x1e3a360c0390afd 0x1574328856d0ece 0xe6c50f4ae38c76)) (q (w 0x2b9656e84850916 0x1e4a360c0370d81 0x19440968ae78d9a 0x2bae2ae856a95d3) (w 0x19a2576c5dd134d 0x108c2b54adf95be 0x2bc623583f695df 0x1cda579c21b0591))) (q (q (w 0x1cde00580150022 0x2aca57ac4d10a01 0xa6c56f4ab38c76 0x214448f87bb104a) (w 0x12b256fc9251242 0x2b5a57bc2c90096 0x17142b54ad791c2 0x541c64af98b82)) (q (w 0x1e42ee825495f7 0xdfc576861095fb 0x17dc10d858695db 0x1b2439483e695ff) (w 0xa6c0e8837e8d93 0x11ac0e88aec9603 0x1344570446b8536 0x2bb61e283fa95c3)))) (q (q (q (w 0x17a43394b038b4a 0x1c443b94b058c36 0x149c290872e8ee7 0x1c3c36581268a43) (w 0x2b3e0608ace960f 0xa1e14882870485 0x2c2607383af0959 0x2bea585c7650ad5)) (q (w 0x1dea57dc3c1078e 0x2c364b380150022 0xfe21d1c3a307f9 0x872587c9ef075a) (w 0x8762c5858504e6 0x2c461fd802907e5 0xfd2589c3ad07e5 0x2240524b15807a))) (q (q (w 0x132449140a58512 0x7e411742898996 0xcec10582ba962f 0x83415f4b198c92) (w 0x1bcc3528ac51637 0x10cc2bd4b1d8dee 0xf7c4744435886a 0x122a58fc3850706)) (q (w 0x2c72590c39d018a 0x11442ac4b1d8c92 0x24a592c53d1647 0x6860d181a104ea) (w 0xd92593c4110a6e 0x224a1b0c361047e 0x147424a43658cfa 0x2cae33a88969653))))) (q (q (q (q (w 0x2aaa596c39507c5 0x175c308403f807e 0x2cbe06687fe9557 0x2cc644585991125) (w 0xe7a599c6130909 0x25da1cfc6990e3e 0xe5454b471f8c8e 0x2cd61da8496952f)) (q (w 0x15ea3bac2470ee9 0x2a4a4ddc4971376 0x15c2264b378c86 0x26043b68a86889b) (w 0x2ce62338610950f 0x2a5a4ffc9ff090d 0x11442a84a97898a 0x156259ec5391677))) (q (q (w 0x13f42424b3f88ce 0x3e424d44f789ee 0xf8402b87b689fb 0xe0c1c2844708da) (w 0x1ede383878887c3 0x45c5a0c2ed10fd 0xa741564b43830e 0x2d1e19f82bc968b)) (q (w 0x2fc5a286fd0e0e 0x42440287df062a 0x39c5a18821029a 0x23f432484a9016a) (w 0x140c26c84a5078a 0x23b2084c8b7053a 0x4a42628b438c52 0x23a415687030d96)))) (q (q (q (w 0xc5405f81b70212 0x1f7c08b814d100a 0x12a407388b7053a 0x12a405a8b410a06) (w 0x21fa084c5030caa 0x424467865585d2 0x2d26171887e8213 0x4260848b4b913a)) (q (w 0x4a2560c1b91581 0x6e428884c1157a 0x7942aa4b4d8182 0x2d4634388ce969f) (w 0x243a56ec50f15b9 0x1cec56ecadd0c4a 0x23a425e84fd0e8e 0x23c43258385070e))) (q (q (w 0x2d5605f812896a7 0x2d5e14e86570e59 0x2d0a5acc1bf0251 0x31c5a14b5396a6) (w 0x137c24388ec9687 0x2d0c09481a90aaa 0x2d4c47a8b49113a 0x1d343a386cd0e76)) (q (w 0xe1447484bd09fa 0x192c2818383070e 0x15525a1c8f101f2 0x2d4e2738b498352) (w 0x2d6e28184e70aa9 0x2274318868f121d 0x534410833d130a 0x12dc53580c1100a)))))))) (q (q (q (q (q (q (q (w 0x119c483862911da 0x2d4c07c864b070a 0x140c27385510a06 0x23b40608a6a96bb) (w 0x233c0f08629100a 0xe145a98b5b16ba 0x14442454b538a06 0x2b744764b5b8182)) (q (w 0x13f43a3873b0c52 0x2d0c5a988f50972 0x23c43258387070a 0x12e45a087de8973) (w 0x13f2084c8b70212 0x192c1c38385096e 0x2b764fc82ac8973 0x22725a1c2e710fd))) (q (q (w 0xb6c43f4b5385ba 0x26043c4865096bb 0x42433a890a96bf 0x119c269855096c3) (w 0x167448388e916c7 0x23c431688f90b32 0x26043c584b90ca2 0x31c24387390e76)) (q (w 0x18fc1c18387098e 0x2d9431788ec96cb 0x22742818b61121e 0x22dc5a187df16ba) (w 0x12325b0c1091216 0x23d206ec0dd074a 0x242c5b08b678cfe 0x16742b54b618212)))) (q (q (q (w 0xe0c2e685d511f2 0x11b42ab4b698712 0x2db634088ce96d7 0x242a5b7c46711d1) (w 0x233c0848b718d02 0xb8443f410996c2 0xe1c1c2899696c3 0x2dce04781a6932f)) (q (w 0x5725bac68b121d 0x15525bbc1db039e 0x2c1c04b798a76 0x2dee22a8381802a) (w 0xab2591c5391645 0x2d0c5b64b7d819a 0x2e06197866896ff 0x2dca5bdc46116f5))) (q (q (w 0x19d44874b738a7a 0x2c4a5c2c62f1707 0x134c2ed8b139622 0x2d9c5c3cb3908ce) (w 0x23a447e8297078a 0x16742c8890f120e 0x23c443f858d0b32 0x25fc25c86510cba)) (q (w 0x1abc4c086b10f16 0x121c3a187390e76 0x2e1447684c7018e 0xe241c1838711f2) (w 0xa745bf87df0c7e 0x2e265ae889d116e 0x9e42d888490029 0x7540d382f3011e))))) (q (q (q (q (w 0x57c05a89a70a76 0xcbc1968abb02c2 0x19d448789e1060a 0x2dfc32689031096) (w 0x2e2433f88f516ba 0x19f448341098212 0xaf2084c10902bf 0x1d1c388872d0cda)) (q (w 0x12fc27e80f90e9a 0xe1c1c2810911e2 0x2dfc3ef863f0712 0x2d7444e88b7053a) (w 0x9e61f08b6e8213 0x2db21f0c8070e99 0x9409d41098212 0x242a012c0d9030a))) (q (q (w 0x212608488078c4a 0x18a5aec6af0ed5 0x13544e640638396 0x273614e8ada8397) (w 0x2d6a5b7c7111325 0x16a44f74b5b8982 0x240c5bd49ef878a 0xba433d88ce96f7)) (q (w 0x21245bfc90f10fe 0x127a084c1091216 0x127e1c3838501f2 0x2084424c34d1399) (w 0x1c4424f88f10a76 0xa7431187310e96 0x195c3228389070e 0x7842ab449f8a3a)))) (q (q (q (w 0x129402484a89713 0x2dfe3128b7e9717 0x1c3a5c6c4c50fbd 0x13642554b8f8dc2) (w 0x7242aa4b91808e 0x189c01f8b0e9727 0x142d483c90c52 0xe1c0638486972b)) (q (w 0x29542e74b978706 0xe1447c859b07be 0x2e5c5a545cf8706 0x2e6625c87470e76) (w 0x15525cdc0570259 0x19545a84b9d8a06 0x2d465a188ce8cab 0x2e7e5bf867f1215))) (q (q (w 0x12e25b8cb7f16e1 0xe0c1c380c1136e 0x167431688f88973 0x13a44748b1f1743) (w 0x7942ab8555088e 0x26ac39f851d0e52 0xe0c1c38385090e 0x201425a84b90fbe)) (q (w 0x2e8c0668b529747 0x201425a84b90fbe 0x242c31788ed16da 0x2e7c47a88b716fe) (w 0x2d465b88b5096a7 0x16342218a1310fd 0x23e4281856b0022 0x9e44f089f50aae)))))) (q (q (q (q (q (w 0x7841c483831206 0x57c19786690b9a 0x1d943948681119e 0x12fc27e87470e92) (w 0xe145a98b510fbe 0x242c31f8109070e 0x2e7c47a88b716fe 0x14e421780109427)) (q (w 0x38c5b281850a06 0x18c444e862f11da 0x240c0f0832f0cd2 0x2d463ef8005001a) (w 0x576281853b02b9 0x23b43188b651139 0x2d44006815d0c5e 0x284c4788b6d0fbe))) (q (q (w 0x22dc0848b7f1216 0xaf20aecb9f11ea 0x19a20c7c18f171e 0x441828aad955a) (w 0x14ec29c8b7702c6 0x135c00689030a06 0x58c5a78b6c82c7 0x284c478815d09ae)) (q (w 0x23d45bf890b0212 0xa743964109973e 0x2c7c2cf890682bb 0x58e474844704f2) (w 0x2dfc0848b831215 0x784193817e8213 0x2dc44e8b6d04f3 0x201439d8487172e)))) (q (q (q (w 0x23b427e84b90e8e 0xe1426984dd11e2 0x18fc0848383070e 0x2012193c4af116e) (w 0x2dc060889d04f2 0xe0c1c38487172e 0xa5c308427991da 0x167c483887f16d2)) (q (w 0x58e0b186510b1a 0x1cec39487670f16 0x58a25cc8e90e7e 0x26043b287290f12) (w 0x23c427e87470e92 0xe1425c8279099e 0x12bc31f8109070e 0x233c19388e9116e))) (q (q (w 0x155a0b1cb830d02 0x208428e8447039e 0x1cac4cc8a35163e 0x19443c487911302) (w 0x23c4257863f070a 0x23b427488e909ae 0x22dc0b187df09c2 0x23e43168b74864f)) (q (w 0x2d0c46783270b3a 0x58c3ef84e911d2 0xc9e34588ce82c7 0x2dea25cc2db119d) (w 0x9e45b649998022 0x11ec084878b0e76 0x131c31b88ec84f3 0x2082509cb610fbe))))) (q (q (q (q (w 0x13f44cb87df039e 0x2d7c4cbc387070a 0x21fc43483c711e2 0x18fc55a88fd0b22) (w 0xf4c21f8550956b 0x2d4614b8b6c9687 0x17342c18b170ae1 0xe241c18b390c1e)) (q (w 0x2d445a185b908ce 0x1d942478ab510d2 0x119c2ad89970e8e 0x19422b8c87f0c7e) (w 0xbdc1214ab58c7e 0x1b9414682830d7a 0x17a413181ff0c16 0x15ec2bf85cd048e))) (q (q (w 0x1d943b6856f0ad6 0x16e455a878b0f12 0x2c0c47e859110fe 0x212c1c2857111e2) (w 0x448088471206 0xa9c31f83890706 0x2d4430842f788ce 0x119c31b83ad0856)) (q (w 0x284c17b83f10052 0x22dc0b1863511f2 0x3e424e402990fe 0x147447e83c511e2) (w 0x9e432885510b22 0x19c3ef863711da 0x16e41fe83f3009a 0x156c0d4802910fe)))) (q (q (q (w 0x22dc31f838508ce 0x284c31a88f902c6 0x1f7c0f283268053 0x1ddc22785d300ae) (w 0x100c37386e90e46 0x156c0ff854507fe 0x2c7c1f18247088e 0x1d94395856f0ad6)) (q (w 0x167455a878b0f22 0x23e4509802911d2 0xe0c00083850c6a 0xa9c0b188b70712) (w 0x441c040018bfe 0x115448189988053 0xa6481802883ff 0x12e2123c4b50ca1))) (q (q (w 0x4483887f0d26 0x9e629a85048003 0x2c0c47889970ab5 0x164443f88fd00ce) (w 0x18fc316846711f2 0xeb217bcba111d2 0xf1401383f313ea 0x13f447e88f11606)) (q (w 0xbdc47c87df0b22 0x19f4483862d08ce 0x19744878ba111d2 0xab4328830b0b1a) (w 0x1abc4c086b10f16 0x121c3a187390e76 0xe0c1c38385016e 0x227414e863f0712))))))) (q (q (q (q (q (q (w 0x6a454c432791da 0x1841f9812f075a 0x23c458183c5009a 0x1b3417b87df09fa) (w 0xe1c1c284870e86 0x1634476863f0706 0x23e443f859111fa 0x2e8447484670c5a)) (q (w 0x20140ed817e85ef 0xe0606380cd0fbe 0x26043c582f70ca1 0xe0424387390e76) (w 0x18fc0848383070e 0x419388ed113a 0x121a17bc8b702c6 0xe0c1c3832795ba))) (q (q (w 0x20141978b6c8703 0xbdc1858381019a 0x444e88b7053a 0x11842ad400191da) (w 0x60008b8285ef 0xe0629a85390051 0x65c2800102bd 0x57e0808a1b1099)) (q (w 0xa2084c1090a09 0x23a40b181091676 0x45c288ed0986 0x23b425a88f10702) (w 0x233a1f8c001170a 0x116c340855b03ca 0x1f7c26188e907e2 0x45c288ed098e)))) (q (q (q (w 0x58e403800182c6 0x1544487849f116d 0x242c5a087df02c6 0x44858b4b0002) (w 0xfc614e8b4682c7 0x20821ffc6570d61 0xe1c1c2853702be 0x3c4583415f8a3a)) (q (w 0xb8c0af889c8807 0x4241c088f10c96 0x21fc45b80011216 0x23b45c685ce8213) (w 0x18a4312862705da 0x114448388e902bf 0x242c084802903fe 0x21fc0b184470002))) (q (q (w 0x21fc0af89068053 0x23a422380011216 0x58c014846108b6 0x13545cc88f08053) (w 0x23b427587df116e 0x242c01484af09be 0xc5c15540018002 0x8745c8858a8053)) (q (w 0x23d2084c5a9078a 0x2a20afc0010caa 0x58e232807b80f6 0x57c485800116cd) (w 0x57e1e884a48003 0xc220ffc46707f9 0x12cc49b438182a6 0x25d2227c9251286))))) (q (q (q (q (w 0x12764b888e50d1e 0x127e45a80f91395 0xfcc588842b0759 0x13ae06389888973) (w 0x1d6a2b8c98f057d 0x24c4008800b002a 0x174e13685fa8b9f 0x1822140c28113a9)) (q (w 0x19a451585f70506 0x110402083d28c17 0x279a1e9c3f307fa 0x83a32ac3470696) (w 0x15ee2bd857f04c6 0x15fe05e80cf0d4d 0x2c00880150f09 0x116c008465d8fe2))) (q (q (w 0x263c15e46e988a2 0x1c1c07c864b0e47 0xc0c12147779302 0x259c0058b0c8fbf) (w 0x201e0d58b54900b 0x126a3d7c7af0559 0x1c444c082bf0076 0x208608187930f12)) (q (w 0x20da219c433077d 0x7c4014484785c6 0xbb441b402983da 0x227657386509097) (w 0x19d443848b78252 0x23c6340884291d3 0x21c247ccae7025d 0x5438a48fd8d02)))) (q (q (q (w 0x20da38ac00b0022 0x2406340884305b6 0x211e480884710e1 0x7bc480c0f9057d) (w 0x6d4097490383e2 0x26661738836932f 0x11041e749d59086 0xa441d43cf8b0e)) (q (w 0xb4441b4029908e 0x20dc17488e89427 0x13740f0855a9437 0x286c4214ae788ce) (w 0x20da014c9f10052 0x2c364388a1b85b2 0x284e50988430d16 0x7bc5098901107d))) (q (q (w 0x2406014870903e2 0x211c41d8a291085 0x7bc0148709107e 0xa648087d31332) (w 0x1f4c01482d7106d 0x26f448140299202 0x211c41d81ed1496 0x266650d883e9203)) (q (w 0x284e43a862d10bd 0x240c41f82d111e1 0x289a481c8370e0e 0xb5c421883f06da) (w 0x211c41d81ef05ce 0x1e4c35782ab06db 0x20ec0f681f1048e 0x13a44ec4a1b908e)))))) (q (q (q (q (q (w 0x19c27481fe962f 0xe3c509859d109e 0x182a509c58d090e 0x1674431885f0baa) (w 0x76c58b884f0b2e 0x216c50980cd0ff6 0x210c349869510da 0x20dc50d858d05ce)) (q (w 0xa443a886703d6 0x211c41d8707096a 0x7ae48187d308e2 0x1a5621782530bc9) (w 0x27520f5c1eb10e1 0x1bf453787d30d02 0x21c4423883b03d6 0x1f4c1b6883683d7))) (q (q (w 0x7b40f88a6f0556 0x1c4435788471076 0x1f4a0f5c1eb0e86 0x26640f589011096) (w 0x18bc42941eb83d6 0xa443a81eb0557 0x7ae1d78a228053 0x156a1b6c0670275)) (q (w 0x1964396443b8876 0x240626e855a9097 0x19fc438490388ce 0x18f4586883e9333) (w 0x28a2014c0290c96 0x29bc41f86fd0e0e 0x7bc17687d305b2 0x7be41b88471076)))) (q (q (q (w 0x7be0f7862910a5 0x20dc0f782e91085 0x275441fc8fd03df 0x1c56433871490a7) (w 0x21c2433c1ef1331 0x23f643681ef0cfa 0x1824308843d0bf9 0x7bc31c88709333)) (q (w 0x20fe41f884293ab 0xaaa509c86710b5 0x286e423883b14de 0xf144818297170d) (w 0x16444278863106e 0x173442f81f30b3a 0x210c0f08b810c5a 0x19fc340886d10b6))) (q (q (w 0x21c401488570cfa 0x1abc50d41f383de 0x214c3e981f30ed6 0x176c230861083e7) (w 0xaae26382aa9087 0x214c3e981ef10e2 0x156c0268a509447 0x218c26984671606)) (q (w 0x217c2ce8591109e 0x1b2c01488570c5a 0x1944433885b0e06 0x7c415789f10f16) (w 0x288c33e886d03da 0x7cc3fd80bf0c72 0x211c41d88530fa6 0x15520f6c1ef10e2))))) (q (q (q (q (w 0xa442b8a1309ae 0x7c40f2883e83e3 0x286c3e941f19426 0xaac32841f383e2) (w 0x7cc155c9f10f16 0x21c40f887d313aa 0x7c60f6858d03de 0x7bc43882ab1435)) (q (w 0x20da0f9c1ed0b1a 0x7cc31d88630b4e 0x23f40f681ef10e2 0x7ce19789f483db) (w 0x11842ad81e511e1 0x135c29c85350e2a 0x7b43e9886710b6 0x215c43a88fd03e2))) (q (q (w 0xa60f788710052 0xa601481ef11d1 0x157a0f6c3890df5 0x164455941ef8712) (w 0x91e31e824683e3 0x17aa155c4d913dd 0x130456043898b1e 0x17ae2c88ae28abf)) (q (w 0x2cf227ec64b09f9 0x191c54346fb89a6 0x1f4e32588208e2b 0x15c2038c0cb00e1) (w 0x169c30545718c96 0x1ac002806c8c17 0x38400380e480d7 0x386320838880db)))) (q (q (q (w 0x3961fc802d161d 0xe26283850d080d 0x19a4283c6950309 0x2086561878a8ff7) (w 0x219432848378ca2 0x20fe0fe82ae9077 0x18421cfc029073d 0x19a2149c5dd0526)) (q (w 0x26042b848478856 0x2d742b745718e0e 0x119c278484f855e 0x25da429c5550aae) (w 0x265242bc1291316 0x293c2be485b81f2 0x258212cc25d04b2 0x4aa12ec63d0c8e))) (q (q (w 0x19d44b9457d81f2 0x1cda431c67d10bf 0x13742a8473792ae 0x3b424c486588ce) (w 0x21b63db82bc90cf 0x125407683bb0f19 0x126a3c6c0290e3e 0x15aa438c647076a)) (q (w 0xe4e30e83930ba2 0x174647d8aa3048d 0x248243ac67712e9 0x23a647789590b3a) (w 0x23be31e863f117d 0x23bc465864b1281 0x10ee21d855491df 0x1f7a478c4610aad))))))))) (q (q (q (q (q (q (q (q (w 0x5f40bf8275049e 0x2a42127c1a313ae 0x14ac24c4275878a 0x14b44f347df81e6) (w 0x25f247ec0290a52 0x115c005497d853e 0xa42e1498b88c6 0x1a6601486988b87)) (q (w 0x1a72001c0290005 0xa450f469d8052 0x1a9e01486a6932b 0x1a9234fc0290d3d) (w 0xa437b46a58052 0x21601480848def 0x1bca37cc0290df1 0xa435e46f38052))) (q (q (w 0x1afe01486be8d7b 0x220211ac0290469 0xa457248818052 0x416014810493ab) (w 0x3424ebc02913cd 0xa456240d18052 0x27be0148b1c93cf 0x1eba32ac0290ca9)) (q (w 0xa42bf47af8052 0x1a9437682108053 0x1eae03287aa8aff 0x284e32580f910ad) (w 0x286e34286871299 0x5400580110f0d 0x11743034a1f9296 0x1a9c2034a238bb6)))) (q (q (q (w 0x29460ee837e949f 0x29be23385d50c21 0x6660c181990309 0x2962543c4bb0929) (w 0x13144414aa38356 0x131449a4ab3910a 0x18e441d4ac1899a 0x2b8e05f880a958b)) (q (w 0x2c0e5628ae5818e 0x2c360f284d70ab5 0x2c7612982510309 0x25da524c1f71491) (w 0x92c1bf4b1f896e 0xec4543425184a2 0x7ba543c6390a5a 0x2cee1da83b70052))) (q (q (w 0x2d060d880f310ad 0x2d0e11b823f0665 0x86610c83cd0b15 0x2df21e6c2530101) (w 0x130c4934b47862a 0x293a435c86b122a 0x13942464b4b8722 0xfd206dc3a501b6)) (q (w 0x13961d2848d004e 0xa7432580f90579 0x2d4e33a896e96a3 0x4aa5aec2630421) (w 0x1b340954b5f818e 0x2d96365880696c3 0xba45b3c67d12d5 0x2da6448829712ce))))) (q (q (q (q (w 0x15c25b6c1e70ab5 0x7540d34b7181f2 0xafc31084fc96eb 0x124022835e96ef) (w 0x364069838c808b 0x1cba069c1d70276 0x13f209dc50b0a2e 0x1e4c38880f915a2)) (q (w 0x122a0ebc7891302 0x1a0447042a98552 0x25ba568cb6906bf 0x2386470867b0c4a) (w 0x25be568896b16d2 0x22420afcb8b02bd 0x12c1e84ad18b62 0x2da617488908097))) (q (q (w 0x2dee26280c71585 0x25aa470cb6911c1 0x252e4a588e10cfe 0xe54498862f16a5) (w 0x255a498c8e112d6 0x1cac1f3893115a2 0x163431c86510f22 0x25ac26684470c12)) (q (w 0x11b43e3805711c2 0x172c3068467123e 0x259c4a5896f0b92 0xe5456145c98fe2) (w 0x133c2a945cb818e 0x14b420347c78a76 0x20de06388368fe3 0x247e07680f70d4d)))) (q (q (q (w 0x2d9a498c30b0cd1 0x275a2e4c5c911c2 0xcc5bb450d8a1a 0x13c24a5c0f9006a) (w 0x255e2ab855508d2 0x1baa4b3c2ff0285 0x1bda4b7c2110d7e 0x61219cc3410672)) (q (w 0xd7c4b54ad180fe 0x11b4306435f91c2 0x224417385c891c3 0xe544e0435f86be) (w 0x1bc43a8851a8b93 0x13dc3a9851a8de3 0x260424d8495123e 0x121c20e83830f12))) (q (q (w 0x1e2c39d8471090a 0xfdc23384ee8ea3 0x14f456b44ef87f2 0x2246471885313ea) (w 0x1d443a784370ddd 0x121c20e84f70a36 0x1e2c39d8471090a 0x6bc4b380ae8ddf)) (q (w 0x16456582a5036a 0x101c36986b50d4e 0x10741ca839d1296 0x121c4c4857d09ee) (w 0x11c427e8437090a 0x18f407c8b1f096a 0x78442987fa815f 0x71c0f0882a8afb)))))) (q (q (q (q (q (w 0x841eb839e8da7 0x841eb87208e9f 0x13dc24d812b086e 0x1214243841d163e) (w 0x18c444b43d788e2 0x8d438947218cea 0x5ac159431f863e 0x15f6197857c8e27)) (q (w 0x247c1cf83b1080d 0x1d461c280f701da 0x252e18981fb0565 0x1934090872105e9) (w 0x224c552828692cf 0x225c197837f0cfa 0x20e428585090ffe 0x259c1ab81d5090a))) (q (q (w 0x3cc40c80f910f6 0x11c443c80c70ba2 0x1c84123878b0e76 0x11aa4b5c35f096a) (w 0x95c4498abb0b4a 0x25f40fd86f70cfa 0x6d40b587b10566 0x220c0638839111e)) (q (w 0x13ba235c35f072a 0x4bc02683650b4a 0x19d444b851b08d6 0x11ec4b5878d111a) (w 0x1e4c35786cd091e 0x121420e838f111e 0x260431e8495075e 0x259c07988190f12)))) (q (q (q (w 0x3dc07686a51112 0x247c3a983951106 0x21e40638487073a 0x91c3c5873b08e2) (w 0x48439085d1096a 0x11ba235c87f0c9a 0x156c21d8aad0baa 0x13c45c0832f012e)) (q (w 0xf543ff81c1112e 0xe7c28585090dc6 0x123c23d87510d3a 0x1074447887f0242) (w 0x7541b480f701da 0x222c44480f31032 0x18b43308896812f 0x4bc04b80230566))) (q (q (w 0x259c235874f1116 0x174424a80ed01ee 0x1e4c35786cd0c7a 0x107443f87891302) (w 0x21e40638485090e 0x1e2c39d8471096a 0x25e3268721048e 0xa842ae83ff0ddd)) (q (w 0x16435383bf036a 0x126c09588b7006a 0x1cbc35a891f0e3a 0x1b3431e852d080e) (w 0x10743c489810f26 0xe541ce84f7090a 0x1cec23880c7090e 0xd625a82470f16))))) (q (q (q (q (w 0x1c8443c888f10fe 0x10c1644059812e 0x5ac3ff81490e6a 0x840118a750566) (w 0x31c43f891f0032 0x206407c887b01ce 0x68c0d387f101e6 0x21ec40c81d506ae)) (q (w 0xf5c07380f901e6 0x147427b896700b2 0x1b3431e8889012e 0x1e244c087930d5e) (w 0x121c20e888f10fe 0x12d443c80c7090a 0x91c3c5873b08e2 0xfca00cc67f0e42))) (q (q (w 0x1842021c5a508ce 0x293a02cc5d50b5e 0x18a04bc3970762 0xbf4358406389d2) (w 0x142c28b8a4e8293 0x171435840cb8196 0x196435842fd8b8e 0xe541c880971676)) (q (w 0x239a05ec0bd08e2 0x24a1dfc6810cea 0x115423684610022 0x24e1af8557034e) (w 0x253423484e90ab5 0xffe3e489210fe6 0x1cba235c1db162d 0x10a27bc5150a12)))) (q (q (q (w 0x238c46988dd13a2 0xe7a284c8d90fba 0x171e2428487083a 0x25a35ac32f06fd) (w 0x2cfa04bc391076e 0x73c3fc46ef89d2 0x234c0ec86ee8e3b 0x7663ee880311b2)) (q (w 0x1bbe3f488530fe5 0x1b0a05dc0bb0195 0xd7c12140cb81fa 0x1b0e1af89a68487) (w 0x28aa137c35f04dd 0xd7c190472186be 0x1d3e1af8a3a8643 0x2a3a8c35f1575))) (q (q (w 0xd7c142400b86be 0x461af8010850b 0xa1a00ac35f0029 0xd7c57d428786be) (w 0xa061af82808f93 0x1ba2305c35f0c15 0xd7c4c546e986be 0x93e1af824e8fe3)) (q (w 0x5221afc35f1491 0x7543e841498546 0x1e52151c9b30fd2 0x76447149678016) (w 0x25ae1a588fc83b3 0x1e0205dc0bb090d 0x1d824c5c00b002a 0x1ba400589a7802a))))))) (q (q (q (q (q (q (w 0x1e0a4d9c45b08a2 0x270600580150022 0xfca00cc0190fad 0x1e2c1234a2b8b5a) (w 0x282c3284a3b8e76 0xa743e94a0b818e 0x1d163a288708fa7 0x292603385b903fd)) (q (w 0x1b4c40781d50ff1 0x5400889668da7 0x229c2be8a408ff3 0x1cd24b3c0b708f6) (w 0x1f6a55dc00b002a 0x206a565c899018e 0x15ea57dc7d1018e 0xb3400c457b8d82))) (q (q (w 0x444d342cf859e 0x13a41b649a78016 0xc3418986f686db 0x1fa406388a69677) (w 0x13a4033886896a7 0x2da62ea857496cf 0x29225bbc3b70935 0x15742b74a4989d2)) (q (w 0x1fcc06388ae8adf 0x1f3c06687d896ff 0x40c5bb4b839482 0x70c38e880e96ef) (w 0x1c762dc8b388387 0x22d24f6c9ed0ffd 0xa341214b8585b6 0x16e41178b8d8506)))) (q (q (q (w 0x2bc07c83d6971f 0x2362057c4b50c7a 0x78440f4b9185ce 0x75440e4b978392) (w 0x2e7e16888e69733 0x18f407981ab116d 0x7940ed88029743 0x2e9617388d29747)) (q (w 0xd6e1ae835b0485 0x226a167c2cf1709 0xb3e167889905a2 0x16b41ce878d11b9) (w 0x16ce46984710b66 0x183a3c6c0f90ba1 0x2ea5c2c4670b72 0x12d423883b1012e))) (q (q (w 0xb4446c40978a16 0x2aee0088aba8177 0x293a1a8c3510485 0x269400c4ba7873a) (w 0x2e665cc88c09753 0x1b3439d8981015d 0x1e2c3c487910e22 0x238a123c2470f26)) (q (w 0x18b44b34bab8cfa 0x18c447349678fb2 0x259c1234bad85b6 0x2eb444d87d91166) (w 0x19d416782b50002 0x2ea4326848f0a3a 0xb6c5d442478cfe 0xb3e3c682ce975b))))) (q (q (q (q (w 0x91c5d48bad0fba 0x2eb416787d8975b 0x22ca123cba9048e 0xd541a842cf8cea) (w 0x2ea633f88a686a3 0xf8a123c9a5048d 0x2eb61cb8487003a 0xf5a5a5c3971695)) (q (w 0x2eb25d7c487072a 0x1e44395878b0e76 0x2ec60f7884a975b 0x1bba123c681048d) (w 0x2e0c5a98afb0392 0x1bbe153847b018e 0x2bee39d878b0ca1 0x19f43778b53890e))) (q (q (w 0x18f43268471091e 0x149428e8247096a 0x1a044e14bb38a62 0x121a5d9cbb3176b) (w 0x2b2c5a94a3b9476 0x2ede22a855696a7 0x29d25dccbb50031 0x247c01080230e26)) (q (w 0x12d431e803507ae 0x101c2408525048e 0xe0c2968529083a 0x1cec3c986af0d9a) (w 0x19443c489810f16 0x1a044e384b50c7a 0x14a4292841d0de2 0x19d45d983830a5a)))) (q (q (q (w 0x282c34089c6806b 0x18f423880350e27 0x238a01ac247096a 0x200c42288dd0c16) (w 0x282e33e8681077e 0x27125d9c67f1181 0x11c43408a3b018e 0x2d4c5da8247096a)) (q (w 0x12d431e8471176a 0x2a524e2c247054e 0x28ee34083bf0c5a 0x1c84421826d1445) (w 0x14f44488ad716a7 0x16e440f88530a6e 0x200c46980f3172e 0x239c42287dd11c6))) (q (q (w 0x6d43da4891891e 0x13bc0268065025e 0x1f7447188d30b66 0xe3c326848f08f6) (w 0x12d424a83af0706 0xe416884710c7a 0x11c431e84b5092a 0x16ce57d8a3a8073)) (q (w 0x16ca51dc62d0fd5 0x18f423883d505a2 0xe22d9c481096a 0x1e4c3c486cd1302) (w 0x11ec44886510a16 0x120425a863d0c9a 0x16cc2e882d1083a 0xd416b86810cfa)))))) (q (q (q (q (q (w 0x2ea01cc9c50cea 0xe601c86810cfe 0x27141ea862d148d 0x2ee33a8039119a) (w 0x29242d9c67d1191 0x2ec45d89c5071e 0x2ee01c8bb30072 0x14dc29e805d1315)) (q (w 0x16e4429884309de 0x232452381d5052e 0x1a0433e862d116a 0xe3c326848f08f6) (w 0x207433a88cd138a 0x12541d785d101e6 0x1f6c32887891302 0x18f425a80390176))) (q (q (w 0xe45d9803508e2 0xe622985fc806b 0x12d412380350e25 0xdb201ac4710c7a) (w 0x91410040bb83b6 0xd601a8bb88403 0xe545a586a71761 0x18b42be4713872e)) (q (w 0x15f623d80b71706 0x70c5c8836d1749 0x664217865c9123 0x2e04197853d0a6e) (w 0x1f745c187f70afa 0x2dc44887e90fa2 0x9458e8ad08333 0x13a40318b811532)))) (q (q (q (w 0x101a012c32f039a 0x2eb41ef86a70832 0x18e3c8872b1696 0x10740118565073d) (w 0x222220cc487055e 0x27b4449857d962e 0x33437781991106 0x193424780630832)) (q (w 0xad400087d3054e 0x1a04426873b0d5e 0x147433f867d0cea 0x19ac396852d0a52) (w 0x2d44065878b08e2 0x19c415e849301ce 0x1e4c388863d053a 0x91c25a8035156a))) (q (q (w 0x225c012888880c7 0x1ffc0ec80191032 0x2dc06681991106 0x18c24184851696) (w 0x32c15e8b5101ce 0x1474294852d0ce2 0xa9c31e864d091e 0x423887d3053a)) (q (w 0x21343c5873b056a 0x12d455a87930e22 0x19d43408035048e 0x19ca012c67f0cfa) (w 0x1bca031ca2716ba 0x18c1a581d9868e 0x15ac2b9861703f6 0x238c2e685d511b6))))) (q (q (q (q (w 0x19f434083bf1416 0x1a7c34e86eb05ce 0x1d9431e80cf0902 0x1cec04b83b50f3e) (w 0x1e244c08a350f16 0x174407e84710fa6 0x1c4415a8001004a 0x91c25a8ab50f26)) (q (w 0x7cc32e4481806a 0x1fcc377853d0a6e 0x1f443ee8b830fee 0xdfa2b9c2a70fd2) (w 0x5fc361814b050e 0x1ffc1978b810bba 0x206443e88971126 0x15cc0e184811072))) (q (q (w 0x25c3898487016e 0x19342478a87076a 0x11c43e9829d0c7a 0x1e2c39d82b50002) (w 0x1a043c98711109a 0x1e3433f867d0cea 0x2ad43c48981146a 0x942e880fd096a)) (q (w 0x66204bc035048e 0x1eaa0ccc2a7019a 0xa5c2dc822f05ce 0xa8c04e8adf07fe) (w 0x824284816b02da 0x984219851b00b6 0x1d4c3598a270416 0x196433686f30e4a)))) (q (q (q (w 0x524353869f0d32 0x8c18582450e5a 0x10641c7841d03f2 0x66424382af055a) (w 0x414e8471091e 0x16e1d7873b056a 0x222444181cd162d 0x6440c887d1126)) (q (w 0x18f4326809700b6 0x1abc3c584710fa6 0x1e4c388884d0d76 0x19fc33e86750d02) (w 0x1e244c08a350f1a 0x3f407384b5156a 0xd412380250ba2 0x2224235888280b7))) (q (q (w 0x6643ff80191126 0x120c24280cd017a 0x28d42e880e700b6 0x19f433f80250f1a) (w 0x260442686810cea 0x1e2c3c487110e76 0x2ad43e980010f26 0x91c01a82b5053a)) (q (w 0x18f43268471091e 0x1a0446f4019896a 0x22b444782db004b 0xbf43c440358032) (w 0x1e6a02dc29d156a 0x25e5448519063a 0x16c46382d10049 0x12d400c888f006a)))))))) (q (q (q (q (q (q (q (w 0x162a00cc4710c7a 0x1bc2012c5ab079e 0x1cc2444035883a 0x161a02dc5170736) (w 0x298c4c440738bee 0x1f2a04ec471090e 0x3e409440bd852a 0x5b629e87b88293)) (q (w 0x2eda0ccc39b0de1 0x10a42ab41c38a7a 0x11c43a28a3e839b 0x1b2c3a583d6848f) (w 0xf3e384870f0e76 0xffe2d683c901c9 0x1d3220cc7090579 0x1ba42a9443396c2))) (q (q (w 0x14262878a6c8903 0x4b228dc0330afd 0x19ec47245538d92 0x1dc43d28a828ae7) (w 0x17b424a87490e96 0x1fca2e8c3bb0a5a 0x197c58545ed8d1e 0x197e5c68b388cb3)) (q (w 0x268400c82db0ae5 0x19643a345738032 0x15ce17185728cb3 0x19b649286771241) (w 0x22c433d82e91135 0x196443846b38032 0x22ca123c55d048e 0x1ca32cc5730d66)))) (q (q (q (w 0x22c21afc24306be 0x15cc32c80190c4a 0x1966028812a8ae7 0xcfc4bf89bd16a1) (w 0x125235dc8c90d67 0x1d041eb46c9875e 0x1bf438189810d96 0x92377c97f07af)) (q (w 0x3e437746f1842e 0x33405d88128ddf 0x120448640bb816e 0x2cc0e780d9029a) (w 0xacc37f81288167 0x27c44a589d68903 0xafa389c3370676 0x159424347258412))) (q (q (w 0x25d23a2ca4b0acb 0x1d4e00c87498cf6 0x1e3600c82d70fe9 0x1d4e00c875311c9) (w 0x1ee23cdc9d90939 0x93c2ab814d08aa 0x93e0ed88f110e6 0x272a3d5c35d0591)) (q (w 0x643a987d386d2 0x14f417b87b8909b 0x754448c5550a6e 0x231e0d787ca915b) (w 0x7842ad846d10ae 0x14c459b85191026 0x190c456883301e6 0xf5427880c70032))))) (q (q (q (q (w 0x22b623d8121091e 0x22b44c5c679129d 0x256a456c0190ae6 0x1abc39d872d0e8a) (w 0x1ee43a687470bae 0x147429b853d163e 0x3e414e80c708e2 0x11ec16888cb10a6)) (q (w 0x7843218121091e 0x173432b80971026 0xb44465409788e2 0x1d2c3d28673069a) (w 0x20cc0798531163e 0x17a43218657012e 0x16e414b8b851672 0x1d1622e8610812f))) (q (q (w 0x248c4ba80971315 0x1d4c00c8975115a 0x25c204bc573109a 0x25e00c809710ea) (w 0x29b43a1818d16dd 0x31c23884851526 0x73c3cd418d81e6 0x253c25b87f5095e)) (q (w 0x1d4e25989230962 0x334043c08713e5 0x253c4ec81db1026 0x20cc24e8975062e) (w 0x12bc2b988e50ea6 0x1fd425989230962 0xb9c00c8097096e 0x6404b84b70fea)))) (q (q (q (w 0x127633d87dc812f 0x25a3a9c67b11a5 0x25ac58f479b85b2 0x2604188831b16a2) (w 0x1d0c39c83270e22 0x190c2388a951462 0x213607c829d018e 0x2ca2456c67116a1)) (q (w 0x942c58045075e 0x962db848f00e6 0x7043a6805716c1 0x23f43718857023e) (w 0xc4418d834b0d7e 0xf5c1e7897f16a2 0x145428c884d0ac2 0x1161ea80c70c86))) (q (q (w 0x260415f82090049 0x23743a187390e22 0xa74022885b090a 0xf5433d88b5093e) (w 0x61c2a2801908e2 0x127406386430002 0x1e6c2b9809705da 0x234c27389d8804b)) (q (w 0x25c012867b008b 0x1c3c3a58b1e804b 0x3e41a689930a62 0x127433d88b5103e) (w 0x9408fc79b0c86 0x9604b82ed0ae6 0x4a20e0c4e7167d 0xbb424e43d78362)))))) (q (q (q (q (q (w 0xb6445a449d812e 0x1d0c36684eb093f 0x72433d88031512 0x6a404b857308e2) (w 0x15cc08f849d004a 0x2ce2012c09705da 0x1bfc4bf411f8972 0x1341d783f6893b)) (q (w 0x13f4236838f1442 0x15843e684870256 0x6ec39d86cb0e96 0x2614384870f079e) (w 0x233407c833f16a2 0x16dc238864305b2 0xbb43fb80c7121e 0x2d1a28ac573012e))) (q (q (w 0x145447346bf93e2 0x19dc4714025804a 0x17b417680968a2b 0x17b601280191396) (w 0x17b4371c2ed0fed 0x1a3c35d45ed812e 0x5f60a6817c8d1f 0x1a3a35dc0c70ddd)) (q (w 0x13f2347c573062e 0x1bbe4c082bf1542 0x942f6868f0a29 0xcf44c245ed8f36) (w 0x1a144b9433d8362 0x9601285ed11ce 0x17b633d80191395 0x3e428485471525)))) (q (q (q (w 0x192c28785ed018e 0x1e6c33d88b511b2 0x1426012857308e2 0x151e28486e3012d) (w 0x1c4a347c2d91199 0x1b1c1cd84370a3e 0x2745358a13130a 0x233432580f909d6)) (q (w 0x15cc063890f0f36 0x25444738547037e 0x1432389c0250a12 0x147c189830d0676) (w 0x1aec4c28a6d086e 0x192c07c8a6b1426 0x6fc38982d9119a 0x243c4738547018e))) (q (q (w 0x11c4012850912a2 0x17f2012c0970ae6 0x147438f450988aa 0x25c17480248a1b) (w 0xef41dd8a4e804b 0x9425b85ec8a3f 0x25c01284b70dc6 0x25e35f8708804b)) (q (w 0xabc2e38023090d 0x12122a3c9f10e76 0x1cec5a384870332 0x34c0d0419993e2) (w 0x2ce0e788730166 0xc54193839b174d 0x3941e180b31026 0x3844b085ad07fe))))) (q (q (q (q (w 0xdc073849306da 0x1dbc51482bd0196 0x11ec2b081990e12 0x19c14e890b08e2) (w 0x14744a781cf067e 0x25da01bc5290a5a 0x187c15840b387c2 0x66420c40d39402)) (q (w 0x11c42968529067e 0x13b42aa4199853a 0x93a158c1cf0343 0x1a1441989710272) (w 0x204c0ed85550a62 0x1fd42b980b7019a 0xf8600c894f0a3a 0x1e3446588ef0331))) (q (q (w 0x196c2b9848f07c2 0x66600c890b004a 0x404419824f0f41 0x33440982d71196) (w 0x39c28e8019016e 0x121c4fc80d287c3 0x101c353839d03fa 0x14ac29780ff01f6)) (q (w 0x1f2c419831500b6 0x76c0f181cf1026 0x6448584710352 0x13b422383de81a7) (w 0x1ca44098b930aae 0x121c193873f062a 0xe540d043ff929e 0xa74080883307fe)))) (q (q (q (w 0xf84069878d1196 0x253c4e581990926 0x643fa857308e2 0xef451640d38a3a) (w 0x14940694199841a 0xfc416b88ca81a7 0x190c4bb874d0e22 0x643fa857301a6)) (q (w 0x248c52487a08343 0x2a62106c38f072a 0xf864a7892309da 0x68600c81a11395) (w 0x28d4203884b0e8d 0x25842ae83b50ba2 0x1ee420b85db0c16 0x25c40e1824f0a6e))) (q (q (w 0x40c41980290d0a 0x232c14e8101067e 0x242c238864305ae 0x9405b80d310e6) (w 0x248c066881303b6 0x253c0d080e70176 0x272c00c85730fea 0x185c03140bb8032)) (q (w 0x1bac2e68b1913fe 0x1a7435286690dee 0xc2c18687110f3e 0x1d0c39c81fb03fa) (w 0xa7424389fd064e 0x14dc3dc4063867e 0xf845c9830d964a 0x18c1ca892309da))))))) (q (q (q (q (q (q (w 0x253c3fa81cf1216 0xc54106832680c7 0x3f441980631026 0x232c14e81010206) (w 0x15cc238864305ae 0x253c06987f5004a 0x272c05d81a10032 0x6450140638032)) (q (w 0xac43fa406380c6 0xf8418640bb929e 0x73c49184ed0176 0x256a05dc94f0fea) (w 0x9403180d38c5a 0x2d4c4fa40638032 0x13c429b85b90f72 0x21cc0e1889110a6))) (q (q (w 0x11ec3d081a18392 0x18c0908025091e 0x2d02106c019129e 0xd2158c6430a62) (w 0x20ca186c52b0a5e 0x31c10683e18562 0x83600c857300c6 0xce437c827f06e1)) (q (w 0x27c438c894b12fa 0xc5406386c70d96 0x14c48f427f836e 0x1bd413f8129025e) (w 0x31c238805b080e 0x14a429681b7062a 0x1f2c0e9895687ff 0x123c23d851d07fe)))) (q (q (q (w 0xffe40981211216 0xd6c20cc2170591 0x16e45118a150bfa 0x156c33484f11686) (w 0x14dc3dc84610bb6 0x11ec43988530386 0x15c35044ed891e 0xc54063839516f6)) (q (w 0x14c53a4529836e 0x101c37a891f04fe 0x31c0db831500b6 0x55c121405b88e2) (w 0xd6c16485050426 0xa0c20c85fc84ff 0x101e2dc8a231086 0x101c3dc853704fd))) (q (q (w 0x119c2dc8a1506b6 0xce41b8427f90e6 0x4bc4a581770132 0x1c6c36686af0dba) (w 0x121403887430d4a 0x1c60db8315018e 0x142c13f843100b5 0x1f2c294892300e2)) (q (w 0x3dc4b884ed03a6 0x215c34280e701da 0xa9c238864307fe 0x31c090890b004a) (w 0x6dc2b9894f06d2 0x18c00c820d1026 0x18c063801907c2 0xd6c16440998ae6))))) (q (q (q (q (w 0x232c3438098841b 0x34c01240998032 0xd204cc0190132 0x29ac53684f5086e) (w 0x11440dd87b9013a 0x155c27887cb08b6 0x11ec28e8b9312ae 0x242c32d8471091e)) (q (w 0x7240b280f90242 0x1abc4bf427f929e 0x2c7c059836b0e9a 0xa7432580c71426) (w 0x1bfc275433981f2 0xf8614e81b7168e 0xcf441980c704fd 0x204c19c80f90c96))) (q (q (w 0xc4c4bf427f87c2 0xcdc19d89f10df2 0x261453686c70712 0x6fc5ac83138a46) (w 0x3e419c827f066f 0x9423880990c96 0x18c06380191216 0xb4447240998ae6)) (q (w 0x25fa19dc0190132 0x27c432a83898632 0x29b4363841d086e 0x13ac04e8a6b130a) (w 0x13d45128813036a 0x1f2c22d84510f72 0x15544ab855709e2 0x242c238848f08f6)))) (q (q (q (w 0x147407c80c70242 0x28e2203c94f03aa 0x231c04e4419866a 0x5940f0830d12ae) (w 0x484485848f08f6 0x1bda04ec51d129e 0xd141a489f10712 0x145c4c286c7113e)) (q (w 0x27440981ab100e 0x196c2038833031a 0x27607c80c71216 0xbe40c6c245063d) (w 0x25fc525825f02d6 0x1d3438886af057e 0x284c58f8a930166 0x23bc14e80f9013a))) (q (q (w 0x196c247833b1196 0x15cc03180c7004a 0x5ae00c809911ca 0xc3628881b914d9) (w 0x6f419a80bd06fd 0x149450980b30352 0x3e41868813065e 0xb4446588ef053a)) (q (w 0x31c04c88e502d6 0x64238848f00c6 0x652031c0250ae6 0x189401240bd828a) (w 0x74c5b5402580c6 0x5ae07983d6828b 0x43258471066d 0x3e419c80c7056a)))))) (q (q (q (q (w 0x6660818198832b 0x161410483af1459 0xbac3eb430d8b0e 0xcde2198976863f) (w 0x2ca19cc3831695 0x162219dc531069a 0x2a9412143458bea 0xe262b384868693)) (q (w 0x1d1c357873b1496 0x11c407c89770e9a 0x127c43e43d7818e 0x107634188e2880f) (w 0x2062219c6ff0255 0x15e427e443783aa 0x5743848747057e 0x3e43238471053a))) (q (q (w 0x13ae2fa860e893f 0xcee14e81010675 0x189400c80631129 0x148e16d889489eb) (w 0x1b0c294c75106fd 0x119c5c28a150bee 0x1f4433f87e90546 0x1f5431e89c70676)) (q (w 0x18f419d452b852e 0x14ac33e87f28a5f 0x1fb43f187d70b1a 0x2ce2295c4f51396) (w 0x20b44a286c30bba 0xcec151857c8ae7 0x14ac33f89c70c7a 0x22222bec9cb1106)))) (q (q (q (w 0x19fc2c6860f08ce 0x2cc22e3c2870bee 0x13d44e5857d0c5a 0x1f5a295c52b05ce) (w 0x1f622bec52b134a 0x15f429589cf05ce 0x15f617387d48a57 0x1faa2e8c62d1115)) (q (w 0x17b62e8862d05ce 0x272c27a852b0b3a 0x1fbc173888e89eb 0x18b441644f589ea) (w 0x642c885ec8a57 0x222227ac4f51396 0x17b6441888b14de 0x190c4b485250139))) (w 0x13b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,66527433515093),(18,6235476935654840655957),(20,15089819494550180372486),(26,2515281263158786803703399991230492),(27,459511865430891313320120916136627395365498800472990623877580579043875205081899028),(28,8892407130296810021038),(31,127558852092039),(33,72846304040972138493558980),(34,75264524615069674141974592),(37,1035941177416278183),(44,9335137994715271078064),(45,79327843593961742285534407825797376383658468869070865),(49,74959636293042663672438869),(53,900812294652559497),(54,954862087519273109),(56,79327843616262487151697155081429554285106609099251718),(57,1085495069048692902),(61,62871706577752443885592712),(62,6936754982421794029701),(66,3189150858733424164177580376726053472253952017),(67,3428106068940138242685869987454996),(73,4888617854601157618102646177259670),(75,11474257655553352679453),(76,614069340512605500804619214913),(78,344406965306661245246431238491929705881625),(82,72845455265533977341075596),(87,39190326541199315507580780537013566795643286134804),(89,2393557092557860909348180870971414),(93,9150301198877830217752),(94,389329884951174371177438964367626783047694),(101,11437512798288868728851),(104,207993875794555023565875363844),(105,139104864895076),(109,117111478493317),(110,972894630990553221),(112,1612350795918647366),(114,574473094970082794893888102536),(130,212945636025492529259076435972),(132,9187518998432269648040),(141,963870386419859607),(143,40047699456617305820200589024550240432),(157,119687567270473414545522717),(162,1085491220153884817),(164,84628054391824421409202196),(167,122060488810643),(174,126035018231857714196570165),(175,8486502191785355886792),(177,72845344589573134576918664),(181,84628054391829918900232212),(182,74961702855362755492569208),(183,93391733318650081631698956),(188,837758051981418645),(190,8080394567646874599564),(198,307041168638452088749129244700),(199,2393557084698662332589892580884502),(201,9150539889658148102169),(202,2150175604954276576544112517750809),(204,31133086873891925379137543),(208,344406966280476909600079644100482720530552),(224,9187564039927510933664),(225,1085491219147260063),(229,1121520016703086742),(230,1067476821644779680),(235,933442456179874167462123986969),(236,14610298722576773791788),(245,12618469216075400274002),(246,218259904036963),(247,224307217989731),(248,13208413752811003355174),(249,1139543210634780829),(255,72846340934460285912645768),(256,1315106070867517444),(258,1026919682631073957),(259,1026919682631049348),(262,6752283041383941660822),(263,1324087980348203014),(264,1324114368627269638),(268,1044962121572753543),(270,8560329690579020873862),(282,1806001728584532012),(289,102266259734690),(291,170158465513752715301670901531484764012566),(295,41210956487186991040771690483894354040),(296,1067459227310989472),(300,7261870196598804012843447135625254),(302,136354877857879),(304,11437512780695877312527),(306,972894631259349140),(308,128452426897000134244352014),(309,869298093920936096),(311,76171219038349435975631020),(314,8523409192380991725769),(316,123709756727450),(319,2821381847662679508262836320663479511496957977),(320,869296994543542434),(322,869296994543485073),(323,1085473625552068770),(324,1117002665260949529),(329,9335137996364538290321),(337,869283245211238424),(340,841827035254919523731119710245),(341,9187518998432538239112),(344,26599578147832371840491540),(348,1396149973036613654),(352,116561118240852),(359,138550545686580),(370,10268639284),(379,1085491219751608480),(382,1860051524471373874),(384,1270082716897075218),(390,4827787959666039078907057969446934),(393,115602621385703631511128246839698011842818624476019687040204587028),(399,136902151045144),(400,869298643609600157),(403,217903139613466045104142041108),(411,2393557092557860909327837691019272),(412,262470492295739760873408970758),(413,35666558697448434051751967),(414,2393542236369883328221728745922582),(418,8892375605649039999142),(420,57430913191187504625344669),(424,869299743725289634),(429,860288145685758111),(431,72846340961465389056073890),(432,105565935550622),(433,105565935476894),(434,16107503737),(438,68009493705636830541693076),(448,855787295844065427),(452,841830964743462137338525949972),(453,887298196832829572),(454,896305396087570564),(457,107598567378292547061915721),(463,247610980104290664207699984388),(465,70125667467949770584162437),(467,1026937276964864197),(468,954875284611965060),(469,1026932878649892996),(470,1026937276964839556),(479,16913006713),(486,1067465272343003277),(487,423330872712768308652075631625568444923924),(488,1035941177416278150),(489,591805464962424588981524570308),(491,19608242840928193490152244789146722329),(496,26297272815874931079487513),(504,11437512786193771044886),(511,185596186041625294184831652274561915367901924650557465),(513,93996011761017758568054792),(515,136902083084342),(517,923326993851793540),(519,932334193106534532),(521,986377388634980484),(522,119860593524899),(524,869291495843684413),(526,131954281029696),(537,11400484168065083408392),(538,108203214755541699263078479),(539,1013416030306050078),(541,123709555335328),(550,812122821762932697843544301585),(551,9298122900031526633561),(565,1085491218744582297),(576,217895582757038166813528211476),(580,1866192158128120523177374324523020),(587,12617996333166656798742),(590,10367453008382134755353),(591,20272856843773620509565284048058097689),(604,586853704731496090487578239174),(626,7969952820925856006277),(629,8892375605649107181744),(630,12706374328357345369181523640683545244570530044491942142337109),(631,41210956504515735694680840013048119432),(634,76471678930202348856279064),(635,119688268305299409180672066),(638,103366404595866019574505497),(640,1040450275608436886),(643,72544293960492768682025108),(644,8892407130297883828398),(646,103371385288826814867349526),(650,131954281259072),(653,30830043577577798159638532),(655,2150190460839210870385628521054212),(656,14610298741271156064322),(657,136352395337848),(660,76471679389618445088997536),(661,139098824933406),(663,36573253062159405932781599),(675,4649841501463635461889897146382433668370153478),(677,1013428126947221654),(681,2109588500407897874208609993408520),(687,3579051193653321211912),(690,841829755743855546414513037332),(695,13134550211474074664996),(696,124825059259460919339827222),(697,2821372338368072376945473460646881802232528926),(701,7261830582517546880698291272990743),(702,106114214813720),(703,30830043577577798159613956),(729,131953610137654),(737,33551491928950896100589612),(739,40047679107349267533591413597712359529),(740,107598235323379625314820132),(741,1032472521387962221729939890201),(743,981901280825409620),(744,16979918948),(745,131957436039345),(754,1080994217999302828),(755,1135037413527748780),(757,4464598511229095051300),(758,626470506219116176608070467656),(761,13503521126143398363182),(765,131957436039342),(766,131407076245678),(773,76473450484245340299215005),(778,16912810081),(785,15790962431127678763058),(810,262470492037476332793527459884),(812,84628054328757533280468999),(814,981897982155882520),(815,596758434119213226253478076578),(822,138554572865608),(839,1135044006637436982),(842,131957302001805),(844,1751936540138848260),(845,138555176222784),(846,1769950938648330244),(847,1787965337157812228),(849,126033542186047456325828627),(850,1823994134176776196),(852,13134568226422340083780),(853,36572293687334791498874900),(854,3514653),(855,3547445),(856,15237560108916392214578),(857,26297272815877679992971289),(858,9334921800490532733085),(861,160630891486085968999382879855730305179673),(862,1751958533056086060),(864,108203214755541699262603271),(865,869299742987010207),(868,103370499912668569821438034),(869,3514649),(870,3547417),(873,869283245211238428),(875,3416349),(877,139104864895060),(878,3547421),(880,3514655),(881,1135044006637436952),(884,1013429776953188487),(887,4605525872183853048983273107377499559612850198),(888,75264155630653003640676486),(889,1783483730447679532),(891,1819512527466643500),(893,123709488226505),(895,2531609),(896,3449141),(898,1026930671908069381),(899,3383607),(901,3449143),(904,3547447),(906,1022571721747150195846537592854),(910,8892393616748611764393),(912,1139514621251829917),(913,6937351642940008283642415571984406),(914,11437733491712570310678),(917,3514697),(918,15385134061506068627506),(919,14610298737421724516418),(920,15938536383717355175986),(921,80273342496875),(922,92368775725188),(923,1026940575633997924),(925,3416405),(926,3449173),(928,3514709),(930,8892393620597171101872),(932,138555109081153),(933,3514711),(935,76171219038349435975893196),(936,1139516821281816738),(937,109964048703560),(938,900800198816596040),(940,3514721),(941,954843394345042004),(943,864771401797632064),(944,1134987379439861884),(946,3416421),(947,3481957),(950,3383655),(952,3481959),(953,2941239),(954,307042983687519092713074475045),(955,124825059259460919809728537),(957,1080944183911415920),(958,963850593599782998),(959,977365238222078024),(960,819735405523927094),(961,1035908187637710950),(962,684627416702812184),(963,1008886589873487968),(970,810728206269186100),(971,657604719426961424),(972,1134992872366907445),(975,3383679),(976,136355548954689),(981,824254950217605270),(983,51177427936563469212387987540404125700),(987,3088695),(988,1117012568181407864),(995,8302003224201131196575),(996,65894390187793823386845316),(1001,12952993816),(1007,846786653540582525608260788249),(1008,1044962120432017577),(1016,1013429776952729733),(1020,981897982156111924),(1021,76473413554704755757129876),(1026,1080983771162443888),(1027,84628054238688839737745430),(1035,711649014467035166),(1040,113944505508479128345944084),(1041,703187724824897537175839735820),(1051,2454463747326441790823180771172377),(1053,299617156656059775173943246868),(1055,11363649242107861958661),(1057,9335137996365679403184),(1059,139101979844796),(1060,11437512780696078508057),(1063,257522057164172478927826354196),(1065,614091105568215147706288701592),(1067,2393557092557860909331686183059476),(1069,255043456596755788029891911700),(1071,138554572218480),(1073,16913399929),(1074,1085491220154327241),(1075,846786653651262990050518048787),(1076,72846082639502610793832584),(1077,963886881912594521),(1078,13909376490421583495190),(1080,103366958002694580072947734),(1082,138555109081201),(1088,65969876167093161339265914265216925700),(1096,74962293160179210988544120),(1102,1265578023664287832),(1110,11437409215496969429017),(1115,299617156656059759778901180436),(1116,8855464075059792781364),(1128,8855464076159304409142),(1136,8892402629996791070865),(1140,1080989268317249641),(1141,8412616104406569263134),(1143,136353804632183),(1144,1085491220154261664),(1145,8412616117600708796470),(1147,8412670170691841892436),(1148,13909241365938074451976),(1149,12618117933655130808342),(1151,8855464092651978825812),(1152,1013427028107010208),(1153,1085491219550249120),(1154,1085491220154351823),(1156,8412616116501197168692),(1158,1116972980930379896),(1160,9298185943824139755625),(1176,16980475965),(1189,11363649248705133256724),(1195,614086269754220194847312248977),(1203,344406965895083886101792406486083472621589),(1207,32040297616812779986280454),(1212,69823140833611887920095368),(1213,108313439240333),(1215,11363577188362450542617),(1216,3383639),(1217,2393542229418190921537392270819348),(1218,2393542236369772647757286555721750),(1219,30225580658762184805892100),(1220,84628017489329074735357972),(1221,136354475253880),(1222,84931392682915844300881942),(1223,12617996333166656643094),(1224,11437512784544503603222),(1225,11437373172956055117855),(1226,262468981064678267941168398340),(1227,84628054130599149541924872),(1228,8892393620598848618670),(1229,1013428127551529110),(1230,11363464594523139842073),(1231,10268639296),(1232,12147720312),(1233,9297884160865784561694),(1235,1135026966690889852),(1236,108203214782563847118823494),(1237,36573474423088291454156820),(1238,9150310206077084893214),(1239,2531613),(1240,11400380605617169367072),(1241,9298172442926567202940),(1242,1085491220154351817),(1243,12654862798066708676628),(1244,8412724170455587283040),(1245,19608344260406572436277187413438677014),(1247,36572293687334791633207316),(1248,1035947774888738918),(1249,10268180534),(1251,4295409688),(1252,1866130252360779871084523250941964),(1253,8053587992),(1254,93696104730988573517668377),(1256,8006751703237483102272),(1257,106389051204313616998465563),(1258,56494340006368608151984496294695583748),(1260,1085491219751575712),(1261,1387138925356941332),(1262,136901278269492),(1263,16711122996),(1264,139104396026044),(1265,16979525716),(1266,16979230772),(1267,14647012062339038109700),(1268,3088693),(1269,13134550210372348305444),(1271,3456759802610970293228846808983953707041439748),(1272,3416373),(1273,92919001186358),(1274,139104395829436),(1275,1265544484197122068),(1276,2793781),(1277,217903139613466041255649902612),(1282,6641553030194527731764),(1283,7822144650911939199040),(1284,16980082797),(1286,12544182333623511703572),(1287,131407076188334),(1288,8892402627796627202245),(1289,232759326963799318555384815636),(1290,9335137996364538290345),(1291,3121461),(1292,136903560208470),(1293,16107962433),(1294,1387154318989631508),(1295,1008926177124515936),(1296,9298185943824139460677),(1298,122060488827037),(1299,11437512784544503603238),(1301,69823436013043914066395305),(1302,217903744076384856869003640854),(1303,102762273731957281459183645),(1304,8412616123095850721344),(1305,136902151159862),(1307,136903560536150),(1309,139098422280216),(1310,11474298200596664598550),(1312,810733700538114069),(1313,8412616116498780954676),(1314,10330901843836389236756),(1315,8412616117598292582454),(1317,11363577185613537116185),(1318,136902151143476),(1320,7121298999746992775313),(1321,10330793722806957973524),(1322,2924873),(1323,11363577184513824161817),(1324,26599504225741491178561561),(1325,2695449),(1326,2109588500407897874208609993392136),(1327,29319698135447938820988953),(1328,756683907134595081),(1330,138555176222817),(1331,2039905),(1332,2810165),(1333,26297272838392927807021076),(1334,227807566732857297717214494740),(1336,1040437078246555702),(1337,103367511405016790554009622),(1339,8080520668986331078804),(1340,113260906021007),(1341,1121515617717125216),(1342,1400652473018236948),(1343,1085498367650930864),(1344,113260906135695),(1346,12618036865012607475737),(1348,102763306749625409194074141),(1349,14093843957549575422003),(1350,41210733388109899868707539066578862216),(1351,1013428677844263110),(1352,1013430327178879174),(1353,292182262422707962826025254932),(1355,102762421323924269040902169),(1356,1013428677173125280),(1357,8302007728900270194847),(1358,8892344072205848141984),(1359,1013430327178879136),(1360,127558851551271),(1361,26599504225741491111436313),(1363,1013431976379195542),(1364,138552693170260),(1365,8892375604549595537584),(1366,9335065929974206136480),(1367,8892402626148500578480),(1368,8892402627797768069296),(1369,954873083440341017),(1370,1693419987324829751),(1371,9150485846462082768921),(1372,841825826218405936610255470601),(1373,119860593524904),(1374,10367484548974702526484),(1375,227807566732794247322431291400),(1376,1117009261793714201),(1377,126033763704625420093005844),(1378,36573843362459620236214292),(1379,120410952949917),(1380,8412584580857035210768),(1381,6715425574331791884309),(1382,84628054382804577703632915),(1383,1866199586674829216723113083117593),(1385,9150589481488032718968),(1386,7261716721353962852075719434764389),(1387,981897982156210240),(1388,62870636594536924620849285),(1389,93696104730988573316341785),(1390,1535760461839351828),(1392,1040453574143418569),(1393,7822122094977765023765),(1394,954848886466486293),(1395,8892344070555641061533),(1396,299617156656059759778901180424),(1397,13134568226422474448964),(1398,70126220906306276918108296),(1399,107598235323386772811522116),(1400,72846340826363998915141768),(1401,1040435979809579158),(1402,1040449725718405270),(1403,8191322747112812363911),(1404,1603340298196131908),(1406,626470504595802700874704461969),(1407,1085495069048758447),(1408,8892199942722308792465),(1409,4300257109840254530982206035607577),(1410,14094388897502533763123),(1411,11474018942780788867080),(1412,122060219670551),(1414,1013428127618572441),(1415,574473094970082794893887996036),(1416,8560262142083443769477),(1417,574473094970082798742581878982),(1418,65289669010057028514799751),(1419,1085491218744606873),(1421,93696104915636158038458375),(1423,103367511432038389324652566),(1424,102762421323925919113617413),(1425,8302007728900203421856),(1427,557139212270719285252192338054),(1429,16912810105),(1430,812120101569158107083049582600),(1431,756690505009897493),(1432,1080989266169765993),(1433,12544321949061593341972),(1434,103366958029716727928528918),(1435,28413151358217949831938068),(1436,8892393620598513279152),(1437,14905446628856040955950),(1438,1013428677844263113),(1441,864795044384989340),(1442,1387141674270367764),(1443,11363577191111095369757),(1444,123709958062113),(1446,3579051193653321211926),(1447,1013431976446140569),(1448,11437373172956055117849),(1450,84628054238689389493559318),(1451,126035128912322156453879861),(1453,12544222866020157857817),(1455,84628054382816122173046792),(1457,1085491220154343625),(1458,129660541019333776495550486),(1459,8892344063958369771673),(1460,9335137996365947764900),(1461,1085491220153893009),(1462,1013428677374386321),(1464,124825059259460919339827225),(1465,68009715161149554038136982),(1466,68010268576990810476822670),(1467,846786653429897554816993255431),(1468,1013428677843878047),(1469,126033652970117782307250201),(1470,11363577188362316300317),(1471,8855247886883912065045),(1472,139104060186781),(1473,810733705034899477),(1474,8892402623947866505385),(1475,42041724001885539835292774635983650992),(1476,1013431975909269661),(1477,122060287959175),(1479,596747854320938922644857962632),(1482,1121523315305422983),(1483,1013398437381013534),(1484,7121262956101197283358),(1485,84628054328761381772509201),(1486,1013430327178428571),(1487,1135007722753720384),(1488,299612924825390794068969332756),(1489,1013398437112578076),(1492,123157382897716),(1493,131954281226304),(1495,255945842735248664961679791642918711764035261968859156),(1499,1085491220154278048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2664629,get4 s2664629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2664629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232c04e83d701a5 0x190c4b4806305a2 0x27644a84f50c4a 0x148c45846178c4a) (w 0x162291c6250c2e 0x18b4461405988ce 0x1a8631689448c2f 0xa1c55d85030611)) (q (w 0xd441fb837f0786 0x121c2ee85db071e 0x13439d866910a6 0x215c19b87470352) (w 0x11c4247847b11f6 0x119c063858d0242 0xf5c43d8591111a 0x2aea353c63d0032))) (q (q (w 0x55c33481c30bb6 0xd5c1bf82870612 0x1a9c079881903aa 0x174444483d710f6) (w 0x1a9e00c863d1106 0x230452b8b051709 0x121c16883350ace 0x1abc39d87a506fe)) (q (w 0x1d343a3874b0352 0x31c23888fb10ae 0x18f400c83d7052e 0x119c50a86c28d7f) (w 0x2e64460881d06fe 0x3cc16886f5852e 0x641eb858d0d7e 0xb4447946bf8c7a)))) (q (q (q (w 0x18f42b083d70d7e 0x6a41bf46bf8032 0x185c2978a130ae6 0x642c6862d05a2) (w 0x24622b9c297018e 0x15ce35f85730c5a 0x5400580110ea9 0x15ce2b986a68d7f)) (q (w 0x23241eb862d12b1 0x18f42b9889305a2 0xc1c0bf45738032 0x2dc52081e106fe) (w 0xcd454580b282ff 0x5fc50981a906fe 0x23ec121874b0f4a 0x226445580f90bee))) (q (q (w 0x285416885e90b22 0x18b42338b851152 0x228445788a7052e 0x18f433f857310f2) (w 0x5fe31880190b1a 0xcda2b9c2db1125 0x20f442080c701f2 0x8bc16d82d1009a)) (q (w 0x7dc41c886f052e 0x163431e817f03ea 0x22320bfc67d0032 0x8044bf41f58b22) (w 0x31c4b342019496 0x158c39646a78242 0x19ac5a886ab0e12 0xa7407c863d0ce2))))) (q (q (q (q (w 0x214a2b1c01908e2 0x206c45386f983aa 0x14c4090847b0ac6 0x5fc28e85250d4e) (w 0x7542ab4713891e 0x222440c84670e33 0x14c428e871b9106 0x1bd445d471f8a4a)) (q (w 0x1634389871f05a2 0x5fc29285310032 0x1a8437c852a8deb 0x147416d871a8a57) (w 0x14ac37a85250a62 0x1474090848f08f6 0x14ae0bf85250a62 0x22b2350c6e50401))) (q (q (w 0x2dfc4578563079e 0xb4446482db01f2 0x14ac4b28893120e 0x19f40bf863d0242) (w 0x1bd616888408a57 0x18b443046f98ac6 0x20f435386f90e27 0x1a9e292851d091e)) (q (w 0x5fc295883905b6 0x5fe31284f50a46 0x220c59885c71119 0x2e12295c5910ac2) (w 0x22ac45385c78bee 0xf5c33f86f99142 0x1c6e00c85910c7a 0x23cc46085c71189)))) (q (q (q (w 0x164438d867f0e3f 0x1c6e00c856105a2 0x1c6c45783d711a1 0x158416885990c7a) (w 0x158c37c471b8032 0x642c885610e3e 0x158c46846f98a4a 0xb4438d86f9115e)) (q (w 0x15842cc852b0502 0x17b2295ca410032 0x163433f8365050e 0x16445343658032) (w 0x25fc45088a90bdb 0x23ec33f874d0d5e 0xb4446146f981f2 0x22ec02c88c08e37))) (q (q (w 0x1c6c33f871f85a2 0x1aec45446f98df2 0x1ca615a800112aa 0x1d564a380591235) (w 0x18f435d85c5093d 0x127e15a80010032 0x1d5424f85ed1141 0x1ca42ea86090bee)) (q (w 0x642c6863d0cd6 0x1c7c38d449f8a4a 0x127e37c8525093e 0x19f445789650d75) (w 0x1aee16885b28bdb 0x18f415a80010bd9 0xd94140849f0d76 0xc8c18587510a56)))))) (q (q (q (q (q (w 0x1bd21b2c329065e 0x1c4c00c863d07ae 0xd9441c883d0d4e 0x1d0405743298652) (w 0x1c1c4c082fd0d96 0xa744bf86fd0e06 0x5fa057c63d08e2 0x189427a85230652)) (q (w 0x189404e88b082ff 0xf741ec89aa813b 0xbf607c8019066e 0x1c241e785c50e59) (w 0xbf4338866b16a2 0x190c23880c7053a 0x407c80190b3a 0x18b448442fd856a))) (q (q (w 0x174416886168653 0xca417e80190b3a 0xf5427a809d0032 0xb6c2e8409d82fe) (w 0x27429180190b3a 0x4057409d82fe 0x2762057c0c7056a 0x234c46c89d1039e)) (q (w 0x207c3ee817f8cfe 0x1894472889b0a5e 0x18944728bab013a 0xf5a17ec9c7013a) (w 0x31c00c863d0ac6 0x5640ab81188653 0x176c164830915ae 0x186c3398669066a)))) (q (q (q (w 0x1d2c35787a514ae 0x26ac24a85670e9a 0x17d41d783c90486 0x161c2c580730bd2) (w 0x18f44228471091e 0x237406381210b1a 0xca445a80190b22 0x466312809d11ca)) (q (w 0x2b5a19bc3c30689 0x214c2ed81970a0a 0x207c10683370cd2 0x285408c851d0a62) (w 0x29c433f88d908ce 0x164446e8329116a 0x1634422848f08f6 0x239400c887d1136))) (q (q (w 0x48404e88d30c4a 0x18b446d411985fa 0x2eac04e811905fb 0x46604e862511ca) (w 0x464194c59d05f9 0x27431288e50032 0x14bc0bf881e8233 0x642cc88e31136)) (q (w 0x2743ee862511ca 0x159c159417f938e 0x1d343a386af1586 0x3cc106881e866f) (w 0x1f821a2c84501ce 0xcdc1a2849b075e 0x19fc46c8467142a 0x31c05788b514e2))))) (q (q (q (q (w 0x164447188dd02fe 0x163431e84710b32 0x239400c887d1136 0x234c08c830b0c4a) (w 0xca404e82fd013a 0x189404e88e50032 0x46622984ea813b 0x248a04ec6310139)) (q (w 0x14120bfc5a30b4a 0x1a1c04e42fd82a2 0xd963128894868b 0x1eaa181c3030665) (w 0xa745a3421b8436 0xf3621783cc8667 0xe4a13ac4d304e9 0x192c06543938b36))) (q (q (w 0xf5e0e487c68197 0x26521ecc64507e1 0x11dc3ef43dd870e 0xe7e1c1839e87e3) (w 0x20da229c64b16ed 0x12dc509449f898e 0x75e32581d689d7 0xd227ac4c50b95)) (q (w 0xe1428f40358706 0xcf6078833c8707 0x2e1a19dc6430675 0x191c4dd405980b2) (w 0x148e25b88568a3f 0x2e8212cc20b04b1 0x192c059452b817e 0x2160d680848167)))) (q (q (q (w 0x14aa0d6c64904b1 0x18e43284259897e 0x14be1ca84868a57 0x15440d4851d09d5) (w 0xe2415745638ab6 0x1d1c357873b0a8e 0x15c09743898e9a 0x12dc1a245478376)) (q (w 0x7ae0f587e0868b 0x18943fa8345129d 0x1c4285805a868b 0xeec27681d30f96) (w 0x125407380ed01ee 0x11c41ff83370a46 0x232c04c83691216 0x25842a2896904fe))) (q (q (w 0x204c18a81b704ba 0xd9415888330342 0x12dc04e847b091e 0x34c31288b10fea) (w 0x148a02dc625068a 0xffc40980e7036e 0xac441981a1041a 0x123c23d82170c86)) (q (w 0x27413f88cb10e6 0x15143fa84b712d2 0x18b44ad805b0c4a 0x2642c68467142a) (w 0xd941a28969013a 0x189445887f5096e 0x1fd425b809d0f42 0x14dc0b6405b8c4a))))))) (q (q (q (q (q (q (w 0x3b6343894e80e3 0x6dc29180e70419 0x204c1ff846d0526 0x85c2a381a10f96) (w 0x1d0c4b089710d9a 0x11ec29785930b36 0x16344398471091e 0x1fd425b809d0132)) (q (w 0x3de312864312d2 0x18944b4819504fd 0x253a0b6c4b7013a 0x5ac0f5883301ee) (w 0x1ce44b086cd1302 0x256c29785930e86 0x248c0b688cb0c5a 0xd9404c858d00b6))) (q (q (w 0x11c43fa84b7013a 0x16e31288b112d2 0x3b207bc36505ae 0x392076c09d0c4a) (w 0x3f41b683890d92 0xdc05980e70206 0x19c2748b1712e2 0x242c23d865b07aa)) (q (w 0x25a41b280990b1a 0x73c2a2848f11de 0x22c414e80ed00b6 0x27419f856108e2) (w 0xde31280f71196 0x53406c807f0301 0x1ee42ee824f16d6 0x27d433480e700e2)))) (q (q (q (w 0x1c440e1881307b2 0x1d0c4b8830b062a 0xe54297859b064e 0xd9404c80371246) (w 0x3b402d81cf12d2 0x3dc465829d013a 0x34c23886251162 0x27cc02d40378c4a)) (q (w 0xdc419833b06ca 0x268201bc6251162 0xde01b805b8cb6 0x26622d84510015) (w 0x272a059c1b70251 0x253c58b89710d0a 0x12dc25887f51246 0x36631280370966))) (q (q (w 0x204c4728315010d 0x20cc06c81db03ca 0xd94258894f0176 0xdc25b87f50966) (w 0x1fd417086251162 0x18941b28037096e 0x1f5c06087fe806f 0x2ee0e48556810f)) (q (w 0x200a06cc4570aad 0x2242072c89b019a 0x1c42ab40f7839e 0x11ac3d040fd8392) (w 0x204c04e892302d7 0x31c3fa80ed019a 0x182a0b6c625006e 0x1c44b081958bb6))))) (q (q (q (q (w 0x4e44ad824f0b26 0x1e8443980f70c5a 0x27405b833b1066 0x334409896900c6) (w 0x1fd41b289f301da 0x5b43128037018e 0x16e02d86251162 0x267c066816b1025)) (q (w 0x12c44a7803705ca 0x12dc3fa84b31246 0x222a01bc62500b6 0x1a0404e405b83ea) (w 0x222a031c037096a 0x3b6441809d8b3a 0x141207bc5370aa9 0x1644455413982ae))) (q (q (w 0x26e44a3416b9152 0x16742c8891a82db 0x24642cb89528343 0x18c44241a18342) (w 0x7ae4c681288387 0x252c15981fd0f5d 0x66c3f880a083eb 0x22c0d340a1829a)) (q (w 0x1243f0419b8a7a 0x214a024c5ab0de2 0x93e2e7820d8a6e 0x28603b81c90141) (w 0x1bda0facb3b03e9 0x27aa12ec30f0632 0x9fe0fe883f0732 0x15fa149c29f0559)))) (q (q (q (w 0x35c486429f88f2 0x12641a5829e8563 0x192c4c087770ae2 0xa7e07c82b50002) (w 0x2ada170cb971005 0x77c5b542e5897e 0xa7c01d8496864f 0xa7e4c080f90ae2)) (q (w 0x3fe34f80ff1101 0x4219bc6a504b9 0x22521a2c427087a 0x32441f42d785ae) (w 0xd9617388928193 0xdb633f868312e1 0xe2646482d11125 0x2d1216bc2d71195))) (q (q (w 0x20e21ccc1290dfe 0x27dc09443bb8afa 0x11ae168889487ff 0x1a1c47244e99196) (w 0x2d9438744ed8cfe 0x264a291c10116a2 0x4061a68101147a 0x1c8a2b9c573115d)) (q (w 0x1e4c3c487111302 0x248a2bec63d0ca2 0xd9a2e5c7cb00ae 0x148a2f6c2370476) (w 0x1a1c45a4523869a 0x185e392858a8c17 0x7ae29881ab03d5 0x2d42353c2d11181)))))) (q (q (q (q (q (w 0x1a0446c46bb8cde 0x1bc60da8b9a8d93 0x1bd625f84bb0fc5 0x1542080c5310201) (w 0x19f44a646f988c2 0x1c6e3408baa8e27 0x154206fc0b101bd 0x2d4238fc4dd08b6)) (q (w 0xba4444472394fa 0x230416c88888e4b 0x1c9639288d88e53 0x24823aac2e911b1) (w 0x1654446478d8d0a 0x70a2cac8931106 0x24d417481c38c5e 0x18bc03189290cfe))) (q (q (w 0x18c31789290582 0x115429e85588583 0x75c33787148f37 0x1e963c480f9076a) (w 0x19c414f80c304fd 0x1c44357876516a2 0x1e4c3c587890f4a 0xb9c45187e5156a)) (q (w 0x18bc34088d505b6 0x228a13fc59d00c6 0xb4446a47a585b6 0x18bc13f88bd0d02) (w 0x19f4499427f80c6 0x21ac13f81c28f57 0x24d4489892b091e 0x9fe312862f00c6)))) (q (q (q (w 0x9fa3d7c68111a9 0x79458b427f8c5a 0x1f461a386f68f8f 0x2ac5a8820b0d4a) (w 0x184168875b117a 0xebc1de84ef00ba 0x15ac0f889a9071e 0x7f438887650eda)) (q (w 0x1e4c3c5878903f6 0x23b424786510bd6 0x16e431e864d125e 0x15743f284bf0b9a) (w 0x2ce43d2892b0b22 0xa5c5c285e90b72 0x235433e89330f8e 0x9fc16081c30d02))) (q (q (w 0x93a055c0630c5e 0x29c4bd41f183aa 0x884540818112f2 0x202c2c581e102a2) (w 0x209c0808523075e 0x90c16888bd03e2 0x17dc45185cf0ea2 0x2ac49686310232)) (q (w 0x28543e387e5097e 0x119c2dc8b851086 0x19f446a8933052e 0x2154247864d0d02) (w 0xb0413f80630c5e 0x18b403189e30386 0x4662d281188157 0x12520e1c2510bc9))))) (q (q (q (q (w 0x3fa0f8c385070e 0x185a07dc88101f6 0x2d5207fc3af0926 0x23c13d424f81f2) (w 0x15c42bc849684f7 0x10dc43e427f9302 0xe1607c83d88583 0x22da0a4c4bf0291)) (q (w 0x11e44334387817e 0x1c5415b8580877b 0x167442842b78eda 0x16b42c5443790c2) (w 0x39c1644493878a 0x13be47c8650892b 0x2be22b8c3790cd1 0x17d42c24579872a))) (q (q (w 0x17ae0f085548b03 0x161230bca1d0909 0x109403a47158b52 0xab450b8664884b) (w 0x1e9618e80cd0a32 0x2eba3efc6451091 0x11c436587410e96 0x2b7454447e18966)) (q (w 0x5ec0ad47ef819a 0x1fc60cb80b5060a 0x94c1268179005d 0xfa41f6838d0476) (w 0x18b42528b8b0bca 0x2d40cb87f10cd2 0x9e4126c4a902f3 0x9e40cb84a887d3)))) (q (q (q (w 0x278c031894107db 0x249a40ec6250aaa 0x1554055862f07da 0x20de349893e87db) (w 0x1674277484991ae 0x21ac49d80c100ae 0x212e40687e7122a 0x1efc4258467106d)) (q (w 0x65c254863911ae 0x18bc1f6862d0a0a 0x73c0e9881d0156 0x6a42a881c903aa) (w 0x93441b43ed8aaa 0x5ec33485e50472 0x18b4031840d0a0a 0x154423481e908ce))) (q (q (w 0x20761f6855506d2 0x5e4425c24102b5 0x9e40bcc4a9016a 0x154423383ed081a) (w 0x20da426c55503b6 0x119c40e884d00c6 0x3c445b481d8aa2 0x213633e893e906f)) (q (w 0x5e42aa485780c6 0x9320bcc55108ce 0x9e40bc81e1108a 0x1554206881d10ae) (w 0x5e62a8846707da 0x22d444d834d137d 0x7e4340881f01ca 0x104c2c3802f0412)))))))) (q (q (q (q (q (q (q (w 0x18c41e686030c02 0x4d40ad86690482 0x2d43f8810b0262 0x9e40af84a91716) (w 0xe9c0ed8b4f07da 0x15540f1846f0c5a 0x11ec20684110aa2 0x1a0446b40e582f2)) (q (w 0x18c5a780e50263 0x4d631c84ee81cb 0x229402b859d018e 0x1efc3f389151276) (w 0x2bfc0fb824283c7 0x2e2c08b83d10b0e 0x180c30084a9094a 0x5440bd86690bba))) (q (q (w 0x15442aa841104f2 0x78a0bdc14f07da 0x18c40bd886b00c6 0xfb42aa81a903d2) (w 0x18b4072817908f6 0x1f8a0f1c55108da 0x1f5a120c4c70986 0x2e2c05a811705a2)) (q (w 0xfb43f382790952 0x93607281e300c6 0x180c30082c70b0d 0x2d43f881170cd2) (w 0x9e40af84a91716 0xfb42a882c78822 0xe5452e43cd8aaa 0x24ec48a80570b3a)))) (q (q (q (w 0x2e0c12683cd0f7e 0x11b40f1863103c2 0x111c2aa81a90c5a 0x39412080630aa2) (w 0x18c42440e582f2 0x93631685e483c7 0x1fc40ad86690476 0x78c13c84a9016a)) (q (w 0x39423781e703be 0x1544206841102f2 0x1792072c3ed0aaa 0x19a411d862d058e) (w 0x12a405a87f102b6 0xfb42a88555081a 0x5ec237417984f2 0x1034208817903be))) (q (q (w 0x25020bcc5510aaa 0x39403181790c4a 0x21cc1f4894082f7 0x10340bd84670c4a) (w 0x39403185510aaa 0x78e50c894082f7 0x232c14e809707b1 0x78c09b84a8812f)) (q (w 0x155403180e502f6 0x235434089e281cb 0x3940bc8b4f0c5e 0x5e60558926826f) (w 0x4dc072817b8c5e 0xb1e05588d6826f 0x15543f884a902f1 0xf36072862f0a0a))))) (q (q (q (q (w 0x15542a28693140d 0x18bc4f184671266 0xfa60728551026e 0x96405a84a9124d) (w 0x966413880b02b6 0x9640f0869311a9 0x179411d83e90fca 0x141447f83cd0cd2)) (q (w 0x24cc31689e313ca 0x39409b84670c5e 0x10342aa855107da 0x11bc269817881cb) (w 0x4de072840d0822 0x1cac0968b0907c9 0x14ac3c987910d9a 0x119c429891300ae))) (q (q (w 0x12bc223854f026e 0x1ef40d7864d01ca 0x7843d741378fca 0x1eba09bc1370aae) (w 0x25404f4259865e 0x38c0028027012b 0x1fec11b824b04a6 0x964334862d0bca)) (q (w 0x209c09b81df064e 0x18c40a7840d0822 0x4dc5638178826f 0x92e31688f6826f) (w 0x4dc055892709a6 0x249a09bc62f01ca 0x86c02542598c5e 0x79c5b587aa8097)))) (q (q (q (w 0x18e427780570f7a 0x235431888a3017e 0x86e12589130d02 0x155c3de846d0f55) (w 0x202c10d81a9036a 0x5ec26984cf0fca 0x4de07284af026e 0x4dc27084d702f1)) (q (w 0xb4c098413781ca 0x4dc03180e509ae 0x19a431681c282f7 0xd5c3a888530437) (w 0x216434088d703aa 0x18c23d864d081a 0x70a1e6c17b026e 0x177438d81d506ae))) (q (q (w 0x18e42ce849e87d3 0x1f7444d88db1462 0x19a4185832d11a6 0x134c206868107d2) (w 0x18b40bd813701ca 0x9e40ab86310486 0xc5424f43e9879a 0x10dc41e8845072a)) (q (w 0x18b4318835710c2 0x21443fe82c90c72 0x44c1f481f70faa 0x3941e684d3158e) (w 0xb221e6c17b026e 0x134c08984ad0096 0x2dd417a404b86ba 0xd74164821304e2)))))) (q (q (q (q (q (w 0x6d42cc838684e3 0x255c42987bf127e 0x203413880e7032e 0x1f9c31c893b114a) (w 0x18c4282814d0096 0x39425784110c5a 0x4dc031847b0c9a 0x1eb2025c3cd02f6)) (q (w 0x1ed20a6c1bb0362 0x5360a6881f035e 0x2bda0bdc0131095 0x8140178413022a) (w 0xc1c040862d074e 0x5ec206815b0476 0xd445798242822b 0x220c5308134840b))) (q (q (w 0x4dc5c187d711d2 0x39425785dd112a 0x81419686690c5a 0x2d40ac84ad07a2) (w 0xb440358115001a 0x79c0f0806d02f6 0x18c420881a903aa 0x133c26b84d504f2)) (q (w 0x4d629a80e509a6 0x9c62ee832d0cd1 0x56425683d1040a 0x1ac08a800d016a) (w 0x1b4206841108de 0x161c1e8406b8c62 0x18b400682c30b7e 0xa3c2fd815b06fe)))) (q (q (q (w 0x45611b823b065a 0x340ac820507a1 0xc1410d400d8822 0xd44006815982b6) (w 0x103420884a3022a 0xb440358b6b09aa 0x135c26784d30aae 0x3629a827901ca)) (q (w 0x12b408782c502b1 0x10340358b6b001a 0x134c26784d704f2 0xb4429a855701ca) (w 0x2241428528801b 0x1ac53c82c880d7 0x55c1ab8113034e 0xd441bf406b8822))) (q (q (w 0x252087c2870bba 0x38c0138355000a 0x70c2f28079050a 0x18b4087846f0a0e) (w 0x53c1978b8102a2 0x1034208806b001a 0x133c26b82790c62 0x14d42ab80e509a6)) (q (w 0x614193807e801b 0x18b40bd832f0ff6 0x2443980e30096 0x103400682390026) (w 0x135c26a82790c62 0x4d429a80e5099e 0x250401b89e2801b 0xde0558886804f))))) (q (q (q (q (w 0x12e3de80571225 0x1ae32180f303d5 0x3401bc2d1006d 0x1e629c8bb6801b) (w 0xb4404ac62f1109 0x131c560892281c7 0xe54575410f88f6 0x4d6220860c822b)) (q (w 0x19a20a7c063110d 0xb54235415986f6 0x121c2e686a882b7 0xc2c39d87650cd2) (w 0xe54328849f0f16 0x21e4441888b0c72 0x2e0c0bdc7d701da 0xb2c0ad80e30482))) (q (q (w 0x9040bd41eb85a2 0xb44165815b01c6 0x197406387f882f7 0x6143fd842f00f2) (w 0x2e040f0817b016e 0x3416581eb065e 0x1e6316803701c6 0x15ea0bdc2cb1481)) (q (w 0xebc1e2888d0aba 0x1db435286ed0a96 0x13c02980e701d2 0x194427788b70f12) (w 0x222c16087b10c72 0x784316817b10fe 0xad41b481a903ce 0x131c01b807905a2)))) (q (q (q (w 0x2c8a027c15b01c6 0x2a6455d805389a6 0x134c168800d009e 0x10a027c03700f2) (w 0x20144e0838b0f92 0x134c00880150016 0x176c0ac884281c7 0x2a643168b3102b3)) (q (w 0x342c686fb1576 0x1e4269815b05a2 0x13c3eb400d806e 0x2212006c2d1001a) (w 0xb4c0064037829e 0x13e3db8a26801b 0x248203ccb2f1689 0x130c35f867d08c2))) (q (q (w 0xcbc03c414f956a 0x2ab455d40798616 0x53c3c986af00f2 0x18b407640798876) (w 0x2c34175889500f2 0x79426b85550a6a 0x21e4006887b110a 0x1e616e809508f6)) (q (w 0x248204ac53501c9 0x21b455a84c30cfa 0xb9c03c40e5853a 0x2a641738aba80f3) (w 0x1e402984d7012a 0x14ec08b407983ca 0x1e400684a50956 0x53e26980950f92))))))) (q (q (q (q (q (q (w 0x420adc4c7116d 0x134c04a814f167a 0x266c0ea8116829f 0x53c007841500a6) (w 0x134c04a8079001a 0xfd41bc8846829f 0x134c54c845b007a 0x131c277417b878e)) (q (w 0xf1c26984aa83d7 0x914042417b82f6 0x27c43708a5712fe 0xa743ef87090e1e) (w 0x3c41a686310f2a 0x1d6c40b8797002e 0x5ec3c287810e66 0x7540f381e10a3a))) (q (q (w 0x18bc54c845b0aa2 0x34000814f082e 0x194200bc4d300f2 0x2c00b4085898e) (w 0x29144cd4017802a 0x25400b414f80a6 0x1408b401789a6 0x81637d801682f7)) (q (w 0x2ac10dc67912e9 0x4bc010848a8473 0x1cec3ae86cd018a 0x74094428f8eae) (w 0x132c0c9401d825a 0x44c10f82c8825b 0xc44ea419386b6 0xb0e5908129025e)))) (q (q (q (w 0xe02162c1e7014d 0x841ee42cb8646 0x4bc24584850062 0xe3425242d38252) (w 0xbae2618b2c85bb 0x4da17ac2ed0e69 0x19e449443058a6e 0xcb633d88d4860f)) (q (w 0x10721a8c29d0e45 0x14ba1aac5451436 0x2ac45243578c3a 0x2400982f486b7) (w 0xbd643987d5001e 0xf7a1aec6810ebd 0xbd21bcc4350766 0x4c007800906ba))) (q (q (w 0xe0623a848485eb 0x24321d9c43907a1 0xeec17a43cd8cfe 0xeee174883885eb) (w 0x2a6a1efca6909f9 0x1a143af43e983aa 0x3c00480130776 0xfb623180a88777)) (q (w 0x187420eca090ad5 0x128e29784358616 0x241dd867d1219 0x12921ddc00f0026) (w 0x19d43b044e189aa 0x2e406286a48a53 0x1a141748ad68173 0x104c207867d0f72))))) (q (q (q (q (w 0x31639a83bb0816 0x2e2a2a5c5391715 0x2ac4ba454f8a6a 0x161e2368b6c8af7) (w 0x40658b5101a1 0x2c06240cb856a 0x1ba400a80d1900a 0xf7c4bf459988b6)) (q (w 0x1fba1efc4b708e2 0x172424145bf863a 0x1602241c73b0eca 0xf2c54745818796) (w 0x1a4e26686508b93 0x1d945bd8435090d 0x14d425444358e76 0x10e1e280428dd3))) (q (q (w 0x1d12376c62501a5 0x16c430847238bbe 0xf0400545d78bae 0x18b445c43c18f92) (w 0x2dc455084968e67 0x1fe239ac0f91302 0xb7222bc46308ae 0x4462548111021a)) (q (w 0x25454e82f70ff1 0x115423087f885bb 0x13841d985588f2b 0xece26a85390a96) (w 0x115c40d81af0f65 0x6a42aa855b0a76 0xd6c1674457812a 0x15660898aa689c3)))) (q (q (q (w 0x1fe21dcc3b907c5 0x12c459b43e3967a 0x163c57545258a4a 0x1eb652688b08f2f) (w 0x9ba3d7c32106fd 0x9be190832b0bee 0x1fe2190c45d1555 0x172402182750742)) (q (w 0x1174319816a88bb 0x18cc484445d899e 0x18cc45c445d88ba 0x117633f88a708ba) (w 0x1ef602a80510d3d 0x109c1f786330755 0x19ec44d43ab891a 0x1b0458d43ef8f5a))) (q (q (w 0x277434088b0884f 0x1645d446c18cb6 0x1634360889b052e 0xf1443c845d0e66) (w 0x2774458816b06b6 0x2520b5c62d0cb6 0x11761ad88a709a6 0x78459e8a990ff1)) (q (w 0x1b061ad84d3012a 0x131c5c188371035 0x18bc22d88a307d2 0x18fc269845702d6) (w 0x1e43ec800d1132 0x196c4ee88b106b6 0x19fc458416b8d82 0x1b06340889a88af)))))) (q (q (q (q (q (w 0x210c1e0416b82d6 0x22c40b588a68e67 0x11741f1865b13ba 0x5ae1ad88a709a6) (w 0x115a1f1c29b14a1 0x5ae0b5865b13ba 0x2e042ee86c30691 0x16842c043498e42)) (q (w 0x117602f8ad888af 0xfba2c0c29b11c1 0xfbe0b588b30cea 0xb3a0b5c16b059d) (w 0x2ea445845a18c5e 0x18a42d088b08e43 0x170e2e189a88b43 0x1f2629a85390ff1))) (q (q (w 0x3343f7ca1d145d 0x1d5c39d875d0d5e 0x9de13b85fa8fe3 0xea6015842d0751) (w 0x1f92216c6e3112d 0x1bc43d945fb9582 0x3a4077869e8ff3 0x3be30e884e81d3)) (q (w 0x250a3fdc67b10f9 0x19e446c47fd8cea 0x3143bd481d8cf6 0xeee1dd886e8ef7) (w 0x250437a84cd1229 0x18c3f346f585ca 0x11c42df48398fca 0x24d40318940907b)))) (q (q (q (w 0x212e05f89969093 0xae400e803b0195 0x1c4407c81d70292 0x14ba00ec7930d9a) (w 0x1894013403b88ea 0x52612484248197 0x1bd20ebc53b0ab1 0x74c0cd42498242)) (q (w 0xae61a982ca8337 0x10a165c5af0641 0x1674175404389a6 0xc862638b5e85d7) (w 0x120a071c41501c5 0x7c407d4353872a 0x7c632482b681f7 0x39215bc649084d))) (q (q (w 0x124407f40e58c7e 0xf3e25b83ce81ff 0x258a212c0c70869 0x1fda213c9250b2e) (w 0x120e03184358cf6 0x12464b1859112b9 0x22ca2acc06310c5 0xefa2d7c7f7018e)) (q (w 0x1bd62ac80630f8e 0x1bd43e3c6750fed 0x19d446646f580c6 0x218616883be90af) (w 0x20d2433c06310ad 0x8362a289a3041a 0x21ae2a286d30aad 0x225a05dc5370175))))) (q (q (q (q (w 0xcec45983bf05b6 0x21b625a80630cea 0x11ec24786810419 0x21b409085590c9a) (w 0x1bd4433867500c6 0x21be0318b9e90cf 0x19d4440c8970d02 0x2202433c86700c6)) (q (w 0x268c2ab488180c6 0x2e1443689a70886 0xefc34082970596 0x219c2ac84670a8a) (w 0x18c44088cd112e 0x19d424842cb8cea 0x124600c82cb00c6 0x2bc1e784190579))) (q (q (w 0x1d3a433c0f9053a 0xd9c128486d9422 0x8ec05d81e105a2 0xdfc36185428477) (w 0x10340f0826f1712 0x2ba128c6110bbe 0x1b0c459837f0616 0x1ac41a89a305b6)) (q (w 0x177c12888150182 0x12d4238848f0a8a 0x119c2c6861110ee 0x12441df82970232) (w 0x1bd4340886f119a 0x156400c82cb112e 0x832057c0630cea 0x8ec40a80c100d6)))) (q (q (q (w 0x17dc05789a70bce 0xa5c3088b850232 0x19d41df8681112e 0x1934031847b091e) (w 0x642c684b508e2 0x1244165855908ce 0x1112035c6f50242 0x18c43040af88aa)) (q (w 0x1fda106c06310ae 0xa5c17385af10ce 0x25b434083bf1346 0x18f42a2833b0cea) (w 0x15842ac84b500c6 0x83415a80010c6a 0x2cac0318635059e 0x19d4488420d80c6))) (q (q (w 0x1ac00c8063041a 0x1ae33a84268033 0x3b6474829701d9 0xaf2106c31d1339) (w 0x194211dc2fb05f2 0x19f44af42518986 0xbe631681a08597 0x2c9a17dc0ab112d)) (q (w 0xd9e4d98469173a 0x1f7c4a1853b1069 0x18a449b4427870a 0x147432280f9163e) (w 0x25d4222c70f0e96 0x22cc2138369077e 0xc2432f44698fee 0x16d417781ff0856))))))))) (q (q (q (q (q (q (q (q (w 0x134492868512e6 0xcf41858127098a 0x18a449b897f018e 0x63c4f886cb027a) (w 0x1c2438781b101e2 0x109c41a8361134e 0x147429d85350a72 0x191415a836910ee)) (q (w 0xa741538121067e 0x26d44b9430989aa 0xebc1e2896301c2 0x135431384a512ba) (w 0x39c1ec870d0ee2 0x38626a83090952 0x1cbc1ee87bd0771 0x184c239847506f2))) (q (q (w 0x296c0954361898a 0x21c21dcc057089a 0x239a248c471136e 0xbb42d744b58d0a) (w 0x18a449b864d1342 0xc240af4543912e 0x277c16c83b3119a 0x12444a184d50aee)) (q (w 0x288417687f7098a 0x18a449b89250c4e 0x156617488e68767 0x13144c243b38766) (w 0xb6447388cd067e 0x190417687f705d2 0x277c49283b30352 0x23321d9c629126e)))) (q (q (q (w 0x10b4070c2d901c2 0x277c44b82e911ce 0x70422284268bbf 0x46c1f088150392) (w 0x163c4b982d9119a 0x25b409084b7004a 0x24dc313895d13be 0x250c17488e70c52)) (q (w 0x225c1d985df0dc6 0xb6408e411b8a86 0x1c444c8411d800e 0x29ac1ef874d06d6) (w 0xb64466864b09fa 0x194c3138b0f075e 0x277c17488e709ce 0x18a449b84b708e2))) (q (q (w 0xdac002811c86d7 0x1a3a08ec9430242 0x1cec24385671496 0x13409586c713e2) (w 0x11c425b8025023a 0x189c4ae896d1286 0x3844ef8629126e 0x3864ef82e911ce)) (q (w 0x13403b80a10301 0xc2c3cc812b0f9a 0x1b2c0d481bb0222 0x1c3c4c2883509ea) (w 0xcfc184833d0e12 0x189c4ae887707b2 0x13543148937098a 0x1564347864513be))))) (q (q (q (q (w 0x13f203bc0e1124a 0x1c444c0873501fe 0x14bc14e87430e72 0x250c0248471119a) (w 0x38449284c500ee 0x24dc313895d13be 0x14ba024c6530c52 0x1b8a03bc4710966)) (q (w 0x150c08d89630092 0xc244734049912e 0x233417687f705d2 0x277c26a84a905b2) (w 0x702050c049112e 0x24944b981c908d2 0x164c2c78835102a 0x2334012833d07c2))) (q (q (w 0xba416c84b711ce 0x225c4b6842d05da 0x25744ef864d1342 0x191c31489370c4e) (w 0x126a012c0a11286 0x1bbc39c40e181fe 0x16bc3f080770e1e 0x249422782ed0fee)) (q (w 0x19344d0890f12da 0x11c4329862712ba 0x277c14e8629126e 0x156a03bc9430c96) (w 0xcf441a81c906ce 0xf845ca84b7102a 0x1dc2738559085a 0x258c16c88cd0c96)))) (q (q (q (w 0x1240508943004a 0x18a449b89df112e 0x250c0e58834804b 0xb6446680f901e2) (w 0x940738897085a 0x126063852e804b 0x1de44b82e90969 0x25d2050c0570f99)) (q (w 0x225a088c0250032 0x254208dc8cd05a2 0x4764ba81110cfe 0xc4c2754181885a) (w 0x11c432580f91312 0x1a3c0df80c70962 0x4444a8890f12da 0x15640c08897023a))) (q (q (w 0x2772088c897023a 0x47444b811105c6 0x11cc23a8338823b 0xf720c0c48b090a) (w 0xe54245852f0846 0x94c21785e68377 0x260453982bc837f 0x27720e0c64b0e0e)) (q (w 0x19343d6889b0cf6 0xc4e220874e84a7 0x240a19cc0610745 0xb44360433f83aa) (w 0xd9e43c82531162 0xb721b5c2530e41 0xb761b5835b09ae 0xd6e12986c11161)))))) (q (q (q (q (q (w 0x7540ad80f11035 0x2e242ab8a410352 0x22c41b5835b0c7e 0xe8e1b3889904a6) (w 0x17a42c087f91001 0x22cc33985db03e6 0x3c456d86750c36 0x14ec3e4881b069a)) (q (w 0x1b343cf83a30a3a 0x2143c987890e22 0xdac31f85a11146 0x13341b3889906b6) (w 0x22c427082531162 0x14d427043a384a6 0xece1b582531162 0x22c409b862d1485))) (q (q (w 0xf9c167836b04a6 0xecc32887910e56 0x11b43ca87b300ae 0x228426683a3088e) (w 0x94c458836b0c7e 0x22c40b583671132 0x18b4167413784a6 0x4dc12988b11212)) (q (w 0x3d432c413787de 0x281416e82ce82d7 0xd6c1b481370fb2 0xdac2a282531162) (w 0x15c0d78ae8826f 0x4dc33e88ae859f 0xf0209bc2531162 0xb9c4434253882a)))) (q (q (q (w 0x240c12442dd8262 0x249c26589390c9a 0x213416e87e7098e 0x13e0278ab485bb) (w 0xd6e40680cd04b1 0x167449e85c71229 0x1d44316893b0b22 0x221c42c8323050e)) (q (w 0x2d144f8878b0ca2 0x22fc185832f06b6 0x160c49e4287801a 0x183c1d683f7045e) (w 0x1342c6859109e2 0x19442c3846d08ba 0x7e440687bf0642 0x6ac0d786cb0f12))) (q (q (w 0x296438787070d56 0x1b0c41487df01e2 0x19a449d85dd0bb6 0x22fc326885913c2) (w 0x31c1bf8335001a 0xa5c17387e7124e 0xa1e3178887050e 0xa1c09b82db110d)) (q (w 0x19d446b89391286 0x213431c86810cfe 0x18c409b428785ba 0x6a42638a5905bb) (w 0x7943f381d51052 0x96400688bf050e 0x96433f893884b3 0x131c28c8ace84b3))))) (q (q (q (q (w 0xb6e16d8136850f 0xab21adc2590ff9 0x33414e83151362 0x4c61ad813086cf) (w 0x421b5c63f1139 0x2a7a1d1c54f0a96 0x3e41e743b3899e 0xba444943cf96a2)) (q (w 0x250c08e893687c3 0x108e16f813687df 0x2e541e282d50439 0x109e27382e90b52) (w 0x31c28780f90a49 0x11063128614885f 0xba4441444585d2 0xd642ec8998889f))) (q (q (w 0x9ba22ec3750d86 0x1bfc425426f86ee 0x27644444469841a 0x113c1748a7b05d2) (w 0x1822222c3e1088a 0x10bc44244b18a12 0x12d6444888710f6 0x1e92265c34d06a1)) (q (w 0x1ffc2e684e18cae 0x185444481e11672 0x225c44285b506fa 0x7843ff437d853a) (w 0x11c425b84b50b7e 0x21ec14e8885110e 0x18941be887a89d7 0x18a416a8445089e)))) (q (q (q (w 0x184401c860886fb 0x108c174837c8073 0x108e33c897286fb 0x20c21f0c37d07c1) (w 0x18bc431444594b2 0x2892278c4c71266 0x6b413444fd8a6e 0xd2c13085ef0416)) (q (w 0x2a640a78804835b 0x53e269809503aa 0x2540298aad1009 0x754222426189a6) (w 0x18bc49982610352 0x1f7c0a7883084c3 0x1bf438187070d96 0x24cc18580c712fe))) (q (q (w 0x2ac49f862f04c2 0x13c4431867f129a 0x53e1f0892112e2 0xaf411d825f0319) (w 0xd943f9418d857e 0x53e1c48573029e 0x8ee2d283c51621 0x986168800d1655)) (q (w 0x9a609b8a4115c5 0xfba148c2910e45 0x14d45b143658cea 0x105637d84150713) (w 0xb12132c4dd04c9 0x19fc44442c58536 0x9660558258888b 0x137616882610889))))))) (q (q (q (q (q (q (w 0x1202278c0ab1271 0x2542134c2a704d2 0x13142434481804a 0x1aa445d8acb148e) (w 0x156a284c8c3148e 0xe8455d452588c6 0x150e33d84808a6f 0x21f42a5c67b0049)) (q (w 0xb6416a87290c4a 0x152e312854a8ab3 0x15643948a33116a 0x1564519860a8ab3) (w 0x15622c0c2d90ae7 0xb542c0887d0d0e 0x97c28d45598ae6 0x15ce34889ca8a37))) (q (q (w 0x40e08183b7092d 0xfe42c4834507f5 0xede3268572868b 0xbb433d86250fed) (w 0xc7c1fdc64d1396 0xa427b8180863f 0x1cec0ae81ef03da 0x150a014c2b50002)) (q (w 0xc7c43e81818c4a 0x7b621683b707f6 0x7be44183951109 0xff20f6c62503d9) (w 0x264588431f88be 0xf2401f83f88133 0xf40238344807f 0xd1633d8514808f)))) (q (q (q (w 0x34600a801101a1 0x222a1dbc1df0a49 0x4da1e4c8930b36 0x132448943fb8c56) (w 0x18c46b43fd8982 0x1364492442d91aa 0x138c492445f87de 0xba4442445f88be)) (q (w 0x3be07789fa8993 0x13de38786cb0255 0x4ac3a0803b0f79 0x13d44bf86c70e06) (w 0xee06382b50002 0xfba28ac1d516f1 0x872292c6250cf2 0x156415a82e9172a))) (q (q (w 0xeb401f45438b52 0x8842c54005800a 0x18a4002821d007f 0x16a42ac82b50c4e) (w 0x149433d88d88ae7 0x45a292c62507de 0x149428084a50a7e 0x15cc58780070016)) (q (w 0x1c54589843d0a86 0x7b40908559056a 0x16a43138629000a 0x97c019896e800b) (w 0x1c4436689910256 0x28b418d83110e9a 0x11c425b83df0936 0x24a432580f9018e))))) (q (q (q (q (w 0xce14e89391292 0x12d221ec3690a49 0x10f446a84b585d2 0xfbc01982b5085e) (w 0xfec1d783c50c4a 0x10f62bb855903da 0x10f434884b511ad 0xebc1e283ef0066)) (q (w 0xad42bb8629000a 0x18940f6855907f6 0x124c11082aa800b 0x1600286290a4a) (w 0x4842ac82b505de 0xce1fd82a703da 0xba4110c625112d 0xba400240338066))) (q (q (w 0xaae032831e800b 0xf8218fc0051111 0xcc1ea843d8d1a 0x156415a82ef063e) (w 0x48400283fb054e 0x3fc39a400583da 0xf7c4bf86fd0e0e 0x382019c4b7053a)) (q (w 0x1d0c39c87111302 0xcc33084851526 0x11c425b864b01f2 0x152c46a88d7018e) (w 0x16a40f68559053a 0xfec3128005004a 0xfc08440e18c52 0x9d404c8629161e)))) (q (q (q (w 0xad407083c50c4e 0xfe00285a90ab2 0xc2c2e9827706fd 0x11c425b83df061a) (w 0x221c44280f9053a 0x940f683fb09d6 0x17fc31484270c4a 0xf0c1d783d507c2)) (q (w 0x156415a8b95043a 0x16a4002803f05d2 0x22141ef8886800b 0x1a4421e88d6807f) (w 0x117c26c84e71272 0x2661ea8625000a 0x117c27184e7060d 0x3861ea8625000a))) (q (q (w 0x222401983170ea9 0x7b42ac80e1085e 0x1422f84e70b52 0x2641fd83d50c4a) (w 0x15c1f088d2800b 0x199434686910292 0x1a6436886b70602 0x3ac07a801b0006)) (q (w 0x4a4411817301e2 0x1b2c356879d025e 0xc7428987030d5e 0xa7415a8001041a) (w 0xfec05f80050ab2 0x1522019c1ed0372 0xf6c1c889e70a42 0x4bc094848b00aa)))))) (q (q (q (q (q (w 0x436587410eb2 0x24940f68559056a 0x266312896d000a 0x2643818b470d35) (w 0xff401989370a22 0x18942ac829d0372 0xfec0f680bf000a 0x209c26a8b788067)) (q (w 0x289a04cc929124e 0x51c11982ff0422 0x1b3c375814902ea 0x1c144f3869d0d72) (w 0x186423987a50c4e 0x14642df848b0c26 0x3ac07a81a90132 0x11a4095812f01e2))) (q (q (w 0x1415a80010aee 0x1bf4383831d017e 0x1c0c3a086ad0d96 0x18940198481041a) (w 0x7b42ac83fb053a 0xbfc2bf8a268133 0x5cc36781470466 0x3c407a812313ce)) (q (w 0xc7405f82b50002 0x1c0c35686fd0e0e 0x2642070c29d041a 0x8407082bf0a36) (w 0x122c309847308ea 0x42bb85190b7e 0x1bf438380bf056a 0xa7410687030e82)))) (q (q (q (w 0x3860f6855907f6 0x3fe44282e90659 0xcc240809901c2 0xf6446a40998c4a) (w 0x15641fd8ab305d2 0x3860f68125000a 0x1417483d911a5 0xa7410686fd0e0e)) (q (w 0x220c0f6855907f6 0x49407084c50213 0x83437e8707000a 0xa7431280330902) (w 0x2640f6855907f6 0x426002810881c3 0x39c07881cb1049 0x131448a89170212))) (q (q (w 0x18940198481000a 0x26604c81ed0ab2 0x39c07881cb104d 0x2352084c55903da) (w 0x49c0db81238992 0x26449489270212 0x83438186cb01c2 0x156414e80330902)) (q (w 0xfec0f680bf0c4a 0x2224174881c8067 0xce31480328133 0x154a070c005089d) (w 0x118407881af0792 0x206453087b1088e 0x13145bc83b70ab6 0x2aea084c88b072a))))) (q (q (q (q (w 0x78454f81090876 0x1ffc26a81ed0ab2 0x189c17480e11112 0x38431484c881c3) (w 0x42633d880281c3 0x15540d48a5905c1 0x29641db814c824b 0x14ec29a881f15ae)) (q (w 0x234c46a84c5024a 0x7b42ac85c90cf6 0x42426a800507f6 0x18a407086250902) (w 0x189440e84808213 0x299c0708109024b 0x38651b80338066 0x250c070867b11ad))) (q (q (w 0x832019c6250066 0xe62070c0bf0866 0x19dc03b41098356 0x299424040778c4a) (w 0x16ac44941278c4a 0x126a0bac0770b46 0x1d1c3a0812b1572 0x1cc439686230d9a)) (q (w 0x18a449780c708e2 0x3e4325829d0b8a 0xcc25e83fb0ab2 0x189c0df421183da) (w 0xa6423686110152 0x18940f688850096 0x12e0268629000a 0xd1c1a5831b12dd)))) (q (q (q (w 0x1c0c5a882bf12fe 0x6a402587e10e1e 0x15dc095812900a2 0x192c14e82b50002) (w 0x12f41fd855901f2 0x195c10881ed0066 0x31c07f404b824e 0x49c0f683fb0096)) (q (w 0x14b4014404b8c52 0x11c42978b1f08a6 0x26041c28123018e 0x1b1c362873b0e0e) (w 0xfec2bb86290096 0x12f42ac80f90c96 0x49c32b821103da 0x49c53380990066))) (q (q (w 0x224c17483448053 0x5d409380770052 0xce1f087528053 0x49c03b80050052) (w 0xd441b78398800b 0x47406380f9062e 0x26d2014c4b700c6 0x19dc012404b89ce)) (q (w 0x1dc33d88e280ef 0x24ea03bc02505d2 0x234a04cc82d0a76 0x1da054c2e90f1a) (w 0x8a455740778c4a 0x10fc2218b1310d2 0x2ce207fc4670812 0x283c13682370bce)))))))) (q (q (q (q (q (q (w 0x48e2338b130e9e 0xb8406384030fbd 0x152c45a87dd11aa 0x13429d81e902ca) (w 0x10ac5c783d30556 0x8f411f8b39040e 0x283c1368273046e 0xb8c09b82d905da)) (q (w 0x48c19c89d90352 0x17fc1f086250c4e 0x119c27385b7000a 0x8a40ff412780ee) (w 0x596233860f10da 0x17f41368127023d 0x1407f862702ca 0x189423384e70b6e))) (q (q (w 0xc2207fc62900ee 0xa448a86250cf6 0xb6417188bb026e 0xf8446982ed0fc6) (w 0x18a448980770bfe 0x17fc01940ff81fe 0x135448a8063004a 0x18c33684df1226)) (q (w 0x135426f89151226 0x4dc01488d28067 0xb6417182e91176 0x115418940299226) (w 0x1894252815f0812 0xa448a80a90b6e 0x158401980ff000a 0xa417687e28053)))) (q (q (q (w 0xa431389188053 0xce17487528053 0x1514019862f0901 0x12c03b40298052) (w 0x1202014c02901fe 0x14fc09c40338cee 0x1de12686688097 0xe5c38186bd0d41)) (q (w 0x12443f0820b03de 0x31c188831b145a 0xdc01f84710222 0xf54447887f110a) (w 0xed407c829d0c92 0x19a444b403f910e 0x45418585cd0cc6 0x1cec3b284f50916))) (q (q (w 0x2222054c0c70b26 0x145440c40ff8882 0xe5405487090fbe 0x2a626a86271116) (w 0x18bc44280371566 0xdf41ea8005111a 0x19344e580ff0bfe 0x4dc16a887b06d2)) (q (w 0x2a401f403785be 0x14446847b098a 0x272c07f85ff06fa 0xb5443d83690c9a) (w 0x2aea01fc2df026e 0xb0407b82f70f36 0x2aea054c3691032 0x2a7c07bca9d05ee))))) (q (q (q (q (w 0x2a143ff888703c2 0x1c3c4f8874b041a 0x137c05487df0e12 0xdc44b803f110a) (w 0xb7c43d8137053a 0x19341b482d51396 0x17fc1be8005111a 0x19dc110403781fe)) (q (w 0x80201bc0371126 0x213a01fc6a50dce 0x1ea054c39d03fa 0x4aa03dc1dd0536) (w 0x20da07fc0550186 0x3c416741118c7e 0x19d417d411f8c7e 0x49e01b8895110e))) (q (q (w 0x119c09cc4d30ab5 0x14dc021415f824e 0x18cc432805b0a6a 0x2540ac8aba80b7) (w 0x16c4428287112e 0xfa440c834d0b1a 0x21ec093846709a6 0x6a401b889504c2)) (q (w 0x7843ff81e50fae 0x21c0ad405b82be 0x1f5c01b88950c72 0x22143178b2a810f) (w 0x1f5c078805b010e 0xdc44a826110f6 0x119c26983e91032 0x6a40f281e1024e)))) (q (q (q (w 0x16e09386fb02be 0x29dc0be832b00fd 0x295a03fc40d038e 0x1abc30f861d0aca) (w 0x31c3c5873b0f26 0x49e06382d2810f 0x24120acc0370ff5 0x56444b415b8a72)) (q (w 0x1e459541598c4a 0x22520afc159112a 0x17420b2c1590d02 0x3c4378836b0b3a) (w 0xb0426687ff0f62 0x3dc44181e103ce 0x3404a805b10f6 0x19f43eb88971126))) (q (q (w 0x59443e815f0cea 0x107202dc159112a 0x1e2c18580f78eca 0x194404381ef1076) (w 0x222c04e829d018e 0x21ec318862d026e 0x18e4340887d001a 0x1f5c2698883095e)) (q (w 0x16c267888509ae 0x2ac4438159112a 0x56444a8675112e 0x56444a405b888a) (w 0x18dc09b405b80b6 0x5661668136813b 0xbc20afc2a705e5 0x268409b4165854e)))))) (q (q (q (q (q (w 0x1b6153806c826f 0x2e0a0bac2a71685 0xa9c181417d854e 0x37e15380de83bb) (w 0x14220f3c2a70b5d 0x283441f41ed854e 0x188452b41ef873a 0x81e010801f090e)) (q (w 0x84649a80051259 0x212a10ec29d16f9 0x13dc15f422180ae 0x8f62288598846f) (w 0x204a11fc4d315d9 0x374158424d83c2 0x18a433a895a84db 0x9ce319862f12ba))) (q (q (w 0x9de06e80d70815 0x239c314867511c9 0x2a4411e42878c5e 0x11aa11ec4d309ca) (w 0x1d2214dc2d504c2 0x18bc14386290d02 0x1a04143429b8536 0xa9e20a838a850f)) (q (w 0x243433a862f0ec1 0x17fc06842ab8c52 0x219416540e381c6 0x9d429a862912c2) (w 0x18bc33a896284eb 0x1bec13a80e28563 0x18a4158896081c7 0xfd401e877a84eb)))) (q (q (q (w 0x2bd41e2823d0162 0xe8413282750086 0x38e26980e308b6 0x8f61e38b150955) (w 0x25c213ac86310e9 0x18a4317827510be 0x4fc3b885c284eb 0x63c38681fb0282)) (q (w 0x1f7c07881ab0d56 0x20d43fb8815069a 0xa742c8863b0cea 0xe3209fc00110ae) (w 0x48406d80d505ea 0x37406b85288283 0xe8411e82650c5e 0x102a158c4d308b6))) (q (q (w 0x48406d80d505ea 0x12ac27280de8583 0x4fc29d871e8597 0x105c14d82cb075e) (w 0x9cc05b809d0c5e 0x116c1d0823d0582 0xac4071826509a6 0x20cc19f88e4827f)) (q (w 0x1bf438387df0cf6 0x9b4409829d041a 0x4fc4ba87f51196 0x274314862f0536) (w 0xe8411e82c104ea 0x4fe13284d308b6 0x4fe09f851d0e3d 0x37c0cb85050015))))) (q (q (w 0x155409f86fb154e 0x1ba412984aa832f 0x134c37d83a3022e 0x94e09f829b047b) (w 0x2c44cd86e90029 0x272058c13f09a6 0x2c4129853b032e 0x4cc546409d89a6)) (q (w 0xe2c2558b670c52 0x134c1d181410ef6 0x36c09f85770c66 0x38c09082f501aa) (w 0x163 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1805979735667294212),(2,2040039),(5,119860593524869),(6,139103321989303),(8,119860593524871),(10,119860593524883),(11,76472860093845647872565441),(12,123703179010133),(14,62642323690829946512849009698731687961),(18,138555177050236),(19,139104865665144),(20,136904298537032),(25,138555176132704),(26,307041169819187842248950194204),(27,16711688360),(28,72846488539945769561882798),(29,65964988032099558292952864270363861014),(31,51177306289149382257757807293560307716),(33,8892371098751414640836),(34,75264524615069674141974592),(35,574474001738252496559116836999),(36,841829755338013664344149499929),(37,120410953179295),(39,299617156656059776273589116966),(41,1013428127551529120),(44,5132046386948807711423298992128176),(45,168),(49,16979255381),(53,1135033563357323369),(54,954848893111279669),(56,9150598493085333971064),(57,1085495069048692902),(59,1139542660811817132),(60,1139534415212847257),(61,72845455400660107969831048),(62,6936754982421794029701),(63,66195809783272061550067844),(66,13872496543862660702233),(67,113944985186886436371472409),(73,4888617854601157618102646177259670),(74,1139534415481471191),(75,614073270037942501373718536214),(76,8412728730129971986462),(78,68010010412651818203152533),(80,9297807599670575439881),(82,72845455265533977341075596),(84,257522057164249040121491521541),(85,2072663),(87,72846562295392469364818062),(88,8302003224200661377173),(89,84628054292730935486103572),(92,14942245541958624911366),(93,1013430326641549469),(94,389329884951174371177438964367626783047694),(98,80273342496881),(100,11363649242107862032389),(101,16980295800),(104,131956026753228),(105,139104864895076),(108,1013431975841890449),(110,972894630990553221),(111,5756068781163868618805),(112,309511608144956658305802092552),(114,4868273517465958402807220958306326),(116,14647012049144898576388),(118,8412616123651780976745),(119,2109620689267213655194331299217428),(123,126039851594060299825332292),(125,8052963399303364421297108674666500),(126,74961702787801061480702072),(127,84628054328772926644600837),(128,3247018808627060711455),(129,103366625961301252696891399),(130,212945636025492529259076435972),(132,1785000614550746757140843417747476),(135,1117002664724045849),(136,299612924825246679430783508500),(138,107598382910852910686052425),(140,1085494517682479280),(141,138551418126390),(142,138546787311701),(143,299612924825327756868459896849),(145,41875570502413029924815108706328477897),(146,136904231616608),(147,462830544142492007919551003600233055911961),(150,1117009262330716185),(152,14362288214),(154,8892393607403165769904),(155,8322482228),(156,1013428127618637984),(157,119687567270473414545522717),(159,1013428127954215113),(162,1085491220153884817),(164,1207024624592855044),(166,864777999537676313),(167,131954348261448),(172,12282306612),(173,1085491219751690447),(174,126035018231857714196570165),(175,1116992774421545013),(177,72845344589573134576918664),(178,1116998272919207989),(181,84628054328774026156212231),(182,8486529217774857560160),(183,93391733318650081631698956),(186,864795044049289269),(188,139102583947348),(189,6715326495144419672197),(190,702645110458195989),(191,1085495618804056136),(192,16710893633),(198,421970740409485156754903997205410333556758),(199,2393557084698662332589892580884502),(201,64986515109848999223640223),(202,76473450461713048511201437),(204,31133086873891925379137543),(205,8301967182756440096913),(208,1035953272043544681),(214,8620910540316193182620555850170415),(221,462802131894104388263474821567616265535492),(223,138554371768461),(224,124824837894019089818902550),(225,72544293960501566989910176),(229,1121520016703086742),(230,1067476821644779680),(235,1013428127954034847),(236,14610298722576773791788),(238,7084410015748688412725),(241,117658012811350),(243,9297843628468399939605),(245,299617156656046248980019052552),(246,3969995467244518207950618219829723208377344025),(247,841892317728807579767195992069),(248,8376907544552654404374835960995895),(249,1139543210634780829),(250,67132261031769992436841700808414363654),(255,72846340934460285912645768),(256,762659319474357768217977626628),(258,9335065929424383320257),(259,6896781862905271955110301253312517),(262,11363757328498918924313),(263,1324087980348203014),(264,116556286443604),(268,1044962121572753543),(269,138555109081185),(270,11363577188362450542621),(272,84628054328772926913060881),(282,1806001728584532012),(283,2393542227302386202213211216969736),(284,136347495702615),(285,72846304000439192561197189),(286,557138004968402315687507460242),(287,70126220946838673564442760),(288,900803496478711893),(289,102266259734690),(291,170158465513752715301670901531484764012566),(292,1117010368754556953),(293,9335007374377319473236),(294,9150598476589773553692),(295,693273021577825671729526317081),(296,13872496543862660702281),(300,139102583791737),(302,14905446626656480772125),(304,123708011634809),(308,4300257099864993048043846396747798),(309,869298093920936096),(311,5111763977345377460464585245212829),(312,139104395731117),(315,534854479835249140576971563142),(316,123709756727450),(317,71938724074897649618436255),(319,1022570210552941657016003649558),(320,869296994543542434),(322,869296994543485073),(323,14295761017),(324,1117002665260949529),(327,106691098178264085825789957),(328,8892375591354986143917),(329,1387141674538803220),(333,15101239479),(335,1022569303526508530567682924548),(337,869283245211238424),(339,4888617852485020974495220599144580),(340,841827035254919523731119710245),(341,117107787350148),(347,886458763716739102561779728391),(348,1139516821147476115),(353,462830544142514292049294672050548166041620),(354,72846082603469412171366536),(355,139102583783488),(363,136349710483510),(365,12953395252),(366,2072628),(368,8301899612812734611484),(370,1117002664724062233),(373,99136381775375726545518600),(379,1085491219751608480),(380,1139537162984693865),(381,11275305047),(382,122060489056413),(384,1270082716897075218),(386,9335065931620386021460),(387,123159530414164),(400,84629271867924987003453448),(403,1085491220153868433),(404,9334917258952988762176),(409,11363577191111229612061),(411,2150098844510337046311130433110020),(413,3247018816873397919775),(414,292180448775620523464566497305),(418,16107700349),(420,76473450290559219771105437),(424,26296424243129542303227924),(425,1032473428561973812063675949092),(426,16107700321),(427,102762421355451116505604116),(429,117660697174102),(430,864771401797632121),(431,72846340961465389056073890),(432,267917366081851534907446259885672749303423917843750916),(433,105565935476894),(434,138552828133497),(435,210469454010727376716709494813),(437,1265578022724632631),(438,16644964449),(444,59489605733910268203474826212166672452),(448,12544200349672429223955),(449,262474421489161483201370275844),(451,2454463747326441646688199405412374),(452,1085491219953017033),(457,13134590742770001485897),(463,30225949719762040749342724),(465,1013428677844238471),(467,1026937276964864197),(468,116561655931021),(469,7969952821472054550660),(470,1026937276964839556),(473,1013430327111753888),(475,1013428677172764817),(476,2292169803339871679418341884330001),(477,1966243),(478,103367511432038939214684179),(479,16913006713),(480,8043748802220925706402),(486,1116972980930379873),(487,160630891486083492514140404995917533618196),(488,1035941177416278150),(491,8302003224201131188381),(494,32039670540121858879045636),(495,26297272838395678129823769),(496,136902150586440),(497,8892199942722308776081),(502,68009641311114617072746632),(503,138552828133500),(504,103367511418528140332621849),(509,2039860),(511,217895582757101217208311398420),(515,136902083084342),(517,923326993851793540),(519,932334193106534532),(521,986377388634980484),(524,869291495843684413),(529,138554572144737),(530,69291140987440520543042371315313319961),(534,1139528367697559616),(535,37782510923167361879416857),(538,138548666179608),(539,1026930677142986857),(541,123709555335328),(550,812122821762932697843544301585),(555,1085494519158989007),(558,596757225119624645330263621791),(576,138555176222816),(577,684594977820909592),(580,1866192158128120523177374324523020),(584,255042247670936173401589596180),(586,104465886920727),(587,12617996333166656798742),(590,10367453008382134755353),(591,299617156656046268773577433113),(593,484618587816944382677111784211198048182292),(600,596758434119235757447298023598),(604,586853704731496090487578239174),(613,26296350433634148340146196),(622,12953510009),(624,4612172453919945277469),(628,136352394838070),(630,16644571233),(631,299617156656059759778901164040),(632,139103255052384),(634,126034243319974085320417305),(638,123709756268701),(643,72544293960492768682025108),(646,103371385288826814867349526),(650,1013428677844148383),(655,2231322579063310946033274303594518),(656,14610298741271156064322),(657,26599578012717785949642777),(661,206716307046488),(663,102762421305909871135760404),(675,84628054328779523714351121),(679,1013430327178879111),(687,3579051193653321211912),(689,557138307346917708243730112532),(695,13134550211474074664996),(696,139104060186785),(700,13134563722822712729673),(701,136347764326487),(702,299612925046756257341651738646),(703,30830043577577798159613956),(714,1080990367829262441),(729,131953610137654),(741,9150485859658302169097),(743,981901280825409620),(747,8892362082205639770281),(754,1080994217999302828),(757,1013431976446140573),(758,105015575683230),(761,13503521126143398363182),(765,9150539907249797234761),(766,131407076245678),(779,841892317396766186440894095380),(810,262470492037476332793527459884),(814,981897982155882520),(841,13872496543862660603929),(842,131957302001805),(844,1751936540138848260),(845,138555176222784),(846,1769950938648330244),(847,1787965337157812228),(849,126033542186047456325828627),(850,1823994134176776196),(851,1008912430745255990),(853,36572293687334791498874900),(855,3547445),(856,15237560108916392214578),(857,26297272815877679992971289),(858,9334921800490532733085),(861,11437481273091007356953),(863,981897982156275784),(865,869299742987010207),(868,123158188204128),(869,3514649),(870,3547417),(873,869283245211238428),(875,3416349),(877,139104864895060),(878,3547421),(880,3514655),(886,16979525732),(888,84628054328759732505067537),(889,1783483730447679532),(891,1819512527466643500),(892,1085491220154351821),(893,123709488226505),(896,3449141),(899,3383607),(901,3449143),(904,3547447),(905,131956428709984),(908,1013431975909269663),(909,16107700345),(910,8892393616748611764393),(914,136904230830144),(917,3514697),(919,14610298737421724516418),(921,42041724001884632882673640584720548002),(923,1026940575633997924),(925,3416405),(926,3449173),(928,3514709),(930,8892393620597171101872),(932,138555109081153),(933,3514711),(936,1139516821281816738),(941,954843394345042004),(943,864771401797632064),(944,1134987379439861884),(946,3416421),(947,3481957),(950,3383655),(953,2941239),(954,307042983687519092713074475045),(955,124825059259460919809728537),(957,131951194325124),(958,963850593599782998),(959,977365238222078024),(960,819735405523927094),(961,1035908187637710950),(962,684627416702812184),(963,1008886589873487968),(971,13134590746619634556996),(975,3383679),(976,136355548954689),(978,37783433354946639397535773),(981,131955623403604),(983,58337681351883070110957725),(987,3088695),(988,1117012568181407864),(990,14647043593583743614985),(995,138548666638360),(1000,14905446627756126617644),(1001,12952993816),(1007,1396146124611641369),(1008,71282244860768930182929207435332861972),(1015,6896781865625465873842090897809428),(1016,106691282645704824800583709),(1027,84628054238688839737745430),(1035,711649014467035166),(1040,113944505508479128345944084),(1052,1139528367697231896),(1053,299617156656059775173943246868),(1054,37782178881774034973245469),(1055,11363649242107861958661),(1057,9335137996365679403184),(1059,139101979844796),(1060,1139547059529613432),(1063,257522057164172478927826354196),(1065,614091105568215147706288701592),(1067,138550679904310),(1069,255043456596755788029891911700),(1073,16913399929),(1077,8302034746648736022556),(1080,103366958002694580072947734),(1082,138555109081201),(1102,1265578023664287832),(1115,299617156656059759778901180436),(1140,1080989268317249641),(1141,8412616104406569263134),(1143,136353804632183),(1144,1085491220154261664),(1145,8412616117600708796470),(1152,1013427028107010208),(1153,1085491219550249120),(1158,1116972980930379896),(1160,9298185943824139755625),(1176,16980475965),(1215,11363577188362450542617),(1216,3383639),(1217,2393542229418190921537392270819348),(1218,2393542236369772647757286555721750),(1219,30225580658762184805892100),(1221,136354475253880),(1223,12617996333166656643094),(1224,11437512784544503603222),(1231,10268639296),(1233,9297884160865784561694),(1235,1135026966690889852),(1238,9150310206077084893214),(1239,2531613),(1248,1035947774888738918),(1249,10268180534),(1252,1866130252360779871084523250941964),(1253,8053587992),(1254,93696104730988573517668377),(1257,106389051204313616998465563),(1258,56494340006368608151984496294695583748),(1261,1387138925356941332),(1264,139104396026044),(1265,16979525716),(1267,14647012062339038109700),(1268,3088693),(1271,3456759802610970293228846808983953707041439748),(1272,3416373),(1274,139104395829436),(1276,2793781),(1290,9335137996364538290345),(1295,1008926177124515936),(1299,11437512784544503603238),(1301,69823436013043914066395305),(1302,217903744076384856869003640854),(1303,102762273731957281459183645),(1304,8412616123095850721344),(1307,136903560536150),(1309,139098422280216),(1317,11363577185613537116185),(1321,10330793722806957973524),(1322,2924873),(1324,26599504225741491178561561),(1327,29319698135447938820988953),(1333,26297272838392927807021076),(1334,227807566732857297717214494740),(1336,1040437078246555702),(1343,1085498367650930864),(1344,113260906135695),(1352,1013430327178879174),(1355,102762421323924269040902169),(1356,1013428677173125280),(1358,8892344072205848141984),(1361,26599504225741491111436313),(1363,1013431976379195542),(1364,138552693170260),(1365,8892375604549595537584),(1368,8892402627797768069296),(1370,1693419987324829751),(1374,10367484548974702526484),(1375,227807566732794247322431291400),(1376,1117009261793714201),(1377,126033763704625420093005844),(1378,36573843362459620236214292),(1379,120410952949917),(1380,8412584580857035210768),(1382,84628054382804577703632915),(1385,9150589481488032718968),(1386,7261716721353962852075719434764389),(1387,981897982156210240),(1389,93696104730988573316341785),(1392,1040453574143418569),(1394,954848886466486293),(1395,8892344070555641061533),(1397,13134568226422474448964),(1399,107598235323386772811522116),(1400,72846340826363998915141768),(1402,1040449725718405270),(1404,1603340298196131908),(1406,626470504595802700874704461969),(1408,8892199942722308792465),(1409,4300257109840254530982206035607577),(1411,11474018942780788867080),(1417,574473094970082798742581878982),(1424,102762421323925919113617413),(1433,12544321949061593341972),(1434,103366958029716727928528918),(1436,8892393620598513279152),(1442,1387141674270367764),(1443,11363577191111095369757),(1444,123709958062113),(1446,3579051193653321211926),(1448,11437373172956055117849),(1451,126035128912322156453879861),(1453,12544222866020157857817),(1457,1085491220154343625),(1460,9335137996365947764900),(1461,1085491220153893009),(1465,68009715161149554038136982),(1472,139104060186781),(1476,1013431975909269661),(1477,122060287959175),(1484,7121262956101197283358),(1489,1013398437112578076),(1499,1085491220154278048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2664629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f43bd846707ad 0x27406e80d70746 0x4fc14d84d30162 0xe94153877a813b) (w 0x4fc04e83a3091a 0x2d4282409d89a6 0x27400a85350952 0x276269813f0df6)) (q (w 0x238a058c2970e39 0x72447840d5829e 0x36e12c821081af 0xafa06ec307126d) (w 0x75c46640e3853a 0x24dc4a888351286 0x207c0eb82c68267 0x22f209fc00d11aa))) (q (q (w 0x24a209fc13f0c5e 0x4cc09f81418c5e 0x239c16882fa8267 0x4ce09980ab119a) (w 0x239a08ec0630239 0x3443d413f8236 0xa5c2d9414f9112 0x21045cc875106fe)) (q (w 0x4fc0a786a7001a 0x64e1468192829f 0x68c12181570125 0x2114216853b0226) (w 0x88c2588a148127 0x177445a82c914e2 0x211438d81930126 0x236445a842d0226)))) (q (q (q (w 0x24e40f847b027e 0x1ed402b832903d5 0x73c0e9817d0fba 0x56404981a90392) (w 0x22d409f88d90c72 0x24e43e88d3103e 0x44c04984d30951 0x22d421688d90a76)) (q (w 0x11ec09f814f103e 0xd041a7834b0266 0x2b0a049c33504ae 0x22dc13486c70ace) (w 0x44e26381ab100e 0x4ce002828711c9 0x239433a862d11cd 0x210c1df413f800a))) (q (q (w 0x14472814d0532 0x1254089414d8b4e 0x19a4401830b03ba 0xefc50a81950bb6) (w 0x18e4422813f11b6 0x22d406384610b4e 0x2b5c0a68a5914e2 0x14ec40f85390a6a)) (q (w 0x239409988d5098e 0xb744734113800a 0x1447281130cea 0x21f400288e50e36) (w 0x27c439d86168227 0x6240c582bc8267 0x1261ee8048827f 0x25420a6ca371281))))) (q (q (q (q (w 0x17540a7c67f0cea 0x626063854682b3 0x1354548854f07a1 0x64e33d811c8317) (w 0x62e00284110315 0xd4a0cac0cf03dd 0x122a0cbc73b0552 0x340af41cf8cc6)) (q (w 0x27a44ed41d38c9a 0x1c440c641d7956a 0x44441d87930356 0xa740788ab503ae) (w 0xde014803683df 0x78c11ec06306b5 0x9644f1425380c6 0xdc3fa425384a6))) (q (q (w 0x94c05587e6806f 0x1e433e803684a7 0xda41ea80d504a6 0xa5c39984b8806f) (w 0x25404e85b90162 0x16c316846709a6 0x94c03c87d5006e 0x2ce41bd8846806f)) (q (w 0x10e2d280430bb6 0x116c1e28a2b00b5 0x16f2058c4d30856 0x12e41fa822d0c4a) (w 0x134c22d842b013a 0x8b62f080b10bb6 0x2b6c2c7877315a9 0x26b44ad8961069a)))) (q (q (q (w 0xa416e829d0cfa 0x2a6401b86450a8a 0xf542ed80d50bc2 0x8b405884d306d2) (w 0x1c0bd403780b6 0xde01b8204800f 0x14e01b857100a5 0x14c00b85711531)) (q (w 0x9a01bc4d3006e 0xf5401b802904b2 0x2cd44a0402980b6 0xd3407240379246) (w 0x1fcc253859f01ce 0x14e42a884550872 0xa8c3f188390fca 0xa42a2843b03ca))) (q (q (w 0xb9c02d40538c5e 0x39603c82588163 0x1f3c0be84a30439 0x2dc1ab417b872a) (w 0x2edc2e685070ad6 0x5ec0f08b81065e 0x1d9451d8561072a 0x1e4c3c586af0e76)) (q (w 0xa43f1863f04a2 0x39441c85390fca 0x14e3178053095e 0x1fac3f684570fe5) (w 0x14c2ce85970b3e 0xa407287e31072 0x16a029c7d30c5e 0x3643e5420585d2)))))) (q (q (q (q (q (w 0x8b652c81a9035e 0xee2128c20501a5 0x1f2c256859b01ce 0x94e14b829512e2) (w 0xf745db839312e1 0x1b2c0ca848702d6 0x1c3c4f8873b0eca 0x31c4b484310e12)) (q (w 0x39c2564265872a 0xdfc134c3351322 0x26b413286450ea2 0xf2c12983690a8a) (w 0x31c1ca805b10e6 0x248c49a810f0a72 0x94431788490052 0xd6413d426d80a6))) (q (q (w 0x94c13685f9042a 0x212429c810f0796 0x16c4198395018e 0x248c128862f126a) (w 0x582129c0530052 0x23c5b981a5021a 0xdfc35a83230ea2 0x19a2047c5390822)) (q (w 0x23c14b83770386 0x26b442485610812 0x21cc41983690a8a 0x436128862f00b6) (w 0x17341f38a550f2d 0x1342ab8669088e 0x15844b885bb045e 0x31c2ae884f03f2)))) (q (q (q (w 0x94c4b08593072a 0x82402d837506e6 0x43419a829d0576 0x15144d682650c8a) (w 0xa4491810f06d2 0x14e40298251126a 0x1a5a0b0c62f1092 0xda432d85450bfe)) (q (w 0x26444f387a902c2 0x164c054810d066a 0x99412989610aba 0xad400089ad0c8a) (w 0x43c14e83690a8a 0x24d406388490a72 0xa449182510c5e 0x43c29c822d00a6))) (q (q (w 0x18bc0148849126a 0x1d6a086c20500a6 0x54c040806d005e 0xa04114808d0296) (w 0x68c0cd828b044a 0x754204808f034e 0xcda017c8550a7a 0x2b944058b03107e)) (q (w 0xd243d5406d925e 0x3ac017835900da 0x48415a800101ce 0x15841d38855099a) (w 0xadc35780290812 0x1c4431781ad0aba 0x1e243b6878f0f26 0x18fc2ce80530d26))))) (q (q (q (q (w 0x1eaa017c29d021a 0x264419a808f052e 0x1c443178855005e 0x18fc2ce86930f26) (w 0x9640ea8053021a 0x87c2c5402f821a 0xf2c0ea808f0456 0x24b406d83cb04d2)) (q (w 0x1e4c3888855005e 0x43431f859d0d26 0x18bc413853d00a6 0x1e4c38887df00b6) (w 0x14c31f859d0d26 0x18b4495402f821a 0x362017c62f005e 0x6ea036c53d03aa))) (q (q (w 0x1cec3b2856b02d6 0x1e2c04381fd0d9a 0xe5404281d70f26 0x18fc417882d11d6) (w 0x122040c0c7099a 0x7f40cb8af915de 0x1d9439d8395010e 0x19f44ac40498f16)) (q (w 0x5ac0248bb7011b 0x20ec0eb87930d9a 0x133431f829d010a 0x2040ea8539018e) (w 0xa421880530c5a 0x206086802f047a 0x23a407685f51561 0x204047c58d0342)))) (q (q (q (w 0x20608680290c5a 0xa4047c62d011d 0x6a406c40ed821a 0x7bc08f81110f8a) (w 0x31c29c808101da 0x196c266802f047a 0x43431f805306d2 0xd427c815c805f)) (q (w 0x7f44ea856b08fe 0x3d42e68919010e 0x20240c68b810c5a 0xa7441d84310a8a) (w 0x1cec3c9871103ae 0x131c042878b0eca 0x31c086863f123a 0xda4029862f1226))) (q (q (w 0xd6014802f0cb6 0x20940da806d0f75 0x18fc48e84c703de 0x196c1b48053018e) (w 0xa4086862f1226 0x2752036c035005e 0x3ac4f389870276 0x13bc1c38031040e)) (q (w 0x1abc39d803500da 0x75c3c9878b048a 0xad400080851076 0x247431f8431053a) (w 0x244c063810d098e 0x14c3178029005e 0xbe014810d011e 0x8bc2368a810589))))))) (q (q (q (q (q (q (w 0x19f402d8921052a 0x1b2c0fc8321009a 0x6bc38786ab0f76 0x163452c87df069a) (w 0xbc41280f1018e 0x19f406a40358052 0xa4312892306d2 0xdfc333860880a7)) (q (w 0x90c36181a10bee 0x9e40ab82710c5a 0x57c14b88430d7e 0x248c01a81d500a6) (w 0xad403189150c4a 0xa4428858d005e 0x248c3f184c70242 0x18c48a862500f2))) (q (q (w 0xd6014862f1226 0x14e014862d11d1 0x55c4088aa311d5 0x9e4138835f05fa) (w 0x18b421b87370a6a 0x210c2ce802f0052 0x14c2c6805b052e 0xa417c80350986)) (q (w 0xa403c8a3b0496 0x36a029c0350b3a 0xd42cb8053047a 0x144e040538c5e) (w 0x2a8c419406d8f72 0xd7c17e81571026 0x21cc3fa8961095e 0x62c04a827904e2)))) (q (q (q (w 0x164c108806d0a6a 0xd4029862f00f2 0xa5c4218029005e 0x14c376805b0b1a) (w 0x14174859480db 0x18b42cd895a8103 0xa4036808112e2 0x9a01ac053006a)) (q (w 0x16c029803505d2 0x14e055814c806b 0xc9c036c5350f71 0x6bc40987cb03e6) (w 0x24d40178a590356 0x1fd401489231582 0x882040c05300f2 0x23e1858813093a))) (q (q (w 0x5141bf86b50f96 0x9c4439853b0d86 0xa44918ac1126a 0x35602980790fea) (w 0x26b406a829702bd 0x151415a80811066 0x18bc029807906d2 0x130c2fd40538c4a)) (q (w 0x90448940818c9a 0x5f43f240818102 0x19a41858b4515ca 0x1e4c35785db03e6) (w 0x18fc01480810ca2 0x209a06ac053006a 0x173c3f283050fbe 0xe54043856a81b3))))) (q (q (q (q (w 0x1e2c3b28825105a 0x24742bc895481b7 0x27842e680db03de 0xa41b4865b0cd2) (w 0xc2c063878b0eca 0x19443c986af12fe 0x3b602980350c7e 0x3c0fb8069045d)) (q (w 0xdfc0af86c30012 0x155c5b586030c0a 0x75429d82710cd2 0x292c18581f901da) (w 0x193401482b512fe 0x18fc32887930d5e 0x1fb2034c053006a 0x90c08a826b00e6))) (q (q (w 0x2e240a885cd0c06 0x5ec0f08b81065e 0x9e4138862d0fd6 0x1f8c3ea865d0a6a) (w 0x1abc017802900d2 0x1e2c3b2873b0f26 0x14c01a863f0ca2 0x1c4406a80d9047a)) (q (w 0xa404086510f26 0x14c31f8035005e 0x14e317805301ca 0x248c49a8ac114b1) (w 0x18940d489ad00d3 0x35601483690a8a 0x18b434a83ed0bc9 0x4ac1bf804d0bda)))) (q (q (q (w 0x1b2c14a8b81065e 0x16c38787cb1026 0x1a43ef81af0356 0x20cc56080c701e2) (w 0xa415a8923126a 0x189431780d500a6 0x36626a851480d3 0x27c020805f0825)) (q (w 0x70c0ce819f095a 0xeec0ab82850d2a 0xec0ec404182aa 0x1c240d380e71322) (w 0xdcc27a82570112 0x104334830b0ea2 0xe5402d80ef03f6 0x11bc13c862d12b6))) (q (q (w 0xeec01a829d01a2 0xa44918ac112d2 0x31c29d80d50aae 0x364322862f126a) (w 0xee034802f00a6 0x1f2c5c0808f0cd1 0x155c01d84630852 0x36449189351582)) (q (w 0xa406a80690a76 0xee1b489cb0c5e 0xc2c197821d0f9d 0x141c05b852e80bf) (w 0x5ec2b5861d03c2 0x1784034c7eb072a 0x1cec02986690b9a 0x17c3f1878b0eca)))))) (q (q (q (q (q (w 0x19443c986af0fca 0x18fc014862f0102 0x178c0344089806a 0x22433480770b9a) (w 0x14c3f187e500be 0x1d9439d87930d5e 0x18bc04086510f16 0x17e01a863f0052)) (q (w 0x15ac02985e10119 0x25fc18586690b9a 0x121c30e87930d5e 0x1e2c3b2873b018e) (w 0x1a601a863f0ca2 0x1f0c564804103a5 0x25640f7844d105a 0x9e403b85e312aa))) (q (q (w 0x15ac03480d10a6a 0x121c30e86690b9a 0x14c01783690cb6 0x1cac3c587650e76) (w 0x1abc4bf830b0f22 0x19443c9805f018e 0x18fc014862f0102 0x57a034c03b006a)) (q (w 0x7542ab846f0082 0x178c4aa81ef105a 0x14d413c866900ee 0xda432d82b501a2) (w 0x31c3268053005e 0x1abc02f897f0616 0x18bc04086510f26 0xec01a863f0052)))) (q (q (q (w 0x26438c882c80ef 0x19a42f084290fbe 0xc2c388848f00ee 0x1e4c357805f12fe) (w 0xa431780810ca2 0x1de01d80350c7e 0x11ba044c1cd0cd1 0x9e433485570082)) (q (w 0x75429d808901a2 0xe5448e81ee8083 0x1e2c3b2856b01b6 0x19440438561018e) (w 0x1a441240898c7e 0x2242e0856903de 0x1dc2b0805b0082 0x31c525897f0616))) (q (q (w 0x14c01783690cb6 0x20432887930d5e 0xd431f80290c5e 0xec3d5803b00be) (w 0x532014c62f00a6 0x5e40148063047a 0x32a014c62f0052 0xa601480e500f2)) (q (w 0xa4017c2db00b5 0x90408787f48053 0x15428b8360806b 0x1d040978a970a5e) (w 0x1da4366876d0e56 0x15742c9876b0ec6 0x12201dc0c1072a 0xe5427a8a4b06f2))))) (q (q (q (q (w 0x1e4439586af0f16 0x15743c98711056e 0x1063c4876d053a 0x12605581310195) (w 0x14e2c6821900b5 0x6cc078834d1305 0x1d44334405f8c8a 0x1a6101805a80c7)) (q (w 0x16a03bc5b100b5 0x164c08a4089842e 0x3ac07a8698811b 0x26616c805a811f) (w 0x5da04fc0c707fd 0x169c02d40c180de 0x3462dc805a8197 0x16a06ac21500b5))) (q (q (w 0x1a243c340d985da 0x16c14b85d681b7 0x3b605887e881cb 0x287a086c2d100b5) (w 0x1fd2087c5410a7e 0x1fd208ac8330362 0x2ba08fc813036e 0x1edc34940af8bea)) (q (w 0xa43c0413b939a 0x8bc02d414b801a 0x1a44102875e829b 0xd74312887282a3) (w 0xba41e641538ec2 0x1d840a9814b0f0e 0x14ec5b1415380b6 0x45e086811682ab)))) (q (q (q (w 0xd720abc0b10ebd 0x1d8433f87870296 0x52c31287b88297 0x103c20587610826) (w 0x19fc11c414b82a6 0x57e312802482a7 0x2642087c53b021d 0x119403d41618c7e)) (q (w 0x38e31f80e280f7 0x297a0bcc33115f9 0x27402c417b8982 0x5f6259849080b3) (w 0x2a2027c63f009d 0x13140c440a9819e 0x7625f801c819f 0x6b20c4c0c7079d))) (q (q (w 0x7b43ed418d8c82 0x11c42598246832f 0x66e1ca811d0b26 0x16a0cec28d00b5) (w 0xa5c02d419f852a 0x68e2d6805a8343 0x16a0d2c29900b5 0x87c02d41a78506)) (q (w 0x196032805a835b 0x16a033c06700b5 0x88c02d405d80ba 0x6ce109805a8363) (w 0x16a030c06100b5 0x1314212405b844e 0x6de33a814a836b 0xfe20a8c1510295)))))))) (q (q (q (q (q (q (q (w 0x2bc2033c4db00ce 0x55a032c0d100ca 0x24320abc14b0d16 0x24320abc15701b2) (w 0x73c27a41bb836e 0x1cec0638395011a 0x2d2404f41c38eca 0x205c0e5853b01ce)) (q (w 0xc5c324829d067a 0x81404c875f0f02 0x52c0a8878709aa 0x143c181570f0a) (w 0x1d7a0a8c1b7121a 0x54426283e10cf6 0x52c06281b7121a 0x1d6a062c1570f0a))) (q (q (w 0x3160dd80c50c52 0xc5c06286b30ef9 0x55c3c282ab0eb6 0x2643c041518296) (w 0x546102875f02a2 0x1df40a5801901b5 0x66155875b018a 0x6600c81511219)) (q (w 0x3160db890d07f6 0x205206dc1a90aad 0x269c3e686f109fa 0x36c22a846108da) (w 0xdac266883512a2 0x25d425f851d0a62 0x36e4a180f90902 0xaba0a5c63d1139)))) (q (q (q (w 0x30e061812b003e 0x30c352896d0fa1 0x18f432887930d5e 0x5464878943097e) (w 0xfbc0fd863312b9 0x55c0a8857c82af 0x1e244c083bd131e 0x12fc0a5863d0ca2)) (q (w 0x1a74375820f1286 0x263c06183bd121e 0x1e4c35787891302 0x12fc0a5863d0ca2) (w 0x107c2b641519286 0xe0c319895d0ade 0x15fc1f7894312da 0x187424b878b0eca))) (q (q (w 0xef4487849908ee 0x1e244c0898f0186 0x18f432887930d5e 0x5444a184bf0296) (w 0x224065814c8187 0x54608683be8297 0x1a920abc467047d 0x12a205cc0b90702)) (q (w 0xe7a0dbc4ad07d6 0x10144e989d507b6 0xc400186d1028e 0x112403a4003815a) (w 0xc29082310a92 0x2d6c517842107ba 0x25fc35b87030e82 0xc408286990d3e))))) (q (q (q (q (w 0x1fc409986c7025e 0x25fa001c0ad018e 0xc0828177135e 0x4cc363812f0062) (w 0x1222001c0ad018e 0x8400d89c90c42 0x1c043f7401b803e 0xc0b986d90e7a)) (q (w 0x4cc363812f0036 0x149c3394003818e 0x289c10082630586 0x1c1c3cf873d0e02) (w 0xd2c06386d50db2 0x25840d189228037 0x8241058a97029a 0x1c2c51389870342))) (q (q (w 0x9741a583190e7a 0x7e418a88e50d4a 0x14842f88672803f 0x865ad8421024e) (w 0x82c0a680cb12c1 0x1c4451381a10412 0x7c3d180210e86 0x31c097804d03f2)) (q (w 0x1a9412e834b0d3e 0x8200fc31511ca 0x1bf4381879f0e82 0xabc00f836c8063) (w 0x1a9412e834b0062 0x8200fc0c70d3e 0x1c24388873b0f4e 0x1410288dc8043)))) (q (q (q (w 0x84513820b003e 0x19fc14e8645062a 0xc3c18c86f30696 0x289c1318672803f) (w 0x1d0c39c87110f3e 0x101420084ff024e 0x6c00f8171028e 0xd2c3678645018e)) (q (w 0x6e18783190de6 0x148403a809b0a91 0x19ac2a4401f8d72 0x1d5c0b8801f0836) (w 0x12143a1873b0dba 0x4bc00d86190602 0x6e3678319018e 0x186413185210ce5))) (q (q (w 0x28bc51389870736 0x1c1c3cf82af16b6 0x1b1c36289f10e76 0x1bcc372834b0036) (w 0x191414e89e7011e 0xc3c06380eb01ea 0x1894473401b8632 0x27e4590401f87c2)) (q (w 0xa010c29d0192 0xe07881b90036 0x6e0ce81a70485 0xaf2018c53900d9) (w 0x9e43dc406d9666 0x19ec30889750bb6 0x23e26a815a80eb 0x26e0d080770c21)))))) (q (q (q (q (q (w 0x392056c0f909d1 0xf142c240c988c2 0x180403140e58b4a 0x1a0446c80e50bee) (w 0x434460406390ba 0x131c392894e81cb 0x19d4317895081d7 0xf542ff83e1129e)) (q (w 0x3ae075892911b2 0x1c4c07ac205129d 0x3d2075c0eb11b2 0x23640758917099a) (w 0x492075c8d901da 0x1a044a780eb06d2 0xc4414940eb81d6 0x416055814e81eb))) (q (q (w 0x60c52c81ab101d 0x3ac08785031056 0x6dc0258006821f 0xb43f4802f021e) (w 0x2c4c1d6877f0056 0x18bc46083d51252 0x1d4426e85dd0486 0x4642fb814f143e)) (q (w 0x4c40ac816d078a 0x183c42e88d9020a 0x1a042c686110856 0x1e34088d90342) (w 0x3c40d78985005d 0x31415c882b069a 0x1344030805d1252 0xfcc1fb87e90f82)))) (q (q (q (w 0xf14121806700ca 0x1774460816d0bee 0x53c27884dd0baa 0x1c32780eb10ba) (w 0x23640d086110c1e 0x13c2003c58d0d02 0x5b2015c14f00c6 0x1c0a7802b0c5a)) (q (w 0x2514316814e800f 0x1c4c00389170b3a 0xae21c8134800f 0x5340498209009d) (w 0x3444f3804d0de6 0x245c45b81eb061e 0xdfc1ca81a90da6 0x21c0ca81a10ad6))) (q (q (w 0x17542ee89450d86 0x21744a488f50b9a 0x1d9439d863f0cb6 0x1c443ef882b0f16) (w 0x25fc122830b018e 0x1e4c3578a4b03f2 0x19a401780eb0a56 0x1e4c357897f0616)) (q (w 0x50401780eb0a56 0x3b40728713000e 0x1dd2003c6c9029e 0x1574046856f06f2) (w 0x32c06a8072805b 0x17606887448097 0x18e30680cb0bf9 0x312003c67f000d))))) (q (q (q (q (w 0x2e0058011002a 0x17430381a70bf9 0x562ed801181a2 0x2354014800d1179) (w 0xa400685b280cf 0x2b5a039c0070e36 0x23654e855b08c2 0x230c2e6893109e9)) (q (w 0x1cec3b2862d032e 0x22ec3ed86510f16 0x270c4108ab48127 0x18b446d8a310b3a) (w 0x19c46984c3019a 0x27d4185808d1746 0x254340815b15ae 0x1c055813109ae))) (q (q (w 0x3da046c2dd00e6 0x1944185878b010e 0x236c518859d093e 0x234c26186390c5a) (w 0x2343ee800700ce 0xb72043c2dd0d02 0x20431c88f30126 0xa403c800d0c5a)) (q (w 0x1c3408067010e 0x1f72033c0ab0262 0x12ac01e875f020e 0xf140ab823b0226) (w 0x134c5b184670b4a 0x1a0456b85db0022 0x4c426986fb012a 0x1c03384670156)))) (q (q (q (w 0x10c00a403d80e6 0x1bec2ad803d002e 0x119c055813109a6 0x18bc039800700ce) (w 0x17640ce8610802b 0x2841f2401780ee 0xefa01ec44708da 0x4444d14043802a)) (q (w 0x20ec185837f0352 0x233431d81e7053a 0x15144b189370fee 0x10c1b48015000e) (w 0x18ec020808480cf 0x24dc3fb88cd12ba 0x18ec09d404192c6 0x258c3fb88cd106a))) (q (q (w 0x1e6017804280e7 0x10a042c01510c5 0x43402140878162 0x260408180c2811b) (w 0x38c5a8825f0f12 0x2ad43c9871101f2 0x78447840938976 0x30e0f087ae8143)) (q (w 0x4c004800f0031 0x19e33a80668033 0x19a035c01500d5 0xd92033c06b0102) (w 0x545544081802a 0x5433a8924819b 0x10c058806681ab 0x19e04280430342))))))) (q (q (q (q (q (q (w 0x104039807708b9 0x10c00a80870cea 0x130c00c806b010a 0x19c19a80d5019a) (w 0xc2c58087cc8083 0x2fc5628221106a 0x1fdc40a87df053a 0x2140218015119a)) (q (w 0x1e4c366871101aa 0x19d431c806b0ca2 0x1fdc1da803c80cf 0x133c098867512c6) (w 0x1cac03385eb1712 0x5400386510f22 0x18e406a80850086 0x1f1a071c04100d6))) (q (q (w 0xbdc00540e5802a 0x133c29c853501d7 0x19d404988cc81db 0x78428e80ed0262) (w 0x394266806701c6 0x35400a80070162 0x10c042804100d6 0x38e267851480cf)) (q (w 0x35400a867500e5 0x2d4442b407380d6 0x1c4403980e30262 0x39426686510f26) (w 0x3540218015000e 0xcd4020806b0c72 0x1ae00a88568083 0x10c03380b10081)))) (q (q (q (w 0x3aa020c08d00f2 0x19e2678a9d0766 0x2572039c08701c9 0xebc01e82eb002e) (w 0x39c0a684ad009a 0x58429d86c30412 0x1f7c19a8835009e 0x7e4388872b06fe)) (q (w 0x75c3c987910616 0x640038ab51076 0x20431c80d5099a 0x48400a80cd03ce) (w 0x68402080cb00e6 0x5e14e8043010a 0x88441a81450f99 0x1c0c38386cb0fbe))) (q (q (w 0xc2c40a897f0dfa 0x10c003837f0186 0x3542668019010a 0x2e2201ec073002a) (w 0x6ac3e6881508da 0x952027ca59035e 0x17642ba83a906e6 0x13c41a86c300d2)) (q (w 0x2c0258535007a 0x5c48880c908ae 0x1cc2668019000e 0x204066801501aa) (w 0x2140d080410196 0x10c00a811b0086 0x29640a888cc802f 0x151400b81a91346))))) (q (q (q (q (w 0x13340218369000e 0x1cc00a80cd01aa 0x741b5824e802f 0x24c55a867101b6) (w 0x133404280070a8a 0x5c23d801501aa 0x244200cc0730262 0x1c03380190c66)) (q (w 0x5e0428017002a 0x3c41a680bf1305 0x6a40f089a3102a 0xda40038545002e) (w 0x35403984cd0086 0x10c08d80150c72 0x10c0178675002a 0x4e44808080802f))) (q (q (w 0x1c00a886308ce 0x296441a4019802e 0x6a406684c70cea 0x640f280e503aa) (w 0x1c00a826100d6 0x148c40a401d8086 0x4c425f8675106a 0x5c130806b013a)) (q (w 0x7840ea81e501ca 0x5402180070032 0x1e021802f003a 0x31200ac08b0015) (w 0x260098009001e 0x1ac2007c3950369 0x37a009c2a508ea 0x11c03083ab04ee)))) (q (q (q (w 0xf1457a83f907e6 0x5e00483a109a2 0x29a00cc0771555 0x560e28163002a) (w 0x2a00ec32f07c5 0x6940b1801508b2 0x16c0bc86c2802b 0x67c563801d002a)) (q (w 0x1dc5b440158012 0xacc4ad838f03f2 0x27c406384f51586 0x6b42fe8a7e803b) (w 0xf616481b30362 0x602020c3890315 0x1d2436d80438d0e 0x2edc00540478086))) (q (q (w 0x13e29d81c901ae 0x248c00786c7019d 0x6402e858d12b6 0xc943e5801b1086) (w 0x27d42ed8461076e 0x2404a815b0f72 0x58c08a8a52801f 0x77c0d2853b0062)) (q (w 0x31c06787cb064e 0xf2c05740198fea 0xbf4027800b0122 0x12c02983270486) (w 0x19a44b080310bba 0x6d4185859313ea 0xe5400c86c7003a 0x134c491862d12b6)))))) (q (q (q (q (q (w 0x243fa800f095e 0x11c343894f0f42 0x6e02187490086 0x156c2aa84610061) (w 0x12e0ed84d7008f 0x10c343894f0036 0x77200dc0430f42 0x224164404f86c6)) (q (w 0x11c0b284a1007a 0xc44fa804f0a72 0x18c42140538a76 0x5d402981e9034a) (w 0x25c423085db13ea 0x14ec01887490d0a 0x2a029c3690a72 0x16e37c809502b6))) (q (q (w 0x253c00d80530e92 0x5ba02ec0430d0e 0x96c05181f500de 0x18618a81910106) (w 0x2584320803b0059 0x4f403a858d0196 0xd0c299837100c2 0x1c9c36f87170bfe)) (q (w 0x11b402683950ede 0x1a9406787cb034a 0x1cbc2188051159a 0x2cc097805501d2) (w 0xc544ba801d0d8e 0x20cc4b4890b017e 0x256c06787cb028a 0x25d400e862d0d8e)))) (q (q (q (w 0x248c28585170a32 0x12bc26784d3126a 0x1fd408f831500ba 0x253c00d80531026) (w 0x10c3d080430d0e 0x183413e8366803b 0xb601e85fd1196 0x184413e836705ad)) (q (w 0xb62ed802d0196 0xb4073810b012d 0xd0c0ba804f13c6 0x6a42a6883313ea) (w 0x11c29c853b0062 0x135c409836900b6 0x7400d802d8f42 0x1d243438043129e))) (q (q (w 0x18a406e401b8086 0x143c473401d8c4a 0x189400e820511b2 0xd641bf401d8036) (w 0x5a4156403b838e 0xd34384818f13e2 0xa7432287df01e2 0xdb44a7403d817e)) (q (w 0xd22027c01d008f 0x146004832f0076 0x144419817b09d1 0x204c3fa804f0342) (w 0x253c31789350a22 0x86c00d801d11ca 0x1b0a00ec01d129e 0x71c137837f00fa))))) (q (q (q (q (w 0x1ec2e5404f8012 0x344654051809a 0xa643a800d8052 0x25c400e801b11ca) (w 0x141405a811680a7 0x11843dc8aa71716 0x133c071855102b6 0x25d44098519126a)) (q (w 0x6c472801d001a 0x13f43dc405b80a6 0x2962030c0a100bb 0x1844194063835e) (w 0x2b0408688cb00c6 0x19c22a87cb126a 0x16c0f08b89064e 0x6c472801d0fea))) (q (q (w 0xf4274405b80a6 0x14ec41981ab0a3a 0x7402d87f51026 0x2b0a01ec01b11ca) (w 0x31c1ca87090cc2 0x232c49a8ac10fbe 0xf40f0810d00ce 0xc441980c912b6)) (q (w 0x25d43fa805b0a76 0x6c4728053001a 0x14641264031803a 0x134c23389350ab6) (w 0xf60068975013a 0x14c01e80311245 0xc600e801b11ca 0x57c018403d840a)))) (q (q (q (w 0x14e01e8345003a 0x1f7c23e815d0e11 0x235404c88b514b2 0x1446e86410c52) (w 0x157431280250cae 0x1f7446e88db103e 0x156c29d81a9007a 0x10400584610aa2)) (q (w 0x13540298627011e 0x6c00e8031000a 0x2c00d899e8017 0x1b3400181288017) (w 0x2fc0dc875d051e 0x8c525401b8982 0xc644f8870713de 0x14fc00b401d88ea))) (q (q (w 0x5e57081a315a6 0xc2c3a880c10149 0x112c3e58b0103a2 0x1b5c3ae8549088e) (w 0x260c36386cd0ce2 0x17c41981b90252 0x157a011c009017e 0x8a012c39700aa)) (q (w 0x940018983066a 0x242c4b4800b091e 0x72011c0bf0372 0x1b1c36283470696) (w 0x4a44c183ff14da 0xa7405f81b9169a 0x84069401d8c92 0x18bc49a801d0006))))))))) (q (q (q (q (q (q (q (w 0x242c4b4800b091e 0x86a00ec21b1026 0x7409680258c5e 0x1fd44a7896109d2) (w 0x18bc0118934803b 0x19144a789230512 0x1f2a011c10d1196 0x1942a486550892)) (q (w 0xe6c338831908e6 0x260c04f8a6d071e 0x256c0108003169a 0x24d4096862d0036) (w 0x191401183c5002e 0x123c08688cb053a 0x6e448589690016 0x1fd440980bf129e))) (q (q (w 0x4b2001c047003a 0x434465805f0c5e 0x2fc4a780031066 0x253c10d87f51026) (w 0x34408c80388007 0x39c01584a709e6 0x1b0c0de89830bba 0x191406387cb066a)) (q (w 0x4b400a837f0f72 0x2b1c01d8ad3126a 0x253c3fa862f038e 0x11c0f9832f0342) (w 0x1b6a001c0090006 0x13044f14015818e 0xc02f8832802f 0x1fd44a78017002a)))) (q (q (q (w 0x262c4ba400389d2 0xe4a784ed0006 0x1b200ac9710052 0x1b1c362873b0e0e) (w 0x5600a88e4802f 0xf0200dc0090d85 0x24137401d8012 0x2600480c28043)) (q (w 0x256c3e5846d0135 0x24d45608a970442 0x19944d685cd00ce 0x151400586570fbe) (w 0x1bf4383831d002a 0x1e7438187410d96 0x25d414e820d0d5e 0x1fd400188e5001a))) (q (q (w 0x14ec22a80608047 0x8c409853b1712 0xc47280151246 0x1b9c1ca82008057) (w 0x1cec0b580b90916 0x1c2400b80ff13e2 0x20cc3ef80f1069a 0xa74485800b0056)) (q (w 0x19c49a80c71582 0x248c011881303c2 0x1fd400188e5002a 0x138200bc8e509d2) (w 0x344ba88cb053a 0x204c2e6809d126a 0x34459c813903c2 0x5400b84670342))))) (q (q (q (q (w 0x2394086800311ca 0x5e4b88685002b 0x1d22011c67b0029 0x2baa015c0150c5a) (w 0x1ae44b081490b26 0xa840fc87bd0296 0xacc0bb81a51196 0x15402b8333168e)) (q (w 0x1b743b3804d0b96 0x1d0c39f8abf0d5e 0x242c01a8a97072a 0xc543fa80bf1246) (w 0x278c01189748063 0x47c015895b0062 0x5c00a800b1026 0xe5455e80188047))) (q (q (w 0x18bc49a8ac1018e 0x5400187f50016 0x8c015895b0e92 0x664918015002e) (w 0x254421801d00b1 0x5540f4401d89a6 0x3442ad801d034a 0x541b4801708ce)) (q (w 0x1d24001801909a6 0x3c3fa401d802a 0x27449a84d3002a 0x5c00e80030032) (w 0x267c001c0150e92 0x3a00ac7a1001f 0xb400140178d0e 0x5c4a7800f0e92)))) (q (q (q (w 0x5e00b894e801f 0x54007804b0005 0x3e1028003802e 0xd5200ac6830845) (w 0x1894001400f801e 0x661028344802f 0x5c00780030902 0x63407a89ee801f)) (q (w 0x195c320829d0026 0x1a6a009c76d018e 0x5e00186790c4a 0x4a00ec205080d) (w 0x1ce439f86af03f6 0x122c07787090e86 0x31c51880a90386 0x164c31488d5098a))) (q (q (w 0x237446f88db0aba 0x410288d30fba 0x189c00282b5053a 0x5c00e86250902) (w 0xa000c0030016 0x7a000c0010086 0xc00785ff0cf2 0x2c1a005c00107aa)) (q (w 0x7fc07887df009a 0xa743d281a905c2 0x22d42e681390856 0x7c32b80990022) (w 0x189c312812308ce 0x31c00284d90b6a 0xf541f0809d11aa 0x2c46c86fb0bfe)))))) (q (q (q (q (q (w 0x17fc00083d507c2 0xc0218003001e 0x2c21a87dc8017 0x41ea83e10c4a) (w 0x364001800f0bfe 0x8e44a040018006 0xa44a740038002 0x2e47289710006)) (q (w 0x3e000857b1281 0x2e4b886850015 0x2392008c0bf0211 0x5e4658013821a) (w 0x2d1200ec001004d 0x1b144f881c10832 0x3f200fc12b0d8e 0x7c2011c40908aa))) (q (q (w 0x1bf4337867104fe 0x2fc18e820d06a2 0x1c41934027853a 0x147a014c5cb00a2) (w 0x15742c987110d76 0x32401b895b0e9a 0x2c43580fd0a3a 0x253c1da8249030e)) (q (w 0x250449187f502a6 0x172015c8130002 0x204c011802b08c2 0x1fd4124800b004e) (w 0x54c4a78923076a 0x239427480011282 0x764b0801d12ea 0x1bf402a8671053d)))) (q (q (q (w 0xc7410680e106a2 0xcd40044027853a 0x162438385f716a2 0x4ac1d782090d8a) (w 0x204c014801f046e 0x248c0d080cb004e 0x2ac4ba85770492 0x4477800b1282)) (q (w 0x7e3fa88cb053a 0x32c0d08633009d 0xc9c03f87b8804f 0x612011c0230142) (w 0x11840108611037e 0x9c01180710c66 0x1fd405b80bf1026 0x68400089410156))) (q (q (w 0x43400f800b0196 0x74001894f135a 0x106200ec18711ca 0x26b45a8897f0342) (w 0x1f84217870f0e06 0x25a448588cb11de 0x1fd406388e50016 0x4340008941023a)) (q (w 0x61c472801d126a 0x23943fa80ad1246 0x47200ec0011282 0x9449a401f885e) (w 0x25043fa88cb003e 0x260428640218002 0xc2c4bf86fd10a6 0x12dc0d080f906fe))))) (q (q (q (q (w 0x25040058903126a 0x1c22011c7f50002 0x6245a8855d16ae 0x24d42388023066a) (w 0x25044b4890b1206 0x23bc465800b0fea 0x26b400689750002 0x23944b08021129e)) (q (w 0x6a010c01d030e 0x17dc3dc80090522 0x2ec0d0860f0232 0x24d425b883d1026) (w 0x253c4d684671206 0x2ac0bf89750006 0x2504465829d0042 0x239400587f50002))) (q (q (w 0x4c00e83d5030e 0x4618e80108013 0xed400481011065 0x13a449180011282) (w 0x2f2009c8e512c2 0x1de42f9823304ce 0xef433980fb0d9e 0x1d2c3d380ff07e2)) (q (w 0x1c3c38886c50dc2 0xd343ef83b10eee 0x195c07981010022 0x15dc32184e90a62) (w 0x1fd400089410026 0x2c00488330bfe 0xc4a7800d12ea 0x24d2009c92311ca)))) (q (q (q (w 0x444098ae70676 0x2441980f30016 0x25d43fa80011282 0x2394001894f001a) (w 0x13a2008c0170026 0x2fc00488330996 0x24d45738813063a 0x44172800b096e)) (q (w 0x25d43fa80011282 0x2394001894f001a 0x2633d800e8007 0x13ec0a140038006) (w 0x1a9423c86a302ce 0x2e11a86f70da2 0xe004899f0005 0x2532004c0010091))) (q (q (w 0xc00480150066 0xc0008a36801b 0x1202007c00111ae 0xc00685450012) (w 0x360f187e68013 0x151400180490901 0x81400140118002 0x5602489428027)) (q (w 0x2600480190005 0x4007867b0029 0x4c31488d4801f 0x7c20340158006) (w 0x54009800f11b2 0x82c00540178006 0x1d1c1cb83110636 0x5f41ef8a6b145a))))))) (q (q (q (w 0x4741da885b10e2 0x12dc0cc80f9018e 0xb840228471053a 0x1446e88cf0012) (w 0xa7441e88df0006 0x3c25b811d116a 0x4fc351803e8017 0x1d1c3878703072e)) (q (w 0x1f840cd817d14d6 0x191c06383b510e2 0xa7425b819901f2 0x119c2b1401988e2) (w 0x2c00c88d309ce 0x3c0638009116a 0xc00288dd119e 0x5c00a801311be))) (q (q (w 0x24a2002c0030132 0x1400186870c52 0x2e33d80048013 0x2600580110011) (w 0x240028193001d 0x2606c87e4800b 0xc00486290005 0x144e54009800a)) (q (w 0xc06c84828017 0x1400680090016 0xbc000c0070002 0x1600083fa8007) (w 0x4da001c00311c9 0xc33d80070002 0x5000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h20 h63 h64 h92 h110 h122 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2664629 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3944,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z906 u20 20),(R u37 Z1875 37),Z2888⟩,⟨⟨(R Z297 u69 69),(R Z4021 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1213,Z2135,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z531,Z4091,Z531,Z531⟩,(R u21 Z1467 21),(R u37 Z2296 37),Z3566⟩,⟨(R Z721 u110 110),Z1659,Z2619,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3967,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1023 92),(R u37 Z1912 37),(R u57 Z2928 57)⟩,⟨⟨Z401,Z4038,Z401,Z401⟩,(R u57 Z1245 57),Z2203,Z3322⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,Z1529,(R u63 Z2385 63),Z3635⟩,⟨Z772,Z1749,Z2674,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,(R Z1366 u28 28),Z2236,Z3417⟩,⟨⟨Z622,Z4130,Z622,Z622⟩,(R u63 Z1562 63),Z2426,Z3713⟩,⟨Z801,Z1796,(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,(R u21 Z1141 21),Z2051,(R u64 Z3174 64)⟩,⟨⟨Z508,Z4074,Z508,Z508⟩,(R u92 Z1434 92),Z2262,Z3465⟩,⟨⟨(R Z669 u69 69),Z4151,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1602 u127 127),Z2541,Z3774⟩,⟨Z819,Z1840,Z2796,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z936,(R u101 Z1889 101),(R Z2907 u128 128)⟩,⟨⟨Z334,(R Z4025 u20 20),Z334,Z334⟩,Z1218,(R Z2142 u58 58),(R u64 Z3276 64)⟩,⟨⟨Z545,Z4096,Z545,Z545⟩,(R (R Z1496 u89 89) u125 125),Z2335,Z3574⟩,⟨Z725,(R u37 (R u1 Z1678 1) 37),(R Z2643 u113 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1032 92),(R u101 Z1934 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z405,Z4042,Z405,Z405⟩,Z1305,(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨⟨(R Z588 u28 28),Z4115,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1539,(R u63 Z2394 63),Z3656⟩,⟨Z777,Z1760,Z2681,Z3889⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),Z2020,(R u57 Z3014 57)⟩,⟨⟨Z476,Z4061,Z476,Z476⟩,(R (R Z1393 u89 89) u123 123),Z2241,Z3436⟩,⟨⟨Z645,Z4135,Z645,Z645⟩,Z1570,Z2457,Z3721⟩,⟨Z807,Z1801,(R u101 (R u85 Z2736 85) 101),Z3914⟩⟩,⟨⟨⟨Z189,Z4007,Z189,Z189⟩,Z1154,Z2055,(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,(R u92 Z1438 92),Z2267,Z3496⟩,⟨⟨Z681,Z4156,Z681,Z681⟩,Z1606,Z2560,Z3782⟩,⟨Z824,Z1845,Z2806,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z959 u20 20),(R u101 Z1895 101),(R Z2911 u128 128)⟩,⟨⟨(R Z347 u69 69),(R Z4029 u20 20),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1223,Z2187,(R u64 Z3280 64)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,Z1507,Z2342,Z3579⟩,⟨Z748,Z1723,Z2649,Z3863⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3977,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),Z1958,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u65 Z434 65),Z4047,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1313 u58 58),Z2224,Z3341⟩,⟨⟨Z592,Z4119,Z592,Z592⟩,Z1546,(R u63 Z2401 63),Z3666⟩,⟨Z783,Z1770,Z2686,(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z150,Z3994,Z150,Z150⟩,(R u85 Z1111 85),Z2042,(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,(R u92 Z1425 92),Z2251,Z3446⟩,⟨⟨Z654,Z4139,Z654,Z654⟩,Z1580,(R (R Z2482 u110 110) u128 128),Z3746⟩,⟨Z811,Z1814,Z2765,Z3919⟩⟩,⟨⟨⟨Z258,Z4011,Z258,Z258⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,(R u92 Z1443 92),Z2273,Z3519⟩,⟨⟨Z693,Z4162,Z693,Z693⟩,(R Z1627 u28 28),(R Z2566 u58 58),Z3789⟩,⟨(R u21 (R u1 Z847 1) 21),Z1860,(R u63 Z2826 63),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3963 u20 20),Z35,Z35⟩,Z972,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,Z1227,Z2193,Z3317⟩,⟨⟨Z560,Z4106,Z560,Z560⟩,Z1517,Z2348,Z3618⟩,⟨Z754,Z1728,Z2658,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3982 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1061 85),(R u101 Z1985 101),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z463,Z4052,Z463,Z463⟩,(R Z1362 u28 28),Z2230,Z3375⟩,⟨⟨(R u92 Z601 92),Z4124,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u63 Z1557 63),Z2413,Z3707⟩,⟨Z790,Z1775,Z2692,Z3905⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3998,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1131 21),Z2047,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u92 Z1429 92),Z2257,Z3454⟩,⟨⟨Z663,Z4144,Z663,Z663⟩,Z1587,(R Z2486 u128 128),Z3762⟩,⟨Z815,Z1828,Z2792,Z3923⟩⟩,⟨⟨⟨Z287,(R Z4017 u20 20),Z287,Z287⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,(R u21 Z1449 21),(R u37 Z2284 37),Z3525⟩,⟨Z698,(R u92 Z1644 92),Z2604,Z3821⟩,⟨Z883,Z1868,Z2851,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R u37 Z1878 37),Z2897⟩,⟨⟨Z300,(R Z4022 u20 20),Z300,Z300⟩,Z1215,(R Z2138 u58 58),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z532,Z4092,Z532,Z532⟩,(R u85 Z1475 85),(R u101 Z2317 101),Z3569⟩,⟨(R Z722 u110 110),(R u37 (R u1 Z1666 1) 37),Z2639,Z3840⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3968,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1024 92),(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z402,Z4039,Z402,Z402⟩,(R u57 Z1248 57),Z2205,Z3323⟩,⟨⟨Z570,Z4111,Z570,Z570⟩,Z1530,Z2387,Z3645⟩,⟨Z773,Z1751,Z2678,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3987,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z473,Z4057,Z473,Z473⟩,(R u92 Z1372 92),Z2237,Z3427⟩,⟨⟨(R Z642 u5 5),Z4131,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u63 Z1563 63),(R Z2434 u127 127),Z3715⟩,⟨Z804,Z1797,(R u37 (R u21 Z2716 21) 37),Z3910⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,(R u21 Z1142 21),Z2052,Z3178⟩,⟨⟨Z509,Z4075,Z509,Z509⟩,(R u92 Z1435 92),Z2263,Z3470⟩,⟨⟨(R Z670 u69 69),Z4152,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1603 u127 127),Z2545,Z3775⟩,⟨Z821,Z1842,Z2797,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u101 Z1890 101),Z2908⟩,⟨⟨Z335,(R Z4026 u20 20),Z335,Z335⟩,Z1219,(R Z2143 u58 58),(R u64 Z3277 64)⟩,⟨⟨Z548,Z4097,Z548,Z548⟩,Z1500,Z2336,Z3575⟩,⟨Z727,(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u123 123),Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1033 92),(R u101 Z1937 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3331⟩,⟨⟨(R Z589 u28 28),Z4116,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1540,Z2395,Z3658⟩,⟨Z778,Z1761,Z2682,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z2029,(R u57 Z3015 57)⟩,⟨⟨Z477,Z4062,Z477,Z477⟩,(R u92 Z1421 92),Z2242,Z3437⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,(R u63 Z1571 63),Z2468,Z3722⟩,⟨Z808,Z1808,(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩,⟨⟨⟨Z192,Z4008,Z192,Z192⟩,(R u85 Z1156 85),Z2056,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z515,Z4080,Z515,Z515⟩,(R u92 Z1439 92),Z2268,Z3500⟩,⟨⟨Z687,Z4157,Z687,Z687⟩,Z1609,(R Z2562 u58 58),Z3783⟩,⟨Z830,Z1846,(R u63 Z2811 63),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u101 Z1898 101),(R u57 Z2921 57)⟩,⟨⟨(R Z349 u69 69),(R Z4030 u20 20),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1224,Z2188,(R u64 Z3282 64)⟩,⟨⟨Z557,Z4103,Z557,Z557⟩,Z1511,Z2345,Z3602⟩,⟨Z749,Z1724,Z2650,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1314 u28 28) u58 58),Z2225,Z3351⟩,⟨⟨Z593,Z4120,Z593,Z593⟩,Z1547,(R u63 Z2402 63),Z3668⟩,⟨Z784,Z1771,Z2689,Z3901⟩⟩,⟨⟨⟨Z152,Z3995,Z152,Z152⟩,(R u85 Z1112 85),Z2043,(R u122 (R u92 Z3093 92) 122)⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,(R u92 Z1426 92),Z2254,Z3449⟩,⟨⟨Z656,Z4141,Z656,Z656⟩,Z1582,(R Z2483 u110 110),Z3749⟩,⟨Z812,Z1817,Z2777,Z3920⟩⟩,⟨⟨⟨Z262,Z4012,Z262,Z262⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R u63 Z3237 63)⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,(R u92 Z1444 92),Z2275,Z3521⟩,⟨⟨Z694,Z4163,Z694,Z694⟩,(R u92 Z1633 92),(R Z2567 u58 58),Z3792⟩,⟨(R u21 (R u1 Z849 1) 21),Z1865,Z2829,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,Z980,(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨Z366,Z4035,Z366,Z366⟩,Z1228,Z2194,Z3318⟩,⟨⟨Z561,Z4107,Z561,Z561⟩,Z1518,Z2353,Z3619⟩,⟨Z761,Z1729,Z2659,Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R u57 Z3001 57)⟩,⟨⟨Z466,Z4053,Z466,Z466⟩,(R Z1363 u28 28),Z2231,Z3399⟩,⟨⟨Z613,Z4125,Z613,Z613⟩,Z1558,Z2415,Z3708⟩,⟨Z794,Z1782,Z2694,Z3906⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3999,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u21 Z1132 21),Z2048,Z3158⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,(R u92 Z1431 92),Z2258,Z3456⟩,⟨⟨(R Z665 u69 69),Z4145,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1591,(R (R Z2487 u110 110) u128 128),Z3763⟩,⟨Z816,Z1831,Z2793,Z3924⟩⟩,⟨⟨⟨Z288,(R Z4018 u20 20),Z288,Z288⟩,Z1180,Z2117,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z525,Z4088,Z525,Z525⟩,(R u21 Z1452 21),(R u37 Z2285 37),Z3540⟩,⟨Z700,Z1646,Z2615,Z3823⟩,⟨Z901,Z1869,(R Z2856 u127 127),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z931,(R u37 Z1879 37),Z2901⟩,⟨⟨Z308,(R Z4023 u20 20),Z308,Z308⟩,Z1216,(R Z2140 u58 58),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,(R u85 Z1481 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3570⟩,⟨(R Z723 u110 110),(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3969,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1026 92),(R u37 Z1915 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z403,Z4040,Z403,Z403⟩,(R u57 Z1251 57),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨⟨Z574,Z4112,Z574,Z574⟩,Z1536,(R u63 Z2388 63),Z3651⟩,⟨Z774,Z1753,Z2679,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),Z2009,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z474,Z4058,Z474,Z474⟩,(R u92 Z1373 92),Z2238,Z3432⟩,⟨⟨(R Z643 u5 5),Z4133,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1565,Z2435,Z3716⟩,⟨Z805,Z1799,(R u37 (R u21 Z2719 21) 37),Z3912⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,(R u21 Z1143 21),Z2053,(R Z3183 u58 58)⟩,⟨⟨Z511,Z4076,Z511,Z511⟩,(R u92 Z1436 92),Z2264,Z3488⟩,⟨⟨Z671,Z4154,Z671,Z671⟩,(R Z1604 u127 127),Z2551,Z3776⟩,⟨Z822,Z1843,Z2802,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u101 Z1891 101),(R Z2909 u128 128)⟩,⟨⟨Z344,(R Z4027 u20 20),Z344,Z344⟩,Z1221,(R (R Z2165 u105 105) u110 110),(R u64 Z3278 64)⟩,⟨⟨Z551,Z4098,Z551,Z551⟩,Z1501,Z2340,Z3577⟩,⟨Z734,(R u101 (R u65 Z1698 65) 101),Z2647,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u92 Z1035 92),(R u101 Z1938 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨⟨(R Z590 u28 28),Z4117,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1541,(R u63 Z2399 63),Z3661⟩,⟨Z779,Z1763,Z2683,Z3897⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,(R u85 Z1109 85),Z2030,Z3052⟩,⟨⟨Z478,Z4063,Z478,Z478⟩,(R u92 Z1422 92),Z2243,Z3439⟩,⟨⟨Z648,Z4137,Z648,Z648⟩,(R u63 Z1572 63),Z2470,Z3724⟩,⟨Z809,Z1811,Z2753,Z3916⟩⟩,⟨⟨⟨Z193,Z4009,Z193,Z193⟩,(R u85 Z1159 85),Z2057,(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z516,Z4081,Z516,Z516⟩,(R u92 Z1440 92),Z2269,Z3505⟩,⟨⟨Z691,Z4158,Z691,Z691⟩,(R u64 Z1610 64),(R Z2563 u58 58),Z3784⟩,⟨(R u21 (R u1 Z836 1) 21),Z1851,(R u63 Z2823 63),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨(R Z352 u69 69),(R Z4031 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1225,Z2191,(R u64 Z3283 64)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,Z1512,Z2346,Z3613⟩,⟨Z750,Z1726,Z2653,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u65 Z443 65),Z4050,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2226,Z3359⟩,⟨⟨Z596,Z4121,Z596,Z596⟩,Z1553,Z2409,Z3670⟩,⟨Z788,Z1773,Z2690,Z3903⟩⟩,⟨⟨⟨Z156,Z3996,Z156,Z156⟩,Z1128,Z2045,(R u122 (R u92 Z3094 92) 122)⟩,⟨⟨Z489,Z4068,Z489,Z489⟩,(R u92 Z1427 92),Z2255,Z3451⟩,⟨⟨Z657,Z4142,Z657,Z657⟩,Z1584,(R (R Z2484 u110 110) u128 128),Z3756⟩,⟨Z813,Z1818,Z2790,Z3921⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4013,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1169 85),(R u57 Z2074 57),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z520,Z4085,Z520,Z520⟩,(R u92 Z1446 92),Z2276,Z3522⟩,⟨⟨Z696,Z4165,Z696,Z696⟩,(R u92 Z1637 92),(R Z2590 u113 113),Z3810⟩,⟨(R u85 (R u65 Z862 65) 85),Z1866,Z2838,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨Z375,Z4036,Z375,Z375⟩,(R u57 Z1239 57),Z2195,Z3319⟩,⟨⟨Z562,Z4108,Z562,Z562⟩,Z1519,Z2382,Z3620⟩,⟨Z762,Z1732,Z2661,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u101 Z1987 101),(R u57 Z3002 57)⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,(R Z1364 u28 28),Z2232,Z3403⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1559,Z2417,Z3710⟩,⟨Z795,Z1785,Z2695,Z3907⟩⟩,⟨⟨⟨Z177,Z4000,Z177,Z177⟩,(R u21 Z1133 21),Z2049,(R u64 Z3162 64)⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R u92 Z1432 92),Z2260,Z3458⟩,⟨⟨(R Z666 u69 69),Z4146,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1596,(R u57 Z2490 57),Z3764⟩,⟨Z817,Z1834,Z2794,Z3925⟩⟩,⟨⟨⟨Z290,(R Z4019 u20 20),Z290,Z290⟩,Z1182,Z2118,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,(R u21 Z1456 21),(R u37 Z2287 37),Z3563⟩,⟨(R Z719 u110 110),(R u92 Z1649 92),Z2616,Z3830⟩,⟨Z903,Z1870,(R Z2858 u127 127),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z934,(R u37 (R Z1888 u5 5) 37),(R Z2906 u128 128)⟩,⟨⟨Z309,(R Z4024 u20 20),Z309,Z309⟩,Z1217,(R Z2141 u58 58),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z542,Z4095,Z542,Z542⟩,(R u85 Z1487 85),Z2330,Z3572⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),(R (R Z2642 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3970,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1029 92),(R u101 Z1932 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z404,Z4041,Z404,Z404⟩,Z1288,(R Z2218 u105 105),Z3327⟩,⟨⟨(R Z586 u28 28),Z4114,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1538,(R u63 Z2390 63),Z3653⟩,⟨Z775,Z1759,Z2680,Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3989,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),Z2011,(R u57 Z3013 57)⟩,⟨⟨Z475,Z4059,Z475,Z475⟩,(R u92 Z1375 92),Z2239,Z3433⟩,⟨⟨(R Z644 u5 5),Z4134,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u63 Z1566 63),(R u64 Z2445 64),Z3718⟩,⟨Z806,Z1800,(R u37 (R u21 Z2720 21) 37),Z3913⟩⟩,⟨⟨⟨Z187,Z4006,Z187,Z187⟩,(R u21 Z1145 21),Z2054,(R u122 Z3202 122)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u92 Z1437 92),Z2266,Z3495⟩,⟨⟨Z675,Z4155,Z675,Z675⟩,(R Z1605 u127 127),Z2557,Z3780⟩,⟨Z823,Z1844,Z2804,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z957 u20 20),(R u101 Z1894 101),(R Z2910 u128 128)⟩,⟨⟨Z346,(R Z4028 u20 20),Z346,Z346⟩,Z1222,Z2170,(R u64 Z3279 64)⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,Z1506,Z2341,Z3578⟩,⟨Z747,Z1712,Z2648,Z3862⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,Z1038,(R u101 Z1941 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,(R (R Z1312 u28 28) u58 58),Z2223,Z3339⟩,⟨⟨(R Z591 u28 28),Z4118,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1542,Z2400,Z3665⟩,⟨Z782,Z1765,Z2685,Z3899⟩⟩,⟨⟨⟨Z146,Z3993,Z146,Z146⟩,(R u85 Z1110 85),Z2035,(R u64 Z3057 64)⟩,⟨⟨Z479,Z4065,Z479,Z479⟩,(R u92 Z1423 92),Z2250,Z3445⟩,⟨⟨Z651,Z4138,Z651,Z651⟩,(R u63 Z1573 63),Z2479,Z3742⟩,⟨Z810,Z1813,Z2764,Z3918⟩⟩,⟨⟨⟨Z247,Z4010,Z247,Z247⟩,(R u85 Z1166 85),Z2060,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z517,Z4082,Z517,Z517⟩,(R u92 Z1441 92),Z2272,Z3517⟩,⟨⟨Z692,Z4159,Z692,Z692⟩,(R u64 Z1616 64),(R Z2565 u58 58),Z3786⟩,⟨(R u21 (R u1 Z842 1) 21),Z1857,(R u63 Z2824 63),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3962,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,Z1905,(R u57 Z2923 57)⟩,⟨⟨Z353,(R Z4032 u20 20),Z353,Z353⟩,Z1226,Z2192,(R u64 Z3290 64)⟩,⟨⟨Z559,Z4105,Z559,Z559⟩,Z1513,Z2347,Z3615⟩,⟨Z751,Z1727,Z2655,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3981 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,Z1358,Z2227,Z3372⟩,⟨⟨(R u92 Z597 92),Z4122,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1554,Z2412,Z3694⟩,⟨Z789,Z1774,Z2691,Z3904⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z1129,Z2046,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z492,Z4069,Z492,Z492⟩,(R u92 Z1428 92),Z2256,Z3452⟩,⟨⟨Z660,Z4143,Z660,Z660⟩,Z1585,(R (R Z2485 u110 110) u128 128),Z3759⟩,⟨Z814,Z1822,Z2791,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z284,Z4014,Z284,Z284⟩,(R u85 Z1170 85),(R u57 Z2076 57),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z521,Z4086,Z521,Z521⟩,Z1447,(R u37 Z2278 37),Z3524⟩,⟨Z697,(R u92 Z1643 92),Z2594,Z3817⟩,⟨(R u85 (R u65 Z868 65) 85),Z1867,Z2839,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3966,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1020 92),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨⟨Z400,Z4037,Z400,Z400⟩,(R u57 Z1242 57),Z2196,Z3321⟩,⟨⟨Z563,Z4109,Z563,Z563⟩,Z1524,Z2383,Z3632⟩,⟨Z764,Z1735,Z2664,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z3003 57)⟩,⟨⟨Z471,Z4055,Z471,Z471⟩,(R Z1365 u28 28),Z2233,Z3408⟩,⟨⟨Z621,Z4129,Z621,Z621⟩,(R u63 Z1560 63),Z2421,Z3712⟩,⟨Z796,Z1788,Z2699,Z3908⟩⟩,⟨⟨⟨Z179,Z4001,Z179,Z179⟩,(R u21 Z1140 21),Z2050,(R u64 Z3172 64)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,(R u92 Z1433 92),Z2261,Z3462⟩,⟨⟨(R Z668 u69 69),Z4150,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1601 u127 127),Z2511,Z3769⟩,⟨Z818,Z1839,Z2795,Z3926⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4020 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1190,Z2122,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z530,Z4090,Z530,Z530⟩,(R u21 Z1461 21),(R u37 Z2291 37),Z3564⟩,⟨(R Z720 u110 110),(R Z1656 u128 128),Z2618,Z3833⟩,⟨(R Z904 u20 20),(R u37 Z1874 37),Z2859,(R Z3943 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
