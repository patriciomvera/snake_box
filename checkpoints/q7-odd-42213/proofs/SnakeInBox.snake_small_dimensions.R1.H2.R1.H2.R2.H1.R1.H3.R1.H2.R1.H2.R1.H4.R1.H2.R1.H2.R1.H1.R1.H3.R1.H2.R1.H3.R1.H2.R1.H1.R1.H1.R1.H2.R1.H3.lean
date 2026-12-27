import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1557927 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15906250925) (lf 69825364418591) (lf 3441021)) (node (lf 97317584773257) (lf 12416639145) (lf 16175145161) (lf 10940039198)) (node (lf 1269787) (lf 106115288670369) (lf 8389615707) (lf 1925172)) (node (lf 106113677893777) (lf 16040714439) (lf 3309867) (lf 1925220))) (node (node (lf 13221568645) (lf 16040583343) (lf 9371954918371161129118) (lf 105562780467216)) (node (lf 3557007381) (lf 68723570860085) (lf 68726792429613) (lf 426019)) (node (lf 88521223397517) (lf 6778560517) (lf 141304358887647) (lf 12885450816)) (node (lf 29140078370853) (lf 132506252353741) (lf 3408193) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 132504104607889) (lf 1153045214564941984) (lf 10200973336)) (node (lf 118207768879251) (lf 69823350956079) (lf 13577312605488510992464) (lf 1335396)) (node (lf 122606218076303) (lf 1044949476249747652) (lf 17248821441) (lf 15033983072)) (node (lf 12282355879) (lf 122609976533143) (lf 3424599) (lf 12282355879))) (node (node (lf 110512261177481) (lf 11437512784544503578662) (lf 16040648871) (lf 10940022812)) (node (lf 7896026205551489900678) (lf 7084410014100092207262) (lf 974899) (lf 123156577386536)) (node (lf 53328528777233) (lf 1679437) (lf 3293467) (lf 131954818023496)) (node (lf 8560118005452542083208) (lf 6376087579) (lf 3211631) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 123710025162959) (lf 3359103)) (node (lf 7674638256168252850312) (lf 12953526425) (lf 893035) (lf 105563719991326)) (node (lf 120407194837147) (lf 9445602264933327044768) (lf 1711436586065690684) (lf 105565330604086)) (node (lf 123705863905425) (lf 1712209) (lf 3424565) (lf 16107044971))) (node (node (lf 13221798021) (lf 62126769446959) (lf 1585320401457250336) (lf 117657408552976)) (node (lf 85771907383428) (lf 68723839311917) (lf 1957999) (lf 12885426211)) (node (lf 8117288054694580748428) (lf 112163408068740) (lf 140754603065534) (lf 123158187999296)) (node (lf 55528894275589) (lf 123709085524113) (lf 3547567) (lf 55528894275589))) (node (node (lf 92918464454791) (lf 8855301943827497320592) (lf 59930430972003) (lf 13087473688)) (node (lf 100615582834823) (lf 69823216672799) (lf 13577312604388730732592) (lf 16107462768)) (node (lf 8191210140627843072142) (lf 1044949476249731208) (lf 3227907) (lf 1925315)) (node (lf 26940786663461) (lf 122060220711062) (lf 3375457) (lf 26940786663461))) (node (node (lf 7379454317793767399558) (lf 93696104730988573316399126) (lf 130857454583974) (lf 105563585773596)) (node (lf 2214797321) (lf 1581121) (lf 811091) (lf 131952670539816)) (node (lf 53330676293649) (lf 14832738501) (lf 3522847) (lf 14362116182)) (node (lf 1433773) (lf 122060556427418) (lf 3482023) (lf 1433773)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 123710025097375) (lf 3539327)) (node (lf 10403094675) (lf 94905178124558541550665754) (lf 1941739) (lf 117658348077086)) (node (lf 837756402579759250) (lf 581699) (lf 2089087) (lf 117659958689846)) (node (lf 1335331) (lf 62128917192721) (lf 3359031) (lf 17046683755))) (node (node (lf 10134560903) (lf 62126769446953) (lf 141302345490641) (lf 131951059927056)) (node (lf 47832447000599) (lf 106115557187741) (lf 16175194319) (lf 1597603)) (node (lf 1302559) (lf 14430052551) (lf 17249067249) (lf 131954281152576)) (node (lf 1368103) (lf 8855378520966094717072) (lf 3195211) (lf 1368103))) (node (node (lf 110512261111943) (lf 3691405331) (lf 13134568226422340206660) (lf 10201366552)) (node (lf 118208171532435) (lf 106115691372719) (lf 141303419117745) (lf 17046986878)) (node (lf 18144022437905) (lf 1794253) (lf 3416479) (lf 1597564)) (node (lf 10920940892388331929608) (lf 712729) (lf 3539297) (lf 10920940892388331929608))) (node (node (lf 112710479093893) (lf 104465954168998) (lf 62129454227497) (lf 123155772080156)) (node (lf 101715094446217) (lf 11806208975238779502624) (lf 8523800663) (lf 12885426228)) (node (lf 88521357598865) (lf 8707854109071898083468) (lf 3309863) (lf 139652339056726)) (node (lf 1532079) (lf 121510666272924) (lf 3424627) (lf 1532079)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 140202699612319) (lf 10939924496)) (node (lf 3556941843) (lf 104466222637210) (lf 62129722662989) (lf 10604216350)) (node (lf 1286173) (lf 1630403) (lf 14093884496544902398014) (lf 15772074038)) (node (lf 811043) (lf 123709085573265) (lf 3506487) (lf 17046683772))) (node (node (lf 13355901063) (lf 132504104607919) (lf 123709890896033) (lf 86871619387416)) (node (lf 47832447049751) (lf 1564735) (lf 9372026984762365821102) (lf 14362632278)) (node (lf 105014166282395) (lf 14430036103) (lf 141304358904001) (lf 13423370312)) (node (lf 11745435815) (lf 186922480205844) (lf 3490133) (lf 11745435815))) (node (node (lf 110511187370117) (lf 11363464594523139899412) (lf 13134568226422339960868) (lf 10201563160)) (node (lf 118209782145159) (lf 140200686117039) (lf 9445818464106941382832) (lf 11274838056)) (node (lf 53330676293663) (lf 1925327) (lf 3383707) (lf 123158724870216)) (node (lf 101716168335497) (lf 794649) (lf 3457381) (lf 101716168335497))) (node (node (lf 927837190414786694) (lf 104465886920854) (lf 16175145161) (lf 131951865233436)) (node (lf 828750302635278484) (lf 106115691323553) (lf 1908921) (lf 14362001460)) (node (lf 123708011454623) (lf 14966989007) (lf 3457321) (lf 131956428636256)) (node (lf 1053944579064430754) (lf 69825498701855) (lf 3219847) (lf 1053944579064430754))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 123710025195735) (lf 3473789)) (node (lf 7674566190327676371080) (lf 12416639129) (lf 16175145129) (lf 92369580261406)) (node (lf 17044376608787) (lf 141300197630113) (lf 8389615675) (lf 16107044916)) (node (lf 123705863938193) (lf 16040845519) (lf 3326251) (lf 16107044964))) (node (node (lf 10000375941) (lf 16040452239) (lf 9371950412022486253726) (lf 9664225296)) (node (lf 3556941829) (lf 35738221977645) (lf 110016382146554406048989228) (lf 1335348)) (node (lf 121506840682651) (lf 112713432342661) (lf 141304358887615) (lf 13087801408)) (node (lf 29139809902597) (lf 123709085556881) (lf 3440961) (lf 29139809902597))) (node (node (lf 40134926016521) (lf 7084346957107568115856) (lf 9445746397716005126304) (lf 100065759117336)) (node (lf 87421443301511) (lf 69823350956063) (lf 13577312605488510992432) (lf 1335403)) (node (lf 7010483411371519295630) (lf 936859236700815496) (lf 1157564758318907584) (lf 819267)) (node (lf 12282290311) (lf 14899929286) (lf 3490135) (lf 12282290311))) (node (node (lf 110512261243017) (lf 11437512784544503578646) (lf 15973810374) (lf 92369446043676)) (node (lf 7896026205551422750854) (lf 9371810785588751548590) (lf 1007715) (lf 11275108392)) (node (lf 53330676293661) (lf 14027432133) (lf 3440925) (lf 13422788680)) (node (lf 8560118009301034123400) (lf 14967087323) (lf 3342703) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 140202833862871) (lf 3383707)) (node (lf 7674638256168252833928) (lf 12416524441) (lf 909419) (lf 10603749406)) (node (lf 120407060603027) (lf 9445602263833815416992) (lf 208915598884924) (lf 12214362166)) (node (lf 123708011454617) (lf 62128917192777) (lf 3473717) (lf 16108052592))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 123710025212113) (lf 123154966773776)) (node (lf 1237015) (lf 68723839311901) (lf 69826572574767) (lf 12886237248)) (node (lf 8117414157133615939732) (lf 1630279) (lf 140754602934462) (lf 12885721152)) (node (lf 88255274378863047984037892) (lf 132505178546321) (lf 3408201) (lf 88255274378863047984037892))) (node (node (lf 110510650499207) (lf 3691421747) (lf 57731139264549) (lf 109961363914776)) (node (lf 118207768879239) (lf 106115691405495) (lf 141303419363537) (lf 1015843)) (node (lf 1318945) (lf 12175328519692063703106) (lf 3252619) (lf 16107044931)) (node (lf 10920688686960707141640) (lf 122060220711062) (lf 3408225) (lf 10920688686960707141640))) (node (node (lf 7379454317793767399556) (lf 105015777091751) (lf 15973531814) (lf 10469531676)) (node (lf 10330320810210796666888) (lf 11806208975238779502624) (lf 811059) (lf 11275305000)) (node (lf 88521357631641) (lf 13758931085) (lf 3178789) (lf 15772336214)) (node (lf 1532077) (lf 123709890977949) (lf 3539313) (lf 1532077)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 140202833862815) (lf 83572547584016)) (node (lf 10403111059) (lf 12819341499) (lf 1958123) (lf 123155906297886)) (node (lf 981871590655615122) (lf 680003) (lf 69826438225983) (lf 123157516910646)) (node (lf 303139) (lf 123709085573321) (lf 3408183) (lf 17047576702))) (node (node (lf 11208302727) (lf 62125695639569) (lf 123710025113761) (lf 9664692240)) (node (lf 30238650327059) (lf 106115557073053) (lf 16175194287) (lf 13422362659)) (node (lf 86441664369572614550798358) (lf 118210990497927) (lf 17249067233) (lf 12885917760)) (node (lf 30239724216359) (lf 8855446076609906966672) (lf 3293515) (lf 30239724216359))) (node (node (lf 84122371432581) (lf 1387141674136125476) (lf 13134568226422340206628) (lf 10201423896)) (node (lf 118209782145171) (lf 106115691372703) (lf 9445818464107210014928) (lf 11274715176)) (node (lf 35736342749209) (lf 1925325) (lf 3449251) (lf 17046683715)) (node (lf 10920940892388331913224) (lf 6510272585) (lf 3375461) (lf 10920940892388331913224))) (node (node (lf 918828891648401540) (lf 104465954168982) (lf 57731139051561) (lf 10469802012)) (node (lf 101715631349897) (lf 1441187619047604256) (lf 8523800631) (lf 548916)) (node (lf 106113677910169) (lf 7449862223) (lf 3375401) (lf 15033204832)) (node (lf 1925295) (lf 1826911) (lf 3506547) (lf 1925295)))) (node (node (node (lf 9463472261) (lf 11745419407) (lf 140202699579599) (lf 92368640737296)) (node (lf 29139004497941) (lf 1548349) (lf 62129722662957) (lf 139648580960286)) (node (lf 10478020867438799962132) (lf 1613893) (lf 14093884496544365527102) (lf 131953610063926)) (node (lf 1351843) (lf 123709085556937) (lf 3522871) (lf 1351843))) (node (node (lf 13356032135) (lf 106114751766673) (lf 141302345375905) (lf 10200834072)) (node (lf 47832446984199) (lf 35738356211759) (lf 1974385) (lf 15033172003)) (node (lf 122606352326807) (lf 7896134315035445444742) (lf 141304358772929) (lf 14362001475)) (node (lf 100616656707719) (lf 1761367) (lf 3539285) (lf 100616656707719))) (node (node (lf 110512261111941) (lf 1387141674136010772) (lf 16040927431) (lf 139648178307096)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 9445818463007429755056) (lf 13087604776)) (node (lf 18143888220177) (lf 1794243) (lf 3424537) (lf 13422592072)) (node (lf 101716705222793) (lf 598041) (lf 3506533) (lf 101716705222793))) (node (node (lf 927837191354310790) (lf 106115288719513) (lf 1908937) (lf 10469998620)) (node (lf 828746454143238280) (lf 141300197744817) (lf 17248886969) (lf 15033172020)) (node (lf 88521223381137) (lf 16040730831) (lf 3522857) (lf 15033401440)) (node (lf 3288702989) (lf 69825364451415) (lf 3375485) (lf 3288702989))))) (node (node (node (node (lf 1204357) (lf 15906218125) (lf 140202833862875) (lf 3506557)) (node (lf 7674638247921714299016) (lf 106115288604825) (lf 132506789159081) (lf 10603626526)) (node (lf 10404369013426366930962) (lf 7121298999747529801888) (lf 68727732019261) (lf 1015860)) (node (lf 123708011454621) (lf 14966972559) (lf 3375413) (lf 1015908))) (node (node (lf 11074183301) (lf 1450033) (lf 1843297) (lf 13087408144)) (node (lf 86321931657363) (lf 35738221977629) (lf 1080994218401956012) (lf 12214255651)) (node (lf 103914386186389) (lf 112163609419970) (lf 141304358756543) (lf 109964048269376)) (node (lf 55528894308389) (lf 132505178579089) (lf 3473729) (lf 55528894308389))) (node (node (lf 40134926082057) (lf 8855301943827497320616) (lf 1153045214564843680) (lf 105563317338136)) (node (lf 100615985504407) (lf 69823216705591) (lf 13577312605488510795824) (lf 1925283)) (node (lf 8191075032088930599054) (lf 1044945627757707400) (lf 3162371) (lf 1597540)) (node (lf 6715398561535624495238) (lf 14899929238) (lf 3539287) (lf 6715398561535624495238))) (node (node (lf 6198790635083801870468) (lf 11437512780695877238806) (lf 15973810342) (lf 10469408796)) (node (lf 1253401) (lf 9371810785588751483038) (lf 1007699) (lf 11275165736)) (node (lf 35736342700049) (lf 14832771277) (lf 3490077) (lf 139651399532616)) (node (lf 8560118009301034107016) (lf 14832853147) (lf 3408241) (lf 8560118009301034107016)))) (node (node (node (lf 1335431) (lf 7449468967) (lf 123710025162911) (lf 3408255)) (node (lf 1543675923) (lf 864792845495894168) (lf 876643) (lf 13087522846)) (node (lf 102815008776339) (lf 1597507) (lf 1711436586065690684) (lf 13087719478)) (node (lf 123708011454609) (lf 53331750363153) (lf 3506485) (lf 1015915))) (node (node (lf 2617434119) (lf 62126769446957) (lf 141302345490653) (lf 9664495632)) (node (lf 30238247673875) (lf 68723570810925) (lf 13503521126143666798638) (lf 1597475)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 1153061708313116862) (lf 12885778496)) (node (lf 95119098552453) (lf 132506252353681) (lf 3424585) (lf 95119098552453))) (node (node (lf 92919001325703) (lf 3959857203) (lf 59930162520133) (lf 117657945423896)) (node (lf 118209782161559) (lf 106115691405471) (lf 141303419363505) (lf 1335420)) (node (lf 18144022470681) (lf 1695949) (lf 3293443) (lf 16107724912)) (node (lf 10920940892388331929636) (lf 794711) (lf 3490145) (lf 10920940892388331929636))) (node (node (lf 86321394720901) (lf 105015777091735) (lf 1908841) (lf 109961632350236)) (node (lf 101715631349911) (lf 1441187619047702576) (lf 679987) (lf 139649252048936)) (node (lf 106113677910173) (lf 15906611405) (lf 3309861) (lf 131955757547606)) (node (lf 1925293) (lf 123709890863261) (lf 3359091) (lf 1925293)))) (node (node (node (lf 873787397950718084) (lf 11879702671) (lf 140202699612375) (lf 85771570872336)) (node (lf 84672462880915) (lf 12685107355) (lf 1941613) (lf 10604019742)) (node (lf 981886983952629915) (lf 811075) (lf 14093884496544902529118) (lf 12214632502)) (node (lf 319523) (lf 132505178595529) (lf 3424567) (lf 16107143280))) (node (node (lf 13355786375) (lf 62126769446929) (lf 141302345490593) (lf 139647641436176)) (node (lf 47832446984211) (lf 105565801365676) (lf 17114718415) (lf 13423108168)) (node (lf 86441664369572614550765582) (lf 13490512007) (lf 17249067201) (lf 139650862661696)) (node (lf 30239321546759) (lf 712787) (lf 3424597) (lf 30239321546759))) (node (node (lf 110510650499205) (lf 1387141674136125460) (lf 13134550210374361710628) (lf 15771828248)) (node (lf 118208171532423) (lf 140200686117047) (lf 9445818464107210014896) (lf 100066832859176)) (node (lf 35736342749201) (lf 1695939) (lf 3514795) (lf 17047249022)) (node (lf 101716705222823) (lf 6510272537) (lf 3391845) (lf 101716705222823))) (node (node (lf 87420906365063) (lf 101167352037526) (lf 62129453998121) (lf 10469859356)) (node (lf 6789122479188201341064) (lf 1441187618913386528) (lf 7986667575) (lf 1597492)) (node (lf 123705863954585) (lf 7449731087) (lf 3408169) (lf 15033262176)) (node (lf 1532067) (lf 69825498701911) (lf 3539315) (lf 1532067)))) (node (node (node (lf 10000343173) (lf 16040452263) (lf 122609976598687) (lf 9664102416)) (node (lf 1946361877) (lf 35738222026805) (lf 68727060930637) (lf 11274616867)) (node (lf 10478020867438799912972) (lf 6778593349) (lf 14093884494345342271550) (lf 12214829110)) (node (lf 1368227) (lf 132505178579145) (lf 3359035) (lf 1368227))) (node (node (lf 1122313) (lf 132504104607917) (lf 1153045214564942032) (lf 10939990040)) (node (lf 87421443301523) (lf 35738356211743) (lf 62129856946225) (lf 15033720928)) (node (lf 105014032031895) (lf 1646665) (lf 17248952545) (lf 14362894422)) (node (lf 12282306727) (lf 6376054807) (lf 3359063) (lf 12282306727))) (node (node (lf 92919001391241) (lf 1499191) (lf 16040927399) (lf 86871887822876)) (node (lf 7895918115861830975622) (lf 105015642808479) (lf 1007735) (lf 109962437656616)) (node (lf 35736342732825) (lf 1925339) (lf 3490073) (lf 13422649416)) (node (lf 6789194545579406164104) (lf 6510157849) (lf 3539301) (lf 6789194545579406164104))) (node (node (lf 97316511015049) (lf 12953526455) (lf 1908905) (lf 139648446742556)) (node (lf 828750302635278472) (lf 141300197744801) (lf 17181769912) (lf 819252)) (node (lf 106113677893785) (lf 14027448463) (lf 3195179) (lf 139653010145376)) (node (lf 11879686309) (lf 69825364451359) (lf 3391869) (lf 11879686309))))) (node (node (node (node (lf 1335429) (lf 3288719399) (lf 123710025195679) (lf 3539325)) (node (lf 7674638256168252850316) (lf 12953526441) (lf 15638012073) (lf 100066161770526)) (node (lf 87421711769747) (lf 9445602264933595545760) (lf 208915598884972) (lf 17046683700)) (node (lf 106113677861009) (lf 16040714383) (lf 3391797) (lf 17046683748))) (node (node (lf 13221666949) (lf 62125695688745) (lf 6510338129) (lf 109960827043856)) (node (lf 86321931657349) (lf 68723839311925) (lf 130307833036972) (lf 12215148598)) (node (lf 6936696433977169445004) (lf 109964384813188) (lf 140754603065566) (lf 117660629778496)) (node (lf 55528894341157) (lf 132506252353737) (lf 3522881) (lf 55528894341157))) (node (node (lf 84122371432583) (lf 8855234388183685070992) (lf 1153045214430625952) (lf 10201096216)) (node (lf 118208171548823) (lf 69823216672815) (lf 13577312605488242360368) (lf 16107044899)) (node (lf 8191210140627843104918) (lf 1044949476249747592) (lf 3187075) (lf 1925187)) (node (lf 1384489) (lf 14430027926) (lf 3318163) (lf 1384489))) (node (node (lf 7379454313395251101828) (lf 11437512784544503480342) (lf 15570878630) (lf 100066027552796)) (node (lf 1677910025) (lf 9371806279240076607646) (lf 1007667) (lf 15771959336)) (node (lf 53330676293657) (lf 15906513101) (lf 3522845) (lf 123159664394326)) (node (lf 10994736881380318609442) (lf 14967070875) (lf 3457393) (lf 10994736881380318609442)))) (node (node (node (lf 1597575) (lf 7449468943) (lf 140202833862863) (lf 3441023)) (node (lf 10134659219) (lf 1531963) (lf 1007723) (lf 109961766567966)) (node (lf 120407194820755) (lf 565315) (lf 208915598770236) (lf 109963377180726)) (node (lf 7084274890716363292816) (lf 62127843385361) (lf 3522869) (lf 1925244))) (node (node (lf 9597689991) (lf 35737416572945) (lf 123710025212065) (lf 15771762704)) (node (lf 30238650343447) (lf 68723570810909) (lf 17114734831) (lf 1335363)) (node (lf 8117414157133615890572) (lf 13893181639) (lf 140203706269886) (lf 15772155968)) (node (lf 94569074278532) (lf 8855446076609906966728) (lf 3539273) (lf 94569074278532))) (node (node (lf 110511187370119) (lf 3959873587) (lf 55531981545509) (lf 123155503644696)) (node (lf 100615985488019) (lf 140200686117051) (lf 132507191877809) (lf 17046683683)) (node (lf 35736342749213) (lf 1679555) (lf 3350935) (lf 1015875)) (node (lf 10920940888539839889416) (lf 712777) (lf 3514795) (lf 10920940888539839889416))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 62129454227529) (lf 117658213859356)) (node (lf 101715094462601) (lf 1441187619047702560) (lf 13651140118577370775602) (lf 12214255668)) (node (lf 123705863954589) (lf 15906480269) (lf 3211559) (lf 14362312790)) (node (lf 1433763) (lf 123160135155916) (lf 3391859) (lf 1433763)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 122610245099679) (lf 9663963152)) (node (lf 1220629) (lf 12819325083) (lf 68727060930661) (lf 131951999451166)) (node (lf 981886983952621714) (lf 1614019) (lf 14093884496544902529086) (lf 12214689846)) (node (lf 417827) (lf 132506252353743) (lf 3473719) (lf 139654083887216))) (node (node (lf 11208417415) (lf 106114751783057) (lf 141302345474257) (lf 85772107743256)) (node (lf 30238650327047) (lf 103916332482716) (lf 17114718383) (lf 14362001443)) (node (lf 88521357615255) (lf 14430101703) (lf 141304358904033) (lf 13422362691)) (node (lf 10846892702916925472774) (lf 565269) (lf 3473749) (lf 10846892702916925472774))) (node (node (lf 92919001325701) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 131951596797976)) (node (lf 118209782210711) (lf 106115691307167) (lf 8892402629997261095088) (lf 105564391079976)) (node (lf 53328528793617) (lf 1794255) (lf 3547567) (lf 117661166649416)) (node (lf 128104984289447) (lf 794697) (lf 3424613) (lf 128104984289447))) (node (node (lf 96217938911367) (lf 855785096552431766) (lf 1974505) (lf 15771861020)) (node (lf 720660063086346376) (lf 106115691389105) (lf 2105529) (lf 13422362676)) (node (lf 123705863954577) (lf 14027448519) (lf 3424553) (lf 15772418144)) (node (lf 1925307) (lf 53332690001951) (lf 3449251) (lf 1925307)))) (node (node (node (lf 11074084997) (lf 12819226767) (lf 140202699579551) (lf 100065222246416)) (node (lf 3556974613) (lf 68723839311931) (lf 68727060930605) (lf 11275624488)) (node (lf 88521223397525) (lf 6778626117) (lf 115457101795695841518534718) (lf 139650191573046)) (node (lf 1351717) (lf 114912724066449) (lf 3375425) (lf 1351717))) (node (node (lf 40134925950983) (lf 106114751733905) (lf 1013431976714698912) (lf 92369177608216)) (node (lf 100615582834835) (lf 69823350956087) (lf 62129722499121) (lf 819235)) (node (lf 122606218076311) (lf 99135754491495030974873608) (lf 17248952513) (lf 15033172035)) (node (lf 11342766215) (lf 103367511432038389123694614) (lf 3408215) (lf 11342766215))) (node (node (lf 110511187435657) (lf 11437260579116744491030) (lf 15637995687) (lf 10469269532)) (node (lf 7896026202252887867526) (lf 140200551833759) (lf 974947) (lf 117659019165736)) (node (lf 35736342732817) (lf 1053962173398220994) (lf 3522841) (lf 15772221512)) (node (lf 8560118009301034123428) (lf 1794139) (lf 3309933) (lf 8560118009301034123428))) (node (node (lf 114908697059465) (lf 101717107875993) (lf 15638012073) (lf 10603487262)) (node (lf 828750302635262088) (lf 106115557171377) (lf 8523849851) (lf 876596)) (node (lf 123705863938201) (lf 14966972615) (lf 3244331) (lf 876644)) (node (lf 11879686285) (lf 69825364418639) (lf 3416479) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e0a782bd05dd 0xb243cec4ff0a31 0xb640fc479f89e6 0x16400a42cf859e) (w 0x17fc2ea47a1809e 0x92c04f82548bab 0x1e9620d83c28f47 0x16422dec60b0b79)) (q (w 0xfe43cf47a78c16 0x1eae2ff85fc8f53 0x79c16381b304c1 0x152c2b5857f0356) (w 0x42a285490a8e 0xa5408b454589e6 0xd7a2a3c129025e 0xd7a2b5c411080e))) (q (q (w 0x98a3d6c40f080a 0xf123d7c0b90496 0x182c30447b1818e 0x14643dac5fb0f67) (w 0x13c420087b78a16 0x30c00a47b989fe 0x27407547bb817a 0x1eac2f247bd82ba)) (q (w 0x1f0626085070f7f 0x1b5a3e1c09b04a9 0x150439947c58516 0x5e434c47c78ef6) (w 0x3f23e4c77b0e66 0xb5c0fc47cb82ea 0x5cc07e42cd859a 0x16242fb856285af)))) (q (q (q (w 0x1f362ff85a08ac7 0x13f43e2c2890f89 0x16c62fc85b08f9f 0x1f460c581730d25) (w 0x1722142c28501fa 0x13ba3e9c6090c16 0x16222f6c5590bda 0xa1439447d58bee)) (q (w 0x5d434442858dc2 0xa1607e82850316 0x16123ebc2db0a55 0x121c27e47d98f4e) (w 0x4742b182588fb7 0x1f762ac8584823b 0xcc43efc1bd08cd 0x1f8e19884668fc3))) (q (q (w 0x161a2e6c5cf0b99 0xcc41e347e58f9a 0x18fc14386448fcf 0x17dc2da47c58f8a) (w 0x1fa620683c48b6b 0x14623f5c28b0da5 0x182c2cf47ed857e 0x1fc60be865c8fdf)) (q (w 0x96a3f9c7a70b3d 0xbac3fac5a30faa 0x1fe624084fc8fef 0x111a3fdc16b0289) (w 0x15542b247fd874e 0x16042e385b28aab 0x160a2b2c1e70696 0x11522a7c1e70a9e))))) (q (q (q (q (w 0x107c3d8458389d6 0x10a43e9879e8fff 0xd141b183468fa7 0x20062ff858686c7) (w 0x1632401c28b0db9 0x1822402c5b90b9e 0x201e17987ef8fde 0xee2404c7e505e9)) (q (w 0x202e12c84ed89da 0x1bc22dcc5cf0b71 0x1ca2406c6fb0316 0x1a4a407c17f02fa) (w 0x782408c17f02d6 0xf22409c19b033a 0x2440a14815881a 0x16062c081e6902f))) (q (q (w 0x5d440cc4130889 0x20761f284409037 0x11fc40fc1bf03c5 0xda4197835e9043) (w 0x208e23f8349068e 0xdfc1f1836906bd 0xfa2412c445088e 0x30400a410b8216)) (q (w 0x15442c948278196 0x52414c58704c6 0x304340c6810d1a 0x1a42346c0c70196) (w 0x1a3435c873d0f76 0x67413a86a68d1b 0x4e609c80949057 0x20b606480bf0029)))) (q (q (q (w 0xbba417c7550e3e 0x1f5430048318fe6 0x20ce28582550fab 0x142a41ac5f70c01) (w 0x14c43b848378faa 0x180428548398eda 0x16243b8855309fe 0x86415382530a52)) (q (w 0x71439381a50496 0xa2427b86df0e22 0x1be40ce828b0506 0x20e241dc76f0ed2) (w 0x142c28784ff092e 0x8940a582f49073 0x1b7c03181e501fe 0x94c04b819f034a))) (q (q (w 0xeac314483d84aa 0x135e112822f09ae 0x72c0a5803d01fd 0x12543b684d705ea) (w 0xedc22a845708e2 0x1b7c0d2825b012e 0x13ac1258711037a 0x16242eb81b1107a)) (q (w 0x15442a985750b42 0xa9c41c85fd0c02 0x58421444d789fa 0x8fc26286290a26) (w 0x7943378389044a 0x9c01280a70692 0x2ac3dd80ff04d2 0x1ea434882d702e6)))))) (q (q (q (q (q (w 0x6f4388824b09e6 0x5860d8819d00c6 0x116427583b704ad 0x694238823f88a6) (w 0x16242eb81610dbe 0x164430485cb0bca 0x18042ac85510aa6 0x125c28385fb0bfa)) (q (w 0x14fc3b8876d09fe 0x13f426b87270a6a 0x1dbc37c87691076 0xec18c83310c9a) (w 0x5861ec846108be 0x1d8a26bc3d70ead 0xf5c37b47bb87ae 0x20ee3da85089073))) (q (q (w 0x142c13087a70bf5 0x20f627f82bf09e6 0x20fe32082830ddd 0x192a420c3d70e1d) (w 0x1384129484387ae 0x154c30485890f3a 0x142c2fd86010ab2 0x14941f9876509fe)) (q (w 0x33413983c50572 0x8c415e82ec8a4b 0x15443b0868f0b42 0x1d942c385310ffe) (w 0x2104125883d04a6 0xf5c3ad81a50a4a 0x982292c2a70362 0x14944214845857e)))) (q (q (q (w 0x149627b87bb1072 0x154c2c485d7047d 0x125c23885070c02 0x1c940d2853f0ec2) (w 0x5211fc3d70eb6 0x1eea2a9c0a7014a 0x1d9211fc839047e 0x211e1eb87250a6a)) (q (w 0x211c3dd84ff047d 0xf640b084d70a4a 0x14961eb8802847f 0x17f2401c3d70db9) (w 0x212617787cd8f9a 0x125c0ac82bd0a1e 0x1ffc3b0868f1097 0xa9c41e87650a62))) (q (q (w 0xae440b484d8496 0x15c28c8079002a 0x3e407e83f300ba 0x1a3c0638173078a) (w 0x17ec2ac86090f52 0x14fc3b084970a0e 0x211c39284f309fe 0x21041eb875b109a)) (q (w 0x20e440181bd0372 0x8fc42185250f76 0xec0d8819d0632 0xf640b084d7066e) (w 0x135e153883c847f 0x14a41eb87250eca 0x71442082190496 0x210c14482830516))))) (q (q (q (q (w 0x8fc27e87bb1072 0x6c40ce83d902c2 0x586230845f0076 0x8fe2c385ff0ae9) (w 0x8c42388253039a 0x29c07f4525834a 0x2fc41687a10ab3 0x3e405287a0902f)) (q (w 0xefa3d0c81701fa 0x17dc2d148178156 0xf340b0482d8aee 0xefc2ab85c482c3) (w 0x20dc12945c58b36 0x16c42f04847855e 0x17022d8c4ad0696 0xb0c17945c18bee))) (q (q (w 0x17dc2d6484d82b2 0x183c2fb85948b5b 0x213e28c82610b2b 0x15da428c0430c25) (w 0x17f428545778bee 0x92c12948538aa2 0x215e271845290ab 0x13cc42cc24b04c1)) (q (w 0x21760d2845490b7 0x170a42fc4e908a1 0x6940e645c38b9e 0x216a431c47110c3) (w 0xafc427485b857e 0xfe4164884e90cb 0x1152433c4ff09e6 0x142a434c1a508e6)))) (q (q (q (w 0xc74392486b8bf6 0x125c38d486d8e56 0x1f94177486f8e2a 0x14a2439c25510e3) (w 0x804269426b84d6 0x13d43d7420189b2 0x134c10084a68f5f 0x8440ea81c48403)) (q (w 0x21de3e6850890eb 0x157a43cc4bd0a11 0xacc166455f8aae 0x21ee0b6830b0612) (w 0x1bda43ec3310e1d 0x274332487f8662 0x22062da8600813b 0x15262a585490001))) (q (q (w 0x1e1a2a5c1a50f0d 0x95a441c765063a 0x6943b4454b8a96 0x13641b384a6910b) (w 0x125c3b0488789aa 0xfcc1e248898eb6 0x1bf2446c0ab1117 0x1c3a447c6f7063a)) (q (w 0x15ea448c715063a 0x155c2cd457b8aae 0x27c12582568b37 0x155e2ab858e9127) (w 0x11422bfc57f03cd 0x11cc3c1489589c6 0x22663e6850e912f 0x1c122f3c5e90bcd))))))) (q (q (q (q (q (q (w 0x8c4431489b813e 0x227e2ea8574913b 0x272450c09f04ad 0xe44313409d813e) (w 0x1b409748a38716 0x229e2738518914b 0xc743c248a9908a 0x6943c248ab8ec6)) (q (w 0x17a42bc48ad8e0a 0x22c616a8528915f 0x22ce0c981971141 0x99a2adc5f70ab5) (w 0x21d245ac4f5057a 0x138412f4875833a 0x9f4388425f84ce 0x13dc13942678e4e))) (q (q (w 0x69423981ce916f 0x22ee083812a9173 0x95445ec4e70a15 0x15442c385fd117f) (w 0x230608380948aa3 0x1816302858d117d 0x2192461c0530105 0x182c2b9486589e6)) (q (w 0xaf442c48c58b22 0x23264388252918f 0x17ec465c4970a0d 0x233e12584d6919b) (w 0x230a3d0c2830f41 0xa5415a48c380da 0xad603180fe852b 0x1e840e288d18516)))) (q (q (q (w 0xec18c819d0aa6 0x1e8611782f48aa7 0x15e428485e90c05 0xa9c292889d09ce) (w 0x3341e24579892e 0x221644286de91a7 0x7a429288870f2d 0x1e643c382a70496)) (q (w 0x1c7c0e286ed0e6a 0xa2c14488750e0e 0x6c43c984fd0506 0xa2c0e248d5833a) (w 0x14a410c84fd0506 0x235601d819d11aa 0x6740e282190a51 0xf4437c42198076))) (q (q (w 0x1f6412a48d78c82 0xa9c05c88b511b3 0x190c3e286390496 0x1fcc12f48b587a2) (w 0x18a4057823505e6 0x1db439386910e22 0x1dba45ac8b50c9a 0x22d432c88db87a2)) (q (w 0x21404a809711ae 0xc8c1b5814b002a 0xe6c4118349088e 0x7dc14b88870f5a) (w 0x384170807b03d6 0x6740d884050826 0xcec29482b9038e 0xa1c0ec852706fe))))) (q (q (q (q (w 0x117c43a82190372 0x21601d831908c2 0x193c070c3d10ecd 0x1d62042c161010a) (w 0x149c205864f07b6 0x58423080850662 0x117c27e846104d6 0x8661e88770810b)) (q (w 0xf6c3b2426b8662 0x21432d826b06d7 0x21622f846111aa 0x6c437685790f0d) (w 0x150439a853d0f2e 0x2140b0877d0f32 0x182c2c287a284d7 0x13d405882650b22))) (q (q (w 0xa9c0d883310ee2 0x1df43cc85410e6a 0x1c7c125808502c2 0x9ae1b5826b037a) (w 0x16242fb86010a1d 0x1dc23d6c2a706d7 0x1d9402b8827079e 0x5fc2a980ff01f2)) (q (w 0x95404b80a10cfa 0x6e438f824b0f5a 0x15e424b86ed037a 0x9ac32d84f70f0e) (w 0xc640ce81b1054e 0x1e5c3cc85410e6a 0x2140b0877d0a7a 0x15e43b941b98e0e)))) (q (q (q (w 0x1de43bd81b10df6 0x58429a87290a62 0x9ae04281b90a66 0x175c46384df08a1) (w 0x18042ff85f70b26 0x182c2e945538bfa 0x216422885910bfb 0x154c28484dd09c6)) (q (w 0x1a4c237831d057a 0x125c19887ff0eb2 0x52c1774553854e 0x209e0b588d09047) (w 0x95245ac5fb0a1d 0x2ac07d809706d6 0x22d4305859104ca 0xdae12581b100c6))) (q (q (w 0xdac2c8c3cf0eb1 0x6c42a9876709ea 0x9ac37081bd0e26 0x1de43b9849709ee) (w 0x1ca437d82a70a62 0x6e4299877b0a6a 0x1d9a1b5c161010a 0xae4058852f083e)) (q (w 0x231c42c82650d26 0x164c300850909ba 0x161c2c485ff0bee 0x92c1b5864f0f46) (w 0x1dcc37d8497054e 0x9ac37081bd0e26 0x14d43bc877b0e52 0x2140dc85310a66)))))) (q (q (q (q (q (w 0x2160b084610362 0x6e620082c30a31 0x9ae14180c504e5 0x95c1b5c4eb08a5) (w 0x17dc2c785d709d7 0x154e30386010b52 0xd9e26c836709a9 0x1be22c3c04503a1)) (q (w 0x8ec16745898786 0x18222c7c3070616 0x20d42eb45fd8bfa 0x22d622c8509106b) (w 0xf0a46ac4090785 0x34c1e348dd8806 0x114020862691bf 0xac415981f891c3))) (q (q (w 0x238e209852a8563 0x49c09783eb022d 0x7fe0c2830b03fe 0x3f2472c3810971) (w 0x10043cf48e78066 0x284157880a91d3 0xc2c16882b09017 0x220428648eb8612)) (q (w 0x17dc2eb48818772 0x23b624087028baf 0x1a12304c7dd0c11 0x15ae37a87010ad6) (w 0x20aa3eec40d0889 0x102422248ef819a 0xfb422348f1872e 0x100c1f5844091e7)))) (q (q (q (w 0x23de02c855891eb 0x142247cc2af0f71 0xf3c37c48fb892e 0x14a422e827091fb) (w 0x125c45a445d85aa 0x100434c48b5863a 0x202a47fc76f0f32 0xee2405c5b70b16)) (q (w 0x117c13a4805900a 0x176222fc0cd078e 0x17a640585d98bd2 0x7607e801d01f1) (w 0x14f4480c47709f9 0x24160e082709207 0x119a483c2cb03f1 0x1efc2644909806a))) (q (q (w 0x243627f890b8a0e 0x9d2487c2b9060d 0x2e434b49118386 0x13c40dc49138e36) (w 0x245e16187b8922b 0xf1248cc21d04e1 0x8bc318491b8816 0xaac48b491d8462)) (q (w 0x169e2d485a6922f 0x52248fc61105e2 0x86e16e82770436 0x142a490c38f0991) (w 0x8cc32b492389fe 0x8cc3ca49258c26 0x11e41a349278c66 0xb744824929874e))))) (q (q (q (q (w 0x24ae1c7861285bb 0xada477c25d11dd 0xbc20f8c1e903e2 0x6e215bc4971132) (w 0x13c416184ff123e 0x24b623d84fc923f 0x15a245ac4ff1169 0x20ec3ce45698b52)) (q (w 0xf0c22d85269077 0x24a2498c40b125f 0x13fc0dc4929866a 0x24ce15c852a8373) (w 0x201a49ac4e704c6 0x1c72403c1b90586 0x1e7249bc6990172 0xc6419d49398802))) (q (q (w 0xc9618b83248677 0xc9a194c3170651 0x6740e24327862e 0x12e624984b8838b) (w 0x129a252c4910949 0x66c0d744a78922 0x239624988e4835f 0x128a49dc53d0ff1)) (q (w 0x6540db44a38912 0x12b624584ac836f 0x20820d5c1930355 0x1b44417482180a2) (w 0x230e0bd88c2905f 0x21123f6c4f30fd9 0x13c40dc484589e6 0x24e627889388373)))) (q (q (q (w 0x22d2412c3171049 0x13cc42748b588de 0x201e2788806909f 0x7fa49ac4dd1269) (w 0x64c2a241ff83d6 0x62a680008a8b 0xa420f3c57d03cd 0x16cc1a542918b3a)) (q (w 0x15362f784ee8697 0x13ba2bec5f109dd 0x17cc277459d8bea 0xa46305829089df) (w 0x15f22a6c5ff0a99 0x173c2ae457d8bee 0x159e2d485668abb 0x15820f3c5f903cd))) (q (q (w 0x171c00045618b8e 0xd2e2e3834a8003 0x522d4c7490029 0xc5c00a435586aa) (w 0x16ce3568014862f 0x52186c30d0029 0xd3c00a43198632 0xd6e1ad8014869f)) (q (w 0x522e3c6db0029 0x1ce400a45cf8e8a 0x17c639180148bdf 0x522f9c7510029) (w 0x1d3400a45f58eaa 0x17e639e80148bef 0x522ffc70d0029 0x1d0400a460b8c92)))))))) (q (q (q (q (q (q (q (w 0x1ab637a80148c93 0xd7a00ac6250029 0x1ac41af40138026 0x26004835e8c4b) (w 0x1892007c00f06bd 0x1b142d4435f8d8a 0x6460c885b28b53 0x171a186c6af0619)) (q (w 0x1b042e745b38d3e 0x173e35a85ee8b8f 0x17ca2f7c6ab0be1 0x1b442fa45f18d9a) (w 0x17d636485f68be7 0x17fa2fbc6b90bf1 0x18f430545f98d4e 0x182e35e86488bff))) (q (q (w 0x52312c6a30d59 0xacc0ff40158c32 0xace0d284ea83ff 0x13ae06480bf0bdd) (w 0x94a30cc1a508b1 0x24a22c1c1a50b06 0xa9c33d4649809e 0x17542c146ab854a)) (q (w 0x2fc18b45839002 0x15442d046ad8192 0x154605082a505ea 0x155c2eb836b04a5) (w 0x125c28486070c02 0x98a1b5c1a508e2 0x98a358c2bd0172 0x3a36dc6110b36)))) (q (q (q (w 0x6ba37ac405081e 0x20840f0870d83fa 0x2482391c1bf08fe 0x1c7a39cc235092e) (w 0xd1239ec2c3057a 0x2fc06486ad0632 0xa9c15586648d5b 0x92c46c87ae8e83)) (q (w 0x2fc3124745857a 0x6f423247498192 0x162c2ec84528e9b 0xdac129875189c6) (w 0x1d5624b81a508e2 0x94a16cc2d90611 0x8ec48348219012 0x23661858307046e))) (q (q (w 0xdae1b584e70ea9 0xbd2483c7ab0a1d 0x138c28349219132 0x24a62ea87ab08a6) (w 0x8ee11d823703f1 0x73249ec23105e9 0x25249fc1950326 0x944131494181a2)) (q (w 0x9ca056c0ad04a3 0xcb43d2494385a6 0x3c00985ee928b 0x6d413249478012) (w 0x2400785f29293 0x114c35f494b8f26 0xf0a4a6c1930332 0x3642f9494f8662))))) (q (q (q (q (w 0x254e057826292a3 0x1d0c3a7849708a1 0x1e324aac30f062a 0x255e244848f0a12) (w 0x24a24acc4ff11f5 0x123c283495b892e 0x257e281850a92bb 0x82e104820b0a2d)) (q (w 0x97a4b0c48d08a5 0x9824b1c209040e 0x12244ae42098412 0x257614f895e84c3) (w 0x257e3cc841f0d31 0x1e5c3b284790fc5 0x259625784d88fc7 0x259e247848b0a29))) (q (q (w 0x11e44b4c33108c5 0x12244b0496b895e 0x25b644a850892c3 0x171a4b7c029062d) (w 0x25c60048013001e 0x251a4b7c19b12dd 0x257c3eb49478e5e 0x128a3ebc7990d32)) (q (w 0x12b21a5c34b0bbe 0x70423244a38bc6 0x3c2fb41c18966 0x12ce3b580130012) (w 0xbcc2efc82d03a1 0xccc06c83c68bc7 0x147426e851a8667 0x147617987ef0a37)))) (q (q (q (w 0x1ecc13184e70fd9 0x138c286476b8f4e 0xb3c294495f88a6 0x1142167c539047a) (w 0xcc41a34539906a 0x16543d4497388f2 0x2126424892292eb 0x12bc2934977857e)) (q (w 0xbba4bdc53112f3 0x20b4175487790ee 0x1e4c009894a905b 0x12c419b84689297) (w 0x25fe279851692fb 0x13cc3d387b31151 0x26062ae80ea9153 0x7e244bc475112d))) (q (q (w 0xf1a11cc23d0472 0x1754228423d8672 0x4c00785f49307 0x1e9c13149858f16) (w 0x13cc3b549878b3e 0xe7c19183488ed7 0x140628085069313 0x2486154849f1241)) (q (w 0x262e196841d0785 0xd124c6c04b068d 0x1daa4c7c3630652 0x8740e2476b857e) (w 0x26224c8c46708c6 0xeac1a3498980aa 0x841a0404b8096 0xca41a04993868e)))))) (q (q (q (q (q (w 0xc8c1cf8342932b 0x10541e1432380aa 0x118c04284648687 0xa9c28449978a22) (w 0xdfc1e0833a9333 0x24c08b499b8072 0x267e29f84fc933b 0xe4c22249a18902)) (q (w 0x87c03c49a38822 0x101c10fc147028a 0x153430649a586ae 0x26a63d588fa934f) (w 0x16d42eb885f0771 0x220242fc50f0c02 0x1432440c4e309d2 0x16e430183b909ca))) (q (q (w 0x139622885db0bb2 0xb3a2dcc5b90771 0x31c3f442cf895e 0x242601989088bb7) (w 0x143a4d5c0a10cc5 0x14e615384970a72 0x26b627f88530c19 0x26be053805301fd)) (q (w 0x9d24d8c45d09f9 0x3341e349b382c2 0x5c406180fc936b 0xc407f49b7808e) (w 0x14d429549b981f2 0x26f624b890c9377 0x26fe231816108c9 0x2706053805301e9)))) (q (q (q (w 0x24624e1c4f10f39 0x85c15849198442 0x5b416d83070a5a 0x40408d487b90f6) (w 0x271e1d384da938b 0x1ede27f82af0f6d 0x4a2263c235098d 0x111209dc13b027e)) (q (w 0xf5c39b413f874e 0x272e1f3894e9393 0x272c4e6c3db0e6d 0xa9c1b549cb8c8e) (w 0x14f43a7874b139f 0x272439f84410e86 0xa2c36c83c501da 0xf9c1e189cb0662))) (q (q (w 0x24c1e249cb87ca 0x150422049d187ce 0x27561ec873e93a7 0x36c09b872113a6) (w 0xa2432389d1078a 0xf941f389cb0e42 0x274619887369397 0x25da4e5c9cb0de5)) (q (w 0x1c843a982ab02ba 0x11044e985330e9e 0x42433583d90e7e 0x1c2c07280db026e) (w 0xf941f383c50126 0x275e4248752826f 0x14ac4eb49d98a66 0x275e15e82ab13b2))))) (q (q (q (q (w 0x275a4ecc18b13a5 0x4640888297029e 0xec2088c68b07ce 0x110421f80530a7a) (w 0x29c0bf80ff11ee 0x276439081110cd6 0xf9c1a883570e9e 0xf5c4e8411187ca)) (q (w 0x15a416481328233 0x27463d483f90c22 0x1cfa4ebc92f09f9 0x191c06381110232) (w 0xf0c049830d026e 0x272c1f3870b078a 0x46602b85588223 0x1cea09bc3d10e75))) (q (q (w 0x18122acc111079a 0x1c843a787410b72 0xc4c1e6873f13b2 0x1bcc1f283e7061e) (w 0xbb443c85168c0b 0x17b42d0860d0bf6 0xc4c12582a70a9a 0x21e615f84ff062a)) (q (w 0x1d2c3a789cb8de6 0x14cc29e87210ea6 0x18124edc4f513b2 0x1816379866b0142) (w 0x18140bf89db0881 0x4dc32385590e7e 0x1cec1f283e70e16 0x17b443541118222)))) (q (q (q (w 0xc54189824b054e 0x151e038854687cb 0xc322acc40f0a59 0xe5c302c0130012) (w 0x276e1be814890d7 0x21aa4eec0a104a9 0x264c4ca486b8742 0x277e23d8736932b)) (q (w 0x217618a830f10b9 0x17724f0c3990889 0x279612b89e38aae 0xf1a4f3c32d078d) (w 0x3e24f4c3c506fe 0x46a4f5c2890316 0x9522b1c2550ac6 0x254a4f6c5ed0b0a))) (q (q (w 0x201412a49538496 0x201618783130142 0x92c157809b0ac5 0x27be4f182528ac7) (w 0x1cda4f8c24b0bd9 0x188a4f3c3d713ce 0xde44e888c302ae 0x44c06d8753070a)) (q (w 0x262c4a283c30d16 0x444080870b065a 0x24c18680ab0e9e 0x44e39f89e71392) (w 0x1cea0abc98705dd 0x5f407c41138226 0x25543a543858512 0x251611782f29187))))))) (q (q (q (q (q (q (w 0x262e198847b06c5 0x24c186800900b2 0x191c39b87470fce 0x1cec08983d907ae) (w 0x2012089c73f0222 0x1bcc125830d855e 0xa2c36c48058cd6 0x1cfc1e681129393)) (q (w 0x21ae3a3886a8227 0x45414bc2970a55 0x21ac222881b02fe 0x274627f87ec822b) (w 0xf9627f84f307c9 0x27ce3a789e78de6 0x27d6144854109f9 0xa9c3a187550db1))) (q (q (w 0x1bcc3a5828b0496 0x1d4c299811509fa 0x27d4390874f13e6 0x13d42e2475588da) (w 0x1cec15e80b90f5e 0xc44209840b0d16 0x27424f9c3f30626 0x1d4c27984ff134e)) (q (w 0xc5418983f313e6 0x14e437949f38496 0x14cc08a87430e96 0x1d543a78315061e) (w 0x45638581110226 0x1d3c08a89e70ea5 0x240c3a541158e16 0x4544f986f28eab)))) (q (q (q (w 0x456089874f0e16 0x16fc49d85d51185 0x13d41e783bf0e6e 0x102c345873b0172) (w 0xc4c18883f30826 0x45c04889ea9187 0x26ec14b82db133a 0x11b42a082891186)) (q (w 0x27c42e9409193ea 0xc5418989550de6 0x13cc27f8755052f 0x27d423680910ea6) (w 0x1c2c08a87210512 0x246089874f0222 0x174c143885d0db1 0x92c4f985ed0e42))) (q (q (w 0xc4c48186f30e86 0x45627f84f3062a 0x48c33585630de5 0x404222843d0296) (w 0x21ac08a81238a7a 0x158e05883be822b 0x1d2a3aac5d512a9 0x44c0888115052e)) (q (w 0x1c2c27980910c8e 0x1d0a08ac74f09fe 0xc442b1429788e2 0xb244a945638626) (w 0x1cec206868b1187 0x16742e1859b0ac6 0xc54189824b09de 0x13be1f984ff09e6))))) (q (q (q (q (w 0x21ac09145638de6 0x1b6414b874a8247 0x150427e82870246 0x158c37983e50e42) (w 0x444385811508da 0x24432381130e9e 0x14ac09e80da8223 0x4dc48d840b0126)) (q (w 0x1d4c29980910c8e 0x2792048c1130222 0x2732049c85d034a 0x5dc222411188f6) (w 0x45619c83c28227 0x10343a9879f0d15 0x174c39f87b30816 0x1d2c39b895507ae))) (q (q (w 0xfcc236847708f6 0x244385874f022a 0x4f61ed86468247 0x119a14bc50508a1) (w 0xdc1e345638672 0x254e233885d8672 0x244091899d8672 0x16ae3aa85aa8247)) (q (w 0x149a3aac17f0881 0x24244c749cd896a 0x2796001847b066a 0x1cda4f3c16f0881) (w 0x1cec04889e5079e 0xb3418240918246 0xb36125854c8247 0xbba1f3c3e71039)))) (q (q (q (w 0x21aa40ec2bd02a6 0x3c302486b801e 0xe5c3a3886a8c0b 0x18163a3860490d7) (w 0x1812252c2050949 0xfa24f8c4030812 0xdec29649f7880a 0x1fc10f452d86f2)) (q (w 0x51407b802f06fa 0x516186866a805f 0xd1a186c3ed0e9e 0x13cc4e5437d80c6) (w 0x1c843a9874f0e96 0x10f44ec85330a7a 0xfb4402874e9397 0x21e24e5c9cb100b))) (q (q (w 0x1d2c43cc72109e6 0x14f42a087530e9e 0x27cc3a749f98a66 0x27e4223818b0e42) (w 0x20164e588050de6 0x13bc3a9840b026d 0xc3421e874f0e16 0x2014323824b13f2)) (q (w 0x1cea09bc6f30e16 0x5fc22289f1079e 0x44405086470cd6 0x11f439b86d90126) (w 0x1bcc3a1824b08f6 0x24e23681370e16 0x512088c2bf04c5 0x18144fb814587d6)))))) (q (q (q (q (q (w 0x17b2186c997096a 0xc343a984f309fe 0x24c379874f0496 0x24438583150626) (w 0xa1c43c4093826e 0x11c418686d90ea6 0x1d3c4aa87430496 0x13f4048870b0de6)) (q (w 0xc3604985d3026e 0x1bca089c4130225 0x1cdc3a186d910d2 0x174c186847b08fa) (w 0x24e18a830f0126 0x101c28f82c90d15 0x183c0a2843d07e6 0x1d4c27984ff0afa))) (q (q (w 0x12a425884af0c0a 0x1bcc3a782010496 0xc54189874708ee 0x2e42e287ae861b) (w 0x101c3a9868b0592 0xfcc1898311080a 0x24c186874a89df 0x1bca049c1370e16)) (q (w 0x1c2c049813793f2 0xc360d8846a8127 0x15f602185ab067d 0x1d2c39b862308ea) (w 0x181443583930732 0x16ae1c4830f0622 0xfa4379824b0289 0x24c048870b0b56)))) (q (q (q (w 0x13bc37945ab8e9e 0x1cec30284ef89ea 0x1c2c2d589f106f2 0x13bc39d45ab8126) (w 0x5143a744ef93e2 0x244379824b07d2 0x13f2048c70b09de 0xa2c09e414588fa)) (q (w 0x4dc09ec47d09fa 0x24430283930e6e 0x16ac36c80930e16 0xcfc2d685a28123) (w 0xc3c188857c89df 0xe2409e86d908ea 0xe843a5839b0e6e 0x24c04883a30c46))) (q (q (w 0x1cfa048c70b026e 0x277c049c09107ae 0x4f604889d4826f 0x255427e84711391) (w 0x4f432385d9026e 0xa2427e41378e86 0x1c84188c47b061f 0x143c1eb82a70e6e)) (q (w 0x4f432381370c06 0x1d3c3a184970de6 0x1cfa09bc0910e7e 0x94a09ec091079a) (w 0x254c4c8457d854e 0x1a2a2d5c47b0662 0x150c3ff87431096 0x1cec09b84bb054e))))) (q (q (q (q (w 0x1cfc1ec8647027a 0x1d3c38582e90122 0x17ec46587428123 0x1d3c27984ff0bda) (w 0x24439085350ea6 0x1c2c18a83130496 0x1d4a048c6f3026e 0x14fc298872107ca)) (q (w 0xf944b58752826f 0x1d2c38586f30e9e 0xa1c2d543138122 0x4dc27e83130e42) (w 0x2443a584810e9e 0x1cea048c70b0de6 0x2402048c091027a 0x1cda09bc53f0512))) (q (q (w 0xbba048c0910126 0x13c07b409382c6 0xc4e0de8274827b 0x78218ac3a70691) (w 0x13c07e43e5837a 0x14d447245c58192 0x188e03183488c0b 0x86010802701f5)) (q (w 0x1082323c0351369 0x84c472466b86a2 0x78c3ef846504e2 0x3f2109c063037a) (w 0x52c07e468b80c6 0x1d8c1e7876e8db3 0x1c8610b84b88e17 0x17fa39bc2810fb5)))) (q (q (q (w 0x1954004800f0026 0xe4c1cd800e8e77 0x1e2c00489848e7f 0x13fc157850a8e87) (w 0x1d2e156850a8e8f 0x15f23a9c0cd0791 0x6422bec193032e 0x201607c801d014a)) (q (w 0x201405e89af0321 0x219c3524805936e 0x65406380cd0cfe 0xf4c359484b832e) (w 0x1a9405f819111ee 0xc40cb819510ce 0x72a1e9c84b0d6e 0x165c34e88af0466))) (q (q (w 0x1a940c8826500ae 0x201406280bd0c2e 0x1adc27883d30cfe 0x2ac01e80311096) (w 0x6540be80f901fe 0x1a821e9c193032e 0xf4c402c65f108e 0x1aec36586c709fe)) (q (w 0x1504144853f0d9e 0xf4e0c981970a6a 0x1a8415388710af9 0x1aa40ac82c310cf) (w 0x3e40b5880490d7 0x20160c981970506 0xfcc1fa83c50d6d 0x201435282bf109e))))))))) (q (q (q (q (q (q (q (q (w 0x13fc3548197032a 0x3da402c86b0cfe 0x72c179803d0296 0x165c3d388af0b3e) (w 0x1a941188845057e 0x65414582830d3a 0x1a82435c193032e 0x21c62d382f5054a)) (q (w 0x8c430b805d0d39 0x20143654879846a 0x15f2402c09707a6 0x202635082a71012) (w 0x25c07c89538296 0x15f24aac8790d96 0x1a8434e81cb047e 0x25540c981950516))) (q (q (w 0xf4c354803d10f2 0x1b2c29886c7012e 0x3da4aac8050d9e 0x254e1e986a912a6) (w 0x5ec32f80a10d41 0x185c34e828b01ea 0x25544a982350462 0x1b3c29886c70d96)) (q (w 0x25c1e986a9100a 0x181c47d86be900b 0x5fc32f82ab10e2 0x3ec07c88790296) (w 0x1b2c36784ff10d6 0x1aec29e85330d8e 0x25c1e986a9100a 0x1e9c2cf82ec81f7)))) (q (q (q (w 0x65c0ca8845057e 0x201615386a08cbf 0x197e29986cf0cbe 0x201c0aa80530c2d) (w 0x2fc35b867f0322 0x197c35280cd018a 0x197e01885330d9e 0x19fc06288650d49)) (q (w 0x1a7445781ca908b 0x13d413280570b2e 0x2f435286b70322 0x65c0ca80c5018e) (w 0xc401e80ab0326 0x1aec0ac88088323 0x1b2c0c8867f0cbe 0x169c40282ee8323))) (q (q (w 0x56416189150c22 0x211442586b709fe 0x13fc42586b707ea 0x14c436586bb0d9e) (w 0x64443c86c70a7a 0xf4c3548197032a 0x72e2be86a08323 0x164c400865f8d96)) (q (w 0x1a9435b84f504ca 0x65c0ca80c5018e 0x201605583d30d52 0x2004404c57d0d95) (w 0x211615e825f0b26 0x212e0ca82830d4a 0x10a2422c1951089 0x1b1c1fb850f097e))))) (q (q (q (q (w 0x1b3c29985310d76 0x168430381b905ea 0x20042ab87b30b9a 0x15f415385850b1a) (w 0x1a9406686b70d96 0x64407f814b108a 0x2ac402867f1096 0x3ec35083d30d52)) (q (w 0x178425640fb812e 0xf4e0de82708323 0x25321fbc2b904d5 0x8c424b893f113e) (w 0x11b423e869d0d7e 0x20d428344ad8d8e 0x12fe35f8497129a 0x64c2e6c31d08a9))) (q (q (w 0x8cc49f45e18332 0x21160a782ee900b 0x19fa425c64701f9 0x219605580b90f96) (w 0x1532256c4770959 0x15360cc8197076a 0x21ae27f83f50a29 0x21c635f84971299)) (q (w 0xcea091c1730245 0x19fa43cc4650702 0xb5416986cf1272 0xf3435d42d38572) (w 0x1afa49fc9f5122b 0x25562878953892e 0x25524b5c53311c5 0xa9c2be85570c0e)))) (q (q (q (w 0x24fc35449558d42 0x12bc4cb495592aa 0x1aa442d86ce930b 0x1a840ca853f0a62) (w 0x1b3c15c88e2935f 0x231c42d88590cfe 0xf3435d89f50d52 0x6544aa86c7135e)) (q (w 0x175443848c78d42 0x255623b86c708da 0xa24132803d10c9 0x12b434e86a9039e) (w 0x6544aa857508fa 0x231c2368193032e 0x14144a64265922a 0x1a840c9819704a6))) (q (q (w 0x15342c985d51002 0x1aa2256c2650b26 0x95c2be80fb061e 0x20043508193032e) (w 0x12b423682650b26 0x1acc24389f484cb 0xc3e1e683cf0d76 0xa6c3d982d3060d)) (q (w 0x1afc438836b0ba6 0xf3435d85410316 0x1a7413286a50506 0x11dc363846d061e) (w 0x1afa169c6a1127e 0x11f4363869d0a4a 0x65c0ca84fd08ee 0x1a9414186a1054e)))))) (q (q (q (q (q (w 0x99616986a904ca 0x13fc2f685fb11f5 0x14cc29e86cf0d8e 0xed448a8199032e) (w 0xb4c35486a1054e 0x18ea132c6bf04ca 0x1afa132c26507a2 0x18ea169c6b30bc2)) (q (w 0x65c459825701f6 0x1b2a07dc6a10326 0xde4223426584ca 0x14d413e89b0861f) (w 0x13c436784f50d4a 0x11dc4c244ad84ca 0x181c2ab81ca8a0b 0x1afc36582a711f6))) (q (q (w 0x12b435484dd0d42 0x13c436785050d8e 0xa0c27e426584ca 0xf64352863b095b) (w 0x102c33f86bb057a 0x219c15c852b083e 0x149636582650d6e 0x9b415c825f0d49)) (q (w 0x246c27e852b0156 0x99435b81950816 0x18ec3ff867e8a9b 0x1aec292816702b2) (w 0x15f42c287a70a9a 0x1b2c13286b70d42 0x17844f181ca8a4b 0x1afc23684810d66)))) (q (q (q (w 0x14c429241cb8d96 0x11cc2f041cb8396 0x153630389228a4b 0xa9c2be85d38aae) (w 0x1b2c0e586cf0d42 0x120c14384fc8397 0x72c354857d8a7e 0x72c4cf86a88bc3)) (q (w 0x14942d586b28cff 0x224c2c585d90d7e 0x9f414486a50c76 0x99435b81930cfe) (w 0x178434e81cb0d52 0x22cc35041cb8d42 0x72e23b81ca8a4b 0x125c2f0c2a70a1d))) (q (q (w 0x1b1c35f86cb0cff 0x155c30386a10396 0x11b424382d28d4b 0x13fc4a9850685a7) (w 0x13f429a86cf0d96 0x72c363828705a6 0x155c303858b0bb2 0x21c2169c6a50d52)) (q (w 0x1b1c35f86cb08e2 0x1a742c585d90396 0x3ee07d82d385a6 0x197a352c2d30a49) (w 0x61c185465f85a6 0x201414d82250c2e 0x11f434e8253039a 0x1b2c43885dd0af6))))) (q (q (q (q (w 0x64c0cb81950512 0xb4c35081cb0d8e 0x197c35480fb08da 0x3ec292863a81f7) (w 0xc6c1a240fb85a6 0x1acc22b80630662 0x11c423785d70d3a 0x13fc28384bf0c02)) (q (w 0x14d435f86cf092e 0x18ec14484fd0d96 0x1adc0cc81930d4a 0x3ec0e586c704ca) (w 0x3ec40486a881f7 0x3fa07dc6a105a6 0x3043f3419380ae 0x6241d68444832b))) (q (q (w 0x666323834e832f 0x1ac20e5c36f0949 0x11bc39c426589ea 0x115e001872285a7) (w 0x2482252c2bf1151 0xc03544bf845a 0x13c4435406980d2 0x115e028845680d7)) (q (w 0x14961a28027131d 0x185e47088510c95 0x18ee25a840f0a4d 0x115612b89e308a9) (w 0x78232fc78112e1 0x2a20ddc04d0376 0x23ea34ec00b0006 0x8ec31346a190ae)))) (q (q (q (w 0x1a961c583910ebe 0x1102354c27f0625 0xfb4221430f861e 0xb6c47144438742) (w 0x1ace2ea82b28d63 0xbb235bc2a90a15 0xafc279824b130e 0xc401a83c88d77)) (q (w 0x103406883c48d7f 0x1b2e19888dc8d8f 0x3ec1fd83ff0ac9 0x181c2d382ec8d9f) (w 0x152607d85488e47 0x1602000c0fb0001 0x3ec2a7458181f6 0x15fe07d857e8a9f))) (q (q (w 0x15920f3c0fb03cd 0x138445340fb81f6 0x26fa2b2c25509c3 0xfe428d84a908fa) (w 0x15c40db47398586 0x42c045718002 0x202606686a8900b 0x1d6a428c09f10e5)) (q (w 0x200c0d2885787ae 0x219423d89be90cb 0x138425487391192 0x5641fc82c30a36) (w 0x121c03181e48e73 0x77602e81dc90cb 0xbba433c16103c5 0xb0c39c86110b4e))))))) (q (q (q (q (q (q (w 0x42b6473982b2 0x3c30541ab8356 0x15b63bb80130012 0xb6c32187af0c71) (w 0xf1216ac2b905aa 0x69412b42db81a6 0x78c00f81de90d7 0x195c495864a803f)) (q (w 0x229e1ed86dc90e3 0x4ba454c18b088d 0x3da101c2050406 0x6aa35fc0cb0d7e) (w 0x6ae12982550032 0x22fa0dfc1bf0ac5 0x158e3d588010142 0xaf413187f30f35))) (q (q (w 0x22ce15289dc8f37 0x29c05280390b51 0x11ac32a80ff01fa 0x19dc0d8803d008a) (w 0x15ec405886303a6 0x69430c85dd0bb2 0x1d7c3738497063a 0x11ec23e878f0f16)) (q (w 0x13f432f846d08ee 0xd4c24982250e02 0xbe417b835d06b2 0x9043c542f985f6) (w 0x6940e942fb8c5e 0x119401d84628b53 0x23c07f462f8926 0x1f6412b408f81fa)))) (q (q (q (w 0x125c272486384c6 0x127c07d44e5855e 0x231e29a8528917f 0x238627e827d10e9) (w 0x124c4f2847b08ca 0x15d44008892922b 0x89438081a503a6 0xd4c1ae865f08da)) (q (w 0x11f4373804506b2 0x6c413848938ebe 0x1eac283492183a2 0x231c3c984ff0aea) (w 0x1e2c24b849305f2 0xd4c1ae865f08ee 0x9f43c7892106b2 0xbe411288930e32))) (q (q (w 0x11f4373804508da 0x8fc12940458ebe 0x8fe0d2824b03a6 0x26fc3bb854111c1) (w 0x124c02284650c5e 0x1ddc2a08914808b 0x124c022847b137e 0x1a941c682fa808b)) (q (w 0xbee3af81f70d8a 0xd641a980450e75 0x26fc2b6404586ba 0xdac380438d93ea) (w 0x1504183878f0536 0xbec48546a58512 0x1a9424b84ff0ada 0x197c37381870f1e))))) (q (q (q (q (w 0x11b423d878b048e 0xe3423b847d0f26 0x124c0f68225118e 0xd7402282f903e6) (w 0x1e4a022c35306b2 0x11ec4fa41878a5e 0xbee01b88e685f3 0x216415389a90b25)) (q (w 0x134a1a9c4ff0e02 0x26fc3bb853d075a 0xc621acc4910926 0x5ec07b80a7014a) (w 0x9141ac824286bb 0x11dc0f9804503da 0x1140f981ed048a 0x90e24989be83db))) (q (q (w 0x11921acc1ed08fa 0xd643bb438d88fa 0x14be23e81ec86b3 0x61a352c4930e99) (w 0x61e24982b9057e 0x1e2c3c783530f01 0x6c40ea84f31206 0x11f44cb84650f26)) (q (w 0x1143978493030e 0x1a920c3c35903da 0x61c0eac71908fa 0x92c427418783da) (w 0xafc3c7870109fe 0x14bc23281b1010a 0xfcc022872f0926 0x1160f681d5030e)))) (q (q (q (w 0x61e249852f08d1 0x124c0c381d708c5 0x1f2a022c04503da 0xb820c3c063018a) (w 0x149c27e84130502 0x7cc24985330a52 0x1f9417641d583ee 0x7b602f834683af)) (q (w 0x1e020fbc2df11c5 0x1c040d8878f0af2 0xa04373827d0e5e 0x124c02284d50f16) (w 0xb7e24984650922 0xa1c232862f0389 0x1dda0f9c49303e6 0xf6432a4353937e))) (q (q (w 0x13fc28443598516 0x7542ab87930c0e 0xd6432a87770f46 0x125c1b586e70516) (w 0x1cbc3808781054e 0xb7c38c878f03e6 0x124c02284d50f16 0xd4a0eac4fd0922)) (q (w 0x7ce0ea84930a82 0x119438c81b110b5 0x181c2cd84930d4a 0x14cc3c984ff11f6) (w 0x7cc3978701054e 0x90c3bb853d0f16 0x1b9a16fc1d50f1e 0x14f43c582df06d6)))))) (q (q (q (q (q (w 0x1ddc38082a703aa 0x7cc397878f0486 0xf5c3af41d58f02 0x1c620f9c1d508f6) (w 0x94c3c9824b1162 0x614185829b116a 0x17642ab880b0cee 0xc7424b84590bba)) (q (w 0x1b9c3af878b034a 0x124c23e847b08ee 0x1e3c0ea846d008a 0x1c040f987770a82) (w 0x11f437340458f02 0x11dc3c541f383aa 0x126407d424383aa 0x273c38042df8936))) (q (q (w 0x7cc12187810f1e 0x94a022c0450e5e 0x1c8c47d41f3834a 0x75427c80448487) (w 0x7561268252808b 0x93600c808d1009 0xd4e2bf81b50a91 0x8b6154822d05d9)) (q (w 0x15221acc0a51175 0x72442c44918176 0x6d4000449385da 0x12660b489448003) (w 0x142224dc0a30a91 0xfb44a344a18942 0x1040e944d587d6 0x15260d884668a5f)))) (q (q (q (w 0x15e60d282a504b5 0x119a154c2a90941 0x9ec07c41c38386 0x8ac113857e8943) (w 0x75615081d4844f 0x9c2115c1750cb9 0x2d4128462f833a 0x7e602281f884a3)) (q (w 0x221a32ac0451049 0x114158465d808a 0x80602282008563 0x2233bc04511d5) (w 0x11446c4009808a 0x163e022858e8d4b 0x3a11dc0450475 0x114009400f808a))) (q (q (w 0x1b1602286f48027 0xb3a11cc0450471 0x11443d42cf808a 0x1bd6022873e8dcf) (w 0x17c2022c0450245 0x732091c0f9017a 0x62c3384701844a 0x24312471982fa)) (q (w 0x1cbe11884c88e47 0x1cfe00480130bf1 0x17c23afc05f0f95 0x1bd400487778026) (w 0x252a3c0c39b0726 0x1c8a3c5c39b0726 0x1e4e009878f801e 0x1f9600480130b65))))) (q (q (q (q (w 0x1a123f8c1730fe1 0x94a412c639013e 0x3c3bb484f89ce 0xa8c2c047778012) (w 0x27c37d487b853a 0x213c28548878c9e 0x18dc0508640909f 0x8ac3384893813a)) (q (w 0x17407f422b9022 0x22ee24289c69163 0x182a463c49708b1 0x19a246cc0a5014e) (w 0x3f2470c18b02fe 0x1d9408c8063105e 0xa8c0d3825291cf 0xa8e1c784c6834f))) (q (q (w 0x131e0bf81890c29 0x1cfa3f2c00f0fc9 0xb2c0fc473f801e 0x13406180f483f3) (w 0x7e616881f881eb 0x1f2a165c4ab0a2d 0x10443c942d180c6 0x82c17644ab880e)) (q (w 0x26405188048417 0x7c0d781de8f97 0x3140ba80f8900b 0x11f443c846691d7) (w 0x2456472846490f3 0x17c2490c17f01f1 0x1c0a495c0c9017e 0x14cc3ed493f8a0a)))) (q (q (q (w 0x1efe3df88fa929b 0xada087c10f1349 0xcac1df4953846a 0x25c605e85f892ab) (w 0x2616241853d09f9 0x3d60ba80f50245 0x265a091c8951195 0x17c225bc47d096e)) (q (w 0xd22026c057009a 0x164c13148958636 0x22fe24e88be9353 0x4a4d7c0bd0c49) (w 0x18924e4c3eb07da 0x272e0bf88f7011e 0xd2411283891215 0x2a4012802710ca))) (q (q (w 0x1a140ba88d1011e 0x115c4e58665122e 0x1c0c03186fd092e 0x121c4fa86f1130a) (w 0x1c144a6870709fe 0xf3c46b86fb0dee 0x235a054c3bb079a 0x71c1dd80a90fd6)) (q (w 0x272e28287068153 0x1e3a4eac47d13e9 0xfb43c7c3eb1392 0x82e160820a93bb) (w 0xb0613183bd13a1 0xafc42985930c1a 0xe2426448538496 0x14e61db853893bf)))))))) (q (q (q (q (q (q (q (w 0x3d2473c17f11cd 0x1aa207ac1750326 0x2940264193818a 0x27c60bf80fd1242) (w 0xb74232832f0971 0xb7624381bd0fbe 0x17d225ec4bd1331 0x5fc08c85c5011e)) (q (w 0x18c34b89170cf2 0x27ce32b8761030e 0x78a0c9c1930d1d 0x27de19784650e42) (w 0x64c109c4870425 0x192c16e86388327 0x17ec3d981b90326 0xf4427f89f311f6))) (q (q (w 0x5fc33e4193879e 0xb7604b80a111a2 0x10dc21883e90f15 0xee4080831b0692) (w 0x18042b385b50236 0x19f40a785e10c0e 0x18c34d82dd11ce 0x1d9424b8487030e)) (q (w 0x9740c987970cb6 0xf4429e8533076a 0xb02080c2a7079e 0x181c2fd859b0f66) (w 0x1c3c47d824b057e 0x13fc27882a70ec2 0x13c415388528327 0x89426442c189fe)))) (q (q (q (w 0x941a488650712 0x234404785f9004e 0x190c243806302ea 0x179c0dc868708ae) (w 0x23ec2fd86030f66 0x64c160871b10de 0xa9c1e783d109fe 0x159e30385e08327)) (q (w 0x92c16e87ad04a9 0x1c7c32d8765092e 0xa9c08081930f2e 0xf3c1e8853d0a66) (w 0x2ac41482548203 0x92c07a82d1012e 0x19ec0bf88d081eb 0x24dc3a2879b012e))) (q (q (w 0x1c7412580f50d32 0x263c01c85f081eb 0x27c40bf8119011e 0x1c7415f80f50d56) (w 0x13c424380630426 0x4043cc870b0cb2 0xf4429e85330776 0x171404785c681eb)) (q (w 0x245c339817f0232 0x18c38a81870d2a 0x1e1c328875b0582 0xf4429980f50f0a) (w 0xb0432140f5879e 0xa0414586590cb6 0x2a429983d101ea 0x4060de887881eb))))) (q (q (q (q (w 0x25c20c3c2810625 0x2f42f941938186 0x1eac2f042138186 0x133429184b885bb) (w 0x7c13883811232 0x1e6e0de87df08ca 0xa2c356c6bd0d5a 0x121c1e8864f00c6)) (q (w 0x1aa41e683cf0eb2 0x20a61e683d10c9e 0x9923d6c7ad1165 0x1a4c0a582bd1062) (w 0x18c145882701fe 0xe411580fc9063 0x25c29288d90e8a 0x125c3d686711062))) (q (q (w 0x1df429887790ee6 0x20a4389824b0582 0xa2c153848700c6 0xf3c327877b0eb2) (w 0x2a407a83d1079a 0x8ae17e88b681eb 0xf943cd870d03c5 0xbf60318487037a)) (q (w 0xf9611283891379 0x9c43283490e56 0x2f446885ef004a 0x18c24381750186) (w 0x1492386c9850e62 0x1d161df88d10656 0x183c47c85c111c2 0x1a2447484010592)))) (q (q (q (w 0x121c1da80ab0e1a 0x1c3638484f100c6 0x23843cdc2c911f1 0x1c2438680fd050a) (w 0x14cc031873505fa 0x1f1439486450e4a 0x1ab217ec7c7038e 0x8ac07e46ad80c6)) (q (w 0x18c24385410d5a 0xd241f287728457 0x182c012802710ca 0x1f4406180bd11a2) (w 0x18c24387790d26 0x170438c874487cb 0x1004164860f11f2 0xed405583e511d2))) (q (q (w 0x1c4c2788063090e 0xa143cd871887cb 0x8ac38983e501fa 0x193c3ac877d00c6) (w 0xbf42a085350a7e 0xf341e787c50f8e 0x2a40e380f507a2 0x8ae145898481eb)) (q (w 0x22ca142c3ed0e75 0x92c13242fd9002 0x170620989e687cb 0x196a307c39b128d) (w 0xa2c3ed46ad8a0a 0x1d16328875b0e1b 0xabc272c88109c9 0x141438f479b8142)))))) (q (q (q (q (q (w 0x5f4158830a8fa3 0x66c0ce81de9053 0x1dcc4fa86509063 0x21be143814490a7) (w 0x2062473c0f50289 0xe24132863902de 0x138c30387c10b36 0x12a424b85390a1e)) (q (w 0xa9c28289970cae 0x193c160865b0496 0x99644983d1079a 0x181c282867f0cad) (w 0xa9c13282550aae 0xf44160865b0496 0x192c32184870e8a 0x71c14587c50502))) (q (q (w 0x2a447383cf07a2 0x1c3432c426581ea 0x3d41e882650e16 0xbf42c940f58776) (w 0xb060b482f484cb 0x19f2088c24b0221 0x68c2a242fd8142 0x151623b87028a73)) (q (w 0x16dc2ab85d90565 0x12c423442b38b76 0x16de25884d888d3 0x204a01bc03708cd) (w 0x19fe35a85bb80c6 0x173a3a2c91508cd 0x1f060098009001e 0x16da234c32f08d1)))) (q (q (q (w 0x1fbc27045b7872a 0x152623d854889c3 0x22c04182150489 0x259c2fe8960842b) (w 0xa0c06280fc848b 0x227446288588bfb 0x17ca15dc2bb0366 0x3dc02c804f1182)) (q (w 0x7ac17147ef82d6 0x238c342407380e6 0x111a171c2b9057a 0x684129481382fe) (w 0x206605388a48343 0x21ca452c1d704b5 0x20042b244e189c2 0xbb42cf85a10f66))) (q (q (w 0xafc0eb82548acb 0x3140c948c18496 0x11a623c84688327 0x1ac20ddc27f0375) (w 0xa2c43246b18a76 0x94627a825090cb 0x1a2a088c4f30221 0x14f409f468b8516)) (q (w 0x43e005810e827f 0xb7a45fc489117d 0xabc2b142df8912 0x158e0ba89a28913) (w 0x231614582810c85 0x13f2473c46f01e9 0x236407c48f98516 0x1a4c40880c50b8a))))) (q (q (q (q (w 0x245615c88a49023 0x209c34580c311b1 0xe4c004468b82d6 0x4240a349198736) (w 0x16dc10881c4828f 0xbba108c47908d2 0xf3432744e189c2 0x443d45b787a2)) (q (w 0x1642000c2bb113a 0x14c07b4591879a 0x1bbc050866690f7 0xbf617e870692c3) (w 0x101436280130e45 0x12344d385168d8b 0x26ba246c48f0916 0x18c3b0448f8186))) (q (q (w 0x11cc37e47238cae 0x200435949678da6 0x25c60ce82748d67 0x11f408080390fbd) (w 0x269e18c87de8203 0x161a4d7c2c309c1 0x11c43ad45878362 0x1eba44bc8970ec2)) (q (w 0x42c00949bd8572 0xb1c0d988588217 0x1cbe1c4872e93cf 0x27c611882350c35) (w 0x27ce13f80bf0625 0x252203ac0750105 0x153c25140838176 0x75e0eb81f28947)))) (q (q (q (w 0x1cd22a7c24b03e5 0x1bc24a4c65b0512 0x11fc1be49f98512 0x8bc2d082ea86fb) (w 0x6740ee801493f7 0x44003800d0336 0x2d605a84908337 0x21120eec0b10221)) (q (w 0x2e43b54491854a 0xe8439d48458802 0x14be119852e93fb 0x6a40f3829d04a5) (w 0x69c0db85710ade 0x216412882630176 0x2ee125859b0aae 0x6a6198847f08cd))) (q (q (w 0x14aa0dbc2a710ed 0x94620584fd04da 0x274a136c40b13ad 0xb0c0db456f830a) (w 0x264c18b41b782a6 0x250e13e894293a7 0x267a4ebc47b08c5 0x6cc1a9499f84fa)) (q (w 0x1dec29e879486a7 0x181c25e851693ff 0x23042c285570f66 0x13cc27f824b04aa) (w 0x10444ed843e897b 0x125c23884c28823 0x118c01d81c493b7 0x1f5428641c588ca))))))) (q (q (q (q (q (q (w 0x280615780a104aa 0x1b9a461c4f31185 0x11c422c46e78826 0x102419683c29407) (w 0x278620489e0865b 0x1f9c1e1840d01b5 0x12d419b8462940b 0x3640698316940f)) (q (w 0x127c24b81aa9413 0x68615681a08357 0x17ca24fc3190785 0x282e25484af0a2e) (w 0x283614483db0bfd 0x94c304c6090a2d 0x13cc12582bf034a 0xa0c14585f90b66))) (q (q (w 0x17bc15383db0bfe 0x13fc31285cf141a 0x17c42e383310952 0x11dc481846708ca) (w 0xafc27f8242941f 0xbb416e85a08487 0x17cc20585331266 0xdaa16ec4970486)) (q (w 0xf436c4933855e 0x26ce4d983c68db3 0x74a508c2a70e71 0x20b61178043105a) (w 0x269a509c1650f41 0x6f40f081bb00ae 0x119a0ddc9f304fe 0x9fe35c8331033a)))) (q (q (q (w 0x105620d84150f25 0x6541a0885d13a5 0x53c15b441b8662 0x7ca15bc6650e82) (w 0x217612582a70ba6 0x20c21afc3eb06bd 0x1ffc17048318906 0x7d40f785310a52)) (q (w 0xa2c14185aa8a53 0x273c0d4869e93a7 0x1b343648625142b 0x274c47785290b8e) (w 0x1c00885ef033a 0x11f413f4529801a 0x16ca50bc9cf0d3e 0x17d4240867f10ba))) (q (q (w 0x23bc2fc85c7142e 0xeec00680070022 0x274c3668625067a 0x17bc25485290da2) (w 0x14a600680070022 0x89434f88310be9 0x1eac17681f311f6 0x184430685a70aae)) (q (w 0xafc12582a70a2e 0x17e42e3862509e6 0x17bc27f852911de 0x274c00680070022) (w 0x1fe2294c6d10d9a 0x285436448318a62 0x274c2e386251062 0x17bc0ce85290d9a))))) (q (q (q (q (w 0x14a600680070022 0x17ac35e85a70581 0x4411a82a305ba 0x11bc153800d000e) (w 0x52c34680fc8547 0x169c17682f5057a 0x17411284c30bd6 0x125c15180150336)) (q (w 0x23bc2fc83bb08de 0xa9c008800d000e 0x273c360419b8d82 0x1c0cd85b30547) (w 0x66e3668011001a 0x1c0cd85050be9 0x1a7a0cdc011001a 0x141436482a3071a))) (q (q (w 0x1b34312819b0952 0x14a42e785ef033a 0x66e008800d000e 0x1b34151c2a30d91) (w 0x16cc2f785050583 0x340cd86250516 0x1d120cdc011000e 0x1a0439c86bd141e)) (q (w 0x66c36881ef033a 0x442f78625054e 0x15c216ec00d000e 0xe36016808d0032) (w 0x215412a81c9040e 0x166c2ab82ed0222 0x233c50586110b4e 0x4427982bf0496)))) (q (q (q (w 0x13fc357800d000e 0xa0c41541c9854e 0x3400380110bf2 0x11940e488e4840f) (w 0x1b440f7819d08ce 0x189416e80c7040e 0x3400380110bde 0x334103419b8336)) (q (w 0x3400380110bf2 0x11f415185b28393 0x34003801108ee 0x442f7819b0d46) (w 0x66e366800d000e 0x18bc4b8819305c9 0x1c00885f90506 0x7d60fa81ef001a))) (q (q (w 0x19fc2d9885d0d99 0x120400680070022 0x182442a42078d6a 0x69436682a709fe) (w 0xcf4103828b0b66 0xafc25484b10676 0x7d4233846509e2 0x67428284770da2)) (q (w 0x18940cd86b90bde 0x1b040088007001a 0x81e15382ec83eb 0x21e4145847d0b75) (w 0x16ca151c19d001a 0x18940fa82a30582 0x442f7863d0336 0xd7a0cdc00d000e)))))) (q (q (q (q (q (w 0x26424d41f587da 0xb0614489a08547 0xb7629d840b0889 0x119c232860509f9) (w 0x18f40cd828908f6 0xf640f7c1ef033a 0xb961eb86b50976 0x1f6a1afc53509f9)) (q (w 0x130e2a0849b850e 0x12ec0f783d104fd 0xd4c38041ef88f6 0xa8405180990616) (w 0x215412b81a10536 0xf3c2fb81c90496 0x19840c283db0c7a 0x17642bd85571016))) (q (q (w 0x18940d286190bba 0x150436186af063a 0x125c0f785cf08de 0x171c17286bd0d9a) (w 0x72600680070022 0xb9435e85410289 0x173c50681c90d3e 0x34008800703de)) (q (w 0x7260bc87dc828b 0x9fc0f7c3db0b9d 0x66c00680070022 0x189213fc3bb028a) (w 0x5142f786cd139e 0xb9600680070022 0x16ca294c3650881 0x171c13f847d05ca)))) (q (q (q (w 0x1e00680070022 0x1ae40a283d10335 0xcc45024007800e 0x8d40b282f4801b) (w 0x51606388148023 0x189213fc007093d 0x2744308859b0222 0xf1c05580cd0bf2)) (q (w 0x17cc34081530e76 0x9fc1f9840b081a 0xd5418c835b0be2 0xf1a172c007069e) (w 0x1a3429dc0070632 0x15b40b381590e76 0xd3c1aa835b05ca 0xf0a0b3c3bb000e))) (q (q (w 0x1c18c82e58816 0x16ee03083448ae3 0x181612582a702ad 0x98c304c4dd0a15) (w 0x1eac3d385f90496 0xa9c177859f0b42 0xf642ff462f8156 0x18be3178661819a)) (q (w 0x1f0233fc98705e5 0x18bc312469f88f6 0x15b40b38319078e 0xd6c1aa85f10ae2) (w 0x17e2317c007069e 0x19841e346af936a 0xd542b8856d0632 0x15c6003835b069e))))) (w 0xaf4340841f093d 0x18bc00385710bf2 0xae3 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27039096188413661461428653334690322376466584715268),(3,1335409),(4,119860593524869),(6,68010010358598177045758086),(7,119860593524871),(8,11806425149670160539665),(9,119860593524883),(10,657604719426961424),(14,828750302635278469),(15,8560118009301034123397),(16,887310291930628229),(23,549708549720457967030062203028),(27,127556637614215),(34,477901681466873220910678270105),(37,8892375589155761168519),(38,761192459464155260),(52,900812294652559497),(53,14093884498193632993367),(57,5152237176899039540323917461823620),(58,62870046294216368882516103),(65,93696104843578564000686087),(66,13356032126),(71,828750302635253896),(72,1491011),(73,11806353092076257116189),(78,10469187605),(84,92915712581684),(86,11437512784544503373843),(90,14647106643980540108804),(93,4828271966373386276038858363567132494830878760),(112,123159664394265),(122,11342250071),(125,262470492037476332793191841836),(128,963880283702370455),(133,8191345273908451582099),(135,68010157747890537482051728),(136,11437553318590417379350),(137,9445881507353287975057),(138,14899929223),(140,6789163015433608175749),(142,148568824826192081376132628492),(145,940942028867029695485772079172),(155,16174817433),(156,7047381403118297317523),(157,67405731727066671241920652),(158,7416311777694326096007),(159,1085491220154228896),(162,1013428126947205273),(163,67103463518288104782012566),(171,292173496603584993957834391574),(176,13356032097),(179,64985149857110766748442657),(195,12282306710),(200,1765472634030112814),(201,716156463525953590),(202,118210990121107),(203,9445818456959444263057),(204,532376181093206766191595561092),(205,12886237208),(208,11363757328498919055401),(211,11363649248705133297709),(212,118210990252198),(213,419248647526212502388084480795719975976966),(215,11544076420),(219,314474553411841525468658655257),(220,14093884498192089227295),(221,8560113501852780478617),(223,127557778612359),(224,132506721902767),(225,127556637876359),(226,1071984266878238888),(228,9445746393866908999839),(229,16108069005),(234,1387177408666705956),(235,250083535267882063511752671273),(238,93696436884977388666396697),(243,1769972931565568044),(246,8560226109437932413073),(247,900800198816595993),(248,12685009052),(249,11363649245956354228265),(250,1013431426018992285),(251,1153061707440382111),(252,869299743725289634),(255,5192853989889966027088791220682898),(256,9445818464106941382860),(257,8744747577974843482260),(259,11806479192865823432752),(260,93696104699460627078701094),(261,945882908765622199109221318703),(264,77380144718335431184547974),(265,9371662145907978174590),(266,4868293345967529398097962876371080),(268,139652339056665),(269,67102172214685994126139542),(271,549707643026093256057979797638),(275,14610330271413866733609),(277,132506252026009),(278,11806479219254303899693),(284,1085473625552068770),(285,869296994543485073),(286,14429634695),(287,257522055762161382530610438152),(289,314474553079768606944965091376),(290,38387748686308213263155236),(294,2150098843603384418180325745795078),(296,77380661339772682090504343),(303,1396149973036613654),(304,25502392427),(306,1400655221797306397),(307,963872030854742070),(309,104465886863513),(310,1153061707440644280),(319,8191322722920268071025),(322,68010231796101449700802584),(328,124826092160020613624643610),(330,105565801250971),(331,881451091441421184915596673085),(337,1787965339506745350),(340,14020088513049668362285),(344,869298643609600157),(345,103064911087296948547690516),(346,7416419872882147139732),(347,3164365417335362870388723626147871),(349,292188005152288925255614193705),(352,132504641609881),(357,115457101795695841719599151),(358,126035018231857714196570165),(359,1148550409084084386),(360,68009493773195773157253270),(361,111225787599526599590420497),(362,767599900499239686596781842456),(363,7121271962204766388360),(364,77380661164109754017374368),(365,122060220588179),(366,9408852905719489896608),(367,279807395833728110513388732462),(369,77380661308159513567092788),(370,140202833797318),(380,123708548587673),(381,828754151395762311),(382,139648446742549),(390,15973531687),(391,1153045214430617760),(392,140750978818201),(393,101167352062102),(394,8892375602350102446216),(395,887298196832829572),(396,896305396087570564),(401,923348437818286213),(402,13691846853),(403,13423386756),(404,13691822212),(406,123709488226505),(409,118210990366855),(413,963883583378350214),(417,140202431144134),(421,2271899778577775274351287710793772),(423,923326993851793540),(425,2150098843603716459575852614696964),(426,932334193106534532),(428,66497856775239681491280019),(429,986377388634980484),(430,492749102924242514252317917318),(431,140203303379128),(433,1044947826982305928),(435,9445818464106941358256),(437,4612194980714644938793),(446,936859236700594329),(450,869281050014171284),(454,19948973304261590716178453),(489,104465954169001),(498,11437373174605322559519),(499,1153045214363123867),(507,100615985504319),(520,68010194853064910488985750),(522,1148540514956050484),(525,70125630574459421860315289),(545,77380144799411770892746909),(554,257522057164172478927826354196),(555,110513268007047),(558,9445881511750328058039),(559,1049456923026841753),(564,132505044328614),(580,229256563433501),(582,4686004478307631349810),(583,716156463525953588),(584,11806208975238309601309),(585,53175407670547263537568700017148239909),(588,11806353092076256960529),(589,140750978818217),(591,8191322731717166416004),(592,7121267459154894831764),(593,33854018603818425759678508),(594,15237582613718174720038),(595,15906472108),(597,1013432525396369460),(598,140753059111065),(601,981902380337037398),(603,17114194089),(604,1144046262788145326),(606,2576175538828136249009048058765332),(607,563012080190726176),(609,123708548587689),(611,1013398437112283152),(618,8302030241949530955840),(619,38388006751547119590850598),(624,314465182133603519358027694100),(626,20771479613851007436380591745925357588),(629,7084373967159050666048),(630,186921540542484),(631,97020134307169429919137800),(640,208915598770267),(642,2089201),(653,1720444884026638398),(654,38387453479834795660148768),(658,1044945627757322376),(660,9445746397715266904224),(662,1153061706366836926),(663,89464680084040120937947153),(668,231981141728482844655400981455858726384903559674216454),(669,7932775571912555266161),(674,15637282868),(675,4462669916623847844076646281920645),(676,13490503719),(677,93096659623798584367194132),(678,237503035449404),(679,11363649245956488470569),(680,4611978781543446609949),(681,115154169283443240294711316),(682,3514653),(683,3547445),(684,9445881514501254799550),(685,3449113),(686,3514649),(687,3547417),(688,3318043),(689,9445746389468392448153),(690,314465182133603519358027825172),(691,1945623765749080117),(692,3547423),(693,1013432525395492894),(694,1008926177124515936),(695,1013431976714576029),(696,77076953757983526729162817),(699,3449129),(700,93091014645392451370721300),(701,3547433),(702,16174817449),(703,1783483730447679532),(704,1819512527466643500),(705,126034354072493372836585513),(707,89466672332417674561003545),(708,122059078942772),(711,633902376256405123706014400657),(712,15034024023),(714,3137847),(717,3547447),(718,15938536383717355175986),(723,3547457),(724,89464348029142593159110664),(725,118210990358696),(726,3449161),(728,277332120402534598015944507438),(729,756685010740740136),(730,3449173),(731,15033630807),(732,235850747641876),(733,8560194582591139291281),(734,3383639),(736,9445881507354093281437),(737,3514711),(738,7416419880578728534151),(739,80273342496868),(742,13134550210374361751588),(743,900800198816596040),(745,169883070341180),(746,3416421),(747,3449189),(748,3481957),(749,123709487833241),(751,11843278096073809510408),(752,1711436585125814325),(753,257511175503540295367743766536),(755,3481969),(756,13171538255968993574941),(758,15237560108916392214578),(759,864771401797632064),(760,80273342496892),(761,1143994578694602878),(762,1080944183911415920),(763,963850593599782998),(764,819735405523927094),(766,824246703410585736),(767,684627416702812184),(770,309520675531379683284700364822),(772,208915598860348),(773,1008886589873487968),(775,68010121075104613750276160),(779,900803498021822473),(780,107598382910851808959569961),(785,8560226109437798326425),(786,80273342496820),(797,140754602959055),(803,968374535467376775),(804,1085491218744549511),(810,9445746390018014355616),(814,9445818464106941120684),(815,119860593524836),(821,9371954918370355814558),(827,633883637574137181230851162269),(831,292173496603562473210784251926),(832,711649014467035166),(837,67707262250732623760662624),(838,689133764974657566),(846,10470203527),(847,1049458573770850376),(848,7708197100478707265419444872511524),(850,633883637721715641268445642897),(852,100616656593046),(853,85766269542453),(854,132501352726552),(855,64987068404070523453079606),(856,140202833617055),(857,126034501659974902867107860),(859,1711436586065338413),(861,38385793119740276307787798),(863,8191322730618124664967),(866,9408852910117402279988),(867,123709487833235),(869,123709756727497),(871,2576128491667288936085707345477676),(876,828746454142296073),(877,14130737419306098114582),(883,633902377437019262421562548381),(890,1013429776953188487),(901,14362935420),(902,140750978621593),(908,869283249036984348),(912,1144046262788145329),(913,8855198339041673674776),(919,111228886652534833166164009),(923,140750978736297),(924,4685909879624235917343),(925,981897982155882520),(926,1144014365272825887),(927,981897982156128310),(928,85770296107069),(929,1080983771162443888),(931,1711437685778194461),(932,824242854582845492),(933,1711436586065240109),(934,130857454461097),(936,11400641839687277518884),(937,999917328065290393),(938,9445746397716004708505),(943,68009493773190275196436625),(949,15237582613718174720022),(955,119860593524860),(960,1013429776953188476),(965,9371959419221405409406),(967,8302030241950336262196),(969,119860593524788),(973,309519165960714331811377225757),(974,14093884498194169839678),(975,14093884498192558907423),(976,11806208974137992675345),(977,1387141674270367769),(978,140202162643142),(979,3383607),(980,14093884498192760234015),(981,3416445),(982,4612172442924828999709),(983,11437373172956055117855),(984,122060220391577),(985,3383679),(986,3137917),(987,38388006990259340922232861),(988,4686035992508564471839),(989,13422788705),(990,10330469431197724491784),(991,13614260143428863828028),(992,981897982156275784),(993,11363464594523139842073),(994,101709120864280),(995,141295566454848),(996,725147716170547230),(997,262463237744585288282276012038),(998,3121473),(999,1153049058223849512),(1000,132503365992502),(1001,314474552489441279634869321759),(1002,3121461),(1003,9445701345770503897118),(1004,2548021),(1006,9445746393866908729503),(1007,127556637876393),(1008,1044953324540321961),(1009,9371914354632258617416),(1010,981897982156013608),(1011,14430052502),(1012,123709487833238),(1013,101715093651496),(1014,14093884496543291547703),(1015,628934294346180579468625739902),(1016,869283249036443676),(1017,2629943),(1018,1445688469291827220),(1019,160950945671151468505186172948),(1020,140753663238328),(1021,67101249760377172994998414),(1022,9445818456959310438560),(1023,140202162249881),(1024,3416373),(1025,109962437861416),(1026,8560118009301235474598),(1027,38388006850631808615448607),(1028,118209782292633),(1029,15643401961846073491485),(1030,725163659089150004),(1031,725165861937872960),(1032,554657892911512062449691656222),(1033,9445746396615687774361),(1035,103368729025237493637333062),(1036,66497856775238581711151237),(1037,9445881507353287975065),(1038,11806208974138932191257),(1039,8560118009301033877639),(1040,19647258416744840498020384),(1041,1441240395807178812),(1042,86871619387413),(1043,7416352313389977116820),(1044,633883637574105654933947916441),(1046,2109551357672841624852033526038545),(1047,9371635123209427206198),(1049,4612235490570833117204),(1050,3121509),(1051,169882936098876),(1052,13422567476),(1053,314474553411886585107184074812),(1054,38388006751549868504137766),(1055,101708449873944),(1056,109963377385526),(1057,109961364119576),(1058,15237582609869884022815),(1059,4612235486722340978717),(1060,4686035980413936566304),(1061,64986552030352146263359623),(1062,11806488217657465503775),(1063,14020912673427993042980),(1064,19647332235247982129446937),(1065,1044941223133708312),(1066,1387141674270367780),(1067,13422592097),(1068,11437512784544503603238),(1069,11437553318590417379366),(1071,37782916828106974120345620),(1072,89464348029142593159110694),(1073,292172589650934338006909370388),(1074,905320293467455641),(1075,70125040170548928336429153),(1076,107598124629397786098835497),(1077,11363649242107862130708),(1078,109964048244800),(1079,17181450409),(1080,8855337958878606925848),(1081,19647332235247982129446932),(1082,833265998501306502),(1083,37783433354935644885319712),(1085,5903647236803349586053),(1086,968383333506023478),(1087,118210855239732),(1088,4612172461617533386772),(1089,139651399532613),(1090,963862685005815845),(1091,123155503644693),(1092,1080973870121197640),(1093,14429634655),(1094,14429184023),(1095,13422338100),(1096,109963377156150),(1097,10470227989),(1098,1044949476249239621),(1099,131954817966121),(1100,176480005750844),(1101,8321703957),(1102,89464680070542517336350758),(1103,2924841),(1104,1387137825643986969),(1105,900799097895395409),(1106,19647332235247981995261972),(1107,109962437394457),(1108,9445746396615688069273),(1109,13422788677),(1110,8321835045),(1111,3481897),(1112,6789163015433339699345),(1113,1387144422915194909),(1114,38388006967745191814332452),(1115,141299996352662),(1116,89464237222577360865640456),(1117,77380144848953015792959657),(1118,208915598377011),(1119,309519165997544756919495245870),(1120,38385793119740276307787796),(1121,11437553313092724842521),(1122,101716167409688),(1123,107599010140684363212816420),(1124,19647332235247982129479712),(1125,1711436586065731685),(1126,1855551774141587557),(1127,4686035980413466746918),(1128,905316444572688532),(1129,122060220588185),(1130,123709488226502),(1131,14362542132),(1132,8264848494286016135264),(1133,14362312729),(1134,123709756727494),(1135,118210789040275),(1136,1013398437112578076),(1137,1153061707440439455),(1138,1144046262788087982),(1139,761170466211291209),(1140,14093884498192089145375),(1141,8301863596116719902868),(1142,128106594435124),(1144,9445818456958974943392),(1145,9445746390018416705693),(1146,9445746396066401747101),(1147,7416419867934143488133),(1148,140753058996377),(1149,14020088513050473963580),(1150,14361894964),(1151,1144031963700494431),(1152,17181843640),(1153,16175079608),(1154,104465954169007),(1155,229256563884092),(1156,15570378887),(1157,37783433377477285340905520),(1158,38388006967749042185568304),(1159,9445602263833815285823),(1160,101167351906439),(1161,8855256897381701705751),(1162,57728606233573243255816212),(1163,4686035992508765560861),(1164,1013429776953188485),(1165,140202833797270),(1166,1080943079768596521),(1167,314474552120375782775898505247),(1168,8301863581822666064020),(1169,208915733127228),(1170,8855121781692070961176),(1171,1080943083728019497),(1172,15385147566807795408932),(1173,824242854582845564),(1174,17181515960),(1175,1153061707977572567),(1176,1153061707977597143),(1177,4612194980714175078429),(1178,93701196901639459355156502),(1179,819742001922236439),(1180,14093884498192089202719),(1181,132506252288184),(1182,11806425149670160670752),(1183,17113677876),(1184,968361341395042451),(1185,106115154305174),(1186,11806208975237504303121),(1187,981897982156210240),(1188,1144016018633916440),(1189,1144034165945630846),(1190,1148541613527990441),(1191,14899929289),(1192,76774722469722402436710526),(1193,309519165702284252952962269201),(1194,103370499912668569754288150),(1195,25502244924),(1196,14020097521898996146236),(1197,15385147569556574478372),(1198,208915598417979),(1199,940942028867007175288410308644),(1200,100066027552789),(1201,1396146124343336982),(1202,9445881516150992011440),(1203,92366023761972),(1204,130857454723273),(1205,140202833592479),(1206,940942028867007175288410374204),(1207,108312969494662),(1209,1085485721656565896),(1210,11474446839726003904543),(1211,4686035980413802307616),(1212,140754603090142),(1213,17114734814),(1214,1085495067975213222),(1215,14093884496544365264951),(1216,15827450544176243048456),(1217,15385071003414905503812),(1218,132506252148905),(1220,1044947826981871749),(1221,118211258949768),(1222,8560226109437932347527),(1223,1044945627757215876),(1224,1044943977416294534),(1225,1044949476249747589),(1226,1044949476451098822),(1227,17114710248),(1228,14020088513050138124341),(1229,122608969900183),(1230,15571017863),(1231,132506721984695),(1232,132504641609912),(1233,9445746389468392456351),(1234,557139212270719285252192338054),(1235,70124449807176877095305348),(1236,15348222528170928521238),(1237,756690502862307349),(1238,210565000568892),(1239,314465182133594508309072961556),(1240,1153061705292906679),(1241,968375087236563041),(1242,118210789040281),(1243,828749752879423623),(1244,828750302635262087),(1245,140202632290494),(1246,11437841561061196996639),(1247,15973810273),(1248,55616491367525793297211525),(1249,14093884498192559169598),(1250,10478448724796764299284),(1251,77380144848956865694474416),(1252,1013431426018943123),(1253,16174268468),(1254,140754602934479),(1255,4612194980714980483113),(1256,14093884498192558989367),(1258,123708011520153),(1259,15973556422),(1260,1013431976714576025),(1261,111225787599531549271654441),(1262,1013431426018943028),(1263,13577744952702006001712),(1264,9445746393866841620625),(1265,2924853),(1266,1646727),(1267,93696437024583479422476329),(1268,14430101654),(1269,1013416029299327124),(1270,302093036513242585241462652948),(1271,1607818055877279780),(1272,756683909819277361),(1273,100616656593043),(1274,127558449897625),(1275,5152326320671495295298169038225544),(1276,101715093749812),(1277,125730683595907181408682001),(1278,72846082648514208631816216),(1279,141295566585952),(1280,4612235516959112183837),(1281,107598567396306944564469796),(1283,140203303559375),(1284,7932987261437885997188),(1288,4686035998006323879967),(1289,11806208974137992618001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1557927,get4 s1557927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1557927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161a317c421093d 0x275c23585cf112e 0x14742d184a90aee 0xc6425d823105e6) (w 0x11f44d3446b800e 0xf0c1f9846b0b66 0x1c18c86810586 0x11ae2b885f302ce)) (q (w 0xc6423580d7078d 0x12a4186446b800e 0x1c18c851d094a 0xc3615f82f30b3e) (w 0xc34252c3f3093d 0x17cc0b380070462 0x147623585f90ae2 0x15b2252c0070949))) (q (q (w 0x36c1ee83c3081a 0x16ea2c3c3c701ca 0x542c387c1090e 0x16cc252830d046a) (w 0xd6c23585f90a3a 0xd3c1aa8319062e 0x15c42f98167000e 0x17c41538624802b)) (q (w 0x17e43b5859f05de 0xc641e380ab019a 0x1cec2b885f302ce 0xd6c1aa834f002a) (w 0x59e13f83f3000e 0x59c161868d078d 0x15c42f980150e76 0xd3c1aa831906b6)))) (q (q (q (w 0x17e200ac3bb000e 0xeec066868d0592 0x87425c41678a76 0x7ba13fc46708c6) (w 0x9fc0b385ff08f6 0x1c18c83550a22 0x35c31741678976 0x1444003835506b6)) (q (w 0x250c210430d884a 0xc64212830d0796 0xd5400a89470a22 0xc36003834f06b6) (w 0xd541ad83db0d3d 0x3342ff8007069e 0x15b42a083c709fa 0x251c18c827d061a))) (q (q (w 0xd3c1ad8355002a 0x92c36d430d800e 0x2ac2f886250f3a 0xc641e183f3078e) (w 0x17e42798167000e 0xf5c34f4167861a 0xf6439d828909fa 0xc6429a82e50ada)) (q (w 0xd6c1aa8015128e 0x59c2f98007069e 0xf2e23d8990861b 0x125c237831d09c9) (w 0x17bc4e7865e88d7 0xd3c1aa835b05f2 0xf442ff42f9800e 0xc3425982f9094b))))) (q (q (q (q (w 0x1c1ad834f06aa 0xf3425942f98be2 0xd5417c856d061a 0x1f04003835b069e) (w 0x1c1a7835506b6 0xd1403184a485f3 0xc5c17c85b3090e 0x1f0418684b30632)) (q (w 0x1c1a7835506b6 0xf3c25942f98c4a 0xd6c1a78355061a 0x201a17cc2f9000e) (w 0x14dc4bc430d82aa 0x2fc06485f686ab 0x147629985c089cb 0x14ee3a1800905f1))) (q (q (w 0x10141cd86f50026 0x14cc220830f088e 0x1e1c4e787968adb 0x24f22c3c4810ae3) (w 0x26522ddc50f0f9a 0x263a2e7c47b065e 0x18be1e687710662 0xf6432d8063090e)) (q (w 0x134443346618eca 0x19840148349068a 0x150c03184870516 0x1d941ec865b0e1a) (w 0x7ca014c42505d2 0x198640087ab117a 0x18ba340c1690f41 0x1684340863500be)))) (q (q (q (w 0xa9c2c387870cc2 0x1c1c37683d90cb6 0x20043d5884e8b0f 0x8bc0aa82f48c5f) (w 0x126024881e8d1b 0x232211bc2370561 0x8c410342b1854e 0x1ad6112830a8d3f)) (q (w 0x1b0623183830785 0x2642361c0d312a1 0xcdc46a4037806e 0x26c157825a8db7) (w 0x4a414a812e8deb 0xaac0af82f48253 0x9ee13d884a852b 0x1dc217ac4030789))) (q (q (w 0xf6c1e887650b56 0x1cd4143894904fa 0x18d41d589728e03 0x168402c87458d02) (w 0x1e1c37686610b0e 0x1c1c1608735054e 0x794268841a8b0f 0x161c031802903c2)) (q (w 0x1fe416087990e6a 0xf343b287710902 0xf6432d86d107ae 0x168433087868053) (w 0xa9c02f86350d02 0x19842d087448837 0x1bb4383841b054e 0x1e641ec865b0516)))))) (q (q (q (q (q (w 0xf343b883d70eca 0xa63c380290e02 0x159214bc4e3052d 0x106e33d86ab0142) (w 0xc52268c1551289 0x14dc4b2456580be 0x102c299892e8a6f 0x16ee3a085ba8b0f)) (q (w 0x161c330c2511235 0x3041e345878a66 0xd341bd85ce8d03 0x1e4a380c9d704fe) (w 0x1d161f1837906ca 0x1bbc15c826b0d09 0x13fc3f685190372 0xe842b547a189e2))) (q (q (w 0x23f23edc441088e 0x20561d386f70bb6 0x274240fc9790e0d 0x20fc415c741135a) (w 0x240c418c0e513f2 0xfcc2b5870707da 0x2054222881b0e0a 0x4c60ba81310fb6)) (q (w 0x15ae1e7847b0ded 0x1f6e2ed86f909fa 0x179240ac3cf0ded 0x277c40d484b920e) (w 0x90c30187070bce 0x23f2427c4970a1e 0xe4c1bb86f7028a 0xfac2558793088a)))) (q (q (q (w 0x1c1a255c17507da 0x204c2e08389121a 0x11c442787410956 0x39441f86fd092e) (w 0x4c438187eb0462 0x1e4a255c7db13f2 0xf223edc3a30732 0xc3c21e80ed06ee)) (q (w 0xfb42a3484f8812 0xf9c3c9454786a2 0x1c407f84f7061e 0x5fc097812b0036) (w 0x205437c485d814e 0xe2436d85cf10f3 0xfb41f5890d0f26 0x125c14d874110ba))) (q (q (w 0x1bf423882310e0a 0x1be40dc8684917b 0x17ec06680c50f66 0x22f412185090dde) (w 0x13fc37e84970462 0x57c30e48c98e0a 0xafc1a482f10752 0xad43778665004e)) (q (w 0x1bdc0ba80c511ee 0x2a40dc846f0d0a 0x46433248d580ae 0xaf4178814b029e) (w 0x176c06686850dde 0x3fa178c8d50df2 0x79430e80250312 0x235602b8225046a))))) (q (q (q (q (w 0x17ec2d387b305e1 0x13fc24b85090c0e 0x5fc08c42f191aa 0x1b4c3f582f10e82) (w 0x27d437886fd1192 0x277442e42f18e0a 0x169c176829b0e82 0x8c417189db0bd6)) (q (w 0x13f425487eb107e 0x1c1c299863b132e 0x1bc437e80e505e2 0x13ba178c70513ea) (w 0x18741c484d10086 0x223c0cb844512ce 0xcac2d583c10dee 0x3b415e899101c6))) (q (q (w 0x1b4c3428283107e 0x8ac29e81311206 0x1407282f10e06 0x38e4fa86f10006) (w 0x21144e8888b0df1 0xd7441842f18f66 0x18740cb805307e6 0x2644178859f09a2)) (q (w 0xa0c41f8707057a 0x240c28286d30d0a 0x1a8c115853d0262 0x27d4378800301ca) (w 0x90a178c0e30e0a 0x1fac41f8231117a 0xd7638286fd01ca 0x1d0437c8235123d)))) (q (q (q (w 0x5fc1e2861d0d0a 0x52c21a818902ea 0x1bc41ae84fd003a 0x1c0c071870513ea) (w 0x29c07b435d85e2 0xbb40a587410783 0x1642f585a705e6 0x8c4171833b13b6)) (q (w 0xa0c3f5883f1322 0x246c27e88f90952 0x1c1c299863b132e 0x38c178870306ba) (w 0xc37e80e50e0a 0x1ea071c9f50de2 0x151c3c742e38446 0x38a178c005014e))) (q (q (w 0x8c045435d89f2 0x62402983ad01fe 0x8ac369822f0c3a 0x11f43694023844a) (w 0x1c0c277c2310117 0x217a011c0e30046 0x25c0538741111e 0x18ec17844f98dfa)) (q (w 0xa5429986650956 0x17ac48685a70e0e 0x14c30e82d3071e 0x1bdc1ae802301fe) (w 0x1c1437e849709f2 0xb4a011c0e308da 0x5fc30e87411096 0x1bf424b80230312))))))) (q (q (q (q (q (q (w 0xa52011c6f70e0a 0xb0c42444f99132 0x240c38145098e0e 0x240a011c35d0046) (w 0xa4c17346a386ba 0x894185830903e2 0x116c2938707121a 0x33436d83c305e2)) (q (w 0x38c47e801d08da 0x125c255835d0dee 0x1c1437e86a30e06 0x1bc42a084450712) (w 0xbc62128023101a 0x1e7c3c7c7b51195 0x1bbc42ec4ff1097 0x23f416e80cd0e0e))) (q (q (w 0x1c0c17883f30e8a 0x7425586850d46 0x8c378880d0a82 0x1bf421286f706ba) (w 0x16ec40640238e0a 0x11ec01142dd8296 0x5fc16e402381c6 0x11ec07142dd884a)) (q (w 0xa6c3df84c885e3 0x18740978233071e 0x29c24b80530036 0x1c41d8401b89fe) (w 0xc3c14d8819025e 0x13ec1188243088e 0x6c07f89f9107e 0x38c23686fd01ca)))) (q (q (q (w 0xbc437b80230e0a 0x6e053817f0976 0x110418785470d89 0x6c38385330b82) (w 0x8c002817f014e 0x10fc39786f08037 0x8c071846d13b2 0x180c2f3849705ba)) (q (w 0x1c1437e84ff1196 0xb2406686ee825f 0x20c428c868501f2 0x1be409783f3081a) (w 0x13a41dc8097079e 0x16d42eb845109be 0x232c2fd86010f66 0x1bdc071846d09fe))) (q (q (w 0x125c16e82f1111e 0x6e00d87050dfa 0x14cc220840b11f9 0x8c16e801b0e0e) (w 0x1bf424b82f10dee 0x1514071808b0e0a 0x15b440a401b81c6 0x1fac011c49705ba)) (q (w 0x14cc37e84fd0e0a 0x139c0ab408b8e06 0x38e24b874110ee 0x1c0c37e80230e09) (w 0x1b4c38386f90a0a 0x1414045846d0152 0x1be2011c6f90e0e 0x38c49f408b8ad6))))) (q (q (q (q (w 0x53c15e84f50172 0x27d427e86f1107e 0x14cc37e80e50116 0xfb438286650df2) (w 0x103c34287930046 0x1c1c20984050816 0xca41a088148047 0x20c421183ed06fe)) (q (w 0x14441f9801b0956 0x8c1dd83e30e8a 0x1c14216856b09fa 0x11dc42587028117) (w 0x13f427f840d0d0a 0xfcc01186fd1062 0x10243c983ed0e0a 0x22c37c842d07c6))) (q (q (w 0x2a422f86ee8153 0x1c141f6883109fa 0x22c37c84090f26 0x8c1f9842d07c6) (w 0x1d040a788488117 0x117c4fa86f10586 0x20c4332840d0d0a 0x2a637783f30046)) (q (w 0x1bc43a089ad0f41 0x1be41f9802313ea 0x2a437c856b0152 0x1a1442e85448153) (w 0x1bc44fa85410956 0x8c1f980a91056 0x100c47e40a98dfa 0xc3c37b83a10f26)))) (q (q (q (w 0x22c29e87fd088e 0x1504378408b82fe 0x217434284ab0fda 0x232c2fd87b307e6) (w 0x13fc054808b0e06 0x21e2011c6fd0046 0x29431285c50c8e 0x20fc3a4892101fa)) (q (w 0x2a40bf80230dde 0xc32011c01b01ca 0x8c382408b845e 0x125c3a084f88047) (w 0x187433282350e0a 0x1104378818902fe 0x1c0c01186fd13b2 0x1d0411a84f88153))) (q (q (w 0x6240bf861d0cca 0x1bf424b8425101a 0x114423d888e81c7 0x242c2f284e30baa) (w 0x1bf424b82350992 0x4be1c4846d0e06 0x149c1bd847b0761 0x8cc36942f189fa)) (q (w 0xbc4383890d13aa 0x125c30e812f0de2 0xe2427e846d0dfa 0x1c0c071844506ca) (w 0x1be2097c0a90046 0xa4c49c82e708be 0xc2c3d982b903e2 0x232c11285fb0612)))))) (q (q (q (q (q (w 0x125c28884ff121a 0x11b425586850dfa 0x38c222838909fa 0x1622119c0230e0a) (w 0x13f429383cf08b6 0x111409783a90dee 0xa4e011870301c6 0x243411984ef0de1)) (q (w 0x1f6c1f582930e0e 0x38c2228389025e 0x2a401184fd08da 0x1c0c37e8705092e) (w 0x1c1c1bd852681c7 0xd941f5890d0f26 0xaf422282b70712 0x20fc23882dd0462))) (q (q (w 0x1a1407187eb13f2 0x39438284970956 0x2a437e87030046 0x38e06086248153) (w 0x1192097c9030151 0x10c2f181b108ee 0x8ce369822f12ce 0x10f4269836d0401)) (q (w 0x8cc37b8481074e 0x167c3d985170952 0x8bc27984ff05e6 0xaf4382881f0da6) (w 0x4bc4fc883f02aa 0x4c40cb86850c3a 0x8c07280a90456 0x38e06580e28153)))) (q (q (q (w 0x100442e412f878a 0x1d2424786ef0d0a 0x1c1c382812f0df2 0x2a429e87030a66) (w 0x4c637e801b0046 0x6c011812f11f9 0x8060528920832f 0x169c30e89f10529)) (q (w 0x1a14303875f05a2 0x19943a0891711f6 0x1c0419a86250402 0x4c40cb86f708f6) (w 0x1c1409786f909fe 0x14cc38385410de2 0x8c054853d0e06 0x2a427b86fd0036))) (q (q (w 0x8e1fc885c8037 0xf1406a80d1093d 0x31c06b828c8153 0xe5c1d0879281ab) (w 0x111c20187da825f 0xfb43c941318882 0x60c09883eb13c2 0x6c1ed86408263)) (q (w 0x111c201812e832f 0x102c4a7412f8882 0x11ec25d87008467 0x1c02149c6f70662) (w 0x65c14942b78662 0x65c37b42dd8a22 0x130c2c385aa85cf 0x150443742f185ce))))) (q (q (q (q (w 0x1a1401186ee8613 0x1bf43f380c7019a 0x1bdc16087030e0a 0xd761e686f8861f) (w 0xf3437d430f861e 0xe3e37c88d70036 0x20a21d8c28911ad 0x190216cc17d05b2)) (q (w 0xf5c37d43b987b2 0x24b437b43bb85e2 0xee21ddc5350776 0xbc437d83bb0512) (w 0x10fe00d88d70777 0x1bea247c36507e1 0x11ec41c443f887e 0x10fc1d8853509fa))) (q (q (w 0x14fc48043b18776 0x1c1c18783b88777 0x2012187c3d70762 0xf44320443f83d2) (w 0x8dc352449f8036 0xec43a42378cee 0xb9a01dc46308ca 0x21bc23b899f0b56)) (q (w 0x118e18786fb0a82 0x1bec23182dd0e05 0xb761d88707061e 0x1bec16e801b11ad) (w 0x38c1e342dd861e 0xb8e1c382e2861f 0x21fa1c3c3f90fa5 0x19043a283c307b6)))) (q (q (q (w 0xec600d88d70036 0x1bea231c3770f49 0xcc41a143b18762 0x12ac4bd83ae8957) (w 0xec421283650e8a 0xebe1d8835d06ae 0x642255c2bf12fd 0x141c35b81e7117e)) (q (w 0x146c1ba820f12ba 0x15a43d587b3026a 0x10a42e885cb0b92 0x4d627f83f90586) (w 0x1e820c8c3d90761 0x1ecc320870507ea 0x4d434241e78b92 0x1bcc1e280ab018e))) (q (q (w 0x83e1ef87050dfe 0x1be41fa81e70851 0x1be20f3c641041e 0x56434283cd0f62) (w 0x1c1c0c8864103ce 0xec43a28389075e 0xd941f782dd0de2 0x26fa0c8c3b1084a)) (q (w 0x121431141e78996 0x105c20e8792841f 0x44e1d4811286eb 0x19aa1d7c96f0689) (w 0x11c03a43b1869a 0x11140c88440808f 0x100c20487928323 0xfd616e86f087df)))))))) (q (q (q (q (q (q (q (w 0x25b220ec2bf0931 0x13042f285d50f56 0x12e2214c49708de 0x29c2a344998442) (w 0x263a269c17f000a 0x11fe031833108fe 0x13be375828b0cb1 0x6560ca8331075d)) (q (w 0x19ba16bc0c705ad 0xebe37c864d0136 0x11920e1c3350385 0xbe42fa44f98932) (w 0x1e00386c889f7 0xd1214ac22f0529 0xc6418b84fb08f2 0x14660c689e0862f))) (q (q (w 0x11122a2c1750bf9 0x33427245478806 0x15ae20b87b089cb 0x20a2c4c17b1031) (w 0xcdc360408389ea 0x326064827a8b6b 0x173a13dc48b0945 0x56409a448b869a)) (q (w 0x2ee27a80ba826b 0x4a2251c89b0cb1 0x2092094c1cb0406 0x14da0e5c89302de) (w 0x41c29d4203859e 0xc6435741078212 0x14de27f88ca859f 0x1f0a0e6c2090399)))) (q (q (q (w 0x32c3054209855e 0xfac3aa45bb8182 0x8ac47d87608b83 0x9540d284e70dba) (w 0xa9c40087ab04b6 0x1726141890289cf 0x172e36e836b0eb5 0x694387883710a9)) (q (w 0xa9c481875b0506 0x13fc36e81370e4a 0x14cc29541378dee 0x174628287648b9f) (w 0x139c27a824b1351 0x1d6c39282b90e1e 0x14cc35888e303ee 0x172c3b041f78dee))) (q (q (w 0x19b437b82af026e 0x87c1d68760826f 0x1d6c392869d139e 0xd5c1f386b1005e) (w 0x1104055836507e2 0x104c29981f7088a 0x1bdc05081370eca 0x19b432581750dba)) (q (w 0x206c2478440805f 0x155c45941f782ea 0x14cc0fb421f8c0e 0x7de20680c705ea) (w 0x1d5c0fb81370ec9 0x1f72017c64b005e 0x51a09bc40d0a52 0x8d435d414782d6))))) (q (q (q (q (w 0x1f1c4ff8799054a 0x1cca0b5c4250a66 0x98a0fbc2891166 0x238c3b782b909ea) (w 0x1dba152c0ab018e 0xa9434c83e51262 0x4443cc853309fa 0x2692152c24b0156)) (q (w 0xd5e3c083a907ce 0x4f21f3c3cf0ec5 0x5d41f383570d3a 0x1dbc206869886af) (w 0x19620eec1dd1186 0x262c3b1448f87a2 0x27c07583db007a 0x16640a980af0aba))) (q (q (w 0x10240ee86990eee 0x253c0eec40d0806 0x139c119879889cf 0x172e1ed876289cf) (w 0x97c08181fb06a5 0x155408d811d0fee 0x1aac0a7828f0f4e 0x1ccc17085850b1a)) (q (w 0x13bc14481f7034a 0x92c12e874f0f1a 0x19ec05086990cb2 0x116c27e41038572) (w 0x8843c280170206 0x304293852b06b6 0xf1446e81150156 0x118c3bb856b0b82)))) (q (q (q (w 0x1b34220844506ca 0x5e32c840b0a66 0x8d4375822b0f29 0x20042d082eb045e) (w 0x18cc35582bd1166 0x62433d87330d32 0x52c0bf818b02ea 0x5e1258659002e)) (q (w 0x1632081c4e70b95 0x1bac43580411302 0x18cc2e584c30f0a 0x1ccc08dc24b015e) (w 0x4760a6809f0206 0x63422283a90b95 0x102c299867b023a 0x111208ec1030e66))) (q (q (w 0xfb40c2877708c6 0x102c299856f07d6 0x4760818733023a 0x5c38e828304d9) (w 0x5e29986590e0a 0x1982081c1030e09 0xbd41f8414d8a66 0x1f5c08e82f083ef)) (q (w 0x47600b85330a22 0x1c7408e81030e65 0x21ca00bc0170b0e 0x92c081c0a10d56) (w 0x5c3cc82bf0e0a 0x1c74222814b0cf6 0x1c14251811a823b 0x1f240c5818d0cb2)))))) (q (q (q (q (q (w 0x109438e811d0e66 0x19ea08dc4450296 0x62c0bf87330206 0x1382081c24b0296) (w 0x476164814f0d56 0x3fc02680c10e15 0x19ec277817f056a 0x25c050809f0946)) (q (w 0x13e2026c6eb0e0a 0x6f41e985330a7a 0x1c740c6c7370502 0x1ccc46d832d09ce) (w 0x7ee23e87050986 0x97e39987c710dd 0x17c20fdc1fb0b95 0x1d8c0318457011e))) (q (q (w 0x9543558119079e 0xafc2c981031002 0x97c382824b054a 0x23e42998799084a) (w 0xcbc0c6426d88fa 0x9b438e87df0202 0x9520c6c47d0ede 0x164c08c88010d56)) (q (w 0xb0c12582a50206 0x30434c871d0be2 0x6342ed80cd0196 0x23e412f85330f32) (w 0x1340fd865909de 0x1bac23e8705084a 0x804248867a809b 0x743b581670b3e)))) (q (q (q (w 0x1aa43ca84350e3a 0x1964277822b11f2 0xf141f9847d0e0a 0x1bac12f82c3047a) (w 0x1a6400b8799084a 0x1c720c6c04d0fd2 0x6340ee81fb830e 0x1c14375842504be)) (q (w 0x5c3cc804d078a 0xf441688658831b 0x16642e183bf11fe 0x1e6438081110656) (w 0x10944a6893b04be 0x13d41da847d0e0a 0x7763b781870e3a 0x8f63c288e713fd))) (q (q (w 0x1c2c0ee83d109dd 0x1bac026818d0ede 0x1dbc3f48698809b 0xa0438e80b1015e) (w 0x13405586eb09de 0x80408e867a831b 0x3e400e809702ce 0xc4c38e80af0cb2)) (q (w 0x1a643ca87c7133a 0x13f43cc83f3086a 0x5c1e287e9130a 0x1d8a0b3c0ab084a) (w 0x24da0eec76f047a 0x23e40ee82d1030e 0x59c3b780ab084a 0x7ea0eec70508fa))))) (q (q (q (q (w 0x1dbc0ee86590162 0x134055818d02ce 0x136375870508fa 0x16a2058c1891161) (w 0x6363c2816788e6 0xf3c2e087810ec5 0x77640d841306ae 0x22cc22383ed0cf5)) (q (w 0x164c3b188010f02 0x1ccc12583e5079e 0xa0c14480ed0e3a 0x1ddc00b876f0e0a) (w 0x1d8a0fdc40f080a 0x8f63b783cf125a 0x7ee0fd825f802e 0x284136c15f0fed))) (q (q (w 0x14ac33d86ab0572 0x17043198927034a 0x4fc3c083a90f0a 0x1ccc22283cf0ec6) (w 0x13412f828901da 0xa3e00b876f0e0a 0xa3c20981fb0d31 0x4282879483f7)) (q (w 0x21ac0f980990146 0x165c40088af0f0a 0x13d412583e50b26 0xa0c144871d0e66) (w 0x1343a7878d04be 0x600b876f0e0a 0x7ec00081dd0d31 0x9b2000c0170ede)))) (q (q (q (w 0xd2402f8633045e 0x1aac050847b115a 0x111c1f683690cf6 0x1c1402687810eee) (w 0x1ccc141871d057e 0x77600087990512 0xea449380a11181 0x111409f867b0d56)) (q (w 0x1340ee84070b82 0xa0c38e80010f32 0x268c38282890e66 0xddc3bb41dd82ea) (w 0x5142b581370fba 0x3144a141fb82ea 0x7ee0fd870a84bf 0x7760fd81dd1259))) (q (q (w 0x16e203cc07f00f1 0x11542c6807f89d2 0x1e14455824b10d6 0x8f422f88ad0e3a) (w 0x62407c80970e0a 0x71c002800b00ce 0x24b427e846d009a 0xb24081801c8017)) (q (w 0xf1c19c871d0be2 0x43cc870508be 0x2c27e81dd0d32 0x249c0e9400b847a) (w 0x98c2cb8477115e 0x14c27982c90496 0x1c1445685f10e3a 0xc411e80c1019a))))))) (q (q (q (q (q (q (w 0x13401e800b0156 0x77434c80010f32 0x218a005c4fd08da 0x3f407f80ab012e) (w 0x13cc164824b0206 0x1c14456845f0e3a 0x1a640008799009a 0x8f400584fd03ba)) (q (w 0x71c4f283ca8017 0x13cc1da83bf0656 0xf3c3b1893711fe 0x1dbc3d785990b86) (w 0x1e64164804d0e0a 0x1c740ee86990002 0x46a0fdc00b0506 0x2c141817f085e))) (q (q (w 0x28408e411b83f6 0x10243bb83ed0cf6 0x46c222854707e6 0x43cc82890e66) (w 0xa0c38e81dd0d32 0x46e005870503f6 0x22cc319880113f5 0x19ec355814b0312)) (q (w 0x13408d8813088e 0x1e6416482890e66 0x92c0ee86990002 0x2c38282830e3a) (w 0x168c2bb818c8237 0x18cc0aa804305e6 0xe841d18927023b 0x100c3c087770ec6)))) (q (q (q (w 0x13442781030882 0xb2438282890e66 0x1e6400582830e3a 0x7ec0ee86990002) (w 0x994131418d8236 0xf1447a80ab0cf6 0x2ac33f423d8496 0x249c31983c902aa)) (q (w 0x1ddc1cb839906ee 0x10ac1b28439047a 0x92c0fd811b031a 0x1ccc38284f30592) (w 0x2c14182890e3a 0x43cc81dd0d32 0x1fcc0884001809a 0x1a64055871d09a2))) (q (q (w 0x18cc0a283c90ea6 0x18ca005c39906ee 0x1aac2c4859f09a2 0x1aec2f887a70536) (w 0x2ac06580c10222 0x1d8c1d1811c8237 0x46c17a87810eee 0x2c21b89ff0462)) (q (w 0x1f1c29987990862 0x2e0268001084a 0x1a6400588d30e39 0x2e00084310bb6) (w 0x42c08ec01d0be1 0x211438e82830b8a 0xea431984d10b3e 0x1f1c026870b0736))))) (q (q (q (q (w 0x10ec2188437084a 0x1dbc00085330f32 0x42c1c9870a8217 0x2c3b784010836) (w 0x27fc11885330f32 0x13421280010f8e 0xa0c47b892a8217 0x13442cf88450e3a)) (q (w 0x42c38583a90c66 0x27fc11884010836 0x10ec02684250f8e 0x14cc3cc800b0ede) (w 0x41c095410b8002 0x1aac1c9839b014e 0xf3c35d87630536 0x30c05e871d0be2))) (q (q (w 0x1e6429e80ab018a 0x1f1c4ff82310a66 0x10ec21b804d084a 0x171408e41078002) (w 0x1dc039411d8506 0x51c14d87fb025a 0x25c34e88c10212 0x43c3cc85f1027a)) (q (w 0x13dc00e40738e3a 0x43c08e807300ef 0x14cc3c0839b0752 0x1f1c4ff82310a82) (w 0x10c421b804d084a 0x41c1f380010876 0x2c08586990ede 0x104417d80788017)))) (q (q (q (w 0x17f410d82770292 0x1c7434c80c50506 0x1f1c15c82bf0586 0x10dc2998799084a) (w 0x1ce000843b0862 0x2e039800b0e09 0x1c7420d80cd11fd 0x1a64319816b0586)) (q (w 0x5fc0ba81890cf6 0x27fc11885330f32 0x13421280010f8e 0xf9a039c7050156) (w 0x23fc161841b11ee 0x33449586990ede 0x14cc3cc80c50506 0x43e389ff0462))) (q (q (w 0x1cc382804d084a 0x18cc19581ec80f3 0x1a6447f84d1077e 0xb7c30c41078ede) (w 0xffc3c282bb08e2 0xd241df831b07f6 0x17c44c980590656 0x11ec08380c3017a)) (q (w 0x1dbc1da83cf0ec6 0xafc279800b0e9e 0x27fc11886bb053a 0x170c2c985d5009a) (w 0x4443d3859f0b32 0x1e6438280790e3a 0x43e380ab0a66 0x7ac08b40c3884a)))))) (q (q (q (q (q (w 0x14c0368215024e 0x46c053863307d6 0x30434c85f109a2 0x167c06180c70196) (w 0x1aec3d3829b0d56 0x1e438e82bf0222 0x71c055870500e6 0x14cc3cc85410a7a)) (q (w 0x43e389ff0462 0x1b6005804d084a 0x19c037832706e1 0x106c05287e70252) (w 0xf143bb83f3085a 0x14f40e385f113d2 0x2c02682310a82 0x1e643e382bf0206))) (q (q (w 0x109400089ff0a66 0xf1a033c06d05ea 0x1dc0334035806a 0x1f1c15f8103006a) (w 0x109400085330f32 0x13dc07e403580da 0x1f1c15f810300da 0x109400085330f32)) (q (w 0x1641e04035806a 0x29419a85f080cf 0x1ce03380f7068e 0x272442283590d31) (w 0x13c0e985f10ae6 0x1aac0338073007a 0x69423881d70536 0x13411887850916)))) (q (q (q (w 0x40c125806d0016 0xf3c3b1847b057e 0x14cc3cc80350ede 0x109400089ff0f8e) (w 0xd614182748017 0x1aac0a582010239 0xa0c11882ed05e6 0x6c444e88af0b4a)) (q (w 0x1f1c3c2804d006a 0xd6212800113fe 0xd4027c2b904e5 0xcc13a40358506) (w 0xbb2019c28301fa 0x9d435581b10bbe 0xf401985f1014a 0x8c407e80f9003a))) (q (q (w 0xce3b184750506 0x5d420d83c511fd 0x13c019843502fe 0x2c38e8283006a) (w 0x27fc11885330f32 0x13421280010f8e 0x2652000c70500da 0x236a005c34106d2)) (q (w 0x196402681c70b56 0x19642e5825d0002 0x172c32c40338002 0x195418a40358002) (w 0x264c0bb805500cf 0x264c2f84055874e 0xe9c199833111be 0x1e5424080330e3a))))) (q (q (q (q (w 0x432c88db006a 0x6000848e8067 0x1dba036c5330225 0xcb413f40018002) (w 0x12ec01a847b0662 0x600080170066 0x5e08483eb07d1 0xce2cd85a70925)) (q (w 0x1dea01ac4af137d 0x2642039c001079a 0xcc40f640778676 0x30e000877a80f3) (w 0x264c0f284cf12d1 0x246a07bc331090a 0xdbc25341038182 0xcd44c64107840a))) (q (q (w 0xf5c0cb86fa8213 0x8cc149410b8dee 0x235c1ec86fb021f 0x42c089c641067a) (w 0x187403c835c822f 0x45c00d86fb0722 0x1e6085847b0712 0xd1401e854903a1)) (q (w 0xc6c1e686f90662 0x1bec485850f052e 0x15ec085847b0036 0x17943d585d50bd6) (w 0x125c23882310992 0x42c03c81130e0a 0xe427d407987ea 0x44e07e88f7011e)))) (q (q (q (w 0x1bf208bc3550e0d 0x55a03cc70300f2 0x22ea08dc29f049e 0x5bc479411d83b6) (w 0x1be419686f6824f 0xfac3c983db093e 0xfbc21e801b0c82 0x4a624f86f90a7a)) (q (w 0x35412885090d09 0xb9c49d8481051a 0x6c16e86f10e0a 0x1be41f781910296) (w 0x45a095c53d093e 0x261414086ef12ee 0x4a43a081f70256 0xfbc0c8843d0296))) (q (q (w 0x1be416e86f10e0a 0xc5208bc53d093e 0x4761b4836d023a 0x12542b085010209) (w 0x258c15589c70b02 0x2b409982a9044a 0x15a43d582f305de 0x184430685a70b36)) (q (w 0x13cc4e880af0236 0x1c1c34284ff0586 0x52c1f9840b081a 0x1bfc08e812f087a) (w 0x190416e86f10e0a 0x120c08b853d0036 0x261414086ef0dfa 0x1bda056c49f0df2))))))))) (q (q (q (q (q (q (q (q (w 0x6c32080ad07b6 0x18740988740815b 0x1be438284d105de 0xb743788153093e) (w 0x25a2082c01b0c82 0x167c3d9851b0952 0x103434282c3020a 0x1bc424f86f907e6)) (q (w 0x26240c7410585ba 0xb6c1f680d50c4a 0x4140c8843d078a 0xa342c383330e0e) (w 0x1b4c173893b0902 0x6c16e8117015a 0x6e29e849f0df2 0x6e00d83a705cd))) (q (q (w 0x1be40cb810f0ded 0x6e00d8703093e 0x1bea056c47d0e99 0x262a06ac01b07b2) (w 0x354320410580c6 0x105413f40d5820a 0x121c19885b50786 0xee206ac0d50976)) (q (w 0xf1c00d86fb01c6 0xdd434240e38662 0x18740b483c3070e 0x264c1b183890756) (w 0x1bec38282dd0de2 0x1c0c02d83310036 0x272c071848701aa 0x1bba06ac0d50e06)))) (q (q (q (w 0x20e424380d50fc2 0xc3a06ac01b0df6 0x1e41ce84811326 0x20e41dc80d50da6) (w 0x1e600d86fb082a 0xc8c1cf80750c49 0xd1a03ac3b100de 0x21341c4823111da)) (q (w 0xdd43428159070e 0x1a040bd805f00ea 0x20ac41c83d90c82 0x18442d3841d0c3a) (w 0x1e438383f313a2 0x1bc4382801b0df6 0x1d606a86d305ba 0x1bec1ec89b50c81))) (q (q (w 0x1d603a86ef0036 0x253c03a83310215 0x6e00d86fb1072 0x7840fe8025035d) (w 0x121c292816103c6 0x6e00d838e80eb 0x1e619b84090ea5 0xdf2053c0a710f5)) (q (w 0x13fc42340d58662 0x166c2bd81cc81c7 0x169c41141058366 0x143c03a860711a2) (w 0xdac3b386df00c6 0x13f400d8533054e 0x1dbc3b4849708f6 0x87c337410b8ee2))))) (q (q (q (q (w 0x1a4403a88270a1e 0x42c4a682bd0ece 0xa9c031824b0ee2 0x42e00d828b0ede) (w 0x25c43b814b0569 0x42c15f84bd09fe 0xa2c3b78497054e 0xf343b4410b8036)) (q (w 0x45e1e88768821f 0xdcc07d82cb0695 0x215207dc79d0a2e 0x1d92019c5570066) (w 0x46e14487971342 0xa2434b89a10d1d 0x14d414489b0823b 0xa241dd87608253))) (q (q (w 0xa2429a892c8257 0xf343b6412d8256 0x1de40e385ab025f 0x4c616083110a82) (w 0x3fc380830310cd 0x121c160828900ea 0x4c4374872300eb 0xc442a0877901ca)) (q (w 0x4c609582c1025a 0x4be3bc80cd025d 0x4ce3dc87e70ed9 0x6c157812f009e) (w 0x5cc0be811d0cf2 0x4b408d82890316 0x4ac16081310f2a 0xae41578132809f)))) (q (q (q (w 0x97c1398679023a 0x128400e84fb014a 0xb043ca812d0236 0x4c4095804f0b8a) (w 0x1504496404f8512 0x1db41e687790237 0x4ac160804f019a 0x13e00d82890262)) (q (w 0x195a08ec0730edd 0x4b6027812b87a2 0x24b4198827d1321 0x1504261847b13ca) (w 0x1d84096876d025f 0x4b41ec8778825b 0x4c6027812d8cae 0x126a099c3d90cad))) (q (q (w 0x13fc41d413d8a7e 0x51e2a98506828b 0xf340a4c5ab0c99 0x556240899f027a) (w 0x5ae0d087d50e95 0x13c1ec81550c95 0x112411f41558262 0xabc500822513da)) (q (w 0xf431b889309b6 0x1cec18a83ed06da 0xf8c005837f0caa 0x194412583a7088e) (w 0x12041da800109fe 0x1934279813f0c7e 0x12044cf8643025e 0x196a0c6c4c30a7e)))))) (q (q (q (q (q (w 0xe9c240818d0406 0x63631e864f0c96 0x2c19885050431 0x64624083a7088e) (w 0x14fc0c885050ef9 0x65e14389848323 0x5540c681910ba1 0x646027801b0262)) (q (w 0x99a0d7c481133d 0x24ec09781b387a2 0x6340d782e90e26 0x6c0988155009e) (w 0x56c4e28298839b 0x8e42c686290aaa 0x82417b824105fe 0x19bc1d784db055e))) (q (q (w 0x12041f6836d0002 0x14fc1d384471276 0x54407541d18d72 0xf42cc86290aba) (w 0x27c05788c30482 0xdfc34884d9068e 0x74425989a30706 0xf8c125848107a2)) (q (w 0x4fc29f83a7088e 0x16ac0704151825e 0x6bc0e6815103a3 0x4c40aa818d027a) (w 0x5460c8804f0036 0x13c0aa83d10319 0x19b20d7c01b0262 0x185c47a80eb02b6)))) (q (q (q (w 0xeb43e080ab0c4e 0x1a3c0e481370fd2 0x16343d3855d1186 0x23c43ad886b0b0a) (w 0x1b740d78757013e 0x63429f824b032e 0x644027801b0262 0x4de0aa81510eb2)) (q (w 0x1bd20aac27d0775 0x1c3a0adc6dd034a 0x4c40a8813702aa 0x1a3c4ba88c28263) (w 0x92c071866d02da 0x56c3ec88c281c7 0x6140bc866d0d1e 0x14143b280e30eb2))) (q (q (w 0x15f436e875b034a 0x4c41dd827d0e1e 0x125450040e38ec6 0x5b43a3866e826f) (w 0x1dc20a8c8c30d22 0x1e9c30381510a0a 0x92c45085850aae 0x4741e88711110a)) (q (w 0x54607185ab0262 0x5420adc3d10dbd 0x4f40718481133e 0x268432540e381c6) (w 0x271c09b863682a3 0x120429f85b7030a 0x190c35684ff0496 0x192c0a8830104fa))))) (q (q (q (q (w 0x1964027813101c6 0x9f40a4804f01c6 0x38c325813d02a2 0x4b4071c01b009e) (w 0x101c00b404f809e 0x11e41988992802f 0x11141f18446825b 0x282418c83408263)) (q (w 0x12e206cc0d901a6 0x266209bc53f0a6a 0x210a09ec2070f9a 0x9bc1e3414987ba) (w 0x5b6202852a82a3 0x184a0bcc7d51331 0xf44393418d8116 0x13f20cbc6450323))) (q (q (w 0x11941c084990a46 0xa0423e82710fbe 0x239c39541af837a 0x72639887250e4e) (w 0x16d41eb887d04fd 0x17ec3d9806b0e22 0x1c4c4df84a90a6e 0x1c7429a85410e3e)) (q (w 0x1c6c38a847d10de 0x14842a141cd835e 0x190c38689bf0786 0x73423e833107b2) (w 0x1c420edc1af0e26 0x6bc38981db079a 0x76e0d787131082 0x19520eec3db0e1d)))) (q (q (q (w 0xea41a3834909ee 0x4430f817700c2 0x6dc30386870b4e 0x125c23e84ff12b2) (w 0x6c153871b0e2a 0x76c38e81cd0e12 0xf4438841b7835e 0x6dc38f823303c7)) (q (w 0x78a0dbc1af03b6 0x6dc4a687010662 0x6de0d781db08fa 0x187c289815f12a5) (w 0x8941c483a9098a 0x9c33388650692 0xad408983bf004a 0xb440ba80ab0326))) (q (q (w 0x1ecc2f381b90d0e 0xed42fd86030b7a 0xa9c388895909e2 0x6c38f832b0662) (w 0x2314031894d0e02 0x1c7424b81b70c86 0x1c2438d871508fa 0x64e0ed81af039a)) (q (w 0x6de05880971101 0x6dc0f5c1dd0c85 0x179c22882d30c3e 0x256430086030bae) (w 0x125c38f82a71122 0x13f402685330036 0x1c3c237847d038e 0xf6c46241b78e2a))))))) (q (q (q (q (q (q (w 0x7de36d873e83db 0x64c38781ed036d 0x1c6c0e6870903b6 0xcdc3d24193835e) (w 0x6de1d18446835f 0x20fc38489cf0e39 0x64c36a80e50512 0x16ac0f587150e36)) (q (w 0x1c220e6c1930e22 0x394144883f139e 0x76c1e8864283b7 0x1c6c38a81cd00e6) (w 0x6a0e6c1930daa 0x1c7438a81db939e 0x1c420f5c6d50e12 0x46c38985ab07aa))) (q (q (w 0x64c0f583db0e1e 0x1c3a0f5c1cd0e36 0x273c384811b079e 0x1c4c38a80730036) (w 0x64c36a81cd079a 0x13b443541ed8e36 0xacc30c85dd0aae 0x1b5400d849708e2)) (q (w 0x7da0fdc7150e3a 0x150416788f509a6 0x248438489b90182 0x6c4b089cf101e) (w 0x176c38e81fb012e 0x1c6c38a8007084a 0x22440f586430daa 0x7340f687110b56)))) (q (q (q (w 0xf5c38941cd8326 0x1c442d5870f039a 0x19120e6c19303da 0x198a0f5c28304fa) (w 0x80427f8877029e 0x9cc16786ed0572 0x1a0c4ce891b003a 0x1c2ed80cd08be)) (q (w 0x7b60e682830326 0x1a0c36e80c50ebd 0x17ec3d981b9079e 0xf3c36e41f792b2) (w 0x1bb429981fb925a 0x6240f686df03ee 0x73414184970326 0x4f41fb868283ef))) (q (q (w 0x14cc37684ff061a 0x273c141849703f6 0x7b421a84fc83f7 0x7ec36f845f11a6) (w 0x64c0fb861b13e2 0xa0c15389cf092e 0x64c4e7863f039a 0xf3c39241ed8036)) (q (w 0x183448789c283ef 0xdac35984010536 0xf3c36e868f0eca 0x62c2a0846d04be) (w 0x125c0fb812913ea 0x19dc0ff824683f7 0xf3c33641fd800e 0x7f40fc89048407))))) (q (q (q (q (w 0x7dc003854103fe 0x2fc17c80530406 0x238407f89b901f2 0x7ec04b80a111d6) (w 0x7340f681930036 0x17bc275820080a7 0xabc470866911ee 0x1b5c00d836b0386)) (q (w 0x734029847b0236 0x192a029c1ed0326 0x191408d81f9879e 0xb3a029c1ed00a6) (w 0x7407e82010c8e 0x7ee06688e10cd2 0x7f60d285e90c31 0x1f9c43681fb0036))) (q (q (w 0x19143938471019a 0x125c0c980070dae 0x7340f681eb00a6 0x894021816683f7) (w 0x1a94185857b0c52 0xc74463829b0bba 0x1dc43ab8885116a 0x11b40c5845f0dbe)) (q (w 0x185c49281d283ff 0x18dc2bd8185046e 0xc7446381fd0bba 0x7fc31f864b034a) (w 0x13f400d846d08ba 0x14c0fd85410236 0x1c24b81ed03d6 0x1da2029c193039a)))) (q (q (q (w 0x46c3ad845f079e 0x1944141842510a6 0x7410082f883a7 0x7b60bf82831222) (w 0x171a0a7c14f0aa1 0x80426980fd0c8e 0x197c0a7867302fe 0x176c066869505ea)) (q (w 0x1d6a0a7c28300f2 0x53c3b481fb879e 0x2fc0f641ff8462 0x5fc47b85c505f2) (w 0x1d7c31641ed8506 0x154434a815f018a 0x1e1c0f68673122e 0x1da40ff892d0a66))) (q (q (w 0x6c1188283029e 0x194437181d30e56 0x14e0c981cd00a6 0x53e19882330e01) (w 0x1b7423d83d10dbe 0xbe20e9c9cf07b6 0xcc4084899311be 0x1d6a084c47b0752)) (q (w 0x1da408481ed87b6 0x1f9c3b441ff87a2 0x2ac1ed83d10eb6 0x442d1855b01d6) (w 0x18b2020c1650082 0x27c153804103fe 0x7b2020c1d30dc6 0x104395827d0236)))))) (q (q (q (q (q (w 0x15040c2823683a7 0x7fe392862704fa 0x642101c27d0235 0x7fc10186210212) (w 0xf6c35985750a5e 0x7340038471034a 0x80c45341ff813e 0x125c02081ff0dae)) (q (w 0x14c0c981cd03a6 0x273c33440418036 0x1d4428641d38ce6 0x69437a855303ff) (w 0x1b5c395849708e2 0x24cc0f64205855e 0x1b8c23586dc83db 0x7b6157820303da))) (q (q (w 0x229c4f881090dbd 0x4260ae855107a2 0x57408482310aa1 0x19b2084c1ed040a) (w 0x198c0e983db0406 0x10400d809d0212 0x1060e6819300a6 0x2029c3db0e49)) (q (w 0x8040cc40418082 0x131c33c89c101fa 0xbb43468491123a 0xa9c16185830b42) (w 0x1e5c0668283000e 0x3f6141845e813b 0x27d40a6809d0e61 0x1a5c17a874301fa)))) (q (q (q (w 0x1ba403c85db019a 0x2761e7876c80f3 0xf6c18e865700f2 0x1e0c00d8761112e) (w 0x44a03cc6e90002 0x19e431884c700be 0x229207ec9170116 0x17c04b82b9123a)) (q (w 0x1a5c2a288eb04d6 0x14cc380879701fa 0x1e0c0d28283125a 0x80c39882a708f6) (w 0x3f609580010036 0x11ec07e814f0ed9 0x64c02086e900f2 0xf343bc4041839a))) (q (q (w 0xf5c3bc40798082 0x26d409940fd8082 0x1de407e87610662 0x1e43b681cd0082) (w 0x3f61eb804e80f3 0x19440f589cf0cb1 0x4ae4e7876e8213 0x18fa099c47b056d)) (q (w 0xa0c03c81930212 0x19b2084c1cd0036 0xf64084414f87b6 0x13f429081328213) (w 0x11ec19889bf0786 0x4244d981cc82bb 0x3340ae88428333 0x66608481cd0332))))) (q (q (q (q (w 0x1a3a0f6c3d70ec9 0xf640cc420187ae 0x80e1ed868e8333 0x1c9a102c3cd0ead) (w 0xf5c102412b8256 0x109c26042058332 0x137c4df84a90a2a 0x183430085d708a6)) (q (w 0x13fc4ad85370bca 0x11c423d811d092e 0x664102810f034a 0xd7c095421580f2) (w 0x814087847b0ee2 0x85403c81090332 0x23943804109879a 0xf3436f410f88f6))) (q (q (w 0x6c0cc81930212 0x17543d586a08213 0x23641c2412b892e 0x1c6433880cd0192) (w 0x3241e787668193 0x125c238831d03fa 0x1dcc37089cf0e52 0xbe405f83848193)) (q (w 0x19c438c88f711b2 0x22dc2df8816817f 0x1edc15782b90256 0xed42788401017e) (w 0x97c3b3832b0d26 0x1df40e181330e02 0x1d6423d812909fa 0x1ca40d284710192)))) (q (q (q (w 0x1dcc00d86e1139e 0xabc0ff86f4817f 0x14d429b877c8193 0x3243388181046e) (w 0x154c2ba852f0c56 0x2fc32788870d66 0x1c4e784970e52 0x1dcc00d81a508e2)) (q (w 0x1e40e6877b0dc2 0x2fe0c980410212 0x6c39489cf0ef5 0x1dcc37080bf04fa) (w 0x73402080790212 0x264c30540418326 0x284c315804b0756 0xa9c12d88010b42))) (q (q (w 0x1d6419880c311be 0x69423b83db013e 0xbbc36c81ce8097 0x6c42c185a10aea) (w 0x9d41538473063a 0x22dc06187590572 0xa0c06684fd0fce 0x69423b804b0c9e)) (q (w 0x12e3b987130082 0x1e604f87f51425 0x19c445b80a11229 0x22c3498811018a) (w 0xa0c11785310efa 0x1cc15380790c9e 0x193c14187f90117 0x18ac03982a700f2)))))))) (q (q (q (q (q (w 0x201a05fc7590756 0x31407f86930296 0x1a4a010c021004e 0x23c0a58171123e) (w 0x17c35e8021062e 0x17c0b885fc8043 0x2240bd8670804f 0x9c349807b122e)) (q (w 0x17c1a48021044a 0x1df40e181c10c56 0x1fe4282848b0116 0x1d6423b864f0506) (w 0x1c4c3b981a5017e 0x1d9c0208073054e 0x12c3b383d10096 0x9e2e985788043))) (q (q (w 0x8202fc2a70136 0x860258767079e 0x10401081550e51 0xf6c32740218e26) (w 0x12c0d487588097 0x83a025c1bd1012 0x1c344b780ad0996 0x115c2db81bb13e6)) (q (w 0x1d9c14084770eb2 0x1af438980410096 0x40203dc0210dc2 0x12c0c3807b067a) (w 0x6c38980210dc2 0x12e02986448043 0x110c1f680710275 0x1c600b816f0012)))) (q (q (q (w 0x193203dc9030081 0x22044c75707b6 0xcfa045c8f50886 0x19443258473063a) (w 0x5c09380088137 0xe9c234812d01ba 0x2b600180050a7a 0x2fe1f683eb0011)) (q (w 0x18e423982c31059 0x4061ed86510c26 0x40432580790c4d 0x48408f802b033e) (w 0xe84192800907d2 0x60c03480bf087a 0xcec04580d70296 0x119423384b11336))) (q (q (w 0xc056804b054e 0x11dc29e801b038e 0x9bc13e82830082 0x1ef40a7402b80f6) (w 0x18042af85ad0136 0x11141c4850b0c0e 0x12c153818f0c2e 0x1a3c1ed863880d3)) (q (w 0x11140a588490586 0xcac4cd8069075a 0x13fc05580d708ce 0x14f400d804b054e) (w 0x7e2034c04108ee 0x1a6034808907a2 0x184c24485a10529 0xf4444240898c6e))))) (q (q (w 0x1e60e380790117 0x1e4316805f0c29 0x7aa02fc2a70112 0xa0c00d805f0366) (w 0x4b406e805500bf 0x9bc0158069074e 0x14f403d828304fa 0xc002804108ee)) (q (w 0x258415380268057 0xcf402787090036 0x10433387150976 0x163403f8868804f) (w 0x284405825b0bb2 0x38a02ac1a5055e 0x12ec321828d07b6 0x3cc1c700d3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843324),(3,1966243),(4,119860593524869),(5,1044956623545114822),(6,68010010358598177045758086),(7,119860593524871),(8,11806425149670160539665),(9,119860593524883),(10,7932757550916841644097),(11,123709756268701),(13,52),(14,828750302635278469),(15,8560118009301034123397),(16,15033172022),(17,38388006967745193424904223),(19,60755237753109315552985129),(20,139654150996065),(21,557128331606184251827450986537),(23,557133470168224022040798625816),(25,1072091739731173935371474346025),(26,140203907678305),(27,1044943977416294551),(29,1071984267079631025),(32,1966134),(34,477901681466873220910678270105),(35,62870046294220767264604295),(36,8560118009301033951367),(37,109964048924736),(38,15100510248),(39,12952928328),(41,109964048203801),(42,37782658434060210789490717),(47,4340893748310105341534880292847657),(51,5192893615759762691163895905910920),(52,8892163909525901082678),(53,14093884498193632993367),(54,1148541613527785617),(56,5192893613643441309862919668924549),(57,1015895),(58,636377954398691395529067266145),(59,70125593671963526437339270),(60,8892163909524826538025),(65,11437373169107428777991),(66,13356032126),(69,963862682791092249),(71,828750302635253896),(72,1491011),(73,11806353092076257116189),(78,131955757547593),(83,5903665252851260727429),(84,999917325649174660),(88,8301863588419735814289),(90,14647106643980540108804),(93,589386673826748360339209544126256732553256),(95,1013431426018943109),(97,1015904),(100,7707625167042290613423701412257817),(106,968388282584211609),(108,574469165665971592675795853444),(112,123159664394265),(122,11342250071),(123,596752086114777451701933768837),(125,285857938298936282707408083334315654616395251412582444),(126,12952928353),(129,1148541614467260563),(130,1072091741169988442425332670500),(131,1941645),(133,4340933358160011284962147979239479),(135,1144046262788104366),(136,11437553318590417379350),(137,594271974722051058706913894536),(138,14899929223),(139,14362116121),(140,6789163015433608175749),(141,123708548587704),(142,1753212),(145,940942028867029695485772079172),(147,9445746390018416697501),(150,1085485721656565893),(151,123709488177345),(152,1153045214363517088),(153,139654084616393),(154,21104029996758604041551461050617159702),(155,1157556509699743918),(156,7047381403118297317523),(158,37783433354935644885262384),(159,1085491220154228896),(162,38388006990267039651184700),(163,309521886043808464726013542420),(164,109961364119625),(166,1148545463429554359),(167,109961631989785),(168,968382783952445607),(171,292173496603584993957834391574),(173,117659018788889),(174,1080982121559294049),(176,13356032097),(179,89464237222577361335427080),(181,4612235486722341052457),(182,1153061707440677054),(188,11400650854583381794869),(198,3083282824874374944590961288929304),(200,117660629598233),(202,70125630542914432319684742),(203,117660630319168),(205,12886237208),(208,11363757328498919055401),(211,11363649248705133297709),(212,118210990252198),(213,419248647526212502388084480795719975976966),(215,17114521807),(217,963872029378265113),(219,9445746396615486472337),(220,14093884498192089227295),(223,127557778612359),(225,127556839202951),(226,1071984266878238888),(228,8855401035664891125824),(229,1013398437045190677),(232,8265046668613813796889),(233,58034195288665277151387676),(234,1387177408666705956),(235,250083535267882063511752671273),(237,563012082606809129),(238,109963377033241),(241,117659958427673),(243,1157557610956333153),(245,101717107015704),(246,139651399532641),(247,900800198816595993),(248,12685009052),(249,11363649245956354228265),(250,1013431426018992285),(251,109964048392256),(252,109961364037656),(253,13422592087),(254,309517654655852331993401729053),(256,109961766772766),(257,109961766223897),(259,11806479192865823432752),(260,11363757328498918924313),(261,945882908765622199109221318703),(264,77380144718335431184547974),(265,9371662145907978174590),(268,139652339056665),(275,14610330271413866733609),(277,132506252026009),(278,11806479219254303899693),(281,140202833797321),(285,869296994543485073),(289,314474553079768606944965091376),(290,38387748686308213263155236),(294,2150098843603384418180325745795078),(304,25502392427),(309,104465886863513),(317,4132570614954423861292),(319,1144046262318383302),(322,68010231796101449700802584),(328,124826092160020613624643610),(337,1787965339506745350),(344,37781330218939061262123040),(357,115457101795695841719599151),(358,126035018231857714196570165),(362,767599900499239686596781842456),(363,7932969247588931018888),(364,633902376256387104909458383001),(369,131402243891334),(370,140202833797318),(378,123709756727446),(380,80273342496881),(382,139648446742549),(388,15101075625),(396,896305396087570564),(404,13691822212),(409,118210990366855),(413,963883583378350214),(417,140202431144134),(423,923326993851793540),(425,2150098843603716459575852614696964),(433,1044947826982305928),(435,9445818464106941358256),(437,4612194980714644938793),(446,936859236700594329),(450,869281050014171284),(454,19948973304261590716178453),(477,16174817464),(498,11437373174605322559519),(532,309519166034487785762796896316),(543,8560118009301436801190),(555,110513268007047),(561,140202162659535),(575,968384432145899652),(581,13960339657),(582,4686004478307631349810),(588,1144046262788145343),(594,684627416702812247),(597,14093884496544365289527),(598,140753059111065),(601,981902380337037398),(603,17114194089),(606,2576175538828136249009048058765332),(607,563012080190726176),(609,123708548587689),(617,8301958157964865118341),(618,8302030241949530955840),(619,38388006751547119590850598),(626,824242854582845526),(637,131951194325124),(642,2089201),(652,9445746393866841890961),(653,1720444884026638398),(654,1148541614802854045),(660,9445746397715266904224),(662,1153061706366836926),(663,89464680084040120937947153),(667,1711437685778686053),(668,231981141728482844655400981455858726384903559674216454),(669,8855419053362740609158),(677,93096659623798584367194132),(678,237503035449404),(679,11363649245956488470569),(681,115154169283443240294711316),(682,3514653),(683,3547445),(684,9445881514501254799550),(686,3514649),(687,3547417),(689,9445746389468392448153),(690,72846340934452039239540881),(691,1945623765749080117),(693,120410952949913),(694,9408920465212263964832),(696,76775644550206610066546729),(701,3547433),(703,1783483730447679532),(705,126034354072493372836585513),(711,633902376256405123706014400657),(712,15034024023),(714,3137847),(717,3547447),(718,15938536383717355175986),(723,3547457),(725,118210990358696),(728,277332120402534598015944507438),(729,756685010740740136),(730,15571017935),(731,15033630807),(732,235850747641876),(733,8265109703064537825376),(734,3383639),(736,9445746397715937599641),(740,132506252140697),(742,13134550210374361751588),(743,140202833854654),(745,169883070341180),(746,3416421),(748,3481957),(749,123709487833241),(752,1711436585125814325),(758,15237560108916392214578),(759,864771401797632064),(761,1143994578694602878),(763,963850593599782998),(764,819735405523927094),(767,684627416702812184),(770,309520675531379683284700364822),(772,208915598860348),(773,1008886589873487968),(775,68010121075104613750276160),(780,107598382910851808959569961),(791,1878069768117198884),(797,140754602959055),(804,1085491218744549511),(810,9445746390018014355616),(814,9445818464106941120684),(832,118210788794515),(837,67707262250732623760662624),(838,11806208974137992667153),(847,96718677764131257546350633),(853,85766269542453),(857,126034501659974902867107860),(858,9445602263833815285809),(863,8191322730618124664967),(865,9371914363979785339006),(867,123709487833235),(869,123709756727497),(871,2576128491667288936085707345477676),(877,15101255887),(883,633902377437019262421562548381),(896,1144046262318342342),(908,869283249036984348),(912,1144046262788145329),(924,4685909879624235917343),(925,981897982155882520),(926,1144014365272825887),(927,981897982156128310),(928,85770296107069),(929,1080983771162443888),(965,9371959419221405409406),(967,1724947384947843173),(973,309519165960714331811377225757),(974,14093884498194169839678),(975,14093884498192558907423),(977,1387141674270367769),(979,3383607),(980,14093884498192760234015),(981,3416445),(982,4612172442924828999709),(985,3383679),(986,3137917),(989,13422788705),(990,10330469431197724491784),(994,101709120864280),(997,262463237744585288282276012038),(999,1153049058223849512),(1000,132503365992502),(1009,9371914354632258617416),(1010,981897982156013608),(1011,14430052502),(1012,123709487833238),(1015,628934294346180579468625739902),(1016,869283249036443676),(1023,140202162249881),(1024,3416373),(1025,109962437861416),(1033,9445746396615687774361),(1037,9445881507353287975065),(1038,11806208974138932191257),(1040,19647258416744840498020384),(1047,9371635123209427206198),(1049,4612235490570833117204),(1050,3121509),(1054,38388006751549868504137766),(1056,109963377385526),(1057,109961364119576),(1060,4686035980413936566304),(1064,19647332235247982129446937),(1065,1044941223133708312),(1066,1387141674270367780),(1067,13422592097),(1068,11437512784544503603238),(1069,11437553318590417379366),(1070,38388006967745193223577631),(1072,89464348029142593159110694),(1077,11363649242107862130708),(1078,109964048244800),(1079,17181450409),(1080,8855337958878606925848),(1081,19647332235247982129446932),(1083,37783433354935644885319712),(1088,4612172461617533386772),(1089,139651399532613),(1090,963862685005815845),(1092,1080973870121197640),(1094,14429184023),(1096,109963377156150),(1097,10470227989),(1098,1044949476249239621),(1099,131954817966121),(1103,2924841),(1105,900799097895395409),(1107,109962437394457),(1108,9445746396615688069273),(1116,89464237222577360865640456),(1123,107599010140684363212816420),(1126,1855551774141587557),(1127,4686035980413466746918),(1128,905316444572688532),(1132,8264848494286016135264),(1135,118210789040275),(1136,1013398437112578076),(1138,1144046262788087982),(1139,761170466211291209),(1140,14093884498192089145375),(1144,9445818456958974943392),(1146,9445746396066401747101),(1147,7416419867934143488133),(1148,140753058996377),(1149,14020088513050473963580),(1152,17181843640),(1153,16175079608),(1156,15570378887),(1158,38388006967749042185568304),(1161,8855256897381701705751),(1164,1013429776953188485),(1166,1080943079768596521),(1169,208915733127228),(1172,15385147566807795408932),(1174,17181515960),(1176,1153061707977597143),(1178,93701196901639459355156502),(1182,11806425149670160670752),(1184,968361341395042451),(1187,981897982156210240),(1188,1144016018633916440),(1189,1144034165945630846),(1194,103370499912668569754288150),(1195,25502244924),(1196,14020097521898996146236),(1199,940942028867007175288410308644),(1204,130857454723273),(1205,140202833592479),(1209,1085485721656565896),(1213,17114734814),(1214,1085495067975213222),(1217,15385071003414905503812),(1218,132506252148905),(1221,118211258949768),(1223,1044945627757215876),(1224,1044943977416294534),(1225,1044949476249747589),(1226,1044949476451098822),(1227,17114710248),(1228,14020088513050138124341),(1229,122608969900183),(1230,15571017863),(1237,756690502862307349),(1239,314465182133594508309072961556),(1241,968375087236563041),(1243,828749752879423623),(1245,140202632290494),(1246,11437841561061196996639),(1247,15973810273),(1250,10478448724796764299284),(1251,77380144848956865694474416),(1252,1013431426018943123),(1254,140754602934479),(1255,4612194980714980483113),(1259,15973556422),(1260,1013431976714576025),(1264,9445746393866841620625),(1265,2924853),(1266,1646727),(1267,93696437024583479422476329),(1269,1013416029299327124),(1270,302093036513242585241462652948),(1271,1607818055877279780),(1272,756683909819277361),(1273,100616656593043),(1274,127558449897625),(1275,5152326320671495295298169038225544),(1276,101715093749812),(1278,72846082648514208631816216),(1280,4612235516959112183837),(1281,107598567396306944564469796),(1283,140203303559375),(1288,4686035998006323879967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1557927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2fa033c3a700cd 0x11142208667072e 0x1c3c448899b00aa 0x1e407780ed00ce) (w 0x1c5400d899109fa 0x10423b853d0056 0xae00081c70006 0x229a03cc15b0c7d)) (q (w 0x18fc23380790662 0x11dc141828104de 0x10448180410056 0x37c00681dc80f3) (w 0x1e436a822b0c86 0xc00280410056 0x343e88040801b 0x1e61ed865a8057))) (q (q (w 0x1f8c10c407b8eca 0xa0c137865b07b6 0xac48185050976 0x196a006c041001a) (w 0x1fe3b8802b87a2 0x3428286c3105e 0x22602087d10082 0x190a034c28700d1)) (q (w 0x54c424409b83c6 0x34415386870e7a 0x403485f90e12 0x26c27e899d0036) (w 0x224288800d0c86 0x8402084770a7a 0x266c1cb844480d3 0xc6403380c100ee)))) (q (q (q (w 0x3bc07680370072 0x1a9c034822b1206 0x34020853d08ee 0xf4431c40378042) (w 0x1d0442482c30d22 0x1a606789c9032e 0x16cc0fa817700bd 0x52c034831901ba)) (q (w 0xa0c29e813f087a 0xcec1d3828104fa 0x12942fb405f8072 0x157c075863880d3) (w 0x21dc44986070586 0x65c3a084951332 0x1940408183138e 0xca40a58349007a))) (q (q (w 0x33c21183510262 0xcec1d3805f00d2 0x14f400d85110156 0xe4140827d0506) (w 0x7bc2ff405f89fe 0x12c402f80d30662 0x119c23280010072 0x10423b8089001a)) (q (w 0xdc481826f0506 0x82006c0210082 0x174a01bc0411206 0x27c00d4039854e) (w 0x17c045825a80bf 0x6cc00d82a70072 0x8428282190002 0x17e01b82810082))))) (q (q (q (q (w 0x1ec1018153135d 0x12c1f982a7013e 0x43f383c50fd2 0x342e4805f029a) (w 0x10423b80210036 0x21a02fc03704fa 0x136c4ce82e3020e 0x89432683ad09b2)) (q (w 0xbb40dc814b0c26 0x168430682ef0d1a 0xc7400d82a70b06 0xa0431f865108e6) (w 0x14f42e486390586 0x7ac02084770042 0xf3c3264065806e 0x403287e900d3))) (q (q (w 0x104010800d0b92 0x4c4142844680cb 0x72c0c1818c80ef 0x1f9c449864d00ee) (w 0xe9c245803904b6 0x141432d80650c96 0x7ac0d28001054e 0x172402f863f0ca2)) (q (w 0x8429e801b001a 0xde01b82810082 0xdc00687e703c5 0x1cfa02fc03703ba) (w 0x9c40983eb07da 0x1b5429e83a70916 0x4282871f0456 0x10401b805f0c86)))) (q (q (q (w 0xfb440940278042 0xbd439f80658742 0xf3c33387110db6 0x9c387889100aa) (w 0x8ac36a801b0002 0xdc38a805f0c86 0x104010853d001a 0x86153801a801b)) (q (w 0x9e006833d1081 0xde1ca839d0e7d 0x1a1c1c480ab0269 0xd4420b89950fce) (w 0xcc438b809107be 0xc406885f880bf 0x4b42458421078e 0x11dc02f803712e6))) (q (q (w 0x13c384800d084a 0x141438f83310976 0x104013870f0e22 0x1c3c38883310786) (w 0x1c7400683cd004e 0x9c14084fc804f 0x1832018c04108ee 0x69403582a70c5e)) (q (w 0x18fc328864d03d6 0xa0c1ec865b0506 0x9c00d811d09fa 0x26fc25485050062) (w 0xc60208477001a 0x54201bc9010081 0x17e013800d02c2 0x1ec49187b50a35)))))) (q (q (q (q (q (w 0xf1413c83f30572 0x28443474081854e 0x204014814901ae 0x17c23383310096) (w 0x6c01b828304fa 0x26fc2548505004e 0xc40208477001a 0x13f402f8466806f)) (q (w 0xc402084770662 0xf6c25686588063 0x9c01b80310ec6 0x264a018c04108ee) (w 0x237c19985ef03ce 0x9c00684770662 0xde02080310a7e 0xdc025c3cd0e4d))) (q (q (w 0x104018853f001a 0x17e06689b2806f 0xdc040c3d70e49 0x104018853f001a) (w 0xa0c02f800c806f 0xf5c006405f804e 0x52402fc05f0eae 0xf643254089801a)) (q (w 0xf34006805f0112 0x4e4135405f801a 0x17dc34884e501f2 0x3643f340898c9a) (w 0x25c442825a8117 0x19342fb808913e6 0x17ec2ab87b300d6 0x2844153850b0c0e)))) (q (q (q (w 0x70c27b803709fe 0x66c04584a90036 0x344df84cb0a7e 0x11dc013805f0062) (w 0x9c045811d0082 0x344df84cb00be 0xc429f819b08ee 0x314348406b8082)) (q (w 0x28441e682750c9a 0x4b44c9811d02c2 0x17c01b802700d6 0x26fc265801b09ee) (w 0xc40208477001a 0x32013c00d07b2 0xc429880270052 0xf3c3b2400d8082))) (q (q (w 0x1c0404289f6804f 0xf4432d828b00c6 0xa6013847d0a7a 0x11f401488f90055) (w 0xa41e6877c8053 0x92c2a540298ee2 0x57c4e2402b801a 0xd3c31a80950cfa)) (q (w 0x16407880ef024e 0x1954033894b0aca 0xe9c10889910262 0x97432489030a7a) (w 0x27d439a86d1001a 0x1a6c2b8817508f6 0x27d439a82a707ca 0x1e9c2aa83cd0efa))))) (q (q (q (q (w 0x11ec01585850b1a 0x1bb400d877100e6 0x9c03f800d0052 0xf343b8402b8ee2) (w 0x1bb40f987868063 0x1c201bc00d0496 0x122c47b879709ee 0x1e1c3c58213139e)) (q (w 0x1cd40bf80170fde 0xf9434d847b13ea 0xa9c01b85850f4e 0x1dc423d89f50e6a) (w 0x9c00686ed0036 0x25c17e80310efa 0x1cc014807f0056 0x1944a540178ee2))) (q (q (w 0x1e5c29e86db11ea 0x17643be88c702fe 0x5c18e858b07ae 0x231c44f88b8804f) (w 0x5f407f8797007a 0xd4c39a89490776 0x25c04c80a3054e 0x21ac0f981a103aa)) (q (w 0x1ec02a867d004e 0x11cc18e81a507b6 0x1d943c8825d0122 0x1e643c3800d0496) (w 0x138c4c185a0804f 0x11bc15e813d040e 0x1e1c441869b092e 0x1cd43b285db009a)))) (q (q (q (w 0x9c37680170612 0xa63b28079001a 0x1df2015c1ed0ef9 0xa63b2802907ae) (w 0x79404780250029 0x1740c480b10092 0x1df403c847d0516 0x5c11a863503da)) (q (w 0x89401386ed0eca 0xc2401540158052 0x9c37680150e6a 0x1df41158078802b) (w 0x1bb400a879703da 0x5600d8765004e 0x115c0ae819501ed 0x196c145806308fe))) (q (q (w 0x5c00a847b07b2 0x1a6c05780ea8053 0x163436381650aba 0x1e8c04f85f30c6a) (w 0x196c01e805100c2 0xdf44c98347054e 0xc243c587350f32 0x6c014877d0d96)) (q (w 0x54198847b001a 0x3412e85ab002e 0x231a00ac017002a 0x5e0d2886b13c6) (w 0x125c2ea87ab0245 0x125c157895e8053 0xc629a886e8057 0x12aa01bc41f0151))))))) (q (q (q (q (q (q (w 0x6c43d984650952 0x13fc491883d0bf6 0x1f3c03180748083 0x1461e6864c8093) (w 0x11f40e380490ead 0xf3401883d705d2 0x27d43b3404980a2 0xf3c02740598c9a)) (q (w 0x193c26181f880bb 0x964227888080bf 0x181c2fd85570bda 0x19605082af0a16) (w 0x19433887190225 0x18c00d87010496 0x214c24b88e70eb2 0x3427983b5050e))) (q (q (w 0x27d402e84bb09fe 0x47423e801500be 0xc423e804900b2 0x183410580ba8063) (w 0x244166859d0b42 0xed427a824b04ba 0x12615f84ff054e 0x112c224817910a9)) (q (w 0x12615384ff0092 0x141402cc0410029 0x191432b82a700bb 0x3400d824b08fa) (w 0x19e153804080bf 0x240c29987310f2e 0x92c02f828b11f2 0xc423e800d0036)))) (q (q (q (w 0x3d4024877280bf 0x540068775038e 0x1ca400d87790a0a 0x17e018805f0ece) (w 0x2e415e814b02ad 0x236434988d100d7 0x125c3d686710d16 0x115c3b9824b054e)) (q (w 0xa2c27a85910036 0x3432787670e52 0x162038c05f0062 0x92c23e84fd0a66) (w 0xa1202cc2a7001a 0x1ac31c407387d6 0x1cc27a851d0ada 0x3d4237864b0c76))) (q (q (w 0x11f4006853311f2 0x12407a406b8976 0x5415f848d0093 0x71c27a83b500d6) (w 0x6c153800d0496 0x25c058862880d7 0xafc12184bd046a 0xa2c47c8533002a)) (q (w 0xa9c006847d0c9a 0x14cc024801480e7 0x1ac31b867511f2 0x71c24b87ad00e6) (w 0x92c02f807108fa 0x162024c01b001a 0x12400d86510516 0x44c380404980e2))))) (q (q (q (q (w 0x23840e4847d00c6 0x13fc24b80650cd2 0x6c00a872b0496 0x13d41da88f90a66) (w 0x1243e287270c8a 0x3402f84bb00e2 0x30c018847d038e 0xe2c18e84288093)) (q (w 0x14143b6810b0eae 0x1da41538041002a 0x11f44df84a90e4e 0x474006801b0496) (w 0xc60248031079a 0x109401885b70c99 0x165408840318092 0xf1c1f980ab0a36))) (q (q (w 0x2082024c2bf0786 0x3fc0a5817b0d56 0x67c0d680250492 0x15c00f81e1044a) (w 0xf1404280c109f6 0x265c25b85210786 0x92c17480150a0a 0x6fc14584fd001a)) (q (w 0x118421f402588fa 0x13202bc8e50e42 0xba40e3854300b2 0x144423e84fd0036) (w 0xa9c3dd877a809b 0x146c308855704a6 0xc6406083c507e6 0x11840ef801f033e)))) (q (q (q (w 0x12a426680490662 0x135a00fc2bf0496 0x26fc23280c30362 0x6fc026853d003e) (w 0x92c23e828b09fa 0x10200fc00d0036 0xa9c006824b08fa 0x66c00f86590036)) (q (w 0x57200fc03105d2 0xd0c39d836303b2 0x9442183310352 0x5450385050036) (w 0x10623e8031003e 0x21c431b81830889 0x125c21487ad0712 0x102c3258651063a))) (q (q (w 0x10432782330a66 0x195c15389970952 0x5401285050cb2 0x3400d824b003e) (w 0x57200fc03108fa 0x71c3e288430776 0x7c32283090c9e 0x35439240258062)) (q (w 0x1f3c1dd84cb07ae 0x11f40188025137e 0x1060e3801f0f8a 0x202026c05704fd) (w 0x1040ae804d0a6a 0x7c3e287cf137e 0x11f401285b5038e 0x22343cf40418062)))))) (q (q (q (q (q (w 0xb242c9860d04d2 0x3041e2405789e6 0x6c4014805680b3 0x1c94436846508de) (w 0x1cc400a8133009a 0x176c48185330d12 0x1f3c3e2872b0e52 0x92c2da801f038e)) (q (w 0x30c006847d0036 0xa601880250082 0x236408c85bb01f1 0x11bc3cd86710e32) (w 0x4cc24b8759063a 0xeec29a88530ef2 0x10406180290612 0x943e7801b037e))) (q (q (w 0x11f4018801f0f8a 0x20d429b401f838e 0x11cc18e849708b2 0x1de429a81a5004e) (w 0x214c00d86e10eb2 0x9742d589f509fa 0xa241dd801f001a 0xf41a988b8804b)) (q (w 0x155c07f81a103aa 0x25c04c80a30af6 0x7f400b85dd0e32 0x6c12581a50c32) (w 0x1d643bc831d092e 0x2443b987750dc2 0xeec006825d0b56 0x1ad40b340278512)))) (q (q (q (w 0x3fc0f9803d0536 0x177404b857b0aae 0xa60d288c7002e 0x75405980a306a5) (w 0x2164131886b0342 0x974048859b0aae 0x13ea018c1a50496 0x1a041e3803d8196)) (q (w 0xc42d7833f0656 0x18c427982c90086 0x102c1c483a3002a 0xfb426989d91152) (w 0x19e434b88f50e86 0xc7402a80290f12 0x62c1dd85db0a82 0x1b6c006801b0496))) (q (q (w 0xa8407d40418512 0x5ac28583fd093a 0x13fc164879f0a0e 0x92c12e809109e6) (w 0x14e2021c6110c0e 0x25c12a82570542 0x6d405580b313d6 0x166c2ab885904c6)) (q (w 0x1a54164804302d6 0x97404887830efe 0x10e27f84f30496 0x14dc16480310c0d) (w 0x104027875d0d1e 0xa241dd85db0086 0x10600684f30036 0x45405f89c90b65))))) (q (q (q (q (w 0x28041f9866313b2 0x1b8c374849710ba 0x5427f80410d06 0x6c12586db1262) (w 0x11b401385410bb6 0x3412e85ab004a 0x9614483bb003e 0x218401f82a3044d)) (q (w 0x6840ea83531172 0x28c2ee857b0aae 0x125c00b8a030132 0xc74125825d0122) (w 0x1da013c473034a 0x9c32b88f113fa 0x15431b818511ea 0x6c3258651063a))) (q (q (w 0x18fc3278541025e 0x7c00680250ca6 0xfe013801a804b 0x182c1c280bd0d25) (w 0x1ecc47b88d911d2 0x233419a87190ce2 0x6c380824b00ca 0x5427f859108f6)) (q (w 0xed400684f50a6a 0x1de424b80250ece 0x193c14487730776 0x6c01387588083) (w 0x1de402084fd08f6 0x1b8414483bb0ee6 0x7c006864f0eea 0xa618e80288083)))) (q (q (q (w 0x20c0d081d50f95 0x17742cd8557020a 0x9740488619002e 0x13d40d2824b092e) (w 0x1d5c3ae83b7002f 0x6c125818b0052 0x342a084fd08da 0x26f434740438236)) (q (w 0x5414d86e7060e 0x280433685370a1a 0x164c2ec845309c6 0x21ac2a986b30b16) (w 0x69401487570086 0x46c25d8007092e 0x6c12584fd08da 0xa60c5800d0a82))) (q (q (w 0xa436e83cf0dbd 0x9c32540298236 0x6c01486530c7e 0x104012800d0236) (w 0x10ac2b64029803e 0x18dc4dd818500ee 0x176400a802b05aa 0x154c2c585930a6e)) (q (w 0xcbc1db886b0d66 0x192c23d89e51322 0x69401380170496 0x194c326801b08e2) (w 0x125c01482890f8a 0xba4006825d0976 0x7c0208541004a 0x13c14480688053)))))))) (q (q (q (q (q (q (q (w 0x10c481809c8087 0x1040128029009e 0x214c23d81fa8053 0x30c01480250ed2) (w 0x97414684fc804b 0xa629e8477001a 0xa2020c5050029 0x10e012864f003e)) (q (w 0x194402181db0cad 0x7c31f86450cb2 0x11342dc4043804a 0x28040f989ed0b1a) (w 0x135433482af0142 0x111c203860e809b 0x27e4125804d0882 0xed40fb892d0ac6))) (q (q (w 0x13fc0ba800d09e6 0x1c02026c6d70e56 0x15fc05a86cf12aa 0xab42de8321063e) (w 0x11c41b588cd002e 0x13fc279825d0122 0x3423d83b5002a 0x1b5c396801b0e56)) (q (w 0x1caa00bc7310e4e 0x1cc400b8725007e 0x34393804d0a7a 0x176c00a86d70e5a) (w 0xb2439486890186 0x5415f82c5058e 0xd944a3403f801a 0x104c40d84410a5a)))) (q (q (q (w 0x14a4222404d82ea 0x1c9c1cd81f680ab 0x1acc2df40578816 0x27e419580a1077e) (w 0x7dc23d892d0016 0x30c3348497076a 0x2e402b844709aa 0xfcc205872709ea)) (q (w 0x11c4006894700aa 0x141439885330e56 0x12d42ac400b8dae 0x125c44a81fc80af) (w 0x24b406189f901e6 0x10cc39381f708f6 0x2c47085cf0816 0x1cac238804d0d12))) (q (q (w 0x14140b686d70e62 0x30a026c53300ae 0x1a0c34b8057939e 0x6c29584130d2a) (w 0x14cc282804d057a 0x6a026c2b9001a 0x14143bc877300ae 0x13402bc7290dc2)) (q (w 0x7c0128043007e 0x7c0128056807f 0xce019854c809b 0x7c370803f0036) (w 0x94394800d09e6 0x1ca4010804d002a 0x6d43e54021804a 0x8601080c2809b))))) (q (q (q (q (w 0x52c0c4891d05d5 0xa9c279803280af 0x16c41f082908067 0x1d8202fc37304f6) (w 0x1db411988970b9a 0x18e3c184df09ea 0x244c318806d005d 0x19e43b6815f079e)) (q (w 0x27343a185c105ea 0x7c061825d00aa 0x842828533001a 0x1db2017c0ab0086) (w 0x19620584131226 0xea43b683cf0ec1 0xbac3a1891d05ea 0x111402a802f139a))) (q (q (w 0x18c13180ab00ca 0x1e9c2ec85a100ae 0x153c2c2858b1002 0x92c12e8783034a) (w 0x542828533054e 0x3401f80c30066 0x172017c0430042 0xa9c01786e908ee)) (q (w 0x7c061800d0496 0xf601e83c4805f 0x1b8a017c02f0035 0x30c00d82a712b2) (w 0x94c165838c80af 0x155c3d9811110b6 0x15c30385fb0b36 0x92c15384bd0066)))) (q (q (q (w 0x24427984ff0036 0x30c017800d04ba 0x26aa02bc01f007e 0x278422085b3017e) (w 0x25c20581030d7e 0x155c05d82550dbe 0x181c4f882290296 0x24447d813d10ee)) (q (w 0x1b94153824b04ba 0xb4126405d892e 0x98c12982550452 0x155c176822d10b2) (w 0x97404885a70b36 0x140c2b382a70496 0x1b8c24b805d09ba 0x34299801b0dca))) (q (q (w 0x98c0468352805b 0x24426e850310b2 0x142c02ec24b04ba 0x68412982550346) (w 0x1dfc3d388010f56 0x1a7c1b5859f0b42 0x6c12582a7005a 0x30c0178057002a)) (q (w 0x8400f803f001a 0x118c004402d8086 0x23842e0844500aa 0x155c0f982af0cd2) (w 0x11c40d284530bba 0x1cc401e872b092e 0x14cc282840b0206 0x13cc27a80150e4e)))))) (q (q (q (q (q (w 0xbe006824b09be 0x13541c980270e49 0x1cb436b8441088a 0x1a2202ac8e10cd2) (w 0x103c20284130016 0x14cc00688e100aa 0x341258a010017 0xb424b80430042)) (q (w 0x5a02ac01f004a 0x9c392847b12d2 0xa8425d872d001a 0xb2c25486d706d6) (w 0x15400a878f0a2e 0xb436b802f007e 0x940218021003e 0x7140f4865c802f))) (q (q (w 0x75402640278076 0x279c42c886b0342 0x974048859b0aae 0x110201dc1a50496) (w 0x13633488e109aa 0x2ac1e283bd0e4d 0x7cc2c287a704c6 0x147c1f9804d055e)) (q (w 0x12a4258803b0c22 0x14f42828015004e 0x5c39884771206 0x92c396803f04ba) (w 0xb436b802f001a 0x940218021003e 0x5e012802d0e56 0x69422982af13dd)))) (q (q (q (w 0x1cac24b84710016 0x13fc00a85050e62 0x34125801709c6 0xb436b80430042) (w 0x1ccc00d801f004a 0xf34005c025005a 0x3412e85aa802f 0x9602c803c8043)) (q (w 0x97404085ab0095 0x9e005801f001a 0xea016c0350029 0x13cc44b81a5048a) (w 0xb2430888571006 0x3e2017c7a907f2 0x31c0a181f1024a 0x8040f48173008a))) (q (q (w 0x12643908223005e 0x26fc00d85b5026e 0x9742d5800b09fa 0xeec003801f001a) (w 0xc12017c5110512 0xdac14d82af0fe2 0x1a5c341801b006b 0x6c12588328077)) (q (w 0xc1407c829b012e 0x3401d8173018e 0x13fc14483bb003e 0x92c43588028077) (w 0x13cc3ce86110aae 0x9404b83f30036 0x5cc063801d01f2 0x9742d582b90402))))) (q (q (q (q (w 0x3414483bb003e 0x4340a1403d8016 0x26dc11d807d05f2 0x89424b890d1146) (w 0xb5c07e8173003a 0xf401d8201018e 0x1c00f825d0b56 0x2c00682890776)) (q (w 0x6a00ec02f08da 0x217413086e90062 0xb24308860d0f56 0x7c00e87a907f2) (w 0x3427982890776 0x16ac00588570016 0x76006801f04ba 0x1322017c3d70015))) (q (q (w 0xb642c782251146 0xabc2f2866d02fa 0x6941b589290536 0x1c3ad86dd1112) (w 0x3f412e85ab005e 0x6c27e846d001a 0xeec00e80150a6a 0x1eec005801f0512)) (q (w 0x7c006825d0b56 0x9c08e80078016 0x1c00b8756803b 0x1da401180348063) (w 0x85c11083cd0dbe 0x14d400d810f002a 0xc423d84fd137e 0x2c00f800d009e)))) (q (q (q (w 0xbc14483bb000e 0x142003c027003a 0xbc325801f0042 0x1942003c00b000e) (w 0xcc00d401d83b6 0x11a010c015057e 0xafc019402382e2 0xbe20c897a804f)) (q (w 0xac2018c0170ed1 0xd600d824b034a 0xc400582bd02b2 0x34003801f0dbe) (w 0x13641bc84b28077 0x25ec01784af06ce 0x75c00a82250a62 0x7c36f80310066))) (q (q (w 0x92c23b803b0d22 0xbe00382a7001a 0x2c00682bf0059 0x6a016c477000e) (w 0x1db2017c02d005e 0x7c36f802f03b6 0x5e00b8031000e 0x1a0c00d89cf0d29)) (q (w 0xbe003801f0d2e 0xcc018c4970dc5 0x5427982bf028a 0x66c012803707e6) (w 0xa9c006801f05d2 0x198a012c017000e 0xba400f80a703a6 0x2c00381630296))))))) (q (q (q (q (q (q (w 0x186c4e7862c8077 0x7c06380250076 0x1c0058169002e 0x18fc4e78650804b) (w 0x1c00f801b004a 0x29c01b8020804b 0x1ba433c8631018e 0x5a401780250cae)) (q (w 0x7c006814b02c6 0x1c174819b0016 0x1ffc00a4021802e 0x1c006801b004e) (w 0x9600f86e9002e 0x21da013c7ff002d 0xafc27f80330062 0x941538027002a))) (q (q (w 0x1c006801f0036 0x195a010c021005e 0x7c010863f003a 0x1740d5401d800e) (w 0x24425f85e10a16 0x21cc158801904ba 0x20042cf87a70496 0xbbc2d087ab12ae)) (q (w 0x21cc04680b7054e 0x56412582a7057a 0x6430486048033 0xa9c17785a10f56) (w 0x56400682bd0036 0x660058007003a 0x6437480350f05 0x7c00e82bd02b2)))) (q (q (q (w 0x66003800b001a 0xd3c0a080a51281 0x1bc1e28023010e 0x31c3f280a7074a) (w 0x186c331897d0ad6 0xcc0d8863f0d06 0x5c174819b119e 0x5640a5809308ee)) (q (w 0xbb411282ef02d2 0xb400d82a70016 0x3400f80070032 0x862828018803b) (w 0x69c1b0820d00bd 0x20043f2879d0a2e 0x16844be856b0f66 0x1b9431f86830b3e))) (q (q (w 0x233c019801d0362 0x5427984ff0e72 0x6c12582a70042 0x3400f825d0122) (w 0x12ec00b80070016 0x5e00c802d08ee 0x7c00d80330dc5 0x640168007001a)) (q (w 0x1e00c8041002e 0x2e00387bb0015 0x7c12e85ab0239 0x1e0058007001a) (w 0xd12005c9191325 0x14ea00bc3351212 0x27241f5800f801e 0x4c007401987da))))) (q (q (q (q (w 0x4e0c181b6801f 0x4c47a89e1001d 0xf64003400f8306 0x1c00ec0e10027) (w 0x275c2658994803f 0x27944c8402188f6 0x3412e813710de 0x275c23d8467043a)) (q (w 0xc19480168047 0x13f401083b28007 0xdec23381d900c2 0xc4c889d7132a) (w 0x5e23d800d04ba 0x1f9c1e1841701b5 0x263c0028009003e 0x275c4ca837b002e))) (q (q (w 0x1c072800d04ba 0x72001c47b0006 0xe00380030662 0xd3a002c5210029) (w 0x16c282842101a2 0x262c0ae83c3033a 0x7c0d487e70662 0xc1a8834d08ae)) (q (w 0x6a40ec898a8013 0x24001801f002f 0x7600380e10013 0x1ca41e180490009) (w 0x25a401184fd0952 0x3400e8331002e 0xc1a6847b0036 0x9740e840038012)))) (q (q (q (w 0x4c0018007001a 0x160c880068007 0x1c00680390f45 0xc000801b054e) (w 0x14141e8876c8013 0x260038009002a 0xae415f896b0029 0xf440034017801a)) (q (w 0x1b425e8014803b 0x443488629002e 0x1e8c40085a1103a 0xa9c004801d013e) (w 0x1c006801b000a 0x9fa002c0030002 0x16d417281d9130a 0x2c4c785ab08ce))) (q (q (w 0x97400283310d96 0x16001847b001a 0x27c2388497028d 0xf443b486df110a) (w 0x1c00d801509fe 0xcf4027812f0002 0x2600180050612 0x12ec0c280190ad9)) (q (w 0x322005c33d009e 0x155c30381a508e2 0x3400d824b0412 0xc0008497000e) (w 0x45c19e8005009e 0xc24097800702b6 0x19ba000c003000a 0x24005800107a2)))))) (q (q (q (q (w 0x4bc4f28991065e 0x97400180050612 0x623d8007001a 0x141449a88891401) (w 0x44400a85330816 0x1e9c00083090e4a 0x6c12582090b0a 0x1d82001c007001a)) (q (w 0x394174893d0052 0x1600086dd000e 0x1d6c44b81a50055 0x1c94004c04f0976) (w 0x1d6400186dd000a 0x3a407383db0eae 0x162c2ec82af0002 0x155c30388010b42))) (q (q (w 0x92c00980c30412 0x16003800d0036 0xc39280090db9 0x162c2ec80010f7a) (w 0x155c303858d0aba 0x3400d824b0412 0x1fa43474003800e 0x1d6400180ab015e)) (q (w 0x30c00083db0eae 0x14003800d0026 0x146400c800e8007 0x1acc2ba852f0c4e) (w 0x225c444875b034a 0x150418484bb0dba 0x6c3ac866d009e 0xf6c0618001000e)))) (q (q (q (w 0x16003801b013e 0x26000814f000d 0x11dc029824b00cd 0x400d8007001a) (w 0x12f41ed87608017 0x14c15f82a7013e 0x4003800d0016 0x2e002801b0186)) (q (w 0x52c02982a710a1 0x6429584410572 0x14cc20581af0a0a 0x6c125800b002a) (w 0x240008007001a 0x1a002c0c3000a 0x43ac800787b6 0xe0018013000a))) (w 0x400180070ead 0x3a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h44 h46 h64 h115 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1557927 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1106 85),Z2401,Z3876⟩,⟨Z396,(R u124 Z1429 124),(R u124 Z2690 124),Z3962⟩,⟨Z618,Z1649,(R u57 Z3111 57),(R Z4045 u90 90)⟩,⟨Z817,(R u101 Z1996 101),Z3524,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2432,Z3903⟩,⟨(R u42 Z478 42),Z1507,Z2771,(R Z3983 u90 90)⟩,⟨Z699,(R u42 Z1732 42),Z3245,Z4065⟩,⟨Z894,Z2051,Z3615,Z894⟩⟩,⟨⟨Z158,Z1228,(R Z2484 u108 108),(R Z3923 u90 90)⟩,⟨Z542,Z1562,(R Z2880 u64 64),(R Z4002 u114 114)⟩,⟨Z765,(R Z1865 u108 108),(R u124 Z3309 124),Z4086⟩,⟨(R u115 Z980 115),Z2214,Z3719,(R u115 Z980 115)⟩⟩,⟨⟨Z186,(R Z1363 u28 28),(R u115 Z2639 115),Z3942⟩,⟨Z563,Z1600,(R u57 Z2922 57),Z4025⟩,⟨Z792,Z1905,Z3447,Z4110⟩,⟨Z1039,(R u37 Z2291 37),Z3820,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),Z2413,Z3880⟩,⟨Z404,(R u124 Z1439 124),(R u37 (R u21 Z2710 21) 37),Z3966⟩,⟨Z648,Z1657,(R (R Z3180 u58 58) u64 64),Z4050⟩,⟨Z821,Z2011,Z3566,Z4154⟩⟩,⟨⟨(R u65 Z71 65),Z1191,(R (R Z2459 u46 46) u64 64),Z3908⟩,⟨(R (R Z510 u90 90) u106 106),Z1515,Z2806,Z3987⟩,⟨Z719,(R (R Z1763 u106 106) u114 114),(R (R Z3259 u123 123) u125 125),Z4070⟩,⟨Z903,Z2055,Z3620,Z903⟩⟩,⟨⟨Z173,Z1232,Z2542,Z3927⟩,⟨Z546,Z1572,(R Z2885 u64 64),Z4010⟩,⟨Z775,(R Z1870 u108 108),Z3321,Z4094⟩,⟨Z990,(R (R Z2221 u108 108) u123 123),Z3758,Z990⟩⟩,⟨⟨Z192,Z1367,(R (R u115 Z2645 115) u123 123),Z3946⟩,⟨(R u44 Z583 44),Z1606,(R u57 Z2926 57),Z4030⟩,⟨Z797,(R u101 Z1936 101),Z3467,(R Z4125 u114 114)⟩,⟨(R u85 Z1060 85),(R (R Z2325 u105 105) u125 125),Z3830,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),Z2417,Z3886⟩,⟨(R u65 Z437 65),Z1470,(R u101 (R u85 Z2736 85) 101),Z3971⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),Z3211,Z4055⟩,⟨Z830,Z2031,Z3572,Z4160⟩⟩,⟨⟨(R u65 Z116 65),Z1200,Z2469,Z3914⟩,⟨Z522,Z1529,(R u115 Z2838 115),Z3992⟩,⟨Z724,(R u115 Z1799 115),(R u124 Z3295 124),Z4075⟩,⟨Z936,Z2060,Z3663,Z936⟩⟩,⟨⟨Z177,(R u57 Z1251 57),(R Z2562 u58 58),(R Z3932 u114 114)⟩,⟨Z551,Z1584,Z2905,Z4016⟩,⟨Z782,(R u101 Z1891 101),Z3331,(R Z4100 u126 126)⟩,⟨(R Z1014 u28 28),(R u44 (R u42 Z2227 42) 44),Z3764,(R Z1014 u28 28)⟩⟩,⟨⟨Z291,(R (R Z1389 u89 89) u123 123),Z2660,Z3952⟩,⟨Z605,(R Z1630 u64 64),(R u57 Z3011 57),(R Z4035 u90 90)⟩,⟨Z808,Z1957,Z3505,Z4132⟩,⟨(R u85 Z1066 85),(R (R Z2380 u106 106) u126 126),Z3837,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2424,Z3899⟩,⟨(R u42 Z469 42),(R (R Z1496 u89 89) u125 125),Z2765,(R Z3979 u126 126)⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R Z3234 u64 64),Z4060⟩,⟨(R u21 (R u1 Z849 1) 21),Z2046,Z3578,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1217,Z2476,Z3919⟩,⟨Z531,Z1553,Z2856,Z3998⟩,⟨Z753,(R u115 Z1811 115),Z3299,Z4080⟩,⟨(R u115 Z969 115),(R (R (R u42 Z2142 42) u46 46) u58 58),Z3713,(R u115 Z969 115)⟩⟩,⟨⟨Z182,(R Z1313 u58 58),(R Z2567 u58 58),(R Z3938 u126 126)⟩,⟨Z558,Z1588,Z2910,Z4020⟩,⟨Z787,(R u101 Z1896 101),Z3341,Z4105⟩,⟨Z1023,(R u44 (R u42 Z2236 42) 44),Z3780,Z1023⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1393 u89 89) u123 123),(R u115 Z2679 115),Z3957⟩,⟨(R Z614 u108 108),Z1640,(R u124 (R u122 Z3093 122) 124),(R Z4040 u90 90)⟩,⟨Z813,(R u101 Z1986 101),Z3512,Z4137⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2392,Z3868,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2409,Z3877⟩,⟨Z401,(R u124 Z1430 124),(R u124 Z2691 124),Z3963⟩,⟨Z619,Z1652,(R u57 Z3112 57),(R Z4046 u90 90)⟩,⟨Z818,(R u101 Z1998 101),Z3525,(R Z4144 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1171 85),Z2434,Z3904⟩,⟨(R u42 Z479 42),Z1511,Z2776,(R Z3984 u90 90)⟩,⟨Z701,Z1751,Z3246,Z4066⟩,⟨Z897,Z2052,Z3616,Z897⟩⟩,⟨⟨Z160,Z1229,Z2485,Z3924⟩,⟨Z543,Z1563,(R Z2881 u64 64),Z4007⟩,⟨Z771,(R Z1866 u108 108),(R Z3314 u126 126),(R Z4087 u114 114)⟩,⟨(R u115 Z982 115),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3722,(R u115 Z982 115)⟩⟩,⟨⟨Z187,(R Z1364 u28 28),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3943⟩,⟨Z564,Z1601,(R u57 Z2923 57),(R Z4026 u114 114)⟩,⟨Z793,(R u101 Z1932 101),Z3454,(R Z4112 u126 126)⟩,⟨Z1040,(R u101 Z2304 101),Z3825,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),Z2414,Z3881⟩,⟨Z405,(R u124 Z1440 124),(R u37 (R u21 Z2716 21) 37),Z3967⟩,⟨Z651,Z1658,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4051⟩,⟨Z822,Z2028,Z3568,Z4155⟩⟩,⟨⟨Z87,Z1195,Z2463,Z3909⟩,⟨Z512,Z1516,Z2815,Z3988⟩,⟨Z720,Z1765,(R (R Z3260 u123 123) u125 125),(R Z4071 u114 114)⟩,⟨Z906,Z2056,Z3653,Z906⟩⟩,⟨⟨Z174,(R u57 Z1239 57),Z2545,Z3928⟩,⟨Z547,Z1580,Z2893,(R Z4013 u126 126)⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z3322,Z4095⟩,⟨(R Z1010 u28 28),(R (R Z2222 u105 105) u123 123),Z3759,(R Z1010 u28 28)⟩⟩,⟨⟨Z193,Z1372,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3947⟩,⟨(R Z586 u28 28),(R Z1627 u28 28),(R u57 Z2927 57),(R Z4032 u126 126)⟩,⟨Z804,(R u101 Z1938 101),Z3488,Z4128⟩,⟨(R u85 Z1062 85),Z2359,Z3832,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),Z2418,Z3895⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R u101 (R u85 Z2742 85) 101),Z3972⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1677 1) 37),Z3231,Z4056⟩,⟨(R u21 (R u1 Z836 1) 21),Z2042,Z3574,Z4161⟩⟩,⟨⟨(R u65 Z117 65),Z1201,Z2470,(R Z3916 u126 126)⟩,⟨Z524,Z1540,(R u115 Z2839 115),Z3993⟩,⟨Z747,Z1800,(R u124 Z3296 124),(R Z4077 u126 126)⟩,⟨Z941,Z2061,Z3668,Z941⟩⟩,⟨⟨Z178,(R (R Z1310 u28 28) u58 58),(R Z2563 u58 58),Z3934⟩,⟨Z554,Z1585,Z2906,(R Z4017 u90 90)⟩,⟨Z783,(R u101 Z1892 101),Z3333,Z4101⟩,⟨(R Z1015 u28 28),(R u44 Z2228 44),Z3775,(R Z1015 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1390 u89 89) u123 123),Z2663,(R Z3953 u114 114)⟩,⟨Z608,(R (R Z1631 u28 28) u64 64),(R u57 Z3012 57),(R Z4036 u90 90)⟩,⟨Z809,(R u37 Z1972 37),Z3508,(R Z4133 u114 114)⟩,⟨(R u85 Z1068 85),Z2382,Z3840,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2425,Z3900⟩,⟨Z471,Z1500,Z2766,Z3980⟩,⟨(R Z694 u46 46),Z1712,(R Z3235 u64 64),Z4061⟩,⟨(R u85 (R u65 Z862 65) 85),Z2048,Z3579,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1222,Z2481,Z3920⟩,⟨Z532,Z1558,Z2859,Z3999⟩,⟨Z757,Z1813,Z3300,Z4083⟩,⟨Z970,Z2170,Z3715,Z970⟩⟩,⟨⟨Z183,(R (R Z1314 u28 28) u58 58),(R u115 Z2626 115),Z3939⟩,⟨Z559,Z1589,Z2911,Z4021⟩,⟨Z788,(R u101 Z1898 101),Z3434,(R Z4106 u114 114)⟩,⟨Z1032,(R u44 (R u42 Z2238 42) 44),Z3782,Z1032⟩⟩,⟨⟨(R Z352 u69 69),Z1426,(R u124 (R u115 Z2681 115) 124),(R Z3959 u126 126)⟩,⟨(R Z615 u108 108),Z1641,(R u124 Z3096 124),(R Z4041 u90 90)⟩,⟨Z814,(R u101 Z1987 101),Z3515,(R Z4139 u126 126)⟩,⟨(R u21 Z1079 21),Z2394,Z3873,(R u21 Z1079 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1112 85),Z2411,Z3878⟩,⟨Z402,Z1437,Z2692,(R Z3964 u90 90)⟩,⟨(R Z643 u5 5),Z1653,Z3167,(R (R Z4048 u90 90) u126 126)⟩,⟨Z819,(R u101 Z1999 101),Z3563,(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2435,Z3905⟩,⟨Z486,Z1512,(R Z2803 u126 126),Z3985⟩,⟨Z703,(R (R Z1759 u106 106) u114 114),Z3247,Z4067⟩,⟨Z898,Z2053,Z3617,Z898⟩⟩,⟨⟨Z161,Z1230,(R Z2486 u108 108),Z3925⟩,⟨Z544,Z1566,(R Z2883 u64 64),Z4008⟩,⟨Z772,(R Z1868 u108 108),Z3317,(R Z4088 u114 114)⟩,⟨Z983,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3724,Z983⟩⟩,⟨⟨Z188,(R Z1365 u28 28),(R (R u115 (R Z2642 u113 113) 115) u123 123),(R Z3944 u90 90)⟩,⟨Z565,Z1603,(R u57 Z2924 57),Z4028⟩,⟨Z794,(R u101 Z1933 101),Z3456,Z4113⟩,⟨Z1041,(R u101 Z2311 101),Z3827,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1142 21),Z2415,Z3882⟩,⟨(R u1 Z408 1),(R Z1441 u90 90),(R u37 (R u21 Z2719 21) 37),Z3968⟩,⟨Z656,Z1659,(R (R Z3183 u46 46) u58 58),Z4052⟩,⟨Z823,Z2029,Z3569,(R Z4158 u126 126)⟩⟩,⟨⟨(R u1 Z102 1),Z1197,Z2464,(R Z3910 u114 114)⟩,⟨Z515,Z1518,(R Z2829 u51 51),Z3990⟩,⟨Z721,Z1796,(R Z3262 u123 123),Z4073⟩,⟨Z921,Z2057,Z3654,Z921⟩⟩,⟨⟨Z175,(R u57 Z1242 57),Z2547,Z3930⟩,⟨Z548,Z1582,Z2894,(R Z4014 u126 126)⟩,⟨Z778,(R u101 Z1889 101),Z3325,Z4096⟩,⟨(R Z1011 u28 28),(R u44 (R u42 Z2224 42) 44),Z3762,(R Z1011 u28 28)⟩⟩,⟨⟨Z284,Z1373,Z2647,Z3949⟩,⟨Z597,(R (R Z1628 u28 28) u64 64),(R u57 Z2928 57),Z4033⟩,⟨Z806,(R u101 Z1939 101),Z3495,Z4129⟩,⟨(R u85 Z1064 85),Z2370,Z3833,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1158 85),Z2420,Z3896⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1481 85),Z2753,(R Z3973 u114 114)⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1678 1) 37),(R Z3232 u64 64),(R Z4057 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2043,Z3575,(R Z4163 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),Z1202,Z2471,Z3917⟩,⟨Z528,(R (R Z1548 u90 90) u126 126),(R u115 Z2849 115),Z3994⟩,⟨Z749,(R u115 Z1801 115),(R u124 Z3297 124),Z4078⟩,⟨Z944,(R u57 (R u42 Z2067 42) 57),Z3710,Z944⟩⟩,⟨⟨Z180,(R (R Z1311 u28 28) u58 58),(R Z2565 u58 58),Z3935⟩,⟨Z556,Z1586,Z2907,Z4018⟩,⟨Z785,(R u101 Z1894 101),Z3337,Z4102⟩,⟨Z1020,(R u44 Z2230 44),Z3776,Z1020⟩⟩,⟨⟨Z331,(R (R Z1391 u89 89) u123 123),Z2666,Z3955⟩,⟨Z612,(R (R Z1632 u28 28) u64 64),(R u57 Z3015 57),(R Z4037 u90 90)⟩,⟨Z810,(R u37 Z1974 37),Z3509,Z4135⟩,⟨(R u85 Z1069 85),Z2388,Z3841,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2426,(R Z3901 u90 90)⟩,⟨(R u42 Z472 42),Z1501,Z2767,Z3981⟩,⟨(R Z697 u46 46),(R u42 Z1726 42),(R Z3236 u64 64),(R Z4063 u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2049,Z3589,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z141,Z1223,(R Z2482 u108 108),Z3921⟩,⟨Z539,Z1559,Z2863,Z4000⟩,⟨Z762,Z1818,(R u124 Z3307 124),Z4084⟩,⟨(R u115 Z971 115),(R u44 Z2177 44),Z3716,(R u115 Z971 115)⟩⟩,⟨⟨Z184,Z1341,(R u115 Z2627 115),Z3940⟩,⟨Z560,Z1596,(R u57 Z2919 57),Z4022⟩,⟨Z789,(R u101 Z1901 101),Z3437,Z4108⟩,⟨Z1036,(R u44 Z2241 44),Z3783,Z1036⟩⟩,⟨⟨Z385,(R u124 Z1427 124),(R u124 (R u115 Z2682 115) 124),Z3960⟩,⟨(R Z616 u108 108),Z1642,(R u124 (R (R Z3103 u108 108) u123 123) 124),(R (R Z4042 u90 90) u114 114)⟩,⟨Z815,(R u101 Z1988 101),Z3519,Z4140⟩,⟨(R u85 Z1103 85),Z2398,Z3874,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),Z2412,Z3879⟩,⟨Z403,(R u124 Z1438 124),(R u124 Z2693 124),Z3965⟩,⟨Z645,Z1655,(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z4049 u90 90)⟩,⟨Z820,(R u101 Z2000 101),Z3564,(R Z4147 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1189,(R u44 Z2440 44),Z3906⟩,⟨Z496,Z1513,(R (R Z2804 u114 114) u126 126),Z3986⟩,⟨Z718,(R (R Z1762 u106 106) u114 114),(R (R Z3258 u123 123) u125 125),Z4069⟩,⟨Z901,Z2054,Z3619,Z901⟩⟩,⟨⟨Z172,Z1231,(R Z2487 u108 108),Z3926⟩,⟨Z545,Z1571,(R Z2884 u64 64),Z4009⟩,⟨Z773,(R Z1869 u108 108),Z3318,Z4092⟩,⟨Z989,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3756,Z989⟩⟩,⟨⟨Z190,(R Z1366 u28 28),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3945⟩,⟨(R u44 Z574 44),Z1605,(R u57 Z2925 57),Z4029⟩,⟨Z796,(R u101 Z1934 101),Z3458,Z4124⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2317 101),Z3829,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1145 21),Z2416,Z3883⟩,⟨(R u65 Z434 65),Z1447,(R u37 (R u21 Z2720 21) 37),Z3969⟩,⟨Z657,(R u37 (R u1 Z1666 1) 37),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4053⟩,⟨Z824,Z2030,Z3570,(R Z4159 u126 126)⟩⟩,⟨⟨(R u65 Z115 65),Z1199,Z2465,Z3913⟩,⟨Z518,Z1519,(R u115 Z2837 115),Z3991⟩,⟨Z723,(R u115 Z1797 115),(R (R Z3263 u123 123) u125 125),Z4074⟩,⟨(R (R Z934 u90 90) u114 114),Z2058,Z3660,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨Z176,(R u57 Z1248 57),Z2551,Z3931⟩,⟨Z550,Z1583,Z2895,Z4015⟩,⟨Z780,(R u101 Z1890 101),Z3328,(R Z4099 u126 126)⟩,⟨(R Z1013 u28 28),(R u44 (R u42 Z2225 42) 44),Z3763,(R Z1013 u28 28)⟩⟩,⟨⟨Z288,Z1375,Z2659,Z3951⟩,⟨Z599,(R (R Z1629 u28 28) u64 64),(R (R u57 Z2929 57) u58 58),(R Z4034 u90 90)⟩,⟨Z807,(R u101 Z1941 101),Z3500,(R Z4131 u126 126)⟩,⟨(R u85 Z1065 85),(R (R Z2376 u106 106) u126 126),Z3835,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),Z2421,Z3898⟩,⟨Z459,(R u85 Z1487 85),Z2764,Z3977⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1692 65) 101),(R Z3233 u64 64),Z4059⟩,⟨(R u21 (R u1 Z847 1) 21),Z2045,Z3577,Z4164⟩⟩,⟨⟨(R u65 Z128 65),Z1216,Z2475,Z3918⟩,⟨Z529,(R (R Z1551 u90 90) u126 126),(R u115 Z2850 115),Z3997⟩,⟨Z751,(R u115 Z1808 115),Z3298,Z4079⟩,⟨(R Z959 u51 51),(R u44 (R u42 Z2132 42) 44),Z3712,(R Z959 u51 51)⟩⟩,⟨⟨Z181,(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),Z3936⟩,⟨Z557,Z1587,Z2908,Z4019⟩,⟨Z786,(R u101 Z1895 101),Z3339,Z4104⟩,⟨Z1022,(R u44 (R u42 Z2234 42) 44),Z3778,Z1022⟩⟩,⟨⟨Z343,(R Z1392 u123 123),(R u124 (R u115 Z2678 115) 124),Z3956⟩,⟨(R Z613 u108 108),Z1637,(R u124 (R u122 Z3091 122) 124),(R Z4038 u90 90)⟩,⟨Z812,(R u101 Z1985 101),Z3510,Z4136⟩,⟨(R u85 Z1073 85),Z2389,Z3861,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2427,Z3902⟩,⟨(R u42 Z475 42),Z1504,Z2768,Z3982⟩,⟨Z698,(R u42 Z1729 42),Z3237,Z4064⟩,⟨Z883,Z2050,Z3614,Z883⟩⟩,⟨⟨Z151,Z1225,(R Z2483 u108 108),Z3922⟩,⟨Z541,Z1560,Z2875,(R Z4001 u114 114)⟩,⟨Z763,Z1841,(R u124 Z3308 124),Z4085⟩,⟨(R u115 Z972 115),Z2196,Z3718,(R u115 Z972 115)⟩⟩,⟨⟨Z185,(R Z1362 u28 28),(R u115 Z2630 115),Z3941⟩,⟨Z562,Z1598,(R u57 Z2920 57),Z4024⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),Z3439,Z4109⟩,⟨Z1037,Z2276,Z3816,Z1037⟩⟩,⟨⟨Z386,Z1428,(R u115 Z2683 115),Z3961⟩,⟨(R Z617 u108 108),Z1643,(R u57 Z3106 57),(R Z4044 u90 90)⟩,⟨Z816,(R u101 Z1995 101),Z3521,(R Z4142 u114 114)⟩,⟨(R u85 Z1105 85),Z2399,Z3875,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
