import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2613595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 109963242962996) (lf 53330676293663) (lf 53330676293663)) (lf 106115557073053) (lf 136903762043033)) (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 46734143692805) (lf 1859683)) (node (node (lf 46731190509573) (lf 3195235) (lf 46731190509573) (lf 46731190509573)) (lf 16040452263) (lf 1794255) (lf 15906480301)) (node (node (lf 84628054252200188107194376) (lf 86871887822876) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855784546461073558) (lf 14295916691) (lf 136905708339416))) (node (node (node (lf 4630585349) (lf 3293467) (lf 4630585349) (lf 4630585349)) (node (lf 88521357631633) (lf 12214599734) (lf 88521357631633) (lf 88521357631633)) (lf 11732417495893935570990) (lf 14967087323)) (node (node (lf 918828892453732493) (lf 3547567) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1044931881915957384) (lf 136354877866086) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 56630687899719) (lf 56631493189671)) (node (node (lf 99516339626117) (lf 3359091) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783081) (lf 14027432077) (lf 111225344864161882050265136)) (node (node (lf 10404369013426501156891) (lf 136349911810076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953542185) (lf 119311307415701) (lf 8389615709))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 10773096719422698307588) (lf 12885819456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12819292335) (lf 68725718556701)) (node (node (lf 82209907429036952849072136) (lf 3195211) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702989) (lf 7896134315035445444742) (lf 62129454243913)) (node (node (lf 47830836371475) (lf 3342721) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 14966989007) (lf 2056419)) (node (node (lf 85837127537679366701088780) (lf 11274616867) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8254873627) (lf 9076798002144061571270) (lf 137455464071358))) (node (node (node (lf 40134925950983) (lf 3522861) (lf 40134925950983) (lf 40134925950983)) (node (lf 56627600613383) (lf 16913031292) (lf 56627600613383) (lf 56627600613383)) (lf 106115624304816) (lf 53332690001951)) (node (node (lf 14161191059) (lf 3178845) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 7969930299079227113608) (lf 16712016041)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 103366241173652) (lf 62127843385361) (lf 8121147447)) (node (node (lf 88521357615255) (lf 11274838056) (lf 88521357615255) (lf 88521357615255)) (lf 35738221977629) (lf 66526426882073) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732817) (lf 126455917625396) (lf 35736342732817) (lf 35736342732817)) (lf 139100905971885) (lf 136903761928345)) (node (node (lf 110512261243017) (lf 3244349) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 15772336214) (lf 57727112241161) (lf 57727112241161)) (lf 13758963909) (lf 15906709701)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 119307817394327) (lf 100066027552796) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220062870) (lf 8043744303020015894674) (lf 16712007896))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910161) (lf 12214730806) (lf 106113677910161) (lf 106113677910161)) (lf 106115691405471) (lf 16846119067)) (node (node (lf 87420906365063) (lf 3342661) (lf 87420906365063) (lf 87420906365063)) (node (lf 876589) (lf 16643981419) (lf 876589) (lf 876589)) (lf 56630687883271) (lf 108203214755541699262988326)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 14832738445) (lf 958515)) (node (node (lf 120407060603027) (lf 98966650126366) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 990909030104334484) (lf 114852565098911132447113276))) (node (node (node (lf 10134560903) (lf 3375401) (lf 10134560903) (lf 10134560903)) (node (lf 99517145063557) (lf 13423370312) (lf 99517145063557) (lf 99517145063557)) (lf 1581121) (lf 139103053766813)) (node (node (lf 7674638247921714299016) (lf 3342667) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009357) (lf 44535120453701) (lf 57731273269289)) (node (node (lf 47832446984199) (lf 9663963152) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 13893165199) (lf 1859763)) (node (node (lf 103914654638229) (lf 13422362659) (lf 103914654638229) (lf 103914654638229)) (lf 16845873339) (lf 9076798002144061472918) (lf 8389599345))) (node (node (node (lf 40133852274697) (lf 3227955) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059377319) (lf 126457259802696) (lf 100617059377319) (lf 100617059377319)) (lf 106115489988768) (lf 12913148743045081579550)) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 8560262142083443753096) (lf 893035)) (node (node (lf 6715326495144419672198) (lf 10201096216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 114912791199944) (lf 2040055)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714830349899919687724) (lf 66526426865737) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 53328528744465) (lf 136351522422836) (lf 53328528744465) (lf 53328528744465)) (lf 9298023808194401632412) (lf 1117012018962432152)) (node (node (lf 42333143965709) (lf 3211583) (lf 42333143965709) (lf 42333143965709)) (node (lf 89464347790445215167578120) (lf 15435874400) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13490495621) (lf 129757943185604)) (node (node (lf 117108525670547) (lf 3539303) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 5436448781) (lf 13503516619794991923246)) (node (node (lf 7969714099905612644488) (lf 109961632350236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 102762089264516544363790356) (lf 8255135803))) (node (node (node (lf 11074117765) (lf 3244321) (lf 11074117765) (lf 11074117765)) (node (lf 725166411895472272) (lf 13087801408) (lf 725166411895472272) (lf 725166411895472272)) (lf 12953575607) (lf 68725718605909)) (node (node (lf 26939175854089) (lf 3293511) (lf 26939175854089) (lf 26939175854089)) (node (lf 1433773) (lf 16643981424) (lf 1433773) (lf 1433773)) (lf 113812943986823) (lf 128108608413863)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 5436465223) (lf 811091)) (node (node (lf 981886983818403986) (lf 109961766567966) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279021593) (lf 103367511432038939215151174) (lf 139105000063164))) (node (node (node (lf 11208351879) (lf 3522857) (lf 11208351879) (lf 11208351879)) (node (lf 12148121765) (lf 786499) (lf 12148121765) (lf 12148121765)) (lf 4362575921) (lf 139103053652125)) (node (node (lf 3422724115) (lf 3473749) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 57729259970569) (lf 66527500509225)) (node (node (lf 100615582834835) (lf 117657408552976) (lf 100615582834835) (lf 100615582834835)) (lf 93089501971846011145191444) (lf 53331750412361) (lf 8121131093)) (node (node (lf 8117414157133615890572) (lf 15435874339) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16845856923) (lf 48934106603593) (lf 8389533761))) (node (node (node (lf 84122371432583) (lf 3391797) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (lf 680003) (lf 14967038111)) (node (node (lf 46730922074131) (lf 3342687) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 745551) (lf 1941739)) (node (node (lf 1253401) (lf 117657945423896) (lf 1253401) (lf 1253401)) (lf 93694038668630720082395158) (lf 1728595) (lf 2023655)) (node (node (lf 18144022470681) (lf 15771959336) (lf 18144022470681) (lf 18144022470681)) (lf 106115557187741) (lf 53332287234073) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919820312) (lf 13087719478) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 35738356211759) (lf 6241869851)) (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 792726454291169416) (lf 16643981408) (lf 792726454291169416) (lf 792726454291169416)) (lf 7822338331541218279556) (lf 129757942939812)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 7315628109) (lf 16040714415)) (node (node (lf 972865490711117960) (lf 126454307012636) (lf 972865490711117960) (lf 972865490711117960)) (lf 66524816023607) (lf 121510330785941) (lf 16980598971))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 811043) (lf 12885688384) (lf 811043) (lf 811043)) (lf 105015911309471) (lf 53332555767837)) (node (node (lf 82208726765350394861289480) (lf 3457353) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 128655344124076) (lf 127008023109831) (lf 9076843046387410583718)) (node (node (lf 47830836387863) (lf 3342715) (lf 47830836387863) (lf 47830836387863)) (lf 3959840787) (lf 5302181903) (lf 2056439)) (node (node (lf 51129505521685) (lf 10604077086) (lf 51129505521685) (lf 51129505521685)) (lf 8254890043) (lf 103367511432038939215052822) (lf 16846282943))) (node (node (node (lf 13356032135) (lf 3260715) (lf 13356032135) (lf 13356032135)) (node (lf 30239724216359) (lf 1597552) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 1135028616360984732)) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 99135754527527676485861384) (lf 136904835915977)) (node (node (lf 118208171548823) (lf 138548129792016) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025196665124454420) (lf 62127843418185) (lf 7852433461)) (node (node (lf 34636696870935) (lf 16912449571) (lf 34636696870935) (lf 34636696870935)) (lf 33539064504349) (lf 66526963769431) (lf 8120967233))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005338427527) (lf 126458065109076) (lf 127005338427527) (lf 127005338427527)) (lf 1728707) (lf 53332690051105)) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 1679555) (lf 1941613)) (node (node (lf 84628054144109948558278664) (lf 15771828248) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407757334) (lf 6107619411) (lf 16577781943)) (node (node (lf 18144022437905) (lf 100067638165556) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 136903762043093) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 18143888220177) (lf 116560312827956) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472877) (lf 136903762026697)) (node (node (lf 110511187370117) (lf 3211577) (lf 110511187370117) (lf 110511187370117)) (node (lf 26940786663461) (lf 14362083414) (lf 26940786663461) (lf 26940786663461)) (lf 46734412128261) (lf 13060772241828601151522)) (node (node (lf 46732801187861) (lf 3228003) (lf 46732801187861) (lf 46732801187861)) (lf 12819226767) (lf 1925327) (lf 139104127393965)) (node (node (lf 88520954929301) (lf 10469269532) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220161190) (lf 14698602707) (lf 16712122600))) (node (node (node (lf 4630618117) (lf 3326235) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910173) (lf 126456051843126) (lf 106113677910173) (lf 106113677910173)) (lf 11732417495893935505438) (lf 16846135515)) (node (node (lf 918828892453707908) (lf 3178821) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1044931881915941000) (lf 138553901154406) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 47833655336967) (lf 61029808136231)) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783057) (lf 14832738501) (lf 974965)) (node (node (lf 10404369013426366930962) (lf 138548935098396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35737953542169) (lf 990910679573217476) (lf 8389615677))) (node (node (node (lf 2617434119) (lf 3260711) (lf 2617434119) (lf 2617434119)) (node (lf 10773132750418740527108) (lf 136352327729216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12819292319) (lf 105181121531399715726917660)) (node (node (lf 82209907429036952849055752) (lf 3244363) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094009381) (lf 8486430125394151096454) (lf 62129454243881)) (node (node (lf 47832446984211) (lf 83572547584016) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 16040730831) (lf 2056403)) (node (node (lf 85837127663781805736280084) (lf 12080021539) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 94905178124558541550665754) (lf 8191327264458147414166) (lf 137454927200446))) (node (node (node (lf 22541666164741) (lf 3522863) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 116561655005256) (lf 56628540203047) (lf 56628540203047)) (lf 106115624304800) (lf 52232909938719)) (node (node (lf 10403111059) (lf 3244381) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 99517749035156) (lf 62128917192721) (lf 7986798679)) (node (node (lf 122606352326807) (lf 13087604776) (lf 122606352326807) (lf 122606352326807)) (lf 33538661785629) (lf 53332287332425) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 12080472116) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971869) (lf 1117012018962530504)) (node (node (lf 7379454313395251101828) (lf 3277117) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 14362214486) (lf 26940786647049) (lf 26940786647049)) (lf 112713432342661) (lf 15906709669)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 1679437) (lf 62129856897071)) (node (node (lf 119307817394325) (lf 105563585773596) (lf 119307817394325) (lf 119307817394325)) (lf 9076653868811560468630) (lf 1744981) (lf 2056315))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893785) (lf 136351656640566) (lf 106113677893785) (lf 106113677893785)) (lf 12953575611) (lf 9224371956933029675162)) (node (node (lf 96217938927759) (lf 3162439) (lf 96217938927759) (lf 96217938927759)) (node (lf 483375) (lf 16644923512) (lf 483375) (lf 483375)) (lf 98531217785703672605851654) (lf 108203214782563847118569510)) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 15906480269) (lf 974931)) (node (node (lf 102815008776339) (lf 100066161770526) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 990910679573102740) (lf 139105067180221))) (node (node (node (lf 11208302727) (lf 3408169) (lf 11208302727) (lf 11208302727)) (node (lf 12148088997) (lf 14227767363) (lf 12148088997) (lf 12148088997)) (lf 4362592305) (lf 139103053717709)) (node (node (lf 7674638256168252850312) (lf 3211601) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 90673421238059478307602444) (lf 40136939708425) (lf 66528037642313)) (node (node (lf 84022336846697872777953286) (lf 92368640737296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 16040845519) (lf 1728691)) (node (node (lf 121506840682645) (lf 14227767331) (lf 121506840682645) (lf 121506840682645)) (lf 12819325083) (lf 9076798001593970114710) (lf 8389599329))) (node (node (node (lf 40134926016521) (lf 3277107) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218610196615) (lf 13422649416) (lf 96218610196615) (lf 96218610196615)) (lf 1597507) (lf 14967070935)) (node (node (lf 1220629) (lf 3211615) (lf 1220629) (lf 1220629)) (lf 3154436111) (lf 647245) (lf 909419)) (node (node (lf 7895918115861830975622) (lf 13087473688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772698647) (lf 114912791199888) (lf 16712130791)) (node (node (lf 8191210140627843104910) (lf 11275075624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 95509714830349899919687708) (lf 48933972287513) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 1597575) (lf 1597575)) (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 9298010295745849426076) (lf 1794139)) (node (node (lf 42333143932933) (lf 3244351) (lf 42333143932933) (lf 42333143932933)) (node (lf 89464347826474012186542088) (lf 876640) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14295867589) (lf 129757943185572)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 6241755205) (lf 16040911055)) (node (node (lf 972865490711134356) (lf 116558702215196) (lf 972865490711134356) (lf 972865490711134356)) (lf 66524279136309) (lf 102762974726248130400632852) (lf 13946297033705294348346))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 109964048269376) (lf 303139) (lf 303139)) (lf 106115691307167) (lf 51133398294557)) (node (node (lf 44531361898505) (lf 3342663) (lf 44531361898505) (lf 44531361898505)) (node (lf 1532077) (lf 16912449648) (lf 1532077) (lf 1532077)) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 6376005711) (lf 811059)) (node (node (lf 981886983952621714) (lf 116558836432926) (lf 981886983952621714) (lf 981886983952621714)) (lf 94298575369917379513745432) (lf 103366625961301253300994070) (lf 139104999932092))) (node (node (node (lf 13355835527) (lf 3162411) (lf 13355835527) (lf 13355835527)) (node (lf 12148056197) (lf 1597536) (lf 12148056197) (lf 12148056197)) (lf 4362477601) (lf 995415378645057692)) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 99135754527527676485877828) (lf 16712016103)) (node (node (lf 118207768879251) (lf 9664462864) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025198314593337380) (lf 62127843434569) (lf 8121131061)) (node (node (lf 1302559) (lf 1925155) (lf 1302559) (lf 1302559)) (lf 9224227824150620029082) (lf 66526426882133) (lf 8389402689))) (node (node (node (lf 92918464454791) (lf 3473717) (lf 92918464454791) (lf 92918464454791)) (node (lf 127004935774343) (lf 138551887888456) (lf 127004935774343) (lf 127004935774343)) (lf 811075) (lf 14966972575)) (node (node (lf 46731190509587) (lf 3375457) (lf 46731190509587) (lf 46731190509587)) (lf 7449468943) (lf 876635) (lf 1958123)) (node (node (lf 18143619768341) (lf 10201333784) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730989123407855654) (lf 5839167571) (lf 2023639)) (node (node (lf 18144022470673) (lf 11275206696) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472891) (lf 66526963769369) (lf 3482023)))) (node (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 109963377180726) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356211743) (lf 6376087635)) (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044931881915957412) (lf 16912449632) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1630279) (lf 1892455)) (node (node (lf 99516071190661) (lf 3457393) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446953) (lf 14027432133) (lf 1076488969238724782)) (node (node (lf 17044376608787) (lf 10469859356) (lf 17044376608787) (lf 17044376608787)) (lf 31339772715033) (lf 117112149942421) (lf 2056411))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 68725987057693)) (node (node (lf 82209907356971112272592904) (lf 3490121) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1417261) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 30238247673863) (lf 3391869) (lf 30238247673863) (lf 30238247673863)) (lf 92484965266054652776169490) (lf 7449862223) (lf 2023651)) (node (node (lf 51131384602653) (lf 10604118046) (lf 51131384602653) (lf 51131384602653)) (lf 4228341787) (lf 122610110881943) (lf 16040845503))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628003282983) (lf 16643981379) (lf 56628003282983) (lf 56628003282983)) (lf 106115691323553) (lf 1826911)) (node (node (lf 10134659219) (lf 3473751) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 128107132035271) (lf 136904835915945)) (node (node (lf 100615582834823) (lf 85772107743256) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025198314593222676) (lf 62128917192781) (lf 2023543)) (node (node (lf 52228882915351) (lf 98967321215016) (lf 52228882915351) (lf 52228882915351)) (lf 68723570860085) (lf 53332287348761) (lf 7584096321))) (node (node (node (lf 110512261111943) (lf 3408183) (lf 110512261111943) (lf 110512261111943)) (node (lf 127005875298439) (lf 15772319828) (lf 127005875298439) (lf 127005875298439)) (lf 1859779) (lf 6510338081)) (node (node (lf 29138736029701) (lf 3514795) (lf 29138736029701) (lf 29138736029701)) (lf 11879702671) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 84628054252200188107210772) (lf 10201464856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730988573316399126) (lf 5839151123) (lf 16577650871)) (node (node (lf 35736342749209) (lf 105565196386356) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 119311441764505) (lf 3178761))))) (node (node (node (node (node (lf 548869) (lf 3490065) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 117659824472116) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 119311307448473)) (node (node (lf 110511187435657) (lf 3522875) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 11953832472922519257092) (lf 1892579)) (node (node (lf 46732801122309) (lf 3309923) (lf 46732801122309) (lf 46732801122309)) (lf 16040583343) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 119307280507029) (lf 92369446043676) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220161174) (lf 14430134419) (lf 16712122584))) (node (node (node (lf 2483200005) (lf 3490077) (lf 2483200005) (lf 2483200005)) (node (lf 88521357598865) (lf 12214689846) (lf 88521357598865) (lf 88521357598865)) (lf 11732412989545260630046) (lf 14832853147)) (node (node (lf 9961593105863934074886) (lf 3260741) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 385069) (lf 917611) (lf 385069) (lf 385069)) (lf 56629748359175) (lf 108203214782563847118798918)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 15906480325) (lf 958563)) (node (node (lf 10404369013426501148690) (lf 10603487262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 31339638497305) (lf 990910679573217428) (lf 68727731888189))) (node (node (node (lf 4764917767) (lf 3309863) (lf 4764917767) (lf 4764917767)) (node (lf 99517413531813) (lf 138551351017536) (lf 99517413531813) (lf 99517413531813)) (lf 12819226783) (lf 139103053766869)) (node (node (lf 6493974569610265067656) (lf 3260747) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3020201997) (lf 8486466157489704943750) (lf 66527500755017)) (node (node (lf 47830836371463) (lf 85771570872336) (lf 47830836371463) (lf 47830836371463)) (lf 12282388627) (lf 14966972615) (lf 2056371)) (node (node (lf 85837127663781805736280076) (lf 12214255651) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819341499) (lf 9076798002144061571222) (lf 135255903944894))) (node (node (node (lf 40134925950981) (lf 3178801) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540137479) (lf 117661166649416) (lf 56628540137479) (lf 56628540137479)) (lf 869299194305052832) (lf 52232641437727)) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 100615985488007) (lf 100065759117336) (lf 100615985488007) (lf 100615985488007)) (lf 846776247694688404) (lf 101553901350691461298487312) (lf 7986798647)) (node (node (lf 122608365592719) (lf 109962437656616) (lf 122608365592719) (lf 122608365592719)) (lf 68723570810925) (lf 66526963769429) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 15772057652) (lf 53330676293661) (lf 53330676293661)) (lf 139100905906333) (lf 977398781112287384)) (node (node (lf 15944059559941) (lf 3309885) (lf 15944059559941) (lf 15944059559941)) (node (lf 89462576903014139050622984) (lf 136353804124246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14295834821) (lf 15637979301)) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 5436448837) (lf 13503521126143666995278)) (node (node (lf 119307817394313) (lf 10469531676) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558581) (lf 51132995510293) (lf 8389615707))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (node (lf 106113677893777) (lf 138550679928886) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372719) (lf 1810525)) (node (node (lf 927837191354318991) (lf 3211591) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 876603) (lf 16912449643) (lf 876603) (lf 876603)) (lf 118211393167559) (lf 108203214782563297027211302)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1466419) (lf 8707854109071898083468) (lf 974899)) (node (node (lf 981871590655615122) (lf 105563719991326) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023593) (lf 1761367) (lf 139104127525053))) (node (node (node (lf 13355786375) (lf 3457321) (lf 13355786375) (lf 13355786375)) (node (lf 11342749829) (lf 14362001475) (lf 11342749829) (lf 11342749829)) (lf 4362592289) (lf 121510330736797)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 44535120453641) (lf 66528037642281)) (node (node (lf 84023517438318590189256710) (lf 100065222246416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 14966972559) (lf 1126035161941164210)) (node (node (lf 6936696433977169445004) (lf 14362001443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16845889723) (lf 1777753) (lf 8389599297))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 15772221512) (lf 127005338443943) (lf 127005338443943)) (lf 565315) (lf 14967070879)) (node (node (lf 15944596496403) (lf 3277151) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 745549) (lf 876643)) (node (node (lf 7896026202252887867526) (lf 109961363914776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307680279) (lf 114912791167120) (lf 16712130775)) (node (node (lf 8191210140627843072142) (lf 126455112319016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 95509714830349899919622172) (lf 66526426865689) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 53330676293649) (lf 105565330604086) (lf 53330676293649) (lf 53330676293649)) (lf 1564735) (lf 6376104027)) (node (node (lf 9887797121270329483268) (lf 3277119) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 89464347826477860678582280) (lf 1925216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13758931077) (lf 127558517031076)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 7315497029) (lf 16040911023)) (node (node (lf 972861642219094152) (lf 117658213859356) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558569) (lf 102762974708232082422267924) (lf 2072827))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 116561118134336) (lf 319523) (lf 319523)) (lf 12953575599) (lf 53332555767885)) (node (node (lf 26939175837705) (lf 3375433) (lf 26939175837705) (lf 26939175837705)) (node (lf 1532079) (lf 138555109113976) (lf 1532079) (lf 1532079)) (lf 118210990497927) (lf 9076870068535266394310)) (node (node (lf 47830433718291) (lf 3277179) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 6375989319) (lf 679987)) (node (node (lf 1286173) (lf 117658348077086) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 103367511432038939215151126) (lf 1139548160517701820))) (node (node (node (lf 11208417415) (lf 3195179) (lf 11208417415) (lf 11208417415)) (node (lf 810742502202318980) (lf 15435874371) (lf 810742502202318980) (lf 810742502202318980)) (lf 96716463925156082222497824) (lf 1135028616763703452)) (node (node (lf 3422740499) (lf 3539285) (lf 3422740499) (lf 3422740499)) (lf 11611185293) (lf 99135754527523827993837576) (lf 15638257865)) (node (node (lf 87421443301511) (lf 9664593936) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025198314593337364) (lf 62128917192783) (lf 8389566549)) (node (node (lf 52229017165847) (lf 917539) (lf 52229017165847) (lf 52229017165847)) (lf 1548349) (lf 48934106603545) (lf 8121098337))) (node (node (node (lf 110510650499207) (lf 3506485) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 117661971955796) (lf 100617059360903) (lf 100617059360903)) (lf 1614019) (lf 1004422578034032798)) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (lf 91277957943850287122137102) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 13745439023113) (lf 126454038577176) (lf 13745439023113) (lf 13745439023113)) (lf 93696104730989123407855638) (lf 6107603027) (lf 2023607)) (node (node (lf 35736342749213) (lf 136350717116456) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 66526426767385) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972785569808) (lf 116560447045686) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 34638576148511) (lf 8255168603)) (node (node (lf 112711552835717) (lf 3440961) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560081976655523119240) (lf 15435915366) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 47834058006599) (lf 57731273252903)) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (lf 62125695639569) (lf 14832771277) (lf 7584211025)) (node (node (lf 32437673631771) (lf 15771861020) (lf 32437673631771) (lf 32437673631771)) (lf 66524279136297) (lf 121510599237829) (lf 2056379))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 12885778496) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 68725718556749)) (node (node (lf 82209907429028706310520840) (lf 3539273) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 3288703013) (lf 127007486173319) (lf 1908841)) (node (node (lf 47830433718279) (lf 3416479) (lf 47830433718279) (lf 47830433718279)) (lf 12282405043) (lf 6375989263) (lf 2023635)) (node (node (lf 51131384569877) (lf 136350046027806) (lf 51131384569877) (lf 51131384569877)) (lf 8254906427) (lf 122609976631495) (lf 137455464202462))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 30239321546759) (lf 16644595832) (lf 30239321546759) (lf 30239321546759)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 10403094675) (lf 3490135) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488437388) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (lf 99517816152213) (lf 62128917192777) (lf 8121147495)) (node (node (lf 86441664369572614550798350) (lf 100066832859176) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570860061) (lf 66526426882121) (lf 1729450434148171840))) (node (node (node (lf 84122371432581) (lf 3473719) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800968704134) (lf 14227996756) (lf 819750800968704134) (lf 819750800968704134)) (lf 1613893) (lf 6510321697)) (node (node (lf 46730922074117) (lf 3539297) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 1925325) (lf 16980484301)) (node (node (lf 84628054252196339615170568) (lf 136349643374616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 100617327796375) (lf 14430150867) (lf 2039929)) (node (node (lf 53328528793625) (lf 12080144436) (lf 53328528793625) (lf 53328528793625)) (lf 106115557138589) (lf 136903762043081) (lf 3178765))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 155655) (lf 155655)) (node (lf 53328528777241) (lf 12080382004) (lf 53328528777241) (lf 53328528777241)) (lf 103915996946589) (lf 136903762026649)) (node (node (lf 110512261177481) (lf 3178813) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663433) (lf 14362173526) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 15906709731)) (node (node (lf 83417800140907063963435012) (lf 3342691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452239) (lf 1925339) (lf 1957999)) (node (node (lf 88520954929289) (lf 98966515908636) (lf 88520954929289) (lf 88520954929289)) (lf 1107986125593821334) (lf 14698569875) (lf 136905708339416))) (node (node (node (lf 4630683653) (lf 3522845) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910169) (lf 15772074038) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 14698569883)) (node (node (lf 9961593105864873598982) (lf 3293509) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 483373) (lf 1925232) (lf 483373) (lf 483373)) (lf 56630687948871) (lf 108203214782563847118798886)) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766673) (lf 15906611405) (lf 958547)) (node (node (lf 102815008792731) (lf 92369580261406) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 972894631594852500) (lf 8389369917))) (node (node (node (lf 4765048839) (lf 3326247) (lf 4765048839) (lf 4765048839)) (node (lf 11611218085) (lf 13422362691) (lf 11611218085) (lf 11611218085)) (lf 7084410014100092207262) (lf 121510733455517)) (node (node (lf 7674566190327676371080) (lf 3293515) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315234853) (lf 1646665) (lf 66527500754985)) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 16040714439) (lf 1859795)) (node (node (lf 85837127663781805736230924) (lf 12885426211) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12685107379) (lf 9076770979996205891734) (lf 1126035162746568894))) (node (node (node (lf 22541666230281) (lf 3211569) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 13422559304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115624206496) (lf 12913153249393756454942)) (node (node (lf 14161240211) (lf 3293533) (lf 14161240211) (lf 14161240211)) (lf 7449485359) (lf 8560262142083443769480) (lf 1117020816129196200)) (node (node (lf 118209782145159) (lf 105563317338136) (lf 118209782145159) (lf 118209782145159)) (lf 103366241058964) (lf 114912858284177) (lf 7986667575)) (node (node (lf 7010483411371519295630) (lf 116559507521576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570810909) (lf 53332287332377) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 35736342700049) (lf 12080513076) (lf 35736342700049) (lf 35736342700049)) (lf 7084401006900703232156) (lf 1117012018962530456)) (node (node (lf 24740957921293) (lf 3326269) (lf 24740957921293) (lf 24740957921293)) (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 117111478853765) (lf 15906414757)) (node (node (lf 99516339626131) (lf 3506535) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 6241787981) (lf 13503521126143666798638)) (node (node (lf 720660063086346376) (lf 13087506460) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 102762974726248130400632900) (lf 8389615675))) (node (node (node (lf 13221568645) (lf 3211553) (lf 13221568645) (lf 13221568645)) (node (lf 106113677861009) (lf 12885450816) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372703) (lf 53332555817045)) (node (node (lf 1187857) (lf 3227975) (lf 1187857) (lf 1187857)) (node (lf 10994736881380318609442) (lf 16913358972) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 1695823) (lf 1007715)) (node (node (lf 981886983952629915) (lf 10603749406) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524816023577) (lf 52232641372183) (lf 139105000063196))) (node (node (node (lf 10134610055) (lf 3506473) (lf 10134610055) (lf 10134610055)) (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 35738221944865) (lf 139103053717661)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 57729259986953) (lf 62129453998121)) (node (node (lf 84023517546408279781031942) (lf 109960827043856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 16040714383) (lf 8389599349)) (node (node (lf 8117414157133615939732) (lf 786467) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550824091) (lf 53332287348821) (lf 8389533793))) (node (node (node (lf 79791760533807327459983364) (lf 3375413) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707719) (lf 13422690376) (lf 100616656707719) (lf 100616656707719)) (lf 581699) (lf 14967038159)) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 4228243471) (lf 876621) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 30239992635415) (lf 114912656949392) (lf 16712130743)) (node (node (lf 1318945) (lf 11275165736) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 66526963769417) (lf 3350935)))) (node (node (node (node (lf 106662426886276) (lf 3473689) (lf 106662426886276) (lf 106662426886276)) (node (lf 87045020344130017658339344) (lf 12214362166) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 8255152219)) (node (node (lf 9887797121271134789636) (lf 3326271) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 89464347826477860678565896) (lf 917600) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14295801989) (lf 129757540286628)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 5167947789) (lf 131407143362735)) (node (node (lf 972865490711134344) (lf 10469769244) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953558553) (lf 102762974726248130400518164) (lf 16980599003))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 117660629778496) (lf 417827) (lf 417827)) (lf 12953575583) (lf 68725987057749)) (node (node (lf 26940249612297) (lf 3408201) (lf 26940249612297) (lf 26940249612297)) (lf 1925295) (lf 127007083520135) (lf 9076870068535266394278)) (node (node (lf 30238650343447) (lf 3309947) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 7449731143) (lf 111830139851395718072385586)) (node (node (lf 51131384569883) (lf 10603986974) (lf 51131384569883) (lf 51131384569883)) (lf 4094124083) (lf 103367511405016791359471638) (lf 139104060407996))) (node (node (node (lf 13355901063) (lf 3244331) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 917571) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 1135028616763637916)) (node (node (lf 3422773267) (lf 3359063) (lf 3422773267) (lf 3422773267)) (lf 15906218149) (lf 99135754527527676485877768) (lf 15638257833)) (node (node (lf 100615985504407) (lf 136349106503696) (lf 100615985504407) (lf 100615985504407)) (lf 93091568007182266614972436) (lf 53331750395977) (lf 8389566517)) (node (node (lf 52231030448159) (lf 16643981347) (lf 52231030448159) (lf 52231030448159)) (lf 35738222026805) (lf 53332287348809) (lf 8121098305))) (node (node (node (lf 92919001325703) (lf 3522869) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875364007) (lf 14227865684) (lf 127005875364007) (lf 127005875364007)) (lf 1630403) (lf 6510338141)) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (lf 11879702695) (lf 1695949) (lf 2056427)) (node (node (lf 84626873552489231146975240) (lf 10201423896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104703966975552176150) (lf 5704933395) (lf 16577781975)) (node (node (lf 53328528793629) (lf 138549740404776) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 119311441764553) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3277083) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 34638307647519) (lf 8255135771)) (node (node (lf 774704907479523460) (lf 3522881) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1044928033423917192) (lf 15435956326) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56630151028807) (lf 61029808365639)) (node (node (lf 117110136316053) (lf 3539313) (lf 117110136316053) (lf 117110136316053)) (lf 91882494649641645491191824) (lf 15906513101) (lf 7583965233)) (node (node (lf 50029859676187) (lf 10469900316) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136281) (lf 121510599237781) (lf 2072701))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 29139809902597) (lf 15772155968) (lf 29139809902597) (lf 29139809902597)) (lf 105015642808479) (lf 51132995575837)) (node (node (lf 82209907429036952849072140) (lf 3162443) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094042157) (lf 127008023044231) (lf 66528037642343)) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 14027448519) (lf 2023603)) (node (node (lf 85835946946058649289785356) (lf 138549069316126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3959840795) (lf 122609976533143) (lf 137455464202430))) (node (node (node (lf 22541666164743) (lf 3391789) (lf 22541666164743) (lf 22541666164743)) (node (lf 56628540153895) (lf 16912449603) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 53332690001999)) (node (node (lf 12013707411) (lf 3539287) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 8560262142083443769540) (lf 16712016073)) (node (node (lf 118209782161559) (lf 10200834072) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173668) (lf 53331750363153) (lf 8121147479)) (node (node (lf 86441664369572614550765582) (lf 105564391079976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977645) (lf 48934106505241) (lf 3162371))) (node (node (node (lf 92918464454789) (lf 3506487) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035923583082487942) (lf 136353669906516) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412161093) (lf 106389051217826615441096736)) (node (node (lf 46732801155093) (lf 3162467) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 1695939) (lf 16980484269)) (node (node (lf 84628054252200188107210760) (lf 138548666662936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015642742935) (lf 14698586323) (lf 113643491687329514818043960)) (node (node (lf 53328528793617) (lf 13087703092) (lf 53328528793617) (lf 53328528793617)) (lf 139101174472885) (lf 119311441666201) (lf 3244301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4a26ec4dd0ad1 0x175c2d847938dde 0x197c2d84ab78942 0x1afc5144ab9894e) (w 0x176453b4abb9446 0x174c5414abd94ea 0xe2255ecabd0bca 0x23da1c0c3810e7e)) (q (w 0xe121c4c8151252 0x9241b348f7867a 0x15cc2da4abf8242 0x10ac21a82b89583) (w 0x16e439585b29587 0x20443fc88d70b67 0x19842ed85b982fe 0x19842ed85b2958b))) (q (q (w 0x1d6407f8354958f 0xff41b04ac9865e 0x1dcc33785c09597 0x2b3e49f88d6959b) (w 0x1ccc1bb4ad1916a 0x1fd4486887f0d52 0x16cc46d88dd0fe6 0x1d9c25086c904be)) (q (w 0x2b4e49f88788fe7 0x5ec1ba8ad59022 0x24f449d4ad7865e 0x4fc2ea817a9277) (w 0x1cf43a187bc95b3 0x2b76567881095b7 0x2b7e39687350b69 0x2b863d787430b49)))) (q (q (q (w 0x2b8e0a3832f06e9 0x164a572c7950f5d 0x1712573c5730ba2 0x2bae0ac8ae98ee6) (w 0x170e2e1873d0b91 0x1726093848f0b4d 0xf84576c0f706a9 0x2bbe39a87270746)) (q (w 0x210a563c139158d 0x2b945094843922e 0x10a421982b895e3 0x28043018a028853) (w 0x182453144339422 0x181453f4af38c0e 0x25ba579caf314e2 0x2bcc4be896d0c06))) (q (q (w 0x2bde3048a6695eb 0x1e543d94af99532 0x235c49f88cc95f7 0x2bfe11389b695fb) (w 0x23ca580c3ff15f5 0x2bf42ca4b03927e 0x15cc3a885d30b62 0x1fe44908736960b)) (q (w 0x1e5420487b28e6f 0x299c3028a769243 0x299c2ff8a82960f 0x19c421b87c09613) (w 0x243448e88da9617 0x2c3e569886e961b 0xe12588c4430701 0x233a589c7750886))))) (q (q (q (q (w 0x2c5e47a8b15927a 0x2c664b686df12f9 0x139258dc8f30cfd 0x1b8c3484b1d891a) (w 0x2c0e58188d6963f 0xe4c1ab4b218cfe 0x2c9625986b89647 0x69247cc8fb11f1)) (q (w 0x285230fc61f0782 0x12cc2e34b279626 0x2c5e58b867e9653 0x29a243c4870b45) (w 0x1e543d84b2b854a 0x2c163af8b04965b 0x52a597c22b1301 0x2b4c44d480d901a))) (q (q (w 0x2cc639f83609137 0x2842599c3250571 0x1e0a59aca010c12 0xbac1b94b378ed2) (w 0xcbc5914b3985de 0xd6c39483509647 0x284408f8a7e86a3 0x1fd63fa882486b7)) (q (w 0x2096507811f14f9 0x13d442d88ef118d 0x1db43c24b3b855e 0x2cfe3b78784967b) (w 0x2d06089834106c1 0x1eca5a1c4b5002d 0x1c9c2cb4b4587fe 0x10dc23345918b22)))) (q (q (q (w 0x2d1e4d98597844e 0x21725a4c3d50f65 0x27ea42ec2af0fde 0x249a5a5c22b022e) (w 0x16925a6c871127a 0x2c044d14b4f8afa 0x2d2e5a5898b130e 0xe025a8c7750709)) (q (w 0xd141c24b5384de 0x2d5e20587b296ab 0x1692575c67115d5 0x146c2734b598c9e) (w 0xb3415c44e789ca 0x2d7649e887096b7 0x21d252eca5d002d 0x2d864698b5f91f6))) (q (q (w 0x2d962ca8b6386ae 0x2d9e2ff86091519 0x2d9c538860114c9 0x2da6205836096cf) (w 0xae25b5c2690701 0x1da43c0443b8876 0x234e47d88d296db 0x25fa5b7c75916c9)) (q (w 0x11dc5a14b718c6e 0x2dce1158a389687 0x249a5bac21f136d 0x24fc4844b77962a) (w 0x2dee3ba838696f3 0xaba5bec7350b29 0x1da43c2485b90b6 0x161c0d4862a96ff)))))) (q (q (q (q (q (w 0xc9412282a28353 0x2da619e8b689703 0x169a5c1c5d90b65 0x178c5014b85891a) (w 0x147c3484b879402 0x25b42f1896e9713 0x21c449e884a9717 0x2e3e2468694971b)) (q (w 0xd525c8c6030f0d 0x21c41a84b938e6a 0x25723f8c7f10476 0x8ec1474b958402) (w 0x2e663ca87bc972f 0x215c5cdc9230fc9 0xb5c3824b9d8012 0xae25cfc6910d2a))) (q (q (w 0x230a5d0c3f70812 0x2e6e27a80091736 0x22da5d1c33d06c5 0x1a42467c8cf127a) (w 0xcbc1b94ba58dfa 0x2ea6128835e974f 0xfe61fc840d0571 0x3a23f6c7ef0fd9)) (q (w 0xd0c3a647ef8682 0x2eb647d88dc9757 0x228c2424baf90fe 0x13d445f8bb18fc2) (w 0x2ed61a182b89767 0x1d325dbc23b0d29 0x40c2c94bb98f2e 0x25ea5ddc7590c72)))) (q (q (q (w 0x1e0a5dec97f0f9e 0x2f063588bbf8ed6 0x16c25e1c7cf1515 0x1f3c5074bc58ece) (w 0x2f263e78a40978f 0x1e025e2c5731789 0x1d9c5714bcb8bf2 0xae25e6c39115c7)) (q (w 0x2ebc1bb4bcf8f3a 0x2b1609c8ac497a3 0x206a45dc8fb1175 0x1004214481b8fee) (w 0x2f4e111846908ce 0x225eac0f9130d 0x11823f2c7e70fca 0x7a23f3c2ff05ee))) (q (q (w 0x19c0bf41e9834e 0x9dc5da838497af 0x2f6e19e835e97b3 0x2202428c7f710a1) (w 0x9b415c48818fee 0x157436784d684db 0xe44197835697bb 0x1fdc43b4bdf81fe)) (q (w 0x21de5ce82ae8fef 0x134a5cec25117b5 0x215c1574be18aba 0x230e46184f490af) (w 0xae25f1c3ef0571 0x262c1fac40707ea 0x247448d4be5947e 0x21c449e88129237))))) (q (q (q (q (w 0xb4e169836090e3 0x2f9e1d1839713f1 0x2f9c50a839113f5 0x1d6407f835697cf) (w 0x22e648e88b897d3 0x3fc5ea4beb902e 0x15742b1894e97ab 0x2fb61968364929f)) (q (w 0x2fbe03680691295 0x262a5f8c6ff0d25 0x204a5f9c213040e 0x18d42c74bf5962a) (w 0x1f843ef800897ef 0x268c31c85928fc3 0x213648e884c97f3 0x2ec43ef4bfb902e))) (q (q (w 0x2b742db47df8012 0x1d9c09f8ad91763 0x2f442db4bfd8ae6 0x2f3e37b8bce97ff) (w 0x30062c98bf502f5 0x300e119823717d1 0x2772602c13b02fd 0x277a603ca150756)) (q (w 0x301e60383970736 0x2052562c1fd1589 0xde240ac89d1252 0x1efa44ec7670836) (w 0x1cb41b849298f2a 0xde620a837186f2 0x26aa604c7db1451 0x1f6c51b4c0b8272)))) (q (q (q (w 0x303e1978376981b 0x1042608c4970d29 0xdda208c2d90792 0xd523fcc7f910f2) (w 0x1c8c5afc81916be 0x2fae5f5817e9827 0x283a60ac4970b55 0x1e0260bc9fb0fb6)) (q (w 0x24fc4244c198c0e 0x1e0243cc879127f 0x51c4d64c1b8c02 0x2ffe3b38bfe983b) (w 0x1d3260fc57d0b89 0x16da1e7c3d1079e 0xdee3b3837b175e 0xd8a1e8c3fb17c5))) (q (q (w 0x1f4451c4be384a6 0x2c3e58783549843 0x602611c57d0b4d 0x1b4367829517f6) (w 0x2ff62ea8bfc984b 0x1b3c613c06d0529 0x30ae36f87889853 0x16dc616c7310d49)) (q (w 0x118c19183d0985f 0x19045734c3188ce 0x30d6345835e9867 0x1e1439c873f0f62) (w 0x1bfc5614c378f12 0xffc3d884631873 0xc9c5614c3b8f2a 0xd7a61ec46308d2))))))) (q (q (q (q (q (q (w 0xb443d88745059a 0x5e656e8178987f 0x164a620c56109ad 0x67c59d4c438c82) (w 0x1a1435c419f833a 0x311e3b586d3188b 0x3126006800b02d5 0xcaa625c7150571)) (q (w 0x118c17e8c4d859e 0x233c26c4c4f88ce 0x31460b18a5c919f 0xa46148893f11ad) (w 0x235e5608afd0b25 0x314e1ff8aaf07a1 0xae262ac6d30f05 0x315262bc3f10802))) (q (q (w 0x2c9c4d64c598ede 0x16da62dc12f0272 0x315262ec6ab161a 0x1b7c50d4c5f8ed6) (w 0x15c02c838698c3 0x36c0198a5c98c7 0x319619e836117b6 0x2ac2633c7310d51)) (q (w 0x1a1435b4c698d86 0x318c17f827e98d7 0x57c2e38387070a 0x2b9c57e85b698db) (w 0x15cc3b184a10ba2 0x23ec48786a895fb 0x315a46ec8dd0e66 0x31be2338469085a)))) (q (q (q (w 0xe0c638c7450f7d 0x118c62b82f705fa 0x1c1c4944c7398de 0x16dc46e837a98eb) (w 0xffc61b437b8ec6 0x243648e890c91bb 0x26a2484c93f1211 0x1abc1c1491d886e)) (q (w 0x1e2249fc4310f7e 0xac0c94c378da6 0xbdc2334c77832e 0xfec1e8842918f3) (w 0x11a4193842898f7 0x2ac1844c7d88c6 0xf4463d84290646 0xd82055cc7d07f6))) (q (q (w 0x18b407587b30e8a 0x16da63dc58f0b2a 0x2b3c4924c7f98ce 0xae2641c5b31903) (w 0x69c1e94c85884e 0x1dd42188382990f 0xac01683669913 0x1de406d88f69917)) (q (w 0x323e3ba88f6991b 0x29a2648cb770b25 0x9f2649c6d10d8e 0x9f617f837f00aa) (w 0x325654584a114dd 0x11a45adc2f916b5 0x325e1b08367067e 0x1efa64cc11f0b4d))))) (q (q (q (q (w 0x326e3b886bb0e82 0x1ae264ec74906bd 0x158426c4c9f8ee2 0x328e3a483629943) (w 0x1efa652c57d1931 0x1fb40044ca785fa 0x71c047819e8fdb 0xe0a0cfc1f30386)) (q (w 0xdea63cc42d18f2 0x51c4dd4ca98942 0x110421d4cab9452 0x32b618083828877) (w 0x1dd43ca84410f7e 0x23dc17f8386995f 0x32bc15c4cb1867a 0x23da659c40907ee))) (q (q (w 0xb4c1b14cb58ef2 0x32de3e48a4085a7 0x5be006800b02dd 0x227a65cc11b17c5) (w 0xbdc1c0489f9142 0x1dd421d88f69977 0x32fe16b87b6997b 0x32ca647c431191d)) (q (w 0xc745594cb3867a 0xe6c5154cc192b2 0x1541c14cc392fa 0x331e2e88ac0998b) (w 0x1d3c2e985731885 0x332e3ba89289993 0xae2666c2fd179d 0x118a667c40307e6)))) (q (q (q (w 0x40c6214cd18862 0xad42094cd38eb2 0xbf44944cd58562 0xbf46384cd7999e) (w 0x3366218846718f2 0x33642318c4d08cd 0x32ec2334c4d8862 0x15cc46b4cbb885a)) (q (w 0x336625085b091af 0xe0266dc06b1881 0x22844154cdd885e 0x28441ce89f89057) (w 0xe9c1c78a2a99bf 0x1eba66fccdf19c3 0xec45084ce38d12 0xe944be4ce592c6))) (q (q (w 0x33966728ce7874e 0x33a63e687d71565 0x33ae36886cd14dd 0x33b619e81571625) (w 0x33be4df81471459 0x2f3c15c843d0f81 0x1d1437887b099e3 0xffc2318361192e)) (q (w 0x1f0c39c87c4992f 0x131623b84c48f87 0x130a38dc6f30e35 0x11dc26044c388ee) (w 0x162623c85888983 0x1c1224cc4750931 0x1dbc47b47058de2 0x2f2e3b68bca8f8b)))))) (q (q (q (q (q (w 0x1042679c76f0f05 0x17ec65244118f56 0x2b2e08b8aca994b 0x99a374c6e90df5) (w 0x8dc19d4267846a 0x121623684848677 0x1c3a255c46f0955 0x1bac38846fb8dd6)) (q (w 0x1c36375870c8e1f 0x902341c6ed0d05 0x8cc12142418466 0x1c461c88ac88487) (w 0x2f7a564c7531645 0x1d8c55b4b238eb2 0x2ae63b18ab8956f 0x310a44ec1471139))) (q (q (w 0x102461f4bdf8eaa 0x2f663bc8bd8987f 0x31f2621c13f18b5 0x1d8c62e4c5b8452) (w 0x24fe3ba893e98bb 0x22055c2290155 0x1f8c00447eb8fd6 0x263f480088fc7)) (q (w 0xaba06cc80901b1 0x215415747e990a6 0xabe42c82ae9013 0xb2a429c85f0595) (w 0x218c17a42cb90c2 0x2156434833a85eb 0xcea42cc86b0675 0x22141e1433b90da)))) (q (q (q (w 0x217e45f84f48787 0x13d2430c8c109e9 0x231c27a4863918a 0x13d646484f490d3) (w 0x1a0a435c9030d05 0x2404341486d920e 0x22fe4828682910b 0x1e4a341c8ff0d05)) (q (w 0x24e43c948c1926a 0x1e4e49b8792918b 0x2012429c93d10a5 0x23ec40c480591f6) (w 0x20a647d88289033 0x209a06cc8fb01b1 0x228440348279142 0xb2e45082ca900f))) (q (q (w 0xf0a17ac8a105e9 0x24c445543c39142 0x1fa649887e89143 0x1a0a42fc93110bd) (w 0x24cc41a46839262 0x1f8e49987e2906b 0x2182404c9331011 0x24cc44248619266)) (q (w 0x20de4918836910b 0x22ba420c9231081 0x248c42a48ab9246 0x21ae491886a90ab) (w 0x229241cc9171071 0x245c00448a5922e 0xabe48b82ae8013 0x2082431c91710c5))))) (q (q (q (q (w 0x23bc453482191de 0x22be47788b0914f 0x1faa458c8ef11cd 0x23bc43447eb91de) (w 0x225e44c889690d3 0x208a41ec8991079 0x226442348239132 0x223e44c888e908f)) (q (w 0x5a27fc4ff002d 0x11d400b447988f2 0x11ae235801688eb 0x5a23bc477002d) (w 0x13e400b447b88f6 0x1416282801689f3 0x5a44cc9e3002d 0x28c400b48c79492))) (q (q (w 0x239e53080169193 0x5a477ca59002d 0x286400b48fb949e 0x24064b5801691ff) (w 0x5a481ca53002d 0x263c00b490593fe 0x5600a8508802f 0x1422007c00f0a11)) (q (w 0x8e443640138026 0x21b611c88be8a13 0x2212341c2390d05 0x8e443548858472) (w 0x22fe5ec838090d7 0x31b2483c45719ad 0x54446449178ef6 0x226c22a492382b6)))) (q (q (q (w 0x21da44dc41b15c6 0xd5411f83330662 0x5452e493186a2 0x24ce555800f0026) (w 0x24d60ad815108e9 0x24de0ad815114b9 0x24e620d814706e9 0x9c449ec7790d71)) (q (w 0x263e440837492d7 0xd8a4f1cb4d06a9 0x2d424ffc24b0682 0x12845044a198876) (w 0xc142234a319402 0x29263ca8b990f82 0x16cc2bd84a30fc9 0x174c560457b8b6a))) (q (q (w 0xe3444d4a4f8ebe 0xb3c666489b87c2 0x118c3e087c314a7 0x19c421b846714b3) (w 0x10d42334a618ee6 0x32125a6cccf120e 0x11a42318323064e 0x31b6216846697b3)) (q (w 0x16a263ec5e714fd 0x2d342314c8588fa 0xbe418180c4999b 0xce019835e818b) (w 0x335e2bb85751735 0x164267ac55d09b1 0x33de0c08bf597ea 0x2d7458a8b7d06a9)))))))) (q (q (q (q (q (q (q (w 0x1db42fc878496fb 0x96c130887699f3 0x33f63ca87c099f7 0x33fe19383230571) (w 0x1a9a680c1330fc9 0x156c27a4d0384be 0x1d0c2e34d058aaa 0x1e6419f8c869a0f)) (q (w 0x1ef2643c46519fe 0xa3a684c7070cb6 0x247a685c2350466 0x18bc27a491f9036) (w 0x2aac67f89569a1b 0x25345138cfe9a1f 0x53c004880e929b 0x344619b8374829f))) (q (q (w 0x21344954d138266 0x1dcc3388cfc9a2b 0x34663b98cfc9a2f 0x346e21884371355) (w 0x4c6078813102f5 0x152c68ec66b1265 0x347e3b989291a32 0x164c39a872b06e9)) (q (w 0x204c4088b1515a6 0xd92690c13702f6 0x1e643d94d238476 0x19c421b8d188f33) (w 0x349e12f86a89a4b 0x1eca694c4b109c1 0x2cb468f8d2b8a4e 0x12b45664d2d8f2a)))) (q (q (q (w 0x149c32289329a5f 0x34c63ca8b2d0f66 0x1c82243c64b090d 0x54464491f923e) (w 0xdda699c00f0026 0x10bc22f4d3584ba 0x340609d8d009a6f 0x251a69cc06d02fd)) (q (w 0xdd269dc22d0446 0xabc44a4d3d826e 0x169269fc3b50846 0x1fac41d4d418bee) (w 0x1dcc3e34d438486 0x31460b38c509a8b 0x351e238846d0b1d 0x21926a4c42908c9))) (q (q (w 0xd82432c31f0fd2 0x17dc2e24d4b867a 0x110c67e4d4d8afa 0x2fb611d8bec9a9f) (w 0xdc26a8c7330d51 0xa4a6a9c2e305c2 0x26b26aac2350466 0x1143544d578ce2)) (q (w 0x356e1ff83649ab3 0x357603180fd0301 0x357e1ff83fd1345 0x35626b0c3ff1a95) (w 0x206c4974d598086 0x359633887c09ac7 0xdca6b3c671137d 0xef42114d69882a))))) (q (q (q (q (w 0x35b60d181dc9ad7 0x2cb26b7c06d0525 0xffc5ed4d7187fe 0x35d621884609ae7) (w 0x1eca6a0c57d1a81 0x28f26bbc3650e8a 0x16a26bccaad1602 0x1b426b4d7b8afa)) (q (w 0x35fe2a884d69afb 0x60201bc03708e9 0x17c6024d8180da 0x360e0128292980b) (w 0x239a6c2c77b11ed 0x213414a4d87824e 0x362e5fd82969b13 0x2912699ca3f1a65))) (q (q (w 0xdda6c6c7d90f96 0x148c32b4d8f826e 0x149c5964d918b4e 0x365600a84769b27) (w 0xc36186831310b5 0x54007801311f5 0x95c1494a899512 0x36662ba858e9b2f)) (q (w 0x366e1fe81251a95 0x24426cec25f0525 0x2b541b84d9f9102 0x368e09b8da182fe) (w 0x36962be85f90b49 0x5da6d1c41b1b45 0x5fa6d3c87f1032 0xf425fdc29517f6)))) (q (q (q (w 0x316c0558c31060a 0x1d141b140ab8452 0x4ae0e5812a9b53 0x36ae097849b0b95) (w 0x19fa6d6c6371459 0x2ac4aa4daf91ea 0x12d46ca4db1954e 0x1d946934d95895a)) (q (w 0x5400988ee9b67 0x44c23b4db5954e 0x36e62be85c89b6f 0xd826ddc1130b4d) (w 0x1f4c55940338066 0x2f245224dbd8fb6 0xc1438d4dbf9b7a 0x346668c8b991b83))) (q (q (w 0x26d2695cd2b1659 0x3e45ef4dc3826e 0x17cc2f88a709b8b 0x106413183729b8f) (w 0x9941bb4dc98eca 0x215c3f58d011b97 0x8ec1b14d0190b6 0x11b42698a469b9b)) (q (w 0x9a41c14dcf88de 0x374e33585c09ba3 0x375609b841b06e1 0x235a680c7651a01) (w 0x2f0435b4dd78ea2 0x37663b48bc18d6a 0x1e126edc0e50b11 0x377e3b68ddd8c02)))))) (q (q (q (q (q (w 0x19526f0c7cf13e5 0x24b232ac65909f6 0x4bc1c0465991f2 0x46c0cc4de384ae) (w 0x196c2d84de58106 0x1dd46664de7959e 0xdac3544ccd8862 0x2de42d885b30e62)) (q (w 0x1f2c4fb436b959e 0x37ae3ea89f29bd3 0x27d213ac2750701 0x1acc13f4ded9bd6) (w 0x27aa359c0590602 0x37844fb4def9bd6 0x37ce03c84789be3 0x130a6fac6df0f0d))) (q (q (w 0x171c2e28df78a8a 0x65a6fcc76d0b0a 0x556038822502aa 0x37ee384849f0d49) (w 0xcaa6fecb7f1bd9 0x51c5274dff85fa 0x279436289ec9c03 0x37f66fe89ea9c07)) (q (w 0x38160c980490331 0x128455b8d090d49 0x18246f789f49a13 0x10144c24e079bfa) (w 0x382e39d86949c13 0x3346202822b19a1 0x37b2706c77519f9 0x7bc6664ded8c0e)))) (q (q (q (w 0x23da707c9f10cfe 0x33f20c2cd61030a 0x2c5447a8e0f0cb6 0x15cc0c289db1776) (w 0x27d4300876f13d2 0x37b44f386391bde 0x173466889850862 0x381c4f2855d1bfa)) (q (w 0x1f3c4fb418593d6 0x6164f581851bdb 0x2ada707c40108bd 0x6144f94c6798ce) (w 0x38463ea89f4830b 0x165a709c9eb0ed2 0x89c21b8e1314b2 0x27ac4f48661134e))) (q (q (w 0x384252cc9f30cb6 0x27ac4f98a590c02 0x1b2c4f94a599bfa 0x27ac1ff8df09c23) (w 0x38560a388d69c27 0x1da46f08b4d13ed 0x276c1c989f513e2 0x6144ee89eb1c26)) (q (w 0x18e408188d6969b 0x27a44f381470eb2 0xe4c4fa86010c0e 0x27746fe85cd13d6) (w 0x8ac4c28a59030a 0x331a709c227134e 0x181c4f489e7028e 0x385e6f589f50c02))))) (q (q (q (q (w 0x1d9c4fa860113d1 0x2b3c70b4e198ec2 0x27dc31d867f11e6 0x157c70989db07fe) (w 0x89c4c2894b134e 0x2d340f7822b045e 0x381c4f285cd13d6 0x6144ee8e1914b2)) (q (w 0x62c1b3494b9bfa 0x1e543d88c3b0d16 0x27d43b4878314b3 0x27c46f089f71bde) (w 0x2d364a58dfd13d6 0x27aa703c68f0b51 0xb445964de19bc2 0xbe421589f10572))) (q (q (w 0x37844fb846308d2 0x252c5a689db1c26 0x37f40c289dd1c32 0x10ae3ed89f2830b) (w 0x6144ef894b93d6 0x2d3634587b0830b 0x37f636986850d21 0x2f8a656c3051959)) (q (w 0x15f42e34e13824e 0x386608788989c2f 0x16aa70dc7631581 0x33143e24e1d891a) (w 0x1c6a662c33d0ede 0x32bc3578e1f8a96 0x1dd4218892919fa 0x33cc6f88e219912)))) (q (q (q (w 0x388e6f5833d13ea 0x241c05180c90461 0x137457d8403080a 0x13c02484fb0c42) (w 0x16ec0b58c490cea 0x1abc38d404f83c6 0x13c1c084dd8602 0x152c3c18e21068a)) (q (w 0x24a4666878519fa 0x276c1d489f51be2 0x27c421887751c46 0x10ac4ef818512c2) (w 0xb4467f832a809f 0x27c4494846105fa 0xffc4f8833f1872 0x27dc1ff8b2d186a))) (q (q (w 0x1da43c189f30f9e 0xe7c1c889f513b6 0x6144b0804f13ba 0x3222027c42b13be) (w 0x61613b871518e2 0x2f4a357c05504fd 0x2bea1f8c3f119fe 0x2262483c4050c9e)) (q (w 0xe141c180db00aa 0x1b4c3428bc0986b 0x4f43f64bc18ed6 0x230c27a857b026a) (w 0x30e616884608af7 0x37c62d98b0d0d49 0x388e1168cff08d1 0x1aa2712c6df1721))))))) (q (q (q (q (q (q (w 0x13dc3294e27961a 0x38ae2be85a29c53 0x38b636f85fd0f0d 0x315a1f8c3f118b5) (w 0x10dc23187c305fa 0x33f2717cbd30446 0x32b45e74e318ed2 0x38ce21d87c30f82)) (q (w 0x2ea271ac12117c5 0x2de46174ba987f6 0xbf43e14c2f959e 0x2f6c2138b5a9c6f) (w 0x38ee0348c409c73 0x2e72027c04f13d5 0x59c70b4e3d880e 0x38660908e189c7f))) (q (q (w 0x186e30a861b0b25 0x390611a823706e5 0x2d6a721c13f0b6d 0xf2e23484630796) (w 0x1d32722cad31249 0xd42d24e478d0a 0x2fd40bd4e498b46 0x18dc3aa8d4697eb)) (q (w 0x392e30687849a8f 0xd9c1b08341006d 0x393e07b817a9c9b 0x39461cb821302f5) (w 0x1642729c6bd0f05 0xd5272ac0f90c72 0x39665dd8e5796c2 0x396e3a985e50206)))) (q (q (q (w 0x7b272ec7d514ad 0x1c4272fc7c3060e 0x16aa5a4c7f71692 0x2942091c123091e) (w 0x12345234e5d9cba 0x1c4c25786b49cc3 0x92c1b344af8ee2 0xf2e1e583669cc7)) (q (w 0x171a732c10306a9 0xb5c12a4e678eee 0x39ae20287b69cd3 0x2ca2736c2270325) (w 0x11bc6934b298eee 0x10143d94d2788e6 0x39c633987c29cdf 0x1bfc3ca84030f61))) (q (q (w 0x237a73acac31ce7 0x28401c498f931e 0x39e637f8b2c9cef 0x39ee2e285450b8d) (w 0x39f63b685f90b89 0x1e1273fc5471731 0x1b844f04e818c0e 0x39562f38e549d07)) (q (w 0x3a162d285230b4d 0x2b326c8cd910b49 0x1b246934e878972 0x8ac0c94d278eca) (w 0x170402b85c49d13 0x11bc2f18be09d17 0x1db43c14be188da 0x15f42fc8e8a9d1b))))) (q (q (q (q (w 0x1db460d4e8f8eda 0x3a465f08a569837 0x1652749c0550b8d 0x11b4238875901fe) (w 0x1cf434487809d2b 0x1ef46e087c08f03 0xa8274bc7691b83 0x17dc2434e9980ee)) (q (w 0x4645ac44878afa 0x1dfa5acc57d0bf6 0xffc7314e9b8da2 0x3a7e25b84e49d3b) (w 0x12dc3428273193d 0x3a8e2028afa9d43 0x398a752c32f06a9 0x47c70e4ea787fa))) (q (q (w 0xd042c280e89c3b 0x1c12074c1530216 0x174c3bf4ea985b6 0x16045c24eab8ea2) (w 0x3abe34286949d5b 0x1f0a758ce570b29 0x1eba759c5410a86 0x146c28f85a30e86)) (q (w 0x3ad604184e08a37 0x3a2a75bc2d90e09 0x1dac7234e8b8b06 0xb361668bf09c8f) (w 0x292c2eb8cf91499 0x38b275ccbe11b9e 0x22ec75c4e2d8eda 0x1b4c52a8d27121e)))) (q (q (q (w 0x291c2ae86bd142e 0x2cdc7418a510dbe 0x1b045688dce942f 0x291c2ae85d7156e) (w 0x16145944ad188e2 0x349e08c8da49653 0x138250bca1714ad 0x5742e180790a82)) (q (w 0x3a0e26185c09b9f 0x285c75cce5d14b5 0x8ac08b81ce942f 0x38763028e1c9d77) (w 0x2d3e08f85fb169d 0xa52715c48d1c55 0x160c2e24ebd84ae 0x1a5473486908b8b))) (q (q (w 0x4347564e698e8e 0x3afe03c81969d5b 0x3b0675c8b3f142d 0x11bc3bf8c810b6d) (w 0x1a52761c75f08e2 0x29544f08685049a 0x2f8456886bd0d9e 0x291c525866114ae)) (q (w 0x296c304860714a2 0x16dc46d88b91cba 0x4bc2e6847108de 0x11ac0af8a4d1d82) (w 0x55c4d7815b02a2 0x315452a446b942e 0x1d7c3b18a5b18ab 0x57c526846b0eb6)))))) (q (q (q (q (q (w 0x1d8c62a446b942e 0x1d6c7608601149a 0x316450b4c559d72 0x1dec1c54c599d72) (w 0x285c3b78e529d8b 0x2c4412b86a89d8f 0x198445a89af16f2 0x3b1c52b8ad117c2)) (q (w 0x29445268a471496 0x296c30086090c0e 0x315462c8a551cba 0x11cc2378ec108d6) (w 0x10c41c0446b942e 0x3156138838695a3 0x65262cc11f06c5 0x292a017c02f006a))) (q (q (w 0x29442f285ef1cc2 0x2cfc52d446b88d6 0x11ae2e68a1708d6 0x307a730c76f1d01) (w 0x30e45964c1f8ef6 0x39747308a5a9873 0x3a445284e5d942e 0x291c72e8a4b1176)) (q (w 0x29543b18d089d83 0x297c3ca87830da6 0x2f8445b8b151a8e 0x11ac239847114ae) (w 0x285c3b78e5d1496 0x2944760890f148e 0x39747488a4a88d7 0x11ac46d88b914a2)))) (q (q (q (w 0x3774526446b948e 0x11ae50b876f08d6 0x11ac304876f1be9 0x1dbc3c3446b942e) (w 0x1dbc729846a916f 0x65a235ceb9142e 0xb5412a490f8112 0x1dd4221838a948f)) (q (w 0x29561258ba29497 0x26325f0c5a10d29 0x3ac07c836107fa 0x285c19e846b12d2) (w 0x28d43e88a80931b 0x290c3e88ab49a13 0x3fc56c4d479562 0x397656f83769bbb))) (q (q (w 0xddc20b80cf10ed 0xd7a43bc3731b92 0x2cca748c24b067e 0x1de41c14b338642) (w 0x151c02684c49d73 0x2eaa760c4df09d2 0x102c4c54bab8ef2 0x3b26342896a9d8f)) (q (w 0x32cc3d8868b17b5 0x37ea765ccf30f2a 0x84c5ca4dfb8d82 0x1ca43918374972b) (w 0x3d408287ec8e47 0x1e542228d649d9b 0x4c00a89009acb 0x1fba480c979001e))))) (q (q (q (q (w 0x2a7a3f7c5810226 0x332a767c6c50d96 0x1d4c3bf4ccb8876 0x2b7c1ba4ed18752) (w 0x2b3c569813f0ece 0xb641e282b89da7 0x29f276ac7b30f5e 0x3dc07f899f0c9e)) (q (w 0x2a9c0078db49daf 0x3b660f88e4e9b6b 0x374e3b985831ba5 0x63c0c980850c15) (w 0x2a7c2598c44810b 0x311635e8ceb0d8e 0x902764c6d71d91 0x1fac41b81491a6a))) (q (q (w 0x1c6a120c85b10ae 0x31ca76dc3070a9e 0x16da639c7750862 0x22045678377008e) (w 0x3b760a4892f124a 0x342a76fc5310955 0x128418d86a91212 0x1af436989d113aa)) (q (w 0x1e0c484c239046a 0x3b8630089cd0ed2 0x51c43f8bad198d 0x2702663c76715c6) (w 0x315c02e8321051a 0x2f4c231818f0616 0x87c11989d3046a 0x271c3ed89d4851b)))) (q (q (q (w 0x3fc4af80eb051a 0xddc09781031306 0x390420a8237046a 0x1b844e0428d8ece) (w 0x5ec6b1877e9dc7 0x3ac31688d69dcb 0x3ba63b78e249dcf 0x1e0a765c9d31d95)) (q (w 0x3bb63b78eeb8dc2 0x2742777c6df1391 0x12845624ef18da6 0x1f3c4ea4ef380da) (w 0x276477bc9cf1deb 0x12843544ecb9d96 0x3be611c82350ec6 0x171a778cb791de2))) (q (q (w 0x1a3464c4efb82be 0x17dc6dc4c5998b2 0x36e63ea89d49933 0x3b2e7658efd93ae) (w 0x275277fc31d1a15 0x358c0c04f018636 0x3c0e2168b6a9ac7 0x3c1613780e302d5)) (q (w 0x271a635c27718d5 0x3b2c4e74f019e02 0x21f448686a69d97 0x3c263a583629e0f) (w 0xdda722ce4506ed 0x1b8459b4f0b827e 0x3c3e1288bf09e1b 0x2134149806d1ddd))))))))) (q (q (q (q (q (q (q (q (w 0xe6c09f837710fa 0x27041198237046a 0x1d9c59b86bd1e1a 0x77a788cecb138a) (w 0x25240a386610162 0x7bc113822f134a 0xffc2308469082a 0xc2c4e78ecb138a)) (q (w 0x20a41498d0b1e02 0x8d443e887f109a 0x1af478689c10466 0x2c6788895f166e) (w 0x1e1436f8ee11391 0x89c23141df8ed2 0x271c770c3ff1053 0x51c20a89a503be))) (q (q (w 0x8d405883771c82 0x2cdc78689c1046e 0x257c76589c50ece 0x29645bf40b19e22) (w 0x271c1ff8b3713a6 0x3b2c4e280b1072a 0x3c444af8f0d1382 0x1c1c20a89288163)) (q (w 0x2de43b286a71c82 0x1b4c42489d115a6 0x257c036839b1aaa 0x8d47168ddf1392) (w 0x270476589c50472 0x1db459b86bd1e1a 0x2e12058c0b1139a 0x273a0efc57d0bee)))) (q (q (q (w 0x2c411cc9d71b72 0x296639385b48163 0x1f0a6aac7711251 0x12626dcc7070cb6) (w 0x1d0c2e54ecb8a4a 0x3bd44ec4f018f8e 0x3bc442440b18162 0x2c605889ce9de3)) (q (w 0xa4a77ac7710f81 0x89c6a44f119a2a 0x3c4e1f78e909a93 0x2e1278ac2030301) (w 0x181c5bf4f178c0a 0x3c6e24685a89e33 0x35be11982351add 0x3c2a78ec6030f11))) (q (q (w 0x270c11b82350722 0xe4c3bf4f0b8162 0x118a790c5d31e3f 0x2243054f23880a) (w 0x273a792c193031e 0xd6443a88d31776 0xf5420289830206 0x1d642b98233046e)) (q (w 0x3b8a1acc0b11386 0xa344e74983874a 0x21443fb89a506ae 0x2ffc48881471102) (w 0x27042508ef9071e 0x8d436986e113a2 0x1d642b98233046e 0x1af411c80b11386))))) (q (q (q (q (w 0x8e459b82391dde 0x8d648489c88467 0x8e411bc5cd16fd 0xcaa119c233051b) (w 0x194c16882fd1c46 0x118471883430c42 0x1ecc3d88d2b1252 0x271c1ac84311c42)) (q (w 0x1e0c4ea87db0f2a 0x3bb43b7858b13a6 0x27641468233138a 0x8ce4e782391dee) (w 0x272a146c7430b51 0xd663b782331d02 0x8d659b86df0469 0x180c4e48ef11add))) (q (q (w 0x272c78689c10f0a 0x1dbc59b86bd0466 0x257c4c1835912be 0x2cdc05889c306b2) (w 0x270c1c78ee28467 0x8bc23343598162 0x257c20a830b1292 0x3c2c7208d0b1dfe)) (q (w 0x3be4488888110a2 0x27544e889c9138e 0x270436986df046a 0x8cc4e283591e1a) (w 0x8ce77e8b370d7a 0x273a11ac77918d5 0x10c449442338466 0x275a484c77506b3)))) (q (q (q (w 0x1d8c4e8875f0da6 0x275c3ad87830466 0x2732119c2330ebe 0x300a488c2331d1a) (w 0x252605889c3074a 0x260e1198cf91399 0x35ba4d2c6e11221 0x257c4e483a50d9e)) (q (w 0x2c44e186010bfa 0x21344ea8233139a 0x2c64d289c110e6 0x2c41198b3d1399) (w 0x8cc6ef89cc8163 0x257c4a48ee28467 0x2c44c189cb0466 0x54c59440b19222))) (q (q (w 0x2c605882388467 0x21b211cc46b12d1 0x11cc435446b88e6 0x1426239850890d7) (w 0x2212341c4730d05 0x14ac754447388e6 0x22162be8e7c90db 0x38aa488ce950471)) (q (w 0x181475649498bee 0x8ce2ff823292bf 0x3aaa4b4c3971ba9 0x147428d49838ebe) (w 0x26963b487c08a37 0x35924e0c77b1c7d 0xff475d49c38ee6 0x24e63b38938938b)))))) (q (q (q (q (q (w 0x30120fac1f51135 0x446fc489b8736 0x27263ca8d2a938f 0x31124e5c7671c85) (w 0xe446ee49cd8d9a 0x27463ac8b7c939f 0x375a4e9c7731a31 0x1de40c249d58ebe)) (q (w 0x275e3b18c2e830b 0x3b724ecc22b18e5 0x1d941b54b298ece 0x2cf63ba8e3286d7) (w 0x321a5bec7671cb9 0x13dc2b64c038446 0xeb4027456d8ade 0x15be2e989d4875b))) (q (q (w 0x300a0c2c4410309 0x1ec52e49d5880a 0x44095407b93ea 0x34342c7412b8016) (w 0x15440308cd71d9a 0x41426984d50aae 0x18d427a4c038162 0x1d0c7034c058c5e)) (q (w 0x193c3d987b71aee 0x380a617c1250816 0xea44f14c459926 0x1f7a4f1c7531da2) (w 0x19245ab47df8162 0x14943db4c6b8f2e 0x1cf439f8c5898e7 0x2df262cc6070f0a)))) (q (q (q (w 0x353a643cad3159e 0x2b745604c938eea 0x46c4914add82f6 0xed41db83729a17) (w 0x1d7c3b18aa09a1b 0x353e25086a49a33 0xe7c6b2c13f02f9 0x35de3ca8ef49adf)) (q (w 0x37563ca87750e99 0x25fc5168ced137d 0x9bc14f4dd79426 0x2c0964ddd80ee) (w 0x129c5cd4df98022 0x2c470d85b1026a 0x218447586669737 0x1d8c25085b69c07))) (q (q (w 0x38866cf83769c0f 0x163a6dbc1271b6d 0x1f7c711c4f50c62 0xdda715c0b10fda) (w 0x1c3a719c143066e 0x202c0834e3f85da 0x135a083c0b10fc2 0x202e24e8bc50a66)) (q (w 0x15925e2c2bd0485 0x350a720c317062a 0xaf407e80ff01e2 0x17ac14a829302fa) (w 0x260a6a1c0b100da 0x39765278e439902 0x287a436c86d0071 0x2a3273ec75f0ec2))))) (q (q (q (q (w 0x39f673e8a2b0ece 0x2aca746c1890701 0x260274ac7cb0faa 0x2512754c9470416) (w 0x3aa675481f703fe 0x1dc435d86f31895 0x158c2af8a6e8de7 0x12402685c29897)) (q (w 0x4e433185b49d57 0x3aee45984aa9d5b 0x5ec02080fd0fda 0x3b76058813102fe) (w 0x1f8c07e84830b29 0x11c25588ad10c2 0x3b740eb83711a26 0x206c58a8acf1396))) (q (q (w 0x249c49286631102 0x15cc4c18e5d125e 0x2c41cf81390ea2 0x344e37f87ae8907) (w 0x3b7609c81fb02fd 0x24c20cfc0b1033d 0x2c467d49318162 0x1f8605887e099f7)) (q (w 0x1f8a004c0b10011 0x2c466b47e38162 0x1fb605887ec99af 0x1faa3f2c0b10fc9) (w 0x2c442d47eb8162 0x2176058885c90b7 0x1fa242bc0b110ad 0x2c440447e98162)))) (q (q (q (w 0xabe05882ae9013 0x2cea0a7c0b1029d 0x2c41864b3b8162 0x21960588864861b) (w 0x340269fc0b11a7d 0x2c42bd4d018162 0x21de05888768af7 0x902766c0b11d99)) (q (w 0x188433a40b18162 0x25f42fd8a8c8483 0x17e430389709dc7 0x18044b74ee39dc6) (w 0xe840274eef94ea 0x3bde3f5885a9de3 0x3bba052c0a503b9 0x2562777c77d1dc6))) (q (q (w 0x35b277cca730abe 0x1f9442d881d05e6 0x1f843fd42f38fd6 0x35b63b48b988ff7) (w 0x3bf63b3813f15b9 0x5400780131205 0x1fb427a4eff952a 0x3a6e1d38e9a9e17)) (q (w 0x33f4310854b1201 0x2cb458085271252 0x1f544bd4f2787fe 0x1a9a795c9731e53) (w 0x22045bc83770e66 0x3cbe49789251e5b 0x1da4795cf2b12f9 0x39d64bc8e751e4e))))))) (q (q (q (q (q (q (w 0x3c7a639c52318e5 0xb414d4f1f8ec2 0x1d143d74f278542 0x3cce672804e9e63) (w 0x3cd616d82d903a1 0x1d2c39e815f0709 0x307e0af8c1e9e6f 0x119279cc5d51581)) (q (w 0x1422168c2d905a2 0x3cee25084a31d9a 0x2b72406c7e31019 0x103a79ec1fb0272) (w 0x2a5a79fc2b1056a 0x33c0834f418fb2 0x197c32e88c29e87 0x28641348bb49e8b))) (q (q (w 0x10ec3e34bb58702 0xb6e16d80a09e8f 0x3d263ac83e11cc9 0x3d2e3eb87c91489) (w 0x3cc7a6c47f1e15 0x1774664858f0202 0x128c24e85730e9e 0x31563bc8c548e9f)) (q (w 0x123c08e86050b55 0xe4409f83749e9f 0x1ec27a8c32f0ece 0x12aa7a9c6f10dee) (w 0x230a455c8c31156 0x51c1bd4f5590d6 0x1dfc68a82949eaf 0x3d6612f8ba69a2b)))) (q (q (q (w 0xdc27adc7d51dfd 0x5fa7aec25f026e 0x206c0be4f5f83f2 0x3a3c2be8e829ec3) (w 0x1ccc6a74e838eda 0x3d963b487be9ec7 0x3d9e1ce825f0529 0x3da61c186af0709)) (q (w 0x3d4a586cb0d156d 0xade15b8aaf18a6 0xcf447b86af0705 0x3dae40c8ed88d5f) (w 0x141c28184fd1eb5 0x13f430186528a07 0x1fb475d4f6d8a0e 0xddc39a89ca9d77))) (q (q (w 0x54c08681949edf 0xd406e84769ee3 0x3dce11f829681bb 0x1ba633c4a118cd) (w 0x52463f406f8ff6 0x51c3f947fb8952 0x35466a8837298ff 0xe027bac88116f2)) (q (w 0x5642e14f7782be 0x3dee39f835e9ef3 0x319a749c0591d25 0x309a633cacf16f2) (w 0x1f6c51f4c278756 0x29ec7408978947f 0x194a53dc10301ee 0x3df628384fd1d02))))) (q (q (q (q (w 0x167440987f10d2d 0x13f410386530302 0x267437a86f10a0e 0x27c40368a950b9a) (w 0x3df453689790dc2 0x2cdc3c28a7b1eda 0x1bdc37887af07aa 0xffc5068405133a)) (q (w 0x2aba37ac7691ea6 0x2a5455386f50f9e 0x25e47308a268deb 0x283432983a5071e) (w 0xadc7a987af080a 0x141c27e86f7155e 0x1bd478689f10de2 0xade5538a950f9e))) (q (q (w 0x28fa27ec1190325 0xade54a8aa7056e 0x130a283c071032d 0xf541aa405380a6) (w 0x1bd667d86a88de3 0x136237bc0f102f9 0x9743f2497980da 0x97c5be499d90ae)) (q (w 0x4d409e87ec93e3 0xadc2818aaa941b 0xfc7b742b7954e 0x295201fc13f0082) (w 0x11c3f6450381d6 0x6861dd81a0944f 0x1a9a51fc7790715 0x1ac26b4a6d8e5e)))) (q (q (q (w 0x2a560a487e494f7 0x2a9e5d3828306a5 0x13f2487c5ff121d 0x4f40be44fd8456) (w 0x11c14a4aab80be 0x2df62558041155f 0x39742d880451e85 0x2b3c2e985730ebe)) (q (w 0x3d0e11c8983124a 0x1d7c0fd81391dc9 0x3db63ef858e9ea7 0x13d424286151b31) (w 0x216439b4d999152 0x388a156c6ef055a 0x1cda42cc8a9090a 0x23943214e238c2e))) (q (q (w 0x13c43214f6f90c6 0x3dfe3eb8a969efb 0x1fb42db805f155d 0x1bb41564aaf941a) (w 0x23b64768666855b 0x10bc1c0830b1d79 0x29144df8d5f1a6e 0xffc7634ebd945a)) (q (w 0x2624647898a9d8f 0x365e6cb8a4a9f03 0x26b41b3833d0476 0x88c75e4f83942a) (w 0x3af652289bf1346 0x28e27c2c79516ad 0xb841334f879602 0x30127c4c293052e)))))) (q (q (q (q (q (w 0x19e432f8ee5141a 0x174c3a885930ebe 0x260c4938b150ae6 0x1fb402f817c9f17) (w 0x11c1494f8d941a 0x4f402f85b71f1f 0x3e4e5a289f69f23 0x365a6bbc4371aed)) (q (w 0x12843ef80210052 0x4d4097892f10a2 0x1d7c2d8846f027a 0x16542898925159e) (w 0x15cc2e987510b26 0x28544c18927162a 0x397409c89ad027e 0xa9c19d4d978762))) (q (q (w 0x3e2439b8f958486 0x15ec41f883b0c2e 0x1fac284806d093a 0x4fc50687df0fc6) (w 0x16c4237813d026a 0x1ae27cbc513159e 0x28cc14986d504ae 0x3e5c24080210052)) (q (w 0x126c51d87790d0a 0x28f456785730b62 0x365a7ccc13f142a 0x3e6409f8a15067a) (w 0x2c542b985930b2a 0x24bc4288e5d124e 0xd2c1d88983124a 0x365e3a8875f0ba6)))) (q (q (q (w 0xa46ae8453052d 0x12843ef8f998042 0xab47cb4f9b88de 0x4f409a813f0012) (w 0x3e5e56785b108de 0x3e6a7cec33d1495 0x3e647cb4f9b8a26 0x164c2ca8d971f36)) (q (w 0x214440d834b0ea2 0x16c44938b15125e 0x2b3c2b9875f0ba6 0x4f409a8983124a) (w 0x3e0a6cbc3b11cba 0x4bc49788511d8e 0x28e27c1c9831cba 0x18f42c7850d0cfe))) (q (q (w 0x1d4425084a71c56 0x24b447c8927162a 0x1d7c2e985b108de 0x3e664928acf0ae6) (w 0x90c14a82a504cd 0x29127cdcf89178a 0x241568f831f32 0x1fac41d8f9b0ea2)) (q (w 0x16c423787e3107e 0x2b3c2b9875f0ba6 0x260c4978851124a 0x109422a4f838696) (w 0x90c15382a50586 0x292c4db4425978a 0xa4c12b8a29067a 0x3e0c3ec87d7084a))))) (q (q (q (q (w 0x1f8c3f588911076 0x3e407e817302ea 0x227c1a58d9701d6 0x4fc097892f10a2) (w 0x397409c813d026a 0x1d7c2e985b108de 0x260c4928acf0ae6 0xffc2344d978762)) (q (w 0x7bc7ccc30b1f07 0x840148d5d052e 0x206c25087df1f3f 0x4f409a892f10a2) (w 0x1d7c2d8846f1cba 0x16542898925159e 0x15cc2e987510b26 0xec44c18927162a))) (q (q (w 0x3e847cf8f969f43 0x24bc428881b0696 0x1654492875f1cba 0x15cc2e987510b26) (w 0xec44c18927162a 0x3e5c25087de9f3f 0x16c4237813d026a 0x11927cbc513159e)) (q (w 0x11247c08d1b07fa 0x28b466e89be9f43 0x3e964238f889f47 0xc2c7d18cc91f41) (w 0xa4c14b81ef04ae 0x3e5c01080291aba 0x1d442c985951f3e 0x24bc428881b0696)))) (q (q (q (w 0x4fc0978927162a 0x1d7c2e98e5d0272 0xec44c189250ae6 0x2e44a684649f3f) (w 0xa9419f80a70852 0x90c16283650576 0x201c1a5823b178a 0x26ac11183ff125e)) (q (w 0xa5a05cc2b71ac2 0x262411180b91f32 0x129c4008d611356 0x20fc3f5883b1f36) (w 0x24bc428846f0fc6 0x1d7c2e985b10696 0x260c4928acf0ae6 0xaee11d83668173))) (q (q (w 0x29c05d8d3b08c9 0xa4c14b82e10616 0x3e0468d83fd0576 0x18f42c7850d0a2e) (w 0x129c05c8ebd1c56 0x20ec1568f9b0942 0x1fac0048801107e 0x3f40b981750fc6)) (q (w 0x11247cf80eb01f2 0x4f409c846f1b2e 0x16c4097813f026a 0x15cc3af87511cba) (w 0x201c428834b0ba6 0x2b3c4938b15125e 0x2e61d88983124a 0xab46be853309e9)))))))) (q (q (q (q (q (q (q (w 0x11b450680090fbe 0x25362d78135027e 0x34ee50a8f9d1359 0x4e409f812f08a6) (w 0xa5c14982571aba 0x253401088510052 0x206c55585930a26 0x22ec05c861b125e)) (q (w 0x1d7c1a58925125a 0x249c58a85730b2a 0x1d442e983b11306 0xc2c0f78fa09b2f) (w 0x260c4978851052e 0x2f7c7c18fa29c57 0x95c1858d971c56 0x3574149829703de))) (q (q (w 0x4e44a680210052 0xd2c3af812f027e 0x24b445d8851124a 0x206c55580b90c36) (w 0x164c2ca8513125e 0x2c542b985d30ea2 0x365e1d88983124e 0x18c33c8a931765)) (q (w 0x5f4772853500da 0x11b42898d970b6e 0x1d442c985950c36 0x206c2e985730ebe) (w 0x2b3c4938b15125e 0x2e41d88983124a 0x95c3e68d3a9b2f 0x3664321853b0d56)))) (q (q (q (w 0x2de44938b151e8a 0x1fb409c812f01f2 0xab43f088e10fca 0x1d7c2b989250012) (w 0x1fac41d8f9b0ea2 0x3f407887e3107e 0x24bc428813f027a 0x163426a86150696)) (q (w 0xec44c1892d1176 0x34ee2d781750ba6 0x34ec27586350ccd 0x23ac09c80b90c2a) (w 0x365c07e80f10fc6 0xc6c2b24d3b827a 0x28e421282970632 0x3d143ef84f11afa))) (q (q (w 0x1f942d78139129a 0x2415688cb1122 0x4f43f187eb1076 0x199a212c34b027e) (w 0x4f43f188eb0272 0x285464989ac8acb 0x15943ec8d8d1c57 0x163c21284eb09da)) (q (w 0x15cc3af87511a76 0x214444f89250ba6 0x22ec4938b15125e 0x196c1d88983125a) (w 0x4fc07880fd0172 0x365c0ba81730272 0x159611189b6884b 0x3e8418582bb052d))))) (q (q (q (q (w 0x11247c083fd0aca 0x4e409f812f1e8a 0x13b427586668577 0x36366b08a289a77) (w 0x34ec3e587d51d7a 0xab421284490576 0x1f8c00487e511d6 0xd2c2b9875f0ea2)) (q (w 0x260c4978851124a 0x3e407580b90762 0x4fc09780f101fa 0x365c0ba8139027a) (w 0x295c18d82948577 0x26345178a4b04ae 0xaec50b89af067a 0x2144097813902ea))) (q (q (w 0x365c1d88983125e 0x1fb45e28f908577 0x3e42212c83d155e 0xab441c80090486) (w 0x199a156cacf0552 0x26362db85350c2a 0x29124d7c7cd1479 0x1cda517c98b1f0a)) (q (w 0x20ec7cd4a4b8f26 0x2abe3f187eb107e 0x366403684a10946 0xfd269dc66709da) (w 0xcb435d83610e2a 0x1a143b8873704ae 0x128c51d85091a86 0x13b430e8d990942)))) (q (q (q (w 0x206c51e898b0cce 0x14d424d80f901d6 0x109447880b90b6e 0x3f407882bb1d86) (w 0x21444928acf1b2e 0x2c543af834b125e 0x15cc1d88983124e 0x3af615b85d30ea2)) (q (w 0x249c58a82ad1a75 0x109447885b70a6a 0x3f407887511d86 0x24bc4288925159e) (w 0x15cc2e983b11306 0x373414b4d3b8ebe 0x1cdc1968335061a 0x128425185090fd6))) (q (q (w 0x13b430e8d9900da 0x3af469d866709e6 0x2e42db853501d6 0xaec761842511e2) (w 0x2b3c6cb80fd01e2 0xd2c4978851124a 0x260c4938b150ebe 0x174c3a885730762)) (q (w 0x373633d817e9a77 0x2df275ec7d51481 0x20e42548f91178a 0x22cc443888b0fc2) (w 0x2f141494839884a 0x3aec41d825f1ece 0x3af469d4f678fd6 0x28e269dcd3b0fb2)))))) (q (q (q (q (q (w 0x34ec3308f839efe 0x2fb47c84d3b8172 0x2b3c49788511652 0x23c44c64bed924a) (w 0x3c43a88ec3084a 0x21444928acf01fa 0xd2c1d88983125e 0x26363af85730ba6)) (q (w 0x14d424284ed0ccd 0x109447888a90b6e 0x21444928acf1d86 0x163c3af834b125e) (w 0xec44c18927162a 0x3e162e987510ae6 0xc5414b82c50179 0x187439b833510b6))) (q (q (w 0x964053866709e6 0x20fc41d821b1f36 0x1fac6a18801105e 0x128c0bf85090fc6) (w 0x3e1403684a10992 0x201c40d898d0b1e 0x14d407c8927162a 0x3b0c21288f10b6e)) (q (w 0x2b3c07e80f10ea2 0x260c4978851124a 0x15cc2e9834b0762 0x3aea4c6c4490ebe) (w 0xab41fe8bed1a06 0xd2c37586ed1336 0x24945bc892f10a2 0x340e5808a2c855b)))) (q (q (q (w 0x8ec37d8317051d 0x1ccc42d83650d4e 0xddc20f841d065a 0x120c3f5825f1eba) (w 0x357c6a58d0317da 0x220415684f50c7a 0x109448c85b716f2 0x24bc42887511d86)) (q (w 0x2b3c2e98ead0696 0x1d7c1d88983124a 0x230a6a1c62d0ae6 0x25e43f2850f1526) (w 0x22ec2c68d430946 0x3f407c80eb125a 0x16dc3a88ec301e2 0x249456785d31d5a))) (q (q (w 0x15cc3af83b11306 0x357c6a58a2092f3 0xa4c5e282949a87 0xff46a58a289f0b) (w 0x350e6a187c9133e 0x357c1f58d2310a5 0x1a9c37d87c9062e 0x1074196873310b6)) (q (w 0x3d743f58377083e 0x350c24184a904be 0x20e415685150a2e 0x16dc5bc8881090a) (w 0x3b0c21289191152 0x24bc4288925159e 0x163c224875f0696 0xec44c18927162a))))) (q (q (q (q (w 0xab62e987510ae6 0x11fc1f5ca9309e9 0x3ab44bc858f055a 0x3ac4938b15131a) (w 0x10942db853501f2 0x3f407887511d86 0x24bc4288925159e 0x174c1a583b11306)) (q (w 0x28a2156c75f0ae6 0x357c6a584258faa 0x1a9c17884228907 0xdc41bb8733066a) (w 0x1f8c75d889104be 0xec46af848317da 0x16dc5bc892f1102 0x11243af8925159e))) (q (q (w 0xec476180eb0f96 0x120c0368dcc8907 0x14d469d82ad0cc2 0x3f407882bb0b6e) (w 0x2b3c05c8d9701f2 0x260c49789251036 0x15cc3af87510762 0xab64f580b98ba6)) (q (w 0xaee01084cb0fbd 0xaec0c082130559 0x39742d88135027a 0x24bc40d89e10ebe) (w 0x16542898925159e 0x15cc2e987510b26 0x13c4c18927162a 0x132c5d944838172)))) (q (q (q (w 0x16dc0be85350042 0x19e401081809073 0x164c497881b1f16 0x249c58a85730b2a) (w 0x214e3a885d31306 0x27bc4f0848313d6 0x79a241c0b9009e 0xbdc02882b9034e)) (q (w 0x34dc1c08e3d1c32 0x27744d38d4b085e 0xff4097813f0272 0x186c41c4051856e) (w 0x164c2ca85131e72 0x88c02841e78ae6 0x3e4a028c139134e 0x261447b8bdf0e72))) (q (q (w 0x27744d38051085e 0x79c097813f0272 0x164c316848313be 0x174c2b9875f0ea2) (w 0x24bc40d89ef13c2 0x24945678927162a 0x120e05c804f1306 0x1444ef87d913d5)) (q (w 0x2e424180f9130a 0x2e47bf89de80a3 0x224605c89df0fb2 0x27543e18dff08c9) (w 0x88c21b83fd1ce6 0x269c6f48979856e 0x196c44882ad0cc2 0x3e44c280511e72))))))) (q (q (q (q (q (q (w 0x260c4928acf0906 0x1463af80b9009e 0xcb47bf8c431cb9 0x23a432186170e6e) (w 0x11ac40d81b51f1a 0x4d43ef84a10fd6 0x2b3c2d8846f027a 0x2c542ca85930a26)) (q (w 0x260c492892f124e 0x1d7c2b985d31cba 0x26bc2bd40b98ea2 0x1f7c24e80b90c62) (w 0x11bc72e813d026a 0x2494567875f0b62 0x1d442c985950a26 0x249c58a85730ba6))) (q (q (w 0x28f42bd40b99306 0x12742378633040a 0x6044cb85730b62 0x206c05c82bb0fbe) (w 0x397409e8135125e 0x2b3c3af85b108de 0x164c2ca8513124a 0x2c542b985d30ea2)) (q (w 0x222a05cc983124e 0xafc156c3ed055e 0x27ec5f483510662 0x6ec1a842af947a) (w 0x1fdc22989fb055e 0x2c542b98593125e 0x1d442e98983124e 0x1e9c1a842af85c2)))) (q (q (q (w 0x283a445c9fb0907 0x222c18d844f06a2 0x35741498297055e 0x165405c80210052) (w 0x174c2b987510b26 0x24bc3fb88511036 0x2e64c18927162a 0x2e4157c0ff140d)) (q (w 0x1df40b880511e66 0xa5417580bc8173 0x1cdc198885b061e 0x25c10d84f30c2e) (w 0x2a4c2bd40bd8c86 0x8f405e86330437 0x132424e846b1f12 0xaec3ef81810942))) (q (q (w 0x201c428881b1f2e 0x112409c813f125e 0x20bc50688e90fd6 0x1f843fe87e3107e) (w 0x1d7c2d8846f026a 0x397409e8925159e 0x1d442c985950a26 0x249c58a85730ba6)) (q (w 0x127410d40bd9306 0x144c05e86310fbe 0x2c543a885930b2a 0x397409e8135124e) (w 0x1d7c2e985b108de 0x260c4928acf0ae6 0x13cc32140bd855e 0x221c44687e91162))))) (q (q (q (q (w 0xcc40dd82bf07da 0x11245038be906a2 0x6ec2418a068377 0xa4149829705c2) (w 0x35742c985950a26 0x2e405e80fd00c6 0x206c2e985730ea2 0x2c5449787f710a2)) (q (w 0x1447998983124e 0x20e205cc77d02e2 0x2aac5678a0b129a 0xccc39b40bd88da) (w 0x79c15d86ef0dda 0xfaa0ddc5b702fa 0x28343ef8d7d0a66 0x11b455581350b5e))) (q (q (w 0x2aac56780bd0376 0x1654289846d0c36 0x1d7c3a885730b26 0x2c54497881b0ba6) (w 0x24b445d8925124e 0x5c40288f331306 0xcea05ec0b90efa 0x1f5c50741bb8fd6)) (q (w 0x14415780bc8437 0xfae0288a06817b 0x14ec41f86a51f11 0xa5c1708b3b1012) (w 0x28fc54e44838526 0x28944dc86a5085e 0xafc62184830dd6 0xcb43998331089e)))) (q (q (q (w 0x95c1f58be906a2 0x4bc2d78293052e 0x5f40ea85130052 0x164c2ca861b1ade) (w 0x407e80631aba 0x1d4405c80bd000a 0x206c2e985730ebe 0x2c5449787f710a2)) (q (w 0x260c4928b79124e 0x1df40b880511e66 0x24bc4288f96800b 0x165472e89250ebe) (w 0x15cc2e987510b26 0x2e64c18927162a 0x164c05c867d1ab9 0x2c54497881b0ea2))) (q (q (w 0x260c2b985d3124e 0x19fc28687de8173 0x12842538c050b1e 0x1fac41f883b1f36) (w 0x5cc0ba8a0d0fc6 0x1d4450580b901fa 0x249c58a892f10a2 0x4d409f892d11f2)) (q (w 0x16c42378e5d027a 0x2b3c2b9875f0ba6 0x60205cc983124a 0x18d405ec2bb0cfa) (w 0x2e407f85930b2a 0x16c409a813d08de 0x15cc3af87511cba 0x2c54497881b0ba6)))))) (q (q (q (q (q (w 0x260c4928acf124e 0x10dc1118f228173 0x5cc3e58a1282e7 0x214c5ea87d913f6) (w 0x19844fe8a0b1352 0x1df40b88f330172 0x2c4a0b9c00500a2 0x1cdc512812f065a)) (q (w 0x1bb44dc89cf1dca 0x164c42986790dde 0x19840b9891101fe 0x1d7c3a880050172) (w 0x206c49285d30ae6 0x260c4938b15125e 0x1df40b880511e66 0x2f205cc9eb000b))) (q (q (w 0x39742d88135027a 0x165428980b910a6 0x27844f780ff0b26 0x2c54567800513b6) (w 0x24bc49389251036 0x5c40288f331306 0x15cc3af87510efa 0x33b44db40518ba6)) (q (w 0x248465e40b99442 0x2f615b8a45142a 0x240a0b9c2b71979 0xe1c019827b0216) (w 0x5d619e8d4b0ef2 0x230c41988411f35 0x45c5b441d590be 0x1cdc1b78f8487d7)))) (q (q (q (w 0x20cc4238f9a889f 0x281a241c6830a12 0x1f7c0a181410172 0x2e602285130472) (w 0x120c39b861703a9 0x113a0eacaaf01aa 0x113e284883b0c2e 0x50c3f687eb09ea)) (q (w 0x127426584a103aa 0x144c11c85730172 0x3e9428440b9808a 0x11aa241c2930d42) (w 0x185c2558737115e 0xc6c54b467989e2 0x8401482971472 0x214472e87510172))) (q (q (w 0x249456785b1125e 0x15cc3af85d31306 0x1f7c01482928173 0x202615d84a104be) (w 0x20be240849d1e15 0x2c542c980b90b29 0x174c4c18751124e 0x2e602889730ae6)) (q (w 0x20bc3f687eb089d 0x202415d85730902 0x113e28980450286 0x20e66eb8f87140d) (w 0x281c423cb011535 0xf2a445c62d10a7 0x2dcc08b89c507fa 0x281c15b84491f02))))) (q (q (q (q (w 0x1b543428c9e9123 0x126c5338a91115f 0x15cc3af85d30b62 0xa414982571163) (w 0x50c22788090fbe 0x4bc11c87511122 0x144c316892f10a2 0x249456785b1008a)) (q (w 0x15cc3af85d31306 0x2242490c0511cba 0x332449082bb0286 0x8e44b980b91116) (w 0x144c316812f00a2 0x249c58a85930b2a 0x2b3c2d880450ea2 0x1d7c2e98983124a))) (q (q (w 0x2a9205cce5d0ae6 0x2a4c05c488b8fae 0x262c1f58a148173 0x96c59d4891948a) (w 0xee439b4921894e 0x132c22781d4929b 0x15cc55b8481093a 0x7560228513159e)) (q (w 0x2a7a227ca2f13f5 0x113a457ca6f115e 0x18e431b862d0fb2 0x258c73a897e889f) (w 0x26be2188384931b 0x3e04681833d1595 0x8bc4a249cf8892 0x19f423480bb0456)))) (q (q (q (w 0x14c429c82970616 0x1f7c45580290046 0x273c0a188090576 0x4bc02882391abe) (w 0x18b4497880710a2 0x2b3c2d880450a26 0x1d7c2e98983124a 0x18dc3178e5d0ae6)) (q (w 0x3a8c4c340bb8c72 0x2ec506ca1313fb 0x1d4422781d5131a 0x214472e80510472) (w 0x249456785b1125e 0x15cc3af85d31306 0x2ee31c86370c5a 0xdbc11d82bb0525))) (q (q (w 0xcb406a8a2506ca 0x1cdc1f581170816 0x25dc5058aad1336 0x18e405d86ef0dda) (w 0x144c02280b90c6e 0x2b3c2c985950b62 0x249c4928851162a 0x1d444c18e5d125e)) (w 0x8e42e985730ebe 0xb980a2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,50779349004302458756079641),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(23,972885831676248197),(25,103366241173637),(27,108312969494662),(31,56830784658962734433836142835762536455),(39,11274756136),(40,6198651001501764984857),(41,1035941177416278159),(55,178283313818643190094904737796),(61,74960817064825511073480744),(66,614082944839038146326748627089),(82,389327891109150983242244042177918917541894),(85,1053948427824783505),(88,231980319633794151339429605559524769485695264172949508),(92,27916242340565216321337592431520325652),(94,66498004443762913324826678),(98,7047444454062500708488),(108,129660319644891343849947155),(110,896324638145159302),(116,968373436022988947),(131,163423802254450952530827460612),(145,8117540287063193264261),(149,8154415732221512163463),(152,693273021504043187489376247827),(167,212945636025492529259076435972),(170,972864940955279495),(183,963870386419851397),(185,100617462055062),(186,69822402882774797510688864),(188,103668635803040358059900936),(194,127006546518191),(207,3166850113202627131669033295454382120826470417),(208,10404369016175280226331),(212,9224371956933029240979),(221,163425616602537183589726994436),(239,118211795820692),(243,255945842735248666623579872223413935090926749535617044),(244,67102393593621030745907350),(250,26296534901074886576562205),(269,98964167204916),(281,1040449724912705683),(282,1071984270166646959),(283,2039897),(284,548888),(288,1004424227301474462),(289,1315079681447600132),(307,10847144912193109417990),(310,8634116660276118233255),(314,855784546259615879),(318,105014636109975),(326,1130524467044843668),(328,103669226170917107970375688),(342,307041168638452088749129302044),(343,810700715189280789),(347,235),(349,22972210321121080456060934),(357,130870204740245898366582796),(358,1139538264241610925),(360,1067459227310989472),(361,99517749108884),(365,1067465272343003277),(377,1753257968495126248690778603419513006452332608870556942340),(378,130870278536229392593764366),(390,14905446628855839596585),(413,14905230450026009223186),(424,11363464596172608667668),(428,1139545961628442807),(429,9150274193224595308596),(437,8376892688969619483514553105850423),(440,11437260579666835849238),(444,11437841544018766643222),(445,17282053251296826546188019068156821526),(448,104465886920854),(452,2892057),(470,92367097438265),(481,130870721258093759498174490),(485,70729281737444505093890196),(487,1108009767241474203),(488,1053948428361834670),(501,1139511323186667673),(504,1053948426348372113),(506,1053946228801650845),(508,1139539361270186141),(520,1130533811484336284),(530,100063679094838),(532,1053948428495978655),(533,92365486825512),(537,8006697641899207491636),(541,128655679742124),(565,27112816739),(569,26374619235),(570,108311694327940),(571,109411205955716),(572,116008275722372),(573,124804368744580),(577,49183545459774255349246959020136267782),(578,1459208065542299652),(579,1139528917520589001),(588,954875284611965060),(597,12027736546106405347334),(599,1044962122311262409),(608,963883583378350214),(609,1035941177416278150),(610,1035945575865442438),(622,131407277572263),(627,8560262140434176327816),(634,15053020595190753755202),(636,112709740839044),(638,7969952812676565639318),(639,113809252466820),(641,100617462030357),(642,120406322233476),(643,7969714099905612619911),(644,27381252195),(653,1139529467276435661),(690,869283249305419806),(694,14027391120),(695,36573474445607390108893204),(701,31240913386210107012432263249245265173528812134404),(708,981902380739747986),(712,12544200349672429617172),(715,106114684543129),(729,12617996333166656798742),(732,1906764406486890619787100750528520),(737,999917878962077846),(738,9076798003793396162710),(740,7969952822025367494789),(781,102762974739760578751537172),(783,1270082716897075218),(810,138553297895580),(812,3088737),(828,562166078619340251053111152181680869359622),(833,26106183779),(855,74357424264358147300638888),(857,131404995559591),(884,1639378441399271468),(888,93094261502034655320621076),(889,8523413684433733386406),(890,32702415023542671729326757736682564768141433520132),(891,693273021504043183640481521672),(893,1648379043718479918),(898,138554371571884),(902,1648379043718676558),(903,1648378493358686254),(904,11363577188362450542617),(909,131407076245678),(913,11437508280944943357974),(923,124826092412252981700476978),(935,3791296845040390002765814717956572204096831517),(960,1121526613840388293),(969,1819522427433730106),(972,139102986404027),(993,15973728446),(994,1121500773102297238),(1007,22972247214609227875139588),(1008,1751936540138848260),(1009,1769950938648330244),(1010,1787965337157812228),(1011,106115489980583),(1012,1751958533056086060),(1013,1823994134176776196),(1014,1842008532686258180),(1015,959366236768223379),(1016,15385327684401389543444),(1017,2089320948503085798942478038278166),(1018,3514653),(1019,3547445),(1020,124825944559043676800860182),(1021,59489889687644719326815724926044258311),(1026,3514641),(1027,3547409),(1028,27038940069582819646691275389140667763030266888198),(1029,56831149707673279064043743775665086472),(1030,163424406791147737239764647940),(1034,2629913),(1036,3514649),(1037,3547417),(1040,3318043),(1041,3350811),(1042,689132664120836148),(1043,3547421),(1044,869299194304913561),(1045,3547423),(1047,144294679154210597108698960016868626284550),(1050,3219749),(1051,3252517),(1052,544731097528038496678720028696),(1054,3350821),(1056,3252519),(1057,3285287),(1059,990898033041309792),(1062,3481897),(1064,3547433),(1065,990898029215875124),(1066,14646976032994075500562),(1067,1783483730447679532),(1068,37272083048782234036689458444906552169246887526404),(1069,1819512527466643500),(1070,1842030525603495980),(1071,14352044320389790793794),(1072,14499618272979467206722),(1073,14794766178158820032578),(1074,277330607695589446404865884176),(1076,14942340130748496445506),(1077,26643054691),(1078,76171071275208273185276037),(1080,2531609),(1083,231980319633815929411054522488411987144528029234020356),(1084,2548009),(1088,3547447),(1090,1121518367436087446),(1093,8121049153),(1095,3350845),(1096,58035117751975800247599132),(1099,3350847),(1100,756685010740740136),(1101,84628054247701536751951879),(1102,93694961046367352297668639),(1103,3547457),(1104,3187015),(1106,3285317),(1107,3318085),(1109,2150187984958800258232302042628102),(1111,891803993201492040),(1112,6936995117115683642772042845691976),(1115,136904768684215),(1116,3481929),(1117,3514697),(1119,8634116662475879710870),(1120,1801508028924248122),(1121,14610298737421724516418),(1122,1837536825943212090),(1123,900800198816596040),(1124,864771401797632064),(1127,103064763441275221303656456),(1129,3514709),(1131,2393611563733162676467502080507924),(1134,1139547609419489461),(1139,1134987379439861884),(1142,14757827656764711616542),(1143,80273342496880),(1147,1107989974220185750),(1148,3514721),(1149,963850593599782998),(1151,819735405523927094),(1152,981897982155882520),(1153,80273342496864),(1154,810728206269186100),(1155,139102516682909),(1156,139104194404535),(1158,3481959),(1159,7933005268139679883414),(1160,1531272257522393141),(1163,569517707998579924663146971289),(1165,3481969),(1166,869299743522979870),(1167,84931208287543697500405808),(1168,144296839210555928168030771995941166981159),(1169,7084373967159050666048),(1172,139104731644094),(1176,3434472669205577010997255577311419464090288134),(1177,1117012568181407864),(1178,887309742174822532),(1179,9150409303414520447096),(1180,93694961046367352297766943),(1181,3416445),(1182,8560329705973257527462),(1183,9224421502574499651762),(1188,120960709206217),(1189,11274821672),(1190,1022574140041488761575499587634),(1191,900799097895395409),(1199,117111478493331),(1204,11437274089914821238809),(1205,8560329705973257527465),(1212,76472749314288267501494429),(1217,13872496536164938457144),(1222,869278299288141848),(1223,103669742742809814099181590),(1230,17613609726801645310645872814238875652),(1234,137455665397950),(1239,1107991623487602838),(1248,7969961830873688367239),(1249,139102650753183),(1250,8117436686676624883865),(1251,75264118746180302954217619),(1252,16980222140),(1253,103366404595866019574505497),(1254,9076766449452570189865),(1255,544751954634774214710833627164),(1256,1032468592268291441402105470996),(1257,1139537164461859022),(1258,626468389160148870803238396049),(1259,1022571721747150195846537592854),(1260,1053948427958984857),(1265,2454463747326441678224943078383636),(1272,56830784621826346681037256820187799574),(1278,9335043399330006728732),(1279,99517144924307),(1286,8117436686124653641756),(1291,1491011),(1292,1053942930065424534),(1299,15089756444154457636868),(1304,8486403092793753395252),(1315,810740302977540228),(1316,76473634888614243275817118),(1317,68629589682920954548049281259753914418),(1319,12618117933655130808342),(1321,138004749852849),(1322,100617462030484),(1324,103367511535625029246705686),(1326,1116972980930379896),(1328,118210453307551),(1334,108203399286036679835312166),(1341,812120101089506725772310945809),(1348,981902380337037398),(1354,119989097627488584571437060),(1363,3457034753256759033989256753841620892648874025),(1365,693273021577830168731614085127),(1367,3300651863796167059305212275133599084837912580),(1371,103366958043230825345597513),(1372,103366958043227526810714191),(1373,1035927977974374454),(1374,117661972242521),(1375,846776247090651269),(1376,103367511432038939215175702),(1377,128655814025388),(1378,29319661174406345270697992),(1379,12618009843414641926169),(1380,11363739315200122454036),(1381,869294245831483545),(1382,972895731106570438),(1383,3383639),(1384,106115154362518),(1385,3383607),(1386,2547993),(1387,19607897943394122334570776875350802452),(1388,693272719272588296476533399572),(1389,15973728467),(1390,19608019702233996569353263451172159508),(1391,12617996333166656643094),(1392,9335115471769868869780),(1393,93694961032856553415680031),(1394,16980476124),(1395,102762974726247580644745236),(1396,999917878962176150),(1397,972895731106177177),(1398,762606125262424593148619759641),(1399,11363568183911840456729),(1400,1062970470419103796),(1401,977365239832674376),(1402,977347095474798616),(1403,1121515614495309896),(1404,977365239832772680),(1405,16980345020),(1406,287233222348656069942127542292),(1407,869283249036984350),(1408,139102986444981),(1409,2892119),(1410,36573474423088291454156820),(1411,977365238222061640),(1412,977365238222078024),(1413,1126035161202827423),(1414,108504892776592999338098761),(1415,93998262389909286474366996),(1416,100616455315606),(1417,100617260621974),(1418,3416405),(1419,103064505213886385210654752),(1420,1049422284114690072),(1421,124522938512046053061689376),(1422,8560262144832222838920),(1423,1062973770363863209),(1424,103668968123693699798007840),(1425,11363577185613537116185),(1426,74357498236005668642955430),(1427,7084351452459381030966),(1428,933433389199311043900706537479),(1429,9961593105315117785094),(1430,16980476092),(1431,7121168378863580069916),(1432,135802303979668),(1433,1053948428160475305),(1434,8006697660043565269044),(1435,2040040),(1436,93696104703966975552249871),(1437,262470492037476332793191841836),(1438,1053964370877759660),(1439,16711876791),(1440,117110606307475),(1441,968384434159108228),(1442,1139548159443738805),(1443,7822288778748223979550),(1444,1072132547803592818863674662937),(1445,544742282195181600853513895964),(1446,1139548160316113061),(1447,990910129817165977),(1448,104465887019158),(1449,855784545856962695),(1450,1107989974219931795),(1451,1139548159443640477),(1452,1139528917520195737),(1453,1053947328648847525),(1454,3416373),(1455,84931318742799567664070676),(1456,2793781),(1457,103065206019002957306298388),(1458,19275591001400993670928681107156402196),(1459,977365239832690760),(1460,1139511323186667668),(1461,855784546259771542),(1462,16712007896),(1463,1785062519713513823478733091405844),(1464,9297843613625530097688),(1465,725165861937872960),(1466,725165861937872926),(1467,3088725),(1468,3383655),(1469,100617260679318),(1470,54172044679000361373051270024059551785),(1471,2040024),(1472,8560158544446727987336),(1473,103367622126017478889357334),(1474,972894631594893460),(1475,7822320306140880773172),(1476,1044959372391325892),(1477,7822320290747717984280),(1478,2531625),(1479,1044959372659728548),(1480,1121531562716471497),(1481,93091568128783305247465492),(1482,711652310518341665),(1483,89466598545432033873960998),(1484,139104731644126),(1485,2096542207671053905721006649448592403062715895584928088068),(1486,103366375415981),(1487,9298212983020935807172),(1488,1139539361270243502),(1489,100617461989524),(1490,1139538264241840324),(1491,93696104730989123407880230),(1492,106115020243117),(1493,9224412492627606724791),(1494,3514711),(1495,2810167),(1496,84931392655893696445202454),(1497,262470492037476336092465086468),(1498,8633932011042128601238),(1499,127558517030949),(1500,9335160511064878760114),(1501,102762273731957281459183645),(1502,138548666441752),(1503,16712007911),(1504,16712057063),(1505,117656133574742),(1506,1315079681783144452),(1507,98964435902516),(1508,105561505669184),(1509,136904768676053),(1510,93694961032856003525468185),(1511,16845750444),(1512,103669742715787666243502102),(1513,1053948427489239197),(1514,810733700538114069),(1515,693273020434064477219409018897),(1516,8633945524590527905937),(1517,103366375415972),(1518,812122821504678280811744927752),(1519,102763306749625409193877524),(1520,8560307183028324827285),(1521,99517748904069),(1522,7084401004151520624668),(1523,864791196093325337),(1524,93090424309049696622772249),(1525,99437395542479395497361416),(1527,756683907134595081),(1528,1139538264241578148),(1529,864776896871931929),(1530,1866199586675050582155596822396948),(1531,841834289141892124979080306756),(1532,56497301374353818056886856690868830228),(1533,17281748935912820717348933904443293704),(1534,215427259092119380839597547540),(1535,1785067471473744751977227037753366),(1536,19275672138467955724196192034754838548),(1537,2084439384913644601597975004565513860915542125198881136661),(1538,123314344747336099095494722),(1539,864791195288018969),(1540,100062068219958),(1541,6715326459403781218327),(1542,963875880957648982),(1543,93696104703966975753502742),(1544,1044959372659425413),(1545,84931429423264009921380372),(1546,990910679572709509),(1547,105565196656692),(1548,1121531562716471449),(1549,136904768675993),(1550,7084261340878643585047),(1551,8191327264458348617881),(1552,105561505800288),(1553,972895731307806868),(1554,18777130473263230519975806581998821396),(1555,732891938021772498227228360729),(1556,732894658104826098746225115161),(1557,16711876809),(1558,108203214782563847118676038),(1559,139102516584605),(1560,8633945525689905315985),(1561,841837009925958029095454613524),(1562,609123930057148854216512536616),(1563,16711999704),(1564,1139516821349040301),(1565,1139539361538678944),(1566,1053948428294553745),(1567,139100369068205),(1568,812122821762932697843678453768),(1569,7084351412871190749207),(1570,1035937876733272169),(1571,136904701427878),(1572,963857191877664901),(1573,109957673000977),(1574,9076667379609771442320),(1575,8818412966426128416912),(1576,9150553435095270719608),(1577,869298644079460476),(1578,1040432131183288470),(1579,1053948428361777309),(1580,1121524414615560345),(1581,1053948428294545553),(1582,2231322579062941979623303044972566),(1583,2040039),(1584,1121524412534292534),(1585,1107994922022486151),(1586,74960337616136971368841336),(1587,8376927351593283010995480424947750),(1588,1116958685332824105),(1589,139102919237789),(1590,869295345209041056),(1591,8633945521841279074461),(1592,135255903682739),(1593,139101979844796),(1594,139104731250799),(1595,972865490711134341),(1596,9076667379610442653856),(1597,6896645719727638112269359454502980),(1598,9150539889658148102169),(1599,2089320948503085798942478038278175),(1600,3088727),(1601,13909268418326325411862),(1602,990909030103941189),(1603,1022566885453503851782761398294),(1604,106115154460838),(1605,103366240837765),(1606,8523251546600475107475),(1607,106115154485398),(1608,113945538557683450266664980),(1609,139103120580767),(1610,963880278937100359),(1611,1139516820744831124),(1612,968391031363379333),(1613,1071983718196297894),(1614,124807187701924),(1616,812122821762932697843544236040),(1617,124806717800596),(1618,968391031027835033),(1619,1126035159524974767),(1620,17282053251296826546201529867038933014),(1621,819742001116930071),(1622,1108016912255041711),(1623,139100503294127),(1624,1107986125795221654),(1625,1139539361270259893),(1626,1040435979809628310),(1627,105561505865792),(1628,99517748945029),(1629,869295345141809302),(1630,1053942930266751126),(1631,1139531664621674661),(1632,1134986279256465449),(1633,9150404799263056273449),(1634,1121500773102297223),(1635,1906761930002459846718472539512863),(1637,1139541563313414316),(1638,1139539361538695328),(1639,1139539361538744494),(1640,1139516820879024281),(1641,102763306749625409194074141),(1642,1135011022027219100),(1643,262468981064678267941168398340),(1644,846786653983331405525146026057),(1645,812122821762932697843678650385),(1646,869295344537821334),(1647,1116992775226073129),(1648,1116992766971650089),(1649,1139548160316375237),(1650,1116991673835397161),(1651,1116976274297233449),(1652,16912425025),(1653,109959283810345),(1654,100617461948569),(1655,9297978755151536250903),(1656,9076852048635373125791),(1657,16712007863),(1658,812122821762973238486863740936),(1659,1866199586675050582155596822380552),(1660,16711868629),(1661,2150190453584585897409895756611588),(1662,139104731513022),(1663,1053948428160475281),(1664,28317776302989068642133190450579977017154502541316),(1665,8117436687227991064630),(1666,123314603042287727034376258),(1667,9261373529272213880982),(1668,1135023667215736916),(1669,58035191665068833410031680),(1670,93696104726487173115076646),(1671,9150454357554480742416),(1672,93696104730989123407626259),(1673,139104999932077),(1674,20106967047813607907177496640575815688),(1675,139102650876063),(1676,136354877857879),(1677,106115690315806),(1678,9150589481488167305336),(1679,9335169512215812751480),(1680,157906306158329487247986210662206088093716),(1681,846776247694557221),(1682,139102650900639),(1683,9187469458837173674137),(1684,65289669037080275546341511),(1685,139104999809212),(1686,9335169512214873211000),(1687,972895731106570441),(1688,9335169511116435325048),(1689,981897982156210240),(1690,767558489734897463723628347399),(1692,693273021061321334668216442902),(1694,767558489956262898957153460249),(1695,32038895686789422668677150),(1696,990910129817329812),(1698,1126030763626258622),(1699,138555109671032),(1700,70729281737441757120159897),(1701,103366375415956),(1702,9076798001594171465878),(1703,886400735498763035597200875593),(1704,59489240650537402473281080076882337830),(1705,11437233557518913232918),(1706,139104194715838),(1707,1004420927289032734),(1708,108203214755541699262603271),(1709,9334921795542864658580),(1710,693273021504043192437245681669),(1711,869298644079050780),(1712,1139516820879220884),(1713,113944505377854945593819144),(1714,693273021577830176428195479560),(1715,1135029716073283614),(1716,93698798207825464135139366),(1717,11732683208822041722910),(1718,139104932970718),(1720,139104060186805),(1721,1139516820879220900),(1722,106115490046128),(1723,1139537714217492639),(1724,990891432146198592),(1725,990910129817288852),(1726,812120101089506725772310945817),(1727,812120101421584151194838286344),(1728,693273021061321334668216442900),(1729,732891937394475107831146151941),(1730,968378385771700374),(1731,76170185763930494244798588),(1732,128452205509049651562856456),(1733,84930876002923001273417736),(1734,9334921795540850966582),(1735,767558489734897463723427094553),(1736,76170370389032406965518484),(1737,139103053652156),(1738,70730204196258027646017668),(1740,4549814823795215706718070919808102895198945284),(1741,959372835784401053),(1742,732891939128536614101445804040),(1743,2941239),(1744,1785005566613209172068741805162504),(1745,1785012994253444884350391602585608),(1746,1121517267924459668),(1747,93996048654502607250948104),(1748,138000857333908),(1749,9076798001593969074199),(1750,9297978721614351212598),(1751,125731864331660682236395552),(1752,869294244556046352),(1753,108202698242201285109932073),(1754,119860593524848),(1755,959376134184804486),(1756,12751593567),(1757,7969952822025031950483),(1758,16912228417),(1759,16913006689),(1760,1126035162209697998),(1761,7895918079571503816727),(1762,102763306749625409193877529),(1763,1117002665260949529),(1764,93695551342177711003418671),(1765,767558491468895913001336619015),(1767,534855084371945943980223701127),(1768,9076653868811560542377),(1769,120411020517574),(1770,1139534964633034930),(1771,9297717489193711812632),(1772,1121527164670107874),(1773,981902380739747991),(1774,8560113501852780404871),(1775,16711868569),(1776,11275313192),(1777,104465885880343),(1778,7969898762884168753285),(1779,124829818654540477128917062),(1781,92367097700392),(1782,1134999472658194472),(1783,11275280424),(1784,19608344260406572436277187413438677014),(1785,7785431306752970793092),(1786,136905708208329),(1787,1035950523265114246),(1788,954862087519248519),(1789,108203214796074095909396553),(1790,136905037242564),(1792,103367622112502831582208031),(1793,262472306053458110236139733022),(1794,972865490711117959),(1795,103366958002694580072947734),(1796,9334921799940239065116),(1797,135805256892580),(1798,139103120638135),(1799,7121298993149721706653),(1800,756671264898752552),(1801,117110136520837),(1802,19608465930102068645621777045735596052),(1803,9076770979996407218326),(1805,103366958029716727928627222),(1806,990909029500231833),(1807,131407076384942),(1808,108505445994246182942326806),(1809,1022574140041488767624826994738),(1810,136905708183753),(1811,103669742931986839857840166),(1812,995415378645082268),(1813,9335052405971721043998),(1814,16711868617),(1815,1053964371548692637),(1816,139104932839614),(1817,93696104843579114092019731),(1818,99517748977797),(1819,122058542817455),(1820,70729281750959153810415793),(1821,812122821762932697843678519313),(1822,100617462063261),(1823,1648378493358686247),(1824,831924723608170158329017245737),(1825,12655011427300108050488),(1826,113945612182512014228504598),(1827,1126036811544150194),(1828,990910679573217413),(1829,9187586551877662736536),(1830,887312492832915590),(1831,693273020434118520415205924886),(1832,693275741697858329887904022548),(1833,16712122473),(1834,12544222866020157857817),(1835,103065206037019005284663316),(1836,157907136925826858865183452082500087816212),(1837,2454411748102172688156673689665565),(1838,36573843389496063554945046),(1839,8191210148874247463062),(1840,136903493345433),(1841,103366241099924),(1842,762606126184779812882075762717),(1843,8523368657784919343254),(1844,8560239617486827618436),(1845,1139540462862344349),(1846,7969862721992052097172),(1847,1139548159443738781),(1848,130855776796831),(1849,16980123821),(1850,1139516820744765464),(1851,4138096883630202113681146359382149),(1852,16980082861),(1853,9076770979996205965462),(1854,136353804632183),(1855,1139545960554815687),(1856,136905708183705),(1857,616563660990074482535658275016),(1858,972894631594926228),(1859,1040450275608510671),(1860,7969862720892540469396),(1861,9076798003793396162695),(1862,8006742712535601127577),(1863,1121518367436087431),(1864,103366643851433),(1865,9076770979996205637767),(1866,16912425057),(1867,1126036811477139662),(1868,8560081976655523029127),(1869,930967483902603376592316440617),(1870,1139516820744904852),(1871,70126220906298579530875015),(1872,1044962120633229447),(1873,139102986444957),(1874,93091568025198314727579668),(1875,869294245227503764),(1876,711654512695975969),(1877,999917878961578119),(1879,127558852575396),(1880,19275591001400993670946697155134767124),(1881,14027448510),(1882,65289669010057028514816133),(1883,138554371571901),(1884,1040435979809603750),(1885,252563344724350999821138575364),(1886,105561237233728),(1887,7969898751338826875015),(1888,591805464962424588981524570308),(1890,7932955736241568268438),(1891,1139514621720789020),(1892,127006882062505),(1893,1067469673342738564),(1894,15089819494550180372486),(1895,126451958227017),(1896,113643491687322916674248729),(1897,1022566885453503855081363529753),(1898,9335178529861501706414),(1899,9335047858390890127381),(1900,693273020434118519865450110998),(1901,16040902799),(1902,693273021577870709375000322056),(1903,12027736547755672788998),(1904,9334921800490868269209),(1905,977398225181523992),(1906,20106967047813607907177487843408920596),(1907,4482781464206317953657673066651670),(1908,136903493492919),(1909,16712122537),(1910,16711606441),(1911,1121515609998917656),(1912,92363339276341),(1913,255044967753976253774043537433),(1914,137454457438398),(1915,262463237744553761983627837444),(1916,9298059812248247607377),(1917,74356907868128918665355417),(1918,1906764406487444022121956890583060),(1919,119860593524832),(1920,74357719556396108056346774),(1921,869295345141883030),(1922,529893651406141811864989008023),(1923,93998336402091954316001318),(1924,116010624778388),(1925,262470492037476332790507159556),(1926,2039977),(1927,1139538264241643693),(1928,113945095673670252974342152),(1929,106115422920873),(1930,693273020434010430175254290440),(1931,959382182840967316),(1932,16711852185),(1933,990909030104375444),(1934,136904768659657),(1935,113643491678315717419524149),(1936,7626485628130126933109549048455221),(1937,1139516821348810909),(1938,614082944839078682571887001748),(1939,1044931881915957381),(1940,83571004678168),(1941,16644243480),(1942,71952842199211978329579463414175285270),(1943,7646760607675248525644175455338518),(1944,139104060407987),(1945,1116991674909917241),(1946,8744747577974843482260),(1947,968389931113570457),(1949,245138425051357206955090681877),(1950,19608019702233996569393809042360705044),(1951,864795044384989340),(1952,8121090113),(1953,164713947460441350224453671857334356451332),(1954,119687567288493311217205314),(1955,75566940595983957592826028),(1956,93090424349583742737989661),(1957,138551350993009),(1958,17614096571487847391846150224063021060),(1959,990909029500002437),(1960,11437373172956055117849),(1961,20106926453279003920856112278397984788),(1962,32040297801484556246286402),(1963,17282053251296826546188019068156821535),(1964,767558491468922935149192454185),(1965,981897982155628657),(1966,767553956484439344097144332313),(1967,693273020434019437374643249160),(1968,130869466852455905547681800),(1969,886400735498763035596462563379),(1970,137455665529022),(1971,1814565272835278802120603007925762174121478300474911277060),(1972,74357424264358147099312296),(1973,1062179152141161841785389129750),(1974,3791284590056364263554365459605299640850759684),(1975,2515281263158786803703400460992540),(1976,7969961830870668173448),(1977,732891937394529156525574914053),(1978,71952842199210164903807937833893027878),(1979,968378385771577497),(1980,8191327264457341788313),(1981,135802303979684),(1982,105181121531399714988720156),(1983,8120959041),(1984,6678423998692394975260),(1985,12885893216),(1986,6004316231097974687095264643186692),(1988,49187399129987718734583325122975825926),(1991,732891937947944985687117332487),(1994,1000343805319901705229530447876),(1997,3300910509964962717885223335778096046315454468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613595,get4 s2613595 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613595 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c3168641108d 0x323a05dc33d1596 0x2ec2b781d5825e 0x281c4b98a391442) (w 0x22444b340bb80a2 0x211e6478a2c889f 0x5a448c27b0d71 0x2b2c019810b02b6)) (q (w 0x340c19e8d4b139e 0x1442278d5f131a 0x2ec31c86370c5a 0x273e05c83ad073a) (w 0xe14213842d0571 0x28344fd4a2f856e 0x18dc31c89cf141b 0xeb41ce80bb0c5a))) (q (q (w 0x323c51449cf8172 0x4bc5078a41147f 0x2ec4e7856f0faa 0x2e605c83ad073a) (w 0x404319863f1e15 0x273e00e8d828177 0x2fb600e8025052d 0x1cda64fc33d16f5)) (q (w 0x1422377c6ef0dda 0x1bbc39b80bb094e 0x115420b836d0f26 0x18cc0de81b90ae6) (w 0x4043f587ed0c82 0x1bca0dcc045019e 0x73c79a81a70d0a 0x1ed44d68a3b043e)))) (q (q (q (w 0x1e547638e0104be 0x259c522844f1316 0x174c2d8849b01d6 0x6f612b85730ebe) (w 0xdb66af8d4b1459 0x2882379c47f09e9 0xc3c42b47939ac2 0x182c03c8902861f)) (q (w 0x35240c9818f049e 0xd041b389b7044e 0x93e15b83ff06c2 0x1ed611e83df06a1) (w 0x332611e82bf06a1 0x2aba69bcf3b0e6d 0x10144cf4aaf804e 0x132c2508f889a77))) (q (q (w 0x352605f806e9a87 0x27ea6b7c63307d9 0x21047c4444f889e 0x210614988571242) (w 0x248655c8ab71765 0x2bea1b6c36d1425 0x360e15b899f07f2 0xc4414a82ed0e41)) (q (w 0x1f746c18ce885db 0xcc442d82df05da 0x18cc31887370dd2 0x20bc264846b0c2e) (w 0x8f415d87df0942 0x24942b9875f0ea2 0x24ac48d892f10a2 0x144c31683a71306))))) (q (q (q (q (w 0x1fb44a089130fd6 0x18cc6a187de8c67 0x214411c87e3107e 0x164c2ca8513125e) (w 0x1143a88927162a 0x260c4928acf0b62 0x39742b9875f0ba6 0x2bec54d4633874e)) (q (w 0xd541ea87a71b07 0x365e31683a70666 0x1fa442088871add 0x1e9c66482e108a2) (w 0xd4414982970662 0x18cc11f802106ae 0x365c02285130472 0x1d7c4928acf0b62))) (q (q (w 0x249c58a85930b2a 0x21443fb85730ba6 0xe9c72e8983125e 0x222c51e46338ea2) (w 0x1bbc3ba832d135e 0x24943af8633144a 0xe9c4c18e5d025e 0x26ba319c5730ea2)) (q (w 0x127424247a78eea 0x2384472885f114a 0x3d523f4c5130c86 0x1a0a452c49d0942) (w 0x12145d988a3094e 0x1fa43d28737114a 0x21a452546838a26 0x2e2525c49d114a)))) (q (q (q (w 0x1c82319c0510c66 0xaac26c870f0516 0x190c46285190a1e 0x1cdc3d086170fba) (w 0x15cc24e84a11e76 0x250448c88e90206 0x11aa6b7c34d0b1a 0x1e8442c8737094e)) (q (w 0xe2a3d0c5730c7a 0x101450a4d978eea 0x387c4944dcd9312 0x1ecc6e687750f82) (w 0xbd420a8de98f2a 0xa54390806f0166 0x214411c82df0622 0x37fe18083808167))) (q (q (w 0x1ecc1588dcd1996 0x37a615b87951bd2 0x2cc20a83c310ad 0x1a8411c87e51bd2) (w 0x19e439b869b0d3e 0x1ebc37c86170c32 0x1c82059c62d0f2a 0x332a1e1c2830d46)) (q (w 0xadc21d4619856e 0x1a6c34fcde90cf3 0x2cc32184eb1d76 0x1ecc3d78dcd05b2) (w 0x1e843ee8a9b0f2a 0x8f41a6834f1ade 0x174c2b9875f0ea2 0x2c54492892f0206)))))) (q (q (q (q (q (w 0x246c49688bb124e 0x1fac1d389831256 0x2504474810501ea 0x2ce31682391d9a) (w 0x1a8618b831110ad 0x1c84351c5190dd1 0xa3c1338e3f054a 0x230a665c7dd0d42)) (q (w 0xd4a6f4c63d0c62 0x332c1988e01929a 0x3cec7c484cd1bd2 0x1f942b9849d0942) (w 0x3b344a089191226 0x3d408287e3107e 0x332e33c8d96899b 0x1ebc12b8dcd05b2))) (q (q (w 0x1a843ca828f0f66 0x22ba70cc7dd1536 0x387e428828f04ae 0x387c187c315061d) (w 0x21642538f8900de 0xcc470c863d0f92 0x40c2e98573065a 0x1f9424d8927162a)) (q (w 0x1f8c41f8ecd1282 0x133431680f5020a 0x1fdc495891b0166 0x260c492892f10a2) (w 0x1d443af8239074e 0x360e1ea8d8290b3 0x133442c83530f42 0x174c3af87510166)))) (q (q (q (w 0x24bc3fb8851124a 0x24ac48d8927162a 0x3d43f583a71306 0x18b411c8ecd020a) (w 0x266c4ec8a3c8167 0x133615b8977144a 0x4bc0818f7f0166 0x1f5c7a040b3808a)) (q (w 0x1ba4176885690b3 0x1cdc3c687910fba 0x132479d847f1186 0x8f42b9849d0996) (w 0x63c4bd4e19869a 0xbcc14a81ef00ba 0x33ec35382f105ce 0x1ea43c7872f10ae))) (q (q (w 0x20ac428812f0fba 0x20345bc893b125e 0x145427684cd0fca 0x163c3ef84eb1d76) (w 0x1143a88927162a 0x2b3c2d882391cba 0x1d7c2e98983124a 0x1c2c39042e78ae6)) (q (w 0x2882179c6a110ae 0x387e51c8e730c32 0x1e543d9869f1b99 0x288433c84608d3f) (w 0x1bfc34f8a390f5a 0x1a9c18586810d2e 0xf0c70f87070e42 0x1a6c17387c91536))))) (q (q (q (q (w 0x13ac28685151d76 0x8f41a78e190fbe 0x214409780eb0476 0x24ac48d8b79125e) (w 0x244c08280f50fca 0x8e40228ecd1282 0x16c4059858f08fa 0x39743af8925159e)) (q (w 0xe9c4c18927162a 0x13342e987510ae6 0x33ea1e1c1031efe 0x3aec26682e707b6) (w 0x2c542c787df09d6 0x39740228751124e 0x249456785b10472 0x1d7c2e983a71306))) (q (q (w 0xb2a34fc7dd0ae6 0x1454147869f07ca 0x20fc6a187df0a2e 0x11449788510fc6) (w 0x1d7c4928acf0b62 0x2c542c782391cba 0x15cc1d38983124e 0xb2e3ee85d30ea2)) (q (w 0xf6c149830f00dd 0x13343f282e70d3e 0x8e43f1883f1a86 0x1d444938b150b1e) (w 0x2b3c2d88e5d008a 0x15cc3af85d3124a 0xe9c4c1892f10a2 0x292173c2cb0fba)))) (q (q (q (w 0xc540d18421043a 0xb2c17382a7054a 0x200c449880d1056 0x13ac3f28831103a) (w 0x20fc6a187df09da 0x11449788510fc6 0x1d7c4928acf0b62 0x249c58a858f1cba)) (q (w 0x1d442b983a71306 0x3802052c2390ba6 0x1a8403783310906 0x387c3838721063a) (w 0x145405287c91536 0xf0c6a187df0a1a 0x24bc3fb885101d6 0x25043f2892b1236))) (q (q (w 0x1143f1883f1d9a 0x163c11c80f5020a 0x249456785b10166 0x249c58a8e5d0ebe) (w 0x1d442b983a71306 0x40c7bf84cd0ba6 0xb840378292814b 0x8e43f28857061e)) (q (w 0x8760378f888167 0x29631980510149 0xb2e25084cb155d 0xb9e4fd8c9f1429) (w 0xc563c783dd0f51 0xf0e19e8cb306c1 0x56c0a88be31205 0x28e45038c8f067a))))))) (q (q (q (q (q (q (w 0x2947bf89731442 0x29631980eb00a2 0x7721eec4eb1ef9 0x772175c2e905d6) (w 0xbac14782e505c6 0xa52172c82b10a2 0x2cc14742eb9a92 0xbaa059c23919f6)) (q (w 0x11ac71142eb8472 0x164c2ca8513105e 0x15cc19786ef0ba6 0x108625087510ebe) (w 0x120e5d3828509b1 0x231432184170a1e 0x15cc79d87370c2e 0x13362c688e9065e))) (q (q (w 0x18ce147825910ad 0xd4c22883df07ae 0x2ce417a4451865e 0x2c4186841904b2) (w 0x1cdc23f882f0f22 0x10842668f3b0b1e 0x174c24e84a10e1a 0x22ec4938b151102)) (q (w 0x15cc49286ef125a 0x24643f587510ebe 0x24bc3fb8f490fda 0x8f4197839d1306) (w 0x165428987de899b 0x97c43b469f8b26 0x13ac1ee8f6c8e1b 0x1c3443bcebb0f5b)))) (q (q (q (w 0x114411e84cd0d3e 0x174c3e687d71e92 0x24bc3fb88511102 0xcbc3778927162a) (w 0x15cc1ce8983124a 0x23a43f287510ebe 0xee446244518fda 0x34dc449c617099b)) (q (w 0x174c6f48d6f06a6 0x24bc3fb80510472 0x24ac48d892d1176 0x260c492832f0dde) (w 0x1d443af8573073a 0xee442b4aaf893a 0xd4c39b8259057e 0x38642358293052e))) (q (q (w 0x1084557858f0996 0x1fdc42885d30942 0x246c4938b15125e 0x249419786ef1256) (w 0x1d7c2b9839d1306 0x244c3f587e50ea2 0x8e422887ed1282 0x1d4434f4aaf80a2)) (q (w 0x25fc6678afa9673 0x3a8c4cb4c9f856e 0x2f4c4ae4d379536 0x11926a1c2b712b6) (w 0x2a6c4cb8227080a 0x28e26a1cd43136e 0x1bbc31687a11a6e 0x1d443af8925065e))))) (q (q (q (q (w 0x40c22887ed0fd6 0x249c58a8aaf1672 0x14411c839d1306 0x28e23d0c5730ba6) (w 0x29c175830b1a86 0x1bbc3ee82f30556 0x200c3f689410ebe 0x8e43f288310432)) (q (w 0xbc405842f3882a 0x1ea4397878f0d4e 0x3aec12f8f5905e6 0x13ac28685150a2e) (w 0xd3c3d0858f0fbe 0x21444408147047a 0x246c5bc893b100e 0x249419786ef1256))) (q (q (w 0x40c22887510ebe 0x249c58a8aaf1672 0x5241ce8983125e 0x174c02882390286) (w 0x1a8414742f38ae6 0x97c43b472f9a1a 0x23a43f287dd0e5e 0x11aa397c7ed1282)) (q (w 0xf6c1f287370166 0xcbc377872f0f46 0xbcc1a982390fd6 0x11445578b390206) (w 0x50c02882390ba6 0x1fdc42888810292 0xcbc4938b15125e 0x15cc1ce8983124a)))) (q (q (q (w 0x2b22059c7510ebe 0x18ca179c105047e 0xd4c1ef83d7061a 0xa145d3430d865e) (w 0x143c1de848287af 0x163430b8643118a 0xa521efc10311d2 0x2c412c8ba705c6)) (q (w 0x132c23f84f50f22 0x15cc11e83df0b1e 0xa5a1efc49d065e 0xfb42c782bf0996) (w 0xf7c1a983b91126 0xafe081832f0ae6 0x37a43c686f30b1d 0x1bbc79d8737057e))) (q (q (w 0x12744448573065e 0x1fb447487ac857f 0xbbe17780a687bf 0x24bc3fb82f30165) (w 0x2a5a059c39d1306 0x2ec2c784c90e42 0xa9415482c70e1e 0x15cc3a88243178a)) (q (w 0x246c4938b150ba6 0x24641ce89831256 0x1fac24e883b0fda 0x114625081490286) (w 0xdbc2c786ef0175 0x120e14b828f0996 0x11fc39b879109e9 0x2ec42b858f066a)))))) (q (q (q (q (q (w 0x3dfc3ee83111526 0x11ac3f689410fca 0x114424184a10fd6 0x2cc05c8f43093a) (w 0x249c58a8acf0b62 0x50c0a4892f10a2 0xe7472e8983124a 0x174c0288239014a)) (q (w 0xc463a8875f0ae6 0xc4418983170fb9 0x21443a884510906 0x3d0c4938b15125e) (w 0x1fb44a080b30172 0x50c02882390292 0x2b3c2d8849d1cba 0x2941ce8983124a))) (q (q (w 0xc462b9875f0ba6 0x1bbc39b878d0e9d 0x163c2658f8506de 0x1d4423583110c82) (w 0x249c58a892f10a2 0x20ec05980b91e86 0x14411c81430fd6 0x16c42508e5d0292)) (q (w 0xe744c18925159e 0x15cc3af85d3014a 0x1c840dc87dc8623 0x14dc3ef86e90b1e) (w 0x97c75d8edf09d6 0x22cc2b98243051e 0x20ec3f689411226 0xc4e0a481430fd6)))) (q (q (q (w 0x69403782090389 0x1f7c27584ed1ece 0x1d7c3a881b90b1e 0x51c49285d30ae6) (w 0x24bc4138851113e 0xe744c18927162a 0x5240a187e5103a 0x63c4c641b98472)) (q (w 0x143417581ef1472 0x97c02e858f0fbe 0x3aec7b380a70176 0x21440a3812f0ea2) (w 0x249c58a892f100e 0x260c4928acf0b62 0x3ac2b9875f0ba6 0x50c3f288031e86))) (q (q (w 0x8e41ce8e5d0292 0x14c429b87208413 0xb140dc87dd0412 0x1fb44a082c3058e) (w 0xa9415381430292 0x16c47a183130552 0x24ac48d8573159e 0x227c4288927162a)) (q (w 0x39744c18925125e 0x1d7c2e98239073a 0x231439b41b98ea2 0xdbc75d846b09e2) (w 0xa9c0dc828f04be 0x214444f87510626 0x246c4938b15125e 0x249456785b11256))))) (q (q (q (q (w 0x15cc3af85d31306 0x50c3f587ed1e86 0xe7472e81490472 0xc6418e87dc8373) (w 0xaa64298a388413 0x163c31683139efe 0x1bc7b384eb0fbe 0x21443a881b90412)) (q (w 0x2e44938b15125e 0x249456785b10166 0x15cc3af85d31306 0x8e40a187ed1282) (w 0xe7472e814900a2 0x29b20dcc311014a 0xb0c15287a90df6 0x1bc187828f0486))) (q (q (w 0x3aec7b3831504be 0x1f7c27584ef0a2a 0x6e43e486410b1e 0x2c5449788510ea2) (w 0x3d0c5bc89271276 0x2b3c2d880b30172 0x1d7c2e98983124a 0x1fb448c87e50ae6)) (q (w 0x8e40a187eb1076 0xe7472e814900a2 0x1cda0dcc311014a 0xa961b98209877a) (w 0x28e4503824f1535 0x35e4505424f92e6 0xdcc1dd81c48623 0x2dc18783351a1a)))) (q (q (q (w 0x3aec7b3825f00de 0x16343ef84eb0a2e 0x2de11c87e5073a 0x162c3be8f7f049d) (w 0x51c09780510b5a 0x21445f6830b01d6 0x2cc05c81b9125e 0x1d7c4928acf0b62)) (q (w 0x2941ce89831cba 0x2172127c5d30ae6 0x1cdc465878f1c82 0x18c443584f510c2) (w 0x1364287824f1bd2 0x22ec0288239093a 0x9c2c78bed125a 0x97c12c8927162a))) (q (q (w 0x74149836f0dde 0x6e4012892f10a2 0x2b3c2d880b30172 0x260c4928e5d0ba6) (w 0x1d7c2b980a5073a 0x97c12b88b10ea2 0x24bc428801d0526 0x2cc05c81b9004a)) (q (w 0x1d7c4928acf0b62 0x2941ce89831cba 0x25ea052c5d30ae6 0x3a8c55640b38326) (w 0xd520dcc99b147a 0x20bc1998a4b129a 0x2892127c573114a 0xcb41978771135e)))))))) (q (q (q (q (q (q (q (w 0xc563778a3d153a 0x3014766824f0b29 0x12742b9862f0c6a 0x3ac09780b2862f) (w 0x132433f87d503de 0xc5418b85930b1e 0x4bc11c87510fb2 0x24b447c892f0fee)) (q (w 0x16c40228927162a 0x2adc72e875f0ba6 0xe9c4c18925159e 0x16b4263860b0ae6) (w 0x2ce3e5858b0efa 0xc563ef82bb1ee5 0x1bbc39b892108d5 0x8f444783ed0772))) (q (q (w 0xd541ab88a9114e 0x2b3c0018333090a 0x28942188d96862f 0x95c1708841147a) (w 0xd5c149832d0662 0xc5411f82f31992 0x1f6418b87df0576 0x4bc11c87510b1a)) (q (w 0x2eec49787f710a2 0x16c40228927162a 0x174c4c18925159e 0xe9c72e85730ebe) (w 0xb8631a862f0166 0x68c14782e504cd 0x68e4288331069a 0x23141e083bd03b9)))) (q (q (q (w 0x19f441581a30e6e 0x20fc3f2881d101a 0x68e11c80cf0fc6 0x1a8c12b8721115d) (w 0x23141de82a7174e 0x11ac0d1832f0e6e 0x2ae429885370a72 0x1fac24d8881074e)) (q (w 0x16c402280cf1226 0x68e11c875f159e 0xcc41a6830f0439 0x8e43f1883f0fca) (w 0xef433e81dc843b 0x87439b88c50782 0x33c3f5846b101a 0xef455341dd8472))) (q (q (w 0xcbc39b88c51126 0x14e40d1846b03ba 0x1f640dc8c051572 0x33c0828ecd0fd6) (w 0x18b431782e10b2a 0x214444082390ea2 0x246c49787f71056 0x249c58a8bbb1256)) (q (w 0x249456785b1008a 0x15cc3af85d31306 0x68e05983a71cba 0xadc5208ccd1451) (w 0x25fc04289588373 0x6e409785ad0efa 0x8e42c5880d03fe 0x41406780eb008a))))) (q (q (q (q (w 0x2160f787d50fb2 0x192417e8e711b69 0x101423287b30656 0x1e547398cab133e) (w 0x10540578ab31482 0xda40a38f59042e 0x2eec4978881010a 0x3aec28587e51062)) (q (w 0x7bc3ea87d909d6 0x4143ef850d0cfe 0x249456785b1008a 0x164c06780b30ebe) (w 0x2c542c782391cba 0x174c3a88573124e 0xe9c4c1892d11f2 0x1f2c02880a50346))) (q (q (w 0x1f640524085814a 0x31ec11589a2815f 0x6f46af898d08d2 0x174c2b98751141e) (w 0x24945678927162a 0x9414b830b0526 0x744c1892f10a2 0x163402887d51e86)) (q (w 0x18b405780850172 0x9605286390c6e 0x113c1b68b0113f9 0x18e40578025073a) (w 0x294028862d0c6e 0x9604280b901d6 0x1f7c0fb850d0cfd 0x33c11c82cb101a)))) (q (q (q (w 0x2902057c045004e 0x2632059ca0f168a 0x4bc0758a410326 0x1324305867f03de) (w 0x16b42c5877d098e 0x249456785b10fb2 0x249c58a858f0ebe 0x24b447c87510ae6)) (q (w 0x2e40128e5d1306 0x174c02880a5010a 0x19fc105806e8347 0x1f7c275850d1ece) (w 0x1f2c0d141b98472 0x3d0c05781b90faa 0x163c2d88027008a 0x214458a8acf11f2))) (q (q (w 0x249c492892d019e 0x1d444c18e5d125e 0x1442e985730ebe 0x9404280b9014a) (w 0x1167c08986804b 0x8ac6eb8d1b1e45 0x363450740af931a 0x54412988e68347)) (q (w 0x28b44238ba302b6 0x29044c681a31426 0xe743e587d50347 0x2e407587d9004a) (w 0x960528051010a 0x21632486511b69 0x1bfc3ba843b19f9 0xadc3ca87af1452)))))) (q (q (q (q (q (w 0x2acc316865b014b 0x6e6251824e8173 0x2c542b980b90b25 0x174c1d38983124e) (w 0x128c41740b98ea2 0x153c3e341bd88fe 0x110c10f8db503da 0x1dd4324865102ae)) (q (w 0x25ec514899f1376 0x1e5454b8661014a 0x3b320eec1030cb6 0x6f427a85b7028a) (w 0x198c07a857308fe 0x77455941ff8cca 0x2e602880250172 0x7765108c93136d))) (q (q (w 0x26ea10bc0411f1d 0xf4149421d9926 0x85e10b85b70086 0x290451489d9133d) (w 0x291a10fc2b712f6 0x2e2018c6970062 0x10c467e424f8fae 0x16da165c77504cf)) (q (w 0x2ecc3f681b9028a 0xd441aa823f0666 0x360c27a8acf0ae6 0x144c31682390cca) (w 0xcc467d86a685c3 0x8fc11e87330666 0x1c1c1a883551446 0x1f0c1ea87750ee2)))) (q (q (q (w 0x28e468d8afb19fa 0xb8454d865b0472 0x165430d862d16f2 0xb8654985730b26) (w 0x1dd467e84311471 0x27644d142e59442 0xadc522897f145a 0x196c170810305ca)) (q (w 0xb9602e829485c3 0x1d7c3a887d505c1 0x249401280510ba6 0x249c58a892f0fee) (w 0x93c05c83a71306 0x93e03084d68173 0xb8611e83e306a1 0x23842db81430fc1))) (q (q (w 0xc5628986430fd2 0x11aa18bc14301b1 0x96439b853b0d56 0x2c4460842109ea) (w 0x243f5869f0fda 0x24b41ec81b7062e 0x1bbc1798b791102 0x186c594875f124a)) (q (w 0x1654289832f06aa 0x15cc2e987510b26 0x2b2411e8927162a 0xe9c4c1892f0fee) (w 0x6e40a185b68633 0x197c7a28bb30fca 0x186c2898319062a 0x249c58a85930b2a))))) (q (q (q (q (w 0x24bc3fb82f3159e 0x1d443af89250dde 0x174c4c1832f1652 0x135a0dcc3a70ae6) (w 0x14cc1ef841707ae 0x23c433388c50a6a 0x1c3428487370c3a 0x220449c830d047a)) (q (w 0x22ec4938b1510a2 0x1d7c49286ef125a 0x1fac76681030ea2 0x2ca40dc80f50fca) (w 0x8e42b985d3065e 0x260c49787f705e6 0x97c75d430d874e 0x16dc18cc377062b))) (q (q (w 0x15cc0a3866503fe 0x1bea0ffc0f5065e 0x97c7ac86ab05e2 0x366439b8f3b08d6) (w 0x2de427884ed0c3a 0x24642b9832f0dde 0x1cdc1de88c4869b 0x2de45d386ab0a12)) (q (w 0x133439b436d865e 0x97c142850906a6 0x14ec1ef84d706da 0xcbc33385350a66) (w 0x2edc1a9436d91e2 0x1aac38584231a1a 0x1a6c12f8f590dce 0x131c79d868108d6)))) (q (q (q (w 0x18741a68d990e6e 0x2de41b684f109da 0x22543f58ecd0206 0x7fc23e80f50012) (w 0x2b3c2b9832f0dde 0xafc18a43bb8472 0xdb40a385b706ee 0x40c1978acf0ae6)) (q (w 0xf7407a87e51d9a 0xc341dd858f0c2a 0x2c5442888810efa 0x249449688bb124e) (w 0x23a408187510ebe 0xbcc01281b91d9a 0xcbc594892f0fee 0xe9c2b985d31306))) (q (q (w 0xafe02882390172 0x2a7a186c5af0631 0x2acc5208cab1aee 0xd4c5d382830e42) (w 0xaac1dc83bd0e1e 0xda42848737118a 0x1bea141c919065e 0x3d6435582f10faa)) (q (w 0xc342db828304be 0x11fc28685150fb2 0x19747a28c050b1e 0x1f9448c82bf0cbe) (w 0x8e40dc80f51d9a 0x2204012865b00a2 0x2de45678927162a 0x1fdc179892b1236))))))) (q (q (q (q (q (q (w 0x1d7c49286ef125e 0x260c1978b290ea2 0x2e41d385730ba6 0x1f043b88a908173) (w 0x50433341b98f2a 0x13d443087ed11d6 0x1aac14284d68507 0x2de44548509090a)) (q (w 0xaae49688bb124a 0xafe3ba84310f81 0x334c3e687c9043d 0x260c4938b150ba6) (w 0x14405c8573074e 0x128c03084d4843f 0x14ec3f682aa861b 0x16dc14181430a66))) (q (q (w 0x18f43d286830e6e 0x2b2430d83550c6e 0x334c56785930b2a 0x1fdc1798927162a) (w 0x1d7c49286ef125e 0x260c1978b290ea2 0xa0e1d385730ba6 0xbaa155c25f0d55)) (q (w 0x2c412c8ba705c6 0x1ff4197823d012e 0xd4a18ac2390fc2 0x1cdc3c783150f4a) (w 0x1f3410c82ab0a12 0x14f429d866509a6 0x18f46f485350a66 0x214444086370b1a)))) (q (q (q (w 0x24b445d8b79100e 0x1bbc4938b1519a6 0x3b343a8875f124a 0x3d43f0882d0fca) (w 0x174c1978b290506 0x1fdc17982390ae6 0x8661d38983125e 0x2c5444087c90699)) (q (w 0x1fdc17980f50fd6 0x2ca41418ecd125e 0x15cc492832f0ba6 0x260c49387510ebe) (w 0x1f2c3334315874e 0x1dc454f431991e2 0xbd420a87c90f82 0x8f414582850162))) (q (q (w 0x196c11c875f06a6 0xcbc3fb8881074e 0xa3a142c53b0a7a 0x216c12c8ba705c6) (w 0x1e3c142834f07ca 0xaac28487370f16 0x14cc29d848509ae 0xc5418c84eb0a6a)) (q (w 0x22a410c858f03fe 0xa0c07a8ecd0fd6 0x220401280510472 0x22ec5bc8acf10a2) (w 0x249c58a80b9125a 0x1bbc49787f705e6 0x2ca43a8875f124a 0x15cc2e98983065e))))) (q (q (q (q (w 0x3e6a05cc21f074e 0x3542db8e070996 0x2dea0ffc4850fda 0x86650a89671246) (w 0x8646448d0313f1 0x190c0df84530433 0xa5c43188e50c5a 0x19dc14982570472)) (q (w 0x8c19d83bf076e 0x6400180290042 0x20ec42288a303fe 0x1d7c434885f09ea) (w 0x2144567832d0472 0x144c30d892f104e 0x249c58a85930b2a 0x15cc2e987511306))) (q (q (w 0x844218f88837f 0x52c406880f0052 0x19942db86a501aa 0x1d7c0df85350a76) (w 0x2de456787330472 0x2c542ca892f10a2 0x174c2b98983124e 0x20ec7ca414b8ea2)) (q (w 0x14d4299824e837f 0x6fc4538869090a 0x52c0038001042e 0x164c2ca861b0a26) (w 0x24b44288b151176 0x1d444c1892f124e 0x8e42e985730ebe 0x35cc503414b959e)))) (q (q (q (w 0x6fe54d8a211472 0x240a0ffc6770049 0xffc0ba821f82b6 0x28e45488a071972) (w 0x7fc4b98a9b1442 0x1fb406680d51c0e 0x185428984f51766 0x14411c85d30ae6)) (q (w 0xeb419680b9004a 0x6fc1288b3c819b 0x5d615b8a21140e 0x702127ce0d1311) (w 0xcec27a83bf0a2e 0xfa2141c7ed0fd6 0x145c1648869111a 0xce406b81c10386))) (q (q (w 0x2bc68d824f0506 0x1f5433d8dd71482 0x209c0ba86610cba 0x1d44066859311aa) (w 0x14411c85d30ae6 0xcb405c80250cb6 0xedc0e140cd875a 0x2444a34283877e)) (q (w 0x221c117822710be 0xb241ea83e908c6 0x6ec06b81c10386 0x2bc68d824f0506) (w 0x19ec6eb8a41131a 0x198432e86770faa 0x165446a882702ea 0x174c2b98751019a)))))) (q (q (q (q (q (w 0x9432d80510472 0x3361d6832d0172 0x2e431681ff0551 0x24c0e040d7875a) (w 0xcec4108869034a 0x2bc68d824f0506 0x1f5433d8dd71482 0x5d441386610cba)) (q (w 0xc06b859311aa 0x174c2b98751019a 0x9432d80510472 0x24e1d6832d0172) (w 0x197c33281dd1535 0x196c0ba40cd8cb6 0x35e1d680b9004a 0x7040e182c907d1))) (q (q (w 0x21544108889034a 0x346c12782830676 0x19ec4138a41015e 0x375c2c988d50faa) (w 0x35c330865d03fe 0xeb40668093000e 0x174c2b987510296 0x2e4012865b00a2)) (q (w 0x2a4a049cacf065a 0x249c58a85930c72 0x266c2e985730ea2 0x25dc5568a2507d6) (w 0x52e3ea8aa4815f 0x282c057898301ae 0x35a057c0b900a2 0x24942c9898303fe)))) (q (q (q (w 0xcb40578093119a 0x24e2e985730ea2 0x2be0cd814101b1 0x20ea06cc2c7052d) (w 0x135c7c28485114e 0x14cc2db803d0086 0x16da0bac0010a6a 0x128c0308f850086)) (q (w 0x5d44348bb31076 0x99c4fd40018002 0x2d1450a404393f2 0x1d1439f8043067a) (w 0x284c19e8a2c8087 0xa4c12b82190086 0x1fb400c80290042 0x196c11c8667015e))) (q (q (w 0x218427a8f6f11d6 0x144c0008f7f0c5a 0x2c542ca861b0b26 0x1bbc49688bb124e) (w 0x249456787510126 0x2e44c1892f10a2 0x174c0288239004a 0x20e2021c75f0ae6)) (q (w 0x18b47bf80430cca 0x260c4938b150b26 0x1442e985730ea2 0x281a021c0b9004a) (w 0x10c06b8a21067a 0x19dc2c940438172 0x260c4938b150127 0x174c2b9875101af))))) (q (q (q (q (w 0x60c64789aa834b 0x283c1ff8463044e 0x29040d1898d1a36 0x375c0d283ad0faa) (w 0x9402880430cc2 0x12a45be40438172 0xc340a28bc50b6e 0x3cc08080bb042e)) (q (w 0x21847b7883b115a 0x68e2c6857310d2 0x32f40a8815b11cd 0x28b419e8be305a6) (w 0x69615b8a1312fe 0x198c33280011e15 0x70615b83c28377 0x1f5c07581a51452))) (q (q (w 0xb2c4fd41ff8436 0xf0c50a421993f2 0x6940ff82190f26 0x69615b80eb0cb6) (w 0x2ea0ffc7410d21 0x1440d240f381e6 0x69602180b9004a 0x196c4fc8c931351)) (q (w 0x33b44d6421b8cc2 0x99e6b0824f92ce 0x26ac50a8d1b1dc1 0x86c3ec826712ca) (w 0x19846eb866101d6 0x940288043034a 0x20bc45540438172 0x24e42db825f066e)))) (q (q (q (w 0x15cc0a38665113a 0x6ec19b80ae834b 0x222c0d240af9176 0x22043af889d04ba) (w 0x186c4928acf125e 0x1d442c985950a26 0x249c58a85730ba6 0x12aa0d2c39d1306)) (q (w 0x22b400184811012 0x47b78861015e 0x19942db81a50622 0x24bc428875f028e) (w 0x24b445d8925159e 0x1654289862d0c36 0x15cc2e987510b26 0xe744c18927162a))) (q (q (w 0x1dc438a8b988007 0x1ecc54f80af9742 0xaac3eb82b70f2a 0x69632d85350a76) (w 0x6960d2888b1c05 0x6920ddc1431a21 0x6964928b790ebe 0x2c0457d80af1475)) (q (w 0x14d429d82ab056e 0x196c11c83111c06 0xa40108292815f 0x2ba10dce330fda) (w 0x2de43af8a07034a 0x144c316861b124a 0x174c3a885930b2a 0x260c4938b150ae6))))))))) (q (q (q (q (q (q (q (q (w 0x2a6c11c8003073a 0x9c0de8eba8007 0x22bc00e84d8815f 0x68c079850f020e) (w 0x1f5c55280af0b1e 0x6ec12b825d04be 0x8e43a8841b113a 0x2c5449788511102)) (q (w 0x126c49688bb124e 0x2b3c2e981470b6e 0x1d7c1ce8983124a 0x1cfc67e40f38ae6) (w 0x39cc1ff8ac306c2 0x281c0d1c2b71472 0xc075865b01e6 0x3ce54d86630cca))) (q (q (w 0x9740d2c0411f09 0x9740d285b684cf 0x69641a87e30292 0x12aa12ec6ff04a9) (w 0x99c10d88a104be 0x3664242883d1146 0x1f0a141c4ed09e6 0x1aa438387331ad2)) (q (w 0x642142c25f0556 0x26dc3058953044a 0x64602e806b12e6 0x33c3ef84c71016) (w 0x14d40ba85b7025e 0x68c507417589d6 0x1a8406c87208347 0x96471f88570346)))) (q (q (q (w 0x20cc39b8f85066a 0x1fb43f287e10a12 0xa0c25184c90996 0x245433384f30c3a) (w 0x8e42b981a511d6 0x6e206ccacf0cb6 0x196c06c81bb082a 0x23b206cc0eb004e)) (q (w 0x381c71980090506 0x16bc06c825f0952 0x9c56782390ae6 0xdbc0c88f8481b3) (w 0x18743ef8737098e 0x1424419866709da 0x6943f687e111d6 0xa1409780cf0292))) (q (q (w 0x16b42c580d90b6e 0x2b3c32d82390ae6 0x5d4075802716f2 0x8e42b985ad0b16) (w 0x33e01380eb159e 0xae206cc2b71585 0xadc2144175856e 0x68e15b88be8323)) (q (w 0xfe2141c2b717a5 0xadc1fa428b856e 0xb1e15b8b9e8573 0x315a164c2b707a1) (w 0xadc61d42e3856e 0xbd615b8c6e85e7 0x316a186c2b716b5 0xadc6674315856e))))) (q (q (q (q (w 0xce615b8ba08633 0x32ca19dc2b719e1 0xadc618434d856e 0xd4e15b8a18869f) (w 0x2f62007c2b7001d 0xadc61e436d856e 0xede15b89d4875b 0x4a1ddc2b719fd)) (q (w 0xadc00a4013856e 0x2ae15b80aa802b 0x36521dec2b71999 0xadc59e43bf856e) (w 0xf0e15b83ca8783 0x38ba1e5c2b707e1 0xadc71c43d1856e 0xf6615b8ed487af))) (q (q (w 0x3d1a1efc2b71665 0xadc13643e9856e 0xade15b8bb484db 0x354c18782bd10c9) (w 0x99c5be8335106e 0x2bc0de8b29042e 0x22042b981a5115a 0x2494567892f10a2)) (q (w 0x20dc3504217804e 0x2ca41338b7d066a 0x69405781bd115a 0x2b3c49788510ae6) (w 0x2472133c027124a 0x196c0dc8a391602 0x3cc067858f0c5a 0x22ec495891b0006)))) (q (q (q (w 0x24bc4408851125a 0x1d7c0028025124a 0x260c4938b150efa 0x1d442b98043073a) (w 0x2e43cf8f7f0ba6 0xbb421141b98502 0x23c419a801d112e 0xddc08385190a1e)) (q (w 0x2ec701866706e2 0x38cc3fd85350b5e 0x2cc0dc825f050a 0x163c31686150622) (w 0x1df42b980cf0f2a 0x8e42e9875f0ea2 0x24bc42888810cb6 0x2de45678927162a))) (q (q (w 0x246c49688bb124a 0x3cc1ce89831256 0x1e7c02180031efe 0xa0400280250172) (w 0x8ec6ad8a40803b 0x2ce196836f051e 0x1cda067c3350549 0x33c462830f0166)) (q (w 0x1fb43cf8f8500de 0x8e43f088330fca 0x1bc18f82968167 0xee412181c50416) (w 0x1cdc462861f054e 0x1e7c059825906de 0x20cc004881f0fda 0x145c3ea82390fc2)))))) (q (q (q (q (q (w 0x142427a85b708fe 0x1d4408387ed015e 0x197c33088271102 0x3ac012801d0cba) (w 0x9c0d288670b1a 0x24bc4288925159e 0x1e7c021839d1306 0xa0400282390172)) (q (w 0x2be3af85730ba6 0x5242db8267042d 0x174c3af8573015e 0x2b3c00282390172) (w 0x10c1ce8983124a 0x7432e865f0f3e 0xbca057c281004a 0x25dc4dc8a3d044e))) (q (q (w 0x743308005015e 0x2822057c281004a 0x2ce4d489fb1aee 0x225c067cd6b0e6d) (w 0x3ce45688b308e6 0x11fc45282091495 0x1bbc12c80f30956 0x34471981bb0b6e)) (q (w 0x2cc05780070286 0x174c3af87510ae6 0x196c00282390172 0x2494567892f1102) (w 0x1e7c021839d1306 0x7432e865f0cc2 0xdca003c281004a 0x1aa437d873305e2)))) (q (q (q (w 0xbaa057c25f0556 0x16bc05b837105de 0x1bc10587d5015e 0x13d4286847f0a2e) (w 0x197c3308807104e 0x41c012801d0cba 0x694400821b1232 0x1f844198f850ae6)) (q (w 0x24945678b790ff6 0x1d7c4408e330ba6 0x97c05c80050472 0x260c4978851004e) (w 0xa043cf8043073a 0x1bac40482aa815f 0x38cc3fd80af09de 0x174c3af800704be))) (q (q (w 0x214444080050472 0x24945bc8acf125e 0x1e7c021839d1306 0x19dc2c740078502) (w 0x1d442b98007015f 0x260c4938b150ba6 0x743cf8043073a 0x15cc0498281004a)) (q (w 0x249c58a85d30ea2 0x1e7c021839d1306 0x1f641408025003a 0x1b541634007803a) (w 0x11f4285847f14e6 0x33c0dd401d8d0a 0x86c3f6825901a2 0x21ac0008897004e))))) (q (q (q (q (w 0x197c33084f51e8a 0x2a8a000cacf0cba 0x7600387cb003a 0x2013c7cb1559) (w 0x174c3af8573003a 0x1411c80b9004a 0x214444089250502 0x9c49688bb125e)) (q (w 0x63a880071306 0x400ec7cb0085 0xcf459340018502 0xe7400e4027935a) (w 0x61408001003b 0x260c4938b15015d 0x43e58043073a 0x942e987510ae6))) (q (q (w 0x54410f40018502 0x2be16483668127 0x405bc7c9152d 0x600080071536) (w 0xa3a00ec2810039 0xd9c22f823b0616 0x82c18e80be819f 0x145c053806f1566)) (q (w 0xb7c7c2850d08fe 0x2004419858f09ea 0x1f8405d87ed18a6 0x273c06781a5020e) (w 0x89c21b8e330ff6 0x25fc52289bf04be 0x1f2c0218aad1426 0x201c58a8acf16f2)))) (q (q (q (w 0x249c492888110a2 0x197400e8983125e 0x1d442b986610cbe 0x2e401285d30ebe) (w 0x1c14080050472 0x2852000c00101d6 0x2bfc4b9401d849e 0x1f0c76d81ec814f)) (q (w 0x2fe00080b68177 0x2a6a067c22b132d 0x60038001017e 0x25ea05fc7cb016d) (w 0x3c48240d18f92 0xe7406b800281e7 0x1d442b980bf0086 0x1405c80250ba6))) (q (q (w 0x216a000c0010502 0x33a400040038832 0x32b41f44001800e 0xcf408b8362800b) (w 0x25cc5038a21132e 0x960598a12800f 0x2322021c2191425 0x5447f40b38216)) (q (w 0x1444b040b9801e 0x88c4cf40518002 0xfbc1ef40d79482 0x10dc2338463020f) (w 0x6964b3895d014e 0x3b420dcc79d07bd 0x259c0e2c0ff1922 0x20a2104c75113f6))))))) (q (q (q (q (q (q (w 0x26ec21b8597020e 0xcbc1c98b28820f 0x28a43ba833a8417 0x119c19083251376) (w 0x1d445078f211a36 0x44c1804f0ebe 0x8661058ecc842f 0x11a410dc3fb01b1)) (q (w 0x364231421f88ce 0xc8419282c90487 0x9bc173421f843e 0x93e50a815b142a) (w 0x265a133c565132d 0x9a416442859d4e 0x5400980f2854b 0x11a419280d881e7))) (q (q (w 0x1f2454d42a788c6 0xbae74a8a9685cf 0xbb65038103019d 0xbac177ce9505cd) (w 0xc3e1738a9685e3 0x1e7c4c6839f1451 0x2592188c795057e 0xc44768831f9e42)) (q (w 0x2c543ea89271306 0xf7c22f43118b26 0xee63ea8a0e86df 0x3ac79480ff1d3a) (w 0x1d442b9831100a2 0x1e5415f85d30ebe 0xaba188c65b05e2 0xfae07589731d3a)))) (q (q (q (w 0x1d7c3a8831f1319 0x3647bd8cfc863f 0xffc1f6ce730496 0xc7c768839f0086) (w 0x164c58a89271306 0x1e5415f831107d6 0x174c3af87510ae6 0x144178879f0cb6)) (q (w 0xa9c1f983de8623 0x26a418fc2270b2e 0x3c8411389aa87d7 0x5444c4217842e) (w 0xf7c23343f1801e 0xa9c20183f301b2 0xfe67908a2087eb 0x41a20cc0011bd5))) (q (q (w 0x89c59744218faa 0x85a214c3f50847 0x2eec58a87d5124e 0x106421083eb0852) (w 0x1d7c3a885730cc2 0x1e5415f83110ba6 0x27aa10bc65b05e2 0x36423044218002)) (q (w 0xffc7898e7307be 0x114617683f48877 0x164c58a892707f1 0x108421d8a0708a2) (w 0x15cc3ca82bf042e 0x196c2e9875f0ea2 0xf7a10bc31105e2 0xc462348463084e))))) (q (q (q (q (w 0xfcc18c83df18d9 0x11140ba43f98622 0x114610b8ebc8877 0x28e2229ce790cf1) (w 0x3c1210bc21708a2 0xd0c1e9838303c2 0x7863ba82b702ea 0x8662e985730431)) (q (w 0x3b743f680410b6d 0x15cc1d780f10272 0x16da228c5d30ebe 0x51c44e81bb144e) (w 0x117e70184f50836 0x25ca235c6d71d5d 0xae455f4473855e 0x5940b0826911ce))) (q (q (w 0x1dd42218b130706 0x1bf44804483867a 0x85e42c8216890b 0x398a251c4a30b6d) (w 0x198c22f44ab8816 0x9ac14f445f8cca 0x1dc421e80ba8997 0x397a266c33b02ea)) (q (w 0x1dd400244d9888a 0x3fc50740058f2a 0x40c4b144ef92f6 0x1f0a278cbd512b6) (w 0x136426644f38e0e 0x128e0a484a2899b 0x2bea284cb75132d 0x398c4ef450f8516)))) (q (q (q (w 0x262c08b8b011d8e 0x19dc10b45159602 0x26fc24189a28a33 0x1600283388907) (w 0x14c619e8d4b05a6 0x102c299c24b17b5 0x272c1cf8e428a6f 0x288429cc5d30ae6)) (q (w 0x14d43e68051034a 0x18f450b86151c06 0xfc3f641a5842e 0x2b640bf813101fa) (w 0xe7c0a385d30ebe 0x1f9407e81e6807f 0x75c0dd8371008e 0x206c58a8acf007e))) (q (q (w 0x24bc49389251102 0x1d4429c839f1306 0x3440a385d30ebe 0x199427a88c31442) (w 0x85c30a863d142e 0x3e0a01fca9b034a 0x85c316803f1602 0x1464510403f8a32)) (q (w 0x4c628a8a9a808f 0x2a6c4f584ab132d 0x249c58a859501d6 0x144c09883991306) (w 0x1d442b98e030c7a 0x185431680010ba6 0x14640238a17042e 0xff41e141a5807e)))))) (q (q (q (q (q (w 0x18b465b8117138a 0x87c4c543c38a12 0x142400083c3130a 0x145679289ea8787) (w 0xf0a29cc0831131 0x45c28a43c38f9a 0x43be85ad0b16 0x14d42e985b7025e)) (q (w 0x2b3c4cb85730ebe 0x4c41cc8983124a 0x428481a50786 0xfc28c82170c5a) (w 0x19041894047808e 0x146410b862d008e 0x265c08b8284808f 0x4c43e68a388263))) (q (q (w 0x265c08b84ab1536 0xa7a098c00113d6 0x299c044824b0dc6 0x95c0808595037a) (w 0x227422f81bb0b6e 0x24944408b15159e 0x106c4c1892f124e 0x190431f82a90732)) (q (w 0x27ac51081470262 0x174c3af87510ae6 0x85c30a862d0002 0x11c01f8a170a32) (w 0x11e125846a807f 0x95c1388c5d1521 0x14d429d8383025e 0x26dc70184431626)))) (q (q (q (w 0xa12080ca510eea 0x3224137816b01b6 0x4c619e8a39191e 0x249440d8acf08a1) (w 0x3d4c4c180fd125e 0x199427a8131075e 0x190431e810103a6 0x174c3a885730b5a)) (q (w 0xfc19e82170c2a 0x25cc00089eb14a2 0x18fc08041318a32 0xebc07589971ea6) (w 0x2a6c15485310a6e 0x1d442b989730262 0x1854316865b0ba6 0x27ac01f833d042e))) (q (q (w 0x5ca080c5190002 0x24e12282490126 0x2a6c5ed84090009 0x5c404980070c82) (w 0x196c00089eb0202 0xcf41b48519042e 0x19e46e84005807e 0x1dd419e840717ca)) (q (w 0xe0c71e8678800f 0x352c08788c904de 0x1dd419e8007157e 0xe0c13788c8807f) (w 0xb540b9867901c6 0xcf40e881cf06ce 0x1e0038abf0eea 0x3a8a080c34d15f5))))) (q (q (q (q (w 0x19dc503410f8c5a 0x2da002c005042e 0x2d4a098c2170c6e 0x45448141a582b6) (w 0x3b2454841098212 0x6ec0d08316822b 0xd5c2ca80290fca 0xe4c105832f0432)) (q (w 0x174c3af87510ae6 0x24bc3fb8881125a 0x6864118927162a 0x1d7c3a8813f03cd) (w 0x3347b741bb8ba6 0x15cc2ca85130c2a 0x249456781bb0ea2 0x24bc40d8927162a))) (q (q (w 0xea42e9875f1da2 0x196c0ee40cd94a2 0x4e476c41bd9536 0x6ec06681bd039f) (w 0x249440d8b15159e 0x3b441d4892f124e 0x1464528897308e6 0xd2c10b85d30ebe)) (q (w 0xef2066c131000a 0x2920deca3916e6 0x28841658a390fae 0x2a6c10b862d0cb6) (w 0x1652052c1310a32 0x199c28988f11d9a 0x238a0eec6151c06 0x7741ee88e90342)))) (q (q (q (w 0x174c10586150ea2 0x6864938b150ae6 0x24e451c8b7307e9 0x5c411c89970342) (w 0x220419783931536 0x199446141a1925e 0xfd418b8aff0fca 0x165451c8029036e)) (q (w 0x18fc7a48ac906aa 0x1fdc58a81a10206 0xcbc4978927125a 0x29478f83930416) (w 0x8e428c89eb1536 0x15cc09880cd02e2 0x185400085d30ea2 0x3b92002c005042e))) (q (q (w 0x1d7c1d4813903e2 0x3361928bce814b 0x4c650a83f51459 0x27dc4ee82cb13bd) (w 0x10fc21c81748343 0x69e0d3836e836f 0x28520eec4831459 0x112105ce9d1a96)) (q (w 0x15bc09787b30396 0x1e54763820b01d6 0x4bc2b7404583ba 0x85e4c6896683bb) (w 0x4bc51f80271429 0x11407c856f0faa 0x9e3e5821700a2 0xac4022c2710e35)))))))) (q (q (q (w 0x78c49482b719ba 0x284c33987750862 0x10c4fc82091352 0x174c3af8573004e) (w 0x82a013c7cb00a2 0x283c021ce951d8e 0x1f5407580f90433 0x85c01381390ade)) (q (w 0x9e3ec87cb00a2 0x3ac1fa8c430add 0xcf474a8ec70416 0x323c621420b8262) (w 0x3e42b7812f0493 0x82e098833d0416 0x824142c3f51425 0x1d7c2b982170416))) (w 0x1f2c01380510ba6 0x278fb2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,122105418783589787358388268),(2,4464589504579193462869),(3,36557664559869852133082993788994453532),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,7084364911025018093592),(18,67102024374980887817125918),(19,25257786348996291528180648556810911796),(23,972885831676248197),(24,8707881124070914588813),(25,103366241173637),(27,108312969494662),(31,58035191665077629905010716),(33,448185376797967612299662770204),(34,8818471509373396263079),(35,127006747828393),(39,11274756136),(40,6198790622437203173461),(41,1035941177416278159),(55,178283313818643190094904737796),(61,74960817064825511073480744),(66,1139532215585316976),(73,6752323575430056714336),(82,20106926453279003920802055338839973908),(83,869283245211238424),(85,106115020087441),(87,869294245563105428),(88,231980319633794151339429605559524769485695264172949508),(89,58035117751989548841205824),(91,8389599328),(92,8043708269823003770934),(93,8486502177488013353110),(94,66498004443762913324826678),(95,1024121),(98,7047444454062500708488),(102,1130509621221769385),(103,869283249036984348),(104,83571273310232),(107,725166958697775132),(108,12953575596),(110,896324638145159302),(116,968373436022988947),(121,981897982156111924),(128,139102986363061),(131,7121258456903442104350),(132,707149264137011296),(135,139101174210653),(138,891813342875533408),(145,8117540287063193264261),(149,8154415732221512163463),(152,6715376039136554647606),(165,8121049185),(167,212945636025492529259076435972),(170,972864940955279495),(183,963870386419851397),(185,100617462055062),(186,12483674284),(188,103668635803040358059900936),(194,127006546518191),(200,106115691282591),(207,3166850113202627131669033295454382120826470417),(208,8191111041638455492648),(209,1040435979809554582),(210,855784545856987271),(211,477902286077325449020279333019),(212,9224371956933029240979),(219,105015642783903),(220,138001662746793),(221,3813890259493183320016601019164519108719091732),(222,9334876746350773141568),(223,6051090555311380414516),(224,139100503318676),(226,20106967047813608054895584762044784665),(231,693273021577830175329086578713),(234,106115154485271),(238,45641414225907037403521044),(239,118211795820692),(240,41542715774407843679973139260615434392),(243,255945842735248666623579872223413935090926749535617044),(244,67102393593621030745907350),(250,26296534901074886576562205),(255,138004548878532),(260,261366768508411777458722016411404252889152),(267,684615317376630808),(268,3428093689842899325107850933862428),(269,106115691421877),(270,1139532763797258270),(271,106115020169376),(281,1040449724912705683),(282,1071984270166646959),(283,2039897),(284,548888),(288,1004424227301474462),(289,106115489956000),(292,453140764839503220600991850519),(295,58034675030124078532313140),(302,9335119953376042066052),(307,869283245211238428),(310,1040433780048076967),(314,855784546259615879),(318,105014636109975),(321,106114684543133),(322,7121253953304284594228),(325,139100905914525),(326,1130524467044843668),(328,103669226170917107970375688),(338,7121294493398921978023),(339,106115489931424),(340,990860094185406516),(341,886400735498763035595321565225),(342,307041168638452088749129302044),(343,810700715189280789),(347,855784546058444950),(348,103915996954781),(349,22972210321121080456060934),(351,137453853221047),(355,1135034664614461636),(356,106115557138606),(357,139103120662711),(358,1139538264241610925),(360,1067459227310989472),(361,99517749108884),(365,1067465272343003277),(368,93089354384378223936118804),(369,106115557081245),(370,89465565527763906139070502),(371,138546586198112),(373,16912425072),(374,58337312349436052207476757),(375,16912425073),(376,2064505),(377,139101174407328),(378,869295345208918173),(390,105015844151461),(391,16912425056),(392,869298094457823392),(394,106115489849489),(396,139101174472878),(399,1139516819939516569),(412,139100905971886),(413,1108007565802176671),(422,139100905988277),(423,869299193835159697),(424,11363464596172608667668),(425,100617260728470),(428,1139545961628442807),(429,9150274193224595308596),(437,8376892688969619483514553105850423),(438,869298094457749649),(440,11437260579666835849238),(444,11437841544018766643222),(445,17282053251296826546188019068156821526),(448,104465886920854),(452,2892057),(470,106115489857681),(475,76471679389621192861393041),(476,98964167467060),(477,106115355779217),(478,139101174423712),(479,8043748802220925706372),(480,122058073063596),(485,106113543676049),(487,1108009767241474203),(488,122058743996573),(491,7121303503347090104497),(492,1139548159443722414),(495,106115355779241),(500,9224480053219892322476),(501,76471679344578599114407966),(502,9335052406529799397545),(504,8043708269822064246824),(506,139101174309024),(508,1139516820879122592),(520,1130533811484336284),(524,6198651001502436089941),(528,6198651001502368981077),(529,869283249036443676),(530,100063679094838),(532,9334921788944116072476),(533,92365486825512),(537,8006697641899207491636),(541,105015844110495),(551,58033014422292546810249240),(553,139101040246967),(565,127006747730084),(569,810731502253547541),(570,108311694327940),(571,109411205955716),(572,116008275722372),(573,124804368744580),(578,9335119974269313024024),(579,1139528917520589001),(588,954875284611965060),(593,846786653429897554816993255431),(599,1044962122311262409),(608,963883583378350214),(609,1035941177416278150),(610,1035945575865442438),(613,8560077473055761301639),(614,999893686014959766),(620,999895335282401430),(622,131407277572263),(627,8560262140434176327816),(631,810731503327289365),(632,810733705034899477),(633,14899724399),(634,15053020595190753755202),(636,112709740839044),(638,7969952812676565639318),(639,113809252466820),(641,100617462030357),(642,120406322233476),(643,7969714099905612619911),(647,139102986289309),(653,1139529467276435661),(665,103366375415977),(667,1139511323186765981),(668,60754721230774898969853992),(690,869283249305419806),(694,14027391120),(695,36573474445607390108893204),(701,31240913386210107012432263249245265173528812134404),(708,981902380739747986),(712,12544200349672429617172),(715,106114684543129),(729,12617996333166656798742),(732,1906764406486890619787100750528520),(737,999917878962077846),(738,9076798003793396162710),(740,7969952822025367494789),(780,139104194322604),(810,138553297895580),(812,3088737),(828,12819292332),(833,20740267558424070706521266269405518943010616896062053006147588),(847,462803294603477711304008013758753784512516),(855,74357424264358147300638888),(857,131404995559591),(887,15237542093418975084594),(888,93094261502034655320621076),(890,32702415023542671729326757736682564768141433520132),(891,693273021504043183640481521672),(898,138554371571884),(904,11363577188362450542617),(909,131407076245678),(913,11437508280944943357974),(960,1121526613840388293),(972,139102986404027),(979,106115154460822),(986,93089686439286747905204244),(993,15973728446),(994,1121500773102297238),(1007,22972247214609227875139588),(1008,1751936540138848260),(1009,1769950938648330244),(1010,1787965337157812228),(1011,106115489980583),(1013,1823994134176776196),(1014,1842008532686258180),(1015,959366236768223379),(1016,15385327684401389543444),(1017,2089320948503085798942478038278166),(1018,3514653),(1019,3547445),(1020,124825944559043676800860182),(1026,3514641),(1028,27038940069582819646691275389140667763030266888198),(1034,2629913),(1036,3514649),(1037,3547417),(1042,689132664120836148),(1043,3547421),(1044,869299194304913561),(1051,3252517),(1059,9298028307393566179382),(1062,3481897),(1064,3547433),(1067,1783483730447679532),(1068,991297),(1069,1819512527466643500),(1070,1842030525603495980),(1078,76171071275208273185276037),(1080,2531609),(1084,2548009),(1088,3547447),(1090,1121518367436087446),(1096,74357498236005667501957255),(1101,84628054247701536751951879),(1103,3547457),(1115,136904768684215),(1116,3481929),(1117,3514697),(1123,900800198816596040),(1124,864771401797632064),(1127,103064763441275221303656456),(1129,3514709),(1131,2393611563733162676467502080507924),(1134,1139547609419489461),(1139,1134987379439861884),(1143,80273342496880),(1147,1107989974220185750),(1149,963850593599782998),(1151,819735405523927094),(1152,981897982155882520),(1153,80273342496864),(1154,810728206269186100),(1155,139102516682909),(1156,139104194404535),(1158,3481959),(1159,7933005268139679883414),(1160,1531272257522393141),(1163,569517707998579924663146971289),(1165,3481969),(1167,84931208287543697500405808),(1172,139104731644094),(1176,3434472669205577010997255577311419464090288134),(1177,1117012568181407864),(1178,887309742174822532),(1179,9150409303414520447096),(1182,8560329705973257527462),(1183,9224421502574499651762),(1188,120960709206217),(1189,11274821672),(1191,900799097895395409),(1199,117111478493331),(1204,11437274089914821238809),(1205,8560329705973257527465),(1212,76472749314288267501494429),(1217,13872496536164938457144),(1222,869278299288141848),(1223,103669742742809814099181590),(1230,17613609726801645310645872814238875652),(1234,137455665397950),(1239,1107991623487602838),(1248,7969961830873688367239),(1249,139102650753183),(1251,75264118746180302954217619),(1252,16980222140),(1253,103366404595866019574505497),(1254,9076766449452570189865),(1256,1032468592268291441402105470996),(1257,1139537164461859022),(1259,1022571721747150195846537592854),(1265,2454463747326441678224943078383636),(1272,56830784621826346681037256820187799574),(1279,99517144924307),(1286,8117378108539145715740),(1291,1491011),(1303,9076667379610442629270),(1304,8486403092793753395252),(1311,869294243952066614),(1316,76473634888614243275817118),(1319,12618117933655130808342),(1321,138004749852849),(1322,100617462030484),(1324,103367511535625029246705686),(1326,1116972980930379896),(1328,118210453307551),(1341,812120101089506725772310945809),(1348,981902380337037398),(1354,119989097627488584571437060),(1365,693273021577830168731614085127),(1371,103366958043230825345597513),(1372,103366958043227526810714191),(1373,1035927977974374454),(1374,117661972242521),(1376,103367511432038939215175702),(1378,29319661174406345270697992),(1379,12618009843414641926169),(1380,11363739315200122454036),(1381,869294245831483545),(1382,972895731106570438),(1383,3383639),(1384,106115154362518),(1385,3383607),(1386,2547993),(1387,19607897943394122334570776875350802452),(1389,15973728467),(1390,19608019702233996569353263451172159508),(1391,12617996333166656643094),(1392,9335115471769868869780),(1393,93694961032856553415680031),(1394,16980476124),(1395,102762974726247580644745236),(1396,999917878962176150),(1397,972895731106177177),(1398,762606125262424593148619759641),(1399,11363568183911840456729),(1400,1062970470419103796),(1401,977365239832674376),(1402,977347095474798616),(1403,1121515614495309896),(1404,977365239832772680),(1405,16980345020),(1406,287233222348656069942127542292),(1407,869283249036984350),(1408,139102986444981),(1409,2892119),(1410,36573474423088291454156820),(1411,977365238222061640),(1412,977365238222078024),(1413,1126035161202827423),(1414,108504892776592999338098761),(1415,93998262389909286474366996),(1416,100616455315606),(1417,100617260621974),(1418,3416405),(1419,103064505213886385210654752),(1420,1049422284114690072),(1421,124522938512046053061689376),(1422,8560262144832222838920),(1423,1062973770363863209),(1424,103668968123693699798007840),(1425,11363577185613537116185),(1426,74357498236005668642955430),(1429,9961593105315117785094),(1430,16980476092),(1432,135802303979668),(1434,8006697660043565269044),(1435,2040040),(1437,262470492037476332793191841836),(1439,16711876791),(1440,117110606307475),(1441,968384434159108228),(1442,1139548159443738805),(1443,7822288778748223979550),(1444,1072132547803592818863674662937),(1445,544742282195181600853513895964),(1446,1139548160316113061),(1447,990910129817165977),(1448,104465887019158),(1450,1107989974219931795),(1451,1139548159443640477),(1452,1139528917520195737),(1454,3416373),(1455,84931318742799567664070676),(1456,2793781),(1457,103065206019002957306298388),(1458,19275591001400993670928681107156402196),(1459,977365239832690760),(1460,1139511323186667668),(1461,855784546259771542),(1462,16712007896),(1463,1785062519713513823478733091405844),(1464,9297843613625530097688),(1465,725165861937872960),(1467,3088725),(1468,3383655),(1469,100617260679318),(1471,2040024),(1472,8560158544446727987336),(1473,103367622126017478889357334),(1474,972894631594893460),(1475,7822320306140880773172),(1476,1044959372391325892),(1477,7822320290747717984280),(1478,2531625),(1479,1044959372659728548),(1480,1121531562716471497),(1481,93091568128783305247465492),(1482,711652310518341665),(1483,89466598545432033873960998),(1484,139104731644126),(1485,2096542207671053905721006649448592403062715895584928088068),(1486,103366375415981),(1489,100617461989524),(1490,1139538264241840324),(1491,93696104730989123407880230),(1492,106115020243117),(1493,9224412492627606724791),(1494,3514711),(1495,2810167),(1496,84931392655893696445202454),(1500,9335160511064878760114),(1501,102762273731957281459183645),(1502,138548666441752),(1503,16712007911),(1504,16712057063),(1505,117656133574742),(1507,98964435902516),(1508,105561505669184),(1509,136904768676053),(1510,93694961032856003525468185),(1511,16845750444),(1512,103669742715787666243502102),(1514,810733700538114069),(1515,693273020434064477219409018897),(1517,103366375415972),(1518,812122821504678280811744927752),(1519,102763306749625409193877524),(1520,8560307183028324827285),(1521,99517748904069),(1523,864791196093325337),(1524,93090424309049696622772249),(1525,99437395542479395497361416),(1527,756683907134595081),(1528,1139538264241578148),(1529,864776896871931929),(1530,1866199586675050582155596822396948),(1531,841834289141892124979080306756),(1532,56497301374353818056886856690868830228),(1533,17281748935912820717348933904443293704),(1534,215427259092119380839597547540),(1535,1785067471473744751977227037753366),(1536,19275672138467955724196192034754838548),(1537,2084439384913644601597975004565513860915542125198881136661),(1539,864791195288018969),(1540,100062068219958),(1541,6715326459403781218327),(1542,963875880957648982),(1543,93696104703966975753502742),(1544,1044959372659425413),(1545,84931429423264009921380372),(1546,990910679572709509),(1547,105565196656692),(1548,1121531562716471449),(1549,136904768675993),(1550,7084261340878643585047),(1551,8191327264458348617881),(1552,105561505800288),(1553,972895731307806868),(1554,18777130473263230519975806581998821396),(1555,732891938021772498227228360729),(1556,732894658104826098746225115161),(1557,16711876809),(1558,108203214782563847118676038),(1559,139102516584605),(1561,841837009925958029095454613524),(1562,609123930057148854216512536616),(1563,16711999704),(1564,1139516821349040301),(1567,139100369068205),(1568,812122821762932697843678453768),(1569,7084351412871190749207),(1570,1035937876733272169),(1571,136904701427878),(1572,963857191877664901),(1573,109957673000977),(1574,9076667379609771442320),(1575,8818412966426128416912),(1576,9150553435095270719608),(1578,1040432131183288470),(1580,1121524414615560345),(1583,2040039),(1584,1121524412534292534),(1585,1107994922022486151),(1586,74960337616136971368841336),(1587,8376927351593283010995480424947750),(1588,1116958685332824105),(1589,139102919237789),(1592,135255903682739),(1593,139101979844796),(1594,139104731250799),(1595,972865490711134341),(1596,9076667379610442653856),(1598,9150539889658148102169),(1599,2089320948503085798942478038278175),(1600,3088727),(1601,13909268418326325411862),(1602,990909030103941189),(1603,1022566885453503851782761398294),(1604,106115154460838),(1605,103366240837765),(1606,8523251546600475107475),(1607,106115154485398),(1609,139103120580767),(1610,963880278937100359),(1611,1139516820744831124),(1612,968391031363379333),(1613,1071983718196297894),(1614,124807187701924),(1615,8117436682827998396440),(1616,812122821762932697843544236040),(1617,124806717800596),(1618,968391031027835033),(1619,1126035159524974767),(1620,17282053251296826546201529867038933014),(1621,819742001116930071),(1622,1108016912255041711),(1623,139100503294127),(1624,1107986125795221654),(1626,1040435979809628310),(1628,99517748945029),(1629,869295345141809302),(1631,1139531664621674661),(1632,1134986279256465449),(1633,9150404799263056273449),(1634,1121500773102297223),(1635,1906761930002459846718472539512863),(1637,824256599887757462),(1640,1139516820879024281),(1641,102763306749625409194074141),(1642,1135011022027219100),(1643,262468981064678267941168398340),(1644,846786653983331405525146026057),(1645,812122821762932697843678650385),(1646,869295344537821334),(1647,1116992775226073129),(1648,1116992766971650089),(1649,1139548160316375237),(1650,1116991673835397161),(1651,1116976274297233449),(1652,16912425025),(1653,109959283810345),(1655,9297978755151536250903),(1657,16712007863),(1658,812122821762973238486863740936),(1659,1866199586675050582155596822380552),(1660,16711868629),(1662,139104731513022),(1664,28317776302989068642133190450579977017154502541316),(1665,8117436687227991064630),(1666,123314603042287727034376258),(1667,9261373529272213880982),(1668,1135023667215736916),(1669,58035191665068833410031680),(1671,9150454357554480742416),(1673,139104999932077),(1674,20106967047813607907177496640575815688),(1675,139102650876063),(1676,136354877857879),(1677,106115690315806),(1678,9150589481488167305336),(1679,9335169512215812751480),(1680,157906306158329487247986210662206088093716),(1681,846776247694557221),(1682,139102650900639),(1683,9187469458837173674137),(1684,65289669037080275546341511),(1685,139104999809212),(1686,9335169512214873211000),(1687,972895731106570441),(1688,9335169511116435325048),(1689,981897982156210240),(1690,767558489734897463723628347399),(1692,693273021061321334668216442902),(1693,1139516821281308700),(1694,767558489956262898957153460249),(1695,32038895686789422668677150),(1696,990910129817329812),(1698,1126030763626258622),(1699,138555109671032),(1701,103366375415956),(1702,9076798001594171465878),(1703,886400735498763035597200875593),(1704,59489240650537402473281080076882337830),(1706,139104194715838),(1707,1004420927289032734),(1708,108203214755541699262603271),(1710,693273021504043192437245681669),(1712,1139516820879220884),(1713,113944505377854945593819144),(1714,693273021577830176428195479560),(1715,1135029716073283614),(1716,93698798207825464135139366),(1718,139104932970718),(1720,139104060186805),(1721,1139516820879220900),(1722,106115490046128),(1725,990910129817288852),(1726,812120101089506725772310945817),(1727,812120101421584151194838286344),(1728,693273021061321334668216442900),(1730,968378385771700374),(1731,76170185763930494244798588),(1732,128452205509049651562856456),(1733,84930876002923001273417736),(1735,767558489734897463723427094553),(1736,76170370389032406965518484),(1737,139103053652156),(1741,959372835784401053),(1742,732891939128536614101445804040),(1743,2941239),(1744,1785005566613209172068741805162504),(1745,1785012994253444884350391602585608),(1746,1121517267924459668),(1747,93996048654502607250948104),(1748,138000857333908),(1749,9076798001593969074199),(1750,9297978721614351212598),(1751,125731864331660682236395552),(1752,869294244556046352),(1753,108202698242201285109932073),(1754,119860593524848),(1755,959376134184804486),(1756,12751593567),(1757,7969952822025031950483),(1758,16912228417),(1759,16913006689),(1760,1126035162209697998),(1761,7895918079571503816727),(1762,102763306749625409193877529),(1763,1117002665260949529),(1764,93695551342177711003418671),(1765,767558491468895913001336619015),(1767,534855084371945943980223701127),(1769,120411020517574),(1770,1139534964633034930),(1771,9297717489193711812632),(1772,1121527164670107874),(1773,981902380739747991),(1774,8560113501852780404871),(1775,16711868569),(1776,11275313192),(1777,104465885880343),(1778,7969898762884168753285),(1779,124829818654540477128917062),(1780,119688268305299409180672066),(1782,1134999472658194472),(1783,11275280424),(1784,19608344260406572436277187413438677014),(1785,7785431306752970793092),(1786,136905708208329),(1787,1035950523265114246),(1788,954862087519248519),(1789,108203214796074095909396553),(1790,136905037242564),(1791,1076464776828543126),(1794,972865490711117959),(1795,103366958002694580072947734),(1796,9334921799940239065116),(1797,135805256892580),(1799,7121298993149721706653),(1800,756671264898752552),(1801,117110136520837),(1802,19608465930102068645621777045735596052),(1803,9076770979996407218326),(1805,103366958029716727928627222),(1806,990909029500231833),(1808,108505445994246182942326806),(1810,136905708183753),(1811,103669742931986839857840166),(1812,995415378645082268),(1813,9335052405971721043998),(1814,16711868617),(1816,139104932839614),(1817,93696104843579114092019731),(1818,99517748977797),(1819,122058542817455),(1821,812122821762932697843678519313),(1826,113945612182512014228504598),(1827,1126036811544150194),(1828,990910679573217413),(1829,9187586551877662736536),(1830,887312492832915590),(1831,693273020434118520415205924886),(1832,693275741697858329887904022548),(1833,16712122473),(1834,12544222866020157857817),(1835,103065206037019005284663316),(1836,157907136925826858865183452082500087816212),(1837,2454411748102172688156673689665565),(1838,36573843389496063554945046),(1840,136903493345433),(1841,103366241099924),(1842,762606126184779812882075762717),(1843,8523368657784919343254),(1844,8560239617486827618436),(1845,1139540462862344349),(1846,7969862721992052097172),(1847,1139548159443738781),(1849,16980123821),(1850,1139516820744765464),(1851,4138096883630202113681146359382149),(1852,16980082861),(1853,9076770979996205965462),(1854,136353804632183),(1855,1139545960554815687),(1856,136905708183705),(1857,616563660990074482535658275016),(1858,972894631594926228),(1859,1040450275608510671),(1860,7969862720892540469396),(1861,9076798003793396162695),(1862,8006742712535601127577),(1863,1121518367436087431),(1864,103366643851433),(1865,9076770979996205637767),(1866,16912425057),(1867,1126036811477139662),(1868,8560081976655523029127),(1869,930967483902603376592316440617),(1870,1139516820744904852),(1871,70126220906298579530875015),(1872,1044962120633229447),(1873,139102986444957),(1874,93091568025198314727579668),(1876,711654512695975969),(1877,999917878961578119),(1880,19275591001400993670946697155134767124),(1881,14027448510),(1882,65289669010057028514816133),(1883,138554371571901),(1884,1040435979809603750),(1886,105561237233728),(1887,7969898751338826875015),(1888,591805464962424588981524570308),(1890,7932955736241568268438),(1891,1139514621720789020),(1893,1067469673342738564),(1895,126451958227017),(1896,113643491687322916674248729),(1897,1022566885453503855081363529753),(1899,9335047858390890127381),(1900,693273020434118519865450110998),(1901,16040902799),(1905,977398225181523992),(1906,20106967047813607907177487843408920596),(1907,4482781464206317953657673066651670),(1908,136903493492919),(1909,16712122537),(1910,16711606441),(1911,1121515609998917656),(1912,92363339276341),(1913,255044967753976253774043537433),(1914,137454457438398),(1915,262463237744553761983627837444),(1916,9298059812248247607377),(1917,74356907868128918665355417),(1918,1906764406487444022121956890583060),(1919,119860593524832),(1920,74357719556396108056346774),(1921,869295345141883030),(1923,93998336402091954316001318),(1924,116010624778388),(1925,262470492037476332790507159556),(1926,2039977),(1927,1139538264241643693),(1928,113945095673670252974342152),(1929,106115422920873),(1930,693273020434010430175254290440),(1931,959382182840967316),(1932,16711852185),(1933,990909030104375444),(1934,136904768659657),(1935,113643491678315717419524149),(1938,614082944839078682571887001748),(1939,1044931881915957381),(1940,83571004678168),(1941,16644243480),(1942,71952842199211978329579463414175285270),(1943,7646760607675248525644175455338518),(1944,139104060407987),(1945,1116991674909917241),(1947,968389931113570457),(1950,19608019702233996569393809042360705044),(1951,864795044384989340),(1954,119687567288493311217205314),(1956,93090424349583742737989661),(1957,138551350993009),(1958,17614096571487847391846150224063021060),(1959,990909029500002437),(1960,11437373172956055117849),(1963,17282053251296826546188019068156821535),(1964,767558491468922935149192454185),(1965,981897982155628657),(1966,767553956484439344097144332313),(1967,693273020434019437374643249160),(1968,130869466852455905547681800),(1969,886400735498763035596462563379),(1970,137455665529022),(1972,74357424264358147099312296),(1973,1062179152141161841785389129750),(1975,2515281263158786803703400460992540),(1976,7969961830870668173448),(1978,71952842199210164903807937833893027878),(1979,968378385771577497),(1980,8191327264457341788313),(1981,135802303979684),(1983,8120959041),(1985,12885893216),(1986,6004316231097974687095264643186692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613595 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0450a85371315 0x5ac06d80428417 0x323c1118c8904de 0x28b452289a3067a) (w 0x18b402885ad0416 0x18b450686390c6e 0x10e01386370c72 0x18e4316820b1d29)) (q (w 0x82c14289fa8417 0x9c31b80510086 0x782013c0050fb2 0x10c42308321064a) (w 0x13c40ee82b68087 0x1e5402184050806 0x16b44b2897f0862 0x7163a881c483bb))) (q (q (w 0x7144bf81dd07e9 0x1d7c2b982090f96 0x7761a580510ba6 0x1e541de84050085) (w 0x259c4bf895b03c3 0x35c4dd420992ca 0x268a105c1390faa 0xfd415b83df1c1e)) (q (w 0xb5668d8b510686 0x2fa451d80291735 0x310c588832d04e2 0x82c09882d5135a) (w 0x4e409e89110b2a 0x1fdc58a8acf025e 0x24bc49389251cba 0x82407f8ed10752)))) (q (q (q (w 0x1d7c3a885730b5a 0x18dc31780510ba6 0x9c0ee86350c72 0x3972013c7d9000a) (w 0x3ca4098c13f073e 0x3972013c005004e 0x276c4ee89df03aa 0x8620eac001009e)) (q (w 0x41c00e41dd8faa 0xfac4fd401d82e2 0x760b88dd7003a 0x8265098a551459) (w 0x824105ce9d141d 0x7044fd42098faa 0xa120e0ca45142a 0x8240e04219843e))) (q (q (w 0x7542b7828581d6 0xa140ea42d58f96 0x211c50942858f96 0x1dd406f89ae8627) (w 0x82451f89f9025a 0x2cc0e040df8faa 0x37a059c24f13f6 0x2cc18983f50456)) (q (w 0xecc44187e30032 0x164c58a89271306 0x740a28141050a 0x1f2c16a812f0faa) (w 0x174c3a885730b16 0x7540b880010472 0x7745a582188033 0x18dc31c8171089e))))) (q (q (q (q (w 0x660ea80190c5a 0x267c11583f51d29 0x151c3de401d8faa 0x2902059c4c50a8a) (w 0x13c3ea8103003a 0x37e0008e5d0ade 0x64c02585390c15 0x3ac4c2822b031e)) (q (w 0xd1458a85931776 0x10c44d789270702 0x27744ef89830eea 0x15cc2d6858b009e) (w 0x42e987510efa 0x152c1808044825b 0x10c416589290702 0x1f5474a8a290eea))) (q (q (w 0x24a42a58674808b 0x19e415b414599fa 0x8263248d3283bb 0x4b43ea80451481) (w 0x2612022c0df025e 0x27744ef89f719a2 0x18e475e8001003a 0x6600c80450c6e)) (q (w 0xe4c075820b1d29 0x763ea8e5d0ade 0x283c78f8b771775 0x51c74a81070852) (w 0x1d442b987d5003a 0x8ac10f401d8ba6 0xfd2022c9a31426 0x11458089870456)))) (q (q (q (w 0x51c2148e94808b 0x18e402283931cba 0x6400e862d0c6e 0x3af420c8005004e) (w 0x5400980168033 0x1f6400c4017801e 0x2a6a00eca970033 0x9e5108a0716d2)) (q (w 0x9c2788e9d1345 0x1f2410b81c101f2 0x142b780eb003a 0x92200ec0510032) (w 0x281c013c12f067a 0x259a022ca2112e6 0x9e0978c8f004e 0x7600c80450039))) (q (q (w 0xc4402181b908c1 0x16b401f843107fa 0x281c0288a21036a 0x27e43208d02807f) (w 0x1163168a151312 0xb2402180cd08c1 0x10c46448269043e 0x40452240cd867a)) (q (w 0x18b4066898b0c82 0x16b401f8045140e 0x7600c801d00a2 0x7409880d1042d) (w 0x24c057401d800a 0xfe19e8c8904d2 0x75451085030add 0x42c08d88c8808b)))))) (q (q (q (q (q (w 0x2dec647826f14aa 0x288419e8045025e 0x60c10f404583aa 0x1a01fcc8f007e) (w 0x1e0da8b73022e 0x19040e08d0b0179 0x288401f80071316 0x75450380450c5a)) (q (w 0x28e474e830e800f 0x87a01fc56f01d6 0xfc0a38a3915fe 0x87c32080ce807f) (w 0x28e43168b011536 0x10840028019007e 0x1400c801d000e 0x3bfa003c019140e))) (q (q (w 0x1a00ec66d0ce6 0x2a6a003c0191efe 0xa457d87e51bd2 0x278c1ab84a707aa) (w 0x2c4c138832d1522 0x27ac5288a3919ba 0x71431683a90002 0x2c542ca892f0fee)) (q (w 0x15cc3af8ed1124e 0xfe4db87510ba6 0x21c0c0820f12a5 0x11f437184e500ba) (w 0x128408a40458b2a 0x126c01f804514ce 0x4e409e81350b62 0x206c58a8acf025e)))) (q (q (q (w 0x249c4928e5d1442 0x3b441d48131125e 0x162c307897308e6 0x1d443be85730b5a) (w 0xd2c00285d30ebe 0x6400089eb000e 0x39cc1268e76807f 0x60c27d859508fa)) (q (w 0x6f40a282ed045e 0x20405b8a9b077a 0x10c40d281511206 0x288458a877502ae) (w 0x3974560839311b2 0x1d442b985ad025e 0x28e41a585d30ebe 0x1182022c00113d6))) (q (q (w 0xac41928a9b0632 0x14621881dd016e 0x28e472e83931442 0x24e022800113d6) (w 0x44f580511471 0x18c43414051808a 0x164c2ca85b10052 0x3ac564835519a6)) (q (w 0x1fdc58a8acf1536 0x249c49283f51e4a 0x51c78f8aff125e 0x1445108393065e) (w 0x162c51c80450126 0x1d443be85730b5a 0x27ac52885d30ebe 0x6401f8f7f0002))))) (q (q (q (q (w 0x2d42000c005000e 0x4e40978c431a36 0x1e17181a6800b 0xfc200cc34518a9) (w 0x4c05c403f8026 0x1462138174808b 0x6ea049c117192d 0x358454d40af873e)) (q (w 0xf4c0ba40b99442 0x1b8c1ef82a2817b 0x142066c24b1e26 0x1dc14c4051885a) (w 0x12047a640d184d6 0x5840b2890281bf 0xbd419082e28203 0x2083c22b0622))) (q (q (w 0x6000814b1526 0x4560b2816114b9 0x4b64d080f912f9 0x25ca098c86d0d31) (w 0x5ca0a5c99701f2 0x1b6c5df4173926e 0x6961238bf08307 0x2b020d3c32912ad)) (q (w 0x272a0dcc1470cc2 0x19b449941bb9c4e 0x20645d681e6837b 0x70643d887f162a) (w 0x3a4464e8bf102e9 0xa7c15182f70672 0x71612580890dc6 0x132a0eac14301bd)))) (q (q (q (w 0xd423a817500f6 0xd7c34a8bf10682 0xa047488367193a 0x1a4a105c6e30496) (w 0xae41b342199d96 0x19740ea4249822e 0x2adc55c8e0709a6 0x15cc3b384a30942)) (q (w 0x93e7b088de83ab 0x1a5434980351d95 0x1cec39f8363050b 0xae621b89a4856f) (w 0x10144fd42d59352 0x1c643e342ed930e 0xc5e45c84d68627 0x1e0a1b7c7d1152d))) (q (q (w 0xe66370824b056e 0xba1d7c7cf1451 0x454c402f82de 0xece3e78ab082df) (w 0x19cc0de43c38002 0xf763ed8ab0837b 0x194a1f5c00102de 0x327414243f18c42)) (q (w 0x18841f644079cc6 0x2cb40e585270ca6 0xffc580821f1d3a 0xf0c55a83eb1486) (w 0x3c34000858b02de 0xfb63068b7e8397 0xffc204c24b1ef5 0x47868a108833))))))) (q (q (q (q (q (q (w 0x196c33082d48843 0x109e5e38a0685ab 0xdd20e5c1cb0841 0x236c440890d1ec6) (w 0x1c1c3b38e0711be 0x1da47188b99082a 0x7b476d87c68843 0x206446981e68853)) (q (w 0x79e4378875159e 0x382a21cc13f0e22 0x11da21fc24d0922 0x2d847a4444f98c6) (w 0xe36197838d1776 0x5960b0816511cd 0x75656788b903a9 0x2342228c86f10e6))) (q (q (w 0x2cea0eac8cd03aa 0x34fa22fc63d0c62 0x1d64758448385d2 0x7a621e81e88947) (w 0x255c5dd855f162d 0x7bc115822f1342 0x12ae09788d6894f 0x1c42265c7cf1531)) (q (w 0xafc515450387aa 0x1c0f545098cb6 0x75c4408bcc800f 0x164c46b8c0111aa) (w 0x4e407f87590ae6 0x14562658ab083af 0x14c60008519956a 0x300229ac5cf1531)))) (q (q (q (w 0x5441c34537827e 0x1d8c3b38a228a73 0x14f63e88a288a77 0x10e607f87590871) (w 0x3cf2298cf0d0a61 0xb8c15345af8cc2 0x8ac1718468854f 0xa9e11582a68b6f)) (q (w 0xa9c21a832108cd 0xb0c69f42a78456 0x3a82174c37705d2 0x263c56046158dc6) (w 0x9942548bfe8c2f 0x25f418f8a428c37 0xe20b80028c3b 0x1dc438a84451251))) (q (q (w 0x18be3ca8d128c3f 0x1bfc32486790289 0x10fa319cb2d0f66 0x158c558443f8dc6) (w 0x1984321c8f50cfe 0x18e44de8957162a 0x7bc113822f1776 0x15cc08383f91342)) (q (w 0x198e3308e148cbb 0x40c31c831f137a 0x28ac73e82a71342 0x5bc1f58a430cba) (w 0x72c3ac85ad12fa 0x1eba333c0010a62 0x7fe37e848903fe 0xb2a33ec65b1925))))) (q (q (q (q (w 0xb0c15646838cb6 0x19f44de42ad876a 0x2c5432142c38cc2 0x255c4d08bbb0c72) (w 0x7bc2b982290446 0x10a1dac2c307f2 0x782321c3f90f2a 0xc620f0c1710b5a)) (q (w 0x346433ec643030a 0x7844d0863911ae 0xb0c1da89bd0272 0x5c42d680ff0eb2) (w 0x3b6c190800683c3 0x1f0c111840508ca 0x1e21b8cfd0ee2 0xed631c82071801))) (q (q (w 0x196c33080071379 0x10540d384648d33 0x3bf430b81ef0422 0xed44d084050d32) (w 0x39f4197813f0722 0x290c0b781e11456 0x16b433380ff07d6 0x72c3ac80010ae6)) (q (w 0x15647b7416f8a62 0x233445a84d30b1e 0x78614587b2834f 0x235a104c6510411) (w 0x2d2446f43eb8cc2 0x15cc46b85b50c5a 0x14c63b380ff0eb2 0x75c333c62d15f5)))) (q (q (q (w 0x1a863048c2a83af 0x202446986350b25 0x15cc1aa84a310ea 0x128e1c7832f0eb2) (w 0x186a351cbd10b69 0x317c548461b8292 0x1b6e5d685b08d4b 0x164a374cc5f1331)) (q (w 0x234c5dd46f396c6 0x11a418582968df7 0x1c3e73980d88e1b 0x131c1f6472f8f82) (w 0x1df458c8b368e6f 0x1cde2d6858b0e6e 0x1014121c22b0485 0x18244c8874f9ce6))) (q (q (w 0x1b6a3c5c7690f0a 0x1f9443f847f1e8a 0x75430d8ba70b1e 0x15cc197825f071e) (w 0x75625087630eb2 0x1b6e03588b917b9 0xc6406c87150f7d 0x1e5420184051332)) (q (w 0x1bfc12186e88f1b 0x33f2374c78d165a 0x90c32980d90c42 0x90e4e48afb1ce6) (w 0x26143c6c06b17b9 0x8bc46d89451172 0xbf432d84670b62 0x3643df8cfd133e)))))) (q (q (q (q (q (w 0x100c20289970632 0x1ba43b184a10486 0x1e2c2b9858b0f2a 0x1e3e3b48f0d0206) (w 0x18243c186d314d1 0x188474b47918f0a 0x2bec3c9c6530a02 0x31823cec7951392)) (q (w 0x12a40a084a30702 0x16c446b89b10312 0xbf432d859708ce 0x3643df8cfd0602) (w 0x1e741ea84030632 0x2b3c3c8869b0ec6 0x1e5446a88cd10a2 0x2be44f28bbb0c72))) (q (q (w 0x162c3c287830c12 0x6d43ac877d0ae6 0x1e720a0c7690f16 0x1e462c584a38da6) (w 0x196c23381ef0cfd 0x15743df8cfd05fa 0x1b4c54f831901b2 0x2eec31c8b1511ea)) (q (w 0x100c3ca87830d4a 0x15cc37481b50f22 0x1b6c4a246e98f06 0x119c55b822f11b6) (w 0x33f44cf82fd0cb6 0x265c18c80d90f7e 0x101420184a10f2a 0x2eec1558a208db7)))) (q (q (q (w 0x236c1c08b15121a 0x119c2d8818911b2 0x1c1c18082fd0cb6 0xc6406c87bf19fa) (w 0x100c3b187950ae6 0x12843c285730db6 0x233236dc58b0486 0x3645dd8cfd1bce)) (q (w 0x101436d89eb130a 0x1d8c25082430806 0x5042b9858b0dd2 0x1cdc3b48f0d0f1e) (w 0x152c67e41418472 0x285236dc7950f7e 0x1b6c20a867903aa 0x1bfc5208a3b0aba))) (q (q (w 0x28e41048b370da6 0x1e5459687b30c5a 0x262c3508a330ed2 0x277c08280f50206) (w 0xe3c66341d59e1a 0x26b420a865b142a 0x187c3df8b990c32 0x1c8230fc7950e2a)) (q (w 0x246c5ee86ab050e 0x236c37c88b9121a 0x290455b87af0aba 0x1b6c383865b0412) (w 0x1d8c3ca87bf19fa 0x198466342098942 0x111450a89ad071e 0x28ec10484150cf2))))) (q (q (q (q (w 0x10341458a390c3e 0x262c3508a3303aa 0x3c344ef85730206 0xaac50a41d58ed2) (w 0x1ef43e087070cf2 0x2b3c5bc85b10cb6 0x1bfc3168593119a 0x1e542b98b2d0f66)) (q (w 0x11441aa42878ec6 0x11463ac832f071e 0x82614584410411 0x16c432d86611c55) (w 0x262c5dd88cd159e 0x15742288a150412 0xa1c1ea8a391482 0x317c51d87630942))) (q (q (w 0x1da40ea86a11466 0x1d640a0896713be 0x50611c8f0d0ae6 0xd9c1b087451699) (w 0x6d41ff84a283ab 0x1e143be878b166a 0x90a104cb370ed2 0x2c82121c58b0ed2)) (q (w 0x119c2ae8ab703de 0x1c5417e8a0f1412 0x36416a86390f7e 0xffc50389870632) (w 0x8241218403080a 0x162c3ca8769042e 0x8260a0879f0ae6 0x1ecc0ea81170f25)))) (q (q (q (w 0xa1e36987951392 0x1c1c32d8b0d0555 0x1d8c3ca87bf19fa 0x30741bd44518942) (w 0x97c2288415088a 0xa1c19c834d142a 0x28e43698a3b0942 0x277c2b9858b0f06)) (q (w 0x27ec35087691466 0x3c340a0820912ce 0x40c5b18bba8283 0x8445eb42098eb2) (w 0x187e1d2804e8947 0x1e143c186df0c19 0x1e2e2d6858b0e6f 0x2b020a0c14102e2))) (q (q (w 0x93c703478f849e 0x119c1f983ba849f 0x1e46217822906da 0x37a3c9cd8b02f9) (w 0x1ca4351479d88da 0x15cc09f825f11ae 0xe0c3f38f688f43 0x11631080448f47)) (q (w 0x1fdc170c2e11261 0xd9a3d2c13d11aa 0x1da40a047a98d16 0x1eb636f83ec8283) (w 0x1d6419781c106ed 0x39e419d47dd827e 0x1fa667e84450672 0x1ba23eec0ff0fb9)))))))) (q (q (q (q (q (q (q (w 0x29ac3ac810315fa 0x1d3c4cd87850c12 0x90a3fdc141147a 0x1fec121ca0b07fe) (w 0x28f43a7899b0c72 0x353a3c5c78b0282 0x2de437487fb8ec6 0x29ac4cd8bbb119a)) (q (w 0x15cc3c286090e9e 0x50451e86ed0dd6 0x1bae180871a8dd3 0x1efc36d84dd0f05) (w 0x28944dc8d1b1622 0x1e54097813f0272 0x25dc374824289bb 0x50451e878b09ba))) (q (q (w 0x394c3b481411526 0x118c0f78bfc8283 0xddc1ea84150d3a 0x7040f383551ea2) (w 0x1d6409f832f0722 0x1da40a0424381fe 0x149c31089328283 0x1c5418c8b2d15f6)) (q (w 0x36467e8d550db6 0x18e425544dd9ce6 0x8ac31c89a08957 0x1dc426e44a7894e) (w 0xb3616680508dd3 0x26f2049c22b0125 0xb3423446ed844e 0x1ba455042cd88c6)))) (q (q (q (w 0x20060a080010f17 0x976348825d0d29 0x198458a85631b5d 0x20260a0878a900f) (w 0x1a52405c6cf1561 0xa12406c49104a6 0x27d43428e630496 0x207626386bd0d9e)) (q (w 0xc6431084851659 0x355436d8715193e 0x1dc473980d919fa 0x13a242c79f12ea) (w 0x33ac4f2481f874e 0x208e1ef82a09043 0x27b4415c6cd153d 0x2bec36d8084905b))) (q (q (w 0x194401f40858ee2 0x1dc457d86db0c92 0x972042c0850d9a 0x4c00a800f08ea) (w 0x1c3c67e86db0c42 0x1dc457d8b2d0a4e 0x3552417c6bd0d0a 0x20c638783190e2a)) (q (w 0x18840a2482f905e 0x1dc43878afb19fa 0x16b441ac31f1067 0x20ee38a86b69073) (w 0xc6413686850ee2 0x20bc41c840307e6 0x2a7a41ec34b0d7a 0x121441e8a910faa))))) (q (q (q (q (w 0xa6a242c8091002 0x92c0d283df04da 0x90241ec6851e26 0xbcc67e86db044e) (w 0x20bc38787711602 0x714504483f905a 0x224150484194d2 0xffc1ef826d1402)) (q (w 0x210441c840307e6 0x16b42428217107e 0x202440086bd0f3e 0x16b441a897a890b) (w 0x1b4436589f31d9e 0x1440a881a29073 0xcbc1048a96907f 0x8ec41f8a290726))) (q (q (w 0x3c9c14d8e9911de 0x25ec4cf8a0f07be 0xfcc201857304da 0x20e476783ff080a) (w 0x121436886cb13e6 0x82640488010d7a 0x11ae248824d08d5 0x1a8c242c6611531)) (q (w 0x1c3c23186ed028e 0x15cc12f832f071e 0x5bc4fa897d0ec6 0x200617e871a8ddb) (w 0x1dd423086db1252 0x1a6c3768a2b0862 0xcac3108e368ddb 0x1c3c11784610ca6)))) (q (q (q (w 0x2bec29382f31ce6 0x284404982f3965a 0x25f42c5816f0dda 0x2a6408183ea8ddb) (w 0xa9c57d89a10c5a 0x25f418f89bd028e 0x2a621f5ca110eb2 0x28441f58a2b0cba)) (q (w 0x1bb463489f5038a 0x29c44be82090ec6 0xafc65543eb8282 0x40c329856f0c42) (w 0x2bec50786390a4e 0x714330899f165a 0x26ec54b8795054e 0x25ec4f9831f14de))) (q (q (w 0x436386bf0b16 0x2a620e2c20907d6 0xcbc1aa88750df6 0x1d640818573071e) (w 0x2a64255838087d7 0xb2c30c865b0602 0x27d406c83eb1456 0xf54104876302de)) (q (w 0x268408183190806 0xffc5088759080a 0x198a1f5c141038a 0x9a454c8a2b0c72) (w 0xc7c04489bd1046 0xfac35e8c6913ea 0x25f41f982090ec6 0x2684081831914e2)))))) (q (q (q (q (q (w 0xffc5088759080a 0x67a1f5c141038a 0x15ba048c1c70122 0x18e413486611956) (w 0xc7c54b88231376 0xc6453789f30112 0x1afc36386bd07e6 0x25ec69d81030002)) (q (w 0xfac00086bf038a 0x7141ff8a0f0412 0x8241f580010d7e 0x26f433084a6833f) (w 0x7162b982271532 0xfae0e2870f08c5 0x5bc253c6c11561 0xfac0cf44ab93ea))) (q (q (w 0xbca1f5c14112fa 0x24e049858b0502 0x24c4fa84a70395 0x67c10483eb1422) (w 0xd52049c14112fa 0xcbc0358295171a 0x337c1858d0f04be 0x1c3c1de84671456)) (q (w 0x7143ac81030d92 0xffc4d084ab1422 0x24c1ea83f3080a 0x5044be819f0412) (w 0x71636280008127 0x24e104819f0126 0x2a6434c83b51341 0x255c1db89a0833f)))) (q (q (q (w 0x1d8c33388d68397 0x27240de42098eb2 0x196c1048139137a 0x1f72104c0ff0596) (w 0x82451582f384be 0x24c0b88a1119ca 0x5043b18a5b1552 0x1c947838376876f)) (q (w 0x17427043eb8e52 0x8ec24d85670526 0xd94354895708fa 0x1ccc48684a30b1e) (w 0x2124466832d0e52 0x321c35188db1022 0x183c09f825f1c36 0x31ac51589331532))) (q (q (w 0x162c075812d1ac2 0x1d8c0b885730b5a 0x2cb4293862d18d2 0x32bc35744ab9602) (w 0x159e19e87750862 0x18b43b184ab0f41 0xa042b38a2b1602 0x25e44de44ab8d36)) (q (w 0x196c0968a990cc2 0xed410881ca8c1f 0x1f0c38383eb1802 0x15cc33089bd086e) (w 0x4fc580862d0ec6 0x3cb446641cb8cb6 0x19761f5859311aa 0x12ac30781cb1531))))) (q (q (q (q (w 0x28ac12f8c6902e2 0x330c34d82810ace 0x50414083b70ace 0x72e34d809302e2) (w 0x14c2105c20b1421 0x3fc0cf83b7827e 0x67e09f85730eb2 0x28ac10584ab8722)) (q (w 0x72c4fa87950c86 0x50404981710b5a 0x72e404814114e2 0x2eea105c76305e5) (w 0x1d642b983b50f4a 0x5c467282f39532 0x2f541ea8a5b1552 0x284420289a10126))) (q (q (w 0x72c18c82df07fe 0x4bc56e45318282 0x198e1fc8b6b03de 0x142234cc3b71456) (w 0x1e5406c8699033e 0x10145ea83190806 0x5041ff8a110126 0x1740bc8e1a833f)) (q (w 0x7bc150812f0d06 0xfe4028826916d6 0x1af40cf83911456 0x14c44fa816f07be) (w 0xfcc20188090ec6 0x24c2028bd50632 0x5040e583ff1422 0x11bc2368b0482f3)))) (q (q (q (w 0xd2c417882a833f 0x72e00086c70502 0x212284c6cd141d 0x3e4416899f0e1e) (w 0x436386cd0502 0x38cc1668a28810b 0x2c545a2869f0e82 0x18c02f82891102)) (q (w 0x237c46c862d03de 0x293c2b78add0f1e 0x1af43a8875f0ae6 0x72c28486cd0762) (w 0x28fa02fc19f0002 0x21402f812f027e 0x436681cb0a12 0x1dc43878cfc80bf))) (q (q (w 0x17c32d882d010b 0x17e00086c70502 0xffc0cfc82f1059 0x414086c700be) (w 0x3c00988c680bf 0x14461a41cb802a 0x358419e880d1e1e 0x20b44ee86850ef2)) (q (w 0x2aea144c6bd13ca 0x3a72166c6bd107a 0x283c284cb011dce 0x190c514813f076e) (w 0x5c42d689f30f2a 0x15ba1dbc7510ebe 0x4fc3ea82af0cce 0x149c0224531876e))))))) (q (q (q (q (q (q (w 0x2bec59687c10db6 0x2aec3ca87710e1e 0x67c29880458c86 0xedc35f81710b5a) (w 0x14244f545318002 0x1d443af813f0faa 0xa2432182cc8a13 0x5c42d685310a12)) (q (w 0x17c00083b70d7e 0x276c12181a08513 0x1e7c4f789e1033e 0x196c02f80010ebe) (w 0x68604981790512 0x3fc33b867b1801 0x1d442b98661004a 0x90e09f839f0cb6))) (q (q (w 0x26ec00383b5133d 0x198412186bf09de 0x1d440b8879f0ae6 0x684144865b0002) (w 0x24c09f8179073e 0x2c8c1748f50800f 0x1d7c0f381c10872 0x285c09f839f0ea2)) (q (w 0x2a720f3c32f06d2 0x79c0124085810a 0x28243878ef4804b 0x214012879503ae) (w 0xe7c32d875f0f3e 0x75c0f340258126 0x9435f8aa5141e 0x1d7c1cf8007055e)))) (q (q (q (w 0x24c0bc82890002 0x2163218a28800f 0x5c42d680070089 0x68404981790002) (w 0x1c3c77a882c800f 0x6864f987950d7e 0x7bc075839f0a6d 0xfd474e82cd0c5a)) (q (w 0x16b40d086431602 0x1d4400081710ae6 0x17c14480070cb6 0x198a003c09302f2) (w 0x21c41a841a180a2 0x206446980ae83af 0x21bc43a8acf0dde 0x1d7c2b9832f0e22))) (q (q (w 0x1afc50740af8ea2 0x285c05788311412 0x10145ea800106d2 0x27ca0f3c3d507fe) (w 0x2aea0cfc19f0d7e 0x1a0c0d042439062 0x32ba0d0c75f0752 0x1240d08905068a)) (q (w 0x9a41508b6b1e4e 0x67c1ef824300a2 0x435e831903ce 0x2f541f9840300be) (w 0x5e400383ff080a 0x133c58240078126 0xe7c000878f09a2 0x92c203405f827e))))) (q (q (q (q (w 0x20743608aa082f3 0x268416f82f2833f 0x8241ea84050632 0x1ba4550820b1456) (w 0x296c554817119ca 0x28aa0f3ca1101fe 0x129c55042098956 0x5bc10486431062)) (q (w 0x16b450881e713ea 0x1fca0f3c79502e2 0x1ba4550824f0c1e 0x5c42b9813f0736) (w 0x8260f3806d0502 0x323c1de812b18c9 0x4ae58083ff1ac2 0x27d40b7819f1561))) (q (q (w 0xffc0958a2b0412 0x5c40a0858b03ce 0x17a095c0070126 0x283c07f875f004a) (w 0x4ac00086cb0d8a 0x16b40228093000e 0x1b444f9809302e2 0x4ac00080070d96)) (q (w 0xda450b80ae804b 0x684514404581fe 0xf542018319008a 0x24c50780ff004a) (w 0x1c36586d113e6 0x5e2012c12b0002 0x1af44f9802507fe 0x4ac00086d10d96)))) (q (q (q (w 0x1e2c58007098e 0x2902012c6cd1481 0xe4c75240458d96 0x5d4136883a80bf) (w 0x12245d240938ee2 0x1d342c38d33015f 0x6942578093068e 0x1dc4342846b1192)) (q (w 0x290435f8a3b0c2a 0x277c0228a330f2a 0x290c00086bd004a 0x324a003c141000e) (w 0x8144cb4025837a 0x38cc20b80b0808b 0x8fc4408f591b92 0x164c37988d5047a))) (q (q (w 0xcbc1d087590ae6 0xcc437a40b184be 0x506399812b8666 0x10f421d416f86aa) (w 0x186438a828a833f 0x69638a86188343 0x24a20d0c40d0341 0x198410e41e78e36)) (q (w 0x19cc6da42098cb6 0x2cda105cc930cda 0x90e537821d8dbe 0x1b4c33986eb1251) (w 0x33cc64984431622 0x1a0abc76902ae 0xa26121824f8fb6 0x299a00ec01d1925)))))) (q (q (q (q (q (w 0x30ac53342af843a 0xa2614482ae859b 0x1eba174c7950c65 0x3bf2179c6fd0ca2) (w 0x2ebc2da43338426 0x1ecc1ea816e868f 0x2b9c2ca862d0902 0x1fdc58a890d0f6a)) (q (w 0x2adc46f88d911b6 0x2a7c3b186c90942 0x2a9452b879518be 0x1f6c2b98759000e) (w 0x3d620b7c0071de2 0x1b243b18451082a 0x1aac13080de8743 0x15440a287070c26))) (q (q (w 0x103433f84410c32 0x26ec17482010516 0x16341d08a2902ae 0x22e448688f31806) (w 0x236c5678881162a 0x128455b88df11b2 0x317c54f87630d92 0x2a94277899f0ed2)) (q (w 0x1d6400385730b5a 0x3fc11c80f50206 0x1c778816f0fb6 0x267c2068e7882df) (w 0x28a4222838d0676 0x8244dd87691c62 0x198432d80070ae6 0x10ac003816f0fb6)))) (q (q (q (w 0x98414a416f800e 0xb7c1ea893100c2 0x2b9c316850f0f66 0x21443fb8b150f6a) (w 0x1863ac88df11b2 0x2c437f86791441 0xf64145862d165a 0x196c5cc8e31060a)) (q (w 0x1d8c25080610b62 0x1c5288a931522 0xc6c2b987690f2a 0x1c7788a970d9e) (w 0x3d24240814080c3 0x1fdc4e8890d0f6a 0xf8446f88d911b6 0x140432983d88163))) (q (q (w 0x38c474b830509ee 0x2c42d8865b1732 0x2a4436787630942 0x2a5c5288a93132e) (w 0x1e5400385730b16 0x1b6c0f340b18ed2 0x79e3b18cd88283 0x8060c0881508a9)) (q (w 0x2c2104c3c5081d 0x1860038ef100c2 0x55c220828b05d1 0x1da420a8f591442) (w 0x154c06f81a68163 0x1ebc13086f90e42 0x1c1c30986490d56 0x2c436d89291dfe))))) (q (q (q (q (w 0x2204486891b05e6 0x16b446f88db159e 0x1e543ac879f0ae6 0xc6c3678a930ed2) (w 0x12843b18007152e 0x26dc0a38a208163 0x2cb437f833b0cf2 0x38c474b87190516)) (q (w 0x79c703865b1732 0x15cc2398a910162 0x3d408187690f2a 0x1c77880ff0472) (w 0x184081899700c2 0x5bc4f5816f18be 0x2c623e825c80c3 0x184507824f140d))) (q (q (w 0x3b4c40840618512 0x55e1ee800681bf 0x5be0308a9900c2 0x16220d3c1571531) (w 0x2a62073c0e70c4e 0x1bf4572424f8fb6 0x98629582da84bb 0x32e2144c5fb183d)) (q (w 0x1d9c71942db867a 0xe363a98f1e85d3 0x17a1d0c5fb1ee1 0x11c466b405f8ea6) (w 0xede22b83d6876b 0xfa21ebc46d0fbd 0x17e474143e98eea 0x10363a98e9a880f)))) (q (q (q (w 0x3d6220bc39b1eb9 0x8e403744398eca 0xaee23782ba80df 0x3bf2155c7650555) (w 0x1d8c633443b8baa 0xfae3b283ea88af 0x2b72235c7631be1 0x3dc052446d8baa)) (q (w 0x161b48004814b 0x185a237c7670d45 0x10c18844718ece 0xc462ef857a8087) (w 0xaea21cc38f0871 0x178405240418082 0x1c8c3168c00814b 0x1b46b242bb87b2))) (q (q (w 0x3da41a68452894f 0x12ae19e876f195e 0x1a267cc5f00c2 0xc1415d44d19812) (w 0x35b467e8ad3082a 0x84c728865b1022 0x1c2b98a910666 0xaee09f87950ed2)) (q (w 0x204467e8ad306f1 0x1c1998e510cb6 0x1c1c6b64379827e 0x15cc3d0865d0cb6) (w 0x2a5a277c25f027e 0x97c1bc84ef0d86 0x1fa452444ef8ed2 0x81421d865b0a13))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc5ab83f7132e 0x97c1bc84ef0c5a 0x14ec00384490576 0x272215dc7950ed2) (w 0x19b422289010672 0x1f6c4bd43798ce6 0x13be2688a208877 0x1c15dc3950575)) (q (w 0x14ae59b84ef1632 0x16bc32d87e9134d 0x27ac02780070666 0x14ec29589dd12c2) (w 0x18462f84cf0ed2 0x14ae3ed8a6e8667 0xccc5bf8af90c12 0xaec2774333800e))) (q (q (w 0x1f6c54f42bb800e 0x14de0038a910a63 0x1da44ae83790fd1 0x15463ed89ba86f3) (w 0x2cdc1438339088a 0x10541bd814706f2 0x1da42b9858b08a2 0x97c36484a1000e)) (q (w 0x106c7ab43798a6e 0x1c1c48682aa86f7 0x79c49488db0aa7 0x1fa419c865b088a) (w 0x25cc59b89b7050e 0x1284364837906f6 0x13bc15d853704be 0x1da400385730b16)))) (q (q (q (w 0x317c26783331296 0x1eda030c061000e 0x19478542878d16 0x1b2454f40658ab2) (w 0x3c3403042bb8d9e 0x2d743784061846e 0xde66cf82aa8667 0x173416644cf86e2)) (q (w 0x13be29187ae859b 0x233229bc061034d 0x1aa22acc8d51eea 0x19426a456f9b3e) (w 0x92032c6cf09a6 0x5ea012c7951a56 0x1fe4408457b840a 0x163611f83568b0f))) (q (q (w 0x18603085350a6d 0x836106821312b5 0x1d9c0dd873317fd 0x174453341bb827e) (w 0x14341eb45378b9e 0x1ca444d858f0cfe 0x11c440888cd11e6 0x11c62e785731da6)) (q (w 0x3024255cc5f0955 0x14362e7816f000e 0x196c33087e91375 0x36d436d841508e2) (w 0xbcc63583950ed2 0x84c3ca8b570c5a 0x11c609f85cf000e 0x368461b825f153d))))) (q (q (q (q (w 0x131c03684150c1a 0x1f6c6da84710db6 0x3f410980f1027e 0xe542d687690b16) (w 0xbcc63585cf000e 0x173c003843b0f2a 0x3e43ed899e81e3 0x18428680f10876)) (q (w 0x3c62e7816f000e 0x1342238c7690a11 0x114429844d18b9e 0x173c00387690ae6) (w 0x173c29580068a13 0x14ae3ed8caa8a1b 0x111429587f30a61 0x13441ca850d0a12))) (q (q (w 0xce41a684710cb6 0x18240ea86d307ee 0x3c43c18b7f0d7a 0x1c224806101d6) (w 0x3c63b485cf02de 0x3c42e7842b000d 0x19cc222831281e3 0xb6c16981728627)) (q (w 0x1c943544173867a 0x21245cb836489a3 0x14262378c87065a 0x3c607885cf02ad) (w 0x1a1436987131bb1 0xa3c19f8d2282af 0x21f432d884d08e2 0x97c36183710a12)))) (q (q (q (w 0x1b6c20a81571522 0x102c63582f31dfe 0x15cc4b9814b027e 0x11243b4879501d6) (w 0x2a5c18d8a21072a 0x154c3df440b800e 0x26dc0f3844511b6 0x1284238837b0cb6)) (q (w 0x97c57c83f70672 0x1a945bf86bd03aa 0x12ac510840b0f06 0x15cc003816f0892) (w 0x27ac3ca806101d6 0x1860788a990ed2 0x1842e68df50a6d 0x1860788a990ed2))) (q (q (w 0x3c612f86c91951 0x3cfc0a083c5088d 0x22044868d5082df 0x336a0eac8df11b6) (w 0x3c34030437b9172 0x18429a81a700c3 0x1afc36389f280c3 0x27ac3668a96834f)) (q (w 0x33ac70888208817 0xce43cc8174888f 0x14ae3a087b28a1b 0x3ae43a483430125) (w 0x1a049c2710cf2 0x1e03085d310b2 0x18653786bf14d1 0x14c6322864b007d)))))) (q (q (q (q (q (w 0x26da29ac4310db5 0x80c0f889530f22 0x163e11682f48aa7 0xe2a2d7c83115f5) (w 0x9dc0ba45b1865a 0x191432589328ba7 0x185617c81748c1f 0x5a18bc317102d)) (q (w 0x97200bc6450c96 0x11dc4b546178c96 0x14942d1462788f6 0xcc619883548c67) (w 0x1dc42d786db0c1d 0x135400580b08c87 0x126c2a384c10d9e 0x1b4c6238a970d6e))) (q (q (w 0x2c6263876b0d0a 0x19763b586d91721 0x11d20f0c64f03c1 0x125c2498013002a) (w 0x199e2468a668cc7 0x193c31781a503c1 0x4fc60541a58f2a 0x1c4c3398d6c83c3)) (q (w 0x13dc27d86748cef 0x660a880188ceb 0x12f435d854f00b5 0x43408e8902897b) (w 0x1a6603582948d07 0x31a34fc31d0529 0x52469a40a98152 0x52602881a2818f)))) (q (q (q (w 0x9d20d1c7db1465 0x208a13ac31908b2 0x257c3718a5d04d6 0x1cf40a246a38112) (w 0xfcc35183188d57 0x13a2351cf4f15f6 0x1c3c24686e31d66 0x1b663ba85348d5f)) (q (w 0x22435186af0c1d 0x1a8e521897d13ea 0x2974376c0791a51 0x1b6c39e8b85023a) (w 0x1bbe4af848d1d66 0x297437e857f0025 0x183c7a78ae50b46 0x1c3c246895f0dde))) (q (q (w 0x2ac43ed86ef9486 0x176c2e6897d14e2 0x1bc611b85d70bb2 0x2cc436d82d701b1) (w 0xffc5968d3106ce 0x85a379c7db1486 0x1e2237ac97b0fb6 0x5c435146fb98b2)) (q (w 0x13a428d856a8d47 0x8bc371848d0d5e 0x29044f983f50112 0x27c228dc6a30faa) (w 0x168a351ca291956 0x1a8a390c6450afe 0x26ec0a286610eea 0x185c6da47238b5a))))) (q (q (q (q (w 0xddc09784cd0ce6 0xef4514832f04be 0x12343908723044e 0x2204567870f1ce6) (w 0x1b1c3bf892f124a 0xe9e1d387530ebe 0x36d43a0c70f0db5 0x1dc42d786450c96)) (q (w 0x1f5452083a7153e 0xe9e378851b0dde 0x168a1eec7d907b9 0x11f431687210d56) (w 0x22e447984d30cfe 0x28aa28dc8db159e 0x16cc097814703ba 0x12843878e730a36))) (q (q (w 0x1bc42d68aa10d82 0x2ac41d38a710aba 0x198452183f503de 0x5c44fa861d137a) (w 0xf7452186e907ba 0x1bbe18081408d57 0x28ac3ba86190702 0x146c2d9812f028e)) (q (w 0x16b44de866103ee 0x241c4d08ab10aba 0x9723b5caa10942 0x6f633981bd0c1e) (w 0x1c1c0978e210555 0x97c0de87c3099a 0xef45158cdf065e 0x1c3c739876b044e)))) (q (q (q (w 0x1bc45508d190942 0x1aac3678a430696 0xf741d38a711562 0x9761ee8a430dd2) (w 0x32ac1c68c811705 0x1aae4dd86611452 0x1c845b58e491269 0x5140a086450afe)) (q (w 0x128435587750862 0xc7c2d68ecf153e 0x1dac41888348ed7 0x23ba3b5ca6f0b5a) (w 0x392449a8275021a 0x1c841de8afb0b4a 0x1c8c35586450afe 0xaac6dc845684eb))) (q (q (w 0xef4514825f0e47 0x12843878275044e 0x2de4567892f1102 0x9d63af840d124a) (w 0x10dc5148ae31375 0x36d436d8535082a 0x1dc42d786450c96 0x24bc4408275153e)) (q (w 0x27cc40f8447081a 0x1f545378a410ed6 0x1bc41d3825d0ebe 0x15143e1425d87ba) (w 0x24cc75984df1d82 0x1c840a2873b015e 0x16b4387848d0dc6 0x5040f18b6a84eb))))))) (q (q (q (q (q (q (w 0x10dc3ba83f90596 0x2bc7598932874f 0x33f43e1873b1d82 0x123437181bd0e42) (w 0x290c2d68275086e 0x2b1c387851a84eb 0x81c2d689bd0cc2 0x1b042ae89071342)) (q (w 0x103655084a11562 0x20440de84f313ad 0x28ac09f839102f6 0x12842068437074e) (w 0x2a8413a8a710d82 0x268410380f71562 0x37a13aca43120e 0x105406fc17b0cb6))) (q (q (w 0x1b6c09f83911732 0x19f46988a2b0e26 0x16b413a87711062 0x241c4d0820701ee) (w 0x321a13ac97d1486 0x1dd451584f384be 0x12344088721028a 0x4e433081cf0e1e)) (q (w 0x241c4d085ad137a 0x27d44be861f1486 0x1bc41ee825d04ea 0x97c2c3817a8a37) (w 0x29c233ec13f065e 0x25f4378840d0a36 0x2a841ee8a4304ba 0x19f451582cb037a)))) (q (q (q (w 0x81c07b8aa11a32 0x187c52189071342 0x97413a89f512fa 0x290c37486f107ba) (w 0xf54042427587ba 0x2b7c34e83551b1e 0x2d745698acf158e 0x2944098811034e)) (q (w 0x16b409c8661039e 0x3dc1d487530ebe 0x120a042ca9f12f6 0x3d44206c37707c6) (w 0x20445ae8ad300be 0x4fc197817b1026 0x120e07b83a90ebe 0x120c51486170415))) (q (q (w 0x81c55280851376 0x25ec5208907133e 0x28a40f080de810b 0x14d45cc8415086e) (w 0x192c6da87130db6 0x2143b885af0c8a 0x241c4cf80f7040e 0x1f544bd8a410752)) (q (w 0x1bc41ee825d04ea 0x5ec438805e81bf 0x391476841e18726 0xe4c19786c704be) (w 0x2b3c52c835484bb 0x5ec409881116ba 0x4fc1c8820701ee 0x1c9c1aa4275865e))))) (q (q (q (q (w 0x2d7456785b515be 0x3b64241c8131022 0x25f4799813901ee 0x378c2d9451b8696) (w 0x120e241817a8a6b 0x1d2c1c1461781ee 0x51c279476b8e7a 0x8c404382a089e7)) (q (w 0x28ac37183f904d2 0x16b44be861104ea 0x241c4d089bd0cc2 0xfcc1ef831907aa) (w 0x1cf42bf8144810f 0x19fc23e862d0b52 0x2b3c45c88f309a6 0x28ac0a385b311b6))) (q (q (w 0x12840c5818903ba 0x2bcc1fa855d0d82 0x100c55080d9010e 0x2ac400385ad1062) (w 0x26844de81f70cc2 0x29641ab4087920e 0x204411d8b5d159e 0x1b6c76c8e0b1026)) (q (w 0x1c3c371832f0722 0x184409c80f71456 0x1e542d6897d0086 0x34c44de89071342) (w 0x16ca021cafb0b3a 0x23cc5158acf028e 0x624739867f03ba 0x2bcc1fa855d0942)))) (q (q (q (w 0x2ac40038aa10086 0x26844de81f70cc2 0x21c57d862d120e 0x21fa021c6f101be) (w 0x51c7a883911ed6 0x10e3748042810f 0x10c3ad84dd1a31 0x204c3f88e0a8087)) (q (w 0x5ec371848d19fa 0x4fc13a83910cb6 0xf5441883a71456 0x187410380f7086e) (w 0xfce48389a10892 0x138c1e981ab00f5 0x39cc371843f02ea 0x1f0c39f87190a8e))) (q (q (w 0x167433986db1d66 0xa043ca8afb1a62 0x34641f9407b886e 0xc7c308807b1062) (w 0x37c37885ad0086 0x28ac66f8c7e8087 0x18640c48dfe80f7 0x146c579807b077a)) (q (w 0xd2c00383d50632 0x3dc33e43f393ea 0x337c03d8af5087f 0x34c436d87751456) (w 0x39cc5508d1907e6 0x19840fb86e90e1e 0xd2c3788007137a 0x27d448389a101be)))))) (q (q (q (q (q (w 0x37fc30c407b8086 0x9d42418a2b025e 0x25f479980f7040e 0xf5421b89a10696) (w 0x13621f9c3190806 0x337c0de87f3025e 0x89c57983bd1456 0xd2c378800707e6)) (q (w 0x10c4fa890701be 0x6f618c8aa100f6 0xbf421f859712f9 0x19ec3e18a2b19be) (w 0xc640de865b0586 0x241c4d0834b0de2 0x1ec21b804313ea 0x81c33e41bd9542))) (q (q (w 0x20a44be42c381ee 0x945158cdf0586 0xd2c3788aa1037a 0x10c4fa89071342) (w 0x190c68c807b086e 0x212021c07b086e 0x3b3c355407b8892 0x77454f8a6f192a)) (q (w 0x100c2d683f50312 0x1aaa0dec07b0c0a 0x32546da8ecf0db2 0x18142d68a9f14de) (w 0x2bec322864b00f6 0x10c46f141bd837a 0x198435184570b66 0x2a7c5378c9513e6)))) (q (q (q (w 0x220456785ad1376 0x31143bf892f124a 0x6f440f807b0c0a 0x20ca03dc7530ebe) (w 0x1ee2d6807b1062 0x1c8a0dec25f08ad 0x1dfc12f892516f2 0x69c5378c951452)) (q (w 0x18141de881f13e6 0x2a7c0428227063e 0x1d4c3af84490b5a 0x192c6da4085886e) (w 0x1dc42d786db0c8a 0x1f5403d8437010a 0x10e06f86f10086 0x1ee0a38c830719))) (q (q (w 0x3af2042c13f04b9 0x290a06fc0430fb2 0x10c06f81dd87ba 0x1ca4393846e8087) (w 0x97c27989250efe 0x37e1ce875f034e 0x27cc06f8833153d 0x358474e8a291956)) (q (w 0x198450783ff0b5a 0x2a7a12ec7d51376 0x5143bf87710d3a 0x16cc2da84150e4e) (w 0x2b3c6438ed3125a 0xe7c0bd88111032 0x26ec09c875f0b5a 0xb0c36c8a288587))))) (q (q (q (q (w 0x974075811f0dea 0x1984322864b1b6a 0x267c4dd8b0103ee 0x1bc43cf8907141e) (w 0x1f6452087d50086 0x89c73a425d8faa 0xb0e097813f099a 0xfae1f58f2f0efd)) (q (w 0x69c1ce825f0586 0x39cc0ba8f1313e6 0x1dc43838719153e 0x19cc36d8a290f86) (w 0x19143258db50416 0x1d7c21b8a0f1602 0x9743ea80430de2 0x82e3ec87d51482))) (q (q (w 0x13d212ec11f0de5 0x156c3f685090af2 0x18c07580ed0e3e 0x226c0bf817b0cfe) (w 0x97c279881111e6 0x1b0c2b38a2b1986 0x19845548a5b0d36 0x2c0431683ff03ee)) (q (w 0x1bc43c589f50272 0x34c42978c2f1342 0x1bd41ee8a4307fe 0x82c5088ab104ba) (w 0x1182031c79f0086 0x87c11883290e1e 0x290c1ff825d00c6 0x284461783dd1562)))) (q (q (q (w 0x18e10589bd0086 0x158c18e891f0945 0x2c05180a881db 0x343c0d5816d0092) (w 0x11940f581ed05a2 0x3b2054c9570452 0x27d2076ccc30d86 0x3b6c05480ed0812)) (q (w 0x2a843e1813f0e0e 0x1be433986db1456 0x9432586431d66 0x10dc37a8b2d1a62) (w 0x290c12e83ff1602 0x16b43cf83dd1562 0x82c5088c2f0de2 0x3c72012c0630086))) (q (q (w 0x9d44b040438dbe 0x9d44ae4063930a 0x9d44ba40a99302 0x9d44b640ed9332) (w 0x3b41c787f31322 0x18e03180a9028e 0x4e40fe83a50c2d 0x26ac4b289dd1312)) (q (w 0x322031c53b00c6 0x31240b580490146 0x32241c08231068a 0x2a67188675077a) (w 0x15a40548eeb00c5 0xf5418082fd0086 0x18bc57d81411db6 0x196c33a86450b5e)))))))) (q (q (q (q (q (w 0x38c47b281450db6 0x3a0448387950b5a 0xe3c02740638ed2 0x5b61c4867e81db) (w 0x276a031c70f00c5 0x1cc44fc84511dd6 0x15a4360846b0152 0xc0417e8a011462)) (q (w 0x5045048edb0086 0x1c1c32285af0c5e 0x3d940a286db0cea 0xb5448385ad1c62) (w 0x263409c8a0f0f2a 0x26a43cf87691d02 0x10cc5bf40a980c6 0x3b4c408817f00da))) (q (q (w 0xb543be80070736 0x10c44fc84150f2a 0x19fc5818ac68357 0x2824219855d0942) (w 0x6ac4ed818316fe 0x2a421a83d90c5a 0x2634507813903fa 0x3a0403182d51352)) (q (w 0x1e543be80070f3e 0x1a2439040638ed2 0xd22054c6071832 0x16a40b783c70222) (w 0x1a1c34486d30e9a 0x1ecc5728769166e 0x391c0a041118f2a 0x1e542078f3f0686)))) (q (q (q (w 0x10ec4b3416f8ed2 0x12840d18c948307 0x82e02e8ac50357 0x97654f87db1475) (w 0x3ac2d48689166d 0x1bc409c81fd0906 0x1e543d983d50afe 0x191457280a90306)) (q (w 0x9743b180250ed2 0xb0e2a889ac84eb 0x187c0b781a104e9 0x15fc32d82c30222) (w 0x2a40c187b30c5e 0x191457287951c62 0x18c3b485ad028a 0xa720d0c6f1004a))) (q (q (w 0x3ac2d4868f0416 0x97418082fd0906 0x1bc42d681410a76 0x2b94718865b1252) (w 0x4e43ca87b307aa 0x1b845c88eed03fa 0x2f9c62f80250ed2 0x2a40c181a11dda)) (q (w 0x514322857f15ca 0x18c16187690b5a 0x16aa0d0c6f1004a 0x1f6c50a420b8d12) (w 0x3c6401242759452 0x1d9c1a38f50853b 0x198408882750ae2 0xa740c18139082a))))) (q (q (q (q (w 0x1bc403181a10586 0x6843178679004a 0x3dc3ed898a8223 0x5ec3968c1285a3) (w 0x1f6c69942d58906 0xf8416a43479b6a 0xe26520899f1dae 0x21c1ea84531429)) (q (w 0x1f6c4c580f705aa 0x187c088864f0712 0x4e40d084150cc2 0xb0c14e818303fa) (w 0x21e378802500c6 0x21fc5d681ab0b65 0x9d462f8f5104ba 0x16b43708eed1722))) (q (q (w 0x68420a86610ed2 0xb0c14e81830272 0x21c378802500c6 0x943788063182e) (w 0x11e409485a880c7 0x198c00a800f0026 0x241c043cae50dfa 0x19b43b486db1d02)) (q (w 0x3602088c4371c62 0x206c77585310c3e 0x72c2ae867f11fa 0x11d423c85a70c06) (w 0x240407b82070252 0x36d400a800f0026 0x444316864b002e 0x1da436d8e81120e)))) (q (q (q (w 0x10dc718866d0cb6 0x3cc3258086802f 0x38c436d866d002e 0x1da421b89071d02) (w 0x1e5422283d8802f 0x44621589de810f 0x1b6c33686fd068d 0x1da457280871c62)) (q (w 0x1bc40128063002e 0x5ec1688ed68343 0x3d4409f887f1032 0x3a040c18bf317ce) (w 0x1b6c649841504ea 0x191432583470ce6 0x5c60b81a10c9e 0x94378876900c6))) (q (q (w 0x18e18b8180802f 0x39ba0d0c1d70301 0x2fac26b41ab8c9e 0xddc398856e8397) (w 0x1cd421041d797fe 0x1fcc36481d70cb6 0xa76250876704be 0x3622168c6070df5)) (q (w 0x5fc6d088170896 0x1cd40eb43178736 0x167c3d441bb8376 0x2c0459b8b7f165a) (w 0x38987fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,14905446628856175190060),(2,6752310019544418820119),(3,16979255381),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1139527815793483863),(12,1040432130579177619),(14,1139522868192993376),(18,1139547059461562455),(19,6752323566078972657687),(23,65289890352962715876794501),(24,8707881124070914588813),(25,103366241173637),(27,108312969494662),(31,981897982156013608),(32,342312608973602825),(33,16711852233),(34,702614322790277145),(35,127006747828393),(39,11274756136),(40,106115691372716),(41,1035941177416278159),(47,11363739317949035880468),(48,1035937873579024456),(49,17281748995341499459411999600389816328),(50,29962043701681905977858710483761782964475029241862),(55,21761550277852453192908804),(61,2454429081983027260147209089753119),(66,2454463747024210344919575436795929),(67,139102986428575),(72,3166850113202627106908418604445470220431294481),(73,1044962119425294505),(82,299616552193145460409961259033),(83,869283245211238424),(84,76473745677189817816490137),(85,106115020087441),(87,1139538264241840329),(88,29963604948510747199517306771005881216103864410120),(89,9224480048821309071494),(91,8389599328),(92,7121258445356623724598),(93,8486502177488013353110),(94,75564874335436931207626906),(95,1024121),(98,7047444454062500708488),(99,767558490878600102642631122951),(102,905329640121639048),(103,869283249036984348),(104,6494042136800291659911),(107,725166958697775132),(108,12953575596),(110,896324638145159302),(111,27916242338089336279669326677901828118),(115,117661972979867),(116,968373436022988947),(118,92362802389045),(120,2089306092920198452038083394478102),(121,981897982156111924),(128,824246153117728864),(131,869295344739131545),(132,707149264137011296),(135,139101174210653),(136,105564391350312),(138,9150409306713055330424),(145,8117540287063193264261),(149,32702415023542671729326757736682542253991788879876),(150,9150287705672744869909),(152,76170886807767536089759877),(160,1139545961091547310),(162,9335160506666496540830),(164,1040437629076996246),(165,702645111196655637),(167,212945636025492529259076435972),(170,972864940955279495),(171,16711999695),(178,9297983259302731743356),(182,84930617919666947590062112),(183,42041886206682125696333707761551769756),(185,9150409318807817584760),(186,12483674284),(188,8560244123286015221929),(193,105563317608472),(194,127006546518191),(200,106115691282591),(207,12819202207),(208,1785000614852978234564148115701768),(209,900825486174462024),(210,1139537713613430941),(211,92367097765991),(212,9224371956933029240979),(213,1139548158973976733),(219,105015642783903),(220,846786653761943454492976930847),(221,160630559239934251580816217814849508548630),(222,8376892688969730191000593328693289),(223,6051090555311380414516),(224,3467926510924654673666570325428976252306505748),(226,544992185599828041),(229,17281748995341499459411999600389832712),(231,693273021577830175329086578713),(234,6957158679337665959704388629356582),(235,160630559239934251580816217814850313961494),(238,136352327729249),(239,118211795820692),(240,2454389457624683023001919437324308),(243,103366958029716727928602697),(244,8191196629828961018006),(250,26296534901074886576562205),(255,1139538263839187145),(256,14622826463781012785452334390976872456),(260,7084410015749225414812),(261,8744806150612281106580),(262,702645111263600673),(267,684615317376630808),(268,70126036420842894237401220),(269,106115691421877),(270,2040009),(271,106115020169376),(281,1040449724912705683),(282,1071984270166646959),(283,2039897),(284,548888),(288,1004424227301474462),(289,16711024712),(292,815247201072816281),(295,136347495833665),(302,126456722931809),(304,130302598054029),(307,869283245211238428),(310,1040433780048076967),(314,105565330874422),(318,105014636109975),(321,106114684543133),(322,8560307180278673342613),(323,1139538813594861733),(324,999917329071923353),(325,139100905914525),(326,1130524467044843668),(328,103669226170917107970375688),(334,42041885941731521417400582006276169750),(338,7121294493398921978023),(339,106114214764697),(340,990860094185406516),(341,108202919607636518030991401),(342,307041168638461097597651427356),(343,16710893640),(347,9113736524087724253348),(348,1126036810940031135),(349,126450884223017),(351,137453853221047),(353,105563720261662),(355,1135034664614461636),(356,106115557138606),(357,139103120662711),(358,136895640838216),(360,136903493329049),(361,99517749108884),(362,15620214017937585642841472216059789332),(365,100617461899397),(368,3434472669205577010997255577311417814017540102),(369,106115557081245),(370,89465565527763906139070502),(371,138546586198112),(372,11437373169657520111635),(373,16912425072),(374,9334903780586948034588),(375,16912425073),(376,2064505),(377,139104999809181),(378,869295345208918173),(390,105015844151461),(391,16912425056),(392,3813588059840100953665745196412329075820142596),(393,1126035160665809055),(394,106115489849489),(395,17281748958197857044670104453683265544),(396,139101174472878),(399,1139516819939516569),(408,93091568025199964062130196),(409,126037490086533300331364372),(412,139100905971886),(413,1108007565802176671),(419,981897982156210273),(422,139100905988277),(423,869299193835159697),(424,11363464596172608667668),(425,100617260728470),(428,1139545961628442807),(429,9150274193224595308596),(437,8376892688969619483514553105850423),(438,869298094457749649),(439,8389394497),(440,11437260579666835849238),(444,93998041227164625228193833),(445,1052283189384296471174108749841),(448,104465886920854),(452,1139547609218162869),(454,13872496536165005320245),(460,1121512868871053481),(464,968391028141875336),(467,9335088435326482718879),(470,106115489857681),(471,100063947530294),(473,136347831435361),(474,32039670540121858879045636),(475,869299743725363377),(476,98964167467060),(477,106115355779217),(478,139101174423712),(479,8043748802220925706372),(480,122058073063596),(481,9150148067694473830485),(485,106113543676049),(487,1108009767241474203),(488,122058743996573),(491,2804229396311381688324),(492,1139548159443722414),(494,16643792961),(495,106115355779241),(500,1126030763625996460),(501,20106967032958327989299375140134764566),(502,1121513969188143256),(504,1004424227167240348),(506,139101174309024),(508,1139516820879122592),(515,75264118773201901591314632),(517,92367097765984),(518,28317910111543316023348782718549042040115585851414),(520,1130533811484336284),(523,93695551328666361425813529),(524,1139546508364259497),(529,869283249036443676),(530,100063679094838),(531,12080619572),(532,619044377067098614631819894934),(540,11437445230550093045801),(547,109962438058089),(551,9076694401208206639236),(555,1022569908321500267456127115302),(559,2535563671855448907461402672087084),(566,2393557092255555536847344857432084),(568,76473745569078685533126837),(569,810731502253547541),(570,108311694327940),(571,109411205955716),(572,116008275722372),(573,124804368744580),(578,1116958684661604383),(579,1139528917520589001),(588,954875284611965060),(595,5679292592766211999118377204523028),(597,1139547607204798632),(599,1044962122311262409),(606,609136323133350497794323972231),(608,963883583378350214),(609,1035941177416278150),(610,1035945575865442438),(613,136347831435377),(614,999893686014959766),(615,18278994567678179608431527191204118550),(616,108203214814089044510162982),(620,999895335282401430),(627,8560262140434176327816),(631,1139548160517578949),(632,810733705034899477),(634,15053020595190753755202),(636,112709740839044),(638,7969952812676565639318),(639,113809252466820),(641,11364045576467592421401),(642,120406322233476),(643,7969714099905612619911),(646,1139531664151920812),(647,139102986289309),(650,16644022392),(652,16913465464),(661,139103456428220),(665,103366375415977),(666,846808417599563520643818897447),(667,109957136179285),(668,9076622340864584392851),(670,100063947268150),(681,76471679358049257768853529),(684,6916593860130362618856494126784550),(690,869283249305419806),(694,14027391120),(701,693273020766173422891324063764),(707,84931392511760914035556374),(708,981902380739747986),(710,762606125114837128110189740037),(711,869295345208893585),(712,12544200349672429617172),(715,106114684543129),(727,139103724863681),(728,9076653868810755031091),(731,869291496783978649),(732,1906764406486890619787100750528520),(737,999917878962077846),(738,9076798003793396162710),(740,7969952822025367494789),(745,1040433780786299047),(775,9335169515514951745656),(778,105015844151468),(780,139104194322604),(781,255042247670922653255986462727),(783,92362802372633),(787,70126220757662196286144644),(791,16980345005),(793,8744747601617900683469),(810,138553297895580),(812,3088737),(814,136904701550793),(817,119861063303365),(819,117111209590856),(826,122609909473438),(827,1139547610426237087),(828,12819292332),(833,959350843269759072),(844,732891938021731965830582026257),(847,732894659248524227467725119496),(848,16711753881),(850,16710942816),(855,626462949731906940111397658760),(857,131404995559591),(876,139102114029751),(877,139104731390142),(885,131407076245671),(886,65289669037080275546480775),(887,9335160518212442374311),(888,1139527810223382615),(890,684615319591223320),(891,693273021504043183640481521672),(898,138554371571884),(902,6004071144361475550670806034186248),(903,16980123839),(904,11363577188362450542617),(909,131407076245678),(912,1139531116745236676),(919,1139548161188806849),(923,1121531561508503704),(928,139104731390145),(935,139101174210713),(949,116011228913830),(960,1121526613840388293),(966,812122821504678280811744927761),(967,19608019702233996569353259602680119304),(968,1139516820879040657),(969,17281748935912820717339922856696512520),(974,262470492295739760873408970758),(977,609136019684333936175377432744),(979,106115154460822),(982,1121524414682923160),(993,15973728446),(994,1121500773102297238),(1008,1751936540138848260),(1009,1769950938648330244),(1010,1787965337157812228),(1011,106115489980583),(1013,1823994134176776196),(1014,1842008532686258180),(1015,959366236768223379),(1017,2089320948503085798942478038278166),(1018,3514653),(1019,3547445),(1021,108202919607636519910301769),(1024,131407076245681),(1026,3514641),(1027,6916581478613943833437058046877713),(1029,1116958685332578345),(1030,1044959371854258309),(1036,3514649),(1037,3547417),(1039,92367097372725),(1042,689132664120836148),(1043,3547421),(1046,1035920281392980070),(1048,139103724642493),(1051,3252517),(1062,3481897),(1064,3547433),(1067,1783483730447679532),(1068,991297),(1069,1819512527466643500),(1070,1842030525603495980),(1080,2531609),(1084,2548009),(1088,3547447),(1090,1121518367436087446),(1096,74357498236005667501957255),(1103,3547457),(1115,136904768684215),(1116,3481929),(1117,3514697),(1127,103064763441275221303656456),(1129,3514709),(1131,2393611563733162676467502080507924),(1134,1139547609419489461),(1139,1134987379439861884),(1143,80273342496880),(1147,1107989974220185750),(1149,963850593599782998),(1151,819735405523927094),(1153,80273342496864),(1155,139102516682909),(1156,139104194404535),(1158,3481959),(1159,7933005268139679883414),(1163,569517707998579924663146971289),(1172,139104731644094),(1177,1117012568181407864),(1182,8560329705973257527462),(1183,9224421502574499651762),(1188,120960709206217),(1191,900799097895395409),(1199,117111478493331),(1204,11437274089914821238809),(1230,17613609726801645310645872814238875652),(1234,137455665397950),(1248,7969961830873688367239),(1249,139102650753183),(1251,75264118746180302954217619),(1252,16980222140),(1254,9076766449452570189865),(1257,1139537164461859022),(1259,1022571721747150195846537592854),(1265,2454463747326441678224943078383636),(1279,99517144924307),(1291,1491011),(1303,9076667379610442629270),(1321,138004749852849),(1326,1116972980930379896),(1328,118210453307551),(1341,812120101089506725772310945809),(1348,981902380337037398),(1354,119989097627488584571437060),(1365,693273021577830168731614085127),(1371,103366958043230825345597513),(1374,117661972242521),(1381,869294245831483545),(1382,972895731106570438),(1383,3383639),(1384,106115154362518),(1385,3383607),(1386,2547993),(1387,19607897943394122334570776875350802452),(1389,15973728467),(1392,9335115471769868869780),(1394,16980476124),(1396,999917878962176150),(1397,972895731106177177),(1398,762606125262424593148619759641),(1399,11363568183911840456729),(1400,1062970470419103796),(1403,1121515614495309896),(1405,16980345020),(1406,287233222348656069942127542292),(1407,869283249036984350),(1408,139102986444981),(1411,977365238222061640),(1412,977365238222078024),(1413,1126035161202827423),(1415,93998262389909286474366996),(1417,100617260621974),(1418,3416405),(1421,124522938512046053061689376),(1422,8560262144832222838920),(1423,1062973770363863209),(1425,11363577185613537116185),(1426,74357498236005668642955430),(1429,9961593105315117785094),(1430,16980476092),(1432,135802303979668),(1435,2040040),(1437,262470492037476332793191841836),(1439,16711876791),(1440,117110606307475),(1441,968384434159108228),(1443,7822288778748223979550),(1447,990910129817165977),(1448,104465887019158),(1450,1107989974219931795),(1452,1139528917520195737),(1454,3416373),(1455,84931318742799567664070676),(1458,19275591001400993670928681107156402196),(1459,977365239832690760),(1461,855784546259771542),(1462,16712007896),(1463,1785062519713513823478733091405844),(1464,9297843613625530097688),(1465,725165861937872960),(1468,3383655),(1471,2040024),(1472,8560158544446727987336),(1474,972894631594893460),(1475,7822320306140880773172),(1476,1044959372391325892),(1477,7822320290747717984280),(1479,1044959372659728548),(1481,93091568128783305247465492),(1482,711652310518341665),(1484,139104731644126),(1486,103366375415981),(1489,100617461989524),(1491,93696104730989123407880230),(1492,106115020243117),(1493,9224412492627606724791),(1496,84931392655893696445202454),(1500,9335160511064878760114),(1501,102762273731957281459183645),(1502,138548666441752),(1504,16712057063),(1505,117656133574742),(1508,105561505669184),(1509,136904768676053),(1511,16845750444),(1517,103366375415972),(1518,812122821504678280811744927752),(1519,102763306749625409193877524),(1520,8560307183028324827285),(1521,99517748904069),(1527,756683907134595081),(1529,864776896871931929),(1530,1866199586675050582155596822396948),(1531,841834289141892124979080306756),(1532,56497301374353818056886856690868830228),(1533,17281748935912820717348933904443293704),(1536,19275672138467955724196192034754838548),(1539,864791195288018969),(1542,963875880957648982),(1543,93696104703966975753502742),(1544,1044959372659425413),(1546,990910679572709509),(1547,105565196656692),(1548,1121531562716471449),(1549,136904768675993),(1552,105561505800288),(1553,972895731307806868),(1554,18777130473263230519975806581998821396),(1555,732891938021772498227228360729),(1556,732894658104826098746225115161),(1557,16711876809),(1558,108203214782563847118676038),(1559,139102516584605),(1561,841837009925958029095454613524),(1563,16711999704),(1564,1139516821349040301),(1567,139100369068205),(1568,812122821762932697843678453768),(1572,963857191877664901),(1573,109957673000977),(1574,9076667379609771442320),(1575,8818412966426128416912),(1576,9150553435095270719608),(1578,1040432131183288470),(1583,2040039),(1585,1107994922022486151),(1586,74960337616136971368841336),(1592,135255903682739),(1593,139101979844796),(1594,139104731250799),(1595,972865490711134341),(1596,9076667379610442653856),(1598,9150539889658148102169),(1602,990909030103941189),(1604,106115154460838),(1605,103366240837765),(1606,8523251546600475107475),(1607,106115154485398),(1610,963880278937100359),(1611,1139516820744831124),(1612,968391031363379333),(1613,1071983718196297894),(1614,124807187701924),(1616,812122821762932697843544236040),(1617,124806717800596),(1618,968391031027835033),(1619,1126035159524974767),(1622,1108016912255041711),(1624,1107986125795221654),(1626,1040435979809628310),(1629,869295345141809302),(1631,1139531664621674661),(1632,1134986279256465449),(1634,1121500773102297223),(1637,824256599887757462),(1641,102763306749625409194074141),(1642,1135011022027219100),(1648,1116992766971650089),(1649,1139548160316375237),(1651,1116976274297233449),(1652,16912425025),(1655,9297978755151536250903),(1657,16712007863),(1658,812122821762973238486863740936),(1659,1866199586675050582155596822380552),(1660,16711868629),(1662,139104731513022),(1664,28317776302989068642133190450579977017154502541316),(1666,123314603042287727034376258),(1667,9261373529272213880982),(1668,1135023667215736916),(1674,20106967047813607907177496640575815688),(1675,139102650876063),(1676,136354877857879),(1677,106115690315806),(1678,9150589481488167305336),(1679,9335169512215812751480),(1680,157906306158329487247986210662206088093716),(1682,139102650900639),(1683,9187469458837173674137),(1686,9335169512214873211000),(1687,972895731106570441),(1689,981897982156210240),(1692,693273021061321334668216442902),(1694,767558489956262898957153460249),(1696,990910129817329812),(1698,1126030763626258622),(1699,138555109671032),(1701,103366375415956),(1702,9076798001594171465878),(1707,1004420927289032734),(1708,108203214755541699262603271),(1710,693273021504043192437245681669),(1712,1139516820879220884),(1713,113944505377854945593819144),(1715,1135029716073283614),(1716,93698798207825464135139366),(1718,139104932970718),(1720,139104060186805),(1721,1139516820879220900),(1722,106115490046128),(1725,990910129817288852),(1726,812120101089506725772310945817),(1727,812120101421584151194838286344),(1730,968378385771700374),(1731,76170185763930494244798588),(1735,767558489734897463723427094553),(1736,76170370389032406965518484),(1737,139103053652156),(1741,959372835784401053),(1742,732891939128536614101445804040),(1745,1785012994253444884350391602585608),(1746,1121517267924459668),(1747,93996048654502607250948104),(1748,138000857333908),(1749,9076798001593969074199),(1750,9297978721614351212598),(1752,869294244556046352),(1753,108202698242201285109932073),(1754,119860593524848),(1755,959376134184804486),(1756,12751593567),(1757,7969952822025031950483),(1758,16912228417),(1759,16913006689),(1760,1126035162209697998),(1761,7895918079571503816727),(1762,102763306749625409193877529),(1763,1117002665260949529),(1765,767558491468895913001336619015),(1767,534855084371945943980223701127),(1769,120411020517574),(1770,1139534964633034930),(1773,981902380739747991),(1774,8560113501852780404871),(1775,16711868569),(1776,11275313192),(1778,7969898762884168753285),(1782,1134999472658194472),(1783,11275280424),(1785,7785431306752970793092),(1786,136905708208329),(1787,1035950523265114246),(1788,954862087519248519),(1789,108203214796074095909396553),(1790,136905037242564),(1791,1076464776828543126),(1794,972865490711117959),(1795,103366958002694580072947734),(1796,9334921799940239065116),(1797,135805256892580),(1801,117110136520837),(1803,9076770979996407218326),(1805,103366958029716727928627222),(1806,990909029500231833),(1810,136905708183753),(1812,995415378645082268),(1814,16711868617),(1816,139104932839614),(1818,99517748977797),(1821,812122821762932697843678519313),(1828,990910679573217413),(1829,9187586551877662736536),(1830,887312492832915590),(1831,693273020434118520415205924886),(1834,12544222866020157857817),(1835,103065206037019005284663316),(1836,157907136925826858865183452082500087816212),(1837,2454411748102172688156673689665565),(1840,136903493345433),(1841,103366241099924),(1842,762606126184779812882075762717),(1843,8523368657784919343254),(1844,8560239617486827618436),(1845,1139540462862344349),(1846,7969862721992052097172),(1849,16980123821),(1853,9076770979996205965462),(1855,1139545960554815687),(1858,972894631594926228),(1859,1040450275608510671),(1860,7969862720892540469396),(1861,9076798003793396162695),(1862,8006742712535601127577),(1863,1121518367436087431),(1865,9076770979996205637767),(1866,16912425057),(1867,1126036811477139662),(1871,70126220906298579530875015),(1873,139102986444957),(1876,711654512695975969),(1877,999917878961578119),(1881,14027448510),(1882,65289669010057028514816133),(1883,138554371571901),(1884,1040435979809603750),(1887,7969898751338826875015),(1890,7932955736241568268438),(1891,1139514621720789020),(1895,126451958227017),(1896,113643491687322916674248729),(1897,1022566885453503855081363529753),(1899,9335047858390890127381),(1900,693273020434118519865450110998),(1901,16040902799),(1905,977398225181523992),(1906,20106967047813607907177487843408920596),(1908,136903493492919),(1909,16712122537),(1911,1121515609998917656),(1912,92363339276341),(1913,255044967753976253774043537433),(1915,262463237744553761983627837444),(1916,9298059812248247607377),(1917,74356907868128918665355417),(1919,119860593524832),(1920,74357719556396108056346774),(1921,869295345141883030),(1924,116010624778388),(1926,2039977),(1927,1139538264241643693),(1928,113945095673670252974342152),(1929,106115422920873),(1930,693273020434010430175254290440),(1931,959382182840967316),(1932,16711852185),(1933,990909030104375444),(1934,136904768659657),(1941,16644243480),(1944,139104060407987),(1947,968389931113570457),(1951,864795044384989340),(1954,119687567288493311217205314),(1957,138551350993009),(1960,11437373172956055117849),(1965,981897982155628657),(1967,693273020434019437374643249160),(1970,137455665529022),(1972,74357424264358147099312296),(1979,968378385771577497),(1980,8191327264457341788313),(1985,12885893216),(1986,6004316231097974687095264643186692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613595 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38941f9c1a314dd 0x943b486f1053a 0xe240888c07027e 0xd2c01282d10dea) (w 0x10261b4879f002e 0x3b4a207cc5f13d9 0x1b6c16184150cc2 0xd1a161c7690cee)) (q (w 0x2f02210c6450c96 0x1084317850d0e2a 0x1b40bf88110586 0xe6c12e865d07e6) (w 0x1bc409f8409081e 0xb4437a838917e6 0x30bc3cf834b004a 0x12ac13a42c3802e))) (q (q (w 0x5c01283890586 0x9d62cf8286802f 0x5e0128f0d002d 0xd82012c5dd14cd) (w 0x192c77f4287823e 0xcbc4f142c38c8a 0x25cc51085e101ee 0xe263af831f074e)) (q (w 0x3ac3848c8500c9 0x31c02f82ab05d2 0x1fdc440832f04be 0x22ec4928b79125e) (w 0x1d4c3af877f125a 0x1cc43fd40658942 0x196c063c70703ce 0x19451082cb0c32)))) (q (q (q (w 0x16bc5488a9314a2 0x2b3c51c8afb07aa 0x1d7c3bf892516f2 0x2aac4b940658ea6) (w 0x1c840758b0705c2 0x194533848d1e36 0x1dfc497881b0fee 0x1d7c5498a51000e)) (q (w 0x1d4c7398907132e 0x2bec18c82df07aa 0x1962bf86131472 0x17342ee86670e41) (w 0x207c37e8eff00ca 0x1e7c16182a915ca 0x19cc266406593d6 0x4bc0a389b7014e))) (q (q (w 0x214497888106ee 0xe743af832f071a 0x4fc0dd408584be 0x19cc06f89b68377) (w 0xfac38387c30cb6 0xffc1438973027e 0x102c3af8085140e 0x2a4412f839d0e7e)) (q (w 0x28844f586db0ee2 0x1bb434140858db2 0x25cc533848d170a 0x2142e685e10bba) (w 0x19436d8eb30e7a 0x39cc3878a970816 0x62c2d440659472 0x1692042c57f0e42))))) (q (q (q (q (w 0x3441518683031a 0xfd404286890d1e 0x15fc4db80a512e6 0x1afc77f83890642) (w 0x2a4437e83d50632 0x16bc5728afb0ea6 0x2a5c3cf82c30552 0x19451c8907132e)) (q (w 0x1f0c2a68308810b 0x37e18c845d0e32 0x128403d8db913ad 0xf4c0d6895f14ce) (w 0x95c06f846107be 0x26dc1fa814706ee 0x241c3ca875f063e 0x1dc4548873f0a02))) (q (q (w 0xcbc1c9870f0db6 0xe344978881124a 0x278a03dc6d91442 0x3dc09f8f51081a) (w 0x220403d8973014a 0xe4c197838d125e 0x265c3af8a930ea6 0x28e436c8a21120e)) (q (w 0x299c04486ae80f7 0x17342f085dd12e6 0x1afc20c8a0700f6 0x21436d87711522) (w 0x216451c870f00ca 0x19600b8a99152e 0x6ea03dc25f0375 0x6c2042c25f0942)))) (q (q (q (w 0x2960f681eb01c6 0x4a2030cecf00c1 0x2c3c7a840df81b6 0x6b6035895281c7) (w 0x2a420d8cf1912e5 0xddc12b825f0162 0x204440b8ad31172 0xcbc3b389eb0b5a)) (q (w 0x241c4cb40b1940e 0x4fc05884a701ee 0x187c4f5806d0bbe 0x4e44db41bb940e) (w 0x1c744a989d70f22 0x205c45c8d7d0ac2 0x7ae25085df1022 0xa1e07b85530301))) (q (q (w 0x1f9c3a2842d0705 0x265c20281ab0a1e 0x1dbc35281eb050e 0x1b42ef81bb1442) (w 0x2a5c0d8861f13d6 0x5c503806514ce 0x4fc05884a68357 0x187c4f5806d0bbe)) (q (w 0x7ac14340b1940e 0x3dc0588a210d4a 0x187c0d5864f132e 0x281c0d885df00da) (w 0x27ac54b8a6700ca 0xe6c03d40b1802e 0x9d467941ab8ec6 0x6ac51080b9037e)))))) (q (q (q (q (q (w 0x25cc35285cd0942 0xd2c16883ff11ba 0x1943cf89eb0162 0x3c3400b8a3914ce) (w 0x1b6c77f40b180ca 0x1ebc04386fd0152 0xde2043c7690f2a 0x10546b684390e0e)) (q (w 0x21c16186db0ce6 0x2a447308a210ed2 0x1eba043c607186e 0x265c32781190416) (w 0x128404389b703ea 0x306461b8a211522 0x1da43ca86071cc2 0x4fc14e86a4810f))) (q (q (w 0x2a64b985df13d6 0x16e40d284a11521 0x15fc09c81fb02de 0x38c40a289b70cb6) (w 0x18bc37e8679003a 0x11242d687b30f5e 0x762ef87690f2a 0xf8410284150401)) (q (w 0xb0c4cb86db01ee 0x2a4510801d0c9e 0x21c4b985df00da 0xc6c3b48a071de2) (w 0x143200eca9713d6 0x1adc78782c30e2a 0x2a44369868502ae 0x4fc18b829d04ae)))) (q (q (q (w 0x301c10285df00da 0x12ac4cb89731442 0x27ac00e8c2f05a2 0x1da4224801714ce) (w 0x1da477580650162 0xc2c172401d80ca 0x194021801c810f 0x2a5c36086a4803b)) (q (w 0x2a600e8065002e 0x1af40548f1d14cd 0x5e0328017003a 0x763cb8ce30e41) (w 0xaec53786c314d1 0x279436089ec80cb 0x381a054c06513e6 0x1d9c04240b18e6a))) (q (q (w 0x1f5453e40858bbe 0x51600380170173 0x2d1a042c6c90109 0x1ec14e896f028e) (w 0x12843b18017000e 0x2cfc74683bc80f7 0x1c6c1808a1d1c96 0x1c3c36d87951eca)) (q (w 0x28d459b86d30ed2 0x29fc2d68a7d0fb6 0x1c00b8a77028a 0x11841ff8a0282af) (w 0x29e40ab807b071e 0x1b6c369871b05fa 0x1da43878b371eca 0x1f6c3678a350f2a))))) (q (q (q (q (w 0x279c0a28a7f14fa 0x5c5318a770bae 0x3c3453f407b800e 0x1c00b8a770172) (w 0x1f6c53e407b80f6 0x317c53c4145946a 0x2e605c8a7682af 0x1c00b821d14fd)) (q (w 0x5c00380b900f6 0x962ec8024802f 0x1ee3ba86790db5 0x168a05ccec705d9) (w 0x3ae20b7c48d0c0a 0x1b8c27441a584f6 0x6c624686050112 0x393a0ddc1431529))) (q (q (w 0x3bc3f641bf827e 0xb2c51240ef81f6 0x1b8c5c741eb947a 0x806007847883eb) (w 0x3b92105c11d1cd1 0x143213ac3a901ee 0x1a5a143c339197e 0x29c214ec253092e)) (q (w 0x258a154ca990bae 0xb96027839b01da 0x25b2176c12f0395 0x1c6a184c5d70bb6) (w 0x1f5454943178a8e 0x317c554831f954a 0x1bac1c04379953a 0x28f421889290db2)))) (q (q (q (w 0xe242dd81ea8713 0x2a94512877b0fb6 0x7ac3e78aac83d7 0x7ae34d8b7f154a) (w 0xd345ed868b1659 0x7ac549434d99e6 0xde4543831f1552 0xc7e6b1877e83d7)) (q (w 0x5ea1bccb930b25 0x26721c4c5e701fe 0x82c2d1425984b2 0x395c669420b8b56) (w 0x2d921d3c7550206 0xb1a1e9c23f0902 0x4dc77243e18e76 0xfce00b8a3687d7))) (q (q (w 0x28121fac01714e9 0x3092204ca03000e 0x2dac18c440b863a 0x1af414d440d88b2) (w 0xd44396823b04ea 0x5ec4098b5d06aa 0x202c53842758752 0x1a142e986ba881f)) (q (w 0x10860338f5e8833 0x1aea215c77b1df5 0x10ce3bb85c10e8e 0x341a21dc5ed1dc9) (w 0x5a221fc7af0e72 0x153405641698016 0x17cc63e41e583ca 0xacc15a832a888b))))))) (q (q (q (q (q (q (w 0x94c6518c108897 0xf401083b488a3 0x5ec0c085910b26 0x11ae00b8a8088a7) (w 0x24fa237c7cf1501 0xb3c0ba8bcf078e 0x10c40c2846708c6 0x3d942a586ea878f)) (q (w 0x1e9c1c08745134a 0x1f3c23544838862 0x128e1a183ba88d7 0x118a253c46b14f9) (w 0x36c0b544ab85c6 0x38e19780e2899b 0xa7c6ee80810c4d 0x381a00cc01904e2))) (q (q (w 0x20445ae8acf15de 0x177c07b857b1026 0x1b44ee43a38746 0x5ec0c081371436) (w 0x19ac07944d383fa 0x2812271c66f09bb 0x37dc2e344f3802e 0x15f43bd815f0512)) (q (w 0x1bf434b42898bf6 0x15242a78f008a13 0x3bfa286c1ed0ee6 0x13e427f8449068e) (w 0x7f41c443478a0a 0x13e427f8f5a8a37 0xffc1a4452f8a0a 0xad418084610702)))) (q (q (q (w 0x1c3c494814105fa 0x3a5c2dd87cf11ce 0xd1c699878518be 0x1d3427c850509fe) (w 0xd1e23d84790ee6 0xd1c3ca87cf11cd 0x13e428284ff1dfe 0xd1c2978a5c868f)) (q (w 0xafc3a28384868f 0x118a1a4c7690862 0x11ee3e1846714a6 0x5c47387cf1dfd) (w 0x13e427f83471512 0x180c2d144f98a0a 0x1066656841889ff 0x12e43a686290029))) (q (q (w 0x104434b45058d0a 0x1fbc2c083ce8823 0x1c3aa8ab4879f 0x14c600b8ab48a5f) (w 0xb1a29dc0171a8d 0x4742d3454d9712 0x323c02a8c888a9f 0x56c47d4551867a)) (q (w 0x1c447d455382a2 0x3c27c407180fa 0xf9c1d3407d9b6a 0x16ac3c08ae0874f) (w 0x97c607455b8b4a 0xc8e19182e28ac7 0x1d9c12f84a103ad 0x28bc1a1817483af))))) (q (q (q (q (w 0x151c2a585c28acf 0x15ee0368d9c8adf 0x16763268647001d 0xc7e03685f5063d) (w 0x36ea0d9c6250365 0x17c469c45818b02 0x123e247854e8b3f 0x195a2a7c1530b8d)) (q (w 0x3a2d5c4f70a02 0x1efa1dfc3bf095a 0x147427445b3989e 0x284c67c84f28b6b) (w 0x38c436d84dc89e7 0x1da437e86ff0cf2 0x1e142dd838089bb 0x37f40a089f90602))) (q (q (w 0x1b6c33580f30a46 0x13743b48e311252 0x1c3c60b44dd93f2 0x137620484dd0ba7) (w 0x134c32d855d02d9 0x26a471882e5141e 0x1c3c775896309e2 0x1da460b8ddf1a4a)) (q (w 0x38b45c38a011406 0xda40da862d0812 0x284c2798af109ba 0x81c6ef896282db) (w 0x284c279840902da 0x19bc38c8d6c82db 0xbcc145864901e6 0x2bc4596816d130e)))) (q (q (q (w 0x284c27984090f2a 0x138c2e98e3081e7 0x284c27984090dfa 0x4a2079ca0701e6) (w 0x109c07941298016 0x1efc400846081e7 0x96619a825882db 0xb9617a832306d9)) (q (w 0xbd66e98e8b0985 0xc8e252849f0f39 0x170219acadb1599 0x10263b685f90afa) (w 0x1d02213cd591b95 0x1dcc39744a58ee6 0x1d2c1be85ca89a7 0x137603c84e086fb))) (q (q (w 0x16f4270852509dd 0x13be0418df289c7 0x1702278c47f17ed 0x399a279c5cb0312) (w 0x58c1c345bd897e 0x11da2e9c77b068a 0x1024747888501b6 0x4a600881288bb3)) (q (w 0x3762d180dd0c55 0x35ea2eec79b1b81 0xc145cc4611892e 0xf663ca87c107b2) (w 0x17e472485d91b49 0x2e4c5dd45d98afa 0x2c5447e87f70206 0x3b8c2d2461391ea)))))) (q (q (q (q (q (w 0xf1416786148c2f 0xc6018852c8c2b 0x18764b880f71329 0xf5a313c01719d1) (w 0x144e2ca85930a26 0x12de3bc84b71121 0x9dc11a83050715 0xf146a543058ef2)) (q (w 0xf140728cb4878b 0x32346a540e581c2 0x3943a683c9079a 0x39619e86850ef2) (w 0x94434982d917b5 0x394342827702ea 0xe2c3dc874c878b 0x1adc19e80db01c2))) (q (q (w 0x3863bc8685078a 0x94434982d906c9 0xb64656817485b3 0x3941e286b701c2) (w 0x38619e86850ef2 0xd9438283f702e9 0x1a4c142849505b2 0x11dc129880d0d2a)) (q (w 0x1adc35a823504f6 0x38419e86850ef2 0x39c19c80bc81cb 0x37543ca87150cf2) (w 0x39419e86851e1e 0xdc25b8498817b 0x1c14163869304a6 0x2f3c3a6858909f6)))) (q (q (q (w 0x38419e86850ef2 0x12dc23a40bd817a 0xb6434a8035050a 0x38419e868504a2) (w 0x130205ec0bd01cf 0x24f402b8477101a 0x2f413b8717060a 0x394070833d0d0a)) (q (w 0x1a546088474817b 0x9ec23b825301cb 0x38434286b70d6a 0x23ba11ac779017a) (w 0x39412982c789f2 0xb642cd869481cb 0x1ee433c874d04a2 0x9ec49e80570716))) (q (q (w 0x38419e868501ca 0x2f611a8779017a 0x8d634280e101c9 0xb663bc84bf1121) (w 0xd9434983f70e09 0x11d401a8037092a 0xd1c47740378d0a 0x5d401b869504a6)) (q (w 0x1de435c827701ce 0xb6411a80e1067a 0x1c1201bc685017a 0x3c2c1874d0f56) (w 0x1a4c142849506ca 0x39c23b82530d2a 0x8d4070833d0ef2 0x12e4259868505b2))))) (q (q (q (q (w 0x19e201bc0bd006e 0x174c23b40bd8e02 0x38601b84bf0d62 0xdc3698ce91561) (w 0x39c6448a4081cf 0x39e01b86b1067a 0x142211ac5831771 0x8d4142c00f092a)) (q (w 0x1de4070825301ce 0x38625c833d0d0a 0xd1a073c2530509 0x1de411a80e70ba6) (w 0xdc358833d0d0a 0x39e07084b9097e 0x3ae211acf4b1a8d 0xa1601b86b1067a))) (q (q (w 0x39c01b86d30469 0x125434b40e181c2 0x27416e423584a6 0x113c16482510e02) (w 0x10b402883b70ba6 0x1de414280e1067a 0x1a5a04ec0370d62 0x2f8c01980351d6e)) (q (w 0x1de42e9844f04a6 0xdc358833d0d0a 0x5aa04ec0e7013a 0x3ae46318387085e) (w 0x113a070c33d0ef2 0x39e19e82db0a72 0xa1619e82d30cf1 0x48401980350821)))) (q (q (q (w 0x36c070847704a6 0x14046ed874d050a 0x3ae463183870982 0x39c36a833d0d0a) (w 0x2743bc80370d62 0x2a343eb8a36806b 0x15c0b08476813b 0x94c12881b70716)) (q (w 0x189c5584121867a 0xb220dbc0370da6 0x3845a08eb9085a 0x6dc52040e1867a) (w 0x39c01a80e11516 0x6de01b86b10ef2 0x38436987d70a75 0x1ac43bc80e7006a))) (q (q (w 0x1b4c04e81b7006e 0x1de4073803501c2 0x2760db80370d62 0x27452183f31e95) (w 0x39c36980e1036e 0xd43bc80370d62 0x188c293800e813b 0x6ba070c611053a)) (q (w 0x16a434b864d0242 0x14143148493017a 0x58c3f783cf1d8a 0x36dc3a680e108ee) (w 0x27425f84b90afa 0x1a143bc86b1006a 0xb2201ac037067a 0x352c16983ef0832)))))))) (q (q (q (q (q (q (q (w 0x27601a833d0ef2 0x2f655883b112f5 0x38602882c91739 0x39e7a58ce91481) (w 0xcf40d28cad01c1 0x1a143bc827b0d76 0x1f5451c4121806a 0x216452041a58fae)) (q (w 0x93c52141a5834a 0x5220d2c1a51562 0x94c12882c701b6 0x6946b08d730242) (w 0x3820a4c0370da6 0x6de3bc8cb51962 0xfbc16483fb0831 0x6dc06d82c70066))) (q (q (w 0xcf43bc809d0242 0x39c6a34033806a 0xdc3698149006b 0x132c55a40338066) (w 0x2762b983a6806f 0x39e223840f13e9 0x48653f80071519 0xe0415083430619)) (q (w 0x1b7400c808918aa 0xbec052401984e2 0x3c52052c44b0656 0x130c2e3414981ee) (w 0x79618181e4836f 0x20b2127c7510a5d 0x9415441a7834e 0xa160af855284f7)))) (q (q (q (w 0x1142042c39b0109 0x16142a7429d824e 0x38621680e08553 0x143200ec6450039) (w 0x19bc19a42d38ce6 0xb762f184f085b3 0x15620eac76503a9 0xe440df42fb8eca)) (q (w 0x38e1c880e2837f 0x10ea182c6c90af5 0x1b240eb430d8ea2 0xcae3b2842683af) (w 0x138a19ac10507a5 0x7cc04843478e86 0x7062ea81c08123 0x3320f9c0f704e9))) (q (q (w 0x3fc50940cd8112 0x196c1e0427592fe 0xcbc0e0837686cb 0x11c12582188383) (w 0x10ac47f40478d0a 0xd5210cc47708f2 0xe1e19783910eae 0x2bb21c5c0510705)) (q (w 0x240a1dbc75707ce 0x2c921e2c15302ba 0xf3e3bb86850daa 0xf4e3a885e90efd) (w 0x2a121f9c7d114dd 0x1f3c54f43f7802e 0x12840ea81e6881f 0x17442b9825f0d92))))) (q (q (q (q (w 0x31e413f8c8883ab 0xdc21e3c15b078e 0xa6a208cc2910f2 0x3a5454d441987be) (w 0x92c7898418884f 0x10ae10889588833 0x2ad2010c0210a25 0x36f454d442d884e)) (q (w 0x111e59b842c8877 0x97c0e044518d7a 0x7063ac8763027e 0x2a8c21686d3088d) (w 0xba40108292888f 0x21d4569884d11a6 0x2dbc1ab886f10e6 0xcbc30d825f0eb2))) (q (q (w 0x3a246df40218ae6 0x10b43048a9b025e 0xa3c18e806e85d3 0xba41bb406f8526) (w 0x268c037884915a6 0x3fc081810501ea 0x29cc01080eb04ea 0x27dc12f876708a2)) (q (w 0xcbc07684470c36 0x15cc54d85cf1426 0x1be16e8f448043 0x212c4248b1508ae) (w 0x165c52240f58ae6 0xa3c082c30b0636 0x50c67787e501ea 0x2140eb833512fe)))) (q (q (q (w 0x114452f8aad0042 0x27dc12f875906d2 0xcbc07684470c36 0x15cc54d85cf1426) (w 0x268c1ea8e588043 0x63c1e5846301d6 0x8961128759086e 0xc17d806f03a9)) (q (w 0x1ac4ac8225148a 0x3d4082829500ba 0x50c67781bb0fd6 0x75c250897f025e) (w 0x114452f8aad010a 0x27dc12f875906d2 0x173c19780ed0c36 0x10b2001c5731536))) (q (q (w 0x8f40018a730d42 0x702001c9f7047e 0x84001897f04ea 0x27dc52f8aad088e) (w 0xe5598a1301da 0x29cc010c21d0859 0x1be22389f7010a 0x3d6075811717f1)) (q (w 0x17426b80ab1df1 0x10ec5228227031e 0x2434354872501ea 0x2adc45a88cd11b6) (w 0x8453984a108ae 0x173c2b9812f19de 0x1d9c1b484511536 0x25fc4fb844704be)))))) (q (q (q (q (q (w 0x63a010c00300de 0x1e3402e8959045e 0x4165398ab317ba 0x6243c6834f12b1) (w 0x4145228b7f1566 0x29cc25080f1082a 0x1bc4bf89f70ae6 0x236c45c8003085a)) (q (w 0x173c22380211c36 0x3d2078ca451536 0x29cc07884a109a2 0x1d9c22885730d42) (w 0x1bc4bf89f704be 0x236458a8003085a 0x8470d88db121a 0x3c654d85cf088e))) (q (q (w 0xe543f986a114e5 0x2a6c2e7802101e2 0x1bc4bf844713ee 0xb3c0524021885a) (w 0x165c1e884630f36 0x89c21b89a50156 0x19844df843b148a 0x1bc4bf80210cb6)) (q (w 0xe2168a9b0006 0xcf46478189078d 0x863b78cf3167e 0x256431c88071775) (w 0x89c11789a3137e 0x173c2b981ef0456 0xf1c3c1406f9536 0x31341dd83430f4e)))) (q (q (q (w 0x84509806f08ce 0x10c4559842d0ede 0x3002010c003145a 0x1cda037c759074a) (w 0x1dbc2c585ad0042 0xc516842d148a 0x3fc09c846c8007 0x2a6c6de80028043)) (q (w 0xc786842c8007 0x109c1688ab48007 0x15d42bb879c814b 0x3afa078c5910b26) (w 0x2ad207ac15d0bfe 0xc54784271bbe 0xf1a052c0a51502 0x6242338c4d0946))) (q (q (w 0x317c5bf87830906 0x41621887751dd6 0x1a9a0a1c4031871 0x35fa0ddc70b04b6) (w 0x32b47b441d5893a 0x9d62b081ca844b 0xb3e0ba8bcf1755 0x284216ec2e51899)) (q (w 0x3ce50380f30772 0x14a174c5010bb9 0x148405140538a92 0x185418180c50196) (w 0x1c41d682c907f6 0x45c08d822f0216 0x118a038c22f069e 0xa1447b40c587fe))))) (q (q (q (q (w 0x40c02f40cb85b6 0x2a2c3ea8a8285f7 0x17e1f3805e866b 0xb2407943b98206) (w 0x109e78980f2878f 0x361a216c3ff01e5 0x2f841b344478226 0x1c3c0b64451993a)) (q (w 0x11b63ca84a50ee6 0x347223bc6391501 0xcc07944798cde 0x12760ae85bc8933) (w 0x104a12cc33704b1 0x24a415882b50b1e 0x8943d18f6905ee 0xad63ba84310706))) (q (q (w 0x28c02485690191 0x16ec624816b0cea 0xac418082290702 0x3b6c38d84670b1e) (w 0x3d945bf83bb0a96 0x1d141a28343134a 0x3252051c431056a 0x16a423e84d519ea)) (q (w 0x8c440b81c91172 0x78c0bf860d0482 0xc041c0812f0b76 0x2dfc2a5871b02da) (w 0x1d143a589a51eca 0x131c3ba843102e2 0x5ae0f7869b0be2 0x27a4545869f12a1)))) (q (q (q (w 0x205c2dd8457109a 0x5fc5bf865b1022 0x89412b812f0f86 0x7bc0b58383070a) (w 0x2a40518bef189a 0x1dd421881710d36 0x3cc30f85f1098e 0x2a63508a6e8147)) (q (w 0x5ae54780031501 0x164a0e4c66b05d1 0x184c33f41e38c6e 0x90633882b8844b) (w 0xae61db88710291 0x36d217bc5f3152d 0x2cb457d83378a4e 0x7f40f083d5094a))) (q (q (w 0x4dc3b981c9152e 0x5c5458d251376 0x3b5c6a08a7c83c3 0x782209c0eb01fe) (w 0x5c545841305ee 0x19ac0d48b4283c3 0x78417541a98f36 0x7861218ab114de)) (q (w 0x14aa17bc66b1b69 0x1ae43358db51b26 0x105412b8cfd0db6 0x1af45698d3d1b1e) (w 0x7f40bd8ee51022 0x104c25989bb026e 0x5c4188a8b1a4a 0x1d8453785f31d2a))))))) (q (q (q (q (q (q (w 0x90c55883930ea6 0x2a5c0f08771065e 0x90c74a8ab083c3 0x12cc26e82c688fb) (w 0xbda251c5ff0466 0x121c2be8d4d1a5e 0x15bc16c44b78ee6 0x132e6da83bf0983)) (q (w 0x13463b9866b0b89 0xf5a26ac70f08f9 0x71c2c882650046 0x2de43fa88d30d5a) (w 0x21bc43a87310aee 0x40c0fb83551cb6 0x1ebc4cf83d50c5a 0x1c1c37e82f3165a))) (q (q (w 0x12cc54f84d51252 0xe4c3a987610936 0x26ec3ca8773065e 0x12dc53e85e51a4a) (w 0x17fc26884cb0a16 0x5c54581e112f6 0x29bc1218ab108fa 0x147428f843e8047)) (q (w 0x9941a385c284cb 0x8c2e382a909de 0x25ec2ff84d10996 0x2a2c53781e10ee6) (w 0xbea011c47d002e 0x24bc1ea899f0fee 0x147c3bf87b71cd6 0x138435e85e50a3a)))) (q (q (q (w 0x121c24584e714fa 0x2a2c1c987530ec2 0x12946da4265802e 0x2a2c2ff8dd304ca) (w 0x3702132c083002e 0x99425984ad0b7e 0x8c0ae8153058e 0x5c54587730f2a)) (q (w 0x29bc1218ab108fa 0x8e54b81e112f6 0x2ac4545801705d5 0x5c74a41e18486) (w 0x2aca175ca8b04cb 0x3a5217dc0170f96 0x393461143479a4a 0x134c3108db487af))) (q (q (w 0x1e546b88527094a 0x2ac474a83ff15f6 0x12943108336887f 0x2bec3ca84d3165a) (w 0x2a5c21f81e0866f 0x8e01180f30486 0x994545877b0195 0x32e0798ab101c2)) (q (w 0x2f8c53e80eb0619 0x59c0b182c71932 0x38419e8d85025e 0xbac0198a9f0eba) (w 0x25ec4f981a7017a 0x1062019c0331562 0xcc29986e3054a 0x90c07980cb0067))))) (q (q (q (q (w 0x2a5c0118a2914de 0x101419b40bd83de 0xad2065c0171516 0xf544188355065a) (w 0x207c3a983370696 0x3b420f0c0171516 0x234c4938bbb0e56 0x29f40f0887516ba)) (q (w 0xb2c3358db5090e 0x32c4cf85f30db2 0x2ac400b8a8b0826 0x29bc23e80cb0462) (w 0x2f40e980231452 0x78654b824312f6 0x9dc132c319066d 0x9de00b8a8b079e))) (q (q (w 0x29bc0f081a71d2a 0x2ac454b80231452 0x1acc2e341e18486 0x10c44948ad11e6e) (w 0x2a2c0af877b0bfe 0x2ac40f08e95002e 0x8c5148a6f0486 0xd6474a41e1952e)) (q (w 0x1dec54b8e7b0e36 0x57c00c8f030bfe 0x1d2c3d340199562 0x2ac4175815f0032) (w 0xc942304019952e 0x1b7404942a58802 0x1014152807b02da 0x2ac474a84310f2a)))) (q (q (q (w 0x9a40f9407b8ef6 0x7bc2068319025e 0x3a546ba83d50ea6 0x1ec4cf82310652) (w 0x644bd85f303a6 0x8c51480bd03c2 0x2a5c1218ab114de 0x2a5c1218ab105d6)) (q (w 0x1ee23e8a968033 0x24e00b82651515 0xcb41ea875d13c5 0x332c23289cd153e) (w 0xac417e83010e2a 0xfe44f9812f0126 0x5c545877b1252 0x69a049ca290862))) (q (q (w 0x1bc3958ee504ee 0x18e41fc89f30126 0x8c51480cb133e 0x7f42f983a90ea6) (w 0x2ac400b8a8b0826 0xb2a049ca6f0486 0x29f424386d905ee 0x1ec00b8a8b0126)) (q (w 0x2a5c0118a2914de 0x161448b407b8032 0x31dc16383450466 0x57c2ff80f5121e) (w 0x2ac403d897b05d6 0x8c5148a6f0486 0x118a03dc019152e 0x24e65d82c901c2)))))) (q (q (q (q (q (w 0x90c4bd81fd0065 0xce0118a2914de 0x56c0a882db058d 0x1ec07980930066) (w 0x2a5c0118a290032 0x2ac41a38a8a8033 0x90c54b80191376 0x90c5588a9705f6)) (q (w 0x59c0b182c68033 0xce0a882c68047 0x1ee02580490701 0x264a049cd9b01e5) (w 0xcd205ec6370c76 0x5c54140cb802e 0x56e02b81ec82a3 0x28e2007c495001d))) (q (q (w 0x12e416c41a786de 0x10c40a141e18e26 0x6ce0d981cc8287 0x1d542b985cf03c5) (w 0x168a0e6c0070006 0xdc20f1c57d0bf2 0xda450b837504b2 0x7ce1b78a9a83db)) (q (w 0x36fa121c3d701e5 0x96651b8a35000e 0x86e1d6821b069d 0x25fa0dcc7670371) (w 0x4fc6e142658f9e 0x147403a856a84ef 0x1f203ac4df09ca 0x298a00ac0150026)))) (q (q (q (w 0x2e6203ec5e70be2 0x13a152c7130cde 0x312c4aa42b58736 0x80600982008593) (w 0xb660b585fd14e5 0xbae4f285fd13d1 0xb6616c860314e5 0x27243d986210029)) (q (w 0x194400a42f78f2a 0x20640be42fb8c92 0x192c00a433790fe 0xd3e2d783478c8a) (w 0xe4456b41e183c2 0xdd63e78a7c86b3 0xe1a1e7cbc3151d 0xe1e1c8817b10e2))) (q (q (w 0x18242d3873d0f0d 0xa1ebc48d0dbe 0x16921fcc0071866 0x3763cb864501ba) (w 0x1eda1fec3fd01e5 0x103631686391c12 0x17e4209c01713d1 0x27ac4f989e71bda)) (q (w 0x27cc0038dec887f 0x89223ec43f13d6 0x2614206848b8eb2 0x101432d86fd01e6) (w 0x134c01f83d507fe 0x269c0fe84a508da 0x37844fb87951a4a 0x72421f85cd009e))))) (q (q (q (q (w 0xbac2ae8c5f0ed2 0x18044b089f313d6 0x3ca01fc47d13d2 0x140c17b42d185a2) (w 0x204c71886db16ba 0x4dc1ac8389082a 0x13c69289a703fa 0x27b459f89dd0eca)) (q (w 0x27ac2f3876d18be 0xfc46e80f301fe 0x37844fb8ddf12c2 0xd1c33181e2807f) (w 0xfc25289e7009f 0x37844fb8c5f0392 0x37844fb84130eda 0x19bc73f8acc807f))) (q (q (w 0x56473642eb8ee6 0xffe32689488713 0xfaa206c1191e2d 0x12b46e743eb8ec2) (w 0x1814246820a8827 0x49609280f28417 0x37bc4fa803f0221 0x45c079403f93d6)) (q (w 0x45e3e280f28223 0xbd6280866b05e9 0x5e21a0c34101e5 0x91407941798dae) (w 0xd7e1af80f2848b 0x3ca1b1c36301e5 0xfbc079436186c2 0xfee1fd80f287df)))) (q (q (q (w 0x3ca08fc11f01e5 0x42c079436786ce 0x44e08980f28217 0x3ca08dc11b01e5) (w 0xcf40794127824e 0xd761ae80f2867b 0x3ca19fc33f01e5 0x944079424b8496)) (q (w 0x94e12980f284a3 0x3ca12ac34b04a9 0x2e8c079443f9702 0x125664780f288fb) (w 0x3ca256cc8b01e5 0x30fc07944b7994a 0xce619c80f28973 0x3ca265cc6501e5))) (q (q (w 0x2f8c07944d59962 0x137664e80f289af 0x3352271cca301e5 0x325c07944f18696) (w 0x13ee4ff80f289f3 0x3ca281c8f701e5 0x35cc07945059b0a 0x14362e480f28a13)) (q (w 0x3ca289cb0101e5 0x331407940ab8156 0x149e6d880f28a43 0x3ca295ce1d01e5) (w 0x3934079452f9cc6 0x3a607480f28a73 0x3ca29dce3501e5 0x2d3c07945499932))))))))) (q (q (q (q (q (q (q (q (w 0x153e6db80f28a97 0x3ca2a9c34b1bf1 0xb6c07945599bca 0x15a61a58f3e85b7) (w 0x3ca239c34b08e5 0x9c079456b9596 0x14ce29980f2804f 0x3ca10fc21f01e5)) (q (w 0x924079456f9662 0xade15b80f28493 0x3ca1ccc39901e5 0x5cc079447188e2) (w 0x8261a5820882e7 0x3ca143c28701e5 0xd34079429d853a 0x37e1a580de869b))) (q (q (w 0x3ca2bdc58101e5 0x38407945518aa2 0x8d611a80f281c3 0x3ca072c0e501e5) (w 0xd2c0184047808e 0x4a61a581288063 0x3ca2c0ce1301e5 0x29407944198832)) (q (w 0x16266d480f2814b 0x3ca2c7cf0901e5 0x314079407180e2 0x114622880f2818b) (w 0x28a223c44701e5 0x33407940a38696 0x86e10d80f2819b 0x82a2cdcba901e5)))) (q (q (q (w 0x5e4079420b8696 0x5e619a8a8c81e7 0x39920abc15714fd 0x109c1ef434b865e) (w 0x119c043818e87bf 0x107420f885a810f 0x243f5880f029a 0x53665d84aa8013)) (q (w 0x520a4c0690291 0x2a3a255c6470c9a 0x1f3c54145a98f9e 0x1b6c17b87c08b7b) (w 0x16fe3b487950e1e 0x163219bc33706ed 0x1c9435340fb81f6 0x1874424835516f2))) (q (q (w 0xc2c1ea84051852 0x1b0c0b8846708c6 0x18722c6cc5f150a 0x60418582770506) (w 0x213440c8c2902fe 0xe440b8887d10fe 0x102c4a8417f80da 0x26d411182290c3a)) (q (w 0x1734532817f1b1e 0x5c43c187850dbe 0x97c1c8832f0eca 0x5fe0f78c5f150a) (w 0x1c3c7b287070b19 0x29942de8a8f0f2a 0x1da40bf87830dbe 0x97c1c8832f0eca))))) (q (q (q (q (w 0x5fe5458c5f150a 0x2a1213bc6df14c9 0x37122c6c157000e 0x6ba2dec5d50ae6) (w 0x1d1c5c241af8c4a 0x13a4026854f01ca 0x1a52072c57b09be 0x3ad425144df89c6)) (q (w 0x147c3db44a38966 0x20c43db454f8a3a 0x19c47bc45c5956a 0x10cc13e87c68b93) (w 0x170c25787130dba 0x1ddc2e087470e86 0x10b4521427d8966 0x12be1d98ab48867))) (q (q (w 0x173e310851d1265 0x17762be85f71a5d 0x29022f2c11d1829 0x1ccc6d945f18032) (w 0x24944408b7906e6 0x8d405045f3925e 0x8ac11783fb04c2 0x12441b3803909c6)) (q (w 0xe612985590106 0x1dcc3cd866b0f79 0x8d656a859e8143 0x986197839306ed) (w 0xd8a001c0070005 0xcac00444918e7e 0x1cd42bb837706e6 0x97c3b285f28013)))) (q (q (q (w 0x2a5c3e580028ab3 0xa2f9c0010d96 0x17cc54c85fd8766 0x10040d981d08be7) (w 0x50c25741b38566 0xc0463841d19532 0x1442b38a2f0702 0x7463bd815f03a2)) (q (w 0xde2159cb5f02f5 0xde63ac8b5d162a 0x17cc51581d11519 0xddc0ec8ba683a3) (w 0xa1424a4401865e 0x5d46538460850b 0x1f6c541446181b2 0xbec189828a892b))) (q (q (w 0xa2e3ca87af0f62 0x2a0a189c24b01a1 0x17ce5458567981a 0x2a343b48eeb1519) (w 0x1d6432d82248c13 0xf542168cfd01da 0x120c2df870f143e 0x2d9c0c486390abe)) (q (w 0x26544a885cd1dde 0x5c4115822f0f0a 0x7bc3048a8318be 0x2a3c2f98a8d0ed2) (w 0x8965e18a828313 0x125454541898312 0xbe422581748457 0x10b403884690972)))))) (q (q (q (q (q (w 0x62430484f9018a 0x2a0c1e7822b146e 0x5c47778b7e80e3 0x1cc400440c5951a) (w 0xa3c2c9801f047a 0x212c48588d3052a 0xd541bc887510f6 0x118c2e6830b07aa)) (q (w 0x29345438b7f08ce 0x8ac51b818902e2 0x1b0c54186390eb2 0x3b4197825f0eca) (w 0x18244f480710206 0x2a3462f8a85018a 0xf9c2df8a8e8013 0x21ec5ae835507aa))) (q (q (w 0x3b400484150872 0x1d641158a37065e 0x27a403880c50206 0x2a3462f8a850c12) (w 0x240828a1e8013 0x2a2c546822b146e 0x2a0c3a785a88013 0x244ca822b146e)) (q (w 0x1dbc16e40099516 0x162424885b2803f 0x31619a800880e3 0x13a436a84b10165) (w 0x257c277848d09c2 0x181439e87430afa 0x62600b85aa8167 0x131402b811f0329)))) (q (q (q (w 0x13a436a857d0166 0x13bc302848d09c2 0x16640ca422b92be 0x112401a428f8c0a) (w 0x131402b828e806b 0x138427486d50afa 0x2cc2778605091a 0xbbc2f8405792be)) (q (w 0xd42f88037098e 0x8ac02b80310dfa 0x13a436f80b30402 0x181424684c70362) (w 0x257c277857f0e8e 0xd628e86568063 0xd410586df0a31 0x1c1201bc57f0062))) (q (q (w 0x7d458f82470a3e 0x15e0188747091a 0xdc08c83d70a31 0x2201bc2f100ae) (w 0x15f402bc0cb002e 0x15043de4037806e 0x14ac28e82010a86 0x1d0c2bf8031006e)) (q (w 0x3a7a018c95f0e7a 0x188401a40378daa 0x104c2e184e1068e 0x1e4302815d096a) (w 0xcd400b82f0806b 0x123c4af82c7006a 0xc4206816f0c0a 0x188417440b3891a))))) (q (q (q (q (w 0x14fc1a3801507c2 0xb1c03c803709b6 0x1234302848f12be 0xde018816f0a3a) (w 0xd1c0d8c7cf1569 0x6240facab11532 0x1e401b84e50dbe 0xb1c01a80b30012)) (q (w 0x5bc302848f12be 0xd62468031081a 0x138436f84b103e9 0x1e4059803509d2) (w 0x123c246895f058e 0xc6018816f0c0a 0xe1a01ac42b12fd 0x19e43df4037827e))) (q (q (w 0x5be3e785308167 0x7d655881899532 0x5bc546420b951a 0x152408982c68457) (w 0x177430741df83be 0x2a6411585191292 0x19bc331422b9562 0x13e175804e848f)) (q (w 0x306a147c76907b1 0x38a414742dd8dbe 0x1db462f81c913a6 0x5a6006816885d3) (w 0x6da177c6fd0029 0x16fa0b4c00b02d2 0x15a43d941b7885a 0xfa178c7950282)))) (q (q (q (w 0x9b420c43358a66 0x9b621f86d7084e 0x16bc25282fb07e1 0xfc21ebca4109a6) (w 0x28721ecc4d30e9e 0x11dc4d1440d9b5a 0x3c0984413817a 0x10b407087a2801f)) (q (w 0x4c619e8c5f0ede 0x106639487351801 0x194a213c24b007d 0x16fa215c4f70a02) (w 0x8a4233443f880a 0x1b413b444b8776 0x21d42e688190302 0x1da40bf87830f0a))) (q (q (w 0x1df400489710c3a 0x81c01f82b5036e 0x25c421f89951506 0x29920bfc77d0012) (w 0x2a1409886df0146 0x244b88a8318be 0x287c3b787830efa 0x3c34545856702fe)) (q (w 0xb1c0b084cc8147 0xaca098c521022e 0x249a0bfc75901fe 0x3a20dbc10306f2) (w 0x11d41fe83ef035e 0xe2425b854b0a72 0x195a074c11f0bf6 0x385c310856f085a))))))) (q (q (q (q (q (q (w 0x65427e804d1d56 0x148c2fd811f02ba 0x3a20d7c54b096e 0x31425b81af092e) (w 0xa64373800e81d3 0x1c6418087150cd6 0xfa007c7bf0f82 0x377c00742778546)) (q (w 0x10b41e3845d08b2 0x94c39f874506ce 0x46c0cc803909ae 0xe66ef8a98801f) (w 0x130c23381870b8d 0x1efc38c871505fa 0x12441fd83c701b2 0x12b4041858f0b12))) (q (q (w 0x3e08d800f005a 0x18040c3c0b71531 0xc043df42a3814a 0x10b41298366856b) (w 0x314007811b0546 0xa8e2168360801f 0xa8c1c4c0b70149 0x3c481810b0682)) (q (w 0x144a007c0c50072 0xe2401cc42d1b26 0x170c2e3866f0402 0x440ae84d10ee6) (w 0xe22100cddf1532 0xe22151c16d0f2a 0x15641e94389885a 0x10fe3628761073a)))) (q (q (q (w 0x10fc01f82450531 0xa8c20a80d908b6 0x1645338a910712 0x12d425d84bf009a) (w 0x1dcc51082010936 0x377c54c800b050a 0x3a453b80c5001e 0x16622c852e809b)) (q (w 0x97c100cf1107a5 0xa1601f839d00d6 0x8bc4a98a7700b2 0x1d8422c83670476) (w 0x2b43a384bc80b3 0x16c0f2830309e6 0x8020f2c4bf02ba 0x9cc01f839d00d6))) (q (q (w 0x2a440f2820184ae 0x8bc4a9822700b2 0x11641b3823b0ade 0x29dc6ef8a990ec2) (w 0x3ce079803e80b3 0x79636286d11522 0x164139c0e11441 0x377c54c845903ca)) (q (w 0x3142ff800f01d2 0x1340c6818b1612 0x8ec125828480b3 0xa16362876106ce) (w 0x97c68a831d152d 0x1d843a8839d00d6 0xc4c01f42a38d8a 0xa141e3845d0546))))) (q (q (q (q (w 0x288411789531522 0x377c54c815d0a0a 0x16c1838c9a850b 0xd8213cc3c704f2) (w 0xc1c05642a38e92 0x80402d84bd0d76 0x9e41b3823b0546 0x1d841178953044e)) (q (w 0x16c3658a9680b7 0x28841428777097e 0x62c0c680590a0a 0x57402685cd1612) (w 0x3a453b8ddf1532 0x118a026c0c5001e 0x1666ef8a990712 0x10202dc3df08d1))) (q (q (w 0x3c42ca82930c7e 0xd841af80eb0476 0x21442f487511526 0xf4c4938b15125e) (w 0x1042b589968083 0xdcc06a832d0e6a 0x127c497888106e2 0xe7412f843f07a6)) (q (w 0x299c01d805b007e 0x2a643b0841501ea 0xc2c2db40419bbe 0x63c11d805d052e) (w 0x16e0ae81110492 0x5740c7805d0e19 0x18b414380a4815b 0x1d342b8859317be)))) (q (q (q (w 0x1a141288175079a 0x8ec05680eb06ba 0x2c543bb85e90ea2 0x214402d8997124e) (w 0x3d453383d3125e 0x1aea02dcddf1532 0xdcc2e582570f76 0x5741af832d0e96)) (q (w 0x137425f8777082a 0xf4c497888100b6 0x1045488761073a 0x2a6407a8a6703ca) (w 0x3cc53b80591bbe 0x79402c80411522 0x377c54c80f514ce 0xbe4234404194ee))) (q (q (w 0x16413980590082 0x314074800f009a 0x3c1fd80d8801f 0x3e062804d00b2) (w 0x253c16440418f96 0x17ec0d78242809b 0xe41ec4059823e 0x10b402c85130f2a)) (q (w 0x1060628041014a 0x377c21683b30149 0x16e6ef83b280b3 0x1040628059001d) (w 0x10402d80c480b3 0x1c3c696400f801e 0x1646ef800f014a 0x141a007c0c50082)))))) (q (q (q (q (q (w 0x1d141b04041845e 0xcfc128846080b3 0xd9c02c856f06c2 0xbc06882c680b3) (w 0x1af412584fb09be 0x7d400785ad0002 0x87c113845d078e 0x3c2d6860b00b2)) (q (w 0x157c58d402f8b16 0x19840dc8957159e 0x119c4de81ef045e 0x22a02dc00f0b2e) (w 0x38140cc8071005a 0x36402d845d0776 0x2a645388a2b017a 0x2941f783fb07fa))) (q (q (w 0x182c29b8059085a 0xbc2c5800f0b5a 0xb40738000805b 0x17c2016c00f005e) (w 0x16e533802f8f9e 0x23cc51481bd153d 0x134754867f0f9e 0x386a045c58b017a)) (q (w 0x51c035825f0522 0x26dc51089530d4a 0x54339805b0116 0x1a2c32d809f0a5a) (w 0x8ec129868d0f36 0x1c42d9856d0f86 0xc2c22e83bb05fa 0x162c32a83ef0892)))) (q (q (q (w 0x317c29b83fd085a 0xf1c59b86bd0ed2 0x1c601f83fb01b2 0x236c45c8c41152d) (w 0x51c03584a11c0e 0x26dc51089531522 0x1af462f800f0ae6 0x2c6a035c22f166e)) (q (w 0x19840a387f306d6 0x1f3c4dd408b8942 0xebc026840f0116 0x2941fe806b017a) (w 0x317c29b858b085a 0x7bc59b86bd001e 0x165c233805b045e 0x3c224803f00e2))) (q (q (w 0xb406c842d014a 0xb41cc805907f6 0x1b340c4402d8b16 0x40c4405b801e) (w 0x33401f805b00d7 0x1a8426384490be2 0x29da016c02d001e 0x16e21680a506ea)) (q (w 0x26da038c03104f5 0x292045c65f0cca 0x27e02c842d017e 0x29402d82d10a2a) (w 0xb602c802d085a 0x29fa02dc6cd0001 0x5cc01640ad8456 0x45c2908032817b))))) (q (q (q (q (w 0xfec02882db017a 0xb604f802d00b2 0x1a84361806b001d 0xcc3e4835a8067) (w 0x292019c02d0d42 0xfc0078033002e 0x33426384490be2 0x3c2538a768067)) (q (w 0x254a028c02d023e 0x1b0401f88d106f6 0xfe410f821b0942 0x3ac3e7899714ce) (w 0xc3aa802d0222 0x3c01980510a6e 0x1ae0c58b7e80b3 0x2a5c02cc02d00b2))) (q (q (w 0x1ae035802c813f 0xfc4aa804d14f5 0x2cdc10f821b0d7a 0x1ac46888b90942) (w 0x2a401680eb039a 0xcc028853700b2 0x202cc09f001e 0x1a6c0078a7100c2)) (q (w 0xce02c80510066 0xcc02c86c50765 0xf0c00780510006 0x16400780510006) (w 0x1ac0e28a9880d7 0x3c02880590066 0xfc02380608067 0x47c08d84c70da2)))) (q (q (q (w 0x9b2028c6bd005a 0x3c02d803f00ee 0x164066806080b3 0xb1c00c805b007e) (w 0x1af4016810b0236 0xfa00cc051001e 0x5bc2f8405180ee 0x64263800f0892)) (q (w 0x39a02cc0191532 0x2a8402c86bd008e 0xb408f811b0032 0x42fe40198066) (w 0x454c800f0032 0x292000c00f0032 0x3c0ab80170f92 0xb408f80010066))) (q (q (w 0x60168001104a 0x1634052840f1521 0xcc0008c5f0efa 0x3c2d6802d023e) (w 0x2a4462f840e8003 0x2bdc5bf401998be 0x2692016c0a90f9e 0x10dc4dd403388f6)) (q (w 0x3bac07640478f9e 0x17443b48573074e 0x166000832f005a 0x97c043812f03ad) (w 0x3c3401f80ed0d92 0x214458a81cd01d6 0x196c55b88df11b2 0x11c02c84230066)))))))) (q (q (q (q (q (q (w 0xb42e880190ae6 0x75a023c001065e 0x16e197803f01da 0x402381471dd6) (w 0xb42e880190ed2 0x11c0828a28808f 0x16451040478f9e 0x2b3c0f3865b0692)) (q (w 0x2f7c57e88cd025e 0x43ac81030c82 0xb42e880190ae6 0xa9c02d4059808e) (w 0x44db8997028e 0x1744019843700b7 0x3c3401f406b819e 0x420a843900ef))) (q (q (w 0x196c0f388df1102 0x64023805900d6 0x21e01685d10ae6 0x254c15d825f0d31) (w 0xa9c1e5803f01da 0x119c185899700b6 0x79c46f8851010e 0x317c000806b0cb6)) (q (w 0xb42e880190ae6 0x660238059019e 0x28844cb8107003d 0x11c02c8019019e) (w 0x1fd420081c28033 0xb66ef8008803f 0x271a00cc77d0032 0x11e3008c5f02a6)))) (q (q (q (w 0x643be80030059 0x642358a7d0033 0x29dc3be8ddf0012 0x1b8401f40198032) (w 0x6678c8018805b 0x2b4451584251441 0x57400c87731d26 0x7a02cc3a10432)) (q (w 0x7e437887515a6 0x2b9202dc0190a29 0x168c33580130a4a 0x151402d8ab50c1e) (w 0x1dcc70b405b8032 0xfa02dc15d00b6 0x16c574406b853e 0x574574405b82ba))) (q (q (w 0x5742688246810f 0x3bda04fc0870b46 0x1004046808f04c6 0x70c0e3819d0336) (w 0x1fd433185a30c5a 0x19bc437887515a6 0x2a6c1f3805f09a2 0x3ac0f7803b0472)) (q (w 0x41c98761032a 0x254c0678171014e 0x65c5488a930082 0x2b9201dc49d02ba) (w 0x19bc77f82c30c66 0x57401d808d89a2 0x1dfc32c867e8077 0x1f2c77c8a730bde))))) (q (q (q (q (w 0x19bc00980610c96 0xec04f862d0c42 0x7bc020849d0cb6 0x1d4c3b0815d032e) (w 0x402c805b0726 0x3bfa009c031010e 0x13bc270403b89ce 0x126c28e82a90b8e)) (q (w 0x1bf424482ab0f5e 0x1b6c4948eff0e0e 0x10543ca877309a2 0x54400b800f0872) (w 0x2c247c1890b10f6 0x5c097813712e6 0x1dcc63a400f94ce 0xddc20a87330d4e))) (q (q (w 0x1d840a8800f06e2 0x242c43d825f073a 0x121c06e83be801f 0x25ca020c4b50afa) (w 0x1665ca89b703f6 0x116106804512e5 0x16e4a1821312a5 0x21e107821512e5)) (q (w 0x23e335866f0029 0x2e2a04fc0170145 0x16f4001407d80fa 0x2a63ea816e814f) (w 0x16a05ec5410b9d 0x317c203405b810e 0x2fe39f837c810f 0xa92062c7730391)))) (q (q (q (w 0x1dcc17a40cd8ee2 0x346337827c819f 0xb9206ac76104c1 0xe6c18240dd845a) (w 0x3a63ca84d281cf 0xe2a076c5d703a9 0x1b0c0dd40f1867a 0x4163ac834a81e7)) (q (w 0x128a07dc3a501f5 0x1dd405941078bfe 0x42e3ac86128167 0x1ba088c34d08e1) (w 0xe6c208406f81fe 0x47e1cf83ea822f 0x7020a3c3b1063d 0xc9401f416f871e))) (q (q (w 0x626122803e82e7 0xfa0c5c321007d 0x1b9401f418d8652 0x65e36b803e831f) (w 0xfa0ccc6e3007d 0x22401f419b8dba 0x206040803e8113 0xfa03fc07f007d)) (q (w 0x9a401f407380e6 0x6e6135803e835f 0xfa0ddc271007d 0x9bc01f41bd849a) (w 0x71614d803e8383 0xfa0e4c299007d 0xa0413f403f8542 0x7561408254839b)))))) (q (q (q (q (q (w 0x140a0ebc2810dcd 0xb5c0ea41e581c2 0x7720eac6950d22 0x76c33441f5880a) (w 0x23ac58a88f50cfe 0x145c06987e31caa 0x71c0e1801b0a22 0x1c1ea84ed0c6a)) (q (w 0x7720edc03d0bce 0x1c0a78711085a 0x34c0e3801b0fee 0x18e41ea88270386) (w 0x5ec0c0803d1342 0x206c0b881f5025a 0x13ac0ed40078bce 0xc6422a8a42829f))) (q (q (w 0x216c04a82df016a 0x25600d8aa907aa 0xb1422a83510865 0x6740a780950582) (w 0x1fac3fe800703b2 0x70c00d80d30fc2 0x5ec01e8639038e 0x7d44d0812d0302)) (q (w 0x227c40d87f7104e 0x1e2f383d502e2 0x4a00dc1bb1911 0x59c1c0401380a2) (w 0x434163403d8382 0x2d62ce8122812b 0x299c2f083ff1505 0x34e2f68a770bea)))) (q (q (q (w 0x2d46e986470351 0x34c77f40b58bba 0x2a0c53385dd016a 0x17b42f085f514ee) (w 0xc44b940b58b9a 0x47c140d3816a 0x2d4422081cc821b 0xb1c11983450ba6)) (q (w 0x654041808900f2 0x1f5c5b9407982be 0xbec17e850e8107 0x101449486db08ca) (w 0x36404d81b2829f 0xf143e48a9b029e 0x216451c877302a6 0x34c55e8a970106))) (q (q (w 0x64c0ac80b512e6 0x34c55e8a970106 0x26e2e680b512e6 0x3d20a7cdd30075) (w 0x2a5c04d81090106 0x34c55e80b512e6 0x1c1c20a84ce8107 0xe7412f80a10f82)) (q (w 0x57c5488a210d8e 0x1e6c24d84b3025e 0x1dcc6e984d10cd6 0x2863e68a9a8137) (w 0x34e74384ab0b49 0x2a0c53b8b59061d 0x20c53380250bd2 0x2a6a041c0b512e6))))) (q (q (q (q (w 0x8dc54c40b58fa2 0x2a62041c08301eb 0x130477f41099856 0x2f2a0a9c4d1077e) (w 0x33e454c4193805a 0x4260848a66832b 0xf120cec019034d 0x3a404682c30bca)) (q (w 0x23651c857d094a 0x198c6d9868103a9 0xf144378e7b16f2 0x3644075811d00be) (w 0x33c42c808d1536 0x2a6413d8a830afa 0x20c4cb85cd1832 0x9ec541405f8d36))) (q (q (w 0x17c08ec7690ee6 0x364202fc6c9098e 0x385c0ae8683011a 0x2a6442c805f0936) (w 0x9ec54180cf0afa 0x1a6c041811d1832 0x28202fc5cd098e 0x15f433185a30c96)) (q (w 0x3a4c5688a391dfe 0x28840af82891cf6 0x33c54c857d00be 0x47460c827b1506) (w 0x17e2e684c70d36 0x364424b83c509a1 0x1a0c51c81e11846 0x2840aec57d093a)))) (q (q (q (w 0x28416185a48143 0x2a44743849d0d06 0x9ec541857d00be 0x131c08e8c191532) (w 0x299a02fc0830b9a 0x75a02fc05f0062 0x2863be805f0062 0x2a6c05087cd02b9)) (q (w 0x1692050c0830b9a 0x3a1c24e82c30d06 0x17740eb411d8afa 0xf14268866282bb) (w 0x57416185a31c92 0x17342be80a1023a 0x92050c77d00be 0x960508a830062))) (q (q (w 0x94018c19d1531 0x13e2be804e8143 0x28454d801d013e 0x173402f80251532) (w 0x2dfc0868a98803b 0x61a00ec5cd003a 0x216454c402598be 0x41a050cc5f00bf)) (q (w 0x28e44188c730a9e 0x3bfc0128a9b0142 0x17a4533809b01a2 0x173462f8a99157a) (w 0x12c01d14ee 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953264180),(1,8322211925),(2,6752310019544418820119),(3,589411101372937675994863181484364958793753),(4,117658012811350),(7,69124987530058274642448897007788826655),(9,4381532852988701921359624248786984),(10,14631420108),(11,2072663),(12,16711688345),(13,1040437629077045288),(14,959350839712620585),(15,3445625761737506993090683910066415808744235028),(16,2393557092255555536858890199359513),(17,118209782145156),(18,1040415633005289513),(19,6752192925954107408407),(22,16712015912),(23,68725986885696),(24,84121029116000),(25,1121518365959504032),(26,9297843639466133823521),(27,2535519104199723463555937063870484),(28,139101979811892),(29,574470072655506736723187007584),(30,968378385771323432),(31,1044931881714384936),(32,76472749417889753648931015),(33,16711852233),(34,85772108046369),(35,1121514518138265747),(38,109960827248721),(39,9335174017465513074901),(40,84121834545192),(41,126457260597391),(43,16980295833),(44,86871619674145),(45,83572547919905),(47,16643784769),(48,126457259958377),(49,17281748995341499459411999600389816328),(50,126457259827241),(53,1044926384022028328),(55,1866199586675567077483810079842326),(56,1117009815844626519),(57,79723788034088),(58,574470979349871447695068528775),(59,2039848),(60,7969961824275611721876),(61,104465886683271),(62,954873082366664793),(63,79723788017704),(64,84121834528808),(65,10536878169),(66,3800421132487614603289),(67,9187478466036428816584),(68,110511187370024),(69,86867794649167),(70,76472528052456165967921216),(71,14967038156),(72,386578382959305066761281567924922548912145),(73,959372835784204340),(74,959350843269759108),(77,542283027134261009722219692073),(78,309511609399492896150295822365),(79,16980582614),(81,139104932773974),(82,138548733771828),(83,1531271707766267929),(84,136347025940567),(85,106113543577652),(86,136352931709012),(87,1139538264241840329),(88,103366958002694579468787734),(89,137454926880940),(90,138546049187905),(91,8389599328),(92,1139514613868953628),(93,8486502177488013353110),(94,1117015317967151224),(95,8191322751510859112615),(98,15436832983),(99,7261949461331324320545016308752457),(101,16980295801),(102,139103724822735),(103,1035948325315731656),(104,1040450275608486089),(105,69823436044575709332742292),(106,11437526291494960676886),(107,725166958697775132),(108,12953575596),(110,106115154288785),(111,5756068781163868618805),(112,106115691372596),(113,287228385538451353318900047892),(114,70125667490469417988948020),(115,89464311009554755215458329),(116,139103120842945),(118,99135754568063921825587208),(119,15089733919008555704326),(120,9076667379610039926836),(121,108203214796074095909134377),(122,8053850201),(125,93091567993669817861349381),(128,824246153117728864),(130,93090424327065744735379485),(131,8523364150336397279385),(132,118755309649992),(133,874014987433613924766583267357),(135,139101174210653),(136,9335174019662925479988),(137,117107988783156),(138,9150409306713055330424),(139,2292093043198753985496359578574870),(141,84122639835188),(143,2454458795566284514174299197874196),(144,1139547059529613432),(145,8117540287063193264261),(146,117108525670452),(147,117107988668468),(148,702645114753835061),(149,32702415023542671729326757736682542253991788879876),(150,9150287705672744869909),(152,616558824106055749874933071924),(160,1139545961091547310),(161,139101174423725),(162,116561118240852),(163,2454463750953809491419386186244116),(164,693273021061321341265084882961),(165,702645111196655637),(166,7121298996997139964054),(167,574469468155703441261180551264),(168,16980295776),(169,7969961825926087098464),(170,972864940955279495),(171,116556286443604),(173,67102725648525156399825031),(178,9297983259302731743356),(180,334876068736615116461166612403047525187717),(181,138552828133500),(182,75566940559939765464973500),(183,17614360247766570382570033666983141396),(185,106114751766568),(186,12483674284),(188,16644751446),(191,1785062513063979080228054243680278),(193,105563317608472),(194,127006546518191),(196,95118829191208),(197,106114751782952),(198,106114751537192),(199,136904835670056),(200,106115691282591),(201,136903627808808),(202,118211795157088),(203,15638257704),(204,15638011944),(205,128108608430120),(207,12819202207),(208,1785000614852978234564148115701768),(209,900825486174462024),(210,2031808),(213,257522661258232982507327135769),(214,648571127798767625),(215,100617059360808),(216,1135043453593198689),(219,933434598162037659675272847389),(220,96218475716648),(221,127005875298344),(222,11074052136),(223,693273021577825671729526317081),(224,100616522227752),(226,1044931881714614312),(228,792724804889280552),(229,17281748995341499459411999600389832712),(230,1035923583015108649),(231,693273021577830175329086578713),(232,74960521948436180108910646),(234,8560307171478016008233),(238,136352327729249),(239,968391031362994228),(240,9335092951572641652929),(241,1121517267924459716),(242,1107991623487373364),(243,103366958029716727928602697),(244,8191196629828961018006),(245,7181353014),(246,51509978423460749717120252819319996420),(249,16912220225),(255,1139538263839187145),(260,7084410015748688412725),(261,16644751480),(267,684615317376630808),(269,106113610686516),(270,2040009),(274,14362320982),(282,770028023580109044627605233686),(283,2039897),(288,1126036810470269087),(295,136347294294101),(297,11074052148),(300,963886881375526976),(302,126456722931809),(306,1134990676565172248),(307,869283245211238428),(314,153824911597242194917143757599635736240136),(315,1044931881580167208),(321,106114684543133),(325,1139545961493946525),(326,1130524467044843668),(327,139104932839644),(334,127557644099636),(341,108202919607636518030991401),(342,307041168638461097597651427356),(343,16710893640),(345,19275590939496133135402816916963901460),(346,1126035159524958375),(347,9113736524087724113972),(348,2535519094830290084594336279961608),(351,137453853221047),(353,1139532216055480416),(355,9798992004),(357,139103120662711),(358,136895640838216),(359,8523413691030601842860),(361,7933032301282316247190),(362,15620214017937585642841472216059789332),(364,1135044009858662472),(366,136903627710617),(368,3434472669205577010997255577311417814017540102),(369,106115557081245),(371,138546586198112),(372,9335174019664469196956),(373,1139529467410661583),(374,25091288008940694998942587266648973320),(375,139104127500494),(376,626472017302801890183484768309),(377,139104999809181),(379,139103187878076),(381,139103053660317),(388,900803494868099159),(390,2454463747326330979734555761754132),(391,16912425056),(392,3813588059840100953665745196412329075820142596),(394,106115489849489),(395,131407076188334),(396,139101174472878),(401,262474421489152474352848510994),(405,7261870192367526728186649626689543),(408,93091568025199964062130196),(409,126037490086533300331364372),(410,103366374359080),(411,19607897928538539447156311339269521416),(412,139100905914420),(413,1108007565802176671),(414,12282388532),(416,12013690932),(419,139103053717710),(420,1121518365959446678),(422,139104932519988),(423,1139537713613619393),(425,100617260728470),(428,2393542229418190921537392270819348),(433,97867541938228),(434,100617260728415),(438,869298094457749649),(439,8389394497),(444,1032469801304868081667202785300),(448,104465886920854),(451,2535519096039289704697708442468372),(454,13872496536165005320245),(464,968391028141875336),(465,255041944922882352690147565590),(470,106115489857681),(471,100063947530294),(474,32039670540121858879045636),(475,93091900048575593386844185),(476,93091900341327161687711773),(478,139101174423712),(480,122058073063596),(482,968358042658701408),(483,106115557081140),(487,138552827191382),(488,122058743996573),(491,626473226265492485957997166656),(494,16643792961),(496,1135042911354323140),(500,1126030763625996460),(502,1121513969188143256),(503,106115557187636),(504,1004424227167240348),(505,109959551975489),(506,139102583947348),(507,139103657705574),(509,106115557072948),(510,106115556941876),(516,1121518367436087494),(517,18777130473263230261707875452178300945),(518,9298113876332685008950),(519,126452226637921),(521,1135023664799686749),(523,93695551328666361425813529),(524,1866199586674607837779829656305684),(528,693273020434064476669653205009),(531,11073388584),(532,619044377067098614631819894934),(533,121510263644316),(534,139101174472756),(541,16912449601),(546,1117009262330716185),(547,9298118361792853803060),(549,869299194170695825),(551,9076694401208206639236),(552,8560266648430977515572),(553,31060032055518113687527301553520585352446738636820),(555,1022569908321500267456127115302),(559,2535563671855448907461402672087084),(565,954825249919787092),(566,1139537163991916732),(567,1135023661914005588),(569,684599925623136277),(572,1117015317564457080),(574,100616321007668),(578,1116958684661604383),(579,1139528917520589001),(581,132045178660474183260789289457444739874845),(588,15503646772),(590,8523368657784918974599),(594,139102651015361),(599,138555109081185),(609,1035941177416278150),(613,74960337616120477553459252),(616,120411020517526),(618,1107986125392363572),(619,97866468073524),(620,999895335282401430),(623,1044942876696543284),(625,124805576818740),(627,8560262140434176327816),(632,1135011021691519029),(634,15053020595190753755202),(639,9187469457737461080260),(644,1139516820879081524),(646,7969952822025367101492),(649,139102986444852),(650,16644022392),(652,16913465464),(653,693275741587137331949891428374),(656,1121500773101920308),(659,869282146773532688),(664,136347764326487),(666,846808417599563520643818897447),(669,97867072053300),(670,100063947268150),(678,1135034664614502596),(680,106115154108468),(681,954848892909838389),(685,9335174018565024686228),(689,767558491468895913001538101270),(690,869283249305419806),(701,972894630654926900),(704,117109934825524),(707,84931392511760914035556374),(712,12544200349672429617172),(717,106114818875444),(719,693275741144415467583859531798),(724,1135024761425633366),(725,138553297854620),(727,139103724863681),(728,9076653868810755031091),(730,70125851971419304699134088),(732,1906764406486890619787100750528520),(738,74962108719762272894812280),(740,972895730300870809),(745,118209782268051),(748,1121518367771648213),(750,118211795869897),(760,7516782656),(778,12819341489),(779,66498779337617298539855896),(780,139104194322604),(781,255042247670922653255986462727),(791,16980345005),(826,122609909473438),(828,12819292332),(833,959350843269759072),(850,16710942816),(876,139102114029751),(877,139104731390142),(885,131407076245671),(887,9335160518212442374311),(891,693273021504043183640481521672),(903,16980123839),(909,131407076245678),(949,116011228913830),(967,19608019702233996569353259602680119304),(969,17281748935912820717339922856696512520),(979,106115154460822),(982,1121524414682923160),(993,15973728446),(1010,1787965337157812228),(1019,3547445),(1026,3514641),(1036,3514649),(1037,3547417),(1043,3547421),(1048,139103724642493),(1051,3252517),(1062,3481897),(1064,3547433),(1067,1783483730447679532),(1068,991297),(1070,1842030525603495980),(1115,136904768684215),(1116,3481929),(1117,3514697),(1127,103064763441275221303656456),(1129,3514709),(1131,2393611563733162676467502080507924),(1153,80273342496864),(1155,139102516682909),(1156,139104194404535),(1172,139104731644094),(1177,1117012568181407864),(1188,120960709206217),(1204,11437274089914821238809),(1248,7969961830873688367239),(1249,139102650753183),(1252,16980222140),(1265,2454463747326441678224943078383636),(1291,1491011),(1303,9076667379610442629270),(1328,118210453307551),(1365,693273021577830168731614085127),(1374,117661972242521),(1382,972895731106570438),(1383,3383639),(1384,106115154362518),(1385,3383607),(1394,16980476124),(1397,972895731106177177),(1405,16980345020),(1407,869283249036984350),(1413,1126035161202827423),(1417,100617260621974),(1418,3416405),(1422,8560262144832222838920),(1425,11363577185613537116185),(1429,9961593105315117785094),(1430,16980476092),(1435,2040040),(1437,262470492037476332793191841836),(1448,104465887019158),(1450,1107989974219931795),(1454,3416373),(1462,16712007896),(1464,9297843613625530097688),(1468,3383655),(1471,2040024),(1474,972894631594893460),(1484,139104731644126),(1496,84931392655893696445202454),(1501,102762273731957281459183645),(1502,138548666441752),(1505,117656133574742),(1508,105561505669184),(1518,812122821504678280811744927752),(1529,864776896871931929),(1530,1866199586675050582155596822396948),(1533,17281748935912820717348933904443293704),(1536,19275672138467955724196192034754838548),(1544,1044959372659425413),(1552,105561505800288),(1555,732891938021772498227228360729),(1556,732894658104826098746225115161),(1557,16711876809),(1558,108203214782563847118676038),(1576,9150553435095270719608),(1583,2040039),(1593,139101979844796),(1604,106115154460838),(1610,963880278937100359),(1616,812122821762932697843544236040),(1622,1108016912255041711),(1632,1134986279256465449),(1648,1116992766971650089),(1651,1116976274297233449),(1657,16712007863),(1659,1866199586675050582155596822380552),(1660,16711868629),(1662,139104731513022),(1664,28317776302989068642133190450579977017154502541316),(1666,123314603042287727034376258),(1668,1135023667215736916),(1675,139102650876063),(1676,136354877857879),(1677,106115690315806),(1679,9335169512215812751480),(1680,157906306158329487247986210662206088093716),(1682,139102650900639),(1683,9187469458837173674137),(1686,9335169512214873211000),(1698,1126030763626258622),(1707,1004420927289032734),(1710,693273021504043192437245681669),(1715,1135029716073283614),(1716,93698798207825464135139366),(1718,139104932970718),(1726,812120101089506725772310945817),(1735,767558489734897463723427094553),(1745,1785012994253444884350391602585608),(1747,93996048654502607250948104),(1749,9076798001593969074199),(1753,108202698242201285109932073),(1758,16912228417),(1759,16913006689),(1763,1117002665260949529),(1769,120411020517574),(1775,16711868569),(1786,136905708208329),(1789,108203214796074095909396553),(1791,1076464776828543126),(1797,135805256892580),(1803,9076770979996407218326),(1814,16711868617),(1816,139104932839614),(1821,812122821762932697843678519313),(1828,990910679573217413),(1840,136903493345433),(1849,16980123821),(1853,9076770979996205965462),(1858,972894631594926228),(1859,1040450275608510671),(1866,16912425057),(1873,139102986444957),(1883,138554371571901),(1896,113643491687322916674248729),(1900,693273020434118519865450110998),(1901,16040902799),(1905,977398225181523992),(1908,136903493492919),(1911,1121515609998917656),(1913,255044967753976253774043537433),(1919,119860593524832),(1934,136904768659657),(1941,16644243480),(1944,139104060407987),(1954,119687567288493311217205314),(1970,137455665529022),(1979,968378385771577497),(1986,6004316231097974687095264643186692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613595 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c00783331391 0x1d44187832f073a 0x3e51c80010206 0x2a6c43d8b5d0771) (w 0x3bfc09784a501aa 0x1d0c21440a182a6 0x2bac3388159086e 0x28400789b715fe)) (q (w 0x26c3b98a390002 0x2164548825f14ce 0x154c15a81cc801f 0x2b443d380790e8a) (w 0x216451c80010862 0x299c0078a2102be 0x173455e85e90ee6 0x7453b8083132e))) (q (q (w 0x3512007c0f5004a 0x36cc38387331ad2 0x1d945698b790556 0xb45b6401d84be) (w 0x1e67428efe804b 0x2af202fc23700bd 0x6454c8a8300e2 0x1e2038c05f1472)) (q (w 0x161453b8e7b0d06 0xf1416385e909a2 0x224040805114ce 0x6454c800f0b9a) (w 0x1c43b9805f1472 0x1a140de8c1080a3 0x1e61d08903032e 0x299c0cd84b3029d)))) (q (q (q (w 0x3a1c03c8a770bd2 0x2a6400785cd093a 0x1c402f8a390032 0x34401d407980a2) (w 0x17a4533819b0966 0x1e42be858314ee 0x6454c800f0b9a 0x144038805f1472)) (q (w 0x641738a988077 0xc040cc803e80f3 0x3640a089290316 0x17a453380790ee6) (w 0xec00c8a9914ee 0x28e40388a9700a2 0x1e4739805f001e 0x3e02f8a39152e))) (q (q (w 0x2a5c007808d05cd 0x28e400c8a9900e2 0x3bfa007c5cd00be 0x2a6c0f08487018a) (w 0x2a5c2ee8a390f92 0x385a01dcc2b1532 0x3a12024c4b50092 0x19c477f816901be)) (q (w 0x1dcc70b8409159a 0x14662f80cf0afa 0x13dc74281290985 0xbac2d585d880bf) (w 0x17e02f8eff0cde 0xec53385f50329 0xee00789730b9a 0x151c2ec8d6d0b55))))) (q (q (q (q (w 0x15f402f40718cde 0x7ca02fcc5f019e 0x240c72480798586 0x2b34028816702c6) (w 0x15f43b9805f1c2e 0x288420d841680a3 0x240c40889c115a6 0x3ac09380db02ee)) (q (w 0x19c477f89b71d0a 0x385c2048acd025e 0x317c548857d0ee6 0x369c4b4405f8756) (w 0x2061d5825f026e 0x204510833d089d 0x19c474289b701d6 0x21c77f80110016))) (q (q (w 0x2a442be87730986 0x33c533806d00be 0x14402f807118be 0x25cc4cb820500da) (w 0x64c62f80cf14ce 0x173453385f51532 0xec00789730106 0x177403c894880a3)) (q (w 0xb3201dc03b00a2 0x2a0c2f08a990bbe 0xee00789730076 0x29dc2f685eb0211) (w 0x173400789730076 0x39439d854c801f 0xee24686df1bea 0x2e005857d0025)))) (q (q (q (w 0xfa009c11b09ad 0x2704163403f84ae 0x1d1c0ea4051889e 0xe1417f81cc80bf) (w 0x1c61a281630ba6 0x2a6a03cc09f1535 0xb43c14081802e 0xe040d781748107)) (q (w 0x21e1a986790686 0x1df42d6803100f1 0x236213847c8063 0x2a642d68151061d) (w 0xf6c19840318062 0x2061b780808137 0x4f42548bb11555 0x17c27f40a18ec6))) (q (q (w 0x3bfa02fc6df091a 0x2bc2d780e90c42 0x1b2c3428a3914ce 0x5440668a9710b2) (w 0x2a4435e80b71536 0x3bfa057ca970d7e 0x33407489c90cd6 0x1f2454d81511062)) (q (w 0x2de42c8a39152e 0x54401c84a51dfd 0x2a6c252815081ab 0x216451c8a970f92) (w 0x3644e48efe81b3 0x2a6c0a880b7018a 0x169206dca970f92 0x29dc2be82c30bf6)))))) (q (q (q (q (q (w 0xd544cb80eb0206 0x1fdc06d83d5080a 0xe4c197838d125e 0x31406a8753001e) (w 0x1f2454d80b702a2 0x2bc42c8a39152e 0x1bbc7bb40db81b2 0x36c51084311212)) (q (w 0x5443b988591472 0x2dc54b87c91536 0x278c09785b081b7 0x10144cb80f71db2) (w 0x24bc40d83a907aa 0xc044e4800f1da2 0x1dcc21889090282 0x3543ae8d25136e))) (q (q (w 0x37e5488151018a 0x4dc76c82f3132d 0x24bc40d80df1442 0x36c4b983a91da2) (w 0x1d7406a80d91dfe 0x26dc05b8a91018a 0x2a6c0a887951a4a 0x2a5c42c87c91472)) (q (w 0x3c2057c0af001e 0x2de1fd83c7035e 0x9da01ec4310079 0x6e402581750312) (w 0x1e544e483d68097 0x162c06aca411062 0x1f543ec8e950196 0xac438d40d9815e)))) (q (q (q (w 0x4bc36c8909010e 0x47c0a3830d1452 0x36454f80610eba 0x17bc26383a901fe) (w 0x26ec0fe87510be2 0x290474a80cb1a4a 0x21e05787d50fb2 0x129400a80d50189)) (q (w 0x32c4bd80870072 0x1f543ec8a411d2a 0x6da01cc58b015e 0xf541c9838d0c5a) (w 0x272451487af133e 0x547bb86fd05e6 0x50433580610602 0x1c3c07480d51252))) (q (q (w 0x1e542f885ef098e 0x162c74a80cb0ee6 0x1f6452080390002 0x32c25280af0faa) (w 0x1f5474a87d91482 0xbbc5724039815e 0x129407483470cd6 0x21e066834e80c3)) (q (w 0x32c01c806114f9 0x1f643ea8a411d2a 0x7346444039815e 0x2a8c0428a2c815f) (w 0x3560c684668197 0xc42025c04b0389 0x79c39a857901f6 0x2de05b833481b3))))) (q (q (q (q (w 0x37ea018c0311505 0x10140b640db8e62 0x37e21887950db2 0x3ae54d8d25136d) (w 0x72205bc775016d 0x3a2078c37f0c2a 0x7f44bf40f58cb6 0xbcc00a40fb937e)) (q (w 0x4263ca84a5018a 0x146a086c42d08d9 0xc44b9411b826e 0x34427380148063) (w 0x66c04485ff1ba6 0xbec329411d8966 0x3a42d789c90cd6 0xb3a066c0cd1062))) (q (q (w 0x6143b587490286 0x6e21881bb0036 0xac42208dff07d1 0x351418b80be823f) (w 0x2fe08f838116a2 0x47e69281091301 0x259a05fc745017d 0x215a093cd5703fa)) (q (w 0x4a60f6841d083e 0x11b20a1c3d508d9 0x10c45224147819a 0x3b406c414f945a) (w 0x1fc16340d980da 0x1042e0407380e6 0x15f43b98487011e 0x56c26140418bee)))) (q (q (q (w 0x2fc1c2405380a6 0x36ac00e407f8ee6 0xb1a05fc7730ac6 0x49a011c02316aa) (w 0xab41ab40ed8426 0xbcc047412786aa 0x78a0a8c28f0f2a 0xa3c53e808f0a4a)) (q (w 0x23a0a9c7db15ca 0x566572828f0dfa 0x23c17887030411 0x317c572828f15f6) (w 0x46430b415b8eda 0x18b40a98dbc82bb 0x544559415387ba 0x104a0b4c62d0fb6))) (q (q (w 0x54c2c5816902b6 0xf743e984490c5a 0x546316815082a7 0x1db462f801100e1) (w 0x54c0a881f28023 0x19040ad8a9a80e3 0x546224862d132e 0x17640f18493011d)) (q (w 0x1c40a88a7702d3 0x2a62038c1530c5a 0x2912038c07102a6 0x28d40a8ca390c6e) (w 0x2acc31b8a7c82a7 0x2a8c31b8a7882db 0x5de5b8896e82eb 0x5620c2c2110815))))))) (q (q (q (q (q (q (w 0x5a40a941878c5a 0x18b40b441898c5a 0x1d1465680ae8327 0x1fc15f87c302ce) (w 0x1fe218876d18be 0xe043a286eb0f7d 0x16ec3c240af96a2 0x10c403f866f015e)) (q (w 0x2ea03fc76d18be 0x5b205dc4370446 0x2ec4df416d88de 0xcdc09781371ace) (w 0x3fc31b8a7300da 0x104c1d2807d02da 0x5d43b2825f065e 0x64c03f840d1c5a))) (q (q (w 0xf444df407d98be 0x2d7409340bb9ace 0x62403e8082824f 0x5a40bb407d8eda) (w 0x1c4316818700fa 0x1d0c02985ca80fb 0x904338843705a6 0x4bc09b89b70aca)) (q (w 0x38b4533806d066e 0x2884197825f0eca 0x2a443b683a500fe 0x20c4b980ff18be) (w 0x65453b8641132e 0x28e400781591536 0x1c4316876d00fa 0x1c40308a4280a7)))) (q (q (q (w 0x3a8c4d0407d80a6 0x18b403e8a7f0c72 0x14c0388a431532 0xf4218802280fb) (w 0x1f428c40238ee6 0x107c59d403d80a6 0x3bc1c3835907b6 0xe1a029c13709ea)) (q (w 0x13d402980ef07ca 0x1db40414053826e 0x3924005809480fb 0x29fc2be8ee30c2e) (w 0x29fa005c1710b5a 0x1c4521809580c2 0x43c55a40ef956a 0x2a6407786391342))) (q (q (w 0x572077c0711486 0x18ec53f89a10afa 0x16b454c80ef0c6e 0x3be01e81710c5a) (w 0x262c31d815b1489 0x640388a390c5a 0x54a087c03d01de 0x18b40878d27030e)) (q (w 0x1c401e80ef0032 0x2ac42d781b0807b 0x6c51540719532 0x34040148b2281df) (w 0x15dc1f18b5d15a6 0x5fc5fa88131022 0x3b6420f841d1802 0x34944de8d21026e))))) (q (q (q (q (w 0x2543ac85e70053 0x2aa401e832f0722 0x2a8407b820714b6 0x1cc28f80c8812b) (w 0xe0c11880991e62 0x3476d830105fa 0x10c41de8d1f0282 0x1dec69280231212)) (q (w 0x2a644be80951456 0x2ac40d880711342 0xe4401440719532 0x296c554803d065e) (w 0x1d6455080f7040e 0x14a403980c88053 0x3b6c38d82fd0462 0xef405e83f1001a))) (q (q (w 0x349416580231212 0x111421580291456 0x2a644be806114fe 0x19fa006c0711342) (w 0x23f432d885d1a0a 0x206c67e857507c6 0x107c20e8c0102fe 0x348409b811b082a)) (q (w 0xcbc1c88d25137a 0x2ac452d8aa9007a 0x1d643bb80f7040e 0x21c53f844501de) (w 0x25f44d08a99001a 0x365588a990362 0x3484409841f024d 0x34944de81fd0236)))) (q (q (q (w 0x2aa401e832f0722 0x11143cf81b50892 0x29fc07f87591532 0x8e4be800d120e) (w 0x28ac3bd801b01bd 0x2ac40d8800d0046 0x15d4191400d9532 0x4bc19b401b8aee)) (q (w 0x2a6400681dc8047 0xa62028146801b 0x19fa038c7731615 0x60440d88fd01ea) (w 0x29c46e3806d0aba 0x34944de81fd007a 0x19fc2aa845280e7 0x42c46a850b1026))) (q (q (w 0x1c32d847906f2 0xf40a380e907aa 0x7f45588a5b1552 0x111407b8d25137a) (w 0x10453f87591532 0x1f3c55a80f700e6 0x2a641ee8a431562 0x26844838028800f)) (q (w 0x1f3c5218ab5000e 0x2a644be8ab107ba 0xd1a003c00d19ce 0x290c53f800b094a) (w 0xda40e8400b800e 0x36c048400d800e 0x2c545bc89570b26 0x23d4479822f104e)))))) (q (q (q (q (q (w 0x19fc3b2846711fa 0xf5416f818b03ee 0x5044de865b1542 0x3a438780cd028e) (w 0x2aa401e87731a4a 0x162c558855d14b6 0x178c4d081030eb2 0x2a64005800d1456)) (q (w 0x2e5218a71000e 0x51c32d83d50915 0x178c0e8838f01d2 0x26f40fb806114fe) (w 0x1c01e800b1a4a 0x29c42ae8a431342 0x2ac40d88a991562 0x16d40ff400b9532))) (q (q (w 0x66425280150912 0x57c21880ae801b 0x31400640158ee6 0x17fc5218089023a) (w 0xd52006c0070016 0x1d940a383d5003e 0x28ac670832f04be 0x26f433781f7002a)) (q (w 0xf45508d2501d2 0x40c3ac858b000e 0x290c005800d015a 0x1712006c9a11532) (w 0x31cc083851f0a3a 0x3444188dd31266 0x290c3cf800d0966 0x12bc003800b0bfe)))) (q (q (q (w 0x2e54c83dd1532 0xcac354849f0769 0x2eec240847f0e62 0x242c43a88d30b22) (w 0xcbc1bc810510f6 0x362f181030eca 0x2ad200ac19108c5 0x1f3c0058a430212)) (q (w 0x2a641ee8ab11532 0xa60d880cd003f 0x290c5588a990bf6 0x15f40694041800e) (w 0x2c020801f0232 0xa454c4007800e 0xf7452180071562 0x5cc00a40079532))) (q (q (w 0x1a005c2830446 0x233c2c8401580fa 0x2de46168592803f 0x13244098811162a) (w 0x35f2014ccf70302 0x2c5445c85930036 0x1b400f8813102e 0x26cc0388a348037)) (q (w 0xbda00fc1fd0426 0x10541ea8cfd0db6 0x1d9409b83590566 0x1bfc0cf4041865e) (w 0x1ce718828b00e3 0x363a020c3910081 0x1d9412f8137046a 0x7c4d98a1d065e))))) (q (q (q (q (w 0xde200fc3a514f2 0x21e62f88130286 0x6040fe8207023d 0x1b400f80ff010e) (w 0x34943ca8c5f074a 0x344ad401f80fe 0x25dc236810907aa 0x25941c7825f12ea)) (q (w 0x1fc00f89751dde 0x17e42e68c5f0b5a 0x7e014801a801b 0x2e6405f870703d6) (w 0x1cac2b889c9011e 0xde4569859307aa 0x6044098811162a 0xe943ca876d0b5a))) (q (q (w 0xa607f875900da 0x2fcc07680731359 0x97401481fd0426 0x317c032876d028a) (w 0x17e42e6800d0306 0x29f2006cc5f00ca 0x2a8a039c5f908de 0x22654f80878f9e)) (q (w 0x15743e78aad0035 0x6c2648db2811f 0x1cc40478aa51452 0x204458a8b790b26) (w 0x1b40c08cf71026 0x1f0c169871a8037 0x23e338843709b2 0x4bc04787cf01f5)))) (q (q (q (w 0xcbc3b2825f066e 0x2460f780ff074a 0x1b40488a611355 0x22400d81fd03de) (w 0x1cc3ac80ff18be 0x2462e6807f074a 0x1d9412f8023011d 0x24451489bb065e)) (q (w 0x22400d81ef03fa 0x1b4039875901fe 0x1fc2e68c5f074a 0x3462f8065177a) (w 0x102006c00d1b7e 0x1fc4d88a1b03fa 0x317c534876d1a4a 0x3fc3ac8a6f0346))) (q (q (w 0x1063e78a728047 0x25b45318a6f0046 0x362fc85cd001a 0x8a413382b912a5) (w 0x4dc4db80eb011e 0x1d9412f8337025e 0x2a4403f8a21065e 0xcea011c3a518be)) (q (w 0x270c338828b0dfe 0x1db4014804500b2 0x11cc0118a39016a 0x29dc5488a9700da) (w 0x194006897314ce 0xf42e685f9002a 0x13a006c00718be 0x1a00acc5f019e)))))))) (q (q (q (q (q (q (q (w 0x602006c00d16fe 0x7e2f5806d003e 0x38b40038ddf0019 0x36f454b4007800e) (w 0x8e2988a8c801b 0x362014c0070415 0x2d7456788b91e8a 0x204c40888170fca)) (q (w 0x18c0c0823f0aae 0x12841f382070342 0xf63ab86c900da 0x8fc11e8b790255) (w 0xae40d088110e66 0x1b2403682030292 0xb52022c3e701ee 0x4e407b81f107ce))) (q (q (w 0x2b3c0588354809f 0x5f4409881116ba 0x2c0c582e280b3 0x62c18c400b8506) (w 0x27a039c46308ce 0x20a044c029000e 0x100c0c8408f8ede 0xf3a039c073062a)) (q (w 0x317c0434091800e 0x26600c8dbe812b 0x18a056c7cf1459 0x3dc03b83a500da) (w 0x175c2ae84a10d82 0x992031c09504ca 0xf2031c063040e 0x1b402c8135027a)))) (q (q (q (w 0xf9c07b8077074a 0x2acc4bd87630eae 0x18c54f8a57154a 0x2442eb802918be) (w 0x22401480990112 0xf2438d80b2807b 0x112c2788673064e 0x1661b6803308ce)) (q (w 0xf44cf87cf1345 0x104537403d8112 0x254a01ec089007a 0x80c20a8a3901aa) (w 0xdc07183a303de 0x317c548813f010a 0xf9c3ab80f7001e 0x26dc1a1844a806f))) (q (q (w 0xb540278953000a 0x10c404183a5008a 0x3c52887691472 0x12843b180f71526) (w 0x28841f38c5f1522 0x20a020c081006e 0x32246568055039a 0xd2415f87c30e8a)) (q (w 0x196c3e88a390862 0x2a5c62f87690082 0x22454d80371442 0xc45338a83132e) (w 0x10601e8029000e 0x254c4db843100b1 0x81410181f11472 0xdc510804103de))))) (q (q (q (q (w 0x299c54189971536 0x1c044803d0062 0x16a201bc02918be 0xa40038a8b0146) (w 0x317c00383f6807b 0xa462f8aa30052 0x25fc00c8a448083 0x5c16c8df4808b)) (q (w 0xdc0148769098e 0xb645bf4017807a 0x1f4c263802e807b 0x3c7200bc017006e) (w 0x29c2b18a77031e 0x204c4088b1515a6 0xe4462f8a910ec6 0x1b7c58e404f827e))) (q (q (w 0x180c36181ab0936 0xc54d8a7700e6 0x28e40078c5f1522 0x63c0c6803e80ab) (w 0x21bc569856306ee 0x1744a98055076e 0x5f40f78203136e 0x4fc02781bf039e)) (q (w 0x3dc007832f0722 0x28e462f8a910ec6 0xc7748a76807f 0x1fdc07982e0809f) (w 0x28446a87331216 0x29c320809d06f2 0xe947748a770ae6 0x13c3ab83e7011e)))) (q (q (q (w 0x3c528803f1442 0x2a443b180f71526 0x1c03c403f98be 0x265c01f87d10052) (w 0x5c0188a971506 0x5e0148007006e 0x25c201bc0770051 0x644bd40098012)) (q (w 0x28c547403f9482 0x1562358a76809f 0x88c01a82ed0299 0x1b44df8d1b01ba) (w 0x157425080cb010a 0x2a6c53983091de6 0x13c00b83a5120e 0x317c01b8065000e))) (q (q (w 0x10602080290032 0x5c02089070089 0x2de406340418052 0x285445a8619159e) (w 0x11625080851afa 0x259c08c86070ab5 0xa3c317865b008a 0x29142ae85d70c9e)) (q (w 0x10451c8a331476 0x13c00b8c5f00ca 0x10c01b80070052 0x13c00180550052) (w 0x2aca020c0070052 0x1c0148041013e 0x2246df8a9a8083 0x17a020c0410892)))))) (q (q (q (q (q (w 0x1f3c02040458246 0x1660038a8300ab 0x17610880690395 0x17e233843505c5) (w 0x18e21782230065 0x4bc4a981ef04e9 0x10c41a480dd0066 0x1b425086c3001e)) (q (w 0x2a4453380851442 0xe94610865b18be 0x2b3c29a8c288067 0x35f445e88b510a2) (w 0x3744a98561063a 0x1284361800f0862 0x317c54880851442 0xe9453380331842))) (q (q (w 0x19341f08df48067 0x180c24680450dbe 0x1c54180330f3e 0x5c020803700aa) (w 0x4bc02e40338052 0x3740a68955009a 0x6ac5148223085e 0x3bcc4dd85db00ca)) (q (w 0x317c54f83a514de 0x1e7c00b8c951b7e 0xa462f8a9f0082 0x17c2022c0071516) (w 0x2a5c02284c70fa6 0xce02080370066 0xcc01bc0550061 0x1f3c0184045800e)))) (q (q (q (w 0x1763e9803e809b 0x11400380310082 0xfb2019c0330052 0xcc014800702e2) (w 0x1160208007009a 0xe44010808b00a5 0xeb2010c6310c7a 0x7e44a9818d00be)) (q (w 0x13600589b703de 0x26dc02680211801 0xe4409f861b0016 0x3c5288757065e) (w 0x1d8c0b884731526 0x2e2b98c5f1522 0x63c0058cf31441 0x196c097878e8017))) (q (q (w 0x26dc1338063029a 0x2a443b1800f036a 0x1ba010c43118be 0x96c5ae809b08be) (w 0x2fec409808b047a 0x10840fc878f0f26 0xc7401081d30272 0x288406e895300ce)) (q (w 0x2c1d286c302de 0x28e423987630ae6 0x29440078a9314ee 0x5c402c80551522) (w 0x1d5c00b802918be 0xdc02280330082 0x2e02087d1000e 0x2904263801907d9))))) (q (q (q (q (w 0xcc00380290be2 0x2c54b87d30016 0x176c00740078082 0x5e3e980308017) (w 0x28ba003c039000d 0x663bd8163068a 0x377c54c800103b9 0x292010c039000e)) (q (w 0x86003802100ae 0xcf4589858102c9 0x1242724029800e 0x12340ef84b50dbe) (w 0xce003876d0bf2 0xde01c8cf91569 0x2cb2008c01100a1 0x52020ccfd00e2))) (q (q (w 0xdc0d285f90066 0x540308036802b 0x5401c8022802b 0x1d2019c0770047) (w 0x126c09284470b56 0x1d1c0d585a709fe 0x39445b854d145a 0x29cc16c848d0dbe)) (q (w 0x13c010897f0bb6 0x2acc3618a9b002a 0xcc0118c5f1546 0xa44df4037800e) (w 0x13c01b80cb1de6 0x2a6c010897f002a 0xcc0118c5f1546 0xde21e81108053)))) (q (q (q (w 0x54011809f0051 0x115c45a8bdc802b 0x196c12b806d0942 0xe0c027803d0612) (w 0x33e4021859b0782 0x28b4522814f067a 0xcc1cd83ab0d86 0x2a6c55187691566)) (q (w 0x317c00a802112fe 0x27a00ac0070046 0x56011801519f2 0x86003834d1429) (w 0xd8a011c0391485 0x52014c3410226 0xe455840338fa6 0xe428a8014807b))) (q (q (w 0xa600380288087 0x714035861500f5 0x1f4454f40458382 0x9601280428093) (w 0x138c2498eb70d25 0x1c00a879f09be 0xf1c0c5804a809b 0x33e4021404b87de)) (q (w 0x14e5bf804280a3 0x14600a80510449 0x1342d08e0b0105 0xb4012842708a2) (w 0x52026c0070086 0x15602885ad002e 0xb1c2d5849b00e9 0x143427f81ab024a))))))) (q (q (q (q (q (q (w 0x2a5c3a386c3170a 0x3942bd854d0016 0x543cf848d0dbe 0xcc1f980070086) (w 0x14402a8085002a 0x180c1f9400b809a 0x10c00a80850016 0x1240288055009a)) (q (w 0x14f40218c5f002a 0x1f3c01f400b802a 0x2c01fc043002a 0x54042802e8093) (w 0x13402880490016 0x1e7c301803a8093 0xee0038043002a 0x317c00a8049081d))) (q (q (w 0x16b401840498086 0xb1c0258a38809b 0x940148451053a 0x1c0218427005a) (w 0x21401d8a66804b 0x1240128051009a 0x317c0248a910016 0xebc00a400b8086)) (q (w 0x2e0058a210016 0xcd40148045058d 0x1c19e8581084e 0xb1a012c043005a) (w 0x17e45e140298a42 0x116021801500a6 0x110c58981610051 0x26ea014c007067a)))) (q (q (q (w 0x52024ca9f1de6 0xa44d6402f805e 0x12e62f8a3b1de6 0xb1c0b087cf0091) (w 0x12c07081e50a42 0x114019802f007e 0x16043b78c5f002a 0x2c0128043067a)) (q (w 0x17e4008402f800e 0x46003833d0ede 0x94008802f1505 0x10c005833d0b02) (w 0xbc1b74033800e 0x196c2dc403f802a 0x1b44cb83c103e2 0x26dc049859b0942))) (q (q (w 0xa451c800f14ce 0xfc3528031004e 0xbc01d80110066 0xcf47308581004a) (w 0x9e00380430016 0x4400a83ab002d 0x94013833d0b02 0x5e00380430016)) (q (w 0x19d43cd86570519 0x2cdc1e08f650d1a 0x11f41808161004f 0x4c41c182c7039a) (w 0x3840f2859b0a42 0x543cf8a410126 0x16040088e610ede 0x5c0218c5f067a))))) (q (q (q (q (w 0x1f3c003800b004a 0xc040134029802a 0xe0c08081cd08fa 0x7942cd85210262) (w 0xa451c809301c2 0x942c08011002e 0x2c3b7833d1cc2 0x543cf804318be)) (q (w 0x10642c3400b800e 0x10b4696401182f6 0x2ad4521870f151a 0x1c3e787db0152) (w 0x29f200ac039007a 0x377c4bd40178016 0x1df400b80030012 0x2600a805d002a))) (q (q (w 0x5e0018e2d009d 0x96001807d009d 0x3e1415e88370251 0x3f4569884d01ce) (w 0x445fd8811102e 0xe6c3b281370b3e 0x1c364825f00da 0x2c00b8a7c804f)) (q (w 0x5e26385f10fa6 0x26ec68b8671006d 0x94036825f1b46 0x2a7c2248213072e) (w 0x5c53785e718be 0x29f4001804f1566 0x2902012c0070016 0x13c5598025021a)))) (q (q (q (w 0x317c0058a7d0006 0x149c4dd4025800e 0x92014c21103fa 0x540048a290fa6) (w 0xb415b8782805f 0x540058017084e 0x35c5304033800e 0x9c54580f91376)) (q (w 0xe6c03280850036 0x317c54f8aa50066 0x1e7c00b8a6f0bce 0x28a401286370eaa) (w 0x29040058a7d0012 0x29040148015005e 0x260038009005e 0x377c12c40178fb6))) (q (q (w 0x5c00a80010016 0x1c10b401b800e 0x1c116821a804b 0x6c3e780248053) (w 0x13a00dc009002e 0x317c08640258006 0x874531808514ea 0x2c03b877d02ae)) (q (w 0x2c51a846f000e 0x38b43e78024805f 0x2400b8033805e 0x20a01bc0150036) (w 0x109c0168037056e 0xb600380150016 0xde316815902a1 0x9e2f381fd004d)))))) (q (q (q (q (q (w 0x1da452280b90081 0x355c4d687cf000e 0x21451b8037004e 0xcc0178a3d1466) (w 0x4345394037836a 0x2fea01dc00718be 0x2ec01a8cc1026e 0xd61cd81710052)) (q (w 0x2dfc30687cf0075 0xd201dc1710016 0x179c62f8025021a 0x1f3c003806d04be) (w 0x19401780370076 0xba201acc5f0066 0x9c51b8dbf1aae 0x262c5198639010a))) (q (q (w 0x104a013c00b147a 0xde003862d0a26 0x1c4ac80ab137d 0x268a01ec007021a) (w 0xfe00380f9021a 0xf409b81fd0021 0x317c012803f030a 0x2c01b839b0bce)) (q (w 0xd4013803b0f9e 0xcc017876504be 0x18340868086804f 0xcc0138a3b16fe) (w 0x5462f800b005a 0x5c00d81710012 0x4340564027800e 0x2cdc5bf86df0c1a)))) (q (q (q (w 0x5c400b8027142a 0x5462f80090036 0x29fa004c0070016 0x1c19e40158072) (w 0x6e0038252802f 0x132a013c0070671 0x1c26a402d800e 0xce0038508805f)) (q (w 0x44201ac0070a75 0x1c1a64037800e 0xf600385508077 0x166a01fc0070931) (w 0x1c1fe4041800e 0x116003821a8087 0x2024c007084d 0x1c0f24001800e))) (q (q (w 0x13600380b68097 0xcd2027c0070219 0x1c0464051800e 0x1e003801280a7) (w 0xb74009c0391531 0x15e0048a9680ab 0x48202cc1330ded 0x4a012c16b004a)) (q (w 0x17e03b805d8012 0x42030c1f917f5 0x377c02e40118c82 0x45c7168a6680c7) (w 0x97c02b831b0836 0x17c02e8c5f1522 0x240318973026e 0x18618e806080cb))))) (q (q (q (q (w 0x265c0a581ef0021 0x1844a98029008a 0x13c5338a9b00da 0x4dc0328a391c5a) (w 0x29dc03189730736 0x97c3b2800f0016 0x317c0048a910d86 0x4602f805700ba)) (q (w 0xb1c14a81550359 0xe5400e80071092 0x126c3a1874b0636 0x17245758a3914ce) (w 0x402a80470c02 0x317c54886c304be 0x19c402f805700ba 0x1e0048011136e))) (q (q (w 0x25a00ece2d00b9 0x11fc3ff88031656 0x32843f280c3093e 0x35742b08e3b0182) (w 0x1b0c007805b12a6 0xa64b9806d0636 0x8840f480370169 0x285c097813b0052)) (q (w 0x19c445d8805036a 0x206402c8011136e 0x97c3618c27109e 0xc6c02e8c5f1522) (w 0x299c03680571472 0x2c53b800f003a 0x2400389730736 0x11345fd402980be)))) (q (q (q (w 0x299c0368029022e 0x1b0c12f800f003a 0xe6c02e8c5f1522 0x28e418d800712e6) (w 0x3e02f80570012 0x28e400782e90169 0x19c4005805d00ae 0x3e0048011136e)) (q (w 0x1c1c0f78641003d 0x1d544cb814b14ce 0xf4471687c314c2 0xe6c007843701d6) (w 0x26dc338800712e6 0x2a443b286c30022 0x240058a771526 0x17462f805f00ae))) (q (q (w 0x1c0048030800f 0x2a0c04282ae801f 0x17462f80091522 0x288402f800f000e) (w 0x23c55840078012 0x92004c0070072 0x1e7c006400f8072 0x314401580f0801b)) (q (w 0x9c0d7802f0706 0x12400b8039156a 0x1c3bd805300a2 0x1c04780090fa2) (w 0x342400583f50023 0x7622480090016 0x74008800b001d 0x3c3e88008801f))))))))) (q (q (q (w 0xe40268a428013 0x1c0478009000e 0x3e1ee80128013 0x3c003803b1565) (w 0x1f4421d400d801a 0x1c007800d0076 0x8c0008f2a801b 0xe428c400f801a)) (q (w 0x59c163801b0066 0x1dec02080190096 0x1c00b81790046 0x121446b4011801a) (w 0x10c09689a10c82 0x12c01e8139005a 0xe43ba8a43137a 0x34642ea8003049e))) (q (q (w 0xfc00580150022 0x3c0b8800d000e 0x19041b288d68007 0x45401a812d1342) (w 0x17541278b13000a 0x10401c8a7f004a 0x442d68d19034a 0x2c00781710006)) (q (w 0x34003803f002e 0x29145e48a388007 0x3400183690042 0x1fc0044005800e) (w 0x1e0038003000a 0x2c00387ad166d 0x280010006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h64 h81 h92 h112 h114 h120 h122 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z4038,Z787,Z787⟩,Z1540,Z2259⟩,⟨⟨Z181,Z3579,Z181,Z181⟩,⟨Z989,Z4122,Z989,Z989⟩,Z1727,Z2488⟩,⟨⟨Z477,Z3767,Z477,Z477⟩,(R u85 Z1168 85),(R u101 Z1895 101),(R u114 Z2798 114)⟩,⟨⟨Z591,Z3940,Z591,Z591⟩,(R Z1388 u92 92),(R u121 Z2100 121),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3447,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,(R Z4056 u112 112),Z805,Z805⟩,(R Z1575 u63 63),(R u101 Z2304 101)⟩,⟨⟨(R Z297 u69 69),Z3620,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1040 u92 92),Z4151,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1773,Z2610⟩,⟨⟨Z502,Z3833,Z502,Z502⟩,Z1213,(R u101 Z1935 101),Z2882⟩,⟨⟨(R Z642 u5 5),Z3958,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1405,Z2158,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z906 u50 50),(R Z4075 u120 120),(R Z906 u50 50),(R Z906 u50 50)⟩,(R u127 Z1597 127),Z2348⟩,⟨⟨Z378,Z3663,Z378,Z378⟩,(R u21 Z1079 21),Z1813,Z2653⟩,⟨⟨Z525,Z3892,Z525,Z525⟩,(R u121 Z1271 121),(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨⟨Z693,Z3981,Z693,Z693⟩,(R u21 Z1467 21),Z2217,(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨⟨Z151,Z3534,Z151,Z151⟩,⟨Z946,Z4100,Z946,Z946⟩,(R (R Z1654 u92 92) u128 128),Z2389⟩,⟨⟨(R u65 Z441 65),Z3742,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),Z1866,(R u114 Z2688 114)⟩,⟨⟨Z550,Z3922,Z550,Z550⟩,(R (R Z1337 u92 92) u122 122),Z2030,(R u57 Z3003 57)⟩,⟨⟨Z751,Z4020,Z751,Z751⟩,Z1512,Z2233,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3408,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,Z4043,Z791,Z791⟩,Z1544,Z2269⟩,⟨⟨Z187,Z3601,Z187,Z187⟩,⟨Z999,Z4128,Z999,Z999⟩,(R u114 Z1750 114),(R u114 Z2579 114)⟩,⟨⟨Z486,Z3784,Z486,Z486⟩,Z1180,(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨Z598,Z3945,Z598,Z598⟩,(R Z1392 u92 92),Z2112,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R Z4061 u120 120),Z811,Z811⟩,Z1582,(R u101 Z2322 101)⟩,⟨⟨Z331,Z3641,Z331,Z331⟩,⟨(R u21 Z1048 21),Z4156,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1785,Z2618⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,Z1225,(R u101 Z1940 101),(R u57 Z2918 57)⟩,⟨⟨Z651,Z3964,Z651,Z651⟩,Z1410,(R Z2168 u122 122),Z3183⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z923,Z4080,Z923,Z923⟩,Z1606,Z2365⟩,⟨⟨Z402,Z3670,Z402,Z402⟩,(R u21 Z1084 21),Z1819,Z2657⟩,⟨⟨Z532,Z3898,Z532,Z532⟩,(R Z1282 u81 81),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z709,Z3993,Z709,Z709⟩,(R u85 Z1482 85),Z2221,(R u64 Z3275 64)⟩⟩,⟨⟨⟨Z159,Z3557,Z159,Z159⟩,⟨Z967,Z4107,Z967,Z967⟩,(R (R Z1658 u92 92) u128 128),(R Z2408 u63 63)⟩,⟨⟨Z455,Z3749,Z455,Z455⟩,(R u21 Z1140 21),Z1870,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z559,Z3926,Z559,Z559⟩,Z1341,(R (R Z2058 u112 112) u120 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z773,Z4024,Z773,Z773⟩,Z1522,Z2237,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,Z4047,Z795,Z795⟩,Z1550,(R Z2274 u112 112)⟩,⟨⟨Z262,Z3608,Z262,Z262⟩,⟨Z1012,(R Z4134 u112 112),Z1012,Z1012⟩,(R u114 Z1754 114),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z492,Z3792,Z492,Z492⟩,Z1189,(R u37 Z1909 37),(R Z2832 u63 63)⟩,⟨⟨Z613,Z3949,Z613,Z613⟩,Z1397,Z2139,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u112 112),Z4066,(R Z825 u112 112),(R Z825 u112 112)⟩,(R u127 Z1586 127),Z2335⟩,⟨⟨Z359,Z3649,Z359,Z359⟩,⟨(R u85 Z1060 85),(R Z4162 u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1798,Z2630⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,(R u57 Z1242 57),(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨(R Z669 u69 69),Z3969,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1414,Z2191,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u114 Z927 114),(R Z4085 u112 112),(R u114 Z927 114),(R u114 Z927 114)⟩,(R u64 Z1621 64),Z2375⟩,⟨⟨(R u1 Z414 1),Z3712,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1106 85),Z1834,Z2667⟩,⟨⟨Z541,Z3908,Z541,Z541⟩,Z1309,Z2016,(R u57 Z2949 57)⟩,⟨⟨Z723,Z4003,Z723,Z723⟩,(R u85 Z1493 85),Z2225,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z172,Z3564,Z172,Z172⟩,⟨Z971,Z4111,Z971,Z971⟩,(R u37 (R u1 Z1677 1) 37),(R u127 Z2427 127)⟩,⟨⟨Z463,Z3757,Z463,Z463⟩,(R u21 Z1144 21),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z565,Z3930,Z565,Z565⟩,Z1362,Z2064,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z778,Z4029,Z778,Z778⟩,Z1529,Z2241,Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨Z800,Z4052,Z800,Z800⟩,Z1558,(R u37 Z2285 37)⟩,⟨⟨Z286,Z3613,Z286,Z286⟩,⟨(R Z1036 u92 92),(R Z4138 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1760,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z498,Z3825,Z498,Z498⟩,Z1199,(R u37 Z1913 37),(R u127 Z2852 127)⟩,⟨⟨(R Z617 u92 92),Z3954,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1401,Z2150,(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4070 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1591,Z2342⟩,⟨⟨Z374,Z3656,Z374,Z374⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1808,Z2644⟩,⟨⟨Z519,Z3872,Z519,Z519⟩,(R u57 Z1254 57),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨Z684,Z3975,Z684,Z684⟩,(R u21 Z1456 21),Z2195,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z941,(R Z4096 u120 120),Z941,Z941⟩,Z1635,(R Z2381 u112 112)⟩,⟨⟨Z429,Z3718,Z429,Z429⟩,(R u85 Z1111 85),Z1844,Z2681⟩,⟨⟨Z545,Z3916,Z545,Z545⟩,Z1313,Z2023,(R u57 Z2956 57)⟩,⟨⟨Z736,Z4013,Z736,Z736⟩,Z1506,Z2229,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z176,Z3572,Z176,Z176⟩,⟨Z981,Z4117,Z981,Z981⟩,(R u101 (R u65 Z1703 65) 101),Z2439⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,(R u85 Z1157 85),(R u101 Z1890 101),Z2753⟩,⟨⟨Z587,Z3935,Z587,Z587⟩,Z1366,(R u57 Z2076 57),(R u121 Z3040 121)⟩,⟨⟨Z782,Z4034,Z782,Z782⟩,Z1536,Z2252,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z4039,Z788,Z788⟩,Z1541,Z2263⟩,⟨⟨Z182,Z3582,Z182,Z182⟩,⟨Z990,(R Z4124 u112 112),Z990,Z990⟩,Z1730,(R Z2511 u50 50)⟩,⟨⟨Z478,Z3769,Z478,Z478⟩,(R u85 Z1169 85),(R u101 Z1896 101),Z2799⟩,⟨⟨Z592,Z3941,Z592,Z592⟩,(R Z1389 u92 92),(R u121 Z2102 121),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,Z4058,Z806,Z806⟩,(R Z1577 u63 63),(R u101 Z2310 101)⟩,⟨⟨(R Z298 u69 69),Z3632,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1041 u92 92),Z4152,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1774,Z2613⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,Z1216,(R u101 Z1936 101),(R u57 Z2914 57)⟩,⟨⟨(R Z643 u5 5),Z3959,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1406,(R Z2164 u122 122),(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z908 u50 50),Z4076,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u127 Z1598 127),Z2353⟩,⟨⟨Z379,Z3665,Z379,Z379⟩,(R u21 Z1081 21),Z1814,Z2654⟩,⟨⟨Z528,Z3895,Z528,Z528⟩,(R u121 Z1274 121),(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨⟨Z694,Z3983,Z694,Z694⟩,Z1470,Z2218,(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨⟨Z155,Z3543,Z155,Z155⟩,⟨Z954,Z4103,Z954,Z954⟩,(R (R Z1655 u92 92) u128 128),Z2395⟩,⟨⟨(R u65 Z443 65),Z3745,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),Z1867,(R u114 Z2689 114)⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,(R (R Z1338 u92 92) u122 122),Z2031,(R u57 Z3013 57)⟩,⟨⟨Z757,Z4021,Z757,Z757⟩,Z1517,Z2234,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z792,Z4044,Z792,Z792⟩,Z1545,(R Z2270 u112 112)⟩,⟨⟨Z190,Z3602,Z190,Z190⟩,⟨Z1001,(R Z4129 u120 120),Z1001,Z1001⟩,Z1751,(R u114 Z2580 114)⟩,⟨⟨Z488,Z3786,Z488,Z488⟩,Z1182,Z1905,Z2813⟩,⟨⟨Z604,Z3946,Z604,Z604⟩,Z1393,Z2117,Z3105⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z815,Z4062,Z815,Z815⟩,(R u127 Z1583 127),Z2325⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R u21 Z1050 21),Z4157,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1788,Z2619⟩,⟨⟨Z507,Z3862,Z507,Z507⟩,(R Z1231 u120 120),(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨⟨Z656,Z3965,Z656,Z656⟩,Z1411,(R Z2169 u122 122),Z3193⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3509,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u114 Z924 114),Z4081,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u64 Z1615 64),Z2372⟩,⟨⟨Z404,Z3690,Z404,Z404⟩,Z1102,Z1822,Z2664⟩,⟨⟨Z533,Z3900,Z533,Z533⟩,Z1288,(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨Z710,Z3995,Z710,Z710⟩,(R u85 Z1487 85),Z2222,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z160,Z3559,Z160,Z160⟩,⟨Z968,Z4108,Z968,Z968⟩,Z1659,(R u127 Z2420 127)⟩,⟨⟨Z459,Z3752,Z459,Z459⟩,(R u21 Z1141 21),(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z560,Z3927,Z560,Z560⟩,Z1349,(R (R Z2061 u112 112) u120 120),(R u121 Z3027 121)⟩,⟨⟨Z774,(R Z4025 u112 112),Z774,Z774⟩,Z1523,Z2238,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z796,Z4048,Z796,Z796⟩,Z1551,Z2276⟩,⟨⟨Z265,Z3609,Z265,Z265⟩,⟨Z1013,(R Z4135 u112 112),Z1013,Z1013⟩,(R u114 Z1755 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,Z1193,(R u37 Z1910 37),(R u127 Z2849 127)⟩,⟨⟨(R Z614 u92 92),Z3950,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1398,Z2140,(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4067,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1587,Z2336⟩,⟨⟨Z360,Z3651,Z360,Z360⟩,⟨(R u85 Z1062 85),(R Z4163 u120 120),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1799,Z2639⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,(R u57 Z1245 57),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨(R Z670 u69 69),Z3970,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1415,Z2192,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u114 Z929 114),(R Z4086 u112 112),(R u114 Z929 114),(R u114 Z929 114)⟩,(R u64 Z1626 64),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z417 1),Z3713,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1107 85),Z1839,(R u114 Z2675 114)⟩,⟨⟨Z542,(R Z3909 u112 112),Z542,Z542⟩,Z1310,Z2017,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4006,Z724,Z724⟩,Z1496,Z2226,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z173,Z3568,Z173,Z173⟩,⟨Z972,Z4112,Z972,Z972⟩,(R u37 (R u1 Z1678 1) 37),(R u127 Z2428 127)⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,(R u21 Z1145 21),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z566,(R Z3931 u112 112),Z566,Z566⟩,Z1363,(R u57 Z2067 57),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z779,(R Z4030 u120 120),Z779,Z779⟩,Z1530,Z2242,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z801,Z4053,Z801,Z801⟩,Z1559,(R u37 Z2287 37)⟩,⟨⟨Z290,Z3614,Z290,Z290⟩,⟨(R Z1037 u92 92),(R Z4139 u112 112),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1765,Z2594⟩,⟨⟨Z499,Z3829,Z499,Z499⟩,Z1200,(R u101 Z1932 101),(R Z2855 u120 120)⟩,⟨⟨Z619,Z3955,Z619,Z619⟩,Z1402,Z2152,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z883,Z4072,Z883,Z883⟩,(R u127 Z1592 127),Z2345⟩,⟨⟨Z375,Z3658,Z375,Z375⟩,Z1076,Z1809,Z2646⟩,⟨⟨Z520,Z3874,Z520,Z520⟩,Z1256,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z687,(R Z3977 u120 120),Z687,Z687⟩,(R u21 Z1461 21),Z2203,(R u127 Z3257 127)⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨Z943,Z4097,Z943,Z943⟩,Z1640,Z2382⟩,⟨⟨(R u65 Z434 65),Z3721,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),Z1850,Z2682⟩,⟨⟨Z546,Z3918,Z546,Z546⟩,Z1314,Z2025,Z2999⟩,⟨⟨Z737,Z4017,Z737,Z737⟩,Z1507,Z2230,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z177,Z3574,Z177,Z177⟩,⟨Z982,Z4119,Z982,Z982⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2445 64)⟩,⟨⟨Z473,Z3763,Z473,Z473⟩,(R u85 Z1158 85),(R u101 Z1891 101),(R Z2778 u50 50)⟩,⟨⟨Z588,(R Z3936 u120 120),Z588,Z588⟩,Z1367,(R u57 Z2080 57),(R u121 Z3041 121)⟩,⟨⟨Z783,Z4035,Z783,Z783⟩,Z1537,Z2253,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,Z4040,Z789,Z789⟩,Z1542,Z2264⟩,⟨⟨Z185,Z3596,Z185,Z185⟩,⟨Z992,Z4126,Z992,Z992⟩,(R Z1735 u50 50),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z479,Z3773,Z479,Z479⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R Z2803 u120 120)⟩,⟨⟨Z595,Z3943,Z595,Z595⟩,(R Z1390 u92 92),(R u121 Z2106 121),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,Z4059,Z808,Z808⟩,(R Z1579 u63 63),(R u101 Z2311 101)⟩,⟨⟨(R Z323 u5 5),Z3637,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1044 21),(R Z4154 u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1775,Z2615⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,Z1219,(R u101 Z1937 101),(R u57 Z2916 57)⟩,⟨⟨(R Z644 u5 5),Z3961,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1408,(R Z2166 u122 122),Z3168⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z920,Z4077,Z920,Z920⟩,(R u127 Z1599 127),Z2361⟩,⟨⟨Z400,Z3666,Z400,Z400⟩,(R u21 Z1082 21),Z1817,Z2655⟩,⟨⟨Z530,Z3896,Z530,Z530⟩,(R u121 Z1277 121),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z695,Z3985,Z695,Z695⟩,(R u85 Z1475 85),Z2219,(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨⟨Z157,Z3545,Z157,Z157⟩,⟨Z956,Z4104,Z956,Z956⟩,(R Z1656 u128 128),Z2400⟩,⟨⟨(R u65 Z447 65),Z3746,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1132 21),Z1868,Z2693⟩,⟨⟨Z555,Z3924,Z555,Z555⟩,(R Z1339 u122 122),Z2035,(R u57 Z3014 57)⟩,⟨⟨Z770,Z4022,Z770,Z770⟩,Z1518,Z2235,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z4045,Z793,Z793⟩,Z1546,(R Z2271 u112 112)⟩,⟨⟨Z258,Z3603,Z258,Z258⟩,⟨Z1010,Z4130,Z1010,Z1010⟩,(R u114 Z1752 114),(R u114 Z2583 114)⟩,⟨⟨Z489,Z3789,Z489,Z489⟩,Z1187,(R u37 Z1906 37),(R Z2827 u63 63)⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,Z1395,Z2135,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z817,Z4063,Z817,Z817⟩,Z1584,Z2329⟩,⟨⟨(R Z350 u69 69),Z3644,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u21 Z1057 21),Z4158,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1796,Z2620⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,Z1235,Z1957,(R u57 Z2922 57)⟩,⟨⟨(R Z666 u69 69),Z3966,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1412,Z2170,Z3204⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u114 Z925 114),Z4083,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u64 Z1616 64),Z2373⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,(R u85 Z1103 85),Z1825,Z2665⟩,⟨⟨Z534,Z3902,Z534,Z534⟩,Z1296,(R u101 Z1999 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z718,Z3997,Z718,Z718⟩,(R u85 Z1488 85),Z2223,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z161,Z3560,Z161,Z161⟩,⟨Z969,Z4109,Z969,Z969⟩,(R u37 (R u1 Z1666 1) 37),(R u127 Z2424 127)⟩,⟨⟨Z460,Z3754,Z460,Z460⟩,(R u21 Z1142 21),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z562,Z3928,Z562,Z562⟩,Z1353,(R (R Z2062 u112 112) u120 120),(R u121 Z3028 121)⟩,⟨⟨Z775,Z4027,Z775,Z775⟩,Z1524,Z2239,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z4050,Z797,Z797⟩,Z1553,(R u37 Z2278 37)⟩,⟨⟨(R Z270 u5 5),Z3610,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1014,(R Z4136 u112 112),Z1014,Z1014⟩,(R u114 Z1757 114),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,Z1194,(R u37 Z1911 37),(R u127 Z2850 127)⟩,⟨⟨(R Z615 u92 92),Z3951,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1399,Z2141,(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4068,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u127 Z1588 127),Z2340⟩,⟨⟨Z365,Z3652,Z365,Z365⟩,⟨(R u85 Z1066 85),Z4165,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1800,Z2641⟩,⟨⟨Z516,Z3870,Z516,Z516⟩,(R u57 Z1248 57),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨Z671,Z3971,Z671,Z671⟩,(R u21 Z1449 21),Z2193,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3519,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z930 u81 81),Z4089,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1627,(R Z2378 u112 112)⟩,⟨⟨(R u1 Z420 1),Z3715,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1108 85),Z1842,(R u114 Z2676 114)⟩,⟨⟨Z543,(R Z3914 u120 120),Z543,Z543⟩,Z1311,Z2019,(R u57 Z2952 57)⟩,⟨⟨Z731,(R Z4009 u120 120),Z731,Z731⟩,Z1500,Z2227,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z174,Z3569,Z174,Z174⟩,⟨Z979,Z4114,Z979,Z979⟩,(R u101 (R u65 Z1692 65) 101),(R Z2430 u112 112)⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,Z1154,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z567,Z3933,Z567,Z567⟩,Z1364,(R u57 Z2070 57),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z780,Z4031,Z780,Z780⟩,Z1532,Z2243,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z803,Z4054,Z803,Z803⟩,Z1565,(R u37 Z2290 37)⟩,⟨⟨Z292,Z3616,Z292,Z292⟩,⟨Z1038,Z4148,Z1038,Z1038⟩,Z1770,Z2604⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,Z1201,(R u101 Z1933 101),(R u64 Z2867 64)⟩,⟨⟨Z621,Z3956,Z621,Z621⟩,Z1403,Z2154,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,Z4073,Z894,Z894⟩,(R u127 Z1595 127),Z2346⟩,⟨⟨Z376,Z3660,Z376,Z376⟩,(R u21 Z1077 21),Z1810,Z2647⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,(R u121 Z1265 121),(R u37 Z1973 37),(R u121 Z2937 121)⟩,⟨⟨Z690,Z3978,Z690,Z690⟩,(R u21 Z1462 21),Z2207,(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z944,Z4098,Z944,Z944⟩,Z1646,Z2383⟩,⟨⟨(R u65 Z437 65),Z3722,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1128,Z1861,Z2683⟩,⟨⟨Z547,Z3919,Z547,Z547⟩,Z1322,Z2028,(R u57 Z3001 57)⟩,⟨⟨Z748,Z4018,Z748,Z748⟩,Z1510,Z2231,(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨⟨Z178,Z3577,Z178,Z178⟩,⟨(R Z983 u81 81),(R Z4120 u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1712,(R u64 Z2451 64)⟩,⟨⟨Z474,Z3764,Z474,Z474⟩,(R u85 Z1159 85),(R u101 Z1892 101),(R u114 Z2796 114)⟩,⟨⟨Z589,Z3937,Z589,Z589⟩,Z1381,(R u121 Z2093 121),Z3052⟩,⟨⟨Z784,Z4036,Z784,Z784⟩,Z1538,Z2257,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,(R Z4041 u112 112),Z790,Z790⟩,Z1543,Z2265⟩,⟨⟨Z186,Z3598,Z186,Z186⟩,⟨Z995,Z4127,Z995,Z995⟩,Z1749,(R u114 Z2568 114)⟩,⟨⟨Z480,Z3774,Z480,Z480⟩,(R u85 Z1171 85),(R u101 Z1901 101),Z2806⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,(R Z1391 u92 92),(R u121 Z2109 121),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z809,Z4060,Z809,Z809⟩,Z1580,(R u101 Z2320 101)⟩,⟨⟨(R Z326 u5 5),Z3639,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1046 21),(R Z4155 u120 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1782,Z2616⟩,⟨⟨Z505,Z3859,Z505,Z505⟩,Z1222,(R u101 Z1939 101),(R u57 Z2917 57)⟩,⟨⟨Z647,Z3963,Z647,Z647⟩,Z1409,(R Z2167 u122 122),(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u114 Z922 114),Z4079,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1600,Z2362⟩,⟨⟨Z401,Z3668,Z401,Z401⟩,(R u21 Z1083 21),Z1818,Z2656⟩,⟨⟨Z531,Z3897,Z531,Z531⟩,(R u121 Z1280 121),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z697,Z3987,Z697,Z697⟩,(R u85 Z1478 85),Z2220,(R u127 Z3263 127)⟩⟩,⟨⟨⟨Z158,Z3546,Z158,Z158⟩,⟨Z962,(R Z4105 u112 112),Z962,Z962⟩,(R (R Z1657 u92 92) u128 128),(R Z2406 u63 63)⟩,⟨⟨(R u65 Z450 65),Z3747,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1133 21),Z1869,(R Z2698 u120 120)⟩,⟨⟨Z558,Z3925,Z558,Z558⟩,(R (R Z1340 u92 92) u122 122),Z2044,(R u57 Z3015 57)⟩,⟨⟨Z771,Z4023,Z771,Z771⟩,Z1519,Z2236,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,(R Z4046 u120 120),Z794,Z794⟩,Z1547,(R Z2272 u112 112)⟩,⟨⟨Z261,Z3604,Z261,Z261⟩,⟨Z1011,Z4131,Z1011,Z1011⟩,Z1753,(R u114 Z2586 114)⟩,⟨⟨Z491,Z3791,Z491,Z491⟩,Z1188,(R u37 Z1907 37),(R Z2830 u63 63)⟩,⟨⟨(R Z612 u92 92),Z3948,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1396,Z2138,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z820,Z4065,Z820,Z820⟩,Z1585,Z2330⟩,⟨⟨Z353,Z3645,Z353,Z353⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4159,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1797,Z2627⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,(R u57 Z1239 57),Z1958,(R u57 Z2923 57)⟩,⟨⟨(R Z668 u69 69),Z3967,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1413,Z2188,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3514,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z926,Z4084,Z926,Z926⟩,Z1620,Z2374⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1104 85),Z1828,Z2666⟩,⟨⟨Z538,Z3906,Z538,Z538⟩,Z1305,(R u101 Z2000 101),(R u57 Z2947 57)⟩,⟨⟨Z720,(R Z3999 u112 112),Z720,Z720⟩,(R u85 Z1490 85),Z2224,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z163,Z3563,Z163,Z163⟩,⟨Z970,(R Z4110 u120 120),Z970,Z970⟩,(R u37 (R u1 Z1672 1) 37),(R u127 Z2425 127)⟩,⟨⟨Z462,Z3756,Z462,Z462⟩,(R u21 Z1143 21),(R u37 Z1876 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z564,Z3929,Z564,Z564⟩,Z1355,(R (R Z2063 u112 112) u120 120),(R u121 Z3029 121)⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,Z1527,Z2240,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3436,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z798,Z4051,Z798,Z798⟩,Z1554,(R u37 Z2284 37)⟩,⟨⟨(R Z272 u5 5),Z3612,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1015,(R (R Z4137 u112 112) u120 120),Z1015,Z1015⟩,(R u114 Z1758 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,Z1195,(R u37 Z1912 37),Z2851⟩,⟨⟨(R Z616 u92 92),(R Z3952 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1400,Z2143,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4069,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u127 Z1589 127),Z2341⟩,⟨⟨Z370,Z3653,Z370,Z370⟩,(R u85 Z1068 85),Z1801,Z2642⟩,⟨⟨Z518,Z3871,Z518,Z518⟩,(R u57 Z1251 57),(R u37 Z1970 37),(R u57 Z2929 57)⟩,⟨⟨Z681,(R Z3972 u112 112),Z681,Z681⟩,(R u21 Z1452 21),Z2194,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3521,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z4095 u120 120),Z936,Z936⟩,Z1634,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z423 1),Z3716,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u85 Z1109 85),Z1843,(R u114 Z2677 114)⟩,⟨⟨Z544,Z3915,Z544,Z544⟩,Z1312,Z2022,(R u57 Z2953 57)⟩,⟨⟨Z734,Z4011,Z734,Z734⟩,Z1501,Z2228,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z175,Z3570,Z175,Z175⟩,⟨Z980,(R Z4115 u112 112),Z980,Z980⟩,(R u101 (R u65 Z1698 65) 101),(R u64 Z2438 64)⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,(R u85 Z1156 85),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z586,Z3934,Z586,Z586⟩,Z1365,(R u57 Z2074 57),(R u121 Z3039 121)⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,Z1533,Z2251,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3446,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,Z4055,Z804,Z804⟩,Z1570,(R u37 Z2296 37)⟩,⟨⟨(R Z294 u69 69),Z3619,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1039 u92 92),(R Z4150 u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1771,Z2606⟩,⟨⟨Z501,Z3832,Z501,Z501⟩,Z1206,(R u101 Z1934 101),(R u64 Z2879 64)⟩,⟨⟨Z622,(R Z3957 u120 120),Z622,Z622⟩,Z1404,Z2156,Z3158⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z897,Z4074,Z897,Z897⟩,Z1596,Z2347⟩,⟨⟨Z377,Z3661,Z377,Z377⟩,(R u21 Z1078 21),Z1811,Z2652⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,(R u121 Z1268 121),(R u101 Z1985 101),(R u121 Z2938 121)⟩,⟨⟨Z692,Z3979,Z692,Z692⟩,(R u21 Z1464 21),Z2214,(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨⟨Z149,Z3528,Z149,Z149⟩,⟨Z945,Z4099,Z945,Z945⟩,(R Z1653 u92 92),Z2387⟩,⟨⟨(R u65 Z440 65),Z3724,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,Z1865,(R u114 Z2687 114)⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,(R (R Z1336 u92 92) u122 122),Z2029,(R u57 Z3002 57)⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,Z1511,Z2232,Z3317⟩⟩,⟨⟨⟨Z179,Z3578,Z179,Z179⟩,⟨(R Z985 u81 81),Z4121,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1723,Z2457⟩,⟨⟨Z475,Z3765,Z475,Z475⟩,(R u85 Z1166 85),(R u101 Z1894 101),(R u114 Z2797 114)⟩,⟨⟨Z590,Z3938,Z590,Z590⟩,Z1384,(R u121 Z2096 121),Z3076⟩,⟨⟨Z786,Z4037,Z786,Z786⟩,Z1539,Z2258,Z3375⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
