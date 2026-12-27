import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 9150562459341049888920) (lf 3473689)) (node (lf 14161191059) (lf 16845856923) (lf 1892579) (lf 3244363)) (node (lf 7969714099905612644488) (lf 99135754527527676485877828) (lf 958547) (lf 85772107743256)) (node (lf 10847144907794660253702) (lf 981902380739747986) (lf 8255135803) (lf 10847144907794660253702))) (node (node (lf 1543577607) (lf 11363716796102272647188) (lf 53332555767885) (lf 3326247)) (node (lf 46732801122309) (lf 1564735) (lf 108203214755541699262988326) (lf 3342685)) (node (lf 88521223397525) (lf 1794255) (lf 2023635) (lf 126454307012636)) (node (lf 26940786647049) (lf 48934106488855) (lf 139105000063164) (lf 26940786647049))) (node (node (lf 40134925950983) (lf 12819292339) (lf 69825364418591) (lf 3473717)) (node (lf 47830433718279) (lf 46734412161093) (lf 8121032745) (lf 3539303)) (node (lf 53328528793625) (lf 6375989319) (lf 16712114357) (lf 138550679928886)) (node (lf 3288703013) (lf 53332287348821) (lf 1040509) (lf 3288703013))) (node (node (lf 9961593105864873598982) (lf 16711491737) (lf 9371954918371161194702) (lf 3547567)) (node (lf 118209782145159) (lf 56630687948871) (lf 15906480301) (lf 3187075)) (node (lf 29140078370853) (lf 123709085556937) (lf 17114800375) (lf 138552693194836)) (node (lf 91277957943850287122137102) (lf 136903762043093) (lf 3326211) (lf 91277957943850287122137102)))) (node (node (node (lf 1204357) (lf 12282405043) (lf 8255152219) (lf 3326235)) (node (lf 14161240211) (lf 68723570860085) (lf 15637979301) (lf 3375445)) (node (lf 87421711769747) (lf 114912455614661) (lf 974899) (lf 100065759117336)) (node (lf 127005875314855) (lf 102762089264516544363790356) (lf 16980598971) (lf 127005875314855))) (node (node (lf 4764917767) (lf 12685058197) (lf 51132995575837) (lf 3506473)) (node (lf 117110136316053) (lf 69823216672815) (lf 127008828350631) (lf 3318163)) (node (lf 846764701413228692) (lf 6241787981) (lf 2056371) (lf 1376296)) (node (lf 10920940892388331929608) (lf 103366625961301253300994070) (lf 69827243532351) (lf 10920940892388331929608))) (node (node (lf 40133852274697) (lf 12819292311) (lf 123710025195679) (lf 3408183)) (node (lf 47830836371463) (lf 14295834821) (lf 15638257833) (lf 3342703)) (node (lf 10625756950164884652056) (lf 14027448519) (lf 2007253) (lf 1835104)) (node (lf 7315234853) (lf 53332287348809) (lf 1040481) (lf 7315234853))) (node (node (lf 927837191354310790) (lf 4228358203) (lf 53332690051105) (lf 3342661)) (node (lf 18143619768341) (lf 127008023060679) (lf 7449927759) (lf 3342715)) (node (lf 11611218085) (lf 1728595) (lf 17114783975) (lf 138552827412566)) (node (lf 16040452263) (lf 136903762043081) (lf 3514795) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 6376087579) (lf 3326241)) (node (lf 46731190509587) (lf 11658900734477227884572) (lf 1099005867595432100) (lf 3359063)) (node (lf 120407194820755) (lf 8560262138234951729288) (lf 811059) (lf 123155503644696)) (node (lf 127005338427527) (lf 117112149942421) (lf 2072701) (lf 127005338427527))) (node (node (lf 11208351879) (lf 30239992635415) (lf 53332690034775) (lf 3244331)) (node (lf 6641530511650192507012) (lf 140200551866527) (lf 9076843046387410583718) (lf 3162467)) (node (lf 52231030431759) (lf 7315628109) (lf 8121131093) (lf 116560312827956)) (node (lf 385069) (lf 103367511432038389123694614) (lf 140204578824383) (lf 385069))) (node (node (lf 92918464454791) (lf 12282405017) (lf 140202833862863) (lf 3359035)) (node (lf 87421443301511) (lf 13758931077) (lf 16712016041) (lf 3359091)) (node (lf 123705863954589) (lf 16040714439) (lf 8121147479) (lf 2080894)) (node (lf 11611185293) (lf 48934106505241) (lf 991329) (lf 11611185293))) (node (node (lf 82209907429036952849072140) (lf 8254906427) (lf 123710025179297) (lf 3293511)) (node (lf 10330573015638421454868) (lf 127007486173319) (lf 140203773452463) (lf 3506559)) (node (lf 810742502202318980) (lf 6107619411) (lf 16577781943) (lf 139653412798566)) (node (lf 3288719401) (lf 123709622493337) (lf 3211535) (lf 3288719401)))) (node (node (node (lf 11074117765) (lf 33538661720085) (lf 1126021967331868826) (lf 3309861)) (node (lf 46730922074117) (lf 139100905971869) (lf 56631493189671) (lf 3539287)) (node (lf 981886983952621714) (lf 745551) (lf 2056437) (lf 98966515908636)) (node (lf 1384489) (lf 9002984002601856041108) (lf 139105067180221) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 11437512784544503578646) (lf 69825364451415) (lf 3522863)) (node (lf 47830433718291) (lf 140200551768223) (lf 7047274569) (lf 3359079)) (node (lf 8191210140627843072142) (lf 13758931085) (lf 7852433461) (lf 1490998)) (node (lf 1433773) (lf 9076798002144061571222) (lf 1148555360443547838) (lf 1433773))) (node (node (lf 7379454313395251101828) (lf 16711606425) (lf 140202699612319) (lf 3326269)) (node (lf 118209782145171) (lf 47834058006599) (lf 1941613) (lf 3449251)) (node (lf 123705863938193) (lf 6510223433) (lf 8523800631) (lf 138551887888456)) (node (lf 3288719399) (lf 48933972287513) (lf 3227907) (lf 3288719399))) (node (node (lf 1543675923) (lf 12685107355) (lf 1013431976446263456) (lf 3457353)) (node (lf 10805780631) (lf 1035941177416278150) (lf 139654017433774) (lf 1179664)) (node (lf 30239321546759) (lf 14295916691) (lf 1121531563521933528) (lf 30239321546759)) (node (lf 97318390276241) (lf 123709622395033) (lf 3490067) (lf 97318390276241))))) (node (node (node (node (lf 155653) (lf 3959873587) (lf 9150593986187843141784) (lf 3490073)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 15906660549) (lf 3260747)) (node (lf 17044376608787) (lf 99135754527523827993837576) (lf 958515) (lf 86871619387416)) (node (lf 10847144912193109417990) (lf 1744981) (lf 13946306041455445753914) (lf 10847144912193109417990))) (node (node (lf 2617319431) (lf 11363716799950764670996) (lf 68725987057749) (lf 3375401)) (node (lf 83417800140907063963435012) (lf 34638576148511) (lf 108203214782563847118569510) (lf 3211615)) (node (lf 103914654638235) (lf 14631420108) (lf 2023603) (lf 1294366)) (node (lf 57727112224777) (lf 65427317907527) (lf 1139548161054703804) (lf 57727112224777))) (node (node (lf 22541666164741) (lf 12282388647) (lf 105785658228184424664121374) (lf 3506485)) (node (lf 47832447000599) (lf 46734143692805) (lf 7047028777) (lf 3342701)) (node (lf 18143888220177) (lf 7449731143) (lf 2072821) (lf 1638472)) (node (lf 4094042157) (lf 48934106603593) (lf 8523849825) (lf 4094042157))) (node (node (lf 96216999387271) (lf 100067639099544) (lf 8265145767599913156766) (lf 3178821)) (node (lf 7896026205551489900690) (lf 56630687883271) (lf 138554371571884) (lf 3219847)) (node (lf 29139809902597) (lf 123709085556881) (lf 16712130791) (lf 139652204838996)) (node (lf 16040468655) (lf 123709622509769) (lf 3350935) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 6241869851) (lf 3522845)) (node (lf 7748434236364146507923) (lf 33538661785629) (lf 15906414757) (lf 3391829)) (node (lf 102815008792731) (lf 119310502125765) (lf 1007715) (lf 1245208)) (node (lf 127004935774343) (lf 102762974726248130400632852) (lf 17114816731) (lf 127004935774343))) (node (node (lf 4765048839) (lf 12148056213) (lf 68725718556701) (lf 3522857)) (node (lf 117108525670533) (lf 69823216672799) (lf 131407143297191) (lf 3342687)) (node (lf 846764701413179532) (lf 6241755205) (lf 1859795) (lf 109962437656616)) (node (lf 10920940892388331913224) (lf 103367511432038939215151126) (lf 69826438225983) (lf 10920940892388331913224))) (node (node (lf 40134926016521) (lf 12282290327) (lf 123710025162959) (lf 3473719)) (node (lf 47832447049751) (lf 117111478853765) (lf 136904835915977) (lf 3457393)) (node (lf 10625756950164884652048) (lf 14966989007) (lf 2007221) (lf 1884262)) (node (lf 4094009357) (lf 66526963769431) (lf 1024121) (lf 4094009357))) (node (node (lf 44531361898505) (lf 4094124083) (lf 6510321697) (lf 3162439)) (node (lf 13745439023113) (lf 118210990497927) (lf 7449927727) (lf 3416479)) (node (lf 11342749829) (lf 5839167571) (lf 17114783959) (lf 136354475212896)) (node (lf 16040583343) (lf 136903762043033) (lf 3547567) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 837769598330101906) (lf 16846151899) (lf 3178789)) (node (lf 46732801122323) (lf 139100906021045) (lf 1099008066618687652) (lf 3408215)) (node (lf 120409073901723) (lf 8560262142083443753096) (lf 679987) (lf 138548666662936)) (node (lf 127005875298439) (lf 1098997070630109380) (lf 8389615709) (lf 127005875298439))) (node (node (lf 13355835527) (lf 34638307581975) (lf 53332690001999) (lf 3260715)) (node (lf 7822230218758660702340) (lf 105015642808479) (lf 9076870067985174806694) (lf 3228003)) (node (lf 88521357615255) (lf 14027432133) (lf 8121131061) (lf 117659824472116)) (node (lf 483373) (lf 122610110881991) (lf 140203773386943) (lf 483373))) (node (node (lf 110511187370119) (lf 16711606453) (lf 123710025097375) (lf 3522875)) (node (lf 118208171548823) (lf 14295801989) (lf 15638012073) (lf 3252619)) (node (lf 123705863954585) (lf 16040845519) (lf 8121147447) (lf 116561655005256)) (node (lf 15906218149) (lf 66526426882073) (lf 3162371) (lf 15906218149))) (node (node (lf 6493974569610265067656) (lf 94905178124558541550665754) (lf 123709958062288) (lf 3342663)) (node (lf 10330573011789929414664) (lf 127008023044231) (lf 131407143362735) (lf 3539327)) (node (lf 1368103) (lf 5839151123) (lf 16577650871) (lf 139654620758136)) (node (lf 26941055115281) (lf 136903762026697) (lf 3244303) (lf 26941055115281)))) (node (node (node (lf 13221666949) (lf 11363464594523139899412) (lf 53332555817045) (lf 3326245)) (node (lf 46732801155093) (lf 139100905906333) (lf 61029808136231) (lf 3178845)) (node (lf 1286173) (lf 181425459019852) (lf 2007251) (lf 1277980)) (node (lf 26940786663461) (lf 1098995421161226388) (lf 139105000128748) (lf 26940786663461))) (node (node (lf 1122313) (lf 11437512780695877238806) (lf 52232909938719) (lf 3309875)) (node (lf 17044108140551) (lf 860289795624386718) (lf 7047274537) (lf 3408231)) (node (lf 1318945) (lf 15906480269) (lf 16980582645) (lf 109963377180726)) (node (lf 1532077) (lf 9076770979996205891734) (lf 1148555359906676926) (lf 1532077))) (node (node (lf 7379454317793297612932) (lf 12148088985) (lf 140202699579599) (lf 3277119)) (node (lf 100615985488007) (lf 56630687899719) (lf 1639378441399271468) (lf 3473785)) (node (lf 123705863905425) (lf 5436416017) (lf 7986798679) (lf 117661971955796)) (node (lf 4228259887) (lf 53332287234073) (lf 3252619) (lf 4228259887))) (node (node (lf 82814444134824463330082835) (lf 12819325107) (lf 123709555343520) (lf 3490121)) (node (lf 14563877015) (lf 1646665) (lf 13577299093589848621104) (lf 109960827043856)) (node (lf 56628540153895) (lf 14698602707) (lf 8389615707) (lf 56628540153895)) (node (lf 1466419) (lf 136904298930329) (lf 3178773) (lf 1466419))))) (node (node (node (node (lf 141838207991812) (lf 3691405331) (lf 1794139) (lf 3522841)) (node (lf 14161207443) (lf 1548349) (lf 15906709701) (lf 3293515)) (node (lf 10404368998033204142098) (lf 99135754527527676485877768) (lf 1007735) (lf 92369177608216)) (node (lf 96218610196615) (lf 51132995510293) (lf 17114833147) (lf 96218610196615))) (node (node (lf 4764803079) (lf 12148170917) (lf 53332555767837) (lf 3408169)) (node (lf 117110136283283) (lf 69823216705591) (lf 131407277777095) (lf 3244383)) (node (lf 103914386186389) (lf 1679437) (lf 2056419) (lf 116558836432926)) (node (lf 10920940892388331929636) (lf 52232641372183) (lf 139104597409980) (lf 10920940892388331929636))) (node (node (lf 40133852209157) (lf 12282388631) (lf 123710025195735) (lf 3522869)) (node (lf 47830836371475) (lf 1459208065542299652) (lf 16712016103) (lf 3211631)) (node (lf 53328528777241) (lf 7449862223) (lf 16980549845) (lf 1736788)) (node (lf 4094009381) (lf 66526426882133) (lf 1040505) (lf 4094009381))) (node (node (lf 113810124972175) (lf 136351657033880) (lf 1843297) (lf 3260741)) (node (lf 7896026205551489900678) (lf 12027736546106405347334) (lf 1957999) (lf 3277179)) (node (lf 1315075283132653572) (lf 123709085524113) (lf 16712130775) (lf 123159664394326)) (node (lf 12819226791) (lf 136904298930391) (lf 3416479) (lf 12819226791)))) (node (node (node (lf 9798992004) (lf 12550856883) (lf 6376087635) (lf 3178785)) (node (lf 1220629) (lf 68723570810925) (lf 1099008067021586628) (lf 3490133)) (node (lf 120407194837147) (lf 128107132035271) (lf 1007667) (lf 109961363914776)) (node (lf 100617059360903) (lf 102762974708232082422267924) (lf 17114816699) (lf 100617059360903))) (node (node (lf 10134560903) (lf 9002857884217955877012) (lf 105181121531399715726917660) (lf 3162411)) (node (lf 117110136348821) (lf 11732696719070832476190) (lf 9076870068535266394310) (lf 3490145)) (node (lf 52231030448159) (lf 7315497029) (lf 1728691) (lf 117659019165736)) (node (lf 11342766245) (lf 103367511405016791359471638) (lf 115457101795695841518534718) (lf 11342766245))) (node (node (lf 40134926082057) (lf 9076653868811560468630) (lf 140202833862871) (lf 3506487)) (node (lf 47832446984199) (lf 13490495621) (lf 136904835915945) (lf 3482023)) (node (lf 10625756950164884619280) (lf 16040730831) (lf 16443416757) (lf 2031736)) (node (lf 11879686309) (lf 53332287348761) (lf 8389599329) (lf 11879686309))) (node (node (lf 26940249612297) (lf 8254890043) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 10330320810210796666888) (lf 127007083520135) (lf 13503584176538181550126) (lf 3383707)) (node (lf 12148121765) (lf 6107603027) (lf 17114783927) (lf 138553498501216)) (node (lf 16040452239) (lf 123709622493385) (lf 3383707) (lf 16040452239)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 14967070875) (lf 3195173)) (node (lf 29139004497941) (lf 139100906021021) (lf 1892455) (lf 3473751)) (node (lf 837756402579759250) (lf 647245) (lf 111830139851395718072385586) (lf 139648178307096)) (node (lf 819750800968704134) (lf 972894631594852500) (lf 68727731888189) (lf 819750800968704134))) (node (node (lf 13355901063) (lf 11437260579116744491030) (lf 69825498701911) (lf 3309867)) (node (lf 1237015) (lf 140200551833775) (lf 1908841) (lf 3309923)) (node (lf 7010483411371519295630) (lf 15906513101) (lf 8389566549) (lf 123157382692916)) (node (lf 483375) (lf 9076798002144061571270) (lf 1148555360443678942) (lf 483375))) (node (node (lf 110511187370117) (lf 12282306713) (lf 140202833862815) (lf 3178813)) (node (lf 100615985488019) (lf 954875284611965060) (lf 136904835670185) (lf 3375481)) (node (lf 123705863954577) (lf 16040714383) (lf 8523800679) (lf 117661166649416)) (node (lf 15906349229) (lf 53332287332377) (lf 3187075) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 12819341499) (lf 123709958062240) (lf 3375433)) (node (lf 10330573015638421454856) (lf 1035945575865450695) (lf 140203773255855) (lf 83572547584016)) (node (lf 30239724216359) (lf 14430150867) (lf 2039929) (lf 139654889193596)) (node (lf 3288703017) (lf 136903762026649) (lf 3522833) (lf 3288703017)))) (node (node (node (lf 13221798021) (lf 11363716799950764785700) (lf 68725718605909) (lf 3211559)) (node (lf 46731190509573) (lf 851282596235411612) (lf 108203214782563847118798918) (lf 3244381)) (node (lf 51131384569883) (lf 1695949) (lf 2056439) (lf 116558702215196)) (node (lf 22542605918217) (lf 1098997070629994644) (lf 1139548161054703804) (lf 22542605918217))) (node (node (lf 22541666164743) (lf 11437512784544503480342) (lf 69825364418639) (lf 3375413)) (node (lf 30238650343447) (lf 1144019321196298414) (lf 57731273269289) (lf 3424615)) (node (lf 18144022470681) (lf 5436465223) (lf 2040053) (lf 123157516910646)) (node (lf 1532079) (lf 9076798002144061472918) (lf 1148553160883421374) (lf 1532079))) (node (node (lf 95118293082253) (lf 16711590057) (lf 140202699579551) (lf 3326271)) (node (lf 118208171532423) (lf 47833655336967) (lf 16980484301) (lf 3506553)) (node (lf 725166411895472272) (lf 123709085573321) (lf 7986798647) (lf 123159530176596)) (node (lf 4228243495) (lf 123709622509781) (lf 3260675) (lf 4228243495))) (node (node (lf 10134659219) (lf 12819325083) (lf 1859683) (lf 3162443)) (node (lf 10805780629) (lf 44535120453701) (lf 974965) (lf 116557896908816)) (node (lf 56627600613383) (lf 14430134419) (lf 8523833435) (lf 56627600613383)) (node (lf 3691421747) (lf 136903761928345) (lf 3375385) (lf 3691421747))))) (node (node (node (node (lf 1106053) (lf 11289668611578937106450) (lf 6376104027) (lf 3277083)) (node (lf 12013756563) (lf 33539064504349) (lf 15906709669) (lf 3342667)) (node (lf 10404369013426501156891) (lf 99135754527527676485861384) (lf 974931) (lf 98966247473176)) (node (lf 127005338443943) (lf 102762974726248130400632900) (lf 16980599003) (lf 127005338443943))) (node (node (lf 2617434119) (lf 12685058213) (lf 68725718556749) (lf 3457321)) (node (lf 117108525703317) (lf 34638307647519) (lf 128108608413863) (lf 3277151)) (node (lf 720662262378037388) (lf 5436448837) (lf 2056403) (lf 138549069316126)) (node (lf 10920940888539839889416) (lf 103367511432038939215151174) (lf 2089087) (lf 10920940888539839889416))) (node (node (lf 22541666230281) (lf 12819292327) (lf 140202833862875) (lf 3359031)) (node (lf 47832446984211) (lf 13758963909) (lf 15638257865) (lf 3285391)) (node (lf 53328528744465) (lf 6375989263) (lf 16980549813) (lf 1753174)) (node (lf 3020201997) (lf 48934106603545) (lf 8523817057) (lf 3020201997))) (node (node (lf 113810124955783) (lf 136351522816152) (lf 6510338141) (lf 3293509)) (node (lf 1253401) (lf 127007486189767) (lf 8523735143) (lf 3309947)) (node (lf 1315079681447600132) (lf 941365585509941392) (lf 16712130743) (lf 136353804124246)) (node (lf 11745419407) (lf 123709622509721) (lf 3482023) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 12282388627) (lf 8255168603) (lf 3211553)) (node (lf 46730922074131) (lf 68723570810909) (lf 1099008067021586596) (lf 3539285)) (node (lf 120407060603027) (lf 8560262142083443769540) (lf 811091) (lf 116558433779736)) (node (lf 127005875364007) (lf 102762974726248130400518164) (lf 1144052860663316666) (lf 127005875364007))) (node (node (lf 13355786375) (lf 1499191) (lf 1826911) (lf 3195179)) (node (lf 117110136283269) (lf 140200551866551) (lf 9076870068535266394278) (lf 3514795)) (node (lf 52231030431767) (lf 5167947789) (lf 9224480056518695862450) (lf 1474612)) (node (lf 8560081976655523119240) (lf 103367511432038939215052822) (lf 140204578824415) (lf 8560081976655523119240))) (node (node (lf 79791760533807327459983364) (lf 12282405033) (lf 123710025162911) (lf 3522871)) (node (lf 87421443301523) (lf 14295867589) (lf 16712016073) (lf 3539313)) (node (lf 88521357631641) (lf 14966972615) (lf 2023543) (lf 2064508)) (node (lf 12684992677) (lf 66526426882121) (lf 1024097) (lf 12684992677))) (node (node (lf 82209907429028706310520840) (lf 4228341787) (lf 123710025179345) (lf 3227975)) (node (lf 84628054144109948558278664) (lf 127008023109831) (lf 140203773452495) (lf 3441023)) (node (lf 12148056197) (lf 5704933395) (lf 16577781975) (lf 139653010145376)) (node (lf 26941189333009) (lf 136904298930389) (lf 3178761) (lf 26941189333009)))) (node (node (node (lf 4630814725) (lf 29140480991253) (lf 14698569883) (lf 3227941)) (node (lf 46731190542357) (lf 139100905971885) (lf 61029808365639) (lf 3490135)) (node (lf 981886983818403986) (lf 745549) (lf 2023669) (lf 86871887822876)) (node (lf 1035923583082487942) (lf 1098997070630109332) (lf 8389369917) (lf 1035923583082487942))) (node (node (lf 13356032135) (lf 11437512784544503578662) (lf 53332690001951) (lf 3326251)) (node (lf 17044108140563) (lf 140200551833759) (lf 8121032807) (lf 3342691)) (node (lf 8191075032088930599054) (lf 15906480325) (lf 8389566517) (lf 126455917625396)) (node (lf 163831125229612) (lf 8191327264458147414166) (lf 1148555360443678910) (lf 163831125229612))) (node (node (lf 110512261243017) (lf 16711606441) (lf 140202699612375) (lf 3244349)) (node (lf 118208171532435) (lf 1630279) (lf 1117020816129196200) (lf 3408249)) (node (lf 123705863938201) (lf 1712209) (lf 8523800663) (lf 126457259802696)) (node (lf 1433647) (lf 66526426865737) (lf 3195139) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 12685107379) (lf 123709957996704) (lf 3408201)) (node (lf 10330573015638421438472) (lf 963883583378350214) (lf 131407076245678) (lf 92368640737296)) (node (lf 56628003282983) (lf 14698586323) (lf 13872496543863466164312) (lf 56628003282983)) (node (lf 3288670225) (lf 136904298930377) (lf 3391763) (lf 3288670225)))) (node (node (node (lf 1105927) (lf 11363716799950764785684) (lf 51133398294557) (lf 3227943)) (node (lf 46732801187861) (lf 1135011022429847708) (lf 108203214782563847118798886) (lf 3277149)) (node (lf 85837127663781805736280076) (lf 1794253) (lf 2023651) (lf 123155772080156)) (node (lf 26940786663433) (lf 1761367) (lf 139105000128700) (lf 26940786663433))) (node (node (lf 40133852209159) (lf 93696104730988573316399126) (lf 52232641437727) (lf 3391797)) (node (lf 47830836387863) (lf 1613893) (lf 8121032777) (lf 3457383)) (node (lf 18144022437905) (lf 6376005711) (lf 16712114389) (lf 126456051843126)) (node (lf 12483674284) (lf 1777753) (lf 8523849849) (lf 12483674284))) (node (node (lf 918828891648401540) (lf 16711590041) (lf 140202699514015) (lf 3350935)) (node (lf 118209782210711) (lf 56629748359175) (lf 16980484269) (lf 3539321)) (node (lf 1351717) (lf 123709085573265) (lf 7986667575) (lf 136353669906516)) (node (lf 7449468967) (lf 119311441764553) (lf 3293443) (lf 7449468967))) (node (node (lf 10403094675) (lf 12550824091) (lf 23757373539) (lf 3195211)) (node (lf 14563942553) (lf 40136939708425) (lf 958563) (lf 117657408552976)) (node (lf 56628540137479) (lf 14698569875) (lf 8523833403) (lf 56628540137479)) (node (lf 3959857203) (lf 8265118743802991411352) (lf 3408153) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde16d83c9074d 0xea23bcc36b0755 0x1a441d4c3af0a0e 0xf3407a85fd0bda) (w 0x14642d043af886e 0x26c10f43cd8b4a 0xed2283c1fd0a72 0x1a422d0c56b08b6)) (q (w 0x144411d45a58dda 0x17a435f864d0942 0xea434a86970bce 0x157c16d84bd02f6) (w 0x1dee37686468bcf 0x3c411c877d8bfa 0x8da3bfc09b03fa 0x5940db82a902ea))) (q (q (w 0x17542ed86130c62 0x156400285d30bb2 0x30c1e380f08f03 0x148429385b48f07) (w 0x48403f81148f0b 0x4ac13c81188243 0x16942fe4119824e 0x142428983aa8f0f)) (q (w 0xe7428d83948f13 0xe762938396872b 0x8e23c5c5450b36 0x166a3c6c0cb03fa) (w 0x1e462a2878f8b0a 0x1e4e1b583c30715 0xef23cac56b0771 0xe621dbc3b70a42)))) (q (q (q (w 0x87a1dec0af0596 0x9843944797812a 0x1e3a3cdc74d0f33 0x96c394478f8a76) (w 0x1d0c1f987448f3b 0x16142cf479f8e9a 0x2a605483968f43 0x1e8e054825f0ebd)) (q (w 0x1e9634886ed0d11 0x14562f686d10a29 0x15e2368c53b0af1 0x1b3434a47a78a7e) (w 0x1dec31e47a98d7e 0x1eb6375868a8f57 0x1ebe39484d10e99 0x1ec639482550e71))) (q (q (w 0x1c2a356c6af0d59 0x113c1dc47b38f36 0x1ede3ce870a8f6b 0x1ee63a183f90e91) (w 0x2a22cec5850b39 0xbac1db40a98a9a 0x1ef60fe82208f77 0x86e11185030435)) (q (w 0x88e29d85450ebd 0x1cc23afc79d0e5d 0x1a12398c5470a8a 0x6dc18d86350d52) (w 0x1efe052800c8f3b 0xe261c48501071d 0x18da1c7c2850b3d 0x1b5a31bc1b70bc6))))) (q (q (q (q (w 0xe5a3e0c63f0dd6 0x151c2cf47c386ea 0x15141cb47c58532 0x1f26375863e8f8f) (w 0x1a343e5c6af0c85 0x1f3e1c682210f9b 0x1b42157c2af037d 0x1abc34647d18ac2)) (q (w 0x1f3e29c87ce8d1b 0x1b5a3e9c1570e91 0x54c23a47d58f5a 0x1ae637686b88faf) (w 0x6da3ecc5870831 0x115423c46358c6a 0x43c20c47db82a6 0x14742cf410f86fe))) (q (q (w 0x2bc3df47dd8af2 0x1f7e16483988f7f 0x129c3f0c5630af1 0x11823f1c53d077e) (w 0x4e409a834f082a 0x1186289821e826b 0x16d23f2c3f30af1 0x12c37a47e78b0a)) (q (w 0x18c436985d88deb 0x74c27147e9800a 0x6fa3f5c48d0922 0xe9a14bc293052e) (w 0x19da3f6c557086a 0x123233bc68b0dd6 0x137424747ef89ba 0x1fce0fe82368fe3)))) (q (q (q (w 0x1fd614a829b037d 0x4e409b827d0579 0x17862f185e0857b 0x14ba105c20b0115) (w 0x1abc34b45e3841a 0xb123fcc64d0fef 0x19f43fdc5d50cc6 0x57c24847fd8636)) (q (w 0x20062c3852e8fff 0x14e4212809f0715 0x201629e85789007 0x201e1b5855f074d) (w 0x16d2404c36b0715 0x14642bc480b8766 0x20362de85b70766 0x203e29f83e10af1))) (q (q (w 0x6fa3c6c55f0f19 0x1fe411d48118b1a 0x30c0fe83a91027 0xebe05f83ae902b) (w 0x1d4233dc6af0cf5 0x17ac30245c38b86 0x1c6604b87188c0b 0x17662ed85d90009)) (q (w 0x18aa2edc53d0919 0x17ac327462b8bd6 0x61e0c381be8c9f 0x1341ac84c30609) (w 0x206604d87bc902f 0x6da2f5c5eb0c89 0x18c40db46458fd2 0x1cac0c4873a8c63)))))) (q (q (q (q (q (w 0x1a06340831a8fd3 0x15e2365c6cd0d95 0x202e29d85851016 0x1164086c10d0831) (w 0x1384247481b8b16 0x16340d68323037e 0x91c2da81950b16 0x15e440683b303ca)) (q (w 0x1dd40d6c53d006e 0x12a425584a70ac6 0x1bac2ff458d85de 0x202c3a8463f8c7e) (w 0x12ac25385630b1a 0x14e404d82208b1b 0x19e636686789017 0x26c38c481d8c02))) (q (q (w 0x21e04382128e33 0x163240fc6770719 0x1bda2c6c5cf0b92 0x123a37bc04d0092) (w 0xafc1c6482189be 0x2f411e48238922 0x51438d48258ab2 0x20a63d685fe904f)) (q (w 0x17562ea85d30009 0xe2a412c2ab1049 0x18f22f2c5e50d16 0x1b34313468b8b4a) (w 0x174a415c6010c4f 0xeb22e9c0050ff6 0x30c0fe87fb9026 0x20a4078482d8abe)))) (q (q (q (w 0x173c3a7482f8716 0xebe0a083ae9063 0x1fb2419c5850b6d 0x142411a47ed86d6) (w 0x8f61508235847a 0x8d415088330ea1 0xeb434b85e90c9a 0x1d1c1b580c30abe)) (q (w 0x91c41945e982e6 0x17242f487510e72 0x158c16b858d1062 0x163638587e30956) (w 0xbda2f4c5c90ea1 0x1f9c2f4469787e6 0xe7c41ac2f7069e 0x20dc17d879e906f))) (q (q (w 0x163425580370aea 0x14ec25385630af2 0x16362c68744906f 0x20dc2c683e10e8d) (w 0x14ec25385630af2 0x20de0fe823a8b1b 0x124240ac55f1029 0xf843e1483985a6)) (q (w 0x17b4323823a9077 0x17602e80768bdb 0x13f430187cb043d 0x191e40e80f480ef) (w 0x14ba3e5c2c90725 0x22a107c379041e 0x624394408b8212 0x1634418483d8e72))))) (q (q (q (q (w 0x15e440786968b1b 0x97c39746978a7e 0x163241fc58d101f 0x1bb4311484184b2) (w 0x158c1f585789087 0x158c41a858d094e 0x15e241ac4ab006e 0x158c41a884587fa)) (q (w 0x1fea41ac58d094e 0x32c39347fb8abe 0xdac1a787fb0272 0x1d8417b81e703ca) (w 0x3fc07d81950ed2 0x9841f583f507fa 0x20d43a081fd0af2 0xdc16b856302e6))) (q (q (w 0x20fc2c687e3094e 0xbda393c53d1082 0xdd41dc474187fa 0xa0413f852e8ed3) (w 0x8fc3fc83ac8503 0x9840ca47e38abe 0x20d62c680370ff3 0x15e241fc3f50f4d)) (q (w 0x16f428c834f0e82 0x170c3a0c80d0b6e 0x1c9c420883503ca 0x129c01b85630b1a) (w 0xfec402458d8956 0x9643fc45c38ede 0xdc2e1874103ca 0xbdc1fb87488b87)))) (q (q (q (w 0x16f428c834f0af2 0x6540f2880d0b6e 0xdac41641e5806e 0x1d1c3a2872f0e72) (w 0xb5c3a483ef0e16 0x5cc28c8579077e 0x1d063d5821e8e4f 0xd3c17b83f71009)) (q (w 0x79412e87270b6a 0x12ac2b184a70b1a 0xf1c40a47f9806e 0x1cf43b287350eba) (w 0xd3c34b87f90e22 0x5cc39385b5085e 0x79412e803705ae 0x158c25384ab0b1a))) (q (q (w 0x79417781ac83cb 0x12ac25484a70ac6 0xc2c27085da835b 0xd3c2bc832305ee) (w 0x16f428c858b1022 0x63c123880d0b6e 0x129c01b8563035a 0x170c3a884ab0952)) (q (w 0x158c25384ab0b1a 0x79619b848e835b 0x1f8a253c3750731 0x16b2254c2ab0196) (w 0x1272255c49d0a16 0xe2a2e1c3ad0a1e 0x120425846978856 0xed2388c563098a))))))) (q (q (q (q (q (q (w 0x11141da47278896 0x210c348473586f6 0x1de43d2838a8d23 0x13402386fa8e7b) (w 0x1f8e05f87248df7 0xeb23fcc4550b71 0x3ba406c4a30f52 0x13e2077c305103a)) (q (w 0x143c250481586a2 0x20b624084ae903b 0xf0c3c987a50759 0x1e4e1b5855b05b6) (w 0x192c2d6850d047d 0x1afc36c86cd0dde 0xd8423d423f8d7a 0x1af636686be8a1b))) (q (q (w 0x11d235fc44f08f1 0x12241cc46cd888a 0x1b661ab847a8913 0x1bbe0b982d70961) (w 0x1b523d2c81d0759 0xf743b4481d8b4a 0x1f563ea838a8ed3 0xc1a41ac5690961)) (q (w 0xcd423d484186b6 0x17862f080049087 0x1d3a157c2b5055d 0x11343ca42b58b96) (w 0x21262e28750908f 0xc0a425c1f70df1 0x17143a6481f903e 0x139c16d880c909b)))) (q (q (q (w 0x2c071480d8aae 0xf0c3bc40e381ca 0x14e404f869681cb 0x1cf61b5873c909f) (w 0x16e2428c4850b35 0x214e40881bf0562 0x21562e585c50ee9 0x16ee2dd851d0b79)) (q (w 0x1ef2043c27f010d 0x14e440c427f8a66 0x1ef62a187f08b7b 0x1fb23f8c5431041) (w 0x152441c47ed8782 0x1dde2ad87769033 0x1a5a40bc3db102d 0x156411f46978a6a))) (q (q (w 0x12ae2aa84aa847f 0x12406c4b91019 0x175c00245df8bbe 0x162ee80048baf) (w 0x1ea2eec5f700f5 0x18b40db407b8bf2 0x17e631781b68bef 0x7820dbc633036d)) (q (w 0x18ec10341e18c72 0x18b63288272840f 0xc6a139c65304e5 0x19fc18d462f8cfa) (w 0x18e6341831a8c67 0xc6a31dc6850635 0x1acc23f431b8d0e 0x194e35b847e8ca3))))) (q (q (q (q (w 0x11fa33ec6b508fd 0x1b942c1447f8d62 0x1a0e37485828cff 0x18b22c1c6e70b05) (w 0x1bac2ee462d8dda 0x180e35786028bbb 0x182a03dc6af00f5 0x19842fa460b8cc2)) (q (w 0x78633081e08beb 0x19aa139c66104e5 0x1b842fb46618dc2 0x18be370862e8bef) (w 0x185223fc6e108fd 0x1b8c2eb46158dc6 0x17e637185f88baf 0x185a319c6e30c65))) (q (q (w 0x1b4c30f46178da6 0x19ae369866e8c3f 0x1992328c6d30ca1 0x1b1c00246658d8e) (w 0x6de36381b6800b 0x199a31cc6c70c71 0x1aa433846678d52 0x177e35485de8cdf)) (q (w 0x197231dc6a90c75 0x197c30d465d8cbe 0x182632f86088c37 0x1962310c65f0c41) (w 0x197c30846598cbe 0x8040ff86448c23 0x86c10f81630cbf 0x1a162b884b08ce3)))) (q (q (q (w 0xc8a343c64f0471 0x167a354c44708a2 0x1f0410f46af83aa 0xf141e787528d63) (w 0x16e40f582ba8d67 0x176235ac5850fce 0xeac1d4837305ba 0x15441e287788d6f)) (q (w 0x1b4e1ac83068d8f 0x25c07b88290711 0x5f432246e1884a 0x16142dc417d82ee) (w 0x1b8e30286ce8c8b 0x3c2372c2050471 0x8e205bc08f016e 0x16242cf46e78a26))) (q (q (w 0x1bae0bd84a08dd3 0x8ea371c6e309f5 0x13407a46ed82f2 0x1eee06e87ba8f83) (w 0x9a415681b70cb5 0xef62a683bc836f 0x2086116820904c9 0x20a610182a5046d)) (q (w 0x1d4241cc2b70c89 0x3da42bc72308ba 0x1b7a42cc0430132 0x11742dc485b8c0a) (w 0x1ce42c282b70ad6 0x11763a787230ea2 0x167a42ec2a1046d 0x217e2a3822d0a52)))))) (q (q (q (q (q (w 0x32430c04d0609 0x189c0d44863803a 0x3dc41581aa90cb 0x21a605a83b690cf) (w 0x69a2e6c5cd0e9d 0xdb41c3486b82e6 0x21b60bd81a686db 0x2f407a877d1049)) (q (w 0x209632786c08efb 0x20ae0d4882b01e9 0xef2375c55d0dd5 0x7a40ca43bd86ea) (w 0xe62437c4b1095a 0x7ac27b4871814a 0x21d62b0857890e7 0xed234bc0970d2d))) (q (q (w 0x6b4257487788ae 0x15842d381ad895a 0x21ee1a882f890f3 0x21f6229835d08f1) (w 0x20ca1ccc53f0731 0x10bc1d3487f8ada 0xf9c06987b49103 0xee41a782f881a7)) (q (w 0x1ed606586c6869f 0x220e28b851f0921 0x1636256858d095d 0x221626284810bb5) (w 0x1c421ddc3750775 0xd4c27b48878326 0x1314240858c9113 0x3042f0458d8ac6)))) (q (q (q (w 0xc6c35b888b8172 0x1ea425046b78d02 0x22361ba83928f53 0x1912447c5570e79) (w 0xfb43e548918ac2 0x1f0e1ee87c28f97 0x170e2d286b90b85 0x11ca406c36b1019)) (q (w 0x10341c5489386ba 0x30c1d6440d880e 0x14f4240852e912b 0xe4c00d8396912f) (w 0x15e244dc53f1133 0x514370489d899e 0x14ec1fe889c8dc3 0x1f363e6821e913f))) (q (q (w 0x22862dd81ed0271 0x167a054c3f10151 0xb2c1ca48a38a86 0xb9c25640ab8156) (w 0x11d2165c56909de 0x27c10f42e7889e 0x229e0e98170914b 0x16ea454c5170b3d)) (q (w 0x16143e248ab88aa 0x1a1e3438698915b 0x11e2457c4df0b39 0xf841dc48b186be) (w 0x14ec2cf48b38aca 0x22de327878c916b 0x22e629d83ef072d 0x15e23f0c4c50fc1))))) (q (q (q (q (w 0x55423c48bb898a 0xed401a83b8917b 0x15941ba83e1117f 0x14ec2b285789183) (w 0x158c29e88ba9187 0x231e0a88474918b 0xe5429084850af1 0x16e23c5c8b90f16)) (q (w 0x158445cc5b510e6 0x105620a84749193 0xe5a3efc5490fbd 0x20d2053c545014e) (w 0x20d617684810316 0x232e28e8527117d 0x1eea421c8430799 0x7f410f47bb889e))) (q (q (w 0x233e0468100919b 0x234629883c50aed 0x1f62469c4810921 0x162c20c48d5888a) (w 0xd342dd48d7888e 0x149c2cd48d98696 0xccc19a88db8726 0x115445e48dd8a8a)) (q (w 0x237e1bd88be917b 0x225a470c15b06cd 0xbe41da48978ac6 0x2236164888c91c7) (w 0x1232472c37b0771 0x146c2958491114e 0x15ce2b9824c91cf 0x932474c5450725)))) (q (q (q (w 0x1eca475c56d056e 0x8ea476c7390186 0xb843f648ef8f12 0x178e2b885e28fdb) (w 0x1cba3d3c3ef0f4d 0x25c04d871b0f8a 0x23ce00e817091e3 0x8e247ac2990e35)) (q (w 0x178247bc50309fa 0x235247cc0930142 0x9f408b48d586f6 0x149c29087f8822f) (w 0x23ee1b0832284fb 0xabc43f435d86ba 0x23f6299857690ff 0x166c0ea8275037d))) (q (q (w 0x197c10f48ff8b3e 0x22362a4888c8cbf 0x21de2b5837b10ed 0x59208bc117026d) (w 0x177c30b80cd0dda 0x13da09bc6350c62 0xeb2480c1ed06aa 0x193c2d2823b0056)) (q (w 0x240e06686df0daa 0x392482c33d05c9 0x1e34065864d0fee 0x216c2bb40e58abe) (w 0xf7c1de485b81e2 0x241e21783aa877b 0x1912416c18f1059 0x127a484c56b089a)))))))) (q (q (q (q (q (q (q (w 0x1f5a485c64b0d7a 0x5b43f847d788aa 0xdd41ef87de921b 0x244619b82d4921f) (w 0x3da404c4231011 0xd4417b49138286 0xe6a48bc4af122b 0x15e248cc2c90a92)) (q (w 0x15c080491b87ee 0xd2e1a5847a80af 0x247603182b30271 0xb52416c5711059) (w 0xf741cb401d803a 0x20ea48fc3750a8a 0xdd4459483b8a7e 0x1eee1f187ba9167))) (q (q (w 0x23421efc3df1119 0x15243e5488d8aa2 0x1b861ea86e08f97 0x203244ac55f1129) (w 0x156c2e1480d8786 0x23462af89028b87 0xc6a477c55f11dd 0x1c3220dc41b0842)) (q (w 0x23f237ac6fb0dea 0x1452358c5330d62 0x161c3e246fb8ca6 0x1dec2d288ee9207) (w 0xdcc05c83ac91df 0xdce2ad82db07a2 0x1de241cc56d1071 0x1e4a490c0f10f0e)))) (q (q (q (w 0x9ac11b47938186 0xb6c24e426b84d2 0x16142b6852e9247 0x18cc3518442924b) (w 0x156c16d83ac924f 0xe6c18583969253 0x10741c343978f7e 0x17842e9892b8636)) (q (w 0x31c102823a925b 0x24c60ef84ec925f 0x28e2ea85fb0145 0x22322fdc1c102cd) (w 0x24ce363881d903a 0x28a1a5c34b08e9 0x24d606180c7019a 0x24de05f843b0755))) (q (q (w 0x1e7249cc67305c9 0x166a49dc439087a 0x133c461493d89be 0x24fe16f84a09187) (w 0x12040c484c9095d 0x17be2ea85ee8313 0x25060b285df0c31 0x1dc62b085630ee1)) (q (w 0x250e2af80c31241 0x127a4a2c5e10635 0x193c35c823b0a22 0x15da4a3c6df0daa) (w 0x25438e45538aa6 0x1de24a5c09b1293 0x23e4329494d878e 0xa724a7c2db05ba))))) (q (q (q (q (w 0x12c24a8c1b9037a 0x62e2b7818b05e6 0x1a024a9c0790145 0x1d6a218c4330862) (w 0xf5e359875507ae 0x8e2359c2c11289 0x25560fe855f0186 0x62200ec01d091d)) (q (w 0x19ac17241898ae2 0x1944340466b8d02 0x255e0bd87f28ca3 0x3ca4acc09b01e5) (w 0xdd4471495b8c0a 0x248a4aec5651182 0x5ec0d4495f8a22 0x23be06188ee92c3))) (q (q (w 0x225249cc5e11271 0x12324b1c23b0a26 0x2252479c48f11e6 0x1b7c32780c30dce) (w 0xbda373c6d50b4a 0x22624b2c3e507ee 0x238a4b3c54506ea 0x17bc0274969917e)) (q (w 0xb8c06687a4809f 0xe2c05a88ce8bdf 0x24a2363c36b0d8e 0x30c40647a58b4a) (w 0x5f4250480d82f6 0x18c40bc85d8919f 0x94011896292d7 0x9bc08340238186)))) (q (q (q (w 0x6042fc861c820f 0x142e285849e8bf3 0x258e01e80c101e5 0x944b6c02b0351) (w 0xa44a9496f85ca 0xdac2a88933074e 0x223436a85a5078a 0x25c622a883892a7)) (q (w 0xeb24b9c5d3070d 0x25d644585e105c6 0xc6c162840706d9 0x79c0cb436d8cd2) (w 0x23ac15b81390062 0xb14495403182a2 0x102428a41978cd2 0xc622a803083cf))) (q (q (w 0x18e631c869f0859 0x222c20686a10859 0x1b542d283ad074e 0xdac1c5838d0656) (w 0x1f9a495c6d70f5a 0xc6421649778ad2 0xeb401e896c92f3 0x110a4b6c88b0bc2)) (q (w 0x21ac47546a78d4e 0x20843a8820902be 0x1d42435c7390e46 0x25c43a8497b915a) (w 0x25f63a487390e46 0x69c0d581d90305 0x26061b2847692ff 0x24ac34d83410c5d)))))) (q (q (q (q (q (w 0xe34195840d085a 0x1b5c3d6836b0716 0x10f421f897c9257 0x261601581a69307) (w 0xf6060803d075a 0x20862a388f51041 0x69c0b988eb1091 0xb6c2e98011002e)) (q (w 0x2e405a86df0c56 0x16942a883a70182 0xe2c1c6832b0daa 0x1eb41b583c50a62) (w 0x30c39c888d0dae 0x261e49980bf0e46 0x14540b381b3040d 0x187430c840912fe))) (q (q (w 0x194c02682d90d6e 0x222c2e985d70bbe 0xe9c06080b90186 0x12c2103c32b0b4a) (w 0x69c26386b782e6 0xb0c00880170e86 0x1d2c2b88481040e 0x16941b583a705ae)) (q (w 0x261a103c0c30e72 0x81c06187390412 0x1eb41b5838b071a 0x1b7c31589330dae) (w 0xf1410a888d0daa 0x23aa103c5310aa2 0x171443544c78412 0x1b7c315857511ea)))) (q (q (q (w 0x152c4468933016a 0x1d24018875090d7 0xe1c193846d0b7e 0xb6c170892d084e) (w 0x1b5c3d68531092a 0xf141d386dd0d5a 0x1b542d2836b0aa2 0x6a40d8818288db)) (q (w 0x60e4bf85fb02ce 0x21ac104846d0e9d 0x2d439c87230e36 0x177c30c81831266) (w 0x1b7c31585d70c3a 0x3a40758215111a 0x81c04680970132 0x30405c80c301ce))) (q (q (w 0x25fa074c933017e 0xcfc18d42078c42 0x2e444585d310c2 0x260c317446d874a) (w 0x11a42c8842d0d36 0xc42df87508d5b 0x1d2438d874f0412 0x125423487390e46)) (q (w 0x1be2356c0b50d5a 0x1d243a1886b9302 0x30c21786ad0286 0x11a409d82c3017e) (w 0x258c195846d10b2 0x1b7433d838d081a 0x14c41c586df0c0a 0x1b5c3d6836b078a))))) (q (q (q (q (w 0x1d42356c0e9111a 0x131e39c8723098e 0x25fc30e8633087a 0x2fc06180b50d5a) (w 0x18ac00b81a702e6 0xe2c195846d0022 0x103436f860512c6 0xe3436e867b01d2)) (q (w 0x223436b87ad06d6 0x1ff2356c531078a 0x3cc1a0804d0086 0x103419586ad075a) (w 0x1544298838b071a 0x1b7c30283c506d6 0x1b542d286d70f5a 0x131a356c0e9111a))) (q (q (w 0xd1421e84a302e6 0x1ae436b87ad06da 0x1b542f080bf016a 0x18640c185310aa2) (w 0x23c2eb861d0bbe 0x18ac06180c10132 0xe1418182150dbe 0xf1444686dd0cf6)) (q (w 0x17a263c3a501d6 0x42c00681bf123a 0x4a400c81d10212 0x54414c812b1042) (w 0x1c8c3a4871b0e9e 0x109c21080198e72 0x39c2ba84c7064a 0x25c04680e9085e)))) (q (q (q (w 0x30c35680bf016a 0x1d44104803080bf 0x1ce439187490e36 0x2d423684310872) (w 0x60c24a85d9017e 0x175c30e85df0c32 0xc610a80c30182 0x15d422185bf0031)) (q (w 0x2d4046842f01ce 0x3042eb86a3017e 0x20e43a841098186 0x10d42e687390e46) (w 0xc5418b83250212 0x14c402f83870062 0x1b7c31583c506d6 0x1b7433d86d70f5a))) (q (q (w 0x25c074842f111a 0x2fc061808f0132 0xf2018c6ad01d6 0x186c4b685e10bf6) (w 0x17e0b7800c807b 0x1d3c06a80db1042 0xc9421380198032 0x15d439c87230636)) (q (w 0x25c046842f01ce 0x18ac04c808f007a 0xeb41a082150dbe 0x154436a85a50062) (w 0x1ab4074840706d6 0xd0420d83c5111a 0xc401e80e9075a 0x16943568099011e))))))) (q (q (q (q (q (q (w 0x223436f862b0daa 0x15441b583c5042a 0x36e117826481ab 0x356073857501aa) (w 0x3ae38d897b0e9d 0x3aa084c5830a29 0xf404b831b084e 0x1b542d28099011e)) (q (w 0x85444686df0c56 0x11042a8836b078a 0xeb41a0840701aa 0x1694356803101d2) (w 0xdac1e2888d0daa 0x16fc00c40d58aa2 0x15d421c831b064a 0x6639c8723085e))) (q (q (w 0x177c30e86190305 0x13416d82dd0bae 0x64221831706da 0xd0404b808d01ce) (w 0xf435580e9075a 0x1ab404c808f0062 0x1b7c31586d50b4a 0x1b5c3d68551042a)) (q (w 0xf14298836b111a 0x66073857501b6 0x5ec4b085fb034d 0x36e2ef89390c32) (w 0x21aa00cc5d10031 0x181407a813b027e 0xe1c16087430dbe 0xdac44686d70f5a)))) (q (q (q (w 0x2602085c3c50a62 0x42c02386f902b2 0x1d2418d82c10e86 0x1b7c315803d0e36) (w 0x1b5c3d68387042a 0x16941e289370a62 0xdac2a8888d0daa 0x10bc06a8019086e)) (q (w 0x1ab40478099012e 0xf1401883ad0682 0x154444686d50b4a 0x6a200cc0e906d6) (w 0x174a018c1a70bf6 0x1ff201ec01105fe 0x3cc1a0801105fe 0xcac4a6840d075a))) (q (q (w 0x3561b5838b071a 0x39c13380190e51 0x94439c40198aea 0x1c4a085c0c701d3) (w 0x1c1c38a8701115a 0x1c244b887028253 0x1d443eb87228257 0x31c0c142658f72)) (q (w 0xc6c30d86210bc2 0x42e08585d28307 0x186428a82310061 0x31c2f085df0ca6) (w 0xdac20482510e72 0xbfc16d81830e5e 0xcac397810b05b2 0x32c074410b8052))))) (q (q (q (q (w 0x60e397874904ca 0x69c24c82070ca5 0x1454337867c840f 0xa6618c840905ca) (w 0x14c408582c30305 0xe9c36f862b1266 0xf1444686d50b4a 0x42e2e2836b0aa2)) (q (w 0x5ec2e98017034d 0x25120c1c03d05b6 0xad2192c2c305b2 0x42c1c644218b22) (w 0x14c436b87ad0716 0x1c2c1b583c5111a 0x5dc3ce410b8032 0x9b428a446d85c2))) (q (q (w 0x171c075872e898f 0xe2c08584250846 0x14c444686d70f5a 0x1c2a085c3c506d6) (w 0x64c25840e981d2 0x107c21489448b07 0xb6447a85bf813a 0x1d242a382650f42)) (q (w 0xc1c3dc45c78ea2 0x1d2423b847506ae 0x1d3c2158953001e 0x1c8c0a984550b8e) (w 0x1c2c3a880e90f6a 0x19ec03c83850e92 0x16941d380290dba 0x15441e2888d0daa)))) (q (q (q (w 0x1b1a2e3c93306d6 0xe1c01d82ff0f72 0xe9c29886d70f5a 0x15441e286d50b4a) (w 0xb0418d45cd86d6 0x7be0f786308c43 0x19be0b081c30435 0xc944a7857d0a29)) (q (w 0x15f6049836b0582 0x25fa356c94f0a29 0x13a363c2ff05b6 0x72c0d5807180e2) (w 0x58410e81cb8386 0xaa4152863100c2 0xc54193893912ae 0x23e4334857d058a))) (q (q (w 0x24c05085d90be6 0x5843c0457d83fa 0x107c148466983fa 0x3a6074872e883f) (w 0x18c4236861f12fd 0x70c0d2446d834e 0x13ea381c2330522 0x77e0f881a903be)) (q (w 0x145426d81ff0c6a 0xbf433e8409083a 0xf42e982db064a 0xdac2a8853102c2) (w 0x1b2c36f862b0daa 0x177c195888d0db6 0x174a01ec5e10d86 0x175c30e803d0d8e)))))) (q (q (q (q (q (w 0xe3419586df0c56 0x14c436b87ad0716 0x1b542d283a70052 0xdac2a883c5111a) (w 0x25f43a7403d9266 0x31410f85970c6b 0x195420f47098402 0x19bc0ec85f708da)) (q (w 0x69c0d581ff0b2e 0x58c00882210436 0x1c24014832b007a 0x154436a85a5074e) (w 0x1b5c3d6838b071a 0x18ac2f5836b078a 0x14c4499888d0dbe 0x199416c82c4807b))) (q (q (w 0x10b434d869f0c5e 0xb6c32841d98656 0xb8423f441f85b2 0x107c16287fd0cc6) (w 0xcac0ec85950a2a 0x107c31d810888db 0xf4085410985b2 0x68427d403d8b8a)) (q (w 0xca40da830709da 0x102421686830662 0xb6c4a785150b26 0x1a8404f836b05b2) (w 0x68610b83850d92 0x65c28a82e10cf9 0x65e1b584270b26 0x20ca0dac56d0499)))) (q (q (q (w 0x1ce42b685b91112 0xa843a882e18b0a 0x13ec027806b03c2 0x18ac0eb81f10352) (w 0x21fc27a832280d7 0x166c0dc873909ba 0x75e2a1858505c2 0x1ac15082730c61)) (q (w 0x125c24c85d903ae 0x102c14c8515092a 0x166c26c84050812 0x13ea035c5430b0a) (w 0x1d220cdc19b0936 0xabc0eb8645088e 0xc5449c849503af 0x7542b6806b085a))) (q (q (w 0x16142cf859b0e72 0x65c3a882b50a86 0x58410b82190342 0xf141b585510a62) (w 0x1eb436a86df013e 0x1b2c36e867b0dae 0x24c2ef888d0db6 0x1ae47c86a10142)) (q (w 0x65e0fa81f10c61 0x786213841d0d01 0x6d2139c4c70439 0x5cc39c81d5055e) (w 0x16140d2859f0b36 0x1d4415a81970a86 0x7be0f981ee836b 0x17640fd81ff0369))))) (q (q (q (q (w 0x18ac03580930142 0x1e820dac88d0dbe 0xa1415a81f38a86 0x1ac3a881b5043a) (w 0x223436f85eb0a62 0x18c2035c029016a 0x15ec2c084db03be 0x253c16086810a2a)) (q (w 0xdac16c82ff05fa 0x1ce20dac21702c2 0x150c2c2893d10fe 0x1ce42b681d6842f) (w 0x127c23e849309be 0x66c2a1821709ca 0xcb449c8495056a 0x174c3a88315064e))) (q (q (w 0x1b7c315815f036a 0x176436d86cb0d72 0x23e436180a10126 0x1ac1c382bf0052) (w 0x154436a85a5074e 0x223436b87ad1266 0x66e1e2853106d6 0x13c0ff820704e5)) (q (w 0x139427d81f7032e 0xc9c19682b5042e 0x66c36385d30ea2 0x1b2c36f85eb0c56) (w 0x175c30e85d90db6 0xe1c04980a10052 0x1b542d283a700d6 0x1b5c3d689330aa2)))) (q (q (q (w 0xf14298836b111a 0x1ae2e6870a8053 0xf42e280190051 0xf62e3872e8053) (w 0xa4074c01901d1 0x66e18a89788053 0x79a0ebc0710351 0xe3419583250cfa)) (q (w 0xdac0fe83c50716 0x79e16d85310aa2 0x81e3f9819d060d 0xe2c1c6832b0ba5) (w 0xc540cd8972842f 0xa66136868284e7 0x87435682e18812 0x17ac1e281e10342))) (q (q (w 0x1b2c36e867b0dbe 0x223436a81fd0db6 0xb64298855106d6 0x70c13686308343) (w 0x6ac10e851502ea 0xbfc0da867d034e 0xb6c0f381a1070e 0x1b7c2f5862b078a)) (q (w 0x1b6c36586d70f5a 0xdac44686d503fa 0x177c2ec85310aa2 0x1c2a0d0c5e10d86) (w 0x32c0dac74904ca 0x6406380cd0342 0x2840b1827e8343 0xca4138820684cb))))))))) (q (q (q (q (q (q (q (q (w 0xe14204842d0d06 0x6a2103c09f0d42 0x4dc0ba87f303b6 0xbfc160831b0b02) (w 0xdac0b08207070e 0x6aa0edc2d903fa 0xa441c381c305fe 0x76c10e826d05c2)) (q (w 0x76e04f81fd06d6 0x7842bd8621070d 0x7f44a7851503b6 0x76e16c865706d6) (w 0x7862f086a104e5 0x1b7c2f582650341 0xbf427d41a1911a 0x72427685bf070e))) (q (q (w 0x14c40b385fb0362 0x1b5c3d683c506d6 0x1b2444686db0d96 0x177c16c86190bc2) (w 0x81e16d80cd018e 0x6ac17f85bf070d 0x14542c0831a84e7 0x18c41c382030582)) (q (w 0x17842ec81f10b7e 0x9cc16d85df0cfa 0x42c4a982d9040e 0x16941d385c50342) (w 0x1b7c31586d70f5a 0x223436a80c7019a 0xf1400c80291266 0x7d4298855106d6)))) (q (q (q (w 0x18ac298820704e6 0x254c36b87ad0dbe 0x3342e281a10216 0xb6449980c70032) (w 0x223436a85a5074e 0xdac2a883c50052 0xd0c26d84fa83e3 0x5ec49c8905062a)) (q (w 0x1b0c3398167034a 0x31c2ef86190bc2 0x4ec0354207819a 0xe1c2e9832703ae) (w 0x36c03085bf02f6 0x18ac06585311272 0x1b5c3d686df0bea 0x223436a85a5074e))) (q (q (w 0x254c1b58551078a 0x33406385d90be6 0xd0c27d406b9266 0x7240e3806b067a) (w 0x16941d382070362 0x18ac36d86cb06d6 0x24cc44686d50dbe 0x1452035c551078a)) (q (w 0x24e433e83190d06 0x1ac0d2817b0462 0x18ac29882070366 0xe9c36d86cb0dbe) (w 0xf1444686d50b4a 0x177c2f0836b0aa2 0x1ae49980cd018e 0xc542e9803d070d))))) (q (q (q (q (w 0x1ac0fb804f01b6 0x1eb436f862b0a62 0xe9c0d0810b0dae 0xf1444686d50b4a) (w 0x31c2e2836b0aa2 0xa449980cd0032 0x47a035c5cb03e2 0x80c135823704de)) (q (w 0x5ec027806d03de 0xc54197893901b6 0x1b62ec83850ba6 0x541c380190079) (w 0xe9c0d0810b00d6 0x24cc2a886d50b4a 0x223436b87ad0b8a 0xf14298836b0052))) (q (q (w 0x424263821e8053 0xdac20f83250402 0xa62e88028807b 0xc9201ec2dd0079) (w 0x23e2035c2c105ba 0x1ac18d83ad0192 0x10ec049836b0582 0x944c24109887e)) (q (w 0x9c01081a68217 0xaba085c10b075a 0x16142b68645127a 0x1d3c2a187510e72) (w 0x20e439141a1885e 0x68401441b38e72 0x584145821a8343 0x6862e281a083af)))) (q (q (q (w 0x1a6c1d680c70ba9 0x766195842d03b2 0x19f20f8c0c700f5 0x5d428a83450946) (w 0x4dc33f81e70636 0x177c10b85e10cd2 0xa1c08e81f1000a 0x99435c864f0dba)) (q (w 0x103446885510daa 0xe3419581fd043e 0xdac1e285310716 0x9fc0b086d70f5a) (w 0x4de44686df0bd6 0x176401e80c70759 0x10cc21a84310ffa 0x1034195813703b2))) (q (q (w 0x1b5c3d6838b071a 0x1b7c2f582650b4a 0x234429885510daa 0xdac1e2888d03fa) (w 0x4de0bd8938807b 0x10fc08483ad0476 0x24c0fe836b0196 0x145413886828213)) (q (w 0x1ae43f984a30ca6 0xa6428a41e783fa 0x5ec0ce8653043a 0xd140f0830503ce) (w 0x7f42218341067e 0x150c24841e18d56 0x79c2dd877483cf 0xab4135821d02be)))))) (q (q (q (q (q (w 0x128c15084e509d6 0x12540bd895709ae 0xbec4a7847d0cfa 0xc5c207836d0a2a) (w 0x1ae421781e10632 0x196c2ef88f9013e 0x42415f8093000a 0x79e2d2836b03fa)) (q (w 0x1e04152857f0c59 0x81e0fe81610432 0x5ec4ab85ab0945 0x6c403081ca8433) (w 0x194c28a826d0522 0x81c10e80618432 0x41418d82c1064e 0x79c2be8439087a))) (q (q (w 0x1ae42d281090292 0x23e404f836b03fa 0x181c2ea86550c1a 0x24c2eb85f1000a) (w 0x8ec0ed81368213 0xdac0f080cb075a 0x23e404f81fd0b4a 0x1bea09bc0930bb2)) (q (w 0x8ec11c817b0b52 0xe9418080608363 0x414103821d0362 0xca409b84410292) (w 0xe1c203842d0336 0x18ac32785750212 0x1ae436b87ad0bea 0x154436a86dd0cf6)))) (q (q (q (w 0x23e4350809f0a62 0x181c2ea86550c1a 0x24c2eb85f1000a 0x17ac1328029007a) (w 0x22340fe88d10dbe 0x640d0836b078a 0x22a42dc403d8ba2 0x108401e40618b0a)) (q (w 0xb740208302807b 0x4260bd84a2820b 0x1ee08180c500f5 0x1862062c1c90355) (w 0xc1401882c50cce 0xcfc1d68021004e 0xeb2010c0010682 0xb740208031004e))) (q (q (w 0x8431d87fd0c32 0xb8c4b740218002 0x41406485fb075a 0x24404e85bf0216) (w 0x18cc31c86190cda 0x9e1c2836b0c76 0x10ec21f80211289 0x27601e80e88083)) (q (w 0x19ec020820500f5 0x3262d4851480f7 0xc161818305c9 0x18e4319807b0cda) (w 0x32c21f83ad0042 0x169436f862b0aa2 0x103436e867b0daa 0x14c41c5838d0656))))) (q (q (q (q (w 0x1b5c3d6836b078a 0x13c43f3407b911a 0x40e14b80e98ad2 0x1d2a082c0c70dc9) (w 0x40e2a387a10206 0xd041a281090ea2 0x412085c42f124e 0xeb2064c2050192)) (q (w 0x440d382e50462 0x14542f080170586 0x16941b5867d0192 0x440d34137887a) (w 0x52649785e1002e 0x5c00881f50355 0x3242bf85e11276 0x5d40bd867d026e))) (q (q (w 0x18cc18d866d0292 0x16941b580210c76 0x1544397810b087a 0x1ae436f862b0c9e) (w 0x103436e867b0daa 0x14c41c5838d0656 0x1b5c3d6836b078a 0x863a7807b111a)) (q (w 0x1b4096813100e1 0xc9c197823501b6 0x104035817b05c6 0x193c07580910206) (w 0xeb439785f50c16 0x10fc21d836b0196 0x169436e867b0882 0x223436f862b0daa)))) (q (q (q (w 0x542a883c5085e 0x10622087510042 0xe1c013842901d5 0x18ac298872f0082) (w 0x19ec36b87ad0dbe 0x10fc22080210dba 0x1b542d283c50876 0x1d3c1b58551111a)) (q (w 0x960128030804f 0x941d6404182f2 0x18542eb80cd02f2 0x1b626f8170804b) (w 0x524330817b05c9 0xb1430d86630082 0x16ea020c31706da 0x1284272851110ba))) (q (q (w 0x13ea038c17b0212 0x24c43188197018a 0x1454018820302ea 0x17642ea86530c26) (w 0xb7417e82ff0bc2 0x1b14221840f0082 0x16941b580250d46 0x15a447a873680f7)) (q (w 0xa84030c64500c2 0x10bc03d8091020a 0x1a9a03dc751002a 0x24a449780050082) (w 0xe9403d817b05c6 0x1600a85a506d6 0x59c0e381c5023d 0x12c0a68197034a))))))) (q (q (q (q (q (q (w 0x145410182310062 0xc5c20784110ba6 0x1a8c32986130886 0x17842ec85d50c1e) (w 0x1e40668935004a 0xdac00283ad00e2 0xe1435c85a5085e 0x1cba002c751002a)) (q (w 0x141a080710206 0x1635c842f0ea2 0x9400783070369 0x1a8c03082a1020a) (w 0x249c22184290652 0x101c3a885a5085e 0x840138005070e 0x1b7433d86db0d96))) (q (q (w 0x1b7c327862b0c16 0x154400c80290daa 0x27444686d70f5a 0x16441e2853106d6) (w 0x6d200ac199007a 0x541a0833f0602 0x1b2c0108027000a 0x182c36e867b0db6)) (q (w 0x1b5436f864f0c56 0x154400c8029007a 0x27444686d70f5a 0xf1429881990b22) (w 0x19740ef82ac802b 0xca43558203001e 0x8d411d80a30662 0xe942df89270886)))) (q (q (q (w 0x1c449785ef0682 0xe1c203801502f6 0x14c41b58751000a 0x193c21783c50aa2) (w 0x1eb436f860b0c56 0x1b5435c85a50dae 0x9c44686db0d96 0xf42c8809d0042)) (q (w 0x17140cc80190052 0x67c41481ee800b 0x12007c5d9009e 0x4e2002c2b50ba2) (w 0x5615b85bb1202 0x1c12010c12b0e29 0x23f200cc0050032 0x1cbc385809b0faa))) (q (q (w 0x7f446840258a62 0x2232014c8f9004f 0x25c1c587ad0dae 0x1c2c01287c50e36) (w 0xf142a8853106d6 0x9615a87510b0a 0x166a01ec2b9037d 0x206c28b8323066a)) (q (w 0xae413e864511b2 0x1e943a540418b0a 0x154c06585690daa 0x13e39187390d6a) (w 0x1862b682af0b71 0x34403381170271 0x1fd4020804e80cf 0x11d40f987b9052a))))) (q (q (q (q (w 0x27c38d87d308ee 0x223436b87ad0716 0x17443a4875f04aa 0xad43948751004a) (w 0x141e2853106d6 0xdac0144025885e 0x93c00c4029878a 0x1324469401984a2)) (q (w 0x13e1fc80568083 0x23fa02bc4990301 0x8f43fc407989e2 0x1c8449c85690056) (w 0x24616e83ac80f7 0x1c1a04ec2b91141 0x28e38c8701013e 0x242062c4e50b75))) (q (q (w 0x1fd40f94091819a 0x3ae233802481b7 0xf141b5881d1129 0x26401185e08217) (w 0x15443c180f5016e 0x352011c0cb078a 0x8d401585d90132 0x1694011812d020a)) (q (w 0x1b5432786050f5a 0x42c44686df0dae 0x32c1e285510a62 0xae4be82b48047) (w 0x17644ba809100f5 0x16941c68099011e 0x1aac352864f0f5a 0x1b7c36b86d50656)))) (q (q (q (w 0xd0444686390886 0x1c7c38b810b0186 0x1544298836b0252 0x16440128407078a) (w 0x42c3db407b8b0a 0x1ec21489270682 0x101c002802b115a 0xae07582b5004a)) (q (w 0x1b5c3d688f10719 0x4a431c832b111a 0x101c1e2853106d6 0x942c2859101d6) (w 0x8c385407b887e 0x1ec21486810636 0xad4015843f0e72 0x1d7a011c025080e))) (q (q (w 0x14394402b800a 0x1cbc00c802304b6 0x41408381f08047 0x8841c680170bb2) (w 0xdac01381fd0052 0x1b741e285510a62 0x1eb436f85eb0c9e 0x1c8a03dc6090dae)) (q (w 0x3ac3a4408f829e 0x1aac47c838c8123 0x101c49384430656 0x1a8403d869c816f) (w 0x101c29880b70336 0x1eb41b583c5004e 0x544391407b8dae 0x1bc0e1829081d7)))))) (q (q (q (q (q (w 0x1964308814b03fe 0x1a8407b82210436 0x66c00880170026 0x2dc1c6833f068e) (w 0x18142f585f50f5a 0x24ac36f86d70002 0x14c41b5809b11fa 0x8c01283c50aa2)) (q (w 0x1c4a000c09108ca 0x24421080010042 0x1eb42d280d48003 0x1b7c36b86d50c0a) (w 0x14c404d88fd017e 0x1c2c01183c50aa2 0x119431a40018002 0x421580910027))) (q (q (w 0x4f442d4021804a 0x843858551017e 0xf142988001013e 0x55c38d40018046) (w 0x1be00287b08043 0x15c28a40018002 0xa42eb86830c3a 0xcac1c680a10126)) (q (w 0x8ec1d682a70546 0x10fc065878d0c72 0x142a885cb00f6 0x2442328025080e) (w 0x193c0fe836b004e 0x169436b87ad0dbe 0xf1400085530daa 0x2502014c0230a62)))) (q (q (q (w 0x5c08e828b03e2 0x27c13f821f071a 0x1b742f587ad0052 0x9c0fe86df0dae) (w 0xdac01180010aa6 0x9400283c50a62 0x6439c40018ea2 0x30c49940198e5e)) (q (w 0x961a885b48047 0x1914419835308c5 0x15e00b82168053 0x1ee22c845f0645) (w 0x64011c0230e15 0x88200cc02b0002 0x1d22015c38d00ae 0x26c38540578ba2))) (q (q (w 0x88400b846c8123 0x16ea05bc5510d62 0x23ac09c883d1202 0x1c8c0758455056e) (w 0x2dc0fd87390e36 0x213c20e870b017e 0x1b7c2f585d1000a 0x1eb41c6838b0daa)) (q (w 0x24cc05a888d0dae 0x15c048836b0002 0x24629883c50032 0x24438580bf0025) (w 0x4e02b80011266 0xdac009881d074d 0x8c00083c50aa2 0x27406d40138002))))) (q (q (q (q (w 0x115407480da8047 0x1c6c391874f0e96 0xe9c027874305b6 0x2d406585a50e52) (w 0x1ec42a989330daa 0x23404f80210b96 0xf142a8853106d6 0x15c00c8001000a)) (q (w 0x7144a0404f8026 0x9fc10f838d002e 0x1b5c06385eb0f5a 0x154c01389330dbe) (w 0xdac027806f03fa 0x400283c50a62 0x63a880130032 0x2002c283037d))) (q (q (w 0xb0c35940018b8a 0x5e0e281648027 0x6626689170961 0x1fc2013c815095d) (w 0x1ea444a404f82d2 0x2463fb80d480df 0x192432687ad0c06 0x2de26f81be813b)) (q (w 0x1244247833709c5 0x3d64ad869881b7 0x1244247801b1221 0x46008838c820b) (w 0x23fa083c2d50fd5 0x19e4182410b83d6 0x47e2e48772822f 0x1d32094c4ef12ed)))) (q (q (q (w 0x17043b6412b8002 0x1cbc12e812a8263 0x1af44af82388257 0x24a434c86950c9e) (w 0x1f9c15084e50abe 0x255209bc5611122 0x3520a4c0c3013a 0x190c2d286030d1a)) (q (w 0x52e28380d58c7a 0x5cc11d414d8186 0x26c29c814a829f 0x5960ee81b68297) (w 0xc8a0b3c2850a0d 0x157c0a54179888e 0x18fc283414b8186 0x156c2af873e8303))) (q (q (w 0x66e22a88c68307 0x53604d85390299 0x67e0cc80010f65 0x620d0c28d02c9) (w 0x1eb401540198ac6 0x20d2015c5390f92 0x1a1c3bc41b589a6 0x5fc17187fa8387)) (q (w 0x716224832282ff 0x15a427882b91065 0x4e61aa8138838f 0x5162128145105d) (w 0x33e06780d10019 0x11e2068c5e50c91 0x1fd42cf41c987f6 0x76e1c7821e8397)))))))) (q (q (q (q (q (q (q (w 0x10d44a1846b0e79 0x167c2f5816683bb 0x157c1b583ab0d32 0x255423480d082cf) (w 0x10bc2dc82a10efe 0xdac2c2856102ce 0x157c04d85390a76 0x3440ee875081a3)) (q (w 0x95c47687390abe 0x26c29c81990aea 0xa140c0878283bb 0x10bc23a859f0276) (w 0xfdc2bc851d02ce 0x59e04d853b09aa 0x14940c0c15f1045 0x1a4c2cf85bd0f5a))) (q (q (w 0xdac49487af01aa 0x157c04d85390a76 0x59c3a1814b050a 0x1d242ba819911da) (w 0x95c39c819f03ba 0x1c16a414b8256 0x5cc02087bd0032 0x77e2de823b02be)) (q (w 0x133406a809d0902 0xe0c0b3814b0e96 0x26c29c853b073e 0x23b40cf81dd0e92) (w 0x7f42af85750332 0x4ae09582570e72 0x42e2da810b0b71 0x58c334414b885e)))) (q (q (q (w 0x67e40983aa82cf 0x76a0bfc0cd02fd 0x8641d341db8a72 0x155c3bd85a50d72) (w 0x190c346880283bb 0x59c381821c83c3 0x18ac2f58957054a 0x420f3c1fd0c9e)) (q (w 0x69c321800f0d1a 0xa940b38221034a 0xac324862512ae 0x3e0bd81fd0a72) (w 0x462b184cb1089 0xd4409a803305ed 0xa8415587110e46 0xe7c0cf81c302e6))) (q (q (w 0xae2ab85a706d6 0x13cc1a983550579 0x7b409a871082cf 0x59c27c81e903d6) (w 0x3fc01580cb0e46 0x13142c6857901f6 0x169c1cf8465086a 0x442b181fd045e)) (q (w 0x22ea008c53b0e96 0x158c008874907f6 0x22a008c53b0e96 0x15e400688e70a46) (w 0x404267805300aa 0x1d0c1c383fd057e 0x1a643f687770836 0x79c391808f0d1e))))) (q (q (q (q (w 0x10d40cf80b50196 0x1c2c2ab8539042a 0x1c6c47c808d02f6 0x2842ea8655013e) (w 0xdac0fe872902fe 0xd843a1402b8126 0x1124403832305b6 0x32c0f387230d32)) (q (w 0xd2c23d842f033e 0x1d243e983fb08ea 0x1c6c2ea86550056 0x164404f80a10126) (w 0x5fc2ab85390a76 0x440bd836b03fa 0xae09587290e16 0xe2c1c6811d03b1))) (q (q (w 0x1eb42ee87f7043e 0x192432684390f92 0xc063892f033e 0x7f42ab853906d6) (w 0x11d41a581c48007 0x87c0a982851086 0x774254863d0e46 0xfec001800f05b6)) (q (w 0x5ec01585c90e92 0x1c2c394801102fe 0x4ac2c8836b03fa 0x2102001c5570a72) (w 0x17243a4400f8096 0x1c2c12c87388023 0x21d2001c0030057 0x158444f4053899e)))) (q (q (q (w 0x16dc1a9864480ab 0x161445a408b8b0a 0xa8421780e48127 0x71c2db87e70e46) (w 0x8a050c58509e2 0x32c391808f00f6 0x5ec3fd84dd016a 0x7f4050874b05b6)) (q (w 0x14ec12c87390b36 0x1543a185610b0a 0x1fd41b5812b0e52 0x8e04f871b0126) (w 0x1fd410f81e10e35 0xfec3a48093050a 0x7f405084c50af2 0x14ec1b582590e72))) (q (q (w 0x1c2047c5610a72 0x1dec2d286b91102 0x1ce40fe821f0c7a 0x1e84142855b04b2) (w 0x1d0c047874b05b6 0x1ca43a8802300aa 0xdac29c80030e16 0x1c2a001c12b0a76)) (q (w 0xe0018023901e 0x1c4202ac91510dd 0x1c627c82f703d2 0x2482047c04b0df1) (w 0x522050c0bf0282 0x3ca063c09b0a72 0x1a642de8605033a 0x7f43bc80d5033e)))))) (q (q (q (q (q (w 0x26c29c836b0186 0x3ee07a877881cb 0x69c16b81730e21 0x19042d28627074e) (w 0x187c0cb40ff8c7a 0x13ea08ec97f0356 0x12b426c819709ca 0xb5c17e83cd0bb2)) (q (w 0x1b3c1c683a70586 0x188c31587ad0b4a 0x7fc142811d0c4a 0xdac07f880b0436) (w 0x39424084950a72 0x13407d80b90182 0x6c42fe40ff8136 0x5840ce863701e6))) (q (q (w 0xa94154823b0b7a 0x7f4063809d01aa 0x14e42ab836b0186 0x132c48d40c78136) (w 0x31e06380e4823b 0x6ac40581ff032d 0x2272072c62b0bd6 0x155c063413587ee)) (q (w 0x3d607a8928818f 0x155c05f844101f5 0x110409e89208293 0x2820b3c557017e) (w 0x5840db40a1886e 0x8e40a685bd02ea 0x28404e80d50476 0x14e42af80c303fa)))) (q (q (q (w 0x75c338414d8136 0x34606180d082ff 0x14e40fe809d0475 0x31c0a641978186) (w 0x53609580030e52 0x1ec0cfc4dd0b35 0x28403dc7230366 0x1fd404941a58b0a)) (q (w 0x6920d5c58d09e2 0x1c6c0d5874b0ab6 0x69629d836b028a 0x16140d280bf00f5) (w 0x14ec0a685c90ea2 0x1ee001809b0a72 0x1d0c1b283f708f5 0x11c026813b0df2))) (q (q (w 0x5362ab80fb1242 0x1ac3ff82011015 0x12041c683ad057e 0x1d2c3d685a5098a) (w 0x3cc07a85ff0bfa 0xdac06a814d0872 0x1342ab809b0a72 0x91c2298138834b)) (q (w 0x12b4443871100e2 0xb6c3a584c50902 0x3dc1d3813b05ae 0x1a3c34486050b4a) (w 0x1c609a8743073e 0x131424087ff01fd 0x1c8c038838d057e 0x1340d280b50292))))) (q (q (q (q (w 0x31c39c81350e86 0x1d242d385570e52 0x26c29d812b00f6 0x3fe1b585390006) (w 0x14440be8269043d 0x58424e84a30956 0x17ac07286bd0de2 0xe9c34c86950fee)) (q (w 0x3fc3a584e705b6 0x1c41c682c30bb2 0x155c2d3853906d6 0x30405a80c70e72) (w 0x52439181a50172 0x1d2409a8743009a 0x4ac394853b00f6 0x207a038c0030136))) (q (q (w 0x10f421c83a50026 0x69406080b900e2 0xdac09a8743009a 0x26c29c87290a76) (w 0x1ec3a4812b0006 0x12040c0880a8027 0x1d2c3e487ad098a 0x3cc07a85090bfe)) (q (w 0x4d43a1804d01f6 0x14e4394853b06d6 0x1d2409580030136 0x161429d814b00f6) (w 0x25f2038c0130ea2 0x4c03880c3017e 0x2252009c00300f6 0x5cc16b81a70d22)))) (q (q (q (w 0x1d2c27984af095a 0x1d0c191804d101a 0x1ce409a848709ba 0x57c0e981bf04a6) (w 0x217c1e685250b12 0x14ec1b587490f8a 0x23d4046812b0e52 0xc04b871b1206)) (q (w 0x1c62e480130e5e 0x1ac20f80c90e71 0xe341d682530582 0x17fc2fe87ad0b4a) (w 0x2743a1804d01e6 0x1d240a68439026a 0x155c29d836b0b92 0x1ce40a7871080d7))) (q (q (w 0x16941d6825305ae 0x3d42fe874b0ef6 0x4d43a1804d01e6 0x1ac28185c90e92) (w 0xc29d836b00e2 0x4c397812b0e52 0x94c39c406b8aae 0x1ac03dc0c300e3)) (q (w 0x1ae009872f0006 0x1d442c288f10005 0x1f1438d40b980d6 0x31e2c2836b028a) (w 0xae414b88af10a5 0x1f1441340c98c8a 0x1c8c064842f1242 0x2e406384fd0142))))))) (q (q (q (w 0x4c39780030a76 0x28603587510b0a 0x21e427882970f41 0x3d43a58481098a) (w 0xdac09a8743009a 0x1c6c04b87290a76 0x2842c287490f8a 0x4c397812b0006)) (q (w 0xc03d806b0ea2 0x17a2009c0130e5e 0x65a035c0130ac2 0x7dc432407b8136) (w 0x3c437c8601008e 0x1062050c13b02aa 0x14341918449082a 0x1c8c1fb80a110fa))) (q (w 0x203404b81670e86 0x1ec39787c50e36 0x5ec061806b0e92 0x159c3a8874b0e72) (w 0x14842a785610ac6 0xc39480130a3a 0x38256 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,9335173954784759308373),(2,75564874335436931207626906),(7,99135754527523827859398673),(8,1835135),(10,77077507502606249610174614),(11,1315084628981489668),(12,616563963369094323334083297414),(14,604186074354930017551022358725),(16,123705863905308),(17,16710533144),(18,9408965512753544028359),(19,628947897455209185316324098214),(20,631425893670441575936614187166),(21,16710549528),(24,732948758678933967724783665156),(30,1148522920823586975),(32,1099005315826131108),(39,1139538264241578153),(41,1148554810553467081),(42,40878608940755437874414784485063458950),(43,1835129),(46,62870636653085369849487502),(47,99516876472454),(48,1148555358832615596),(51,4503234736435614099234905578946695),(54,9335119953376042066052),(55,160630559239959010684460686724348699263001),(56,16711589942),(59,10367606130769331109908),(60,77078356178967970222760127),(67,100067639189659),(69,1148557009710866622),(71,79169736482825),(72,583981039505518140161584094244200169783316),(73,140204713124028),(78,6308121575647036639233588794146836),(81,810733705034899477),(83,9335025395928627650713),(84,1013427028241064089),(85,972894630990553221),(91,139104127238318),(98,140202632265839),(103,87421443301508),(104,42374274431797376583689957231659753497),(105,9076811512392851906713),(106,6267556756439733298385694291574804),(109,9298258019017209249956),(113,963870386419859607),(116,1148557008704356527),(117,123705863938078),(119,17281748995341499459303909360840900616),(129,1148557008100040806),(130,73753035303672658330419349),(131,623995532835135331207757758596),(132,886400735498763035595321565225),(133,9408979025753060311262),(134,9224371956382669463709),(135,1126021967331434643),(139,128452205653182433972502536),(140,65892360838755939798630540),(142,9187586568371612426441),(143,139654620708961),(144,837758051981418645),(148,1148557008704356559),(152,138553498525792),(154,1121531563521876169),(155,2843689419944702761531007488063487188058693654),(167,11437733491712570310678),(178,4648863266889389105182),(188,1148541615004565708),(190,31131979875570177766735876),(191,6247269378149671555078905619709958),(193,126456051982423),(195,1040433780048076967),(196,130857387352233),(197,8560329705974398263431),(205,1148541614534418589),(207,139105000128717),(208,38085775287639561577226270),(213,9408979025202297151585),(214,75264709141079201391853694),(218,1148544912062750855),(228,9187491980683265704089),(229,1139548161054195869),(235,11363433064927097757716),(237,762647537982355836529816256532),(239,8559203532057653129163636382234127725365889357780034555083928183513489430),(242,9003056067342384013476),(261,7748447747163028619411),(263,75566940623001156706558099),(267,56494542798276087805665015453133619204),(269,1387141674136010772),(273,139104663568468),(282,1396149973036613654),(287,888879335660382870523494055958),(320,9076897086833086128283),(331,139100905971886),(343,140200551833772),(346,2064505),(357,9408884439714182586569),(371,1013428677843878047),(421,123709555335328),(423,4990042280206309504225034221305990),(430,123709689569481),(441,12618036865012607426579),(452,12544200349672429617172),(458,118761551593620),(459,73752334255334215948607622),(460,9187451443338951557268),(462,1130537661385842836),(468,12617996333166656798742),(471,3579060201952221798408),(475,999917878962077846),(477,9076770979996407218326),(478,968391031363379333),(486,16980476092),(491,963886881912594521),(495,14430150857),(558,968343197439148062),(560,11363716812595618291732),(580,73753072152125359902728340),(595,9002984003701568995476),(643,11363577188362450542617),(645,108203399286036679835312166),(646,1013428677173125280),(697,7932955736241568268438),(705,74357498236005667501957255),(710,136905171460193),(718,1148557009576886460),(720,9408812373322977894598),(722,3383639),(733,140203706269886),(734,11363577185613537116185),(737,1022571721747150195846537592854),(748,218254266122244),(749,1121526065158439108),(751,222652312633348),(753,75566866777478066511241399),(755,255044061096568090691153240086),(756,2080865),(757,3547445),(758,15237542059880044871702),(764,30829748429675369062522886),(769,3514649),(770,3547417),(779,3252517),(787,3481897),(789,3547433),(792,217707194990636),(799,2531609),(802,1148557009710989502),(803,12138353934861957513224),(807,3547447),(815,6247269378149671555080554283057156),(821,30830929165428868883472390),(827,2793801),(828,3481929),(829,3514697),(834,8560329705973257527462),(837,2810165),(838,3514709),(843,102763306749625409193877529),(852,140202833862860),(855,1139548161054711981),(858,77078356160941473528201374),(859,9076843046387410583591),(860,3383655),(862,3481959),(863,8302007728900270194847),(870,1013430327178879136),(872,1139547611433074904),(873,99135754568064471178706952),(876,123709554950225),(880,3579051193653321211912),(881,10367565624764386639920),(883,933442456179874167462123986969),(884,139104597016763),(885,108202698242201285109932073),(886,93696104699460626541625351),(887,9076843046387409543207),(890,900803498021822473),(891,756683907134595081),(904,136904701427878),(908,810733700538114069),(915,74357239914028594649227462),(920,139104663273524),(922,9076811514592278274246),(928,11474397264393022095380),(948,9076811516241478590614),(952,136905774579814),(957,3383607),(958,314463368375831114154378469384),(962,140203706269907),(963,2810137),(964,12617996333166656643094),(965,76473745668176021290655892),(967,140204713124076),(968,140204713017557),(969,2353014557480190524965911041089556),(970,9408839395470833500310),(971,93091568025196665124397081),(972,16711360552),(973,10268639272),(975,119305065365576),(976,140204713083068),(977,73752444935787660002132052),(979,1121531562716569813),(981,2548021),(982,3416405),(983,15637348392),(985,8053391384),(989,1013428127148531847),(990,1139538264241840292),(991,117110136283270),(992,84628054328766330044620822),(993,1099002018566676628),(995,1139529467276443796),(996,3416373),(997,123709354033353),(998,12581201908815595192340),(999,217903139613466041255649902612),(1000,1148557009912398040),(1001,88521223381088),(1004,1139532766213980314),(1005,9408852906269245431961),(1006,9335174031760237985980),(1007,972894631594893460),(1008,136905574113496),(1009,7822131103828367581207),(1010,9187586568371679437001),(1011,1148557009711120606),(1012,8523296573793340145704),(1013,9298258019017209512132),(1015,9335151507164628623556),(1017,11437512784544503603238),(1018,139100905914525),(1019,3514711),(1020,9408965512753745215647),(1021,217903744076384856869003640854),(1023,1099005867595431973),(1024,76473634987712128990462130),(1025,102762273731957281459183645),(1026,136905708339416),(1028,841837009926003066741935742996),(1031,16711360564),(1032,140204578291884),(1034,139654017376430),(1035,12101501001654193168409),(1036,1044959372659425413),(1042,2941239),(1043,85768416796697),(1045,2109588490735310590562870363340808),(1046,1071984270166646959),(1047,2352987321590326626475598363672596),(1048,2064481),(1049,1148557009711120574),(1051,11437512780696078565398),(1053,136903627808916),(1055,1121531562716471449),(1059,9408852906269715611798),(1060,2080889),(1061,9664077865),(1062,2031743),(1063,102763306749625409194074141),(1064,1139548161054679237),(1066,17047715961),(1067,122609975935006),(1069,2454463750953809558968432324689940),(1072,812120101089506725772310945817),(1073,108312969494662),(1075,2109588490735310581555671108583432),(1076,999917878962077719),(1078,89464348038150891455676424),(1079,609136625549358428175966994566),(1080,73752444949314404689027219),(1081,131407076245695),(1082,1148554810553598168),(1083,1148538315999994054),(1084,9408961004756541432034),(1085,1076486768202145926),(1087,1148557009173799084),(1089,135805256892580),(1090,136905037242564),(1091,1121523314097315975),(1095,2576153250166027710283027342082068),(1096,1148557009912316094),(1097,1013431976446255305),(1098,103366404595866019574505497),(1099,1126036811544150194),(1100,1098997070630109317),(1101,1121515068766961797),(1105,16980590780),(1106,93091568137790504300855325),(1107,1067452079008948356),(1109,1148548761964232863),(1112,8302034751047723122833),(1113,1121518367436087446),(1115,15975272215088604815391),(1116,9408965512754081022158),(1118,9408852906269245431953),(1119,9076798002144061571207),(1120,1121518367436087431),(1121,1139547609419669705),(1122,16711999704),(1123,1013431976445862045),(1124,9408965514403348463822),(1125,1130525566757953671),(1126,11363716799950899027988),(1127,487303957653347351237809667385279079661572),(1130,1139534415481462938),(1131,1148541614736162970),(1132,140201759989950),(1133,9335151509362980856004),(1134,1139529467276435661),(1135,9076798003793396162695),(1136,68009789020199388517245081),(1137,4990042282019735149658621567631494),(1138,9076798003793396162710),(1139,8560239617486827618436),(1140,1139529467276443844),(1142,819721108717895703),(1143,124825059259460919339827225),(1145,73753182904654541010337960),(1146,139100905971740),(1147,1396180210076278806),(1149,1013429776953229513),(1150,13872496543862660726837),(1151,1139548161054335150),(1152,16040902799),(1155,103371385356380809277882390),(1156,1148557008301646014),(1157,93998336402091954316001318),(1158,1139538264241643693),(1159,118211795820692),(1161,84628054130599149541924872),(1164,117112082866324),(1167,1139534415213011092),(1169,886400735498763035597200875593),(1170,77078356151936474907336882),(1172,103366958002694580072947734),(1175,11437512798288398827539),(1182,139105000128685),(1183,886400735277397600362601693191),(1187,933442456991607486040481513494),(1188,7822122094977765023765),(1189,954848886466486293),(1192,103915929854108),(1194,11437373172956055117849),(1195,93696104915640006664953897),(1196,84628054382816122173046792),(1198,616563660990074482535658275016),(1201,84628054391816724358004743),(1202,9187491977934352736390),(1203,1139529467410686085),(1204,609136020754362200886062203080),(1205,143617668984422448746939432964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0a009c55b1245 0x1ecc1fe806b8986 0x12d429d85750af2 0x1ca203dc70b0006) (w 0x68c10d40a18976 0x18142f5872901ee 0x200c39c868f04ae 0xa1414b872f01a2)) (q (w 0x1c6c27880970126 0xdac0d5858d104e 0x34439c40b98006 0x28412e82570e5e) (w 0x17243a880b90e96 0x77a03dc00300f6 0xe7c1c1809d01aa 0x26c29c84810a76))) (q (q (w 0x1ce4476855f03fa 0x1ca412e82570e5e 0xfec385857500d6 0x12d42bc874907ee) (w 0x1ae29d800300f6 0x1ac050c4b90e95 0x15e43a483f70e86 0xc25a853b00f6)) (q (w 0x1ee0e7817080d7 0x1d2c2ba84bb0f65 0x1ac00180b98ac6 0x7f406a81da818f) (w 0x97439785390136 0xc29d84bb0e52 0x158c3a5854f0a3a 0x159c39c80c70186)))) (q (q (q (w 0x1adc0d3400380d6 0x1234036849080d7 0x5bc248406d8a86 0x130439540c7859a) (w 0x34627884ae8193 0x356166816b0081 0x8ea072c11f0ed5 0x3d628184ff1216)) (q (w 0x5e2de80170a0d 0x213207dc63f0435 0x61c06840ff8006 0x1fba068c569037e) (w 0xdfc191811f858e 0xb2c06882110a5e 0x120406a800d009e 0x1d2c2a181b50ad2))) (q (q (w 0x3fc3a88585096e 0x130439484bf0e86 0xc3a68001096a 0x23cc0e6848e8003) (w 0x8040ff88ce8007 0xf6158803c81ab 0xa6c43f84f10fe9 0x4ae27b883281ff)) (q (w 0x2da08ec5630239 0x8bc13140b78b12 0x4d42b382628273 0xfec0ab847a828b) (w 0x167c05b83cc8293 0x22c09540b78fea 0x52e13a829c8257 0x20b2036c2d500d9))))) (q (q (q (q (w 0x105c1c0414d89e2 0x178c14180898112 0xf744b34167841a 0x65e2af892e8303) (w 0x31a09ac53d0269 0x14cc46640c78a96 0x6962a1819e8347 0x255a0d5c3e112b9)) (q (w 0x157408441b18aba 0x3e261800e8213 0xe5a05bc543016d 0x157c37341b38a9a) (w 0x19e0058066836b 0x19a07ac55d01e9 0x14ec08e40678642 0x6de15c88fe823b))) (q (q (w 0x87c142853b0fb9 0x51438641c38f92 0x71643a8750828b 0x14ec00083bf099e) (w 0x71e00083c30e86 0x1aec11d83a10211 0x139c0e1817b0c92 0x41e3870a8387)) (q (w 0x14e40fe81c2839b 0x1e6405c874b0e5e 0x96439c85570af2 0x133c29d83bf078e) (w 0x1d0c1e08749023a 0x41e181c7039a 0x47412f81cc823b 0x1474294824c823b)))) (q (q (q (w 0x71e41284a08387 0x1d320e6c5ed0bf9 0x14443fd411d823a 0x1be061855f00de) (w 0x73e00083c10e91 0x120426284ef10f1 0x1cbc04f871a83b3 0x51629d814483b7)) (q (w 0x22da0eec53b0389 0x13ec39186cf0556 0x1be4273844903ee 0x77405c872f0646) (w 0x231412c87390e96 0x133c23a83570696 0x55c286814906ca 0x4d428e859b09b2))) (q (q (w 0x1d0c0a2879b0a76 0x4741e183c703b6 0x2e600083bf039e 0xf1c05c825f0e15) (w 0x1eca05cc74d0002 0x2e40cc8001078e 0x32625f80c88173 0x476184833305a9)) (q (w 0x605c83c50001 0x151c14b86e9037d 0x51625b87568173 0x15142c286af0f21) (w 0x137416784928293 0x45c30041cf8a8a 0xabc106824c822f 0x7762b187a683b7)))))) (q (q (q (q (q (w 0xc8a0e5c5450395 0xddc08641df859e 0x13c40e5410d8b0e 0xa720f0c5850b1a) (w 0x33437641e784f2 0x7b61fd88c4819b 0x1f420f7c3cb0e99 0x17241df8751099e)) (q (w 0x7be1e4874303de 0x7c62a283770725 0xeac3c48501043d 0x17fc2fe87c90b4a) (w 0x17443a641f381e2 0x3d44a3857683eb 0x20fc24281f081eb 0x225c09541f787ea))) (q (q (w 0x161414e8951041a 0xb6c3a142078ac2 0xee01d83af0433 0x249400682450072) (w 0xe6c1698483041e 0x7bc2ad81f3011a 0x16142cf828506ee 0x1c2c0a080bf0a8a)) (q (w 0x7d42b0879103ee 0x7cc046891905ea 0x7bc1cf80bf0282 0x16142cf828506ee) (w 0x1e440fb870b0a8a 0x1d2c2ad81f50ac2 0x3fc0e5890103d2 0x20cc3918263040e)))) (q (q (q (w 0x5240458377085e 0x161444881f70b3e 0x119401487910a8a 0x3fe0fa8561073e) (w 0xe6c245803b035d 0x7a40f181f3011a 0x7bc09581830e96 0x1e44448842f1066)) (q (w 0x2fc2c2859f050a 0x13443f282570282 0xee2a281f50ac2 0x78444b82770539) (w 0x7dc38580ff0076 0xddc0a487910b3e 0x11942a2839f0052 0x7d439185610b0a))) (q (q (w 0x6e40dd82ba8053 0x32c2f387288077 0x2314267874b0e86 0x20fc12c82610e72) (w 0x1c8c21b856107ea 0x98c07fc1ef03ea 0x4ae0148149055e 0x7cc078850900ed)) (q (w 0x1fdc10c83a880ef 0x7844aa874b0c9a 0x134412b87e50e72 0x15140a4859f0296) (w 0xa8421b85610b0a 0x3fc38580bf0052 0x4ac0f781f50e46 0x137419140298e5e))))) (q (q (q (q (w 0x4ae2c281b681ff 0x2244045845901fd 0x15842a287910256 0x3da014c1f50052) (w 0x19e4430408b822e 0x3ee07d80f6822f 0x71a0c1c6470609 0x6be3fd823b0a1e)) (q (w 0x1d420a7c14f0961 0x45c30040298052 0xa62e48028822f 0x6bc2178513026d) (w 0x157c0bd85e7097a 0x144c0d7413785b6 0x133c3f2406f80de 0x7bc2a281370e86))) (q (q (w 0x1ca406181f50ac2 0xa40fa825f0e16 0x2e4278858c826f 0x7d409b874b0292) (w 0xa40fa80710052 0xa412e85c90ea2 0xf3c386402983ea 0x2fc03b407187a6)) (q (w 0x1be061806e80ef 0x1ba014c0290e91 0x29c0f3413782f6 0x1e841bb88d70152) (w 0x1ba053c3f10a8a 0x1ce20dbc17b05b6 0x1d2c16d8061026e 0x1c2c3a181bf01d2)))) (q (q (q (w 0x111c2c285510e52 0x9e403880c90646 0xddc46b80a70f96 0x1e840a484dd0646) (w 0x212401485450f22 0x1e14054814a8193 0x11cc0ab834d11b2 0x2a622883f10696)) (q (w 0xb6c3c287cb0e85 0x30c07a806f09ca 0x1ce425b817b07a6 0x1843a587290e16) (w 0x52422881290152 0x15442a285850f42 0x1be42480c90052 0x1912064c4bf0289))) (q (q (w 0xe6c2908369120e 0x25540d182a1011a 0x30c1e985510a8a 0x169436f85eb0c9e) (w 0x18c01c40e98daa 0x6fc006818500a2 0x15a4169836705ea 0x38c35a839b08ee)) (q (w 0x43408781250246 0x111c3c884dd0b0a 0x9e43e58149014e 0x15143d0837711ae) (w 0x14615080c48073 0x30c36a81b50b86 0x23dc028801280c7 0x1a6434a864f0d7a))))))) (q (q (q (q (q (q (w 0x15dc27f8501112a 0x40c3a182db00c6 0xa74009c0c30aa2 0x1bc1cf822f0072) (w 0x1e8446b8279088e 0x1f2c038870b0a8a 0x137419180a706ee 0xa442481490f22)) (q (w 0x14603087388073 0x161419184470072 0x21243c884dd0292 0xb2410c40398052) (w 0x1d2c47e80e900c6 0x4a414285510e5e 0x2a438583d308a2 0x5242a287a10072))) (q (q (w 0x224a030c0291092 0x4c030406387da 0x1e84054870b07a6 0x114403181490a8a) (w 0x14401480391092 0x5242c2803908a2 0x2122009c0291092 0x18c06440398d52)) (q (w 0x9e406840518252 0x235c3e580c90902 0xe4028832306ee 0x52400984b509ba) (w 0x1bc42487910f42 0x1f2a009c0290a8a 0x1f4058403986ee 0x4e009874c80a3)))) (q (q (q (w 0x23a2030c74112a9 0x14743d340638a4e 0xfbc2a2878a80df 0xaac11f810880e3) (w 0x1d4439184e70196 0x5ec16d86a90892 0x1ce43a1874b0646 0xd2c46e842f0e52)) (q (w 0x96407e847508f6 0xa403883ef118a 0x21440f840a78026 0x18a054c5450b0e) (w 0x15141e6859f090a 0x77c07f88da80c7 0x1dc39140c58a8a 0x10bc1a584530276))) (q (q (w 0x3dc1ab811680ef 0xd2c03b813b08e6 0x2a40318285018a 0xf4402682db0af2) (w 0x1d0c397874b0ace 0x1514131870b0e52 0x1c404683ef118a 0x1de0098029014e)) (q (w 0x15142cf806300dd 0x4ec36c406f87de 0x17f433a80f10602 0xf4416d84e70b86) (w 0x1d0c3a5875111da 0x14841c982bf0e16 0x95c13087a710ea 0x8a403b819909a2))))) (q (q (q (q (w 0x2314038808d00de 0xa41f785750a8a 0x12ec3ab406f8026 0x2843a140718986) (w 0x1bc25a81dd00ef 0x4d2037c0130052 0xa403787cb0a42 0x144c49440138026)) (q (w 0xf442af81b68053 0x43a2406f897a 0x23d439740138026 0xb5c1d2814e8143) (w 0x1fe03f80b0814f 0x128a064c09510b5 0x38e35c85c30466 0x3a61ba83dd0769))) (q (q (w 0x3c207ac51b0769 0xe4a07ec12d025e 0x11841c5410383be 0xf5404d80f0821b) (w 0x45e0ba896a821f 0x12bc25680370329 0x180c3468090824b 0x1f3442740918786)) (q (w 0x45204fc535013e 0x4cc04182790246 0xd9a094c8a30107 0x1f2c096c31f0642) (w 0x17c441412f86ee 0xedc184830d11ca 0x11cc00987470f76 0x44c14e81330222)))) (q (q (q (w 0x166c0ea847502a2 0xc841b385870b3e 0x11cc23a8155063e 0x44446a87468223) (w 0xa72088c5430026 0x24f413c8491044e 0x147c184830d0b3e 0x4a41dc83b70a2e)) (q (w 0x11cc2c3837b11aa 0x44e3a3847502ae 0x11d2099c0010e8d 0x4de239836502ba) (w 0x167c09485170771 0xdec46a81370246 0x11d42c381130266 0xbe2089c0010222))) (q (q (w 0x20c08a83b70016 0x22fc17c411584f2 0x167c28b8968826f 0xc844704115822a) (w 0x51623a8473063e 0x4542b7812911c9 0x4cc1bd88d5022b 0xc84089836702b2)) (q (w 0x11d42398587063e 0xc8408a41138222 0xdec08884750b0e 0x5641b3411591aa) (w 0x11d418f8321022a 0xa4c090411588e6 0xddc3e387330832 0x1d6a094c5870026)))))) (q (q (q (q (q (w 0x167c09481498026 0x11d408885870e62 0x322094c113022a 0x1c7405f8551097e) (w 0x1c3c3ad875307ae 0x1062064c5330e4a 0xddc3e3889900fe 0x4a410a80c90a8a)) (q (w 0x161c0a2812d02b2 0x44423a813b08e6 0x48203fc1150226 0xddc3e3841904f2) (w 0x88c2cf81490b0e 0x11d42c3811500fe 0xa7203fc1130222 0x167c1b2815d0f46))) (q (q (w 0x1d8a064c587127a 0x4c2e2875b108e 0x20c13c81230192 0x4bc08884750832) (w 0x11cc03f811306ca 0x522041c5870b3e 0xd94097808306f6 0x150c089847300fe)) (q (w 0x1c8c09f86f880ff 0xde01b824c8107 0x32624781d111e5 0xc8a088c56b0fcd) (w 0x112c45841138692 0x1fe222807e822b 0x40a07ac51701e9 0x2b43e141038a92)))) (q (q (q (w 0x131424840ad8a9a 0x1860fe80608243 0x442029c53d00a5 0x16140d24111889a) (w 0x4a61a482f88247 0x1da2096c68b1129 0x7a427c412f889a 0x256209fc4b1095a)) (q (w 0x5040874145809a 0x5261f98392821f 0x19e229815300cd 0x23ea0a5c445117d) (w 0x11d41a5847b088e 0x4b4283414f87ee 0x27a096c3c706d6 0x5ec41b409f851e))) (q (q (w 0x5ec16d81ae82a3 0xd4c1db41558abe 0x134436415786a2 0x15bc177872682bb) (w 0x6162a6887082eb 0x65604a828f0435 0x19aa0c2c3790309 0x120409041a38682)) (q (w 0xf6c3e041218a7a 0x12043b881ac835f 0x23bc37783a8835b 0xe520dac0c30b4a) (w 0xd241db41b7859e 0x112c1a5847301f2 0x2c600380b0838f 0x10d429a83c1111d))))) (q (q (q (q (w 0x45e10181168397 0x74643b88df05f1 0x776022803f0bb1 0xd341a487850b41) (w 0xf841ba83b483c3 0x13240c541e38aca 0x1f4006418b8902 0x2c20f3c8c11166)) (q (w 0x162c45c40b18016 0x52629f814883d3 0x20ea085c5850215 0xdd41f0889b03ce) (w 0x7c60f584f883df 0x13e24084c9009d 0x7ce2b882ed0b05 0x91c15781f1095d))) (q (q (w 0x82a0fbc57102ce 0x7ac12642038496 0x7ae2b8818f105a 0x9341a8827503ed) (w 0x82424085710d0a 0xde429381bb0a96 0x36a0fbc08506fa 0x12040b38293044e)) (q (w 0xde429381bb0a96 0x7dc257416786fa 0x12042b88167048e 0x2044013868482cf) (w 0x120410481670a5e 0x6ec0de854b0ae2 0x80c11580da804f 0x14bc1408589004e)))) (q (q (q (w 0x12042b881bb02ce 0x163a013c54b0412 0x1d3206dc3210596 0x36c191858b10aa) (w 0x29404081050a5e 0xcdc0ea822d04a6 0x5b44868491091e 0x12042b8818f037e)) (q (w 0x36e013854b0412 0x93429785b103e1 0x152c104807d0102 0x36c257868506a2) (w 0x8b203ec5710902 0x152c0b6848f03aa 0x7562c3832282cf 0x2154072411f823e))) (q (q (w 0x1fac08e830b08e6 0x163c18f84130366 0x21417b852f023e 0x5340f5825301b2) (w 0xd4403e8167037e 0x9c06d8685095e 0x12042b880090016 0x13e2013c54b0412)) (q (w 0x12bc01a82f103d6 0x8242b881930d0a 0x1f6013800d0902 0x20b427982f70d09) (w 0x4141168297031e 0x1f4003816f018e 0x1f62a582090902 0x8b42718293037d)))))))) (q (q (q (q (q (q (q (w 0x123c08282d102ce 0x340b780c70922 0x15c4257882d0326 0x9c2a582090902) (w 0x22414b8004810b 0x24942c284f1055e 0x824240890d00fa 0xb52002c0850a96)) (q (w 0x123c0b7886303e6 0xe0418f84e30fd6 0x12042b888110a5e 0x14013854b0412) (w 0x4140f9800c80fb 0x5b40b384910036 0x9c2a582090902 0x64c40a868481b3))) (q (q (w 0x9c00680850902 0x138a03ec0d900fa 0x5bc248848f05a2 0x142a5848100fa) (w 0x31c17b400581b2 0x7ac3428035001a 0x1204002818f09e6 0x1604280270412)) (q (w 0x340b788190019 0x1204257819300fb 0x2162b88005004e 0x5b40b383910921) (w 0x20542d882af0a5e 0x1a1401a81eb049a 0x824240807d0326 0x15c400280270a96)))) (q (q (q (w 0x9c03e4005810a 0xbcc2c140858902 0xa4c27140c78ae2 0x218c168822d091e) (w 0x152c240800d0036 0x6c02f84908037 0x12c40c780d9037e 0x9c2a582090ae2)) (q (w 0x120400280c7010a 0x14bc2cc84e28037 0xb44116832306f6 0x5bc248848f020a) (w 0x8242b880d9001a 0x31c04280270a96 0x6c17782e90902 0xdec4004005800a))) (q (q (w 0x163c19084f88037 0x44403c8908804f 0x17e2c285d10e92 0x212203cc44d0215) (w 0x4c3a3874d00be 0x17e00284c50a96 0x17c042c2b50e99 0x6a2002c005098a)) (q (w 0x42a02fc6f51096 0x168a063c5430b66 0xbcc1c081cf00f6 0xabc02780c70966) (w 0x12042b88925049a 0x16142a18193000a 0x48c191404f89ba 0x64c3888084818f))))) (q (q (q (q (w 0x14bc2d8824c81b3 0x3406380d881b7 0x31e063808481b3 0x5a4072c1db037d) (w 0x15c42648041029a 0x15240ef82670083 0xbb401a80050802 0x27a082c19305e6)) (q (w 0x3c37f411186d6 0xdac33c872d0eaa 0x28c11087cf0c82 0x57c39787450a72) (w 0xc0398119057e 0x11c4246848f0192 0x1fe40df85b909c2 0x7ec294820d0482))) (q (q (w 0xe04059814d01b6 0xfbc12b84c510f2 0x12042b881050a7a 0xefc1918193000a) (w 0xd401782ed05e6 0xe00680d90066 0x77c09088a71109 0xc20183ff04ae)) (q (w 0x36417682f3000a 0x70c2db4003801a 0xc12c80c68067 0x1ce12c80848007) (w 0x1ec03985430b39 0xc8c2708255000a 0x1cc3de808480e7 0x39424082590646)))) (q (q (q (w 0xd40c98571029a 0x15c40194073801a 0x1cc2528193006a 0x13c0424033801a) (w 0x904006803504b2 0x99a019c3230066 0xcc0018005118a 0x15240ef80408007)) (q (w 0x123c0b480d08067 0x10406d8337041a 0x62426484810ae2 0x1042a180848083) (w 0xc12b80330702 0xc8c0c982f3006a 0xce44424003801a 0x6f42c740338676))) (q (q (w 0x2544894041902a 0x1ce26281ac809f 0x42a03dc56b025d 0x125403940a38a86) (w 0x2ce1bd814a80e7 0x332063c45b03c1 0xf9c0e340c98abe 0x3461ec8144819b)) (q (w 0x38a06cc4bd02b9 0x12f40aa40db8aba 0x29e1d180a681c7 0x21204ec3c70139) (w 0x8ea072c5750002 0x87a082c1fd013a 0x16a08cc1fd0a6e 0x1d1a02dc0090016)))))) (q (q (q (q (q (w 0x3963a6874501ca 0x47629b828f0f2d 0x22fa08fc3ef0335 0x68a091c56b089a) (w 0xeac213841d02f6 0xe2c064823b112a 0x17f43d6877b0b4a 0x157c1e3836b0bfe)) (q (w 0x26c0fe85350186 0xb5c38887568193 0x8ec44a817302f6 0x157c1b5877b0b4a) (w 0x4be1e380c303fa 0x85c0ce809d032d 0x4bc31e86890b7a 0x3244b180f30086))) (q (q (w 0x157c1e3836b0136 0x43ac85350186 0xed41b082f88087 0x147418e84731196) (w 0x4dc07a40c98a4e 0x4de2788810825f 0x3420a2c2530e5d 0x3461b589290f0e)) (q (w 0x4d20a5c2f7027d 0x5ec08241558ace 0x41629c855b0186 0xc740aec007020d) (w 0x59e240813f10de 0x5a62758177093d 0x60e05f835b0305 0x2012097c51b025d)))) (q (q (q (w 0x1141834189899e 0x65e19081e8808b 0x66e2b4858b0b71 0x14e44aa80c30139) (w 0x45e1028116833b 0x5920c4c5650311 0x72c11d83ab01fa 0x30c2af8955051a)) (q (w 0xdac21181fd0232 0x1a3c2f586050c9e 0x26c40486890b4a 0x18fc02740fd8a72) (w 0xfa40c4411d823a 0x1cbc38c894882cb 0x123c0b788f28313 0xc743f584e305aa))) (q (q (w 0x12b40dc819105ee 0x5be2408125095e 0x1aa0c8c6770711 0x205c15f82d70ffe) (w 0x180431386790da6 0x172422e814101ee 0x1d14026809b0986 0x1d1c1f483e10e86)) (q (w 0x1c2c2e7874f0026 0x131424085630e52 0x14f412b80050e5e 0x23141df873904b2) (w 0x68e27188f280d7 0x6b637b86f50fd1 0x5c418e80070295 0x221409087eb03a6))))) (q (q (q (q (w 0x1314240853d0ac6 0x6ce098876e8297 0x1d2203fc3e500fd 0x1ac0dfc8c507ca) (w 0x3b41e387e28387 0x65438d40ed81ee 0x62407685ff0f92 0x90c29740ed8e5e)) (q (w 0x240dd83810b1e 0xc7419082d50346 0xfbc1fb89650296 0x64c25680050a7a) (w 0x12042b184c5095e 0x4c603988c50262 0x225a0c9c35112c9 0x2401383810486))) (q (q (w 0xc840d181070376 0x12c409f818f063a 0x1314240853d0ac6 0x9e1fb83ef000a) (w 0x6e447983370345 0xfdc0a58027102a 0x1426284810a7a 0x9e46281310366)) (q (w 0x1c083831f0005 0x76429e81930016 0xfbc262848110f2 0x111c0cd400387ee) (w 0x6240ac86fc820f 0x19ec07b800f0136 0x130c0d386290c06 0x1d0c09d872f009a)))) (q (q (q (w 0x57c23b870b0e52 0x176c24782bf0666 0x14f42dc881109c2 0x3e1fb83ef077e) (w 0x1c2c04181ad01d9 0x49c19b848f02be 0x16c04088e700ea 0x1a404483810012)) (q (w 0x16bc23884550a5e 0xc8c019800f08de 0x5cc1218247020e 0xfdc00184b1110e) (w 0x21e40a6874907de 0x14f42b1802703b2 0x70c46284c50902 0x1ce4002806b0e9e))) (q (q (w 0x1ce412c81c30e8e 0x1600987468007 0x1ce412b81c30006 0x3e1b1847a8007) (w 0x231a013c2590e15 0x9743974033889e 0x1a62a087e080b7 0x77a035c15d00a9)) (q (w 0xf841c94075888a 0x20c2040c53f06ea 0x68410f40898026 0x193432189550476) (w 0x14dc0fe80c30abe 0x6c13d889081db 0x225a083c53b08ae 0x8d2093c5890422))))))) (q (q (q (q (q (q (w 0x1d2208bc239022e 0x11d2098c70b03da 0x4418413f8042 0xfac1fa87470e8a) (w 0x4c63858131118a 0x1cba0a5c1e50241 0x1224116406980d2 0x5362da87850a52)) (q (w 0xc8a007c159001d 0x56400786cd022a 0x1204035816e822b 0x1314240814a80d7) (w 0x4dc02081668297 0x52c0b68225112e 0x1504035831f0702 0x120412e80550016))) (q (q (w 0x158c001822f098a 0x137411383cc8017 0x13cc0ea40418f7a 0x48411380b90b3e) (w 0x2c486804105aa 0xc1178055000e 0x13142b184810a82 0x4cc3a2400784ba)) (q (w 0x1d241f287468017 0x1e00380728083 0x1a02ac04100d1 0x17041cf806907ee) (w 0x1d1402a80010e9e 0x1d22003c7490e5e 0x1e034800707de 0x20c400340558b92)))) (q (q (q (w 0x1c2c684f1016e 0x1a02ac0550ea2 0xc8a035c7470112 0x137400d85e903b2) (w 0x158c2e7874f044a 0x1204003872f0a82 0x1b8415f8121110a 0x154026871b0e8a)) (q (w 0x1ac1f080070262 0x15602d872900d2 0x1d52003c5cf000d 0x1d6a035c3f307c2) (w 0x1ae035875307d2 0x154039c3e90e85 0xe0c3a7800b00d2 0xfcc3ac400b800e))) (q (q (w 0x2c03580130ec2 0x1e003805500d2 0x39c10a81390005 0x12005c0070262) (w 0x74442405580e6 0x1c4200ec4c50902 0x1b41d984df030e 0x14ec18f87d9003a)) (q (w 0x141f0805505f6 0x21c29684c50902 0x1c10a82130012 0xc8a004c003045e) (w 0x14ec2948009033e 0x13743c785e88013 0x158c004801b0646 0x1d2400284810a76))))) (q (q (q (q (w 0xc8a004c00507ca 0x49426e84f9020e 0xc117856311e6 0x120429d8007042a) (w 0x6e0de81bb098a 0x41c27c858d0e91 0x6f424083e50ac6 0x49a00ec0050012)) (q (w 0x52c0b5800d06fa 0x6c0c5801d0646 0x26002853b0012 0x76400dc5e90e91) (w 0x26002800907ca 0x76326860301e5 0x6d2004c0091189 0x141c31e877b014e))) (q (q (w 0x1561e381fd025a 0xfa41fb85cf0ec9 0x1a600488c50e9e 0xfcc1fb80890eb9) (w 0x3f43a4406b918a 0xefc098800300d6 0x24462874f07ee 0x20c2034c069000e)) (q (w 0x1ae3a381bf0012 0x1b6078863f0231 0x5cc2fc801f0031 0x8ec1468289054e) (w 0x27402a819d01da 0x1e9c3a2809b0122 0x1a40fe8563092a 0x1ac061855f073e)))) (q (q (q (w 0x1c29b80030262 0xd2c0bc40038e52 0x1d0a003c00f08ea 0x1204001400f80d2) (w 0x1b2001c4cd0332 0xc0054019827a 0x173c3a4800f0b82 0x22e2001c0090e9e)) (q (w 0x940974009804a 0x1d42005c51901ea 0x374006400f8b82 0x159439a401f81ae) (w 0x1561f28474804b 0xc2b08447032d 0x177c30c801680d3 0x1ae0ef8080802f))) (q (q (w 0x116c2d083510fcd 0xb4c253406d8ad6 0x21e056872e80e7 0x226190845703a1) (w 0x1cba048c0cb01c5 0x294397409d8a96 0x29e057872e814b 0x98a056c54d0e5d)) (q (w 0x8540b840af842a 0x2e61de872e816f 0x14206bc7bf0e5d 0x6143974051842a) (w 0x1f603e872e81bb 0x1cba058c2150161 0x7f445240e3829a 0x126024804e81db)))))) (q (q (q (q (q (w 0x1a5a00ec01d0475 0x40a027c3c706d6 0x1f7a07ac3dd06ea 0xbc06b807d0a56) (w 0xbe06e830f0626 0x142a03ec1bd053d 0x43a740d78a0a 0x1f243d6810c8003)) (q (w 0x5a432f40dd8a72 0x87c0b081630a22 0xd401b40fd8436 0x2e4052800c806b) (w 0x5dc0bf400d921e 0x29622d81de806f 0x42a036c06d00d5 0x2cc17c40b98ac2))) (q (q (w 0x962b283e5004a 0xed423980c90225 0xc8401240b38a4e 0xf8c46140258006) (w 0x2e629d80b88193 0x147422581750165 0xacc2b941038a4e 0x24fa070c0e1031a)) (q (w 0x8040b180fd02fa 0x86c284851103fe 0x1e5207ec4bd043e 0xf9422682490f0a) (w 0x9240ab8872820f 0x41e00183e5020e 0x42e2818513105d 0x1ca2086c3c30221)))) (q (q (q (w 0x116c191411189a2 0x13c000411388ae 0x48600181aa809f 0x2322044c56b0111) (w 0x14e407641258006 0x3461e880d081db 0x2a003c159000d 0x6e403e400b8a2e)) (q (w 0x2ce28e80b280fb 0x1ca2093c1f90e51 0x16c394412f84ae 0x2de0cc80b680b7) (w 0x2ba02cc19900b1 0x2b407140af8332 0x12340e980b6815b 0xc3a540b78922))) (q (q (w 0x1b61ba806c81c7 0xeea098c34f0775 0x2da016c2eb005a 0xdd409840b78a56) (w 0x4ce1b981dc8263 0x133c16480b70291 0x113405140b78a7e 0x15c00987470ad6)) (q (w 0x48c47140139092 0xad202bc56b089a 0xd4402b40138026 0xdd41ee80e90b76) (w 0xaac0d84057889a 0x232c43d83b481d3 0x15ac2dc85bb0a4e 0xd8c1af83228247))))) (q (q (q (q (w 0x43e05e810e826f 0x4e642b81410e15 0x45c15182a70c61 0x1e62b58078822f) (w 0xd3401e812700b9 0x22e42dc85b500ca 0x1962a4807280bb 0x2e42c281a50225)) (q (w 0x2c41ef813080e7 0xf8441d889b00a2 0x1462b2800306ea 0x1d2058c1110da1) (w 0x2cc09240758896 0x1a42268473018e 0x3fe08180fe818f 0x31e1f28003018d))) (q (q (w 0x4a401a80e111fd 0xedc1ae85270a5a 0x113c06f84730772 0x14ec1f285650006) (w 0x2c43a7403580fe 0x33403f806a8163 0x7bc03a808080d7 0x1d24211874e80eb)) (q (w 0x3f2070c74501bf 0x17fc2fe87c90d72 0x1cc3a8410382c2 0x20422b80a48227) (w 0x44c3a880e103de 0x3d2008c74d0022 0x112040c4450896 0x159405840458586)))) (q (q (q (w 0x296008874d07ca 0x294058c0c7001d 0x167a052c0110e9a 0x3f414283cd01fe) (w 0x17f43e486b903ae 0xf6402680f70bfe 0x1d1429c870b0e86 0x1c6c4a5813d0192)) (q (w 0x1d2c38583e500a2 0x1c8c03f853b0006 0x1463a780af006a 0xf6426c86e301ed) (w 0x2cc3a2859b0136 0x1d2c27383e503de 0x14ec06387510006 0x40a059c74300fe))) (q (q (w 0xf3407b8867050a 0x137429c809b07b2 0x112c04083230e8a 0x12ec3a1835b0166) (w 0x11c03f80030e96 0x1be442580830192 0x2bc01a8051022a 0xd638583e50e9e)) (q (w 0x443a680a50162 0x6a40258742808f 0x1fcc325862702ca 0x12ec2aa817b0556) (w 0x10ac03a87448097 0x1c8c3bd80e880a3 0x149c07680d30c7a 0x13741e6859b050a))))))))) (q (q (q (q (q (q (q (w 0x33439c87450646 0x14ec03f825900d6 0x38c2b280510e9e 0x1c6c3cc80c70ea2) (w 0x212c025872280a3 0x454019806b8df2 0x96439c80c70ea2 0x38c008879900a2)) (q (w 0x46023874d07d6 0xce16181910089 0x1d341cf85e90081 0x2ec01f80ee808b) (w 0xa14049403f85be 0x1be402e8826808f 0x5040a381390e46 0x169c2b280030276))) (q (q (w 0x137c01e40518b0a 0x1760958890807b 0x169c03ac8570171 0x1f241b780168127) (w 0x43c05e85ff105e 0x4bc39c40178a72 0xcc049803f002e 0x1d1400180770e96)) (q (w 0x1441ac874d0022 0x1143a683e1077e 0x26c3a240179062 0x1c2c3a683e1002e) (w 0x1d341cf80410e86 0x17fc02380dc802f 0xce04d804d01ee 0x50409c805d0e45)))) (q (q (q (w 0x14ec2d387450066 0xf841df870b0067 0x5c02087431062 0x1d34008839f008a) (w 0xfe0888804802f 0x10600b874d0aca 0x17a4044806d0065 0x1b2019c3db0006)) (q (w 0xcc41840458112 0x1d3400880410e16 0x79a008c743002e 0xd2019c1810102) (w 0x1043a4874d0b22 0x3c3a740358022 0x443a44035806a 0x48c08380ae8023))) (q (q (w 0xd40088003089a 0x463a680170082 0x212c02540178f36 0x56c03540358df2) (w 0x106001874b02a6 0x10bc0e481370069 0x1af437980d70b5a 0xaac0d8864b0c9e)) (q (w 0x5ec02082e70e46 0x155427382590e72 0x1c41f587510e96 0x1d3400d80250006) (w 0x20c200dc0170022 0x4fa012c74900e6 0x3e402a4035889a 0x3b2020c44d00f6))))) (q (q (q (q (w 0x1d140d8828f0f56 0x1043a58739006a 0x96415080790e9e 0x94226800b0246) (w 0x4400d83eb0006 0x1d340b280170e9a 0x4604a80188017 0x35200bc5190739)) (q (w 0x14440b181610d72 0x12408e80fb0bfa 0x25425e804d0286 0xdc2504019851e) (w 0x1a3c28886bb0bd6 0x10ac027809f01ba 0xdac04d8539051e 0xa3c008401b8002))) (q (q (w 0x1694014821e8023 0x3cc2ff85fd0f92 0xa628083a6804b 0x1d24418800b0009) (w 0x16002874e806b 0x2c3a340378016 0xdc427484428083 0x442e083a90d4a)) (q (w 0x94099892901b6 0x1dc3a583d105b6 0x14dc03080c30e86 0x25408c863d0b4a) (w 0x1ce42328003051e 0xd4020874d006e 0x3f421780288023 0x1f242d286b908e6)))) (q (q (q (w 0x17fc2fe816106ae 0x4ec07b80fb0116 0x2a414280c50696 0xf44026855b05b6) (w 0x1dc3a5812f00c6 0x1d141f787a70e86 0x159c00180010e9e 0x11e097874c8053)) (q (w 0x1d4403481371179 0x1c8c3a283ef0b82 0x30405f86f90036 0x156c16d80250032) (w 0x1d0c3a583d1009a 0x14dc001804700e2 0x2540208029051e 0x4601a80110e9a))) (q (q (w 0x1c8a00bc0170b69 0xa8406584e51156 0x1ae40d881510212 0x16200cc55b0ef6) (w 0x19c067810106be 0xe6200dc1530fb6 0x6c1a682d30f0a 0x6e22883fb0fb6)) (q (w 0x1af408484e5002d 0x1c8c06581510c96 0x6dc19184510036 0x6431e8119011a) (w 0x17043a8856100d2 0x1dc147855b0f66 0x1d1c3a182db0006 0x1c2c1fd80e30016)))))) (q (q (q (q (q (w 0x5e01a874d0022 0x7f400b810d0e89 0x2c3a387430e72 0x1d340088027006e) (w 0x170402987508023 0x443a6801787ee 0x4b2008c037006a 0xb6c29b87930b2e)) (q (w 0x46008871a8037 0x242012c0ab016d 0x1ebc0e2402983fa 0xd41f7853f0b82) (w 0x60a023c74d006e 0x1c39186f90106 0xb6c2e08751023e 0x38c1f783d1009a))) (q (q (w 0x4400587470e86 0x11c0388035006e 0x1c8a003c74d0006 0x1f4c38540298052) (w 0x143c1d8842f08ea 0x193435e87f70dd6 0x1c8c06581510c96 0xb6c2e08751023e)) (q (w 0x38c2ad83ef08ca 0xc03887430056 0x2c02380070e8e 0x4401a874d006e) (w 0x1c0128046800f 0x4401a874d07de 0x26c00d40078e8a 0x1043a680e30e72)))) (q (q (q (w 0x1ecc0978037000e 0xda00dc7430e9a 0x1d3401a801b002e 0x5c0378738802f) (w 0x6c021873a8037 0x1c00b804101c6 0x115400a401b8e9a 0x3ac2e087230ea2)) (q (w 0xc06880b5017e 0x104071801b0e86 0xd401b80110e9a 0xc1200ac017000e) (w 0x19d41ab8137011e 0x1a400c84550392 0xa42e080210ea2 0x38c16d87390e16))) (q (q (w 0x1d1c3a183c3004e 0xc0058071002a 0xdc008811b0e9a 0x2e00b8007006a) (w 0x38c39c809b0209 0x2c00b800702aa 0x1e02080350e9a 0x1c2c010814f001d)) (q (w 0x1d3400580070236 0x4c01a80370022 0xc42005c80f000f 0x3417584cf005a) (w 0x1c2b283e10592 0x3e0538064801b 0x274322803d0b39 0xc0224011800e))))) (q (q (q (q (w 0xcc48f4015801a 0x66009874c802f 0x561f080150bd1 0x6400a80170e91) (w 0x1c02d40158e9e 0x5600a8004802f 0x1da2007c007001d 0x1f4408401b8102)) (q (w 0x15e4004803b015a 0x21c2b283e100ae 0x4840f183510006 0x16c00c4009800e) (w 0x170400a4021800e 0x9e2e78014804b 0x1d440f3801f0011 0x164404e80810036))) (q (q (w 0x3c0068565002a 0x26003801907c2 0x9400480270e91 0xe41ae40098e8e) (w 0x6416484cf005e 0x8c00c400d800e 0x343a4400f800e 0x15d41c187430f3e)) (q (w 0x24007806f0032 0xc3a580270042 0x640a287390032 0x42c0e64009800e) (w 0x5943a3400d81e2 0x185c08b40018002 0x189c06c80310382 0x17f430080990ef6)))) (q (q (q (w 0x2f40d7800d1056 0x12f40bd804d0aba 0x2c0fa400d800e 0x243a240158e16) (w 0x1c02d81f48037 0x6c2e78000803f 0x8603980de8003 0x361ea81410019)) (q (w 0x15843a780a10021 0x1c8c2e780070ea2 0x1d1c010800d10ae 0x11943a8874300de) (w 0x46c2e480010036 0x1d1c03a88308023 0x1d0c212806f001a 0x6c00887510e36))) (q (q (w 0x7c3a585c90002 0x1ce400a81f50006 0x1e00381448003 0x362b283e5007d) (w 0x62008c0010e91 0x72006c011001a 0x128c28882d710d2 0x4dc35f4015893e)) (q (w 0x18ac07b805f0276 0x25c00a86c10c0a 0x39c22788c70e36 0xf640bd807f07ca) (w 0x1c6a00ac743009a 0x1df409e8083022a 0xf6402680150e46 0x5ec27384bb0e86))))))) (q (q (q (w 0x1d343a583e50192 0x4c00787450e9e 0x4400685590012 0x340018018801b) (w 0x1704002400d8b82 0x28c0424005801a 0x15ac22680050ee6 0x1d2400987670ee6)) (q (w 0x392000c0050002 0x60048001073e 0x143a84009802e 0x40638010800b) (w 0x2c385400d800a 0x1bc3a3400b8002 0x158409a874b0e86 0x2c00880050006))) (q (w 0x1ce40048001001a 0x400380188003 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h64 h92 h96 h110 h114 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2273,Z3436⟩,⟨(R u65 Z441 65),(R u85 Z1493 85),(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨Z613,Z1839,(R u57 Z2917 57),Z3918⟩,⟨(R Z959 u17 17),(R Z2112 u97 97),(R u57 Z3124 57),(R Z959 u17 17)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1312 u28 28),Z2340,Z3506⟩,⟨Z479,Z1553,Z2618,Z3749⟩,⟨Z698,(R u101 Z1895 101),(R u121 Z2937 121),Z3954⟩,⟨Z1001,Z2179,(R (R Z3208 u110 110) u128 128),Z1001⟩⟩,⟨⟨Z151,(R u92 Z1368 92),Z2401,Z3568⟩,⟨Z521,Z1723,(R u56 Z2665 56),Z3792⟩,⟨Z784,(R u37 Z1969 37),(R u121 Z2976 121),Z4063⟩,⟨(R u21 Z1077 21),Z2224,(R u64 (R u56 Z3266 56) 64),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z326 u5 5),(R u92 Z1440 92),Z2429,Z3620⟩,⟨Z558,Z1782,(R u114 Z2798 114),Z3866⟩,⟨Z894,Z2048,(R u121 Z3026 121),Z4122⟩,⟨Z1154,Z2252,Z3327,Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1265 121),(R u37 Z2284 37),Z3449⟩,⟨(R u65 Z450 65),Z1507,(R u114 Z2583 114),Z3707⟩,⟨Z645,Z1845,(R u57 Z2922 57),Z3924⟩,⟨Z971,Z2139,(R u121 Z3138 121),Z971⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1326 92),Z2347,Z3514⟩,⟨Z501,Z1571,Z2636,Z3756⟩,⟨(R Z720 u110 110),(R u37 Z1907 37),(R u121 Z2941 121),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z1014 u28 28),Z2192,Z3227,(R Z1014 u28 28)⟩⟩,⟨⟨Z159,(R u92 Z1373 92),Z2412,Z3574⟩,⟨Z530,(R u114 Z1752 114),(R u114 Z2677 114),Z3825⟩,⟨(R Z800 u32 32),(R u101 Z1985 101),(R u121 (R u114 Z2980 114) 121),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u21 Z1083 21),Z2228,(R u64 (R u56 Z3272 56) 64),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1449 21),Z2439,Z3641⟩,⟨Z566,Z1799,(R u56 Z2812 56),Z3872⟩,⟨(R u114 Z922 114),Z2064,(R u121 Z3036 121),Z4131⟩,⟨(R u85 Z1168 85),Z2257,Z3337,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R u37 Z2291 37),Z3475⟩,⟨Z466,(R Z1524 u32 32),(R u114 Z2591 114),Z3716⟩,⟨Z657,Z1868,(R u57 Z2927 57),Z3931⟩,⟨Z981,Z2152,Z3158,Z981⟩⟩,⟨⟨(R u65 Z126 65),Z1355,Z2383,Z3521⟩,⟨Z506,Z1595,Z2644,Z3765⟩,⟨Z744,(R u37 Z1913 37),(R u57 Z2949 57),Z4039⟩,⟨(R u21 Z1044 21),Z2196,Z3252,(R u21 Z1044 21)⟩⟩,⟨⟨Z173,(R u92 Z1423 92),Z2416,Z3589⟩,⟨Z543,(R u114 Z1757 114),(R u114 Z2688 114),Z3833⟩,⟨Z807,(R u101 Z1996 101),(R u57 Z3002 57),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u85 Z1108 85),Z2232,(R u64 (R u56 Z3281 56) 64),(R u85 Z1108 85)⟩⟩,⟨⟨Z377,(R u21 Z1462 21),Z2468,Z3649⟩,⟨(R Z588 u28 28),Z1810,Z2850,Z3885⟩,⟨(R Z930 u81 81),(R u57 Z2076 57),(R u121 Z3040 121),Z4153⟩,⟨(R u56 Z1189 56),Z2262,Z3384,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1305,(R Z2325 u110 110),Z3495⟩,⟨Z474,Z1545,Z2610,Z3724⟩,⟨(R Z670 u69 69),(R u37 Z1879 37),(R u121 Z2931 121),Z3944⟩,⟨Z989,Z2167,Z3193,Z989⟩⟩,⟨⟨Z139,(R Z1364 u28 28),Z2394,Z3543⟩,⟨Z516,Z1599,(R u56 Z2653 56),Z3784⟩,⟨Z775,(R u101 Z1938 101),(R u57 Z2956 57),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u85 Z1060 85),Z2219,(R Z3260 u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨Z190,(R u92 Z1430 92),Z2424,Z3604⟩,⟨Z554,Z1770,Z2753,Z3861⟩,⟨Z818,(R u56 Z2028 56),(R u57 Z3012 57),Z4112⟩,⟨(R u21 Z1130 21),Z2238,Z3321,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u85 Z1481 85),(R Z2486 u128 128),Z3656⟩,⟨(R u92 Z597 92),(R Z1814 u97 97),(R (R Z2856 u117 117) u120 120),(R (R Z3903 u32 32) u96 96)⟩,⟨Z944,(R u121 Z2100 121),(R Z3099 u128 128),Z944⟩,⟨Z1220,Z2267,Z3408,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1248 57),Z2274,Z3437⟩,⟨(R u65 Z443 65),Z1496,(R u114 Z2573 114),Z3666⟩,⟨Z619,Z1842,(R u57 Z2918 57),Z3919⟩,⟨(R Z962 u17 17),Z2117,(R Z3129 u53 53),(R Z962 u17 17)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1314 u28 28),Z2341,Z3508⟩,⟨Z480,Z1565,Z2619,Z3752⟩,⟨Z700,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2938 121),(R (R Z3966 u32 32) u96 96)⟩,⟨Z1005,Z2187,(R Z3209 u110 110),Z1005⟩⟩,⟨⟨Z155,(R u92 Z1369 92),Z2406,Z3569⟩,⟨Z522,Z1727,(R u56 Z2666 56),Z3817⟩,⟨Z788,(R u37 Z1970 37),(R u121 (R u114 Z2977 114) 121),(R (R Z4067 u32 32) u96 96)⟩,⟨(R u21 Z1078 21),Z2225,(R u64 Z3267 64),(R u21 Z1078 21)⟩⟩,⟨⟨Z332,(R (R u92 Z1441 92) u96 96),Z2430,Z3632⟩,⟨Z561,Z1785,(R (R Z2803 u117 117) u120 120),Z3868⟩,⟨Z897,Z2052,(R u121 Z3027 121),Z4123⟩,⟨(R u85 Z1159 85),Z2254,Z3328,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),(R u37 Z2285 37),Z3458⟩,⟨Z455,Z1517,(R u114 Z2586 114),Z3708⟩,⟨Z647,Z1846,(R u57 Z2923 57),(R (R Z3925 u32 32) u96 96)⟩,⟨Z972,Z2140,(R u121 Z3143 121),Z972⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1328 92),Z2348,Z3515⟩,⟨Z503,Z1572,Z2639,Z3757⟩,⟨(R Z723 u110 110),(R u37 Z1910 37),(R u121 Z2942 121),Z4022⟩,⟨(R Z1015 u28 28),Z2193,Z3231,(R Z1015 u28 28)⟩⟩,⟨⟨Z160,(R u92 Z1375 92),Z2413,Z3577⟩,⟨Z531,Z1753,Z2681,Z3829⟩,⟨(R Z801 u32 32),(R u101 Z1986 101),(R u121 (R u114 Z2981 114) 121),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u21 Z1084 21),Z2229,(R u64 (R u56 Z3275 56) 64),(R u21 Z1084 21)⟩⟩,⟨⟨Z360,(R u21 Z1452 21),(R u64 Z2451 64),Z3642⟩,⟨Z567,Z1800,(R u56 Z2813 56),Z3875⟩,⟨(R u114 Z925 114),(R u57 Z2067 57),(R u121 Z3037 121),Z4138⟩,⟨(R u85 Z1170 85),Z2259,Z3339,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1282 u81 81),(R u101 Z2316 101),Z3488⟩,⟨Z469,Z1533,(R u114 Z2592 114),Z3718⟩,⟨Z660,Z1870,(R u57 Z2928 57),Z3938⟩,⟨Z982,(R Z2164 u110 110),(R u64 Z3161 64),Z982⟩⟩,⟨⟨(R u65 Z127 65),Z1358,Z2387,Z3522⟩,⟨Z509,Z1596,Z2646,Z3769⟩,⟨Z751,(R u101 Z1932 101),(R u57 Z2950 57),Z4040⟩,⟨(R u21 Z1046 21),Z2201,Z3257,(R u21 Z1046 21)⟩⟩,⟨⟨Z176,(R u92 Z1424 92),Z2417,Z3596⟩,⟨Z545,(R u114 Z1758 114),(R u114 Z2689 114),Z3854⟩,⟨Z810,(R u101 Z1998 101),(R u57 Z3003 57),Z4103⟩,⟨(R u85 Z1109 85),Z2233,Z3317,(R u85 Z1109 85)⟩⟩,⟨⟨Z400,Z1470,(R (R Z2482 u110 110) u128 128),Z3651⟩,⟨(R Z589 u28 28),Z1811,Z2851,Z3886⟩,⟨Z936,(R u57 Z2080 57),(R u121 Z3041 121),Z4166⟩,⟨Z1194,Z2263,Z3385,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1309 u28 28),Z2330,Z3496⟩,⟨Z475,Z1546,Z2613,Z3742⟩,⟨Z671,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2933 121),(R (R Z3946 u32 32) u96 96)⟩,⟨Z990,(R Z2168 u110 110),(R (R Z3205 u110 110) u128 128),Z990⟩⟩,⟨⟨Z141,(R Z1365 u28 28),Z2395,Z3560⟩,⟨Z517,(R Z1600 u96 96),(R u56 Z2654 56),Z3786⟩,⟨Z777,(R u101 Z1941 101),(R u121 Z2973 121),Z4053⟩,⟨(R u85 Z1062 85),Z2220,(R Z3261 u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨Z191,(R u92 Z1434 92),Z2425,Z3610⟩,⟨Z555,Z1773,(R (R Z2778 u50 50) u53 53),Z3862⟩,⟨Z821,(R u56 Z2030 56),(R u57 Z3013 57),Z4114⟩,⟨(R u21 Z1131 21),Z2241,Z3322,(R u21 Z1131 21)⟩⟩,⟨⟨Z429,(R u85 Z1484 85),(R (R Z2487 u110 110) u128 128),Z3658⟩,⟨(R u92 Z601 92),Z1818,(R u56 Z2882 56),Z3906⟩,⟨Z945,(R u121 Z2102 121),(R u57 Z3111 57),Z945⟩,⟨Z1235,Z2268,Z3412,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1251 57),Z2276,Z3439⟩,⟨(R u65 Z447 65),Z1500,(R u114 Z2579 114),Z3668⟩,⟨(R Z640 u5 5),Z1843,(R u57 Z2919 57),Z3922⟩,⟨Z968,Z2135,(R u121 Z3132 121),Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1316 92),Z2342,Z3509⟩,⟨Z495,Z1566,Z2626,Z3753⟩,⟨Z703,Z1905,(R u121 Z2939 121),Z3970⟩,⟨(R Z1011 u28 28),Z2188,(R (R Z3210 u110 110) u128 128),(R Z1011 u28 28)⟩⟩,⟨⟨Z156,(R u92 Z1370 92),Z2409,Z3570⟩,⟨Z525,(R (R Z1735 u33 33) u50 50),(R u114 Z2675 114),Z3820⟩,⟨Z790,(R u37 Z1972 37),(R u121 Z2978 121),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u21 Z1081 21),Z2226,(R u64 (R u56 Z3269 56) 64),(R u21 Z1081 21)⟩⟩,⟨⟨Z335,(R (R u92 Z1445 92) u96 96),Z2435,Z3637⟩,⟨Z563,(R Z1788 u33 33),Z2806,Z3870⟩,⟨(R (R Z906 u17 17) u50 50),Z2055,(R u121 Z3028 121),Z4124⟩,⟨(R u85 Z1166 85),Z2255,Z3331,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1274 121),(R u37 Z2287 37),Z3469⟩,⟨Z459,Z1518,(R u114 Z2588 114),Z3713⟩,⟨Z648,Z1850,(R u57 Z2925 57),Z3928⟩,⟨Z979,Z2141,(R u121 Z3144 121),Z979⟩⟩,⟨⟨(R u65 Z116 65),Z1339,Z2353,Z3517⟩,⟨Z504,(R Z1577 u32 32),Z2641,Z3762⟩,⟨Z734,(R u37 Z1911 37),(R u121 Z2944 121),Z4024⟩,⟨(R u92 Z1017 92),Z2194,Z3237,(R u92 Z1017 92)⟩⟩,⟨⟨Z161,Z1393,Z2414,Z3578⟩,⟨Z532,(R u114 Z1754 114),Z2682,Z3830⟩,⟨(R Z802 u32 32),(R u101 Z1987 101),(R u121 Z2982 121),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u85 Z1103 85),Z2230,(R u64 Z3276 64),(R u85 Z1103 85)⟩⟩,⟨⟨Z370,(R u21 Z1456 21),Z2457,Z3644⟩,⟨(R Z586 u28 28),Z1801,(R Z2832 u53 53),Z3881⟩,⟨(R u114 Z927 114),(R u57 Z2070 57),(R u121 Z3038 121),Z4139⟩,⟨(R u85 Z1171 85),Z2260,Z3341,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,(R u101 Z2317 101),Z3489⟩,⟨Z471,Z1536,Z2594,Z3721⟩,⟨(R Z665 u69 69),(R u37 Z1873 37),(R u57 Z2929 57),Z3939⟩,⟨(R Z983 u81 81),(R Z2165 u110 110),Z3168,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1362 u28 28),Z2388,Z3524⟩,⟨Z512,Z1597,Z2647,Z3773⟩,⟨Z771,(R u101 Z1934 101),(R u57 Z2952 57),Z4041⟩,⟨(R u21 Z1050 21),Z2217,(R Z3258 u128 128),(R u21 Z1050 21)⟩⟩,⟨⟨Z182,(R u92 Z1428 92),Z2418,Z3598⟩,⟨Z550,(R Z1760 u97 97),Z2693,Z3858⟩,⟨Z812,(R u101 Z2000 101),(R u57 Z3010 57),Z4104⟩,⟨(R u85 Z1111 85),Z2236,Z3318,(R u85 Z1111 85)⟩⟩,⟨⟨Z401,(R u85 Z1475 85),(R (R Z2484 u110 110) u128 128),Z3652⟩,⟨(R Z590 u28 28),(R Z1812 u97 97),Z2852,Z3895⟩,⟨Z941,(R u121 Z2093 121),Z3052,Z4167⟩,⟨(R u56 Z1195 56),Z2265,Z3399,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1310 u28 28),Z2335,Z3500⟩,⟨Z477,(R Z1547 u96 96),Z2615,Z3745⟩,⟨Z681,(R u101 Z1889 101),(R u121 Z2935 121),Z3950⟩,⟨Z992,(R Z2169 u110 110),(R Z3206 u128 128),Z992⟩⟩,⟨⟨Z149,(R Z1366 u28 28),Z2399,Z3563⟩,⟨Z518,(R Z1601 u96 96),Z2657,Z3787⟩,⟨Z778,(R u37 Z1959 37),(R u121 (R u114 Z2974 114) 121),Z4056⟩,⟨(R u85 Z1066 85),Z2221,(R Z3262 u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R u92 Z1435 92),Z2427,Z3612⟩,⟨Z556,Z1774,(R u114 Z2796 114),Z3863⟩,⟨(R Z824 u96 96),Z2042,(R u57 Z3014 57),Z4115⟩,⟨(R u21 Z1140 21),Z2250,Z3323,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z434 65),(R u85 Z1487 85),Z2488,Z3661⟩,⟨(R u92 Z603 92),Z1819,(R u57 Z2914 57),Z3907⟩,⟨Z946,(R u121 Z2106 121),(R u57 Z3117 57),Z946⟩,⟨(R u57 Z1239 57),Z2269,Z3432,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1256 u17 17),(R u37 Z2278 37),Z3446⟩,⟨(R u65 Z449 65),Z1506,(R u114 Z2580 114),Z3670⟩,⟨(R Z642 u5 5),Z1844,(R u57 Z2921 57),Z3923⟩,⟨Z969,Z2138,(R u121 Z3137 121),Z969⟩⟩,⟨⟨(R u1 Z102 1),(R u92 Z1325 92),Z2346,Z3512⟩,⟨Z498,Z1570,Z2630,Z3754⟩,⟨(R Z719 u110 110),(R u37 Z1906 37),(R u121 Z2940 121),Z3979⟩,⟨(R Z1013 u28 28),Z2191,Z3211,(R Z1013 u28 28)⟩⟩,⟨⟨Z158,(R u92 Z1372 92),Z2411,Z3572⟩,⟨Z528,(R u114 Z1750 114),(R u114 Z2676 114),Z3823⟩,⟨Z795,(R u37 Z1973 37),(R u121 Z2979 121),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u21 Z1082 21),Z2227,(R u64 Z3270 64),(R u21 Z1082 21)⟩⟩,⟨⟨Z344,(R (R u92 Z1446 92) u96 96),(R u64 Z2438 64),Z3639⟩,⟨Z565,Z1797,(R u56 Z2811 56),Z3871⟩,⟨(R (R Z908 u17 17) u50 50),(R Z2060 u120 120),(R u121 Z3029 121),Z4130⟩,⟨(R u85 Z1167 85),Z2256,Z3335,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1277 121),(R u37 Z2290 37),Z3470⟩,⟨Z463,Z1519,(R u114 Z2589 114),Z3715⟩,⟨Z651,Z1865,(R u57 Z2926 57),Z3929⟩,⟨Z980,Z2143,(R Z3155 u117 117),Z980⟩⟩,⟨⟨(R u65 Z118 65),Z1341,Z2382,Z3519⟩,⟨Z505,Z1592,Z2642,Z3763⟩,⟨Z743,(R u37 Z1912 37),(R u121 Z2945 121),(R (R Z4035 u32 32) u96 96)⟩,⟨Z1038,Z2195,Z3251,Z1038⟩⟩,⟨⟨Z163,(R u92 Z1422 92),Z2415,Z3579⟩,⟨Z539,(R u114 Z1755 114),(R u114 Z2687 114),Z3832⟩,⟨Z804,(R u101 Z1995 101),Z2999,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1107 85),Z2231,(R u64 (R u56 Z3278 56) 64),(R u85 Z1107 85)⟩⟩,⟨⟨Z376,(R u21 Z1461 21),Z2466,Z3645⟩,⟨Z587,Z1808,Z2849,Z3883⟩,⟨(R u114 Z929 114),(R u57 Z2074 57),(R u121 Z3039 121),Z4140⟩,⟨Z1188,Z2261,Z3351,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1296,(R u101 Z2320 101),Z3491⟩,⟨Z472,Z1544,Z2606,Z3722⟩,⟨(R Z669 u69 69),(R u37 Z1875 37),(R u121 Z2930 121),Z3940⟩,⟨(R Z985 u81 81),(R Z2166 u110 110),(R u64 Z3174 64),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1363 u28 28),Z2389,Z3525⟩,⟨Z513,Z1598,(R u56 Z2652 56),Z3774⟩,⟨Z772,(R u101 Z1937 101),(R u57 Z2953 57),Z4043⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2218,(R Z3259 u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z187,(R u92 Z1429 92),Z2420,Z3601⟩,⟨Z551,Z1765,(R Z2698 u120 120),Z3859⟩,⟨Z816,Z2011,(R u57 Z3011 57),Z4107⟩,⟨Z1129,Z2237,Z3319,Z1129⟩⟩,⟨⟨Z403,(R u85 Z1478 85),(R (R Z2485 u110 110) u128 128),Z3653⟩,⟨(R Z591 u28 28),(R Z1813 u97 97),(R (R Z2855 u117 117) u120 120),Z3900⟩,⟨Z943,(R u121 Z2096 121),(R Z3076 u28 28),Z943⟩,⟨(R u56 Z1201 56),Z2266,Z3403,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨Z88,(R Z1311 u28 28),Z2336,Z3501⟩,⟨Z478,(R Z1550 u96 96),Z2616,Z3746⟩,⟨Z695,(R u101 Z1891 101),(R u121 Z2936 121),Z3952⟩,⟨Z995,Z2170,(R (R Z3207 u110 110) u128 128),Z995⟩⟩,⟨⟨Z150,Z1367,Z2400,Z3564⟩,⟨Z519,Z1712,(R u56 Z2664 56),Z3789⟩,⟨Z782,(R u37 Z1960 37),(R u121 Z2975 121),Z4058⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2223,(R u64 Z3265 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1436 92),Z2428,Z3613⟩,⟨Z557,Z1775,(R u114 Z2797 114),Z3864⟩,⟨Z883,Z2046,(R u57 Z3015 57),Z4121⟩,⟨(R u21 Z1142 21),Z2251,Z3325,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z437 65),(R u85 Z1490 85),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3663⟩,⟨(R u92 Z610 92),Z1822,(R u57 Z2916 57),Z3908⟩,⟨Z956,(R u121 Z2109 121),(R u57 Z3118 57),Z956⟩,⟨(R u57 Z1242 57),Z2271,Z3433,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
