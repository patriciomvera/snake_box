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
private def s2608870 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 417827) (lf 1925187) (lf 417827) (lf 417827)) (lf 98531217785703672605851654) (lf 1062977070576468132)) (node (node (lf 7379454317793297612932) (lf 3244383) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 1062963875027648652) (lf 140203773452495)) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (lf 9002857884217955877012) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 51129237069845) (lf 15033172003) (lf 51129237069845) (lf 51129237069845)) (lf 1135011022429913260) (lf 16846119067) (lf 1024121))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 138551887888456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 82209907429036952849055752) (lf 3260783) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702695) (lf 16040714383) (lf 974899)) (node (node (lf 87421443301511) (lf 86871887822876) (lf 87421443301511) (lf 87421443301511)) (lf 12282290327) (lf 48934106603545) (lf 16712016089)) (node (node (lf 846764701413179532) (lf 100066832859176) (lf 846764701413179532) (lf 846764701413179532)) (lf 69823216672799) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3260743) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 138552827412566) (lf 100617059360903) (lf 100617059360903)) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 5839167571) (lf 2056419)) (node (node (lf 13745439023113) (lf 138548935098396) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 136903762043093) (lf 2072701)) (node (node (lf 8191075032088930599054) (lf 109963242962996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 401441) (lf 123710025097375) (lf 3211543))) (node (node (node (lf 40134925950983) (lf 3342673) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879653543) (lf 16643981419) (lf 11879653543) (lf 11879653543)) (lf 1794253) (lf 2056427)) (node (node (lf 83417800140907063963435012) (lf 92368640737296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388627) (lf 102762974708232082422267924) (lf 16712114389)) (node (node (lf 10404369013426501156891) (lf 139648580960286) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33539064504349) (lf 136903761928345) (lf 1148555360443678942)) (node (node (lf 2214797329) (lf 126456051843126) (lf 2214797329) (lf 2214797329)) (lf 11953868503918561476612) (lf 1013431976446263456) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 16644595832) (lf 1466531) (lf 1466531)) (lf 118210990497927) (lf 1892455)) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (lf 90673421238059478307602444) (lf 6375989319) (lf 1076488969238724782)) (node (node (lf 47830836387863) (lf 13087473688) (lf 47830836387863) (lf 47830836387863)) (lf 34638307581975) (lf 118211661586583) (lf 16712130743)) (node (node (lf 51129237020685) (lf 1925155) (lf 51129237020685) (lf 51129237020685)) (lf 4228341791) (lf 51133398294557) (lf 8121098337))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 30239321546759) (lf 126458065109076) (lf 30239321546759) (lf 30239321546759)) (lf 99135164195684672269221896) (lf 1908841)) (node (node (lf 7674638247921714299016) (lf 3441009) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11745419407) (lf 62128917192777) (lf 811059)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (lf 16711606453) (lf 66526426882121) (lf 8389615707)) (node (node (lf 52231030448159) (lf 116559507521576) (lf 52231030448159) (lf 52231030448159)) (lf 140200551866527) (lf 52232909938719) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 15772418144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409680) (lf 14698586323) (lf 1859763)) (node (node (lf 10330573011789929414664) (lf 92369580261406) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 94905178124558541550665754) (lf 123709622509721) (lf 1139548161054703804)) (node (node (lf 8191210140077751713934) (lf 126455917625396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 581699) (lf 140202699579599) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 876589) (lf 17046683755) (lf 876589) (lf 876589)) (lf 1053962173398220994) (lf 16980484269)) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (lf 33538661834773) (lf 972894631594852500) (lf 16980549813)) (node (node (lf 102815008792731) (lf 12080930868) (lf 102815008792731) (lf 102815008792731)) (lf 8389107765) (lf 1794139) (lf 1148553160883421374)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 13490495621) (lf 123709555343520) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 29139809902597) (lf 17047249022) (lf 29139809902597) (lf 29139809902597)) (lf 127007486173319) (lf 108203214782563847118798886)) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 14027448519) (lf 7584161841)) (node (node (lf 47832446984211) (lf 123155503644696) (lf 47832446984211) (lf 47832446984211)) (lf 11437512780695877238806) (lf 9076798002144061571222) (lf 16577781975)) (node (node (lf 88521223397525) (lf 1335408) (lf 88521223397525) (lf 88521223397525)) (lf 8523341879) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99135754527527676485861384) (lf 66527500755017)) (node (node (lf 3422724115) (lf 3391859) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 123709085573265) (lf 2056437)) (node (node (lf 118208171532423) (lf 109961632350236) (lf 118208171532423) (lf 118208171532423)) (lf 12148088985) (lf 53332287332377) (lf 114248139091603012690067514)) (node (node (lf 86441664369572614550798358) (lf 11275165736) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551768223) (lf 105785658228184424664121374) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 139653010145376) (lf 26940786663461) (lf 26940786663461)) (lf 876621) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 14698569875) (lf 8389599349)) (node (node (lf 10268893321) (lf 109961766567966) (lf 10268893321) (lf 10268893321)) (lf 12819325107) (lf 136904298930389) (lf 139104597409980)) (node (node (lf 2214846489) (lf 138550545711156) (lf 2214846489) (lf 2214846489)) (lf 1630403) (lf 9371950412022486253726) (lf 3326235))) (node (node (node (lf 92918464454791) (lf 3473751) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433773) (lf 17046683760) (lf 1433773) (lf 1433773)) (lf 7315497029) (lf 1957999)) (node (node (lf 117110136316053) (lf 9664593936) (lf 117110136316053) (lf 117110136316053)) (lf 11363716799950764785700) (lf 1098997070629994644) (lf 2023543)) (node (node (lf 120409073901723) (lf 1335363) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 6376087635) (lf 8523849825)) (node (node (lf 88521223381137) (lf 14227767363) (lf 88521223381137) (lf 88521223381137)) (lf 7822338331541218279556) (lf 15906709731) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 12148088997) (lf 126457259802696) (lf 12148088997) (lf 12148088997)) (lf 8486430125394151096454) (lf 131407277777095)) (node (node (lf 113811198828687) (lf 3457383) (lf 113811198828687) (lf 113811198828687)) (lf 3154436111) (lf 14966972615) (lf 958547)) (node (node (lf 84022336846697872777953286) (lf 10201464856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282388647) (lf 1777753) (lf 13872496543863466164312)) (node (node (lf 103914654638229) (lf 16912769148) (lf 103914654638229) (lf 103914654638229)) (lf 34638576148511) (lf 105181121531399715726917660) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 96218610196615) (lf 14362173526) (lf 96218610196615) (lf 96218610196615)) (lf 128107132035271) (lf 66528037642281)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 123709085524113) (lf 2056439)) (node (node (lf 7896026205551489900690) (lf 126454307012636) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 100067639099544) (lf 53332287234073) (lf 17114816731)) (node (node (lf 105014166282395) (lf 139649252048936) (lf 105014166282395) (lf 105014166282395)) (lf 516145) (lf 123710025162959) (lf 3522833))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940888539839889416) (lf 138553901154406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 876635) (lf 876643)) (node (node (lf 46732801155093) (lf 85771570872336) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 51132995510293) (lf 8389566517)) (node (node (lf 14563877001) (lf 10604077086) (lf 14563877001) (lf 14563877001)) (lf 9224227824150620029082) (lf 136903762026649) (lf 115457101795695841518534718)) (node (node (lf 2214830105) (lf 109963377180726) (lf 2214830105) (lf 2214830105)) (lf 46734412161093) (lf 106389051217826615441096736) (lf 3522847))) (node (node (node (lf 92919001325701) (lf 3244381) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 14027432077) (lf 69826438291503)) (node (node (lf 117110136283269) (lf 85772107743256) (lf 117110136283269) (lf 117110136283269)) (lf 12148170917) (lf 103367511432038939215151174) (lf 8523800663)) (node (node (lf 981886983818403986) (lf 14227767331) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100905971885) (lf 14967070931) (lf 8523751521)) (node (node (lf 725166411895472272) (lf 15033172035) (lf 725166411895472272) (lf 725166411895472272)) (lf 47833655336967) (lf 15637979301) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 155653) (lf 155653)) (node (lf 811043) (lf 917571) (lf 811043) (lf 811043)) (lf 127007486189767) (lf 1099005867595432100)) (node (node (lf 9887797121270329483268) (lf 3277151) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 1695823) (lf 140203773452463)) (node (node (lf 17044108140563) (lf 98966247473176) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 103367511432038389123694614) (lf 17114800375)) (node (node (lf 51131384569883) (lf 15033720928) (lf 51131384569883) (lf 51131384569883)) (lf 1135011022429847708) (lf 1126021967331868826) (lf 8389533793))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (lf 57729259986953) (lf 9076870068535266394278)) (node (node (lf 114910844690577) (lf 3285391) (lf 114910844690577) (lf 114910844690577)) (lf 12819243183) (lf 1712209) (lf 1007715)) (node (node (lf 118208171548823) (lf 10469269532) (lf 118208171548823) (lf 118208171548823)) (lf 9076653868811560468630) (lf 53332287348809) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 11274838056) (lf 1302559) (lf 1302559)) (lf 96114251522628260181950494) (lf 53332690001951) (lf 3416479))) (node (node (node (lf 2617434119) (lf 3342663) (lf 2617434119) (lf 2617434119)) (node (lf 127005875364007) (lf 139652339056726) (lf 127005875364007) (lf 127005875364007)) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 6107603027) (lf 2056403)) (node (node (lf 18143619751945) (lf 139648446742556) (lf 18143619751945) (lf 18143619751945)) (lf 8254890043) (lf 119311441764505) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843104918) (lf 116560312827956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 140202833862815) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 3375445) (lf 22541666164741) (lf 22541666164741)) (node (lf 8560081976655523119240) (lf 16644923512) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695939) (lf 1941613)) (node (node (lf 117108257235091) (lf 98965710602256) (lf 117108257235091) (lf 117108257235091)) (lf 12550824083) (lf 102762974726248130400518164) (lf 16712114357)) (node (node (lf 10404369013426366930962) (lf 11274616867) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860061) (lf 8265118743802991411352) (lf 1148555360443678910)) (node (node (lf 6509830169) (lf 12214689846) (lf 6509830169) (lf 6509830169)) (lf 13758963909) (lf 123709958062240) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 16912449603) (lf 1859747) (lf 1859747)) (lf 127007083520135) (lf 57731273252903)) (node (node (lf 918828891648401540) (lf 3514795) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 5302181903) (lf 1144045712696787118)) (node (node (lf 47830433718279) (lf 109961363914776) (lf 47830433718279) (lf 47830433718279)) (lf 11437260579116744491030) (lf 122609976533143) (lf 17114783975)) (node (node (lf 51131384569877) (lf 1335403) (lf 51131384569877) (lf 51131384569877)) (lf 8523341883) (lf 53332555767885) (lf 991345))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 15772319828) (lf 56628540153895) (lf 56628540153895)) (lf 99135754491495030974873608) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 62127843385361) (lf 679987)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (lf 12282306713) (lf 48934106505241) (lf 8389615675)) (node (node (lf 34636696870935) (lf 117659019165736) (lf 34636696870935) (lf 34636696870935)) (lf 105015642808479) (lf 69825364418639) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 15033303136) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 647245) (lf 16712016073)) (node (node (lf 46730922074131) (lf 3277179) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 14295916691) (lf 1728691)) (node (node (lf 10330573015638421454856) (lf 98966650126366) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819341499) (lf 136903762043081) (lf 139105000128700)) (node (node (lf 1318945) (lf 12080472116) (lf 1318945) (lf 1318945)) (lf 680003) (lf 140202699579551) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 483375) (lf 17047576702) (lf 483375) (lf 483375)) (lf 5436448837) (lf 15906480301)) (node (node (lf 86321931657349) (lf 117657408552976) (lf 86321931657349) (lf 86321931657349)) (lf 29140480991253) (lf 1098997070630109332) (lf 2007253)) (node (node (lf 120407194837147) (lf 12214255651) (lf 120407194837147) (lf 120407194837147)) (lf 4094009373) (lf 6376104027) (lf 9408965512754617893054)) (node (node (lf 88521357598865) (lf 139650191573046) (lf 88521357598865) (lf 88521357598865)) (lf 14295867589) (lf 1859683) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 116561655005256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 127008023044231) (lf 108203214755541699262988326)) (node (node (lf 96216999387271) (lf 3342691) (lf 96216999387271) (lf 96216999387271)) (lf 15906349229) (lf 14966989007) (lf 111225344864161882050265136)) (node (node (lf 47830836371463) (lf 126454038577176) (lf 47830836371463) (lf 47830836371463)) (lf 11437512784544503480342) (lf 9076770979996205891734) (lf 16577781943)) (node (node (lf 103914654638235) (lf 16643981347) (lf 103914654638235) (lf 103914654638235)) (lf 4228243487) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120682653817520134) (lf 139652204838996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 3422740499) (lf 3506547) (lf 3422740499) (lf 3422740499)) (lf 26941189333009) (lf 123709085556937) (lf 2007267)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (lf 16711590057) (lf 66526426865737) (lf 17114833147)) (node (node (lf 86441664369572614550798350) (lf 11275206696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 860289795624386718) (lf 123710025195735) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 15435915366) (lf 22542605918217) (lf 22542605918217)) (lf 647235) (lf 1117020816129196200)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 8043744303020015894674) (lf 8121131093)) (node (node (lf 14563877015) (lf 116558836432926) (lf 14563877015) (lf 14563877015)) (lf 12819325083) (lf 123709622493337) (lf 2089087)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (lf 1728707) (lf 1843297) (lf 3490077))) (node (node (node (lf 110510650499207) (lf 3490135) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417379) (lf 138555109113976) (lf 1417379) (lf 1417379)) (lf 5167947789) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 136349106503696) (lf 99516339626117) (lf 99516339626117)) (lf 11363716799950764785684) (lf 1761367) (lf 8121147479)) (node (node (lf 837756402579759250) (lf 1597603) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 8255168603) (lf 1040509)) (node (node (lf 123705863938201) (lf 14228676692) (lf 123705863938201) (lf 123705863938201)) (lf 1630279) (lf 15906660549) (lf 3506473)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749829) (lf 13422649416) (lf 11342749829) (lf 11342749829)) (lf 8486466157489704943750) (lf 128108608413863)) (node (node (lf 44531361898505) (lf 3506535) (lf 44531361898505) (lf 44531361898505)) (lf 7449468967) (lf 16040714439) (lf 958515)) (node (node (lf 87421443301523) (lf 136349643374616) (lf 87421443301523) (lf 87421443301523)) (lf 12282388631) (lf 53332287348821) (lf 16712130793)) (node (node (lf 720662262378037388) (lf 17046683683) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705591) (lf 1826911) (lf 3260675))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 15772336214) (lf 127005338443943) (lf 127005338443943)) (lf 119310502125705) (lf 62129453998121)) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (lf 7583703085) (lf 1008921229322191048) (lf 2023651)) (node (node (lf 7896026205551489900678) (lf 10469859356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136351657132200) (lf 66526426767385) (lf 17114816699)) (node (node (lf 87421577519247) (lf 100067638165556) (lf 87421577519247) (lf 87421577519247)) (lf 4094042145) (lf 140202833862871) (lf 3391763))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929608) (lf 139653412798566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 12175328519692063703106) (lf 1007723)) (node (node (lf 46731190509573) (lf 86871082516496) (lf 46731190509573) (lf 46731190509573)) (lf 12550840499) (lf 102762974726248130400632900) (lf 7852433461)) (node (node (lf 7969714099905612644488) (lf 10604118046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 136904298930377) (lf 140204578824415)) (node (node (lf 53328528777241) (lf 116560447045686) (lf 53328528777241) (lf 53328528777241)) (lf 46734143692805) (lf 123710025179297) (lf 3178789))) (node (node (node (lf 110511187370117) (lf 3277149) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 15906480325) (lf 110621361578709332567834702)) (node (node (lf 6641530511650192507012) (lf 86871619387416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058213) (lf 103366625961301253300994070) (lf 8523800631)) (node (node (lf 981886983952621714) (lf 14228414548) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 16846151899) (lf 1040497)) (node (node (lf 1335331) (lf 15033983072) (lf 1335331) (lf 1335331)) (lf 56629748359175) (lf 15906414757) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3277107) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 1597552) (lf 1351843) (lf 1351843)) (lf 113812943986823) (lf 1099008066618687652)) (node (node (lf 86321394720901) (lf 3318163) (lf 86321394720901) (lf 86321394720901)) (lf 3020201997) (lf 5436465223) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 100065759117336) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680279) (lf 122610110882003) (lf 16712130791)) (node (node (lf 51129505521685) (lf 15435874339) (lf 51129505521685) (lf 51129505521685)) (lf 1564735) (lf 53332555817045) (lf 1024113))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 117661971955796) (lf 30239724216359) (lf 30239724216359)) (lf 57729259970569) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040468655) (lf 62127843434569) (lf 1007667)) (node (node (lf 100615582834823) (lf 10940022812) (lf 100615582834823) (lf 100615582834823)) (lf 12282405033) (lf 66526963769431) (lf 2056315)) (node (node (lf 18144022454295) (lf 13087604776) (lf 18144022454295) (lf 18144022454295)) (lf 105015911309471) (lf 69825498701855) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3375433) (lf 4764917767) (lf 4764917767)) (node (lf 127005338427527) (lf 126458870415456) (lf 127005338427527) (lf 127005338427527)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 7748434236364146507923) (lf 3162491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 5839151123) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 10603487262) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4228341787) (lf 123709622509769) (lf 139105067180221)) (node (node (lf 8191210140627843104910) (lf 117659824472116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1597507) (lf 140202699612375) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 385069) (lf 16912449643) (lf 385069) (lf 385069)) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 99516339626131) (lf 9664225296) (lf 99516339626131) (lf 99516339626131)) (lf 6863008549520194945170) (lf 117112149942421) (lf 2072821)) (node (node (lf 10404369013426501148690) (lf 11275624488) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094074925) (lf 9150562459341049888920) (lf 1148555360443547838)) (node (node (lf 88521357631641) (lf 12214730806) (lf 88521357631641) (lf 88521357631641)) (lf 14295834821) (lf 123709957996704) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 9961593105863934074886) (lf 3162467) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992677) (lf 7449862223) (lf 7584211025)) (node (node (lf 47832447000599) (lf 116558433779736) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503578662) (lf 9076798002144061571270) (lf 17114783959)) (node (node (lf 85837127663781805736280084) (lf 1925283) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228309039) (lf 68725987057749) (lf 991329))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 56627600613383) (lf 14227996756) (lf 56627600613383) (lf 56627600613383)) (lf 99135754527523827993837576) (lf 62129454243913)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 101553901350691461298487312) (lf 111830139851395718072385586)) (node (node (lf 118209782145171) (lf 10469531676) (lf 118209782145171) (lf 118209782145171)) (lf 16711606441) (lf 66526426882073) (lf 8523833435)) (node (node (lf 34636696838159) (lf 123156577386536) (lf 34636696838159) (lf 34636696838159)) (lf 140200551833775) (lf 52232641437727) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 630851) (lf 16712016041)) (node (node (lf 46731190509587) (lf 3309947) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 14698602707) (lf 9224480056518695862450)) (node (node (lf 10330573015638421438472) (lf 100066161770526) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12685107379) (lf 136903762043033) (lf 139105000063164)) (node (node (lf 18144022470681) (lf 12080513076) (lf 18144022470681) (lf 18144022470681)) (lf 811075) (lf 140202699514015) (lf 3522841))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 876603) (lf 16643981424) (lf 876603) (lf 876603)) (lf 6241787981) (lf 139104127393965)) (node (node (lf 117108525703317) (lf 123154966773776) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 9002984002601856041108) (lf 2007221)) (node (node (lf 120407060603027) (lf 12215148598) (lf 120407060603027) (lf 120407060603027)) (lf 33538661785629) (lf 8255152219) (lf 8523849849)) (node (node (lf 123705863954585) (lf 13422362691) (lf 123705863954585) (lf 123705863954585)) (lf 13758931077) (lf 13060772241828601151522) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 117661166649416) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8486466157489772093634) (lf 108203214782563847118569510)) (node (node (lf 96217938927759) (lf 3359079) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 16040730831) (lf 974965)) (node (node (lf 47832447049751) (lf 10201423896) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730988573316399126) (lf 9076798002144061472918) (lf 16577650871)) (node (node (lf 86322065875085) (lf 16644333688) (lf 86322065875085) (lf 86322065875085)) (lf 8523341871) (lf 51132995575837) (lf 3195139))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 123159664394326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 114912724066449) (lf 2007251)) (node (node (lf 118209782145159) (lf 117658213859356) (lf 118209782145159) (lf 118209782145159)) (lf 16711590041) (lf 48933972287513) (lf 16980599003)) (node (node (lf 86441664369572614550765582) (lf 136350717116456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4228358177) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 10920688686960707141640) (lf 15435956326) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 745551) (lf 893035)) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 1744981) (lf 8121131061)) (node (node (lf 10805780629) (lf 123155906297886) (lf 10805780629) (lf 10805780629)) (lf 12550824091) (lf 136903762026697) (lf 69827243532351)) (node (node (lf 2214846481) (lf 12214362166) (lf 2214846481) (lf 2214846481)) (lf 1859779) (lf 6510338141) (lf 3522845))) (node (node (node (lf 110511187370119) (lf 3539287) (lf 110511187370119) (lf 110511187370119)) (node (lf 1532077) (lf 139654620758136) (lf 1532077) (lf 1532077)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 117108525670533) (lf 138548129792016) (lf 117108525670533) (lf 117108525670533)) (lf 11363716796102272647188) (lf 65427317907527) (lf 8121147447)) (node (node (lf 981871590655615122) (lf 13422362659) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 6376087579) (lf 8523817073)) (node (node (lf 123705863938193) (lf 14362001475) (lf 123705863938193) (lf 123705863938193)) (lf 47834058006599) (lf 15906709701) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 13422690376) (lf 12148121765) (lf 12148121765)) (lf 1646665) (lf 127008828350631)) (node (node (lf 82209907429028706310520840) (lf 3539303) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228243471) (lf 13893165199) (lf 1007735)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 12819292327) (lf 48934106603593) (lf 16712114409)) (node (node (lf 846764701413228692) (lf 17046986878) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638307647519) (lf 53332690034775) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 127005875314855) (lf 14362214486) (lf 127005875314855) (lf 127005875314855)) (lf 128106595147913) (lf 66527500509225)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 3288670225) (lf 941365585509941392) (lf 2023635)) (node (node (lf 1253401) (lf 10469900316) (lf 1253401) (lf 1253401)) (lf 136351657033880) (lf 123709622509781) (lf 16846119099)) (node (node (lf 105014032031895) (lf 12080144436) (lf 105014032031895) (lf 105014032031895)) (lf 499761) (lf 123710025162911) (lf 3490067))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920940892388331913224) (lf 917611) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1695949) (lf 1941739)) (node (node (lf 46732801187861) (lf 9663963152) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 102762089264516544363790356) (lf 16980582645)) (node (node (lf 1269787) (lf 136350046027806) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 123709622395033) (lf 140204578824383)) (node (node (lf 2214830097) (lf 117659958689846) (lf 2214830097) (lf 2214830097)) (lf 46734412128261) (lf 123710025113761) (lf 3195173))) (node (node (node (lf 110511187435657) (lf 3342685) (lf 110511187435657) (lf 110511187435657)) (lf 1532067) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 7822122132367603810436) (lf 10200834072) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685058197) (lf 103367511432038939215151126) (lf 7986798679)) (node (node (lf 1286173) (lf 14362001443) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 14967070875) (lf 1040481)) (node (node (lf 303139) (lf 15435874371) (lf 303139) (lf 303139)) (lf 56630687948871) (lf 1099008067021586628) (lf 3309867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309875) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368227) (lf 16643981379) (lf 1368227) (lf 1368227)) (lf 127008023060679) (lf 1099008067021340836)) (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 6376005711) (lf 140203773255855)) (node (node (lf 30238650343447) (lf 10201096216) (lf 30238650343447) (lf 30238650343447)) (lf 30239992635415) (lf 122610110881991) (lf 16712130775)) (node (node (lf 51131384602653) (lf 15436374118) (lf 51131384602653) (lf 51131384602653)) (lf 4228341815) (lf 68725718605909) (lf 1024097))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 56628003282983) (lf 123159530176596) (lf 56628003282983) (lf 56628003282983)) (lf 99135754527527676485877828) (lf 9076870067985174806694)) (node (node (lf 7674566190327676371080) (lf 3375473) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819226791) (lf 62127843418185) (lf 811091)) (node (node (lf 118207768879239) (lf 92369446043676) (lf 118207768879239) (lf 118207768879239)) (lf 12282405017) (lf 53332287348761) (lf 8523849851)) (node (node (lf 52229017165847) (lf 109962437656616) (lf 52229017165847) (lf 52229017165847)) (lf 140200551866551) (lf 69825364451415) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3408201) (lf 4765048839) (lf 4765048839)) (node (lf 127005875298439) (lf 15033262176) (lf 127005875298439) (lf 127005875298439)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 97318457409704) (lf 14430150867) (lf 1859795)) (node (node (lf 10330573015638421454868) (lf 10940039198) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8254873627) (lf 136904298930391) (lf 139105000128748)) (node (node (lf 8191210140627843072142) (lf 123157382692916) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 565315) (lf 140202699612319) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 483373) (lf 16913358972) (lf 483373) (lf 483373)) (lf 1794243) (lf 16980484301)) (node (node (lf 117108525670547) (lf 13087408144) (lf 117108525670547) (lf 117108525670547)) (lf 1482805) (lf 1098997070630109380) (lf 16980549845)) (node (node (lf 87421711769747) (lf 12080021539) (lf 87421711769747) (lf 87421711769747)) (lf 4094074909) (lf 9150593986187843141784) (lf 1148555359906676926)) (node (node (lf 88521357631633) (lf 136351656640566) (lf 88521357631633) (lf 88521357631633)) (lf 117111478853765) (lf 1013431976446263456) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 17046683715) (lf 29140078370853) (lf 29140078370853)) (lf 118211393151111) (lf 108203214782563847118798918)) (node (node (lf 9961593105864873598982) (lf 3228003) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 6375989263) (lf 7584210993)) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (lf 11437512784544503578646) (lf 8191327264458147414166) (lf 17114783927)) (node (node (lf 85837127663781805736280076) (lf 917539) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228309023) (lf 53332555767837) (lf 925793))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 99135754527527676485877768) (lf 62129454243881)) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (lf 16040452239) (lf 123709085573321) (lf 2023669)) (node (node (lf 100615985488007) (lf 13087506460) (lf 100615985488007) (lf 100615985488007)) (lf 16711606425) (lf 53332287332425) (lf 8255135803)) (node (node (lf 52231030431767) (lf 126455112319016) (lf 52231030431767) (lf 52231030431767)) (lf 140200551833759) (lf 69825364418591) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3539273) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 745549) (lf 15638012073)) (node (node (lf 46732801122323) (lf 3342715) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14430134419) (lf 2007157)) (node (node (lf 10805780631) (lf 10603749406) (lf 10805780631) (lf 10805780631)) (lf 12685107355) (lf 123709622493385) (lf 1139548161054703804)) (node (node (lf 2214846493) (lf 136351522422836) (lf 2214846493) (lf 2214846493)) (lf 1614019) (lf 8265145767599913156766) (lf 3244315))) (node (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380318609442) (lf 16912449648) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6241755205) (lf 1135037413930401964)) (node (node (lf 117108257235077) (lf 9664552976) (lf 117108257235077) (lf 117108257235077)) (lf 11363464594523139899412) (lf 1098995421161226388) (lf 16443416757)) (node (node (lf 120407194820755) (lf 1597475) (lf 120407194820755) (lf 120407194820755)) (lf 68723570810909) (lf 6241869851) (lf 8523849841)) (node (node (lf 123705863954577) (lf 13423370312) (lf 123705863954577) (lf 123705863954577)) (lf 14295801989) (lf 1892579) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 123158724870216) (lf 11611218085) (lf 11611218085)) (lf 7896134315035445444742) (lf 108203214782563297027211302)) (node (node (lf 113810124972175) (lf 3408231) (lf 113810124972175) (lf 113810124972175)) (lf 3288719399) (lf 14027448463) (lf 958563)) (node (node (lf 47832446984199) (lf 15771828248) (lf 47832446984199) (lf 47832446984199)) (lf 12819292339) (lf 9076798001593970114710) (lf 2039929)) (node (node (lf 103914386186389) (lf 16912449571) (lf 103914386186389) (lf 103914386186389)) (lf 8523341855) (lf 68725718556701) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 119311039013063) (lf 66528037642313)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 3288703017) (lf 123709085556881) (lf 2007219)) (node (node (lf 6715326495144419672198) (lf 123155772080156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711491737) (lf 66526426865689) (lf 16980598971)) (node (node (lf 88521357615255) (lf 138549740404776) (lf 88521357615255) (lf 88521357615255)) (lf 516157) (lf 123710025195679) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 10920940892388331929636) (lf 136354877866086) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 745539) (lf 909419)) (node (node (lf 46730922074117) (lf 3506559) (lf 46730922074117) (lf 46730922074117)) (lf 92484965266054652776169490) (lf 64327403610133) (lf 8389566549)) (node (node (lf 14563942553) (lf 126454441230366) (lf 14563942553) (lf 14563942553)) (lf 16845856923) (lf 119311307448473) (lf 69826438225983)) (node (node (lf 6509830175) (lf 13087719478) (lf 6509830175) (lf 6509830175)) (lf 1613893) (lf 53332690051105) (lf 3490079))) (node (node (node (lf 84122371432581) (lf 3178845) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433763) (lf 139654889193596) (lf 1433763) (lf 1433763)) (lf 15906513101) (lf 69826438291535)) (node (node (lf 117110136348821) (lf 139647641436176) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950764670996) (lf 52232641372183) (lf 8523800679)) (node (node (lf 981886983952629915) (lf 13423108168) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996946589) (lf 8255135771) (lf 1040505)) (node (node (lf 123705863905425) (lf 14362894422) (lf 123705863905425) (lf 123705863905425)) (lf 56630687899719) (lf 15906709669) (lf 3162411)))) (node (node (node (node (lf 1409359877) (lf 3162431) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 136352864600136) (lf 12148056197) (lf 12148056197)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 82209907429036952849072140) (lf 3342701) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91277957943850287122137102) (lf 16040845519) (lf 974931)) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (lf 12819292311) (lf 66526426882133) (lf 16712114393)) (node (node (lf 846763051944411276) (lf 98967321215016) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823216672815) (lf 53332690001999) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 127004935774343) (lf 136353804124246) (lf 127004935774343) (lf 127004935774343)) (lf 128107132035269) (lf 16712016103)) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 1728595) (lf 2023603)) (node (node (lf 18143619768341) (lf 136349911810076) (lf 18143619768341) (lf 18143619768341)) (lf 136351522816152) (lf 119311441764553) (lf 9372081034554964132026)) (node (node (lf 122606218076311) (lf 13087703092) (lf 122606218076311) (lf 122606218076311)) (lf 499745) (lf 140202833862863) (lf 3178773))) (node (node (node (lf 40133852209159) (lf 3260753) (lf 40133852209159) (lf 40133852209159)) (node (lf 11342766245) (lf 1925232) (lf 11342766245) (lf 11342766245)) (lf 1679555) (lf 1958123)) (node (node (lf 46732801122309) (lf 10939924496) (lf 46732801122309) (lf 46732801122309)) (lf 12550856883) (lf 102762974726248130400632852) (lf 2040053)) (node (node (lf 32437673631771) (lf 138549069316126) (lf 32437673631771) (lf 32437673631771)) (lf 4094124061) (lf 136904298930329) (lf 140203773386943)) (node (node (lf 6509830173) (lf 123157516910646) (lf 6509830173) (lf 6509830173)) (lf 11953832472922519257092) (lf 123709958062288) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 3211615) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430754) (lf 15906480269) (lf 110621361574202983892762670)) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148056213) (lf 103367511405016791359471638) (lf 7986798647)) (node (node (lf 33537051025429) (lf 14362632278) (lf 33537051025429) (lf 33537051025429)) (lf 851282596235411612) (lf 14698569883) (lf 8389599345)) (node (node (lf 319523) (lf 15436636262) (lf 319523) (lf 319523)) (lf 56630687883271) (lf 1099008067021586596) (lf 3326251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2398c65b0e61 0x279253cc3f70a46 0x13f253dc9e10c56 0x1a7c27d4a7d8982) (w 0x1eac43684fb8a02 0x149c280c14b0f8a 0x11f4045469f8b46 0x1d44358874c8117)) (q (w 0x1d4606c82f28e9b 0x143253fc2cd0db6 0x21b2540c70d0b92 0x2a164228a8391aa) (w 0x206430986a90621 0x21cc3d287a71132 0x18d411584fb10e2 0x204a3d2c70107ee))) (q (q (w 0x2a263e28a8791aa 0x3641668147061e 0x234646988d09517 0xeb43b182ab0645) (w 0x1d341ba837d04fe 0x18043598606951b 0xe7c112830c8c03 0x1f6c3fd821304de)) (q (w 0x1e443cb87930f32 0x51a303c6fb000e 0xeca547c10d0a42 0x2a463b087670e1e) (w 0x2a4e35e86c30ec1 0x6460c880b902e5 0x66c0d0834f02f5 0x2a5e54187c4952b)))) (q (q (q (w 0x2a662e085b708d1 0x2a6e35086ab09f9 0x13a627886b509d1 0x1b9c3a386c309d5) (w 0x454166830e89e3 0x2a7e3998746953b 0x147426f4aa18dce 0x1c342884aa38982)) (q (w 0x13fa553c123154b 0x1c0428e8aa9822a 0x1af428a4aab8982 0xf9c276450f8a1e) (w 0x3441794aad81f2 0x2abe355869906ce 0x274c558c6dd153d 0x29ca559c9cf13a2))) (q (q (w 0x285a55ac6e30dd2 0x287a55bc5610abe 0x2ae655b8a4d0aba 0x246c485855b1221) (w 0x1ccc3a54abb9572 0x2afe07884ea957b 0x2b0655f8335145d 0x2b0e43688d510c5)) (q (w 0x2af2562c8d3104d 0x2b0c2704ac78dd2 0x1eac45786ac9593 0x2b2e36e8722915f) (w 0x178a566c6e10e45 0xcd44da4acf8b86 0xde43a54ad18662 0x19143914ad38e66))))) (q (q (q (q (w 0x291450b8a4d0e0a 0x2264456887095ab 0x2b66543880895af 0x246a56dc8d310c9) (w 0x17f256ec90b0c96 0x2b144054adf8c9e 0x15dc1a38164958b 0x15de2038512868f)) (q (w 0x273a570c5bd0a21 0x2b8e568899f066e 0x1452572c7330e91 0x145638685cb0812) (w 0x143a55fc6ef157d 0x1f0408c4ae78812 0x2ba654388248f83 0x15d62ba856f0bb1))) (q (q (w 0xa6614e82990619 0xbba14ec2cd05e9 0x290a177c2f70d36 0x229a17bc7030e0e) (w 0x27422ecc89511aa 0x1f4a453c6e30dba 0x1b9c51747d38f4e 0x1b9c4e14aeb8dba)) (q (w 0x274c0788a3295db 0x2bb63748aec95df 0x2bc64e680f11459 0x116c3fe888510b1) (w 0x1a642714af384de 0xd6c3a544dd89ba 0x9bc3d087fe89c7 0x2bd626384ea8fff)))) (q (q (q (w 0x2bde1bd86e90e95 0x2a9a57cc6f914e9 0x1b9c2754aa78b96 0x267c19589ba95f7) (w 0xcc419389a095fb 0x11d42234afd95fa 0x234c4054aff888a 0x2654504801a9603)) (q (w 0xcac19b89e69413 0x2c16445880e9607 0x138417a8b0790d2 0xe9e1d3827e9613) (w 0x2474585c7031595 0x246c3be8787123e 0x2c3e4458868961b 0x2552584c6db1611))) (q (q (w 0x178a588c1f303ca 0x235444a4b1383da 0x2c5e39a8582962b 0x138258cc77b14d9) (w 0x1ff41374b1b8d56 0x7b42e185e68ffb 0x2a3435b8746963b 0x13440b685828d6f)) (q (w 0x13463c5891882db 0x2a3639186b90e95 0x2c7e37d83910625 0x56a590c3e509d9) (w 0x1c14391407d80fa 0x1464592c61b1647 0x11dc2fe4b278dbe 0x12ee25d84751653)))))) (q (q (q (q (q (w 0x2cae48683351385 0x2cb648183291209 0x2cb419783351375 0x2cbe1f584e6965b) (w 0x21d2598c3910619 0x2cce40d85030f52 0xbca59ac3e50c05 0x15543914b378d56)) (q (w 0x1b8430d87051673 0xdc05b801a9677 0x15ec27384eb0a22 0x75c47d4b3d898e) (w 0x2d061068256967f 0x1d82592c6e11649 0x247c48e8b438e66 0x2d16382877d0f0e))) (q (q (w 0x2d1e48f87791231 0x1fec5a4c8b70f2d 0xa443374b4b800e 0x9fa5a6c5fd0c06) (w 0x21521bcc37306f2 0x2d2622d80071692 0x150420b84991689 0x15c1e88b3b164a)) (q (w 0x168427c4b258c3e 0x211a5a2c6f91677 0x17f25a7c86511a6 0x199c2ff4b518cce) (w 0x2d56166830c96a7 0xdf413f4b578df6 0x1e843cf4b5986ea 0x1e8616e80c48f3f)))) (q (q (q (w 0x21ca5adc2df0d99 0x2d7e40c8b5d9116 0x2d863c9883107bd 0x2d5a5b1c45b10a2) (w 0x1cd43664b578722 0x163c06e84de96cb 0x19b413f4b678db6 0x1d2c39a873708d2)) (q (w 0x180a5b4cb590e9a 0x10d43014b6b87ae 0x1e0c48c4b6d8ac6 0x1e9c40c8b5496df) (w 0xe1438084f910e6 0x2dc4199890296e3 0x243c48282490982 0x141c18e859b054e))) (q (q (w 0x1ccc39187610ec6 0x88c10383f30dba 0x2dbc48e4b7180ae 0x2c944868b4716e2) (w 0x2c9c30f861b0e0a 0x2dc636f8722964b 0x13e25b9c7831479 0x1d825bac4c10e02)) (q (w 0x1ac43914b778a0e 0x1da43b1850716f3 0x1b842a0872296f7 0x2dfe5af84fa96fb) (w 0x28b254ec7011539 0x9841244b818aaa 0x1cec13f42618542 0x2e165af83109707))))) (q (q (q (q (w 0x2e1e08682cd09f6 0x213234fc1090d3d 0x10bc3f9884d9116 0x18ec2548b8984b6) (w 0x1ea43e64b8b857e 0x2e3606989288f9b 0x1e5e3cc8797000d 0x5323ccc6df0bf9)) (q (w 0x1aac26f4b8f8f8e 0x2e46405886505ea 0x206a3fac7a90fe9 0x8ec13f481b8f52) (w 0x12a431d842e9727 0xa725cbc06b172b 0x1ea44084b9981b2 0x20465a5826e8f53))) (q (q (w 0x2e425a5c0d30299 0x8345b54b9b81b2 0x21945cd84dd173b 0x12a42134b9b81b2) (w 0x1fee3fd826e973f 0x116a5d0c06b0859 0xdc413f485590aa 0x22b4455437186ee)) (q (w 0x1ccc5bb872286ef 0x5ac2c148ab8dba 0x2e8e39c85c716ef 0x11a413f866b0bfd) (w 0x92439c873b04be 0x141c153831d0ec2 0x81c1e8872316f6 0x29dc283c6df00ae)))) (q (q (q (w 0x187c30d870514ce 0x29c25d2c40d0c3a 0x234c3e34ba78f1e 0x22ac5d34ba99016) (w 0x187c30d8705174a 0x219458d82f4974b 0x24c25d5c6db1016 0x36417a4bad81a6)) (q (w 0x1bec5984baf8db6 0x2ec65b4893c9663 0x2e963c3877d1749 0x1f24425c8ad1095) (w 0x2e3606c8b8c9767 0x532060c0c105c9 0x2d3c2704bb59766 0x1ac5da8b94969f))) (q (q (w 0x2ed633485fe972b 0x2ede30183d709c1 0x2ee637d81070625 0x1f1a5ddca890295) (w 0x2efe2708bbd95b6 0x1e4e3c98791000d 0x137a5e0c3a11771 0x2d32432c7a310ca)) (q (w 0x79c0558433096a 0x288447a80d31282 0xaa4150814712be 0x78c1c7806b00ca) (w 0xc4c19989b70492 0x1eac3d387c51032 0x43427f886d10e6 0x81c1f989e90e02))))))) (q (q (q (q (q (q (w 0x187430d80570446 0x16c2608a67164e 0x1f140f1814a8543 0x43427f886d0f56) (w 0xca44f482a10e02 0x13045928b2707e6 0x2022150cba51482 0x2e6427f84b59506)) (q (w 0x1b6c2608701021a 0x2f1645687f09787 0x1da453b4bc78f92 0xfcc27c8b3b0b36) (w 0x2cee593861f0e0a 0x1e460038b610f21 0x17403181050b16 0x137c2708b6180d6))) (q (q (w 0x1f1c434814d028e 0x202c40787a30f4e 0x282c4cb86a1175e 0x78c06c86db0982) (w 0x5345b081468f4f 0x1e8c3e28b911756 0x2cec436886f0f56 0xc744db81e30f4e)) (q (w 0xfcc5e189e9047a 0x13045058997164e 0x1c8a3d1c0d90db6 0x186c2e9870516da) (w 0x8345d284d50c3a 0x2a3c54b84fe8f4f 0x202e2608701021a 0xa844e887a70f45)))) (q (q (q (w 0xa865928ba51482 0xb343d1cb8509fd 0xa823d3c701021a 0x19845c142a18dbe) (w 0x137c5de814690d3 0x2d865de84de9677 0x2db60fe8201175d 0x1a7a150c7870541)) (q (w 0x1b6c5cd469f83a6 0x2e460b584689707 0x2e6e380838f0625 0x13fc0a3869516c1) (w 0x1ccc3b14b618982 0x98610382609757 0x1e3c51e810d13c9 0x2d125e1cba5164a))) (q (q (w 0x28f45388bc98982 0xc745d583f30f1e 0xa84593861f1786 0x2f0e4368ba50e0a) (w 0x163c3e388d31705 0x27145c68935028e 0x81c121832916d2 0x27725c1ca3b0dba)) (q (w 0xf445e48b83163e 0x187430d822307e6 0xc2a58fc1e3164e 0xe14185c3130d42) (w 0x2e0c5d589dd0627 0x2e0e11187051486 0x2e344a1858f16c1 0x29ac121832916d2))))) (q (q (q (q (w 0x166c3808b4313d6 0x2e0c26084fb09fe 0x204c4368bc3163e 0x187c10383f307a2) (w 0x158c2018b270c3a 0x1c1415086dd0e46 0x174c26a8ba50c36 0x250a58fcb2503c6)) (q (w 0x274c2608b6916ce 0xc745d58a4314d6 0x81c38282430652 0x1e3c4f24b618dba) (w 0xf443be8b6116d3 0x158c2018b270c3e 0x1c1415086dd0e46 0x174c26a8ba50c36))) (q (q (w 0x2d8658f87ab10c6 0x2eac06982a71761 0x28f452f8a71151e 0x1f145b0877d0f1e) (w 0xf440f18b1f0f56 0x100c592861f040e 0xa8436e87230ac6 0x13545d2861b0e0a)) (q (w 0x155420b42a18ba6 0x2d863be8a32963f 0x1e3c5c1c77d14e1 0x187c1538bab174b) (w 0x2eac5c14bb18e0a 0x81c5d88249063a 0x1e3c382861f00ae 0x2d0c2d08a709707)))) (q (q (q (w 0x105c3808499170e 0xf445c089e5139a 0x1b7439184f307e6 0x2e0c11e83330f1e) (w 0x2c9c30f80570446 0x186c38282a1164a 0x2df44558b60964b 0xa8430f878f147a)) (q (w 0xa86592861b0e0a 0x2e1a455c05b0295 0x1aac1884b258e02 0xfbc3014b6189fe) (w 0x2e0e3c78a6e9703 0x1c04409886d16c1 0x2d862a08af490db 0xa845c1c7871705))) (q (q (w 0x1eac40983108543 0x1f2c58282f28f57 0x2ecc0a54b058d2a 0x2ec61f784e8970f) (w 0x1b325e1c3e509cd 0x3125e5c4cb05c2 0x2df458f40c582ce 0x2c7e37083d10e46)) (q (w 0xcd45e6c78f1399 0x23544224bcf8542 0x1de03b80a697a3 0xa825c5c0691715) (w 0x23543f64bd3865e 0x1c8a409c81317ab 0x186c3828bd78a9a 0x2e2c47b4bd98542)))))) (q (q (q (q (q (w 0x5644dc80ab14e2 0xcdc1308a2302ae 0x12743be8b430e46 0x2f6420b84990922) (w 0xf441f987050446 0x2c9c30f861b00ae 0x1c8a0accbd30542 0x1c140ac8b8b8ac2)) (q (w 0x23d20acc2a10c36 0x1c043d14bd9857a 0x71c08a895e8f47 0xa9c26084990f46) (w 0x290451884170552 0x15840ab81530492 0x1c8c19b854d0ab2 0x88c0ac89e9059a))) (q (q (w 0xf441f98705040e 0xa84593861b00ae 0x56636f8bd3179e 0x105a150c38f16a9) (w 0x131c2884b278ac2 0xd5c1aa86cc979f 0x1de042807697a7 0x13fa1c0c34f0701)) (q (w 0xc56380831516be 0x2b325edc3370491 0x2c9c3914bdd8ab2 0x1d8c3b486b10932) (w 0x562593c3d116f6 0x157c5b841598f0e 0xcbc5ed4bdf94a2 0x81c5ef8b27054e)))) (q (q (q (w 0x1944764b2780ae 0x11fc10680a904aa 0x1fb415f87990c06 0x434525886d11aa) (w 0x24444d689df146a 0x156c21b84350876 0x1c8c23484170a32 0x1da435887390932)) (q (w 0xaa41538b7b0ec6 0x81c111824904f6 0x15c13083d107e6 0x9ee26087a684c3) (w 0x28b2153c1cb0bc9 0x28f42a887a70982 0x246452589cd13ca 0x130451844378a32))) (q (q (w 0x27a452085510f4e 0x1e1448e8a4f13a2 0x1ccc3918519086e 0x10de1f982230d62) (w 0x2dc221dcad905e5 0x1d8424c84170ab6 0x5641308333086e 0x187c382861b0c3a)) (q (w 0x2c9223fc05707a2 0x28d44e38a270a42 0x2c7c23f891113be 0x10dc3b0859b0932) (w 0xccc02b83f30446 0x187430f815904c2 0x285a21bc7050c36 0x16ec4888a270a6a))))) (q (q (q (q (w 0x146439186b10ec2 0x2a240a3447f96fa 0x41c0e880d90616 0x25544ef89c7144e) (w 0x141a592c5cb0b76 0x88c59287610cc2 0x141e5bd838516fa 0x16ec2a38b790ec1)) (q (w 0x103423f85071222 0x9841998437080e 0x187c30e861b0e0a 0x19ac3cc426182b2) (w 0x1c8c2348417086a 0x1ac439c88690932 0x2dec3b187690cc2 0x81c1308243063a))) (q (q (w 0x186c02b83d10e0a 0x274a130c61f0c3a 0x1b8c26085210f4e 0x290c58f87231466) (w 0x1c1420384030ab6 0x1c145b8443787e6 0x290c13d8a3288ff 0x11fc28c85470aa2)) (q (w 0x18ec12d427b87e6 0x29c43f6847f857e 0x290c086886d11aa 0x1c8c03585190a8e) (w 0x274c19986e31372 0x10dc51183f304f6 0x15c48f8a5113d6 0x56459382610446)))) (q (q (q (w 0x9ee382861b0c3e 0x22b43e482a70299 0xafc31d825b0fe2 0x124406c806b14e2) (w 0x105c5198a230932 0x14642a385510ab6 0xca44e986df0e46 0x294413d823d1372)) (q (w 0x88c5938261123e 0x186c02b83d10e0a 0x2e42130c1590c3e 0x2a640e381c3093a) (w 0x11ec2ff427b87a2 0x202a21bc603054f 0x13b224ec0d303b2 0x148424e4507898e))) (q (q (w 0x41c5dd8bb8893b 0x2f1c0a6461b8722 0x1876035863b04b6 0x187e20684030ac5) (w 0x96a3f8c5211015 0x21b631d880b80d6 0x1d6630786a30eb1 0x2a6627f86a70c1d)) (q (w 0x137a58fc0d31255 0x17bc3124b258b2e 0x2de6382863f164f 0x14325bdc68304fd) (w 0x133c2894b918b72 0x137a5dcc715025a 0x1d925ddca7d1586 0x2b5c27f4bdb8b86)))))))) (q (q (q (q (q (q (q (w 0x192c4ec4bdf8c2a 0x2f8e24d868a97c3 0x19de33b867915e5 0x10b233cc6a70c25) (w 0x17bc3114be5950a 0x22a645e88a897cf 0x14745518ac309fd 0x22f626086fd07ee)) (q (w 0x1aa4445889b0c25 0x1bf427f831510e6 0x21ce25985e8862b 0x2262561c64b1445) (w 0x16cc2f14899915a 0x2f565ea889497d3 0x1d822fcc5f909d9 0x22a44244beb8ce2))) (q (q (w 0x88c1f986249093 0x2fb654188b89153 0x2f3a5f7c16906b1 0xfdc50e4bcf8a7a) (w 0x1c2c3124bf1947a 0x2fd6255843097e7 0x1a5fbc4770bd1 0x16ec287479f8f3e)) (q (w 0x29c416088f697f3 0x2ff61fb831497f7 0x2ffe4f2811512b5 0xe9a600c095038d) (w 0x1e1453643a7875a 0x301658c8a749807 0x2a92424c849085d 0x1dec4f24c078b76)))) (q (q (q (w 0x10b2605c9eb1813 0xaf44784c0d969e 0x20bc4164c0f857e 0x304601881a0905b) (w 0x287a609c28b058d 0x4409c4c158a56 0x2f4421641398276 0x147453e413b912a)) (q (w 0x147c2608b24912b 0x166c2f14bd18da2 0x1b6c06e8b24982f 0x2eee2608bba9833) (w 0x1f6260dc3f709f1 0x17d43a347d9905e 0x2be63798af8983b 0x1c9418783850ec9))) (q (q (w 0x1e2c53846a58d4a 0x29ba610c777183f 0x30963c08c238f16 0x309e31e86391439) (w 0x30a64af811513d1 0x1d1c615c6c10c09 0x9fc1d48764985b 0x1dd453b4c2f90d2)) (q (w 0x1ae43b44c318efe 0xcc04547678ece 0xb9610482e48117 0x106a39fc6610e7d) (w 0x197c344441b87a2 0x10561e884148d13 0x105a20cc3d10831 0xf4c269441787a2))))) (q (q (q (q (w 0xfc61e783f089a7 0x932124c2070491 0x81c125424d840e 0x1a2e32f868a8497) (w 0x882337c65d0cdd 0x1c1c5be4221840a 0x3061aa80c08ed3 0x199232fc65f17c5)) (q (w 0x7fc11946558caa 0x8d60ff82348467 0xb5a118c1ff0461 0xf1c1f042d78402) (w 0xf7e1e383de87c3 0x19f2200c3c90801 0x195c33f46658cae 0x19ee32b867a8cfb))) (q (q (w 0x84a2f6c6590bd9 0x7f410a421383fa 0xa7636a829c842b 0x145233fc6e915a5) (w 0x1b6c5cc45158262 0x2d4e3728b5295a7 0x2ed259ac6eb1669 0x146c5e44b7d8dca)) (q (w 0x1de0f880769733 0x29e20f8c6eb1701 0x14e45cb4a798dfa 0x2e5e08a8b9a9703) (w 0x2c925cdc6e51859 0x7a413d4b258dae 0x186e0e8861a84f7 0x2f7a59ec4671679)))) (q (q (q (w 0x1bdc3ac4bb58dfa 0x195e32b86768eb3 0x1ada33bc69d0d49 0x7f4303469d8e66) (w 0x1a963ce80068c0f 0x1a35bc795000d 0x1eec05a40078f36 0x2d63de80b48f2b)) (q (w 0x9ba3cdc7f704dd 0x2004144426f8ff2 0xa7e401829e8513 0xb5a3cec80505ad) (w 0x20741a442d7900e 0x1eee428845a8693 0x116a3dec85308b5 0x216422d47f790ae))) (q (q (w 0x116e42d845a8ff3 0x17b2400c88f0bd9 0x22442f648039126 0x17b644685ec900b) (w 0x1ab2403c8b10d59 0x22cc356481d916a 0x214646587308d5b 0x1cc2429c8cf0e61)) (q (w 0x23143984857919a 0xd2646a83488e63 0xa223cac8d30f29 0x234c403428991a6) (w 0x1ede45687b6900f 0x1f5a3e5c88b0f95 0x222c05a47d79116 0x1f5641787d4816b)))))) (q (q (q (q (q (w 0xa7a3dcc82f0f71 0x231c40f429f905e 0x1f9646387e4903f 0x1e6a417c8c71075) (w 0x231c3dd479b918e 0x17b646385ec8f77 0x1f72398c8c70e61 0x232435b47dd9192)) (q (w 0x9be464826e8d6f 0x1f7a3dec8c90f79 0x22dc3f447df916e 0x20ce45b88328fd3) (w 0x200241dc8b7107d 0x228c4504801916e 0x20d64518834907f 0x217a420c8a31081))) (q (q (w 0x228c00348599146 0x1fde45187f6800f 0x1a9241bc885106d 0x22143fc46a5910a) (w 0x1f8e41187e28ff3 0x1faa3e8c8230fa1 0x208c3d847eb9046 0x118e231801a8f63)) (q (w 0x6a1e9c3d30035 0x25bc00d43cf879e 0xf161e2801a9047 0x6a1e8c3d10035) (w 0x117c00d43d587aa 0x119e233801a88bf 0x6a42dc9a50035 0x27cc00d485f93de)))) (q (q (q (w 0x222e506801a910b 0x6a446ca110035 0x27dc00d488f940a 0x224e4eb801a9123) (w 0x6a450c9ff0035 0x27ec00d48a39212 0x22c64df801a915b 0x6a459c8e70035)) (q (w 0x64234401b925e 0x22d64b984688033 0x11a2007c00f08d1 0x263445a4015802a) (w 0x30610480c088d3 0xf12411c1fb1045 0x82c1ea43c592e2 0x200e101880287ab))) (q (q (w 0x17b2402c2031009 0x80c40045ed8406 0x216e4b2885a9003 0x221242fc97710bd) (w 0x2664445488592f6 0x22364ce888c9117 0x2242447c991111d 0x25b4449489192fe)) (q (w 0x22864c388a09127 0x22b2451c8ff1145 0x25a445848ad9306 0x22ce46f88b29163) (w 0x2cf200dc9250035 0x1c3c34e48b58d72 0x22de57483c28d3b 0x2042462c38f153a))))) (q (q (q (q (w 0x844463c2d1059e 0x2822464c2ef05e6 0x298c00780150032 0x49408e8a089197) (w 0xe3c08a830e824b 0x233e3898624919b 0x206c18748d3847a 0x16d42df801491ab)) (q (w 0x239e149874a91bf 0x284a484c3a11539 0x2722497c51f0a52 0xeca4b7c9c107ee) (w 0x1ccc5a18765055a 0x13141fc879692e7 0x27aa4c6c4fd09f6 0x29f21cbc397071e))) (q (q (w 0x23124d2c6f30a3e 0x10ec54e48c586ce 0x26fe1c7843b859a 0x5344ebcbbd09b9) (w 0xbca4f7c58f01a6 0x27ce5808adb1636 0x27de113822d1021 0x95a4fdc7330ec9)) (q (w 0x137a4ffc1ff03fa 0xb541874a0581a6 0x284611a8256941b 0x2ba638685cb13f5) (w 0x51a58dc70d13f5 0xc3a081c0cb0206 0x8341804b3d8d56 0x2f7e39b874a9793)))) (q (q (q (w 0xf125f1c22b0c25 0x13aa616c0e901f2 0x8a41884c3381f2 0x3c00a888c986b) (w 0x41c1874c3794d6 0x2b9e0988ae69873 0x2ab261dc7d90361 0xf1c26d4aad8dde)) (q (w 0x1eec42e4c3d8796 0x30fe1d789fa90bb 0x310603180d70299 0x1d92621c7cd1185) (w 0xe141864c458b96 0x31260358258988f 0x1ba418086c50e95 0x3136035842e9897))) (q (q (w 0x532627c039079d 0x14fc2bb4c5180d6 0x2f1412d4577898e 0x5345e3825c98a7) (w 0x313e1028c4e98ab 0x1ff262bc2230645 0x2242158c2b1056e 0x28ec00c800f002a)) (q (w 0x316626184da9477 0x10c262dcbd504b5 0x232a62ec7c91096 0xfcc2874c5f8e6a) (w 0x318e00a8c4e98c3 0x2272632c6c10c45 0x2a241854c679036 0x6461b4a898296))))))) (q (q (q (q (q (q (w 0x41c5444a6b94d6 0x172c4a74c37871e 0x1f2c0a24c69941e 0x2f1c0a541459032) (w 0x31ae37f8be2978f 0x297c00c8015111d 0x31be07483d098db 0xc02556c4c71559)) (q (w 0x2d942344c7185b6 0xf561ea83d10412 0x189431082ab0491 0x31d6543830a98e7) (w 0x1a2263bc0e909d9 0x1f540c64c79855a 0x31f6381872298f7 0x31fe3a582fd09d5))) (q (q (w 0x1a2a640c81304b1 0x34c5924c83892a 0x41c1c7830e990b 0x41c1c781b4990f) (w 0xe34117830c836b 0x109c4f6422f8dfe 0x1432644c3c9078e 0xe3c1854c8b8b8a)) (q (w 0x9843114c8d820e 0x1c0c3a98c8f8c42 0x324e24d84189923 0x142c20b4c958c32) (w 0x134a285c0550932 0x12bc2f34c97817e 0x1dec4d94c998b82 0x1c0c34487629937)))) (q (q (q (w 0x13b637084ec993b 0x1b3264fc70f1755 0x326c4dc4ca189a6 0x15240918ae09947) (w 0x329e007885a994b 0x1d22654c5f509cd 0x2a0c53c47498cd2 0x32b603a83d29957)) (q (w 0x32be28884990831 0x32c638384cf0a26 0x180a659c1151349 0x1d9265ac6af0d76) (w 0x19e453c4cb78b36 0x32e631b89b28cf3 0x26ca65dc5fb09dd 0x5643114cbd8f1e))) (q (q (w 0xec43b241598c42 0x33063c789ac997f 0x330e31f85ef0f31 0x216a662c4c70a25) (w 0x1bf453e40e581ca 0x33261f284e8998f 0x562665c24716f1 0x566382863f0bde)) (q (w 0x2634082810b0f3d 0x184a666c85508b6 0x131c2734ccf95ae 0x334e38189fa99a3) (w 0x2bd25e1c54f1785 0x2c5454c4cd58a7a 0x60c0d84a999506 0x336609a8cc499af))))) (q (q (q (q (w 0x177a072c0f301c9 0x336e2dc80f3895e 0x15c62b5857109bd 0x33760ff82010619) (w 0x239266fc10d09fd 0x7d4670c14b00ce 0x2a1c45c4ce38396 0x1b7c2f786cc99cb)) (q (w 0x1434674c41919cf 0x1b842754ceb8e0e 0x19c43b08a0e99db 0x8ac0d886170b4a) (w 0x20644d188990fae 0x4dc1878337102e 0xf240d181d7071e 0x275437f8101079a))) (q (q (w 0x1b3c1f384e68b4b 0xb3453f82f313e2 0x283c58d8a0a8d9f 0xc3c0c683910b22) (w 0x20244078a870fa6 0xd9c06881d90d9e 0x48c0de892d120e 0x5742d2894f02d6)) (q (w 0x2f41e281010b02 0x101c4fe86ff0a22 0x152c2bf87070a1a 0x6364ea82cd0afa) (w 0x6340dec5e313f1 0x6dc674857d031b 0x3042c08465026e 0x15f4288850d05ce)))) (q (q (q (w 0x33aa2c8c7070afe 0x14442c8814f031a 0x15f42bf858108ca 0x63617380c10e0e) (w 0xd6c1b4874b1415 0x138443587a914fe 0x241c4f886db01b2 0x14642a685410e3e)) (q (w 0x6322c8c3c70796 0x27542c88511017a 0x1c1c2be857f0b02 0x27c403589ee831b) (w 0x151c2a089ed13f2 0x14440e685190a96 0x5bc05e892d129e 0x15fc2c083c702da))) (q (q (w 0x13aa2c8c7070afa 0x1b842d2c4e7006e 0x1c7e32587228d9f 0x119467486e30e0e) (w 0x18a430147d38e0e 0xc4440b88990c26 0xf341e486ff0456 0x14d44f781bc99d3)) (q (w 0x33a2675c3c700d6 0x27b420389fd07d2 0xb2c36482f919d6 0x76461989f10fa6) (w 0x4dc0db816b125a 0x2754288850d0202 0x1c1c2be857f0b02 0x268c2c883c50dc6)))))) (q (q (q (q (q (w 0x26f419a89070666 0x2ef461e4591831a 0x41c36b858d0296 0x5ac57b894f1416) (w 0x1ac0f189ef125a 0x15044f689f913e2 0x164428c854b0a8e 0xcd419989071346)) (q (w 0x27541e3818d137a 0x275c0a3418d8b02 0x1b263b98a0e8b23 0x30f23e9c1f30bc5) (w 0x26f24ebc58d0dae 0x268a4f7c35b14fe 0x33a64de8c338666 0x2334496816b129d))) (q (q (w 0x33ae38082cd01a2 0x33ac677c3331379 0x52c0a3806b1346 0x1f3440d810d03c6) (w 0x27b42958cdf10ea 0x33ae38083c90796 0x51a678c0d1028d 0x1ac4d14cf383c6)) (q (w 0x27d267ac3330296 0x30b42754ceb99d6 0x10a2616c6e30aa2 0x72c03585e50946) (w 0xf241998cf51346 0x1f34086857d078e 0x337c438884b10ea 0x1c041e483cb0a56)))) (q (q (q (w 0x15446764cf793f2 0x33b606380d913e2 0x15444f886db09c1 0x33b40a381cb0bc6) (w 0x33ac4fc8cf7137a 0x21d443787cd15b6 0xf244f6852b19be 0x15f42bf83c70796)) (q (w 0x33ae4fa810d0e02 0x33b62ad81cb0bc5 0x1b84273843f0e45 0x2bdc3c28a0a887f) (w 0x253c1c78a8b137a 0x1fc4069892d02d6 0x280c21f89f10a42 0x1c042bf85810792))) (q (q (w 0x15f4676855b021a 0x10fe2be855b0bbe 0x1b3a676c0d30fe1 0x163c26e4cf78aaa) (w 0x2e41e24cf981a6 0x155467b84eb19f7 0x27ba67bc57f0dc2 0x24b436e874b15ee)) (q (w 0x27c44eb8cf91416 0x21bc3d48adb19ee 0x27e42938cdf10ea 0xf2c1e48ceb087e) (w 0x27d43808581078e 0x27be2b0871e887f 0x12a45014ceb8dba 0xf243148cfd884e))))) (q (q (q (q (w 0x253a67fc84b078e 0xdfc166816b119a 0xd3c3808335137a 0x1d1c14988751036) (w 0x34062c086dd0e96 0x4545078cbf129d 0x148c68084ff168a 0xd3c13f8ceb13da)) (q (w 0x1b743a3874b0526 0xf2c50089710792 0x32fe380857d0b02 0x241c65f87871415) (w 0x27540c689f5087e 0x13ac3678cfa997f 0x33ae2bf85590dc2 0x24b447282bd1189))) (q (q (w 0x7b40f981f7129e 0x178c4de89a30396 0x32fc4fc8335066e 0x10fc48389f50afa) (w 0x27e267dc9d5031a 0x10fc483855f197e 0x10fe67d89d5031a 0xf2c1e4852119bd)) (q (w 0x157c5894cbf8e02 0x27e465f890719f7 0x2a3a5ccc3c91732 0x33ec48381d901a6) (w 0x21d43e6877d13f2 0x15f40b5892d1732 0x241c2af85e29733 0x72c0eb81d113f2)))) (q (q (q (w 0x140c43a87d90362 0x2e644a781150b5e 0x15f40ae83cb0792 0x33a25ccc3910e02) (w 0xc3c18582cd0456 0x43466f88751036 0x33ac4f689070a56 0xe445cc89f119ee)) (q (w 0x2e6638083cb0792 0x33ae36b85971879 0x1c145078b9913f9 0x6344fa843f0e06) (w 0x2c1c179418d93aa 0x1d9c15781c6887f 0x33de37584ea9733 0x1d2a55fc553157d))) (q (q (w 0xf9c2744d018dca 0x41c4a743e781ea 0x34163c58a029a07 0x6360c68d07940e) (w 0x2aa61e583c91551 0x1882684c21f0601 0x100e38586810806 0x2a5261dcc3b10e9)) (q (w 0x7b40ba40898112 0x16f42f14d0b83e6 0xf2461d85029a1b 0x1b943a34c3b8796) (w 0x6400783c49a1f 0x344e06e82f29a23 0x88268ac7110a25 0x59c4964d178522))))))))) (q (q (q (q (q (q (q (q (w 0xf341e48be29a33 0x346e2dd85e297c7 0x1d2a68ec4070889 0x3d41e24d1f869e) (w 0x1ccc57b4d218172 0x235646a88749a47 0x5e268ccd19129d 0x347e39986dd1a3e)) (q (w 0x2f6c692c78f13f1 0x2d640bd83b11406 0x1ccc68f874b069e 0x1b7450089710e06) (w 0x34a63be8a0e9a4f 0x34845d84d279a4e 0x1b0c3a5834f02f2 0xf1436e85510d9e))) (q (q (w 0x4542d18c3a9a43 0x348469389f89a57 0x349e3348ae49a43 0x283a696c78f1405) (w 0x1c9439988af0df6 0xd6c3a583cd0796 0x21ac43187a914fe 0xf2c29880d909c2)) (q (w 0x1b6c16686dd078e 0x1ccc1d88bda9a5f 0x11dc0074d318e06 0x33ec699c5e90b82) (w 0x14646864d358abe 0x2c3c65f84e113ea 0x29fc404880f1506 0x1b6c1e383cb01b2)))) (q (q (q (w 0x11d40168b9a9a6f 0x17040df800f02b6 0x157c67d8d350bd2 0x65c4de8d37120e) (w 0x5ec0bc81e906f6 0x6fe500835b069e 0xc02699cd330bc5 0x13844de80c71822)) (q (w 0x2b6c187869b059a 0x32fc43a886f1036 0x14642a389f5021a 0x7a469a89071a66) (w 0x1cdc37d839102f6 0x2af43a6874b141e 0x1b741e383cb1402 0x1dec50141bf837e))) (q (q (w 0x347c699ca0f1823 0x27c469689f9037e 0x281c0c689d51a42 0x2bda0dfc3c51a0a) (w 0x3041aa81790d8a 0x179a060c18d037e 0x1c0427f41bf8962 0x14421aac3cb0792)) (q (w 0x1d2a68fc7070a82 0x7ac03e4d218dba 0x75c0ef8d1880fb 0x77e3808d2a83af) (w 0x1544483849d13e1 0xbca0f5c3c90abe 0x37468cc8af1012 0xf2c16683670db6))))) (q (q (q (q (w 0x1df44fc4d2b879a 0x2b862a38ae09a6b 0x34ca61cc2cd1871 0x268a69bcd210e66) (w 0x34b44fc4d398c9a 0x1b742ac84ea9a5b 0x1d1a69dc0c30172 0x34ec4f88d2b0e4a)) (q (w 0xcd44de87010dba 0x24b419a837f0526 0x6f2695c34f02ce 0x140c28c859b0b46) (w 0x233440c8b5d1552 0xdec0c989bd059a 0x34ac4a78177022a 0xd3c1e583c90e02))) (q (q (w 0x10f431f8cb0837b 0x1b740c9815b0e46 0x1c1c2a685130172 0x31a221ec0bd0186) (w 0x5dc0d18ae11a6a 0x1c1c2a6851102ef 0x27d421e80bd0186 0x6f669b834f037a)) (q (w 0x5da21ec6dd16c1 0x1f5c40741778e0e 0x41c0e88a7f0362 0xdec4a789bd071e) (w 0x10f44f8817702ce 0x2e40ae85110b36 0xd3c1ad80bd0186 0x34bc4de41778e0e)))) (q (q (q (w 0x31ec435443d86f6 0x24b40698cf90b1e 0x27e44f881d7087a 0x5dc28c85470a82) (w 0x5de1ad815d078e 0x26f41bd849d1259 0x32fc43a87a914fe 0x13aa0ebc35b0792)) (q (w 0x24b469686dd03d6 0x27e20f5c1d713e2 0xe3c0e8855103be 0x7ac0b3894f09d6) (w 0x5dc4fa81d713e2 0x30c05c86dd02ba 0x1b742a884ea82ef 0x6f40bb890683bf))) (q (q (w 0x6344ea80c11a6e 0x27f2060cd05140e 0x18d45f1417796f2 0xd4c3b2418d8dfe) (w 0x8ac15041bd86ae 0xcdc19a89a3137a 0x18b450141eb8dfe 0x127636f8c7c887b)) (q (w 0x1c045994ae1941e 0x27d41c78115153a 0xf242e185bb129e 0x31ee364859b0796) (w 0x30450587851405 0xe842d78c3a8183 0x34be31f8b229a57 0x282a69bc63f0e45)))))) (q (q (q (q (q (w 0x1b643564d3b8ee6 0x1bec1e683cb059a 0x36456447278e4e 0x15444fa89f1197e) (w 0xf1c1e585190a8e 0x34fe31f89fc9a7b 0x22bc307872517d5 0xf341e583c9162a)) (q (w 0x3506326833897d7 0xafc5f1822b18b5 0x18a431f8a0313fa 0x350e0f785e698b7) (w 0x5ea62dc06b18b5 0x14542868d45899a 0x27b228ac0110812 0x16ec0de851518b6))) (q (q (w 0x151c38380c113aa 0x143402a85108a2b 0x145469d8a0e9a8f 0x33fe67f88668a2b) (w 0x211458a8be31a7d 0x27b429c806b085a 0xf2428a89f90c96 0x34e431489d5078e)) (q (w 0x14bc67f8c3c8a2b 0x178a61ec6d70b1a 0x27b461e89f91a16 0x351c28784cd0812) (w 0x153409387070022 0x16ec3644cff93e2 0x34ec61e89f89a77 0x27c467f864b13da)))) (q (q (q (w 0x1dcc6344c3d9416 0x3b40ba81a319ff 0x131c6a3857d09d6 0x241c2a68c3d0dc2) (w 0x3040088a0b0a2a 0x2cbc00a41758e0e 0x1b740938513081e 0x15042638d470afa)) (q (w 0x316c4d145158e0e 0x192c4f689d50c9a 0x3040ba8515120e 0x14bc5cf41759402) (w 0x143a28ac3c70792 0x14d4483440f881e 0x178c2518d0b1912 0x13344f680110bbe))) (q (q (w 0x14544fc85471a8e 0x1c1c3258a0313da 0x7ac4834b2f8c52 0x16f4507894f1782) (w 0x26f25cfc22b0b76 0x7ac634833516ae 0x1df463441eb8456 0x8ac0f58907191a)) (q (w 0x21345978b9f13f2 0x2f8c44e889b1036 0x27f432686291346 0x27540ba89f10c7e) (w 0x36448341758182 0x14642a689bd09c2 0xf1c1e587230666 0x151c69a41eb8e0e))))) (q (q (q (q (w 0x2cbe36e87070e46 0x7ac431843d17d5 0x26f44f682cd0db6 0x283c39183330a96) (w 0x7ae36e8707165e 0x1c1c26385411a8d 0x4ee09d818c965f 0x241c4f6806b0c6a)) (q (w 0x1c8c28c854d0a96 0xf2436e81eb1346 0x2cbc4f88707078e 0x2e7e1b48a7e83d7) (w 0x21ac3d48333137a 0x218c58a818d1346 0x241c4f6851913ae 0x151c2a6854b13f2))) (q (q (w 0x2fae35a87229783 0x282c5e087071a8e 0x7ae59789f103d6 0x20625e0c70717ad) (w 0x30f61c781b10fae 0x33fc0838c8d03a2 0x1b7c5e04c5b8b36 0x2f061158c5b120e)) (q (w 0x33fc0838c3d190d 0xb3463d89f903c6 0x241a61eccef0b36 0x268c61e8c5b866e) (w 0x7ae0f5815d1782 0x219c42585151405 0x27c44f680d909c2 0x151c2a0854b13f2)))) (q (q (q (w 0x1c8c1e383cb0a32 0x1c8a28ac6dd0e0e 0x30f636e8bc18e0e 0x30f42a5843d13d9) (w 0x27c228ac9bd0a2a 0x26f428a86db0ed2 0x30ce31a8c328a2b 0x27b4634c54b0e45)) (q (w 0x30ce36e87071866 0x268c4f6806b0275 0x1c8c19985190a96 0xf1c1e485151866) (w 0x4ee36e870713aa 0x1b7409d8bd7120d 0x3044ea81eb1416 0x2de209dc1750e0e))) (q (q (w 0x1b7c63441eb8826 0x8fc4d1863b13da 0x7ae3838a0303d6 0x143c24984cd0029) (w 0x152c2238aff0a26 0x12e02580530e0e 0x1c8a28ac52f13ad 0x144c35a87070a8e)) (q (w 0x104c31280530a8e 0x2fac289452f8e0e 0x2f5e1f8860295ff 0x14541068a0b16a6) (w 0x1fd456d86df04b2 0x241c427884700d6 0x15042a68c8913e2 0x2bfc28ac9ed0a32))))))) (q (q (q (q (q (q (w 0x14bc4fc8a030952 0x8fc02589a313da 0x17bc312822300a6 0x4ec4fe841303d6) (w 0x3040048a0102ea 0x14c289413b8e0e 0x2f0435986b50c4a 0x1452029c4130e0e)) (q (w 0x2450181eb0952 0x88c029854b13da 0x2c9c2f7823f1346 0x14e31f84130e0e) (w 0x4c46a381bd1a89 0x27e42a38bf90b76 0x27f4507841300a6 0x1c1c09d86ff0df6))) (q (q (w 0x14e060801113aa 0x1c040e5838f1875 0x1b7c69b4131822a 0x1c9c4de413b8e0a) (w 0x10b45428cde82eb 0x241c31d806b0a56 0xf2419983351346 0x7ae38083c70796)) (q (w 0x10a2254c1e90bc5 0x7ac0a181e1095a 0x166443d885919ea 0x26f427084db01a6) (w 0xf2c22983c91a7a 0x146422b844d078e 0x2b6c43a87cd021a 0x32fc438884b10de)))) (q (q (q (w 0x50e4fc855f120e 0x1a6c226c391061d 0x32fc43a881b0286 0x27e42af8907021a) (w 0x1c044f887730efa 0x33d20a1c9ed13ea 0xb34226445383c6 0x1f3422989bd089b)) (q (w 0x2d1408688751036 0x15442ac89f9120e 0xf2c1e489ed0286 0x50e4fa85190e02) (w 0xf2c36d80d909c1 0x156c69a4457878e 0xdec55e41438286 0x33e44eb892d1416))) (q (q (w 0x1b8c0a18a0f078e 0xf2c66f886f15b6 0x27d428c87010792 0x7ac501414393e2) (w 0x14562ad89ed03d7 0x50c2aa845313d9 0x21d43e6851513f2 0xf2c1e4810d19be)) (q (w 0x50e28c89f50e02 0x50e0a18335120d 0x34b2229c55f1a59 0x2b6c22b89f10aa2) (w 0x114c4838cdf10de 0xf2c1e48143137a 0x4ec28c89f50e02 0x33a20a1c9d500a6))))) (q (q (q (q (w 0x2b6c44c8457031a 0x27b465f886f10e2 0x157c2ad89f1120e 0x114e4fc85190aa2) (w 0x1c8c35c86bd18fd 0x166c2ef45158dba 0xd3c3a6452f8946 0x15f400a81790cce)) (q (w 0x253c67d80ed0b82 0xc440868115120e 0x8ac5f1889d1036 0x44500864d1346) (w 0x7ac4de82cd0e02 0x27f4501862d13f2 0x3ec2be8cfa8d67 0xd3c0cb817902e6))) (q (q (w 0x1acc39186b90e96 0x1b7422980090022 0x1ace4fc89fd03d6 0x13a435e85f50e45) (w 0x1acc278c1df09e2 0x27e436e89fd08a6 0x241c67d894e8d67 0x2dd465f8aab0b36)) (q (w 0x268a393c51d0792 0x115c0c68907066e 0x21bc4388adb1132 0x27c428e89f90e4e) (w 0x27f435981eb137a 0x72c0f78ce08d67 0x128c21e84268e4f 0x212c39385e910b3)))) (q (q (q (w 0x337c43a88710f9a 0xf2c1e4810d0a56 0x1b22393c701078e 0x241c0f685e30b86) (w 0xd4c64e47278e4e 0x5ec2e8827906ae 0x178c2f4857d0926 0x12f42ef43538022)) (q (w 0x7dc23284610afa 0x166c09843579a16 0x177a098c94f02ba 0x21c4425813110b2) (w 0xd5c483852b19be 0x1acc505872706a6 0xf1c1e583c9083a 0x114c4fc87010022))) (q (q (w 0x1d921abc9f513fa 0x1c0c2e8c76118f2 0x1acc6958a0e8d67 0x12cc25780150b02) (w 0xd4c0e581310bbe 0x27e4380815d1402 0xd5c4f689fd08a6 0x4c64fa894f022a)) (q (w 0x178a0aec81b1661 0x326435943538afa 0x1c8c3588bdb0372 0x283c38185c30c96) (w 0xd5c4f681311822 0x27d406089f908a6 0x50c4fe89d500a6 0x192c3b88ae08183)))))) (q (q (q (q (q (w 0x1c0c69441319416 0x337a0dcc6dd0e46 0x1c041e583c90a4e 0x4c432581b886af) (w 0x18bc50141318182 0x26f419989a317c6 0x21c456d889908ae 0x241c4f88cdf10de)) (q (w 0x4c428c85610aaa 0x27d438083cb0792 0x50c4fe89d500a6 0x226c4268cfc8263) (w 0xf1c1e48635031a 0xd5c62d41b98a46 0xf1c1e48cfc86af 0xd5c438884b087a))) (q (q (w 0x27b429181b91346 0x275402989f50262 0x14e060814313fa 0x13aa060c6eb1641) (w 0x341a098c6e701da 0x1b0c3a5405380a6 0x1ae43618d468287 0xd5e5fb874c8373)) (q (w 0x27d221ec5bd15cd 0xd56080812706aa 0x114e0f48d0319c5 0xf1c1e58bbf028d) (w 0x1c9e0788cc88a4f 0x2aa448381ed129d 0x1dc61e583c919be 0x216650080151a21)))) (q (q (q (w 0x1c62207c127081d 0x3024ebc6d30a3e 0x17bc3014a018996 0x2b9e2d98b1695c3) (w 0x216257fc43f09c1 0x160a590c5b30b72 0xbca593c5b50e72 0x12543b34b459602)) (q (w 0x2ccc4844b758926 0x1b0c3a34909822a 0x11d423b8b3389ce 0x132458b4bbf8dce) (w 0x1c8a5f5cbbf10b2 0x1bfc5f14bf78c9a 0x341450389d51a7e 0x281c69c8629162a))) (q (q (w 0x4342264c119a0a 0xcdc1998907137a 0x19cc30b822b1346 0x1c1450789f513fa) (w 0xf2437887030e0e 0x2c546088b71079a 0x341450389d5150e 0x1dec3818a0e8c2f)) (q (w 0x341450386df0e46 0x253c2e18d429823 0x206c0328c8d11ca 0x2f8c15f889d04b6) (w 0xccc48389a30456 0x253a619c6ff066a 0x275419c82a1163a 0x2f8c44e881b137a))))) (q (q (q (q (w 0x30cc37f824f0456 0x185c3f68c110c52 0x34e44ea8d05140e 0x34145038c11141e) (w 0x281c6088d3f0ef6 0x24244a746179a0a 0xf242da85b7141e 0x280a44ec59b0796)) (q (w 0x114c2f146178c2e 0x1f344ea8ceb125a 0x10a44238adb109e 0xf241e386170946) (w 0x5d4507445380d6 0x27c42648b27185a 0xf24214884d08a6 0x281c02989d5078e))) (q (q (w 0x185c251806b1a0a 0x133445a858282eb 0x14ac29a89f513e2 0x5d6029897102ea) (w 0x10a2229c4cd1a8d 0x1c042958cdf150a 0x1ac0ba845313ea 0x27541e383cb0792)) (q (w 0x12f20bac6170946 0x2aa44a781c10122 0x14c541877106aa 0x1c8a1aac9d50e02) (w 0x211464444298c52 0x1b221aac4a306aa 0x27c426486c9964e 0x114c4fa83550a3a)))) (q (q (q (w 0x27b4232861700a6 0x13ac07183c486ab 0x1b221e2c4c90b4a 0x1dc42f146c980a6) (w 0x147464488451506 0x1b2426689f50e02 0x10a41aa83c513e2 0x27544f68175120e)) (q (w 0x185c2518d05140e 0x5d66828a070e3e 0x96c0c6822302ed 0x213c42287f5162a) (w 0x5de16080690856 0x280c4f688e50c76 0x216425784b10922 0xd5625183c70792))) (q (q (w 0x3414503861702ea 0x1c0c699417593aa 0x160a1e2cd05140e 0xf140ba86b10d6a) (w 0x281c02989d506aa 0x23920bac6171a0a 0x124450189ed02ee 0xf2442c84af0962)) (q (w 0x12f20bbc4a3078e 0x192c483835583ee 0x13344f889f503ae 0x1cd42c18beb0e96) (w 0x18a42f1817708ca 0x185c02989d50e46 0x281c0ba8a0b0dba 0x176434941779a0a)))))))) (q (q (q (q (q (q (q (w 0x18ec1608673031a 0x12c450189ed11ca 0x160c3318859095e 0x128c02989d50e8e) (w 0x27f46828a070dba 0x1af43818705141e 0x5d450581770d72 0x5d630b8d05140e)) (q (w 0x27f40bbc70519cd 0xc2c187822b0596 0xe8428188751036 0x16dc507894f022a) (w 0x1c042bc85b50af6 0x2c8424989f510b2 0xf2c1e481750b36 0x185c6828a0713aa))) (q (q (w 0xccc44e89bc82eb 0x19345b841d78e02 0x268c6828a070583 0x14ac62d43c582ea) (w 0x183c44d884d1912 0xf341e4841d0c5a 0x19cc38389f50de2 0x1c144fe8703141e)) (q (w 0x12bc2c188588853 0x128c029842913da 0x1ae40ba89a30c2e 0x341450383c50d7a) (w 0x75c42c40539406 0x1c1c4fa80530926 0x27540ba89a3078a 0x14e30b8d05140e)))) (q (q (q (w 0x2c540c68cc313f9 0xf24034842b108a 0x10a41604175878e 0x18ec0ba418d9406) (w 0x281c4ea818d1346 0x11dc23a84a31a0a 0x239450184b313da 0x14e30b8053096e)) (q (w 0x2b6c22b81eb1379 0x27b43808cdf10de 0x156c4fa89f1120e 0x14642a385510abe) (w 0xf246828a0700a6 0x14e69289d50796 0x70a0bac36905e1 0x12c639418d870a))) (q (q (w 0x1914203870716f2 0x3b45b0404b8bde 0x2ef40a441d78dc2 0x14e0298a0283d7) (w 0x1c9a160c4190a19 0x150c57a43c58aae 0xf94668442981e2 0x140e26685108857)) (q (w 0x1b1c3018d170bf9 0x38c50045798d6a 0x185e1978d068bb3 0xf2438c8bed09fd) (w 0xc8a1e5c6f30796 0x1b9c27346c98e2a 0x185e30b80528e4f 0xc8a3b8c28f0441))))) (q (q (q (q (w 0xc0242cc70f075e 0x1e14518489b86f6 0x29b43c28a72913b 0x239606c8a8e916b) (w 0x2212496ca9b0621 0x28ac00a800f0032 0xe1c057881093ab 0x8be186822f0622)) (q (w 0x15da408c2a50d15 0x1c4c5ad45778e22 0x27c62a88acc93db 0x234a4fac0390441) (w 0x78c59f48d38bde 0x1a6c34a830e93fb 0x33c06f879e9403 0x1ccc1d88c449457))) (q (q (w 0x5400c88a2950b 0x2b9a451c917001e 0x1af45ed4917899a 0x12cc00a4aa98d86) (w 0x18dc52a4acd895e 0xe9c64f46318c62 0x2bd636a871895cf 0x4343808a9b061d)) (q (w 0x9fa590ca83150e 0x1d2c3a382930696 0x297c0078c6c967f 0x2f8e0e68cf096b7) (w 0x30825f5c81b10d5 0x304652f899115ce 0x10aa463c8c705e5 0x1334645442b8dd6)))) (q (q (q (w 0x190c4694c2d8e1a 0x45c61a821291a7 0x1ff43fd86a50fbe 0xabc25086888fbf) (w 0xc4402384fe9867 0x230c45c881b1506 0x2f544ff4c35822e 0x263c1fb82bf0c26)) (q (w 0x7fc314863f130a 0x1df44cd4bd58406 0x5d2622c7031877 0x22520bac1fd0402) (w 0x2a7408a881916ba 0x1e3c4c74c5b8e02 0x31ee326896298db 0x1c620bac6d902e9))) (q (q (w 0x13ea621c1471886 0x1dec4c74c8987e6 0x32763c389809917 0x263a64fc783131d) (w 0xfdc3094cbf8f0a 0x332610181ff0dfa 0x3122668c6730c21 0x2ab2624c1fd03fe)) (q (w 0x1dfc4c74aad8a7e 0x1e263c4898e99c3 0x1dd44c74ce39326 0x33a63bb899a99cf) (w 0x264c675c78b131d 0x263a678c32919df 0x33e64ff8cf5857e 0x264a5f3c24317cd)))))) (q (q (q (q (q (w 0x33844cb4ce799ce 0x64007882299c3 0xab459f4cfb91be 0x16ec3998b4313f6) (w 0x33f64c481fb0e1a 0x18e467fc2bf13fd 0x264c67e8ce89a07 0x10a267ec6e9066a)) (q (w 0x16ec4fd44298dd2 0x18444c24d058e1a 0x339667283109a0f 0x342e10081ff0e32) (w 0x2514688c5c31625 0x2a1c5988b971336 0x349610081ff0fda 0x258c6928d03131d))) (q (q (w 0x25f419a83311326 0x33f6678896b19fa 0x266c4c2870b17b5 0x2cc43928cc9070a) (w 0x206c4038b1519ba 0x230c45d88b9128a 0x18f468589d7022a 0x8040ff833112c6)) (q (w 0x15744ba85190406 0x1304678896b0dea 0x25e4369854912fa 0x33f42af89930aa6) (w 0x332631d898e8c7b 0x264c199896312ea 0x18bc4c74cdd99d6 0x156c3918705130a)))) (q (q (q (w 0x18a4199896319ba 0x337667589930dd2 0x14644bc81d91695 0x2bdc39189f11246) (w 0x2cc44cd87330e06 0x1fb43f98a870f96 0x7f410081ff04b2 0x23f4199896319ba)) (q (w 0x33c44b586e90c7a 0x248a5a5cceb1326 0x2bdc4be81cb19da 0x1ae438383f30bd2) (w 0x1454391844712f2 0x25d446e855b0972 0x2d2c02d806b00ca 0x33c44b5833312c6))) (q (q (w 0x264c31e88fd0dd2 0x192c4c9451599d6 0x30ba46ec51519d6 0x34c438183791a4e) (w 0x2cc44a2899b0b86 0x26240fd8201191a 0x2a1c67589930dd2 0x25d403582590fda)) (q (w 0x7f40ff8cdd11ba 0x33c44b5863d11fa 0x237608683108c7b 0x264c28a863d18f5) (w 0x1c1c634451599d6 0x2d2e10e8b7c8c7b 0x1454634cc6d1301 0x131c29f80c08a2b))))) (q (q (q (q (w 0x1e263c4898098f7 0x7fc33886831a0d 0x151c69b4cdd8406 0x25f44c28c6d1302) (w 0x25ac37887010dfe 0x34da675c6e319e2 0x33f62a387070dc6 0x4044cd83f317f1)) (q (w 0x2c541888b310c26 0x80c10081ff150e 0x2cc43f68cf89663 0x33f44c287230c52) (w 0x1b8c678896b0a8e 0xccc4b1870719d6 0x2cc628a8997193a 0x265a64ec47b07e1))) (q (q (w 0x95264fc515193e 0x156c4ba806b19ea 0x322c4cd87030e46 0xccc4b186e303fa) (w 0x4341888817178a 0x2cc44be833511fa 0x7fc678896b19d6 0x18a467c4c8b8402)) (q (w 0x205c5e28c8b19eb 0x258c47e810d0622 0x8040ff8333066a 0x25f46758cf112d6) (w 0x327c4c04b319662 0x7fc46e4b319662 0x7fc66848dd8402 0x14546704c8b8406)))) (q (q (q (w 0x105a28acb311326 0x327e3118b318936 0x334628a817512cd 0x33861f286eb09dd) (w 0x322e4cd8c8b1309 0x1c8a624ccc91891 0x20f42004cc98ab6 0x266c40a8b5699d7)) (q (w 0x7fc3928733100e 0x14544b382030402 0x205c5e28cfe8407 0x2f565ea8974900f) (w 0x7f410084e305e1 0x33c628a89670db6 0xe144a2870317b5 0x2d5c5aa82a11336))) (q (q (w 0x80c6788809150e 0x23f4197896b0407 0x7fc28d85211302 0x14544b386db0982) (w 0x32fc4cb8cef0dba 0x1b6c0ff820299fb 0x130436e851512ce 0x31a465f899719de)) (q (w 0x5341e082548407 0x1c8c2ad897500d6 0x203c5e287cb19ea 0x23f406c8b6d101a) (w 0x258c6368981065e 0x80c4b58709065a 0x7fc67786dd19fa 0x265c28a896703fa))))))) (q (q (q (q (q (w 0x2a1c5ab4203997e 0xd6c06382ef1012 0x1d2c275896b1336 0x1ae435e87090e06) (w 0x7f40ff855113e2 0x25e4373851512ce 0x31a665f89970406 0x31166348c451301)) (q (w 0x108c2cd8cdd0ec1 0xbc434c87a709fa 0x1ccc3a5835b16b2 0x344491877d1336) (w 0x1f2c5ae8cf30296 0x205c40c8b011132 0x7fc46e810d102a 0x7f44c481fb0402))) (q (q (w 0x25e4373851512ce 0x78c65f89970406 0x26141fb8b808847 0x1d2c5ac8683131e) (w 0x251449183af0ec6 0x52c0a6810901a2 0x26240fd87cb109a 0x25e4373851512ce)) (q (w 0x265c399806b0406 0x1fcc62447a7997e 0xcb44b18c3b0f4e 0x78c4ba842312d6) (w 0x1c8c47e85190aaa 0x25e43738c4517ba 0x260465f89970406 0x1e9e326842398d2)))) (q (q (q (w 0x258c211864b17a9 0x1b9c27144238f4e 0x26042a98d108f4f 0x25e45ab899b0f1a) (w 0x259c21189930406 0xc4408a89450a2a 0x56a3f9c20103fe 0x1fcc47e492380fe)) (q (w 0x154c0a184ea8fe7 0x31c1ad87890dce 0x2054580829d05e2 0x25e40fe82010fe6) (w 0x1b5465f89970406 0x14544b384231326 0x108c671414391fa 0x124e24985e88f13))) (q (q (w 0x199c2da898919f5 0xe9c57389fb093e 0x1c3c55e8aa10526 0x7ee373898903f6) (w 0x265c3c4898119d2 0x264c1018979197e 0x50e0a1896b0846 0x339a3f9c3ab038d)) (q (w 0x1c4c5f349458846 0x23740fd896a9703 0xd6c1788809150e 0x1b9c0fe8201157a) (w 0x32fc4cb820312f2 0x259c21189930daa 0x25144cd81430a2a 0x50c3c489808287))))) (q (q (q (q (w 0x7ee16f8bee8287 0x156c101c78f1301 0x18fc436872312ea 0x7fc178880d178a) (w 0x14544b381fd0402 0x1bf44c286950de2 0x258c15f832f11fa 0x264c380896b065a)) (q (w 0x1ccc27181430de6 0x1be44cd8785132e 0x264c36f898f0286 0x31420a1c1430de6) (w 0x23f44ba80d903c6 0x151c2a6854b1302 0x259c0a1897d0a32 0xfcc22244238a2a))) (q (q (w 0x14545b689668de3 0x131c06384ea8f13 0x50c4be85410dc2 0x1ccc31f8c8a91bb) (w 0xbd417786950f4e 0x7f4100876911ba 0x33444cb814312fa 0x259c4ff87ed162a)) (q (w 0x8064c782bf0a2a 0x25f410086290ed1 0x2f1467c42018286 0x2de2100c201101a) (w 0x15dc203804b0642 0x18ec3178975130a 0x25f44c4824f0402 0x25f2100c98f0286)))) (q (q (q (w 0x258c32681430ed2 0xfa441142018402 0x12c6658bb9088a 0x16c4ba8985080e) (w 0x954314863b0c5e 0x93c15f842313fe 0x25f40fe898903fe 0x8044bc898f0286)) (q (w 0x203c3e5880d178a 0x50c5e0897c8097 0x151c10141fd8dbe 0x263c0a1897d03fa) (w 0x12e02589630c9a 0x25ac4b1880716ad 0x2db447e832f066e 0x263c28a896703fe))) (q (q (w 0x18a4025820112f2 0x8043c4897883fb 0x1ccc67841ff8096 0x25e436e81fd1336) (w 0x265a0fec04b0402 0x259c0fe817582ea 0x5d20fec04b0a2a 0x23f42a687230dba)) (w 0x1c1c02581fd03fe 0x50c4be851512ce 0x97 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(37,2039843),(41,1491011),(59,7674552683927042113669),(62,65289410566464070132859025),(68,539803820480350808250998997125),(69,108313439240333),(90,129660319644891343849947155),(96,972894631594893460),(98,63475173286816934754680979),(114,6678478045741919027240),(121,1013431976446255305),(129,84628054382804577703632915),(146,9150409303414520447096),(152,9335025395928627650713),(156,963870386419859607),(157,16711999704),(162,11474018942780788867080),(172,136905171460193),(174,1950128461331185702),(182,1126021967331434643),(187,1126036811544150194),(198,8191075032088930598975),(200,837758051981418645),(218,86441664338047417159196686),(220,1130525566757953671),(222,1148553159809392795),(223,8302034751047723122833),(235,1121514519010713753),(239,9335174021313602404500),(245,12581075788782494711816),(248,1044959372659425413),(253,75564874335441879613825181),(265,1315075283132653572),(266,1315079681447600132),(272,810742502202318980),(279,28317910111549796070660605900118409453720936955908),(280,10847144907794660253702),(281,10847144912192706764806),(282,10847144912193109417990),(292,819750800968704134),(293,1035923583082487942),(294,1035927981531652230),(304,1121523314164293758),(311,14499618255385133416482),(317,579423947990079194407487381654),(324,126034501461787381667758092),(332,11437512780695877312527),(334,11363739315200122454036),(335,130870278536229392593764366),(336,11437512780696078565407),(339,9003056067342384013476),(344,14905446625006944854050),(352,4990042282019735149658621567631494),(363,14905230450026009223186),(370,837769598330101906),(375,1387141674136010772),(379,136905774579798),(389,1396149973036613654),(393,1396220891536605206),(394,17282053251296826546188019068156821526),(419,1270082716897075218),(420,124826092160020613624643610),(425,1013430327178428571),(426,68009789020199388517245081),(427,9335065929974206136480),(440,8633927506343123763357),(443,3481969),(444,9335106447525834768546),(448,1135011022027194523),(459,139650191056927),(467,9408893424920318804130),(482,117111478722713),(485,36574286156390378748010518),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,42041825443638678169279933591151755396),(495,1459208065542299652),(496,1459212463857246212),(499,972894630990553221),(504,954875284611965060),(512,12027736546106405347334),(513,9408884439714182586569),(519,8191327264457945718919),(522,1035945575865450695),(523,963883583378350214),(524,1035941177416278150),(525,1035945575865442438),(532,1139528917520392345),(533,118761685950665),(539,1099005867595505828),(541,287228385538451353318900097044),(542,8302007728899800424583),(543,12581201908815595192340),(550,11437553347727475515414),(553,9076798003793396162695),(555,12544182333623444611097),(557,15053020595190753755202),(559,923326993851793540),(561,932334193106534532),(563,986377388634980484),(564,119860593524899),(575,10920981438528873611272),(585,1013432526202069152),(590,140204444549336),(596,1013431976445862045),(602,2810165),(605,73753035303679256004509896),(616,10201538584),(617,981902380739747986),(622,12544200349672429617172),(625,139105000128573),(628,118761551593620),(630,9187451443338951557268),(632,76473745668176021290655892),(637,12617996333166656798742),(640,232759326963731751916120752136),(641,9076798003793396162710),(643,9002984003701568995476),(645,122608969900183),(647,999917878962077846),(659,287228688618487996917961900052),(663,123709554417745),(696,102762974739760578751537172),(698,106389051204313616998465563),(700,8560239617486827618436),(712,227807566732794247322431307796),(722,1098997070630109317),(744,9408965512754081022158),(748,972894630990520467),(758,213861857517634),(764,73753072152125359902728340),(768,129757942939812),(771,3456788386828252150479121184780894575161032708),(779,1253443),(781,38386641647440321484890120),(782,2292130184724220264900957787332628),(783,69823731201487537983512728),(792,126451958227017),(798,1121530463204860105),(810,1639378441399271468),(811,2576140873485644109582156943425570),(815,139654017376430),(818,13503584177088541343790),(823,138554371571884),(827,93701159967618915289718806),(828,487341176321185540725606491530273262977062),(829,13503584177088541540430),(830,13503584176538181550126),(831,140204712566957),(836,131407076245678),(837,139654017433774),(846,631425893301551711213753442454),(847,3579060201952221798408),(850,14942159955973048942596),(854,129359564235807841105625138),(857,9408965514403348463822),(859,14499438098204019703812),(868,7932955736241568268438),(871,1121515068766961797),(888,8560262138234817019975),(911,1121531563521802441),(915,1139529467276443844),(920,14352134411077055889466),(927,1144052860663316666),(932,1139548161054310573),(934,16980476092),(936,93091568137790504300855321),(940,7748766872050519959116362566647870),(947,140203706269886),(948,136904768676053),(952,810740302977540228),(968,188188649182078803550041849860),(969,14351864145614343290884),(970,126033542186047456325828627),(971,14647012050793696116740),(972,1121526065158439108),(973,14352044302795457003554),(974,14757656497436332810258),(975,15089733908562725355524),(976,7748447747163028619411),(977,217903744076384856869003640854),(978,255044061096568090691153240086),(980,3547445),(981,15237542059880044871702),(984,3350793),(987,3481873),(988,3547409),(989,14352044320389790793794),(990,14499618272979467206722),(992,118476722705714804257079302),(997,3514649),(998,3547417),(1000,3350811),(1001,1013431976445845657),(1002,3547421),(1003,3514655),(1004,3547423),(1006,3219749),(1007,231980319633794151339429603082133386057452790483140612),(1009,3350821),(1010,3186983),(1012,3252519),(1013,3350823),(1016,26297272838392927807021076),(1017,67102135285160803283681422),(1018,3547433),(1019,14794766178158820032578),(1020,14942340130748496445506),(1021,14610298719827390726178),(1022,14905446625006743552034),(1023,15089914065743839068194),(1024,218259904028738),(1025,224307217981506),(1026,222108194725954),(1029,89464347903039054343880729),(1032,139654017433777),(1033,2548009),(1037,3547447),(1038,130568490055422470280331314),(1039,3187007),(1046,3547457),(1047,3187015),(1049,3252549),(1050,3285317),(1051,3318085),(1053,3252551),(1055,3285359),(1056,3285319),(1060,111527244178577625526616072),(1061,3481929),(1062,3514697),(1064,14757962780698666025018),(1065,15053110685878018850874),(1066,14610298737421724516418),(1067,14905536733288342437946),(1068,9408663734191356371094),(1069,756685010740740136),(1070,12433582936723997425730),(1071,900800198816596040),(1074,126034796753829742013726740),(1076,1148555905367113890),(1078,89464679944432381115809817),(1081,1013428677173125280),(1090,954843394345042004),(1093,1134987379439861884),(1094,1143994578694602878),(1095,80273342496880),(1096,963850593599782998),(1097,819735405523927094),(1098,103367511432038389325045782),(1100,3481959),(1101,76473560916982665657426068),(1102,138552693104724),(1104,1035908187637710950),(1105,981897982155882520),(1107,136905640345652),(1108,9076843046387409543207),(1109,10330793722806957973526),(1110,1008886589873487968),(1111,124826092412252981700476978),(1112,810728206269186100),(1113,657604719426961424),(1114,16913465464),(1115,1400653572999610400),(1118,287233222348656069942127542292),(1122,26296165957183463277977629),(1123,3434472669205577010996348624683278762053255172),(1124,3434472669205577010996348624683282611283591174),(1125,1117012568181407864),(1126,11437512798288398925855),(1127,8560329705973257527462),(1128,3416445),(1129,127006882062505),(1130,12654997893409333985302),(1135,9408893443614701092999),(1138,84628017489329076144701465),(1139,1139548161054711981),(1156,2576158201926000357332444216991775),(1163,1139534415481462938),(1169,65289410611503914898604180),(1174,6937351642940008283642415102083094),(1175,954873080286224471),(1207,8486403092793753395252),(1209,77078356160941473528201374),(1222,540425225560827177691266369660657860788228),(1234,12618117933655130808342),(1247,35062058772539289297477652),(1258,981901280825409620),(1259,13872496543862660718677),(1270,75566866777478066511241399),(1271,1121531563521679513),(1272,1121531562716569813),(1273,1032477054859785773840565968916),(1274,887308094182588581),(1275,17614360195764927671581866039235985412),(1277,1148557009710989502),(1278,86871619936289),(1280,1396180210076278806),(1282,841834288957424684241984397337),(1284,1116972980930379896),(1286,11437512784544503349267),(1288,49187399129987718660769329979488239622),(1301,123615801299355078483943430),(1309,981902380337037398),(1333,1144034165945630846),(1340,103366958043230825345597513),(1341,1035927977974374454),(1342,103367511432038939215175702),(1343,11363577188362450542617),(1344,9408812373322977894598),(1345,3383639),(1346,9408979023551956115615),(1347,3383607),(1348,217896187293743957622208512008),(1349,2393542236369772647757286555721750),(1350,9335174031760237985980),(1351,84628017489329074735357972),(1352,77078245444448234251862174),(1353,140203706269907),(1354,65892360838755939798630540),(1355,2810137),(1356,8376927353406708660923870835425302),(1357,12617996333166656643094),(1358,11437373172956055117855),(1359,140204713083116),(1360,140204713017557),(1361,102762974726247580644745236),(1362,9408839395470833500310),(1363,9408812373322977501337),(1364,1148541614199128223),(1365,103366367693365725098336287),(1366,968391031363379333),(1367,1387154318519672857),(1368,140204713124076),(1369,8707673920001390084148),(1370,134702322122872),(1371,1121515614495309896),(1372,977365239832772680),(1373,977347096280104984),(1374,140204713083068),(1375,1013427028241064089),(1376,73752444935787660002132052),(1377,1144051210187161672),(1378,2629941),(1379,140204712624309),(1380,103669669072943054303297556),(1381,1139547611433074904),(1382,8634089656273023344775),(1383,1148541614534426783),(1384,99516070953000),(1385,11363577185613537116185),(1386,73752740110680898591785032),(1387,2941271),(1388,2548021),(1389,3416405),(1390,1049422284114690072),(1391,9003074081740625051817),(1392,1099005867930976420),(1393,84120693014568),(1394,1148557009576886460),(1395,77078356124919273377595554),(1396,1148557007630352543),(1397,139104663568468),(1398,139104663273524),(1399,9371635122109512581172),(1400,689132664120836148),(1401,2150158270771006118241827568320546),(1402,13872496543862660726837),(1403,139104999612573),(1404,139654620700759),(1405,1139529467276443796),(1406,84116263829544),(1407,2352977417163207235222985291218964),(1408,3416373),(1409,92919001186358),(1410,10367606130769331109908),(1411,2793781),(1412,217903139613466041255649902612),(1413,1148557009912398040),(1414,8560262111291681546264),(1415,3514709),(1416,725165861937872926),(1417,1013431976445862041),(1418,3383655),(1419,1139532766213980314),(1420,16644038776),(1421,1148557008100319422),(1422,9408852906269245431961),(1423,6715317451105014849557),(1424,124825059259460919809728537),(1425,1121530463204991192),(1426,102763306749625409193877524),(1427,1148541614736162970),(1428,9003056067342652514500),(1429,1121512861085368344),(1430,136892821962776),(1431,1121518367436087431),(1432,1076477972109123718),(1433,9335151509362980856004),(1434,1044959372659728548),(1435,11363716812595618291732),(1436,9187586568371679437001),(1437,2352987321590326626475598363672596),(1438,11437512796089845473302),(1439,76473782561669114834043042),(1440,10921215642752396894246),(1441,1148557009711120606),(1442,15385107008019447037972),(1443,139648178069528),(1444,2150158270771006118228631549427716),(1445,1139538264241643693),(1446,76171329700799479589470404),(1447,99438428704291852191825940),(1448,9335151507164628623556),(1449,1139538264241840292),(1450,11437512784544503603238),(1451,1396185707164639270),(1452,9335106447525364908189),(1453,119860593524848),(1454,3514711),(1455,2810167),(1456,1121530462063992980),(1457,262470492037476336092465086468),(1458,76473634987712128990462130),(1459,102762273731957281459183645),(1460,12214607926),(1461,1099005867595169861),(1463,83571273113624),(1464,136905708339416),(1465,117656133574742),(1466,140201759989950),(1467,9224371956382669463709),(1468,136904701427878),(1469,77077839598069161934553250),(1470,1139538264241578148),(1471,11474298200596664598550),(1472,1071984270166646959),(1473,2064481),(1474,12654997889560707645462),(1475,12138353934861957513224),(1476,2109588500407897883224606415044616),(1477,9187586568371679338649),(1478,810733700538114069),(1479,15348087403687419478024),(1480,74357239914028594649227462),(1481,70730683680981960566825122),(1482,2292152472179321693110489315483668),(1483,1396163716931960863),(1484,77077212210581484134981782),(1485,139104060211364),(1486,1099005867594391589),(1487,11363757346091440709657),(1488,812120101089475198925517692953),(1489,1148538315596882077),(1490,2080865),(1491,17046683745),(1492,2531609),(1493,1148557009711120574),(1494,7379400237759766667285),(1495,11363577184513824161817),(1496,118761551200389),(1497,2695449),(1498,2231322579062941979623303044972566),(1499,56497139303274704194274439410517426196),(1501,2393611563733162676467502080507924),(1502,2793753),(1503,1139529467276435661),(1505,1099002018432434377),(1506,3481897),(1507,10957762314144546209800),(1508,9002857884217955745829),(1509,75566940623001156706558099),(1510,12080390196),(1511,9076811516241478590614),(1512,102763306898245296610058260),(1513,9076897086833086128283),(1515,604184865207686419244234604676),(1516,1134986279256465449),(1517,9408965512753745215647),(1518,1121531562716471449),(1519,139104597016763),(1520,1121524412534292534),(1521,84628054238688839737745430),(1522,103669226351078687398985736),(1524,1013430327178879136),(1525,2793783),(1526,3088727),(1528,963880278937100359),(1529,9408884439714182512806),(1530,812122821762932697843544236040),(1531,1121531563521802409),(1532,9408852906269715513494),(1533,1143993478645424169),(1534,17282053251296826546201529867038933014),(1535,819742001116930071),(1536,67102393539577835217404049),(1537,16644022392),(1538,17047683192),(1539,9408852906269715611798),(1540,12214853686),(1541,17047142454),(1542,19275915527383199544317861489042161672),(1543,9664077865),(1544,9335124458625204953200),(1545,97318457376933),(1546,9150485846462082768921),(1547,123709554950239),(1548,102763306749625409194074141),(1549,846786653983331405525146026057),(1550,1139548161054679237),(1551,17046683769),(1552,2080889),(1553,16912449657),(1554,2064505),(1555,109959283810345),(1556,9297978755151536250903),(1557,1130537662727880868),(1558,1148538315999994054),(1559,631423777607526361175199858847),(1560,139654889152625),(1561,16040902799),(1562,933442456179874174058723950599),(1563,26598397344524330000916488),(1564,93696104730988573517668377),(1566,1139547610493419735),(1567,9408979023552425943199),(1568,84628054382809525573066757),(1569,2454463750953809558968432324689940),(1571,11437841578103627202598),(1573,1139514071965794452),(1574,812120101089506725772310945817),(1575,108312969494662),(1577,15680200863405396246536),(1578,2109588490735310581555671108583432),(1579,9076653868811560337447),(1580,102762974726249779869425732),(1581,232759024658503399257558917151),(1582,84930876147055783683063816),(1583,9335183041156771053688),(1584,999917878961684551),(1585,70730204155725630730969234),(1586,9261373541367982907558),(1587,2941239),(1589,108202698242201285109932073),(1591,64382642513860942950875268),(1592,9002857887516692086932),(1593,609136625549358428175966994566),(1594,1860020734655774742),(1595,73752444949314404689027219),(1596,131407076245695),(1597,118211795820692),(1598,1148554810553598168),(1599,76473782561659220706082997),(1600,11474343210751126437896),(1601,139654017458350),(1602,102763306749625409193877529),(1603,11437512780695877181465),(1604,12618469214426132832278),(1606,1396146123605008409),(1607,75264709141079201391853694),(1608,9408961004756541432034),(1609,1076486768202145926),(1610,1076488417469587590),(1611,981902380739747991),(1612,8302007724501753921695),(1613,11275329576),(1614,1067469673342738564),(1615,4990047236500344315685013342699654),(1616,5071211541165059919798140304507026),(1617,17047027752),(1618,9076811512392851906713),(1619,579421832443704351003906195496),(1620,9003078589189549891794),(1621,124825391341390493196632137),(1622,63778253305456582278062212),(1623,4990042280206309504225034221305990),(1624,616563660768709041800950734982),(1625,103367622112502831582208031),(1626,135805256892580),(1627,1148555360443285599),(1628,756671264898752552),(1629,9003078578194030567572),(1630,11275083816),(1632,123156577525800),(1633,136905037242564),(1634,9076770979996407218326),(1635,103366958029716727928627222),(1636,9187586568371679535305),(1638,255925562459833196645845100537817212301548029609189380),(1639,103669742931986839857840166),(1641,1148557009912316094),(1642,1099002018566676628),(1643,5801001907481576369783034735730710),(1644,74356907868130567932797063),(1645,1013428677844263113),(1647,846786653429897554816791928857),(1648,117112082866324),(1650,13909376486572957155350),(1653,14462706763836066160646),(1654,26297272838392927807053849),(1657,10330613578821393367060),(1659,118761551708308),(1664,16980590780),(1666,1148557008301646014),(1668,9002857884217955745925),(1670,1013428677843878047),(1671,16980590828),(1673,93091568137790504300855325),(1674,8523368657784919343254),(1675,1067452079008948356),(1676,2474746160557239841457292339200020),(1677,1148541614534877344),(1678,70126220906306276448305288),(1679,9187478466036428849302),(1680,139105000169660),(1681,140204712566941),(1683,1148557009576493229),(1687,136905574113496),(1688,9408979025201894645919),(1696,1121524412535177368),(1699,9076798002144061571207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608870,get4 s2608870 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608870 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x263c025878b1325 0x50e01c83f08097 0x13aa0bacc610c25 0x7f626386e70a7a) (w 0x241a0ffc7ab1011 0xf3440242018c2e 0x9561e688008407 0x17b2211c3cd1005)) (q (w 0x1b7457243cd879a 0x15de3708b608a2b 0x10f22f6c4c71a3d 0x115c100443d8a8a) (w 0x10ae29f842a88af 0x275a29fc5570bb1 0x1bac5e145d98de6 0x1a5638a8cd88c2f))) (q (q (w 0x23323c4c70d1509 0x73c46247a78e02 0x6d60e881b48f57 0x337a400c0111961) (w 0x151466d48038e02 0x201e36d89f2900b 0x2a62293c5270401 0x1c0461a48238dfa)) (q (w 0x2336380892c918b 0x1ce072807311c1 0x16162c2858b08b5 0x1d3462586c31975) (w 0x237607b837b0e96 0x22ba47ec01918c5 0x12c3c849078846 0x24b658382ee8f23)))) (q (q (q (w 0x2bda4a2c1e902f5 0x11ec3a649638e6a 0x2a1c54188cc92cf 0x52454b8802919b) (w 0x25ae086806b07ee 0x13fa4bac4b90bd1 0xfdc29584c5020a 0x1c3c61f44c58dfa)) (q (w 0x51c54b8a7c92f3 0x1bcc37e8a5692fb 0x26161fb860e9303 0x29c24c4c10d0291) (w 0x263e6188a6f0eda 0x264e399870f0d99 0x24744cbc32713d1 0x1aa417a499b93a2))) (q (q (w 0xff45a449d78d2e 0x12c66384f9020a 0x1ef443f85b093e7 0x1bf41fb84fe93ff) (w 0x2a6607c8c6e950b 0x2a64277843509d5 0x44416a83109693 0x1e4c3df80e096c3)) (q (w 0xa0410a40e18096 0x1efe5f685d88503 0x1bd44ee49a5934a 0x1a0c3b54b6d8de6) (w 0x279c3808a3e9773 0x124c2f14b6d96da 0x44408b80e08927 0x16fc2f24bc1821a))))) (q (q (q (q (w 0x7bc0e04bc3895e 0x2f9e421840097ab 0x1d1a3a8c2cf0ea1 0x7440a54bed8cd2) (w 0x195a618c10917df 0x12c46446578096 0x27de02589f69193 0x1a3c9c04b0f25)) (q (w 0x12c35b40078096 0x1e7e025879e8d6f 0x1a923cbc04b0f2d 0x12c3fe46a58096) (w 0x1ffe02587fe8ffb 0x1e6a3fdc04b0ff5 0x12c137479b8096 0x2636025898c84df))) (q (q (w 0xac2579c04b15e5 0x12c66642b18096 0x8be025822e986b 0x28aa463c04b118d) (w 0x12c3ef4a2b8096 0x246c2a18a3e8097 0x15042ac890e8fbf 0x153448647df8fbe)) (q (w 0x192c61e4c3b944a 0xfee1fd8612987b 0x1f7e38b87df1875 0x17bc11e86430c45) (w 0xc40bd819e9877 0x1eb20bdc00b006a 0x1a943f04c3f8f26 0x1c0c5a14c458426)))) (q (q (q (w 0x31464f589e91893 0x3186381870514b5 0x318e380810d12f9 0x2e9c5284c6981a6) (w 0x1dec3be8a4a974f 0x22b25d3cba718db 0x292400c800f002a 0x31be3cf845a9493)) (q (w 0x24ca37ac6f50e31 0x81c5c94c8b81a2 0x32c62908a7c9727 0xbc417980271889) (w 0xfe451584229977 0x1adc3e04cbf87ee 0x744084897c8f83 0x9c413c837e998f))) (q (q (w 0x8fc20986249997 0x2bc070423f8e22 0x167c2ce8854999b 0x33661d3876a99a3) (w 0x336e36d83671a25 0x24bc50a85331449 0x24be1ec8c6e8a67 0x2f4426d80db019a)) (q (w 0xfd426086d10a52 0x43418746d187f2 0x17fa5e8c2cd0e02 0x1c4c61d41438286) (w 0x337e026841699bb 0x20ee42a883b0801 0xc5212ac25510a9 0x1dfc5334ce3822a)))))) (q (q (q (q (q (w 0x33a6409825a99cf 0xc2a677c22b16a9 0x522678c22b020e 0xb943664cf581b2) (w 0x33ee3e6814899f3 0x1c1c59784c70581 0x33fe354898499fb 0x29e2681c22b04b5)) (q (w 0x4344664ad795ae 0x2f9e3cf8be69a0f 0x200a685c03707e1 0x17f2688c3110d56) (w 0x200a4fac5ff13ea 0x230c40d810d167a 0x105a59ec8b91506 0x1692689c5470ab6))) (q (q (w 0x27da68fc6e7098e 0xb02692c2cf05a2 0xfdc33c4d299a8e 0x30fe61f806c8cf3) (w 0x34ae38783af17b5 0x1d1a696c9f704ad 0x299c36e86610cba 0x2bca533ca5f0f0a)) (q (w 0x2a0c5424d338576 0x14d406c88069a6b 0x34e61ad82f29a6f 0x12b269dc9f70c25) (w 0x32c0a4485d90ba 0x16ac42a4d3d820a 0x116a69fc7970b4e 0x19846874d438b56)))) (q (q (q (w 0x1ac218465d8cba 0x178625c85e08cc3 0x298c52f865d19cd 0x42c3cf465d94ce) (w 0x162c5794a5f820a 0x10401f8d108b17 0x12e42b24a63821a 0x582533c5e50bc6)) (q (w 0xe2c3fe4161868a 0x3d45d84345872a 0xe5635186108717 0xbc412b82cb18ad) (w 0x2d9a579c7a90fea 0x1e5a5d8ccdb0d56 0x42c0a44c5781be 0x11c12d4ce780ba))) (q (q (w 0x3332687c4010082 0x1bcc4d284f9008a 0x22e4541851f0982 0xd62688c2010bb2) (w 0x640b3873d074a 0x25c42d837104fe 0x259416c8091012a 0x170c4bc473d8cba)) (q (w 0x7440848c429a8b 0x1e4426d4d498de6 0x1e7c1ff84fe9a97 0x15ac62c4d4d94be) (w 0x316641c845b07be 0x71c02782a90495 0x13e0f48859075e 0x24e452c8d2314b5))))) (q (q (q (q (w 0x250c42c89208497 0x1e7445742a99256 0x3092136c65b04da 0x1e7649e8c211a46) (w 0x22ba6a7c6650c21 0x170c0274d518ada 0x1fdc43d8598809f 0x15c443e85988fef)) (q (w 0x2a0c27f84f914be 0x138423783c71172 0x22ec56d84c109be 0x35563858b429aa7) (w 0x343c6abc4550b31 0x1e763c5879c9ab3 0x210e421887d1ab1 0x292c4f28d4512b5))) (q (q (w 0x35663c58c21184a 0x8d2136c65904d9 0xa5e12c825d052e 0x1eea6adc4b90bc9) (w 0x16646a988770912 0x137c270846f0ae2 0x354e45d8adb0982 0x167c6218a5f0b09)) (q (w 0x1b4c26f86f30bae 0x22ec56d84c10a3e 0x11c12c4d5d8bb2 0x85413382d69abf) (w 0x1f842b68297115e 0x1ac1fa8c350fce 0x1e4435b86a50846 0x42c082810d14be)))) (q (q (q (w 0x11bc54184f90792 0x1ba455e8a7085af 0x35861e0825c986b 0x358e011802b1882) (w 0x35961e483f70f22 0x434003826d05ad 0x13e41e4810b020a 0xb6442c42d79506)) (q (w 0x359e4f4895f14ee 0xb5a6b2c46f1ac9 0x137c2708d651ac6 0x1fd43e682e70da6) (w 0x13e445d8adb1186 0x2a0c26086f30a3e 0x42c08285d91172 0x99411a42d7934a))) (q (q (w 0xa5c140821504b6 0xa0c1d183c29ac7 0xa0410a826704ca 0xaa41bd8c348747) (w 0x359a154c9e505b2 0x96411182a90f02 0x1f843c587770746 0x50435b86a51042)) (q (w 0xb5c06980d7027e 0x230c3fa882d05ce 0x42c082810d0202 0x13e41e489a50212) (w 0x2a0c26086f30a3e 0x116a09fc5d91172 0x1e441368c4d090e 0x4341e38a5f000e))))))) (q (q (q (q (q (q (w 0x35820a0c4f7020a 0x310401187f50056 0x15c4673846f0282 0x22e4460884d09c2) (w 0x230c3e686f305ce 0x130428f86d309be 0x4fc2ec88bb15b6 0x291c6ad88ee8283)) (q (w 0x72c2eb8b631436 0x1224035806300ca 0x50427f81491886 0x13842b883c708de) (w 0x130437986d309be 0x2b6c46187cd0a3e 0x176445c8a831176 0x96a09fc13f0b36))) (q (q (w 0x215c4574141857e 0xb5e069879c8553 0x1f846b1413f827e 0x208635b86a50fce) (w 0x8ac681828104b1 0x23be3528be70fc2 0x30d612c828104b5 0x2440e08195014d)) (q (w 0x1ce47080e500e6 0x21c13f873d0fe5 0x6740d0821d02d2 0x342442d40878602) (w 0x90c0b380e506e2 0x170c02781c3048e 0x1ddc4dc83af10b2 0x1bb44b2892703d2)))) (q (q (q (w 0x1b4c28f8d491292 0x4344d082d90202 0x197409f89ad134a 0x8c21087908123) (w 0x78c0ec809081cb 0x41408580e5029a 0x268c37989a509f2 0x22e454188c30f9a)) (q (w 0x1b4c26f84e108de 0x22ec56d84c10a3e 0x329a048c13f0bb2 0x91c25b816b02ce) (w 0x216402788e10386 0x26e42f38067075e 0x121c2d58565085e 0x1e4422d841d0906))) (q (q (w 0x13cc26a871714be 0x21344d889a3027a 0x137c270846f1182 0x2b6c2b8859b0982) (w 0x25240f485d91176 0x404369851f1a92 0x24427b810b020a 0x4fc08689a105b2)) (q (w 0x259404341678cba 0x21e32e82d90dda 0x21c1b883ab1801 0x78447084b900e6) (w 0xf6c01189a7029a 0x4344d08167003a 0x230c3e689650202 0x22ec56d84c109c2))))) (q (q (q (q (w 0x7a4048859b0bb2 0x1b4c28f8d491292 0x2d8a039c65d027e 0x52424480230842) (w 0x8c0a6408789fe 0x230c3e68d5d0bae 0x2b6c26084e109be 0x1b4c28f85d91176)) (q (w 0x297c6a189b882cf 0x5344db80231a8a 0x1cc49381d9164a 0x4344d08167135a) (w 0x25240488571010e 0x26c44d186f31a92 0x22e454188c30f9a 0x1b4c26f84e108de))) (q (q (w 0x22ec56d84c10a3e 0x21a039c13f0bb2 0x13842378cb10ae2 0x1ca043c4c109be) (w 0x2dd425e407385ae 0x271c6a289d28123 0x4fe4dd894b13a2 0x1cc19f41678f02)) (q (w 0x1662039c717027a 0x1e2c4e6416988b2 0x23e4691891c832b 0x23ea0cec903123e) (w 0x43c0e0c9051a8a 0x32cc47d43718222 0x2eac57383b1120a 0xff4489870b0d06)))) (q (q (q (w 0xde41b8879f08b6 0x804374867f157a 0x1bcc28f84f9008a 0x120e32e88ff0982) (w 0x27644a88d451445 0x1cf619389ea8bcf 0x2bdc3f9c3271255 0x292a42cc73d0e66)) (q (w 0x1fa46b148e18f16 0x1fa63dd88550fb6 0x246401582bf04b9 0xdc42c480e50906) (w 0x1fd4100891d033a 0x13e4022846f1186 0x147c2ec88b91506 0x240c4d284c10de6))) (q (q (w 0xdc63bb891f1222 0xdc24d1c5b51145 0x2b6c26f84e10f02 0x147c36985d91176) (w 0xc1c61a43718982 0x1fac6b14b25915e 0xf361e684230fb6 0x1cf455e837b0fe5)) (q (w 0x11bc1fe8b630b12 0x9ac508473d8dd2 0xaf40ee87310746 0x115403688af10b2) (w 0x1cf42008d630406 0x4fc41b80b30982 0x1e44088810f1336 0x1f9440f8201008a)))))) (q (q (q (q (q (w 0x1ec43f18831105e 0xe8e23783df1072 0xf34457856d0fd1 0x2c92059c8210166) (w 0x116c21187e10ada 0x2cc088879f0d4a 0xe8c1fa842107ee 0x11423782010982)) (q (w 0xafc19389e48167 0x12e458e43a384ba 0x28746078bff0aba 0x292c15f8a71057e) (w 0xafc4e683a30606 0xf6c011802b04ba 0x20b44d286d30166 0x2a0c27c88c30fea))) (q (q (w 0x1bcc28f85d91172 0x31ba059c7770982 0x1f21d1c3db07ea 0x1e04059407d8aba) (w 0x22ec56d84df09c2 0x130428f85d90da6 0x2fca059c07306e2 0x29721b8c6410bde)) (q (w 0x2ce05983cd8f16 0x29521a1c343115d 0x2ca1b8ca1d06e2 0x91c31240b38f1a) (w 0x16242ca8c6e8e63 0x9c12e473d81b6 0x2bdc49547b1803e 0x21640ce47e98e66)))) (q (q (q (w 0x1e044cb47eb8e82 0xfd442e84308fe7 0x1fac3f98918903f 0x1fd468887b1057e) (w 0x1b23f5c5d91186 0x8d4158825b013e 0xff40d983930712 0x1cf4242848b07ea)) (q (w 0x1c3d787e704da 0x6043e086b70d4a 0x1fac06d81850312 0x1fd405782010da6) (w 0x11446187b90fb2 0x176445c8a8309f2 0x269426086f30a3e 0x29c4691893c80db))) (q (q (w 0x196c32c88ae8303 0x2ffc03e8a1c8313 0x207c525810111e2 0x29bc2c985870312) (w 0xafc18381811232 0x9c3d88259057a 0x8043698d11003e 0x1fd44d284d9018e)) (q (w 0x13e4460884d1186 0xc0c26086f30a3e 0x176445c8a8300da 0x2444241891e804f) (w 0x7dc46d407d922a 0xec460041b383da 0x23c45ff83790b86 0xaf415f81b31322))))) (q (q (q (q (w 0x19743748abd0202 0x1cf41fe84228367 0xc1442b8189115e 0x61426083c3070e) (w 0x1e7c2cb85890316 0x11405780db0d4a 0x30840d988e0830b 0x1624659830300fa)) (q (w 0x13e40c280db0b2a 0x20b4260851f1506 0x26942ec88b91186 0x29bc36986f30402) (w 0x9c2cb8185057e 0x804369877700da 0x20b44d280b300e6 0x22e454184f91186))) (q (q (w 0x1304379851f0bb2 0x1b615987fa804f 0xb7418681790319 0x83418082cb05b6) (w 0xd94177407d84ae 0xfdc14b418b841e 0x83c303418d8842 0x1e7c21141b3859a)) (q (w 0x24f45ac8abc852f 0x1b9453882b39322 0xa6c34942dd8cba 0x309214dc2b504b6) (w 0x1ff414a829b05ba 0x161c4578655059e 0x107c101856d0b12 0x3943c883f70746)))) (q (q (q (w 0x130437986d3041e 0xddc46187f51172 0x1a9423785d9117e 0x1e42072c79f113e) (w 0x1adc3f380e5031a 0x11bc46187f50402 0x22ec56d84df09c2 0x2a0c27c80450da6)) (q (w 0x1bcc28f85d91172 0x3562072c9a50982 0xef412e410f821e 0x394108802305de) (w 0x22ec56d84e1021e 0x1fd43d484c10a3e 0x1b4c4d285d91186 0xfd41ef40e5879a))) (q (q (w 0x21dc43d87bb106a 0x952087c46f0b32 0xaa212ac3f507ee 0xa6e1fa82550ff2) (w 0x1ddc03980e50165 0x30fc0ea83c281cb 0xac43fd825b0726 0xaa610086a50f2e)) (q (w 0x183415483890691 0x15bc4578cbf0406 0x33c35284c10ada 0xbac10780df0402) (w 0x2dec52a42b585da 0x30844f289911822 0x19743c586e517da 0x1c944298341184a)))))))) (q (q (q (q (q (q (q (w 0x1b4c1fb8cbf115e 0xb763c084c10de6 0xaa610089f70551 0x292c25c855d0bd1) (w 0xc164788a1d1232 0x9441e181cb03aa 0xc12128cb150c22 0x303c48c8a4b03ee)) (q (w 0xd240d283c3057a 0xe2433282510d46 0x6965f382a904d6 0xad42cc844b05ba) (w 0x1b4c10782eb05da 0x20b445c80dd0de6 0x1f042ec88c30fea 0x229443e80cf01be))) (q (q (w 0x1e0410080451456 0xacc61042518f16 0x309432e878b0dca 0xac412b8235052a) (w 0x15b44294235859e 0x8d417888af06ba 0x1bcc36983f7197e 0x1fd445c80dd0982)) (q (w 0x28ac2ec88c30f52 0x37c35b87e70d4a 0x2bca11ac781019e 0x1e2c61089e50e1e) (w 0x30fc0ea83c3070a 0xb3c17482b104ba 0x80435287f5105a 0x2f9c225884284d7)))) (q (q (q (w 0xd941ae825713ee 0x8d413582f1077a 0x33c06f80dd0da6 0x176446187a90fea) (w 0x9443c082011456 0x33c06f87c10202 0x5a211ac201008a 0x3743c0823508a2)) (q (w 0x8040228a2b10fa 0x8d6387832282d3 0x9462c9858710a9 0x2af2036c2b900d9) (w 0x2d643a5426b8dca 0x1e2c3728991127a 0x1fec14a8c250cba 0x215445787250e5e))) (q (q (w 0x1b4c1fa8cbf07b2 0x22e406e84c10de6 0xace175820f0bb2 0xacc3c8844b0349) (w 0x1bcc10782eb05da 0x230c3fa882d1172 0x37c06787970f82 0x8040228a2b114a)) (q (w 0x22ec56d816909b6 0x147c36984c10bb2 0xa2415441a58f16 0x1a9416782e90562) (w 0xd7469642898402 0xa2417883bd06ca 0x112c238847317ce 0x20b40d2818d0f22))))) (q (q (q (q (w 0x1f0446187a90fea 0x37c02286b70fce 0x5a426d8201019e 0x13042ec88bb15b6) (w 0x1e2c52e851f0da6 0x1bcc45c8a8309f2 0x147c26085d9134a 0x5a6072877700e6)) (q (w 0x63a013c0271399 0xdac14283c30356 0x6960e782150502 0xf0c1b5835f13ed) (w 0x95c61f809f035a 0x27e0e7820104ba 0xef4158815f031d 0x11ac2398be7013e))) (q (q (w 0x6940c687910896 0x73c3f387e104da 0x1f0435b86a5000e 0x9c26d8029199a) (w 0x5a403982010da6 0x20b407280af0f16 0x230c3dc87d50fea 0x13e402288bb15b6)) (q (w 0x147c2ec88b91506 0x27e4d284c10de6 0x39639583630e85 0x35420afc44b1aad) (w 0x138423783a30406 0xb340c4851f09be 0xfdc36986f30982 0x2d54129843082d3)))) (q (q (q (w 0x214c2cc838708da 0x130465f88af0ada 0x63626c887d059a 0x69612b82250ff5) (w 0xbc41de836506ba 0xa6414f41ab859a 0x12c158838d044a 0x22bc1ec83a30e5e)) (q (w 0x5a40c68cbf09b6 0x147c1fa83f70cf6 0x213445d8adb1036 0x130445c81891182) (w 0x229435286d30de6 0x230c3d48cdb0f3e 0x63610782cd0bb2 0x137c270846f0f21))) (q (q (w 0x8be115822e835b 0x9b6225815f1a95 0x6340d6822f17ce 0x1e2c66d81ab041e) (w 0x1fd440d851f0f02 0x22ec56d88c30f52 0x176445c82cd0312 0x1e5c36986f30982)) (q (w 0x29aa0c6c79f10fa 0x45c0c641ab8b6e 0x63603982010222 0xa2606f82110539) (w 0xd941ae82b10349 0x2d520d2c2cd05e2 0x21f4136429984a6 0xa240c6426d8f3e)))))) (q (q (q (q (q (w 0x6362ec88c30f52 0x23c433384b116b5 0x170c2f28a6f1736 0x72c5258c2112b6) (w 0x116c18485690786 0xf6404e825b0d26 0x136c1eb8421083e 0xa14047867d0e7a)) (q (w 0x9941348283050e 0x1b4c10682150502 0x20b408a851f0982 0x2b6c46187b90fea) (w 0x176445f83771176 0x1e5c3da879f114a 0x44435283f50fc2 0x1cf2047c3f7022e))) (q (q (w 0x108418384db0312 0x22ba04ec25d04ae 0x20c183818f068e 0x136c21083d904b2) (w 0xef415e83c1004e 0x1ecc3ea81150f16 0x1a9410187970f9e 0xfd4047809d07ee)) (q (w 0x1ddc0c680b31a22 0x22ec56d8a8309f2 0x44408b88c30fea 0x27c4d285d91172) (w 0x130428f80730402 0x27415b86d30de6 0x230c3fa86d3011e 0x2cc68888bb15b6)))) (q (q (q (w 0x80408b8777031a 0xfd44d2811100e6 0x176445c8a8309f2 0x1304379851f013e) (w 0x22bc39486d08107 0x108461a83070312 0x80c041859709b6 0x2b6c46187f50da6)) (q (w 0x6340598d111176 0x44435287e10eee 0x269408b80730402 0x22e454184f907ee) (w 0x1bcc28f809f0bb2 0x61426d40838982 0x8ac5f3844b0f22 0x1f84260821504ae))) (q (q (w 0x23e08b81110d4a 0x59461f81dd031d 0x1e44225844f11de 0x1bcc369818509b6) (w 0x45445c851f0982 0x230c3ea87f5105a 0x1f3c2ec88bb15b6 0x80408b81110f2e)) (q (w 0x23c1338283050a 0x130454184f91a22 0x20b43fa88bb15b6 0x26942ec88b91186) (w 0x1b4c379851f0402 0x115442988ae813b 0x8ac1838be70406 0x23c133809d04ae))))) (q (q (q (q (w 0x230c3fa882d0da6 0x2a0c27c88bb15b6 0x1bcc28f85d91172 0x1a943cf8d110982) (w 0x269408b82010222 0x6343c58026811f 0x176445c8a8309f2 0x269426086f30a3e)) (q (w 0x9e26d8777013e 0x30fc477844b0f22 0x1fd4369808f057a 0x2cc45d8adb1186) (w 0x22e454184f9031a 0x1304379851f0bb2 0x1cc10081110eee 0x20c04f89a5022e))) (q (q (w 0x1d0c3328394811f 0x95c10a828304ca 0x3941158c3f00da 0x11442388be711de) (w 0x165c26d87910896 0x1fd4369808f0efe 0x22ec4688adb1186 0x6340598d11162a)) (q (w 0x176445c8a8309f2 0x1ddc26086f30a3e 0x1f843cf88a50f2e 0x1cc10081110d4a) (w 0x20c04f89a5022e 0x20e0bf83c280db 0x2cc0368029004d 0x22e454184f9031a)))) (q (q (q (w 0x2b6c3bb89a50de6 0x130404f85d91176 0xbca013c51f0da6 0xe8c168829b0686) (w 0x9a036c4c104aa 0xe9c4fd40278f1a 0x26444f286690e1e 0x197437287330e8e)) (q (w 0x276537859b011f 0x29c2036c3f900d9 0xfe41d1409d813a 0x274013409f87b2) (w 0x277c4bc8954813b 0x3960f689208167 0x256a0b2c0411abd 0xf412c417f92f2))) (q (q (w 0xf60b284ff0086 0x2942021c7770139 0xc43b8409d8166 0x10a059c6050063) (w 0x44c27f40438f16 0x61602d825a82cb 0x636107836d05dd 0x21dc27f81110f25)) (q (w 0x63e2378599021e 0x80a05ac1110169 0x894457848d0c2a 0x12c428816908b6) (w 0x1a940d6879f0366 0xd840c180b5000e 0xa2458a881b1182 0x231437988b90312))))))) (q (q (q (q (q (q (w 0x11bc16682f30ae2 0x147c36984df09c2 0x83c45d8adb0982 0x176446187a9053a) (w 0x1b408884fe8097 0x16846688b630f2e 0x11bc025818f0b3e 0x2b6c26f84e10ae2)) (q (w 0x1ea41448a831176 0x1bcc45c81891186 0x176416688c50da6 0x10ba025c4c10a3e) (w 0x121c13683870532 0x221c2d888530912 0x108c45787770ae6 0x1e9c0d2820f045e))) (q (q (w 0x22ec56d87f51036 0x22e40c488c1109a 0x28ac06e86d30de6 0x12c06787970d4a) (w 0x130428f82cd118a 0x230c3d482890402 0x1d5c30a404b8bb2 0x241a036c22b19de)) (q (w 0xc44187822b0eaa 0x10c025802682d3 0x1662021c78d00e6 0x1e04021404b8ad6) (w 0x16b408c84fe8087 0x1c22d87c30912 0x37c10084c11456 0x1842164007819e)))) (q (q (q (w 0x8ac30a411987f2 0x16b404e8a4e834b 0x6ce2cd859f0b56 0x21fc1fc81650b61) (w 0x59600087bd16c6 0xa0427f83ff1a1d 0x1cf401e81190226 0x1f8441e80cd01b6)) (q (w 0x13043fc87bd0fee 0xc9c48c403d89b2 0x4660ca878b13ca 0x1cf20eec6c10bf9) (w 0x1cc08c4203819a 0xe8c41d41198086 0x1e9c27f822b05aa 0x130408a85ad172e))) (q (q (w 0x1bcc5cb8229079a 0x22e454188c31036 0x137c270846f0ae2 0x2b6c260851f0da6) (w 0x2d0a10ac5d91176 0xde412ac70b0d06 0x1ccc3a5899114aa 0x29c4132c65d0dd2)) (q (w 0x694134c78b04cf 0x166c244826d891a 0xa041e689fe8503 0xa160888a0c8507) (w 0x2c5437987770505 0x8c12c42839172 0x9665b0879f0056 0x11bc2b882830329))))) (q (q (q (q (w 0x147c36984df09c2 0x176445d8adb0982 0x8566128201042a 0xa0e014809f17cd) (w 0x3841b8801f0861 0xf4101846d14e2 0x1e2c52e828309b6 0xa1411182290456)) (q (w 0x804369838f172e 0x2b6c46187f51036 0xfcc460884d1176 0x2a0c28f811509fe) (w 0x130437985d91172 0x16a42d685af042a 0xf60208c34803f 0xf427f40e18452))) (q (q (w 0x1f7435b81170452 0x80e3348220807b 0x992141c0430329 0xa1e54282658f16) (w 0x964417822b0801 0xf7c3f1883101c2 0x386227845918b2 0x176445c8a83050d)) (q (w 0x38460f84c10a3e 0x147c37986d309ee 0x1fd440d859b0402 0x176445d8adb1186) (w 0x311c3b340e18052 0x69430986710d52 0x166c58a82650456 0x22e4461881b004e)))) (q (q (q (w 0xde212cc6f30bb2 0xadc0e3807d012a 0xc3411788f7070a 0x184c61a86a900d2) (w 0x267437480c70456 0x25840f682690cba 0x1f6c12c891f14a2 0x2f043c9879102fa)) (q (w 0x13fc08080af022e 0x1164227856901c2 0x80428f84c10de6 0x10c013859b00e6) (w 0x2a0c46187f51036 0xa42ec88b9162a 0x27fc1ec840080fb 0x2d8427f81890456))) (q (q (w 0x210400281110162 0x16c443f8883007a 0x130437986d300fa 0x9c03982010a3e) (w 0x230c3fa881b0086 0xa42ec88b91506 0x22e458a86f30502 0x46400f82150bb2)) (q (w 0xa0c03980270086 0x1aa41c68d4e800b 0x99c11583110616 0x16c4441883f0f16) (w 0x166c379848909ee 0x22e458a88c31036 0x602014c56b0bb2 0x1e2c43f803d01b6)))))) (q (q (q (q (q (w 0x15ac46187f50b62 0x136c01484ff015e 0x7c36988bb15b6 0x22e4541851f0402) (w 0x85426086f30bb2 0x1426d802904da 0x147c26086f30da6 0x2c5445d8adb0b36)) (q (w 0x46400f85d91172 0xa0c03980270086 0x9fa002c7771846 0x197434e401f8cba) (w 0xa632e8b58804f 0x9ea01ec65d1699 0x19741d340438cba 0x2be32e837880fb))) (q (q (w 0x3a058c65d185d 0x197400a400f8cba 0x6632e8018802b 0x2cfa070c65d11bd) (w 0x197457341198cba 0x85632e8acc8303 0x3362117c65d11f9 0x19745c942598cba)) (q (w 0x1d9c61981c684cb 0x292a134c3af04cf 0x3c458426d8efe 0x1e043c6800484f7) (w 0x70448f4005849e 0x3c00c88928383 0xa062ca89fe84ff 0x29aa141c0191115)))) (q (q (q (w 0x2282143c4b3095e 0xa260078019002a 0x1ce00280731201 0x28ac14cc2cd1189) (w 0x6400a827a8537 0x3c00c885a8553 0x26ec06c89048563 0x23ec06c894a8567)) (q (w 0x147c260829a856b 0x10602084fe8537 0xc9403942b78f3e 0xadc61842b9864e) (w 0x1bcc26080cb0212 0x1ffc21142b78a3e 0xb763218ae085ab 0xa0e00780150505))) (q (q (w 0x8c2174c55d1245 0xd943fe42318c1a 0xadc22d42eb86ba 0x3644e342b793fe) (w 0x1a0c08c42ed9222 0xc1e5a189fb060b 0x1ccc47f83098e16 0x11c1898bda8683)) (q (w 0xd0e49c8be70e16 0x22ec56d82d709bd 0x147c36984c10bb2 0xfe427f42d789a2) (w 0xd263c589e4868f 0x7c38583a904cd 0xec45cc42678162 0x2bc3a4826686c3))))) (q (q (q (q (w 0x1ccc37481ed06c2 0x1e2c19889b286c7 0xb5e16b8371800a 0xde648c80d91399) (w 0x2e3447c80dd1205 0x137c3c583788713 0xb5c2ec88bb15b6 0xe4e260851f0da6)) (q (w 0xe5638583b11771 0x99a1d1c6710ecd 0x45c1a3426786c2 0xe9e16b8194868f) (w 0x39658880e5126d 0x141dec78b1365 0x2dd45d18b5a8783 0x199c00f83b11552))) (q (q (w 0x256c1ba837d1322 0x1ccc13585e50e8e 0x1e2c525893d0dca 0xb3406e87a701ca) (w 0x166c3c68349074e 0x137c461881b184a 0x1b4c2ec88bb15b6 0x307c1c984c10a3e)) (q (w 0x2b6c1bc84de8727 0x1b4c26085d91176 0xa413543a78a3e 0xe9e3c583a68803) (w 0xe9c002832b1365 0xb5e3c582d70726 0x1efc40143938baa 0xada1d3c51f0982)))) (q (q (q (w 0x22e406b87cd1506 0x1b4c2ec8d491186 0x14c16b856b0a3e 0x298c3cf42b78b5a) (w 0x2a3c0a5810301ae 0x40e08a851f0de6 0x11c3cb80d7010d 0x40c0d482850616)) (q (w 0x206c3e68adb1506 0x176446188bb1172 0x147c37986d3074e 0xd1c1a14103822a) (w 0x35c06587971a9a 0x206c56d8a8309c2 0x22e423788871102 0x1fdc2d888c31176))) (q (q (w 0xe9c08684890bb2 0x13040ce89371242 0x15ac28f86f30da6 0x676399874105ae) (w 0x27fc24483a709a1 0x3564691819d0b2a 0x309402982d70ad6 0x165415b419d8726)) (q (w 0xb5c61289050fd2 0x116c08184d08353 0x6a43ce859510aa 0xb5c2b5819d0b5a) (w 0xb72081c0530726 0x2bf20cec6ed0432 0x1e2c49e41a9800a 0xae41b88102856f))))))))) (q (q (q (q (q (q (q (q (w 0xb140524103832a 0x66c0d081bb0052 0xeb42004085810a 0xb1639987650377) (w 0xd0e16b858d04d9 0xb4401581650f2d 0x59627082f305de 0x1e5c14281610169)) (q (w 0xa6c17a84e10056 0x1b4c2608299059a 0x206c460851f0de6 0x22ec56d88c30f52) (w 0x43404341618fa2 0xdc628f86f30da6 0x11bc2b581b30fed 0xdc436984c109c2))) (q (q (w 0x22ec56d88b91506 0x1bcc57a88c30f9a 0x2720d9c9f90a3e 0x2f8a1d3ca4f0b36) (w 0xdc40d983a70212 0x22e43e68adb1506 0xbb457a88c31176 0x1bcc1c989f91222)) (q (w 0x40c17382d70a3e 0x1e2c04741b38686 0xe4c527859b06e3 0x28ac27043a78686) (w 0x27fc2d8846f110e 0x58443c44218ad6 0x1b4c210815f10fa 0x130428f82990ad6)))) (q (q (q (w 0x1e9c0b0c8bb15b6 0x206c166813d0402 0x230c3d48cdb1186 0xe4c1d386f5059a) (w 0x147c36983430366 0x24720d9c10305ae 0x8cc14f41c18382 0xed41b287e50f36)) (q (w 0x21dc167860f0776 0xbbc244848f091a 0x16640a682f513ae 0x8c01580010fee) (w 0x115c2708d5308de 0x1f343d48adb162a 0x2bd446188bb1172 0x13043c081c101b2))) (q (q (w 0x1428f86f30da6 0x174c08182d70ad6 0x2a0c04340018366 0x22e41e587cd15b6) (w 0x2bd408488c31176 0x147c37986d301b2 0x234c48941c18206 0x44c27f83f307fe)) (q (w 0x147c37984c1000e 0x2a0c48280730ad6 0x5942c985d91172 0x13042c9825106d2) (w 0x15ac28f86f30da6 0x8042d685d305ae 0x22ec56d88c30f52 0x7042ec88b91506))))) (q (q (q (q (w 0x1e08181b30002 0x1c3c00382c51239 0x70447f88f9120a 0x3562000c59b0002) (w 0x310a003c1b30ba6 0x1ce3798109039a 0x1c03983711239 0x1b4c00080dd0b2e)) (q (w 0x40c16b859b0a3e 0x1e2ae85e08003 0x26dc4d08d451291 0xf04195834880e7) (w 0x8c445740018002 0xa6c35b88530fce 0x11bc27080df019e 0xc4427f839d0732))) (q (q (w 0x16b408a8a9d0fee 0x14379878102c2 0x6cc2e982d70ad6 0x14c16684c10532) (w 0x2b6c461881b0606 0x1bd445c8a831176 0x40c369851f0002 0xdb405a8c4481bf)) (q (w 0xbcc270802b0306 0x2b6c06f80dd053a 0x230c45d88c10f52 0x1bd414c82cd00a6) (w 0x130408180010606 0xb5c002851f0da6 0xeac1d2801e8003 0x60008c1e816b)))) (q (q (q (w 0x1d8206fc10d1349 0x106c24c81038936 0x2eac24f85ce82c3 0xac0d6416593f6) (w 0x706146874c8367 0x24620e6cb1f1209 0x4fa118c93d01a6 0x9b4527413f8212)) (q (w 0x946057874a8467 0x27cc4f0426d8dd2 0x534057802304aa 0x7643a585c309c2) (w 0x25342ca858901a6 0x42439987e90dd2 0xf24369890513d2 0x1bcc28f84f9008a))) (q (q (w 0x4240b342998982 0xa6450287e882cf 0x147c36984c113d2 0x1e04482896d13be) (w 0x230c3e689a50572 0x22e454188bb15b6 0x59c48142998bb2 0x1e3400089a50532)) (q (w 0x59c06f84d082cf 0x173452441678002 0x170c1b142998b8e 0x25944db89490537) (w 0x4040d481150662 0x1e0400288e1134a 0x654000878d02ce 0x6a62e1894c82cf)))))) (q (q (q (q (q (w 0x6b214fc6891521 0xbd215cc02b013e 0x23820d9c4e10366 0x171c52442c58f1a) (w 0x26940848d5885af 0xd264698a588687 0x43c6834309a1 0xd8e1b084008687)) (q (w 0x23fc0808781123a 0x336c47c81e90b86 0x176446187a9059a 0x269408a88fb058a) (w 0x41a180df02ce 0xd0e12a840081bf 0xa21b6c1f3056d 0x17bc55e86250476))) (q (q (w 0xe4e38586e50c86 0x27641fb839993c2 0xfcc4b689e91256 0xdb4174832b01ba) (w 0x1e040808005077a 0xd8a1cec0dd018e 0x252449383a58b86 0x10021d3c965136e)) (q (w 0x25442e1836112ee 0xe941c989568777 0x4c3c5888e8727 0xe4c1e5c017001a) (w 0xfcc61283bb07ee 0x143c083a705d2 0x45407280c70202 0x22e454184f9073a)))) (q (q (q (w 0x1304379851f0bb2 0x37400089a5058a 0xadc06f878d02ce 0xbba072c16701ba) (w 0xd9c2c482d10572 0x4f4100836d19b6 0x137c02288c30f52 0x22ec56d84c109c2)) (q (w 0xade369851f0bb2 0x9fa158c0150561 0x16d4195827f802a 0x15745e185e310e6) (w 0xae419589d88573 0xd261a489e88573 0xcac495896d0731 0xfcc15c83f70692))) (q (q (w 0xb4404f82b88693 0xf041a48cdb0b12 0x1ea409e8201056e 0x2a0c27c87811186) (w 0x44d286f31172 0x138426f82c501be 0x22ec56d84c101ca 0x1b4c28f81670bb2)) (q (w 0xac1b28c44856f 0x44414e82f30573 0x39427082b7059a 0x2b6c54184f9008a) (w 0x230c45d88b90f52 0x4f410085d9134a 0x1b4c260816701be 0x4002851f0de6))))) (q (q (q (q (w 0xd6400f40019842 0x1161ed892e800b 0x30ea06fc3c716c5 0x39638988d30cbe) (w 0x59e2db85c10551 0x2462000c7770001 0x7cc174429d81b2 0xba62db88a2856f)) (q (w 0x2822000c3cd0001 0x18921a4c12f0252 0xe4e323836d993e 0x246a1ccc65f0c45) (w 0x247a1cec93f01a6 0x24421d3c94301a6 0x23ea1ddc93701a6 0x1fda1e0c92101a6))) (q (q (w 0x85c5be442188de 0x46c0908a088847 0x7ae0f584e08863 0x19241ca868318c9) (w 0x2a3a11dc23b0e16 0x112e26084e1177a 0x232a227cccf1005 0x76459d44518b82)) (q (w 0x115648d893f073a 0x21a22cc5c71195 0x2b6c3e5845b96ba 0x7a236c8151032) (w 0x1a0c64844718cd2 0x19ba241c64708e7 0x180c2ff848588f6 0x12365a983f08917)))) (q (q (q (w 0x112a247ccfb10e9 0x327226cc0d303b2 0x15b630185ff006e 0x232a2b9c16b1195) (w 0x1a1c3b545879746 0x164e5f288028b1b 0x33222d0cc5d0295 0xfc401e45b18ca2)) (q (w 0x176615681188bab 0x17862e18d310161 0x10ba303c73317b5 0xc944f3460d9096) (w 0x1e14525460f8002 0x19563c289188c93 0x1dec32ec32f13d5 0x183e199860e8ccb))) (q (q (w 0x2c6233dcd350f89 0x1de4536467d8002 0x1a046aa469d94ea 0x17bc321856c8d47) (w 0x1ade50f83f714ae 0x1b462da85bf1195 0x7a37ac0011805 0x2bc5be830105b6)) (q (w 0x1adc12a85ef0c86 0x166c1fb821914ae 0xe740ec8c630fe2 0x29d43998af7127e) (w 0x265426a8a1f1632 0x29cc55a891b0a42 0x180c35d89fa8d6f 0x164450083d7070a))))))) (q (q (q (q (q (q (w 0x24fc0ec839d08aa 0xb4c69945919236 0xe3c64382950786 0x2af44ff835b015e) (w 0x29b42c885890b2a 0x8643278a871056 0x166c24487c50f96 0x76463187f1151e)) (q (w 0x1ccc57b893f073a 0x29cc35b8b1914ea 0x148408686f5156a 0x93c2608ae31236) (w 0x183c18180530e02 0x11622c8c001132a 0x1e3c53644598b9a 0x164600085910c1f))) (q (q (w 0x292a35bc77b14dd 0x164237aca4f0ede 0x1e144e645918666 0x1644394c9d10e4b) (w 0x226467f830e8e57 0x2a1443a88711036 0xe14338872f8e02 0x1cf63818cd31686)) (q (w 0xd6c397868f0785 0x252c55e81d1071e 0x21d4416873d0b86 0x1dec4e986dd150a) (w 0x271c2ad89c10a32 0x31a2397c10d0f1e 0x27ec494859b03b2 0x120c55e81190052)))) (q (q (q (w 0x240c39789c90bde 0x1ccc63e8ae30a32 0x13043bd89d30e06 0xcb44dd8969049e) (w 0x44e786dd0c9a 0x16462c8872b139a 0x2f42395c9bf13cd 0x112397c10d08da)) (q (w 0x2c3c04347438b56 0x20244078a830f96 0x5223aaca7f010f 0xac01088070f8e) (w 0x1d5e08687548043 0x31c06e82b7127d 0x1dae4df8960856f 0xb345b38b0719b5))) (q (q (w 0x1dc604382f28edf 0x222a3bfc2230621 0x316a094c129025e 0x1e462d18781871e) (w 0x1d5606c86db0ea9 0x22d23cdc8d314ad 0x1b6c57f479f8002 0x1ec61d583228f5f)) (q (w 0x29fa3d9c7831499 0x16d446547b986b6 0x1ef644b89848f77 0x1d5608687010ea9) (w 0x250a3dfc1d1028d 0x166c54d47c18ee6 0x1dcc3c28a708f87 0x1f56196879e8fa3))))) (q (q (q (q (w 0x1f6e37e870113c1 0x1f7632a83370f3d 0x1f8e5558b5f0f4d 0x1f743f2c3371239) (w 0x12a23f3c79f0fbb 0x1e144f247e98b86 0xda402987550fd7 0x1b6c3ab47f38b22)) (q (w 0x1f543f9475781b2 0xe3c54547d58fce 0x11bc02547f383a2 0x2cec2258c6310fa) (w 0x2f441c683b50ffe 0xd9c1b2835d08da 0x27a4380810d0eaa 0x3643ea8a0b065a))) (q (q (w 0x1b6c26085d30fce 0x1272025c79f0b22 0x12762b1891f0c9a 0x1f9e3ea87e50f3d) (w 0x162a3fcc5a3198d 0x16741b2835d071a 0x1d5c5458b3b0912 0x1c0408687f118c6)) (q (w 0x3640f1832d13d2 0x1f545278a0b0fce 0x164436d84c10096 0x1c141c9404b8f3e) (w 0x162e24a86b28727 0x1e7c02585210fb9 0x2c0456d81b28097 0x2d7c53e41b38db6)))) (q (q (q (w 0x1e7e08a85a30f4e 0xbcc17a83650425 0x13fc015810e8427 0x336c17a84e109be) (w 0x20645808adb16ba 0x1b6c260830f102a 0x235453e402b859a 0x21bc02081488fab)) (q (w 0x1e6a020c10b0f8e 0x1e6e27f8a8507e6 0x2eba3eec77b14e9 0x36436d82f30572) (w 0x234c5418c888573 0x51c4f389810f8a 0x3640f18c6312fa 0x1ff655d85e28fcf))) (q (q (w 0x179455d84a3084d 0xd9c425893f0952 0x1b6c27087af10ce 0x224092481f949a) (w 0x2aec439411d823a 0x232a092ca4d143e 0x2eaa410cc990b6e 0x20be38586830762)) (q (w 0x166c41ac1530bc5 0xfdc3f1483783e6 0xd0c1d28a5712ba 0xb3441b867d14ea) (w 0xcac2f189e71576 0x164406e893f03e6 0x293448d89950096 0xaa1a1c59b0002)))))) (q (q (q (q (q (w 0xe9638085a70722 0x157433383b10121 0x17943a38401010a 0x1ccc37280eb0952) (w 0x1224140407980f2 0x2c3c27f857109be 0x336c404880f1506 0x10c403c8085927e)) (q (w 0x281c36d84c10346 0x1c042cd8a4d132a 0x24653a8b03059a 0x1c042d4838f0055) (w 0x25740f680908057 0x1d0458183a50056 0x246a048ca4d140e 0x2af2140c0011606))) (q (q (w 0xd8404284018052 0xac53a895d03da 0xa0438082cd074a 0x1b6c26083430122) (w 0x265450387410b22 0x293402586e51236 0x2c0a042c59b0002 0x7b43fe40918002)) (q (w 0x2fb23feca4d1236 0x16ac53a82670e66 0x203c5878571008a 0xf6c35287e10426) (w 0x7b41a1881f0ffa 0x45408b811112ba 0x40427b8091059a 0x93c260859b010a)))) (q (q (q (w 0x265450385910db6 0x293402586e51236 0x1e449f40858002 0x336c0f685c30862) (w 0xe3c3d48a7512ba 0x29f43ea88750722 0xb3438089950202 0x24fc1b0840080f3)) (q (w 0x257466d81ed0b86 0xe441c787a914ea 0x265453e87d510ea 0x682048c2cd0e02) (w 0x494410421386b6 0x7b450f8abb0ffa 0x1eba1a1ca4d1236 0xa4c133436187ae))) (q (q (w 0x1ccc2e18abd0e8e 0x25740f6867d14ea 0xa0403c8091022a 0x246c4ca8591010a) (w 0x4526804b0dca 0x2160c38cd680f3 0x1d9c35e86870b0d 0x199c01483b10eca)) (q (w 0x1b944ca87470e96 0x430740918e66 0x199c22c407980f2 0x1ccc37280910e8e) (w 0x1be42d78cc68123 0x16a42d68420830f 0x279c6a28c048503 0x10c60008a4d0096))))) (q (q (q (q (w 0xbcc27082811535 0x2c0456d8a8306b6 0x29d43e387c5157a 0x7440c381471676) (w 0x5f4218895d0212 0x281c3a086db0982 0x1b942c8807901b2 0xf7a22cc0010096)) (q (w 0x2a0c01088330f36 0x1f141778855100e 0x51c04385950f8e 0x281c36d84c108aa) (w 0x7641b380d9027a 0x7743a34021927e 0x776372866707c6 0x336c08c8cb71535))) (q (q (w 0x2af45808a831996 0x1f1c3e287330e1e 0x4240c3814714ea 0x24fc0ec843112ba) (w 0x3644ca82e708b2 0x1b944f3859100f2 0x1f9a1efc04b0002 0xf7a218c1090b46)) (q (w 0x10821efc0010c1e 0x1fc459d85690912 0x12bc0f088cb0896 0x17942b288f30966) (w 0x13542cd84a914ce 0x281c3a084c109e6 0x7a40be810d027a 0x1ea453f4459949a)))) (q (q (q (w 0x32c43ea83b510ea 0xb3438080d918c6 0x2ea44724587821a 0x19f616681d919b6) (w 0x257406c86db08b1 0x161c08687010fe6 0x29fa22cc67d127e 0xe3458087ff06ca)) (q (w 0x2cec3e38585070e 0x78c679859f1516 0x4342c384590b0b 0x1b6c26083df0e02) (w 0x3640008a070096 0x2cea03cc59100f2 0xe920edc58f03b6 0x219440a43df821a))) (q (q (w 0x1e6e19b89188b1f 0x1f8603c859101b2 0x136c253c4a70fed 0x109e4318845084e) (w 0x1e226dc77b0fc1 0xcb44f247e18f36 0x13840ec84208fcf 0x1f3456d814708ae)) (q (w 0x2a1445e887510de 0xa5a210c6db0982 0x1b6c3d78d1907b6 0x1f9c1ef8586852f) (w 0x136c3a085910fc2 0x1df402580791406 0x115e19b890487bf 0x10c39a837f0e95)))))))) (q (q (q (q (q (q (w 0xab402a801504f2 0x188c1c984110cbe 0x19a4333825f16f2 0x13841eb8cc30c06) (w 0x191c38284c109e6 0x115a021c5ef0dba 0x1dec1ef425f865a 0x115e12a811887bf)) (q (w 0x25b44f08733060d 0x136e63086dd13d6 0x10823f0c59b065a 0x36408485a90b5a) (w 0x17ac40387bc8843 0x18042ff836707ae 0x100433482171256 0x1c0c3388d310162))) (q (q (w 0x27ac4b68c51129a 0x108404e864d065a 0x1d042cd87e10dfa 0xf7c12f80d90dba) (w 0x2762c8804b00f2 0x1efa2f5c35b1579 0x6a426d47bd8212 0x6a619689eb13be)) (q (w 0x43c15c856f0f29 0x138427d83db07f2 0x2c0456d8a8319b6 0x2cec35087c70f8a) (w 0x74466387bd0a4e 0x36436d84c10212 0x34c408c8bda821f 0x277c4a687030e66)))) (q (q (q (w 0x43c19689eb12da 0x1644127825f013a 0x12c03c86dd0e82 0x1c0c5fb409d87be) (w 0x4f42b1832d13d6 0x107404e85d304be 0x1e436e84f309aa 0x16c204ec3df0096)) (q (w 0x27ac4ef89d90e06 0x1d2a15cc6dd065a 0x1e3c3f344db8052 0xf7c04e82b98572) (w 0x1aca04ec04b00f2 0x247a293cb430d0e 0x23fc200456f866e 0x1e023dfc3890b63))) (q (q (w 0x34c412a88fb0b36 0x1b7417382ed0f7e 0x23ec1ad89be8f03 0x24441a085c30e96) (w 0x191c3918abb0f02 0x15bc39983371226 0x1e0636e86db18c2 0xad23fbc0dd1285)) (q (w 0xcdc17687bf1a62 0x1b7417383f70fc6 0x194448547fd859a 0x207e55d8723066e) (w 0x23e4300836706c1 0x10043268669042e 0x244469885c30162 0x1f8c19b88fb11fe))))) (q (q (q (q (w 0x1c0c40f83f70ffa 0x426087810ade 0x136a1b0c2cd0dba 0x15be47c88fb105e) (w 0x1e404e8ba506c1 0x18061ef85910096 0x135420e83370939 0x2741b085d309e6)) (q (w 0x12c03c859107be 0x17340ee88a28ffb 0x16c41d88cd30b8e 0x23ec32885b18dba) (w 0x1ff419b890b11f2 0xd843b7879f0c02 0xf7c03c804b0982 0x164404e82cd0e02))) (q (q (w 0x180c1eb844a86c3 0x1d2c10683b50d82 0xd6c3268ad317a2 0x1b6c3aa808708da) (w 0x36418180530dba 0x16121dac10d0e02 0x14c38086db0982 0x4342c380d90606)) (q (w 0x2741da836087bf 0x12e03c804b0b22 0x21d43a587a90f71 0x27638084c109fa) (w 0x2a2c5e885d70b1d 0x2742cd8765070a 0x1b7426087330e06 0x27638080d90db6)))) (q (q (q (w 0x2d4c1c9800907e1 0xd86106822305ba 0x1d922c2cad30622 0x13f22c7c7610bb2) (w 0x1b427c45d7970a 0x1be45438a83162a 0x2a0c60b84fc80db 0x2e2a300c4c11012)) (q (w 0x63a3dcc7050c8a 0xbcc26f84e10306 0x2c0456d879516ba 0x175c40a88190b4e) (w 0x1304001811116c2 0xe16686f90db6 0x27920c1c06917e9 0x192c63e418f8e12))) (q (q (w 0x1ff608a89608f2b 0x1ccc3b1849f13f5 0x20be3998d209043 0x19c42cd8ad70349) (w 0x1bf4399876313f6 0x2cc463941a587ee 0x36436d872e9067 0x1f3412981488e5f)) (q (w 0x21c2eb887515a6 0x130408682cd14fa 0x29f241bc0d90db6 0x88c5bc483d891e) (w 0x5a43e2483f87e6 0x83c12987ff0292 0xe6c1cf831115a6 0xb34397846d010e)))))) (q (q (q (q (q (w 0x1b6c37c84c1021a 0x1914664416981b2 0x5a60b4883684a7 0x5a21cdc55b0e3d) (w 0x123c54241698df2 0xf1e1e38044873f 0x27244dd896b1381 0x21cc0b385e2891f)) (q (w 0x16bc1d087d482cf 0x6360c688c88743 0xc4204ec10d0139 0x43436d82cd08da) (w 0x1ffe33387468e5f 0x2c241bc0af105d 0x27ec1d880af1a4e 0x210e0578abc9083))) (q (q (w 0x17bc31f8c910d06 0x214612a8836909b 0x160a397c0d90e5d 0x26121a9c5b706a6) (w 0x21c2c248538dfa 0x1b7427984d508da 0xb3406c86db0bde 0xa3411040878e02)) (q (w 0xe8608a83a08b0b 0x215608b82290bad 0x180a1d0c2cd0741 0x80e37285fd0406) (w 0x215e1f4821f0c05 0x6b242ccc27134d 0x45c0888203003a 0x203c30083d7161e)))) (q (q (q (w 0x157416682f30f5e 0xb9c2608a4b13ca 0x26bc31c8a54803b 0x26e431c8a708c03) (w 0x259431c899090bb 0x219e341862290cb 0x21de1f4821b05b9 0x25721f4c3e90de1)) (q (w 0x1a7452646f18686 0x21ee3168a6c8d3b 0x1cba43fc2a51701 0x217a397c6fd0456) (w 0x220600c800f002a 0x295a441cba905dd 0x4040e4487b90f6 0x7c1328866910f))) (q (q (w 0xf8c5a8489f8e16 0x7ee0fd801e87c7 0x2296511855b14a1 0x22be3918ab70671) (w 0x17fa45dc0090441 0x2572145c9f50516 0x1cd43a748bd937e 0x1c8c1978562917f)) (q (w 0xb3c69d48c18e12 0xbcc461c6a905a2 0x34f469f84f8918b 0x2b6c3e68a830082) (w 0x1be4260886b10c6 0x13e408587428083 0x27c37c84c109fe 0x2a0c17982d10e87))))) (w 0x5343e387c51602 0x234636d81d90b12 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,95044010285564124425185881730708423750735618505859078),(2,619027450555899340452879679642),(3,8302034742798231740561),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,57223980928094208863921293987120454620051557029813484991080284877653400789012),(15,102266259734690),(16,1520372528835223769559596110665217491866328807573431722006),(19,77078356115884035166937238),(20,1139514621251829917),(21,11327819759494235004262847072837763959041944633364),(24,98967322140813),(30,9298258019017209512132),(32,31149669887229321985997171394996126085843511214084),(33,2084384024055311854160473595662654417689639718603524317204),(34,2150158272886700121074969509773318),(37,6235476935654840655957),(39,5172583969358076896419974768468118),(41,1491011),(54,562167573757449068208421846165829737422889),(57,77077322791938689929117726),(59,7674552683927042113669),(60,74959636293042663672438869),(62,1148522920622260386),(65,96716353181625850207100949),(66,708130115659372115451963482134),(67,1551071832471369316432381372089392526937259672827387387926),(68,539803820480350808250998997125),(69,108313439240333),(71,1148557008099475510),(72,9408979024647709499512),(78,42374274431797376583689957231659753497),(79,2150158273491421285300415744196626),(87,1139514621721690274),(88,77078097798411661318832287),(89,73753182877616450571665549),(90,860288145685758111),(96,972894631594893460),(98,63475173286816934754680979),(111,32039854985043498058162180),(112,1148541615004549255),(114,1144041311227461801),(121,1013431976446255305),(129,9408965512753544028359),(135,1382790497985115826509200922682116258037751833),(140,9335178535357113548962),(142,337596333606803197879037788266229776154744),(146,74960964701819147267932184),(148,9297983259302731743356),(152,9335025395928627650713),(156,963870386419859607),(157,16711999704),(159,3651145727027443166898294345637911),(160,10920981455571303841800),(161,604186074354930017551022358725),(162,11474018942780788867080),(172,136905171460193),(174,1950128461331185702),(175,12839492374438441771036),(176,77078245480481431196590214),(178,631425893670441575936614187166),(179,68010047252085225490210868),(180,21103644586407270746460182403539607577),(182,1126021967331434643),(186,59487456041162078251922751362305900582),(187,1126036811544150194),(189,65893393982529255817584773),(191,9408979010355668582430),(192,9408979019151762096290),(193,812122821762932697843544432657),(194,10921089541962830520358),(195,38386641791581348083998740),(196,15237542093418975084594),(197,1387137825308483604),(198,419247152002633912475140212972383449022470),(199,136905774465078),(200,837758051981418645),(202,12080586804),(206,127006747828393),(210,2843689419445593226004347514312386555184341033),(212,626472921746240436313495355422),(213,76775091584778102184861822),(214,462803294603477711304008013758753784512516),(217,567605611256286851371445537473776465362950),(218,10551960978765486694414),(220,1130525566757953671),(221,9408978993313238761629),(222,1148553159809392795),(223,8302034751047723122833),(224,139104060022949),(230,6715317487940734992405),(235,1121514519010713753),(237,2352999700990719480276698087473172),(238,139103791849673),(239,9335174021313602404500),(245,2352977417163207235203741757112328),(248,1044959372659425413),(253,5071072874954111864430727431184541),(254,1139534415213011092),(255,11400619292548458135574),(256,548888),(257,76473118397796776538341508),(265,720662261975318589),(266,1013429776953188487),(272,810742502202318980),(279,981897982156251301),(280,702645112270397461),(281,138553498476640),(282,9408695262138332397718),(285,77077544396104293640642719),(287,8560329705974398263431),(292,819750800968704134),(293,8486317494716502687772),(294,1035927981531652230),(296,9335178535356442460322),(297,9187586568371612426441),(298,1148557008704356527),(300,631424986976139917556459077794),(303,136900539498520),(304,1121523314164293758),(306,1040433780048076967),(307,77077212129509544016732310),(308,77077507502606249610174614),(309,17114833084),(310,1139548156826337442),(311,1769972931565568044),(317,65894058146388948185825332),(319,981897982156128310),(320,20605184107797386069569056881651212316),(321,1135026966690889852),(322,11437512798288868728851),(323,9371959419221405409406),(324,1035947774888738918),(325,73753182904654541010378920),(331,91302017986270633934625465685317737008822873351143430),(332,9408848406517640323168),(333,631425892895484639266819219606),(334,684608721716158485),(335,631424986385772040807823818910),(336,11437512780696078565407),(339,9003056067342384013476),(340,981897982156111924),(344,981897982156013608),(345,6715425574331791884309),(346,6641539518845151330325),(347,41210631909196192239844288067940032533),(348,9335173990521437225014),(352,4990042282019735149658621567631494),(354,1835129),(362,3911169165218134999084),(363,77077286146193612059435104),(366,1099005315826131108),(370,837769598330101906),(372,68010305529033449633153048),(373,1819512527668027438),(374,8264952076524132671509),(375,1387141674136010772),(379,136905774579798),(386,631425893818105612064850960546),(387,631425893818114622012885024930),(388,77078356178967969685815458),(389,1396149973036613654),(393,1396220891536605206),(394,17282053251296826546188019068156821526),(416,77078356151939224491458584),(417,9150301198877830217752),(418,1819524075560099884),(419,846786653429897554816993255431),(420,9150409306713055330424),(425,75566165747154572461473951),(426,68009789020199388517245081),(427,9335065929974206136480),(432,2821383229397737044578469548518741055455420453),(433,631425892784718605332130275478),(438,609136625549358436973267959942),(440,1148557008099549238),(443,3481969),(444,810731503327289365),(448,1135011022027194523),(452,810733705034899477),(453,118761551274117),(457,616563963369094323334083297414),(458,9408965504507206557855),(459,139650191056927),(460,628947897455209185316324098214),(461,1121531563521876169),(462,9150287705672744869909),(463,2089306092920198452017740214599688),(464,314472436537184038258429304863),(465,140202632265839),(466,11602052036812027049350667164259817484627245973524),(467,9371648634557662142485),(474,42041886105145046806215598609367736345),(477,8264843990133075779605),(478,11275280424),(480,5829873772402676318229),(482,117111478722713),(483,262470492295739760873408970758),(485,1335417),(486,991339),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,42041825443638678169279933591151755396),(495,262472608026645089909498880025),(496,1459212463857246212),(497,9335151507164628623561),(499,972894630990553221),(500,8560262138230790463559),(504,954875284611965060),(509,886400735277397600362601693191),(512,9408979022449692917917),(513,9408884439714182586569),(519,8191327264457945718919),(522,1035945575865450695),(523,963883583378350214),(524,1035941177416278150),(525,1035945575865442438),(528,1382790499148230904971672470105053322522386457),(529,1139538264241578153),(531,169493197000168223213389514654963460163973523650744534567557283868),(532,1139528917520392345),(533,14430150857),(536,41209495893690338318955403560697978905),(539,1099005867595505828),(541,287228385538451353318900097044),(542,1013428127148531847),(543,12581201908815595192340),(549,2352977417767780825491991947321364),(550,11437553347727475515414),(551,160630559239959010684460686724348699263001),(552,74961702855362755492569208),(553,9076798003793396162695),(554,41209232301600605718007201735016857622),(555,631425893818105607666200469666),(556,344406963826010682160990761799740480200729),(557,39190304158754444117681251148916997792781197033492),(559,923326993851793540),(561,932334193106534532),(563,986377388634980484),(564,119860593524899),(566,423330872915607259969063760428339747274772),(568,1139541010336301218),(569,9408961001457939398831),(575,10920981438528873611272),(577,9408961000907847622825),(578,138554371514540),(581,9298258019017209249956),(582,626467785914823261993194258564),(583,313093011959002242161452122385523985817620),(585,123709555335328),(590,5050874653132219455608778482761752),(595,168798831488399070400004514319924462108700),(596,1013431976445862045),(602,2810165),(605,73753035303679256004509896),(610,12618036865012607426579),(616,10201538584),(617,981902380739747986),(620,287228688692356057799315398681),(621,9335178535355972599965),(622,12544200349672429617172),(625,139105000128573),(628,118761551593620),(630,9187451443338951557268),(632,76473745668176021290655892),(637,12617996333166656798742),(640,232759326963731751916120752136),(641,9076798003793396162710),(643,9002984003701568995476),(645,122608969900183),(647,999917878962077846),(650,1148557009912430780),(659,631425893818128133911211655343),(663,123709554417745),(665,963886881912594521),(671,117111478493331),(694,73753035303672658330419349),(695,42374274434317689962238167288574607384),(696,102762974739760578751537172),(697,74961001793487122862399608),(698,106389051204313616998465563),(699,136903627808916),(700,8560239617486827618436),(706,851279296895164548),(707,28413003779760659003514905),(709,77078245493997178954957009),(710,77078245480477032680243375),(711,77078356178969070069858466),(712,6235476935654773530676),(713,17281749012675380203244990994883747848),(720,2109588500407897874208609993408520),(722,1098997070630109317),(728,5172640921855246826097462205415448),(744,9408965512754081022158),(746,623995532835135331207757758596),(747,2393557092557860895833533362520086),(748,9335178535360334913698),(752,631425893781221123416145543327),(755,76472860026247664137322526),(757,140204713082941),(758,1121518367436087446),(764,73753072152125359902728340),(768,1035920281392980070),(771,9408979023552627327135),(774,128452205653182433972502536),(775,16643981409),(779,123709354033353),(781,38386641647440321484890120),(782,2292130184724220264900957787332628),(783,69823731201487537983512728),(792,126451958227017),(798,1121530463204860105),(804,15033409632),(810,10201571352),(811,314470321470415540720478142508),(814,1144051204818452534),(815,139654017376430),(816,812120101089506725772176728089),(818,1144051204818346038),(823,138554371571884),(827,93701159967618915289718806),(828,59489889687644719326856261173129060390),(829,84930839253571485158678550),(830,3210116305033915244569),(831,140204712566957),(836,131407076245678),(837,139654017433774),(842,7969961830873688367239),(846,139654621560952),(847,3579060201952221798408),(849,1148557008704356559),(850,1823994134176776196),(854,129359564235807841105625138),(857,9408965514403348463822),(859,16912474236),(868,7932955736241568268438),(871,1121515068766961797),(872,9408956494009484279928),(888,9150125545296612278296),(890,138553498525792),(911,1121531563521802441),(914,12080619572),(915,1139529467276443844),(916,16912908340),(917,5030488228151968768469113944399892),(919,17614360250243055625076417028549845017),(920,74357498236005667501957255),(926,2843689419944702761531007488063487188058693654),(927,1144052860663316666),(929,3813600310005228972860255372315883764902469650),(932,1139548161054310573),(934,16980476092),(936,93091568137790504703533081),(938,2150153321731264112248070502522905),(939,19608263091149240389443402209637605401),(940,7748766872050519959116362566647870),(947,140203706269886),(948,136904768676053),(949,5152123266465381822181546190610452),(951,29319698135462782362361885),(952,10779868162831270645106032569878889482302615896084),(959,11437733491712570310678),(960,2821383216934074373816726387223522346225016856),(964,1148557007630229663),(968,29319661241969687140933663),(969,1751936540138848260),(970,1148554810553467081),(971,1787965337157812228),(972,1121526065158439108),(973,136900539973656),(974,12147695644),(975,292183168969494216507077836831),(976,7748447747163028619411),(977,217903744076384856869003640854),(978,255044061096568090691153240086),(979,1396163716932059167),(980,3547445),(981,3209981195945246973981),(983,217903139613466045104142041108),(984,74355690216367624021074070),(985,1117015861279785073),(987,3481873),(988,1121530463137636505),(989,77078171598925695356076152),(990,10330573045875393896468),(991,5172640920342170968594466881077269),(992,139648446734364),(993,12618577297518587437078),(997,3514649),(998,3547417),(1000,2080893),(1001,1013431976445845657),(1002,2393557092557860909348180870971414),(1003,3514655),(1004,3547423),(1005,126456051982423),(1006,139654620708977),(1007,1121515609998917656),(1008,76473745330351615760916534),(1009,26297272851911974570049567),(1010,1135044006637436952),(1011,136900539973686),(1012,1148541614534418589),(1013,12214837302),(1016,26297272838392927807021076),(1017,292180448775575486367304720406),(1018,3547433),(1019,9371648620261259255829),(1020,292183168969494216505467019284),(1021,1783483730447679532),(1022,9371657627460648230935),(1023,139105000128717),(1024,75264118746180302954217619),(1025,103366404595866019574505497),(1026,123709488226505),(1027,126033763704625420093005844),(1029,89464347903039054343880729),(1032,139654017433777),(1033,2548009),(1037,3547447),(1038,130568490055422470280331314),(1039,616568497504797958878435803160),(1040,1148557009710866622),(1041,1022571721747150195846537592854),(1046,3547457),(1047,140204713124028),(1049,40878608940755437874414784485063458950),(1050,1013431972687716503),(1051,9408979025198941847714),(1053,2150187984958800258232302042628102),(1054,2393557092557860909327837691019272),(1055,136904700387367),(1056,631425893670531650125970030751),(1057,9408979022450162778274),(1060,111527244178577625526616072),(1061,3481929),(1062,77078356174464370058109090),(1064,77078356174457222628548770),(1065,108202919607636519910301769),(1066,2393557092557860895833533362544647),(1067,9003056067342115446917),(1068,900812292571865160),(1069,756685010740740136),(1070,1144006672785547369),(1071,900800198816596040),(1074,92369916469353),(1075,77078097843478997297914022),(1076,1148555905367113890),(1078,89464679944432381115809817),(1081,1013428677173125280),(1083,1099005316161675397),(1085,1117019159479001161),(1087,1044962119425335471),(1088,981897982156275784),(1089,1265544484197007380),(1090,954843394345042004),(1091,8191210140077751648279),(1093,1134987379439861884),(1094,1143994578694602878),(1095,80273342496880),(1096,963850593599782998),(1097,819735405523927094),(1098,103367511432038389325045782),(1100,3481959),(1101,76473560916982665657426068),(1102,138552693104724),(1103,631419546256495266526410383522),(1104,1035908187637710950),(1105,981897982155882520),(1106,9372067505057135591496),(1107,136905640345652),(1108,9076843046387409543207),(1109,10330793722806957973526),(1110,1008886589873487968),(1111,5050929131561629448154796331368520),(1112,810728206269186100),(1113,657604719426961424),(1114,16913465464),(1115,1400653572999610400),(1117,810742502202318983),(1118,5030428807030083070215918920835092),(1119,1139544861982810300),(1120,616567892599414043459156770999),(1121,3991994021428548795075370103158827757202644996),(1122,2194764098262021542069671416741640636781964552939977736196),(1123,419247152002633912475140212974032112369668),(1124,419247152002633912475140212974033521770502),(1125,1117012568181407864),(1126,124825059259460919339827222),(1127,8560329705973257527462),(1128,778587061872692381016213816381300663044915219804228583432),(1129,127006882062505),(1134,1139544860438995101),(1136,15033376864),(1139,1139548161054711981),(1156,2576158201926000357332444216991775),(1163,1139534415481462938),(1174,1535760461839237140),(1186,68010120971497080356036754),(1201,139102919237789),(1203,139101979844796),(1207,8486403092793753395252),(1209,77078356160941473528201374),(1210,1013428676904353937),(1212,1148557008100057247),(1216,136354877857879),(1220,84628054391824420939399176),(1222,65969876167093161339265914265216925700),(1223,17047715961),(1225,77078356151936474907336882),(1233,77077323039681759478480920),(1247,35062058772539289297477652),(1258,981901280825409620),(1270,75566866777478066511241399),(1271,1121531563521679513),(1272,1121531562716569813),(1274,73753182904654541010337960),(1275,2150190453584585897409895756611588),(1277,1148557009710989502),(1278,86871619936289),(1279,2555846082366163931527589801771038),(1280,1396180210076278806),(1284,1116972980930379896),(1309,981902380337037398),(1316,1008926177124515936),(1327,15089828501747556081668),(1333,1144034165945630846),(1340,103366958043230825345597513),(1341,1035927977974374454),(1343,11363577188362450542617),(1344,9408812373322977894598),(1345,3383639),(1346,103366958002694580072947734),(1347,3383607),(1348,217896187293743957622208512008),(1350,9335174031760237985980),(1351,84628017489329074735357972),(1353,140203706269907),(1354,65892360838755939798630540),(1355,2810137),(1356,7859209291242790887558),(1357,12617996333166656643094),(1359,140204713083116),(1360,140204713017557),(1361,102762974726247580644745236),(1362,9408839395470833500310),(1363,9408812373322977501337),(1366,968391031363379333),(1367,1387154318519672857),(1368,140204713124076),(1369,8707673920001390084148),(1372,977365239832772680),(1373,977347096280104984),(1374,140204713083068),(1375,1013427028241064089),(1376,73752444935787660002132052),(1377,1144051210187161672),(1378,2629941),(1379,140204712624309),(1380,103669669072943054303297556),(1381,1139547611433074904),(1383,1148541614534426783),(1384,99516070953000),(1386,73752740110680898591785032),(1388,2548021),(1389,3416405),(1390,1049422284114690072),(1391,9003074081740625051817),(1393,84120693014568),(1394,1148557009576886460),(1396,1148557007630352543),(1397,139104663568468),(1398,139104663273524),(1399,9371635122109512581172),(1400,689132664120836148),(1402,13872496543862660726837),(1403,139104999612573),(1404,139654620700759),(1405,1139529467276443796),(1408,3416373),(1409,92919001186358),(1410,10367606130769331109908),(1412,217903139613466041255649902612),(1413,1148557009912398040),(1414,8560262111291681546264),(1415,3514709),(1417,1013431976445862041),(1418,3383655),(1419,1139532766213980314),(1420,16644038776),(1421,1148557008100319422),(1422,9408852906269245431961),(1424,124825059259460919809728537),(1425,1121530463204991192),(1427,1148541614736162970),(1428,9003056067342652514500),(1429,1121512861085368344),(1430,136892821962776),(1431,1121518367436087431),(1433,9335151509362980856004),(1434,1044959372659728548),(1435,11363716812595618291732),(1436,9187586568371679437001),(1437,2352987321590326626475598363672596),(1438,933442456179874167462123986969),(1440,10921215642752396894246),(1441,1148557009711120606),(1442,15385107008019447037972),(1443,139648178069528),(1444,604179122219697897050993868934),(1445,1139538264241643693),(1447,99438428704291852191825940),(1449,1139538264241840292),(1451,1396185707164639270),(1453,119860593524848),(1454,3514711),(1456,11437512798288398827539),(1458,76473634987712128990462130),(1460,12214607926),(1461,1099005867595169861),(1462,136353804632183),(1463,83571273113624),(1464,136905708339416),(1465,117656133574742),(1466,140201759989950),(1467,9224371956382669463709),(1468,136904701427878),(1470,1139538264241578148),(1471,11474298200596664598550),(1472,1071984270166646959),(1473,2064481),(1475,12138353934861957513224),(1476,2109588500407897883224606415044616),(1478,810733700538114069),(1479,15348087403687419478024),(1480,74357239914028594649227462),(1482,2292152472179321693110489315483668),(1483,1396163716931960863),(1486,1099005867594391589),(1487,11363757346091440709657),(1488,812120101089475198925517692953),(1490,2080865),(1491,2080992),(1493,1148557009711120574),(1494,7379400237759766667285),(1496,102770058298490433005068317),(1497,2695449),(1498,2231322579062941979623303044972566),(1499,56497139303274704194274439410517426196),(1501,2393611563733162676467502080507924),(1503,1139529467276435661),(1505,1148541613930782880),(1506,3481897),(1507,10957762314144546209800),(1508,9002857884217955745829),(1509,75566940623001156706558099),(1510,12080390196),(1511,9076811516241478590614),(1512,11437373172956055117849),(1513,9076897086833086128283),(1514,68010268423848631332905102),(1515,604184865207686419244234604676),(1516,1134986279256465449),(1517,9408965512753745215647),(1518,1121531562716471449),(1519,139104597016763),(1520,1121524412534292534),(1523,252563344724350999821138575364),(1524,1013430327178879136),(1525,2793783),(1526,139105000128685),(1527,10330573015088665640968),(1528,963880278937100359),(1532,9408852906269715513494),(1533,1143993478645424169),(1534,17282053251296826546201529867038933014),(1535,819742001116930071),(1538,17047683192),(1539,9408852906269715611798),(1540,12214853686),(1541,17047142454),(1542,19275915527383199544317861489042161672),(1543,9664077865),(1545,97318457376933),(1546,9150485846462082768921),(1547,123709554950239),(1548,102763306749625409194074141),(1549,846786653983331405525146026057),(1550,1139548161054679237),(1552,2080889),(1554,2064505),(1555,109959283810345),(1556,9297978755151536250903),(1557,1130537662727880868),(1558,1148538315999994054),(1560,10330573045875393896456),(1561,16040902799),(1563,26598397344524330000916488),(1564,93696104730988573517668377),(1566,1139547609419669705),(1569,2454463750953809558968432324689940),(1572,1148557009912447198),(1573,1139514071965794452),(1574,812120101089506725772310945817),(1575,108312969494662),(1577,15680200863405396246536),(1578,2109588490735310581555671108583432),(1579,119989023840511190087385094),(1581,232759024658503399257558917151),(1583,9335183041156771053688),(1584,136905774579814),(1585,232759326963799318555384815636),(1587,2941239),(1588,232759326963799318555384848409),(1589,108202698242201285109932073),(1590,1835135),(1592,9002857887516692086932),(1593,609136625549358428175966994566),(1594,1860020734655774742),(1595,73752444949314404689027219),(1596,131407076245695),(1597,118211795820692),(1598,1148554810553598168),(1599,76473782561659220706082997),(1600,11474343210751126437896),(1601,139654017458350),(1602,102763306749625409193877529),(1603,11437512780695877181465),(1605,7822122094977765023765),(1606,1396146123605008409),(1607,75264709141079201391853694),(1608,9408961004756541432034),(1609,1076486768202145926),(1610,1076488417469587590),(1611,981902380739747991),(1612,8302007724501753921695),(1613,11275329576),(1616,5071211541165059919798140304507026),(1617,17047027752),(1618,9076811512392851906713),(1620,9003078589189549891794),(1621,124825391341390493196632137),(1622,63778253305456582278062212),(1623,4990042280206309504225034221305990),(1626,135805256892580),(1628,756671264898752552),(1629,51177630760659505729110241412768743430),(1630,11275083816),(1632,123156577525800),(1633,136905037242564),(1634,9076770979996407218326),(1635,292182262275129505533585989652),(1637,103915929854108),(1641,1148557009912316094),(1642,1099002018566676628),(1645,1387155418031472669),(1646,130857387352233),(1647,963883583378350217),(1648,117112082866324),(1649,17282053251296826546188019068156821535),(1650,13909376486572957155350),(1652,11474343214599618478088),(1653,14462706763836066160646),(1654,26297272838392927807053849),(1655,93696104915640006664953897),(1656,93695551328666361425813529),(1657,10330613578821393367060),(1658,84628054382816122173046792),(1659,118761551708308),(1660,5071211541165059883753948109504658),(1662,616563660990074482535658275016),(1664,16980590780),(1666,1148557008301646014),(1667,124825059259460919339827225),(1669,954875284611965077),(1670,1013428677843878047),(1673,9187491977934352736390),(1674,8523368657784919343254),(1675,1067452079008948356),(1677,1148541614534877344),(1678,70126220906306276448305288),(1679,1139529467410686085),(1680,139105000169660),(1681,140204712566941),(1682,2150190453584401461496005454520324),(1683,1148557009576493229),(1684,609136020754362200886062203080),(1685,1148555359033942175),(1687,136905574113496),(1688,9408979025201894645919),(1691,126033652970117782307250201),(1692,11364045593509888409620),(1694,84628054391840913613807624),(1696,1121524412535177368),(1698,1148557008301383839),(1699,9076798002144061571207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608870 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a46ac18b1191 0x27923dcca230f72 0x239648c88df865e 0x23be0c086830051) (w 0x5c104820b1941 0x2416341818091fb 0x264453888ef13c9 0xdf4477490786fa)) (q (w 0x248e3448baa91df 0x177a129c70504a5 0x3152497c4af0b82 0xbaa032c06503c2) (w 0x168c0bf496b8d4a 0x17345ad417f8b36 0x1d2a4bec9790b8e 0x76c52a893d120e))) (q (q (w 0x256c3fc81090dfa 0xce404e81dd12fa 0xe6c2b08a4b1232 0x192c39987030e46) (w 0x1b742608a1d14e2 0x1cdc238409d8db6 0x11c63c7809c83b7 0x29444f587090735)) (q (w 0x25e614c8978920f 0x4f44bec3030671 0xbcc3e18cd2930b 0x1d2c5f6835b00fa) (w 0x1f1c3e28b011506 0x25543e1c7bd0212 0x7741cd89791306 0x241c39987030672)))) (q (q (q (w 0x4f436d86dd0c96 0x179c39987c2932f 0x25dc50b8a2313b2 0x1b6c36e8985132e) (w 0x2f145a08cb48bcf 0xbcc3d7880d07ae 0x8ac166874b06b6 0x1c0c63089070c5e)) (q (w 0x130432587230d72 0x1f0e15f86db0dba 0x19a44df85e112a1 0x27643a5874706b6) (w 0x242c19787330e06 0x1f0c4bb8a171446 0x27423885e71576 0x7ea04ec6db0dba))) (q (q (w 0x7ee3a78669016a 0x1ec03a80c51119 0x223203ac1e502b6 0x54409087a307d2) (w 0x258403a81010236 0xb343cf86bd0d7e 0x1f6c4f587230456 0x192c197856114b6)) (q (w 0x288c48f89430f72 0x27bc1bc40758982 0x316381878f143a 0x158419c411b8dba) (w 0x48636e864b0e46 0x31c36e811b00e9 0x1ff203ac0dd01b2 0x29ac2cd85d70b6e))))) (q (q (q (q (w 0x77424985e30456 0x1c0416681f314b6 0x247c4a187b90c96 0x1b745288a23120e) (w 0x178c2da88808237 0x24c40f987ff0926 0x1c8c3258add142e 0x2aec08d87330e06)) (q (w 0x36436e84c100ea 0x330203ac09d01ba 0x26cc4dc87030736 0x1d636e8075134e) (w 0x27d204ec1b31029 0xe6a08dc7470d82 0x280c5258169031e 0x17441e415194ba))) (q (q (w 0x1c2419c405d8216 0x4143b841698736 0x1dec0a8418f85a2 0x63a0a8c77d0dba) (w 0x1dec50e418f8db6 0x2720a8c1510367 0x8ac67788550006 0x239452a82cd0722)) (q (w 0x1be43a084c114ba 0x1b7427140038402 0xa0f2c6b9013b 0x1b743258b230ef6) (w 0x256a001c77d02a2 0x1b6c525801d03da 0x79400185af0ef6 0x1c8c35d87090672)))) (q (q (q (w 0x1df437c86dd0c96 0x2aec0d981510402 0xe03a877d02a2 0x7b464c83530561) (w 0x7744d083a11292 0x5a435c86bd0e12 0x26b4325855b0736 0x1b743be8003134e)) (q (w 0x2d6a001c0750df2 0x24bc00ec5e30b6e 0xe840f987ff12b6 0x1be44728a4b127a) (w 0x1b7432587230d72 0x1c8c38483390ef6 0x36406e86dd0c96 0x1df455d81b30efa))) (q (q (w 0xe03a800301b2 0x318a03ac3f318e5 0xc5e6415183c6 0xe3c5ed894a83cb) (w 0xe6c4e34353870a 0x1c0c4e086dd03ca 0x27320f2c00313a6 0x1dec0f243e98ef6)) (q (w 0x1f12001c003139a 0x34bc0a68a551956 0x24642b181e300d6 0x7962e9841d09e6) (w 0x1ffc1b185c716b5 0x1e443b7895b127a 0x55c0a9868113ca 0x18fc59181591182)))))) (q (q (q (q (q (w 0x1b7426084f309aa 0x1ccc4c885d3083a 0x1d2c1ad88c482a7 0x22640c584e107b6) (w 0x21bc43887a915b6 0x18d41fb8a7910ea 0x7940a98a550dfa 0x29745018a710e66)) (q (w 0x130436d86dd09aa 0x54c53841578f1e 0x6941c28cee82a7 0x206c46f86350dfa) (w 0x54c52a8a7910ea 0x130453883790e06 0x14520a9c1570f1e 0x2c449e837d0cd2))) (q (q (w 0x334c4f283b10ede 0x29c40bf895b0e06 0x168c2cd84c11322 0x5fe0f18b9482af) (w 0x32f40a9878f02ad 0x1f1c3508b4482a7 0x1ef4663836702af 0x3514200895b127a)) (q (w 0x324448c83390d06 0x34bc31f85ef0abe 0x7964c886db0dba 0xde41b1c55f1a5d) (w 0x115c66944718dba 0x11c40f284578b36 0x26445388a4b0e66 0x2e020f2c1530dba)))) (q (q (q (w 0x19a4535801f0d0a 0x1d3439a87370cce 0x2674014899d0e96 0xfcc424869288e3) (w 0x27d45bc86710cc6 0x18fc13882431702 0x2dac69b44e38bde 0x53462a87c7041a)) (q (w 0xafc31d836703b2 0x7d405545af80d6 0x12ac66f88f70157 0x2de434282af0946) (w 0x90c5c0887f09c6 0x1ac2d7894308e2 0x17bc2af891f0672 0x1b742798d2f0c7e))) (q (q (w 0x11c615f863b083a 0x11c406c8363123d 0x7940a986dd14a2 0x5dc1f8857888e3) (w 0x136c31f8209001a 0x1a0c39986dd0ffe 0x138e31f85ef1922 0x13e4331841f0d25)) (q (w 0xf5c54183771986 0x336c3d78809101a 0x277c1b38701059a 0x13cc26a88c1126e) (w 0x107e31f841d0982 0x7440f58b9d18a9 0x248447c806b0212 0x7ae15f863b0982))))) (q (q (q (q (w 0xd042da87ff1145 0xce46a281eb0b5e 0x1a04271841f0abe 0x18fc2f78c910ce2) (w 0x107436e84d51a5e 0x1ccc15f863b0db6 0x157c0f985e8883f 0xe242af89368bc3)) (q (w 0x37469784e30bcf 0x107436e84d5083e 0x107e23881e502a6 0x1afe36e89830231) (w 0xd046a285af03d5 0x1b6c35f855f0672 0x2d0c3418cd30e66 0x138c2f78d2f0e0a))) (q (q (w 0x1b7431f84d5083a 0x7ac06e85e683d7 0x107c2cd8d2f09c6 0x1b7426a81e508e2) (w 0x1d320f2c153083a 0x76e014874b03b6 0x34f4464835d13ed 0xafc035805d10da)) (q (w 0x1ea40c587f50f9a 0x2b6c27083db10ea 0xfdc37e84f910de 0x25aa02ec4c10db6) (w 0x1e9408b82f30222 0x247c19789eb059a 0x2b6c27083db00ba 0x13e443a886f0f52)))) (q (q (q (w 0x29a450786db0982 0x46a088c3f70dfa 0x26439084bd0cce 0x2d40e385e5012a) (w 0x258408084a903d2 0x1cbc210839f13d6 0x10743a084c100d6 0x166c1388a69141e)) (q (w 0x26740ed82950222 0x296c0a98a510dba 0x1f4a04aca7103ca 0x166c04a891f0abe) (w 0x1b740ed82950222 0x296c0a98a51133a 0x185204aca7103ca 0x21c433a82271132))) (q (q (w 0x18ec26084f90222 0x632088c3f70dfa 0x42c11387c71602 0x7641cf861d029a) (w 0x45e1b382bf00d6 0x19743d58b1312c1 0x166c08b891f0abe 0x130404a89430222)) (q (w 0xafc5348a0f0db6 0x79452d815314a2 0x1fd40c2409594e2 0x13e4080887502b6) (w 0xb34115859b0bae 0xcbc0f989eb0bc6 0x37448f89430abe 0xfdc04a80c701b2))))))) (q (q (q (q (q (q (w 0x294431d82bf0dfa 0x54c2608a7114b6 0x331c48c409583ca 0x2794047832f0b36) (w 0x34c41ad895b137e 0x2954200874b0dfa 0x1b6c36e89911496 0x8b412d41118e66)) (q (w 0xa541ad88c900c2 0x1ea40c581db0e96 0x18636d88750fea 0x166c5a185d919a5) (w 0x1840c2c4f902b7 0x291c52286fd07ee 0x1ccc36e89f91306 0x251a0f5c4c10e06))) (q (q (w 0x1bf44b68cc71a8a 0xd0647f89870b0e 0x1b6c66381570f79 0x256402e895682af) (w 0x13e202ec157129e 0x244c37e83f700c2 0x34c402e8201122a 0x13041a08401052a)) (q (w 0x1d2c1ad82bf0c76 0x33e202ec6dd0e66 0x17c42da801909a6 0x31f43f4849312e6) (w 0x1c0c2af832f03e6 0x1ffc3a583750e8e 0x100220fc6dd0e66 0x1acc156846511fa)))) (q (q (q (w 0x1742cd8b4319a6 0x18ec15f81eb083e 0x1b7427984d50222 0x230a02ec7030e66) (w 0x22640c58cdb07b6 0x21bc43887a9100e 0x614088c36710ea 0x291431d86fd07ee)) (q (w 0x27e44c18a47126e 0x1ccc36e84c11496 0x208449141858e06 0x1ccc1a0811883d7) (w 0x1b744c381188683 0x33bc4b6811888e3 0xfdc27c88751036 0xd0419787db08e2))) (q (q (w 0x1b7426081eb070a 0x6160c287030e66 0x2af21a0c6fd1835 0x61636e81851996) (w 0x2fb4238c34b06fd 0x334c2d7c733157a 0x1b7402e81850b36 0x33bc19789de80bb)) (q (w 0x1142134185870a 0x8b43318693094a 0x19c42b486150e8e 0x6144108bab1492) (w 0x206c44c83770ffe 0x130443a88711506 0x1ccc36d86dd0e82 0xafc31d8a470e06))))) (q (q (q (q (w 0x1161fb86fd1496 0x1f44aa811513bd 0xa428a86690162 0x2d0c66986b30d0e) (w 0x1141a08a850b36 0x13041768983148a 0x33c06e87030e66 0x268a022c0d90402)) (q (w 0x6163818cd31042 0xe1403e8c5b0565 0x1d2c1be87ff030a 0x36447f86dd0e66) (w 0x6142cd8526830b 0x1b743df8d31056a 0x11406c87030e66 0x13cc26a8045083e))) (q (q (w 0x162c5a1404580ba 0x24840c2c5c3163a 0xfdc49582cd0fc6 0x24dc49c855f065e) (w 0x17406e80450712 0x79404a87330e06 0x26fc4d0404582a6 0x1a0c1ad89490302)) (q (w 0x10043a582711a62 0x17639989650dba 0x19f40398457021d 0x25944d886dd0e82) (w 0x26b402e89270e66 0xd8c480405d8db6 0x1764d686dd00ba 0x252404ac421021d)))) (q (q (q (w 0x100420f8d311202 0x1b743a084f309aa 0x7964d689651362 0x1d0433e809500e5) (w 0x2522039c9ad1362 0xcbc4d089bf030a 0xd9c03989010abe 0x1744d781e5124e)) (q (w 0x1ccc0a989ad0db6 0x17602289b90e06 0x374480841f124d 0x26e44d6805d01b2) (w 0x13cc26a8153008a 0x1ec202ecc6d008b 0x123410140738486 0x80a04ac00d040a))) (q (q (w 0x796004815387e2 0x1a143338201882e 0x90c5c0811b16f2 0xce404a81db04e2) (w 0x13cc26a863f0bde 0x1b741b1841d0dba 0x2344551409580ba 0x5343e38adb100e)) (q (w 0x24641b3806b03b2 0x1b6c52e8a03127a 0xdde2af811b8ef6 0x70633481c116f9) (w 0x1b7404a83771a5d 0xd0204ac05d008a 0x166440485a71506 0xbac43c8aa311aa)))))) (q (q (q (q (q (w 0xf6c35287970082 0x3034085810507b2 0xfdc0358295073e 0x295448c81db0c6a) (w 0x13044c88a5d1406 0x1dec0be86db0e82 0x21d2020c5d30dba 0xd04166822b02ba)) (q (w 0x1dec0aeca5513ca 0xcbc0f985e30b36 0x10626080410abe 0xb34036880919b5) (w 0x24f44f2863507ee 0x336a036c4c114aa 0x1dec03642eb859a 0x254020811b065e))) (q (q (w 0x2de2020c04500ba 0x2e0412186850402 0x7044fa83390cce 0x23fc31f85ef03b6) (w 0x1b7427984d50712 0xd8c02080d9083a 0xde2036c05d0dba 0x7cc60b40958ef6)) (q (w 0xcbc3bd893d02ba 0x17403680950abe 0x114260804101ba 0x4fa020c0451936) (w 0x1ac247839f0606 0x252a022c9c9083a 0x8ac18a8115030a 0x1762af8b2d06a6)))) (q (q (q (w 0x27244b780451206 0x273431d841d0e82 0x271c4e987030e66 0x2de40708416808b) (w 0x464111866719a6 0x1a0c0ec861d1566 0x157c64889030d02 0x34bc31f85ef1252)) (q (w 0x1e3c4e3804509c6 0x1d0426084f309aa 0xafc4b4841d0dba 0x274c399899f139a) (w 0x1f12022c0030082 0xe144dd806d9642 0x166c5d581811862 0x34c412a86831296))) (q (q (w 0xe24035840104e2 0x1c0c4b486dd1206 0x30c208dc6dd06c6 0x34c44a581090cf6) (w 0x240c1c4806b0802 0x4fe4b486dd0982 0x25bc09f813d00b9 0x2f344e3811b1392)) (q (w 0x274c3998703008a 0x273431d841d0982 0x1dec0018041133e 0xe0018041139a) (w 0x1cac020c6831701 0x26543a581db06b6 0x183a022c6e50e66 0x11644f3405d8006))))) (q (q (q (q (w 0x293453083431a8a 0x4945e187ba8237 0x246c55d81f30bc6 0x27ec02285ae827f) (w 0x77420188cb0b6a 0x1c2c37285ef0c82 0x25745268a1f0db6 0x273c53a805d0236)) (q (w 0xa0459d40458006 0x1d042608109198e 0x6163dd85e282bb 0x29840be815d027d) (w 0x4fe5268a1f140e 0x75455d897511e5 0x293450f81cb03a2 0x44c3388bb482bb))) (q (q (w 0x23540c0822d07fe 0x21ac4df87a913ce 0x2fb4270829506b6 0x130409f81db0e96) (w 0x1b6c4ca8a0714c2 0x574536862f0e66 0x4fe372811b12ba 0x1d2c665811903d5)) (q (w 0x24fc3d589e70e1e 0x295c4c086e5027e 0x17408d895d008a 0x29b415f89cf132a) (w 0xc53a8733136a 0x124c09287ba808b 0x2aec0f9813f8bc6 0x246c49f805d149a)))) (q (q (q (w 0x29d402280d901ba 0x317a022c003139e 0x2aec092874b0926 0x496526891b03e6) (w 0xc536877b0089 0x29d437285ea808b 0x9fa140c0030403 0x16fc2da8181137e)) (q (w 0x9c412a868312ba 0x265420087ff0122 0x1eea0c0c7330dca 0x199c08c87651042) (w 0x265455e87471996 0x60413fc7330dca 0x1c2c140805d149a 0xc53a89cf0db6))) (q (q (w 0xf0c56288d480bb 0x25740d78113034e 0x24414a8a850682 0x281c530840100c2) (w 0x130437286db132a 0x1c3c13f40618e66 0x7b433482668227 0x279c3d5895d0e8e)) (q (w 0xd04080859b0226 0x45c088891b150a 0x183c5268061127e 0x295c4c083f70402) (w 0x298453a873300ba 0xafc36d8995140e 0x26d43728a6d0c76 0xc2608045139e)))))))) (q (q (q (q (q (q (q (w 0x1763898072808b 0x186061857f09a5 0x1ce16f89ed06b2 0xc536877b0089) (w 0x4743338026808b 0x27ec41085b51196 0xdf40f98d4500fa 0x1c3c3c7826b149a)) (q (w 0x246c0638a6d132a 0xcec06e893f01b2 0xc4e7804514ea 0x30e0018b19004f) (w 0x2372088c53d1a3d 0x1c045b041178dda 0x6063808284823b 0xe6a003c1f7000d))) (q (q (w 0x1bec22641a78dbe 0x8063768856835f 0x1d42133c6e50ffd 0x1c3c12c426b8db6) (w 0xa062a08cfc84b3 0x2f9a142c6ff19dd 0x1c041a343538792 0x60e31d8182868f)) (q (w 0x76a1b1cd4512f1 0x1bbc5a441db8dca 0xe6e2908c6886ef 0x2cf2210c52118c5) (w 0xf2441d44278e02 0x27e1e4809e889b 0x1fca1e4c717103d 0x1be41d04457820e)))) (q (q (q (w 0x12362908cc68743 0x112a247c6fd0cf1 0x146c3cf444b8a42 0xe7e295839e89c7) (w 0x1f5228ac7010bad 0x192c2d845278e02 0x7ee37281fa8ad3 0x7ea271c70109c5)) (q (w 0xca400141fb8052 0x162e36e82528aff 0xe6c2ccc59b060d 0x112a1cdc73303b2) (w 0x11341a9869b07ba 0x88c01d811d0622 0xfcc5438b7918e6 0x1fc42cf859d0f8a))) (q (q (w 0x78c0868151151e 0x162c19a8a51123e 0x27ac5118a690e02 0x17bc31f87050c12) (w 0x1b744c8825087bb 0x25b4128459d8e66 0x2ba128c7330dba 0x1a0c417878f1306)) (q (w 0x167e31f85ef1922 0x167c12989771085 0xf7464886830b3a 0xf7636e863f0bde) (w 0x21b22cfc06b1311 0x2de41118a71057e 0x2a0c5e2880307e6 0x16c62cf87c50f92))))) (q (q (q (q (w 0x16c42ebc335123d 0x16c61ee84c113d6 0x2f14401883f10d9 0x167c3e287c91506) (w 0x176447f88428bb3 0x1a0c2ce8251057e 0x18fc2f78c91066a 0xf7436e84c10b62)) (q (w 0x26e44b2884c84a3 0xc36e857f04a2 0xf762cd842084a3 0xa1c2f485df0396) (w 0x18c0d6428792c6 0x474188825b0d36 0xffc56d8a87178a 0x1fc43e387c50f92))) (q (q (w 0xa1c4a181d9151e 0x18bc15f8ba70ab6 0x8ac260810d14e2 0xe7a08ec5d71446) (w 0x6aa0d6c06b021a 0x1d1c24985e30cce 0x4740d685d68357 0x130452d89b913d6)) (q (w 0x277a08ec7db00a6 0x1c0c4ec8b69034e 0x261c0ad8150850f 0x1ccc38186dd148a) (w 0x27ec543831287ff 0x33cc189c59b0f8a 0x25ca2cec10d02a2 0x10842cd85b19082)))) (q (q (q (w 0x2bdc1b9893703b2 0x8ac2ce89830e96 0x1ccc38186dd07fe 0x1c0c0d38a1887ff) (w 0x2a3c18984208baf 0x8ac0d3893103b2 0x4341ff8af70bae 0xa1e14387330e06)) (q (w 0x2462189c3b1106d 0x69c48843ff8f1e 0x1c0c143890b07fe 0x166c4208948850f) (w 0x5464b281510ff2 0x24040a881a71359 0x1b7414389a71342 0x15fc08e87030fb6))) (q (q (w 0xc19a800304a2 0xfdc0bf89e482a3 0xa1e2e1884082ff 0x4244a6817f13be) (w 0x1b74260806b073e 0x2784596896d0e06 0x261c0ad417f85ce 0x1ac08681ad107a)) (q (w 0x1c0c3ed86dd0982 0x244a0adc17f0e66 0xc4c47d439f866a 0x1e3c4c8431391fe) (w 0x17663c7895a8baf 0xc5408a83350625 0x1c0c26081a5070a 0xe7c115863507ee)))))) (q (q (q (q (q (w 0xc4e1c78ce2834b 0x23fc488828711f5 0x18d40d28313066a 0x56c1cf822b07ee) (w 0x1c0c36e84c102fe 0x2bdc493415b823a 0x5fe39987f103b2 0xfdc0bf83351201)) (q (w 0x5440ad89af1342 0xc128857f023a 0x1d4c2c58ba6823b 0x56e3bd8a4a82a3) (w 0x111a0bfc77b14a9 0x16c1f988d90972 0x52440181e103b2 0x20643e58b5d151e))) (q (q (w 0x2bdc0bf822b0616 0x31b42ad81a70d72 0xe4426081510c96 0x11320a8cc09021a) (w 0x5440d941a588de 0x9463bd891882a3 0x942189c1ed1931 0x15fc0a88315866a)) (q (w 0x47464d8003023a 0xe7e1948c0882a3 0xfcc04f8b7914a5 0x2804401822309c2) (w 0x2a1c541830b0302 0x1f1c3e285a715b6 0x4342cf81ad107a 0x1304035839f0722)))) (q (q (q (w 0x295204fc3150df2 0x326a18ac63b0c6a 0xc08e8151013e 0x47650d804a813f) (w 0xf7a0a8c2b9013d 0x8ec08c41898312 0x1ccc2cd895513f6 0x29444c1858708ae)) (q (w 0x1c1438086dd138e 0x29a41da89d28477 0x1894111859d0573 0x78c3f885ef07e6) (w 0x135459185630476 0xcdc0a886dd09e6 0x8ee04f86470e0a 0x1dbc39984e30add))) (q (q (w 0x247c47f8911059a 0x1b74260823b1206 0x8ee04f833702a2 0x130416686db0311) (w 0x182c2c841898e02 0x272c4e487030b3a 0x1fc43e2818913a6 0x62608681e319e6)) (q (w 0x27ec1cfc3b10231 0x1c0c399859b12aa 0x29444c1858708ae 0x1c0436e8189138e) (w 0x23e42b488fa8313 0x2444166876f09c6 0x624481891f1216 0x27c26083370476))))) (q (q (q (q (w 0x194408e423b82a2 0x34c4200411d8c52 0x115c4988951076b 0x156c4e089770cfa) (w 0x47436e82b918fa 0x1c0c1e4411d8e02 0x8ec2e9811d123e 0x54404f86dd066e)) (q (w 0x5463bd87e6823b 0x1b0439b8423003d 0x54404f41fb83f6 0x196440e423b823a) (w 0x2f441d2881b0cb6 0x130416686db0b0e 0xc0c02983910df2 0x31d21d2c10d0efa))) (q (q (w 0x2a3c3f887c50c16 0x16444e481670396 0x27044a5858b0ab6 0x61c1d289c71396) (w 0xe443a0810d0efa 0x59c19b825082cf 0x47604f811d0476 0x4720b3c461192d)) (q (w 0x43a08ec09f0666 0x279431681a90fc2 0x18a439185630ba6 0x27ac4f187030096) (w 0x13cc26a87411376 0x4f420e824f0dba 0x191c591410f865a 0x13542e985630312)))) (q (q (q (w 0x6a609e86dd09e6 0x271c52380870311 0x6a41818053021a 0x2743aa40878c9a) (w 0x334a04ec30300a6 0x24a408c81d907ba 0x27242f784830802 0x2744b489cd0c5a)) (q (w 0x1b7415c87330096 0xed449d409d821e 0x272c22b867d12b2 0x21c15c809d1316) (w 0x107436e810f0e02 0x2763168918810f 0x240c24e85d30f02 0x107427984d5066e))) (q (q (w 0x21c12f804b021f 0x24520c4c09f023a 0x4740438189066e 0x19c0a64087813e) (w 0xe941f4418983c2 0x97c0a8c74102a2 0x8ee63680868353 0x1ea45ab836105e9)) (q (w 0x23ec021886b1036 0xb3436d83a10bde 0x135419b89031226 0x2743a986dd09e6) (w 0x8ec19b89150096 0x107404381510352 0xccc04f811d0c9a 0xcbc0904043813e))))))) (q (q (q (q (q (q (w 0x294450b89110e06 0x247c56e8c7c810f 0x6ac1ad876a813b 0x27ac36e81f31a42) (w 0x7b40d5409f865e 0x27c4a187ab12c2 0x27ac36d8a71057e 0x31f435c89b913a6)) (q (w 0x27e19786dd115e 0x2a1c5ed83850509 0x336c4df880912a2 0x4ec4988a1906ce) (w 0x270436d82cd083e 0x1c0c399864b134e 0xcbc04f8be11586 0x13cc26a8087013a))) (q (q (w 0x148428e85190dba 0x2c8a043c0430a36 0x2a3204fc64b0dba 0x2c04179835b0dba) (w 0x291408ec285102a 0x277c1c882cd013e 0x244436d832f0c96 0x14644d68a17138e)) (q (w 0x27e28d85210a3a 0x12a4249887305d1 0x5a4485412183d2 0x5a656c828482a3) (w 0x4720d4c77b11c9 0x1b6c0d48391059a 0x148464d858b02fe 0x10c28c8087013e)))) (q (q (q (w 0x476325808707d2 0x34841ab87351101 0x24c41ad81f30926 0x20545808cdb05e6) (w 0xe4409d8a19050a 0x27044ec86db059a 0x544197811d134e 0x146436e8087013e)) (q (w 0x21e02185210a3a 0x146404fc2510139 0x10c290851d0dba 0x4760d98a228087) (w 0x21e04383350085 0x10a0d4c251123d 0x183c021c087066e 0x8ee0218a4d010f))) (q (q (w 0xd2402e82e107a1 0x234c43b80e50816 0xe940c389e712ba 0x1144ca874114ea) (w 0x10c4e7891b0a42 0x1f42cd89fa80bb 0x1d1c1ad829302ae 0x11644ae89e7157a)) (q (w 0x174399870b0236 0x174c20e899514c2 0x273c48d85210476 0x1b14191405d8086) (w 0x16dc22840e58d72 0x70c04c857282af 0x1d3c3338157038e 0x7ec11b83ab01ca))))) (q (q (q (q (w 0xd6c1b3893f03d2 0x10c6024099932a 0x27ec0dd802082af 0x1c3c2cd85a90b5a) (w 0x25744f38109091a 0x26040ab811b08b2 0x1074530899500ba 0x1484022823b0ba6)) (q (w 0x1b9402189cf1236 0x1cb425a87428043 0xb2c14b87af05e6 0x4bc04c8323031e) (w 0x108c20b80b50076 0x234c66e85ef0936 0x13cc3048713047a 0x1b6c4ca8a070982))) (q (q (w 0x298429080790c52 0x351453a8af9143e 0x273c11d887b0086 0x246c290804500f2) (w 0x10c0108a1f14c2 0x29841ef84588077 0x9fa02ec5210086 0x10c40208a4d0802)) (q (w 0x1c3c5418a8514ae 0x4243de8a750f8a 0x130401d895d030e 0x11403c8629132a) (w 0x8450f8a610a42 0x273c48d805d13ce 0x2932010c6e50086 0x1c2c13f403b8c1e)))) (q (q (q (w 0x46c316809114ae 0x8ec2e98a6d02ae 0x29840228079139e 0x454293405d8086) (w 0xac04cc2cd071e 0x174c58181150057 0x8402e895d0476 0x29843a089cf008a)) (q (w 0x184a010c043140e 0x434378404598ce 0x10c536405d822a 0x35143c78a4c816b) (w 0x2d4021815713ce 0x424193891a8237 0x279c08d812f92ba 0xd620c3c0210086))) (q (q (w 0x232c1d482db02e2 0x2d2c1f180af003e 0x19042f783950806 0x63e39986e9132a) (w 0x10c0c3878f00b9 0x2414057405d816a 0x12344c08abd0cfe 0x1ba402189951236)) (q (w 0x84193802102ae 0x1f40578d26830f 0x61c2cd8765075a 0x279c387811b12ba) (w 0x1ccc01086e9132a 0x295a08dc04302ae 0x63e1158187831e 0x2eea0ddc1d9028d)))))) (q (q (q (q (q (w 0x2161e18a01010a 0xd0c4ae838f02ba 0x206c3e687d90376 0x130427e8875105a) (w 0x17405a89b5057e 0x2bdc49f811b0e02 0x840ab80870e66 0x11bc4ff41c38086)) (q (w 0x130422584550ae2 0x122409e8a0714c2 0x1f1c56d81d919da 0xc420e3c93f0376) (w 0x2a1c0e3869b031e 0x68c1a181bb0f8a 0x1744da8a1f0ea6 0x2bdc49f811b0e02))) (q (q (w 0x840ab80870e66 0x63e0e1859b0086 0x8a422581a508a9 0x2a1c5cb8a0119e2) (w 0x246c3de8ced0f8a 0xe3c49f8a610982 0x8941378cea834b 0xd7c1b582290456)) (q (w 0x2a0c1e18b9709fe 0x21ac431882d1036 0x20a20fdc38f0e02 0x8c1e180a10f6e) (w 0xd6c25188f3004a 0x2af42ef800701be 0x1ba426f84e10b2a 0x2ae41c7859b143e)))) (q (q (q (w 0x5740fd85a9034a 0x63c4ae81c30b5a 0x29343998af7127e 0x46c0108157010e) (w 0x26d405a82bf00ba 0x1e260804314c2 0x2094011c5eb0785 0x5740038a01150e)) (q (w 0x21c0c7895d071e 0x26d415f805d0236 0x2d40ab80210dd2 0xcc448d40078086) (w 0xc944f3810d004b 0x9202ec0430042 0x13f443a87cd0376 0x13cc1928b6d0982))) (q (q (w 0x2bdc49f800700ba 0x10c01081570e66 0xc443058186804b 0x1fc43e2869b150e) (w 0xd0c0ec81bb038e 0x279c50f87530346 0x298403c832516da 0x24fc003805d09e6)) (q (w 0x55c043873315ee 0x942cd80430042 0xd6c34883c2804b 0x1ef43e58abd1056) (w 0x279c1c786e91236 0x1c5308079064a 0x25740ae8021016a 0x10c0438157004a))))) (q (q (q (q (w 0x1e01080070662 0x21c5268d45025d 0x960ab80210086 0x246c3c7829b1499) (w 0x279c08a810d12ba 0x10c4ca8101004a 0x9605a81570042 0x25741c781cf0109)) (q (w 0x206c3ec870b050e 0x1e9443a8a57105a 0x1ba44ca84c109fa 0x9405a82bf000e) (w 0x24fc08d8701136a 0x21c526873315ee 0x176021802102ae 0x6b452b870b0735))) (q (q (w 0x1c37489950982 0x2bdc49f811b136a 0x10c01081570e66 0x7b441a829a810b) (w 0xf1c27040a1932a 0x2b6c0c08a01068e 0x20944138a871506 0x16a42d680230982)) (q (w 0x2844ae838f039e 0x1742cd80851236 0x21c5268af7127e 0x26d415f80250236) (w 0x84374804314c2 0x1c05a81570e66 0x227c1b98c708047 0x8642f78b7d0ada)))) (q (q (q (w 0x1e4314862d14ae 0x2d4003841d0046 0x10c4ca8a6109aa 0x1e0ab80210dd2) (w 0xd6c1b38125127d 0x8e24981848043 0x279a012c13f1499 0x25744e787ab0226)) (q (w 0xaf40f9893f0686 0x55c01281f711e6 0x148448d85190a3a 0x26d4003851b149a) (w 0x1904433405d8086 0x8ac52b870b0bde 0x20945438b970446 0xd6c05780858786))) (q (q (w 0xc9c4f3838f158e 0x7dc47982bd00ba 0xd0c4ae80250396 0x14644ca89b502ae) (w 0x146c52685211236 0x10c003851d143e 0xd0c01088bc80bb 0xcac4f386e50db6)) (q (w 0x246c28d851d00ba 0x10c4e780070a42 0x1c290891b0662 0x1e8a003c05d0086) (w 0x434380844f0d52 0x146c28e8a168043 0x23fc06989248087 0x34c3c7893c80bb))))))))) (q (q (q (q (q (q (q (q (w 0x9c0038d2307fe 0x21e5d387530a36 0x2d638186e90b61 0x146c0138335010d) (w 0x962043cba70ea6 0x190419186270a16 0x7c02082430d06 0x1f438785ef00e6)) (q (w 0x17341d8858c81bf 0x1fb45a083008227 0x46e28a88cd0596 0x3242043c0870c1d) (w 0x4962f7863f0d02 0x2d412b82db1791 0x46c40b859b178a 0x2914115862f0616))) (q (q (w 0x29244108385024a 0x4341bd896304ce 0x31c26089110776 0x1c0c36e89830e66) (w 0xcd452582bf13be 0x1d4c00380270652 0x2e9c0438a4d135a 0x146438f80428237)) (q (w 0x293436e87030236 0x242a043cba7010e 0x34c493411b975a 0xca4605412f9202) (w 0x29ac3428c8e827f 0x17940e58a8882af 0x188c24c84910446 0x31ca0aec6850c42)))) (q (q (q (w 0x57400a801907aa 0x55c1c881b300d6 0x55e08683030dba 0xc5411583f70041) (w 0xc2a0aec8a50496 0x8ac0bf41819902 0x6cc03583150302 0x4340ab815d0722)) (q (w 0x5f42e984c10e82 0x1c8c36186c112c6 0x328c36e8af70d72 0x199c2fb81db0352) (w 0x814106821f034e 0xdec62586b90e9a 0x1dec49e415795ee 0x8ac31a8bfc82bb))) (q (q (w 0x944069815c8303 0x31c09f8157074e 0xcd40018087000e 0x20ac1e1413f8006) (w 0x21320abc7cb06b6 0x34c48941858dba 0x4540c081850496 0x46c14383c1071e)) (q (w 0x1d0402e812f039a 0x2bdc3a986dd0982 0xcd438181a70e66 0x1c001813f0652) (w 0x3744e04003810e 0x1fdc4e9411b9262 0x7ac1a583b2825f 0x1b740a8413f9996))))) (q (q (q (q (w 0x6160bf8a5a82a3 0xe5c5cb81d5116d 0x6ac5fd88f712c2 0x66a0c3c32f0dba) (w 0x180c5ad808b0afa 0x2c04178820d0ef6 0xfa41668b57102a 0x61411581870456)) (q (w 0x124c09d832f1816 0x178425c864b0bc6 0x7cc4398bed0d76 0x69c35c8d2106b6) (w 0x4740a88ca30dba 0xfa406e815c8117 0x1484063808b025e 0x21c00384d70a3a))) (q (q (w 0x46a045c0030a32 0x1c0c04e81a7083e 0x1354279808b0ea6 0x146436e8087000e) (w 0x22e001851d0a42 0x22c19a86dd013d 0xc28c85210a3a 0x8ac2d683528007)) (q (w 0x2e5c27e84ff0452 0xf0c4128a871506 0x954057408b86b6 0x20e04181b0813b) (w 0xdec5368abd0fb9 0xe7406c89cf013f 0x1b9400180071236 0x14743bd80268237)))) (q (q (q (w 0x21c2e9834314da 0x9e08d813d0006 0xc04385c30141 0xc53680270fba) (w 0x9460240278236 0x30c28c851d0143 0x273c06e893f03e6 0x4f404385d3000e)) (q (w 0x2b1a061c0030236 0x25741c781150116 0x20b43ec80828117 0x16640e7889510ea) (w 0x22c0c08a570e16 0xe3c06d80cd039e 0x279c5b6893f022a 0x13cc399832715ee))) (q (q (w 0x1b944ca80070982 0x30c013895d0236 0xc4da8a6d057e 0x20e0018a6d0fba) (w 0x2bc15e838f0109 0x7dc56388f306b6 0xc9c01289e70396 0x257409e89950ba6)) (q (w 0x147453687dd143e 0x9c06180830a32 0xc4da80870236 0x1df406282b88007) (w 0x107436e832d0566 0x2d1a012c0070006 0x1c1c480250ad2 0x3643be89d2804b)))))) (q (q (q (q (q (w 0x158c5858b0d004f 0x1354279864d004a 0x9600382ed0006 0x58c037809b0ae9) (w 0x1e5c3c987cf0f5a 0x2e5c0da81b1007e 0x222440d87d91862 0x2c8416988750f8a)) (q (w 0x1c041c784e309fa 0x93c260832d0566 0x168c4fe838902fa 0x42406580d705da) (w 0xc4de8025056a 0xaca01fc00701b2 0xc4818099065a 0xbb401282b50b46))) (q (q (w 0x107401f4025800e 0x2c2c013403f804a 0x1644314803f0ac6 0xbb401280d91396) (w 0xc00384d509e6 0x38400c827a804b 0x25cc33385bf0b6a 0x274c55987031a62)) (q (w 0x76c04a82790e82 0xc06c8969065a 0x9e0038389004a 0x48448f83a10569) (w 0xe2436e855b18fa 0x43c485403f9206 0x18a419682b3007e 0x9400189150096)))) (q (q (q (w 0x1c04a8027000e 0x31f404a891e804b 0x148428e890b0ca2 0xc00380250a32) (w 0xccc00183370dba 0x9e01d80258006 0x28201fc2df01bd 0x24fc0f985d31576)) (q (w 0x36448d802701ba 0x2c62013c025000e 0x9e444f406f804a 0x1b940ed85ef17da) (w 0x1ccc536862d14ae 0x2654013806f14ea 0x298400180790c52 0x9400380dd127e))) (q (q (w 0xe72013c025139e 0x93c0038ad1013e 0x9c37480250006 0xadc0a780a0804f) (w 0x1464127800715c6 0x147450f851b149a 0x9401385211236 0x18cc4d940038006)) (q (w 0x2bc06f40078c56 0x217439988650082 0x17bc5a582d90dd2 0x9631480070c02) (w 0x9e4d686391495 0x2162012c7770049 0xcf2037cc271972 0x1354279833f004a))))) (q (q (q (q (w 0x9600180010e2e 0x1e6219847507e1 0x8ba01fc03f003d 0x19a45be85fd117e) (w 0x17bc3728029007e 0x23a014c0410e66 0x27ea01fcb5b0b6a 0x18e415885b50b5e)) (q (w 0xa43c68027007e 0x219426a84f30806 0x18a403785ef07c6 0x180438983030dca) (w 0x30840018001000e 0x960018025064e 0x210a014c78d0005 0x1e2c5ad85b504aa))) (q (q (w 0x21742018029004e 0x18042f783e310ca 0x1b94314806f000e 0x401287170676) (w 0x9600187770006 0x9e23683b7061d 0x1ba40578bdf003d 0x20e16280028053)) (q (w 0x27b401f81670469 0x227c24d807d05be 0x234c66e823d0846 0x1ccc18186e50bde) (w 0xeb408c40859322 0x77401f8821010f 0x1c3c39983030dca 0x2143188a1d1322)))) (q (q (q (w 0x13cc26a8629004a 0x30843c580030002 0x2f6a045c0830006 0xd9c4df895b0752) (w 0x9e40ed893d01ba 0x17bc3858423113e 0x9400086290da6 0x264461087330106)) (q (w 0xc3c589e5139a 0x43401340958116 0x72013c2cd0eae 0x762ae81ed0626) (w 0x745ff802b12b5 0x1d040ee80271232 0x174c31486d30de6 0x273452e80530106))) (q (q (w 0x18c450e808b13ca 0x147c3c58001012a 0x16d45ad401d8006 0x7cc13385e30926) (w 0x3741bc893d0aba 0x2543188a1d003a 0x30843c58733139a 0x7600180010106)) (q (w 0x9e50e862b1431 0x279426c83311231 0x13cc0ce808507ae 0x431486d309aa) (w 0x743ce8c21004a 0xc28f878b058a 0x15ac5cb89fe8057 0x2cec30583fd08de))))))) (q (q (q (q (q (q (w 0x136421087f108da 0x7640458a7b021a 0x2954198891901a6 0x1e745018a5d0056) (w 0x743c5878d0eee 0x1bcc00086d3004a 0x626080030a3e 0x2bea001c4c91195)) (q (w 0x13a200ec0e70996 0xae1f781f1006a 0x1b9c39988e71541 0x2162a789748107) (w 0x1b9c33383eb0c09 0x12ac30687c88117 0x27c204ac18900ce 0xc1a04cc7050c8e))) (q (q (w 0x26e399870b0b86 0x27e03e82df0645 0x29d2050c70513e1 0x30e4ca895d0136) (w 0x25ec519809b12a5 0x1ef432180c30142 0x30a04dc00115d6 0x1c1430340998132)) (q (w 0x2645178a3312a6 0x2a1c5e887a7070a 0x4575809b0f8a 0x34e44174099859a) (w 0x334c2cd84fd0d32 0x2f440d7838514a2 0x1f145808a871506 0xb3408687010f8e)))) (q (q (q (w 0x30e2a8813a8137 0x31638286451671 0x3052065c6e709b5 0x641e740cd8a5a) (w 0xfbc1f58469002a 0x17c1fc850081a7 0x1cd42648b7681af 0x37e31d866081b7)) (q (w 0x1ccc04189050195 0x117423085ce81c3 0x9940098392821f 0x56434183390196) (w 0xdd404180c50bde 0x31639986dd0e96 0x29a08dc34f06fd 0x22b2017c033005e))) (q (q (w 0x34a053c0e301de 0x10ea090c5c10b6e 0x124c069412f8d32 0xf4c1e7872682a3) (w 0x157c09d416388d2 0x5f6292860e82cf 0x6065d3864b1615 0x5f60be85190ba6)) (q (w 0x5f40c3c78f1439 0x1324273417d8a46 0x1e34307418f8dce 0x68e1d18822833b) (w 0x18cc1158ce515e9 0x1a6417941a5859a 0x2c0454184fd1536 0x6ae0a387c70f8a))))) (q (q (q (q (w 0x1e9a0d2c10d0349 0x6b6166811516fe 0x11a40d7c4c90d99 0x6b20d8c2090416) (w 0x6ce4a489a707ee 0x15645ee85f5031d 0xb7c0bb81ea8387 0x1c0c399837f1996)) (q (w 0x7363c78bf0838f 0x1640eac05b0d3e 0x2f2c4c984670636 0x31c27783ef0be6) (w 0x5f427986fd0356 0x1ccc3a5835b0992 0xffc0e981090dce 0x6743818aa10386))) (q (q (w 0x7ee3c78a5483bb 0x31c670841503b9 0x13cc08481d30356 0x1d2c1ad84c902fa) (w 0x70c1ff86e70e66 0x1bf40ce87031542 0x32c61982ab03f6 0x176419c81c711de)) (q (w 0x6c4264859b1756 0x70c3a580831042 0x1b9c3998cd3021e 0x13cc2e981651542) (w 0x98a065c19d0e06 0x31c27785fb03aa 0x7ec15582a50356 0x5f427981eb0fb6)))) (q (q (q (w 0x2a84669859b1756 0x424399874b06b6 0x193459c832d03a6 0x43e373819d0e06) (w 0x3140bb834d06fd 0xffc065832d021e 0x20c550874b0386 0x1b9c27981650992)) (q (w 0x176438187330ba6 0x17d427440cb833a 0x9c413a83b2821f 0x4543d281b283a7) (w 0x4ec32581fb030e 0x2f74197833716d2 0x17642d187030ab2 0xce408ac17d033a))) (q (q (w 0x6cc2eb807c8367 0x2c120d9c0cb0106 0x6ae0d581470d42 0x13ea0eac78f16b5) (w 0x7ec40c8b5d039a 0x2ce45b480c517a2 0x1d2c238864d065a 0x1ccc37384f30106)) (q (w 0x32c1c285a30e06 0x176408a83ff0212 0x2f340d9817d033a 0xf4c07d84ee818b) (w 0x11a400c800f002a 0x32e373866701a6 0x75208ac733073d 0x334c41085c70cce)))))) (q (q (q (q (q (w 0x1c0c3738aa1022a 0x3160ce80c50bae 0x3440d9c8830299 0x2e1c21741cd86ce) (w 0xc44353804483bb 0x1dfc31240458f46 0x174c0628ba6844b 0x166c355873c818b)) (q (w 0x8ac3d28635008a 0x314a114c3f70e02 0x52c54487c90772 0x843558044845f) (w 0x61c3258b388043 0x1c0c0be86e70452 0xffc65e810d033a 0x5f6062819d066a))) (q (q (w 0x20c014868302b1 0x6742eb817d03f6 0xca45b4417d818a 0x2e9c062819d02fa) (w 0x67406283330ba6 0x5f62948a16818b 0x7ee29685291215 0x2932010c10d0041)) (q (w 0x8de062823591c2 0x2c9c55f81310235 0x154c3738abd0992 0x4c63c58b5a8237) (w 0x8ee11583f70041 0x287400f825514aa 0x26cc4c8803f1232 0x4c42da86f30f16)))) (q (q (q (w 0x185c1a781fb00de 0x4c42648b270236 0x2a8455e80830cce 0x1be61082370dce) (w 0x29544e6852d0349 0x1bcc4d98919011e 0x2a4c55f8470834b 0x177c0f9849516ea)) (q (w 0x8f62df85530926 0x1a1c5f88a930c2d 0x1c11580af0042 0x23c52a81a50a5a) (w 0x13cc4d989911232 0x8f42df86a30de6 0x1e2c3738abd0106 0x1e610806f046e))) (q (q (w 0x162013c631004d 0x119c11c80710126 0x9dc14f4059803e 0xfbc25e841500b2) (w 0x25cc27785e50e16 0x5b40cb81930272 0x2a84333873301b6 0x185c041811b0b6a)) (q (w 0x2af42648b27069e 0xe141d140598dce 0x22e4213882300df 0x1bc4294071821a) (w 0x21c440d88991402 0x1a5c34c880310ea 0x29545f880710e32 0x43437984f3143a))))) (q (q (q (q (w 0x1e2c4c8809d00df 0x13cc181805906fe 0x2c9c1a785b5000e 0x7ec26886e7157a) (w 0x4c408d84c90c2e 0x30840418aa10cce 0x1e2c01f4059846e 0x3084550866700b2)) (q (w 0x153c079403f846e 0x1a8c3c5806e80b3 0x2af411e84d10a5a 0x16fc02c80830dce) (w 0xdc411b803f1842 0x8dc610803f0b7e 0x16fc2da8130807f 0x164013406f9842))) (q (q (w 0xd3c44f40718d46 0x9c38585ef0362 0x4c42648b270c2e 0x18a4333806f00e2) (w 0x2a8455e8083007e 0x1b9c0038c210e66 0x2dc07d4007846e 0x46c11e88ca804f)) (q (w 0xfe04186e7157a 0x6ec2df81a30f89 0x287c06688cb07ee 0xd3c30b8a57164e) (w 0xdfc06886bd0e16 0x2af449f85af04fe 0x246c08680830dce 0x273c5508667007e)))) (q (q (q (w 0x17bc321889e80df 0x32ec34b885314ae 0x1ef40a580c900be 0x8c0428519143e) (w 0xafc47989b503ea 0xf0c34782c30576 0x2c0444c87cb104a 0x205440b8819150e)) (q (w 0x25741c781d10f4e 0xb34037809106ea 0x29b44ca8a07139e 0x1b9c55e835b0106) (w 0x199c01f891b021a 0x8e00382371542 0x1c0450f80cd0475 0x185c02c800280bf))) (q (q (w 0x98c3e288aa8007 0x16633882a51046 0x16c0a58bb30859 0x1643b382a304c6) (w 0x1661fb83d70bea 0x1b9c55e82fd09dd 0x1af4143897280df 0x864111805900de)) (q (w 0x17c1fb89b50042 0x24fc0ec825514ae 0x8c08b8373015e 0x26541818701021a) (w 0x33450f86e7157a 0xfc48d86d10006 0x1c11b8aa10cce 0x1c3c03e89fa8043)))))))) (q (q (q (q (w 0x199c368802113ce 0x20c5508007132a 0xc2452b4021846e 0x1b440018a1f0c5a) (w 0x1ccc55080210cce 0x29b44ca82370dce 0x1c53687dd000e 0x2c843e28c308007)) (q (w 0x34404d8146800f 0x2922010c10d03b2 0x45433381c31042 0x1ccc4c186e70e8e) (w 0x43c3a340238e06 0x25543d5893701da 0xcbc5ee89df0046 0x1c0c39986e70ab2))) (q (q (w 0x3841fb8a448047 0x4240e881c70a02 0x5944aa859b0992 0x199c03e836319a6) (w 0x13cc3a587470106 0x1c0c39989830dce 0x1ac4be89df0a56 0xafc4e380231222)) (q (w 0xa2011ca4b135a 0x17bc3118b4b0d06 0x8a41118a450c7e 0x14ac035810d045e) (w 0x24dc48889df03b2 0x8c08b83350652 0x31450b8983135a 0x8e0018ba70e06)))) (q (q (w 0x45408982d719a5 0xfe38187331306 0x263403387b50119 0xfd406a8c31036a) (w 0x6ac3e587d716ba 0x166c40c81ad01ae 0x25544b981d1190e 0x9e414a835b007e)) (q (w 0x24dc13381db0e96 0x1c0408682cd0042 0x277c48889c70a32 0xcb419b83331616) (w 0x1ccc38180230c9a 0xc3738a17174e 0x8e062898313f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,139104865656919),(2,619027450555899340452879679642),(3,232759326963695735763888185352),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,1139529467276009619),(15,102266259734690),(16,42041886241315428813058375782525804569),(17,9335061424724975091799),(18,139099495915605),(19,6641530511650326749316),(20,1139510223205400738),(21,1044959372861153413),(23,7674732831760427630725),(24,98967322140813),(29,16644833400),(30,9298258019017209512132),(32,1148545463831945391),(33,1008916273667170389),(34,19608222563468536569923854163635388438),(37,6235476935654840655957),(39,5172583969358076896419974768468118),(41,1491011),(46,734172511369601045),(48,117661972979867),(50,257518126310462717474587705361),(54,84930507212178157044424729),(57,41543324348218522390642658449754120375),(58,609136625549358419378934169671),(59,7674552683927042113669),(60,954878033323925636),(62,1148522920622260386),(67,77078356178967967001141410),(68,539803820480350808250998997125),(69,1139534964834541732),(74,279805884196761680716008423441),(76,2821358725909124195215445498871573870595481620),(79,631423775873356776761120276630),(80,1121523866068066517),(83,8265100695865148883040),(85,68009751991577410062631048),(87,1139514621721690274),(88,77078097798411661318832287),(89,73753182877616450571665549),(90,631425893781113015585283154082),(96,972894631594893460),(97,136904701649109),(98,139102515896407),(101,626469296776954381997331153048),(105,119861063303365),(111,812122821172600858687819816985),(114,1130507972356915350),(129,9408965512753544028359),(135,1067481219288703124),(136,1139534415213011077),(140,9335178535357113548962),(141,77078356066364233897836697),(142,17047289928),(144,1013432526000660639),(146,140204444541135),(148,9297983259302731743356),(151,215426654334079682745576185876),(157,16711999704),(159,5172640920948478620379645885005980),(160,10920981455571303841800),(161,604186074354930017551022358725),(162,11474018942780788867080),(168,8302016736649616597152),(169,5132024102214232180264296217116804),(171,1265615403301077024),(172,136905171460193),(173,15033426016),(174,10470023196),(175,12839492374438441771036),(176,77078245480481431196590214),(177,5131989436870854543077569519992964),(179,136904701649049),(180,11400551742402673942569),(186,59487456041162078251922751362305900582),(187,1126036811544150194),(189,65893393982529255817584773),(190,8265042131474249883735),(191,15436079206),(192,1139547609956548809),(193,99136086568917154631327761),(194,17047535718),(195,13422567496),(196,10330573038178409807889),(197,1387137825308483604),(198,419247152002633912475140212972383449022470),(199,1139531116745236676),(200,837758051981418645),(202,12080586804),(206,2031713),(211,136905708282057),(212,17046896664),(213,1906764406486521671394827677384724),(214,28413003779752412666306591),(215,75566940623001157109457074),(217,217895582757038166813528195080),(220,1130525566757953671),(221,10330573013989154013204),(222,1148553159809392795),(223,8302034751047723122833),(224,139103792021677),(225,76473745677189817816490137),(230,26598323548540835773751304),(233,105015575683230),(234,119860593524833),(235,1121514519010713753),(237,139099899183261),(238,2109588500407897883215809248149512),(239,9335174021313602404500),(242,5132024102214232180264296217116807),(245,9408979023552962871470),(248,1044959372659425413),(254,1139534415213011092),(255,11400619292548458135574),(256,1044959371854258309),(257,76473118397796776538341508),(265,720662261975318589),(266,1013429776953188487),(272,810742502202318980),(274,51512574883901990419266105915526758422),(280,702645112270397461),(281,138553498476640),(282,16644833376),(285,2393581855892155343009932246327321),(286,77077322994646311954120857),(287,8560329705974398263431),(292,819750800968704134),(294,1035927981531652230),(297,1121530463137833161),(304,1121523314164293758),(307,16980590797),(308,77077507502606249610174614),(309,11363577188362718978073),(310,1139548156826337442),(320,75264118773201901591314632),(321,1135026966690889852),(322,11437445230550093045801),(324,1035947774888738918),(325,73753182904654541010378920),(332,9408848406517640323168),(334,684608721716158485),(336,11437512780696078565407),(339,9003056067342384013476),(340,981897982156111924),(352,4990042282019735149658621567631494),(354,1835129),(362,3911169165218134999084),(366,1099005315826131108),(370,837769598330101906),(373,1387155418165714973),(375,1387141674136010772),(379,136905774579798),(386,631425893818105612064850960546),(389,1396149973036613654),(394,126450884223017),(416,103366958029716727928602697),(418,1819524075560099884),(426,68009789020199388517245081),(427,9335065929974206136480),(438,609136625549358436973267959942),(443,64383048432322900221247622),(444,810731503327289365),(448,1135011022027194523),(452,810733705034899477),(453,118761551274117),(460,628947897455209185316324098214),(467,9371648634557662142485),(478,11275280424),(482,117111478722713),(483,262470492295739760873408970758),(485,1335417),(486,991339),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(496,1459212463857246212),(497,9335151507164628623561),(499,972894630990553221),(504,954875284611965060),(509,886400735277397600362601693191),(511,10201341976),(513,9408884439714182586569),(519,8191327264457945718919),(523,963883583378350214),(524,1035941177416278150),(525,1035945575865442438),(527,5172640921854988630256364029190297),(529,1139538264241578153),(532,1139528917520392345),(533,14430150857),(539,1099005867595505828),(542,1013428127148531847),(543,12581201908815595192340),(553,9076798003793396162695),(555,35666558688424741988196377),(557,39190304158754444117681251148916997792781197033492),(559,923326993851793540),(561,932334193106534532),(563,986377388634980484),(564,119860593524899),(568,860291444757594268),(569,9408961001457939398831),(575,10920981438528873611272),(577,9408961000907847622825),(578,138554371514540),(581,9298258019017209249956),(583,7261949420530040988041536411869222),(585,123709555335328),(595,168798831488399070400004514319924462108700),(596,1013431976445862045),(602,2810165),(605,73753035303679256004509896),(610,12618036865012607426579),(617,981902380739747986),(622,12544200349672429617172),(628,118761551593620),(630,9187451443338951557268),(632,76473745668176021290655892),(637,12617996333166656798742),(640,232759326963731751916120752136),(641,9076798003793396162710),(643,9002984003701568995476),(647,999917878962077846),(663,123709554417745),(665,963886881912594521),(671,117111478493331),(694,73753035303672658330419349),(696,102762974739760578751537172),(699,136903627808916),(700,8560239617486827618436),(706,851279296895164548),(711,77078356178969070069858466),(713,17281749012675380203244990994883747848),(720,2109588500407897874208609993408520),(722,1098997070630109317),(744,9408965512754081022158),(746,623995532835135331207757758596),(752,1121520016233308313),(758,1121518367436087446),(764,73753072152125359902728340),(779,123709354033353),(781,38386641647440321484890120),(782,2292130184724220264900957787332628),(783,69823731201487537983512728),(798,1121530463204860105),(804,15033409632),(810,10201571352),(811,314470321470415540720478142508),(815,139654017376430),(818,1144051204818346038),(823,138554371571884),(827,93701159967618915289718806),(830,3210116305033915244569),(836,131407076245678),(837,139654017433774),(842,7969961830873688367239),(846,139654621560952),(850,1823994134176776196),(854,129359564235807841105625138),(857,9408965514403348463822),(859,16912474236),(868,7932955736241568268438),(871,1121515068766961797),(890,138553498525792),(914,12080619572),(915,1139529467276443844),(916,16912908340),(920,74357498236005667501957255),(926,2843689419944702761531007488063487188058693654),(927,1144052860663316666),(932,1139548161054310573),(934,16980476092),(940,7748766872050519959116362566647870),(947,140203706269886),(948,136904768676053),(964,1148557007630229663),(969,1751936540138848260),(970,1148554810553467081),(972,1121526065158439108),(973,136900539973656),(976,7748447747163028619411),(980,3547445),(981,3209981195945246973981),(985,1117015861279785073),(990,10330573045875393896468),(992,139648446734364),(997,3514649),(998,3547417),(1000,2080893),(1005,126456051982423),(1007,1121515609998917656),(1010,1135044006637436952),(1012,1148541614534418589),(1013,12214837302),(1021,1783483730447679532),(1024,75264118746180302954217619),(1025,103366404595866019574505497),(1026,123709488226505),(1027,126033763704625420093005844),(1029,89464347903039054343880729),(1032,139654017433777),(1033,2548009),(1041,1022571721747150195846537592854),(1047,140204713124028),(1049,40878608940755437874414784485063458950),(1051,9408979025198941847714),(1055,136904700387367),(1061,3481929),(1064,77078356174457222628548770),(1069,756685010740740136),(1071,900800198816596040),(1076,1148555905367113890),(1078,89464679944432381115809817),(1087,1044962119425335471),(1090,954843394345042004),(1091,8191210140077751648279),(1093,1134987379439861884),(1094,1143994578694602878),(1095,80273342496880),(1096,963850593599782998),(1097,819735405523927094),(1100,3481959),(1101,76473560916982665657426068),(1102,138552693104724),(1103,631419546256495266526410383522),(1104,1035908187637710950),(1105,981897982155882520),(1107,136905640345652),(1108,9076843046387409543207),(1110,1008886589873487968),(1112,810728206269186100),(1113,657604719426961424),(1114,16913465464),(1117,810742502202318983),(1123,419247152002633912475140212974032112369668),(1124,419247152002633912475140212974033521770502),(1127,8560329705973257527462),(1135,136899466231862),(1136,15033376864),(1156,2576158201926000357332444216991775),(1163,1139534415481462938),(1174,1535760461839237140),(1186,68010120971497080356036754),(1203,139101979844796),(1207,8486403092793753395252),(1223,17047715961),(1225,77078356151936474907336882),(1258,981901280825409620),(1270,75566866777478066511241399),(1272,1121531562716569813),(1274,73753182904654541010337960),(1275,2150190453584585897409895756611588),(1277,1148557009710989502),(1278,86871619936289),(1284,1116972980930379896),(1309,981902380337037398),(1316,1008926177124515936),(1327,15089828501747556081668),(1333,1144034165945630846),(1343,11363577188362450542617),(1344,9408812373322977894598),(1345,3383639),(1346,103366958002694580072947734),(1347,3383607),(1348,217896187293743957622208512008),(1353,140203706269907),(1354,65892360838755939798630540),(1355,2810137),(1356,7859209291242790887558),(1359,140204713083116),(1360,140204713017557),(1361,102762974726247580644745236),(1362,9408839395470833500310),(1363,9408812373322977501337),(1366,968391031363379333),(1367,1387154318519672857),(1368,140204713124076),(1369,8707673920001390084148),(1374,140204713083068),(1376,73752444935787660002132052),(1377,1144051210187161672),(1380,103669669072943054303297556),(1381,1139547611433074904),(1383,1148541614534426783),(1386,73752740110680898591785032),(1389,3416405),(1391,9003074081740625051817),(1394,1148557009576886460),(1396,1148557007630352543),(1397,139104663568468),(1398,139104663273524),(1399,9371635122109512581172),(1400,689132664120836148),(1405,1139529467276443796),(1408,3416373),(1412,217903139613466041255649902612),(1413,1148557009912398040),(1415,3514709),(1417,1013431976445862041),(1418,3383655),(1419,1139532766213980314),(1420,16644038776),(1421,1148557008100319422),(1422,9408852906269245431961),(1427,1148541614736162970),(1428,9003056067342652514500),(1429,1121512861085368344),(1431,1121518367436087431),(1433,9335151509362980856004),(1434,1044959372659728548),(1435,11363716812595618291732),(1436,9187586568371679437001),(1441,1148557009711120606),(1445,1139538264241643693),(1447,99438428704291852191825940),(1449,1139538264241840292),(1451,1396185707164639270),(1453,119860593524848),(1454,3514711),(1458,76473634987712128990462130),(1460,12214607926),(1463,83571273113624),(1464,136905708339416),(1465,117656133574742),(1468,136904701427878),(1472,1071984270166646959),(1473,2064481),(1476,2109588500407897883224606415044616),(1478,810733700538114069),(1479,15348087403687419478024),(1480,74357239914028594649227462),(1487,11363757346091440709657),(1488,812120101089475198925517692953),(1490,2080865),(1491,2080992),(1496,102770058298490433005068317),(1499,56497139303274704194274439410517426196),(1503,1139529467276435661),(1506,3481897),(1507,10957762314144546209800),(1510,12080390196),(1511,9076811516241478590614),(1512,11437373172956055117849),(1513,9076897086833086128283),(1514,68010268423848631332905102),(1515,604184865207686419244234604676),(1516,1134986279256465449),(1517,9408965512753745215647),(1518,1121531562716471449),(1524,1013430327178879136),(1525,2793783),(1526,139105000128685),(1527,10330573015088665640968),(1528,963880278937100359),(1532,9408852906269715513494),(1535,819742001116930071),(1538,17047683192),(1539,9408852906269715611798),(1541,17047142454),(1543,9664077865),(1545,97318457376933),(1548,102763306749625409194074141),(1550,1139548161054679237),(1552,2080889),(1554,2064505),(1556,9297978755151536250903),(1557,1130537662727880868),(1558,1148538315999994054),(1560,10330573045875393896456),(1561,16040902799),(1563,26598397344524330000916488),(1564,93696104730988573517668377),(1566,1139547609419669705),(1569,2454463750953809558968432324689940),(1572,1148557009912447198),(1574,812120101089506725772310945817),(1575,108312969494662),(1578,2109588490735310581555671108583432),(1579,119989023840511190087385094),(1581,232759024658503399257558917151),(1584,136905774579814),(1589,108202698242201285109932073),(1593,609136625549358428175966994566),(1595,73752444949314404689027219),(1596,131407076245695),(1597,118211795820692),(1598,1148554810553598168),(1599,76473782561659220706082997),(1601,139654017458350),(1602,102763306749625409193877529),(1605,7822122094977765023765),(1606,1396146123605008409),(1607,75264709141079201391853694),(1608,9408961004756541432034),(1609,1076486768202145926),(1610,1076488417469587590),(1617,17047027752),(1618,9076811512392851906713),(1620,9003078589189549891794),(1622,63778253305456582278062212),(1623,4990042280206309504225034221305990),(1626,135805256892580),(1630,11275083816),(1633,136905037242564),(1634,9076770979996407218326),(1637,103915929854108),(1641,1148557009912316094),(1642,1099002018566676628),(1645,1387155418031472669),(1646,130857387352233),(1647,963883583378350217),(1652,11474343214599618478088),(1658,84628054382816122173046792),(1659,118761551708308),(1664,16980590780),(1666,1148557008301646014),(1667,124825059259460919339827225),(1669,954875284611965077),(1670,1013428677843878047),(1673,9187491977934352736390),(1674,8523368657784919343254),(1675,1067452079008948356),(1677,1148541614534877344),(1678,70126220906306276448305288),(1680,139105000169660),(1682,2150190453584401461496005454520324),(1684,609136020754362200886062203080),(1685,1148555359033942175),(1687,136905574113496),(1688,9408979025201894645919),(1691,126033652970117782307250201),(1696,1121524412535177368),(1698,1148557008301383839),(1699,9076798002144061571207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608870 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9a01fc6e718fd 0x15540c040599616 0x292a011c0030046 0x11ca02fc9ad0c76) (w 0x2e9c3168a450bde 0x18a44c181db1496 0x8419989c680df 0x2444295806f126e)) (q (w 0x17c19689df066e 0x860118003018a 0x8450b855500b1 0xc06280230c52) (w 0x8e36187268043 0x27c202cc2bd0f55 0x1b9c278405f8d72 0xafc3d5406f8aa2))) (q (q (w 0x1c6538894312c2 0x256c1fb812f1211 0x1c43bd839114aa 0x2bc43bd8aee80e3) (w 0x34c2db8ca300e2 0x4743a5820306b6 0x31f435c86bb1816 0x3bc063800113e2)) (q (w 0x1b9c19787db01da 0x178c2cd84930276 0xc2a8806f02aa 0x170c09f40718042) (w 0x70c3a34083957a 0x2d6a042c6e70e6a 0x20c0428a6b0ef6 0x124c5df80710e36)))) (q (q (q (w 0x3b40aa85e30bd2 0x154409d86e7065e 0x1c6001802100de 0x1b9c39a8c1d031d) (w 0x1d2c2fa80228107 0x2cca011c6e70e9a 0x21637380d30196 0x54046c46907a5)) (q (w 0x741c586c304ce 0x7606980850e4e 0x2164ad877b12c1 0x42427d81ab12dd) (w 0x5343e28a83010a 0x474651852b00d6 0x166c2df85c10352 0x31341fb8184811f))) (q (q (w 0x1ac0a687c91096 0x6a408e8ca30a56 0x177c25184951892 0x7424981cb011e) (w 0x1c8c041802306b6 0x1b9c03883390e12 0x1bc06385510276 0x17a038c0030042)) (q (w 0x1544373874b0046 0xe3c03687bc80bf 0x1b4090808480db 0x28c164406d8b36) (w 0x4402d824d04c6 0x128c66580fb0b42 0x178c2ef81cb0332 0x474086852b00da))))) (q (q (q (q (w 0xf5c2fd81a91816 0x1d1c01581c109ce 0x31f435c86bb0d7a 0x1934196833713e2) (w 0x31c02f82fd00e2 0x1544373813b00de 0x286202dc0030042 0x1c618a8a1d0c5e)) (q (w 0x26cc4d3862d135d 0x7240fc408580e2 0x2c5c00e84b1092e 0x3ec23880b9016e) (w 0x1b42f185df0332 0x6a4605811d0a56 0x139c0638085066e 0xac0e081df007e))) (q (q (w 0x1aec35e87090e96 0x2844f88c7d0d72 0x1544373805b0c52 0x274a01fc0030042) (w 0x1b64e6805b8ef6 0xfc30b86bd034d 0x8ea001c0030042 0x462010c52b0e02)) (q (w 0x1acc62489fb0d0e 0x1b744bd81ad0b36 0x1dec51987030e66 0xfe0018001145a) (w 0x28b2042c6350041 0x4513808f8f1e 0x1e2c51640918006 0xc04dca2f0127)))) (q (q (q (w 0x1254624409d8002 0x254c2e18b1d0d66 0x2cac20f89330f56 0x84486855f066a) (w 0x18ec04e809109e6 0x1ccc4d482bf1426 0x4516877b1466 0x208a010c6090006)) (q (w 0x4243e281dd0d1a 0x14ac03581d11862 0xcbc6a2890d12a6 0x2441fb802113b6) (w 0x26a4509863b013a 0x4516877b1466 0x16d44ea40218006 0x1d1c08c866719a6))) (q (q (w 0x17bc0928c910d06 0x1ccc0108a290c7e 0x274516877b1466 0x1b94000800312f6) (w 0x404940218122 0x2024557409d8006 0x76c33889331046 0x170c6988c490e7a)) (q (w 0xfdc316803f12a6 0x14ac086897b0c12 0xcb44ed8337121a 0x284c01083331386) (w 0x24404e8a2f145a 0x24ca01fc0030002 0x26424180d103b6 0x1d4c01f8a290bde)))))) (q (q (q (q (q (w 0xcdc486852b12f6 0xccc4e1832d13b6 0x244010809d145e 0x8600180011426) (w 0x28cc01fc77b1459 0xc00080210133 0x156c58580988043 0x40498a2f0c96)) (q (w 0xe04880210006 0x139a010c52502f9 0x1122048c3e50aae 0x1e4c41840938c82) (w 0x1fc3278448813b 0x89203fc3e50aae 0x2cd2050c3f309ee 0x3c1e940a38c9e))) (q (q (w 0x2e605c80fa818b 0x15e2064c3f71741 0x34462140cb81de 0x46c06984e8819b) (w 0x1b9c55e8553047a 0x58a06bcaa10cd2 0x46c07180ef002a 0x2af42a980d7047a)) (q (w 0x2a8433486670dce 0x29342918a1e81af 0x16ec18f876481b7 0x151c63e40e18e2a) (w 0x29943c28a5c81c7 0x3ce3c78a5c81df 0x1b7439980871635 0x298407785bb1316)))) (q (q (q (w 0x21e53489e3079a 0x3be263853d0a19 0x28e40798087148d 0x3ce3bd8a5c810f) (w 0x21a089c0d309cd 0x2cdc26f408781e6 0x13a406584e681e7 0x188402b82488197)) (q (w 0x2c3c22d41158c46 0x306208bc51d0f96 0x46e36b80dd087e 0x2f41a7819302e5) (w 0x4be6808121836e 0x10f421c82011411 0x118423284bc8263 0xdfa09fc6170273))) (q (q (w 0x1aec3a58bed0262 0x5c4281850f0d5e 0x1cd448b812f02de 0x4c62ef85e303d2) (w 0x28bc09fc4c9027d 0x28fc09884bc82ab 0x118423281550002 0x4c62f181ef0bbe)) (q (w 0xbdc0aac77b1479 0x4e40b1c1a70e0e 0x7bc2ef81310006 0x1e2c51e41318bc6) (w 0x81410f846682cb 0x10cc21c8503196a 0xc0b2843d0a1e 0x6dc0b785df0262))))) (q (q (q (q (w 0x178c0f4817106fe 0x1cd43a587470526 0x7bc2308465097a 0x5920b6c5df0bc6) (w 0xc0b6816f922e 0x5ba098c6e50262 0x1cd4372874b0326 0x177c25c81f90002)) (q (w 0xdfa0b6c1310bc6 0x2fb41a7860305f6 0x1aec21984390e96 0x4bc288850f0d5e) (w 0x177c39a84cd122e 0x5940b7c5e303e6 0x10620b6c00102da 0x4840b9850f0022))) (q (q (w 0x1abc6944171869e 0xd520b8c1710e96 0x178c2ef846108ca 0x5f6000816482e7) (w 0x5c4388812f0a05 0x5f4266891702e3 0x11940b684bd03ea 0x178c2ef873508c2)) (q (w 0x11940b8416d8262 0x133409885e30e6a 0x7d425e4171922e 0x178c230846502e2) (w 0x1dec52141718bbe 0x28fc51e813b0d66 0x439a846502e2 0x64c0fc417d82da)))) (q (q (q (w 0x4bc28886af0e96 0x58c51f84cd122e 0x178c39a817d0972 0x5b400081310bbe) (w 0x58c0b78a3e825f 0x12f4097816d0002 0x1184232812f03ee 0x642097c5df0bc6)) (q (w 0x2bec4e2858306e6 0x58e39a80030992 0x58c0b6c0031449 0x4c439a8aed0e96) (w 0x58e09781710bc6 0x42437986370199 0x284c2998a2d1266 0x1b544a9890d144a))) (q (q (w 0x169405c8582819b 0x33437384c915f6 0x4e40fa816305ce 0x72c2ef873502e6) (w 0x5c409781310bc6 0x160c1a781908173 0x5b439a84c915f6 0x5c405c8aeb0e96)) (q (w 0x4bc09885e30e6a 0x7e4560837e8173 0x1cd45f6874b0972 0x28946038a32819b) (w 0x64c06680030eea 0x178c2c18121069e 0x12e409f8a2d0262 0x1d2c2ef80b9025e))))))) (q (q (q (q (q (q (w 0x13340b640cd8e6a 0x2e425c813f019a 0x2e6372812f0bbe 0x3360f081d111b5) (w 0x271202bc0570645 0x284a090c9c30002 0x27d2097c8e900ce 0x2752098c5ff051e)) (q (w 0x2d0a09cca3b0002 0x5420c413f8e1a 0x16e40df41638922 0x2e62d980b882db) (w 0x44a0b7c009026d 0x3dc66a41138dd6 0xf4c28640f78dde 0x151c09d417187a2))) (q (q (w 0x277400089da82e7 0x60631f860282fb 0x2a120c7c7731465 0x1f145808a83155e) (w 0x14ac06881bb0f8e 0x81c10586248323 0x65e00189c48327 0x30f20d1c77b1321)) (q (w 0x26743b989990a9a 0x6ae36f8794834b 0x26620d2c1a50a9a 0x1e144c841b18f0a) (w 0x1b7c31f848a836b 0x82c10282730e82 0x266431f8b0a8377 0x6fe2a689870376)))) (q (q (q (w 0x48c6248c950a1d 0x7062a68b0b0b96 0x9dc0e083b303d5 0xcbc0d2870704fa) (w 0x6960df86090026 0x6960d281b51331 0x6960d281a31339 0x12120dac5610355)) (q (w 0x9cc30185ff1616 0x6fe36f820b040a 0x35c1d9848f0531 0x22140f5859b0116) (w 0x1e144cc80011892 0x217c1fb86150ce2 0x206444c8b5d036a 0x82c1028285102e))) (q (q (w 0x1bf4304827d04ee 0x223438181a512fe 0xcd445883030346 0x5c317822b132a) (w 0x6d64c88013001a 0x6c40e0c70303d5 0x264413b81b5070a 0x26540d1888d0c12)) (q (w 0x4c006801711fe 0x68c19b89648347 0x224a0d1c99511fe 0x4c4ca81a3065e) (w 0x68e47f8017001a 0x18fc5bc8b0b0731 0x266400088850ab2 0x68c4c387050376))))) (q (q (q (q (w 0x81c4ca81a512fe 0x5c47f82770416 0xdb20d1c013001a 0x69610582070026) (w 0x68a09fc5bb027d 0x3740c641a38796 0x3764c5897106ce 0x315a0dac73304cd)) (q (w 0x124420c40cf819e 0x82c10284368377 0x71e31f87688387 0x25a20e4c63f0349) (w 0x31c06c805d1136 0x17609e82050412 0x36402e86e912d1 0x431e889080bb))) (q (q (w 0x3400b8b3512f6 0x1b7410582050026 0x7044ce41df8c96 0x70613b83850722) (w 0x2f3a0f7c4b51005 0x31f432f41f98b76 0x1b7c31f8b790c46 0x81c2a381fb8e0a)) (q (w 0x1e3c4c182770416 0x82c10381fa8433 0x156c0e441fb84ee 0x1c143c7898303f6) (w 0x11d405641c98432 0x3492056c3f108fa 0x66424941fb8422 0x20c037801d06fe)))) (q (q (q (w 0x1c2419489f10046 0xbf402f401d8aa2 0x1dec4ce402380de 0x154432681bf00bf) (w 0xce2037c78f1306 0x9cc011806f003a 0x6c40d1813d04fa 0x37200ec78f1306)) (q (w 0x89c11687c71602 0x22840ec861d029a 0x22c436d805d0392 0x216c03582bf0a6a) (w 0x151c38387230c9a 0x744bd80011122 0x260c0ef885f0dba 0x4c00681b10f1e))) (q (q (w 0x17a011c1a3002e 0x6c436e805f957a 0x181423b846880df 0x7d405684930bd2) (w 0x2b61058205001a 0x83c1138b011191 0x187402380dd8f8e 0x78404a818900ca)) (q (w 0x1bc1ad80ad1166 0x14d415f8023124a 0x217c42d82c70102 0x22c436d81df0c9a) (w 0x262c4b8827704e6 0x1740e488a1027a 0x1c8c31480b90346 0x444885470e0e)))))) (q (q (q (q (q (w 0x5c006801d12f6 0x1b743c789830026 0xdec02f40238362 0x11e0d880230dba) (w 0x40435485bd02e9 0x3234185830d128e 0xf0c4128a87162a 0x3f40ec830106b6)) (q (w 0x8ac15f80470036 0x224c42d86ff0382 0x18a401183290666 0x224438385470e46) (w 0x1b7400e897b0002 0x4f40e488a10362 0x3410480170346 0x1e3c4c182050026))) (q (q (w 0x763c58a088037 0x4c00b800d0036 0x1c1c2a3850c8027 0x8e0ea8a488037) (w 0xf442dd801b0039 0x118c011801307a6 0x76009846708be 0x7600e877b1119)) (q (w 0x189431082ab0d15 0x11e2a084ec8047 0x6a02ec06b19e9 0x1e14445405f8b76) (w 0x118c00e8a3b0006 0x1be009846708be 0x13a2040c55509cd 0x1ce40d740ad8aa6)))) (q (q (q (w 0x5d60018a7281fb 0xf20d7c0031169 0x6fe22081b19652 0x7065ad800f00dd) (w 0x72625982150032 0x178c24985e90b6a 0x7bc53f41d58ab6 0x46a0efc5210982)) (q (w 0x2f1c12e411b86de 0x8263c18a7683df 0x1120e6c1d90399 0x116380822b07ee) (w 0x131c01c8035008d 0x126c24f850e8073 0x1c442068b90808f 0x132c3778c768417))) (q (q (w 0x66c1c081a08433 0x8a623583e0844b 0x602117c4a5094d 0x2b20c0c6df0bde) (w 0x318464740ad81da 0x24c20d42378bde 0x2fe2049c00900f6 0x1d943b0831f0c32)) (q (w 0xc7c3b342398b76 0x6e4603805f192a 0x1c2412982390d86 0x8e638e85bb0a8e) (w 0xc7c3b3864b1929 0x1b0c0dc8c0700be 0x1a2211dc5bb0a8e 0x1d841d6831f008e))))) (q (q (q (q (w 0x1c2411c823b0eca 0x301a11cc5bb0a8e 0x38c35886b501c2 0x32211cc5470472) (w 0x22a427d40c98a56 0x8ee0868a831a0e 0x274409080d700b5 0x2aca02dc9cd0e4a)) (q (w 0x274415486670ef6 0x53c248850e81af 0x8f62dc84930bbe 0x157c023813f00d9) (w 0xc2c0348ce88493 0x252c0b6838f11c6 0x9240808123029e 0xafc02d80b901ae))) (q (q (w 0x27344e0872513a2 0x8ac38b86290c96 0xcbc4dd8337133e 0x35e2af813b1392) (w 0x35c391870700b5 0x22202dc6df0abe 0x194459c408988c2 0x9263c789c681af)) (q (w 0x922125c3390472 0x19344e6824b00b6 0x65e4e881970ed2 0x16c07182391a81) (w 0x4844538bcd138e 0x3ea02dc9d1032e 0x16c03640fb8012 0x1b6361876480b7)))) (q (q (q (w 0x48661684530831 0x69a0cbca931501 0x12440cb42398e06 0x4ec3594197892a) (w 0x1504263850c8493 0x11ec3a3424b8e0e 0x1ee03d8cac849b 0x8fe2f78643047d)) (q (w 0xf42128c4131a29 0x92c59785ed016e 0x3ee00880fa84a7 0x8a621782290859) (w 0x20212ac7390ba1 0x1ccc2c740818dc2 0x1b3c129857684af 0x1a2a12cc4c70a82))) (q (q (w 0x3ac044425f855a 0x108a044c1f30016 0xfc2075c5ef0c86 0x26da019c03308fa) (w 0x2cc24042638fca 0x9963d58a408167 0x9be389840b0e61 0xc7403e825f0c45)) (q (w 0x1e82139c71300e6 0xab419142778642 0x9ee38982431702 0xc8c24d834b04e5) (w 0xb642f78713119e 0x1b0c13a80170dda 0x9ce05f84cf0996 0x1cc1b982fb0915)))))))) (q (q (q (q (q (q (q (w 0x1b0c13a86ed0bde 0x188a039c4cf0996 0x1c4c039831d04e6 0xe6446740738bde) (w 0xb6403986cd10d2 0x5c37687130bde 0x122a139c27504f2 0x1cdc139827705fe)) (q (w 0x9d403986cd17a6 0x1bb416c85ef0e26 0x1194201873e80e7 0x1ce44c788b484e7) (w 0x15b436682730032 0xc0419480e90176 0x180c2ff847b0526 0x90c00f821d1696))) (q (q (w 0x1bb416c85ef0e26 0x97a139c073002e 0x2ec19186cd0eba 0x126c37682d9016e) (w 0x17bc1398623119e 0xa4c18040bb8e26 0x97e376821d0bfe 0x9de1f187350031)) (q (w 0x10d42ef898f0d39 0x15ec1bb803d00f2 0x1b3413b873f08c2 0xca409680bf082e) (w 0x97c00f804104f6 0x233c311849b0176 0x4400b807304e6 0xb642f787130016)))) (q (q (q (w 0x9ec34540178dda 0x233c31180550822 0x17bc16c8713048e 0x2214012889080e7) (w 0x96192801700e6 0x233a009c0131321 0x90c5c08685082e 0x8042b68301015e)) (q (w 0x17bc0128009043e 0x7a012c6ed05b2 0x97c180866f06e6 0x180c2ff856d07da) (w 0x91c1e8821f0402 0x188c3108b81040e 0x1bb416c85ef0e26 0x2bc0024073802e))) (q (q (w 0x1ccc341807d00c2 0x17bc5a580251326 0x1603986ed05b2 0x87c627826f07e1) (w 0x1184337803d0bfe 0x1c4c43486cd09a6 0x5c37682d90bde 0x9bc1e74025800a)) (q (w 0x97c30180370ada 0x1bb416c85ef043a 0x197c4674079802e 0x2ee03985ef048e) (w 0x222c194876d1411 0x1400b80bb111a 0x19ba012c079004a 0x87c30185ff07da))))) (q (q (q (q (w 0x1437685ef004a 0x80420b400580f2 0x9ec467805507a2 0x17bc00282430d0a) (w 0x4c039801705b2 0x180c0f883ce800b 0x91c1e8821f004b 0x1bb42f786230c42)) (q (w 0x1c4c0028013002e 0x1be037888e80e7 0x963768025043e 0x87412f84e50c05) (w 0x197c3ae807d0d9a 0x233c02a827b0646 0xb642f78025048e 0x1400980170dda))) (q (q (w 0x92002c0730e26 0x1ce00985ef002e 0x2ee38984130e61 0xc042ff83730cdd) (w 0xf3c01b8c4f07da 0x223a01bc6ed0bde 0xdc301821f003a 0x64c1218079003e)) (q (w 0x1bb416c87130c4a 0x1405d8073002e 0x1d14337401d8bde 0xc0400784cd0d9a) (w 0x180c2ff856d07da 0x1c4c03c83d1043e 0x1cc00b86ed05b2 0x103420385ef0176)))) (q (q (q (w 0x2f5a00bc005003a 0x5c00682050386 0x2ec039801d080e 0x1637685ef000a) (w 0x2aa006c4cd16c9 0x16dc5ea4017896e 0x6bc51f401d82d6 0x1cfc232868a806f)) (q (w 0x26ac0a08a3c80e7 0x2ae0e8892080f3 0x2ee34080fd0029 0x95a05fc165147d) (w 0x308416280fd8b76 0x1ccc18241418026 0x293453a813f1a0a 0x504536878f0ef6))) (q (q (w 0x1c4c0018013017e 0x2fe002863f0dda 0x2fc09fcc251169 0x243a002c0050c7e) (w 0x95a05fc90d0002 0x1d3a0a0c6e50ebe 0x104c269808b0b0a 0x1f407581410c4e)) (q (w 0x17bc38989930646 0x1ccc3728247000a 0x6d400a408b8cce 0x91c5bc813e8283) (w 0x64e3c6823282d7 0x6be53687b314e5 0x70e366875d0645 0x5ae037814102d5)))))) (q (q (q (q (q (w 0x7a0f8c141027d 0x10410b809f813e 0x806389864305ba 0x159437580d3067e) (w 0x104c2058055000a 0x130408d4205848e 0x28b4537893d147a 0x28540c188ea840f)) (q (w 0x2034260884b1356 0x1b6c1c482f51612 0x8343948207113a 0xa2c0528a9507ae) (w 0x176c2fe85ff0262 0x2f6c00f87650cd6 0xb2c36282df062e 0x134c07f80410386))) (q (q (w 0x1544196863f1922 0x17bc38982050dbe 0x146400a8247000a 0x102c20980130282) (w 0x5ac0288055009a 0x345c66140a580de 0x158c19680d30302 0x104c00280a50ace)) (q (w 0x296037816b0816 0x7c207fc0e50ec5 0x29603780a5065e 0x2b92098c32f027d) (w 0x142c281310dca 0x1bc00a866b0656 0x4c45a9813e8263 0x17bc037832f002a)))) (q (q (q (w 0x4c3898041013e 0x27e0378055048e 0x4c65178001147d 0x91c02a871301fd) (w 0x27e037809f0c32 0xcbc009808b027d 0x27c18b806f00aa 0xcfa045c06f002a)) (q (w 0x22c05280050276 0x1bac06982008117 0x17fc10b889e813f 0x8040e1847b05be) (w 0x337432185ef0e26 0x294372813e814b 0x22c196809f09a6 0x91c009841300aa))) (q (q (w 0x1cfa045c06f002a 0x88204fc65f04f2 0x18fc11b40938126 0x3fe38681f8814b) (w 0x95a0a0c4190a25 0x24b4270416b8dca 0x36e01080da8307 0x242052c6090149)) (q (w 0x1b8406b40918dd6 0x65e2e4819681af 0x3220e1c5490479 0x14d402e40c98c6a) (w 0x19615e806480bb 0x164a065c6eb0195 0x18d402241f18a56 0x60e36d8182808b))))) (q (q (q (q (w 0x2742050c4f50141 0x6820fcc91d01b2 0x8060188225051a 0x81638b8001027d) (w 0x622112c01300f9 0x1b6417942378a56 0x15443f4423d859a 0x1c342dd8d4684bf)) (q (w 0x9ce3c28a1c84df 0x6a13bc003146d 0x16e440285df02c6 0x1d3436186670512) (w 0x151c05c81991a42 0x346c0c2419984ee 0x66613b85470332 0x2a540cd80bd1001))) (q (q (w 0x2f62a385bd0bba 0x6e0dc84190035 0x12cc3a386c3017a 0x2e436e847708f2) (w 0x61205ec45d0a8e 0x9dc2a385df0b76 0xa240cb81848337 0x151c05c819b017a)) (q (w 0x106205ec19904ee 0x177c0dc850d0966 0x61636186b908ba 0x2f452b878b14a9) (w 0x7b42af8ace817b 0x66e19a805a8333 0x170c13bc6b714ed 0x9ee2af81ed0bc6)))) (q (q (q (w 0x139c4a084c704c9 0x12dc23a8bd9015a 0xa0c2da827684cb 0x9f62af85e30926) (w 0x17b447a80591481 0x53c0fb85dd1282 0x257c132827d03e6 0xcbc4f486e10abe)) (q (w 0xcd44e8813d04c6 0x924361801a80b3 0x6e2dd85470276 0xab400f80e103a5) (w 0x1d843b281b7037a 0x140c2668739164e 0x65c38389990506 0x3862a385bb0bbe))) (q (q (w 0x16ec2a3813b0309 0x17c3618248829f 0x6a02fc5bb0a8e 0x101c359401b88ba) (w 0x117402f85bb0036 0x69c510401b829e 0x151c07085e280bf 0x9dc00dc01b0b76)) (q (w 0x53e09d8a5881c3 0x6de2608ac91509 0x1b6c0db84250291 0x247419989d103f2) (w 0x130454288750f9a 0xb520a4ca211462 0xe1c1c686ad06ca 0x203c5e8867714fe))))))) (q (q (q (q (q (q (w 0x28840a481171032 0x257c39185c30ab6 0x1b6c02584570c52 0x1354260852103f2) (w 0xcdc36f8a0b14ca 0x43419989d1059a 0x384520870104c6 0x1c0c4db832d13d2)) (q (w 0x23d2025c77b14ee 0x178c61881f500ce 0x6b440c859b0f96 0x97c4af838f1872) (w 0x29641fb81911282 0x27c451086470a56 0x12c518855101ae 0x27443bd8a770e06))) (q (q (w 0x1c04131810d0666 0xcb44f480e11482 0x1a025ca6f136e 0x1e1c7806b0a56) (w 0x25040fb8bd90f55 0x1642f085e900cf 0x157c0cd8c5b1462 0x257c1c78007123a)) (q (w 0x9dc2cd804b0b86 0x29bc111847e800f 0x130440183f316f2 0x21452c852b00d6) (w 0x1f245e287c51506 0x35c0618a3081af 0x179425b88f481af 0x52a0a4c1cb03c2)))) (q (q (q (w 0x14ac52c814901ae 0x2474086808500d6 0x35e19a80070096 0xfc40f8800900e9) (w 0x21a203ac03d07ae 0x18ec03a41ad8d06 0x18fc19c8a6f01ae 0x2140358a590bde)) (q (w 0xc0c025824f027a 0x1adc53b8703083a 0x1d636f84c109aa 0x29640228b131851) (w 0x157c0cd813b059a 0x12c28e8075123a 0x17c003c0070606 0x2904381832f13d2))) (q (q (w 0x157c2f4405f8036 0x19a02cc27b00b2 0x27a44af805903e6 0x66c025832f04f6) (w 0x28c202cc01b1482 0x16613b805900be 0x53a02fc77b14ed 0x29dc00d8a41010a)) (q (w 0x16448e804b0d6e 0x8e453b40678aa2 0x19c51080758ef6 0x1d4537406794de) (w 0x21b4409830a80eb 0x1c0708a4081af 0x19c51880751442 0x27a4194805a800f))))) (q (q (q (q (w 0x2a5c02e4067800e 0xf1a02ec4c1150a 0xd046268571090e 0x2b6c541884b09c2) (w 0x13043e387c50f92 0x322070c3f70c6a 0xf1a064c4c1169e 0xd042b5819b8b56)) (q (w 0x211456d8a831546 0x12b20dbc4c1108e 0xd140af87590ce6 0x226446b818b1546) (w 0x21c45ae87a915b6 0x130427c887510de 0xfdc37e86350db6 0x57c2d3819a82bf))) (q (q (w 0xfdc31a81b7189a 0xf6402e810b020a 0x57e06c86db0192 0x29dc69586c5009d) (w 0x7644a0815f009f 0x1a94430887d046e 0x53406483db14be 0x42c084895f01c2)) (q (w 0x296402e8101020a 0x93c2e98a0b14ca 0x12c035800713d2 0x3642a38a410a32) (w 0x28c436d8059123a 0x52414140c98aa2 0x257c2e18d2b0e72 0x27a402c891d03a2)))) (q (q (q (w 0x2b6c5db40e1800e 0x53462a87c7041a 0x29bc31d82bf01c2 0x2474025806b024a) (w 0x17bc31f86df00b2 0x204400b828281c3 0x14402a8623003a 0x8c6898cdf048e)) (q (w 0x18fc00389e90e12 0x1b6c06480e10bde 0x16448e806701b2 0x28c42a38a410982) (w 0x5e51085190aa2 0x25c01e802f07e1 0x257c00b845d0962 0x7640e888f51282))) (q (q (w 0x154402c891d03c2 0x3242f7863f0dbe 0x5e0e58a2100ce 0x7a40bb858102f5) (w 0x67c100806117a6 0xb2c4a0835b006a 0xbd40e682ef0442 0x330c10680310522)) (q (w 0x2b6c27083d70302 0x5c0a687c71602 0x93c36f80c90bde 0x1ac00389e90e12) (w 0x130428c804b1442 0x36417385471482 0x19c36d8059123a 0x27a200bc5511462)))))) (q (q (q (q (q (w 0x187200ec0070652 0x39406881d90446 0x97c69583af1282 0xafc094877b14ee) (w 0x2744025800713d2 0x2474510852b003a 0x30cc443402f80b2 0x1d9c52c819102f2)) (q (w 0x4ec4a087390e76 0x97c69585c3075e 0x5c5108059123a 0x2c02f800713d2) (w 0xbe00e89d1005e 0x1314116809d0451 0x202c09d8a5907ee 0x8445418bc51096))) (q (q (w 0x30c40f787c50f92 0xbc4af810903a2 0x24740358a0b0a56 0xafc510863b00b2) (w 0x274426a804b002e 0x6c02f401d803a 0x7600e8a410037 0x13a017c32903f1)) (q (w 0x12c127877b0276 0x13e00389e9002e 0x7ea028c4170045 0x29645808cdb041e) (w 0xca409d87c713a2 0x76462a861d029a 0x1ac5058a651282 0x17e29a82bf0c76)))) (q (q (q (w 0x2a0c09d8a8514b1 0x257c0848c310f8a 0x1ac017805f009e 0x1c4f480170096) (w 0x16448e8a210a6a 0x28c400d8a410982 0x1740a7402f803a 0xbc080832913a2)) (q (w 0x28c429a801b1482 0x16448e804b003a 0x1c4f480171442 0x29ca003c07514de) (w 0x293a00bc007040a 0x175200bc0171706 0x31cc22e801b8012 0x31ca00ec5ef0046))) (q (q (w 0x11c3b0402f882e 0x309419a8a728097 0x166261822e809f 0x17e33a82270c21) (w 0x24a02dc72500b5 0xf40df829108ee 0x2dc2030c1811986 0x21a44f640678c96)) (q (w 0x119412a4075803e 0x16c0ca89ce8127 0x16d42df8a3a80b7 0x1c2c39c8764812f) (w 0x3260018a14813b 0x28c2070c12704a1 0x19a072ca41002e 0x39c03741058e0e))))) (q (q (q (q (w 0x152c08240e781ea 0x16c5c68c8a81eb 0x49e0018a34820b 0x6042ff83eb0cdd) (w 0x88431f85ef0dbe 0x526172800c8253 0x277c2a8854702f9 0x27d20a7c13b16d2)) (q (w 0x19bc1f885ff043e 0x91420b845d007a 0x454311862104e2 0x1fac4f4415f8bde) (w 0x76c49e414f829e 0x1f1c5808adb1762 0x28b403580d9029a 0x15040f18041143a))) (q (q (w 0x26cc1ff8ba50a96 0xcb402d863f147a 0x4c3c7813b0a32 0x2e0c002832f0006) (w 0xd741354179829e 0x18fc2f7802a82f7 0x5f633789f48057 0x21a403e85050ec9)) (q (w 0x1b7c382804100ea 0x34720c5c63f0bde 0xc8402341958a96 0x117400480508337) (w 0x60401e82910442 0x17bc36f87051986 0x1bd452840518c7e 0x6f609d8547036f)))) (q (q (q (w 0x23b205cc5470171 0x14d431d80a9012a 0x289c50b84bb01b2 0x2e44d68a4b1222) (w 0x7c43f8b81055e 0x3c39a84cd13da 0xcbc00985ef0cce 0xe4018805b0dbe)) (q (w 0xa44110802d032a 0x18fc0c080051986 0x1b2204ac40d07e6 0x1f413086cb0a12) (w 0x6f43a9804100ea 0x18fc2f786df012a 0x330c0c082910026 0x1f60c5813a80eb))) (q (q (w 0x23b406c863b00c9 0x292c4888a27142e 0x66c28c8547135a 0x8c64184a10152) (w 0x18841218c1300fa 0xb40ca80750c4a 0xc414882210072 0x1c146618181041a)) (q (w 0x4c002805b0bde 0x532016c63f065e 0x211c3e68807077e 0x26b403580d9109e) (w 0x13741b480588073 0x1fbc56d880709c2 0x88c30e886d03b2 0x37c21683f30c4a))))))))) (q (q (q (q (q (q (q (q (w 0x364035863b0072 0x289c50b82bf0db6 0x27e44d68a4b1222 0x14642a3854b0a82) (w 0x4ec31f85ef0e0a 0xcbc043802d07ae 0x5e4002805b09e6 0xc64366402d829e)) (q (w 0x2c13a84d30e7e 0x117423283f102fa 0x15442ad8d1300a2 0x91c31080050dbe) (w 0x17bc382863f0c46 0xe6052813b0dea 0x344a003c007149d 0xc640bb40598936))) (q (q (w 0x9d4005807309a6 0x1174232817d0baa 0x1c1431280230486 0x1431f85ef0dbe) (w 0x5f2011c55b0aa2 0x197c13889f508f6 0x1b7c2ad80510046 0x6dc002863f0bde)) (q (w 0x1a011c13b0072 0x118404540398c92 0x16400880090baa 0x17bc64881250dbe) (w 0x1462ad85510c7e 0x175202cc5b50139 0x13040c14073801e 0x16c516837906d2)))) (q (q (q (w 0xf5c03ac20d0f0a 0x21a433587990bfe 0x146400986df0eca 0x1d42ff407d8aa2) (w 0x2c2bc83d708f6 0x1f43ad86cd09a6 0xc6418e805900e6 0x15442ad80510c4a)) (q (w 0x49464880410072 0x17bc36f87050046 0xb409d85190c7e 0x53c0028179000e) (w 0x1e441f842c8047 0x1ac69b87ef108e 0x10651e89ab0c76 0x8c028c7851479))) (q (q (w 0xcbc0bc8007005a 0x1cdc4a24023829e 0x2c0cf81a10e6a 0x24d468583f11a42) (w 0x1041ad836712ce 0x285451283d70066 0x2c0410982ee8067 0x7343f781cb126a)) (q (w 0xc401a825d18aa 0xcc0c08203041a 0x285406c806b0c76 0xafc2a8855b144a) (w 0x28f44d5890f146a 0x1464011832f0006 0x18fc2f7802d0276 0x53c0bc800500b6))))) (q (q (q (q (w 0x17a2002c14f065a 0x16f42544023896e 0xc63bc8208805b 0x1c5c50b854b15a9) (w 0x2882019ca4f0dba 0xccc02d40358192 0x1663718d2e8083 0x290c00087d1002d)) (q (w 0x6e00d883280e7 0x52203ac54d0275 0x11740f240798016 0x17bc32f868b18e6) (w 0x2e9c0b9807280fb 0x22e2d980d280e7 0x25603980c31465 0x25452880030061))) (q (q (w 0x71c519403194e2 0xc60188a4300e6 0x1b84263854109cd 0x2560018b8280e7) (w 0xc204ec33716dd 0xcdc1ff40a98efa 0x3244f889108193 0x191c3828337121a)) (q (w 0x37e3c2879a8193 0x37c0038337017d 0x247206fc0c909aa 0x32426a80bf013a) (w 0x247204ec33701be 0x38c36e80c98caa 0x1e1c3b989110062 0x334a06fc09d0c8e)))) (q (q (q (w 0x1b742e2800d06a2 0x228c3338ab0801b 0x1c14092889f001a 0x3ac2f7809d0c8e) (w 0x1cdc1718176813b 0x68c04e81a881c7 0x27619b80df123a 0x3240618173017d)) (q (w 0x1a2c08a40bf9222 0x3263c280068187 0x289c51a80010071 0x2fc09d854d0ab2) (w 0x18205fc0bf02ce 0x17bc36f8645066a 0xb92030c12507ca 0x19ac45d40df84ea))) (q (q (w 0x60401e802f066a 0x17bc31f81251986 0x1418187050dbe 0x494342807c805f) (w 0x18fc00283030e0a 0x1f626484ea807b 0x60205dc0df0175 0x20cc64840df854e)) (q (w 0x52600283030e0a 0x2ea0a7c787017d 0x52409483eb0022 0x394030802b005e) (w 0xc0c38283351616 0x1b7c0a7809d000a 0x2fc0ac863f0bde 0x54c12682028057)))))) (q (q (q (q (q (w 0x3940048733066a 0xac2b085590292 0x27436f85ef0c7e 0xce2015c075029e) (w 0x564399868304da 0x14181802b123a 0x53c0d180bf013a 0x28f2015c0bf0152)) (q (w 0x854062402f8f1e 0x232030c4b3095e 0x16402d400f801e 0x1d600a81c080b3) (w 0x2a4c36285f90601 0x6403a408d8ec2 0x8e0fa80228033 0x8c5f4816d0031))) (q (q (w 0x6c0af407583ea 0x41c5f7401b8bde 0x18fc2f780de813b 0x6b404f801c8153) (w 0x2a410e82f902ee 0x1b8c00d846109a6 0xccc4198011034a 0x14181863f0bde)) (q (w 0xbec3a640118e0a 0x4e200dcb530cce 0xa43a586850e6a 0x6c1f8818105f6) (w 0x20cc00480111696 0x17bc37180050606 0xccc31f8705034a 0xc44e8a2c8023)))) (q (q (q (w 0x1645138547144a 0x4c428805a8037 0x2e9c5258785000e 0x27200ec0590a8e) (w 0x20bc1c781d102ae 0x1ac00e85cb12aa 0xac0028519057e 0x1e14003854b142e)) (q (w 0x1642a38ba71496 0x16c1998a35135a 0x4600880a4803b 0x156c2a38a3d0ef6) (w 0x7602d8059003a 0x42014c7851365 0x1dcc27980590ab6 0x6c00e8001000e))) (q (q (w 0x4003864900b6 0xe2008c01b003a 0x150451a801b8006 0x4602c80110aa2) (w 0x2e0a007c015001d 0x4c0188683106e 0x4402d81590efa 0x28742a58a3c8023)) (q (w 0x3942a58a20802b 0x742aa8a20803b 0xc3c78014803b 0xd42ad8a34802b) (w 0xca01ac0030e82 0x182400a80350a8e 0x1e40a940158e82 0x95c33380968067))))) (q (q (q (q (w 0xd64bf86dd1562 0x1c1401a81550061 0xac09e85630006 0x330a02cc015083a) (w 0x1e631f85ef0286 0x1642a8802f1469 0x227c5d3402f8006 0x4c31f85ef01d6)) (q (w 0x6202cc02f0a8e 0x2ac406140338066 0xcc33389f504e2 0x14181870500b2) (w 0x107436e801105ce 0x17bc0178541002a 0x3400c40338c7e 0x27d408a86670d16))) (q (q (w 0xb9c00283030e0a 0x18fc2f786dd0022 0x56a02cc27904ea 0x34018868b02b2) (w 0x9e42f785470e0a 0x38a006c02f0066 0x330c10d83cf099e 0x3400c86670152)) (q (w 0x1b740198059047e 0x1382006c013005e 0x36436d8b5717d6 0x6041eb8ba5144e) (w 0x12fc267806f0436 0x4940188519000a 0xf411f8b790446 0x4f42a3861f0c42)))) (q (q (q (w 0x18fc2f787050056 0xb9c2a08015083a 0xce017800d0022 0x36408281e7025d) (w 0x72c3e581470296 0x4dc18881c51032 0x5dc28b83510202 0x1cdc0198bd301c6)) (q (w 0x128437d801f047e 0x88c155803d093e 0x2de431080310cd2 0x117430f812500f2) (w 0x17bc31f8013001a 0xb9c09e83030e0a 0xac0028011059a 0x5420e85190dba))) (q (q (w 0x4ec01785410a8e 0x2a1c050823a801b 0xb340ef8a7f1012 0x2dcc51a40158a42) (w 0x4ec00e854b0ab6 0x289a00fc41d001a 0x4ec2aa855b012a 0x17bc1b48014805f)) (q (w 0xac0028705005e 0x3409d801d0c8a 0x5600f8011083a 0xe200fc00d1705) (w 0xbe00f8173001a 0x34018c0511481 0x16d400c402f805e 0x8e01185e30926))))))) (q (q (q (q (q (q (w 0xce3c2878f000d 0x34537403d801a 0x203c5cf400d807a 0x27c451680d9022e) (w 0x18fc00f8a5d1496 0x1c0418180530e0a 0x14015802f021a 0x4400686d9007a)) (q (w 0x1600a803d143a 0x29c2006c1030ba1 0x4ac28840118ee6 0x16d40494015899e) (w 0x16a00fc0050e06 0x34c039402b866a 0x2a0424d8b42805f 0x141a01ec70d0b92))) (q (q (w 0xf94065405387de 0x3dc02d40598aae 0x259407e8ca280f3 0x26da049c6dd0e0e) (w 0x24e04980298052 0x24c4d580030051 0xa41de89b48053 0xa465e89ac8053)) (q (w 0x24e194805a8053 0x25623285c50241 0x28ca04ec6b11855 0x3c402d409f8ef6) (w 0x296376805a8143 0x16a054c0e900b5 0x1bbc02d40bb81f2 0x30e1738338817f)))) (q (q (q (w 0x16a062c2e70441 0xf1402d40af815e 0x34e214805a8197 0x16a06fcaad00b5) (w 0xb9c66540e39532 0x3ae173838881d3 0x11c205ac0b500b5 0xb9c01340f185ce)) (q (w 0x3de10c805a804f 0x2ca012c02500b5 0xb9c07d40b385ce 0x13e027805a81f3) (w 0x16202dc08d00b5 0x12bc0e4405985ce 0x14842608c84811b 0x14f4263811281f7))) (q (q (w 0x9436380c08207 0x1104224804d01c6 0x9e41c1402581ee 0x2dc6a38170809b) (w 0x1c34263811115f6 0x2de29e80ff0b76 0x2c5418686a918d5 0x600080168183)) (q (w 0x1b6c5808adb01e5 0x290c17b8034802f 0xc401aca3d0ef6 0x1e3c51a4031947e) (w 0xc651e803101c7 0xda079c00302c9 0x190420281611842 0xf9422184490c96))))) (q (q (q (q (w 0x1b0c263853f00f6 0x3de00985570d7a 0x32c0598667027d 0x112432580f7001e) (w 0x155c1f286eb00fe 0x4c03d84c90d8e 0x192c0d7400f8a7e 0x1324007806100b2)) (q (w 0x19ba02cc0130a7e 0x28c56f821708ee 0x3c36383e50dd6 0x1840c9405980b2) (w 0x3c29f84c90026 0x17c463400f80b2 0xbcc10782110d52 0xc018405985de))) (q (q (w 0x3c263805f81e6 0x15a007c0910196 0x2a4037405580aa 0x63202bcc7b01be) (w 0xf40174061844e 0x1ee3818256807b 0x58a03fc0d90311 0x1b0c28685df030a)) (q (w 0x28e3b980008123 0x1ea054c5451879 0x2c0b7407b8dba 0x2ce33380188017) (w 0x1ae42dc820b0121 0x2c0a040cb8d86 0x3a43a540098012 0x1b22005c73303d6)))) (q (q (q (w 0x37e09a82410756 0x84402c89f707f5 0x1a8435482cf05a2 0x16631a82f305de) (w 0x16ec18f8a931549 0x11c63c40e98a8e 0x142a380e9063e 0x276c10289dc808f)) (q (w 0x35403181b281d3 0x28f401a80e280c7 0x3561158b88806b 0x1534002811f1001) (w 0x3ce326802881c7 0x3de0ec81cf11f5 0x2ae07b80ab11f1 0x27f44aa81d11221))) (q (q (w 0x17142e4801881ef 0x416001803481ff 0x204bc5bb012d 0x1414040fb81f6) (w 0x25638680948227 0x17208ac0050d65 0x7d4011405d8a56 0x1fe29a807e8047)) (q (w 0x13205ac0930169 0x1ae4048404d84e2 0x45e19b80288123 0xa208fc6510051) (w 0x1040144121865a 0x10612780c48053 0x30a062c24f0ca5 0x2fc02d40c3849e)))))) (q (q (q (q (q (w 0x17f4148804080b7 0x1e1452741258c06 0x2a0424d8c490253 0x6d4003412b8b92) (w 0x4ac524812f8f0a 0x4ae5258005012a 0x172c091804b0229 0x1dc476404b8e06)) (q (w 0x1d8403780690942 0x17240cb840f04b6 0x4bc40b8a49178a 0xac02589550542) (w 0x1bfc08b82bf0456 0x292c316832f13be 0x38c04a812b0d86 0x29143818519142e))) (q (q (w 0x12e4708a4d000a 0x12c03bc1ab1499 0x19a025c8e10a32 0x238452687030a32) (w 0x2c2c6548ab08247 0x1b842638649000e 0x48c50b8535144e 0x293428c804b1222)) (q (w 0x1dc50b404b91c2 0x1464488852b00ef 0x4ae470804b146a 0x1c585810f1561) (w 0x10c513864901da 0x4ac091804b146a 0x12e28c88e1149a 0x28d2087cbdd0469)))) (q (q (q (w 0x43c381870d01b6 0x29c67b40db883a 0x285a053c4c701c2 0x31206dc0db001e) (w 0x29c38b80db001e 0x3c01040a78a32 0xf2010c0a7146a 0x20c082803d898e)) (q (w 0x845268649000e 0x8d2010c51901b6 0x172c03640a7800a 0xa841c28955154e) (w 0xbac4048a87050a 0xcbc4ef86ff0456 0x14640d58043146a 0x84513804b126e))) (q (q (w 0x293438180a7148a 0x2384526802b11c2 0x3312010c235022e 0x1246624043995e) (w 0x9c27540498812 0x92c54085cb0012 0x1b84263870d198a 0x3e420c4009800a)) (q (w 0x962036c45d09d6 0x1b452480a78b92 0x25437084c71306 0x1b3c456406d800a) (w 0x33140048135025a 0x316263870d00da 0x8ac08381451919 0x36c04989de81b7))))) (q (q (q (q (w 0x172c2758955018e 0x291437084c70226 0x29c0028a1700d6 0x24dc0ec8983018a) (w 0x48400440a79222 0x2934053802900da 0x12c28c8a170a76 0x2621580211222)) (q (w 0x14ac28c81ab142d 0x2451a852d149a 0x1da004c0211222 0x2451385370a6a) (w 0x2e9c28c80211222 0x8636381248013 0x10a025c70900cd 0x49c1194043898e))) (q (q (w 0x6e00d8a4d09e6 0x192c1f280210101 0x4c0b540218dc2 0x59438685bb00cf) (w 0xe61082c50006 0x1c342dd826f0581 0xe0018c2480db 0x1de52c808513d1)) (q (w 0x3bc3b3849b00d9 0x1b62dd84c70a7a 0x143200dc01b1469 0x1d9c36181b91926) (w 0x25a053c70d0eca 0x25e399816b04ce 0x31625b84b10031 0x231a063c78713bd)))) (q (q (q (w 0x1c3407e40cf819e 0x14e375805281b7 0x13aa05bc013016d 0x2fc26385430142) (w 0x1ccc13380fe8143 0x3c205fc01300f6 0x20bc07f800b0cda 0x1c1c0028ab100f6)) (q (w 0x2e9c005c0130dba 0x3e4215804281c3 0xdf40204027804e 0x10e05f8a708083) (w 0x283a077c0bf123d 0x10c53740f1817e 0x6743c3877d0f1e 0x15dc36780268087))) (q (q (w 0x1c1c00284c70a82 0x2f605e8a44804f 0x30c01784990d29 0x39c2a087690106) (w 0x20e00982590aee 0x28b45138097013d 0x4c38384f30106 0x1dec68d8a328107)) (q (w 0x75c5168a2703e6 0x2b2a041c0830a9a 0x1504383809781e6 0x289c2a38096813f) (w 0x10c0418707013e 0x22e2dc808a8107 0x4c03982590c92 0x24408a409f800e)))))))) (q (q (q (q (q (q (w 0x16ec2ef808d032e 0x1dcc519801f803e 0x1404f8a270a8e 0x20e0218083000e) (w 0x27e0ad80bf14a1 0x27a073c6ff08ad 0x32c059409f8086 0x33c1ad8d210e9a)) (q (w 0x5ec40587fb045a 0x83c1088b01178a 0x1fc03287c70f92 0x76c50e82950a6a) (w 0x18a405c86db0152 0x280c60787071596 0x4c2a3807511e2 0x21c14e89190167))) (q (q (w 0x32e27980c30606 0x2c0446340cf8ef6 0xd6c1078211045a 0xa54032861d0f8e) (w 0x76c29a807f0e9a 0x6447b8ac30cce 0x2e436d85b90b76 0x3643838acb0c52)) (q (w 0x4c2a3802d019a 0x2c541ad805881f3 0x1f143a5820f1602 0x1fc04880650f8e) (w 0x23dc561808d0a6a 0x36407c807b0bbe 0x1b6c00280f101de 0x2b2c31480b90dba)))) (q (q (q (w 0x151c03a8c0f0e0e 0x30c18180870196 0x33c02cc01309e6 0xd5c020809c80cb) (w 0x224333826708ea 0x7cc2f081c30032 0x151c01680b900ca 0x1bfc29a84568083)) (q (w 0x24644ad89e5143a 0x2b2c02080f280cb 0x10c05e809f0a8e 0x1d60418707000a) (w 0xe203fc773000d 0x7a01cc04300ea 0x1f4400fc547000a 0xe40218075000e))) (q (q (w 0x9c00580988073 0x7c0c74075800e 0x9e0138075144e 0x24dc2cb80e1000d) (w 0x15406f811880eb 0x23436186cb0376 0x4cc2ef85110a1e 0x151c38380050b7a)) (q (w 0x15600980b90dba 0x1aa469286570c21 0x2c0458a8cdb02f6 0x83c10887c70f8a) (w 0x14d403581cd029a 0x2a450e40838dee 0x24f42c485950106 0x1452a8a031232))))) (q (q (q (q (w 0x151c565862901d6 0x13cc18180870e0e 0x1dec06180550156 0x53411680dc8107) (w 0x14d4035861d039a 0x22615f83670db6 0x29c452d8a0f1586 0x2ac0418943123e)) (q (w 0x30c181808700aa 0x13cc003800b1596 0x151c0758707000a 0x165c3e0400b80ea) (w 0x1d400f800b00ab 0x1c1c04b80068017 0x15400580750a8e 0x10c0138075003e))) (q (q (w 0x56c528400b8072 0x96403983eb01fe 0xba013c013144e 0xfc017c1c30172) (w 0x9640458072807f 0x9c01f807e80ab 0xfc02a8a32807f 0x9e0098027003e)) (q (w 0xfe175839102d1 0x7c197815d1816 0x1ce002817f00ea 0xa843618ca512c1) (w 0x20243338a870e8e 0x27ac37f822b05d6 0x2e419781c30032 0x296c2cb80070dba)))) (q (q (q (w 0x1c1c00280731286 0x9c08b8075003e 0x2e02180390016 0x16ec60240199632) (w 0x4c386816a804f 0x9c00c8a75027e 0x2e0058043149a 0x662d985b90205)) (q (w 0x21a2013c01300a9 0x4c05740398026 0x15600980b08087 0x94a039c0130169) (w 0x4c01240758026 0x1ee009807a804b 0x1dec53a801301b5 0x4fc53686e50076))) (q (q (w 0xee05b8c048027 0x1fe0098547174d 0x1ea041c35b105d 0xc0c032808b8b96) (w 0x2792032c00514aa 0x23c032808d8242 0x1fc00985410f1e 0x22c4aa40659706)) (q (w 0x289c09089df01ce 0x244428c8005148a 0x292c09485470a82 0x1fc009854700ca) (w 0x1f1c041801680cb 0x20e06c806b029a 0xffc045c08f03c6 0x61c5c185410a32)))))) (q (q (q (q (w 0x2a7c3348054811f 0x20c07b87890b96 0x4a402ac6df0e0e 0x244450b8a271496) (w 0x151c03f8065011e 0x4c00585190a82 0x1fe0798b7080cb 0x19400980838e0e)) (q (w 0x25401e808a811f 0x22e29c8005174a 0x2e0a048c0950079 0x2c04783ff0116) (w 0x22e0c380650026 0x1d204bc0c90025 0x2bec04cc1110032 0x2760db84c7174e))) (q (q (w 0x19404e80270025 0x30a013c0130116 0x764044409d8606 0x22402c89428113) (w 0x296c5078a3301b2 0x27404380050ef6 0x2e3a02cc4f30026 0x3641b381d9002e)) (q (w 0x224059893c8113 0x295451680d90a6a 0x13cc04e808700b2 0x9c5d3806b000a) (w 0x9e009800b011e 0x22c01387d1000d 0x9e08e81a90026 0x25401e8055144d)))) (q (q (q (w 0x2648880050012 0x9c00480971495 0x22c0058065011e 0x11c06140098026) (w 0x2e00285bb014e 0x9c0058009142d 0x4c032808b011e 0x2408b80128013)) (q (w 0x9e0f68d0c8017 0x2c0417580411285 0x9c4b082a1102a 0x8ac00980090a9a) (w 0xbc51986ff0016 0x19943bd8a7714b6 0x4c0028ba70f0a 0x10449e40278012))) (q (w 0x29bc0178a2d007e 0x1452a800b0fa2 0x237c009800914e2 0x4c0048027174e) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8322211925),(1,121),(2,2040039),(3,138555176222816),(4,1144032516274847797),(6,9408965512754081022151),(7,14295834777),(8,17046675568),(9,16644759672),(10,9076798002144061153427),(11,126033911292098154500366356),(12,123710025162965),(13,15034138720),(14,1135044009858662472),(15,140204444491991),(16,9187437925937764016169),(17,1148541614534402193),(18,70125667490469417988948020),(20,16710533160),(21,16711360564),(22,1013428677843869853),(24,14362280022),(25,16913473649),(26,139104932773974),(27,16644751480),(28,140204578291884),(29,9335169517714109276280),(31,38387195184879868917915677),(33,139100905914420),(34,255042247670882120309248696342),(36,74356907868130568133746823),(37,136903694819511),(38,138551150108828),(39,138548733771828),(40,14362320982),(41,972895731307413637),(43,968391031362994228),(45,42374132427736578579893967428821090356),(46,255041945365640239257001074710),(47,2072790),(48,3434472669206327475009080086338762692630839302),(49,217895582757060687011158106117),(51,140204713099486),(54,631423777459965941927145701566),(55,9798992004),(56,126457259827241),(57,9408979025201693409332),(58,9187478466036428349572),(59,623991299749632836744430034969),(60,1013428127953821748),(61,140204713124062),(62,1098998720098902164),(63,136905708208168),(64,1121513419298119876),(65,136903694934056),(66,3800421132487614603289),(70,136896714293288),(72,631425893781149060877191389384),(73,16711606324),(76,9335174021313736646805),(77,16644735060),(80,118211795427380),(81,8523538517),(82,2007092),(84,1139547610023649481),(86,1013427027301343385),(93,117107988668468),(95,140204713124055),(96,68627683121558699099494753616242483238),(97,100065759109161),(98,123709689569425),(99,123157517148214),(100,138555176132704),(102,86871082541081),(105,1139528917520162868),(106,17282053251294710593962296291568721928),(107,2292093043198753985496359578574870),(113,1121514518138265747),(114,138552828133500),(116,963886880704634934),(122,16711868617),(125,1531271707766267929),(130,16980582614),(137,9187478466036428816584),(139,16711360552),(141,37782178872765186451062813),(143,136904835670056),(144,16711606312),(148,138553498411104),(152,1139547059529613432),(159,2064632),(168,8302016736649616597152),(186,136347764326487),(200,31133049917337438513209366),(204,1148554809277931673),(206,2031713),(211,136905708282057),(213,140204444418249),(216,9298258019017209553092),(233,105015575683230),(234,1148554809278275744),(238,2109588500407897883215809248149512),(239,26297272838395678129823769),(254,1139534415213011092),(255,11400619292548458135574),(258,8120885333),(259,623986465153303151583282241586),(274,140200551833772),(276,6653432566578523140752670048976900),(280,702645112270397461),(282,16644833376),(286,11363757332347545362452),(293,1121518367436087494),(303,9408960997608440193181),(308,77077507502606249610174614),(313,13422796872),(467,9371648634557662142485),(499,972894630990553221),(511,10201341976),(596,1013431976445862045),(640,232759326963731751916120752136),(647,999917878962077846),(663,123709554417745),(781,38386641647440321484890120),(782,2292130184724220264900957787332628),(804,15033409632),(810,10201571352),(830,3210116305033915244569),(932,1139548161054310573),(980,3547445),(981,3209981195945246973981),(1000,2080893),(1007,1121515609998917656),(1013,12214837302),(1061,3481929),(1135,136899466231862),(1327,15089828501747556081668),(1347,3383607),(1348,217896187293743957622208512008),(1377,1144051210187161672),(1396,1148557007630352543),(1422,9408852906269245431961),(1431,1121518367436087431),(1473,2064481),(1491,2080992),(1528,963880278937100359),(1535,819742001116930071),(1543,9664077865),(1563,26598397344524330000916488),(1598,1148554810553598168),(1666,1148557008301646014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608870 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xca005cb83000d 0x2fc5c14027817e 0x2400f80271496 0x2600980f50026) (w 0xda009c175147d 0x18430940278012 0x21ac35488970f52 0x165c07d811b002e)) (q (w 0x130406c86db06de 0xfdc06a40178002 0x16d4062402f8c6a 0x412019c5e30bd2) (w 0x64201bc0270012 0xdc5c1403d821a 0xdc004801a806f 0xde10880628037))) (q (q (w 0x174c0048105000d 0x106013801b000f 0x9a023c121004d 0x1c0c03f4007800e) (w 0x1663c2804080ab 0x28f450e803d13c9 0x14004805914aa 0x1e14003403d804e)) (q (w 0x20e4425822880c3 0x5c0a68a5f0f92 0x484038806b006e 0x1bf40c8852b0216) (w 0x297451e8a1d17e2 0xf40308a551406 0x1400480d103b2 0x5e1b3801b004e)))) (q (q (q (w 0xce2a881f70065 0xde516851d040d 0x303c3d5819912b5 0xdc08b87d10066) (w 0x1d040138a1d059a 0xc402c8919000e 0x237c00d8009002e 0x9c00b80591232)) (q (w 0x8f408681fe800f 0x1f4200bc2cd0456 0x2462019c6e118fa 0x28b433e8037822e) (w 0x16451e89e50066 0x10400d855b0012 0x11c0038027023e 0x1c00780c28067))) (q (q (w 0x6ac538400f8066 0x29544f28a2d007e 0x156c002800f0f0a 0x10400d8027000e) (w 0x1c2ad804b0066 0x24f2003c01b004e 0x2902003c00700b2 0xf9c010400f806a)) (q (w 0x154403e81508043 0x3b40f980ad0dc2 0x1dcc02a8a708067 0x9c00d80590aa2) (w 0x14bc28040358082 0x256c066810903ba 0x14ac2a8825f0046 0x246201ec06b0022))))) (q (q (q (q (w 0xd4038803d0066 0x6c0208bf1143a 0x9c0028a55000e 0xce0048059147a) (w 0x1b8408f8c7d0021 0x16401980210aa2 0x1c013801b0aa2 0x170c13440118082)) (q (w 0xce3b980408043 0x29545f881df0119 0x445168369000a 0x1640208009147a) (w 0x29c438181a7004e 0x6c01380590066 0x256c0f48020806b 0x287402e81010212))) (q (q (w 0xd400b89e5034e 0xda40198a710e06 0x6c020800701b2 0x295437e8011145a) (w 0x16451e8027000a 0x128c58e40178012 0xb34022802f17fe 0x1474034832f13ca)) (q (w 0x8c50e88f1181e 0xdc0198a7103aa 0x5c48c855f03e6 0x16452a8a3d145a) (w 0x2400380110036 0x285a003c027000a 0xc00340098f0e 0x34a008c02b000f)))) (q (q (q (w 0x5e003804f000e 0x1c00b805f009d 0x192c0248444802f 0x15041f280570812) (w 0x29ca00dc0070e0e 0x20a005c0030016 0x2ec02940218a82 0x6c00280908047)) (q (w 0xbe04c81fc804f 0xc0ce803b1499 0xbc5d340338016 0x2c0198541004e) (w 0x2c00180128017 0x9e00380288027 0x1b1c040402f8026 0xf9432580250362))) (q (q (w 0x294510801d004b 0x1da00ec0070026 0x2c007801d0126 0x4c0028017123a) (w 0x1ca00bc007005e 0x41400b401d8752 0x1dcc005c00b0026 0x5e54380c08027)) (q (w 0x29b2011c0070045 0x1e14005402f8006 0xac48f4033805e 0x1c0504035800e) (w 0xdc1ff8910806f 0x1bc0718654806f 0x6c01b8019165e 0x13543ef80310046)))))) (q (q (q (q (q (w 0xc601987170016 0x256c2e5807509d5 0x1e3c29c8a71186e 0x8ac2a084c703c6) (w 0x26004864900d6 0x31a01bc78514a9 0x2600280370012 0x74c02d804d0071)) (q (w 0x1f440368723001a 0x1e438385410e82 0x44c125849b000a 0x1d40378015000e) (w 0x4c0048019165e 0x1c1c00d80210046 0xcc00580a50a82 0x1440054009800e))) (q (q (w 0xca004c0310012 0xca006c0070052 0x2c32a80070056 0x1d0405280248027) (w 0x9cc00380330016 0x2400980850016 0x15541394015801a 0xcc0058085002a)) (q (w 0xdc0048013001a 0x1fac01980050016 0x1c01980930016 0x1c01589188013) (w 0x3d4007400b833a 0x1e1c0048a2d0002 0x2ba42e5801c801b 0x30dc4ad877d14e2)))) (q (q (q (w 0x78c013806b0456 0x2874298800514aa 0x40078a6f001a 0x1e1c0038009145a) (w 0x1e3c0ce800b13ca 0x36000800e8017 0x10a007c0070149 0x1c0494013800e)) (q (w 0xc0088a6c800f 0x1bfc00b40159232 0x1401740178456 0x2c525401994aa) (w 0xc07a8a6c8037 0x1c1c2a3807e803b 0x8600d800314da 0x1f1428783f3002d))) (q (q (w 0x764544814d0202 0x8ac09e893d0462 0xc53685470952 0x1ac30d895b0b7a) (w 0x14d4010822b00e2 0x6c304801d143a 0xe4400a8009145a 0x7c53640178032)) (q (w 0x6c00b800314e2 0x240518a2c802f 0x69c0428a1c8033 0x645388703004e) (w 0x814536800514aa 0x6c5168017147a 0x564f28009002a 0x3409840178ef6))))) (q (q (q (q (w 0x1e1400a400d81ca 0x29d4033813e8033 0x29d438685bb002e 0x2c11a8003147e) (w 0x64000401b802e 0x600d80090136 0x440004019804e 0x35c07a8a168023)) (q (w 0x8ac00a82bf071e 0x640008005148a 0x2c0088911020e 0x5403d81288023) (w 0x444aa85cb0002 0x46005801714a2 0x7c00080170069 0x1c8a00dc0010022))) (q (q (w 0xe3c08380d71586 0x1452d822b001e 0xb44b0401d857e 0x1c1c2a3801b003a) (w 0x5c00a80190002 0x2a4064401d8022 0x4400a80010016 0x288c29a861c8043)) (q (w 0xe9c4a181d90042 0x296c11582bf003a 0x5c00a80091466 0x4f40008019000a) (w 0x7c00840058036 0x322002c0050002 0x140058011820a 0x279a000c0150002)))) (q (q (q (w 0x5c4f58003003e 0x16000800b13be 0x3a44f380110029 0x2400080050016) (w 0x16001800c8003 0x8d2005c77b005d 0x4c3a4400d833a 0x3468283ad044a)) (q (w 0xc5398a750e66 0x1e14000800f0016 0xe0008007005e 0x12000c0070001) (w 0x24017809b0f0a 0x10006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h32 h64 h92 h96 h110 h114 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have good : Claims4 f s2608870 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4092,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1788,(R u114 Z2590 114)⟩,⟨⟨Z191,Z3753,Z191,Z191⟩,(R u21 Z1077 21),(R Z1957 u110 110),Z2849⟩,⟨⟨Z512,Z3922,Z512,Z512⟩,Z1339,Z2195,(R u57 Z3015 57)⟩,⟨⟨Z678,Z3999,Z678,Z678⟩,(R Z1548 u96 96),(R u101 Z2322 101),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,Z4112,Z930,Z930⟩,Z1822,Z2641⟩,⟨⟨Z379,Z3822,Z379,Z379⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨⟨Z543,Z3940,Z543,Z543⟩,(R u92 Z1375 92),Z2227,(R u92 Z3098 92)⟩,⟨⟨(R Z723 u110 110),Z4018,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1572,Z2388,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z4131,Z979,Z979⟩,Z1865,(R u114 Z2676 114)⟩,⟨⟨(R u65 Z449 65),Z3863,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z567,Z3959,Z567,Z567⟩,Z1447,Z2252,Z3158⟩,⟨⟨Z772,Z4038,Z772,Z772⟩,(R u64 (R u32 Z1626 32) 64),Z2417,Z3424⟩⟩,⟨⟨⟨Z151,Z3696,Z151,Z151⟩,⟨(R u92 Z1020 92),Z4156,(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z480,Z3900,Z480,Z480⟩,(R u121 Z1277 121),Z2141,(R u121 Z2975 121)⟩,⟨⟨(R Z642 u5 5),Z3980,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1506,Z2269,(R Z3258 u128 128)⟩,⟨⟨(R u32 Z794 32),Z4058,(R u32 Z794 32),(R u32 Z794 32)⟩,(R Z1737 u50 50),(R Z2483 u110 110),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4098,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1800,Z2594⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,Z1102,(R u37 Z1969 37),(R Z2855 u120 120)⟩,⟨⟨Z519,Z3927,Z519,Z519⟩,Z1358,Z2211,(R u121 Z3029 121)⟩,⟨⟨Z689,Z4006,Z689,Z689⟩,(R u32 Z1556 32),Z2336,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z944,Z4117,Z944,Z944⟩,Z1840,Z2647⟩,⟨⟨Z402,Z3828,Z402,Z402⟩,(R u85 Z1167 85),Z2028,(R u57 Z2927 57)⟩,⟨⟨Z550,Z3944,Z550,Z550⟩,(R u92 Z1424 92),Z2231,(R u57 Z3111 57)⟩,⟨⟨Z734,Z4023,Z734,Z734⟩,Z1595,Z2395,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,Z4136,Z983,Z983⟩,Z1870,Z2683⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,(R (R Z1232 u96 96) u120 120),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨⟨(R Z589 u28 28),Z3963,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1470,Z2256,(R Z3206 u128 128)⟩,⟨⟨Z776,Z4043,Z776,Z776⟩,(R u37 (R u1 Z1672 1) 37),Z2425,Z3436⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨(R u21 Z1048 21),Z4160,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u101 (R Z1904 u69 69) 101),(R u114 Z2797 114)⟩,⟨⟨Z495,Z3907,Z495,Z495⟩,Z1294,(R Z2165 u110 110),(R u121 Z2979 121)⟩,⟨⟨Z647,Z3984,Z647,Z647⟩,(R u32 Z1513 32),Z2276,(R Z3262 u128 128)⟩,⟨⟨Z807,Z4063,Z807,Z807⟩,(R u114 Z1754 114),(R (R Z2487 u110 110) u128 128),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z4102,Z897,Z897⟩,Z1810,Z2616⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u64 Z2877 64)⟩,⟨⟨Z528,Z3931,Z528,Z528⟩,(R Z1365 u28 28),Z2219,(R u121 Z3039 121)⟩,⟨⟨Z698,(R Z4010 u120 120),Z698,Z698⟩,(R u32 Z1560 32),Z2345,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z959,Z4122,Z959,Z959⟩,Z1844,Z2655⟩,⟨⟨(R u1 Z414 1),Z3835,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1187 32),Z2046,(R u121 Z2931 121)⟩,⟨⟨Z556,Z3949,Z556,Z556⟩,(R u92 Z1434 92),Z2236,Z3129⟩,⟨⟨Z747,Z4028,Z747,Z747⟩,Z1599,Z2406,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z4140,Z990,Z990⟩,(R u37 Z1876 37),Z2693⟩,⟨⟨Z471,Z3874,Z471,Z471⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u57 Z2947 57)⟩,⟨⟨(R u92 Z599 92),Z3969,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u85 Z1484 85),Z2261,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u32 Z783 32),Z4048,(R u32 Z783 32),(R u32 Z783 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2434,Z3449⟩⟩,⟨⟨⟨Z173,Z3721,Z173,Z173⟩,⟨(R u85 Z1060 85),(R Z4164 u120 120),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1911 37),Z2806⟩,⟨⟨Z501,(R Z3914 u120 120),Z501,Z501⟩,(R Z1310 u28 28),(R Z2169 u110 110),Z2999⟩,⟨⟨Z660,Z3991,Z660,Z660⟩,Z1532,(R u37 Z2287 37),(R u64 Z3267 64)⟩,⟨⟨Z814,Z4081,Z814,Z814⟩,Z1760,(R u114 Z2568 114),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z924 114),Z4107,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1814,Z2626⟩,⟨⟨Z346,Z3789,Z346,Z346⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z533,(R Z3936 u120 120),Z533,Z533⟩,(R u92 Z1369 92),Z2223,(R Z3076 u28 28)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,Z1565,Z2353,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,Z4127,Z968,Z968⟩,Z1850,Z2665⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z561,Z3954,Z561,Z561⟩,(R (R u92 Z1441 92) u96 96),Z2241,(R u121 Z3143 121)⟩,⟨⟨Z753,Z4033,Z753,Z753⟩,(R u64 (R u32 Z1615 32) 64),Z2413,Z3399⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨(R Z1013 u28 28),Z4152,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z475,Z3896,Z475,Z475⟩,(R u121 Z1265 121),Z2135,(R u57 Z2953 57)⟩,⟨⟨(R u92 Z611 92),Z3975,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1496,Z2265,Z3237⟩,⟨⟨(R u32 Z789 32),Z4053,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1723,Z2457,Z3467⟩⟩,⟨⟨⟨Z181,Z3745,Z181,Z181⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2824⟩,⟨⟨Z505,Z3918,Z505,Z505⟩,(R u92 Z1316 92),Z2191,(R u57 Z3011 57)⟩,⟨⟨(R Z669 u69 69),Z3995,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1544,(R u101 Z2313 101),(R u64 Z3272 64)⟩,⟨⟨(R Z824 u96 96),Z4085,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1774,(R u114 Z2583 114),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4095 u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1797,(R u114 Z2591 114)⟩,⟨⟨(R Z270 u5 5),Z3754,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),Z1958,Z2850⟩,⟨⟨Z513,Z3923,Z513,Z513⟩,Z1341,Z2196,(R u121 Z3026 121)⟩,⟨⟨Z681,Z4000,Z681,Z681⟩,(R Z1550 u96 96),(R Z2325 u110 110),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z4113,Z936,Z936⟩,Z1828,Z2642⟩,⟨⟨Z399,Z3823,Z399,Z399⟩,(R u85 Z1157 85),Z2011,(R u57 Z2923 57)⟩,⟨⟨Z545,Z3941,Z545,Z545⟩,Z1393,Z2228,(R Z3099 u128 128)⟩,⟨⟨Z724,Z4020,Z724,Z724⟩,Z1579,Z2389,Z3331⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z980,Z4132,Z980,Z980⟩,Z1866,(R u114 Z2677 114)⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z576,Z3960,Z576,Z576⟩,(R u21 Z1456 21),Z2253,Z3183⟩,⟨⟨Z773,Z4039,Z773,Z773⟩,(R u32 (R Z1627 u28 28) 32),Z2418,Z3427⟩⟩,⟨⟨⟨Z155,Z3707,Z155,Z155⟩,⟨Z1038,Z4157,Z1038,Z1038⟩,(R u101 Z1894 101),Z2753⟩,⟨⟨Z489,Z3901,Z489,Z489⟩,(R u121 Z1280 121),Z2143,(R u121 Z2976 121)⟩,⟨⟨(R Z643 u5 5),Z3981,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1510,Z2271,(R Z3259 u128 128)⟩,⟨⟨(R u32 Z796 32),Z4059,(R u32 Z796 32),(R u32 Z796 32)⟩,(R u114 Z1750 114),(R (R Z2484 u110 110) u128 128),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4099,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1801,Z2604⟩,⟨⟨(R Z296 u69 69),Z3763,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R Z2856 u120 120)⟩,⟨⟨Z521,Z3928,Z521,Z521⟩,(R Z1362 u28 28),Z2214,(R u121 Z3036 121)⟩,⟨⟨Z690,Z4007,Z690,Z690⟩,(R u32 Z1557 32),Z2340,(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,Z4119,Z945,Z945⟩,Z1841,Z2652⟩,⟨⟨Z404,Z3829,Z404,Z404⟩,(R u85 Z1168 85),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z551,Z3945,Z551,Z551⟩,(R u92 Z1428 92),Z2232,(R u57 Z3112 57)⟩,⟨⟨Z736,Z4024,Z736,Z736⟩,Z1596,Z2399,Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z985,(R Z4137 u120 120),Z985,Z985⟩,(R u37 Z1873 37),(R u114 Z2687 114)⟩,⟨⟨Z463,Z3870,Z463,Z463⟩,Z1235,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨⟨(R Z590 u28 28),Z3964,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u85 Z1475 85),Z2257,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z777,Z4044,Z777,Z777⟩,(R u37 (R u1 Z1677 1) 37),Z2427,Z3437⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,⟨(R u21 Z1050 21),Z4161,(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u37 Z1906 37),(R u114 Z2798 114)⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,Z1296,(R Z2166 u110 110),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z648,Z3985,Z648,Z648⟩,(R u32 Z1514 32),(R u37 Z2278 37),Z3263⟩,⟨⟨Z808,Z4064,Z808,Z808⟩,(R u114 Z1755 114),Z2488,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u50 50),Z4103,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1811,Z2618⟩,⟨⟨Z332,Z3774,Z332,Z332⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z2882⟩,⟨⟨Z530,Z3933,Z530,Z530⟩,(R Z1366 u28 28),Z2220,(R u121 Z3040 121)⟩,⟨⟨Z700,Z4011,Z700,Z700⟩,(R u32 Z1561 32),Z2346,Z3318⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z4123,Z960,Z960⟩,Z1845,Z2656⟩,⟨⟨(R u1 Z420 1),Z3840,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1188,Z2048,(R u121 Z2932 121)⟩,⟨⟨Z557,Z3950,Z557,Z557⟩,(R u92 Z1435 92),Z2237,(R u121 Z3132 121)⟩,⟨⟨Z748,(R Z4030 u120 120),Z748,Z748⟩,(R Z1600 u96 96),Z2409,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,Z4148,Z992,Z992⟩,(R u37 Z1878 37),(R Z2698 u120 120)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u57 Z1248 57),Z2112,(R u57 Z2949 57)⟩,⟨⟨(R u92 Z601 92),Z3970,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u85 Z1487 85),Z2262,Z3211⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,(R u101 (R u65 Z1703 65) 101),Z2435,Z3456⟩⟩,⟨⟨⟨Z174,Z3722,Z174,Z174⟩,⟨(R u85 Z1061 85),Z4165,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1912 37),Z2811⟩,⟨⟨Z502,Z3915,Z502,Z502⟩,(R Z1311 u28 28),Z2170,(R u57 Z3002 57)⟩,⟨⟨(R Z665 u69 69),Z3992,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1533,(R u37 Z2290 37),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z816,Z4082,Z816,Z816⟩,Z1765,(R u114 Z2573 114),Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z925 114),Z4108,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1817,Z2630⟩,⟨⟨Z360,Z3791,Z360,Z360⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R u57 Z2918 57)⟩,⟨⟨Z539,Z3937,Z539,Z539⟩,(R u92 Z1370 92),Z2224,(R u92 Z3087 92)⟩,⟨⟨(R Z719 u110 110),Z4015,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1566,Z2382,Z3323⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨Z969,Z4128,Z969,Z969⟩,Z1853,Z2666⟩,⟨⟨(R u65 Z441 65),Z3859,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1197 32),(R Z2058 u120 120),(R u121 Z2936 121)⟩,⟨⟨Z563,Z3955,Z563,Z563⟩,(R (R u92 Z1442 92) u96 96),Z2243,(R u121 Z3144 121)⟩,⟨⟨Z761,Z4034,Z761,Z761⟩,(R u32 Z1620 32),Z2414,Z3403⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R Z1014 u28 28),Z4153,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R u121 Z1268 121),Z2138,(R u57 Z2956 57)⟩,⟨⟨Z613,(R Z3977 u120 120),Z613,Z613⟩,Z1500,Z2266,Z3251⟩,⟨⟨Z790,Z4054,Z790,Z790⟩,Z1727,Z2468,Z3488⟩⟩,⟨⟨⟨Z182,Z3746,Z182,Z182⟩,(R u85 Z1068 85),(R u101 Z1937 101),Z2827⟩,⟨⟨Z506,Z3919,Z506,Z506⟩,(R u92 Z1325 92),Z2192,(R u57 Z3012 57)⟩,⟨⟨(R Z670 u69 69),Z3996,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1545,(R u101 Z2316 101),(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z830,Z4086,Z830,Z830⟩,Z1775,(R u114 Z2586 114),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3559,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4096 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1798,(R u114 Z2592 114)⟩,⟨⟨Z284,Z3756,Z284,Z284⟩,(R u21 Z1082 21),(R u37 Z1959 37),Z2851⟩,⟨⟨Z516,Z3924,Z516,Z516⟩,Z1353,Z2197,(R u121 Z3027 121)⟩,⟨⟨Z684,Z4003,Z684,Z684⟩,Z1553,Z2330,(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z4114,Z941,Z941⟩,Z1834,Z2644⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,(R u85 Z1159 85),Z2017,(R u57 Z2925 57)⟩,⟨⟨Z546,Z3942,Z546,Z546⟩,(R u92 Z1422 92),Z2229,Z3105⟩,⟨⟨Z725,Z4021,Z725,Z725⟩,Z1591,Z2392,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z981,Z4134,Z981,Z981⟩,Z1868,Z2681⟩,⟨⟨Z455,Z3865,Z455,Z455⟩,Z1214,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨⟨(R Z586 u28 28),Z3961,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u21 Z1461 21),Z2254,Z3193⟩,⟨⟨Z774,Z4040,Z774,Z774⟩,Z1659,Z2420,Z3432⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨(R u21 Z1044 21),Z4158,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1895 101),(R Z2778 u50 50)⟩,⟨⟨Z491,Z3904,Z491,Z491⟩,Z1282,Z2152,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z644 u5 5),Z3982,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1511 32),Z2273,(R Z3260 u128 128)⟩,⟨⟨Z804,(R Z4061 u120 120),Z804,Z804⟩,(R u114 Z1752 114),(R (R Z2485 u110 110) u128 128),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4100,Z883,Z883⟩,Z1808,Z2610⟩,⟨⟨(R Z323 u5 5),Z3765,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u64 Z2867 64)⟩,⟨⟨Z522,Z3929,Z522,Z522⟩,(R Z1363 u28 28),Z2217,(R u121 Z3037 121)⟩,⟨⟨Z694,Z4008,Z694,Z694⟩,(R u32 Z1558 32),Z2341,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z946,(R Z4120 u120 120),Z946,Z946⟩,Z1842,Z2653⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,(R u85 Z1170 85),Z2035,(R u57 Z2929 57)⟩,⟨⟨Z554,Z3947,Z554,Z554⟩,(R u92 Z1429 92),Z2233,(R u57 Z3117 57)⟩,⟨⟨Z741,Z4025,Z741,Z741⟩,Z1597,Z2400,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z4138,Z988,Z988⟩,(R u37 Z1874 37),(R u114 Z2688 114)⟩,⟨⟨Z466,Z3871,Z466,Z466⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u121 Z2945 121)⟩,⟨⟨(R Z591 u28 28),Z3965,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u85 Z1478 85),Z2259,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z778,(R Z4046 u120 120),Z778,Z778⟩,(R u37 (R u1 Z1678 1) 37),Z2428,Z3439⟩⟩,⟨⟨⟨Z163,Z3716,Z163,Z163⟩,⟨(R u21 Z1057 21),(R Z4162 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u37 Z1907 37),Z2799⟩,⟨⟨Z498,Z3909,Z498,Z498⟩,Z1305,Z2167,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z651,Z3986,Z651,Z651⟩,Z1517,(R u37 Z2284 37),(R u64 Z3265 64)⟩,⟨⟨Z810,Z4079,Z810,Z810⟩,(R u114 Z1757 114),(R Z2511 u50 50),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z908 u50 50),Z4104,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1812,Z2619⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,Z1129,(R u101 Z1987 101),(R u57 Z2914 57)⟩,⟨⟨Z531,Z3934,Z531,Z531⟩,Z1367,Z2221,(R u121 Z3041 121)⟩,⟨⟨Z702,Z4012,Z702,Z702⟩,(R u32 Z1562 32),Z2347,Z3319⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,Z4124,Z962,Z962⟩,Z1846,Z2657⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,Z1189,Z2050,(R u121 Z2933 121)⟩,⟨⟨Z558,Z3951,Z558,Z558⟩,(R u92 Z1436 92),Z2238,(R u121 Z3137 121)⟩,⟨⟨Z749,Z4031,Z749,Z749⟩,(R u32 Z1609 32),Z2411,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1010 u28 28),(R Z4150 u120 120),(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R u57 Z1251 57),Z2117,(R u57 Z2950 57)⟩,⟨⟨(R u92 Z603 92),Z3972,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u85 Z1490 85),Z2263,Z3227⟩,⟨⟨(R u32 Z785 32),Z4051,(R u32 Z785 32),(R u32 Z785 32)⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2438 64),Z3458⟩⟩,⟨⟨⟨Z176,Z3724,Z176,Z176⟩,⟨(R u85 Z1062 85),Z4166,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1932 101),Z2813⟩,⟨⟨Z503,Z3916,Z503,Z503⟩,(R Z1312 u28 28),Z2187,(R u57 Z3003 57)⟩,⟨⟨(R Z666 u69 69),Z3993,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1536,(R u37 Z2291 37),(R u64 Z3269 64)⟩,⟨⟨Z818,Z4083,Z818,Z818⟩,Z1770,(R u114 Z2579 114),Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R u114 Z927 114),(R Z4110 u120 120),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1818,Z2636⟩,⟨⟨Z376,Z3792,Z376,Z376⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u57 Z2919 57)⟩,⟨⟨Z541,Z3938,Z541,Z541⟩,(R u92 Z1372 92),Z2225,(R u92 Z3093 92)⟩,⟨⟨(R Z720 u110 110),Z4016,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1570,Z2383,Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z971,(R Z4129 u120 120),Z971,Z971⟩,Z1854,Z2667⟩,⟨⟨(R u65 Z443 65),Z3861,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1199 32),(R Z2060 u120 120),(R u121 Z2937 121)⟩,⟨⟨Z565,(R Z3957 u120 120),Z565,Z565⟩,(R (R u92 Z1445 92) u96 96),Z2250,(R u121 Z3150 121)⟩,⟨⟨Z762,Z4036,Z762,Z762⟩,(R u64 (R u32 Z1621 32) 64),Z2415,Z3408⟩⟩,⟨⟨⟨Z149,Z3689,Z149,Z149⟩,⟨(R Z1015 u28 28),(R Z4154 u120 120),(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z478,Z3898,Z478,Z478⟩,(R u121 Z1271 121),Z2139,(R u121 Z2973 121)⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,(R u32 Z1501 32),Z2267,Z3252⟩,⟨⟨(R u32 Z791 32),Z4055,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1730,Z2470,Z3489⟩⟩,⟨⟨⟨Z185,Z3749,Z185,Z185⟩,(R u85 Z1069 85),(R u101 Z1938 101),Z2830⟩,⟨⟨Z507,Z3920,Z507,Z507⟩,(R u92 Z1326 92),Z2193,(R u57 Z3013 57)⟩,⟨⟨Z671,Z3997,Z671,Z671⟩,Z1546,(R u101 Z2317 101),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4089,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1782,(R u114 Z2588 114),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3560,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4097,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1799,(R u114 Z2593 114)⟩,⟨⟨Z288,Z3757,Z288,Z288⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2852⟩,⟨⟨Z518,Z3926,Z518,Z518⟩,Z1355,Z2201,(R u121 Z3028 121)⟩,⟨⟨Z687,Z4004,Z687,Z687⟩,(R u32 Z1554 32),Z2335,(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z4115,Z943,Z943⟩,Z1839,Z2646⟩,⟨⟨Z401,Z3826,Z401,Z401⟩,(R u85 Z1166 85),Z2023,(R u57 Z2926 57)⟩,⟨⟨Z547,Z3943,Z547,Z547⟩,(R u92 Z1423 92),Z2230,(R u57 Z3106 57)⟩,⟨⟨Z731,Z4022,Z731,Z731⟩,Z1592,Z2394,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z982,Z4135,Z982,Z982⟩,Z1869,Z2682⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R (R Z1230 u96 96) u120 120),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨⟨(R Z588 u28 28),Z3962,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u21 Z1467 21),Z2255,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z775,Z4041,Z775,Z775⟩,(R u37 (R u1 Z1666 1) 37),Z2424,Z3433⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,⟨(R u21 Z1046 21),Z4159,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1898 101),(R u114 Z2796 114)⟩,⟨⟨Z492,Z3905,Z492,Z492⟩,Z1288,(R Z2164 u110 110),(R u121 Z2978 121)⟩,⟨⟨Z645,Z3983,Z645,Z645⟩,(R u32 Z1512 32),Z2274,(R Z3261 u128 128)⟩,⟨⟨Z805,Z4062,Z805,Z805⟩,Z1753,(R Z2486 u128 128),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4101,Z894,Z894⟩,Z1809,Z2615⟩,⟨⟨(R Z326 u5 5),Z3769,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R u64 Z2868 64)⟩,⟨⟨Z525,Z3930,Z525,Z525⟩,(R Z1364 u28 28),Z2218,(R u121 Z3038 121)⟩,⟨⟨Z695,(R Z4009 u120 120),Z695,Z695⟩,(R u32 Z1559 32),Z2342,(R u64 (R u32 Z3284 32) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,Z4121,Z954,Z954⟩,Z1843,Z2654⟩,⟨⟨(R u1 Z408 1),Z3833,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1171 85),Z2042,(R u121 Z2930 121)⟩,⟨⟨Z555,Z3948,Z555,Z555⟩,(R u92 Z1430 92),Z2234,(R u57 Z3124 57)⟩,⟨⟨Z743,Z4027,Z743,Z743⟩,Z1598,Z2401,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3660,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z4139,Z989,Z989⟩,(R u37 Z1875 37),(R u114 Z2689 114)⟩,⟨⟨Z469,Z3872,Z469,Z469⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z2946⟩,⟨⟨(R u92 Z597 92),Z3967,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u85 Z1481 85),Z2260,(R Z3209 u110 110)⟩,⟨⟨(R u32 Z780 32),Z4047,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2430,Z3445⟩⟩,⟨⟨⟨Z164,Z3718,Z164,Z164⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4163 u120 120),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1910 37),(R Z2803 u120 120)⟩,⟨⟨Z500,Z3912,Z500,Z500⟩,(R Z1309 u28 28),(R Z2168 u110 110),(R u121 Z2982 121)⟩,⟨⟨Z657,Z3990,Z657,Z657⟩,Z1519,(R u37 Z2285 37),(R u64 Z3266 64)⟩,⟨⟨Z812,Z4080,Z812,Z812⟩,(R u114 Z1758 114),(R u121 (R u114 Z2516 114) 121),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z922 114),Z4105,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1813,Z2620⟩,⟨⟨Z335,Z3786,Z335,Z335⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R u57 Z2916 57)⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,(R u92 Z1368 92),Z2222,Z3052⟩,⟨⟨Z703,Z4013,Z703,Z703⟩,(R u32 Z1563 32),Z2348,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,Z4126,Z967,Z967⟩,Z1849,Z2664⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1193 32),Z2052,(R u121 Z2934 121)⟩,⟨⟨Z559,Z3952,Z559,Z559⟩,(R u92 Z1440 92),Z2239,(R u121 Z3138 121)⟩,⟨⟨Z751,Z4032,Z751,Z751⟩,(R u64 (R u32 Z1610 32) 64),Z2412,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1011 u28 28),Z4151,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z474,Z3885,Z474,Z474⟩,Z1256,Z2133,(R u57 Z2952 57)⟩,⟨⟨(R u92 Z610 92),Z3974,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u85 Z1493 85),Z2264,Z3231⟩,⟨⟨(R u32 Z787 32),Z4052,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1712,Z2439,Z3465⟩⟩,⟨⟨⟨Z178,Z3742,Z178,Z178⟩,⟨(R u85 Z1065 85),Z4167,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1934 101),Z2823⟩,⟨⟨Z504,Z3917,Z504,Z504⟩,(R Z1314 u28 28),Z2188,(R u57 Z3010 57)⟩,⟨⟨(R Z668 u69 69),Z3994,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1543,(R u37 Z2296 37),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z821,Z4084,Z821,Z821⟩,Z1773,(R u114 Z2580 114),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3606,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u114 Z929 114),Z4111,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1819,Z2639⟩,⟨⟨Z377,Z3817,Z377,Z377⟩,Z1154,(R u101 Z1998 101),(R u57 Z2921 57)⟩,⟨⟨Z542,Z3939,Z542,Z542⟩,(R u92 Z1373 92),Z2226,(R u92 Z3094 92)⟩,⟨⟨(R Z722 u110 110),Z4017,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1571,Z2387,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z972,Z4130,Z972,Z972⟩,Z1856,(R u114 Z2675 114)⟩,⟨⟨(R u65 Z447 65),Z3862,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1200 32),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z566,Z3958,Z566,Z566⟩,(R (R u92 Z1446 92) u96 96),Z2251,Z3155⟩,⟨⟨Z763,Z4037,Z763,Z763⟩,(R u64 (R u32 Z1622 32) 64),Z2416,Z3412⟩⟩,⟨⟨⟨Z150,Z3692,Z150,Z150⟩,⟨(R u92 Z1017 92),(R Z4155 u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z479,Z3899,Z479,Z479⟩,(R u121 Z1274 121),Z2140,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z621,Z3979,Z621,Z621⟩,(R u32 Z1503 32),Z2268,Z3257⟩,⟨⟨(R u32 Z793 32),Z4056,(R u32 Z793 32),(R u32 Z793 32)⟩,(R Z1735 u50 50),(R (R Z2482 u110 110) u128 128),Z3491⟩⟩,⟨⟨⟨Z187,Z3752,Z187,Z187⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),Z2832⟩,⟨⟨Z509,Z3921,Z509,Z509⟩,(R u92 Z1328 92),Z2194,(R u57 Z3014 57)⟩,⟨⟨Z677,Z3998,Z677,Z677⟩,(R Z1547 u96 96),(R u101 Z2320 101),(R u64 Z3275 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4090,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1785,(R u114 Z2589 114),Z3525⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
