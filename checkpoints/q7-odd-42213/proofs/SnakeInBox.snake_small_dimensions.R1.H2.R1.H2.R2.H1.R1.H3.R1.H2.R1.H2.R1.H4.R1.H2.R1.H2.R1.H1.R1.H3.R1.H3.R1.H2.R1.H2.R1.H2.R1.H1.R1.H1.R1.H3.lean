import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2545355 : Store4 := (node (node (node (node (node (lf 155653) (lf 68723570810909) (lf 3490077) (lf 155653)) (node (lf 86321931657363) (lf 119311039013061) (lf 3285391) (lf 86321931657363)) (node (lf 2214846481) (lf 8120901657) (lf 139650862661696) (lf 2214846481)) (node (lf 4094042157) (lf 1957999) (lf 4094042157) (lf 4094042157))) (node (node (lf 4765048839) (lf 140200686117039) (lf 3391797) (lf 4765048839)) (node (lf 84022336846697872777953286) (lf 5302181903) (lf 3416479) (lf 84022336846697872777953286)) (node (lf 417827) (lf 68725718556701) (lf 1015915) (lf 417827)) (node (lf 26941055115281) (lf 1007699) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 110511187370119) (lf 811075) (lf 3342661) (lf 110511187370119)) (node (lf 13745439023113) (lf 12544200349672429731908) (lf 10469965852) (lf 13745439023113)) (node (lf 56627600613383) (lf 13060772241828601151522) (lf 56627600613383) (lf 56627600613383)) (node (lf 11363446580124630417428) (lf 17114710238) (lf 11363446580124630417428) (lf 11363446580124630417428))) (node (node (lf 927837191354310790) (lf 98531217785703672605851654) (lf 3408215) (lf 927837191354310790)) (node (lf 1286173) (lf 5973401685) (lf 11275305000) (lf 1286173)) (node (lf 89464347826477860678565896) (lf 15638257833) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 31339638497305) (lf 3326211) (lf 31339638497305) (lf 31339638497305)))) (node (node (node (lf 1204359) (lf 103916332482716) (lf 3211559) (lf 1204359)) (node (lf 30238247673875) (lf 647245) (lf 3252619) (lf 30238247673875)) (node (lf 4362346521) (lf 14564262040) (lf 1597564) (lf 4362346521)) (node (lf 12684992653) (lf 17114718383) (lf 12684992653) (lf 12684992653))) (node (node (lf 13355901063) (lf 140200551833775) (lf 3408183) (lf 13355901063)) (node (lf 87421443301511) (lf 1712209) (lf 86871082516496) (lf 87421443301511)) (node (lf 29139809902597) (lf 6376054863) (lf 17046683768) (lf 29139809902597)) (node (lf 11879686313) (lf 679987) (lf 11879686313) (lf 11879686313))) (node (node (lf 92919001325701) (lf 46734143692805) (lf 3457353) (lf 92919001325701)) (node (lf 84628054252200188107194376) (lf 1761367) (lf 10604077086) (lf 84628054252200188107194376)) (node (lf 100616656707719) (lf 108203214782563847118569510) (lf 100616656707719) (lf 100616656707719)) (node (lf 93696104730989123407855654) (lf 1040509) (lf 93696104730989123407855654) (lf 93696104730989123407855654))) (node (node (lf 7674638256168252833928) (lf 127008023109831) (lf 3375457) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 5973401673) (lf 983092) (lf 8117414157133615890572)) (node (lf 1044928033423917192) (lf 1908905) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1531963) (lf 3547567) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4630585349) (lf 96114251527134608856825886) (lf 3162411) (lf 4630585349)) (node (lf 30238247673863) (lf 1794255) (lf 3473785) (lf 30238247673863)) (node (lf 106113677910169) (lf 6376087635) (lf 983124) (lf 106113677910169)) (node (lf 7449485359) (lf 16040730801) (lf 7449485359) (lf 7449485359))) (node (node (lf 22541666164741) (lf 106115624304816) (lf 3277117) (lf 22541666164741)) (node (lf 118209782161559) (lf 14027432137) (lf 100065759117336) (lf 118209782161559)) (node (lf 11611218085) (lf 140202699612319) (lf 11611218085) (lf 11611218085)) (node (lf 12953460881) (lf 8121147447) (lf 12953460881) (lf 12953460881))) (node (node (lf 110512261243017) (lf 1630279) (lf 3342667) (lf 110512261243017)) (node (lf 972865490711134356) (lf 103367511432038939215151126) (lf 983075) (lf 972865490711134356)) (node (lf 1035927981531660455) (lf 1071984270166769830) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12752183462) (lf 991297) (lf 12752183462) (lf 12752183462))) (node (node (lf 46730922074131) (lf 1646665) (lf 3539297) (lf 46730922074131)) (node (lf 52231030431759) (lf 48934106505241) (lf 117659958689846) (lf 52231030431759)) (node (lf 483373) (lf 876643) (lf 483373) (lf 483373)) (node (lf 8254873627) (lf 3211543) (lf 8254873627) (lf 8254873627)))) (node (node (node (lf 13221666949) (lf 106115691372719) (lf 3178801) (lf 13221666949)) (node (lf 47832446984211) (lf 7315529805) (lf 3219847) (lf 47832446984211)) (node (lf 106113677861009) (lf 6241820749) (lf 15436021862) (lf 106113677861009)) (node (lf 11879702695) (lf 130857454665904) (lf 11879702695) (lf 11879702695))) (node (node (lf 40134926082057) (lf 106115489988768) (lf 3350935) (lf 40134926082057)) (node (lf 118209782210711) (lf 6107603027) (lf 139648178307096) (lf 118209782210711)) (node (lf 30239724216359) (lf 778333) (lf 30239724216359) (lf 30239724216359)) (node (lf 92484965266054652776169490) (lf 7986667575) (lf 92484965266054652776169490) (lf 92484965266054652776169490))) (node (node (lf 87420906365063) (lf 47833655336967) (lf 3424597) (lf 87420906365063)) (node (lf 87421711769747) (lf 999917878962077846) (lf 105564391079976) (lf 87421711769747)) (node (lf 26940786663461) (lf 57731273269289) (lf 26940786663461) (lf 26940786663461)) (node (lf 31339772813337) (lf 3227907) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 46730922074117) (lf 99135754527527676485861384) (lf 3359079) (lf 46730922074117)) (node (lf 8191210140627843104918) (lf 5973385241) (lf 139650191573046) (lf 8191210140627843104918)) (node (lf 1532077) (lf 1639370194860736556) (lf 1532077) (lf 1532077)) (node (lf 33539064504349) (lf 3473689) (lf 33539064504349) (lf 33539064504349))))) (node (node (node (node (lf 9518817198302440767492) (lf 95509714830349899919622172) (lf 3522845) (lf 9518817198302440767492)) (node (lf 86321931657349) (lf 8560226109437932765320) (lf 3342703) (lf 86321931657349)) (node (lf 2214830105) (lf 66526426767385) (lf 983107) (lf 2214830105)) (node (lf 4094009381) (lf 13503584176538449985582) (lf 4094009381) (lf 4094009381))) (node (node (lf 13355786375) (lf 140200686117023) (lf 3506485) (lf 13355786375)) (node (lf 84023517438318590189256710) (lf 14027448519) (lf 3441021) (lf 84023517438318590189256710)) (node (lf 811043) (lf 1826911) (lf 1925244) (lf 811043)) (node (lf 11215908654132681343016) (lf 1007667) (lf 11215908654132681343016) (lf 11215908654132681343016))) (node (node (lf 110512261111943) (lf 1630403) (lf 3211591) (lf 110512261111943)) (node (lf 84628054252200188107210772) (lf 12544200349672429731860) (lf 10469998620) (lf 84628054252200188107210772)) (node (lf 56628540137479) (lf 129757942939812) (lf 56628540137479) (lf 56628540137479)) (node (lf 11363464594523139899412) (lf 17114710206) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 82209907429036952849072136) (lf 118211393167559) (lf 3473751) (lf 82209907429036952849072136)) (node (lf 85837127663781805736280084) (lf 48934106603593) (lf 12214255668) (lf 85837127663781805736280084)) (node (lf 792726454291169416) (lf 15638257865) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 66524279119913) (lf 3350935) (lf 66524279119913) (lf 66524279119913)))) (node (node (node (lf 1597575) (lf 1564735) (lf 3227943) (lf 1597575)) (node (lf 47830433718291) (lf 12175328519692063703106) (lf 3375481) (lf 47830433718291)) (node (lf 88521357631641) (lf 6376104027) (lf 117661166649416) (lf 88521357631641)) (node (lf 3288719399) (lf 140203773452495) (lf 3288719399) (lf 3288719399))) (node (node (lf 13356032135) (lf 140200551833759) (lf 3473719) (lf 13356032135)) (node (lf 100615985504407) (lf 5436416017) (lf 9664659472) (lf 100615985504407)) (node (lf 10773096719422698307588) (lf 8523604055) (lf 17046683772) (lf 10773096719422698307588)) (node (lf 106114751766673) (lf 13651140118577370775602) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 110511187370117) (lf 11953832472922519257092) (lf 3162443) (lf 110511187370117)) (node (lf 119307280507029) (lf 52232641372183) (lf 10604183582) (lf 119307280507029)) (node (lf 127005875314855) (lf 130857454854342) (lf 127005875314855) (lf 127005875314855)) (node (lf 93696104730989123407855638) (lf 1040505) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 1543675923) (lf 7896134315035445444742) (lf 3408225) (lf 1543675923)) (node (lf 34636831121431) (lf 8120901719) (lf 1015860) (lf 34636831121431)) (node (lf 1044931881915957384) (lf 15638012073) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4228358203) (lf 3383707) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 4630814725) (lf 106115691405495) (lf 3244331) (lf 4630814725)) (node (lf 47830433718279) (lf 1053962173398220994) (lf 3506553) (lf 47830433718279)) (node (lf 106113677910161) (lf 6376087579) (lf 1015892) (lf 106113677910161)) (node (lf 4228243495) (lf 130857723298000) (lf 4228243495) (lf 4228243495))) (node (node (lf 22541666230281) (lf 106115624304800) (lf 3326269) (lf 22541666230281)) (node (lf 100615985488019) (lf 14027432081) (lf 109961363914776) (lf 100615985488019)) (node (lf 11342749829) (lf 140202699579599) (lf 11342749829) (lf 11342749829)) (node (lf 3691421747) (lf 8523800663) (lf 3691421747) (lf 3691421747))) (node (node (lf 86321394720901) (lf 47834058006599) (lf 3293521) (lf 86321394720901)) (node (lf 972865490711134344) (lf 103367511405016791359471638) (lf 1015843) (lf 972865490711134344)) (node (lf 1035923583082487942) (lf 1908841) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12752183446) (lf 3162371) (lf 12752183446) (lf 12752183446))) (node (node (lf 46732801122323) (lf 44535120453701) (lf 3228003) (lf 46732801122323)) (node (lf 86441664369572614550798350) (lf 66526426882073) (lf 12214689846) (lf 86441664369572614550798350)) (node (lf 876603) (lf 1007723) (lf 876603) (lf 876603)) (node (lf 12685107355) (lf 3277079) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 1105927) (lf 106115691372703) (lf 3277107) (lf 1105927)) (node (lf 30238650327047) (lf 6241755205) (lf 3309947) (lf 30238650327047)) (node (lf 725166411895472272) (lf 8389369941) (lf 15436054630) (lf 725166411895472272)) (node (lf 12819226791) (lf 129757943038128) (lf 12819226791) (lf 12819226791))) (node (node (lf 79791760533807327459983364) (lf 565315) (lf 3547567) (lf 79791760533807327459983364)) (node (lf 118209782145159) (lf 5704933395) (lf 86871887822876) (lf 118209782145159)) (node (lf 56628003282983) (lf 6376103969) (lf 56628003282983) (lf 56628003282983)) (node (lf 29140480991253) (lf 13872496543862660726840) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 96217938927759) (lf 56629748359175) (lf 3490133) (lf 96217938927759)) (node (lf 102815008792731) (lf 122060287959190) (lf 11274838056) (lf 102815008792731)) (node (lf 89464347826477860678582308) (lf 66527500509225) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 66524279136309) (lf 3252619) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 46732801155093) (lf 114912455614661) (lf 3408231) (lf 46732801155093)) (node (lf 1318945) (lf 48933972287513) (lf 12885778496) (lf 1318945)) (node (lf 1532079) (lf 1941709) (lf 1532079) (lf 1532079)) (node (lf 68723570860085) (lf 3490073) (lf 68723570860085) (lf 68723570860085))))) (node (node (node (node (lf 1106053) (lf 106115557187741) (lf 3522847) (lf 1106053)) (node (lf 85771907383428) (lf 8560262138234951729288) (lf 3482023) (lf 85771907383428)) (node (lf 2214830097) (lf 119311441666201) (lf 1597560) (lf 2214830097)) (node (lf 11879686309) (lf 17114718439) (lf 11879686309) (lf 11879686309))) (node (node (lf 10134610055) (lf 140200551866551) (lf 3522869) (lf 10134610055)) (node (lf 100615582834835) (lf 14966972615) (lf 3383707) (lf 100615582834835)) (node (lf 1351717) (lf 6376087639) (lf 17046683755) (lf 1351717)) (node (lf 12953460911) (lf 811091) (lf 12953460911) (lf 12953460911))) (node (node (lf 92918464454789) (lf 1613893) (lf 3342663) (lf 92918464454789)) (node (lf 84628054252196339615170568) (lf 12544182333624451366932) (lf 100066161770526) (lf 84628054252196339615170568)) (node (lf 88859811120685952352403462) (lf 108203214782563847118798886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11363464596172608667668) (lf 17114579134) (lf 11363464596172608667668) (lf 11363464596172608667668))) (node (node (lf 7674638247921714299016) (lf 127008023060679) (lf 3490135) (lf 7674638247921714299016)) (node (lf 85837127663781805736230924) (lf 66526426882133) (lf 12885426228) (lf 85837127663781805736230924)) (node (lf 1044931881915957412) (lf 15638257833) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 66524279119897) (lf 3416479) (lf 66524279119897) (lf 66524279119897)))) (node (node (node (lf 1597587) (lf 34638576148511) (lf 3457321) (lf 1597587)) (node (lf 30238650343447) (lf 1695949) (lf 3408249) (lf 30238650343447)) (node (lf 88521357631633) (lf 8255152219) (lf 13422755912) (lf 88521357631633)) (node (lf 4228259887) (lf 16040960209) (lf 4228259887) (lf 4228259887))) (node (node (lf 7305658333200028598407) (lf 140200551768223) (lf 3506487) (lf 7305658333200028598407)) (node (lf 100615582834823) (lf 12396576851988690042896) (lf 9664692240) (lf 100615582834823)) (node (lf 10773132750418740527108) (lf 6376054815) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953460909) (lf 8121147495) (lf 12953460909) (lf 12953460909))) (node (node (lf 92919001391241) (lf 13758963909) (lf 3244363) (lf 92919001391241)) (node (lf 720660063086346376) (lf 103367511432038939215151174) (lf 10604216350) (lf 720660063086346376)) (node (lf 127004935774343) (lf 130857454854310) (lf 127004935774343) (lf 127004935774343)) (node (lf 93696104703966975552176150) (lf 1024121) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 84672462880915) (lf 8486430125394151096454) (lf 3490145) (lf 84672462880915)) (node (lf 52231030448159) (lf 5973401625) (lf 17046683700) (lf 52231030448159)) (node (lf 1044931881915941000) (lf 893035) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8254890043) (lf 3178761) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 11074084997) (lf 106115691405471) (lf 3260715) (lf 11074084997)) (node (lf 47832447000599) (lf 1679437) (lf 3539321) (lf 47832447000599)) (node (lf 106113677893785) (lf 14832853147) (lf 14362280022) (lf 106113677893785)) (node (lf 3154436111) (lf 130857723297968) (lf 3154436111) (lf 3154436111))) (node (node (lf 40133852274697) (lf 869299194305052832) (lf 3244351) (lf 40133852274697)) (node (lf 118209782145171) (lf 14027399313) (lf 10201530392) (lf 118209782145171)) (node (lf 94569275629700) (lf 140202699579551) (lf 94569275629700) (lf 94569275629700)) (node (lf 3959857203) (lf 7986798679) (lf 3959857203) (lf 3959857203))) (node (node (lf 112709673787525) (lf 56630151028807) (lf 3375445) (lf 112709673787525)) (node (lf 1269787) (lf 103367511432038939215052822) (lf 11274715176) (lf 1269787)) (node (lf 1035927981531652230) (lf 66527500755017) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12282282134) (lf 3187075) (lf 12282282134) (lf 12282282134))) (node (node (lf 29139004497941) (lf 40136939708425) (lf 3309923) (lf 29139004497941)) (node (lf 122606218043535) (lf 5973385289) (lf 12214796342) (lf 122606218043535)) (node (lf 10994736881380318609442) (lf 1958123) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 104466222637210) (lf 3375385) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 2617434119) (lf 140200686117047) (lf 3309875) (lf 2617434119)) (node (lf 47832447049751) (lf 7315496973) (lf 3342715) (lf 47832447049751)) (node (lf 303139) (lf 6241820701) (lf 983147) (lf 303139)) (node (lf 1450033) (lf 974931) (lf 1450033) (lf 1450033))) (node (node (lf 110510650499207) (lf 581699) (lf 3178821) (lf 110510650499207)) (node (lf 1253401) (lf 5839151123) (lf 105563585773596) (lf 1253401)) (node (lf 30239321546759) (lf 761889) (lf 30239321546759) (lf 30239321546759)) (node (lf 11363464596172608782372) (lf 114248139091603012690067514) (lf 11363464596172608782372) (lf 11363464596172608782372))) (node (node (lf 927837190414786694) (lf 56630687948871) (lf 3539285) (lf 927837190414786694)) (node (lf 102814874558611) (lf 118761685827734) (lf 11275165736) (lf 102814874558611)) (node (lf 89464347826474012186542088) (lf 1908967) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 66524279136297) (lf 3260675) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 46732801187861) (lf 119311039013063) (lf 3539303) (lf 46732801187861)) (node (lf 2214846493) (lf 66526426865689) (lf 12885884992) (lf 2214846493)) (node (lf 128655344124076) (lf 1941677) (lf 128655344124076) (lf 128655344124076)) (node (lf 33538661785629) (lf 3522841) (lf 33538661785629) (lf 33538661785629))))) (node (node (node (node (lf 1597573) (lf 106115557073053) (lf 3309861) (lf 1597573)) (node (lf 1237015) (lf 8560262142083443753096) (lf 3359091) (lf 1237015)) (node (lf 2214797329) (lf 14564376776) (lf 1015875) (lf 2214797329)) (node (lf 12684992677) (lf 17114718415) (lf 12684992677) (lf 12684992677))) (node (node (lf 11208417415) (lf 140200551866527) (lf 3359031) (lf 11208417415)) (node (lf 118207768879251) (lf 14966972559) (lf 85771570872336) (lf 118207768879251)) (node (lf 29140078370853) (lf 6376087583) (lf 1015928) (lf 29140078370853)) (node (lf 106114751766697) (lf 811059) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 110510650499205) (lf 46734412161093) (lf 3375433) (lf 110510650499205)) (node (lf 84628054252200188107210760) (lf 12544200349672429617172) (lf 105563719991326) (lf 84628054252200188107210760)) (node (lf 100617059377319) (lf 108203214755541699262988326) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 140203706269886) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252850312) (lf 118210990497927) (lf 3318163) (lf 7674638256168252850312)) (node (lf 6936696433977169445004) (lf 48934106603545) (lf 876596) (lf 6936696433977169445004)) (node (lf 8560081976655523119240) (lf 1908937) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 66524279021593) (lf 3514795) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 106662426886276) (lf 34638307647519) (lf 3522857) (lf 106662426886276)) (node (lf 47830836387863) (lf 1925325) (lf 3449251) (lf 47830836387863)) (node (lf 106113677910173) (lf 6241869851) (lf 13422788680) (lf 106113677910173)) (node (lf 3288719375) (lf 16040927409) (lf 3288719375) (lf 3288719375))) (node (node (lf 1122313) (lf 1581121) (lf 3522871) (lf 1122313)) (node (lf 118207768879239) (lf 14027448521) (lf 10200973336) (lf 118207768879239)) (node (lf 95119098552453) (lf 140202699612375) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953460905) (lf 8121147479) (lf 12953460905) (lf 12953460905))) (node (node (lf 110511187435657) (lf 13490495621) (lf 3293515) (lf 110511187435657)) (node (lf 7969714099905612644488) (lf 103366625961301253300994070) (lf 139648580960286) (lf 7969714099905612644488)) (node (lf 819750800968704134) (lf 127558852591782) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 104465886920854) (lf 1024065) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1220629) (lf 8486466157489704943750) (lf 3514795) (lf 1220629)) (node (lf 52231030431767) (lf 66526426882121) (lf 105565330604086) (lf 52231030431767)) (node (lf 385069) (lf 909419) (lf 385069) (lf 385069)) (node (lf 8254906427) (lf 3457297) (lf 8254906427) (lf 8254906427)))) (node (node (node (lf 11074183301) (lf 140200686117051) (lf 3309867) (lf 11074183301)) (node (lf 30238650327059) (lf 5436448837) (lf 3187075) (lf 30238650327059)) (node (lf 106113677893777) (lf 6241869909) (lf 14362312790) (lf 106113677893777)) (node (lf 7449600047) (lf 130857723101360) (lf 7449600047) (lf 7449600047))) (node (node (lf 40134926016521) (lf 106115624206496) (lf 3277119) (lf 40134926016521)) (node (lf 100615985488007) (lf 5839167571) (lf 10201563160) (lf 100615985488007)) (node (lf 1368103) (lf 140202699514015) (lf 1368103) (lf 1368103)) (node (lf 3557187603) (lf 7986798647) (lf 3557187603) (lf 3557187603))) (node (node (lf 95118293049477) (lf 56630687899719) (lf 3391829) (lf 95118293049477)) (node (lf 10404369013426366930962) (lf 122060287959238) (lf 100066832859176) (lf 10404369013426366930962)) (node (lf 1384489) (lf 66527500754985) (lf 1384489) (lf 1384489)) (node (lf 31339772813353) (lf 3195139) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 46731190542357) (lf 99135754527527676485877768) (lf 3342691) (lf 46731190542357)) (node (lf 7010483411371519295630) (lf 8120901717) (lf 12214829110) (lf 7010483411371519295630)) (node (lf 1433773) (lf 1941613) (lf 1433773) (lf 1433773)) (node (lf 1548349) (lf 3408153) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 106115691307167) (lf 3375413) (lf 4764917767)) (node (lf 47832446984199) (lf 15906513101) (lf 3391869) (lf 47832446984199)) (node (lf 319523) (lf 8389369885) (lf 1925240) (lf 319523)) (node (lf 26941189333009) (lf 974899) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 92919001325703) (lf 680003) (lf 3293509) (lf 92919001325703)) (node (lf 18143619768341) (lf 51132995510293) (lf 10469670940) (lf 18143619768341)) (node (lf 56628540153895) (lf 12986931216839938277408) (lf 56628540153895) (lf 56628540153895)) (node (lf 11363464596172608782356) (lf 14020088513050138345532) (lf 11363464596172608782356) (lf 11363464596172608782356))) (node (node (lf 927837191354318991) (lf 98530627489893313900199942) (lf 3359063) (lf 927837191354318991)) (node (lf 981886983952621714) (lf 122060220711062) (lf 11275272232) (lf 981886983952621714)) (node (lf 89464347826477860678582280) (lf 15638257865) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 66524279136281) (lf 3293443) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 46732801122309) (lf 128106595147913) (lf 3309933) (lf 46732801122309)) (node (lf 2214846489) (lf 5973286937) (lf 12885917760) (lf 2214846489)) (node (lf 3288703013) (lf 15906480301) (lf 3288703013) (lf 3288703013)) (node (lf 68723570810925) (lf 3244315) (lf 68723570810925) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def p2545355 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb321dec3730779 0xb32296c25705d2 0xb42297c25d0652 0x8840be4531856e) (w 0xe741674217842e 0xccc16b42cf85aa 0x14ce252845e85ab 0x12942134535888e)) (q (w 0x72c29bc3f5084f 0x1ec29cc1b30186 0x127e250849e8a77 0x14f604a82e70185) (w 0x72a29fc53307e9 0xb0a2a0c09d0366 0x6fa2a1c2b705c6 0x87c0be454580ea))) (q (q (w 0x129422a4215842a 0x88c07b421f88be 0xfac24383aa88bf 0xb6133802c8757) (w 0x74a1f5c2230789 0x128422b44878456 0x151e0ed81c088af 0x13ba236c46f08d9)) (q (w 0x702277c501090e 0x11621f2c3e50842 0x44422f4459891e 0x123e08a84ba88bf) (w 0xcfa050c3f10141 0x151a187c313061e 0xf9c20043138366 0x105c233844e87cf)))) (q (q (q (w 0x5f21f8c1750516 0x8c21bac3750712 0x99c0074401835e 0x44411182368a03) (w 0x1084250848c8a8f 0x152e25084208a93 0x108a282c505001d 0x153e22d854d88de)) (q (w 0x14522a8c2c50382 0x5f22a9c50d060a 0x11bc22d4225844a 0x1406121850088b7) (w 0x11e22aac4570919 0x105c0ba4479894a 0x12960d4816c882f 0x5aa2abc1af046d))) (q (q (w 0x6fa2acc36b035e 0x12241ec455b8752 0x157e00184130abb 0xa2c001855d0899) (w 0x158619582cc8abb 0xf822b1c1b30391 0x11bc23243e187c6 0x10f412543e3885a)) (q (w 0xa2c225843d87aa 0xc7403e82c28897 0x84e109823288cb 0x15022b2c2b70585) (w 0xf8c0e645418772 0x159e151839887c7 0xe521fec3e907f9 0x81c10a437786ee))))) (q (q (q (q (w 0x15a60878239046e 0xa22cc4590945 0x15821ecc3db07b2 0xadc1d982c3043e) (w 0x66c0cc823087b7 0x7041d482c28333 0x103e1f4840e8947 0x1092217c3e9085d)) (q (w 0x157c0ba43e987d2 0x104e2098174884b 0xa2a2afc3a70391 0x12841fb444d889a) (w 0x1ec0e044218842 0x112624284488943 0xa2b0c45707ed 0xb0a1eac3d507a6))) (q (q (w 0x1214206456b863a 0xc21e83d2881b 0x10f61f182d287a7 0x15b616185610185) (w 0x6fa2b7c1b30399 0x10f22a6c3fb0a9a 0xa7c1ca443d8772 0x6ac10b429f8732)) (q (w 0xb0a2b8c2330472 0x2d428245738642 0x14c410f82c2816b 0x814103817c8aeb) (w 0x23c27784c6840b 0xe941a344ef810e 0x150c10f82d28aef 0xadc1da825705c6)))) (q (q (q (w 0x8e410c8204843f 0x8141094219846e 0x8640d681a502fa 0x86622c83be8427) (w 0x8cc11c81ad0429 0x8e40d5821488b3 0x14cc24541ab8466 0x36e06d81f48a87)) (q (w 0xa0fac5550585 0xdc13c43e187c2 0x16602c806684f3 0x1432033c2290449) (w 0x1f42b9422585e2 0x5dc0bd82088453 0x5ee15b857482ef 0xb32104c53504ed))) (q (q (w 0x10ec20242f184ae 0x78c0eb84f4880b 0x12bc0f384e88a6b 0x78c0f084b48aab) (w 0x13da2aac5550ae7 0xf122bac4cd013a 0x9ba113c17d044e 0x90c136426f8486)) (q (w 0x9ae121826a84db 0x5121b6c36d06f1 0x4840dc411f823e 0x51611d824a8243) (w 0x9820dcc23d04bd 0xdbc1c1424b847a 0x9861b8834084bf 0x4b2095c11d0255)))))) (q (q (q (q (q (w 0xed4296411d823a 0xd061da852e825b 0x13ba1b7c2e107b5 0x44c0d54379812a) (w 0xe0e0ec853a8357 0xa1edc3df0005 0xf7400143d787ae 0xf7620881748007)) (q (w 0x4820bac41502e9 0x107409043df8836 0x1046227828a8243 0x982145c4510515) (w 0x11dc130441588e6 0x98623a82608837 0xef220ec49d0779 0x12141f743bd8936))) (q (q (w 0xfee23783fa87df 0xf72201c43b0805 0x12641eb43dd892e 0x102e244840a87af) (w 0xa20ac4890829 0x12040ba40038902 0x10ee233843e82eb 0xf6a21fc46708a5)) (q (w 0x119c20843db88ce 0x10ce21c84328823 0x3a121c243001d 0x34149400f8a12) (w 0x1e0038292801b 0x106a005c00b0525 0x48c13042938246 0x48e091841484c3)))) (q (q (q (w 0x1c005800d0a09 0x52c1a744158a3e 0x19e03381d2869f 0xd961b283850729) (w 0xb3c15e825907b1 0xb9429842bd85a2 0xe141e14395875e 0x10e611082368837)) (q (w 0x1572227c2f90a21 0xb1a228c2bb0572 0x1092229c0c90ac2 0xf620a0c13b0282) (w 0x103424840898112 0x13e411184c4881b 0x86c10e84ce884b 0xcbc20a4425884a))) (q (q (w 0xea41ce81ca88cf 0xfd422b84270586 0x11be04680c307ee 0x11e029804700d1) (w 0x8d201ec03d00b1 0x24404440538446 0x8440ba843680b3 0xf4282408983d6)) (q (w 0x2ec05a403d808e 0x14e08780528123 0x32205ac01f068d 0x2d20f5c03100f2) (w 0xff424a401d803a 0x31e1dd80c7016b 0x10de29583350999 0xf1a239c3850731))))) (q (q (q (q (w 0xe40644475870a 0x12061e684fe88ef 0x10dc1f5448587a2 0x732244c52b099a) (w 0x341214491811a 0xf6086803c892f 0xf0a086c2170789 0x8d224cc1ad042e)) (q (w 0xa7a24dc1b10226 0xe1424c8363070a 0x1316154833e893b 0xf1223ec42f08f9) (w 0x6940be44cf845a 0x99c24b44ef835a 0xe241e1426784c6 0xe2411683c2892f))) (q (q (w 0xbfe17f850c845b 0x50c0e644f98602 0x14b619782d68a13 0x96153802500c1) (w 0x9b2030c3850931 0xdec1cd40238046 0x14be1f481c2854f 0x138229dc0b105b5)) (q (w 0x137e26f855d879a 0x5ea2b0c5770259 0x95c167457780fa 0x54e0138152859f) (w 0xaf4045809307c1 0x5ea15ec44d0516 0x111c13b43b38766 0xc2c18882c2888f)))) (q (q (q (w 0xc46213848a8617 0xf022bcc54f037d 0x1f40df457b870a 0x15fe1e685068afb) (w 0xf1a2c0c1af0a8d 0xb7219bc387066e 0xf1a152c2db054a 0x8b40be4583870e)) (q (w 0x8b6158828682fb 0xa616b802905b5 0x6fa2c2c35b0775 0xb941dd45878366) (w 0x162e15783988b13 0x34a2bfc57f0a05 0x8740e740d38082 0x163e0a581d48b1b))) (q (q (w 0xd4229ec07b0a79 0x1fc1f04351870a 0x7941dd459180e6 0x34402783068b27) (w 0x84169404f819a 0x122c2178533039a 0xeea010c09f092a 0x32204fc0c3016a)) (q (w 0xcc06440b5816a 0x13461e684d08067 0x1592119c1110465 0x8742ab45658636) (w 0x162e1c3858a8aaf 0xeea099c13302d9 0x165e172859583b6 0x3440668051060d))))))) (q (q (q (q (q (q (w 0x153e2a782c28b33 0x982268c4d109a5 0x90409142618482 0x90612082928247) (w 0x1622012c0f50049 0x76429e40f5875e 0x134e1d7817a8527 0x1272010c3b90041)) (q (w 0xb94269428f851e 0xc5c18c828a893b 0xf4e26883d289a7 0x14c221fc43f08fd) (w 0xd1223fc0c30a7e 0x6460c8818d0abe 0x14c61d783b50a31 0x14f601f814902d1))) (q (q (w 0x3d20bfc17f0239 0x14aa1cac3950a86 0xec4278453f8796 0xee428a44f1875e) (w 0x12ea278c4f109ea 0x129a082c4a9020a 0x41608280fd0202 0x502125c4450495)) (q (w 0x13441ea414189a2 0xe268800287ab 0x11421ebc4d107ad 0x13441f0444589a2) (w 0xf6626883d887c3 0x105a1edc4d107b5 0x1344209441789a2 0xf7626883dc8827)))) (q (q (q (w 0xfc20bac4d102e9 0x134404443f189a2 0x16626880588113 0x164215ec4d10579) (w 0x5240b5445189a2 0x20c28244a7807e 0xaac25640818102 0xf541f644a98a1e)) (q (w 0x4ac1ed840687ab 0xfb61f0828a8257 0x8d225dc1e30b09 0xe9c1a24117822e) (w 0x122c2178479039a 0xec42ca43a7892a 0x150e2aa84de89a3 0x1132050c3d70141))) (q (q (w 0xfb2192c329064a 0x2540e54555848e 0x72e0d983b903b2 0x12341f484570945) (w 0xf3429144a3892a 0x157e1ae834c8a47 0x57a091c1230899 0x158a206c3bb081a)) (q (w 0x148c28f4585827e 0x31603d80c48a3f 0x148e0ee813f02bd 0x54e0e8815303a5) (w 0x582125c3e10495 0x95c2b045898252 0xee1ea803a8ac3 0xf5629984790ac1))))) (q (q (q (q (w 0x1586209813d07b1 0xf86045809307c1 0x6f22c8c03704ed 0xf620acc56302b2) (w 0xf7c1d5459580fe 0x5ce1b8837302e6 0x5740b0818b023d 0x27c1f084d282c3)) (q (w 0xb0c1d7833b0652 0x123422b82b705ca 0x5c409043df81ea 0xc340b083ab023a) (w 0x94c15e8409080e 0xf5c1ed82410072 0x22c04a83e107a6 0x14cc166823d0126))) (q (q (w 0x25400181730536 0xb3411e80930116 0xa5c19f41218a66 0x47a0b8c2c107a6) (w 0x5fc08e815f02de 0x95c1e9411d82c2 0x8f4049808b0242 0x48614d8533059a)) (q (w 0xf4a0afc3bd0755 0x3220b7c01104ea 0xff41ef833b0022 0xadc16282c3092a) (w 0xb9407a848d08ae 0x80c0ba84308023 0x1254207812082e7 0xb141ca848b075e)))) (q (q (q (w 0x115c15b82e50586 0x7aa090c0f5091a 0xff41618121067a 0xb942468457092a) (w 0x5c2090c0f5056e 0x47412b825d09a6 0xf5c1ed8409080e 0x1e405f80c107c2)) (q (w 0x125420784e70242 0x124c236848d08ae 0xe54049808b012a 0xebc17282cd047a) (w 0x3d42458533056e 0x5bc19e80c8817f 0xb0c16283190183 0x24c11e80bf00f6))) (q (q (w 0xebc1ca82cd0116 0x12541fe82e5056e 0x122c299848d08ae 0xf3427540bf81ea) (w 0x13cc0438486823b 0x13242928293013e 0x1ec16180110676 0xcb4195811d0afe)) (q (w 0xb9415b83af017e 0x123422b849507fa 0x2fe05e854301ea 0xb3404580930181) (w 0xb1414d8011072a 0x136c26e807b0586 0x115c29980bf09aa 0x1254246848b07fa)))))) (q (q (q (q (q (w 0xebc05e854301ea 0xd42008c2e5056e 0x94c1f6408b86be 0x4ec1f840938492) (w 0x7b41d540bf84ba 0x143c045851a8183 0x48610e81d28117 0x4ee1b983710755)) (q (w 0x7120b8c19f0825 0x5820bac1270302 0x57420980bf0816 0xd04096844a817f) (w 0x5fe1c2834a825b 0x95c091418186ba 0x10440af412384a6 0x5c20afc2530246))) (q (q (w 0xec0b041718342 0x64c0ca80f28077 0x63c0c680f282c3 0x1014207816102b6) (w 0xc340f6841c82c3 0x1fc0948312831b 0x65609084f2831f 0x6fa068c0d1096d)) (q (w 0x24c0db815f0182 0x652049c2b70246 0x149409d84fb0366 0x114404982c48183) (w 0xadc18b831909a6 0x21c068412384a6 0x9cc19f80fb00de 0x30409182c30582)))) (q (q (q (w 0xfa4043857f07a2 0x115c249846d092a 0xb94166801f091a 0x122c2998395075e) (w 0xc1c15b81e301ea 0x3061e682c904e2 0x3461e9816f0b11 0x4ec1d5812d04c1)) (q (w 0x49c219820303da 0x6fc0e084410876 0x14cc00081b7028a 0x13ec2c684f28003) (w 0x4dc0c580bf0a4a 0x5d40e0815d036a 0x5bc0688129031e 0xafc1e8800107a6))) (q (q (w 0xfa420780870afe 0x123422b8465092a 0x122c29982cd003e 0xadc1d782e501ea) (w 0xc5c06081e3072a 0x58408f40018632 0x6d40dd80d702b6 0x7bc07940bf881e)) (q (w 0x2fc1d5841d03e2 0xffc050833d080a 0x1ac1eb840907b2 0x22c29540bf8afe) (w 0x10740f78563026e 0x98405f81b30756 0x10bc0f183410542 0x7c03583db04a2))))) (q (q (q (q (w 0x15fc1d78533059a 0x6ec0b8803a8117 0xf5c20483d9036a 0xcf4079403b8afe) (w 0xeac20e81f103de 0xf6c13080a10076 0x56201dc57f00d6 0xeac20e818d03de)) (q (w 0x22c130803b0366 0x148426983410542 0x1ac03f845107b6 0x15fc18b8001058a) (w 0xfa4202840f085e 0x123422b8465092a 0x122c29982cd003e 0xadc1d782e501ea))) (q (q (w 0x606081e3072a 0xb2425b804f0959 0x15fc0508101010e 0x1ac037801f0077) (w 0x3a027c0fb00fe 0xcc4003800d0016 0xa0c1c682af078e 0x15d428783670686)) (q (w 0x56c10581250a56 0x148c09f8585005e 0x103c217804f038e 0xa541228251092a) (w 0xa5c19f82890496 0xb3400f807f07a6 0x3041d7848b0a66 0x15fc1ca82c300d6)))) (q (q (q (w 0xadc24684570582 0x3d4249846d05ca 0x441e5800103c6 0x3ec01d404f8a3e) (w 0x8d4103817c8077 0x121429585750986 0x644105821103d2 0x71c04e813f0b0a)) (q (w 0x3ec027819d0076 0xa5c125833f07a2 0xf641e984350512 0xb04037806b00fe) (w 0x10bc2bf80010586 0x124c2368479092a 0x7c246845708ca 0x3d42458533059a))) (q (q (w 0xe5415b83af05ca 0x441e580c103c6 0x608e83cd0a3e 0xf12008c2590125) (w 0x14ac27b84cd0456 0x41958323065a 0x4404c82d28077 0xcac192844b07b2)) (q (w 0xb14185829b0652 0x14cc24684570586 0x4ec24a83e9031e 0x6cc01083af0916) (w 0x78c15b82e501ea 0x73409f824a8023 0xd240cb825e809f 0x13a035c13f0b0a)))))))) (q (q (q (q (q (q (q (w 0x88c20d404f8596 0x14ac27f85750a36 0x13c169806b038e 0x134c160824707a2) (w 0x120c194832b064a 0x44039845107b2 0x115c21780010afe 0x63c23c8533091a)) (q (w 0x122c09d849507d2 0x3d40d98021075e 0xec0f182b705ca 0x461c2855e8003) (w 0x2010c21d0789 0x4fc1a44001879a 0x13e056800e8077 0x852035c51f042d))) (q (q (w 0x147c2b4408b8a3e 0x26628f82048127 0x6aa050c51f08b1 0x147c11340ad8a3e) (w 0x19e28f8066817f 0x15c2003c51f000d 0x147c00540c18a3e 0x3628f800c8017)) (q (w 0x432068c51f0931 0x147c27740d78a3e 0x18628f806081e7 0x99a086c51f0425) (w 0x408e411f8a3e 0x88c23a400182ae 0x4b61af817e8247 0x12da0a2c00d001d)))) (q (q (q (w 0x7d42c94159879a 0x13b425c815f80f6 0x5be1e6852a82c3 0x5c60ac807b0239) (w 0x12c20bac37d00d5 0xebc25785970042 0x77c01084e282fb 0x123407a817d0b26)) (q (w 0x5840b882c308ae 0xc8c17283af056e 0x586000855c81eb 0x151c19683cd0999) (w 0x3d607a8161035e 0x5ba0b8c42f0a81 0x121a07ac48101ea 0x444247417d8156))) (q (q (w 0x3d61e880f482ff 0x516003800b0289 0x131a07ac33901e9 0x12da085c17f0216) (w 0xebc15b83cd02be 0x10940e9415f85ca 0x21c04784f706f2 0xc6c25b81e5072a)) (q (w 0xf4407a811d02be 0x2540ef839482bf 0x56607a815f02b2 0x130c08a810d09ed) (w 0x5fe27f815f879a 0x62e24e83cd00fa 0x426b812109b1 0x5b40c380668003))))) (q (q (q (q (w 0xdac10e80510462 0xf3427b84a9035e 0x63607d8119067e 0x11ac0c6855709ed) (w 0xadc0af846508ae 0xf3427f83cd05ca 0x60c580870002 0x418d831d02fd)) (q (w 0x76c08e4001823a 0x16042ba415f872a 0x40e3815f079a 0x57e0b080f502b2) (w 0x5fe1ca81db09c9 0x1bc25e810b0b31 0x123422b82c308ca 0xadc16484e509a2))) (q (q (w 0x5fc04e808705ca 0x564000816102be 0xc6c27f400181ea 0x61e8815f0002) (w 0x5ba027c04f09ed 0x22a000c3cb0002 0x22e1198239034e 0x86207ac2490aa9)) (q (w 0x42e11483210402 0x2ce05b80b30a09 0x3a05bc31b02f5 0x15b20acc049007e) (w 0x133c05f415f8636 0xdec1268342817f 0xa1c151826e82c3 0x64c044417f850a)))) (q (q (q (w 0x62e158839a8113 0x63608a80990471 0xb420b9c18302e5 0xaac13c418387c6) (w 0x6461c780d0831f 0x3d2019c1070065 0x6640a940f58476 0x104066415383a2)) (q (w 0x12ac155833e819b 0x6560ed85868327 0xbc20cbc3630a19 0x49c0de419f876a) (w 0x69e19782de8343 0x11120b0c36702c1 0x8ec1e941ab847e 0x6de1db8584836b))) (q (q (w 0xf5201dc3b70075 0x44404541bb876a 0x6f6173847e8117 0x60a0afc2f902bd) (w 0x75c0db41838772 0x7a623e8346836f 0xd3a0f5c0510949 0xbcc11241ed8486)) (q (w 0x7c6052858e83df 0x6ea0fac0510ab1 0xe9c1dd4203827e 0x12ac01a850c840b) (w 0x7341d281e88423 0x88c19b41e9887a 0xbcc17784b28427 0x85e08c8236842b)))))) (q (q (q (q (q (w 0x1a018c03107c1 0x143210cc2af0562 0x87420d422585d2 0x2d605a83ba844f) (w 0x3b607680ef0185 0x30a115c55b0585 0x1582119c2f900f6 0xddc1df41398272)) (q (w 0x8ee1e485268473 0x8a603e85790451 0x8f609482490aa1 0xbfa04fc08d013d) (w 0xc442b1423f85fa 0xe2c134834a8483 0x92e180844e8487 0x42129c21b03a5))) (q (q (w 0x682015c1810056 0xe7c29741a183fe 0x97608a810c84b3 0x7b20ddc1bb08d1) (w 0x52c0b4853d0092 0xbdc2b5416983e2 0x7c6039859483db 0xeea12fc2bb0585)) (q (w 0x1e41ed426186ae 0xe4062407180e2 0x804114407983c2 0x78609f856e818b) (w 0xee409f825703d1 0xe418180b48453 0x37e18a80de84cf 0x42a134c1fb0271)))) (q (q (q (w 0x62a085c3a30752 0x98c003426f86fe 0x20c067411f823e 0xcac17083b28107) (w 0x9ce19a83ea84c7 0x63608a84390319 0x43c05081a50131 0x8841e140938126)) (q (w 0xd9c15882a6821f 0x56c092816084eb 0xa7a13cc275033a 0xa4136428386ba) (w 0xc1429d42858a5a 0x604015826a8527 0xa5615182d484d7 0xb6200ec01d0a11))) (q (q (w 0x6c408b411f823e 0x4640d88068822f 0x1f42ad846480d3 0x11ac22b847107d2) (w 0xa6e0888598852f 0xa9416e827f0045 0x854181850a8047 0x3120f7c1ef0a2a)) (q (w 0xbac1124215856e 0x7be05e81ee844b 0x98205cc0b904a5 0xbec03c4253875a) (w 0x8161db820480f3 0x72114c3590451 0xed40f4401d876e 0x8f603f823c83d3))))) (q (q (q (q (w 0x98628783550a35 0x12dc13fc07b09d5 0x31608580c48543 0x6fa085c54f0625) (w 0x15120dfc1b303b2 0x12c04142a58402 0xaf608384ac8107 0x13aa15fc3cb0a4d)) (q (w 0xce42b642c183ca 0x6f617082b7037a 0x23c27b84870999 0x9fc0de8087012a) (w 0xebc15f852b0582 0xcc40a241bd8a4e 0x2641c484cf053e 0x88c24d81b10426))) (q (q (w 0x13fc08384ad06a6 0x133408184c30212 0x149c00081bd01fe 0x149a083c5270a7e) (w 0x63424241098a7e 0x7dc0458574837b 0x76c0d98195039a 0x4dc27584f7075e)) (q (w 0x42c275408b80de 0x13fc0458165024a 0x117421783e907a2 0x6f4261831d03da) (w 0x41a982e1056e 0x42408384b70a4e 0x1212037c4f700de 0x1be0378527035e)))) (q (q (q (w 0x14f4253818500cd 0x13e0e3800f009e 0x5fc0d480cb00cd 0x640b4816d04c2) (w 0x5640278005002e 0x484242401786a6 0xb240378017014a 0x41c25b85270002)) (q (w 0x7ac13040178212 0x66098835302d2 0x4ca037c4850a4d 0x2940ac804f035e) (w 0x661a9801900ce 0x5540c681770331 0x9840fa81af004e 0x5d420d404f8032))) (q (q (w 0x1bc02781af06ca 0x408384b70212 0x1f4275404f8a4e 0x130c196831d02f6) (w 0xa6c08a84cd0aea 0x1bc00c804f0b32 0xebc17082c9002e 0x41c25b85270002)) (q (w 0x43c0a740178212 0x442428385044e 0x13841ab851b0056 0x149c0008109002e) (w 0x5e19883c48003 0xb0c15c82bb01e9 0xc140694019858e 0xc4064404f815e))))))) (q (q (q (q (q (q (w 0xaac2c840318186 0x22e058812080df 0x1342065c11d09d1 0xf3428940d38482) (w 0x41e18e851281eb 0x144a084c33308cd 0x222085c5170002 0x734168813b01da)) (q (w 0xee40e581ff04c6 0xc6c0d981bf012a 0xfa41fe842f056e 0x159422a853308ba) (w 0x66c0aa408980f6 0xfdc1d483e481db 0x43e03d823302be 0x9ba08ec32f05b5))) (q (q (w 0x10fc1b64133835a 0x12fa09dc299055a 0x15920acc31b063e 0x39a0afc2ed00f6) (w 0x7fc13440df81be 0x1ce039807f0afe 0x1e203fc1d90a71 0x4e402c81cd0a6e)) (q (w 0x7640d9857f0826 0x1e61e7808880b3 0xe7415d812700b1 0x15b4087820d041e) (w 0x76404680ff08de 0x6fa02cc31b00f6 0x2260ec80c30842 0x35a073c3cd0001)))) (q (q (q (w 0x3cc029410f86fa 0x27e1d8809e80a7 0xa1205fc335017d 0x14a20b4c291065e) (w 0x6cc2be41758476 0x834107841682ff 0xc1ed83f30146 0x28e09381c48007)) (q (w 0x616286823f08ed 0xf020cac3cf0a4d 0x740014199865e 0xea415d81cd0392) (w 0x6f611381748337 0x57c06541bf8a32 0x13020e2c001096a 0x714065807d04ba))) (q (q (w 0x67c23084570aca 0x415b832d037e 0x39e07384f505c6 0x2c40dfc12102e9) (w 0x81c06f80e8838b 0x87411b40df82f2 0x5e62a680c281d3 0x7262a584570455)) (q (w 0x39c27a81c50a29 0x4f404d81cc81cf 0xc1405780ce8137 0x694118413d8082) (w 0xd9c10c8286838b 0x54e20081528397 0x5ba0e6c3c90a51 0xaf425b416f8796))))) (q (q (q (q (w 0x660f8801883d7 0x7b626885490625 0x7c628682cf0a29 0x130a0fac3c90001) (w 0x1232083c159020e 0x5b426f41598392 0x29c057850482db 0x2a605480cc840f)) (q (w 0x137a066c13f0409 0x1842b3403f807e 0xd740c0838504d6 0x74c058811a8303) (w 0x2ec0e74219846e 0x45402780808177 0x73e1b584de809f 0x2115c3cb0475))) (q (q (w 0x8840e2415f82be 0x8fe1108496838b 0x80a0e5c24f0395 0xb9c03c420386b2) (w 0x34e1d880d280f3 0x99a04fc1df013d 0x15fc00141df83ce 0x16617c80588007)) (q (w 0x137a0d4c1a909bd 0x6bc26f412f825e 0x9061b484de835f 0x137a127c36109bd) (w 0x14426f404d809a 0x12602484de80a3 0x137a022c04509bd 0x51c26f40438086)))) (q (q (q (w 0x5360a684de828f 0x137a0a5c14b09bd 0x52426f41318262 0x5960b284de8293) (w 0x137a0b1c16309bd 0x59c26f416b82d6 0x5460ab815082cf 0x4d20a7c157029d)) (q (w 0xf34007413582ae 0x8740a9400f8a0a 0x99e0d7818c82af 0x6a60d4813102cd) (w 0xf6a134c149001d 0x47a038c07104be 0xa34164850d0aa6 0x52405d411f8522))) (q (q (w 0x15e02b80de8177 0x8b2036c0dd00d9 0x48206ec24d06ce 0xa0416b40a5814a) (w 0xdf41a1839b04f6 0x37e19780d70262 0x94a0a4c24102d9 0x69a0acc1e302b2)) (q (w 0xa116c11d04fa 0x56c00f8127012e 0xe040ce803b019a 0x11e420783930736) (w 0x10bc0db813f0916 0xec40ed83bb092a 0x2c413681a6803f 0x45a01dc32f0526)))))) (q (q (q (q (q (w 0xcc27b84ad043a 0xbdc07f807b013e 0x2c60858273099a 0xb60a880410059) (w 0xcfc0d2805f0952 0x3ac0778235022e 0x13dc0f081b70416 0x12dc0ab80af022a)) (q (w 0x10bc1fe846d0162 0xd5c12984950926 0x42c13984cd05ee 0xc4a020c51b075a) (w 0x83c0b983f70a96 0x11bc0bc8233041a 0x12dc15080ff011a 0x6bc27b81b3031a))) (q (q (w 0xbdc290804102ae 0x42c13984cd01c2 0x2c60ab84f68083 0x2c2020c04103b6) (w 0xbdc25b82a1013e 0x27e0858273099a 0xf44020833d031a 0x10606583cd090a)) (q (w 0xe6c1cb8353070a 0x10613080408163 0x2c4158802b079a 0x2bc18440cd851a) (w 0xccc14a82af05be 0x6641cb800b0546 0xe1c1c2804081c3 0xf3408580cd01c2)))) (q (q (q (w 0x3ae1c180ca8083 0x8b425b81eb010e 0x13dc0208305056a 0xf1401480210416) (w 0x2c400583ad065e 0x3841c283870a36 0x42c17b8485019a 0xcbc0874029879a)) (q (w 0x42c1bd800b0083 0xf02058c3cd090a 0xa405883870666 0x13da014c3cd0216) (w 0x78c0ab840d027e 0xeb417b80370196 0xb2058c51b06ae 0x143c04f8157015e))) (q (q (w 0x17c1ab81010162 0x6c428d8387095a 0x6bc0d2806101a2 0x9cc2668029033a) (w 0xa61e684850216 0x1214014823f0131 0xb610e80ba8053 0x97c0fe82490255)) (q (w 0x123422b81c9058e 0x1f426881db03da 0x6c28382610196 0x143c261810705ee) (w 0xb6085802d09ee 0xe14127814d0699 0x40c0ef402d805a 0x66a02fc35b00ee))))) (q (q (q (q (w 0x97c27b83a50272 0x11e4094815708ca 0x7f40fc842f08ae 0x123424584a303ee) (w 0x78c25d8159092a 0xeb402f80cb00fa 0xb41ad802b0a36 0xbdc29085070a1e)) (q (w 0xb626181070002 0x110c1a382890371 0xf5c1d28141036a 0x4a423282c704be) (w 0x122c251845708f2 0x94c0fe81f9091a 0xbdc03e81e302b2 0x146c0658357075a))) (q (q (w 0x6c29085070056 0x6a200dc2710002 0xcbc0d380d7004e 0x10c2c582750016) (w 0x140400d81af039e 0xa408384c3005a 0x2424283cd0216 0x51200dc0f5000a)) (q (w 0x9e1c2828f0332 0x7741d880ff018d 0xa6046835b0072 0x11d419982830289) (w 0x42c1c2819900c2 0x8840a780108057 0x42c25b808b0056 0xe4411e801e8023)))) (q (q (q (w 0x133411a850f0322 0x45404c827906f6 0x69c261814504e6 0xd241d2825108ca) (w 0xe041c48387068a 0x82c0f080870786 0x10bc207845708f2 0x1254246848b01a6)) (q (w 0x146c1ab8253027e 0x13dc1d881b30022 0x32c25b81e30116 0x42c00082f70a42) (w 0x81404684888023 0xe1428d8357027e 0x143a00fc1e70702 0x514014829f06ce))) (q (q (w 0x6641e38333086e 0x42c17b801f01a2 0x3fc04680ea803f 0x7c1058223099a) (w 0x51200fc2f70762 0x9d42c5839b0082 0xcc25681b1056a 0x146c129849507fa)) (q (w 0x1ec0f3822706ce 0xa608582f70196 0x2d407f82730999 0x1ec113851b075a) (w 0xe40f3810b05ee 0xa6014850f0196 0xa41ab82270a35 0x3d4008801f09ee))))))))) (q (q (q (q (q (q (q (w 0x6c24283cd0796 0x162c18482948023 0x11cc0cc829f028a 0x42c0d78385049e) (w 0xe1c14a8398803f 0x1ec0f280b48053 0x12b40f580350196 0x5141bd839b0566)) (q (w 0x98418481690052 0x42c18081af0a1e 0x2f400f851b075a 0xae0d782748053) (w 0x82c07f808d0705 0x841e2848909ee 0x512016c10b065e 0xeb4180802d0056))) (q (q (w 0x32c0d7858b0a36 0x90405e801f0052 0xa60a381d0803f 0xf341e5801f0a25) (w 0x71200fc4850022 0xc1406e402b82ee 0xa5c19f84a900a2 0x8640a284f703b6)) (q (w 0xcbc19981f70232 0x35c11882370646 0x151c26680fd00d6 0x6bc0c684c305ee) (w 0x51401d8154805b 0x162c013826f02d6 0x9e0d781cf00a2 0x13dc0b1812503d9)))) (q (q (q (w 0x52201ac21d01da 0xbdc01a8231030e 0x9c13084c300fa 0xd60d7818d0056) (w 0x7b4092824102c9 0x3c05284f702aa 0xbdc13080350092 0xac01384c300fa)) (q (w 0x15ea013c1af031a 0xa7c0cc81450666 0xb40138385049e 0x634289810b020e) (w 0x6bc00f80cb096e 0xf34242801b0022 0x6e0e7818a8023 0x3a008c01102dd))) (q (q (w 0x1e006800b000e 0x3a005c20102fd 0x9a2006c03f0092 0x262007c1d5025e) (w 0x7e10e81570052 0x162c13a80df000d 0x1a013c1cf035e 0x1e1c281990486)) (q (w 0x6bc1c2824f053e 0xc9c00c844c8053 0xb610e82168033 0xa9a01ac1b30341) (w 0x7fc051403b8482 0x1c030829e8083 0xc6c2884007870a 0x6c10840438a4e))))) (q (q (q (q (w 0x105407c837f0226 0x84c05f801701aa 0x32407183350446 0x2341fd83e70996) (w 0x5e42948423010e 0x149c10083c9054a 0x1d408181af0086 0x92c0ec81b30982)) (q (w 0xacc02a80648037 0x1140108109004a 0xac08d81d30122 0xf2429480e9043a) (w 0x13d429381af0172 0x73200dc4b50036 0xcfa010c52704e6 0x844155806301e2))) (q (q (w 0x9625580ff0a1a 0x1444229801300e1 0x940e78167005e 0x49409b81430346) (w 0xf740e084910832 0xfbc2388117082e 0x83c2a58457084e 0xfd41fc83fd0416)) (q (w 0x7dc0fd81ff07ee 0x10c04480c300fe 0x6bc11785030a3a 0x23407f81d90366) (w 0x14a40148519076e 0x1ec28840138792 0x8412584cb0026 0x4e293801b096a)))) (q (q (q (w 0x13d40e68029003d 0x4e00d85270026 0x4e009819509f9 0x149c10081c90a21) (w 0x143401c80c907ee 0x6e03a81030086 0xe6c00fc109021d 0xad40d8836704ea)) (q (w 0x861fb80330956 0xf2429485110392 0x13f400d85270402 0x1d400985730086) (w 0x92c0ca84b50982 0xccc2c1401b896a 0x45c1918192804b 0x7dc27a821d078a))) (q (q (w 0x9240e4847100b2 0x61422983f707fa 0x14a413984cb01fe 0x144403d85270792) (w 0x15cc28e804309fa 0x143401c84f90036 0x6e0ca84b50026 0x4940b0801f0685)) (q (w 0xb1c1d482450942 0x10c2a584570586 0x1ec010836700f6 0x92c29383c90a52) (w 0x15cc25a84fd0a22 0x4e0ca801b0026 0x47a00dc0930981 0x9540d5401f8666)))))) (q (q (q (q (q (w 0x91c1d2801d068e 0x116c16384650492 0x5fc214847b0846 0x1f41db81b30392) (w 0x804293401d85ea 0x14d409f8359003a 0x5b401f8154803b 0x131401d402182ca)) (q (w 0x108c191810908da 0x49409881c301ae 0x4c02182410042 0x8040d784f50366) (w 0x132c07e85270056 0x13f400981af0a8e 0x7417a84c100fa 0x146411d85290a22))) (q (q (w 0x1434260851d0086 0xd74003401d89ea 0x149c003c3c90a52 0x132a00ec4fd003a) (w 0x4c0e380e70172 0x13f400e850d0a22 0x9c0ba401d832a 0x4d2010c4fd003a)) (q (w 0x4cc0b080dd002a 0x21c012811d082a 0x109c0db81e10416 0xd9c293800b083e) (w 0x13d429a83b70a22 0x13f401081750116 0x4c00e83050982 0x5d2005c1950a32)))) (q (q (q (w 0x740058265025a 0x8ec0c685288017 0x2c0098015835e 0x95400c401d89fa) (w 0x9dc19f824704b6 0x115c224846d031e 0xd64214842b085a 0x6608082ab006e)) (q (w 0x57401a81290005 0xcfc238840f07d2 0x78404d80ef012e 0xaac0808019036e) (w 0x6cc09f8359006e 0x6c40c64003876e 0x35a001c0030956 0xbd4001401980ae))) (q (q (w 0x13d429a85270a22 0x14a413984cb021a 0x13f408a801d0476 0x147428180430592) (w 0x14640058013017a 0x2a001c1950a1a 0xdd200ec013009e 0x8c079829f0266)) (q (w 0x4f4067850500da 0x4740418415003a 0x4541828271003e 0x2c0ba84fd0026) (w 0xcbc00c401d8006 0x81c040804b0396 0x9cc00e80a7015e 0x2c27e811502ea))))) (q (q (q (q (w 0x6540098003060a 0x65427e8527000e 0x8ac0c085288007 0x13d40ec8078800f) (w 0xc28a8001096a 0x146411385288017 0x1ec18d821f04c6 0xc28a8001096a)) (q (w 0x143427e85110016 0x67c19183c48017 0xdbc22a85290a66 0x12d403d831b02be) (w 0x145412b8001056e 0x7bc28685190006 0x2c04a84f50436 0x144427e8515096a))) (q (q (w 0x13f400180070006 0x76403c8000800f 0x2e25a84f50a22 0x144417382150035) (w 0x13d40d981d90a4e 0x13f425a80030a2a 0x5c13a84148027 0x14540fa85290426)) (q (w 0x6bc00185110436 0x5e27e8013000e 0xa74071830f0515 0x80401880e50276) (w 0x100c18d8103018a 0xff4019845708d6 0x422e83e90082 0x1154299834100f6)))) (q (q (q (w 0x617682b702be 0x3dc02d80990159 0x11c01e80b301b2 0x6c408980010982) (w 0xff401984ab056a 0x144403d815f08ba 0x140c28c80170ae6 0x86c00382710a3a)) (q (w 0x12d417684fd0026 0x13f40de80030a2a 0x1ec05b40018026 0x23c29885270a22) (w 0x132c19684b505da 0x600185150002 0x1e001800b0a29 0x149c00382270399))) (q (q (w 0x1442000c4fd0002 0x2003c52903ea 0x4fc0f44001832a 0x5d2005c1b303ae) (w 0x40d780138a8e 0x8dc0c4806a802f 0x12ac08c80c100d2 0x11a419f82a90556)) (q (w 0x60428c81f10a66 0x1454112850d035e 0x93c1c282388033 0x7c416885190742) (w 0x11ac234849f0a66 0x12ac27882ab067e 0x64006804d014a 0x418f80fd02ea))))))) (q (q (q (q (q (w 0xcb4112850d035e 0xc28a80170996 0x6400a84c08033 0x1c28a40158002) (w 0x9640bd40078006 0xb84232807d08ba 0x130418f8511056e 0x132c196817504ce)) (q (w 0x73c0b681250026 0x14540d7801500a2 0x149c27e80010006 0x5600584f48027) (w 0x14a200cc2e10a21 0x6e191832b0246 0x6cc11481810a31 0x7628680030a2a))) (q (q (w 0x95c1ac817d0029 0xcac00d85290a32 0x5600080030a2a 0x95c1ac820903e1) (w 0x12ac28c80370556 0x14a42a381b100c2 0x143400080150456 0x560018515044a)) (q (w 0x12aa00dc1b10059 0x13d4224801b00de 0xd640f8800b08c6 0x894286800104ae) (w 0x72005c0030a2a 0x89c27a401b83ae 0x14a400585190036 0x54265832d0456)))) (q (q (q (w 0x2e0018515044a 0x6cc00ac2150a21 0x5f426084f50a6a 0xcb429484cb0126) (w 0x400185150656 0x60c15b85108037 0x6cc0018515027e 0x75c00a401d83ae)) (q (w 0x5600185150366 0x5427a80ab00cd 0x24c2a384c1035a 0x5611585290002) (w 0x130418f85770a21 0x6c00185150a62 0x146400e84f504ba 0x11c200ec01b0002))) (q (q (w 0x106c19f820b02e2 0xad42608105063e 0x63427a85350552 0x65c030822708e6) (w 0x14a400a84cb003a 0xc28a801b0456 0x6400582710002 0xc28a85270026)) (q (w 0x5c27e400b89fa 0xcfc1a981ba8027 0x61c18f82ab02da 0x3ec00681370956) (w 0x19c01681530982 0x3a410e80a50b1a 0x146411d852904ce 0x13d419680870002))))) (q (q (q (q (w 0x6bc0018515013a 0x340a581d4801b 0x4c265809d09ea 0x145428682250a4e) (w 0x2c04384fd0006 0x2940078066801b 0x132c04e84f5000e 0x6bc0e7816d002e)) (q (w 0xc28a800d00a2 0x2c04384fd0002 0xd641018446800f 0xc8c155803704ae) (w 0x12ac0f9851901f2 0x2840d880f300c2 0x4440ba85470446 0x21c000809d0996))) (q (q (w 0xc28a82250a1a 0x340df84f4801b 0x1c005808709fa 0x1404280a8800f) (w 0x7cc22f805d0012 0x2840d880f3034a 0x4442a382130126 0x27409084f4800b)) (q (w 0x1c0ba80050996 0xc28a800b010e 0x132a002c4fd0002 0x1e191832d07d6) (w 0x260bd80730305 0x13f4029822301b5 0x132c04e80088017 0xadc170831b0016)))) (q (w 0x13d427881b30a22 0x99c003810d0a6a 0x804260811502ea 0x13f400281f70a4e) (w 0x400185150a3a 0x658011032a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2545355 : (runProg 5 (evenMask 217) (s2545355,get4 s2545355 0) p2545355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h64 h81 h92 h112 h114 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2545355 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1519,Z3456,(R u1 Z5 1)⟩,⟨Z486,Z1855,Z3823,Z486⟩,⟨(R u48 Z786 48),(R u48 Z2242 48),Z4078,(R u48 Z786 48)⟩,⟨(R u21 Z1078 21),Z2806,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1588,Z3564,(R u1 Z104 1)⟩,⟨Z533,(R u37 Z1971 37),Z3875,Z533⟩,⟨(R u21 (R u1 Z847 1) 21),Z2348,(R Z4158 u126 126),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1194,(R u57 Z2924 57),Z1194,Z1194⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1678 1) 37),Z3641,Z176⟩,⟨Z567,(R Z2138 u58 58),(R Z3958 u124 124),Z567⟩,⟨Z946,(R Z2511 u50 50),Z946,Z946⟩,⟨(R Z1312 u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩,⟨⟨(R Z352 u69 69),Z1788,Z3718,(R Z352 u69 69)⟩,⟨Z671,(R u48 Z2224 48),(R Z4032 u126 126),Z671⟩,⟨Z1015,(R u114 Z2677 114),Z1015,Z1015⟩,⟨Z1408,Z3327,Z1408,Z1408⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1551 u90 90) u126 126),Z3500,(R u65 Z25 65)⟩,⟨Z515,(R u37 Z1873 37),Z3854,Z515⟩,⟨(R u48 Z796 48),(R (R (R Z2275 u106 106) u112 112) u124 124),(R Z4100 u126 126),(R u48 Z796 48)⟩,⟨(R u85 Z1110 85),(R u120 Z2841 120),(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1597,Z3574,(R u65 Z129 65)⟩,⟨Z543,Z2011,Z3897,Z543⟩,⟨Z897,(R u48 Z2387 48),(R Z4166 u124 124),Z897⟩,⟨(R u120 Z1221 120),(R u57 Z2928 57),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨Z181,Z1727,Z3656,Z181⟩,⟨Z591,Z2170,Z3975,Z591⟩,⟨Z970,Z2619,Z970,Z970⟩,⟨Z1363,(R u64 (R u48 Z3267 48) 64),Z1363,Z1363⟩⟩,⟨⟨Z405,Z1808,Z3758,Z405⟩,⟨Z723,(R u48 Z2228 48),(R (R Z4047 u90 90) u124 124),Z723⟩,⟨(R Z1039 u92 92),(R u120 (R u114 Z2686 114) 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1447,Z3339,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1577,Z3517,(R u1 Z39 1)⟩,⟨Z520,(R u101 Z1895 101),Z3862,Z520⟩,⟨Z809,(R u37 Z2287 37),(R (R Z4121 u106 106) u124 124),Z809⟩,⟨(R u21 Z1133 21),(R u120 Z2895 120),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z155,(R (R Z1654 u92 92) u128 128),Z3602,Z155⟩,⟨Z548,(R u120 Z2049 120),Z3924,Z548⟩,⟨(R u114 Z922 114),Z2424,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u120 Z1228 120),(R u57 Z3003 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z187,Z1765,Z3670,Z187⟩,⟨(R Z614 u92 92),Z2193,(R Z4011 u124 124),(R Z614 u92 92)⟩,⟨(R Z984 u81 81),(R Z2645 u123 123),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u64 (R u48 Z3283 48) 64),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z463,Z1818,Z3764,Z463⟩,⟨Z744,Z2232,Z4055,Z744⟩,⟨(R u21 Z1046 21),(R u37 (R u21 Z2719 21) 37),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u21 Z1467 21),Z3424,(R u21 Z1467 21),(R u21 Z1467 21)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1584,Z3545,(R u65 Z70 65)⟩,⟨Z528,(R u37 Z1908 37),Z3868,Z528⟩,⟨Z820,(R u48 Z2340 48),(R Z4151 u124 124),Z820⟩,⟨(R u85 Z1156 85),(R (R u120 Z2910 120) u128 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z161,(R (R Z1658 u92 92) u128 128),Z3613,Z161⟩,⟨Z557,(R u57 Z2070 57),Z3939,Z557⟩,⟨Z941,(R u64 (R u48 Z2438 48) 64),Z941,Z941⟩,⟨Z1256,(R u57 Z3015 57),Z1256,Z1256⟩⟩,⟨⟨Z331,Z1774,Z3710,Z331⟩,⟨Z645,(R Z2218 u105 105),Z4019,Z645⟩,⟨Z990,Z2657,Z990,Z990⟩,⟨Z1397,Z3321,Z1397,Z1397⟩⟩,⟨⟨Z474,Z1844,Z3784,Z474⟩,⟨Z773,(R u48 Z2236 48),Z4064,Z773⟩,⟨(R u85 Z1062 85),(R (R Z2776 u50 50) u56 56),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1506,Z3436,Z1506,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1524,Z3458,(R (R u1 Z18 1) u5 5)⟩,⟨Z496,Z1867,Z3825,Z496⟩,⟨(R u48 Z790 48),Z2243,(R Z4097 u124 124),(R u48 Z790 48)⟩,⟨(R u21 Z1081 21),(R Z2830 u56 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1589,Z3569,(R u65 Z118 65)⟩,⟨Z534,(R u101 Z1985 101),Z3876,Z534⟩,⟨(R u21 (R u1 Z849 1) 21),Z2382,(R Z4159 u126 126),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1204 u56 56),(R u57 Z2925 57),(R Z1204 u56 56),(R Z1204 u56 56)⟩⟩,⟨⟨Z177,(R u101 (R u65 Z1698 65) 101),Z3644,Z177⟩,⟨Z588,(R Z2140 u58 58),(R Z3959 u126 126),Z588⟩,⟨Z956,(R u114 (R Z2590 u113 113) 114),Z956,Z956⟩,⟨(R Z1313 u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩,⟨⟨Z378,Z1796,Z3721,Z378⟩,⟨Z694,Z2225,(R Z4034 u90 90),Z694⟩,⟨(R Z1036 u92 92),(R u120 Z2679 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1409,Z3328,Z1409,Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1553,Z3501,(R u65 Z27 65)⟩,⟨Z516,(R u37 (R Z1888 u5 5) 37),Z3858,Z516⟩,⟨Z804,(R u37 Z2278 37),Z4104,Z804⟩,⟨(R u21 Z1130 21),Z2849,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1598,Z3577,(R u65 Z130 65)⟩,⟨Z544,(R u48 Z2029 48),(R Z3915 u124 124),Z544⟩,⟨(R Z906 u50 50),(R u48 Z2388 48),(R Z4167 u126 126),(R Z906 u50 50)⟩,⟨Z1222,(R (R u57 Z2929 57) u58 58),Z1222,Z1222⟩⟩,⟨⟨Z182,(R Z1735 u50 50),Z3661,Z182⟩,⟨Z595,Z2188,(R Z3978 u124 124),Z595⟩,⟨Z971,(R (R Z2641 u113 113) u123 123),Z971,Z971⟩,⟨Z1364,(R u64 (R u48 Z3270 48) 64),Z1364,Z1364⟩⟩,⟨⟨(R u1 Z408 1),Z1813,Z3759,(R u1 Z408 1)⟩,⟨Z730,(R u48 Z2229 48),(R (R Z4048 u90 90) u126 126),Z730⟩,⟨(R Z1040 u92 92),(R u120 Z2692 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u21 Z1449 21),Z3341,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1580,Z3521,(R u1 Z45 1)⟩,⟨Z521,(R u101 (R Z1904 u69 69) 101),Z3863,Z521⟩,⟨Z811,(R u37 Z2291 37),(R (R Z4122 u106 106) u126 126),Z811⟩,⟨(R u21 Z1140 21),(R (R u120 Z2906 120) u128 128),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨Z158,(R (R Z1655 u92 92) u128 128),Z3604,Z158⟩,⟨Z550,(R u120 Z2053 120),Z3928,Z550⟩,⟨(R u114 Z925 114),Z2425,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R u57 Z1239 57),(R u57 Z3011 57),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z284,Z1770,Z3694,Z284⟩,⟨(R Z616 u92 92),Z2194,(R Z4013 u126 126),(R Z616 u92 92)⟩,⟨(R Z985 u81 81),Z2647,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3317,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z469,Z1819,Z3769,Z469⟩,⟨Z748,Z2233,Z4059,Z748⟩,⟨(R u21 Z1057 21),(R u37 (R u21 Z2720 21) 37),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u85 Z1481 85),Z3427,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨Z88,Z1585,Z3559,Z88⟩,⟨Z529,(R u37 Z1910 37),Z3871,Z529⟩,⟨(R Z825 u112 112),(R u48 Z2341 48),(R Z4152 u126 126),(R Z825 u112 112)⟩,⟨(R u85 Z1166 85),(R (R u120 Z2911 120) u128 128),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z163,(R u37 (R u1 Z1666 1) 37),Z3620,Z163⟩,⟨Z558,(R u57 Z2074 57),Z3940,Z558⟩,⟨Z943,(R u48 Z2439 48),Z943,Z943⟩,⟨Z1296,(R Z3076 u58 58),Z1296,Z1296⟩⟩,⟨⟨Z334,Z1775,Z3713,Z334⟩,⟨Z647,(R (R Z2219 u105 105) u123 123),Z4020,Z647⟩,⟨Z1011,Z2667,Z1011,Z1011⟩,⟨Z1398,Z3322,Z1398,Z1398⟩⟩,⟨⟨Z475,Z1845,Z3786,Z475⟩,⟨Z777,Z2238,Z4073,Z777⟩,⟨(R u85 Z1066 85),(R u120 (R u114 Z2791 114) 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1507,Z3437,Z1507,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1529,Z3467,(R u65 Z19 65)⟩,⟨(R (R Z510 u90 90) u106 106),Z1868,Z3830,(R (R Z510 u90 90) u106 106)⟩,⟨(R u48 Z792 48),Z2258,(R Z4098 u124 124),(R u48 Z792 48)⟩,⟨(R u85 Z1103 85),(R u120 Z2837 120),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1592,Z3570,(R u65 Z125 65)⟩,⟨Z541,(R u101 Z1995 101),Z3881,Z541⟩,⟨Z883,(R u48 Z2383 48),Z4160,Z883⟩,⟨(R u120 Z1217 120),(R u57 Z2926 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z179,Z1712,Z3651,Z179⟩,⟨Z589,(R Z2141 u58 58),Z3965,Z589⟩,⟨Z962,Z2616,Z962,Z962⟩,⟨(R Z1314 u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩,⟨⟨Z402,Z1799,Z3722,Z402⟩,⟨Z697,Z2226,(R Z4035 u90 90),Z697⟩,⟨(R Z1037 u92 92),(R u120 Z2680 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1410,Z3331,Z1410,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1565,Z3512,(R u65 Z32 65)⟩,⟨Z518,(R u101 Z1889 101),Z3859,Z518⟩,⟨Z805,(R u37 Z2284 37),(R Z4111 u124 124),Z805⟩,⟨(R u21 Z1131 21),(R u120 Z2888 120),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z139,Z1599,Z3578,Z139⟩,⟨Z546,(R Z2034 u56 56),(R Z3916 u126 126),Z546⟩,⟨(R Z908 u50 50),(R u48 Z2389 48),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u120 Z1223 120),(R u57 Z3001 57),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z184,(R u114 Z1750 114),Z3665,Z184⟩,⟨(R Z612 u92 92),Z2191,(R Z3979 u126 126),(R Z612 u92 92)⟩,⟨Z972,(R (R Z2642 u113 113) u123 123),Z972,Z972⟩,⟨Z1365,(R u64 (R u48 Z3276 48) 64),Z1365,Z1365⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1814,Z3762,(R (R Z455 u89 89) u105 105)⟩,⟨Z734,(R u48 Z2230 48),(R Z4049 u90 90),Z734⟩,⟨(R Z1041 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u21 Z1456 21),Z3351,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1582,Z3522,(R u65 Z64 65)⟩,⟨Z522,Z1905,Z3864,Z522⟩,⟨Z815,(R u101 Z2311 101),(R Z4130 u124 124),Z815⟩,⟨(R u21 Z1141 21),(R (R u120 Z2907 120) u128 128),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨Z159,(R Z1656 u128 128),Z3609,Z159⟩,⟨Z554,(R u120 Z2056 120),(R Z3937 u124 124),Z554⟩,⟨(R (R Z930 u81 81) u90 90),Z2427,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u57 Z1242 57),(R u57 Z3013 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z286,Z1771,Z3707,Z286⟩,⟨Z618,Z2195,(R Z4017 u90 90),Z618⟩,⟨(R Z988 u81 81),Z2655,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3318,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z471,Z1822,Z3773,Z471⟩,⟨Z768,(R u48 Z2234 48),(R Z4062 u124 124),Z768⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R u85 Z2742 85) 101),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3432,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1586,Z3560,(R u1 Z102 1)⟩,⟨Z531,(R u37 Z1915 37),Z3872,Z531⟩,⟨(R u21 (R u1 Z836 1) 21),(R u48 Z2342 48),(R Z4156 u124 124),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R u57 Z2921 57),Z1182,Z1182⟩⟩,⟨⟨Z174,(R u37 (R u1 Z1672 1) 37),Z3632,Z174⟩,⟨Z565,(R u57 Z2080 57),Z3946,Z565⟩,⟨Z944,(R u64 (R u48 Z2451 48) 64),Z944,Z944⟩,⟨(R Z1310 u58 58),Z3129,(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩,⟨⟨(R Z349 u69 69),Z1782,Z3715,(R Z349 u69 69)⟩,⟨Z650,(R (R Z2220 u105 105) u123 123),Z4028,Z650⟩,⟨Z1013,(R u120 (R u114 Z2674 114) 120),Z1013,Z1013⟩,⟨Z1403,Z3323,Z1403,Z1403⟩⟩,⟨⟨Z478,Z1849,Z3792,Z478⟩,⟨(R u48 Z781 48),Z2239,(R Z4076 u124 124),(R u48 Z781 48)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 (R u114 Z2792 114) 120),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1517,Z3439,Z1517,Z1517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1540,Z3495,(R u65 Z23 65)⟩,⟨Z512,Z1870,Z3833,Z512⟩,⟨(R u48 Z795 48),(R (R (R Z2270 u106 106) u112 112) u124 124),(R Z4099 u126 126),(R u48 Z795 48)⟩,⟨(R u85 Z1107 85),(R u120 Z2840 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1595,Z3572,(R u65 Z128 65)⟩,⟨Z542,(R u101 Z1999 101),Z3896,Z542⟩,⟨Z894,(R u48 Z2386 48),(R (R Z4165 u124 124) u126 126),Z894⟩,⟨Z1219,(R u57 Z2927 57),Z1219,Z1219⟩⟩,⟨⟨Z180,Z1723,Z3652,Z180⟩,⟨Z590,(R Z2143 u58 58),Z3966,Z590⟩,⟨Z967,Z2618,Z967,Z967⟩,⟨Z1341,(R (R Z3261 u125 125) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z404,Z1800,Z3756,Z404⟩,⟨Z718,Z2227,(R Z4044 u90 90),Z718⟩,⟨Z1038,(R u120 (R u114 Z2685 114) 120),Z1038,Z1038⟩,⟨Z1414,Z3337,Z1414,Z1414⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1570,Z3515,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z519,(R u101 Z1892 101),Z3861,Z519⟩,⟨Z806,(R u37 Z2285 37),(R Z4112 u126 126),Z806⟩,⟨(R u21 Z1132 21),(R u120 Z2892 120),(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨Z141,Z1606,Z3579,Z141⟩,⟨Z547,(R u120 Z2043 120),(R Z3923 u90 90),Z547⟩,⟨Z921,Z2420,Z921,Z921⟩,⟨(R u120 Z1226 120),(R u57 Z3002 57),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z185,(R u114 Z1754 114),Z3668,Z185⟩,⟨Z613,Z2192,Z3980,Z613⟩,⟨(R Z983 u81 81),(R (R Z2644 u113 113) u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u64 (R u48 Z3280 48) 64),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z459,Z1817,Z3763,Z459⟩,⟨Z743,Z2231,Z4050,Z743⟩,⟨(R u21 Z1044 21),(R u37 (R u21 Z2716 21) 37),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u21 Z1462 21),Z3395,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1583,Z3524,(R u65 Z69 65)⟩,⟨Z524,(R u37 Z1906 37),Z3866,Z524⟩,⟨Z817,(R u48 Z2330 48),(R Z4131 u126 126),Z817⟩,⟨(R u21 Z1144 21),(R (R u120 Z2909 120) u128 128),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z160,(R (R Z1657 u92 92) u128 128),Z3610,Z160⟩,⟨Z555,(R u57 Z2067 57),(R Z3938 u126 126),Z555⟩,⟨Z936,Z2428,Z936,Z936⟩,⟨(R u57 Z1245 57),(R u57 Z3014 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z290,Z1773,Z3708,Z290⟩,⟨(R Z643 u5 5),(R (R Z2217 u105 105) u123 123),Z4018,(R Z643 u5 5)⟩,⟨Z989,Z2656,Z989,Z989⟩,⟨Z1396,Z3319,Z1396,Z1396⟩⟩,⟨⟨Z472,Z1843,Z3774,Z472⟩,⟨Z771,(R u48 Z2235 48),(R Z4063 u126 126),Z771⟩,⟨(R u85 Z1060 85),Z2753,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1500,Z3433,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1587,Z3563,(R u1 Z103 1)⟩,⟨Z532,(R u101 Z1934 101),Z3874,Z532⟩,⟨(R u21 (R u1 Z842 1) 21),(R u48 Z2345 48),(R Z4157 u124 124),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1188,(R u57 Z2922 57),Z1188,Z1188⟩⟩,⟨⟨Z175,(R u37 (R u1 Z1677 1) 37),Z3639,Z175⟩,⟨Z566,Z2135,(R Z3950 u106 106),Z566⟩,⟨Z945,(R u48 Z2457 48),Z945,Z945⟩,⟨(R Z1311 u58 58),(R Z3183 u58 58),(R Z1311 u58 58),(R Z1311 u58 58)⟩⟩,⟨⟨(R Z350 u69 69),Z1787,Z3716,(R Z350 u69 69)⟩,⟨(R Z670 u69 69),(R (R Z2222 u105 105) u123 123),(R Z4031 u124 124),(R Z670 u69 69)⟩,⟨Z1014,(R u114 Z2676 114),Z1014,Z1014⟩,⟨Z1404,Z3325,Z1404,Z1404⟩⟩,⟨⟨Z479,Z1854,Z3816,Z479⟩,⟨(R u48 Z784 48),(R u48 Z2241 48),(R Z4077 u126 126),(R u48 Z784 48)⟩,⟨(R u21 Z1077 21),(R u120 Z2795 120),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1518,Z3445,Z1518,Z1518⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2545355 ok2545355)
