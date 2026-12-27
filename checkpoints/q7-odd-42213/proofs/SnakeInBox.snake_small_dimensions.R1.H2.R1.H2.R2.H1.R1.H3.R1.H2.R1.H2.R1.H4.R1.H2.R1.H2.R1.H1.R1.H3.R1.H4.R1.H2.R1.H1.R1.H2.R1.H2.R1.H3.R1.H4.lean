import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2696085 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 97318121824393) (lf 6375989319) (lf 974947)) (node (node (lf 9961593105863934074886) (lf 11274838056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 12618104422856315822150) (lf 14020088509751603462204)) (node (node (lf 2214797333) (lf 131955757547606) (lf 2214797333) (lf 2214797333)) (lf 68723839311917) (lf 1843297) (lf 3506485)) (node (lf 123708011454623) (lf 1630403) (lf 15638257833) (lf 3309935))) (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (lf 1532077) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 1269907) (lf 123157382692916) (lf 1269907) (lf 1269907)) (lf 3959840787) (lf 1810525) (lf 17249050865)) (node (node (lf 1286173) (lf 138553901154406) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 1153045214564843680) (lf 3162439)) (node (lf 417827) (lf 56630687948871) (lf 1958123) (lf 3219847))) (node (node (node (lf 1122439) (lf 131951999451166) (lf 1122439) (lf 1122439)) (lf 11611185293) (lf 14430150867) (lf 16980549845)) (node (node (lf 117110136283283) (lf 131954281152576) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 10551960982613844549658) (lf 106115691405471) (lf 125909316706469) (lf 3473749)) (node (lf 99517145063557) (lf 127556637982856) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 92919001325701) (lf 15033172003) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 102762974726246480931749908) (lf 8389615707)) (node (node (lf 1253523) (lf 16107724912) (lf 1253523) (lf 1253523)) (lf 4094124083) (lf 6510338135) (lf 3227941)) (node (lf 35736342732825) (lf 141300197744817) (lf 1071984270166999206) (lf 3514795)) (node (lf 11342766215) (lf 7315529805) (lf 13577312605488510992464) (lf 86871619387416)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 7449731087) (lf 1007699)) (node (node (lf 44533509398543) (lf 123156577386536) (lf 44533509398543) (lf 44533509398543)) (lf 106114751766673) (lf 53332287348821) (lf 9445872513900345131228)) (node (node (lf 10805780617) (lf 15033262176) (lf 10805780617) (lf 10805780617)) (lf 68723570810909) (lf 53332555735073) (lf 3178813)) (node (lf 106113677893777) (lf 55531042086981) (lf 15638241449) (lf 3441009))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 15101206733) (lf 2007157)) (node (node (lf 29139004465171) (lf 15772057652) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 68725718605909) (lf 17248952513)) (node (node (lf 85837127663781805736230924) (lf 16913358972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 15504023779) (lf 3162443)) (node (lf 1466531) (lf 14430101703) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 1368199) (lf 12080021539) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 14698569875) (lf 16443416757)) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319459988) (lf 123709890928845) (lf 3358995)) (node (lf 8191210140627843104910) (lf 12819325087) (lf 8707908163813707907236) (lf 3424599)) (node (lf 125906229502117) (lf 1695949) (lf 7584211023) (lf 98965710602256))) (node (node (node (lf 10268844169) (lf 15435874339) (lf 10268844169) (lf 10268844169)) (lf 62126769446959) (lf 1098999269653364884) (lf 16980599003)) (node (node (lf 14429708441) (lf 123159530176596) (lf 14429708441) (lf 14429708441)) (lf 16845873339) (lf 6376087639) (lf 3408169)) (node (lf 35736342700049) (lf 141300197630113) (lf 1908841) (lf 3424613)) (node (lf 15503581351) (lf 14027432133) (lf 141303419363537) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 16040714439) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 15771959336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 1794139) (lf 9335178535360133824700)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 12986944728738600452128) (lf 3408193)) (node (lf 123705863905425) (lf 14295867589) (lf 16175145129) (lf 3359091))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 15101206673) (lf 7852564565)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 29140480991253) (lf 68725987057749) (lf 3187075)) (node (lf 121508719730837) (lf 9298023808194401632412) (lf 59930162520101) (lf 3293515)) (node (lf 55528894308389) (lf 14430036103) (lf 68727060930605) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 548899) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 48933972369477) (lf 17248985321)) (node (node (lf 117108525670533) (lf 15301640259) (lf 117108525670533) (lf 117108525670533)) (lf 12752142502) (lf 139103053652125) (lf 3244315)) (node (lf 35736342749213) (lf 35738356260913) (lf 61029942616135) (lf 3391835)) (node (lf 8412526037914533249156) (lf 1794255) (lf 110620845065368920025317422) (lf 117657408552976))) (node (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446957) (lf 1761367) (lf 68727732019293)) (node (node (lf 1302675) (lf 15772319828) (lf 1302675) (lf 1302675)) (lf 35738222026781) (lf 6375989279) (lf 3244331)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 62129454227497) (lf 3359079)) (node (lf 26940786663461) (lf 14832738501) (lf 9445818464107210014928) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 483363) (lf 53331750412305) (lf 2007251)) (node (node (lf 1812111379) (lf 12080144436) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 14832853203) (lf 1720442135784439870)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 141302345490593) (lf 3178821)) (node (lf 8265006124671624773776) (lf 14295801989) (lf 909419) (lf 3539315))) (node (node (node (lf 2617368583) (lf 125354929586206) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 1728595) (lf 2007269)) (node (node (lf 86321931657363) (lf 125357211287616) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025196665124454420) (lf 68725987057693) (lf 3326211)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 107598678076773038304280612) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 15638077577) (lf 139104127590605) (lf 3473791))) (node (node (node (lf 11342520455) (lf 14227767331) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 102762974726248130400632900) (lf 2097384)) (node (node (lf 7822122132367603810436) (lf 1925187) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4362412057) (lf 1826911) (lf 3522845)) (node (lf 53328528793625) (lf 4362575905) (lf 108203214782563847118569510) (lf 3375457)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 62129856946257) (lf 15771762704))) (node (node (node (lf 918828892453707908) (lf 16912449571) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446929) (lf 103367511432038939215151174) (lf 14020088513050675347516)) (node (node (lf 1761439) (lf 125358687682646) (lf 1761439) (lf 1761439)) (lf 68723570860061) (lf 1008928926708973774) (lf 3375413)) (node (lf 88521357598865) (lf 581699) (lf 16175145191) (lf 3506535)) (node (lf 3288670245) (lf 1695823) (lf 1007733) (lf 126454038577176))))) (node (node (node (node (node (lf 286727) (lf 86871887822876) (lf 286727) (lf 286727)) (lf 128104984289447) (lf 7449731143) (lf 974931)) (node (node (lf 87420906365063) (lf 13087604776) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607919) (lf 12618104422856248672326) (lf 141304224768221)) (node (node (lf 10330573015638421438472) (lf 138552827412566) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723839311901) (lf 53332690051153) (lf 3522869)) (node (lf 88521223381137) (lf 1728707) (lf 16175145189) (lf 3342703))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 15101206735) (lf 1859763)) (node (node (lf 1728659) (lf 125356405981236) (lf 1728659) (lf 1728659)) (lf 1482931) (lf 53332555817045) (lf 17249050849)) (node (node (lf 51129237069845) (lf 16107044971) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472877) (lf 1153045214430625952) (lf 3211591)) (node (lf 811043) (lf 56630687883271) (lf 1925347) (lf 3375485))) (node (node (node (lf 11208302727) (lf 138549069316126) (lf 11208302727) (lf 11208302727)) (lf 15906218149) (lf 14698586323) (lf 16980549813)) (node (node (lf 86321931657349) (lf 138551351017536) (lf 86321931657349) (lf 86321931657349)) (lf 1098981675319574692) (lf 139103322218715) (lf 3547567)) (node (lf 10551960982613844549646) (lf 12953575599) (lf 128108474179749) (lf 3490133)) (node (lf 125906229469349) (lf 127557309087880) (lf 7584211047) (lf 86871082516496))) (node (node (node (lf 10268778629) (lf 15033720928) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 102762974726248130400518164) (lf 8389615675)) (node (node (lf 14429659283) (lf 16912449603) (lf 14429659283) (lf 14429659283)) (lf 94905178124558541550665754) (lf 53332690001951) (lf 3227943)) (node (lf 53328528777241) (lf 141300197744801) (lf 1044962122311188646) (lf 3539297)) (node (lf 15503532199) (lf 6241755205) (lf 13577312605488510992432) (lf 10200834072)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 14027448519) (lf 1007667)) (node (node (lf 26939175837705) (lf 125355600674856) (lf 26939175837705) (lf 26939175837705)) (lf 132504104607917) (lf 48934106603545) (lf 9445872513900345131196)) (node (node (lf 87971199090824) (lf 15772418144) (lf 87971199090824) (lf 87971199090824)) (lf 68723570745373) (lf 12986944728738600517712) (lf 3211583)) (node (lf 123705863938193) (lf 55531042021381) (lf 15638241449) (lf 3457393))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 1532067) (lf 16174948557) (lf 8389566565)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 4094074931) (lf 51133398294557) (lf 17248821441)) (node (node (lf 121506840682645) (lf 138554572243056) (lf 121506840682645) (lf 121506840682645)) (lf 139100905971869) (lf 8634112179769926238370) (lf 3195211)) (node (lf 1859747) (lf 15503843527) (lf 62129722662989) (lf 3473789))) (node (node (node (lf 1630343) (lf 12080930868) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 8043744303020015894674) (lf 974951)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 1564851) (lf 139103322218709) (lf 3375385)) (node (lf 1318945) (lf 12819226783) (lf 9003056068993060733092) (lf 3473751)) (node (lf 125906229436549) (lf 1679555) (lf 7584210991) (lf 105562780467216))) (node (node (node (lf 11342585993) (lf 15436374118) (lf 11342585993) (lf 11342585993)) (lf 62125695688721) (lf 1098995421161226388) (lf 16980598971)) (node (node (lf 1253511) (lf 125358553464916) (lf 1253511) (lf 1253511)) (lf 9224227824150620029082) (lf 6376087583) (lf 3522857)) (node (lf 53328528744465) (lf 869299194305052832) (lf 62129454243941) (lf 3457381)) (node (lf 15503515783) (lf 14832771277) (lf 141303419363505) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (lf 385069) (lf 13893165199) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252850316) (lf 131952670539816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7084346957107568115856) (lf 6376104027) (lf 9445872510601273245884)) (node (node (lf 50029859676187) (lf 15301697636) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472891) (lf 12986944728738332016672) (lf 3506497)) (node (lf 123708011454617) (lf 15369609413) (lf 1908905) (lf 3391859))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 16174948497) (lf 7852564533)) (node (node (lf 46732801155093) (lf 116561118134336) (lf 46732801155093) (lf 46732801155093)) (lf 4094074917) (lf 53332555767837) (lf 3227907)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 55531981545509) (lf 3342667)) (node (lf 55528088969221) (lf 15503777927) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 51133264076869) (lf 17181868264)) (node (node (lf 117110136348821) (lf 15302418532) (lf 117110136348821) (lf 117110136348821)) (lf 4362510377) (lf 8265136760400524181660) (lf 3277083)) (node (lf 53328528793629) (lf 35738356260897) (lf 108203214782563847118798918) (lf 3440987)) (node (lf 8412526040113556504708) (lf 1925327) (lf 1080995317913600174) (lf 123154966773776))) (node (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 52232775721043) (lf 68727329366109)) (node (node (lf 1761427) (lf 131955623329876) (lf 1761427) (lf 1761427)) (lf 68723839311931) (lf 123710025195735) (lf 3260715)) (node (lf 88521357631633) (lf 1153027620096835744) (lf 1621357445551783976) (lf 3408231)) (node (lf 2751782949) (lf 15906480325) (lf 9445818464107210014896) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 62128917192781) (lf 2007219)) (node (node (lf 10109185075051814354963) (lf 13087703092) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1466419) (lf 16846135515) (lf 1720442135247568958)) (node (node (lf 102815008792731) (lf 15435915366) (lf 102815008792731) (lf 102815008792731)) (lf 106115557138605) (lf 141302345375905) (lf 3227973)) (node (lf 1335331) (lf 15369543813) (lf 876643) (lf 3252619))) (node (node (node (lf 4764852231) (lf 126454441230366) (lf 4764852231) (lf 4764852231)) (lf 12685025453) (lf 5839167571) (lf 2007253)) (node (node (lf 99516071190675) (lf 126456722931776) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 68725718556749) (lf 3350935)) (node (lf 1302559) (lf 4228243487) (lf 107598678058756990325784612) (lf 3375445)) (node (lf 99517413531813) (lf 127557309087940) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 84122371432581) (lf 14228414548) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 102762089264516544363790356) (lf 17181868264)) (node (node (lf 7822230218758660702340) (lf 1597547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 171528109326376) (lf 53332690034775) (lf 3359007)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 108203214782563297027211302) (lf 3408225)) (node (lf 10846892702916925472774) (lf 1679437) (lf 62129856913489) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 106114751783081) (lf 12617996333166656897094) (lf 14020088513050675216444)) (node (node (lf 1761415) (lf 126458199326806) (lf 1761415) (lf 1761415)) (lf 35738221977645) (lf 1008928926708973726) (lf 3391797)) (node (lf 106113677910169) (lf 680003) (lf 132506789404841) (lf 3260777)) (node (lf 7046832169) (lf 5436465223) (lf 958547) (lf 10201423896))))) (node (node (node (node (node (lf 286739) (lf 10469269532) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 5302181903) (lf 974899)) (node (node (lf 96217938927759) (lf 116559507521576) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766697) (lf 14967038151) (lf 141304224768189)) (node (node (lf 10805780629) (lf 125359358771296) (lf 10805780629) (lf 10805780629)) (lf 33538661785629) (lf 53332690018385) (lf 3211577)) (node (lf 106113677893785) (lf 1859779) (lf 16175145189) (lf 3375473))) (node (node (node (lf 4630814725) (lf 10603487262) (lf 4630814725) (lf 4630814725)) (lf 1433763) (lf 16174948559) (lf 1728691)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 68725987057755) (lf 17249050817)) (node (node (lf 51131384569883) (lf 16108052592) (lf 51131384569883) (lf 51131384569883)) (lf 139101174472861) (lf 1859683) (lf 3227975)) (node (lf 1351843) (lf 12027664488512300269574) (lf 2056427) (lf 3391869))) (node (node (node (lf 1171591) (lf 11274616867) (lf 1171591) (lf 1171591)) (lf 15906349229) (lf 14295916691) (lf 16443547861)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (lf 1098981675319574676) (lf 123709890977949) (lf 3383707)) (node (lf 12819112095) (lf 12953575583) (lf 9003074085041039229124) (lf 3359063)) (node (lf 125905424130181) (lf 127557309071496) (lf 62129856897103) (lf 10939924496))) (node (node (node (lf 11342520453) (lf 15301640227) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 1098999269653364932) (lf 1007707)) (node (node (lf 10671562887) (lf 16913031292) (lf 10671562887) (lf 10671562887)) (lf 12819341499) (lf 6510338127) (lf 3309863)) (node (lf 53328528777233) (lf 141300197728433) (lf 1071984270166769830) (lf 3375461)) (node (lf 127004935774343) (lf 7315497029) (lf 13577312605488242360368) (lf 10939990040)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 16040730831) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 126455112319016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751733905) (lf 53332287348761) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 95507501207548606221221916) (lf 106389051217826615441096736) (lf 3350935)) (node (lf 123708011454621) (lf 11953868503918561476612) (lf 1974505) (lf 3482023))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 1925307) (lf 14027432081) (lf 8389566549)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 3557187621) (lf 68725718605853) (lf 1157563658807279808)) (node (lf 121508719763613) (lf 139100905906333) (lf 1876069) (lf 3244363)) (node (lf 1351717) (lf 13893165191) (lf 62129722662957) (lf 3506557))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 1744981) (lf 974935)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 1466535) (lf 123709890863261) (lf 3408153)) (node (lf 18144022470681) (lf 864796144299262110) (lf 9003074085041038983332) (lf 3490135)) (node (lf 6641602578041397330052) (lf 1925325) (lf 7449927759) (lf 13087408144))) (node (node (node (lf 11342651529) (lf 876579) (lf 11342651529) (lf 11342651529)) (lf 62125695672361) (lf 9003002017000365523092) (lf 1135045110511911098)) (node (node (lf 14429659271) (lf 126458065109076) (lf 14429659271) (lf 14429659271)) (lf 1548349) (lf 6376054863) (lf 3162411)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 57731273498665) (lf 3506533)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 141303419314385) (lf 10201096216)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 385059) (lf 1712209) (lf 2056437)) (node (node (lf 7674638256168252850312) (lf 138549740404776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 104576584825608357357961242) (lf 1720442135784570974)) (node (node (lf 10404368998033204142098) (lf 15772450916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399665309) (lf 12986944727638820388896) (lf 3522881)) (node (lf 123708011454609) (lf 13758931077) (lf 1925227) (lf 3473779))) (node (node (node (lf 13221666949) (lf 117658348077086) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 132506252353681) (lf 7852433461)) (node (node (lf 46732801187861) (lf 117660629778496) (lf 46732801187861) (lf 46732801187861)) (lf 4094074901) (lf 68725987057741) (lf 3252619)) (node (lf 8117414157133615939732) (lf 1564735) (lf 59930430971973) (lf 3178833)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 68726792429613) (lf 3408255))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 51133264076821) (lf 2097396)) (node (node (lf 117110136283269) (lf 15435874371) (lf 117110136283269) (lf 117110136283269)) (lf 4362510361) (lf 9298167940976811278492) (lf 3293467)) (node (lf 18144022437905) (lf 4362592305) (lf 108203214782563847118798886) (lf 3178845)) (node (lf 1368103) (lf 1794243) (lf 1076488969238724782) (lf 125353990062096))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 48934106587207) (lf 68726792364093)) (node (node (lf 1302663) (lf 138552693194836) (lf 1302663) (lf 1302663)) (lf 33539064504349) (lf 123710025195679) (lf 3309867)) (node (lf 106113677910173) (lf 1597507) (lf 15638257893) (lf 3424615)) (node (lf 3288670247) (lf 14832738445) (lf 8892402629997261095088) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 62128917192721) (lf 2056419)) (node (node (lf 1220755) (lf 116560312827956) (lf 1220755) (lf 1220755)) (lf 3959857203) (lf 14967070875) (lf 1720439936224313406)) (node (node (lf 120407194837147) (lf 15772467302) (lf 120407194837147) (lf 120407194837147)) (lf 106115557138589) (lf 1013431976714698912) (lf 3293509)) (node (lf 303139) (lf 8412670172895966150788) (lf 1007723) (lf 3449251))) (node (node (node (lf 4765048839) (lf 10604077086) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 6107603027) (lf 2007221)) (node (node (lf 117108257235091) (lf 12885778496) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995733) (lf 68725718556701) (lf 3416479)) (node (lf 52231030431771) (lf 11732417495893935505438) (lf 107598678076771388835266596) (lf 3391829)) (node (lf 95119098552453) (lf 114362498449544) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 102762974726248130400632852) (lf 2056315)) (node (node (lf 7822230220957683957892) (lf 1925315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1531963) (lf 6510338139) (lf 3490079)) (node (lf 53328528793617) (lf 106115691421873) (lf 128108608413863) (lf 3473761)) (node (lf 11745435815) (lf 5436448837) (lf 62129856716849) (lf 138548129792016))) (node (node (node (lf 17043571204103) (lf 98967321215016) (lf 17043571204103) (lf 17043571204103)) (lf 97318524493969) (lf 12618104422856315822162) (lf 14020088513050138345532)) (node (node (lf 963857191877623942) (lf 14362173526) (lf 963857191877623942) (lf 963857191877623942)) (lf 35738221977629) (lf 1008928926708908190) (lf 3424565)) (node (lf 123705863954585) (lf 811075) (lf 1908967) (lf 3260783)) (node (lf 89464347790445215167578120) (lf 6376005711) (lf 958515) (lf 15771828248))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 7449862223) (lf 1007715)) (node (node (lf 927837191354310790) (lf 117659019165736) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030833321) (lf 122060220809414) (lf 141304224522429)) (node (node (lf 10268876937) (lf 126458870415456) (lf 10268876937) (lf 10268876937)) (lf 68723570810925) (lf 53332555800657) (lf 3522875)) (node (lf 123705863938201) (lf 1613893) (lf 1908965) (lf 3408241))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 14027448465) (lf 1126034062429536434)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 53332555816989) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 16912449643) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103915996946589) (lf 6913040483) (lf 3293511)) (node (lf 1368227) (lf 12027736546106338197510) (lf 1941613) (lf 3416479))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 14698602707) (lf 16443547829)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (lf 1098977826827436180) (lf 139103053766813) (lf 3326223)) (node (lf 12819095707) (lf 106115691307167) (lf 9003074085041039229092) (lf 3408215)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 62129856897071) (lf 92368640737296))) (node (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 990909030104334484) (lf 1007675)) (node (node (lf 1302681) (lf 117661971955796) (lf 1302681) (lf 1302681)) (lf 12685107379) (lf 6510338079) (lf 3375401)) (node (lf 53330676293661) (lf 141300197728417) (lf 1071983720075411622) (lf 3391845)) (node (lf 11745419399) (lf 7315628109) (lf 13577312604388730732592) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 14966972615) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 11275165736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 53332287332377) (lf 9445872513899808129212)) (node (node (lf 17044376608787) (lf 138553498501216) (lf 17044376608787) (lf 17044376608787)) (lf 106115557187765) (lf 12986944728738600517664) (lf 3375425)) (node (lf 106113677861009) (lf 11953940561512599404548) (lf 16175145129) (lf 3506545))) (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430754) (lf 16175079633) (lf 8389566517)) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834773) (lf 53332555767885) (lf 3162371)) (node (lf 103914386137229) (lf 9298023808194401697964) (lf 59930162520133) (lf 3260747)) (node (lf 55528357437477) (lf 15503909063) (lf 68727060930637) (lf 3539325))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 51133264076883) (lf 7986798679)) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (lf 1564839) (lf 139103053717661) (lf 3522841)) (node (lf 18144022470673) (lf 1581121) (lf 1892455) (lf 3539287)) (node (lf 8412490009117514285188) (lf 1695939) (lf 7449927727) (lf 116557896908816))) (node (node (node (lf 1155085) (lf 1925155) (lf 1155085) (lf 1155085)) (lf 35737416605713) (lf 1098999269653250196) (lf 2072701)) (node (node (lf 1761433) (lf 14227955796) (lf 1761433) (lf 1761433)) (lf 35738222026805) (lf 6376054815) (lf 3195179)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 62129454243881) (lf 3539301)) (node (lf 1384489) (lf 14027432077) (lf 141303419314353) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 483375) (lf 62128917192783) (lf 2007267)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855234388183685070992) (lf 14967087323) (lf 1720442135784570942)) (node (node (lf 10404369013426366930962) (lf 131956697071716) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021045) (lf 141302345490641) (lf 3547567)) (node (lf 8265006124671624773784) (lf 15369674949) (lf 893035) (lf 3506547))) (node (node (node (lf 13221798021) (lf 123155906297886) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 8855446076609906966672) (lf 2072821)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (lf 3557072917) (lf 53332555702301) (lf 3293443)) (node (lf 8117414157133615939724) (lf 4362592287) (lf 107598678076773038304280644) (lf 3211601)) (node (lf 55528894275589) (lf 15637995717) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 10268778631) (lf 1597603) (lf 10268778631) (lf 10268778631)) (lf 12819243183) (lf 48933972254741) (lf 1999080)) (node (node (lf 6641530511650192507012) (lf 15436636262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557105689) (lf 9298154428528259072156) (lf 3326235)) (node (lf 35736342749209) (lf 4362575921) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 56628003282983) (lf 1925339) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 95118293049477) (lf 16107462768) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 52232775721031) (lf 14020088513050675347548)) (node (node (lf 14429708423) (lf 123159664394326) (lf 14429708423) (lf 14429708423)) (lf 68723570860085) (lf 123710025162959) (lf 3326251)) (node (lf 123705863954589) (lf 565315) (lf 16175145191) (lf 3457383)) (node (lf 2751782921) (lf 8707854109071898083468) (lf 974965) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 1417379) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 9224371956933029675162) (lf 14093861976347205419070)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472885) (lf 1153045214564941984) (lf 3342661)) (node (lf 319523) (lf 1630279) (lf 1941739) (lf 3187075))) (node (node (node (lf 9597689991) (lf 15771877406) (lf 9597689991) (lf 9597689991)) (lf 12684992677) (lf 5704933395) (lf 16980549861)) (node (node (lf 99516339626131) (lf 15772155968) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 68725718491165) (lf 3449251)) (node (lf 10551960966121102983182) (lf 12953575611) (lf 107598678076773038304034852) (lf 3424597)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 9298240007368015970476) (lf 83572547584016))) (node (node (node (lf 9731907717) (lf 14362632278) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 102762974708232082422267924) (lf 1024123)) (node (node (lf 10671562899) (lf 16107044931) (lf 10671562899) (lf 10671562899)) (lf 4228358203) (lf 53332690001999) (lf 3522847)) (node (lf 53330676293663) (lf 141300197744829) (lf 1071984270166999238) (lf 3490145)) (node (lf 96218610196615) (lf 6241787981) (lf 62129722499121) (lf 85772107743256))) (node (node (node (lf 25840603766799) (lf 105564391079976) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849705) (lf 12618104419557713788998) (lf 114852565098911132447113276)) (node (node (lf 1253401) (lf 15772336214) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 1008928926440472734) (lf 3473717)) (node (lf 106113677910161) (lf 1614019) (lf 15638257833) (lf 3285391)) (node (lf 128104447402149) (lf 7449747535) (lf 1007735) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb06160861b0591 0x11f2496c65f0d31 0x904099492f8876 0x182434c4931847e) (w 0x16041df49338c06 0x15c031801a926b 0x24e63d38766926f 0x180c23d493b8f0e)) (q (w 0x1854347447b8902 0xc7416244818d26 0x1a4e3d987448d1f 0x1d6c49ec7a70f49) (w 0x143c4a0c677127f 0x25162d984b51287 0x15262a486170a99 0x4d41fa849707b1))) (q (q (w 0x188c2b0454d8266 0x25262e18696928f 0x119e237861908cd 0x11be05d80c90035) (w 0x1e8c4a5c7b30f61 0x253e33d8699129b 0x254632f864d09de 0x254e06f80e50035)) (q (w 0x255606a839908d5 0x19dc4abc93d0f0d 0x181c34f49598bc2 0x1b143d8869c92b7) (w 0x1a9435188b692bb 0x243c35588c292bf 0xd1c117496192be 0x149c2a943418682)))) (q (q (q (w 0x258e0668468868f 0x164c32dc6370cb5 0x22b44b3c6a312cb 0x1c3a4b4c8a110fa) (w 0x1ecc39d495d92ba 0x256c2a9496b8e8a 0x25b63d3871092b7 0x25be0c9817b106d)) (q (w 0x1ec44b8c7b30eb1 0x184a4bac51312e7 0x195a4bbc6c50f22 0x25ee2be89798c76) (w 0x25fe45d897d9166 0x26063bb878d0e95 0x1cf24c1c5930cb1 0x261e3ad89858f4e))) (q (q (w 0x15124c4c5870fed 0x25c43a2498b8b16 0x263636286f892e3 0xebc4c7c1e30ac5) (w 0x1fe43f987e71323 0x1d7e3b0875e9327 0x264a4cac7bb0a22 0x264e3fc87e70b02)) (q (w 0x19524cbc65f0d29 0x1e7439f49998c6e 0x266e30486948e7f 0x1cf435e875b0a29) (w 0x267e1c88464933b 0x258a4d0c65f0d2d 0x1ecc3d149638c92 0x26962c686589347))))) (q (q (q (q (w 0x269e40580cd1025 0x230a4d4c285045d 0x170c32f88c10d42 0x1e124d5c69d0d32) (w 0x26be3b889ad8f66 0x26c631e86371159 0x26c44d9c5930cad 0x26de3ac8512936b)) (q (w 0xf1c37a87570e61 0xa9c16249b98436 0x30400d49bb8182 0x26fe30582b8937b) (w 0x116e22d85fb08c5 0x1bde10d86bb0ded 0x22724e0c44108d1 0x269e4d380c5018e))) (q (q (w 0xf0a4e1c2a30589 0x8ba1f4c3c107d2 0x1e9c37d49c58472 0x156e325855a8df7) (w 0x271e3b5878d0e81 0xb124e4c53b08be 0x34c32089cb8656 0x118e4ce8462939b)) (q (w 0x20024cec7610e85 0x64c45949cf8962 0x5c441b49d191d2 0x69c10649d3830e) (w 0x1ecc3b849d5834a 0x2766332869893af 0x1a622dbc5b70be1 0x131c1ec49db8c16)))) (q (q (q (w 0x1bd637a821a898f 0x1a5c4d6c9ad0f61 0x16040f2820e93bb 0x175620885d493bf) (w 0x47e224811f093d 0x170c36287710aa5 0x31408544498a4e 0x20c400d49e1830a)) (q (w 0x3b40718827904e 0x254c41a49e381d2 0x254e4f1885f1196 0x272e15186431395) (w 0x278e07580e10035 0x26f24f2c79d0f51 0x12e433d49bd81aa 0x240c35288b493cf))) (q (q (w 0x239a4f4c30905fa 0x157424783af12f2 0x27b613987d093d7 0x19ea4f7c55d0cad) (w 0x78c44349f18cbe 0x59428849f385a6 0x105402783c493eb 0xdaa4fbc5e703fa)) (q (w 0x6144fb8265059e 0xae417689e9102a 0x14fc307838708ae 0x221c0d885710a72) (w 0x1e1c37e876903c6 0x1ea435e86bf0dd2 0x197c2d486770f4a 0x27cc45a86a91202)))))) (q (q (q (q (q (w 0x239c47c84b10cb2 0x18ec31c8903113e 0x27bc31486370c7a 0x15740ea83af0fe6) (w 0x1e1c2f349e993d6 0x27ce4a6867893d7 0x23ca341c6830c4d 0x22cc47586a90b52)) (q (w 0x27e633d86790962 0x27ee06180b90035 0x42a4b6c96d0f49 0x278c49b89fd8186) (w 0x28060c289ff81c2 0xbfc18488b31026 0x14e430684829407 0x1b1435f87450ed2))) (q (q (w 0x15c44fc87a30f52 0x197c32684e10b52 0x23ac1a786a911e6 0x2814169897e940b) (w 0x78c44281b11406 0x18f431c889d11d6 0x153c1cf83810c52 0x123432c87f1034e)) (q (w 0x195c2ae89e90912 0x15744f4848911ea 0x280e31b865693d3 0x152a4f4c55d13d2) (w 0x25e44f44a05872e 0x138423c49e98aba 0x282631d89ee940f 0x1f82505c09d0035)))) (q (q (q (w 0x1e743a44a0d82be 0x11e4508c7b7141f 0x28563cd86b29427 0x16fa50bc0070de2) (w 0x28662a2854b0486 0x16fc11e82430421 0x287633686269437 0x1fa250fc329045d)) (q (w 0xc5c50f4a2185a6 0x1c50a872c862f 0x25042854a15878e 0x287e49f867a9283) (w 0x1cb2511c1c7058d 0x181c29c4a258f36 0x28a615182c6944f 0x1d14515c64d140d))) (q (q (w 0x1741084a2d8d8a 0x16e62dc854480bb 0xc6419681e9045d 0xc64196822e945f) (w 0xcb626884c68633 0x6c2dd803507ed 0x46c04f83d9045e 0xc6409c8137023a)) (q (w 0x19a408f409f865a 0x1d403883d90036 0x14ea04fc32d013e 0x25cc34c411f8362) (w 0xcdc27385130633 0xfde35d86b8865b 0xb1406780bf0035 0x1eec3af850a898f))))) (q (q (q (q (w 0x16ee34987a289a3 0x1a52334c5010d59 0x1edc28586770bb2 0x1b1435f87590f46) (w 0x1ae623c87450e92 0x138432f862d0962 0x10ec35288010c9a 0x28c63b0874c8d77)) (q (w 0x1fcc3ff86bb0cd1 0x27a450487f1075e 0x7a404f4669873e 0x57c3df87df0fc2) (w 0x105420e814b02ce 0x69c1c0850b0a1e 0x1fcc27087fd009a 0x28ce05f89ca813f))) (q (q (w 0x33c4e54a359442 0x28d400d8a21146f 0x12cc3ef81e30fce 0x1d143628759013e) (w 0x19a432684e108f2 0xe043ff86bb0fd6 0x10ec1d5804d034e 0x28243f883af0fe6)) (q (w 0x24b204fc39f13d2 0x1edc287867b06a6 0x1b1435f87590f46 0xd4e23c87450e92) (w 0x138432f862d0962 0x1a843f588010c9a 0x1fcc21d809f0d52 0x1fc44f4839f075e)))) (q (q (q (w 0x19341a9409f9412 0x12c4316865f0876 0x19a61d787f286a7 0x1a843f5880106a6) (w 0x1fc44f4839f0d52 0x288604f84d91412 0x153251ac65f0ced 0x52c0b387df145e)) (q (w 0x1d6422e850f014a 0x11e43a286c50e76 0xe0427c864d093a 0x13643fe81a70a02) (w 0x1fac21d809f081e 0x1ffc1d787f30d76 0x27a450487f11442 0x1aec28086ad073e))) (q (q (w 0x28843ff83af0fe6 0xe7c4f48a090fe2 0x12763148656813f 0x13e62588a031001) (w 0x1fc42ae849d013e 0x2d422e409f9412 0x194a24ec6350966 0x184a2a6c09f0aba)) (q (w 0x117422c82af0a5e 0x12c432f867b0cee 0x18dc31c88010fee 0x1e8c39d86350a9a) (w 0x1af43c987450d8a 0x27a432684790e8e 0x1fc421d839f09c2 0x18f4329452f9412))))))) (q (q (q (q (q (q (w 0x157429787e90a9b 0xcfc1b7409f813e 0x27e04f86688a5f 0x1172334c9870a1d) (w 0x287c28746bb8876 0x28264b8850e8d7b 0x1b3a50fc96d0cf1 0xc841a046cf8d86)) (q (w 0x28860ba837306e2 0x2212517c41d0a25 0x28e644e82d703c6 0x1ea251dc0af1015) (w 0x182422e4a3d8e7e 0x1b043d487430cf6 0x1afe37e87010d7e 0x1ad635a86b3000d))) (q (q (w 0x151235fc62d0d7d 0x25ac50346c18c72 0x1bf621d864d08ba 0x1d0e12d825506d9) (w 0x1b143ac81010a1d 0x138437e8a070e8a 0x227c503c43b0c9a 0x27a41cf863d075e)) (q (w 0x20d251fc4b10c5a 0x1e0a520c4e109ce 0xf9433b47838dee 0x291615182c29487) (w 0x22aa375c6c30dd5 0x228c44b85a90d52 0x1aa42d48892948f 0x1a5a524c87f1116)))) (q (q (q (w 0x1b0c3814a4b866a 0x1c0e50b821a8d87 0x86a50bc2d510f9 0x28f422e46f18de2) (w 0x17fc3018a4d8cee 0x182433b4a4f8c5a 0x18b439d87a308ba 0x294e303853694a3)) (q (w 0x8ba52ac72d078d 0xc541174a57861e 0x25b43404315864e 0x25b63c6878a864f) (w 0x14542f3875d8eba 0x296e01982c494b3 0x194a52ec23f0589 0x1a943294a5f8d42))) (q (q (w 0x28ea531c63714c3 0x58c4064a3b8166 0x26143664a6582da 0x1ac435780068d9b) (w 0xb5c0f188948d5f 0x2462533c9b10d63 0x29a631c89b10362 0x131e1518315098d)) (q (w 0x143a535c43b1455 0x131c41184b302c6 0x24a40d384e103d2 0x1d62358c6b1115a) (w 0xe7c1c086b1145a 0x10ec04f89e9009a 0x27c53383af1206 0xd4e27083528d63))))) (q (q (q (q (w 0x1b3422e4a67912e 0x69c0f484c68d9b 0x29be1c3845894db 0x195a538c17f06d5) (w 0x78c44382d7147e 0x27c1d786b10aba 0x1ac431684b1140e 0x1ac604f89e9073e)) (q (w 0x22fc44b84c71019 0x18d4287816d02c6 0x1d642708381140e 0x10ec51587450d8a) (w 0x29b444b46c5873e 0x21fc45f880d05ae 0x29b44044a0783c6 0xb5416c889110fa))) (q (q (w 0x221a503c1e3140e 0x1b1445a8a3f85b2 0x78c0f48a070966 0x27a402681a70702) (w 0x18dc2ae86530d4a 0x13845048a2a8d8b 0xebc36286b09413 0xb6450b46b1813e)) (q (w 0x285e16c88be8d8b 0x27ba536c7590a1d 0x12e45364a738c7a 0x29cc51c4a6d82c6) (w 0x144a04fc09f0d62 0x221a358c47b12e2 0x197c33e4a3989c2 0x15744bc809e94e7)))) (q (q (q (w 0x29d62598808813f 0x29de2ae89b10cad 0x221c53cc2d31169 0x22cc169888494f7) (w 0x1274500882294fb 0x29ac3a287b30e76 0x10ec1c0839f1186 0x23d4481889505a6)) (q (w 0x69c1d786570c6e 0x25e40f18a7713d2 0x11a2500c55d013e 0x57c35e4a77899e) (w 0xae253fc62f05fe 0x1ce42104a818d7e 0x17642e887810eae 0xf840ae833b07fe))) (q (q (w 0x142c34c86950b2e 0x1d643db86770a1e 0x1d243d9879d0f46 0x18bc326847b0e8a) (w 0x20521f0c4e70cbe 0x143c0a5815313fe 0x19dc3d287a70eb6 0x23e435489010b52)) (q (w 0xe7c53f83e1116a 0x139c32f862f0702 0x9c09c43e181de 0x27e40c282ed0216) (w 0x1edc34c83371166 0x1d243d9879d0f46 0x27ec326847b0e8a 0x12c425c881311ce)))))) (q (q (q (q (q (w 0x3bc4f183e10942 0x197c3178381073e 0x54c35e402789ce 0x9a09cc62f0612) (w 0x9e31d86390a9e 0x1e8c1f0c5a90ced 0x1d1435487b31082 0xd4c270847b105a)) (q (w 0x12c432f80ef106a 0x39c01388331072 0xe7c0d386390c76 0x18bc04f89e9009a) (w 0x1e0a013c9ef1402 0x94430985d10346 0x176417b82af07fe 0x1a544968597046e))) (q (q (w 0x1e5c33b867b0a16 0x1d843d187590f6e 0x1d243a687b30f3a 0x10ec53586fd0e8a) (w 0x12c432f862f0c9a 0x39c41a404d89c2 0x16c41838678813f 0x16c6036810a855f)) (q (w 0x195a37ec60908f1 0xe7c1a947398c7a 0x25e444e8a0113d2 0x9c1d7889f0aba) (w 0x138432686b88f03 0x225c35488ab0cbe 0x12c4316843b0f02 0x27a41cf889f113a)))) (q (q (q (w 0x25e41d780271402 0xc6c52b40278aba 0x1e0611f83308d73 0x9e2ae8739004d) (w 0x1e0e34a89ad0bc5 0x19624f4c5cb04ce 0x9e013855d8aba 0x227a4f7c04d14cd)) (q (w 0x27e63f4889d0916 0x28062a583f30a8d 0x16c252bc7b30ec9 0xcdc34c4a6782e2) (w 0x28f433d4a6b89de 0x2a0e12e808694ff 0xb442f1833513b9 0x192c151865f0b52))) (q (q (w 0x230c45c88bb0b86 0x257c35588c1112e 0x19542b485870b1a 0x178a542c5010cae) (w 0x170c2d489dd93ba 0x192c32f858d1156 0xcd4355856d0cb2 0xb4444b88a51146)) (q (w 0x186c31c863d1362 0x8ba543c2d7150a 0xb44140828905ce 0x3f2173c37106de) (w 0x1952544c0170026 0x18342a94a8b8d56 0x1792547c47f151b 0x27406c4a918b86))))) (q (q (q (q (w 0x187c11c82c29527 0x117211ec23d0d16 0x2a5625e8a7f94fe 0x1a5254bc62d0cbe) (w 0x12f422e4a998b86 0x2a7621880909537 0x179252bca570f61 0x2a8634a8a9f935a)) (q (w 0x1a7a551c79d0f6d 0x2a2a552c92f1422 0x1f243e58aa78c7a 0x5560a58155011a) (w 0xa8c554ca8b112d 0x18ec32a4aab8c36 0x36c557c6ab155b 0x11344bf4ab1912e))) (q (q (w 0x14454e87ca92ff 0x1d143d986cb0206 0x25fc459848b125e 0x294277864d02aa) (w 0x18f454580450082 0x27407e80091562 0x55607f813b08e2 0x2a762bb86a70ca5)) (q (w 0x95c1a682210529 0x874110834c9567 0x15d42948562956b 0x4bc4bf80d8956f) (w 0x55455a81cf148a 0x18f45458a9d1566 0x2455582d11562 0x7bc04e80fd0026)))) (q (q (q (w 0x4ec238854f01fe 0x5565148896825f 0x3f24bfc2d71516 0x270a005c00b0012) (w 0x7440e7863d047e 0x11c44bf800b1512 0x2a920e8c1ef01fe 0x27e444e865f0b82)) (q (w 0x18ec31e89b10ace 0xb5c09781d10c2e 0x3fc238813b156e 0xb42097c4ef0c9a) (w 0x2aac16841d18c36 0x4be16b812f066a 0x25fe4158aa71059 0xdbc12c823b052d))) (q (q (w 0x1aac0c082e706e2 0xa8c2b388a9112e 0x7bc16881a90c46 0x2932173ca9d05ae) (w 0x18c425e85a90cbe 0x22cc461843b0916 0x291405289bd0652 0x8bc0e3880d1446)) (q (w 0x22e4460801b098e 0x22c44278897117e 0x3d416583490696 0x2a74173834501e2) (w 0xb5c097897f156e 0x7441a28896838f 0x4bc4bf81c70c7a 0x27943b4412f85ae)))))))) (q (q (q (q (q (q (q (w 0x195a165c679038f 0x13dc24342e78afa 0x227c1a185770ba6 0x158c2b388a9112e) (w 0x185c30c863d03a2 0xb5c543812f05ce 0x131e0c68332825f 0x89c12a874306e2)) (q (w 0xb3c2be81ed043a 0x225c35586590092 0x69c0f786370c7a 0x25fe2c381ce8acf) (w 0xa8c4f2ca5b1489 0x22ec20a8a909447 0x1e1c2b4857d077a 0x19ec52dc7a50f4e))) (q (q (w 0x22cc406862d097a 0x26f40678029006a 0x19e2543c65f1162 0x22e431585a914b6) (w 0x5540e580370056 0x6c51182ed150e 0x230432f804901e6 0x195c4af86a71186)) (q (w 0x2a2c45888b50caa 0xb5c28085671552 0x121a0aac12f034e 0x19da223c44709e6) (w 0x1edc49645678c0e 0x296e49787490f3a 0x25ae497896b08b9 0x1172543c63d0ca9)))) (q (q (q (w 0x1d1425e87b30e76 0x27e421d892f1476 0x3fc314863b113a 0x1954544c80b08e2) (w 0x13bc1908323115a 0xcfc415822f0c9a 0x2a2e45486ab068a 0x1aac548c57d0ca5)) (q (w 0xc44190822e953b 0x13bc3268a888643 0x7bc0f68a9d1362 0x2a260d388a90642) (w 0x27e421d8a3b1529 0x3fc314863b113a 0x195432f880b08e2 0x8ec1178313115a))) (q (q (w 0x2a24415818106e2 0xc8454582ed0d56 0x12455381a71152 0x26641994a8985ae) (w 0x95412d8371031a 0x1aac544821d044e 0x1240f64a89954e 0x1aac3a181a703de)) (q (w 0x22744fc8a5a9517 0x11c407f863b1362 0x20ac2778a910c9a 0x296e3558335068a) (w 0x10ec51d86cd0205 0x26c444e89f9097a 0x14454886290c76 0x6340ca880b0f92))))) (q (q (q (q (w 0x2a2c52d836f0296 0x3fc3558aa71512 0x6a028c47105ae 0x12f440680bf0092) (w 0x29445881a708ba 0x161c1e146cd8c5a 0x13c29384151172 0x1e1c0fe85550bca)) (q (w 0x1cf43d386e90ee6 0x7542e1856f0d9a 0x22ec0f58a0a8d9b 0x22c40d3843b0d9a) (w 0xb1452281ad1446 0x1a9c460863d0546 0x2a1c4af88c30c9a 0x14428082d7112e))) (q (q (w 0x22e2366c12f02aa 0x178c2d486e98b0e 0x1cf63d887b30f0a 0x22c40d380491379) (w 0x22cc24586cc8f63 0xa8c31e82c50f62 0x4bc0aa8051112e 0x1a8c32a46cd85ae)) (q (w 0x268c3b847b18c7a 0x149c2d485550cf2 0x268e2c386568ee3 0x170c2b787711172) (w 0x18b4176863d03aa 0x225c3d888c30cbe 0x29fa4dec05105ae 0x7ac50384bd015e)))) (q (q (q (w 0x18b432f89bd1176 0x18f445887b11186 0xbb416b8051112e 0x15323d8c48b0876) (w 0x281e35389bd8b1a 0x225c50387b11181 0x1ec632682d700a2 0x1ba43b8c62b0ee1)) (q (w 0x19344be88bb0b86 0x15a446188c10cbe 0x195432b895f0d4e 0x18f436682ed0f62) (w 0x14040aa8051112e 0x14609781d505ae 0x88415281cf0585 0x55620885d2825f))) (q (q (w 0x1da42ab81f30a71 0x1ea43d3879d0ee6 0x1b362b685270f4a 0x1ba62e685cf1371) (w 0x170c2f189af0aa5 0x228c45585270b52 0x18e44d885690b1a 0x229432586550cb2)) (q (w 0x2a9c3558051073e 0x157402847a585ae 0x227a2aec7a50d56 0x2a440e88a5b075e) (w 0x2a9c35587a50aba 0xb9a2aec05105ae 0x1ec644b87a58c7a 0x1e224bec55d05ae)))))) (q (q (q (q (q (w 0x1e263ba85e30f3a 0x75445c85590b52 0x225c31e8a850b0e 0x192c2e185691176) (w 0x257c35388c31182 0x25f445d86550cae 0xe7c2ae88970c7a 0x14628082d700a2)) (q (w 0x20b4277873d0d29 0x230c32f856901ce 0x170c325850112be 0x15522acc6a71182) (w 0x1cf62d4855d8f12 0x22ec2ac80ef1169 0x1dc22acc0510fd6 0x19fa3b8c65f0b86))) (q (q (w 0x1e343d486ff137e 0x14e43b4876b0f3a 0x12f42c688c10b52 0x149c2b480b50612) (w 0x20340c389fe8f13 0x22cc44b81b10f12 0x18ec31e88c31172 0x195431486370c72)) (q (w 0x22ec42788b10ab2 0x1cf22acc0510fd6 0xb1a39ec5270b86 0x25f6064810b0056) (w 0x14e44dfc93b0bc5 0x6c429385a91417 0x18a431c88971172 0x257c46186570e72)))) (q (q (q (w 0x23042e1856f0a02 0x22ec2ac86590d4e 0x296e35586588ab3 0x1ffa542c5c30aa5) (w 0x15a429c85a90b1a 0xdcc1a183209513 0xc842974a8b86e2 0x2a2c1458283045e)) (q (w 0x16a42e185e28a5f 0x1e9c3c3858d0ffe 0x149c0d88a890ece 0x18f440087f70fd2) (w 0x15a431486370c72 0x181c2a9476794b6 0x1aac3b386549513 0x2a7608984948ecf))) (q (q (w 0x1184552ca3d0cfd 0x2aae31583890b66 0x24923b4c79d0ed1 0x271c29b4ab18b1a) (w 0x16a40f98a0a9573 0x170c293873d0c56 0x2a8e55187749417 0x1dda550c65f1541)) (q (w 0xa7437447778f1a 0x2a744ad86130b66 0x1edc3bc87970cfe 0x1e743b087a30ea6) (w 0x1d143a4874d0f66 0x197c32785270906 0x1634479474589de 0xae44c687908e93))))) (q (q (q (q (w 0x1acc003829f0c26 0x12441e3872d0f36 0xef4211842907b2 0x1d141cf83a10746) (w 0x8bc32f82311556 0x21dc19a833f0686 0x237c43a892311c2 0xc2421d864f0a4e)) (q (w 0x7b2248c0b5097a 0x12441b882d104aa 0x24dc00e810b006a 0x278c07588211082) (w 0x27fc48080e701c2 0x24ac48b81b101de 0x163443b88e11156 0x15a40f78ab10e92))) (q (q (w 0x18dc314861b0326 0x195431e863b0c72 0x3ac0f644918d56 0x1ace16881a704aa) (w 0x241de84850769 0x3741e483cb072a 0x125c04e813109ae 0x1a429085230216)) (q (w 0x18c4fe43958862 0x7bc3598370890b 0x1aac32a861b0326 0x135e3258a0a892f) (w 0x1cb618484bd12a1 0x23e441c89ff1032 0x135c43388a311a6 0x1f403f87028e8b)))) (q (q (q (w 0x5040a18111021e 0x1eec34e407d829e 0x1f7403e86dd0ec2 0x8c41448823003a) (w 0x193c27785c313c6 0x240c421822f13fe 0x21e4471892711ca 0xcfc3a2887b1252)) (q (w 0x64c12b80ef068a 0x18f431c86370c52 0x125c19a86ab0caa 0xae4305869e8223) (w 0x1ecc3b086f90f76 0x170c03e86db0dba 0x7411880b509de 0xccc41188430c9e))) (q (q (w 0x2a2c1a2890313c6 0x249c47287dd01de 0x21ec494887911c6 0x18dc31489b114d2) (w 0xbb419a86550c7a 0x64c355837305ca 0x3bc1a2874480fb 0xdcc1ca807d066a)) (q (w 0x18dc31481930222 0x195431e863b0c72 0x23aa03ec4970d56 0x124403e88f509ae) (w 0x195431b86390c76 0x14452d85690ece 0x19e203ec5590d56 0x1cb440d41118b52))))))) (q (q (q (q (q (q (w 0xd144ff88fb1076 0x195431e88a501de 0x23b431688d710d6 0xcd43558193155a) (w 0x195430d86b28463 0x1aac0f7823106e2 0x266449042318326 0x1aac03e87f90462)) (q (w 0x210a03ec0510ab2 0x1962118c90309de 0x156635584978afa 0x1a7e29f81c70cfd) (w 0x22c408580e1126d 0x1bac4fb46dd909e 0x19e434f87af070e 0x27ec4068309097a))) (q (q (w 0x158402581d50dba 0x22c42f185c10abe 0x16a40d8862f109e 0x12f44ff880c8dbb) (w 0x1e2c3c687ab0cee 0x18bc42788b10dba 0xf1236ec8b90b52 0x12f434f83870212)) (q (w 0x61c28d880d0612 0x6c4317865f0dba 0x257c46188b90b52 0x125c32886170a02) (w 0x1f42ac863b1166 0x1a7e3c6876a8a37 0x146e03e851b05cd 0x15d436ec6390cad)))) (q (q (q (w 0x1d162bb86588dd7 0xb943c0474d8d4e 0x1ec23a9c2c7058a 0x1d3446085710a36) (w 0x1f42ac86eb1172 0x1d8612a83708a37 0xdbc1b982890681 0x1dae0f482d08ecf)) (q (w 0x1f428d85590fd5 0xe5c0e7407d80a2 0x1e0619f822e8ab3 0xef2175c11b05d5) (w 0x2844497478b870e 0xa401582c08f1b 0xe141ea8a1c8f23 0x170c47647b18706))) (q (q (w 0x170c2aa493791e6 0x263612b89c492b7 0xdcc16282c9054a 0x3bc46589e28593) (w 0x27de066846a938b 0x27ee33b89570bcd 0x1a4f9c2ed13e5 0x197c4fd43f787ee)) (q (w 0xbb419a836e93f7 0xd0c3b082d09417 0x28763268a6a8ec3 0x19ea4a8c33712a1) (w 0x89c1984a69897a 0x191c0e582c6953b 0x2aee12f82d08397 0x25762e1895d06b5))))) (q (q (q (q (w 0xb1a55ec5270aa9 0x9d44ae4a5d94ba 0x13bc19b895c957f 0x25f40c887ca9583) (w 0x146c46089e304ee 0x18f41518aa71162 0x1f6a561ca870d4e 0x7b2562c27504e6)) (q (w 0x89c17282d105ce 0x1a8c0f781870662 0xa8c1628a5d01d6 0xba43134ac78c7a) (w 0x23741c183850f62 0xb14563897d13c6 0x1ec6351863d0546 0xc0c25e862d12a1))) (q (q (w 0x231c41888e5158f 0x314066846f1022 0x3ac07386a30f62 0x11be5438aa71586) (w 0xd6c31585a9143d 0x9d417688f90296 0x72c4be83370cbe 0x240c48080c91446)) (q (w 0x3bc4e28ac3106a 0x1a8c31e82a301ce 0x11be2378a870d4e 0x1ec625e830312a1) (w 0xd6c38ac7170e29 0xcdc1ad48318f7a 0x287e19a82d0938b 0x29ac561ca1108f9)))) (q (q (q (w 0x2b26326865f09de 0x1ffa565c2390529 0x1dc2566c7bf04ee 0x22ec45c8acf8c96) (w 0x7ec17682e70b0e 0x1a8c461865703ea 0x18f432a86a71182 0x2ad44bf4ad180fa)) (q (w 0x6c02480f505a2 0x288c16282c3013a 0xa8c0f7865715a2 0x11aa4bfc63d1162) (w 0x25fa2acc2c70ab2 0x9dc495497f954e 0x9dc3eb4ad18fba 0x9dc4794ad3923e))) (q (q (w 0x10ec54b4ad58f9e 0x1f5256bc0af0916 0x195256cc91704ee 0x18f413a87ff0d4e) (w 0x2b6e4bf82d908de 0x262256ec04905a1 0x195c3fc856909ae 0x1ffc351880105ce)) (q (w 0x1e743ba4adf8d4e 0x18f456f8a868eeb 0x2b6c4bf82d908de 0x11bc553884e88df) (w 0x31435183308f3b 0x18f416182c70caa 0x1e741a782d90fca 0x87c0d481a50456)))))) (q (q (q (q (q (w 0xc4c117446f88de 0x3bc44f43138646 0x18d405a8a9a8647 0x87411383328f3b) (w 0x25ae21d896a8667 0x11aa396c62f0e59 0xc9c1ad497f805a 0x1ec444e43278b52)) (q (w 0x225c415880b1362 0x195431d862908de 0x23043a688ba95b7 0x22e40fc82770f12) (w 0x146c40687cb1186 0x7bc56d82d314fa 0x64c0c8818702fa 0x18e431b86290cb2))) (q (q (w 0x23020fcc6550c76 0x146c3c4c7cb04ee 0x20c45354a7d85a6 0x2b6e32683370cbe) (w 0x202c4568ac50606 0x1a9c53e88971056 0x6440c981f90d46 0x11bc0a5817d030e)) (q (w 0x15a426b88a483f3 0x228c31b88ad0cb2 0x22ac13a86550c72 0x19642c6857d08de) (w 0x25a53ec46f112e 0x16c085802f0862 0x9dc3e589e393c6 0x9942c688c115bf)))) (q (q (q (w 0x29f4169851b1162 0x124253ec65903f2 0x2b4456c864f0ee2 0x11bc2be839515a6) (w 0x195431d86390c6e 0xbb40fa86590ad2 0xd3c28d826506e6 0x29f432c83958b1a)) (q (w 0x1c5c36f449183f2 0x1d262eb87488dbf 0x254453ec0e71055 0x27fc4058303097a) (w 0x225c456862d1136 0x1a8c35581f908de 0x99456f49ff8922 0xb4c28d88b11182))) (q (q (w 0x1aac0fc89ff15a3 0x228a4ffc4910d4e 0xb9c2c388a509ae 0x25e413a856908de) (w 0x22b444e88ab0c76 0x1a8c355846f112e 0x2b444ff84910d4e 0x7e424886ab0d4e)) (q (w 0x7e4237832283f3 0x12440778a7a8923 0x1f42248c1f903de 0x1634480827713c6) (w 0x196407782651196 0xd3c0c986ab0a36 0x22aa0fcc1f90922 0x6543e48277134a))))) (q (q (q (q (w 0xb6444b86ab00a2 0x2b3c452449188de 0xbb42c6857d1156 0x1964451849106e6) (w 0x1aac55486391362 0x225c13281fb03ea 0x7e43f482d900a2 0x2694566405188de)) (q (w 0x1fe20cac6ab032a 0x26943ff857d159e 0x1fdc0ca837305da 0x196431b86391002) (w 0x9940fd81f50caa 0xb5c3f5807d0d56 0x1460fc805105a6 0x3bc32c839510bd))) (q (q (w 0x213c3f281930d56 0x14442582d305ae 0x197c535405188de 0x6561cf83bc80fb) (w 0xe3c1e38a250e35 0x7e62d485af03eb 0xb2430f859f0d15 0x7ee18f836f058a)) (q (w 0x73a164c4ef1259 0x2a0a1cac0310482 0x6941ca4047808e 0x11be2d2866c872b) (w 0x14aa1dac3810769 0xe0c2254491870a 0xe761bf839c8897 0x174a0f6c1a703d9)))) (q (q (q (w 0x167c2de44d78b42 0x14ae2cf85be8a37 0x7320e7c1a5039d 0x6940e941cd834a) (w 0x16be2d085d483a7 0x28a22dec63d1489 0x6944c645bf8c7a 0x5562d081548ba7)) (q (w 0x1a3a2eac6a71349 0x67c0ed466d818a 0xe3e1bb838e83b7 0xe9a1d2c3790749) (w 0x6740dc43a786f2 0xe361bb838c8373 0x277a2e8c5990ba1 0x1914502468f80b2))) (q (q (w 0x263632489f68e37 0x2a6a4efc64b1291 0x193403e49e38c5a 0x8f6194823c80fb) (w 0xd4a164c64d0591 0x167c50d43538912 0x4be115812e93ef 0x1cf23b3c17f0ecd)) (q (w 0x15ac3b8473d8ad6 0x27fe25d8aaa8ee3 0x1324a2c62b1289 0x12244f7404d8912) (w 0x4e625c813893df 0xc9a502c62d1499 0x193c56043278c56 0x28963258abe9437))))))))) (q (q (q (q (q (q (q (q (w 0x7e24aec64b12b9 0x166437441f98b2e 0x1e35b80068dd3 0x86a04dc6c90135) (w 0x1bbc10d46b78dda 0x86e379821a8d93 0xf1a171c70705c5 0x1cac1e346ed8e52)) (q (w 0x1bce39783c68ddf 0xf1a383c731078d 0x1d4424a43c78e66 0x1ca63c98612892b) (w 0x184a395c7990c25 0x1e54309472f8f2e 0x1b6e3d986da8c27 0x125204dc7b30135))) (q (q (w 0x1e9c39444958f4e 0x1b6638b86d88e53 0x1c82171c71705c5 0x1e7c35b47178f3e) (w 0x1bb63cf86ec8d6f 0x1bba364c7a10d91 0x1e6c37046ef8f42 0x1b8e3cd86e28dc3)) (q (w 0x1df2390c79b0e49 0x1dfc3bd47258efe 0x86e3bf821a8e63 0x1b52379c77f0de5) (w 0x1d5c38e46d58eae 0x1c9e3ab87268e3b 0x1c1a003c757000d 0x1c3436347078eae)))) (q (q (q (w 0x1b5e38686d68d8f 0x6a386c8dd0035 0xe0c00d43cf879e 0xdfe1bf801a8707) (w 0x6a399c8530035 0xdd400d475191b6 0xe061c0801a86eb 0x6a1c2c3850035)) (q (w 0xf5400d43cb8796 0x1d5e441801a87ab 0x6a3bdc8d30035 0x22c400d477d918e) (w 0x1e4e472801a8eff 0x6a3cac8e10035 0x235c00d47979196 0x1e6e3f7801a8f33))) (q (q (w 0x6a3cfc8cf0035 0x1f3400d47a19136 0x6e408801a8f4f 0xf6200cc01907b1) (w 0x3c1ec47b390ae 0x5600a83d8801f 0x1c321ecc8730f65 0x6ac248470d90e6)) (q (w 0x1cce0cd87328923 0xdd23a8c8710ea1 0x6ac1c2437590aa 0x1ece31e8a22870b) (w 0x1dea3abc8470ead 0x216c3be477b90ce 0x1dfe427877e8efb 0x1e523c9c87b0f25))))) (q (q (q (q (w 0x217c3cb479590ee 0x1e6643587988f2f 0x1e7a3cdc7e50f35 0x212c3d0479f90c6) (w 0x1e9e3e287a68f43 0x8f200dc8070035 0x192c39e423d8c86 0x1dc632587708e7b)) (q (w 0x7e2196c15f0659 0x192c4d541f986ee 0x3ac070877e8f8b 0xbf417f88228f9b) (w 0x297401581ce8fdf 0x3841bf4807858e 0x18ac088481181d6 0x214e3a982d08223))) (q (q (w 0x83411cc23903a5 0x7960f285810d1e 0x1a3e45585c31149 0x3ac40883810781) (w 0x704163485781c2 0x190c441c2a310e7 0xbfc181880a9137 0xa7c087809a9163)) (q (w 0x3ac07087568137 0x3ac07087a0821f 0x232e0f18560918f 0x1e02467c69f0a71) (w 0xdcc1b782810512 0xa9401982c28f03 0x95c117812f825e 0x7ec1b9836f047a)))) (q (q (q (w 0x8f638c838c83f7 0x24e449e85670a71 0x10f450a45678c56 0x76438148d3887e) (w 0x190c0fd470383ae 0x90c0e741fb863e 0x187c16182c50066 0xb12240c4810d1a)) (q (w 0x8ba097c2a5025e 0xdaa152c2890502 0x13744ec461f866a 0x105c20d83c691af) (w 0x16ae2d585e091b7 0x237641c817f0fa9 0x128c470c4dd0a1d 0x252c499845c91cb))) (q (q (w 0x143c3ad8759130a 0x27662e085e49357 0x1e2470c4a711c1 0x170c55e42898512) (w 0x288e06a8468942b 0x3c00a80190efd 0x293603880969453 0x29ae038805f012d)) (q (w 0x1452541c5271509 0xce434c4a858836 0x68c29c88649537 0x3e44164aa9833a) (w 0x2afe2d485369557 0xddc1be88d111c6 0x2b3625885149583 0x165c2ce8679124d)))))) (q (q (q (q (q (w 0x2b4632f8110959f 0xc32569c8f511d6 0x12c42b3430d8e12 0x198c33d47098b52) (w 0x2556324895495b3 0x28d631585a91469 0x2b7e124824b0d2d 0x2b861bd837708b1)) (q (w 0x8c1c683f70e3d 0x166c29c4ae386ee 0x3ec07987928b37 0x2b661798ad895cb) (w 0x2b9e12582471579 0x100620084070aa5 0x101e18f831d1045 0x2ba6321831f1385))) (q (q (w 0x14da575c3dd0719 0x166434a4aed8a4e 0xf9c29b4aef8b3a 0x2bce32488f495e3) (w 0x166a219c433077d 0x8d433c459b8b2e 0x14c44bb4af58b6a 0xdc1bf45318ce2)) (q (w 0x2bde273850e8ce3 0x3c00c80150ef5 0x2bce3218af295f3 0x28a2338c1a50ce1) (w 0x199c34b4a29917e 0x11ac1f884d495f7 0x292e2e08a4a95fb 0x6400780150f2d)))) (q (q (q (w 0x29742ac4aff91fe 0x255432482a70182 0x1a742ff869a8ab3 0x19ae33586908d37) (w 0x270a34ecaa30d35 0x1924580c31d01a6 0x2c160e385369607 0xba623782e9025d)) (q (w 0x11be22c85350ced 0x73a583c4e71085 0x2c2631e8a450f66 0x139c585c65f0d79) (w 0x2952587c2ed161b 0x11aa588c4e509ba 0x12c42874b138ce2 0x2c5e25c850e962b))) (q (q (w 0xa0e1458283045d 0xa2e0d481a50585 0x14324fdc41d13f5 0x1d74288450d8eb6) (w 0x11044aa4b198bce 0x2c6e330867692ab 0x2c761f4839d0781 0xfa61e183e9086d)) (q (w 0xeea248c5a30921 0xeea58fc3c3005a 0x3042354b21873a 0x2c964c3845c9647) (w 0xcac06c4b278a1e 0x2ca631e85bf148a 0xec41db8b230701 0x178a1d8c9550882))))) (q (q (q (q (w 0x25b429c8abd03e2 0x143c4b98694876f 0x25ce1a5876a92ab 0xec622083b1090d) (w 0xe92200c4010a25 0xfec2a94b23807a 0xb42200c40107fe 0x2c422d4b2b83ba)) (q (w 0xbfc33c40b18716 0x2cbe1cb81ce965b 0x11aa598c0c51395 0x12e44a14b33872e) (w 0x1aa432c4b3582c6 0x224c59cc58d166f 0x26641994b3b8b86 0x197c3c14b3d8552))) (q (q (w 0x16a43c1c64b0b86 0xc945a0c895167f 0x17544498297167a 0xdc411d82650ad2) (w 0x222c2be888d06de 0x136435586590b0e 0xa041898b40967b 0x211c44884d9167a)) (q (w 0x15a41b785d51126 0x15f4446837104ca 0x1aac32c85871116 0x130c00780dc8627) (w 0x4c404e83330996 0x10a41dc82970216 0x148428f84310846 0x19641b8823b0626)))) (q (q (q (w 0x175444886ab06de 0x1a8c4cc41318552 0x12143968808852f 0x3bc0878885110e) (w 0x24f408843138c76 0x161c4ef888b0f6a 0xc4c1738657111a 0x225417f865f066e)) (q (w 0x21fc2ea8893052e 0x4c607388290262 0x4c4189ca8710f9 0x4441ab85e28667) (w 0x15a42c3888b0b52 0x24f43dc896d0e72 0x170c19b89df0f6a 0x197c31e82e7111a))) (q (q (w 0x1a8c44a86ab10fe 0x4c443e85d51126 0x4c607388290666 0x2024199c485021d) (w 0x104c1da435782a2 0xf141de808f0afa 0x3bc0758035005e 0x1a40858069021e)) (q (w 0x1ec444a43b98862 0x161c44544138d46 0xc9c265c6590987 0x18bc17f84bd0826) (w 0x324443888510fa 0x202408780ef0196 0x1754449810b0666 0x22544148357066a))))))) (q (q (q (q (q (q (w 0xd5e0738131052e 0xd5c209c063021d 0x224c1dc87c704f2 0x1cb444343578baa) (w 0x202444a888501de 0x2a2c14b8aad10fa 0xcd44238891154e 0x20a443f82650d56)) (q (w 0x1cb620783b48773 0x2cfa3d8c63b08d5 0xa5c443889509de 0x20a42ea889301de) (w 0x222c2be888d0ad2 0x2cf635586590b0e 0x27762d4865f13b9 0xd5c43f83b91679))) (q (q (w 0x221a098c0e70262 0x324085435781de 0x104c08543b980c6 0x1a8c32f88948827) (w 0x1c3c4a5865513be 0xb9c446833706b6 0xc9a59ec5d51126 0x222c44284bd066e)) (q (w 0xc0c59e86390c76 0x224c14b8279112a 0x20243e3887f0baa 0x61c0c881931052) (w 0x4c6098814b02fa 0x2cf615181cb021d 0x1eac23086090cfd 0x14dc3b6869f133a)))) (q (q (q (w 0x6b436182b88cff 0x2d0e065810e9683 0x193423e4b458826 0x2d263ac8b478d26) (w 0x19ec49fc93f0a21 0x18bc32f8309083a 0x20243e388951126 0x6140c786a50d52)) (q (w 0x12e444a4b4b8296 0x6143528b4b1012 0x3a427388289697 0x222451c81311112) (w 0xe643d84b4d8262 0x2d242894b4f821e 0x16a4582868096a3 0x143a582c63305fe))) (q (q (w 0x25c423e4b499692 0x22525aac50f16a7 0x9e42678b190b52 0x3c21387c70332) (w 0x2224448841507d6 0x2d5e250887f0296 0x2d663a587771505 0x2d5c1de839f0906)) (q (w 0x163444688930c9e 0x110c08480e70afa 0x25e42b4839908ce 0x2d1409884c30872) (w 0x2d3c4bc8b4d021e 0x4c444486551696 0xd5c5a6863b168a 0x138c1ab44c39686))))) (q (q (q (q (w 0x2d16349847c9687 0xae25a5c39908cd 0x197c09c4b4d814a 0x16c085413989ce) (w 0x20243e380c3169f 0x39c414815302ba 0x2d225abc14b021e 0x3bc443843b0912)) (q (w 0x2d0e07388291686 0x19525a4c4b116ae 0x22545abc6370d4a 0x4c44448b4916b7) (w 0xd5a5a4c4c3110a 0x1a8432a43578912 0x9e44e24b5d8c6e 0x2d7e5ae8893138b))) (q (q (w 0xbfc25883571615 0x57c26188850c6a 0x2d2443f81311112 0xccc0c187c696c3) (w 0x12742898809083a 0x3bc443843b0912 0x1ed43dd89850ebe 0x223419b85c30d36)) (q (w 0x2d7432b88930afa 0x22145b088950c6e 0x4c4444815f0986 0x22242738b4910fe) (w 0x39c41443338262 0x10742f343338666 0x2d2602b83828987 0x73a5b0c5870db9)))) (q (q (q (w 0x28433689310c8e 0x1e441608757054e 0x6144f0831d0082 0x138c5aa40a1818a) (w 0xccc31e887c8f23 0x3144e5889493c3 0x107452c4b6390fa 0x224a52cc5a904f2)) (q (w 0x15a42588a590b1a 0x16c153875694b3 0x60c0858041100e 0x296432b4b65818a) (w 0xd5c050887f02de 0x1f1c43e888516c6 0x222444589e116ca 0xd5e199887d0262))) (q (q (w 0xccc43e80c51679 0x16c3ab435786ae 0x5e408580df01ca 0x29662c3873893c3) (w 0x139c5b1c5c30d35 0x2ec3ab4b65866e 0x1f1c07289e10192 0x27860a981651052)) (q (w 0x278444284b31685 0x4c444483571012 0x19521abc33310fa 0xccc43e83570c92) (w 0x192406689c293c3 0xccc43e83571687 0xb1c01b810e96cf 0x1a1c4b184670c4a)))))) (q (q (q (q (q (w 0x192406689e116ce 0x43e199887d06ae 0x150e01b8543039d 0x7b404885771595) (w 0xb440048199008e 0x89c40381cf01ce 0x1d4c1e483eb07ea 0x4b426a8331167a)) (q (w 0x150c4c684670886 0xb1c16289790826 0x33432482a314ba 0xccc43e83570262) (w 0x1043ab4047821e 0xb141b3897d0216 0x19240668625088a 0x189c2a081ce87eb))) (q (q (w 0x42a209c2c714ba 0xa8c20945418082 0x42c1b382c093c3 0x126c4f0802d006e) (w 0x26344b183f109aa 0x4c402380a107ea 0x21f41ab8649019a 0x2d52016c10f0666)) (q (w 0xe6459740478c12 0x192401686548143 0xb6199887d06ae 0x43e3578719071d) (w 0xb1c098ca5d039d 0xd5e03980968667 0xb121f8c45d1109 0x9c2b043f58c92)))) (q (q (q (w 0x95404640278abe 0x1934496449b810a 0x2b2e2478b1493c3 0x2c5632a858d0d59) (w 0x18f41a785010cae 0xb43f382d510fa 0x98c55d4b2f8cde 0x22c04687c69577)) (q (w 0x202405f87568117 0xd6c0cb808a967b 0xcd41a5826104ae 0x22e037804f069e) (w 0x1f1a5b3c64f125d 0x20a40cb808d16be 0x22345b3888701f2 0xb440f4825d04aa))) (q (q (w 0x13c037808b8116 0x1b6434981030252 0x1d8c3ac87150d9e 0x140424780af0a1e) (w 0xbb44e5880902da 0x18f415182c5062e 0x211c59788951122 0x1f9c16a887d069e)) (q (w 0x1a1c4e0406f805a 0xdc2094b5f955a 0x19345aa843908da 0x2d7c44386870d0a) (w 0x16fc32a863d058a 0x221c246863d0546 0x5b4037888516be 0xa8c1628b2f112a))))) (q (q (q (q (w 0x1f9c16a887d0c7a 0x284233406f805a 0x1bc25084b3110a 0x272c2df8a5d1012) (w 0xb5443e863d0546 0x2cbc44a802d0fce 0x35406087568827 0x40c045812896bf)) (q (w 0x1c5436786d90d26 0x12cc28787630eb2 0xbc40482ed062e 0x224451b87b30052) (w 0xa8c0b68501108e 0x2945978895069e 0x104c5af8885091e 0xb43f382d510fa))) (q (q (w 0x22c04e87568117 0x7ac55b408b8826 0x2ade1518adc8827 0xd3c58480f51569) (w 0x160c2db4add956e 0x105444985c10d42 0x1eec2898b650d36 0x2d9c3498a310eb2)) (q (w 0x3ec07a88871052 0xafc56e8413111a 0x2adc19a804b02da 0x21f42268b29091e) (w 0x1f9c597889505aa 0x22c0088009005a 0x272c53a806e857f 0x1f9c16a887d057e)))) (q (q (q (w 0x1be5978895005a 0x105420e80950f8d 0x1d643048b44857f 0xcb63268513065a) (w 0xafe2eb8ab3057d 0xcb415f8b5d1125 0x221c4148197091a 0x3ec02280f50082)) (q (w 0x22c55b816d0a02 0x22540378885139a 0x21f41a782a3165e 0x1be01687e705aa) (w 0x2882045c04903d9 0x1d5a15fc311054a 0xc46168809d0092 0x9a18cc3190a1d))) (q (q (w 0xb6a294c5750a52 0x24b412886c90e0a 0x1bc447884512aa 0x8dc28787591296) (w 0xb6e32f86bd1286 0x8bc55681c91491 0x278c1a1833f110a 0x16f44e180a50622)) (q (w 0xb6c30182a30f66 0x21fc423889105f2 0x143c3ad898500de 0x197c35e82ed1286) (w 0xfc22dbc87d0c7a 0x180c4e18b01014a 0x24b416f82da87e3 0x18f42db880907e2)))))))) (q (q (q (q (q (q (q (w 0x2614037887f10fa 0x143c3ac894b0eb6 0xb6e32f86bd05da 0x45c4dc8409027d) (w 0x116c21f843d07ca 0x1d8c36f888108ba 0x1b4c287875b130a 0x1af44a182370436)) (q (w 0x4fe422888f0cbe 0x224c2e186eb1119 0x250c32a8a490d52 0x1bc43f865f12aa) (w 0xcf409f88850c76 0x24b412886c90e16 0x1bc447884512aa 0x8dc28787591296))) (q (q (w 0xad417b83091286 0x4fe16d865f0d7a 0x221455686eb1491 0x180c325845d111a) (w 0x250c16d82b5027e 0x1d6c4c2806f0d7a 0x223209fc65f0a1e 0x222c2e085291676)) (q (w 0x4fc2fb862b12aa 0x2d6c037887f0cbe 0x154a09fc06f10fe 0x2a6210dc47b1302) (w 0x18ac55f42b58c96 0x2ab444242db8a4e 0x4fc4cc88950962 0x6e43708a5487e3)))) (q (q (q (w 0x2bd420080250566 0x1d7c29c85370222 0x1eec49c893d0eea 0x170c34a87b50f6e) (w 0x18ac29387830c96 0x15f44458a49111a 0x22144bc85690b0e 0x197c25884a5096a)) (q (w 0x1a9435488951126 0x223c440813f07e2 0x155a09fc06f10fe 0xb440ea847b1302) (w 0x19dc28385e08373 0x1ed43dc893d12da 0x18ac32585c30d2a 0x2924449888d0cbe))) (q (q (w 0x16342be88951116 0x2ab45ab85690b0e 0x1f9c247888512f2 0xfc6037887f005a) (w 0x221c204c3af0775 0x116c527838712d6 0x22342be8979110a 0x1ea44a5873f056a)) (q (w 0x105428486770f46 0x26b42f0443f8cbe 0x1b862e182b50b6f 0x25e42b4857d111a) (w 0x10fc4a084b1110a 0x222c524862b0cbe 0x1f9c1f8813f0202 0x22543548893005a))))) (q (q (q (q (w 0x10fe037887f0d4a 0x25aa382c44108c9 0x2d8421f49818c9a 0xafe15f8766887f) (w 0x1f1c0b18809087e 0x4fc0ac882902d6 0x211c01687e707e2 0x1be037887f1122)) (q (w 0x28e427380f91051 0xa941b5406f80de 0xc444e1413f82fe 0x2a3a152c2a313ca) (w 0x2222188c69313ae 0x174a1f8c06f154e 0x9540f6443f867e 0x10fe21f8a4484ab))) (q (q (w 0x174e220804b090d 0x253a152c63d0549 0x18d432f84bd0612 0x1bc14b88888ecf) (w 0x6341328a8a8f8f 0x1d9c44688090f06 0x19642d485690afa 0x211c44885d51126)) (q (w 0x22243558aad110a 0xfc443e833500de 0x11f450882b4929f 0x273631c8654935b) (w 0x2224355894f0995 0x1f1c44a44cb80de 0x2a8c34b44cb8996 0x224c44685c31506)))) (q (q (q (w 0x1bc44485d50afa 0x222c1cf865f0ad2 0x186431c8895090e 0x221c32a8659052e) (w 0x1aac26584d909de 0x20a419a806f1112 0x2ae422f44cb868a 0x192c24b888c8f8f)) (q (w 0x1bc44486ab0996 0x1dc417687428997 0x222c2be888d03da 0x1240ea86590c72) (w 0x1aac32a861b05a2 0x253e265806f1112 0x89c3a184c70ec1 0x224c2bb81ed043a))) (q (q (w 0x186c1688049129e 0x222435586550cb2 0x19bc26583f100de 0xfc414b889487e3) (w 0x21f21f8c06f1112 0xfc443f82d5054a 0xc4a152c02d0fce 0x1f9c1f8887f05aa)) (q (w 0xb9c0f64313805a 0x18f415182d1156e 0xfc443f82d510fa 0x222a263c02d0fce) (w 0x7a444687711346 0xa940ea82ed098e 0x21f431e82a305a2 0x2254353889305aa)))))) (q (q (q (q (q (w 0xfc443f83130d46 0x1bc444802d0fce 0xb5452c887c854b 0xb43f383f110fe) (w 0x1f44f98b08898f 0x221c07a8829156a 0x197c16a887d01f6 0x222c2d4862b054a)) (q (w 0x22543538893098e 0xfc443f83130d46 0x1bc444802d0fce 0x277c173888c8997) (w 0x21f431e87a31296 0x197c353889305aa 0x21fc18986a3112a 0x222401687e707e2))) (q (q (w 0xa96152833500de 0xc0c3d98b3d0589 0x21f431e82a305da 0xc4c351889505aa) (w 0xb43f383f110fe 0xb6265806f1112 0x16a401682a50cf1 0x197c263888b0c56)) (q (w 0x1a9c3518893112a 0xb603788890626 0x1be293856b0a71 0xa9607984411625) (w 0x11a2189c6ab0a3d 0xfc631d8465006a 0x2b82263c06113f9 0x14a2265c4b10c5a)))) (q (q (q (w 0x59c287451f8b82 0x14a624484e10966 0x2d523a1c15d145d 0x2d2a3b0c4e302a6) (w 0x197c4bb40d181a2 0x732445c73b1053 0x2c7c59041cd8486 0xdf41bb811e8487)) (q (w 0x223657e8468823f 0x154a4a7c63d0589 0x18ac56049a39546 0xbfc08849f391a2) (w 0x1ce4468889913fb 0x268c15a4a398dd6 0x197c1be83790b86 0x112622487649347))) (q (q (w 0x178228dc3f30a35 0xb1249dc5371276 0x263423386250d0e 0x19145994a49819a) (w 0x29660b58a2e949f 0x190632080c714ed 0x143a53ac14b0a1d 0xe5c2334a7782b2)) (q (w 0x2a662228a4e951f 0xf0a559c1910215 0x15ac5414ab980da 0x2b762c788de957f) (w 0x1a9c57ac58f0cb1 0x27ce4f988e295fb 0x179208fc633023d 0x25d434d4b0184ea))))) (q (q (q (q (w 0x2c862c989789627 0x2ca631d80c71381 0x1c12597c3970775 0x7342a24705872e) (w 0x186431081cd8a96 0x2cce0f1820c8a8b 0x22ba54cc0bd1531 0x2cee35488e306a6)) (q (w 0x238c56089c70995 0x23524e3c8d10c62 0x15f43268a2b16b2 0xde44e386370cae) (w 0x271e24488d106f6 0x9c4c78abb02a9 0x235444086170c36 0x15a42b585710cae))) (q (q (w 0x2b062eb88d1138e 0x2204524811f1131 0x1dcc4d988e31272 0x23441bc8a831346) (w 0x19342b4863b0caa 0x2b04462897909c2 0x15f446a49a396c2 0x2b0446289791346)) (q (w 0xac439449a396c2 0x18dc34488990cba 0x238c2d381ad0b7e 0x14dc29d84a1014a) (w 0x18c4570845f0996 0xddc1bd8aad118a 0xa6c0dc44cb86fa 0x278432f83350e52)))) (q (q (q (w 0x132c35088e30c56 0x28ac3a38a310f76 0xde439d876509c2 0x28b4327837d06f6) (w 0x25e20dcc37b06f2 0x1224462837d8b1a 0x260c5ae8b3a8997 0x15b44bc8881118a)) (q (w 0x132c1bc81b90ad2 0x238c35489ee8373 0xde45ae86590e72 0x23542bb8979118a) (w 0x27be31b8a5e8997 0x268c46f81b90995 0x23224d1cb6111a2 0x268e4d18a2d81de))) (q (q (w 0x252c03e80e7105d 0x22bc4f9876514bf 0x1a9c355856911be 0x238c5b086550cae) (w 0x23244d188cd052e 0x2b744404a8381de 0x15a4468811f13e6 0x2b760c38484823f)) (q (w 0xdec05a84bd08c1 0x2b744074ae186ee 0x3ac070837515c2 0x18ac08f876d133a) (w 0x268c466829711c6 0x18f444c8b6111a2 0x47e541863b118a 0x197c0888a5f0f45))))))) (q (q (q (q (q (w 0x1a9c45788df05fe 0x226408f865914b6 0x3bc4648a830c7a 0x2d84468829711c6) (w 0xf1208fc9a3119a 0x1924163437580da 0xe64408476d819a 0x47e08f8855101f)) (q (w 0x27ca408c57713dd 0x193c1bc88d10892 0xa5c2ea88df16c2 0x237a1bcc0ef1192) (w 0x231446889c70372 0x233407788c9023e 0x1a9c466437986f2 0x3bc46484498996))) (q (q (w 0xde446a857d0cb2 0x197c51c44cb96c2 0x1a7c52d87ab115e 0x237c56089f3119a) (w 0x195c31b88e30996 0x2d841bc88d50afa 0x47c46280ef1192 0xb4412b8154823f)) (q (w 0x78c107898f0ac2 0x175c2b8888100da 0x234432b861b0c2e 0xde608f85690dba) (w 0x19641bc844911bd 0x28b446a811f0ad2 0x3bc0dc88c886f3 0x15ac46f86a7119a)))) (q (q (q (w 0x196436e88d106f2 0x83208fc11f0ad2 0x17c1de41b980ca 0x3c00c877c86f3) (w 0x1df2224c8f1002a 0x1df2265c0bb0192 0x135a05cc0b90186 0x9ec4d4425984b2)) (q (w 0x12740a9866890ab 0x124c1e346698966 0x197c4a1488187ce 0x2032468c62d0962) (w 0x197c4aa48d58656 0x1f0a4d4c4b11347 0x28324e3c16f02be 0x2dc1fb49f382da))) (q (q (w 0x643cd4a0d8156 0x28b63fe800f002a 0x28e621184290029 0x1a2412282e5045d) (w 0xa410442458d1a 0x19143824a5f8066 0x197c18489e68e0b 0x2a0e0648a5c93cf)) (q (w 0x24ba264c4c9133d 0x1384397899f9462 0x68421d84890c9a 0x1dc443a472f8346) (w 0x12e418186bc9583 0x1ccc18b87b295bb 0x2adc16880f103ba 0x24cc50e8335104a))))) (w 0x1a4c4a5847d0c12 0x1934151886f0336 0x15c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(5,117658348617861),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,1071984270166999137),(22,1376296),(35,304568916554973918433905401888),(38,37782695435645196773670965),(40,1843241),(46,8560081976655388745861),(55,107598678099293235598630948),(62,1720443782971269151),(69,126455515512999),(77,124824616379946375282065427),(79,117658012532766),(80,959375034069352613),(88,102762421323925919113617413),(92,7822126636516986896468),(104,120960574529669),(135,247610979993596671374374518788),(136,14020088513050473963580),(143,1253443),(151,9003038032051945513128),(152,604183654621506695800311414916),(156,4612122915973311488029),(159,579414276066963901515499298961),(170,131957435981998),(202,114362363740231),(220,1044928033423917189),(227,3121509),(229,1031423832416747653),(230,604184865318429929681886445700),(231,1026915284316102788),(232,16443228326),(233,1026919682631049348),(237,1324083581899038726),(242,69823878608783297181966468),(246,1035923583082487942),(250,262473514794756239832709087236),(252,37783101318059662709923844),(253,5192923326925279062997258722361504),(269,2393596711475411674350242604179526),(280,1135024764445753439),(284,1026919682966593668),(286,1747442840008957956),(289,8560316187478465282246),(290,5192923331761572821935160869372066),(298,1035925232349929606),(300,131957436039345),(321,8892384591956164354210),(324,61662338040781445480423556),(325,134153036538019),(331,2072801),(338,9002979498999208378502),(343,114852565098911132782338093),(346,1720442135448969310),(351,77379886400846562447302801),(352,103366241058964),(356,1720443782971244575),(357,13171538285660035973180),(365,107599010140684363347304516),(369,130870721258093759498174490),(371,1999079),(372,76171588000250308236583080),(373,75564874335441879278280861),(390,117268165960611931365933084),(392,1022574139820154865835433451590),(393,1013431976714576032),(394,8633927506343123763357),(395,9335106447525834768546),(396,302093036476403157884106948640),(400,8633945525139679756445),(401,98966314860596),(403,2535581005434108737882547498123296),(406,240188780625143531241325461535),(409,73752887527039391577047172),(416,8633945526239057166495),(419,108203214782563847118823494),(425,4612122915425703477313),(427,62870636653085369849487496),(442,1044949475913965721),(444,936857587298738309),(446,1974485),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(454,1459212463857246212),(455,1459221259950268420),(458,125355601207437),(462,1026937276964839556),(466,1468220762757849094),(467,1468229558850871302),(472,73753072179148057380036770),(474,1035945575865442438),(475,38825129559574344707721234465485113576522139844649),(476,99516540985477),(483,15053020595190753755202),(485,923326993851793540),(487,932334193106534532),(490,986377388634980484),(492,119860593524899),(496,114852565098911132782731356),(500,72544109475047531231707272),(504,120960574963845),(506,959370086871089300),(507,15089733908562725355524),(512,59490092511740755843565005894603890720),(515,869298644079050780),(516,1044962121573073092),(521,127008962560135),(537,8892375587506359509128),(543,73753108942018619788140721),(547,123709756727494),(548,981901280825409620),(549,981902380739747986),(557,12544200349672429617172),(561,2352999702199755993894608833871892),(563,120960574849172),(567,517285692445250616277695290870702271012946),(573,1540282755513507910),(576,633901773675243375687850434728),(578,87971467567237),(584,15436906723),(586,126035018123768025208995866),(587,2097383),(589,52896666541324006669254792),(590,102762273731957281459183645),(609,111225344855152483302244369),(611,761196308493181061),(612,1099002018432434381),(613,7822234722908043788372),(616,14130642861308592717904),(619,131957436039342),(636,8559973850677148033048),(646,125731864331660682236395552),(653,1080994217999245484),(655,127008961847393),(660,12986944724889839869981),(661,1135039063399170220),(663,77380144839928221734797469),(664,68623930875785650539425724779484037157),(672,87971199090823),(673,1049447026616762533),(674,70126147096801536703266948),(676,1062977070777794724),(678,17181769909),(684,7859258830839094722707),(685,13208364209366475784230),(686,2393604140929220610521119093817382),(691,126035128867289459990429732),(717,13134604256868827963428),(725,111225344864159682825683021),(727,131407076188334),(728,92919471218836),(731,14130714927699797540944),(732,76473561146694288360972484),(733,3121495),(734,12617949348),(735,12148048020),(744,13503521126143398363182),(745,122060220833927),(746,1974497),(777,128150638416193211930918962),(783,869298093987987519),(800,1139527817807241369),(813,17181941992),(820,240188780625134525140777033757),(821,9335151509363249086651),(822,9002880402216092672153),(824,108312969494662),(831,170160459457165872263389095287473587060756),(833,77682819061743790233108658),(839,1080990366486618164),(841,3383639),(845,210014103650366),(846,197369719930942),(847,3481957),(855,14351864145614343290884),(856,29319919509905216216023072),(857,8486358055704008655001),(858,14647012050793696116740),(859,14352044302795457003554),(860,8633945525140149616802),(861,102762974726248130534875156),(862,2535603292888472296343975930331168),(863,93394131665628081068408852),(864,1062977070778040516),(865,3547445),(866,98967321321497),(867,3350799),(868,14499618255385133416482),(870,943345977527269471525785878569),(871,3547417),(874,3318043),(875,3350811),(876,3547421),(877,3383583),(878,1900773),(879,3547423),(880,36876406948852789460844624),(881,3252519),(884,274853821881965740856030101538),(885,1892581),(886,14352044320389790793794),(887,14499618272979467206722),(888,14610298719827390726178),(889,14794766178158820032578),(890,14905446625006743552034),(891,15089914065743839068194),(893,3416373),(894,103367696007569365969592390),(897,17614360195764927671581866039235985412),(898,125908847091925),(899,14942340130748496445506),(900,1032479775865302696979031826468),(902,129202415255684),(906,3547457),(907,3187015),(909,1044961022799683748),(910,3318085),(912,3252551),(914,3285359),(915,3318087),(916,126035018231867610875183154),(917,130568490055422470280331314),(918,1035950524204638342),(919,4501528024874058686499),(920,3285353),(921,80273342496803),(924,1900725),(926,4612194981816907989030),(927,3449173),(929,106389641527148872540086289),(930,17181843687),(932,132506789249108),(934,16175128801),(936,80273342496875),(937,623995531359238162279860240532),(939,756685010740740136),(942,3023201),(943,3514721),(944,292183169117072673797705031709),(947,37783285717943655541940253),(948,3449189),(949,127006345150639),(950,959366238378950809),(952,4612194981816908087334),(954,3449191),(955,3481959),(957,1026900988382969956),(958,954843394345042004),(959,864771401797632064),(960,77379886400860856299815057),(961,37783101313563761341874224),(964,8855301925678172479529),(965,114362497957957),(966,14130737436900499054677),(968,292183169117072673797705039903),(969,1134987379439861884),(970,1080944183911415920),(971,963850593599782998),(972,1035908187637710950),(973,684627416702812184),(974,102763306749625409194074141),(975,1008886589873487968),(976,810728206269186100),(978,1892533),(979,657604719426961424),(984,117112082825364),(985,12617949317),(994,115461898264398732506693694),(995,19275996696640531701773557191911440404),(998,105563385004096),(1015,1134992872366907445),(1027,73752887527039391577047177),(1031,117111210131609),(1032,16980517095),(1043,711649014467035166),(1044,124826203092717423957786674),(1048,14130498728526183006240),(1065,623995531359193124633513787540),(1066,8633945523490613698722),(1067,1044924184260575364),(1081,9002826357370692731013),(1088,123314455468334038047637570),(1089,1098977826223325317),(1093,103065538339654098813075506),(1094,623995532539951397781544075412),(1101,1139510222869659781),(1112,810733703222796349),(1123,98966315237428),(1125,1071984270166999209),(1127,128452648465125391567962148),(1128,37782916796577929780437024),(1129,2150145892881844370974053398265860),(1130,9334917296341484306460),(1131,1720439935351873598),(1133,123314603042287727034376258),(1134,8412584580857035210768),(1136,12986944727089064181789),(1138,12986944727089064615968),(1174,1720443785051881534),(1175,12618104422856315822165),(1176,6383316631413488566420),(1177,210013029818430),(1178,8523332619641111781512),(1179,1080990368634101844),(1180,3416421),(1181,2353039321721917269672125079879748),(1182,3416445),(1183,14056855885013754445856),(1184,2535603292888878138225496202870864),(1185,2535603292888878138225496202870816),(1186,309521885785522518650746675232),(1187,1071984270166614182),(1188,14093861976347406819390),(1189,3383679),(1190,3137917),(1191,103366241173652),(1192,37783211921961261162004511),(1193,84121498599454),(1194,302093036956032015699217678368),(1195,3121521),(1196,2535603292889062664220725840937040),(1197,108203214796074646000910374),(1198,279805582186631672750512930848),(1199,141304223498304),(1200,141295566454848),(1201,990909030104211609),(1202,17181941929),(1203,16980385961),(1204,810716109090488360),(1205,292188911588520834529724375060),(1206,3481969),(1207,869283249036984350),(1208,2892119),(1209,127005539819679),(1210,14130642861308324216864),(1211,124826092412252981700476978),(1212,1900757),(1213,1892565),(1214,9002826357370088792197),(1215,9002970490149545255045),(1216,35062317171089653531058196),(1217,2097321),(1218,3416405),(1219,2892117),(1220,128103306002456),(1221,9003074083391570215081),(1222,959382182505652377),(1223,1044962122311188649),(1224,1044962122311327913),(1225,8338612924540942352408),(1226,14130642861308592652320),(1227,1720443785052012638),(1228,2097405),(1229,1720439936224313427),(1230,3514709),(1231,15827837891681777803349),(1232,1720443785052012606),(1233,309520677191744297348612423712),(1234,2097393),(1235,689132662241525788),(1236,309520677191744297348343963680),(1237,2352999702804366491168060356165652),(1238,302093037066739501738970767442),(1239,3023207),(1240,16442687540),(1241,1999017),(1242,11342413876),(1243,15200554017583478210592),(1244,2150158270771006118241827568320546),(1245,1098995419684708499),(1246,17181843637),(1247,13171484235866900856880),(1248,1098999269787607188),(1249,134153036538004),(1250,96718234826097955610812433),(1251,711647912471830561),(1252,19275915559573569796066474858350149652),(1253,139100368904340),(1254,2097381),(1255,9297843613625530097688),(1256,7822144650911939199040),(1257,725165861937872926),(1258,127554691555464),(1259,3383655),(1260,13577880060690558484528),(1261,1720439935150309427),(1262,309520677302483314084187455536),(1263,1720442135448969278),(1264,1720443783441211454),(1265,102763306749625409193877524),(1266,1098981675319574661),(1267,14020088509750864945181),(1268,302093037066762025235068084265),(1269,15348200035464847687728),(1270,7895855029177391915049),(1271,16980517096),(1272,1711436585662906428),(1273,711652310518341665),(1274,106389051217826614903808017),(1275,76171182140357687318487176),(1276,7896161325634938413108),(1277,2535588436701712380478072191057937),(1278,114852565098909482709688373),(1279,309521885785468468857410125844),(1280,9003056068993060806820),(1281,2072808),(1282,309521886043754414385807376404),(1283,16175079605),(1284,29319845722928921512034336),(1285,1153027618216861757),(1286,123615801299355078483943430),(1287,3449175),(1288,3137879),(1289,115759001083088888255889478),(1290,108203214796074646000934950),(1291,129205501501465),(1292,5111771407403575510474127448834244),(1293,279805581928377254618262143007),(1294,1720442133703827487),(1295,11946737727),(1296,77379886400854259230040221),(1297,9003002017000365400197),(1298,279805582186631672750512873504),(1299,107598936367221066481573924),(1300,981897982156210240),(1301,12618009843965539008582),(1302,981897982155882520),(1303,106389641527148872540094481),(1304,3514711),(1305,139100368904339),(1306,1711436585461653596),(1307,139100368904325),(1308,1053966022494265479),(1309,810733700538114069),(1310,3121493),(1311,963862685005914137),(1312,117658348167263),(1313,114852565098911131373248581),(1314,134153036538020),(1315,77681896436254195749224500),(1316,77682819061736641729568921),(1317,1720506462113841270),(1318,62870636594536924620849285),(1319,125908377288852),(1320,124523971592764575579807764),(1321,107598936367221066481573956),(1322,14610298737421724516418),(1323,3137893),(1324,106389641527148872540037137),(1325,15571099841),(1326,1098977826827509908),(1327,792726454291046533),(1328,139104597377217),(1329,16980443329),(1330,864776896871931929),(1331,761195758737367188),(1332,114852565098911130903347229),(1333,7674638256169058181253),(1334,124523971543226079189901337),(1335,102765963206876661629493330),(1336,7121298999746992791697),(1337,1711436585126035516),(1338,12987232960764153921624),(1339,106389051217826615440695321),(1340,963875879145349161),(1341,963875884648546357),(1342,98966314582046),(1343,2535603292888287801877792377241620),(1344,20771540421460900840649393269991833620),(1345,9002826357370961207429),(1346,106389641527147773028835360),(1347,2097333),(1348,108203399286036679835312198),(1349,77379886400854259230048413),(1350,108203214782563847118676038),(1351,125908847075476),(1352,17181868263),(1353,954848893111279748),(1354,2535603292888140214412753074626580),(1355,37782178872765186920652820),(1356,125908376821907),(1357,14093861976346131390495),(1358,9298023808193663434908),(1359,14130714927699528908848),(1360,309520677302483314083717840944),(1361,3137895),(1362,103065538357668497993728060),(1363,15101075637),(1364,13135108664975164244003),(1365,118210385412126),(1366,2097365),(1367,15101239489),(1368,15772491888),(1369,1013394038731186312),(1370,105565935476894),(1371,12752167047),(1372,1044949476048183449),(1373,16040476847),(1374,108203214782563847118823462),(1375,13208400243661388685382),(1376,72540161326822468853481507),(1377,14130737436900499054674),(1378,1080943079768596521),(1379,4612077878328575647773),(1380,4612082383028855775263),(1381,106390084249006641368006681),(1382,106390084249003342833516576),(1383,1711506404651393084),(1384,1711436585461653564),(1385,114857251049340192068108348),(1386,8855391997672062066729),(1387,4612077878328240087065),(1388,14020088509750529499195),(1389,37782141889192951520952351),(1390,2535603292888472296341775363342365),(1391,1720442135784071215),(1392,8377261618678147047954947045335075),(1393,25390246427773483916345350),(1394,138552894587004),(1395,108203214755541699464142895),(1396,139101174407316),(1397,1459212464192790532),(1398,107598678076773038438522948),(1399,210014640627806),(1400,881448370657337264750505599044),(1401,134702322122836),(1402,17181843625),(1403,12986944727638819995679),(1404,8634103167071704154212),(1405,1720439936224051259),(1406,16175079593),(1407,981902380337037398),(1408,111225344864159681416273961),(1409,117110941851805),(1410,2535581006341135292622127065735221),(1411,1134993975838253151),(1412,1026924081281597608),(1413,309520072249205632218914324512),(1414,309520072249196622818757050399),(1415,467979118061818225921490157599),(1416,14610298741271156064322),(1417,33249039131139350811099168),(1418,1135041262154154176),(1419,106390084249006641569333277),(1420,2292179711696774801765023678332960),(1421,14020088509751603462235),(1422,8560316187477793636484),(1423,127557309087877),(1424,1745065),(1425,1468220762757849127),(1426,106691983639995675218427924),(1427,2352999702804366491168061698342932),(1428,990910129816969369),(1429,104465551450281),(1430,114852565098911132446892085),(1431,1044961021927227590),(1432,139100368904345),(1433,1044962118485704840),(1434,2535603292888878138225495933952025),(1435,16175136961),(1436,1974465),(1439,37783101295548812942360624),(1440,130872307921278477994967060),(1441,117110606307481),(1443,1860038329056813138),(1444,7785255666367503343748),(1446,93092785762510957579747364),(1447,720660062952104069),(1448,29319919509905216350322720),(1449,13023932792477925957714),(1450,292183169190877665041144496160),(1451,2072769),(1454,2072817),(1456,229),(1457,1720437186975481918),(1458,14093821435703349223455),(1459,12618036868861905264725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696085,get4 s2696085 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696085 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc162809d0e65 0xb440ee83171677 0xa8c437819b156e 0x176c5544b3d8c7a) (w 0x1a840e185a710ea 0xc5c12282c30d22 0x91631e886f0336 0x45c092808906b5)) (q (w 0x20940a181410102 0x1b1c36f82450696 0x1bcc1e3874f0da6 0x19742fc83ff08fa) (w 0x1a6434d893311ae 0x86410a80050006 0x1934151886d10a2 0x1d943878b3d066a))) (q (q (w 0x143c250851307be 0xe2708ae10eb2 0x2194434864b1429 0x15a42c4857f10ea) (w 0x1edc3ba865716ba 0x297c44d4005833e 0x1042c9820e8103 0x218400280028113)) (q (w 0x18f42c986530d46 0x123414b88608007 0x21743f181570006 0x22439980f301c2) (w 0x15f443440038102 0x2c22002c2ed144a 0x139c00280818b0e 0x2d74430887502be)))) (q (q (q (w 0x211431e8657052e 0x49606481ca800b 0x213441280030009 0xd0c1a5825b04ae) (w 0x195a001c335043a 0xd340978089040a 0x3d416782c3069e 0xa8c162809d0e66)) (q (w 0xc18b87b30c7a 0x2132001c19b10de 0xe5b0800316ae 0x1ccc19b8a830009) (w 0x1f8c07380e1104a 0x18f4352884d05b2 0x2cf442282a3156e 0xb6442240038006))) (q (q (w 0x18f40018654800b 0x12410280888007 0x4be31e89b28113 0x21d4432877110d1) (w 0x2184353858705ce 0x1609780048397 0x19540cf848f0395 0x3ec15241cb8cae)) (q (w 0x67c3538ac0840b 0x8542468860842b 0x161c2be886510d2 0x72c42c820510ba) (w 0x2092102c6550cae 0x1384273885d01f2 0x197c32585c312aa 0x85632a86a910ea))))) (q (q (q (q (w 0x14443081630972 0x21e431e85bf040a 0xc7440282ed0006 0x21bc35c81e910d2) (w 0x8160cd8005109a 0x193c21d888b13c5 0x86631681a30342 0x534553821510c1)) (q (w 0x86442e80f9104a 0x35442c81cb097a 0x814052809d0e66 0x1ae440281e910d2) (w 0x21bc0cd82ed063a 0x213400188790c7a 0x12459d8049000a 0x2c5a0a6c63d0546))) (q (q (w 0x34c3dd88050ebe 0x564397885913c2 0x72e277865f091a 0x21740e58aa710c1) (w 0x1ccc43280fb0c56 0xb14161809d0392 0x1ae4412822f0f66 0xcd41a18345067e)) (q (w 0x21bc0cd814d05a2 0xc43c863d0546 0x83a0a6c005109a 0x1040248089087e) (w 0xb0c04e8733156e 0xa8c43787b3058a 0xd0c59540898c7a 0x211404486b90393)))) (q (q (q (w 0x66c002884d029a 0x21d2002c2a310de 0x16a429c40898b1a 0x66e0738824829b) (w 0x15543bb87b900fa 0x19340d1819f0b86 0x15fc02888448397 0x816077885c83d3)) (q (w 0x21d40f488690396 0x19542b4884d0d4e 0x1f8c31e8739154e 0x72e0018879000a) (w 0x1ee415a84e70335 0x67c2e185550eee 0x15a4044864b0346 0x21e432f80050fc6))) (q (q (w 0x21a40e588610006 0x19da044c63d0cae 0x19b43d588050972 0x195455486ad0d3e) (w 0x21d4432862b0b52 0x1ce42b485770aea 0x197c0e588610112 0xc43c80050fc6)) (q (w 0x19da001c2a30c7a 0x21942d48aa9038e 0x192406a8872800b 0x66e03682108113) (w 0x1f8a0e5c99b08f9 0x189416341e981de 0x86634e8554842b 0x16432862b0009)))))) (q (q (q (q (q (w 0x1ca2122c4d90569 0x68c0d0862d0876 0x197c27082b484b7 0xad428f8868854b) (w 0x67c4ad45758d2a 0x138434a419f8346 0x12c435d469d8cbe 0x96e32f825a8d77)) (q (w 0x21d22acc4450ab1 0x1b1e4328aa90b52 0x1cbe00182d51091 0x15a42c685870d8d) (w 0xc424862f12f2 0x185c2b046c79272 0x1b1e36388588e67 0x214600182d31091))) (q (q (w 0x25e20cfc19f10d1 0xdf442c486d8aee 0x21ce4bc885890df 0x21d4439857d033d) (w 0x67e363877310de 0x1b1e00182d71091 0x67e0cf856910e5 0x15d428585db0009)) (q (w 0x1d6c32f84e10d3a 0x67c24484b10f6a 0x96c52d88610aeb 0x2d425e8a8084b7) (w 0x18bc0ce81a10612 0x2a02437c0031092 0x2124317819d0342 0x96c43a48738006)))) (q (q (q (w 0x67c2c9825b966e 0x96e12d819e9137 0x68432f87290ae9 0x163443a843b0346) (w 0xc424862f04b6 0x144430425b833e 0x96e44d884504b6 0x164c2bac2d31089)) (q (w 0x213400188490cb2 0x1e8c088489b84b6 0x1a9c43a865f12ee 0x212431781a30342) (w 0x1e44412495b8006 0x21142d8814b02e2 0x21bc052880505a6 0x2184258848910e6))) (q (q (w 0x212417f843b12b6 0x67c12d884d0006 0x2d84432425b9136 0x1aac329425b84b6) (w 0x12c442288610b26 0x1cbc22e82d7109a 0x2cc21d862f0e76 0x20a424580031092)) (q (w 0x18bc0d181a10c72 0x1f8c00188490876 0x21323c8c19f04b6 0x2124355895b05fe) (w 0x1172402c6590006 0x201443084b11116 0x219436388450b26 0x18bc0d181a10f22))))) (q (q (q (q (w 0xc42480b30876 0x67c12d87e30916 0x6862578a84833f 0x21e212dc4e10a15) (w 0x194a3c8c19f16ae 0x21342ba88058b26 0x18dc00188490f22 0x21122bac19f10f2)) (q (w 0x1a9442688511366 0x67c43c86370aea 0x15d62c98844833f 0x67a260c3df0981) (w 0x1cbc0f4419f8c9a 0x1e460cf885d0e5f 0x2bd2412c58f0cad 0x1e4442688298d52))) (q (q (w 0x21461cf83c08f23 0x67c42e86c703d1 0x21120f4c791108a 0x8123c8c6c71642) (w 0x1e443f18205833e 0x1f8c36385748f23 0x15d632b8205840a 0x142b5899110d1)) (q (w 0x1aac430865f0962 0x7a443a819f10ba 0x21643638845040a 0x18e443286170f22) (w 0x19642ba863710f2 0xe1c1e04575840a 0x21a429e806d075e 0x15c42b58769108a)))) (q (q (q (w 0x197c33b80050f52 0x18e425888650b52 0x296c32b887910c2 0x6742ba87e316ae) (w 0x21d40cf885d0346 0x1e4442c863503d2 0xe10280031092 0x2174001872f1099)) (q (w 0x1840854003833e 0x67655182b4800b 0x270208fc11f0fd9 0x334265419f8c76) (w 0x7a63248a228347 0x2202102c57d1405 0x2a404d44cb8b2e 0x156600b85588137))) (q (q (w 0x7922bac62f13cd 0x190c24041e58012 0xec632483b08903 0xc42363c6491491) (w 0x19cc29843118c9e 0x72e32681ca8a63 0x13fa196c4e10659 0x2afa27dc4fb07a2)) (q (w 0x193434e44ff8c96 0x79602c81e48ce7 0x1a761e080351639 0xf1a10cc64b0431) (w 0x14ea397c4a3095e 0x1e4629381b10c66 0x27ba087c003021d 0x1a844de47e38b1e))))))) (q (q (q (q (q (q (w 0x21162c786528fdb 0x832424c91515f1 0x372426c05503c2 0x1162008c0110012) (w 0xfdc08783c70952 0x3245a7410f8006 0x1924098876c90b3 0xa8c0444131819a)) (q (w 0xdfc26a846c8113 0x1f72236c3cb07aa 0x82242ec7c10972 0x289c08841df83be) (w 0x21540ef822e90c3 0x223423683d700aa 0xc740d48625054e 0xb1c18d831f061e))) (q (q (w 0x22406686490582 0x3841c1846c80ab 0x2d0c18f831d01d6 0x19240448055034a) (w 0x5944014055819a 0x5743e040898f86 0x1e9a044c08902a6 0x1f6400a800f0032)) (q (w 0x142c4b8892e83bf 0xad2153c4b10912 0x2a7c34d446d92ea 0xf942d689b88f87) (w 0xf96001853b0a72 0xde2432c3af088d 0x13a434a43798732 0x13b44dc48698cca)))) (q (q (q (w 0x143a274c00309d2 0x1ba2437c51307be 0xc38146e98006 0x1abe00186ae8e07) (w 0xfda439c00311a5 0xc35a43f78006 0x1e00180068d6b 0x1bda37ac0030de9)) (q (w 0xc37846f78006 0x1ade00186b68de3 0x26e2364c0030d91 0xc57148758006) (w 0xe0018a0c90f3 0x1082302c60513b5 0x1bbc43a873704de 0x21bc2ee83ff04df))) (q (q (w 0x92c08f85990a26 0x1bdc39785108843 0x166413885dd0b92 0x9c49045dd8496) (w 0x1cde32b86170c6e 0x1224440c0ef1205 0x18dc31d880111ea 0x22362c986571117)) (q (w 0x1d7c388835b0842 0x1a6c0af87010df6 0x1a6433388d7125a 0x2232210c33709ce) (w 0xcdc27386fb925a 0x1fe403387d68e03 0xb5413c8b6503c6 0x1cda033c2d3005a))))) (q (q (q (q (w 0x139c496869b0b82 0x226e39789aa911b 0x234e47a86a111e5 0x226c4adc65912f2) (w 0x82c033888d0b9a 0x17e4496815f0422 0xb4c01682d5023e 0x166412586f704ca)) (q (w 0x139c34c86670d36 0x8cc3808593066e 0xb421082b9035a 0x17e430282d505a6) (w 0x19e19b84e70d32 0xb4c380c5930059 0x226e4ae8736911b 0x1a6c2e0888d12b6))) (q (q (w 0xcdc0af84e7125a 0x280c495497180ce 0x1cbc1c4846092eb 0x24640da86f710ea) (w 0x173c4ba86a10dba 0x24cc32c87370b9a 0x24b434d85990b82 0xb5408f866711ae)) (q (w 0x1c444c286990bf2 0x1a6c2e0889b06b6 0x19c4b88593125a 0xb4c01684210572) (w 0x17e4302815f05aa 0x19e19b84e70d32 0x502091c1230281 0x13040558421822e)))) (q (q (q (w 0x1bb436b87550246 0x144c43783ff078e 0x1c3c36d85990a1e 0xb2091c7130ebe) (w 0x1b940ed44c185a6 0x50c04c8039000e 0x2d8448c40078282 0x1ad436884208073)) (q (w 0x164c39b4099823e 0x24b434d85c116ca 0x1bea302c33709ce 0xcdc27384c105aa) (w 0x144c1ff872e8d6b 0x26436d87590a1e 0x2d408f85990006 0x9ba04cc0b70156))) (q (q (w 0x50a137c51310de 0xe242b985570076 0x1cbc2e88459000e 0x1b5c39287310de6) (w 0x275c0a081170da6 0x1d6c3ac86df130a 0x16640af826f0ec6 0x173439b40078496)) (q (w 0x181c2fc8099000e 0x47c05b80ab016a 0x57c46b86990cce 0x24b4499869b0b82) (w 0x1e2c9833709ce 0x1bd436f86d50841 0x1c2ee82710ec6 0x16640af80b50156)))))) (q (q (q (q (q (w 0x47c34c866711ae 0x139c19b869b0496 0x18142c9895a800f 0x1304091835b000e) (w 0x57c16a811f05a6 0x199c46b892d0d36 0x19c19b84e70d32 0x15fc32b40078d6a)) (q (w 0x9c30b86568077 0x1fe204cc57f00cf 0x26447d811781de 0x192c326869b0b82) (w 0xcdc273800705aa 0x164c0cd40078982 0x25e427c87f08133 0x222a091c2d5111a))) (q (q (w 0x143c32b862913e2 0xb5444681230337 0x1ed449e87bb0ebe 0x48e273815f000e) (w 0xe742d783f30be9 0x1ab40f181dd006e 0x83c1e283c30c6e 0x1b404c89b30cb2)) (q (w 0x1054125c97916c2 0x1304280834f0a26 0x1eec3af835b04ca 0x1c54446812309ce) (w 0x57c19b80070f7a 0x13ec086849e84df 0x10ac22480ef0282 0x1ab4258824b084a)))) (q (q (q (w 0x185430c86371116 0x25e413786570cb2 0x22340cd84a10246 0x139c280813b069e) (w 0x1d7c3da893d0dbe 0xb541ad82650f76 0x1c3de87150982 0x862003c15f066e)) (q (w 0x43629385c30ad6 0x48e37886e303b5 0x1e7a0a0c5890db9 0x242c00c800f002a) (w 0x92e1fb83c68337 0xef2137ca0f125d 0xac105439d87d6 0x2b440943f3841e))) (q (q (w 0x122c49740ad8166 0xe6406584668843 0x119c01483bc884b 0x13bc23e442b8732) (w 0x12c38644f98c9a 0x15ce028890a89f7 0x22422d7c361092d 0x1ff22e8c925051e)) (q (w 0x168446545dd81de 0x15cc44845f58b46 0x295439083a68ae7 0x181604e810a874f) (w 0x24a44248b3f1561 0xf3432a8b570c72 0x19642b483d707a6 0x3bc41f88ff09de))))) (q (q (q (q (w 0x24741b08265068a 0x16a433f46b58b5e 0x19fe31a8309097a 0x2522345c6370d15) (w 0x170c4ee46d18cbe 0x247419a82650dab 0x169434546d78b5e 0xb5c454468b8b3e)) (q (w 0x224429682231612 0x28b436b8925051e 0xf341e983d70d6a 0x24a42d7891d0c96) (w 0x1ad61b0835d0d16 0x1ad42b5856d0ba1 0x24522d7c5af123a 0x16be1b085af139a))) (q (q (w 0xb422e8cb611229 0xe7c27f46b583da 0x22e04582d08daf 0x1b6e44882d70bb9) (w 0x1ad655b82a30d69 0x2bfc36d86f19152 0xf5c1e983cd0452 0x1e0a36dc54f0b5e)) (q (w 0x66c37dc5a909c2 0xf3435486ab124a 0x24a4388c3d707a6 0x22c30d8b570caa) (w 0x153c2d7822904ca 0x174444886db0ada 0x1b6e5ab89288b5f 0x1742389c9830b5d)))) (q (q (q (w 0xd44a945d18ad6 0x2a841e284e109ce 0x10742c9806d0b62 0x77c355819b086e) (w 0x192c1e683d707a6 0xfa2392c9250b86 0x16c401a860509f6 0x245436086ab00da)) (q (w 0x99439285690ad6 0xa342d1859f07a6 0x1b6c2d7828f124a 0x23c21b4c71306d2) (w 0x1d7c4bc85150962 0x5ac2c985e50f1e 0xf34355819b083a 0x17442e183d707a6))) (q (q (w 0x2c8447843e9924a 0xfa4355819b091e 0x1b6c3898369145a 0x16bc146828f03be) (w 0xf5c1e983cd04ca 0x77c24b891c83bf 0x15f4013890b0d56 0x77c48e85a30b42)) (q (w 0xda6028802c83bf 0xa521f4c57d0abd 0x8a411185790b02 0x10d42f844fb83be) (w 0x1684013890b0d4e 0xa4c14a85a30b3e 0xa4e0ef82290446 0xa4a21ac2a30261)))))))) (q (q (q (q (q (q (q (w 0x8a411182950aee 0x13ec2fa429383be 0xb5445442938526 0x13ee45f86570c7a) (w 0x13ea2d7c56b0da9 0x39c1a645d183be 0x195c30d82d1069b 0x17443fe822d0452)) (q (w 0xb543fe422d83be 0xcd40e886568ba3 0x1b0603483c28be3 0x1b5633084a90ced) (w 0x130436dca871151 0x88c14a85ef0e27 0x77c45f822d0452 0xcdc07c883e8e4b))) (q (q (w 0x8b42c987248e5f 0x10c10081ec845b 0x7b62e388748087 0x80611682030e71) (w 0x1c9625884890a1d 0xed40a0869d0215 0x8a4149804307a6 0x8b4101897903c2)) (q (w 0x20fa021c0ef0296 0x24a417f80e715b6 0x22fc13286570c6e 0x22a4116820303be) (w 0x3bc47f80430402 0x22a40ef88bf0ba2 0x22fc26080438402 0x1c4c45f420183be)))) (q (q (q (w 0xa4e02181df045b 0x18f414985ef0cad 0x88c14a82011152 0x10e114804303be) (w 0x1f644eb86d70d81 0x19dc20a841d0f46 0x16a42b584b112b2 0x18e431d891511e2)) (q (w 0x197c3fe86570c52 0x24742e186a51252 0x1684355890b004e 0x196435489250b46) (w 0x2c401e887283bf 0x275c39f84ff157a 0x1ea420d8417140a 0x19dc4ac80b30f46))) (q (q (w 0x18f42d4856b1152 0x123c2588657122a 0x25e44788b610c5a 0x247432585c303be) (w 0x2494494865f004e 0x1aac35486a51216 0x23642d185950b42 0x39c41f40b18cb2)) (q (w 0x22a417f800703bf 0x24a405888bf0e72 0x7542f842019406 0x247432587710da2) (w 0x4443d1894b0bea 0x1ce445482ff0cbe 0x1a9c49280b1117e 0x280c49482011216))))) (q (q (q (q (w 0x1ce445484c10cb2 0x2452100c0b1117e 0x13ea100c2010dba 0x2c610087fd0162) (w 0x1552100c185103d 0x24e43ba806f03e2 0x164c3da87b71122 0x2c42b487110ce6)) (q (w 0x16a432585270c56 0xa4e35489250b86 0x1eac4eb8769076d 0xede29387a30f52) (w 0x12e44788b29103d 0xedc33b84a10962 0xa4c47f85931122 0x197c058862b0ad2))) (q (q (w 0x24942e185a90c96 0x1b42149c91d0d52 0x252c19a83d38c96 0x16562be80b089f7) (w 0x2c22d0cab10161 0x2ab426945a38b26 0x18dc3458689064a 0xf5c1e685a51252)) (q (w 0xf362d183690b3e 0xbb425c820106e5 0x16a41db81110cee 0x2452021c0430c56) (w 0x197c02182018b0e 0x2c42b4864b0b86 0x22442d08595123a 0xf342d183691216)))) (q (q (q (w 0x1ff416b86da8087 0x10e2d188910086 0x242c05882930401 0x10c35289290d56) (w 0xd7c04042018b2a 0x1ff416b88a90d6a 0x10c2d188910402 0x2c411482230b2a)) (q (w 0x178c1a889de8087 0x24f43c287b90222 0x16a43b989d70eee 0x1a6a040c65f0b86) (w 0x2242100c94b0e5e 0x285a149c0b10b26 0x24a21a8c2930086 0x9d42b489990df6))) (q (q (w 0xa4c02188bf0b42 0x161c48a857d123a 0x1c321e6c8ff0162 0x1a407284850c0a) (w 0x59c3ec883f103e 0xf5e0a5816f02be 0x170c327804712a9 0x286c0ef404789c2)) (q (w 0x11c250869105da 0x1ab41a887fd07ae 0x169447f83cd0ca2 0xa4c13a85d70b3e) (w 0x168402188bf0a02 0x11e058857d123a 0xa4c0f780430459 0xcd416986f083bf)))))) (q (q (q (q (q (w 0x128434882ed144a 0x169410087590a1e 0x19440f7859f0452 0x14042eb81df0d5a) (w 0x170c16c87fd07ae 0xa4c2d0857d123a 0x10c45f80470162 0x139c074883e83bf)) (q (w 0x11c16c87fd03be 0x11e02188bf0526 0xc9a0efc1ef0981 0xbb419a84250942) (w 0x22a458486b5086a 0x7bc114822303be 0x15f414985a104ea 0x23c40588587122a))) (q (q (w 0x12343fe83d70912 0x80602188bf008e 0xb04312868712c5 0x1b1c1cc85430262) (w 0x13044544131819a 0x8044948aad0262 0x122424688f10ffa 0x22fc14981ef0446)) (q (w 0x11c05885870086 0x23fc1a885dc8087 0x284c15a40438086 0x10c2b940478c96) (w 0x532021c29303de 0x2c631785270362 0x4c627285cd0d29 0x5360d9838b0a75)))) (q (q (q (w 0x236a0d9c4310a39 0x8062878513094a 0x88e33182f70cf1 0x1552114c65f0569) (w 0x8b62e182b50c0e 0x11fa149c4a510e9 0x1162193c3f70746 0x19e21a8c38915e2)) (q (w 0xc7c46a438b8b6a 0xf5e32e8694879b 0xfde0ba818d106d 0xe2a21ac94b15dd) (w 0x7c455e43018602 0x230c598880c83e3 0x2ec075879e8717 0xe2e1c587ea89a7))) (q (q (w 0x17820f5c1eb0ac5 0x2a6a201c3fb0806 0xe2c44b45738cce 0x165657487e88717) (w 0xb422cfc17d1005 0x1e4a2d0c1a9034e 0x10c11745a381d6 0xd060218340845f)) (q (w 0xc522d2c0431441 0x10c50c43158086 0x177602186b88ba3 0x2a2a190c0430641) (w 0x10c18b45f58086 0x3e021800e862f 0x1e020fdc04303f5 0x10c00a46518086))))) (q (q (q (q (w 0x660218018802b 0x14ba141c0430505 0x10c09f452f8086 0xafe02182be827f) (w 0x215221fc043087d 0x10c51c465d8086 0x198e06f87928087 0x1a260c28193102d)) (q (w 0xc32345c00f0f41 0x39c421430d8d6e 0x1ae60ea8abc8d23 0xfdc40b81811005) (w 0x1b060ee85dc8303 0x1a2e00c80150d15 0x1b461a0865d06d5 0xdcc1b7833f0cb9))) (q (q (w 0x1bc629385388db7 0x1bd2340c2ff0d01 0x228237dc2ef05f6 0x14ea386c7f50166) (w 0x2d43f447118a4e 0x1fda389ca3b0fbe 0x1cc6451872f8166 0x167e4e9859f102d)) (q (w 0x159420a826513b1 0x78c2c0893507e6 0x14fe2d4853e8b03 0x8ba39bc0850119) (w 0x1e4a3aac27f050e 0x61c406476381ea 0x70c52247818326 0xd2411746478c8e)))) (q (q (q (w 0x10743e543498696 0xd2e0a581830a26 0x3c00c80150035 0x2fc067879a8fb3) (w 0x14cc4bb47fd8fbe 0x207e19f822e8a67 0x16563f585951001 0x20fe46189cb1019)) (q (w 0x1b42424c1e305a1 0xa1409a86d18236 0x13bc53e485586d6 0x207e1a1881e90df) (w 0x222e18a83491655 0x223607880f50f3d 0x74a448c59f0b61 0x39c41b407380e6))) (q (q (w 0x226e2e585e283a7 0x1e6c1cf80650b01 0xc822c0c0f108fe 0x1b6c2fa88a984f6) (w 0x12f41848aa4917f 0x81c08548cb8f3a 0x39c41587390b7e 0xa8c4294207830e)) (q (w 0x1ce42df81ff10a7 0xd3c073882b0c7a 0x16fc42548d58cde 0x81c46a48d7834a) (w 0x2974445420783a6 0x222e151863d058a 0x4cc11d80650411 0xd240a3893100ee))))))) (q (q (q (q (q (q (w 0x3d407887a105a2 0x1dc42ea88aa80ef 0x1a3c0408abc91b3 0x2d8445185d51156) (w 0x1dc0ea81e3114a 0x5de0bb864d11ae 0x23c605288d71116 0x26ca47fc1550ac1)) (q (w 0x23c6478890b8c36 0x1c4a48ac12f1055 0x81c48a88f1025e 0x23c605284e109de) (w 0x1fd444580af102d 0x81c47888a1106e 0x13bc27080a511ae 0x23c614b88ac840f))) (q (q (w 0x231a103c2071369 0x179248ec187098e 0xa5c3c945e58eba 0x1fd2492c0eb01c2) (w 0x5da494c817015e 0x10ec56489151216 0x242e4da812f014a 0x20ac0b680e70fd1)) (q (w 0x12c43268ac916aa 0x98c0aa49158876 0x24ce326899e9263 0x245645089151369) (w 0x242e09782071216 0x2944788ac711a9 0x242c48a87131016 0x20b2103c207025e)))) (q (q (q (w 0x18f4162888b063a 0x2a9c429488b8546 0x18f414b873903fe 0x223441b41ff8b7e) (w 0x70444581ff10a7 0x29427084ef0b7e 0x28c43dd86989117 0x197c168892f066a)) (q (w 0xc7418a88c303ba 0xa8c162864d1396 0x12cc0a98b0c91ab 0x1e7c41387930036) (w 0x39c07580e115d2 0x16fc0e081ff0f9a 0xa8c31e82c505da 0x203436082d08037))) (q (q (w 0x19ec4f084bd066a 0x7fe17682a30cbe 0x165405784071019 0x24f43dd801b03fe) (w 0x235449787471462 0xa8c445863d058a 0x6e32680a511ae 0xd141b888a90db5)) (q (w 0x228441583f70d56 0x22fa0ffc4e109de 0xc321fbc18d0d56 0x19dc16f8251046e) (w 0x12c449689970cf6 0x26c432942518cbe 0xb7e45686a50b26 0x24cc3d687bb04a2))))) (q (q (q (q (w 0x4840ff83f71142 0x231a186c8970c9a 0x20aa2cac193000a 0x12cc0738b5502a6) (w 0x1c4c43785951142 0x6c44b830d1016 0x29446b843b0c9a 0xc360e485dc8037)) (q (w 0x2c9200dc2070035 0x81e21d85290966 0x165632f83031529 0x362360c6a71089) (w 0x1b6e04e800901d6 0x82a186c2a30619 0x8fc11d88458b26 0x18dc16782e5065e))) (q (q (w 0x1384258896a847f 0x193c46c88a1065f 0x7440ea81e3114a 0x18e44d888a3047e) (w 0x1da11fc2ed069e 0x8fc4d94077828a 0x26020a2c01b025e 0x5dc45084e10962)) (q (w 0x228a0bbcac91056 0x1dc415423f96c2 0x186c4d881d11592 0x6e203bc84b0876) (w 0x26ca0dcc1bd0b26 0x5da03bc12f00ee 0x1eec11641778876 0x21be3a58a310eee)))) (q (q (q (w 0x22ac45084e116ce 0x22b432987e30d46 0x164c32781771362 0x7540f182cd114a) (w 0x1de097801b00ee 0x39c1a481b901b5 0x26c40e88ac91056 0x10ec4d9809d1096)) (q (w 0x36e0978077089a 0x1cf445582eb0ea9 0x185431c89b11146 0x22944d982651096) (w 0xcc00585930422 0xb343d080290186 0x7540f081e3059e 0x51403b809d01b6))) (q (q (w 0x26d203bc12f08e2 0x1dc405843b0b2a 0x94203bc12f0036 0x1cec4ce894b0f5a) (w 0x201206dc4b108ba 0xb7a0a2c8ad0d4a 0x19340ff88a101b6 0x212c21d812107ee)) (q (w 0x292c2f940db912e 0xbb4147858f06da 0x291c2d4867b1156 0x28144a587ad0b4e) (w 0x278c32f873b133a 0x18e44d888a3097a 0x16a44514177912e 0x1b0432988ab0b12)))))) (q (q (q (q (q (w 0x1aa432941b98d56 0x228433985930d1e 0x1cec502894b0372 0x10ec25e89e30cbe) (w 0x19340bb803b028a 0x36c40588970876 0x6e00d812f00ee 0x225c563891d1015)) (q (w 0x39c2c9882b14b6 0x4bc4fc88a112d2 0x11c4226801b0912 0x18a44d9401b83de) (w 0x24645ab88b880ef 0x5162c4865681b7 0xad434a851f1149 0x5160a288a282ef))) (q (q (w 0x44200dc0770035 0x2a8c55e407792ae 0x138c0af8b548373 0x7fe3c68a1c83c3) (w 0xdaa128c5c31511 0x1a9c32c42df8312 0xfde52983e086db 0x3943bd80df1071)) (q (w 0x13fc40d458f9072 0x1d2c25987771042 0x17ce21d8a2b1412 0x226a360c6310f8d) (w 0x8cc2f1474b95be 0x37e06f87a08467 0x1d5626284cd0031 0x1ca422f82b10a75)))) (q (q (q (w 0xac631a89851272 0xa7c27683270995 0x1cec0db85310842 0x117c4e486c10e8e) (w 0x197c31a843b0562 0x1a020dbc0b30a4e 0x1e7425e899d0f5a 0x2b24420429f8c6a)) (q (w 0x2242158c43b01ce 0xa7c0528a1d0a02 0x1e8c4a5843b0b52 0x452193c2ff0222) (w 0xe9c14e82e30002 0x9a41aa85c309d2 0x10542f385e104e2 0x1364379851d0da6))) (q (q (w 0x10ec23f892f0806 0xbfc280807d0b3e 0x6c14f80ff023e 0x281425084a90876) (w 0x10ec2d4832713fe 0x1e8c4a586930f5e 0xbfc08887ab12da 0x632f82b10036)) (q (w 0x1a9c08ac2d50ffd 0x7942c0429f8036 0x14fc03783870ff2 0x1e8c34985a90876) (w 0x1eac4b687a90ed2 0x117a158c65f0222 0xac415b82ad0a66 0x252c39f807d0fc2))))) (q (q (q (q (w 0x197c08887a30f52 0x18d4154843b05aa 0x414f801b05fe 0x2492000c64d0d4e) (w 0x208c14fc187098e 0x8c40ff42b1816a 0x193423880e71086 0x6b4599892083ff)) (q (w 0x1b0c3dd82b916c6 0xcdc497874f1462 0x39c03688430462 0x193431a84710b26) (w 0x6c0ff860b0562 0xa7e14f87ee83ff 0x7fa158c0e50cc5 0x23fa0ffc01b053e))) (q (q (w 0xa7e0f1898f12e6 0xf041e2840b0769 0x7fc16a8800856f 0x4353892b0036) (w 0x1504070877a8003 0x1cc440c8187098e 0x7fe15480a5016a 0x2b240c384c70b1d)) (q (w 0xb8e21d85951032 0x7fc17182d50fed 0x6a0ffc01b0c6a 0x7fc48c42e385aa) (w 0x18143ca40018002 0x20840c384c701d6 0x39c0368841158e 0x11dc15a41ff8ffe)))) (q (q (q (w 0xc9e32685c3068e 0xeac2b08259041d 0x20ec12cc98f03c6 0x26cc073806d0c2e) (w 0x186c14f43558b26 0x1fe42c989b30c2e 0x1f419383550fc2 0x4443d189d71296)) (q (w 0x7fe245865f03fe 0x6b41c3884d056d 0x149c036806f0a6e 0xbfc35381fe864f) (w 0x384338885083ff 0x1dd410684ff01d6 0x2d8c10c87b703aa 0x86603685270b86))) (q (q (w 0xcdc10c82591241 0x195c42182310c2e 0x1b42c9892b01ce 0x1a9c23881ff1002) (w 0x18143bd41ff8916 0x61c263821981d6 0x39c41c8ac71032 0x7fc48c87f700da)) (q (w 0x600d80010916 0x162c0e2839b0a91 0x60a0800083ff 0x20da118c4c70f25) (w 0x16ec49742599592 0x2904326835593e2 0x10ec23882590962 0x12c42708354874f))))))))) (q (q (q (q (q (q (q (q (w 0x18d407383a686ab 0x241a1d3c01b05fe 0x41d3447f864e 0x417187f4874f) (w 0x18d41aa43a7874e 0x193400d835585fe 0x94c43a43a7874e 0xcb40a1869b07fe)) (q (w 0xbec17784af0946 0x57c19b86df0f76 0x1d3c518800703c2 0x10ec073892f1086) (w 0x243c00d84e111c6 0x78632683a70002 0xe9c0f082e31001 0x94e078876283c3))) (q (q (w 0x104455d85eb09ad 0x78c4c7856107e6 0x1ca4156853a85c7 0x25443da84531272) (w 0x18d421d865f00fa 0x241c327852705fe 0x39c42b883705c6 0x185c036801b10c6)) (q (w 0x1b7448286570c36 0x12242c9848b0fea 0x40f08489121e 0x1e04263880c8003) (w 0x24bc3a389850f3a 0x1f3441684ef0c9a 0x786073843b0d56 0x15fc0f1894705a1)))) (q (q (q (w 0x265c48383350b82 0x28c43dd82b50592 0x193432f84ef125e 0x22dc41b86a9121a) (w 0x78600d80e703c2 0x4d642a81470269 0x21d20a3c00103c1 0x1a542b9833b0b92)) (q (w 0x24f43dd82af0592 0x1d1c51884bb0952 0x18d4277842112d6 0x4da0f0c65f0166) (w 0x4de14283650da2 0xf141e084230769 0x22ec50281b7070e 0x19445c829f0b52))) (q (q (w 0x1dfc5b086170c36 0x11c407a80f10cae 0x2cc46088af0876 0x6de2c9865f0c9a) (w 0xa7e25d84a910e9 0x19340f081b71059 0x1a9c45788c10fd6 0x51c000801b0d56)) (q (w 0xc840ee83f2836f 0xbc09b42c986ca 0xbe164813506d6 0x281440b81810942) (w 0xd1443186351196 0x241209ac837111a 0x4d42d385a903fe 0x7842c98837111a))))) (q (q (q (q (w 0x1aa4486864d0cbe 0x233445b870d0fea 0x6c154843b036e 0x44b081470002) (w 0x4de1468a6a826b 0x2d54052814b0b61 0x18d421d896b028f 0x6c3f584e10962)) (q (w 0x604059896a8303 0x12c400d863509c2 0x60609a80011186 0x20843ed828d1499) (w 0x52c0ae841500c2 0xa9c4208795016a 0x3ac070896b16aa 0x12c431a843b01ce))) (q (q (w 0x1aa400d87ff09c2 0x107409b87be836f 0xa9c389814b082a 0x1e6c270896b16aa) (w 0x10ec07a80e701e2 0x176433b41378962 0x24f43dd865f0ce6 0x24bc15387471462)) (q (w 0xaa423881371482 0x281209bc4b10c6a 0x10ec32f86730bb2 0x252c3ad850b0962) (w 0x78622e873b130a 0x60400d8137036d 0x10ec0f04137826a 0x131c2d141b78962)))) (q (q (q (w 0x1274411818501c2 0x10ec4978747130a 0x138440081810036 0xcba09bc135026e) (w 0x6da0f0c6350166 0x107428a41b789c2 0xbc3c942a782d6 0x3d41a280f102ea)) (q (w 0x1cc108402f90f6 0xa340c480970a5a 0x105420b87dd03ea 0x144c517804f003e) (w 0x210c00581590206 0x208c22f8593005e 0x128c36789850eb2 0x1a4c25084b3095e))) (q (q (w 0x10844b5874f0e8e 0x18d4154843b08e2 0x24ac47180b301fe 0x1aa409b81e109c2) (w 0x193409a801b0302 0x8a452b83268017 0x83a017c5a91176 0x78c59982e30472)) (q (w 0x22e441684ef005e 0x1b7407386170c36 0x1b42c984710cae 0x22dc3f58afd1182) (w 0xbe4b086350552 0x241c23f8a570451 0x215c41b82e309de 0x1b4431847101ce)))))) (q (q (q (q (q (w 0x185c30d89050b52 0x1aa448686570dba 0x1aac3fa85930d56 0x122c2448961005e) (w 0x6c31a80010016 0xb5446140019306 0x6940d3820a8017 0xe8c1d0824a805f)) (q (w 0x1ce19b8b62809f 0x84209ac27912b9 0xb543fa413780d6 0x78631b89b28303) (w 0x5bc51740018002 0x7d620e82790bca 0x144a11cc297120d 0x1272125c5e10eba))) (q (q (w 0x81440d42c9933a 0xbbe02887f485c7 0xd2c17dc4850f99 0x1cec3ac849d101a) (w 0x1a84460843b168e 0x257c27086a50fd6 0x266435288971332 0x29d41dc87cc864f)) (q (w 0xe2c2598b470eb2 0x1fac21d83270552 0x26644af84e10d4a 0xf5c34643278cde) (w 0x260451884a10f76 0x2a42197c64d125e 0xb21a5c6a50c6e 0xc9c000838b85ae)))) (q (q (q (w 0x21a402784fe874f 0x24cc05387bb0ef2 0x2a4a027c4e10c9a 0x7ec3d984810256) (w 0x18dc18f828b15d2 0xc9419740a78d4a 0x13c22e84b31016 0x1cec3b28351029a)) (q (w 0x22ac3188527168e 0x21f444c868f1146 0x16342c380a7114a 0x13841a583a70ca6) (w 0x431b843b089a 0x4ae352832701fe 0x194c4508587014d 0xe2c1b486a50c6e))) (q (q (w 0x3fc000844d0256 0x147c45d40a7864e 0x28c43dd82b50d2a 0x4ae32684e1125e) (w 0x128425983cd0901 0xd440a6804f08ba 0x170c5a3873b0eca 0x22e4293863109c2)) (q (w 0x22dc2be85871176 0x18dc21d83690ca6 0x22bc000887f064e 0xe9c44b87ed1182) (w 0x4ac45c404f814e 0x20fa095c5f90c62 0x22e20a6c0a5015e 0x181c333841307ca))))) (q (q (q (q (w 0x1a6445d85c90b96 0x2adc19a87c50d36 0x16f43bf81ad0096 0x20341e68a33146e) (w 0x22bc4b584b30946 0x225c0a687ed1182 0x24e419380a7074e 0x24bc51887bb0e8e)) (q (w 0x257c33784e10c9a 0x1fb4460812b009e 0x257c05383a7112e 0x2d5c45e404f809e) (w 0x15a4531404f809e 0x15a432d40a7809e 0x26cc43f412b809e 0x230410288bb0ade))) (q (q (w 0x13c31b812b0d42 0x7bc1c5404f814e 0x4ae5a9850a814f 0x138c4c2841d0a19) (w 0x275432e820e829b 0xc96271866883f7 0x2d52193c06d13a9 0xc9c3f2432f89c2)) (q (w 0xd2e3ad850a864f 0xd461b08357103d 0x8b64eb894b0459 0xba1abc8ff0ac5) (w 0xe4c2dc4361851e 0xe9e16c804e8727 0x205a1e6c56d0de1 0x26fc037416182c2)))) (q (q (q (w 0xffe260804e87af 0x104e0c18485118d 0x1f243ac85291016 0x1a3c2b481f5168e) (w 0xb643f482050cae 0x266435188a109c2 0x10ec1ff88ab10fa 0xffe31b8b5d009e)) (q (w 0x2e20f6c5c503d9 0xa8c09240b9818e 0x10862b68790824b 0x21ca23fc64d10d1) (w 0xd7421f448186f6 0x10fe32585ae86bb 0xaba040c56b0101 0x15ac05842af8c5e))) (q (q (w 0x4c632581308163 0xf82265c62f1659 0x139c3a143e18c56 0xcb60af832c89c7) (w 0x21ba103c489040d 0x192c11644e98c96 0x7b62cc81ec845b 0x19fa10dc64f0435)) (q (w 0x15ac1eb450d816a 0xede2b783b687af 0x43a1f2c59b07c9 0x1894234410f8902) (w 0x34c32184cf058a 0x1a8c55644818656 0x43e316810e8a3b 0x18c4598820705c5))))))) (q (q (q (q (q (q (w 0xef2171c9110ff2 0x1ff41c380530096 0x272c22f87bf082a 0x1cec3c281f51602) (w 0x81c5a385c30fbe 0x2d74318856d0ffe 0x13c270843b0fee 0x10540ca85f28a3f)) (q (w 0x2c040348509070e 0x1e143e0845d08be 0x170c5a381f50e76 0x10ec31882071042) (w 0x1d64294419589c2 0x15a40ca8819168e 0x147c5988b5d0cae 0x138431b843b05c6))) (q (q (w 0x6561d38b61009e 0xa8c3d98a930589 0x2ec36d879e840f 0xa8c22687b3058a) (w 0x20dc0a88a1a85c7 0xb8c0a8c2ed01ce 0x1fd413a8b31102e 0xe9c5ae8297121a)) (q (w 0x18dc10281950472 0x65601683ff009e 0x18dc171c6a30ca5 0x6560f08194874f) (w 0x228222fc4ef00e5 0xda4244888905a6 0x257c32a4509832a 0x122431b85090a3f)))) (q (q (q (w 0x12241774509832a 0x122c3f381950916 0x54440b42ef832a 0x134c16241519662) (w 0x18dc15181510f66 0x8144838b5d121a 0x12245ae890d04ea 0x122431b88890a3e)) (q (w 0x1424177836909a7 0x3a0cac1e1032a 0x2022177c4290846 0x272c02780af05b2) (w 0x12cc5aa4509814a 0x14243ef864d09c2 0x142605289cb0876 0x147e0b3816d0fbd))) (q (q (w 0x1fd2284c9290a12 0x1422294c48b0912 0x14a402780a51396 0x14260ca852907fe) (w 0x10ec2388a4116a1 0x243413a81508a63 0x105429888890472 0x112c1e883b5077a)) (q (w 0x1a1408586270296 0x3ac07080e70a86 0x16fc52e82c5100e 0x11c402783ff0546) (w 0x195c0ca80a5089a 0x2d84102849116ba 0x13e31b85090caa 0x1d940e9894b08bd))))) (q (q (q (q (w 0x257c48688a10842 0x134c44489050472 0x2d74027848908ae 0x6545b082050caa) (w 0x7841b485090c6e 0x10ec326832e809f 0x6562a8847882a3 0x1ffa06fc0e501bd)) (q (w 0x5542b140e580da 0xb416c87e883c3 0x298445942398982 0xffe2f28512865f) (w 0x8ba225c03308cd 0x17040e5425784ae 0x1d642b286931296 0x13843588513073e))) (q (q (w 0xe141c0898e8397 0x117e25b887488af 0x1e52041c083011d 0x189416844d3817a) (w 0x35e04e80d68a13 0x14521ecc3d90705 0x18245a344b7896e 0xa2c4254531856a)) (q (w 0x14c64a585308517 0xd1a25bc41b096d 0x119a299c5c50742 0x170c23f453b818e) (w 0x134e06584d288ff 0x14fe22280c108d1 0x2d8a2a1c00f0705 0x275c4a584ff08ee)))) (q (q (q (w 0x62e0c581b28a93 0x29c20d9c3a30621 0x199c1f24311851a 0x26cc16c888e8aa3) (w 0x110424345658c7a 0x1606173891a8ae7 0x1d422c7c619090d 0x1aac4c1459581f6)) (q (w 0xda416a88bd0b37 0x167c09788a68b3f 0x23f407787fb06d2 0x1ecc07985948b3f) (w 0x139c21a87a28b2b 0x3e418f883d159e 0x3e441e443585da 0x16be57784e70b4f))) (q (q (w 0x10d42b2c5651179 0x160221ac8fd0b2a 0x10d631e84350c96 0x12e44cb894d0cf9) (w 0x20f440e892709ce 0x165c07c831d063e 0x159417685990b3a 0x23f421a85f70b2a)) (q (w 0x22f221ac9090ff6 0x5642d3456585aa 0x1ddc3dc85ae8b03 0x15a459b89228b2b) (w 0x16642ca834709fe 0x2d8448985650c96 0x15961d7891b073e 0x23bc26c848f11a1)))))) (q (q (q (q (q (w 0x18dc31d8487124e 0xe2a2cac5970c32 0x15942ca85979366 0x242421a88a70b02) (w 0x23f407787fb0b3e 0x15962d488d0886b 0x16062c68b371165 0x165648786a71255)) (q (w 0x19bc03e894d15a5 0x16a42b885e28b33 0xa0e18782828b3b 0xc3e44e804f113d) (w 0x2bb22cfc3a9090d 0x13dc2cf45a79272 0x3cc58f838289ef 0x108c1d484f701f6))) (q (q (w 0x2bfc02784488753 0x3ec079837e8893 0x1dd40f885388b3f 0x1e0c3da87b71272) (w 0x18ac29382290b86 0x126426a41f18b52 0x1266324846708d6 0x121a2d7c0690f91)) (q (w 0x16aa2dcc3810706 0x269c16245ab8836 0x16ee15482ed0606 0xeda2e4c57f06d1) (w 0x2b4c442862b0b52 0x24dc2c389b311d6 0x1ce432687a511da 0x22cc2dd8a0711e6)))) (q (q (q (w 0x18f414b88f5154e 0x3bc47345bb8546 0x23b22ddc5bb0b97 0x23cc3568a25040a) (w 0xd9c45983370e92 0x7044be88850296 0x39c07088330efa 0x253c07582ed09c2)) (q (w 0x23a431e82a3058e 0x1ce454385cb0b76 0x31436d81a28b77 0xbf400340c58b76) (w 0x16ee16988b28347 0x23d22f2cb6111d5 0x227400382ff040a 0x17ae0738833018a))) (q (q (w 0xa4a197c637065d 0xabc2d589e905ee 0x25b42b88ad30cee 0x1ed43dc8885127a) (w 0x16a433983f9131e 0x170455d84d702aa 0x186c31c802711d6 0x18bc32f82e70c2e)) (q (w 0x19342f5832f11ea 0x3bc07388e71482 0x31444e88ef118a 0x172a0aac5d70afa) (w 0x22cc41982ff0b32 0x296c07388f50dd6 0x22740aa88e9052e 0x20ca0aac57d018a))))) (q (q (q (q (w 0x22cc17f800701ce 0x31444e857d166e 0x1d34474881111ea 0x14ba0aac15511e6) (w 0xbfc00342938d52 0x56c1398ada865f 0x42c442805b0f9e 0x20cc07788e7098e)) (q (w 0x2e4070877d01ce 0x23d417f80eb1026 0x2e6062889d16ba 0x2e40c3800711d1) (w 0x204c5ae88f505fe 0x39c41980c5113a 0x1c2ea88e88173 0x31444e80b905fa))) (q (q (w 0xa4a05cc0e71066 0x2e42c04273830a 0xa4e0c187ce8173 0x15ac49b81b90ce5) (w 0x2d845ab88eb11ea 0x239c32780b911e6 0x22cc0aa88ed01de 0x80c35941b983aa)) (q (w 0x27443558a5b06e2 0xb3c16681b911d2 0x8220dcc8b302aa 0x994442806d037a) (w 0x16a4277878303e2 0x18e40e888eb103e 0x296c47a86550ad2 0x23cc42d82970d56)))) (q (q (q (w 0x1df407388330172 0x239c32780e101d6 0x22cc0aa88ed01de 0x2d5c45941b98372) (w 0x204c0c284848407 0x19cc3da893d0aea 0x23a410188f5126e 0x31444e88b30372)) (q (w 0x3bc47380b902aa 0x6e607080eb0efa 0x107440982930909 0x13020d1c32d0346) (w 0x27aa101c6371366 0x844283893904ca 0xe1c01b8b0515da 0xb4c4428593056e))) (q (q (w 0x18cc10188f50b52 0x18c47585270ad6 0x31444e81a316c2 0x2e4479815511da) (w 0x39c41980ef11ce 0x6e407080eb0efa 0x1b742c484c082ab 0x1664062889d0372)) (q (w 0x23a414b88f505fe 0x239c41981b902aa 0x2e447980ef01ce 0xdba05cc0c5113a) (w 0x3f2062c18d0642 0x74432a4155813a 0xa4e35486548347 0x2e4166c2d50fe1)))))))) (q (q (q (q (q (q (w 0x21340308456859f 0xbf607081e3041a 0x158a196ca3f0fe5 0x217c1d781a70356) (w 0x160c31c81cc87f3 0x16fc18e80d8839b 0x8941a685a081b3 0x1db2115c7e50456)) (q (w 0x1c6a0d4c1a50352 0xd360d581a50b0a 0x7c2283c593064d 0x1dec43d852f8ada) (w 0x2d845ab875710ee 0x209c27785071672 0x3bc42f864b01ce 0x5c009800d0456))) (q (q (w 0xbfc14545078fca 0x694500456d85da 0x14ae2a3852b0356 0x14aa2a3c94b07a5) (w 0x14ae0d581a5043e 0x141c435857d06ad 0x160611281ab034e 0x16662aa8b230aa5)) (q (w 0x14aa252c4a51635 0x17ae2c385cb8c72 0x834017806b0531 0xa6630388ce805f) (w 0x21ec2f585a90ef5 0x4c00680170bae 0x69410f802e8be7 0x260a017c225034e)))) (q (q (q (w 0x161c32d421f8d4a 0x212c06c85bc8bef 0x69400680170716 0x27ec3d340d981fe) (w 0x994146862d0962 0x87c105887b0be6 0x5c42d80d90b26 0x69c0d28013001a)) (q (w 0x2c8406cc5d70b02 0x2a1c1af85a08be7 0x17cc1c5884b0516 0x175c2c080d90c76) (w 0x211c2c9802e81b3 0x5c06c877f05b2 0x175c2c08013001a 0x3642b4802e81b3))) (q (q (w 0x172a017c5d7069e 0x15c44358867040a 0x5c01787570ade 0x15a42eb8013001a) (w 0x1a942fb402f81b2 0x784013428b8bd6 0xa2c3bd856b10d6 0x3642b4802f109e)) (q (w 0x4c00680170bae 0xbe11281ab034e 0x218c06cc59b06d1 0x16241b441e1805e) (w 0xd5a295c52b0517 0x8940d581a70bae 0x6ae01788630b92 0x170c32f80770bc5))))) (q (q (q (q (w 0x211a03bc5a90ad6 0x1dc1328275108a 0x69c0d2863d0ada 0x6ac3cc81e10efe) (w 0x21ec009800d002e 0x252c19a8afa844b 0xf43d185a10246 0xd1c088824704e2)) (q (w 0x192c32f877100ee 0x15ac43880810b86 0xb4c17f81ab0f32 0x3400b81e10efe) (w 0x21ec11287a10026 0x6ae009800d002e 0x6ac43386390a55 0xa5c01788630bae))) (q (q (w 0x19ea017c02f10c6 0x13f42dc41ab8952 0xf3c1ea850103c3 0x15fc22b4225805e) (w 0x1dec4fe87a086af 0x164c32b86390c7a 0x1e6403987b5127a 0x197c028875706ae)) (q (w 0x121c26c82970f26 0xf5441382250336 0xe0c1e583cf0702 0x135a112c0f9005e) (w 0x97e2b1855f04be 0x16620f0c0f903c1 0x1e6a1abca550e42 0xf540f0445785ae)))) (q (q (q (w 0x786280802f079e 0x1d5a27ec0850641 0x7840cd80510b36 0xf541e782251452) (w 0x17420f0c02f0796 0x1d02112c5870c72 0xa6622e8a050532 0x1e9c20e82770bcd)) (q (w 0x1f640c2810b00d2 0x29405980b5145a 0x1c2451487870532 0x16a42b881b105a6) (w 0x1e4c11284b10ef6 0x112421d86350912 0xdfc1c285d70efa 0x1440cd81e115fe))) (q (q (w 0xbc1ea83cb079e 0x1354063845680d3 0x1441e583d50cde 0xe0c31d84650f62) (w 0x1a6034802f06fe 0xf2c1698b571451 0x1e4c01783d5079e 0x1ac21b406980d2)) (q (w 0x1dfa0cdc3bb0782 0x166c3cd829985aa 0x164c1e0819b00da 0xdfc2eb80690eae) (w 0xbc1e583cf0702 0x1a409787a080d3 0xa8c17486268337 0xdfc1c285d7044a)))))) (q (q (q (q (q (w 0xbc1e583d50706 0x19bc0cd80690f42 0xa8c3418a868337 0x66c3c9844908ca) (w 0x7841c1837f070a 0xbc1e583cf07aa 0x1e8431e80690f42 0x32c235406980d2)) (q (w 0x78607087968337 0x89607080eb0f2d 0x20a174c0cd07e9 0xeac121408380a6) (w 0x184453f42438afa 0x18b435f82b90c16 0x12b425f88748707 0x145217cc2f90616))) (q (q (w 0x163432b430b896a 0xf3e01b844a8797 0xc821eac3970a89 0xf5452742818502) (w 0x214190831087ab 0xc40de808d0682 0x442018c28d0056 0xcc3d840858c16)) (q (w 0xf020dec441006e 0xa8435743118096 0xa861c687190d6e 0xae21fac33503a1) (w 0x1a7c36187ab010a 0x16a4317806f0ede 0x66e1cc819a810b 0x7fc1e2842913ed)))) (q (q (q (w 0x192429f41ff8736 0x112601d8368886f 0xf461e483d109a9 0x112e4518587165d) (w 0x2b3222bc4e11615 0x1034121446b891e 0x90e1f4825f0792 0x97e13a816d07fd)) (q (w 0x10fa03ec07d14f9 0xf4a03bc0771416 0xbb419a8679129a 0x1dc132837306e2) (w 0x1de32f862b0b52 0xa2e31c828b0cad 0x2aca191c07d0645 0x9e410887c90066))) (q (q (w 0xc8a1b9c06104ca 0x16a433c87a31296 0x61c26343238cbe 0x14443e83231162) (w 0x296c44b828b1146 0xc8e32b89b10c52 0xc8e191874d1155 0x75413a85f113b9)) (q (w 0x296c44b8081157a 0x196435388ab0ad6 0xf26325828b1146 0xdcc10681ad07ad) (w 0x7541e4887d00c2 0x16a42b58081157a 0x196435388ab0d1e 0xa2c451862b0c96))))) (q (q (q (w 0xc8c4528a5b112e 0x22b44d882e28517 0x164c1b4428b8516 0x13fa145c8c70516) (w 0xed41ce42e38102 0x1f240c786ac8647 0x21f420e89830b62 0x138432f81f10dc2)) (q (w 0xa2c450866f0b52 0x15ac2eb889f0c9e 0x21f2145c97b114a 0x3bc11c43739366) (w 0x26c41b981ef073b 0xc3e456844d061e 0x225a1b9cb571159 0xad2187c373061e))) (q (w 0x1c843778b110cca 0x10041ab43c98e46 0xde43e441a18342 0x97c0fa839f082a) (w 0x1a424684e10436 0x3e407a80f1113e 0x20ac07387e90ade 0x10dc5c3066e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,761166618121920597),(1,15089819494550180372486),(2,761196308224704645),(3,436884902009806879),(5,1135012667535564825),(7,119860593524869),(8,954862087519248519),(10,119860593524871),(12,119860593524883),(13,6235476935654773530676),(19,1071984270166999137),(22,1376296),(23,1335409),(24,3914923527112218375201432844509317),(28,16912449636),(29,16376455337),(33,123709689569415),(35,302091525540489566283062984774),(38,37782695435645196773670965),(39,16979255381),(40,1843241),(42,8265100717857529208985),(46,8560081976655388745861),(51,130857454854241),(52,80273342496881),(55,107598678099293235598630948),(57,14093821435703147896863),(59,77378373619193386508279909),(62,115459057290183089926447156),(64,13245325257006199382081),(65,7674566198024459092103),(66,309519165776233357734404456468),(68,711654512695975969),(69,1035932379846656168),(76,96768365985945),(77,15237379929192672763923),(79,117658012532766),(80,959375034069352613),(83,3557105689),(86,954848886466486293),(88,107599010140683813456879657),(92,14228332628),(98,77379554359468629844836509),(104,120960574529669),(107,810733705035423876),(108,1843393),(109,125352647884864),(111,810735354369835060),(114,1080956828496298008),(134,4169428086951623770150),(135,3791296842547965806306443742599900221635870724),(136,14020088513050473963580),(138,1080947480969355317),(139,126458266435608),(143,548888),(145,32038674249289998237229062),(146,125906229338245),(149,292183169190877665041144496208),(151,1482921),(152,1720442134777831503),(154,279805582186631672750512799761),(155,1044931881915941009),(156,4612122915973311488029),(159,58337681405932862709162129),(160,1876137),(162,1098977276467118132),(163,28083044911808875711545453119013535765),(166,6916581478613943833437058046877713),(168,3579082729849721888800),(170,963857191877648518),(176,8264843959344669401113),(187,7748447499539094225812936729542708),(192,1008889885857685557),(197,1013431976714281105),(202,6936876271849708409218719309029458),(205,1098995421160874117),(206,1616859344019447902),(207,120960709206164),(208,17979777212177398882121032593546647380188612344843430321995808),(209,17181425830),(212,117110136397977),(213,114852565098911131306205244),(217,124825649627337670391422983),(219,309520072839514951177411928084),(220,116558500888640),(222,118211795525765),(227,3121509),(228,106114818891945),(229,574473999819255122407809744928),(230,72846230258488446756913284),(231,1026915284316102788),(232,16443228326),(233,123155570753566),(237,1324083581899038726),(239,4362510377),(240,963854441890480214),(242,1040456870329131143),(244,990909030104211589),(245,1044962122311188615),(246,279808000370424893023302664236),(248,309520677302456291936667680809),(250,279807698175895012607900786705),(252,37783101318059662709923844),(253,8560158547195238596744),(255,623994323909329234521941409925),(256,67797767502730360792979215978949263392),(257,16979075125),(258,2072807),(259,9002965974457504727192),(266,1098994319703179412),(268,8412435957673702228068),(269,35394346501307624751089915662929657897),(271,16980123817),(273,14020088509751603191861),(274,117658012909654),(276,1720443784716410974),(277,12886237208),(278,15237519568823500128294),(279,102266259734690),(280,623972862819375629482782146684),(281,111225344864161882049978405),(284,98967322034241),(286,1747442840008957956),(287,12080414772),(289,72544109506584825130811590),(290,1720497661390233703),(293,2292184664666116030829683314130976),(296,108203399286038329102753862),(297,138549136490620),(298,1035925232349929606),(299,860289795288826018),(300,554644894781843553383174783041),(301,12986944727638820446288),(311,15532689986502424977493),(313,1085473623941292185),(320,7121294490099111927953),(321,8892199942172083364002),(324,61662338040781445480423556),(325,4340963072045500295668158698397748),(329,16376537281),(331,2072801),(332,7084207323526201778201),(335,2535563671855448907461402672087084),(336,17613974854744584433257135858130141188),(338,14093875484396838723671),(339,106389641527147773028409361),(343,14020088513050473570349),(344,1134994527540510844),(346,1720442135448969310),(347,8560325195776425787526),(351,9445602249538486378641),(352,103366241058964),(356,129660873218382780596396061),(357,13171538285660035973180),(358,954846689523933237),(359,116553870221365),(365,107599010140684363347304516),(367,7121298999746992775313),(369,4612194981816908169281),(371,1999079),(372,959370086871089305),(373,75564874335441879278280861),(375,123709689569413),(380,309517049787010571166800003101),(381,864779099922702400),(382,8560329674634894262425),(384,114852565098911131977130029),(389,106390084249003342497947680),(390,869298644079419554),(391,98964368695348),(392,127556503273607),(393,1013431976714576032),(394,851279847053607069),(395,1139514621721690274),(396,302093036476403157884106948640),(400,869298643609600157),(401,569519219118942952499522371718),(402,240186967199511615049595871261),(403,127554691555352),(406,963862689435271233),(407,563003284097769503),(409,73752887527039391577047172),(416,869299742987010207),(419,108203214782563847118823494),(420,105014904504479),(421,15348127970173423124560),(422,132506520821923),(424,5213094309532540199461927445995656),(425,4612122915425703477313),(426,309520676712088415186757099573),(430,1098984424769757361),(432,1085495066498506915),(436,1843368),(438,16175136993),(441,106114952691764),(442,1044949475913965721),(444,959381083127947397),(446,1974485),(447,887298196832829572),(448,896305396087570564),(449,309512818362206001125912772628),(450,124804368744580),(453,11274723353),(454,1459212463857246212),(455,1459221259950268420),(457,9335151507164830122189),(458,125355601207437),(462,118209580957761),(466,1468220762757849094),(467,16980443361),(468,1044958823038181538),(472,8597182655677722960034),(474,1035945575865442438),(475,7727890247903576009709022910128169),(476,99516540985477),(483,15053020595190753755202),(484,7748690115536696318428627797114946),(485,1999089),(486,107598678076772488547999780),(487,120960574595205),(488,1135030266232430748),(489,1720443784716410942),(490,70126147105799939059515524),(491,287236245327382478658266857508),(492,65894242622850078675615876),(496,14020088513050473963612),(498,3969690555134157295794631275832246199942234148),(504,120960574963845),(505,1044931881915957381),(506,16443031615),(507,63145550647122476797166260155119796292),(508,127558852304982),(511,2292184663456931943283924251574304),(513,13577312604388730724423),(515,869298644079050780),(516,1044962121573073092),(521,810734254858313780),(528,13134545706772720951337),(530,120960574496901),(533,990909029970133125),(537,8892375587506359509128),(538,876630),(539,120960574726291),(547,123709756727494),(548,16376455393),(549,7859249832986493616180),(555,309520072249196622820569219104),(557,12544200349672429617172),(559,17614238568165740544017971682778382365),(561,2352999702199755993894608833871892),(563,120960574849172),(565,106390084249001693230137369),(566,302091525540503080380547072032),(567,517285692445250616277695290870702271012946),(573,1540282755513507910),(575,1720437186975457367),(576,139102516584605),(578,87971467567237),(584,15436906723),(586,126035018123768025208995866),(587,2097383),(588,623989487504961895271482228884),(589,52896666541324006669254792),(590,102762273731957281459183645),(594,14020088509751603503195),(603,106389641527145573267013661),(608,11274821685),(609,111225344855152483302244369),(611,761196308493181061),(612,1099002018432434381),(613,14020088513050138124341),(616,14130642861308592717904),(617,8855396506223854534768),(619,131957436039342),(625,12987016787981636984849),(628,12654975398504162902054),(635,123709488251087),(636,1540279456911474719),(637,1860091657854001255),(638,58337644395336281235792015),(639,1612350795918647366),(643,10939588632),(644,14161526950),(646,2535581006341135292618278774939677),(653,1080994217999245484),(654,16980386005),(655,702645111263600673),(660,1008889885388103765),(663,37783285803521946684211241),(664,15237519568273140285527),(665,886400735609443500039659511887),(669,990909029164490905),(672,87971199090823),(673,65894242622850079749456006),(674,70126147096801536703266948),(675,1860055373164896318),(676,124825760303297413576843326),(678,17181769909),(680,3969700083539074129605931792972945056082542628),(684,117110136438931),(685,13208364209366475784230),(686,2393604140929220610521119093817382),(690,309519165702428385735103651872),(691,126035128867289459990429732),(697,122060220833990),(698,1711436584387518493),(711,134705074331846),(714,1157563651021733984),(715,16374997017),(716,7261909810680282510471119617310798),(717,15101075625),(718,111225787599531549271654441),(719,118210721759364),(721,1134991228535865468),(722,9445602257235269116061),(723,126034796825896133352792132),(725,111225344864159682825822285),(727,810732054760554512),(728,92919471218836),(731,14130714927699797540944),(733,954868679756390441),(734,12617949348),(735,12148048020),(745,122060220833927),(746,1974497),(750,869298644079460514),(754,14227898452),(762,9445602257235269124253),(770,87971199082632),(777,128150638416193211930918962),(783,869298093987987519),(800,1139527817807241369),(803,125906699329705),(808,9445602263832338890897),(820,240188780625134525140777033757),(821,9335151509363249086651),(822,9002880402216092672153),(824,108312969494662),(825,1720443784515035223),(836,869283249036984348),(837,981897982156111924),(839,1080990366486618164),(840,138548733771806),(841,3383639),(846,8560316187477793742984),(847,3481957),(857,8486358055704008655001),(858,1035932380047982760),(859,1751958533056086060),(860,108205022599515166275854437),(861,841837009926003066741935742996),(862,2535603292888472296343975930331168),(865,3547445),(866,98967321321497),(867,9482765981703577444505),(868,1769972931565568044),(870,943345977527269471525785878569),(874,14020088509751603454037),(875,1612398075589746789),(876,3547421),(879,3547423),(880,36876406948852789460844624),(881,3252519),(884,33551491928950896100589612),(885,1892581),(886,14352044320389790793794),(890,1819512527466643500),(891,1842030525603495980),(893,14905446628856040955950),(894,103367696007569365969592390),(896,1908776),(897,2150190453584585897409895756611588),(898,125908847091925),(899,14942340130748496445506),(900,1032479775865302696979031826468),(902,8264952076524132671509),(904,107598678058758090038738980),(906,3547457),(907,3187015),(910,3318085),(914,106390084249006641502658592),(915,3318087),(916,126035018231867610875183154),(917,130568490055422470280331314),(918,1035950524204638342),(919,8412399899736201928725),(921,1103512766160625830),(923,53199193144132843315757192),(924,1900725),(926,4612194981816907989030),(927,3449173),(930,17181843687),(933,945897415690972116777819766831),(937,623995531359238162279860240532),(938,1013431426018943123),(943,3514721),(944,292183169117072673797705031709),(947,37783285717943655541940253),(948,3449189),(949,127006345150639),(950,959366238378950809),(952,4612194981816908087334),(954,3449191),(955,3481959),(959,864771401797632064),(961,37783101313563761341874224),(964,8855301925678172479529),(965,114362497957957),(969,1134987379439861884),(970,1080944183911415920),(971,963850593599782998),(973,684627416702812184),(974,102763306749625409194074141),(975,1008886589873487968),(978,1892533),(984,117112082825364),(985,12617949317),(993,34156213156235533949059120),(1009,16980517033),(1022,6678405983748827086872),(1027,73752887527039391577047177),(1031,117111210131609),(1039,106115691282594),(1042,16376537257),(1043,711649014467035166),(1044,16174817449),(1048,14130498728526183006240),(1060,127006345150633),(1065,123154161467422),(1067,1044924184260575364),(1068,815239503753126021),(1070,9297861653862831333392),(1072,63145550647122476797166260155119534116),(1074,127008694296791),(1078,16175128789),(1082,262470492037476332793191841836),(1084,3099395315889445421062),(1088,138548733771862),(1089,1098977826223325317),(1094,123155973701728),(1112,810733703222796349),(1123,98966315237428),(1128,37782916796577929780437024),(1129,1157541660789178452),(1131,10939957300),(1133,123314603042287727034376258),(1134,8412584580857035210768),(1136,12986944727089064181789),(1138,12986944727089064615968),(1174,1720443785051881534),(1175,12618104422856315822165),(1176,131957435982015),(1179,1080990368634101844),(1180,3416421),(1181,2353039321721917269672125079879748),(1182,3416445),(1183,14056855885013754445856),(1184,2535603292888878138225496202870864),(1185,2535603292888878138225496202870816),(1186,309521885785522518650746675232),(1189,3383679),(1190,3137917),(1191,103366241173652),(1194,302093036956032015699217678368),(1196,2535603292889062664220725840937040),(1198,279805582186631672750512930848),(1200,141295566454848),(1202,17181941929),(1203,16980385961),(1206,3481969),(1207,869283249036984350),(1211,124826092412252981700476978),(1212,1900757),(1213,1892565),(1214,9002826357370088792197),(1215,9002970490149545255045),(1216,35062317171089653531058196),(1217,2097321),(1218,3416405),(1219,2892117),(1220,128103306002456),(1221,9003074083391570215081),(1222,959382182505652377),(1223,1044962122311188649),(1224,1044962122311327913),(1225,8338612924540942352408),(1226,14130642861308592652320),(1227,1720443785052012638),(1232,1720443785052012606),(1233,309520677191744297348612423712),(1234,2097393),(1235,689132662241525788),(1236,309520677191744297348343963680),(1237,2352999702804366491168060356165652),(1238,302093037066739501738970767442),(1239,3023207),(1240,16442687540),(1241,1999017),(1242,11342413876),(1243,15200554017583478210592),(1245,1098995419684708499),(1249,134153036538004),(1250,96718234826097955610812433),(1251,711647912471830561),(1254,2097381),(1255,9297843613625530097688),(1259,3383655),(1266,1098981675319574661),(1270,7895855029177391915049),(1272,1711436585662906428),(1273,711652310518341665),(1274,106389051217826614903808017),(1281,2072808),(1282,309521886043754414385807376404),(1283,16175079605),(1287,3449175),(1288,3137879),(1295,11946737727),(1298,279805582186631672750512873504),(1304,3514711),(1306,1711436585461653596),(1307,139100368904325),(1310,3121493),(1312,117658348167263),(1313,114852565098911131373248581),(1314,134153036538020),(1320,124523971592764575579807764),(1322,14610298737421724516418),(1324,106389641527148872540037137),(1326,1098977826827509908),(1329,16980443329),(1330,864776896871931929),(1331,761195758737367188),(1332,114852565098911130903347229),(1334,124523971543226079189901337),(1335,102765963206876661629493330),(1337,1711436585126035516),(1339,106389051217826615440695321),(1340,963875879145349161),(1341,963875884648546357),(1347,2097333),(1350,108203214782563847118676038),(1351,125908847075476),(1353,954848893111279748),(1355,37782178872765186920652820),(1356,125908376821907),(1358,9298023808193663434908),(1360,309520677302483314083717840944),(1361,3137895),(1363,15101075637),(1365,118210385412126),(1366,2097365),(1367,15101239489),(1370,105565935476894),(1371,12752167047),(1372,1044949476048183449),(1374,108203214782563847118823462),(1377,14130737436900499054674),(1378,1080943079768596521),(1379,4612077878328575647773),(1380,4612082383028855775263),(1381,106390084249006641368006681),(1384,1711436585461653564),(1385,114857251049340192068108348),(1386,8855391997672062066729),(1387,4612077878328240087065),(1388,14020088509750529499195),(1390,2535603292888472296341775363342365),(1391,1720442135784071215),(1394,138552894587004),(1395,108203214755541699464142895),(1396,139101174407316),(1397,1459212464192790532),(1398,107598678076773038438522948),(1399,210014640627806),(1401,134702322122836),(1403,12986944727638819995679),(1406,16175079593),(1409,117110941851805),(1411,1134993975838253151),(1414,309520072249196622818757050399),(1415,467979118061818225921490157599),(1417,33249039131139350811099168),(1418,1135041262154154176),(1420,2292179711696774801765023678332960),(1422,8560316187477793636484),(1423,127557309087877),(1424,1745065),(1427,2352999702804366491168061698342932),(1434,2535603292888878138225495933952025),(1435,16175136961),(1436,1974465),(1440,130872307921278477994967060),(1444,7785255666367503343748),(1446,93092785762510957579747364),(1447,720660062952104069),(1450,292183169190877665041144496160),(1451,2072769),(1454,2072817),(1456,229),(1457,1720437186975481918),(1458,14093821435703349223455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696085 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc1cf8379118d 0x1f245b187b70eea 0x86c3e18415083a 0x195c2c388a30a4e) (w 0x170c2b784e11362 0x1474450897b114a 0x9d4187889d115a 0x8e443e8373112e)) (q (w 0x227a10dc373112e 0x2d74455821b073a 0x26d44568373112e 0x97e4d886548437) (w 0x110426484f70d15 0x185c173430f8c76 0x175c29683578486 0x219418783af0afa))) (q (q (w 0xa3402e4373847e 0xf840bb88a280bb 0x1d6c3ac893d1296 0x138407c889e82ef) (w 0x7c21bcc4e71056 0x5dc28841f18c96 0x202c3e484b9083a 0x197c0a58185031e)) (q (w 0x197c0bb43e98436 0x121406f41778436 0x5740b2882b1016 0x20aa200c41d0a22) (w 0x269c065815301be 0x12244c040df913a 0xa22206c4e10c5a 0xef404a808f0722)))) (q (q (q (w 0x1a420a804b008a 0x37c06380cb0a22 0x42c052840d113a 0x10043e485af0c0a) (w 0x138432683e902ee 0x2ce445580ef113e 0xa2c45140458436 0x12e444e89a7151e)) (q (w 0x3bc02284a10962 0x11610d8b391156 0x142c20a83e10895 0x23e10d865f02ee) (w 0x16a406fc56b15d9 0x11941c383971146 0x17ec21c808f0942 0x283c23d847d073e))) (q (q (w 0x1ed43db8939127a 0x229459c88ab056a 0x197c44e863b12f6 0x1fa4246864d0436) (w 0x23e06c88a1008a 0x10ec206810116a9 0x193410d808f0962 0x228402287e9091a)) (q (w 0x10ec593408f81b2 0x21f20bbc4b10c5a 0x22942b488ab03e2 0x25ec4bc8b391642) (w 0x7c65b088a30436 0x22941c3857d0811 0x252c39f822908b6 0x250452887a9082a))))) (q (q (q (q (w 0x15942d483e10202 0x2d84451862b0cbe 0x406247821b0962 0x22740808b391155) (w 0x1fa4047889f03e2 0xde406c88a1008a 0x1d12022c0d91142 0xf242cc408f8d52)) (q (w 0x7c64eb894b0203 0xa062fa82810ca1 0x522144c8311259 0x225a0a4c36b09fa) (w 0x202a145c04505b2 0x10744fa43798a76 0xdd62c883748723 0x1834243839f0aa5))) (q (q (w 0x3bc3f443c98872 0x10060318b4887d3 0xef20d0c8e50341 0x32c4bf44098732) (w 0x112e2d38786887f 0x2ab2232c9af0bc1 0x18ec224447b8d5a 0x19bc55680450d5a)) (q (w 0x15ac1a344498436 0x5141a3c64b0102 0x11042438369073e 0x1ab445588970c76) (w 0x86c3378aad008a 0x51622488a50d1e 0x1ab40a284f3061d 0x2ab410d866f008a)))) (q (q (q (w 0x18ec4128238828b 0x11444b80ef028a 0x174c04e8380828b 0x139c53b430f8ae6) (w 0xfc4187819e8893 0x98c26b430f8882 0x15ac22585e284c7 0x1cc55184fe8897)) (q (w 0xe9438b873488fb 0xf41fd8279083e 0x15541a386e10f06 0x192c2e1856b0102) (w 0x9e62d4865f0a4e 0x8ee172823b04ad 0x10b404142098412 0x95e0b38adc8107))) (q (q (w 0x7aa172c62b0949 0x98c2b041eb8766 0xbc1a6887684c7 0xd360348794868f) (w 0xd32017c02f10ed 0x1fca05fc0bf019e 0x1e221d2c7f1009e 0x56c41b43b3958a)) (q (w 0xd84017415b8fa6 0x896077822486c3 0xe4a20fc6491375 0x18bc11143938c7e) (w 0x10b631686d48447 0x5da252c64f0a65 0x180c1e441778912 0x81e31e82068793)))))) (q (q (q (q (q (w 0xa820ffc06503fd 0x207c42442a186ee 0x6560ca8996895b 0x2a7225fc00f0699) (w 0x19344d6421d843a 0xb42264c48d09c2 0xe6c2a544d7903e 0x38c076879e8737)) (q (w 0x1d603a808281c7 0xa52041c28d026d 0x200209bc221044e 0xb544d8422181de) (w 0x2254110859b1186 0x15ac2ca8982844f 0x246428089270002 0x240c31d88f50c72))) (q (q (w 0xada113c895044e 0x98a01ac03501de 0x260c0f188490d4e 0x185c4c783ab04c7) (w 0x89c49085930c36 0x26cc44a4227912a 0xef2113c051044e 0xa8c2df8807006e)) (q (w 0x127a14acb1f0b0e 0x1a4208ec11d098a 0x15ac01c43ab866e 0x186c32b40399256) (w 0x5ac20e81ca893f 0x23d43ee88010912 0x240c590806b00da 0xa140fd83f315ca)))) (q (q (q (w 0x127c42484ad067e 0x24ac01c892103c6 0x89c487856910f6 0x127201cc569166e) (w 0x210c3ee84b3029a 0x6140bd818f1046 0x243c244843b0296 0x29643ee414d844e)) (q (w 0x1a4c41187590312 0x52c5aa892f0966 0x193446184890876 0x89c487892b09c2) (w 0x2adc02983508397 0x101c14089c3017e 0x144c25984151046 0x1d6421d887b16aa))) (q (q (w 0x243c244892f0d26 0x1ecc1294053844e 0x58c0ac84071086 0x1d6452c87dd00a6) (w 0x86c4d8892f0d26 0x24ac270864d0912 0x72c16b8227121e 0x1f72029c8c3112a)) (q (w 0x208c27180c3169e 0x210c34986690eb2 0x39c07085a3125e 0x138432684890876) (w 0x72e113890f1256 0x12cc07387611085 0x26c4151866d1046 0x1934244843b0436))))) (q (q (q (q (w 0x72a0fdc227121e 0x14c40081fb029a 0x230c59c88c31256 0x53616b880080a7) (w 0x14c16989b10795 0xb4c02941cb912a 0x1ab412f41fb912a 0x89c0e58053069e)) (q (w 0x249c000405383f6 0xe402941cb80a6 0x8c6302823083f7 0x175c11381fb0d59) (w 0x72e02981cb1306 0x5e441183251085 0x243c244843b0306 0x131c4114179844e))) (q (q (w 0x3842d18b550966 0x122421d864d09c2 0x14c4008227121e 0x50c03f86fa83f7) (w 0x210c1d58707000e 0x208c28981710832 0x12cc25786df0eb2 0x2d543a786930946)) (q (w 0x230c0bc87dd125e 0x7ec32684e11672 0x238c49381cb1256 0x89c48784890876) (w 0xa343ee407f9002 0x83c0af815d1186 0x8c415880491086 0x126036814b090a)))) (q (q (q (w 0xcc461805d0fb9 0x208c06e816702ca 0x164c2d886050092 0x200403f814b00da) (w 0x89c48780530552 0xe40004033889a 0xcc0058053124e 0x6c2b486568017)) (q (w 0x2c4d88053124e 0xe607085a28067 0x1ab44c140499106 0xcc579804880a7) (w 0x2ab41b389c280bb 0x1fe01988f515e6 0x57621f862512f9 0x15641dc85410f25))) (q (q (w 0x17401988f500fe 0x5961b4890e80ff 0x3340b2805d1101 0x42c0ae803880bb) (w 0x4da0aec649019a 0x21c1f5809110da 0x87419884990116 0xf4403f81990ea6)) (q (w 0x19c41ca83cf025a 0x2794481876d14ba 0xa8c07080eb024a 0x334024803901de) (w 0x42402e85010c92 0x220201cc0e702ba 0xe601c88f50066 0xf0a024c6190429))))))) (q (q (q (q (q (q (w 0x236c185405d875a 0x80426f84db078e 0x21e1f0838e80ff 0x125a045c1451139) (w 0x149c452812d8d5a 0xda410d866f0bae 0x4b209bc04503de 0xda410d866f0bae)) (q (w 0x2af2096c04503de 0x7cc1c485ff03da 0xb941f08ad9035e 0x24f438489d715da) (w 0x15c43c387851272 0x51625885a90c56 0x22640a285c30b39 0x9d41b488a10436))) (q (q (w 0x11444b812d114a 0x1e2c576414583de 0x1ea43668769073e 0x202c45884b914e6) (w 0x10543e485af0826 0x18ac2b885e70986 0xda4450821b0b52 0x3bc44f864f04ea)) (q (w 0x7bc02288970472 0x2c620aec12d114a 0xd6420d807f08ee 0x2b6453988750dee) (w 0x128425c837880ff 0x2af42ab85c700fe 0x12940d781f3070e 0x1d7c0378aed05ca)))) (q (q (q (w 0x1e3c49c893d13ae 0x193c0ae87870f0a 0x51444e80ef113e 0x18ac2b88899114e) (w 0xda4450821b0b52 0x11444b823904ea 0x4b4452813703de 0x4b6376823c80ff)) (q (w 0x181409bc04b0699 0x10b45754145890a 0xf7437a88750e3a 0x171c0eb855482bb) (w 0x22e258808a82cb 0x5c631d89b306d1 0x263c2b0841104c5 0x78c4d986170c36))) (q (q (w 0x15ac11f41798ad2 0x21f400d8179114a 0x229c0b8889d00a2 0x5e457e88aa82f3) (w 0x78c399417986d2 0x9e20ccc57f0cae 0x121c34584d907b6 0x228c171839f088e)) (q (w 0xea44d98b610c32 0x140402288971096 0xda42c988a50436 0x227c2ea88ab06e6) (w 0x139c18c417982f2 0x22c10d41af82be 0x6ba045c1791142 0x3e441581af866e))))) (q (q (q (q (w 0x5e4450865f0c96 0x22c02288970436 0x26cc30b8991114a 0x123c1f4408b8b26) (w 0x22c2c98979113a 0x225a045c1791142 0x22e0458045073a 0x1634451807f1155)) (q (w 0x2c8443e407f96c2 0x138446841cb8516 0x86c0a088a30a6a 0x1234022889702da) (w 0x227400d81791142 0x21f4045889f0396 0x14a00dc8a70516 0x5e410d866f008a))) (q (q (w 0x1c92029c28b10fa 0x10ec2708459130e 0x209431d889d0962 0x86c0a088a30c56) (w 0x1234022889702da 0x22c44f81791142 0x225c36280530036 0x1a74533401b808a)) (q (w 0x6bc1cf880b1056 0x1934270835304ae 0x1fa402288970cbe 0x86c258862d0036) (w 0x22c44f889d0912 0x14b42c981791142 0x12241374053847e 0x18ec03e889d0f6e)))) (q (q (q (w 0x6c3f48045112e 0x5e445084e10c9a 0x195c10d808b113e 0x25e4029404580fe) (w 0x11443e806d0b26 0x1fca00dc01b0fd2 0x46c09f4045813e 0xfbc03c40538266)) (q (w 0xdbc141837080f3 0x494112407d8d52 0x22e2ee801a80ff 0x290a08dc31f0035) (w 0x8c096413387c6 0x4fe25988f48047 0x28144c285d90695 0xad20bcc4b108ba))) (q (q (w 0xa8c3b641af84a2 0x7ee59c88408397 0x243209cc4890271 0x4144a7420181b2) (w 0x86e54382a306ce 0x8761de83d10769 0x23cc4bd8399084a 0x424480834d0272)) (q (w 0x105407780eb01c2 0x15d43d6875f0a22 0x24ac48684b909ce 0x86c00d814b1042) (w 0x64c0bd818503f6 0x8020bdcb3916ae 0x42c26988f30272 0xd3424280631042)))))) (q (q (q (q (q (w 0x3bc07081fb1202 0x2ce45ab892b01ce 0xd3209cc17b01d6 0xee44d983330176) (w 0x4e400d863d0546 0x2ce45b0817b01d6 0xcd424683188273 0x2adc07a89011482)) (q (w 0xd340b184b901f6 0x197c06980d51042 0x564587820682f7 0x3e407d8841017e) (w 0x123c258840d1202 0x29404e817b11e6 0x192c48b862b0ffe 0x1374096409d923e))) (q (q (w 0xa5420a851108d6 0xf34388839f0b66 0x1da43af85570262 0x1ea43d689d71296) (w 0x58c25c867b0f46 0xc7426b882103aa 0x29740d6801d05da 0x2742df83331386)) (q (w 0x224c315864b0a4e 0x164c32f8917123e 0x24342b485870afa 0xbc49188df0ffe) (w 0xa4c55386571256 0xa8c31e813916ae 0x240c01988f4813b 0x5ee04e801a817f)))) (q (q (q (w 0x260c0c9c38b0ffd 0x5ec09c819283f7 0x240407c88408327 0x247a100c4e109ce) (w 0x186c09984ad0dd2 0x26cc4d4845b050a 0x10f44c2893d06d6 0xbb417b83350c06)) (q (w 0x26ac59382370eb6 0xbc4688acb0d7a 0x2cc317865f11be 0x164c4bc88f30962) (w 0x3e44c089008267 0x80409981591082 0x25e447980b30962 0x1a9449585930c5e))) (q (q (w 0x123c4bc88f28267 0x64c2c981330403 0x1ffc06c890d03f6 0xe2a099c17b0272) (w 0xbb41c1417b9052 0x4ce59c81328327 0x5420bbc4e102ed 0x5dc49541518962)) (q (w 0x5de0a580b3009e 0x23cc0fdcb210715 0x2ce43ff813302ee 0x5de04e801b0272) (w 0x24342cd82d71125 0x4e459c87ff02ee 0x1ba20bbc09d0036 0x25544a28b27087a))))) (q (q (q (q (w 0x192c273830705ee 0x197c48f8841161a 0x212407c80b30962 0x8041b1861b11e6) (w 0x260c4d98b21121a 0x18cc1c5859b0b26 0x2d845ab89171256 0x4cc0a581771202)) (q (w 0x4e459c87ff11be 0x47204ec09d0036 0xd9439b411d89ea 0x17c03880530642) (w 0x3cc1a64053857e 0x162c0ff405f81f6 0x5de070834c8267 0x7fe2bc83af163d))) (q (q (w 0x3cc2cf83810775 0x15e41fc420181f6 0x127451e8574840f 0x8de11188748463) (w 0x112211ccb030035 0xe4400423d8ebe 0x94607c87e0847f 0x94e25884b91025)) (q (w 0x95e364870b0679 0x1cec131c94b0ce5 0xb5400d426f8d76 0xa0e05c87f084f3) (w 0x123431780b30d75 0xa56113890e8517 0x22da158c04f11ed 0x158215fc88905a6)))) (q (q (q (w 0x185c0e8898f1262 0xee0f1857f0076 0x16dc33941e386d2 0xc66169880c8617) (w 0x230218fc3430ed5 0x1e9400d809d0982 0xebc12143258076 0xb9c30b83318afa)) (q (w 0xcf616c88b88667 0xcce375897b0665 0x1224270864d125d 0x1a219fc7090e8e) (w 0x42c2a080e100b6 0x60e063818300b7 0x2cc39d817904c5 0x10ec31a84890516))) (q (q (w 0xd5a0bcc65f09c2 0x13c48c804d073e 0x15f42a788f911d6 0xe2c141426392f6) (w 0xa2e0d88571067e 0x25ec1458205017d 0xec192833304c6 0x464034428b8dd6)) (q (w 0x29440a814900a6 0x1f44502879d02fe 0x136452083350a0a 0x1a5c2f0826504ee) (w 0x9c2e0859d0d2a 0x1804306852503d6 0x1ea439f87690a72 0x1c2451a87870f6a)))))))) (q (q (q (q (q (q (q (w 0x2fc2d4865f0962 0xa2c473820514f2 0x15c44bd857d005e 0xccc13186330362) (w 0xec01686eb064a 0x14e31681b6805f 0xbe01787a50035 0x18ac49c893d10c1)) (q (w 0x25ec47441198b52 0x5fe16c87f48293 0x1a2424280e100d1 0x1d1c24141b7902e) (w 0x13bc0db83090232 0xe7c41b843b0c9a 0xcc412180e711ee 0x15f4173861703d6))) (q (q (w 0x22dc22681b10ae2 0x1e9400d888905a6 0xe2c3fa41b7920a 0x6de3d2801b036e) (w 0x6dc4878b57057d 0xc940a487a50036 0xbc0f186eb0076 0x77c59c88b6805f)) (q (w 0x17a41ba403b805e 0x3844c186710332 0x15dc0f2818105fa 0x218c01786eb0552) (w 0x22da01dc03b1112 0xee017803b011e 0xec00d85770e71 0x18ac475403b805e)))) (q (q (q (w 0x1754017408f8c5a 0x103445a403b8076 0x52625882d50166 0xb54059826f1169) (w 0x11c40a44199891e 0x2c7c2f480668293 0xebc07980fb0efe 0x125c354803b0aee)) (q (w 0x66400d41b7805e 0x195c033863d0b82 0x1bac45c862b0aee 0x6dc35088c30076) (w 0xbc24b86a91166 0x77e017857712f2 0xe7c4c28a6f0775 0x10ec339804d0f6a))) (q (q (w 0x17042f4801b0912 0x6dc0338739116a 0x22e431585770a9e 0x21b405c84b10dd6) (w 0x230c01d81df0fd6 0xbc24b86a90d42 0x6de16c87f280cf 0x252c33981e10fe5)) (q (w 0xbfc258867b0f46 0x7ac31480670cbe 0xa0c2e0863d0036 0x1aa411582010c76) (w 0xec30b80270bd2 0xbc2bb82e7092e 0x18ec3508201017e 0xb9c30b80270bd2))))) (q (q (q (q (w 0x1aa411585770076 0x1120efc02f092e 0x2fc1cf832f009a 0xa0c0ef81ff163e) (w 0x18ec03386a10a9e 0x9c2f4863d0036 0x15dc01d82e70c2e 0xb3a022c497005e)) (q (w 0x802026c0bf0332 0x13423881ff040e 0x6c2e085e9008a 0x18a431e863b004e) (w 0x15dc03382e70c2e 0x125c35486a10076 0x51434e4027805e 0x24e449e83f6805f))) (q (q (w 0x8da01dc5a90c56 0x71c51a4045855e 0x19e543801a809b 0xd320ccc2b111d1) (w 0x253c00d41c781e2 0x7861778b1e83bf 0x10a421180430a85 0x78e00783d88087)) (q (w 0x8520f2c48d08ad 0x7a60f480d5079e 0x13140f5c015097d 0x7aa0ffc4cd0eaa) (w 0x1a7c30941eb8032 0x28d2102c5370403 0x81e32f811105f2 0x20520f1c01503c5)))) (q (q (q (w 0x10a40f542158972 0x8de012812c83d7 0x6c1848a6915a5 0x195c39c89790c52) (w 0x1fe2121c5930cbe 0x9be036826385aa 0x10ec16a80ef1325 0x12c2078461076a)) (q (w 0x9bc1e283c3070e 0x6c47684bd016a 0x260c39c89790a2e 0x8a448888bb0c56) (w 0x1e8c3d4894b0e7e 0x166c2c981ef0486 0x136411381410922 0x1cb40f0404b804e))) (q (q (w 0x3d407c84f5069a 0x1d9c19b884101e2 0x1ce44bc801b11e6 0x12c48f88c10c96) (w 0x166c2c984d9004e 0x2534568404b844e 0x22c4121c22903c3 0x203440d88190e72)) (q (w 0x9c0a0804b1042 0x89c2cd859309b2 0x51428b8ab88097 0x1ffc0728983030e) (w 0x1ce413c40e58b26 0x274460859301ca 0x4bc00d40e58096 0x48a13bc2d504df)))))) (q (q (q (q (q (w 0x2ae2123c03d048e 0x1fda0a2c06d028a 0x5143fc81410486 0x9dc4c185170a32) (w 0x89c26c80270b26 0x9ba025c0e50096 0x12e113804b05fe 0x2af40a2c2470f05)) (q (w 0x15ac157822309fe 0x24f43ba801b0b52 0x1ed43db87391172 0x192c2e182290282) (w 0x166c45d88bd0cbe 0x7bc013804b0b26 0x12e072822709b2 0x178c2f383df03d9))) (q (q (w 0x17544b3804a81cb 0x10541c3893a8097 0x7b60368ab90782 0x7543d184fb03a1) (w 0x1fdc17f87710222 0x26cc31e86390036 0x89c32f80270ff2 0x7b2123c593074e)) (q (w 0x16a42b582e3073e 0x8620f6c5c30a4e 0x2b1c40c8187090a 0x39c41c80ef11f2) (w 0x7b40a0806d11d6 0x9bc11385930c5e 0x866242885683db 0x9e60368593030e)))) (q (q (q (w 0x1814008803501b9 0x1b42c980270b62 0x271441d40358552 0x52c0c8817d0fae) (w 0x27c43d78715006a 0xbfc13c881b097a 0x7b4476862d04de 0x2c841d38227048e)) (q (w 0xd62c98327004e 0x5f4093813d1059 0x1b5c34e41278296 0x181406e81331172) (w 0x8a41e981270b62 0x1e8c36c89d71296 0x2d4184867b0f5e 0x22ec2eb880d097a))) (q (q (w 0x197c4b3806d004e 0x25842cd88b30c5a 0xaa428085930cb2 0x3740c382fa81bb) (w 0x1fac4bc826f0b36 0xd62cd8593006a 0x240206ecafd1181 0x20844208ac701de)) (q (w 0x2c84479818702fa 0x49e4b3822715fa 0x164c56382191041 0x23cc4b3822700da) (w 0x49c07789011642 0x39c420412795fa 0x1ffa093cafd024e 0xd406e812715fa))))) (q (q (q (q (w 0xd62c983270b36 0x24f403782b30221 0xe7c27f87731272 0x4bc4d9801b0b1e) (w 0x16a42b58001116a 0x22f401388bb0cbe 0x18b457e859b1182 0x22e206ec967044e)) (q (w 0x9dc45980dd0282 0x12c2cd80351642 0x1a4c4a581948097 0x1cec23741118c96) (w 0x197c31881110f46 0x138424480010876 0x22f401388bb116a 0x56455541118962))) (q (q (w 0x4ce21e8874824f 0x17342e785b505ee 0x250c4a286bd164e 0x22f405981271352) (w 0x18c445d864b115e 0x49e45984b10cbe 0x9c09380ef0fd5 0x22cc088812f0036)) (q (w 0x230c0a088b9116e 0x106c0f841278096 0x15ac1f089590f46 0x149c32585c30b52) (w 0x139c555413d8cbe 0x49c02588b70222 0x22cc0a088b91186 0x22e40778110824f)))) (q (q (q (w 0x123c3f588b71166 0x12c45b88c3024e 0x164c50181411166 0x23ec07c883a8223) (w 0x4c409e4127804e 0x252c3af8449024e 0x294421a87ad06f6 0x16a40bc83e1140a)) (q (w 0x18c404e865f0962 0x2d8a093c48f0166 0xa340c483210c3e 0x1ddc3ee88230f72) (w 0x11240d08a590966 0x192c49388e3091e 0xfd20bec1590b86 0x252c1168b6303aa))) (q (q (w 0x2c1c421817d0eb2 0x195c30d80f90392 0x2fc00585270ad6 0x27401381271242) (w 0x28d2005c6a506c2 0x1dcc11a893d053e 0x75427f873d0ee2 0xce42c781d1073e)) (q (w 0x136427883350676 0x572093c22907a6 0x1784012840315ce 0xabc11184ff0bc6) (w 0x1dd44b680df00de 0x1edc3dc8939127a 0x3e441b81270f6a 0x197c2d4800111ee))))))) (q (q (q (q (q (q (w 0x195c32585c30ad6 0x241c466890912c2 0x164c02580270016 0x18c40888983013a) (w 0x1194080400b84de 0x4c409e84b50a06 0x15ac293864b0452 0x112012c5a90cbe)) (q (w 0x16ac2f1840315ce 0x1dd44b682e509fe 0x1ed43db87b9127a 0x2314097801b004a) (w 0x192c02588e911de 0x197c01388ed0ad6 0xb9411b41018b52 0x24e449e80df00de))) (q (q (w 0xc2c3da841b082e 0x23c2d481010ce6 0x24dc47488f50ad6 0x2c46288ed11de) (w 0x2740a0804b004e 0x4444c186a51672 0x197c21d84c88017 0x139c07c8838824f)) (q (w 0x244409388f90452 0x24143528919004e 0x4c604e89830096 0x3dc0418031038d) (w 0x206441c88dd0faa 0x1d7c2ba8449054e 0x4c43da87bb127a 0x49c47c812f0036)))) (q (q (q (w 0x2464488848f0962 0x9c005890511d6 0xd8404e81410096 0x260c3528b390b26) (w 0x51c029400b8222 0x3bc47c843b09c2 0x260c35289190962 0xc601389110c96)) (q (w 0x20640c2802f0b61 0x8a43da893d0aea 0x3a400d883909ce 0xc424488f9025e) (w 0x1fdc48c891100da 0x1a9459c8593004e 0x170c012402f9306 0x47c3fc87fb004b))) (q (q (w 0x23f401288fa8063 0x47c013803101de 0x16a433b87a31296 0x2018c65f013a) (w 0x19cc12d8aef0bb6 0xc432684e10912 0x1e8c3d6894b0ebe 0x197c2d484b10cee)) (q (w 0x2fa000c631013a 0x50401780010442 0x4444c186a5013a 0xe1c06f40018016) (w 0x1ed420a8939078a 0x197c2b582290dc2 0x75439e402f8b52 0x164c04c820d04ca))))) (q (q (q (q (w 0x1ae4107403180da 0xf5c3b2826513ae 0x1b401881ad00de 0x170c2b5808f0b52) (w 0x258448287f50c96 0xc62c98027120e 0x1b408084e1005d 0x23ac47a87f1011e)) (q (w 0xc400088ed126e 0x2ce44c186a50016 0x9c0a08111013a 0x1162000c5930096) (w 0x2e21d84890962 0x1ce415b800907a9 0x161c01387b10802 0xada017ca99072e))) (q (q (w 0x133c06840318732 0x26618e801a8107 0xb6a06fc4d10451 0x253451a40f78ad6) (w 0x2552012c62b004a 0x8cc29c41018c12 0x34c00d41118b5a 0x8a44a6857481a7)) (q (w 0x4c63d9801a825f 0x6a09ec1bb0035 0xb1c00d41478586 0x5f6162801a82bb) (w 0x6a0c8c31b0035 0xb0400d40cd819a 0x33e067801a832b 0x6a05dc0bb0035)))) (q (q (q (w 0x32400d40c18182 0x35606a801a8193 0x6a0d0c63d0035 0x192400d41bb8c86) (w 0x7060e0801a838f 0x6a0e8c2a30035 0xaf400d41ed8576 0x70e0e1801a83e3)) (q (w 0x6a106c32b0035 0x291400d42198652 0x8d62de801a8467 0x6a11bca370035) (w 0x16fc00d4247862a 0x9de2a6801a84b7 0x6a13cc7390035 0x263400d428b954e))) (q (q (w 0xac652e801a8547 0x6a159c3170035 0x201c00d42bb92fa 0xafe574801a857b) (w 0x6a160c9c30035 0xee400d42c3956e 0xb1e1d8801a858b 0x6a167c6c70035)) (q (w 0xaa42a242db86ba 0x15602a801a85c7 0x42172c8590035 0x1ad400d40118552) (w 0x496092801a85cf 0x6a177c2a90e19 0x1ff400d42f9861a 0xc2e323801a85fb)))))) (q (q (q (q (q (w 0x6a186c4810035 0xaa40e642e985d2 0x6a60d4801a839b 0x35a18aca070035) (w 0x126400d40d78552 0xc5e21b801a8553 0x6a18dc41f0035 0x12400d40398072)) (q (w 0x1fe03f801a8093 0x6a0e5c1cb0035 0x8fc00d421b8436 0x1f603e801a847f) (w 0x23b200dc1e90035 0x442a041e9804e 0x149c2e185988023 0x3d40788796863b))) (q (q (w 0x7a402788fa864b 0x7ae21181ea864f 0xa7c43a83890075 0xee2d4893d085a) (w 0x15d2194c4e10459 0x2302195c4b9127e 0x13c0194331813a 0x18b41848a688067)) (q (w 0xcfe0a98af68667 0xf4a1a1c0ff0069 0xd0c1b441e183c2 0x240c197809e8687) (w 0x164c4d982790c6e 0xd2e45a834311ee 0xbe416080c90449 0xada1a8c85f0342)))) (q (q (q (w 0x15ac28683870b26 0xade01388fb0a4e 0xadc1abcb391201 0x61400242b78696) (w 0x89403082b7102a 0x3ac473890311f2 0x26cc31d86370c72 0x2052002c34b06a2)) (q (w 0x89408380c3056e 0x3ac473890311f2 0xd4431d86370c72 0x164d980050696) (w 0x892030c4b10049 0x28941768a7b0262 0x221c27388b5066e 0x23dc01388fb000a))) (q (q (w 0x2d744808b570686 0xd5a061c9030296 0x20543e8832b083a 0x130445a8185031e) (w 0x2904061814b000a 0x41e1a188f70276 0xe54144809113d9 0x4c412d807b05da)) (q (w 0x89408281090286 0x9e42c185ed0bde 0x24b43de86df00ce 0x221c10d88b5066e) (w 0x4ec520814b000a 0x23dc01388fb0c96 0x1ee08380c30686 0x2404297807f11f1))))) (q (q (q (q (w 0x30c002888700f6 0xd0c47b813b1482 0x41c01388fb0c96 0x14260407b813e) (w 0x1ec162822480ff 0x23e203fc07f00f7 0x23ec058809196c2 0x27e0028887004e)) (q (w 0x1da404f82931201 0xd0c47b85750f52 0x22d4473863b00f6 0x2d5c481407b80fe) (w 0x1fc45a807b013f 0x1fc5ab88b480f7 0x240c03080908187 0x23ec46488fd0186))) (q (q (w 0xd0c47b807b004e 0x1ee03f88b506ae 0x22d442f82731201 0x1ee03d881500fe) (w 0x23e40738a410a5d 0x221c1a188f716c2 0x23ec002807b0c96 0x1fc45a809f004e)) (q (w 0x1ee2748482800b 0xd1c20085870789 0xb8a03fc3971532 0x27e1cb80cb0b0e) (w 0x2a3a061c3eb09a9 0x1fc02180c3013e 0x10e1a38a990886 0xba04fc6451365)))) (q (q (q (w 0x11041a38043018e 0x102c0074043813e 0x416253845e813f 0xf041f6840b03c5) (w 0xe5c322858b1316 0xd1c20084430c42 0x27a083c07f1532 0x18841e082e30726)) (q (w 0x4260ea8a1e813f 0xe5c0218587013d 0x110c1a3807f0802 0xba021c1071532) (w 0x11040838043019a 0x2a6409b402f868e 0x10e01786450336 0x15c02185870781))) (q (q (w 0x19140cd8a99069a 0x732021c397005e 0xe041c283c100da 0xe5c1518a99068e) (w 0x1614322802f0336 0x15c188402f8086 0x10c1cb8585005e 0xb9c0f384d6805f)) (q (w 0x170c4d1404383a2 0x192c246807f89c2 0x275c5468478813f 0x137c2e283a10d26) (w 0x1ce4ca8072820f 0xf22091c03d0245 0x4de2e18609048a 0x9a413882f30075))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c12184a50f6a 0x193c04085c3132e 0x13fa01dc0330b52 0x8241684081833a) (w 0x7360ea810c833b 0x6aa0f1c9b30059 0x4fc41141ab8cc2 0x13c3e8413f84a6)) (q (w 0x140db404f8f9e 0x79e3f1802c836f 0x2ce445a41b7836e 0x2c9a0dbc1b70413) (w 0x1419641018202 0x2594112cb57116a 0x20d40988324848b 0x3c40aa4269866e))) (q (q (w 0xc72138c2c3069a 0x10140ed86e50e4e 0x1b7c3ba8143049e 0x4343de87b7007a) (w 0x20d45208b6508fa 0x4f42b582710692 0x8d409882c111f2 0x192c0f7885f0616)) (q (w 0x5b401388fb1202 0x23dc13480050fe6 0x18dc0db82250d46 0xf612286a5116a) (w 0x10404a80790119 0x98409a80fd0fa2 0x65c05183350476 0xc9431382d11482)))) (q (q (q (w 0x70c0f6849103ba 0x5b401388fb10be 0x23dc00287f3116a 0x55203cc1c105da) (w 0x9c40ce83490082 0x672020c1f103ba 0x7c40ee80410052 0xacc106807904b6)) (q (w 0x1a8c01e86850432 0x18dc42f82450d4a 0x8940db8901000a 0xf616a88b48053) (w 0xa401e821f0449 0xb2014c0050fe6 0x3bc002403d8422 0x1e6283886a8083))) (q (q (w 0xca00fc01f03f9 0x50401640958016 0x3f60e881de8147 0x119c23480a10091) (w 0x53c3e94049838e 0x2260448837102e 0x24142978b391219 0x13bc016879f024a)) (q (w 0xb0c41b82f901c2 0xc7c483864f01ce 0x104431808b103e 0x3f408d80390322) (w 0x86c03e413583a2 0x234044845680fb 0x1acc1ca825d0436 0x39c12d82bd09ae))))) (q (q (q (q (w 0x26412982ed0342 0x22c18f8191103e 0x46c01c862d03a2 0x4d4020848901fa) (w 0x1f40bb403991ae 0x207c01c81250586 0x72407e819111ae 0x3fc46b808b0506)) (q (w 0x241201cc1d101fa 0xf44191407d805e 0x28415482bd0086 0x104238802f0092) (w 0x1540e380990236 0xc7c0c8881f0396 0x3f401c81a90116 0x1a201cc28b03a2))) (q (q (w 0xe406480bb01d6 0x1dc40c40398272 0x3ac0bb40439036 0x4e40218049890a) (w 0x1a240138b39139a 0x2942a0817680ab 0x9c021848500a6 0x4e44e68b390912)) (q (w 0x193c03f404380aa 0x52c0c2881b00ef 0x122425881390086 0x1da021c02700aa) (w 0x206c09f88210912 0x11340a581850d12 0x21c00540558cde 0xc4c2893d0e3e)))) (q (q (q (w 0x37c1d187b50836 0x10ec31a8047056a 0x2dc270865f0962 0x1f5a001c48900a6) (w 0x4ac013841d00b6 0x138402980a50006 0x10ec07f811f0c9a 0x15401c84b10912)) (q (w 0x4e401380430d52 0x2414297802c8007 0x74c5b0800109de 0xc483890d0c9e) (w 0xd3c02186ab0d52 0x2412000c44d004e 0x2e355800396c2 0xdc40d1898304a9))) (q (q (w 0x13fc00880270016 0x13bc23b833512de 0x484226822907a6 0x2d421d8309152e) (w 0xccc3d1894b13ae 0x2e00080390cbe 0x9c00580d9120d 0x1224118400b8272)) (q (w 0x10ec01c80010016 0xcc02040018082 0x30c10e40018002 0x18c0858443030a) (w 0x32c212819b0732 0x9c07080eb0b46 0x3bc05f863b044e 0x2c3528aac8017)))))) (q (q (q (q (q (w 0x2e2005c0010172 0x4659080018002 0x142778aaf03a5 0x4005822901de) (w 0xda403e80008087 0x4401689390162 0xe400580430f6a 0x1260c280488087)) (q (w 0x15d4000802f1032 0x13843da852f127a 0x10c07780050ce6 0x192c2e18011005a) (w 0x462eb800b0072 0x16a020c4e10081 0x1f5c307818f169a 0x1b0c3b483910a72))) (q (q (w 0x4643d787a90eb6 0x206c18485750972 0xb42d481b10092 0x10401785931222) (w 0x25e45578569120e 0x401c862f004e 0x6008800b0bae 0x4e2005c03506d1)) (q (w 0x9c47d40018002 0x20dc0ab87f48023 0x57c401403593e6 0x5843fa404182ce) (w 0xc0c54b40438a3e 0xaec1a640498876 0x3840e881a1062a 0x209a02ac14b01d6)))) (q (q (q (w 0x56a02dc79f02be 0x16c1728077938e 0x52c07380eb01c2 0x5b43e9405580aa) (w 0x5bc3fa405b8f7e 0x126c168407d82d2 0x1c41a482470056 0xae158817d02ba)) (q (w 0x8ac17e879b0342 0xaa038c12103a2 0x218c44681a1019e 0x3d4078807102da) (w 0x74401a807d00b6 0xae02a814b069e 0xaa01ac04b06d1 0xae015804b06d2))) (q (q (w 0x15401580350085 0x10e137802c8057 0x213c16a804b85b2 0x1a4013809d00f2) (w 0x1644016405586fe 0x1fe21781ea80e3 0x16a043c0f90649 0xd4c019405b80fa)) (q (w 0x2262b584a480fb 0x6a03ac17300e9 0x18b40d5401b838e 0x28656b8032811b) (w 0xa0205ac64b0a5d 0x18ac18040bb8312 0x3260e884d68187 0xca065c56f02c9))))) (q (q (q (q (w 0xddc09640f182f2 0x8e1bb802281fb 0xca083c64f020d 0x192c0d7410b82a2) (w 0x37606e83688233 0x1eb421d84890591 0x486019865f0666 0xb2092c2850059)) (q (w 0x4f4016412b850e 0x4d613d802c825b 0xb209cc28d0059 0x1624016413d851e) (w 0x50e2bd802c8283 0xb20a7c2910059 0x9f4016415584fe 0x1ae035802c82af))) (q (q (w 0xb2036c06d0059 0x704016405980b2 0x5760ee802c82b7 0xb20b0c1bf0059) (w 0x1940164165838a 0x5a6105802c80cb 0x73a016c20f0059 0x1ac219416d83de)) (q (w 0xbc459416f80e2 0x1c41e0402f9172 0x50c0b4417380da 0x3fc0d281a700f2) (w 0x50e038897880f3 0x3fc115813d00f1 0x1e41c0817280f3 0xba202ac055069a)))) (q (q (q (w 0x1c41b6407983a2 0x4169877e827b 0xd342c6827900aa 0x1a404e829880ab) (w 0x1dfa0b4c0550f36 0xb5c0a14173813a 0x5de0ae83208287 0x195a0bcc0710cb1)) (q (w 0xd340b481a100e2 0x1e6c16c817282d3 0x156034816900aa 0x230a034c09d1179) (w 0xcc404e816996ba 0x1fe400088ba82e7 0x5541174185804e 0x1de408c412b8256))) (q (q (w 0x2401841198f76 0x25c01f80928013 0xfe07580548063 0x111401f40938c0a) (w 0x860108128807f 0x24e4394845101ed 0xce409140978a4e 0x154c2aa83d30e96)) (q (w 0x170c3b987870f6a 0x21207bc65f0c96 0x442042c2ad0556 0x1ed407b81370402) (w 0x21404b87730f0e 0x149c2b580f9106e 0x2584482865f0b52 0xb5c380865916c2))))))) (q (q (q (q (q (q (w 0x23dc48480b30c6a 0x2742e180ff0a52 0x9c483864b116e 0xff4170829e810b) (w 0x24ec102826d04ce 0x2b44229844f0896 0x16a429383b7146a 0x2414316865f016a)) (q (w 0x2d844b085690e02 0x2140d086550cae 0x27448385c30c96 0x22dc48488cd004e) (w 0xf5c1338206810b 0x34c0d684ed102e 0xc3c0ef814711ee 0x28d456884a105da))) (q (q (w 0x233405a83b709b2 0x192c0e3890910c6 0x16a42fe829b0b86 0x2d2001c0030086) (w 0x25e4163870109b2 0x1ed423a8728812f 0x197c32582290102 0x13fa069c5270c56)) (q (w 0x11cc23b86130eee 0x149c04b88f701a6 0x192c43189050c56 0xe0018b610cbe) (w 0x23a40018b57121d 0x22dc04e88b7010a 0xc01389068007 0x2140fd88e88007)))) (q (q (q (w 0x43fa40038006 0xf2001c8b70006 0xa74095872b1682 0xdc1e0408585ba) (w 0x7542ad839f163a 0xd6a01bc02d007a 0xdc132814f00ee 0x1edc3ba81d30276)) (q (w 0x23404286e90d2e 0x25e44748455089e 0x16a4061890d00e2 0x218c466852d0a4e) (w 0xb4c01389070c96 0x132c1f3862f05fe 0x14f201bc65f0006 0x25dc37482ad0b6a))) (q (q (w 0x1154229844f010a 0x268434c84930976 0x1e8c3d4894b0ed2 0x192c43188cd006e) (w 0x23a4317865f0a4e 0x784486807112f2 0x9c48380a3120a 0xde00182d305fe)) (q (w 0x3bc47b84ef03a5 0x197c325894b0d32 0x27c203bc027120e 0x1dc38787a3006e) (w 0xde317800305fe 0xc01b833703a5 0x1de31b81e2806f 0xc1698037121e))))) (q (q (q (q (w 0x66440782ce806f 0x218c03386ad01de 0xdc00185d7069e 0x24342c68278810b) (w 0x15201bc037010a 0x6f412d408581f6 0x12c001408d81aa 0x25e35686588097)) (q (w 0xb5401b804b0fe9 0xde01b87f50006 0x12e01b806301c5 0x1fd4061c2d90005) (w 0xb5402140d38096 0xc02587f501a6 0x18c070879e8007 0x1fd401b804b80ae))) (q (q (w 0x18ec0f140578186 0x23dc29488e900c7 0x15c03680570006 0x39c12c4003806e) (w 0x2447480330876 0x445b84710006 0x215c380806d004e 0x26431806d0e02)) (q (w 0x445b82d304f1 0xe7c20440378012 0xec23e841511d2 0x170c27783370f86) (w 0x384073879f106e 0x241c48488cd01d6 0x161c4828569004e 0xdc2c6890d04ea)))) (q (q (q (w 0x12c0048001116e 0x3ac0708054806f 0x1c0435682768077 0xb641a785d70cde) (w 0x12e01b87f505aa 0x2b2421d897911d1 0x1fd416c80710006 0x56c4464057806e)) (q (w 0x34e02b88528187 0x33c4748049102d 0x96c05280d301aa 0xc02b88370186) (w 0xdc3fa82d505b2 0x124025890c8093 0x243c03181988093 0x1fd423882d90092))) (q (q (w 0x6d429c4049806e 0x16d4165862f0b6a 0x322025c62f060e 0x15e0c8808b02ba) (w 0x3c00a801900a9 0x8640968232801f 0xdc47b40158376 0x22e14b88008033)) (q (w 0x24e03684850125 0x19d407240c3830e 0x56440040cf8952 0x4e416f40d39086) (w 0x3840bb802c81c3 0xf2070c13900d6 0x312071c13900d6 0x3160c68371026a)))))) (q (q (q (q (q (w 0x1fda00cc0190fe9 0x15201cc8b90072 0x3600b800d0026 0x1940a081650079) (w 0x20340a9882c8027 0x58401e40178082 0x1060778250807b 0xd3c032c701012d)) (q (w 0x3ae03b8501012f 0x20cc16a80e90fe1 0x1c4258832f12f2 0xb5411040e981d6) (w 0x3a6169807701d2 0xe6a075c0ef0302 0x3ee31c814102ca 0x1f843fb833703c1))) (q (q (w 0xbfc08a80a305aa 0x9c07c8263022b 0x181402a4129827a 0x61c036848501da) (w 0xa5407582d30252 0x35a036c0e90406 0xb34220819f07e2 0x3ae14b829481af)) (q (w 0x3e408a41298302 0x4a425e881b027a 0x128406b818105a6 0x35e036802701d2) (w 0xfc405e80ed00a9 0x2f605c8441033e 0x205c25e82030529 0x35c07f80bd0016)))) (q (q (q (w 0x1b607484a100da 0x1faa053c0a70fe9 0x1aa455640bd8286 0x5ec3f840bd817a) (w 0x2f603680bd1166 0x35e45b84b11185 0x29a074c6a902f1 0x35c074814d0962)) (q (w 0x29e0368b5d017a 0x165a05ec0d71165 0x1b45ab87eb0c6e 0x1b423d80bc81af) (w 0x2d438287f6817b 0xb5c3fc88010ffe 0x136405380d7004e 0x78c00684a1061e))) (q (q (w 0x12c447940e98c76 0x12c441940ed9256 0x23b208ac4e7160e 0x1fc2094c9210962) (w 0x3e4069412b939e 0xb419a81cc81a7 0x34035813901c2 0x8b40918118825b)) (q (w 0x199c19d85ad026f 0x2c4c12587590ebe 0x1f7420e84e308da 0x1c0407c8843025a) (w 0x28c48c856b01a6 0x170c09f88f5091e 0x10d409580270252 0xbdc0a240d388e2))))) (q (q (q (q (w 0x15ac2d48081157a 0xabc05188eb15a6 0x1ed43db893d0eea 0x34c32f84b10452) (w 0x9c09485c30c96 0x34e238843501da 0xb5c06980f90229 0x2b9c09140d38256)) (q (w 0x2af417b80cf01db 0x2414121856b0102 0x1dd44b682af16c2 0x1ed43db87b9127a) (w 0x192c46689090452 0x243401389070b86 0x2b7c07240cf8cbe 0x1e143dc80450446))) (q (q (w 0x3dc4eb8777127a 0xe7c41b84ff09e2 0x12c0f1858f01f2 0x2414293856b0b52) (w 0x242406784d916c2 0x9c483864b119a 0xb5c25d84a90cbe 0x1fd44748295121a)) (q (w 0x35c05e80e901a6 0x1c0432c40a7814e 0x16b41248136817b 0x2c4c3ac875f0cce) (w 0x144c236824b07fe 0x207a067c56b0b86 0x34e00685f5024a 0x29c05ec6ab0179)))) (q (q (q (w 0x3a628080ea81af 0x37445c40eb814e 0x128418788b30146 0x88c07640dd801a) (w 0x16a40408abd0f06 0xabc05188b90ad6 0x1ed43db893d0eea 0x197c06e84d90452)) (q (w 0x230432585c301d6 0x1b406b88bd1176 0x2a82036c0a7004e 0x23cc49b8ad50c96) (w 0x14403640d783d2 0x3bc05385d5014e 0x29e006822e80db 0x169206ec00d0681))) (q (q (w 0x3419040eb801a 0x45600682b281db 0x2ea091c00d103d 0x3406440bb801a) (w 0x31600680c48193 0x15a070c00d01c1 0x50401e400d801a 0x15e06e836e807b)) (q (w 0x1ce0af84e700e5 0x170c32584e70201 0x244441c891702b2 0x49402b40dd8fee) (w 0x37202bc0eb02ea 0x40206ec6350e5e 0x1faa09bc4e702b2 0x31209dc2d316ae)))))))) (q (q (q (q (q (q (w 0x23aa062c18d01a6 0x1fda069c8ef004a 0x8f43d64141804a 0x123c07c8a351076) (w 0x61449088ed1222 0x4dc4214143804e 0x123c32585c301f2 0x51640088f50166)) (q (w 0x372069c8c501a5 0x3da06ec7f7091e 0x12c4178147927a 0x149c0308a350b52) (w 0x197c07c80dd0ad6 0x34c2388435004e 0x2d843148143028a 0x1dc031847103c6))) (q (q (w 0x12c0a3883681a7 0x15ac2938a350b52 0x243c482865f01f2 0x1dc0698b61120e) (w 0x34e0138471086a 0x12c49e80f71555 0x15ac2938a350b52 0x22f432f8b611172)) (q (w 0xe9c14a80bd1176 0x1c0401380d30a02 0xd3c03b80648097 0x2a03bc06d0096) (w 0x12c03b80d385aa 0xb54198404b80da 0x612025c04b0ffe 0x2d840a0407785ae)))) (q (q (q (w 0x47c3f58b571002 0x1dc16b8471086a 0x13405840778662 0x1fd45b0808b0fee) (w 0xcc403b82d70ff2 0x136025802700da 0x3bc02682d30095 0x16d419c81328097)) (q (w 0x26ac59385cd0b9e 0x56409b88d1128a 0x123c07c882d09ce 0x22e403188b30166) (w 0x22bc034806d16c2 0x22ec325865f0c5e 0x175c0b9809d004e 0x22da026c2d70096))) (q (q (w 0x175c04e804d0baa 0x942026c2d50096 0x1fac5ae8801065e 0x1fd2034c5d7013a) (w 0x12c02680690baa 0x76c2aa404b81de 0x1143d189d70366 0x151a022ca550dc6)) (q (w 0x3942ae8785049a 0x11410b821304d6 0x12ec24585c30cbe 0x13b402340458952) (w 0x2844114404d8742 0x122c21d84ef09f2 0x20451886fc80d3 0x105c4db406d8232))))) (q (q (q (q (w 0x4d40764077820e 0x29a02bc0eb00ae 0x12445b408b85d6 0x240401280908163) (w 0x9c47d88fd1192 0x12c01489030972 0x1fec00088bc804b 0x200400088c28123)) (q (w 0x22cc53188f481bb 0xb5c072c70100c6 0xad2075c2d50066 0x224065847f0aa2) (w 0x1bfc4eb894b0d3e 0x149c2b7864f0df2 0x41401082a08113 0x108406585ab0222))) (q (q (w 0x1b6449c877512da 0x1edc3dc83a30742 0xad404087bd0f6a 0x193c15c860b053a) (w 0x22429385c30ade 0x8627086330362 0x3f42ef81d7003d 0x144c210806f07ca)) (q (w 0x1d643b284b711c2 0x15bc29880770dce 0x6c4293863309c2 0x22600e803a803f) (w 0x95c38184750135 0x152419484ff0196 0x149c2b7864f13ae 0xcec0eb810c8137)))) (q (q (q (w 0x39c38c882d0d6e 0x1e1421085ab071a 0x7c044809b0eca 0x15bc01082f5060a) (w 0x7e19885c309c2 0x12dc47080230841 0x14c403b87590eca 0x66a010c4e10ade)) (q (w 0xcd40ea803b0a12 0x1ea011c5490652 0x1ec41d181d90872 0x10842d5838710f2) (w 0x8401187650f0a 0x1fac00f80a50152 0x13842e18b5701b6 0x374327856f16c2))) (q (q (w 0x47c0c283310122 0x3ac14180630c76 0xa0c03182d30066 0x1faa00fc03301d6) (w 0x3745ab801701ce 0x9400f816302ce 0xc2431781e4803f 0x138409740218972)) (q (w 0x8601081850047 0xcc201dc1b90fe1 0x8c19840218042 0x8e0b18167030a) (w 0x19203bc2d300c5 0x8403dc34f05a6 0x8c00f866f004a 0x208a00fc025003e)))))) (q (q (q (q (w 0x94c04f402196ae 0x84013881b00c6 0x206427080b48047 0x84013881b16c2) (w 0xb544068023004b 0x1dc40940239042 0x226000880d0066 0x224337831900c9)) (q (w 0x205401187df0002 0x64a011c01f0096 0x204c056836b035a 0x18c09c80e304a6) (w 0x9400087df0e02 0x200c3e08021068a 0x1f7c246815902d6 0x1f7a010c14b0002))) (q (q (w 0x84532801701ce 0x7c40a88210046 0x2d5c14a40178096 0x18c05088e8803f) (w 0x22dc00f830905ae 0x6447b88170092 0x1fca00bc04b002e 0x43ff401f800a)) (q (w 0x3a400b40219182 0x22cc050800a8047 0x12c03180bd116a 0x8c00b80510612) (w 0x2c06980168017 0x364069880c8017 0x240a005c00b002e 0xcc07240178052)))) (q (q (q (w 0xb5c011c04b002e 0x9409d80dc804b 0x1902011c0230002 0x20c01287eb007e) (w 0x8e00580231186 0x2ec3ac8a59009d 0xc9c35284e10a62 0xec012c48d004e)) (q (w 0x8c47a88e91166 0x12c00b80330016 0xa616a80238662 0x18ec23480d1007d) (w 0x1dc011403f818e 0x5c01980b88047 0xcc47a83a50096 0x8c014804b002e))) (q (q (w 0x109c02e402381d2 0x2622007c075001e 0xa60c28979016a 0x12842b387870985) (w 0x16a40d887cb0766 0x40178183007e 0x6142b784e10052 0x8c00f844d0016)) (w 0x18c02581fb0032 0x14c06305a6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581209),(1,15033172057),(2,14362550358),(3,436884902009806879),(4,1008890435613679656),(5,16107405365),(6,106115556081704),(7,70125741034223291644051591),(8,14362132566),(9,125905893629992),(10,139099831173160),(11,14362312790),(12,123159664394264),(13,120960574332980),(15,14362001432),(16,131948912050200),(17,16107143221),(18,5131979532140876349931379961290777),(19,231),(20,1080987070166343733),(21,4362502177),(22,1044931881714384936),(24,7674638256168252833927),(25,8322211925),(26,225),(27,123155570753623),(28,1026875694917255192),(29,116553870213144),(30,1031421083302035496),(32,14428651544),(33,426024),(34,51427943693094703193511587806046084903561366447738288857529131025),(35,302091525540489566283062984774),(36,123151745474625),(37,1761333),(38,36876406926325994157129807),(40,1843241),(41,37783101264015368273960980),(42,9798992004),(43,1153027618150522920),(44,9195020328),(45,1008889889078911009),(47,16107888772),(48,2535581006945672002919285360599106),(49,1744936),(50,1135039062526656552),(51,2097204),(52,37783101291036416147709977),(53,9731907624),(54,2393604139115647400142690881036358),(55,107598678099293235598630948),(56,16175145000),(57,34155954870292205112139807),(60,117110606078004),(61,1135039062525616181),(62,436896998315573313),(63,15101280465),(64,4501514517374651056198),(66,14429601924),(67,10671390806),(69,619027450555899340452879655069),(70,118211795263540),(71,125358553669749),(72,7181172760),(73,87971467567144),(74,12544308441011423191108),(75,1135039062525616168),(76,106115556941876),(78,1581168),(81,1876008),(83,12483674284),(88,123158187999319),(90,4612194981816908365865),(94,15101075496),(95,138552828133500),(96,117107988783156),(97,123705595469864),(98,1153045212618268712),(100,106114416164916),(102,117108257234996),(103,18777495630926100830656556199483605024),(105,15100026933),(106,117107988668468),(107,39881505352686418669973527355042955305),(109,125352647884864),(111,309519165776215362030210318416),(112,8560158549393456373800),(120,4169401057656674099225),(125,125909249073192),(128,19608465969717661281411912662908141588),(132,11945893927),(133,436897548205727776),(134,4169428086951623770150),(135,3791296842547965806306443742599900221635870724),(138,139100905914420),(139,126458266435608),(141,139101174472756),(142,9224385467181551575197),(143,548888),(144,436896998315434013),(145,12953575596),(146,106114751766568),(147,37783101291041913840508953),(148,9298194957618987671645),(149,9298113859840010592280),(150,4705996920358040179760833757954088),(152,12617556020),(154,106114751782952),(155,19608465969717661207606920316669075476),(156,106114751537192),(158,16175079464),(159,1135023664799686749),(164,58033051464417626089234457),(168,4612122915975593631776),(171,97318524297256),(173,90718635196456),(174,11745419304),(180,132504037064768),(182,1026915284114505769),(183,1085476375001964584),(184,1843413),(190,1098981675118002228),(191,1008889885857685545),(194,6845628440),(197,1013431976714281105),(200,106115557072948),(202,103365100077108),(208,2007092),(227,16443416628),(229,117108995465268),(232,1466420),(239,103366039601204),(241,1998888),(243,16980516904),(244,14227914836),(250,279807698175895012607900786705),(252,37783101318059662709923844),(253,14294622233),(255,1080987620459790493),(260,132505513148480),(266,7895909093815544946774),(276,1720443784716410974),(282,12617809972),(283,139098758094900),(284,117110941655092),(287,138546787024920),(289,4612194981816908365884),(301,11007066164),(303,17180885044),(312,72543445239108800254869556),(316,1900596),(321,14227767320),(330,16912449632),(338,14093875484396838723671),(339,106389641527147773028409361),(344,1098976177224319028),(346,1720442135448969310),(351,139101174136884),(352,134153036267572),(353,12751790132),(365,1098984424769724468),(375,8264825944947502260245),(381,864779099922702400),(390,139102516387892),(393,1013431976714576032),(395,120960574447668),(397,117110606028852),(408,16107044928),(414,1026926274867961881),(415,12986944727638819987485),(426,309520676712088415186757099573),(438,16175136993),(446,1974485),(475,7727890247903576009709022910128169),(489,1720443784716410942),(498,3969690555134157295794631275832246199942234148),(530,120960574496901),(533,990909029970133125),(538,876630),(561,2352999702199755993894608833871892),(573,1135039062526828736),(574,34155954888307702462160927),(586,126035018123768025208995866),(653,1080994217999245484),(660,1008889885388103765),(664,15237519568273140285527),(733,954868679756390441),(746,1974497),(754,14227898452),(821,9335151509363249086651),(825,1720443784515035223),(880,36876406948852789460844624),(896,1908776),(918,1035950524204638342),(927,3449173),(943,3514721),(952,4612194981816908087334),(1070,9297861653862831333392),(1094,123155973701728),(1129,1157541660789178452),(1179,1080990368634101844),(1180,3416421),(1182,3416445),(1185,2535603292888878138225496202870816),(1189,3383679),(1198,279805582186631672750512930848),(1200,141295566454848),(1212,1900757),(1218,3416405),(1234,2097393),(1236,309520677191744297348343963680),(1259,3383655),(1272,1711436585662906428),(1282,309521886043754414385807376404),(1298,279805582186631672750512873504),(1306,1711436585461653596),(1324,106389641527148872540037137),(1330,864776896871931929),(1334,124523971543226079189901337),(1353,954848893111279748),(1365,118210385412126),(1370,105565935476894),(1374,108203214782563847118823462),(1377,14130737436900499054674),(1384,1711436585461653564),(1418,1135041262154154176),(1434,2535603292888878138225495933952025),(1436,1974465),(1451,2072769),(1454,2072817),(1456,229),(1458,14093821435703349223455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696085 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7ec014807b0041 0x860b880230cde 0x7e2014c0f111d9 0x24f433b8087003a) (w 0x118c3ad84e509ba 0x5ac20e82a70202 0x20d41a280e10fa2 0x192c32f85c3026e)) (q (w 0x2c38084b1091e 0x9c47d80230c5e 0x12c01088e70166 0x12c47b88b505ae) (w 0xa60138028803b 0x4b4091803d11d5 0x1f3c09c806b01c2 0xad43dd875f14b2))) (q (q (w 0xbe246865f09c2 0x3c401487011166 0x7401180210016 0x494045402985ae) (w 0x1874311813506ca 0x4e02b80fb0026 0x16a4293856b0089 0x13b44468013120a)) (q (w 0x1f4c3278909119a 0x1a441b834501c2 0xf63808027120e 0xc01e8ac30451) (w 0x9c483843b0c9e 0x2414009888c807b 0xd1401e8a050b52 0x241c32f8069106e)))) (q (q (q (w 0x3fc1778003004e 0x23a445b82d70876 0x8c005801d0052 0x28d408740138042) (w 0x106c1d18985127a 0x2dc06f80470f6a 0x138402686730156 0x10ec32f85c300a6)) (q (w 0x2440c284b10912 0x12c00f80210076 0x4c00c8023023e 0x19bc03240138096) (w 0x8c00982d3069e 0x19bc04b80138662 0x4e00982d30046 0x4c35580c50015))) (q (q (w 0x105421880d6803b 0x9c189852309b2 0x2d42f240298d56 0x7fc211852109b2) (w 0x1aac00e856f0052 0x9c47688b3031a 0x4c01080230016 0x8635580c4803b)) (q (w 0x62c1e1800f0e59 0x11425087cb00d6 0x22f4457804d140a 0x122c059864f0876) (w 0x22e42b585270b52 0x47403f865f0146 0x743808069105a 0x22d401388bb0046))))) (q (q (q (q (w 0x186430a80bd0096 0x3e009800b03c6 0x2f400780c30fd5 0x4a007c0130016) (w 0x4a007c00f00a2 0x82007c00f01a6 0x3c16a88c100a2 0x1ffa00ec00b0026)) (q (w 0x1443ff81870126 0x4c005800f003a 0x3e04e88b48017 0xb54005804b0411) (w 0x764d2800a8027 0x7435480631165 0x2ce4005401d8016 0xcc0a488b68043))) (q (q (w 0x175400e80210026 0x123400140138016 0xb5c16a8012803b 0x4c03182828027) (w 0x16ec1be800a8043 0x2c2eb809d0042 0x1cfc1c380948043 0xe7c02d87a902de)) (q (w 0x12c403e810b13e2 0x1fac17f86350032 0xcc00585d7013a 0x12c009801f0042) (w 0x1fac169800b0baa 0x4c00585d7013a 0x841aa80328047 0xa60258013003e)))) (q (q (q (w 0x42c406814b05f5 0x175c04e80210242 0x12c00f800b006e 0x20ea01ec0130046) (w 0xdc013800701ce 0xcc01e82ff0046 0x12c009801f0042 0xdc014803c800f)) (q (w 0x4c00f864f0046 0x2a003c0070096 0x62003c0070baa 0x2743f5401980a2) (w 0x86009800b0bae 0x8e244837d0075 0x1c005813d0012 0x4c010804b003e))) (q (q (w 0x7c011800a8043 0x64003804b0026 0x6602580130042 0x1c29480630fe1) (w 0xdb40258013003e 0xa0a010c00b00e2 0x4f4004848912f2 0x7c00580710042)) (q (w 0xb4c003804b0026 0x19ac05340078032 0x2e01980168013 0x642009c00702f9) (w 0x1c0ca4019800e 0x8600380c0803f 0x682011c00701a9 0x1c0e34029800e)))))) (q (q (q (q (q (w 0xee00381d0806f 0x8d201ec0070235 0x1c11b403f800e 0x11e003825a808b) (w 0xac2025c0070261 0x1c08a404d800e 0x14600382be809f 0xb0a02bc0070581)) (q (w 0x1c0ef405b800e 0x19600382da80bb 0xc32033c00700cd 0x1c18b4069800e) (w 0x1de003831a80eb 0x97a03dc0070191 0x1c0e5407d800e 0x20e003827880ff))) (q (q (w 0x8e2043c007047d 0x1c0664089800e 0x6e003801a8117 0x9c2048c0070131) (w 0x1c0ad4093800e 0xae003802a812b 0x5203cc00700f1 0x1c0214015800e)) (q (w 0x36003800c8087 0xe2046c0070119 0x1641e14007800e 0x166052805c8073) (w 0x12ac21e81130929 0xa02ec66509d6 0xb641414003891e 0xbb40d6803e812f)))) (q (q (q (w 0x8401180548133 0x8c04a801e8043 0x20a00fc07700aa 0x1ab4033407180e2) (w 0x216046808480ef 0x1ffa046cab502d9 0x163446082d901de 0x27402180290cae)) (q (w 0x116022805e812b 0x2143f88061010e 0x3bc3fb87f901e6 0x175c013811f086a) (w 0x230a04dcb61012a 0x2144598061008a 0x22e445788bb01e6 0x9c04d82d9086a))) (q (q (w 0x2d8404a85d70086 0x24e402e83e4808b 0xfec0f982f103ae 0x1cc4ae810d0f6a) (w 0x139c19b8b6508fa 0x18c429382750ade 0x2143f880410966 0x1fdc3ef802b01e6)) (q (w 0x47c02280ef0fd6 0x45c5b08043012a 0x4dc5554041804e 0xc31884b3015e) (w 0x170c07980851166 0x22e445d880d0c96 0x9c022804105b2 0x1065b080950086))))) (q (q (q (q (w 0x12c030803d010d 0x3cc042805f0fe2 0x175c08f8007030a 0x2d8421a8001069e) (w 0xc4d480da808b 0x20e4475815909ce 0xd3c07c80f3010a 0x170c3258041008a)) (q (w 0x2d202ecb61012a 0x1ce47a883309ce 0x175c02fc04b00bd 0x210c3af833e8137) (w 0x2af43b887791046 0x6409f807b03aa 0xc04d82ed0122 0x3e4079808500e6))) (q (q (w 0x192c2b785c300ba 0x2540208b57008a 0xc4a140198086 0x23b4094815909ce) (w 0x3e407980851076 0x244432f862b0b52 0x1145ab80191242 0x2d8404a80270082)) (q (w 0x10c077817e8007 0xbb402f40198006 0x18ac2d483b715a2 0x6445b8b57052a) (w 0x2414483864b0b86 0x9c04a85d70006 0x3a001cb610086 0x10c00287f305b2)))) (q (q (q (w 0x85451a400f8006 0x170c47383b70112 0x22d400780610b52 0x1fcc315864b05b2) (w 0x4447c88fd11ee 0xc4648017000a 0x23ca001cb610086 0x2c03180bf03ce)) (q (w 0x1952002c00308e2 0x1433780710d5a 0x10940b640058052 0x2d8401d807f009a) (w 0x22c5ae87fe801f 0x1e4343800e8023 0x445ae87ff0caa 0x3e00280870052))) (q (q (w 0x4c0b686870035 0xec0148047009a 0x3a008cb6100ce 0x2302007c00505b2) (w 0x25e2007c00f02d2 0x3c3378029162a 0x23cc46989a4801f 0xa0a009c4710016)) (q (w 0xac0a840178912 0x4c16c80170506 0x1600780050006 0x14460858d0105) (w 0x22c0084005813a 0xfc07a808c801f 0x24c19a8a2505da 0xac00880230042))))))) (q (q (q (q (q (w 0x11c400787eb0ff2 0x175c031802709c2 0x1b2007c08716c2 0xcf2009c56b0c9a) (w 0x7dc081401796c2 0x1b2c0498335021a 0x4429880a50046 0x3fc2708471002e)) (q (w 0x462eb806914ca 0x9c00882d91175 0x7403b8063001e 0x142eb8003001e) (w 0x3c337847a801f 0x22007c0050bae 0x55c0164009809e 0x128428d800902ba))) (q (q (w 0x1d64035850f077e 0x14c420a839f0f9e 0x74067801303ea 0x1c0414180150056) (w 0x22cc05f802909c2 0x175c013893711de 0x2c0f488eb0ad6 0x3c0018471000a)) (q (w 0x2c459809716c2 0x26007800308e2 0x175c004866f00ed 0x2d5c0434009800a) (w 0xfc12080308017 0x1941af812306c6 0x10ac03a805500b6 0x143c42e84150942)))) (q (q (q (w 0x1d640b18a590a26 0x14c432a839f1046 0x246449080130112 0x2c013803709c2) (w 0x2c00e8b5716c2 0x2e00480050006 0x10543808039003d 0x20437082ed073e)) (q (w 0x16a405a82430ad6 0x197c2708007030a 0x29b440c400f96c2 0x138448880890a62) (w 0x22440d401196c2 0x18ac2d480b5166a 0x3c00e80630022 0x1384005865f004e))) (q (q (w 0x241a780050006 0x1440258a928017 0x2fc3f8803d004a 0x1400184710066) (w 0x3e00580090002 0x1e8c4a582a50309 0xd3c003812b146a 0x65b0866f0002)) (q (w 0x2d8447581271221 0x204c380802e800f 0x1c2d48b35024e 0x9c270865f011e) (w 0x2c0078001003a 0x2d8400180050012 0x3405280568023 0xa400881e900a6))))) (q (q (q (w 0x2c0078001003a 0x3600180050012 0x14c01d809100b1 0x3405a81e91036) (w 0x9c00385a9166a 0x197c0478001003a 0x14004800b001e 0x65b0800309c2)) (q (w 0x1600080490005 0x4002896100f9 0xc00080b0800b 0x4241e94007813a) (w 0x19344eb894b157a 0x15ac2e180050006 0x1c4828027120e 0xe5b080010076))) (q (w 0x1d94568809900dd 0x9c48380030f46 0x1431580070b52 0xd45b08001120a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h63 h64 h75 h91 h100 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696085 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1021,(R u37 Z1969 37),(R u57 Z2920 57)⟩,⟨⟨(R Z323 u5 5),Z4020,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,(R Z2195 u11 11),(R Z3184 u64 64)⟩,⟨⟨(R u28 Z577 28),Z4129,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1515,Z2435,Z3569⟩,⟨Z813,(R u101 (R u65 Z1698 65) 101),(R u100 Z2683 100),Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3957,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1062 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4041,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u57 Z1254 57),Z2329,(R u124 Z3301 124)⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,Z1540,(R Z2486 u108 108),Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3977,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨⟨Z495,Z4075,Z495,Z495⟩,(R Z1335 u92 92),Z2354,Z3337⟩,⟨(R Z747 u11 11),Z1582,Z2577,Z3712⟩,⟨Z923,(R (R u100 Z1868 100) u108 108),Z2806,Z3896⟩⟩,⟨⟨⟨Z181,Z3999,Z181,Z181⟩,(R u85 Z1169 85),Z2142,(R u57 Z3111 57)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4096,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u21 Z1452 21),(R u63 Z2388 63),Z3491⟩,⟨Z789,Z1641,(R Z2642 u123 123),Z3763⟩,⟨(R u91 Z970 91),(R u37 Z1908 37),(R Z2880 u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1036 u92 92),(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨⟨Z363,Z4025,Z363,Z363⟩,Z1222,Z2224,Z3205⟩,⟨⟨(R u75 Z596 75),Z4135,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1519,Z2450,Z3598⟩,⟨Z817,Z1729,(R u124 Z2688 124),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R u100 Z2048 100),Z2946⟩,⟨⟨Z465,Z4045,Z465,Z465⟩,Z1288,Z2335,(R u124 Z3308 124)⟩,⟨⟨Z697,Z4159,Z697,Z697⟩,Z1544,(R u121 Z2516 121),Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1796 100),Z2764,Z3876⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3983,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨⟨Z499,Z4083,Z499,Z499⟩,(R Z1340 u92 92),Z2366,Z3401⟩,⟨Z774,(R u91 Z1591 91),Z2590,Z3719⟩,⟨Z927,(R u101 Z1889 101),(R u63 Z2814 63),Z3901⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4003,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1191,(R Z2166 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u75 Z545 75),Z4115,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u85 Z1482 85),(R u63 Z2394 63),Z3509⟩,⟨Z794,Z1652,Z2647,Z3778⟩,⟨(R u91 Z980 91),(R u101 Z1932 101),Z2893,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4029,Z402,Z402⟩,Z1227,Z2276,Z3209⟩,⟨⟨Z621,Z4141,Z621,Z621⟩,Z1529,(R Z2459 u64 64),Z3615⟩,⟨Z821,(R u100 Z1749 100),(R u100 Z2692 100),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3968,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u100 Z2055 100),(R u57 Z2954 57)⟩,⟨⟨Z474,Z4066,Z474,Z474⟩,Z1296,Z2341,Z3318⟩,⟨Z716,Z1550,Z2548,Z3668⟩,⟨Z898,(R u100 Z1800 100),Z2768,Z3880⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,(R u21 Z1144 21),Z2119,(R u124 Z3089 124)⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2375,Z3445⟩,⟨Z780,Z1608,Z2600,Z3735⟩,⟨Z933,(R u101 Z1895 101),Z2829,Z3908⟩⟩,⟨⟨⟨Z284,Z4007,Z284,Z284⟩,Z1197,Z2170,Z3166⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4119,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1503,(R u63 Z2402 63),Z3521⟩,⟨Z804,(R Z1657 u92 92),Z2660,Z3784⟩,⟨Z990,(R u101 Z1936 101),Z2906,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),Z2020,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1232,(R u101 Z2307 101),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z645,Z4146,Z645,Z645⟩,Z1536,Z2471,Z3632⟩,⟨Z827,(R u100 Z1753 100),(R u37 (R u21 Z2716 21) 37),Z3841⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3973,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),Z2064,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨Z486,Z4071,Z486,Z486⟩,Z1313,Z2345,Z3327⟩,⟨Z723,(R u63 Z1569 63),Z2563,Z3694⟩,⟨Z904,(R u100 Z1863 100),Z2796,Z3884⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3995,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),Z2138,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z507,Z4092,Z507,Z507⟩,(R u28 Z1411 28),Z2382,Z3458⟩,⟨Z784,(R u28 Z1618 28),Z2619,Z3758⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2862,Z3913⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1202,Z2191,(R Z3180 u64 64)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4125,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1510,(R Z2429 u127 127),Z3563⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R u100 Z2679 100),Z3791⟩,⟨(R u28 Z1000 28),Z1958,(R u57 Z2915 57),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3940,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1022,(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨⟨Z331,Z4021,Z331,Z331⟩,Z1217,(R Z2196 u11 11),Z3187⟩,⟨⟨(R Z587 u11 11),Z4131,(R Z587 u11 11),(R Z587 u11 11)⟩,Z1516,Z2437,Z3570⟩,⟨Z814,(R u101 (R u65 Z1703 65) 101),(R u124 Z2684 124),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4042,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u121 (R u91 Z1265 91) 121),Z2330,(R u124 Z3302 124)⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1541,(R Z2487 u108 108),Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3979,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨⟨Z496,Z4077,Z496,Z496⟩,(R Z1336 u92 92),Z2358,Z3339⟩,⟨(R Z749 u11 11),(R u91 Z1584 91),Z2583,Z3713⟩,⟨Z924,(R (R u100 Z1869 100) u108 108),(R u63 Z2811 63),Z3897⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4000,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1170 85),Z2143,(R u57 Z3112 57)⟩,⟨⟨(R u75 Z542 75),Z4099,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1470,Z2389,Z3501⟩,⟨Z790,Z1642,(R Z2644 u123 123),Z3764⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),(R Z2881 u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1037 u92 92),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z365,Z4026,Z365,Z365⟩,Z1223,Z2227,Z3206⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4136,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1520,(R Z2456 u64 64),Z3608⟩,⟨Z818,Z1732,(R u100 Z2689 100),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1069 85),(R u100 Z2049 100),(R u57 Z2951 57)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R u28 Z1289 28),Z2336,(R u124 Z3309 124)⟩,⟨⟨Z710,Z4163,Z710,Z710⟩,Z1545,Z2537,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1797 100),Z2765,Z3877⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3984,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1133 21),Z2112,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z500,Z4084,Z500,Z500⟩,(R u91 (R u75 Z1379 75) 91),Z2367,Z3432⟩,⟨Z777,(R u91 Z1596 91),Z2591,Z3721⟩,⟨Z929,(R u101 Z1890 101),(R u63 Z2815 63),Z3903⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4004,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1192,(R Z2167 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4116,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1496,(R u63 Z2398 63),Z3515⟩,⟨Z795,(R Z1653 u92 92),Z2648,Z3780⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),Z2894,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u57 Z2929 57)⟩,⟨⟨Z403,Z4030,Z403,Z403⟩,Z1229,(R u37 Z2278 37),Z3210⟩,⟨⟨Z622,Z4142,Z622,Z622⟩,Z1530,(R Z2460 u64 64),Z3618⟩,⟨Z822,(R u100 Z1750 100),(R u124 (R u100 Z2693 100) 124),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u100 Z2056 100),(R u57 Z2955 57)⟩,⟨⟨Z475,Z4068,Z475,Z475⟩,(R u28 Z1299 28),Z2342,Z3321⟩,⟨Z718,Z1551,Z2551,Z3670⟩,⟨Z899,(R u100 Z1801 100),Z2770,Z3881⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3990,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1145 21),Z2128,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,(R u28 Z1405 28),Z2377,Z3446⟩,⟨Z781,Z1609,Z2615,Z3737⟩,⟨Z934,(R u101 Z1896 101),(R Z2856 u127 127),Z3909⟩⟩,⟨⟨⟨Z287,Z4008,Z287,Z287⟩,Z1199,Z2171,Z3175⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4120,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1504,Z2409,Z3522⟩,⟨Z805,(R Z1658 u92 92),(R (R Z2673 u36 36) u60 60),Z3786⟩,⟨(R u28 Z991 28),(R u101 Z1937 101),Z2907,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u121 Z2934 121)⟩,⟨⟨(R Z429 u11 11),Z4037,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1235,(R u101 Z2310 101),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z647,Z4148,Z647,Z647⟩,Z1537,Z2481,Z3635⟩,⟨Z830,(R u100 Z1754 100),(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3974,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R u124 (R u121 Z2975 121) 124)⟩,⟨⟨Z488,Z4072,Z488,Z488⟩,Z1319,Z2346,Z3328⟩,⟨Z724,(R u63 Z1573 63),Z2565,Z3707⟩,⟨Z920,(R (R u100 Z1865 100) u108 108),Z2799,Z3885⟩⟩,⟨⟨⟨Z178,Z3996,Z178,Z178⟩,(R u85 Z1166 85),Z2139,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z509,Z4093,Z509,Z509⟩,(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2383,Z3460⟩,⟨Z785,(R Z1630 u64 64),Z2620,Z3759⟩,⟨(R Z957 u27 27),Z1905,Z2865,Z3914⟩⟩,⟨⟨⟨Z300,Z4014,Z300,Z300⟩,Z1213,(R Z2192 u11 11),(R Z3181 u64 64)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4126,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1511,(R Z2431 u127 127),Z3564⟩,⟨Z809,(R u37 (R u1 Z1677 1) 37),Z2680,Z3797⟩,⟨(R u28 Z1007 28),(R u37 Z1959 37),(R u57 Z2917 57),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3941,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1028,(R u37 Z1971 37),(R u57 Z2922 57)⟩,⟨⟨Z334,Z4023,Z334,Z334⟩,Z1219,(R u75 Z2214 75),Z3188⟩,⟨⟨(R u75 Z592 75),Z4133,(R u75 Z592 75),(R u75 Z592 75)⟩,Z1517,Z2440,Z3582⟩,⟨Z815,(R u101 (R u65 Z1704 65) 101),(R u100 Z2685 100),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1065 85),(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u121 Z1268 121),Z2332,(R u124 Z3303 124)⟩,⟨⟨Z681,Z4155,Z681,Z681⟩,Z1542,Z2488,Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1787 u36 36),(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3981,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨⟨Z497,Z4081,Z497,Z497⟩,(R Z1337 u92 92),Z2359,Z3341⟩,⟨(R u75 Z756 75),(R u91 Z1585 91),Z2588,Z3716⟩,⟨Z925,(R (R u100 Z1870 100) u108 108),Z2812,Z3899⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4001,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1182,(R Z2164 u108 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u75 Z543 75),Z4100,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u85 Z1475 85),(R u63 Z2390 63),Z3505⟩,⟨Z792,Z1647,(R Z2645 u123 123),Z3775⟩,⟨Z972,(R u37 Z1911 37),(R Z2884 u64 64),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1039 u92 92),(R u101 Z1987 101),(R u57 Z2926 57)⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,Z1225,Z2230,Z3207⟩,⟨⟨Z618,Z4137,Z618,Z618⟩,Z1521,Z2457,Z3613⟩,⟨Z819,(R Z1734 u36 36),(R u124 (R u100 Z2690 100) 124),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1073 85),(R u100 Z2050 100),(R u57 Z2952 57)⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,(R u28 Z1290 28),Z2339,(R Z3314 u127 127)⟩,⟨Z713,Z1546,Z2541,Z3665⟩,⟨Z883,(R u100 Z1798 100),Z2766,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),Z2117,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z501,Z4085,Z501,Z501⟩,(R u91 (R u75 Z1381 75) 91),Z2370,Z3433⟩,⟨Z778,(R Z1603 u127 127),Z2593,Z3722⟩,⟨Z930,(R u101 Z1892 101),(R u63 Z2823 63),Z3905⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4005,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1195,Z2168,(R Z3155 u127 127)⟩,⟨⟨(R u75 Z547 75),Z4117,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1500,(R u63 Z2399 63),Z3517⟩,⟨Z796,(R Z1654 u92 92),Z2651,Z3782⟩,⟨Z985,(R u101 Z1934 101),Z2902,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1049 21),Z2011,(R u121 Z2931 121)⟩,⟨⟨Z404,Z4032,Z404,Z404⟩,Z1230,Z2299,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R Z640 u5 5),Z4143,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1532,(R Z2461 u64 64),Z3619⟩,⟨Z823,(R u100 Z1751 100),Z2700,Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),Z2057,(R u57 Z2956 57)⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,(R u28 Z1300 28),Z2343,Z3322⟩,⟨Z720,Z1553,Z2553,Z3689⟩,⟨Z901,Z1817,Z2771,Z3882⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,(R u85 Z1156 85),Z2130,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z505,Z4089,Z505,Z505⟩,(R u28 Z1406 28),Z2379,Z3447⟩,⟨Z782,(R u28 Z1611 28),Z2616,Z3742⟩,⟨Z936,(R u101 Z1898 101),(R Z2858 u127 127),Z3910⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,Z1200,Z2172,Z3178⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4122,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1506,Z2412,Z3524⟩,⟨Z806,Z1659,(R u124 Z2675 124),Z3787⟩,⟨(R u28 Z994 28),(R u101 Z1940 101),Z2908,Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u85 Z1060 85),Z2031,(R u121 Z2939 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4039,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u57 Z1242 57),(R u101 Z2317 101),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z648,Z4149,Z648,Z648⟩,Z1538,(R Z2483 u108 108),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),Z1763,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3975,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z489,Z4073,Z489,Z489⟩,Z1320,Z2348,Z3331⟩,⟨Z740,(R Z1574 u27 27),Z2566,Z3708⟩,⟨Z921,(R (R u100 Z1866 100) u108 108),Z2802,Z3886⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,(R u85 Z1167 85),Z2140,Z3105⟩,⟨⟨Z510,Z4094,Z510,Z510⟩,Z1447,(R u63 Z2385 63),Z3465⟩,⟨Z786,Z1634,Z2630,Z3761⟩,⟨(R u91 Z967 91),(R u37 Z1906 37),Z2869,Z3916⟩⟩,⟨⟨⟨Z305,Z4017,Z305,Z305⟩,Z1214,(R Z2193 u11 11),(R Z3182 u64 64)⟩,⟨⟨(R u75 Z560 75),Z4127,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1512,(R Z2432 u127 127),Z3566⟩,⟨Z810,(R u37 (R u1 Z1678 1) 37),(R u124 (R u100 Z2681 100) 124),Z3822⟩,⟨Z1012,(R u37 Z1960 37),(R u57 Z2918 57),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1031,(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨(R Z352 u69 69),Z4024,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1221,(R (R Z2217 u108 108) u123 123),Z3200⟩,⟨⟨(R u75 Z593 75),Z4134,(R u75 Z593 75),(R u75 Z593 75)⟩,Z1518,Z2446,Z3596⟩,⟨Z816,Z1712,(R u124 (R u100 Z2687 100) 124),Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,(R u121 Z1271 121),Z2333,(R u124 Z3307 124)⟩,⟨⟨Z694,Z4158,Z694,Z694⟩,Z1543,(R u57 Z2490 57),Z3649⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1788 u36 36),Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨⟨Z498,Z4082,Z498,Z498⟩,(R Z1338 u92 92),Z2365,Z3390⟩,⟨(R u75 Z762 75),Z1587,Z2589,Z3718⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),Z2813,Z3900⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,Z1189,(R Z2165 u108 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4114,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u85 Z1478 85),(R u63 Z2392 63),Z3508⟩,⟨Z793,Z1648,(R Z2646 u123 123),Z3776⟩,⟨(R u91 Z979 91),(R u37 Z1913 37),(R Z2885 u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1040 u92 92),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨Z401,Z4028,Z401,Z401⟩,Z1226,Z2236,Z3208⟩,⟨⟨Z619,Z4139,Z619,Z619⟩,Z1527,(R Z2458 u64 64),Z3614⟩,⟨Z820,(R Z1735 u36 36),(R u124 Z2691 124),Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3967,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2054 100),(R u57 Z2953 57)⟩,⟨⟨Z472,Z4065,Z472,Z472⟩,Z1294,Z2340,Z3317⟩,⟨Z714,Z1548,Z2547,Z3666⟩,⟨Z896,(R u100 Z1799 100),Z2767,Z3879⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,(R u21 Z1141 21),Z2118,(R u57 Z3013 57)⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,(R u91 (R u75 Z1384 75) 91),Z2374,Z3439⟩,⟨Z779,Z1606,Z2594,Z3724⟩,⟨Z932,(R u101 Z1894 101),(R u63 Z2824 63),Z3907⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,Z1196,(R Z2169 u108 108),Z3158⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4118,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,Z1501,(R u63 Z2401 63),Z3519⟩,⟨Z797,(R Z1655 u92 92),Z2654,Z3783⟩,⟨Z989,(R u101 Z1935 101),Z2903,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1050 21),Z2019,(R u121 Z2932 121)⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,Z1231,(R u101 Z2304 101),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4144,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1533,Z2469,Z3620⟩,⟨Z826,(R u100 Z1752 100),(R u37 (R u21 Z2710 21) 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),Z2061,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R u28 Z1302 28),Z2344,Z3325⟩,⟨Z721,(R u63 Z1563 63),Z2562,Z3690⟩,⟨Z903,(R u100 Z1847 100),Z2790,Z3883⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3992,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1157 85),Z2132,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z506,Z4090,Z506,Z506⟩,(R u28 Z1408 28),Z2380,Z3449⟩,⟨Z783,(R u28 Z1617 28),Z2618,Z3756⟩,⟨Z943,(R u101 Z1901 101),Z2859,Z3911⟩⟩,⟨⟨⟨Z290,Z4010,Z290,Z290⟩,Z1201,Z2175,(R Z3179 u64 64)⟩,⟨⟨(R u75 Z556 75),Z4124,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1507,Z2413,Z3525⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u124 Z2678 124),Z3789⟩,⟨(R u28 Z997 28),Z1957,(R u57 Z2914 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1061 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),Z2325,(R u63 Z3237 63)⟩,⟨⟨Z651,Z4150,Z651,Z651⟩,Z1539,(R Z2484 u108 108),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1107 85),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨⟨Z491,Z4074,Z491,Z491⟩,Z1331,Z2349,Z3333⟩,⟨(R Z746 u11 11),(R u91 Z1580 91),Z2567,Z3710⟩,⟨Z922,(R u100 Z1867 100),Z2803,Z3895⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3998,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),Z2141,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u75 Z539 75),Z4095,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u21 Z1449 21),Z2387,Z3467⟩,⟨Z787,Z1636,(R Z2641 u123 123),Z3762⟩,⟨Z968,(R u37 Z1907 37),Z2875,Z3918⟩⟩,⟨⟨⟨Z308,Z4019,Z308,Z308⟩,Z1215,(R Z2194 u11 11),Z3183⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,Z1513,(R Z2433 u127 127),Z3568⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u124 Z2682 124),Z3823⟩,⟨Z1019,(R u37 Z1961 37),(R u57 Z2919 57),Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
