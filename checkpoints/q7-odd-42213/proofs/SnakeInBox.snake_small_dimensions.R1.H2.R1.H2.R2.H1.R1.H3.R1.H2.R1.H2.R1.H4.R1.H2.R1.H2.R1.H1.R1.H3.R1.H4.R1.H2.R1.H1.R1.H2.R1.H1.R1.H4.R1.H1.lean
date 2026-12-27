import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2693023 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1098981675319574676) (lf 132506789404841) (lf 116558702215196)) (node (lf 46732801122309) (lf 141300197728417) (lf 1859763) (lf 136354475212896)) (node (lf 34636831121435) (lf 6107619411) (lf 1157563659344281824) (lf 34636831121435)) (node (lf 1532079) (lf 6510338139) (lf 3359079) (lf 1532079))) (node (node (lf 4764917767) (lf 991273) (lf 139104396091565) (lf 136350046027806)) (node (lf 1677910023) (lf 56630687883271) (lf 16443547861) (lf 1677910023)) (node (lf 53328528777233) (lf 1761367) (lf 3277083) (lf 53328528777233)) (node (lf 4228259887) (lf 1585320401323032608) (lf 3375481) (lf 4228259887))) (node (node (lf 92919001325701) (lf 68723839311901) (lf 62129856946281) (lf 125356405981236)) (node (lf 18143619768341) (lf 7315497029) (lf 8389615675) (lf 18143619768341)) (node (lf 1351717) (lf 136354475983060) (lf 3342661) (lf 1351717)) (node (lf 26941055115281) (lf 9003056068993060733092) (lf 3408255) (lf 26941055115281))) (node (node (lf 1187857) (lf 139100905971869) (lf 1007699) (lf 1966192)) (node (lf 102815008776339) (lf 7449731143) (lf 9335178535360133824700) (lf 102815008776339)) (node (lf 127004935774343) (lf 68725718605909) (lf 3424599) (lf 127004935774343)) (node (lf 132504104607889) (lf 9076843046387410583718) (lf 92369177608216) (lf 132504104607889)))) (node (node (node (lf 9798992004) (lf 4228276263) (lf 136904835899561) (lf 131951865233436)) (node (lf 117110136283283) (lf 1153027620231053472) (lf 8121131109) (lf 136354877866086)) (node (lf 8191075032088930599054) (lf 981902380739747986) (lf 3227907) (lf 8191075032088930599054)) (node (lf 4094009381) (lf 6510338127) (lf 3211631) (lf 4094009381))) (node (node (lf 13355786375) (lf 16845873339) (lf 1135037413527748780) (lf 1376296)) (node (lf 5838725143) (lf 127007486173319) (lf 16712130775) (lf 5838725143)) (node (lf 88521357631641) (lf 1540278906820018198) (lf 3195179) (lf 88521357631641)) (node (lf 12819243183) (lf 15504023779) (lf 3473785) (lf 12819243183))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 13577312605488510992432) (lf 116561118134336)) (node (lf 10268893321) (lf 15906513101) (lf 16980598971) (lf 10268893321)) (node (lf 99517145063557) (lf 136354475966616) (lf 3195211) (lf 99517145063557)) (node (lf 91880723694654925561987088) (lf 57731273252903) (lf 3539327) (lf 91880723694654925561987088))) (node (node (lf 7674638256168252850312) (lf 532543) (lf 679987) (lf 123159530176596)) (node (lf 981886983952621714) (lf 16040714439) (lf 210014908956734) (lf 981886983952621714)) (node (lf 26940786663461) (lf 68725987057741) (lf 3440987) (lf 26940786663461)) (node (lf 417811) (lf 62129454243941) (lf 116558433779736) (lf 417811)))) (node (node (node (lf 13221568645) (lf 532533) (lf 68727060930661) (lf 98966650126366)) (node (lf 99516339626117) (lf 55531042021381) (lf 8389566517) (lf 99516339626117)) (node (lf 8191210140077751713934) (lf 12544200348022960848916) (lf 3416479) (lf 8191210140077751713934)) (node (lf 12685025453) (lf 6376054815) (lf 3408241) (lf 12685025453))) (node (node (lf 13355901063) (lf 12550824091) (lf 7584210991) (lf 125355600674856)) (node (lf 87421443301511) (lf 181425459019852) (lf 206716307144808) (lf 87421443301511)) (node (lf 106113677910161) (lf 14430150809) (lf 3326257) (lf 106113677910161)) (node (lf 16040452263) (lf 107598678076773038304280644) (lf 3375485) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 106115557138605) (lf 141303419314385) (lf 126456722931776)) (node (lf 720660063086346376) (lf 13758931085) (lf 14020088513050675347516) (lf 720660063086346376)) (node (lf 125906229502117) (lf 16846135515) (lf 3342667) (lf 125906229502117)) (node (lf 132504104607919) (lf 13208337187768711561254) (lf 92368640737296) (lf 132504104607919))) (node (node (lf 7748434236364146507923) (lf 106115691405471) (lf 2007267) (lf 136353669906516)) (node (lf 33537319477269) (lf 62128917192781) (lf 141304224751841) (lf 33537319477269)) (node (lf 792726454291169416) (lf 68725718491165) (lf 3440993) (lf 792726454291169416)) (node (lf 102266662445202) (lf 62129454243881) (lf 126454038577176) (lf 102266662445202)))) (node (node (node (lf 13221666949) (lf 532521) (lf 68727060930605) (lf 117658348077086)) (node (lf 1237015) (lf 116561924366468) (lf 16712114405) (lf 1237015)) (node (lf 53328528793625) (lf 14832804037) (lf 3383707) (lf 53328528793625)) (node (lf 15906349229) (lf 1585320401457348688) (lf 3359091) (lf 15906349229))) (node (node (lf 84122371432583) (lf 68723570860085) (lf 132507192058063) (lf 1474612)) (node (lf 963853893275631750) (lf 14631420108) (lf 1153058410315284712) (lf 963853893275631750)) (node (lf 106113677893777) (lf 16711950549) (lf 3178813) (lf 106113677893777)) (node (lf 8781505959783715618958) (lf 130307766132901) (lf 3506557) (lf 8781505959783715618958))) (node (node (lf 96216999387271) (lf 139101174472877) (lf 9445818463007429755056) (lf 1753174)) (node (lf 10404369013426501148690) (lf 1695823) (lf 9445872513900345131228) (lf 10404369013426501148690)) (node (lf 6912548903) (lf 16846119067) (lf 3473749) (lf 6912548903)) (node (lf 132504104607917) (lf 131407143297191) (lf 131951059927056) (lf 132504104607917))) (node (node (lf 46731190542357) (lf 35738356260897) (lf 2023651) (lf 136353804124246)) (node (lf 6936696433977169445004) (lf 1728595) (lf 141303956250849) (lf 6936696433977169445004)) (node (lf 1044931881915941000) (lf 139103053717661) (lf 3309923) (lf 1044931881915941000)) (node (lf 103915996995749) (lf 66528037642281) (lf 86871887822876) (lf 103915996995749))))) (node (node (node (node (lf 1106053) (lf 1098977826827436180) (lf 136904835915945) (lf 123155772080156)) (node (lf 83417800140907063963435012) (lf 869299194305052832) (lf 1728691) (lf 126459138850916)) (node (lf 86441664369572614550798358) (lf 5839151123) (lf 1157563658807279808) (lf 86441664369572614550798358)) (node (lf 12483674284) (lf 53332690001999) (lf 3424615) (lf 12483674284))) (node (node (lf 4765048839) (lf 991257) (lf 139104127590573) (lf 138549069316126)) (node (lf 47830433718279) (lf 1468220762757849094) (lf 16443547829) (lf 47830433718279)) (node (lf 53330676293661) (lf 52232641470535) (lf 3522845) (lf 53330676293661)) (node (lf 7449485359) (lf 15101304993) (lf 3408249) (lf 7449485359))) (node (node (lf 92919001391241) (lf 68723570745373) (lf 62129856946257) (lf 131953475846196)) (node (lf 2214797333) (lf 7315628109) (lf 1007707) (lf 2214797333)) (node (lf 55528357437477) (lf 123159665344664) (lf 3211591) (lf 55528357437477)) (node (lf 62125695672361) (lf 9003074083391570215076) (lf 3441023) (lf 62125695672361))) (node (node (lf 6493974569610265067656) (lf 9298023808194401632412) (lf 1007667) (lf 2031736)) (node (lf 120407194820755) (lf 14027448519) (lf 9445872510601273245884) (lf 120407194820755)) (node (lf 95668787273862) (lf 68725718605853) (lf 3490135) (lf 95668787273862)) (node (lf 1466419) (lf 9076870068535266164902) (lf 98966247473176) (lf 1466419)))) (node (node (node (lf 4630683653) (lf 4228276247) (lf 136905372803241) (lf 136349911810076)) (node (lf 99516339658901) (lf 1153027620096835744) (lf 8121131093) (lf 136355548954736)) (node (lf 8191210140627843104918) (lf 1744981) (lf 3252619) (lf 8191210140627843104918)) (node (lf 7315365933) (lf 6510338079) (lf 3285391) (lf 7315365933))) (node (node (lf 10134610055) (lf 12819325107) (lf 1957999) (lf 116559507521576)) (node (lf 5838659591) (lf 127008023044231) (lf 16577781975) (lf 5838659591)) (node (lf 106113677910173) (lf 1540282755446259734) (lf 3309867) (lf 106113677910173)) (node (lf 16040468655) (lf 15436906723) (lf 3506553) (lf 16040468655))) (node (node (lf 112710479126669) (lf 139101174472891) (lf 13577312605488242360368) (lf 117660629778496)) (node (lf 10805780629) (lf 14027432077) (lf 138555311210682) (lf 10805780629)) (node (lf 125906229469349) (lf 6107586587) (lf 3244363) (lf 125906229469349)) (node (lf 106114751783081) (lf 61029808365639) (lf 83572547584016) (lf 106114751783081))) (node (node (lf 1543675923) (lf 516155) (lf 13651140117477859147826) (lf 125358553464916)) (node (lf 1286173) (lf 13893165199) (lf 210014103650366) (lf 1286173)) (node (lf 97318121808009) (lf 68725987057693) (lf 3318163) (lf 97318121808009)) (node (lf 12550840499) (lf 66527500755045) (lf 117657945423896) (lf 12550840499)))) (node (node (node (lf 11074117765) (lf 434217) (lf 62129722662989) (lf 105563719991326)) (node (lf 117110136348821) (lf 1459221259950268420) (lf 7852564565) (lf 117110136348821)) (node (lf 1318945) (lf 12544308438262509879316) (lf 3449251) (lf 1318945)) (node (lf 15906250925) (lf 1008928926708973774) (lf 3441009) (lf 15906250925))) (node (node (lf 13356032135) (lf 16845856923) (lf 7449927759) (lf 131952670539816)) (node (lf 118207768879239) (lf 1695949) (lf 16712130793) (lf 118207768879239)) (node (lf 123708011454623) (lf 16711950551) (lf 3359031) (lf 123708011454623)) (node (lf 12819226767) (lf 107598678076773038304280612) (lf 3391869) (lf 12819226767))) (node (node (lf 25840603766799) (lf 106115557138589) (lf 9445818464107210014896) (lf 136352327729216)) (node (lf 1269787) (lf 15906611405) (lf 14020088513050675216444) (lf 1269787)) (node (lf 125906229436549) (lf 14832853147) (lf 3375445) (lf 125906229436549)) (node (lf 132503030849681) (lf 131407277777123) (lf 1179664) (lf 132503030849681))) (node (node (lf 1220629) (lf 106115691307167) (lf 2007251) (lf 138552693194836)) (node (lf 51131384602653) (lf 62128917192721) (lf 141304224751809) (lf 51131384602653)) (node (lf 1044931881915957412) (lf 123709890928797) (lf 3473761) (lf 1044931881915957412)) (node (lf 1482805) (lf 66527500754985) (lf 131951596797976) (lf 1482805)))) (node (node (node (lf 13221798021) (lf 532505) (lf 68726792429645) (lf 123155906297886)) (node (lf 47830433718291) (lf 125358017388676) (lf 16712114357) (lf 47830433718291)) (node (lf 53328528793617) (lf 14832803989) (lf 3178773) (lf 53328528793617)) (node (lf 15906218125) (lf 1585320401457348640) (lf 3391859) (lf 15906218125))) (node (node (lf 92918464454791) (lf 68723570860061) (lf 132507192058031) (lf 116560312827956)) (node (lf 963857191877664902) (lf 1679437) (lf 2056315) (lf 963857191877664902)) (node (lf 123708011454621) (lf 15101239449) (lf 3350935) (lf 123708011454621)) (node (lf 1450033) (lf 130307497435301) (lf 3539325) (lf 1450033))) (node (node (lf 96217938927759) (lf 139101174472861) (lf 1007733) (lf 1835104)) (node (lf 87421711769747) (lf 5436465223) (lf 9445872513900345131196) (lf 87421711769747)) (node (lf 6912598055) (lf 1810525) (lf 3490133) (lf 6912598055)) (node (lf 106114751733905) (lf 9076870068535266394310) (lf 136349106503696) (lf 106114751733905))) (node (node (lf 46730922074117) (lf 4362575905) (lf 2023603) (lf 125359358771296)) (node (lf 8117414157133615939732) (lf 5839167571) (lf 141303956250817) (lf 8117414157133615939732)) (node (lf 163831125229612) (lf 8265136760400524181660) (lf 3375461) (lf 163831125229612)) (node (lf 103915996881045) (lf 136904835916005) (lf 92369446043676) (lf 103915996881045))))) (node (node (node (node (lf 1204357) (lf 1098981675319459988) (lf 136905372803301) (lf 125354795368476)) (node (lf 99516071190675) (lf 1153027620231151792) (lf 9224480056518695862450) (lf 131956697071716)) (node (lf 86441664369572614550765582) (lf 14295916691) (lf 3162371) (lf 86441664369572614550765582)) (node (lf 1417261) (lf 6510338135) (lf 3457383) (lf 1417261))) (node (node (lf 9597689991) (lf 4228358203) (lf 1080994217999302828) (lf 98967321215016)) (node (lf 5838675991) (lf 1468229558850871302) (lf 16443416757) (lf 5838675991)) (node (lf 53328528744465) (lf 1540282755446358086) (lf 3522847) (lf 53328528744465)) (node (lf 7449600047) (lf 6913040483) (lf 3424633) (lf 7449600047))) (node (node (lf 756688309476966532) (lf 95507501207548606221221916) (lf 62129722695761) (lf 138550545711156)) (node (lf 10330320810210796666888) (lf 14027432133) (lf 1007675) (lf 10330320810210796666888)) (node (lf 99517413531813) (lf 1117015867253227672) (lf 3227975) (lf 99517413531813)) (node (lf 62125695672337) (lf 1892455) (lf 3473791) (lf 62125695672337))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 811091) (lf 2064508)) (node (lf 981886983952629915) (lf 14966989007) (lf 210014909087838) (lf 981886983952629915)) (node (lf 126455515504774) (lf 68725987057749) (lf 3539287) (lf 126455515504774)) (node (lf 434227) (lf 9076870067985174806694) (lf 105563317338136) (lf 434227)))) (node (node (node (lf 10000343173) (lf 3422871575) (lf 1117024664621465828) (lf 138548935098396)) (node (lf 99516071190661) (lf 1613893) (lf 8389566565) (lf 138555109113976)) (node (lf 8191210140627843104910) (lf 51132995510293) (lf 3326211) (lf 8191210140627843104910)) (node (lf 90673421238059478307602444) (lf 6376087639) (lf 3342703) (lf 90673421238059478307602444))) (node (node (lf 13355835527) (lf 12819325083) (lf 7584211047) (lf 117659019165736)) (node (lf 87421443301523) (lf 126458200178887) (lf 136356019618006) (lf 87421443301523)) (node (lf 88521357598865) (lf 122609976533143) (lf 3326251) (lf 88521357598865)) (node (lf 12819226791) (lf 1876069) (lf 3187075) (lf 12819226791))) (node (node (lf 918828891648401540) (lf 103916399665309) (lf 141303419363561) (lf 123158187999296)) (node (lf 10268876937) (lf 14832738501) (lf 2072701) (lf 10268876937)) (node (lf 125905424130181) (lf 104576584825608357357961242) (lf 3260747) (lf 125905424130181)) (node (lf 132503030849705) (lf 13208364209916567371846) (lf 85771570872336) (lf 132503030849705))) (node (node (lf 12013756563) (lf 516143) (lf 2023669) (lf 126458065109076)) (node (lf 33537319477275) (lf 1712209) (lf 1720442135247568958) (lf 33537319477275)) (node (lf 128104984289445) (lf 68725718556749) (lf 3375457) (lf 128104984289445)) (node (lf 12148170899) (lf 57731273498665) (lf 123155503644696) (lf 12148170899)))) (node (node (node (lf 13221601413) (lf 434201) (lf 62129722662957) (lf 1294366)) (node (lf 117110136283269) (lf 125908377247941) (lf 7852433461) (lf 117110136283269)) (node (lf 18144022470673) (lf 12544308434414017740820) (lf 3514795) (lf 18144022470673)) (node (lf 11611185293) (lf 1843297) (lf 3457393) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 9224227824150620029082) (lf 7449927727) (lf 138549740404776)) (node (lf 118208171532435) (lf 1794253) (lf 17249018101) (lf 118208171532435)) (node (lf 106113677893785) (lf 15101255833) (lf 3473719) (lf 106113677893785)) (node (lf 16040583343) (lf 107598678058756990325784612) (lf 3416479) (lf 16040583343))) (node (node (lf 43432789811215) (lf 139101174472885) (lf 8892402629997261095088) (lf 138551351017536)) (node (lf 32437673631771) (lf 14832738445) (lf 14020088509751603462204) (lf 32437673631771)) (node (lf 1026915284316102788) (lf 16846151899) (lf 3391829) (lf 1026915284316102788)) (node (lf 106114751766697) (lf 128108608413863) (lf 116557896908816) (lf 106114751766697))) (node (node (lf 46731190509587) (lf 105015844126878) (lf 2007219) (lf 123159664394326)) (node (lf 85837127663781805736280084) (lf 132506252353743) (lf 141304224686273) (lf 85837127663781805736280084)) (node (lf 1044928033423917192) (lf 139103322218701) (lf 3490145) (lf 1044928033423917192)) (node (lf 33538661834773) (lf 66528037642341) (lf 136349643374616) (lf 33538661834773)))) (node (node (node (lf 7231862348606289805445) (lf 991297) (lf 68726792429613) (lf 125354929586206)) (node (lf 2080579607) (lf 1630279) (lf 16980549861) (lf 2080579607)) (node (lf 53330676293663) (lf 14295802005) (lf 3408153) (lf 53330676293663)) (node (lf 8707709976289488437388) (lf 12986944728738600452128) (lf 3424627) (lf 8707709976289488437388))) (node (node (lf 92919001325703) (lf 68723839311925) (lf 131957436039342) (lf 117659824472116)) (node (lf 963857191810515078) (lf 5436448837) (lf 1024123) (lf 963857191810515078)) (node (lf 106113677861009) (lf 16711852185) (lf 3547567) (lf 106113677861009)) (node (lf 62125695688745) (lf 9003074085041039229124) (lf 3359103) (lf 62125695688745))) (node (node (lf 96217938911367) (lf 103915996946589) (lf 958547) (lf 1867876)) (node (lf 102815008792731) (lf 6376005711) (lf 9445872513900345000124) (lf 102815008792731)) (node (lf 96218610196615) (lf 53332555817045) (lf 3359063) (lf 96218610196615)) (node (lf 132504104607913) (lf 9076870068535266394278) (lf 85772107743256) (lf 132504104607913))) (node (node (lf 46731190509573) (lf 106115557105825) (lf 2056419) (lf 126458870415456)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 141303956119745) (lf 8117414157133615890572)) (node (lf 1433773) (lf 9298167940976811278492) (lf 3391845) (lf 1433773)) (node (lf 846776247694688404) (lf 128108608659625) (lf 98966515908636) (lf 846776247694688404))))) (node (node (node (node (lf 1204359) (lf 516119) (lf 132506789388457) (lf 126454307012636)) (node (lf 99516339626131) (lf 1153027620231151776) (lf 8389599349) (lf 136354743648356)) (node (lf 7010483411371519295630) (lf 14430134419) (lf 3187075) (lf 7010483411371519295630)) (node (lf 4094042157) (lf 53332690001951) (lf 3506535) (lf 4094042157))) (node (node (lf 11208302727) (lf 12819341499) (lf 1135039063399170220) (lf 105564391079976)) (node (lf 5838659603) (lf 127008023109831) (lf 16712130791) (lf 5838659603)) (node (lf 53330676293649) (lf 1540282755446358038) (lf 3162411) (lf 53330676293649)) (node (lf 11879702695) (lf 194620404039779) (lf 3449251) (lf 11879702695))) (node (node (lf 24740957921293) (lf 106115557187765) (lf 13577312605488510992464) (lf 1572928)) (node (lf 10805780631) (lf 14832771277) (lf 16980599003) (lf 10805780631)) (node (lf 125905692598437) (lf 136354475983000) (lf 3342663) (lf 125905692598437)) (node (lf 62125695639569) (lf 61029942616135) (lf 3506559) (lf 62125695639569))) (node (node (lf 7674638256168252850316) (lf 4362592315) (lf 811059) (lf 117661971955796)) (node (lf 981886983818403986) (lf 14966972615) (lf 210014909087806) (lf 981886983818403986)) (node (lf 1384489) (lf 53332555767837) (lf 3391835) (lf 1384489)) (node (lf 483379) (lf 1908841) (lf 1245208) (lf 483379)))) (node (node (node (lf 11074084997) (lf 1396149972701069334) (lf 1941613) (lf 92369580261406)) (node (lf 117110136316053) (lf 55531042086981) (lf 8389566549) (lf 117110136316053)) (node (lf 8191210140627843072142) (lf 12544308438262509879364) (lf 3350935) (lf 8191210140627843072142)) (node (lf 11879686309) (lf 6376054863) (lf 3375473) (lf 11879686309))) (node (node (lf 11208417415) (lf 16845889723) (lf 7584211023) (lf 123156577386536)) (node (lf 118207768879251) (lf 117661570228358) (lf 2039929) (lf 118207768879251)) (node (lf 106113677910169) (lf 16711868629) (lf 3391789) (lf 106113677910169)) (node (lf 11745419407) (lf 59930430971973) (lf 3219847) (lf 11745419407))) (node (node (lf 918828892453732493) (lf 139100906021045) (lf 141303419347121) (lf 125357211287616)) (node (lf 10805780617) (lf 15906480325) (lf 14020088513050675347548) (lf 10805780617)) (node (lf 99517413499013) (lf 14967087323) (lf 3293515) (lf 99517413499013)) (node (lf 106114751783057) (lf 13208364209916567371814) (lf 86871082516496) (lf 106114751783057))) (node (node (lf 14161240211) (lf 516127) (lf 2056437) (lf 131955623329876)) (node (lf 51131384569883) (lf 62128917192783) (lf 141304224751857) (lf 51131384569883)) (node (lf 128104447385737) (lf 68725718556701) (lf 3408225) (lf 128104447385737)) (node (lf 12550824083) (lf 66528037642343) (lf 125354526933016) (lf 12550824083)))) (node (node (node (lf 11074183301) (lf 991285) (lf 68727060930637) (lf 116558836432926)) (node (lf 7822122132367603810436) (lf 125908377182341) (lf 16980582645) (lf 7822122132367603810436)) (node (lf 53328528793629) (lf 12544308438262509764628) (lf 3547567) (lf 53328528793629)) (node (lf 15906218149) (lf 53332690051153) (lf 3482023) (lf 15906218149))) (node (node (lf 1122313) (lf 1548349) (lf 13503521126143398363182) (lf 105565196386356)) (node (lf 963857191877664914) (lf 1794255) (lf 17249018089) (lf 963857191877664914)) (node (lf 123705863938201) (lf 16711868569) (lf 3522871) (lf 123705863938201)) (node (lf 16040452239) (lf 107598678076773038304034852) (lf 3441021) (lf 16040452239))) (node (node (lf 87420906365063) (lf 106115557073053) (lf 9445818464106941382832) (lf 1736788)) (node (lf 50029859676187) (lf 15906480269) (lf 141304224653501) (lf 50029859676187)) (node (lf 1368103) (lf 14967070875) (lf 3424597) (lf 1368103)) (node (lf 106114751766673) (lf 127008828350631) (lf 123154966773776) (lf 106114751766673))) (node (node (lf 46732801122323) (lf 1581121) (lf 2056439) (lf 125358687682646)) (node (lf 85837127663781805736280076) (lf 1080987069898670284) (lf 141304224555201) (lf 85837127663781805736280076)) (node (lf 1044931881915957384) (lf 139103322218653) (lf 3514795) (lf 1044931881915957384)) (node (lf 4094074901) (lf 66527500738601) (lf 138548666662936) (lf 4094074901)))) (node (node (node (lf 1105927) (lf 335897) (lf 139104396091621) (lf 131951999451166)) (node (lf 47830836387863) (lf 56630687948871) (lf 16980549813) (lf 47830836387863)) (node (lf 53328528777241) (lf 9003002017000365523092) (lf 3522841) (lf 53328528777241)) (node (lf 1433647) (lf 1585320401457250336) (lf 3252619) (lf 1433647))) (node (node (lf 92918464454789) (lf 68723839311917) (lf 1974385) (lf 123157382692916)) (node (lf 1253401) (lf 7315529805) (lf 8389615707) (lf 1253401)) (node (lf 123708011454617) (lf 16711950489) (lf 3227973) (lf 123708011454617)) (node (lf 62125695688721) (lf 9003074085041039229092) (lf 3383707) (lf 62125695688721))) (node (node (lf 113810124955783) (lf 139100905971885) (lf 1007715) (lf 1884262)) (node (lf 102814874558611) (lf 7449747535) (lf 9445872513899808129212) (lf 102814874558611)) (node (lf 127005338443943) (lf 68725987057755) (lf 3408215) (lf 127005338443943)) (node (lf 132503030800529) (lf 8781695141208057757862) (lf 86871619387416) (lf 132503030800529))) (node (node (lf 46732801187861) (lf 141300197728433) (lf 2056371) (lf 131956428636256)) (node (lf 1302559) (lf 5704933395) (lf 141303419248833) (lf 1302559)) (node (lf 1532077) (lf 1826911) (lf 3457381) (lf 1532077)) (node (lf 1098981675319574692) (lf 136905372803303) (lf 1277980) (lf 1098981675319574692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0e14f83830649 0x7f60fe84750409 0x13a2048c0910292 0x1a46137868f897a) (w 0x15f2349c2fb064d 0x1a5e2c886958b6a 0x137e271846f09bd 0x1572271c2530401)) (q (w 0xe2c34846998b7e 0x1a762da85b28d37 0xe6c267869f8ade 0x1a8e21684e68d43) (w 0x1a96042808d0011 0x16c4353c5bf0b79 0xe4426984e90d53 0x11b410046ab897a))) (q (q (w 0x164634e85908d5b 0x13aa357c447099e 0x1362358c5190b7a 0x9cc0c144d988ee) (w 0xcf432b46b384e2 0x179c35bc6630d6b 0x1aee19f865a8d73 0x1afe2f386bd8cc6)) (q (w 0x1b062de85bf0b41 0x1b0e2ae85bf0aa5 0x186a362c5af0a91 0x15b2363c13f025e) (w 0x1b2e2de86c98b7e 0x166423546cd873e 0xcd432c45998a32 0x16d42aa46cf8cb6)))) (q (q (q (w 0x1572369c56f0da3 0x1b5619286c98d92 0x139236bc5770ae9 0x169c2ab46d9897a) (w 0x1b7623084e48db7 0x13a2103c20709d1 0x16fc2d846df84d2 0x1b8e0a281828dc3)) (q (w 0xa2a372c1d50305 0xb5c27046e783ba 0x1bae04786388dd3 0x16fc2c746ed8cae) (w 0x1912378c5810ddf 0x137a322c49b092e 0x52c0ff46f3883e 0x14ac2b5854e8deb))) (q (q (w 0x18e237bc17b0562 0x1bee33186f98936 0x22437ec1ed0401 0x1c0604480088dff) (w 0x7f2381c1dd0509 0x95426e4705828a 0xc5a384c49f0e0f 0x14b2188c31108ba)) (q (w 0x1372296c17b0a1e 0x60a385c261093e 0x63c0c1470d8992 0x1c4619b86588e1f) (w 0x165c2ac47138cc6 0x15661da83150afe 0x15fe2f983f50bdd 0x17da38ac2610401))))) (q (q (q (q (w 0x4fc31b471786ca 0x7740bc463f8c7e 0x4dc094861a8e33 0x1c6e2d385a4826f) (w 0x160238ec6d10b45 0x130c274471f8b7e 0x14ae295817a8e43 0x139c377c6ef0b79)) (q (w 0x1c960b081768e47 0x12c21bbc3770e15 0x5140bc47278e3a 0x96c145472983aa) (w 0xa9c32c472b826a 0x1cbe2d385b68e5b 0x134a380c0950e01 0x4841ce4731897a))) (q (q (w 0x1cce25e84d0873b 0xd560c083550995 0xa0a39ac42908a9 0x109a39bc1ad034e) (w 0xd5c1c94739859e 0x41e087810705ce 0x16221abc3850649 0x162621b82b10d8a)) (q (w 0x170c362c5a70ac1 0x142239ec3250e77 0x65c213473f8b3e 0x5e23a0c3bd0782) (w 0x1d0e2138193032e 0x60a3a2c4cb0909 0x152a127c24f04be 0x1cfe15880010e7e)))) (q (q (q (w 0x1d1e28885b309a5 0xe843a4c69f09a5 0x1d3637182028e97 0xd5a3a7c59f0a95) (w 0x1d462a985190aba 0x13a23a9c1eb0305 0x143c28647558d96 0x143e0f680708a1b)) (q (w 0xf040c9844f0e71 0x113e0a583bf02f2 0x15f418784650761 0x58a2aac5110aaa) (w 0x9dc281457d8066 0x1b5c1cc4739872a 0x110c27247578b8e 0x16c42e18399099e))) (q (q (w 0x158428c85130ada 0x158a3acc3250aba 0x21c37e45638aee 0x1d6e04880090dfb) (w 0xe6c26982790d1d 0x144c2b685b10b86 0xc942ae85610a32 0xd9424784bd05f6)) (q (w 0x1d7625e84ce84f3 0x12541b3807f0625 0x1d8625384b88ebf 0x126c25c476387aa) (w 0x1a7e34f83a08ecb 0xe6a36ac6d50735 0x145c28f47678e92 0xa2412b86b28a3f)))))) (q (q (q (q (q (w 0xe7a3b4c12b0516 0x85437d439f85e6 0xf5425384af0972 0x1dae36d85b68df7) (w 0x103c14684cf0622 0xa3624783bf0782 0xc4a3b6c4990779 0xa123a8c2fb0ea2)) (q (w 0x12e23b7c1ad034e 0x1bec2f347718932 0x115c16484288df7 0x104433042c988a6) (w 0xe2c30c47738cba 0x14b42c64775870a 0x1dde16084ce8b1b 0x14da117c22f0909))) (q (q (w 0x7b400445178a2e 0x1dee10080910ef3 0x179a3bec15f0305 0x1044319477f8436) (w 0x1e06313863109f6 0x19723c1c2150c71 0x1e0c2f347858522 0x1e1e16782988f07)) (q (w 0x113c1df83c10022 0x58a3c4c49b0296 0xad424284cb0302 0x2414c830703da) (w 0xcc3b683bf0036 0x2d4088476d8932 0x1d0427d869b0c26 0xd5426582b506b2)))) (q (q (q (w 0x58c0c081af035a 0x7b42428499099a 0xf040a98009060e 0x191a1aac499094e) (w 0x5f4213835989f6 0x16f41aa82cf02c6 0x1e2426785b10a32 0xf5c1ea8033081e)) (q (w 0xd9424784cd0616 0x1e0c3bf84bd0df6 0xefc0a5876c86ab 0xf54253878306aa) (w 0x1264266830b07ae 0x133c3b5831286ab 0xc4c23084ce8c27 0x1db624785530b62))) (q (q (w 0x123c23184690c25 0x16dc3b984ce88d3 0xac23c4c5570a26 0x87c314478b8a96) (w 0x1d6e129875a8f1b 0xa0c3c7c2470305 0x83c01b82650e52 0x142400080a1018a)) (q (w 0x152c0ed81310a16 0xe0417f82b10ba6 0xe6c18982ef05e6 0x15bc2ab86150742) (w 0x1444289869b0a3a 0x16cc2db85330b7a 0x1db423484cf0a32 0x19843b9811f051e))))) (q (q (q (q (w 0x55c3c285ff0cba 0x1d6c25e8365091e 0x126c1ca84cd0a06 0x11a43c4831688d3) (w 0x1e0c1ac878d02be 0xf5401984bd0efe 0x1bec1b2848f0bce 0x1d6c3c6431786aa)) (q (w 0xcc1ca85030bfe 0x7f21aac49b099a 0x9340c144698282 0x9763bd824d84ba) (w 0x1dfc3c1835906a9 0x179c18b80790df6 0x8040a48778862f 0x8a43a64355840a))) (q (q (w 0x165c2ca422988fe 0x1d8a284c57306b3 0x1e42ff450b892e 0x11600780448a23) (w 0x87c28ec21b0c4d 0x14ce28584f30bce 0x179c10d82150c6d 0x155e27784b88a97)) (q (w 0x15ce24b84f30971 0x7c22cac21b0c8d 0x15cc2ca406d80da 0x174a2d9c4a707aa) (w 0x16cc2f345bd85e6 0x1d3621183be8b67 0x141628385050001 0xc5e18b85b30cc9)))) (q (q (q (w 0xd5a283c73702c5 0xd9c1cd45b385f6 0x9e61c282788eb7 0xa0a12ec25d02c5) (w 0xe541a147638262 0x1b5218bc3170616 0x99c2c6476d870a 0x139427481a5086e)) (q (w 0x13cc10d864884cf 0x1de62f383170a16 0x152e28584f30a95 0x125c0af824f06a9) (w 0x59e0b385328ef7 0x1c040b3877b0a39 0x142c27987790a96 0x220b3c5e70066))) (q (q (w 0x120c0f6831f0022 0x5140c8820302f2 0x22285c70106aa 0x80c2428149060a) (w 0xdf428587530e02 0xabc15982b704ba 0x57c1aa8229065e 0x126c1eb83d5094e)) (q (w 0x1e02114c0330e02 0x170c24684d10dbe 0x146428986310b62 0xe142ae856102a6) (w 0xc141ab8009097a 0x126c14e848505f2 0x1c0424d82030996 0x43a12ec2370c6a))))))) (q (q (q (q (q (q (w 0x1b7c30786270502 0x158428985c30d36 0x2e425e83850656 0x18d414e825d03da) (w 0xabc17382eb056e 0xe6a05cc62d014a 0x157409285190ada 0x194195835b0ba2)) (q (w 0x6c0098385063e 0x120c0f680450012 0x29405c820103fa 0x15f40c081ad034e) (w 0x18b415782eb05c6 0xf5c253829d065e 0xcc380849b0bce 0x59c1ca82290df6))) (q (q (w 0x19614b83c0808b 0x123405cc26f0d55 0x87c022416786d6 0x54c39a40458bce) (w 0x7f40f680090a06 0x8a624d84b90402 0x195a12ec5150b71 0x99a022c317008a)) (q (w 0x1d9c2bb823f0b8e 0x1db41cd845d0aea 0x18e211fc385097a 0x1162f38215008a) (w 0x18a2037c06f0611 0x13cc32382678432 0xf5425384b90ef6 0xcc31c86a50c8a)))) (q (q (q (w 0x1ce217cc665008a 0xcdc0224317887e 0xbe610882f88657 0x12e4285c4f30c8d) (w 0x19941ea84a705f2 0xbe424b866485f3 0x144e20884ce85f3 0x1b4265806f0909)) (q (w 0x1b60838109045a 0x1b409782110c95 0xcdc15782b705d6 0x7cc26683950066) (w 0xcdc30c406f8616 0x129c1bf838500de 0xbe425a804507ae 0x145617382ae820f))) (q (q (w 0xcc19b861900de 0x10de2c6843680df 0x110c11c82df034a 0xe64272868f0316) (w 0x15b42e184cf09a6 0x15842df85a70b62 0x12f424885b30aba 0x41c037823986ca)) (q (w 0xf5c14e84a7078a 0x1be17c84b5008a 0x1b409782110c91 0xcdc15782b705d6) (w 0xe54019833d0c2e 0xcdc157406d83e6 0x129c03682e70066 0x12d4266804507ae))))) (q (q (q (q (w 0x112036c06f05f2 0x7c43a2406f867a 0x8cc1188484820f 0x434115822e83e3) (w 0x2b4184810703e2 0x7c61c28238820f 0xbac0f881070c31 0xcdc06382af056e)) (q (w 0x129c1e2806f0d6a 0x1141eb8033053a 0x12d40f982f9099a 0xcb428a406f80da) (w 0x1b6036806f0066 0x14dc10780a90e59 0x1a4413785c90a7a 0xcc0ab82af03ca))) (q (q (w 0xcdc036838b05f2 0x1184192406d808a 0xbe414e827880df 0x18f4022833d0c76) (w 0x1d62083c06d0656 0x13ec32184bd070a 0x123c17d81070c6e 0xa7431e863b06ca)) (q (w 0xcf4195806d05f2 0x141c323406d808a 0x16c4269823706aa 0x1db42ae81130b7e) (w 0xa7417d84bd06ae 0xd9424d80330d4a 0x9443c74107891e 0xabc083872c83cb)))) (q (q (q (w 0xcc195804500da 0x11419e865705f2 0x57c10c862a820f 0xbe426683168457) (w 0xdac091823f020e 0xf14115824d0c02 0xabc16c82f9053a 0xcac33381070066)) (q (w 0x8ae022806d067a 0x58c0a781a70451 0x7f410081ed0012 0x1c42114c49b06aa) (w 0x9dc114822b04f2 0xabc15982e3020e 0x129c195806d0d4a 0xf641ea8033053a))) (q (q (w 0xbe42668045072a 0x1b609087668067 0xf1438981f10c71 0x1122083c29d095e) (w 0x41a0f8c4e50dde 0x1ad425384b90936 0xbe41ea80450066 0x1163b584d28067)) (q (w 0x792083c7230891 0x8a61448287039e 0x136c23f818f03fd 0x114189418f8326) (w 0x16c034404586de 0x8be21684e48457 0x1bda118c36f0625 0x170a06ac0d501ae)))))) (q (q (q (q (q (w 0x13e425c40d78b4e 0x8e622f84ce8467 0x8fe34986c30625 0x92612482570305) (w 0xf3c26886e10b01 0x95e24683a50822 0x5fc0f5815503fd 0xb66174843c84f3)) (q (w 0xb8e21984350ded 0x160c22485a70b25 0x95a173c411079e 0xb9a12bc4bd085a) (w 0x1a42173c3a5085a 0x118c10742eb8722 0x165c2e1853509da 0xbe62c185850b4e))) (q (q (w 0x1afa184c6970891 0x10b41e64317872a 0xcb622f83cc8657 0x14f42338537041d) (w 0xbac17c85c9079e 0xbe613780a90722 0x1aca06bc0d70b05 0xd56143828b03b2)) (q (w 0x3521abc5970b09 0x1044268405380a6 0xf5604581fc81ab 0xa221ebc03107c9) (w 0x79435983d9834e 0x75c359446384a2 0x6e20ebc2870516 0x118c35981cf00b6)))) (q (q (q (w 0x118e0eb825103ca 0x1374233c47f0401 0xc3c18a835b00e6 0x134c39785a4862b) (w 0x124624384bd0962 0x1242276c6990b41 0x1b04258450786de 0x12c427683268a2b)) (q (w 0x37411a44ed85f6 0x147639d86928a33 0x7f2299c5150d1d 0xc4a006c00d001e) (w 0x197a007c4b10e3a 0x107c26d453587e6 0x152e0d4870e8a6f 0x2a41c8851d05d5))) (q (q (w 0x157601483e08a3b 0x80410281eb0a95 0x122c27642058516 0x8ae13f822a8ac3) (w 0x7fa276c39109d9 0x80a2bac4710902 0x22bbc4710902 0xdbc05c40018a1a)) (q (w 0x8dc13282868a1b 0xfe41fb86848afb 0xbe621682f88b03 0x18822c2c0a90c3d) (w 0x2fc18b458d8a3a 0x165e1d283ce8b27 0x122c17d87270461 0x1400180bc8b4b))))) (q (q (q (q (w 0x11a611b8468800b 0x137a2dfc73b064d 0x141c2ee45d1832e 0x17ca307c23704a6) (w 0x2da0e3c5cb038e 0xa2205bc0bb000e 0xc5a05dc1330d66 0x13aa30cc221043e)) (q (w 0x169c2c1462781ae 0x96412581828b07 0x14ce24385328c57 0x135211fc2fb047d) (w 0x149212ec55b04ba 0x9042ff45258a7a 0x1d3c29f455b8cca 0x198229fc2930562))) (q (q (w 0x2a4311462d87f2 0x9440ec828a8c47 0x95410282868c6b 0x4c0ca8154840b) (w 0x138e04584e2832b 0x1d3231bc47b0d59 0x1284032463b893a 0x8c6247823080cb)) (q (w 0x75a0c7c25f031d 0xfa417341d78262 0x95e1f4825684bf 0x184a173c48b09d9) (w 0x4c423144a1891e 0x113e24d844e88c7 0x5ea18ac49f0629 0x14a40bd44ed8a4e)))) (q (q (q (w 0x636297818c82f7 0xac2293c5490561 0x153c15845298a9a 0xac62a882b08a5f) (w 0xd322a4c5670699 0x15e41d3434d8ad2 0x15362cd846a874f 0x632235c59d08d5)) (q (w 0x16d42a4418d8b6a 0x15362da854c8a93 0x148a235c5a708d5 0x16b427645238a7a) (w 0x5ee2d7817a89db 0x1512293c5af0a4d 0x162c294453d8b3e 0x14be2b5852e8a53))) (q (q (w 0x63a298c53b0a61 0x1024227418f893e 0x35624680d4889f 0x40c06a80ef099d) (w 0x17242e085250d3a 0x12f41c8826f05d6 0x7b410140ef8822 0x1224335453b8296)) (q (w 0x52410145458916 0x15461fa865c8a9f 0x412077c48d01dd 0x41402a810300a6) (w 0x6a40d9806280a7 0x41600b81fe80ab 0x60c13cc27903d6 0xa2c143818f0352)))))))) (q (q (q (q (q (q (q (w 0x65407e4567840a 0x8e41d9456983fa 0x8e624686950d3a 0x15ae17f82fd0e7d) (w 0x7fc16981970849 0x11dc23d84db09ba 0x13740c9870c8af3 0x127c2b3419389be)) (q (w 0x65c0aa456784aa 0x11fc0ff8201002e 0x80200bc4df09ba 0xf3a13cc1eb04f2) (w 0x162e1d2842d02b2 0xac22cdc3810e41 0x111a177c2ef05e2 0x2d403844138826))) (q (q (w 0x1b2c1cd40b5860e 0xd741c0859b0b3b 0x166e26484dc86bb 0x167e137838b09d5) (w 0x352195c3a50655 0x14e412245a7897a 0x10441b28238848b 0xb4400a829a8a73)) (q (w 0x129404980fd063e 0x1234208875c8b5b 0x6840d184e68b5f 0x68e0d8824e8343) (w 0x106e20d828f0aa9 0xc4c188828f0ad5 0xb0e16183b08aab 0x5521d8c01b0011)))) (q (q (q (w 0xe2c1cd41558842 0x184e26284e68b6b 0x133a31ec4c909b5 0x1a3a1d7c30f075e) (w 0x108426d459d8b3a 0x1d9a322c183049e 0x1a161c58667897a 0x1a5e1c483810a5d)) (q (w 0x1a961c483810f15 0x792355c6b10ad9 0x118c11486ad836a 0xe6a0ebc13103ae) (w 0x7440c1446386ca 0x4e414541d983b2 0x1b0612981fc8d63 0x1b0e30a81d70ba5))) (q (q (w 0x185e30b81d70ba9 0x58a370c4bf099d 0x58e1f083db0362 0xe6c369c6d30625) (w 0x41608282008df7 0x1c061cd86cb09c9 0x16e0e9805b00cd 0x136c082815503fd)) (q (w 0xa8a033c47708f6 0x1ec18840238046 0x1c6c25841558522 0x1b5c2d541d38ae2) (w 0x47c1b586a08547 0x11b404587148d43 0x48c3ad470d88f6 0x1c7604582008e1f))))) (q (q (q (q (w 0x7c2390c54d0b81 0x3520f8c42d097a 0x3ba391c5c10d3a 0x12f408340ef8152) (w 0xbec00741078822 0x1c9e1c8823e801f 0x13dc102c49f0409 0x1576013855c8e5b)) (q (w 0x1b261cd86c9064d 0x18c631883f50c65 0x1a3c25e87470b81 0x1a9c10383268e5f) (w 0x7dc18942078d32 0x81c2d8855309a6 0xbec24a8365097a 0x81e05486c883ef))) (q (q (w 0xe8239ac42d09d5 0x1d6a284c44b0a12 0x2a434941d383a6 0x19e03385788e73) (w 0x80234fc69f09a9 0xcc1ee473b894a 0x101425c403387b6 0x1d541cd474589de)) (q (w 0xfec1d480328e8f 0x13643a2474d894e 0x111a26cc499083e 0x1bbe216822f0dde) (w 0xeca3a7c0d709cd 0xca23a9c3a507d2 0x8b42a54759814a 0x40a3adc28b050e)))) (q (q (q (w 0xe2c2e4852504de 0x7b41d841038d36 0xec618f81fd0402 0x1c1a2e4c3850e1d) (w 0x6dc087470789e6 0x1c3e08d839e836f 0x2a41c381170d91 0x1de60a581fc8ed7)) (q (w 0x1caa3bdc4a30a75 0x1d6c0fe478183ba 0xdde27883768eb7 0x1e0e096804301a1) (w 0x1b7a3c4c49b0401 0x1e3e1c286df897a 0xe7a3c8c03d02ed 0x1acc141439f824a))) (q (q (w 0x1e5612980fa8f27 0xc1c03847978276 0xc1e057808503da 0x1e660b981ad0511) (w 0x109a31ec41f0c79 0xea41e0419b8336 0x14de24e85368f37 0x109a195c3e90655)) (q (w 0x1b34275479d8332 0x4d404580fa8d9b 0x1d1624c87448f3f 0x14ee25180850a75) (w 0xffc2abc4970aad 0x8d607082348f43 0x7fa3d1c31d0781 0x1b923d2c14b03d6)))))) (q (q (q (q (q (w 0x7340bb46e58396 0x9b437b47a782be 0x12f438047a984d6 0x1dc04080008f57) (w 0xc14044850e80ef 0x42411680e68a1f 0x129404a854e8213 0x1c623980708a9f)) (q (w 0x136a239c6dd064d 0x18ea1bac375084a 0x4bc14346dd82a2 0x1ebe04681fc8f5b) (w 0x8ba313c627079d 0x13923d8c4bd070a 0x1e4a3d9c4bd070a 0x91c3d24793825e))) (q (q (w 0xba415747b58946 0x3423dcc3dd0f6f 0x16c406a47bb807a 0xe623dec4bd0b32) (w 0x6c14c47bf870a 0x35e06b822e8037 0xca0cdc2d70335 0x127431e4033894e)) (q (w 0x136627784d88c7b 0x1e9a383c49b0e0d 0x94c3cf47a78802 0x1e9625187a48f3f) (w 0x15e22c5c3f10b15 0x123c20d457988da 0x19e23680668837 0x7da00bc49f002d)))) (q (q (q (w 0x12941d841f7870a 0x1e660e587988763 0xf8a322c49f0c89 0x106a1efc3df08f2) (w 0x122c00743e386da 0x106e29a8628801f 0x1c5229ac4770971 0x102c2ab471588fe)) (q (w 0x1f0e16784de8f83 0xef41df82cd0035 0x2200dc41f09b2 0xa8c1d044d9807a) (w 0x4a407342a38962 0xc3a073c10f0222 0x1a74368836d0eee 0x141428d80828223))) (q (q (w 0x7416a804e8107 0xdac342404f8632 0x17fc32e8615091a 0xc7c14b83198cca) (w 0x44c09e812f009e 0x94411b8041094a 0x5240fe825304aa 0x13e2a78483011e)) (q (w 0x19e2282c6e50511 0x12f42488767070a 0x146e2ff848d06d6 0xdac09084910bb5) (w 0x199432e85ff0a36 0x1004228816500b6 0x5c40bc83e70a02 0x524001850504fe))))) (q (q (q (q (w 0x141298255046e 0x1b940d8817080b7 0x7ac02d416583ca 0x9442a780050d66) (w 0x43202dc14903fa 0xd3c1a981e5035e 0x5418f82d506fa 0x141413f817100b6)) (q (w 0x1acc0f58483094a 0x954129854f000a 0x160a481fd04a2 0xf0c00e84070335) (w 0x34200ec29700ca 0x7432d804f000a 0x15dc12a8331067a 0x1294020814903fa))) (q (q (w 0xdf418f4005811e 0x5d40ee840c803b 0xbc01883e502e2 0x11ec0f681650012) (w 0x91c25282030aee 0x16e14d831e809f 0x129426582b506a2 0x12120b2c24704aa)) (q (w 0x12942008165095a 0x66e299866482cb 0x1a1c33c811701dd 0x1884345868d0c16) (w 0xa2413287750336 0xf9c0b681650a02 0x5960fc825304aa 0x19e20b6c2470dc9)))) (q (q (q (w 0x1a34305868702ce 0x9943ba819b0c42 0xeac0f283d30372 0x5b43c883e702ca) (w 0xcc4058802f0056 0x31c1298255046e 0x1419e80c9009e 0x1544330404f811e)) (q (w 0x185408b831882cb 0x94c12a82370bfe 0x13c00480ad02cf 0x2c40b3404f800a) (w 0x1402783050012 0xbc3728170809f 0x13c29d814b0012 0xbe12380050192))) (q (q (w 0x9f40b8815d03c9 0x13e004803d01a2 0x14047853b0296 0x7b402740c9805e) (w 0x1404784a50406 0x95411b8318809f 0x4bc08980c904a6 0x59e047802f01a2)) (q (w 0x39415a835300b5 0x16e25283050a1e 0x140200ec29b0039 0xe4c0db40e584aa) (w 0xb1c072816d88aa 0x396159828905a6 0xb3c162816d0a01 0x7415980e5063e))))))) (q (q (q (q (q (q (w 0x16c07186b30512 0xf400483050a1e 0x1b940b380cf02de 0xbc064804f03ca) (w 0x94412a824704a6 0xcc4002808f094a 0x1e44004402f867a 0x23c252820103da)) (q (w 0x574004404f8396 0x1294047820103da 0x19dc103861c80b7 0x1c6c258845d0912) (w 0x1adc064c39b0ae2 0xf5a0b3c77501cb 0x34414180bd036a 0xb3c2708500817b))) (q (q (w 0x59c1ad831f0536 0x10343c980bd0226 0x16c02783e702de 0xcc4002830b0396) (w 0x11fc23d8779067a 0x8040f684830902 0xbc0fe8145094a 0x8040f58183011e)) (q (w 0x23c01781fd028a 0x1b94145405b894a 0x182c1b5868c817b 0x3941ad87090336) (w 0x994027877507ce 0x1b940c182850ede 0x2f40898135025e 0x11fc3bc80050616)))) (q (q (q (w 0x7f40a2820103d6 0xcf4252808f005e 0x66a027c05b0662 0xf9c35b828304ca) (w 0xc2c39b80090f22 0x1294047820103da 0xcc43ba84f503ba 0x19941b585fe80b7)) (q (w 0x1e441f386b70192 0x44c09a800902ba 0xc2c27a877500b6 0xcc40f68779000a) (w 0x1e4c10081eb0306 0x7f40a2804f03ba 0x16e01784a5011e 0xab415982b70039))) (q (q (w 0x59a00ec009006a 0xf9c00e870906b6 0x33c0d981770f4e 0x1dbc0898135018e) (w 0x1e4c02d86e7050a 0x51402781dd0306 0x11fc24181ed03d6 0xbc3bc820103fa)) (q (w 0x1404784a50616 0x22002c65b0662 0x17e200ec0b1015a 0x1732017c5cf0242) (w 0xbe01781170236 0x20a027c2f30cc1 0x16e05280a70156 0xecc16084150ded))))) (q (q (q (q (w 0x151c15240ad876a 0xe341c786f6818f 0x39620586608193 0xe9421683e90c4d) (w 0x8416d873e8237 0xe64005828f00d6 0xc4c18783250d26 0x171c36886c50dae)) (q (w 0x124c17d85c10b86 0xb343e14167870a 0x137c263837a82db 0x1df41ef419b89b6) (w 0x139416e8446835f 0xd642d086a7085e 0xaac1f041b78b52 0xaba0dcc4ab02c2))) (q (q (w 0x14f415241f98052 0x12f435142078f16 0x41a14bc6a704fb 0x40634107885a) (w 0xa960538326818f 0x1c018802d01cd 0xc630c8628805b 0x39e0c4818b0765)) (q (w 0x7fa083c3e9020d 0xb8a155c46d08f6 0x1c8c27342ad86be 0x8ba157c42d097a) (w 0x10cc27242c18e7a 0x28c00042c58712 0x12f4117409b8136 0x44617d81108147)))) (q (q (q (w 0x26c00082a10651 0xa3c161830e8137 0x4ac09d861a8587 0xb6e13484e6859b) (w 0x15a20b4c1690b2d 0xa2a182c08b04a6 0xc1218cc25509ee 0x4fc18c4305826a)) (q (w 0xb8426182b08653 0x13a2198c4eb09d2 0x31a1a7c4c5044a 0x79c2cc43518016) (w 0xdf636380d086f7 0x177a1bdc4c106f5 0xeae36385ed0266 0x13521dac4a309c5))) (q (q (w 0x91211cc23908d2 0x1a7411c424589da 0x94c09d86e68473 0x12c411c85a287a7) (w 0x18d405d42398822 0x17e21ebc4ff03ba 0xb3616686030266 0x10560a5879903c9)) (q (w 0x10ce35986e50505 0xdd2228c1eb0dc9 0x1b940c987b50992 0xc6437381cb031e) (w 0x43a18cc49f04aa 0x17e058805f0212 0x1092084c3fd0f35 0x3f427080490096)))))) (q (q (q (q (q (w 0x12e20883b68093 0x426251814b0211 0x7f423f814b0091 0x12624f82610402) (w 0x12bc190830b0681 0xd21dbc39506eb 0x152202ec15d00ba 0x8843144469897e)) (q (w 0x13423f86e8890b 0x3f41008049028a 0x126048849f03fa 0xc8418583950689) (w 0xc340254345895e 0x7f42f781410a26 0x183c039848b0ef2 0x177c1d583d70be6))) (q (q (w 0x1a7434a84bd0bda 0x12e24584b10b46 0xe441a284850446 0x12ae11185e4861b) (w 0xac085430d861a 0x7e40b8402b821a 0x10ac0b083e50552 0x37606e84328217)) (q (w 0x94c3cb81fd028a 0x374359802a821b 0x139c08585f08057 0x1ea42ba82ab04fa) (w 0xac0c2814503aa 0x24408680870012 0x17741eb82530be6 0xb3411185ed0bbe)))) (q (q (q (w 0xdfc1a284850642 0x4441c7838d0722 0x16942d086a7097a 0xbec186831306b6) (w 0x122c25885a30da2 0x37407d402b8956 0x42e11185e281f7 0x76c026402b8056)) (q (w 0x3ec07c828305aa 0xeaa06ec0dd0d66 0x13dc18c40fb8446 0x6162f685f7021b) (w 0xe4401580fb0446 0x42c2558485068a 0x88c39c804a8057 0x122c25885a10d32))) (q (q (w 0x3ee05482e68097 0x61611181850756 0x121401583450096 0x16641e582068097) (w 0x139401082e10416 0xd8434c86a7064a 0x3c2b085a106da 0xbec25e85330962)) (q (w 0x119c384400f8916 0x612103c49f04aa 0xd14242804b001e 0xae08584ab0056) (w 0x1e4c0b5801d06f9 0x12e0fe8149028a 0x1852085c4ff07a5 0xe9c1bd404b8096))))) (q (q (q (q (w 0x10643d480c904fa 0x180c1eb86090822 0x141c268819f0bf2 0x12c11b825303ca) (w 0x1a9c34e86c705f6 0x168c088852f0b42 0xe3424584bd0962 0x12e1c28391071e)) (q (w 0xd04064c10d0cc9 0x44625783210616 0x12c1c283910d8e 0x82e12a8664830b) (w 0x17fa0c2c0730309 0x6142d2804b0116 0xe4436380c88097 0x12141ba804b070a))) (q (q (w 0x2c4068404b8056 0x12c32340c9807a 0x754359404b8c72 0x2ea0c2c7ad0516) (w 0x61412c824b0dca 0x3ec363427d89ee 0xa0a07dc02b076e 0x17fa0b5c1fd02d6)) (q (w 0x5ac11b82530a0e 0x1584132809901a2 0xac02580fb0a66 0x1acc0b542a9890a) (w 0x51404c862301a2 0xdd4086856103fa 0x12c07d82a90416 0x442015c4850056)))) (q (q (q (w 0x3ec0158073001e 0x18e4323804b090a 0xae0208008801f 0xb0a025c0c90011) (w 0x3ee34a86d1074a 0x1122007c21d001d 0x13d43c041118862 0x191c33286610bfe)) (q (w 0x3e10b800e8417 0xaa620187b907c1 0x912173c2d907b9 0xc660d2830d8316) (w 0x1b6426984cf044a 0xc9625e83650d1e 0x1b4a036c23700d9 0xd1617d85c906ce))) (q (q (w 0x11625e82410089 0x18ea1b6c4030ec1 0x164406a4147828e 0xdee007866286eb) (w 0x134c36f80f10649 0x157c2b1869d0b8e 0xd9411f86930d92 0xc9625e82fb070a)) (q (w 0x94c048870501b9 0xdf621d83dc81bb 0x1b220e6c1cd02f1 0x80208ec387023a) (w 0x7b404380db00e2 0x21e054811c80e3 0xcc206dc3950681 0x59c3b6856f01f6))))))))) (q (q (q (q (q (q (q (q (w 0x9a42e4835d070a 0x3ee091836705f6 0x1b4434a82c30661 0x1f42b7845f0002) (w 0xe140b3876d09d2 0x9a41a285c906ba 0x476091836705f6 0xd6c39342c38156)) (q (w 0xdfe04580dc8663 0xf52196c42d0659 0x18ec0c1438f84c2 0xede09f810c874f) (w 0x93c3d28575074d 0x69e0ba8179034e 0x1eb2015c1ed0055 0xcfc1bd43a78d66))) (q (q (w 0x73620581cc8797 0xe1426986a90dbd 0x94c32d864706ca 0x12f404581fd046e) (w 0x174c093876687a7 0x191c0388783046e 0x3241bf80990012 0x4a41b28385064a)) (q (w 0xf4c0a486150cb6 0x22c1e584bd0a3a 0x32401580d080e3 0xf438c402b8406) (w 0x24208877301ca 0x1cc042808d0942 0xeb424d82fb0056 0x5aa072c12f097a)))) (q (q (q (w 0x1e0c06885d300da 0x13ec3b9406d825e 0x1cc0fd84a1030a 0x3940a286b300da) (w 0x2ac08e8647025e 0xe141928099014e 0x17fc32d861506ce 0xdec17d84bd0a3a)) (q (w 0x1b61e58071075a 0x1c72038c04109b1 0x29e126818303d6 0x12e2036c06d0cc9) (w 0x2423d8041089e 0x14ec06485770406 0x4dc30d84090296 0x396045849b0cf6))) (q (q (w 0x2640a581290055 0x394192865d0c2a 0xcfc045849b0a3a 0x109a015c06d06f6) (w 0xb3c25c826309f6 0xefc23d81eb0332 0x1de42bb82030782 0x3960a584090936)) (q (w 0x197208ec2970b61 0x1e1c1df40e581ca 0x1b1c13f8414824f 0xa3432681790aea) (w 0x241b78045007a 0x191a09bc4bd0c06 0x11401e805d03ca 0x185404c829d0aea))))) (q (q (q (q (w 0x1d4414685ff0012 0x147409b8365064a 0x197420482fb097a 0x1cc042808d067e) (w 0x1b4015849b01ca 0x52c32e402b86f6 0xae332806d0056 0xae015848f0cc9)) (q (w 0x9a41ae81670e69 0x198432f83670246 0x196c1c285ff0c8e 0xe3c2058403008b) (w 0x17619f81fd04aa 0x57c0ba803d0551 0xcfc02e8557008a 0x80c127825508f6))) (q (q (w 0x126c19081fd0aee 0x7ac05e405d871e 0x95427981ff0196 0x584004406d8936) (w 0x100c0668175017b 0xe3c3e0806d008a 0x93a036c08d010a 0x95402280cd039a)) (q (w 0xe3c03684a70556 0x17632e805d067e 0xf7415481ab0f21 0x29c38e815f0902) (w 0xe0c056406d84c2 0x1a5436284c50986 0x78c2e085c30a9a 0x29c38e84eb033e)))) (q (q (q (w 0xe14216826904c2 0x5140a082fb008a 0x126c32383a50926 0x198419f865b00ba) (w 0x1852022c65f0f82 0x4d409785ff0ed6 0x13cc103820506b6 0xcfc17d865b008a)) (q (w 0x1b2022c37b0056 0x1b620181450936 0xe1436480750585 0x191c1b38123068a) (w 0x13cc03685ff0cb6 0xcfc02284030972 0x17424d82fb0642 0x116249837b0056))) (q (q (w 0x1f403a82a10001 0x48c1a280fb0daa 0x17fc35d838506ce 0x954130865f0c8e) (w 0xbec02284a70c6e 0x6249837b0056 0x191c30a84f3074d 0x196c1b383450ed6)) (q (w 0xcfc24982fb0bfe 0x4039808b03f6 0xdec015805d028a 0x135c1df40018cba) (w 0x69a022c1fd0aee 0x1c6038805d8296 0x420480a78a76 0x17c2000c02b06f6)))))) (q (q (q (q (q (w 0x1992015c6510436 0xac1d286610f7a 0x7f4101823703c6 0x2b62ca85e68057) (w 0x147430a40e589fa 0x1b9405d866501f7 0x80c0f5802b04a2 0xae24982fb03fa)) (q (w 0x94c3b4845103fd 0x128430a836f0bfe 0x19943b984bd0a3a 0x102c0158073015a) (w 0x126c17d80e50eca 0xae32e800106f6 0x1d8427e80010159 0xdec015849b0806))) (q (q (w 0x4de20582328057 0x17fc1b7825d0461 0xc920b3c23704a6 0x179c332865b014a) (w 0xc2c015834282d7 0x2ea015c0010642 0x86c32381dd04a2 0x179c332851d0c2a)) (q (w 0x2b20bac2ab09f2 0x5d4332877302ce 0xaac00082fb0926 0xac23d820300e6) (w 0x124c0b5837b0936 0x442015c0010cba 0x82427340ad8342 0x1c7c3538599079e)))) (q (q (q (w 0xe9421687530af6 0x1d8427e85948223 0x12f4088865f0806 0x19843b9849305f6) (w 0xdec24d85e70cca 0x59e01581410002 0xdec24d81370cba 0x17fc129859482d7)) (q (w 0x5d603980790c6e 0x8c4323810b0bfd 0x7a42cc85530436 0xa7c1c682b10136) (w 0x29417d87590d26 0xb6c323409b897a 0xd8420e810b05c6 0xc4c1d981e70bfe))) (q (q (w 0x1a542a685c70462 0x26c2af85630da2 0x5d42ac828f0522 0x199432f84bd074a) (w 0xbec24981670bce 0x129c01581410002 0xd0c32e837b02d6 0xae000830b0642)) (q (w 0x1e42ff871506ed 0x1c1a04dc49b00e6 0x86c323810d0746 0x442085c7c108ee) (w 0x137c0ff840f0282 0x126c383847f0976 0xe4411f835b04aa 0x191c08681330c2a))))) (q (q (q (q (w 0x29424982fb0436 0x126c278836d0cbe 0xd0c08586610136 0xdec190830b0bce) (w 0xae32e802b0002 0x6641678137084d 0x7f41e083bf08f6 0x102424d85770406)) (q (w 0x643c3410b8296 0x1d9200cc3c1077e 0x42c00c847901ca 0xc2c0a584090936) (w 0x11ec00c820281cb 0x13c4072410b88f2 0x52c08587650686 0xc84185802b0812))) (q (q (w 0x6000837b0936 0x184a015c57b0ea5 0x39626281e70e42 0x93c0d181ab02e5) (w 0xce2bb81fd0066 0x8040fe81eb0dc5 0x13cc29a8706821b 0x431c41118936)) (q (w 0x4de14c87408003 0x1d9204fc09f0e4d 0x59e204814b0216 0x1c629d840700e1) (w 0x5ae3bc85750031 0x18da0b3c49b02cd 0x191c12a86e70196 0x1df41be41758f82)))) (q (q (q (w 0x108c35941a18306 0x20d1c4db050e 0x11e41e041a78422 0x1d3c2cb41ab88da) (w 0x79e0fb8000839b 0x12f43d984430941 0x15bc1cc836505f6 0xc4c2a986d10d4e)) (q (w 0x1cd20f4c36505f6 0xe140f441fb84de 0x49417983a083d3 0x1cc4354878e824b) (w 0x8ce10886528463 0x9361b684990cb9 0x79c12ec00f0d7d 0x79e3328001042a))) (q (q (w 0x79c00084f70465 0xc2c06d800f0d02 0xbcc22540db8642 0x9f41c886208467) (w 0x69c2fa8653027e 0xe1400781e70d02 0x1a2c387862084c7 0x76c0ee81850bb6)) (q (w 0x182c09a872b04b6 0x1a64368856d0ebe 0x194c17d86930abe 0x36c0f38001034e) (w 0x974131800f0bea 0x92c359850484b7 0x966097818504b2 0x69c32980a90c42))))))) (q (q (q (q (q (q (w 0x17d406d81e704b6 0x36e0008215001e 0x13cc00082110c8d 0x82a06dc0db03ce) (w 0x1b442e3875f03f6 0xe1c193855f0ac6 0x191c12c86150152 0x167a0f3c4cd05f6)) (q (w 0x7ee1c280a90b7e 0x179a12dc6b3050d 0xdb4000865f03ce 0x1afa12ec49701b6) (w 0x85412e8263895e 0x84c314425d8002 0x6a40c9421384ba 0x197c0ac820e84fb))) (q (q (w 0x10942b283ff0a2e 0xee416981970d26 0x185426d826f0152 0x1e2409781e308fe) (w 0x81410381fd070a 0x18e435e862904aa 0x65e24b84af0972 0x18e20f1c7890c71)) (q (w 0x7ec30a420f84aa 0x197c359842d03f7 0x1d141fd818f0cc2 0x9542b382870516) (w 0x65c31c86bd0196 0x125c25782fb0972 0x19e0338638832f 0x1af406581a303f5)))) (q (q (q (w 0x14dc32f8661085a 0x125c25782fb00ce 0x11ec0f184a708ee 0x9742f3820f032e) (w 0x58a033c6470426 0x142c03341978f6e 0x19c12e878c80cf 0x68e099825a80cf)) (q (w 0x191c03383e70ae5 0xc84185834283f7 0xfb43144213872a 0x976253865e84b7) (w 0x136c14284210d65 0xc2c0f38342851b 0xfb431483950642 0x7ec279806704ba))) (q (q (w 0x9540ba8578851f 0x18a414783430c72 0xc2c1ca825d07da 0x13cc0fd80670642) (w 0x5d625786bf075a 0x198432e84970035 0x6e1f3847907e2 0x19740b381e70c71)) (q (w 0x97400d86290426 0x13cc0fd80670616 0x6e25786bf02ea 0xd0a0bac25d03f5) (w 0x4442bc86e70746 0x85431c81e784aa 0xc2c1d6817504b6 0x7ec03383e70642))))) (q (q (q (q (w 0x5d600d80bf09e6 0x1902109c2150035 0x1bd20f3c4f303ce 0x18a40f3863904aa) (w 0xf9c24b83210616 0x84c05f847b00ce 0x7ec00d8175043e 0x22c102401b8c8e)) (q (w 0x6c3314067826a 0x1daa0bac00f0037 0x5b414c41e786ce 0x85c00d416d82a6) (w 0x84e2c0863083f7 0x182212dc62d0c51 0x19ea12ec5fb07f2 0x1892147c67f07ea))) (q (q (w 0xd4214bc64107ee 0x1a9c275831505c2 0x15b4010806b0da2 0xe6c3b686fb0ade) (w 0x122c17d83850d92 0xa7c09f865a853f 0x7641ad828504ca 0x159c13c80170226)) (q (w 0x18e2154c297093e 0x107c1df83bd02da 0x179c154849d0752 0x6c0ba83e70616) (w 0xfe42f9416d83f6 0xfe431242a98bc2 0x161411f42c38c86 0x81414380730d66)))) (q (q (q (w 0x1b2216dc3a90dba 0xb6c089812f0b0a 0x18a216dc38505f6 0xd9c16d82e187f2) (w 0x974109848b07ce 0xcc40c9425d80ce 0x6a430f80730b0a 0xca40d1872d050e)) (q (w 0x1b7424e867f027e 0x122c12e82e10752 0xaa4161821307ce 0x7ec00d817502da) (w 0x76421d845282db 0xa5c161862b083e 0xf9c0b6824b04aa 0x5b60fd801b02ea))) (q (q (w 0x18442fe81e70c7d 0x178c12c872b0516 0x81a0c9c1dd05f6 0x44c14f835b0196) (w 0x9942f383290cb6 0x6c0c986e7050a 0x64e0b681dd03f6 0x51c372877d02e5)) (q (w 0x51e1d487b50296 0xbec30f81e70c11 0x18740f386048347 0xa3c17d81a307ea) (w 0x15fc1db825900ce 0x64c1f38639028e 0x5d40b681fb0036 0x19e32f81fb041e)))))) (q (q (q (q (q (w 0xfe427a82210c65 0x19c00d81750c52 0x64e10b863882db 0x6c0c9814702c9) (w 0xf9c0b6806709ea 0x1162033c65f02ea 0x107c379819b058e 0x79c33d4147893a)) (q (w 0x4fc30a81470c0a 0xc2c0ee872b0516 0x96400783e705f6 0x51e2f386290cc2) (w 0xfac0a384f50cc1 0x6c00783f307de 0x7ec31c406780ce 0xf82033c06704aa))) (q (q (w 0x88c00d414785ce 0x18f40ec401b80ce 0x5ae0a5816a80cf 0x86400dc01b0c8d) (w 0xc243a9416d8c52 0x66e22d870082eb 0x144a0d1c4870eb9 0x1c02f41e7891a)) (q (w 0x17e0978184800f 0x5aa085c46d0215 0x984024416b8946 0x39613580e48093) (w 0x15520bac3e902e9 0x45402941858926 0x7ee244823880a7 0xec400182cf0535)))) (q (q (q (w 0x1384241831f0776 0x127c1bc820108fe 0x84e130809303fa 0x372003c2b7000d) (w 0x100c01940dd8256 0x7ee1fa81fa8067 0x17fa11cc4a70f41 0x9661ad83670e16)) (q (w 0x19742ff84930689 0x69e1f381a684bb 0x6a14bc21b0035 0x198214dc6390422) (w 0x1b43e0865f07d2 0x97432e838f0e1a 0x29c0f980010642 0x1afc00d81a70bce))) (q (q (w 0x29e0b6829b052e 0x11406684f10685 0x125c02e814b02ce 0x10bc21680c6808b) (w 0x29e053866280bb 0x179a029c26500a5 0x1fc31c40c78a22 0x174275407f8bfe)) (q (w 0x1b243b686a70156 0x172409183670ada 0x3363bf801a8157 0x1db435383c709d5) (w 0x17fc2e481230ada 0x197c23b870d04b2 0xbec27782390aae 0x2aa11cc3850036))))) (q (q (q (q (w 0x1b42ff807d00ea 0xfa432f84a70066 0x197413482390cc2 0x196c0228001070a) (w 0xbec1858321034e 0x29c039816d03e6 0x6066801b0536 0x29c04d833f0bcd)) (q (w 0x633180010536 0x6e000821d0035 0x127c127859b0305 0x19741f5865e8067) (w 0x1e9c0fc81ae808b 0x1822036c1810876 0x197a03ac60507ea 0xa2a03ec66107de))) (q (q (w 0x60a04dc28704fa 0x13cc1b640a78352 0xc04261834c8157 0xc0c15240cd871a) (w 0x69e0a281fe82db 0x1c0c14686b308fe 0x197a0d4c25503ba 0x5da0d7c66107e2)) (q (w 0x88431741df83be 0xe6c132875483e7 0xe406841f9850a 0x1600286388473) (w 0x12141ca82598c8e 0x6a212ec21d042e 0x9742f341a989ea 0xc8c1e6425d8446)))) (q (q (q (w 0x85c12c427d88ca 0x19441f5864e84b3 0x96612c85e6851b 0x964018825d03e5) (w 0x87411185e70676 0x96610e85e483e7 0xca12ec1db0ec5 0x198a019c24f0ba2)) (q (w 0x56c0e6424f83e6 0x91c0ec415b84da 0x18d41aa80bb039b 0x42c6868c84db) (w 0xa5e0d683d88003 0x1a542c181690765 0x10b40f885c10b86 0x104424683a50146))) (q (q (w 0xa6e25886b882d3 0x92e264824b0469 0x1960a9857700c9 0xf0214fc2f10825) (w 0x443a142a587f6 0xaa60f2810c8023 0x5a215bc4050ee1 0x145436c416987da)) (q (w 0x72629881c88587 0xf32163c26b0c25 0x1b82011c3cf0046 0xdd422442db86be) (w 0x10441f4842d097a 0xf6c0d8843c85c3 0x152c14541b187c2 0x2b437b42e7850e)))))))) (q (q (q (q (q (q (q (w 0xdc41b1823b0486 0x12f40d181b701aa 0x1a9c2d1869d0822 0x2b62d483590b42) (w 0x3a2047c08f0e75 0xea415240d586a6 0x10540b541b78932 0xc061c28666854b)) (q (w 0x41e170857d020d 0x8dc132811d09a1 0x41c0dd828b0512 0x41e25e848d0822) (w 0x12f434886a903cd 0x60a0ddc38b023b 0x130c11742e1836a 0x150c29e85270d4a))) (q (q (w 0x115c0cc82e08607 0x420ccc22708b2 0x5341df83c1059e 0x30e06186c88023) (w 0x123c1b287490731 0xb3e1818022829b 0x19a170c71f0d4e 0xe72033c1d10c56)) (q (w 0x13d4033430385e6 0x133c18c86d880cf 0x1684112869d0d4e 0x12c429984910b46) (w 0xe4408e4309897a 0xc563788446823b 0x1cca05ac0e10169 0x6d421e40e1890e)))) (q (q (q (w 0x5416882988633 0x17fc04585e6802b 0x64405342998c72 0x83423540a7844e) (w 0x64614d82fb0d26 0xfac1e485b30d71 0xe1424684bd0322 0xe942e186c50e36)) (q (w 0xa4407880828323 0xc3c269806b03ea 0xd94150831308d6 0xf4417d84630d26) (w 0x1a74368848d0536 0x160c362871b0b82 0xe942e386d70b86 0xbec1b283ae80d7))) (q (q (w 0x64403583eb0d72 0x1b441c2848d097a 0x77a035c5c10d3a 0x123416d40838086) (w 0x5600a83c281e3 0x6462f4801b0bd5 0x19e20efc25b0cc5 0x11a20fac6710036)) (q (w 0xc32106c2fd06c2 0xad41c94225844a 0x2c411c42278566 0x2ae24b80aa8473) (w 0x2d212dc4a50dfd 0x9440d340b583de 0x32609780c8834f 0x92a032c09500c9))))) (q (q (q (q (w 0x102c041424b84e2 0x29e05381988107 0x1b20ccc4ff04d9 0xfd4056406d82fa) (w 0x9b611185e6815b 0x64a148c21d0c8d 0x29c17a806d03ca 0x13fc0ee82890516)) (q (w 0xf9c09f804502ca 0x57c03e406d8062 0x1b940f284ff02e6 0x52c3da816b054a) (w 0xc41f3813f0326 0xc84136829100da 0x49a036c00f0616 0xea425181090296))) (q (q (w 0x49e27d87648213 0x9bc36641938816 0x1b14193429b8716 0x8bc38085c30182) (w 0x16a060c385085a 0x1b44187800b0422 0x118c37d86c90ade 0x192a02dc36505f6)) (q (w 0x846329864900da 0x10da152c4ff0dcd 0xb8c0d2844305be 0x69629986d90732) (w 0x5ca168c1210ba5 0xb6e0a587b50dca 0xb7e0bb87290ef9 0x4da171c3210681)))) (q (q (q (w 0x6c40b182b30006 0x89c08741638752 0x4b60968238821f 0x3820d8c1e70525) (w 0x1a7434a841d01ce 0x1244076830881c3 0x1c6c1af80cd0736 0x3361c285ab0dae)) (q (w 0x3b620880f105dd 0x134a078c2d501f1 0x12f424381a3044a 0xe6415f84ce844b) (w 0x8ac0f2423986d2 0xbdc17280068457 0xe403480630596 0x2143c4400780ae))) (q (q (w 0xb2c028405783da 0x5f40e7805500d2 0x954279828680a3 0xa1c0e6828880ab) (w 0x9e40ec406389f6 0x77412a849f00ce 0x5e379801680cf 0x1a608b826f0e8d)) (q (w 0x18e20bec1e50c71 0x11c0c641cd8f6a 0x107407381430382 0x5440fe40e78d2a) (w 0x50e13986b303ca 0x12942ba87a303f9 0x81418d809a831b 0x19ca0e0c255094a)))))) (q (q (q (q (q (w 0xcb411741cf86ce 0x744124807e840b 0x4bc1aa828900c6 0x171c34d407f89f6) (w 0xe1c05483270ac6 0x1b44189807f0c2a 0x6c332848f06ca 0x1c4c35a866105f6)) (q (w 0x19920e8c4af0d7a 0x18e40fbc01b03ee 0x12bc38986b50d7a 0xf8c07380528493) (w 0x15942af852503a2 0x17fc1c380a9064e 0x4bc09a85d30c2a 0x123c17d86bd027a))) (q (q (w 0x1c4c35a801b0cca 0xf9c0c98629095e 0x1d941ff865f074a 0x13ec15b865d0492) (w 0x1ac34740538cc2 0x14c0318265070a 0x9243b283ff0cbe 0x1af405f82b70cba)) (q (w 0x12bc389801b0cca 0x14e33084fb0d6a 0x1b6c053807f0625 0x134c0a685b705da) (w 0x18540978355046e 0x12cc1c284bd0a3a 0x198427d82fb00a6 0x6c3328365091e)))) (q (q (q (w 0x1ad425786bd0e26 0x1fe0c9878c80a7 0x29e2f383430952 0x59c15286ad0591) (w 0x6c3c681dd0816 0x195c05383330cb2 0x179c03184fb0c6a 0x17fc049879481cf)) (q (w 0x1d1c069835b06d6 0x199408c84bd0206 0xcbc0e0865b0eea 0x27413280e70672) (w 0x18d403186b30c2a 0xa2a031c5e709f6 0x8fa04ec25500ce 0x18c33040c38186))) (q (q (w 0x612031c0530c72 0x18a073c36502aa 0x18e02985e7042a 0x14c081c2150bcd) (w 0x1b242308746829b 0x102c0884155870a 0x9940aa835b002e 0x13ec12a8067050a)) (q (w 0x24c31b807e802f 0x1c0c314406784a6 0x9943b3821f046e 0xdac364874708ba) (w 0x199425e80670bfe 0x13ec08980a5002e 0x5e19c865b070a 0x31c30a836f013d))))) (q (q (q (q (w 0x123c09d81330bfe 0x195c1a1801b0cca 0x18e419085e7002e 0x5e0298063029a) (w 0x1964199832f014d 0x14c0a68639002e 0x10a2033c661002f 0x404106407f85a6)) (q (w 0xd3c1cd8239034a 0x1a9c25e838b0a66 0x62c2d586d70b42 0x12c42d1869d0346) (w 0x18e204fc3650916 0x8e40d240a78c8a 0x1a7435386d70346 0x168c2d085ab019a))) (q (q (w 0x124425882430476 0x3361b584bd090e 0x1802080c14f0f5d 0xab2088c36506d6) (w 0x13cc3b2414d86d2 0x4261fd8108829f 0xe6a0b3c01b0ce9 0x1a1433241858d56)) (q (w 0x1720c5c23704aa 0x16cc3d986930042 0x123c0f44021870a 0x123c246866a80bb) (w 0x10e415383de8327 0x129c1ff81268347 0x57c0e58172824f 0x18e404986c082bf)))) (q (q (q (w 0xa543ce818c834b 0x126c1d483bf036e 0xea40088108836f 0x82008c4b50806) (w 0x1b6c0b6830f0016 0x16c42db86990d4e 0x8625786b88017 0xbec1b2848f0015)) (q (w 0x1eca005c38500ba 0x111422087bf0d96 0x79c267824d01b6 0xd9424784bd0016) (w 0x2ac33287110042 0x2ae13180670bce 0xd94247823d0461 0x123c11840db8042))) (q (q (w 0x426131802106ca 0x4a404886fd0095 0x90414c86150ab6 0x18e424d8109046e) (w 0xd94266808701b6 0x191c01082fb04c6 0x12e25787130156 0x21e332801b0e25)) (q (w 0x12e01084af0096 0xe14118827b00b5 0x3ac02dc365091e 0x17dc2f580ab0bca) (w 0x84185804b0322 0x90411840db84c6 0x123c1b280db0bba 0x17940c885eb0bee))))))) (q (q (q (q (q (q (w 0xc2c05582630096 0xcdc2f3404b8042 0x59c334404b8096 0x2ae19e833f066e) (w 0x82034c38b00d1 0xb206dc4af010e 0x89c30a83190302 0x147417482d9056a)) (q (w 0x65c0018163026e 0x12641d483fb0e9a 0xcdc1ca804b094e 0x98c033843f099a) (w 0xd9400585ae805b 0x1c4c016865d01d7 0x12bc19e86b500ce 0x179c06d864704c6))) (q (q (w 0x1282016c04b04ce 0x1a82025c36f00f2 0x19743b985ff091a 0x4263c6802c81b7) (w 0x4a6324801b0c95 0x58e323821b0059 0x51c04a80890179 0x57c0f285750552)) (q (w 0x126c1b68030817b 0x196c31c816309fa 0xa0c28c86e4828f 0xb7a0afc12b0d66) (w 0x6040e584810aba 0x1bf415487890012 0x2f40a482530126 0x129c24d81270806)))) (q (q (q (w 0x13e02785d8817b 0x1d940a581b70021 0x4620184a70c72 0xd0a093c06702c5) (w 0xe5401680bf017a 0x36c05ec639028e 0x441c284bd0a06 0xc8408484030eca)) (q (w 0xe5431c802d094e 0x51c09384cd087e 0x8ac138825c82c7 0x76c098803705be) (w 0x2842e982ed018a 0x1b5c07381250742 0x16dc2dc851f0db6 0xe2403c86150b76))) (q (q (w 0x195c08f8069099e 0x17fc3b9865d01b6 0x4401681930222 0x18e43b28503097a) (w 0x51c1ca8403094e 0xde2668127087e 0x185203cc32f0cb1 0x12040d3815f0376)) (q (w 0x195c0dc836508fa 0x2f404880090cba 0xdc28182530dfa 0x1e40a383950936) (w 0x129c31c876502c6 0x10fc26680110806 0x191a008c109024e 0xb4253821b029e))))) (q (q (q (q (w 0x4600886650c72 0x85400884030211 0x19c3234011805a 0xde0ed86b0805b) (w 0x1e605186a90b4d 0xb82048c0670b29 0x79c35785b105e2 0xe94216841107d2)) (q (w 0xc5416740a1897a 0xb140508369072e 0x12f41f483a50146 0x30402e40a18822) (w 0x2f625e836505f6 0xc3a050c42d0141 0x18e2060c2fb06ca 0x1d5c05140c584a6))) (q (q (w 0x28435485ae81b7 0x10b414d40a1891a 0x426230870081cf 0x1242082c1050c71) (w 0x18e204fc365013e 0x22c31c40938126 0xbc420b869e8117 0x49e0f68638824b)) (q (w 0x18e2098c1450c71 0x7fc31c414589c6 0x57e1018638828f 0x18e20b1c2010c71) (w 0x94431c4167848e 0x6060fe863882db 0x18e2042c0850c71 0x23431c40898112)))) (q (q (q (w 0x25604a8638811b 0x18e20cbc49f0c71 0x128c31c41a7894a 0x5260a48638836f) (w 0x18e20dcc1eb0c71 0x54431c414b8296 0x54e0a9863882a3 0x18e20ddc2610c71)) (q (w 0x3431c41c18e52 0x63e0c78638801b 0x18e20e8c2290c71 0x15dc31c41e58aea) (w 0x7a63bd863883cf 0x18e20f5c5ad0c71 0x75c31c41ed8c2e 0x7f6361863883af))) (q (q (w 0x18e20ffc7790c71 0xc1c31c42018eb6 0x8363cf86388407 0x18e2113c6370c71) (w 0xc1431c42298556 0x7ee0fd86388457 0x18e2118c3b50c71 0x81c31c40498092)) (q (w 0x37606e8638840f 0x18e211cc3b70c71 0x1c431c410b8216 0x84e109863880e3) (w 0x18e2086c10d0c71 0x23c31c416b82d6 0x6a60d48638811f 0x18e2019c0330c71)))))) (q (q (q (w 0x66431c406580ca 0x8ee12d86388333 0x18e211ec2db0c71 0x27431c423f8f5e) (w 0x50e0a18638813b 0x18e202ac0550c71 0x40431c418d831a 0x15e02b86388203)) (q (w 0x18e20c5c18b0c71 0x44336414f829e 0x433c42418ce2 0x90e0f383c08003) (w 0x193a092c3690249 0x6c3324247843a 0x93611186528493 0x46e1c5826f0235))) (q (q (w 0x16d2128c51d0491 0xd940504253822e 0x66609981988143 0x1ae2044c08902bd) (w 0x10b43d5415f842a 0x10b42394255870a 0x96e34c86a7070a 0x8a066c3850199)) (w 0x139c0bd845f0a86 0x238c26 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117010365936238677),(2,8265100717856723771444),(3,4868332955212640489415878787604615),(5,14056981996249016885333),(6,103363288014900),(7,66527433515093),(8,2040039),(10,73753182891143744275644557),(11,136905372475504),(12,73753035317191154599231637),(13,16979255381),(14,87421443301508),(16,16710795288),(17,63477898173746084743678832717932642348),(21,124523639573898044044517412),(22,16711024704),(23,711654512695975969),(24,1843368),(25,9445872497402972512308),(27,9445602263832808628369),(34,126459139006569),(36,626470203544907885590135078964),(37,37783433354946641343520793),(39,1080943082923106385),(40,3914977999496187675971710406951044),(41,136902150922352),(42,9335174003719872446516),(43,1121499671577124916),(45,4612122915425703436316),(46,4612194978517433884692),(47,9445602263832808644761),(49,136902150979696),(50,1044961021926613044),(51,16711688304),(52,549492487027417117),(53,115759259378045464332656664),(54,123703179010133),(55,1540298698834763846),(56,9335137994712653439028),(58,8855464061865653248028),(59,1842018980395655174),(60,4612194981816908365884),(62,131956831363177),(63,1135037413527888044),(65,9187564009137426866321),(66,84122639949876),(67,84120962007125),(68,9002970472558433034292),(69,86321931657268),(70,84122639835188),(71,959370086669557812),(72,16711024665),(73,117108525670452),(74,117107988668468),(77,77380587606836832525320352),(78,9445872508949119631412),(79,4612231011163414634527),(80,37783101291044113534861397),(81,1720443784716410974),(83,77380587633869974691758132),(85,139104932274272),(86,13909408048058460839965),(90,968376734893375635),(91,117658348617879),(92,4612208486567536721951),(93,9445746381770133438623),(94,37783101291041913840508953),(96,102763306875732796166021188),(97,2352999702804366486664462070915094),(98,106115556941876),(99,85772108210197),(100,7121204408210355814535),(102,309521583664748075585808793629),(106,995397782834733202),(107,1616859344019447902),(109,37783101291041914310328400),(110,7121204408210624249908),(112,1032479776160504647003449081901),(114,522478036491845691),(115,4169428084751660744735),(117,4612194980717128245333),(118,123324453689200277686329425),(119,37783101282029213336199197),(120,66800715545543184231907476),(125,86869807915093),(128,846771847970201652),(129,1245237),(130,1098981675117879348),(131,77378373619193386508279909),(132,4058720597063177494560),(133,9113736533434378256436),(134,9002857880369061068852),(135,554661822695220587937372749966),(136,954848891298914397),(141,4169428086951824900127),(142,4612194980716792700959),(146,37783212016542351700230176),(147,12013690932),(148,1139528367697559616),(150,716156463324733575),(152,95119098552372),(155,5111771407403501709985383521550468),(161,8449478085501089120308),(162,9002880400565415911476),(163,1098981675118133300),(164,92919806599220),(165,125905424130100),(166,37783027504065619404734508),(167,9335174032859749425204),(168,125905692565556),(169,125905155432500),(170,3579082729298287919126),(173,4501501007125659033647),(175,8053751861),(177,1098981675118002228),(178,131956697145449),(179,106115557187636),(180,4612194981816908365865),(181,8560320691076750188596),(182,106115557072948),(186,287236245327382478658266857508),(190,106115557081140),(192,103365100077108),(194,4058720597063177322528),(197,477901981189215102185062531103),(198,8560320691626505961524),(199,1153060604707446836),(200,1139528367697231896),(201,125358553669749),(202,125355601207437),(203,16980549684),(204,1085491218207727668),(205,4317033562539668766752),(208,609139345669368582630597296297),(209,8892375605649576943782),(210,959372834509135924),(211,16443416628),(212,76473561187206889972424756),(213,1112516666678870180),(215,131956831232041),(216,7708117872316525064986577489928196),(219,16443547700),(220,12550823988),(221,139100905775156),(224,8560158540048412770356),(227,8855121781692070961176),(228,123615026459538941398024208),(230,1031430430090666036),(231,9298113844446847803421),(232,9445602264931716177972),(233,299616552193190518949847236637),(235,1153027618150424628),(236,132504104681649),(239,136355549347945),(241,1121499673254854708),(242,124807187562548),(243,124805576818740),(244,1031417233333706804),(245,564567156693471044645457993780),(246,77379074744064431091859472),(248,37783101313563761341874224),(249,1745017),(250,1139547059529613432),(251,53332153114677),(252,5192774760215999110610611526664224),(253,44734867556757390949580852),(254,1153027610968834064),(255,1031427680103465012),(256,77378373745313420347080756),(257,968358592548855860),(258,115465624150917801633890374),(259,9445872497404247441460),(261,6235688615834053771292),(262,8117436673482284015668),(263,139101174472756),(264,9150598488138068787264),(265,139102516387892),(274,7707625170970856638685789620125724),(275,135802303709236),(276,135802303840308),(277,68916889154713392757547060),(279,1720442135448969310),(280,8449478078354129362996),(281,111225344864159682556985361),(282,75564874335441879278280851),(284,9335065917327406211124),(285,117110606028852),(286,8560320680630114631732),(287,846766900167876660),(288,116556286443604),(289,73753035317174658703458356),(290,19345063877848428137775132),(291,125357211459684),(292,8322211925),(293,9334921798841399500947),(294,136352327270425),(295,2031829),(296,5839167519),(297,1585320401322631197),(298,37783101291041914176069664),(299,4612194981816908087334),(300,105563317805080),(301,15237519568273341603862),(303,4612194981816907989030),(310,1245305),(318,108202919607636519708975187),(326,8486529200182671515712),(327,8855464099249048592480),(328,1572985),(331,1153027619224346784),(335,111225344864159682825822285),(337,36574286156395326885986336),(343,4612194981816908103740),(344,224306412503116),(352,36876406926329292692013126),(353,4612231017761356972126),(354,1720442134777831503),(355,25636487227),(358,869283245211238428),(360,79171347030045),(369,136354475966551),(371,9445602263833949544608),(373,210015110225951),(380,37783101295548812002377759),(384,37783211944482009554321440),(385,106389641527148872808505361),(392,1531274456545656852),(395,15100477464),(405,1612350795918647366),(427,3481959),(463,12987016787982039588881),(469,869283245211238424),(497,15385147564608570695757),(525,126455112474729),(565,15532708012996233412658),(578,1376377),(584,563016480854868028),(644,279807698175895011507852148768),(646,37783211899442163177742365),(654,68725315903519),(657,3547421),(660,220458121805900),(661,222105241501740),(662,224854020571180),(665,563016480854884414),(668,1032479775865302696979031826468),(671,3689754181594427990020),(674,125358553636981),(677,105015844151461),(689,3514711),(693,3136320334185749331972),(697,1139547611433074881),(708,33854018585810625662386222),(709,1612350795918647337),(713,15100747896),(714,1572889),(718,4612122919274463871008),(719,210014103674911),(723,1711436585461653564),(727,1711436585461653596),(734,79172421296209),(780,1843241),(841,1540282755446382614),(842,3416421),(843,222657614962764),(846,3416445),(848,309521886338974382107604000793),(851,3383679),(857,106115691282591),(858,16711360596),(859,10268639316),(861,16711360608),(862,10268639328),(863,8053850136),(871,10268442710),(872,3416405),(875,3514721),(877,3449173),(879,210015110283329),(882,106115355779241),(885,117108257234996),(886,84122639433780),(887,36876406948852789460844624),(892,16712114228),(893,287231409033736142291944603668),(905,10268639318),(907,9297843613625530097688),(908,8892375584755768656008),(909,3449209),(911,3383655),(914,8560329678483520290951),(919,4612208487667383910460),(923,869298093920936096),(931,4501442454832206561312),(933,309521886338924839761984585760),(937,107598678099293235598630948),(947,309521886338924840862301519904),(948,1153027619291390109),(949,3579082729299630088221),(954,117658348167263),(958,1040433780048076967),(959,1245249),(962,125350030385157),(967,1720443783642538049),(968,8560081976655523029127),(969,7121289985950399848601),(974,1135039063399170237),(984,14093875484396838723671),(989,6235720156976914792583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693023,get4 s2693023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc4c15e807b0a7d 0x16c124407b861e 0xce40f985f480b7 0x17d20bdc33b042a) (w 0x85c0bd81910666 0xcd405581f48323 0x5ec1ca82170322 0x8e401840ab842a)) (q (w 0xce412740ab8156 0x83c0b1417b8cae 0x7d60938191832e 0x198a11cc1490301) (w 0x1964055833304da 0xcaa055c17b0036 0xc8438940d781ae 0x172c0e3823282f7))) (q (q (w 0x1df411e41c78be6 0x1832119c3fd039a 0xe820e7c111039e 0x1bea11ec2f30242) (w 0x88434041098212 0x986242868084bb 0xa22131c1790c51 0x3140c0426783b2)) (q (w 0x11c4240816284db 0x9ce0a5862884e3 0x402136c08b04d9 0x16f4027410182da) (w 0x27e04f8614809f 0x187a04ec4f50139 0x17fa13cc60900d2 0x7d213dc61504a6)))) (q (q (q (w 0x54c11f41f5810a 0x9d402c805082a7 0x4f40018039000e 0xf9c0b581648007) (w 0xe842b8871b0962 0x8cc0b24039809e 0xe40b682a300fa 0x4442484039809e)) (q (w 0x1c64136823707ce 0x1404681490472 0x1e142b54051872a 0x12f41f182c5003e) (w 0x197c00483130622 0x1cc04286ed0cba 0x1a9c24882370302 0x12c42d185a10da2))) (q (q (w 0x121c38c8401080e 0x1214002811100a2 0x9ea00fc6cf072a 0x1b5c24882370f26) (w 0x44424384b10b56 0x77400f813100b3 0x1b3c2428395000a 0x185403485fe803f)) (q (w 0x1df425e81670f26 0x5e40bb814b008a 0x44400f83e70382 0xe54242800503ba) (w 0x2cc004401f8d9e 0x22c09a80d1015e 0x12143678051003e 0x1c94022401f8cb2))))) (q (q (q (q (w 0x241c581d307ce 0x151432b820b0c2a 0x7740fa843f04ee 0x1403881970352) (w 0x199404e8113072a 0x32c10340518292 0x11fc0dc80a680e3 0x1440b88147035a)) (q (w 0x65c10784f5050a 0x774367801f0cca 0xe2c0fc401f890a 0x121c25e86150316) (w 0x1640d0804480a3 0xa0c098816f045a 0x774113818104e2 0x7a41018395000a))) (q (q (w 0x62c30a40a7810a 0x2be24380cf014e 0x1fc21482d701f9 0x11415182ed08aa) (w 0x5bc0c181a1036a 0x11b423882830262 0x514062826d01be 0x49c10181e9015e)) (q (w 0xf40ee8009010a 0x121400f80cf0082 0x199424386cf0cb2 0x2be04580dc80ff) (w 0x3dc16380470a59 0x17fc2e985890562 0xb741c085230d4e 0x1d9c15d85bb0b62)))) (q (q (q (w 0x12f415c84d30e96 0x1141e2877d0346 0x5f402c819f07ce 0x34c071823702da) (w 0x80c0f480b5014e 0x10c00281dd087e 0x19942438395019e 0x1fc0048085015e)) (q (w 0x10401e86590d9e 0x17fa023c485003e 0x10c057805985a2 0x27e04f865680ff) (w 0x4c40b781a1008a 0x9b406f822704e2 0x21410181e9018a 0x11c03f8009005e))) (q (q (w 0xf41ca80050cca 0x121400f80430082 0x33c04e86590d9e 0x1c404e401f803e) (w 0xd9432b404189ea 0x7c1ad80410cca 0x1b3c1ca8485000a 0x4d4100820c803f)) (q (w 0x14040e7808b018a 0x122020c35b072a 0x2cc3dd40438116 0x7d410782390012) (w 0x195c1b385fe808f 0x5c40b0840c8093 0xf43c981310382 0xd6c021804880e3)))))) (q (q (q (q (q (w 0x12bc1ca80050082 0xe5400280488083 0x1bb2020c041026a 0xe5400280390916) (w 0x15140b282a28087 0x4f4027804303fe 0x1410780410226 0xbc021407f872a)) (q (w 0x1b5c13d40438116 0x15140b284b10b56 0x76c1418003039a 0xe54002820f0086) (w 0x7d404680090116 0x1e0ed80068007 0x108c0f280150339 0x65c3c980710262))) (q (q (w 0x16401c4015841e 0x5437281cd0a8a 0x22c0048003000e 0x7d403f8047011a) (w 0x1042578395000a 0x17c0b2809e8007 0x14043728167039a 0x140018665095e)) (q (w 0x44c0284007872a 0x124411b805f0516 0x4f401c401582ca 0xe54002828b0226) (w 0x8cc03e84908073 0x5401c823702da 0xe542808041000e 0xc3328487095e)))) (q (q (q (w 0x1b3c32c8485003e 0x152a001c65902f6 0x1e14582870372 0x5609a826d0462) (w 0x6e001801b0d6d 0x1a241f2844d07c1 0x3440358029004e 0x74004868709d2)) (q (w 0xa0c080815104ca 0xb9c28081d90f26 0x2fc11d808f0372 0x9c41138181025e) (w 0x12f40018385072a 0x1a041a0801b0d1a 0xd0200dc0030642 0xd0200ec321000a))) (q (q (w 0x6c001832103e6 0x11bc23f81628037 0x19bc0e781fa803f 0x1872014c6690cd6) (w 0x73c3b5866103f6 0xbec007828f00ea 0x35411540298052 0x7cc32b403981f2)) (q (w 0xc12486b70083 0x12f41b582788087 0x197a023c67f0c12 0x56417c40518022) (w 0x45c1b5825480b3 0xc02886150bfe 0x10c02386bd0cc6 0x1c6002848480bf))))) (q (q (q (q (w 0x10c266805f0052 0x7fc24240298006 0x132014c05f0052 0x4c0ca82d5006e) (w 0x8040bf820d01f2 0x4d40c0801505ce 0x1cdc25b87908027 0x8e408686e50012)) (q (w 0x15c37c8013026a 0xe200ac1e30372 0xde09a8181032a 0xad407480f10419) (w 0x54c19e84b7026e 0x15c0dc8015006e 0x9c428086f903c6 0x560148013026a))) (q (q (w 0x5427982130681 0xc19080290026 0x5603686568027 0xc8400a80010ce1) (w 0xcfc00ac0030003 0x52009c0130676 0x8d200ac1e3011e 0x1e4c00486e5024e)) (q (w 0x4c411c80c90d66 0xa60098181003e 0x4c0f180310035 0xa401840378052) (w 0x14e43a9867c8073 0x197433086950822 0x196a021c6930abe 0x34404c8043070a)))) (q (q (q (w 0x5040a9800d0326 0x6e417384f30cca 0xa43148011035e 0x4bc01b833d0d6a) (w 0x60401c80130036 0x43c09b400d8006 0x14e42b740438286 0x19741c2839900a6)) (q (w 0x196c02783650086 0x2c409680d1004a 0x12dc35a800d0012 0x13cc33281af067a) (w 0xb9c01c801b0022 0xdc23a81b9024e 0x4c09780290c52 0x50413880030642))) (q (q (w 0x884331400d8302 0xd0400286290027 0x9607d86568037 0x6c0f184fb000d) (w 0x340c080030642 0x182c1b58068800f 0x88400dc4bd0c42 0xd04002862904ba)) (q (w 0x1c09781350642 0x2a40aa40298006 0x99402086810c42 0x13d426e828506b6) (w 0x76401486650492 0x3400f84750372 0xc003812f0226 0x23c0128664803f))))))) (q (q (q (q (q (q (w 0x1c097801f0322 0x6c34040078006 0x1dd40e78746803f 0x5c0034025897a) (w 0x19a2003c00d087e 0x97428e8629000a 0x52014c0030c36 0x13fc0cc82e70372)) (q (w 0x6040068007027e 0x195c0368662800f 0x3600184fd0676 0xcec37280bb0001) (w 0x1c0b3816d0006 0x6018800d067e 0x186c30181150bad 0x121c120400d805e))) (q (q (w 0x1a7435384d3045e 0xe14181856f0ada 0x18042ea8111097a 0x121c1fc82a2802b) (w 0xdac17981210cc6 0x176a017c20f0cca 0x182a017c02f0442 0xcf4314802f0442)) (q (w 0x8dc0018015000a 0x561078665018a 0x19a4002833d04c1 0xfe40074015802a) (w 0xbc35d8680805f 0x1acc14486e50c52 0xdbc05c861b0756 0x8dc00180bf0c06)))) (q (q (q (w 0x123c0b3816d018a 0x83c3328001002a 0x2c269402f800e 0xd9424784bd0017) (w 0x8dc0018015005e 0x1c000820f0cca 0xd943ba872e802b 0x186a017c48f0642)) (q (w 0x123c01786030a1a 0x19a419e80288063 0x7b41f88058806f 0xc008833d0cda) (w 0x14cc00d40398c52 0x1994062803903be 0x7441328061041e 0x10fc0eb8775027a))) (q (q (w 0x9200dc0030642 0x9630081ed022e 0xc401b801b000a 0x4f40eb81d104ca) (w 0xc190801500c2 0x83c33280c5046e 0xd0200ac001000e 0xc19080050106)) (q (w 0x6e1908024800b 0x18a400d833d0025 0x11c01b8265000a 0x5f40eb81d1052e) (w 0x83c33280c50006 0x18400a8001000e 0x147430d4005827a 0x7841448265005e))))) (q (q (q (q (w 0x19940628237008e 0x540008007041e 0x75c0018005027a 0x19843598266800b) (w 0x54003816702da 0x1c40884013825e 0x121c06282370602 0xa4001820f0cca)) (q (w 0x4c006820f0cca 0x1c0628001000a 0x83c33280c5003e 0x5c0098001000e) (w 0x31400a8013008e 0x4003820f0cca 0x12bc000801c800b 0x442006c4850006))) (q (q (w 0x2c0314013867a 0xa0411b8657091e 0x4c0028003097a 0xcf4062820f0cca) (w 0x196c003800d0cc6 0x1b437640018002 0x162c980010006 0x196a003c6ed0001)) (q (w 0x4039824900ba 0x14c0018007000a 0xf40a58718800b 0xf9c03e80450836) (w 0xc3318009001e 0xf140008085011a 0xb8a002c005000e 0xc03680010dd6)))) (q (q (q (w 0x14400086ed0cc6 0x6c40604001800a 0x1dc368869d0a82 0x36c15085c105e2) (w 0xbec24a82c1045e 0x2041c284bd06ca 0x4432f800100ba 0x12bc38986bb00a6)) (q (w 0xe35a84af010e 0x922002c1ef0495 0x121c161400781d6 0x360db82428017) (w 0x382007c43502b5 0x75431440138912 0x5e0988628802b 0x18a200dc1cb0c51))) (q (q (w 0x1024314401d83b6 0x9601f8628803f 0x18a2014c03b0c51 0x574314402f8292) (w 0xde0b986288063 0x36201cc1710c51 0xc328403b8696 0x81201ec0110be2)) (q (w 0x17a201fc5c70b0e 0x5c131404183e6 0x5e01880270306 0xda013c0ab0c91) (w 0x79400c4017802e 0x193c00085ee8033 0xa401280088063 0x126400f84b8804b)))))) (q (q (q (q (q (w 0x19341b286548053 0x1c5c2f440378c92 0x1160bd81028087 0x11e1c581190211) (w 0xfc06b856300dd 0x5600a8182807f 0x13634680ab0ca5 0x191a027c7130bd5)) (q (w 0x1792001c5e70006 0x7dc32d4051867a 0x57c0228215009e 0x198c19f8102808b) (w 0x1392022c217008a 0x19ca027c42f0712 0x6c00a4027804e 0x6e0138668802b))) (q (q (w 0x196a029c2490cad 0x9a02bc6470156 0x102013c06d03e6 0xc2c35b40418492) (w 0x17e2f381f300b3 0x53a030c30b0041 0x18e022820f0452 0x1994139801f0b2a)) (q (w 0x1a6022805f049e 0x1a6034821f00bd 0x198a037c2590be9 0x1140008647043a) (w 0x22203ac5e700e3 0x1140d24077824e 0x1de022807680fb 0x1d403fc2230cc5)))) (q (q (q (w 0xa543ce83be80eb 0x13340db800d03ce 0x5a006c04500d2 0x17a00bc27f02ce) (w 0x10fc01640698436 0x5a040c07500d2 0x6ac0148647008a 0x24040800d063a)) (q (w 0x7c03b818d00ca 0x1d403481b704e6 0x3602f821f008a 0x5e02280010c8d) (w 0x3403883950691 0x16c091859c80bf 0x9241b2838504d2 0x6600c818080b7))) (q (q (w 0x39a032c19b0211 0x92432c40698232 0x1de006865680e3 0x1dc040c05b0005) (w 0x179c02f83370cb2 0x21602f80910107 0x11400681b70031 0x660228273003e)) (q (w 0x140a043c21b0105 0x22602280c50376 0x3d429082ff0075 0x17fc063852900f6) (w 0x148c05f81250e96 0x134c2db86db0b76 0x17fa01dc4bd091e 0x13c1c0803b023e))))) (q (q (q (q (w 0x1a9c051859f058e 0x123c25e84d30b62 0x191c03181cf0cca 0xe541d6842d0112) (w 0x6411b8077087e 0x7c139810b0052 0x4432f8045001a 0x20c02f8085010e)) (q (w 0x1da40c786b28033 0x11409584f300aa 0x20c10f80188077 0x13e02281628033) (w 0x24a02ac0450301 0x11404a405f808a 0x1de02286f880c7 0x69a03dc045032d))) (q (q (w 0x1140dc4083808a 0x21e022820e810b 0x7f2044c04503d5 0x114082408b808a) (w 0x23e02281fa811b 0x42a048c0450489 0x1140194093808a 0x25602282128067)) (q (w 0x89204cc0450475 0x114066409d808a 0x28e02281d6813f 0x9ca053c0450189) (w 0x11400040a9808a 0x2ae02281908003 0xc2017c045005d 0x6432d4031808a)))) (q (q (q (w 0x194400882108033 0x13e053804e808b 0x88c2f383350031 0x2be00c83330cc6) (w 0x14aa02bc0570cc9 0x17a2058c1c3037a 0x1b40068017802e 0x1fc32c8663043a)) (q (w 0xa427e864680ff 0x7c18b80930436 0x1864054807f095e 0x360578019001a) (w 0x6638f86a70045 0x17d200fc21b0499 0x191c10d821d0e26 0x18c01780548047))) (q (q (w 0x17c02740098012 0x26400440298106 0x8c00085e68013 0x23404b40238446) (w 0x404280050156 0x198a002c08700f6 0xcdc3bf40238046 0xbe32380230cb2)) (q (w 0x197c050832f0cad 0x34008865d0cca 0x196c011802f00ce 0xd6c09c809a809f) (w 0x1a413781850b7a 0xec30a81190716 0xc279808700ee 0x4432f842d04ee)))))))) (q (q (q (q (q (q (w 0x71413280188077 0x14242b68285037e 0x14179823d002a 0x19430a808b0712) (w 0x17fc063811f008e 0x10b4249803b0092 0xc32e865f0cae 0x21c00082770022)) (q (w 0x19c02b800d09e6 0x1334197857307ce 0x9dc01184a9009e 0x8a001c659005e) (w 0x8640014005866e 0x5410f85e4802b 0x19c002c003000a 0x87c2f640198046))) (q (q (w 0x1a5c058402f8002 0x13cc332816904be 0xa7c0e382c70146 0x46c2c785c50bbe) (w 0x10b40ac871f06ae 0xc401e83ed0b16 0x413b843f043e 0xc0118005001a)) (q (w 0xbc32640058032 0x160018005002a 0x14389821f0bd5 0xe01184af0006) (w 0x1600682470d0d 0xc84338821d0251 0x1994124824f0006 0x1ac3c740158006)))) (q (q (q (w 0x53404e40198006 0x168c135869d0026 0x14cc04f800b001e 0xe14329828d0962) (w 0x12f41d283c50006 0x5400c800d091a 0x162002c01f000a 0x16c120400b8522)) (q (w 0xc00582910ca6 0x1600f800500de 0xc8400280710041 0x17c2005c5950006) (w 0x1b7c19e85ef00d6 0x340088003070a 0x1654005800500a2 0xc04086568027))) (q (q (w 0xdc17d80c2802b 0xe14052821b0c92 0x340c984cd0006 0x2c0028013002a) (w 0x2e02085f4800b 0x140008321068d 0x1403380138006 0x661f4803e802b)) (q (w 0xa1401a81b30065 0x55c1ad829d0072 0x6400e8025016e 0x17fc07f811b04a6) (w 0x264045865d0ba6 0x21c27980950012 0x96c2b6839f0cca 0x29400083850642))))) (q (q (q (q (w 0x4432f800d00c2 0x1400a8003049e 0x40058009843e 0x82005c003000a) (w 0x26185800b0012 0x722005c00d0cb9 0x16c417980ed030e 0x3c12d86ef03e2)) (q (w 0x181c00cc07907d2 0x7620884bd070a 0x50432f825b0055 0x1044350801d00fa) (w 0x12f41c2800b091a 0x9dc03080a50022 0x240098061043e 0x2600280150006))) (q (q (w 0x7600480530005 0x1a9c2fa87b10079 0x16bc03985b1011e 0xc42f4804300ba) (w 0x34266800104ee 0x19ac05e8682803f 0x5a400c4021801a 0xe1405280070cda)) (q (w 0x440108411097a 0x2400e801f0026 0xc00a800504ee 0xccc32c40038cb6) (w 0x842002c0030046 0xc8400180010676 0x1e24180888003 0xc1ca821d0d7d)))) (q (q (q (w 0xb403a40098436 0x1c01440138012 0x1e00680a706e6 0xc200ac3390005) (w 0x9a00cc00d0446 0x760028003043a 0x17942ee82cd000d 0x5c00080ad05d6)) (q (w 0xc03684af072a 0x1a9c009801d000a 0x3cc08e40018b42 0x1e002801301de) (w 0x121c11180010961 0x87400c83f5003a 0xce400d40018026 0xc1ca8249009a))) (q (q (w 0x11aa000c001000a 0x16dc104871f04fa 0xabc03c82570b62 0x1c03c40198b4e) (w 0x1e00280130722 0x10b425e80190009 0xe9400983e9091a 0x5600a80748033)) (q (w 0x13f408382510755 0xc400b803d0c8e 0x140098003072a 0x5d200bc00d0002) (w 0x12c04881870312 0xbec216800f01ca 0x10441f483a50032 0xc3278649008a)))))) (q (w 0x4c25e80050642 0x1852002c00d0326 0x4ec09985ff000e 0x4c001800b020e) (w 0x5c00284fd0cbe 0x5400880010006 0x900ea 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h36 h63 h64 h91 h100 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2693023 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1337 u92 92),Z2680,Z3950⟩,⟨Z479,Z1648,(R u121 Z2943 121),Z4138⟩,⟨Z727,(R u57 Z2076 57),(R Z3311 u127 127),Z727⟩,⟨(R u85 Z1066 85),(R u63 Z2385 63),Z3784,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u28 (R u27 Z1403 27) 28),Z2794,Z3978⟩,⟨(R u27 Z520 27),Z1785,(R u121 Z2980 121),(R u27 Z520 27)⟩,⟨Z792,Z2170,Z3446,Z792⟩,⟨(R u21 Z1131 21),(R (R Z2461 u44 44) u64 64),Z3858,(R u21 Z1131 21)⟩⟩,⟨⟨Z181,Z1516,Z2860,Z4042⟩,⟨Z566,(R u37 Z1911 37),(R u57 Z3112 57),Z566⟩,⟨Z883,(R u108 (R Z2270 u100 100) 108),Z3641,Z883⟩,⟨Z1194,Z2591,Z3882,Z1194⟩⟩,⟨⟨Z353,Z1545,(R u57 Z2924 57),(R (R Z4110 u36 36) u100 100)⟩,⟨Z656,(R u37 Z1970 37),Z3209,Z656⟩,⟨Z972,Z2335,Z3719,Z972⟩,⟨Z1228,Z2644,Z3922,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u27 Z1352 27),Z2688,Z3957⟩,⟨Z495,(R Z1657 u92 92),(R u57 Z2948 57),Z4151⟩,⟨Z772,(R Z2112 u97 97),Z3321,Z772⟩,⟨(R u21 Z1081 21),(R u63 Z2390 63),Z3820,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1482 85),(R Z2804 u117 117),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u27 Z531 27),Z1810,(R u121 Z3028 121),(R u27 Z531 27)⟩,⟨Z804,(R (R Z2194 u44 44) u59 59),Z3519,Z804⟩,⟨(R u85 Z1157 85),(R u121 Z2516 121),Z3862,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1529,(R Z2881 u64 64),Z4068⟩,⟨(R u108 Z600 108),(R u101 Z1934 101),(R u121 Z3138 121),(R u108 Z600 108)⟩,⟨Z923,(R u108 (R Z2275 u100 100) 108),Z3663,Z923⟩,⟨Z1203,Z2604,Z3886,Z1203⟩⟩,⟨⟨Z404,(R u63 (R u27 Z1560 27) 63),(R u57 Z2928 57),Z4115⟩,⟨(R Z670 u69 69),(R u101 Z1996 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z670 u69 69)⟩,⟨Z990,Z2343,Z3737,Z990⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2648,Z3929,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u28 (R u27 Z1395 27) 28),Z2764,Z3964⟩,⟨Z502,Z1732,(R u57 Z2953 57),Z502⟩,⟨Z776,(R Z2139 u44 44),Z3331,Z776⟩,⟨(R u85 Z1104 85),(R u63 Z2401 63),Z3827,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1490 85),(R u63 Z2815 63),Z4026⟩,⟨Z543,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3073 u44 44) u59 59) u64 64),Z543⟩,⟨Z811,(R u108 Z2253 108),Z3551,Z811⟩,⟨(R u85 Z1168 85),Z2562,Z3873,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1537,Z2902,Z4072⟩,⟨(R Z612 u92 92),(R u101 Z1938 101),(R Z3180 u64 64),(R Z612 u92 92)⟩,⟨Z927,(R u101 Z2310 101),Z3670,Z927⟩,⟨Z1217,(R Z2618 u59 59),Z3900,Z1217⟩⟩,⟨⟨Z455,Z1582,(R u121 Z2932 121),Z4121⟩,⟨Z683,Z2025,Z3302,Z683⟩,⟨(R Z1036 u92 92),Z2349,Z3760,(R Z1036 u92 92)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2654,Z3933,(R (R Z1282 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u28 (R u27 Z1399 27) 28),Z2768,Z3971⟩,⟨Z512,(R (R Z1760 u97 97) u100 100),(R u121 Z2974 121),Z512⟩,⟨Z784,(R u108 Z2154 108),Z3341,Z784⟩,⟨(R u85 Z1111 85),(R (R Z2456 u44 44) u64 64),Z3833,(R u85 Z1111 85)⟩⟩,⟨⟨Z172,Z1507,Z2838,(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z562 u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3100 u92 92),(R Z562 u91 91)⟩,⟨Z817,(R u108 Z2261 108),Z3598,Z817⟩,⟨Z1180,Z2580,Z3878,Z1180⟩⟩,⟨⟨Z332,Z1541,Z2911,(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z644 u5 5),Z1958,Z3205,(R Z644 u5 5)⟩,⟨(R u27 Z945 27),(R u101 Z2322 101),Z3712,(R u27 Z945 27)⟩,⟨Z1223,Z2639,Z3914,Z1223⟩⟩,⟨⟨Z472,Z1609,(R u121 Z2936 121),Z4130⟩,⟨Z718,Z2064,Z3307,Z718⟩,⟨(R Z1041 u92 92),Z2374,Z3773,(R Z1041 u92 92)⟩,⟨Z1319,Z2665,Z3940,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1338 u92 92),Z2682,Z3952⟩,⟨Z480,(R Z1653 u92 92),(R u121 Z2944 121),Z4141⟩,⟨Z747,(R u57 Z2080 57),(R Z3314 u127 127),Z747⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2387,Z3787,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),(R u28 (R u27 Z1404 27) 28),Z2797,Z3979⟩,⟨Z521,(R (R Z1787 u33 33) u36 36),(R u121 Z2981 121),Z521⟩,⟨Z793,Z2181,Z3458,Z793⟩,⟨(R u21 Z1133 21),(R u108 Z2474 108),Z3859,(R u21 Z1133 21)⟩⟩,⟨⟨Z184,Z1520,Z2862,Z4046⟩,⟨(R u28 Z577 28),(R u37 Z1913 37),(R u63 (R u57 Z3117 57) 63),(R u28 Z577 28)⟩,⟨Z896,(R u108 (R Z2271 u100 100) 108),Z3644,Z896⟩,⟨Z1195,Z2592,Z3883,Z1195⟩⟩,⟨⟨Z400,Z1550,(R u57 Z2925 57),(R (R Z4111 u36 36) u100 100)⟩,⟨Z657,(R u101 Z1985 101),Z3210,Z657⟩,⟨(R (R Z983 u81 81) u91 91),Z2339,Z3722,(R (R Z983 u81 81) u91 91)⟩,⟨Z1235,Z2645,Z3923,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u27 Z1353 27),Z2691,Z3958⟩,⟨Z497,(R Z1658 u92 92),(R u57 Z2949 57),Z4162⟩,⟨Z773,Z2117,Z3322,Z773⟩,⟨(R u21 Z1085 21),(R u63 Z2392 63),Z3823,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1484 85),Z2806,Z4023⟩,⟨(R u27 Z532 27),Z1811,(R u121 Z3039 121),(R u27 Z532 27)⟩,⟨Z806,(R (R Z2195 u44 44) u59 59),Z3524,Z806⟩,⟨(R u85 Z1159 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3863,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,Z1530,(R Z2884 u64 64),Z4069⟩,⟨(R u108 Z604 108),(R u101 Z1935 101),(R (R Z3155 u117 117) u127 127),(R u108 Z604 108)⟩,⟨Z924,(R u37 Z2294 37),Z3665,Z924⟩,⟨Z1213,Z2606,Z3895,Z1213⟩⟩,⟨⟨(R u1 Z408 1),(R u63 (R u27 Z1566 27) 63),(R (R u57 Z2929 57) u59 59),Z4116⟩,⟨Z671,(R u101 Z1997 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z671⟩,⟨Z1027,Z2345,Z3756,Z1027⟩,⟨(R u121 Z1268 121),Z2649,Z3930,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 (R u27 Z1396 27) 28),Z2765,Z3966⟩,⟨Z504,(R (R Z1735 u33 33) u36 36),(R u57 Z2954 57),Z504⟩,⟨Z777,(R Z2140 u44 44),Z3333,Z777⟩,⟨(R u85 Z1106 85),(R Z2429 u127 127),Z3828,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),(R u63 Z2823 63),Z4030⟩,⟨Z547,(R u101 Z1889 101),(R u108 Z3086 108),Z547⟩,⟨Z813,(R u108 Z2255 108),Z3572,Z813⟩,⟨(R u85 Z1169 85),Z2563,Z3874,(R u85 Z1169 85)⟩⟩,⟨⟨Z308,Z1538,Z2907,Z4076⟩,⟨Z618,(R u101 Z1939 101),(R Z3181 u64 64),Z618⟩,⟨Z929,(R u101 Z2311 101),Z3707,Z929⟩,⟨Z1218,Z2621,(R (R Z3906 u36 36) u100 100),Z1218⟩⟩,⟨⟨Z459,Z1587,(R u121 Z2933 121),Z4122⟩,⟨Z687,Z2031,Z3303,Z687⟩,⟨(R Z1037 u92 92),Z2368,Z3761,(R Z1037 u92 92)⟩,⟨Z1288,Z2656,Z3936,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u28 (R u27 Z1400 27) 28),Z2770,Z3972⟩,⟨Z516,(R (R Z1761 u97 97) u100 100),(R u121 Z2976 121),Z516⟩,⟨Z786,(R u108 Z2156 108),Z3412,Z786⟩,⟨(R u85 Z1112 85),(R (R Z2458 u44 44) u64 64),Z3835,(R u85 Z1112 85)⟩⟩,⟨⟨Z173,Z1510,Z2839,Z4039⟩,⟨(R Z563 u91 91),Z1905,Z3105,(R Z563 u91 91)⟩,⟨Z819,(R u108 Z2262 108),Z3613,Z819⟩,⟨Z1182,Z2586,Z3879,Z1182⟩⟩,⟨⟨Z334,Z1542,(R u57 Z2915 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z645,(R u37 Z1959 37),Z3206,Z645⟩,⟨(R u27 Z954 27),Z2329,Z3713,(R u27 Z954 27)⟩,⟨Z1225,Z2641,Z3915,Z1225⟩⟩,⟨⟨Z474,(R u28 Z1618 28),(R u121 Z2938 121),Z4133⟩,⟨Z720,(R u57 Z2067 57),Z3308,Z720⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2377,Z3775,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1331,Z2675,Z3943,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1340 u92 92),Z2684,Z3953⟩,⟨Z488,(R Z1654 u92 92),(R u121 Z2945 121),Z4144⟩,⟨Z749,(R u121 Z2100 121),Z3317,Z749⟩,⟨Z1076,(R u63 Z2388 63),Z3789,Z1076⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1449 21),(R Z2802 u117 117),Z4017⟩,⟨(R u27 Z522 27),(R (R Z1788 u33 33) u36 36),(R u121 Z2982 121),(R u27 Z522 27)⟩,⟨Z795,(R (R Z2191 u44 44) u59 59),Z3467,Z795⟩,⟨(R u21 Z1144 21),(R u57 Z2490 57),Z3860,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z191 u100 100),Z1521,Z2871,Z4048⟩,⟨(R Z587 u44 44),(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63),(R Z587 u44 44)⟩,⟨Z920,(R u108 Z2272 108),Z3645,Z920⟩,⟨Z1198,Z2594,Z3884,Z1198⟩⟩,⟨⟨Z402,Z1553,(R u57 Z2926 57),(R (R Z4112 u36 36) u100 100)⟩,⟨(R Z668 u69 69),(R u101 Z1986 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z668 u69 69)⟩,⟨(R (R Z988 u81 81) u91 91),Z2341,Z3724,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2646,Z3925,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u27 Z1355 27),(R Z2694 u100 100),Z3959⟩,⟨Z499,Z1712,(R u57 Z2951 57),Z4165⟩,⟨Z774,Z2135,Z3327,Z774⟩,⟨Z1102,(R u63 Z2394 63),Z3825,Z1102⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1487 85),(R u63 Z2811 63),Z4024⟩,⟨Z539,(R (R Z1812 u97 97) u100 100),(R (R Z3050 u91 91) u127 127),Z539⟩,⟨Z808,Z2214,Z3525,Z808⟩,⟨(R u85 Z1166 85),Z2541,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1532,Z2890,Z4070⟩,⟨(R u108 Z606 108),(R u101 Z1936 101),Z3158,(R u108 Z606 108)⟩,⟨Z925,Z2299,Z3666,Z925⟩,⟨Z1215,(R Z2615 u59 59),Z3896,Z1215⟩⟩,⟨⟨(R u65 Z449 65),(R u63 (R u27 Z1571 27) 63),(R u121 Z2930 121),Z4117⟩,⟨Z674,Z2011,(R u63 (R Z3237 u59 59) 63),Z674⟩,⟨Z1028,Z2346,Z3758,Z1028⟩,⟨(R u121 Z1271 121),Z2651,Z3931,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u28 (R u27 Z1397 27) 28),Z2766,(R (R Z3969 u36 36) u100 100)⟩,⟨Z505,Z1755,(R u57 Z2956 57),Z505⟩,⟨Z779,(R Z2141 u44 44),Z3337,Z779⟩,⟨(R u85 Z1108 85),Z2435,Z3829,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,Z1496,(R u63 Z2824 63),Z4032⟩,⟨Z551,(R u101 Z1891 101),(R u108 Z3090 108),Z551⟩,⟨Z815,(R u108 Z2256 108),Z3577,Z815⟩,⟨(R u85 Z1170 85),Z2565,Z3875,(R u85 Z1170 85)⟩⟩,⟨⟨Z309,Z1539,Z2908,Z4077⟩,⟨Z621,(R u101 Z1940 101),(R Z3184 u64 64),Z621⟩,⟨(R Z932 u81 81),(R u101 Z2316 101),Z3708,(R Z932 u81 81)⟩,⟨Z1219,Z2630,Z3907,Z1219⟩⟩,⟨⟨Z466,(R (R Z1605 u91 91) u127 127),(R u121 Z2934 121),Z4124⟩,⟨Z694,Z2045,Z3305,Z694⟩,⟨(R Z1039 u92 92),Z2369,Z3762,(R Z1039 u92 92)⟩,⟨Z1294,Z2658,Z3937,Z1294⟩⟩⟩,⟨⟨⟨Z87,(R u28 (R u27 Z1401 27) 28),Z2771,Z3973⟩,⟨(R u27 Z518 27),Z1765,(R u121 Z2977 121),(R u27 Z518 27)⟩,⟨Z787,(R u108 Z2158 108),Z3433,Z787⟩,⟨Z1128,(R Z2459 u64 64),Z3837,Z1128⟩⟩,⟨⟨Z175,Z1513,(R (R Z2856 u117 117) u127 127),Z4040⟩,⟨(R Z564 u91 91),(R u37 Z1906 37),(R u63 (R u57 Z3106 57) 63),(R Z564 u91 91)⟩,⟨Z820,(R u108 Z2265 108),Z3620,Z820⟩,⟨Z1189,Z2588,Z3880,Z1189⟩⟩,⟨⟨Z343,Z1543,(R u57 Z2917 57),(R (R Z4106 u36 36) u100 100)⟩,⟨Z647,(R u37 Z1960 37),Z3207,Z647⟩,⟨Z968,Z2330,Z3716,Z968⟩,⟨Z1226,Z2642,Z3918,Z1226⟩⟩,⟨⟨Z477,Z1646,(R u121 Z2939 121),Z4134⟩,⟨Z723,(R u57 Z2070 57),Z3309,Z723⟩,⟨(R u85 Z1060 85),Z2379,Z3776,(R u85 Z1060 85)⟩,⟨(R Z1335 u92 92),Z2677,Z3944,(R Z1335 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u28 (R u27 Z1347 27) 28),Z2686,Z3954⟩,⟨Z491,(R Z1655 u92 92),(R u57 Z2947 57),Z4145⟩,⟨Z771,(R u121 Z2106 121),Z3318,Z771⟩,⟨(R u21 Z1078 21),Z2389,Z3791,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),(R Z2803 u117 117),Z4019⟩,⟨(R u27 Z528 27),Z1808,(R u121 Z3027 121),(R u27 Z528 27)⟩,⟨Z797,(R (R Z2193 u44 44) u59 59),Z3517,Z797⟩,⟨(R u85 Z1156 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3861,(R u85 Z1156 85)⟩⟩,⟨⟨Z261,Z1527,(R Z2880 u64 64),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u108 Z598 108),(R u101 Z1933 101),(R u121 Z3137 121),(R u108 Z598 108)⟩,⟨Z922,(R u108 (R Z2274 u100 100) 108),Z3651,Z922⟩,⟨Z1201,Z2600,Z3885,Z1201⟩⟩,⟨⟨Z403,(R u63 Z1557 63),(R u57 Z2927 57),Z4114⟩,⟨(R Z669 u69 69),(R u101 Z1995 101),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z669 u69 69)⟩,⟨Z989,Z2342,Z3735,Z989⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2647,(R (R Z3928 u36 36) u100 100),(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u27 Z1367 27) u59 59),Z2753,Z3963⟩,⟨Z501,Z1729,(R u57 Z2952 57),Z501⟩,⟨Z775,(R Z2138 u44 44),Z3328,Z775⟩,⟨(R u85 Z1103 85),(R u63 Z2399 63),Z3826,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1488 85),(R u63 Z2814 63),Z4025⟩,⟨Z542,(R (R Z1813 u97 97) u100 100),Z3052,Z542⟩,⟨Z809,(R u108 Z2252 108),Z3528,Z809⟩,⟨(R u85 Z1167 85),Z2553,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1533,Z2900,Z4071⟩,⟨(R u108 Z609 108),(R u101 Z1937 101),(R Z3179 u64 64),(R u108 Z609 108)⟩,⟨Z926,(R u101 Z2304 101),Z3668,Z926⟩,⟨Z1216,(R Z2616 u59 59),Z3897,Z1216⟩⟩,⟨⟨(R u65 Z450 65),(R u63 (R u27 Z1572 27) 63),(R u121 Z2931 121),Z4120⟩,⟨Z681,Z2019,Z3301,Z681⟩,⟨Z1031,Z2348,Z3759,Z1031⟩,⟨(R u121 Z1280 121),Z2652,Z3932,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 (R u27 Z1398 27) 28),Z2767,Z3970⟩,⟨Z507,Z1758,(R u121 Z2973 121),Z507⟩,⟨Z781,(R Z2143 u44 44),Z3339,Z781⟩,⟨(R u85 Z1109 85),Z2437,Z3830,(R u85 Z1109 85)⟩⟩,⟨⟨Z141,Z1500,(R Z2829 u53 53),Z4035⟩,⟨(R Z561 u91 91),(R u101 Z1895 101),(R u108 Z3095 108),(R Z561 u91 91)⟩,⟨Z816,(R u108 Z2259 108),Z3579,Z816⟩,⟨(R u85 Z1171 85),Z2567,Z3876,(R u85 Z1171 85)⟩⟩,⟨⟨Z331,Z1540,Z2910,(R (R Z4103 u36 36) u100 100)⟩,⟨Z622,(R u101 Z1941 101),Z3199,Z622⟩,⟨Z936,(R u101 Z2317 101),Z3710,Z936⟩,⟨Z1222,Z2636,Z3909,Z1222⟩⟩,⟨⟨Z469,Z1606,(R u121 Z2935 121),Z4125⟩,⟨Z695,(R Z2058 u100 100),Z3306,Z695⟩,⟨(R Z1040 u92 92),Z2371,Z3763,(R Z1040 u92 92)⟩,⟨(R u28 Z1300 28),Z2662,Z3938,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨Z88,(R u28 (R u27 Z1402 27) 28),Z2790,Z3977⟩,⟨Z519,Z1782,(R u121 Z2979 121),Z519⟩,⟨Z790,Z2168,Z3439,Z790⟩,⟨Z1129,(R (R Z2460 u44 44) u64 64),Z3854,Z1129⟩⟩,⟨⟨Z179,Z1515,Z2859,Z4041⟩,⟨Z565,(R u37 Z1908 37),(R u57 Z3111 57),Z565⟩,⟨Z822,(R u108 Z2268 108),Z3635,Z822⟩,⟨Z1192,Z2589,Z3881,Z1192⟩⟩,⟨⟨Z344,Z1544,(R u57 Z2923 57),(R (R Z4107 u36 36) u100 100)⟩,⟨Z650,(R u37 Z1961 37),Z3208,Z650⟩,⟨Z969,Z2332,Z3718,Z969⟩,⟨Z1227,Z2643,Z3919,Z1227⟩⟩,⟨⟨Z478,Z1647,(R u121 Z2941 121),Z4137⟩,⟨Z724,(R u57 Z2074 57),Z3310,Z724⟩,⟨(R u85 Z1062 85),Z2382,Z3780,(R u85 Z1062 85)⟩,⟨(R Z1336 u92 92),Z2678,(R (R Z3949 u36 36) u100 100),(R Z1336 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
