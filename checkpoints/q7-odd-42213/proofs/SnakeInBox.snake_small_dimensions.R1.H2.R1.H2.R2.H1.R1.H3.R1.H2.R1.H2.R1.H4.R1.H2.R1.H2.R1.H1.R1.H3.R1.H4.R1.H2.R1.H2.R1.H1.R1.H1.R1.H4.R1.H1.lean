import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2676429 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 6376054863) (lf 3490135)) (node (lf 29139004465157) (lf 106115691372703) (lf 136904835915977) (lf 117658348077086)) (node (lf 15101075601) (lf 7315497029) (lf 8389566549) (lf 15101075601)) (node (lf 7315267629) (lf 1761367) (lf 3326211) (lf 7315267629))) (node (node (lf 13221568645) (lf 1107989974220062870) (lf 1013431976714764496) (lf 3408231)) (node (lf 47830836371475) (lf 11953868503918762827780) (lf 16980484301) (lf 138551351017536)) (node (lf 125906229469349) (lf 13893165199) (lf 16712130791) (lf 125906229469349)) (node (lf 7449600047) (lf 1777753) (lf 3309863) (lf 7449600047))) (node (node (lf 1122313) (lf 35738222026805) (lf 1044961022799544484) (lf 3449251)) (node (lf 50029859676187) (lf 56629748359175) (lf 15906709713) (lf 50029859676187)) (node (lf 56628540137479) (lf 15101206733) (lf 8389615707) (lf 56628540137479)) (node (lf 11879702697) (lf 136904298930389) (lf 3359031) (lf 11879702697))) (node (node (lf 43432789811215) (lf 139100905971885) (lf 1908841) (lf 1474612)) (node (lf 8117414155484147122316) (lf 99135754527523827993837576) (lf 811059) (lf 8117414155484147122316)) (node (lf 31338833158153) (lf 48933972254741) (lf 1007727) (lf 31338833158153)) (node (lf 12148170899) (lf 105181121531399715726917660) (lf 3539273) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 34638307581975) (lf 123710025162959) (lf 3318163)) (node (lf 10182981046450943836164) (lf 864796144299262110) (lf 15638241481) (lf 98967321215016)) (node (lf 29140078370853) (lf 15906480325) (lf 7852433461) (lf 29140078370853)) (node (lf 11611185293) (lf 103366625961301253300994070) (lf 3547567) (lf 11611185293))) (node (node (lf 13221798021) (lf 66524279136309) (lf 15504023779) (lf 3539303)) (node (lf 47832446984199) (lf 125908377215173) (lf 139104127393965) (lf 136352864600136)) (node (lf 125906229436549) (lf 1712209) (lf 16577781943) (lf 125906229436549)) (node (lf 16040468655) (lf 53332287348809) (lf 3522857) (lf 16040468655))) (node (node (lf 40133315338245) (lf 33538661785629) (lf 61029808365607) (lf 3219847)) (node (lf 981871590655615122) (lf 118211393167559) (lf 130857723297968) (lf 981871590655615122)) (node (lf 127005338443943) (lf 1728595) (lf 8255135803) (lf 127005338443943)) (node (lf 11879686313) (lf 16846151899) (lf 3522871) (lf 11879686313))) (node (node (lf 3422740499) (lf 4362592311) (lf 66527500755017) (lf 1736788)) (node (lf 10551960982613777367054) (lf 8560262142083443769540) (lf 2023651) (lf 10551960982613777367054)) (node (lf 89464347826477860678565896) (lf 102762974726248130400632852) (lf 1024097) (lf 89464347826477860678565896)) (node (lf 1482805) (lf 139103053766813) (lf 3293515) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 93696104703966975552176150) (lf 1008928926440472734) (lf 3342691)) (node (lf 117110136348821) (lf 12953559217) (lf 16712016073) (lf 126455112319016)) (node (lf 55528088969221) (lf 7449747535) (lf 8121147479) (lf 55528088969221)) (node (lf 1433647) (lf 103367511432038389123694614) (lf 3178773) (lf 1433647))) (node (node (lf 4764917767) (lf 66524279119913) (lf 107598678076773038304280612) (lf 3285391)) (node (lf 118209782210711) (lf 954875284611965060) (lf 1648378493358686254) (lf 125358687682646)) (node (lf 1368103) (lf 44535388905489) (lf 113643491687329514818043960) (lf 1368103)) (node (lf 16040583343) (lf 66526426865737) (lf 3309867) (lf 16040583343))) (node (node (lf 110512261111943) (lf 139101174472891) (lf 108203214782563847118569510) (lf 3408255)) (node (lf 51129237069845) (lf 127008023109831) (lf 958547) (lf 51129237069845)) (node (lf 127005875364007) (lf 6107619411) (lf 68727732019293) (lf 127005875364007)) (node (lf 1466419) (lf 51133398294557) (lf 3260741) (lf 1466419))) (node (node (lf 12013707411) (lf 4228341791) (lf 66527500738601) (lf 1884262)) (node (lf 12953313437) (lf 647245) (lf 2056403) (lf 12953313437)) (node (lf 1044931881915957384) (lf 121510599237829) (lf 794689) (lf 1044931881915957384)) (node (lf 93091568025198314593337364) (lf 139103322218653) (lf 3424597) (lf 93091568025198314593337364)))) (node (node (node (lf 4630814725) (lf 855784546461073558) (lf 15101321437) (lf 3457381)) (node (lf 954862087519248530) (lf 55531042054213) (lf 9150634525732254580904) (lf 125356405981236)) (node (lf 99517413531813) (lf 14966989007) (lf 974903) (lf 99517413531813)) (node (lf 4228243495) (lf 9076798002144061571222) (lf 3440927) (lf 4228243495))) (node (node (lf 11208417415) (lf 12819341499) (lf 130307766132901) (lf 3539315)) (node (lf 963870386419851410) (lf 47834058006599) (lf 131407143362735) (lf 138553498501216)) (node (lf 30239321546759) (lf 15101206735) (lf 136905708339416) (lf 30239321546759)) (node (lf 26941055115281) (lf 123709622509769) (lf 3391797) (lf 26941055115281))) (node (node (lf 24740957921293) (lf 106115557138589) (lf 9076870068535266394278) (lf 1179664)) (node (lf 12684861595) (lf 1035945575865442438) (lf 1007715) (lf 12684861595)) (node (lf 31338833174565) (lf 14295916691) (lf 139105000063196) (lf 31338833174565)) (node (lf 3959873587) (lf 53332555767837) (lf 3375433) (lf 3959873587))) (node (node (lf 7748434236364146507923) (lf 4228243487) (lf 128108608659625) (lf 125354795368476)) (node (lf 15101075615) (lf 1794255) (lf 1126035161941164210) (lf 15101075615)) (node (lf 1532077) (lf 990910679573217476) (lf 3227907) (lf 1532077)) (node (lf 103915996881045) (lf 8265136760400524181660) (lf 3359063) (lf 103915996881045))))) (node (node (node (node (lf 141838207991812) (lf 103366241058964) (lf 6376054815) (lf 3539287)) (node (lf 46731190509573) (lf 106115691307167) (lf 136904835915945) (lf 125354929586206)) (node (lf 105563720745104) (lf 7315628109) (lf 8389566517) (lf 105563720745104)) (node (lf 7315365933) (lf 48934106488855) (lf 3350935) (lf 7315365933))) (node (node (lf 11074117765) (lf 9076653868811560468630) (lf 1859683) (lf 3424615)) (node (lf 47832446984211) (lf 11953940561512800755716) (lf 16980484269) (lf 116561655005256)) (node (lf 125905424130181) (lf 16040845519) (lf 16712130775) (lf 125905424130181)) (node (lf 7449468943) (lf 53332287348821) (lf 3375401) (lf 7449468943))) (node (node (lf 40133315338247) (lf 33539064504349) (lf 1062975421309026468) (lf 3473785)) (node (lf 120409073901723) (lf 56630687948871) (lf 15906709681) (lf 120409073901723)) (node (lf 10846928735012546469894) (lf 15101206729) (lf 8389615675) (lf 10846928735012546469894)) (node (lf 12953460911) (lf 136903762026697) (lf 3408183) (lf 12953460911))) (node (node (lf 113811198713999) (lf 139100905971869) (lf 66527500755045) (lf 1490998)) (node (lf 1302559) (lf 99135754527527676485877768) (lf 679987) (lf 1302559)) (node (lf 89464347826477860678582308) (lf 64327403610133) (lf 909375) (lf 89464347826477860678582308)) (node (lf 12550856883) (lf 123709890978005) (lf 3162443) (lf 12550856883)))) (node (node (node (lf 9798992004) (lf 93694038668630720082395158) (lf 123710025162911) (lf 3408225)) (node (lf 117108525670547) (lf 1581121) (lf 15638241449) (lf 109962437656616)) (node (lf 55528357437477) (lf 15906611405) (lf 2023543) (lf 55528357437477)) (node (lf 15906218149) (lf 103367511432038939215151126) (lf 3383707) (lf 15906218149))) (node (node (lf 4764803079) (lf 35737953558569) (lf 15436906723) (lf 3178861)) (node (lf 10256632915856606773254) (lf 117111478853765) (lf 1957999) (lf 117661971955796)) (node (lf 810742502202318980) (lf 53331750412361) (lf 16577650871) (lf 810742502202318980)) (node (lf 12819226791) (lf 66526963769431) (lf 3162411) (lf 12819226791))) (node (node (lf 40134926016521) (lf 68723570810925) (lf 108203214782563847118798918) (lf 3416479)) (node (lf 981886983952629915) (lf 127008023060679) (lf 130857723101360) (lf 981886983952629915)) (node (lf 100616656707719) (lf 5839167571) (lf 16980599003) (lf 100616656707719)) (node (lf 12953460909) (lf 9224371956933029675162) (lf 3547567) (lf 12953460909))) (node (node (lf 82814444134824463330082835) (lf 4362592303) (lf 66527500754985) (lf 1753174)) (node (lf 10671579287) (lf 7969930299079227113608) (lf 2023635) (lf 10671579287)) (node (lf 128104447385737) (lf 102762974708232082422267924) (lf 1024065) (lf 128104447385737)) (node (lf 29140480991253) (lf 123709890928845) (lf 3342667) (lf 29140480991253)))) (node (node (node (lf 4630585349) (lf 93696104730989123407757334) (lf 1004422578034032798) (lf 3375461)) (node (lf 117110136283269) (lf 106115624304816) (lf 16712016041) (lf 136350717116456)) (node (lf 55528894341157) (lf 7449731143) (lf 8121147447) (lf 55528894341157)) (node (lf 3288719399) (lf 135804653068439) (lf 3211543) (lf 3288719399))) (node (node (lf 10134560903) (lf 66524816023593) (lf 107598678058756990325784612) (lf 3482023)) (node (lf 118209782145159) (lf 1026932878649892996) (lf 16040911055) (lf 136353804124246)) (node (lf 30239724216359) (lf 53331750363153) (lf 136905708339416) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 123709622509781) (lf 3457327) (lf 8781505959783715618958))) (node (node (lf 110512261111941) (lf 139100906021045) (lf 131407277777063) (lf 3441023)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 958515) (lf 10478164998020038606868)) (node (lf 1035923583082487942) (lf 6107586579) (lf 114852565098911132447113276) (lf 1035923583082487942)) (node (lf 3691421747) (lf 68725718605853) (lf 3293509) (lf 3691421747))) (node (node (lf 14161191059) (lf 34638307647519) (lf 57731139051561) (lf 2031736)) (node (lf 15100797085) (lf 181425459019852) (lf 2056371) (lf 15100797085)) (node (lf 1044931881915941000) (lf 121510599237781) (lf 3162371) (lf 1044931881915941000)) (node (lf 93091568007182266614972436) (lf 139103053717709) (lf 3473749) (lf 93091568007182266614972436)))) (node (node (node (lf 9463472261) (lf 1107989974220161190) (lf 15101321433) (lf 3506533)) (node (lf 954862087519248516) (lf 46734143692805) (lf 1941613) (lf 123157516910646)) (node (lf 95119098552453) (lf 16040730831) (lf 7986798679) (lf 95119098552453)) (node (lf 3154436111) (lf 9076770979996205891734) (lf 3490079) (lf 3154436111))) (node (node (lf 13355901063) (lf 12685107355) (lf 128108474179749) (lf 3252619)) (node (lf 963870386419851398) (lf 56630151028807) (lf 131407076245678) (lf 126459138850916)) (node (lf 56628540153895) (lf 14027448465) (lf 16712007896) (lf 56628540153895)) (node (lf 35737416572945) (lf 136904298930391) (lf 3473717) (lf 35737416572945))) (node (node (lf 42333143965709) (lf 139101174472885) (lf 8781695141208057757862) (lf 1277980)) (node (lf 14832345243) (lf 1646665) (lf 1007699) (lf 14832345243)) (node (lf 22542605918217) (lf 14698602707) (lf 139105000063164) (lf 22542605918217)) (node (lf 3691405331) (lf 68725718556749) (lf 3408201) (lf 3691405331))) (node (node (lf 1220629) (lf 106115691405495) (lf 16712016103) (lf 126454307012636)) (node (lf 12953297041) (lf 14631420108) (lf 8121131109) (lf 12953297041)) (node (lf 1532079) (lf 990910679573217428) (lf 3252619) (lf 1532079)) (node (lf 103366241173668) (lf 6510338135) (lf 3408215) (lf 103366241173668))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 123710025195735) (lf 3178845)) (node (lf 46732801187861) (lf 105015911309471) (lf 128108608430249) (lf 126454441230366)) (node (lf 123155906789520) (lf 14027432133) (lf 7852564565) (lf 123155906789520)) (node (lf 11879686309) (lf 52232641372183) (lf 3416479) (lf 11879686309))) (node (node (lf 11074183301) (lf 35737953558581) (lf 6913040483) (lf 3457383)) (node (lf 47830836371463) (lf 117111747322053) (lf 139104127590605) (lf 125357748158536)) (node (lf 99517413499013) (lf 14966972559) (lf 16712130743) (lf 99517413499013)) (node (lf 91277957943850287122137102) (lf 48934106603593) (lf 3408169) (lf 91277957943850287122137102))) (node (node (lf 40134925950983) (lf 35738221977645) (lf 1892455) (lf 3539321)) (node (lf 120409073868947) (lf 56630687883271) (lf 15906513073) (lf 120409073868947)) (node (lf 10847144907794660253702) (lf 14027399313) (lf 1007707) (lf 10847144907794660253702)) (node (lf 11879702673) (lf 136904298930377) (lf 3473719) (lf 11879702673))) (node (node (lf 7674638247921714299016) (lf 139100905906333) (lf 57731273498697) (lf 1572928)) (node (lf 10551816850382935736334) (lf 99135754527527676485861384) (lf 111830139851395718072385586) (lf 10551816850382935736334)) (node (lf 89464347826474012186542088) (lf 102762974726248130400632900) (lf 14093861976347205419070) (lf 89464347826474012186542088)) (node (lf 12282388627) (lf 139103322218715) (lf 3244363) (lf 12282388627)))) (node (node (node (lf 1089541) (lf 93696104730989123407855654) (lf 123710025097375) (lf 3440993)) (node (lf 117110136283283) (lf 12953575613) (lf 136904835899593) (lf 123156577386536)) (node (lf 29139809902597) (lf 1695823) (lf 991351) (lf 29139809902597)) (node (lf 15906349229) (lf 103367511405016791359471638) (lf 3178761) (lf 15906349229))) (node (node (lf 4764852231) (lf 66524279136297) (lf 1876069) (lf 3342701)) (node (lf 10256777031044682629126) (lf 125908377247941) (lf 7449927759) (lf 123159530176596)) (node (lf 1026915284316102788) (lf 44535523123217) (lf 1117028512710705334) (lf 1026915284316102788)) (node (lf 16040452263) (lf 66526426882121) (lf 3195179) (lf 16040452263))) (node (node (lf 9740061023700435124228) (lf 68723570810909) (lf 108203214782563847118798886) (lf 3441021)) (node (lf 981886983952621714) (lf 118210990497927) (lf 130857454665904) (lf 981886983952621714)) (node (lf 127005875314855) (lf 6107603027) (lf 16980598971) (lf 127005875314855)) (node (lf 12953460905) (lf 1810525) (lf 3178821) (lf 12953460905))) (node (node (lf 10134659219) (lf 34638576148511) (lf 57731273269289) (lf 1835104)) (node (lf 10671579279) (lf 8560226109437932765320) (lf 2023603) (lf 10671579279)) (node (lf 792726454291169416) (lf 102762974726246480931749908) (lf 991329) (lf 792726454291169416)) (node (lf 93089501971846011145191444) (lf 139103322218709) (lf 3375445) (lf 93089501971846011145191444)))) (node (node (node (lf 2483200005) (lf 93696104730988573316399126) (lf 1843297) (lf 3391845)) (node (lf 810733704834072708) (lf 1613893) (lf 15638012073) (lf 109963242962996)) (node (lf 55528894275589) (lf 5302181903) (lf 974951) (lf 55528894275589)) (node (lf 4228259887) (lf 9076798002144061571270) (lf 3277079) (lf 4228259887))) (node (node (lf 13355786375) (lf 4228358203) (lf 107598678076773038304034852) (lf 3359091)) (node (lf 819742003734659206) (lf 1026937276964839556) (lf 16040911023) (lf 125359358771296)) (node (lf 25841275035655) (lf 123709085573321) (lf 16712122600) (lf 25841275035655)) (node (lf 1450033) (lf 119311441764553) (lf 3178801) (lf 1450033))) (node (node (lf 110512261177481) (lf 139100906021021) (lf 128108608413863) (lf 3506559)) (node (lf 10478164998020038557708) (lf 963883583378350214) (lf 974931) (lf 10478164998020038557708)) (node (lf 1035927981531652230) (lf 14430150867) (lf 139105067180221) (lf 1035927981531652230)) (node (lf 3959857203) (lf 53332555767885) (lf 3342661) (lf 3959857203))) (node (node (lf 10403111059) (lf 4228309039) (lf 66527500509225) (lf 2064508)) (node (lf 12953313425) (lf 1695949) (lf 1859763) (lf 12953313425)) (node (lf 163831125229612) (lf 119311307415701) (lf 3187075) (lf 163831125229612)) (node (lf 93091568025196665124454420) (lf 139103053717661) (lf 3490133) (lf 93091568025196665124454420)))) (node (node (node (lf 10000343173) (lf 1107989974220161174) (lf 15101305049) (lf 3539301)) (node (lf 1237015) (lf 55531042086981) (lf 1639378441399271468) (lf 126456051843126)) (node (lf 125905692598437) (lf 14966972615) (lf 7986798647) (lf 125905692598437)) (node (lf 7449468967) (lf 9076798002144061472918) (lf 3522847) (lf 7449468967))) (node (node (lf 13356032135) (lf 9224227824150620029082) (lf 1062977070778040516) (lf 3375481)) (node (lf 17044376608787) (lf 56630687899719) (lf 16040960233) (lf 136354743648356)) (node (lf 56627600613383) (lf 123709085556937) (lf 2056315) (lf 56627600613383)) (node (lf 11215908654132681342992) (lf 136903762043081) (lf 3506485) (lf 11215908654132681342992))) (node (node (lf 1171471) (lf 139101174472877) (lf 9076843046387410583718) (lf 1294366)) (node (lf 12684861589) (lf 40136939708425) (lf 1007667) (lf 12684861589)) (node (lf 26940786663433) (lf 14430134419) (lf 139104999932092) (lf 26940786663433)) (node (lf 12282405043) (lf 51132995575837) (lf 3457353) (lf 12282405043))) (node (node (lf 46731190509587) (lf 106115691405471) (lf 15638257865) (lf 92369580261406)) (node (lf 15100780689) (lf 6241787981) (lf 8121131093) (lf 15100780689)) (node (lf 12483674284) (lf 990909030104334484) (lf 3260675) (lf 12483674284)) (node (lf 103366241173652) (lf 6510338079) (lf 3424599) (lf 103366241173652))))) (node (node (node (node (lf 1204357) (lf 31339772698647) (lf 123710025195679) (lf 3277149)) (node (lf 46732801122309) (lf 105015642808479) (lf 16712016101) (lf 138549069316126)) (node (lf 1351717) (lf 14832738501) (lf 7852564533) (lf 1351717)) (node (lf 12684992677) (lf 103367511432038939215151174) (lf 3449251) (lf 12684992677))) (node (node (lf 13221666949) (lf 31339772813353) (lf 194620404039779) (lf 3506535)) (node (lf 47832447049751) (lf 125907840344261) (lf 139104127590573) (lf 126457259802696)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 16577781975) (lf 125906229502117)) (node (lf 11879702695) (lf 66526426882133) (lf 3457321) (lf 11879702695))) (node (node (lf 22541129293829) (lf 35738221977629) (lf 57731273482279) (lf 3187075)) (node (lf 837756402579759250) (lf 12027664488512367419398) (lf 130857723298000) (lf 837756402579759250)) (node (lf 100617059377319) (lf 15101206673) (lf 1007675) (lf 100617059377319)) (node (lf 106114751766697) (lf 1008925627905638600) (lf 3506487) (lf 106114751766697))) (node (node (lf 1543675923) (lf 1564735) (lf 57731273498665) (lf 1638472)) (node (lf 10551960982613777399830) (lf 119311039013061) (lf 2056439) (lf 10551960982613777399830)) (node (lf 89464347826477860678582280) (lf 102762089264516544363790356) (lf 1024121) (lf 89464347826477860678582280)) (node (lf 837769598330101906) (lf 139103053766869) (lf 3260747) (lf 837769598330101906)))) (node (node (node (lf 1409359877) (lf 93696104730989123407855638) (lf 1008928926708973726) (lf 3514795)) (node (lf 117108525670533) (lf 12953575601) (lf 136904835899561) (lf 125355600674856)) (node (lf 55528894308389) (lf 5436465223) (lf 8121147495) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 103367511432038939215052822) (lf 3522835) (lf 8707709976289488437388))) (node (node (lf 2617434119) (lf 35737953542185) (lf 107598678076773038304280644) (lf 3211631)) (node (lf 118209782145171) (lf 125907840311429) (lf 7449927727) (lf 138552693194836)) (node (lf 1026919682631049348) (lf 53331750395977) (lf 2039929) (lf 1026919682631049348)) (node (lf 12819226767) (lf 53332287332425) (lf 3244331) (lf 12819226767))) (node (node (lf 9740205138888510980100) (lf 106115557187765) (lf 108203214755541699262988326) (lf 3383707)) (node (lf 1286173) (lf 127007083520135) (lf 129757943038128) (lf 1286173)) (node (lf 100617059360903) (lf 5704933395) (lf 2072701) (lf 100617059360903)) (node (lf 12953460881) (lf 68725718605909) (lf 3227973) (lf 12953460881))) (node (node (lf 10403094675) (lf 4228341815) (lf 66527500738633) (lf 1867876)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 2056419) (lf 12819095707)) (node (lf 1044931881915957412) (lf 102762974726248130400518164) (lf 991297) (lf 1044931881915957412)) (node (lf 93091568025198314593337380) (lf 139103322218701) (lf 3391829) (lf 93091568025198314593337380)))) (node (node (node (lf 4630683653) (lf 105015642742935) (lf 12986944728738600517712) (lf 3424613)) (node (lf 954848892909928580) (lf 46734412161093) (lf 136904835670185) (lf 123157382692916)) (node (lf 10773348923201055662084) (lf 14027448519) (lf 974935) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 8191327264458147414166) (lf 3522845) (lf 7449485359))) (node (node (lf 10134610055) (lf 8254906427) (lf 130307766132933) (lf 3391859)) (node (lf 963857191810515078) (lf 1630279) (lf 16040714415) (lf 126458870415456)) (node (lf 56628003282983) (lf 14027448521) (lf 16712122584) (lf 56628003282983)) (node (lf 26941189333009) (lf 136903762043093) (lf 3375413) (lf 26941189333009))) (node (node (lf 900799099506311300) (lf 106115557138605) (lf 9076870068535266394310) (lf 3539327)) (node (lf 10537361557) (lf 1035941177416278150) (lf 974899) (lf 10537361557)) (node (lf 1384489) (lf 14698586323) (lf 139104127525053) (lf 1384489)) (node (lf 3557187603) (lf 68725987057749) (lf 3342663) (lf 3557187603))) (node (node (lf 12013756563) (lf 4228309023) (lf 15638257893) (lf 92369446043676)) (node (lf 15100797073) (lf 1794253) (lf 1728691) (lf 15100797073)) (node (lf 1433773) (lf 121510330671253) (lf 3195139) (lf 1433773)) (node (lf 93091568025198314593222676) (lf 139103053652125) (lf 3539285) (lf 93091568025198314593222676)))) (node (node (node (lf 11074084997) (lf 1107986125593821334) (lf 15101305041) (lf 3359079)) (node (lf 30238650327059) (lf 55531042021381) (lf 16980484325) (lf 123158187999296)) (node (lf 99517145063557) (lf 16040714439) (lf 7986667575) (lf 99517145063557)) (node (lf 4228243471) (lf 9076798001593970114710) (lf 3178789) (lf 4228243471))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 1062977070778040484) (lf 3408249)) (node (lf 32437673631771) (lf 47833655336967) (lf 16040960209) (lf 136354877866086)) (node (lf 56628540203047) (lf 14027432137) (lf 1024123) (lf 56628540203047)) (node (lf 106114751783081) (lf 123709622493385) (lf 3522869) (lf 106114751783081))) (node (node (lf 17043571204103) (lf 139101174472861) (lf 9076870068535266164902) (lf 1376296)) (node (lf 14832345237) (lf 99135754527527676485877828) (lf 811091) (lf 14832345237)) (node (lf 31338833174537) (lf 1744981) (lf 139104060407996) (lf 31338833174537)) (node (lf 12550840499) (lf 68725718556701) (lf 3490121) (lf 12550840499))) (node (node (lf 46732801122323) (lf 106115691372719) (lf 15638257833) (lf 100066161770526)) (node (lf 15101075613) (lf 6241755205) (lf 8121131061) (lf 15101075613)) (node (lf 4094042157) (lf 990910679573102740) (lf 3293443) (lf 4094042157)) (node (lf 99517749035156) (lf 6376087639) (lf 3473751) (lf 99517749035156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0615e83a9070d 0x86610c84ed0441 0xe2a110c1dd0439 0x192c30a46c38696) (w 0xe3c26a83888d8b 0xe3e32785f88713 0x193c2e046c78bb2 0x9d4099820c8d93)) (q (w 0x167c2d7811702ea 0x15cc2bc85750af6 0x31a365c5190006 0xe2a06bc0d700de) (w 0x83a366c4d709c6 0x1b4605386cf83a6 0x1b4e1a583a506d1 0x147c1d280a70719))) (q (q (w 0x13ac1ce46d58696 0x10241648397872e 0x136626c8564873b 0x1a1a36bc4e70ab1) (w 0x1a1e35c86a101f2 0x9f613e828302f9 0x19cc33383c30cd1 0x199c1e2866c8507)) (q (w 0x125c29d46a18ce6 0x17e432785ec8db3 0x1b761c383670db7 0x1b7226cc4d90895) (w 0x1b6c1b546dd8696 0x13f41d383870dbf 0x18d427246e18696 0x18cc2ff46358b16)))) (q (q (q (w 0x1b242db46e38c4a 0x1b9e26f84328dcb 0x188c2c386530ac9 0x1ba632585ee8b0f) (w 0x199c337848d0ce5 0x1bb611481f28dd7 0x17c2377c2cb0735 0xa941bc45f18c82)) (q (w 0x1b8628886e0854b 0x14ea055c5930155 0x13b40fe45938922 0x71e0e3817c8de3) (w 0x66e0cf819b0419 0x1bb20cfc5c10419 0x134c0f645c183a6 0x127c2af41ed83ee))) (q (q (w 0x16c430485e883ef 0x14da269c17505e6 0x52c10f46ed8a46 0x1bd629285368de7) (w 0x157237bc1cd0525 0x13441b746f984b6 0x192c31f436786ce 0x1384219436f8b72)) (q (w 0x1bee131855c89a3 0x157a37ec64b0b71 0x1c061fb86ff8942 0x1c0e2fa860f0b79) (w 0x894382c36b03e6 0x17ca383c50903a6 0xdac384c6190c66 0x794005470b8866))))) (q (q (q (q (w 0x1c3e0a382188e1b 0x1c460fa84e306d9 0x1c122fac60f0be9 0xf5c33a47138a12) (w 0x1c5e24d855e8e2b 0x184c38cc64f0c3d 0x13ac27b821e8e37 0x1c7e2a583ca8e3b)) (q (w 0x5d2390c4e306d5 0xfc437d45b18b62 0x12ee18f84ba8e47 0x14a4167870d043d) (w 0xfc432d42cf829a 0x128c0e484ce8e1b 0x1c9e2b786648e4b 0x16e410785850b85))) (q (q (w 0x13fc2e0822903a6 0x7340b845858a26 0x148429945b9892a 0x199c1d786688e53) (w 0x1cb61fd83868e57 0x1962397c4e303e1 0x18ec2bc47318096 0x1cd600185af0e67)) (q (w 0x1cde129826102f9 0xbcc00187330bc9 0x1ce629085348e67 0x7740ff445588aa) (w 0x1cf628b872c8e77 0x1cfe2f7864b0bb5 0x8943a0c1d30419 0x9940be47438a32)))) (q (q (q (w 0x160c2c0426584aa 0x160e26f842e8b03 0x7f4142818702f9 0x1d160ee822103fe) (w 0x171c3a3c60f0c01 0x1d0e13487428e93 0x14241ec808506d1 0x1d3608381f28e97)) (q (w 0x1d3e08784730865 0x1d461a5851f070d 0xe223a9c3b70a65 0x147c36847558e92) (w 0x1d5e3a482108da3 0xd922efc60f0bbd 0x17c432647598532 0x15ec2bc80028c9b))) (q (q (w 0x67e2c5819e8af3 0x145c1b486db0e59 0x69c149457b8696 0x138c1b4458b8356) (w 0xca4263472d83e6 0xfec1fe86808eb7 0x1d760ee81fa8d03 0x17222d4c5890b51)) (q (w 0x5240be45c98b12 0x16262c485be8ebf 0x5d22dfc73502e9 0x138410645af8b5e) (w 0x17962f282f28e6b 0x176a127c24f02f9 0x940fe47618d8a 0x1d960c381fc8ec7)))))) (q (q (q (q (q (w 0xdaa2eec6330bb9 0x129c21f473f8e7e 0x15d42b980028ecf 0x15d631985a68ae7) (w 0x8f22d3c7570719 0x135c105423d83c6 0x15a4357420b8426 0x14241ec857a8427)) (q (w 0x147c2d344d7810a 0x10c438483688af7 0x8543a4838c8b4f 0x95c12747698a3e) (w 0x1dae2d48162849f 0x10c23b6c64f0c25 0x1da23b7c1f309c2 0x2a3b8c277014e))) (q (q (w 0x1d740fe806d004a 0x1dd61e285928ee7 0x25a3bbc3c50a6d 0x1d74012806d01fe) (w 0x1de60ee824f03fa 0x149413f85370782 0xe3426f844a8ef7 0x19fe07c867e8efb)) (q (w 0x13b42ad843903f5 0x10e629d853709ce 0x1bb23bfc4870a69 0x1d8c3ae47818776) (w 0xf7c1b4476383ba 0x2fc06084d28f07 0x1e16092875c8183 0x14da3bdc77b0435)))) (q (q (q (w 0x11ec29a47878782 0x1405b47898a42 0x1dec10f478b800e 0x10241ca477b83ba) (w 0xd6c20283948f1b 0x2bc1ae839a8f1f 0x114c26747918a56 0x106c1cd44538996)) (q (w 0x1b40fe4793873e 0x1b6c1b440b7816e 0x14141b547958d86 0x77c09681fa8f2f) (w 0x14943bd417982f2 0x1e6632586208ef7 0xb823cdc4df089d 0x120429c479d8d8e))) (q (q (w 0x137c1c84481878a 0x1b4c36d838c8a73 0xd2c28d82bd074a 0x85427183908f3f) (w 0x8521c8c5c50bfe 0x194c2e2856509ba 0x188c31286410c66 0x183c313844e842b)) (q (w 0x1dc426ec60109c2 0x4ec07c865d0daa 0x11b41d085250cc6 0x105429786a1057a) (w 0xf04334834b0a36 0x113a311c3bb0cd6 0x176c31082e102be 0x57e3a786150c96))))) (q (q (q (q (w 0x185629d86230a69 0x109414c83a502bd 0xf7c388415f8a36 0x10ca311c085049a) (w 0x176430982e102c2 0x113c0b0c61f0c9e 0x57c330877b0262 0xaf421285050532)) (q (w 0x121c337415f8a36 0x1854230815f0c3f 0x105429786a10742 0xf0433487810cd6) (w 0x3e432e415f8a6e 0x187a388c0a70ca7 0x189c30fc44f084a 0x1c441c686010c1e))) (q (q (w 0x1a8415e83a108c2 0xd2c28d84150a5e 0x180609d83c10cd2 0x146c1c684dd0ed1) (w 0x57c300866289bb 0x185429b87810cd6 0x1806230861e82bf 0x9dc05384030721)) (q (w 0x189431986530723 0x1806331813b0c02 0xaf430fc4910ccd 0x148c292866b0c02) (w 0x57e30a815f0a16 0x154a10ac2150899 0x190430b45538c9a 0x1856384842e8c03)))) (q (q (q (w 0x18922c3c5870895 0x1e642f746178c66 0x19c40af86648bdf 0x17cc2dd862282bf) (w 0x188e04e821e8b77 0x1862312c5210a6d 0x13cc0fe46198c66 0xf3403d855d0c4f)) (q (w 0x1172326c36506d6 0x86a384c131056e 0x1e240af477b82a2 0x1e662b3867482bf) (w 0x19cc118866104b6 0x1e8e1c7863c8f43 0x157407f83ed012d 0x7f403685670cea))) (q (q (w 0x86c10c84e70ec6 0x198c0ee827f0b16 0x1e961188661045a 0x15741f683f1012d) (w 0x1e9e3cc80050012 0x198c0ee84e703fa 0x1ea61188661045a 0x19d42af83ed0ef1)) (q (w 0x19843ae818b0ace 0x5f411686630462 0x86c10f827b0f4a 0x8b433181dd0f52) (w 0x8623bcc2310cc2 0x19d210cc1dd0ee6 0x1d740c585670ab6 0xe0405b477389ce))))))) (q (q (q (q (q (q (w 0x2bc3c2800a816f 0x1dcc10f80b70cd6 0x864140827b02fa 0x8b433181dd0ef2) (w 0x2de3d282310cc2 0x54a10cc5670ce5 0x107c04b800908a6 0x19d42af80ff07da)) (q (w 0x6140c581250432 0x7740ab875d03fa 0x8b4331827b02fa 0x2dc3d282310cc2) (w 0x80a092c6730f42 0x19d200ec01d003e 0x1b411041858432 0x114e0a9800b0a52))) (q (q (w 0xe411084e70f4d 0x1d740fe802508a6 0x1e843d280b7024a 0x8b4330866303ba) (w 0x55c33286730462 0x11ac35340b782be 0x127c2ad412588ea 0x10cc3b685f888a7)) (q (w 0x109415e8299071a 0x16062c080028edb 0x34c06a80590181 0x34e202839680b3) (w 0xa223b9c04b05c9 0x34407342398472 0x17b42cc836b06ca 0x17e42fe864f0c82)))) (q (q (q (w 0xd2c1d282990716 0x6b410d40d18a0a 0x8840d5821e8513 0x1094226459983ba) (w 0x17f6294877a8bf3 0x88611085990471 0xb8211cc76503fd 0x109422746418e7e)) (q (w 0x1d14110464f857a 0x8860ee81fd0b32 0x157a2ccc51b0c9d 0x2405c464f8316) (w 0x14140b040b98176 0xaf421285990532 0x1e2424386710cde 0x34433740bb88c2))) (q (q (w 0x1404b41618cb6 0x15ac33a473f8012 0x1414311876c8e8b 0x19bc09881590a36) (w 0x1e2424380bb0ce2 0x19a41a584610a4a 0xe8420a86a10782 0x77429285350a6e)) (q (w 0x8cc339822b0cc6 0xe9436140bb816e 0x2ec3c0866a82b3 0x2de05b82330ce6) (w 0x5f205dc3ed06f5 0x1e0a115c25d04a2 0x115a311c509010a 0xd2c3ca47658852))))) (q (q (q (q (w 0x1e0e15e83868ef3 0x19ca2cec5cb0b39 0x19823c2c6610462 0x8bc0af4795816e) (w 0x2de3ca80b70f0a 0x15640afc4ef0885 0x8c0c4812c8f0b 0xe761dc839c8313)) (q (w 0x14d23a9c5230ea5 0x13fc2e047958a4a 0x120629084808b83 0x1b022ccc4650b31) (w 0x141c3a746c18a36 0x16ee28085ba8e9f 0x13621c8c5190721 0x147410a44d98a2a))) (q (q (w 0x1db628d876c842b 0xa2bfc57f0005 0x15f400145778aee 0x1ae2c7806a8007) (w 0x5d22bec5ab02e9 0x16cc0d241758b5a 0x163e2f182f2834b 0xbca2d5c5e705e5)) (q (w 0x17ac17945ad8bd2 0x109e308842685e7 0x13922d9c63709c9 0x192c2d944e58c72) (w 0x69631981a48b67 0x165a2cdc60f0b35 0x172c03545978b96 0x15f6323857c80d7)))) (q (q (q (w 0x15da2c7c6470b1d 0x19240ba45778c92 0x172e31d85ce82eb 0xa2e7c6310ba1) (w 0x18c42d540038c62 0x174630485d28b57 0x16b22bfc6090afd 0xe8c26b45ad8c12)) (q (w 0x174e232876c89af 0x10d22f1c10f0edd 0x13440f745e7821e 0xaac00544d1821e) (w 0xfb41bd837f06b2 0x11d423886a48bd3 0x1bf436284d08bd7 0x14a422e44d18a0e))) (q (q (w 0x17241074609829a 0x9dc11486d08c1f 0x60418084d28c23 0x1b0a318c4310866) (w 0x1082319c511074e 0x13fc34c46378672 0xa541be463989f6 0x191e01281fa8c77)) (q (w 0xa820bcc17903be 0xd3439946498b9a 0x41c219464b869e 0xd9403d84df0406) (w 0x1b143b6c50506ce 0x1c840f8476f8dd2 0x14da3d0c6fd0dd2 0x16fa3d2c523076e)))))) (q (q (q (q (q (w 0x4b209bc137027a 0x7ec0fe80250316 0x1e9e2af855d09e6 0x5e60ef817903f9) (w 0x17e23d4c4f10735 0xa0410e47ab8276 0x2c629581dd0162 0x113a3d6c54d0ab9)) (q (w 0xfcc15247af8276 0x1ece09c82108f63 0x1ed62c7862b0939 0x16d23dbc10702c9) (w 0x8320dec1bd0afa 0x60424e45b584de 0x16d60ec85b48f73 0x113a3ddc1dd03f9))) (q (q (w 0xc422747bd89c2 0x65c0c985f88f7f 0x1eee12d87ba8327 0x14c2017c02f0f7d) (w 0x138410744d589aa 0x1f06212842e8f7f 0x15723e1c25b0eb9 0x96c3e2c20109e6)) (q (w 0x143c212802e8f8f 0xd161a282ec8f93 0x88a3e5c49b0ab1 0x128c096422382a2) (w 0x5600a81648f9b 0x1bbe1aa83b50ddd 0x10d2287c50f0bf1 0x54422c45f9820e)))) (q (q (q (w 0x9fc1494151896a 0xb34059839a8f9f 0x14743d547d18a56 0x1eac189844e8fa7) (w 0x4ec28e842508ce 0x115c0d6817c8627 0x128c277854d08ba 0x156a3d5c55f0aba)) (q (w 0x1d8c09647d58a9a 0x128c2ad47d78eba 0x18a23ecc17d0e6e 0x1ba41b546298b92) (w 0x67e0cf85a28fb7 0x1f761aa83b706f5 0x1f7e0e581c302f9 0xbea3f0c0df012d))) (q (q (w 0x14743d747e38592 0xbbc01082e88f5f 0x191e32381fc8043 0x1f9616680b3072d) (w 0x1dea3f3c3bd0dd9 0x12441e3477b850e 0x191c3e681fa8fd3 0x1f3627384ed0ab6)) (q (w 0xd923f5c3090565 0x8423f6c61b0bea 0xc3c22547ef8282 0x51c10d430f8622) (w 0x1fc627e87788623 0x1f321e1c3c30b25 0x10642ae47f388a6 0x1fde24f85588feb))))) (q (q (q (q (w 0xb823fcc5f506d9 0x81c22747fb8532 0x1c641c3838909be 0xc7416b47fd871e) (w 0x29c31947ff8732 0x1a2c23486909003 0xa421d812c9007 0x15cc2e682a28877)) (q (w 0x1b063cd86c08b9b 0x11623cdc0a702b1 0x1d6222ac45708aa 0x10a421f47598a0a) (w 0xa260d88288900b 0x132a403c3550735 0xe40a948098652 0x130e26182929017))) (q (q (w 0x1b5e24f86d70efd 0x2022406c4f30ab1 0x7403248098956 0xde2032c1af025a) (w 0x145c3bc480f86aa 0x204e14c870a9023 0x2056282842508ca 0x1df240bc7750d19)) (q (w 0x1bd23bec38f0e32 0xfb42af48198782 0x20761a184ce9037 0xd9a40fc61506d5) (w 0x1082410c3af0532 0x18f2411c409066a 0x9a410748258d92 0xde4013837a904f)))) (q (q (q (w 0x20ae23085349053 0x7c2416c3430841 0xaac1bf47038e06 0x484101408f811e) (w 0xdfe04281f08557 0x1572417c25f0abd 0x183c301483184be 0x1dae3b5861c8c1f)) (q (w 0x1872066c0f30199 0xc741cd48338b12 0xedc1cc431d8732 0x16dc0f848358a46) (w 0xec1cc48378c6a 0x148c29a403b872a 0xd541db803a9073 0x166c2e3483b8a46))) (q (q (w 0x148c1dd8532907b 0x210624f843e907f 0xaca421c4870a75 0x1ec2422c49f0942) (w 0x14c23d8c355076a 0x8ec2ae484788ea 0x212e12e855c9093 0xea424c849018d)) (q (w 0x83a426c4e709e2 0x16ca41ec0e7107a 0x74c0f8484f83a6 0x214e12d81f690a3) (w 0x14c23eac49f0fa9 0x1c7a42ac4fd074e 0x1c0c1b5471f880a 0x215e01d800a8e07)))))))) (q (q (q (q (q (q (q (w 0x14ea42cc4f10ab1 0x124429a485b8926 0x217e249853490bb 0x13220b9c10702e5) (w 0x132218dc4cf0636 0xaa44074861896e 0x203e1ad83988553 0x1dfa431c63f0a61)) (q (w 0xf343e548658a4a 0x7ac2d94867885e 0x21ae1f6837890d3 0xad2436c14d043d) (w 0x21be17480210612 0xad20e3c1bf038d 0xb821bbc02706ee 0x166415e887182b6))) (q (q (w 0x1bbe29386ee90e7 0x61c43ac0290255 0x50a0c3c43f087a 0x50e225844f033a) (w 0x6761f2835b0e3d 0x1c7e19a833d05f5 0x5b2366c6cd041d 0xa9200dc0230036)) (q (w 0x1d1c0ac402387d6 0x147c36880a70b8e 0x174e1a585d2854b 0xaf42cc86e30711) (w 0x1bce05986f290ef 0x14c243cc2990865 0xc24158487b8a1a 0x21fe114853090fb)))) (q (q (q (w 0x1c5a440c3c50a75 0xa41584883847e 0x12841a084ce910b 0x222612f8452910f) (w 0x222e1aa83b30175 0xdda380c25f0e01 0xd5441a4377860e 0xaa61da82a8906b)) (q (w 0x1f221dac4630a1d 0x148422a450f88c6 0x1dee294877a88ab 0x1bca3e4c51110a9) (w 0xefc2f446f38a56 0x179e28385e68bd3 0x1e822e9c3a50ba5 0x14443f847a18a12))) (q (q (w 0x1df628d877c8fe3 0x1ff22f1c5070bc5 0x1c04d47fd8a3a 0xbe420840998132) (w 0x13a422f409b881e 0x8cc32f440f88b6 0x104623387d28467 0x1fc222dc5050ba5)) (q (w 0x11c435d445f874e 0x4643e145d388d6 0x1400487e08fa7 0x43c28384328fc3) (w 0x189c37d47f1884a 0x2461fa809104c6 0x199a092c1251005 0x21a41b547318e62))))) (q (q (q (q (w 0x19c01785be9007 0x7cc0f78195046a 0x16243a0821102c6 0x14740e985c90b52) (w 0x5fc0f742358276 0x16a42c4823502c6 0x58a0bfc13b03a6 0x119c0c981a1033e)) (q (w 0x64e208813b0a3a 0x5c01780670afd 0x1b240f984330422 0x16942d186fd0d8a) (w 0x147421281d30a0e 0x5e09d8467021e 0x16240bf800f03e5 0xd3c272417f83a6))) (q (q (w 0x1ee42bf82a10a82 0x18c400982dd0602 0x5fc30e84330862 0x5c0b281630056) (w 0x16c42be85d10c56 0x119c22783130a0e 0x64c212851d0276 0x139200bc10f03a6)) (q (w 0x13920c9c54906a6 0x172c2a182a10c96 0x67e18085e50f6a 0x13942b9834d0c91) (w 0x5c0cf85490326 0x10c416e83010302 0x141c0bf861d0866 0x59401581630626)))) (q (q (q (w 0x147409d8467089e 0x4540f9417f884a 0x67e27385348327 0x4b407080070199) (w 0xfa437d40cd8312 0x17bc2cc40e18a96 0x18644398432846b 0x17b42f987190bba)) (q (w 0x10941d2834b0eb2 0xc242af42a18a0a 0xd4e1b981fc8603 0x10f421f83071109) (w 0x1e52272c49f0dae 0x20cc21945418926 0x11322a1c50703e6 0x6560cb81950e6a))) (q (q (w 0x112e21282bd0895 0x98625182610abd 0x15261a183bf0841 0x172e28d82bd0719) (w 0x76e05181db0421 0x174631987a30f91 0x21aa2f7c5670d71 0x1b142f1462b8766)) (q (w 0xcc01a83968c63 0x9dc053820a806b 0x19cc1db866a8c93 0x1bee2a086628d73) (w 0x5162bf85a10289 0x19a239ac7950cc5 0x5f235cc52f0d72 0x13cc2a6821f028e)))))) (q (q (q (q (q (w 0x15cc2c647a389ce 0x204e21288128f73 0x2156250833f098d 0xfde1fb83e905f5) (w 0xe62423c231108d 0x22361ae852b015e 0xd0c447c49f099d 0x159c2b686750cda)) (q (w 0xc0618383009123 0x21fa449c10f03e5 0x14c005487f8a26 0x5c400f816e80a7) (w 0x2ae2bb80aa803f 0x2256284824706fd 0x21b244bc2970e65 0x1ba4396486d8a52))) (q (q (w 0x1cb6322863f0b12 0x10f243dc10f10f6 0x4ec3a042e785ce 0x123624688809133) (w 0x2206116813b02cd 0x7bc1378183002d 0x1bf428a81d31132 0x10c42d187190d92)) (q (w 0x109408785a50d8a 0x202c10e401788ce 0x1dac21845a38436 0x202e00b81628ed7) (w 0x197a44dc0270561 0x1bc005489d816e 0x120c39c406f804e 0x18ae1aa862a8907)))) (q (q (q (w 0x227e1f683551051 0x202a38ec71d0731 0x119c09d810f0a0e 0x7540eb81369017) (w 0xb1c2c085d6826f 0xb1e14c87f083ab 0x13a2ebc2bd0d81 0x1ef4106404f8f72)) (q (w 0x1ee62e487190d83 0x175a3dec4ed03f5 0xb5a2ebc38f0e32 0x11b4150403d807a) (w 0x10c4083816e8543 0x43c28381ee9143 0x2296012812a9147 0x10ca0b9c04102e5))) (q (q (w 0x20ba088c111053e 0x2a42bc48a787e2 0x6640d0844c9153 0x68614c86e68333) (w 0xf82373c10b0b61 0x1e9a2d5c5ab0c0e 0x9404b48ab84b6 0x223a012c7bb0f86)) (q (w 0xb742e6488f8912 0x91c0f640138026 0x60c24e48ad821e 0xd0c174418383da) (w 0x22ac33a42e988fa 0x1c9c2b3842d0cc2 0x18fc3748369079a 0x13f41d3834b0f92))))) (q (q (q (q (w 0xf344298798893b 0x15bc332866f0cc2 0x1f2431f86e906d2 0x214e1a583a709fa) (w 0x4ec2e6801902c9 0x1cca009c013057a 0x214a457c29b0572 0x15b4336449d893a)) (q (w 0x127624e80b710a7 0x22c613d827f02f9 0x126c2fc48b3843a 0x1cca2fcc55f0f8a) (w 0x22d604183d107ba 0x198a007c00f0029 0x6dc2d740158f76 0x1eee329866c836f))) (q (q (w 0x1ec39380151002 0x18f41c781e9093a 0x17ba45bc7990f92 0x8cc116869f002a) (w 0x127403d88b7016e 0x8fc0fb423383d2 0x17be1198660893b 0x60e08781830bc5)) (q (w 0x22bc12f83d10cb5 0x60c33782a303ee 0x16242c085d50c5a 0xe1c01886c50c8a) (w 0x1744288863d071e 0xdac17f83cd0a9e 0xd2c1d384fd06d2 0x60e3e4863f0dd2)))) (q (q (q (w 0x19ba2eac0a10ca5 0x43414f81ed093a 0x19142c485d50306 0xda41e6836b0ba2) (w 0x1ba41a583a709fa 0x196a0c1c7c90c7e 0x60c042849d81fe 0x74c08486ca8307)) (q (w 0x17bc0c187268ba3 0x174608785d08307 0x60e3cc81830cd9 0x60c05b82310d2d) (w 0x5433041838466 0x60e2b68182802b 0x163c2e782b90545 0xbfc1f086050c0e))) (q (q (w 0xf6c1e785e48463 0x6de0dc81b68467 0xda41b582ff0b99 0x83411b86348373) (w 0xa8e079865c846f 0xf3e042866d0cb6 0x163e084824903d9 0x173615f804505c1)) (q (w 0x10f22e7c13b08a1 0x1f445a45d589de 0x10a423b843c8bdf 0x5742da81b68c0f) (w 0x8da027c579009e 0x19c055415d83b2 0x2ae3dd866480cf 0x55c0c183fb0806))))))) (q (q (q (q (q (q (w 0x6de32f81838ade 0x172a035c0bd00d5 0x109421842378db6 0x18b615f838c8b6b) (w 0x19823e4c4250865 0x18b2457c65b010a 0x125440e462d8152 0x7040e4817c916f)) (q (w 0x726090875c8383 0xa16143828502f9 0x19a0a1c4250285 0x6a439b4287810e) (w 0xcfc42a855b099e 0x125426641a98942 0x75c035433f8686 0x1f3c13d817c80d7))) (q (q (w 0x96c0e681d78526 0xa7c399475d8fa6 0x21560ee886c8e67 0x121443684f50c11) (w 0x199400a8674890b 0x22e624d8430802b 0x1eea33fc67f0d35 0x22ee332856d0806)) (q (w 0x16e245ec07b0029 0x2c333858b00a2 0x46408f80d102fa 0x196c0ef81e10cde) (w 0xaac1018277014e 0x96c3dd80ff03fa 0x159c45e866d0cea 0x22ec2b6851100f6)))) (q (q (q (w 0x189c37c40d1836e 0x126c2d341df84b6 0x156c21282ab879a 0x21543d186710df2) (w 0x724083806d0cde 0x3fc3e187d3004a 0x19b433a866304b6 0x13f41a5801506be)) (q (w 0x159c2b681b7074e 0x1ccc337401581a2 0x2f4030805f0393 0x39c074836b03ee) (w 0x1ba41e683dd07a2 0x180c2fd88110b3a 0x196c4008277014e 0x3fc12d87bb0cb2))) (q (q (w 0x5433686750202 0x13f41a580d10ace 0x199445d856d074e 0x122c09740158cc2) (w 0x225a02fc16d02e2 0x143c0a140618536 0x52068c66f0ce2 0x9240fa40158ade)) (q (w 0x1c2c21a84e10f6a 0x17cc30c85f70b12 0x15bc05540e786d6 0x18220a1c40307f6) (w 0x13d643684f508fe 0x19b4287c0f90cc9 0x22bc07f86648b4f 0x45407345b983d2))))) (q (q (q (q (w 0x12542bc88910cde 0xf741e886670bca 0x196c05082bd0586 0x3fc0e6865d0ce2) (w 0xc4332850f09ea 0xadc1c78633013a 0x16e41b586e10bda 0xe9c27e834b0ade)) (q (w 0x198c2b38143002a 0x1752073c56d0cda 0x17563fb848b093e 0x28424f82c30391) (w 0x125432e881d0ce2 0x199c2d381cd09ea 0xadc04e84150cea 0x175433741c98062))) (q (q (w 0xf3414c86098cea 0xed43384627852a 0x5ba0a6c131029a 0x5341dac01f025e) (w 0xcfc21687250956 0x185c0e684950686 0x19d433386650c12 0xe9c28886c30bfe)) (q (w 0xb3c242463383d2 0x185c0a680d1003e 0x12ac1c385a10bfe 0x28405281c90afe) (w 0xf44216829f067e 0x18240e684950cba 0xd2c33385a7093a 0xbfc0c183a70a22)))) (q (q (q (w 0x18cc332809d082a 0x189c00a83cd052a 0x50c2b380e70ade 0x2282050c66310a6) (w 0x19bc24d814d084a 0xcfc448881d0956 0x19c415e8667092a 0x18641c382b709ea)) (q (w 0x17cc04e838f0e32 0x16e41b4845f0bda 0x15b4332866d039a 0x2840a184fd0ade) (w 0xd2c28883a7002a 0x2aa050c1b70cc6 0x15bc32285c90c22 0xe9c27e887f0ada))) (q (q (w 0x154a00ac0a1002a 0x28631183df049a 0x2962e586e30b31 0x1b62068c6e30b95) (w 0x22cc11040e7878a 0xdaa0a1c1dd0472 0x1d9a0a6c6e900c2 0x12d422c411d823a)) (q (w 0x6de14e85aa8307 0x152c0e4c4a105f5 0xa7625b84ca8443 0x8de1a582370eb1) (w 0xb3e24f848b087d 0x10ca17fc4a702f9 0x207a1e2c5050fda 0x12ac3ad442d8a0a)))))) (q (q (q (q (q (w 0x116615e844b05be 0x21f222fc5c3041d 0x7fc220843f004e 0x1372013c4e909da) (w 0xaaa220c2c50282 0x156c37c810700f6 0x139c3de86f1084a 0x120c29a825b0d6e)) (q (w 0xaae35a869f0a0a 0xd920cfc19f0df1 0x219c1b244858c2a 0x1b6c31644a78a0a) (w 0x1e7226ec34b0eb2 0x13d628f862d057e 0x13622a9c1230561 0x17fc3a386170caa))) (q (q (w 0xb0c20084ad070e 0x5437d86728587 0x48401385348b43 0x126c24245a7891e) (w 0x1c6414c842508b2 0x1d642f985dd0bda 0x5433944598696 0x17ec2f787da8b57)) (q (w 0xb0c22c85cb0882 0x147c1a586710cb6 0x16e613482990a0a 0x22d41e687cb0859) (w 0x196c161842508b2 0x16e405180a90ce2 0x9a428f834b0532 0x124c24186670a0a)))) (q (q (q (w 0xe041e387230742 0x217c273885b06be 0xb6c350442d8cde 0x10b642d8015085a) (w 0x13a42168121059d 0x16842d5874510be 0x19941ef849c885b 0x141433884590cea)) (q (w 0x169c333866f0a3e 0xe84241835f01ce 0x10b433684930a76 0xaaa2d0c5a10b56) (w 0x96c0cf8453083a 0x217c33283a109ce 0x10b42d0849310b6 0x216a155c5ab0696))) (q (q (w 0x1b64333442d8742 0x19d22d0c3a1074a 0x182615585b98ad2 0x41416c80550689) (w 0xddc1fc827d05f2 0x37c18584a30fc2 0xa4c2ad86f108a6 0x67c1e384e704b6)) (q (w 0x216c42f8665039a 0x15c402ac4830926 0x182420a838106be 0xaae33085ab0556) (w 0x15340be875f0305 0xb9c26742d989de 0x17ec374880285cf 0x14241a585cb08b6))))) (q (q (q (q (w 0xc2e2128299074a 0x16cc1b581eb0865 0x7ae28486e90d8a 0x1c0a1a2c1150e0d) (w 0x15ac33243778a12 0x123c3ca43f98cea 0x146c28f869c8867 0xf7c249845888b7)) (q (w 0x19b428480ff0cb6 0x1826350885a88b3 0x116430ac4830ce1 0x185222cc0150c12) (w 0x196a22cc4590a36 0x216c2d5461587be 0xfe422c82aa8c4f 0x4ba22cc5690b56))) (q (q (w 0x41c0fa4633803e 0x126c2c4843f0d3b 0x188c12680a10bee 0x74c07f88af0cb6) (w 0x14240f4834b0cc6 0x124c29a84e90866 0x15a4337853f0cda 0x11642d583f90556)) (q (w 0xf1c42d40a18cea 0x2841d0862687f3 0x1b2c00882e08143 0x91412085c90bba) (w 0xdac1bb85f70be6 0x8940e985090e0e 0x6e400c836a8023 0x142437e86e903e6)))) (q (q (q (w 0xdac0db83688373 0x142437e86e9112a 0xe3400c8230836f 0x22540f9836b06d2) (w 0x171c37e86e90e8e 0x14241a5820f0b86 0xa7c1a2420f83a6 0x90630786c28463)) (q (w 0x117a08ac1150b7d 0x10041ff8269036e 0x91611281d30696 0xd161f283ef05f5) (w 0x10ce0a082c50af5 0x11660e98225104d 0x147c1ff8269041d 0x704430420f844a))) (q (q (w 0xc6a12ac25504ca 0x127c12a87d50382 0x128c0eb42558916 0x91410741d7839a) (w 0xfec20183ce841f 0x29c1e742458556 0x74c11282690482 0x145c2d585410cc6)) (q (w 0x9162b882450556 0xb8416f83310099 0x16042ed858d05e6 0x4411881b70ae6) (w 0x4611281d300c2 0x83c05480a3070a 0x55c1a5840107fe 0x145c050854f0556))))))))) (q (q (q (q (q (q (q (q (w 0x11243a1404d848a 0x172432a85b30aca 0x180c2fd87470a8a 0xaf416187510022) (w 0x15040268662836f 0x1c343d5404d8b56 0xadc1bb823f048e 0x19b42a7801100c2)) (q (w 0x109a008c22503a6 0x20dc14d82990b02 0x196a107c50906ee 0x1514107824701e6) (w 0x642b98604841f 0x7cc1b5836907c2 0x17ec2c486e9112a 0xbc415c87510c06))) (q (q (w 0x19c4290820f0022 0x153c28481570696 0x124c33682450142 0x90405180a90b56) (w 0xa9432e851703a6 0x6dc155822504d2 0x9a412080a90146 0x150433181d3044a)) (q (w 0xaac28481570696 0x16ac12285170a9e 0x1822008c04d0142 0x15c400885ab002a) (w 0x1ba436284a68023 0xc2c2fd853d0033 0xa6428d834b0b96 0x14f4253404d884a)))) (q (q (q (w 0xa6437486c503d6 0xb6c1fc40a1884a 0x6de20a838106be 0x114c167823f0d39) (w 0x17dc2c484e909ce 0x222432d88af0e96 0x74c28481e90696 0x1d340b741eb89ce)) (q (w 0x15842268131040e 0x18d40e98509039a 0x17dc2f685890e32 0x22bc1ec874b0ef2) (w 0x14240f4834b0cb6 0xfec15581d30a3e 0x1440294207884a 0x37c25d807905da))) (q (q (w 0x133405c81b101b6 0x73419b80f10526 0x126c2428051852a 0x15742ad83cd07ee) (w 0x19bc212820704be 0x139c27584ed03d6 0x199433384970a6a 0xd2c1c081b70ce2)) (q (w 0x81424182ab0a12 0x14bc30440538df6 0xf44035814c81b7 0x110416186030bf6) (w 0x29c13b86d50f3e 0x196c45780f90cba 0xaac28481e90696 0x120c33882bd0a3e))))) (q (q (q (q (w 0x36c332866d01fe 0x5fa029c6fb00a6 0x16dc14f806b8e32 0x109400b81f30a86) (w 0x89c0e98509021e 0x17d41ea836881b7 0x7c41bb85bd0026 0x89c0e985090696)) (q (w 0x58c08685d08027 0x4c11f8293036a 0x226439e826704de 0x6e42e185a50bf6) (w 0x145c1a580a30152 0x36c113813b03a6 0x37e3ab838a8027 0x5940bf8629009d))) (q (q (w 0x74c087880b002e 0x2222027c2270276 0x1bac29a814d89ce 0x13c457852f0cde) (w 0x28c0548013010e 0x197c09d822701be 0x14240f4834b07f6 0x1a2a009c1d30a2e)) (q (w 0x1baa06fc013102e 0x2a421941b581b6 0x6dc02786ea836f 0x89c0da808700fe) (w 0x4c350853b01be 0x1424029852f0696 0x1dfa009c1d30a2e 0x13e33b868f029a)))) (q (q (q (w 0x89c2e785631131 0x17240508617009e 0x1cf430185fb0bfe 0xaf428b834b09ae) (w 0x4ec3b887ba809f 0x4c15e804f0cbe 0x4e0e980530696 0x142408782990e09)) (q (w 0x37e3c48670809f 0xafc2bd40138026 0x4c33241398272 0x14d423d86708027) (w 0x10543f4414d8a4a 0x6de1c081b586be 0x22bc0db80ff0cd9 0x149429a853703d2))) (q (q (w 0x6d429b41b78cc6 0x6d61c085250a6a 0x6e6284810f1025 0x1a840dc877f0cdd) (w 0x14dc0a681b7036a 0xd2c32f86630a4a 0xccc3b9414d8a5e 0x4c029814c836b)) (q (w 0x16a403540138cca 0x43c218861d0c26 0x572035c1d3084a 0x1bc442e414d8d92) (w 0x576330866704b6 0x1fca0dbc85d0ccd 0x96c0db81b989ce 0x6de00980530cc2)))))) (q (q (q (q (q (w 0x7ae12d841d0f4d 0xe0429b83c70efe 0x198412d81b905b6 0x4c029835f036e) (w 0x1b410f40138cca 0x1384385405382a6 0x14240878299009e 0x6de07c8682809f)) (q (w 0x9020dcc25b0f99 0x178a0f9c40304ee 0x17dc2f985890c32 0x86c2c585a2840f) (w 0x9162c481ec841f 0x91e0f688830bc5 0x4a152c509109d 0x148433842bf9056))) (q (q (w 0xbc612e812e85db 0xf341fb805106c9 0x1d2c32d825f0aba 0x9f2028c34b0702) (w 0xbce2ad82930946 0x7d40c881130229 0x22bc179823f0456 0x29c051865d01e2)) (q (w 0x1cf41c58547058a 0x17b42c4838f0c6a 0xfec0e680510bee 0xd7c0f481d3078e) (w 0x13ac273834b0702 0x1414290850b09da 0x197c3318425082a 0xbb423384610a76)))) (q (q (q (w 0x14615f85250026 0x197c02880550cc1 0xd7c20a82ed08ce 0x14615f80130702) (w 0x119402ac6a10a75 0x118429780510ce2 0x14615f85210026 0x10fc12e825b10e9)) (q (w 0x127c2298115887a 0x55c27484e70cde 0x73417342c588c2 0xd7c1e3866f093e) (w 0x14ec20a84e90702 0x4c23082c50cbe 0x1392162c051057e 0x19bc29d86a105b6))) (q (q (w 0x14bc1af8051058a 0xafc274801308c2 0x1a5c3ba86948027 0x4e009866480a3) (w 0xafe17086c70ea1 0xc020f9c0a703e5 0xa443a82b104ba 0x127c23b843d087e)) (q (w 0x74c0f942c58852 0x16aa173c51f03e7 0xc0415842ed8026 0x19ca18dc1290617) (w 0x12cc17d40138026 0x72c22984c90a96 0x10f4153887504ba 0x19bc214849f087e))))) (q (q (q (q (w 0x72e230865f08e2 0x75c331822903e5 0x207419f84b50456 0x7342b6866d0f76) (w 0x199c0e584610a22 0xbb400981e90ce2 0xbec19b84ce8397 0x10f42a587df054e)) (q (w 0x127c22987d509de 0x7cc238866e83e7 0xcc623086670cbe 0xe1634c84710d11) (w 0xcc6009833105d9 0x127c3ef84b50991 0x94412d83850456 0x4c17684610662))) (q (q (w 0xf9437c43318396 0x12d40be82fb0a9a 0x221c19f87250966 0x199c2b6866d0686) (w 0xbb42308661039a 0x72e19881cb0026 0x19c2198c25b0cc1 0x96c18d41cb8396)) (q (w 0x127c162843f087a 0x1184092868f0852 0x48c185843c8637 0x19bc21482cf093e) (w 0xc6c338846106be 0xd7c16d847508de 0x132424f866e8247 0x19c40e6822b096a)))) (q (q (q (w 0x11d4237831b0246 0x11841af81cb05b6 0x5fa091c01305da 0x1b142ba86170222) (w 0x109428285c30b8a 0x19ba088c1d3021e 0x54230866703e6 0x48c009801508c6)) (q (w 0x19bc0e388908397 0x5423086670cbe 0x118c23581cb04a2 0x72e0918013002a) (w 0x16606a805b00b1 0x72c00984690029 0x153411e40138246 0x16e24481f2802b))) (q (q (w 0x15a06ac343111d 0x12d419f41238066 0x7ce0a383b48397 0x1b143ac83cd0bf1) (w 0x8f614c85050dd2 0xa4c167c7d50fbd 0x49e12d81271162 0x2142009c0130cc9)) (q (w 0x1ca433942ed8452 0x15c4009430b8d42 0x4c2b8830a8637 0xe1618d866c8617) (w 0x5f21dac3e90ab9 0x13bc2a68455096a 0x128c0be43c78946 0x15340a8855f079f))))))) (q (q (q (q (q (q (w 0x1aa20a8c55d09de 0xc2e185847b08fa 0x60c0d3c1a70991 0xc6c35043d5896a) (w 0xf8630f85250a66 0x119c088c1111131 0x8bc331867104d2 0x14618d805087d3)) (q (w 0x69a1fbc4670b69 0xfa400941a7835a 0xc2c1f0866f08b6 0x114a028c67300a2) (w 0x127c27384e9030e 0x1440c3c77f090e 0xc6c34640518ce6 0x144349868b0eea))) (q (q (w 0xe1c201828680a3 0x2842ed85fb0b9a 0x11ec33882bd009a 0x11cc02782990f2a) (w 0x814009822f0696 0xfa2026c66f0a2e 0x13e00985170e72 0x145c027847b07d1)) (q (w 0x19bc0288013009a 0xc04442404d8cc2 0x114c277843d087e 0x132027c487093e) (w 0x136339865f030e 0x36a028c4771009 0x103421040a188ce 0x153417f40db866a)))) (q (q (q (w 0xbfe3a4838a850f 0x9942ae82870abd 0xc2e28d8782850f 0x9042fd84e10031) (w 0x147c14c834b02b2 0x5661f882868033 0x4e2084c10903dd 0xecc44f41398152)) (q (w 0xa1e23387f08483 0x21fa0edc51f03b5 0x146422c438789fe 0xbb627f82ec87c3) (w 0x112a0c9c5070325 0x11ac44043e98a36 0xb1e23982c687f3 0x1c72213c4ff108d))) (q (q (w 0x147444c44338a56 0x112e113880a887f 0x8da22ac51f0c59 0x11ec1e34237874a) (w 0x1166284872c878f 0x5a22dc51b0bad 0x147c26e4017844e 0x1106054844088bf)) (q (w 0x1392161c5150585 0x4fc0ca446b890e 0x125e282870a832b 0x1aa242c5050909) (w 0x1194439406b88ce 0x5fe087817e894f 0x10dc41483c30565 0x13ac1bc83090a76))))) (q (q (q (q (w 0x139c1f685590782 0x11941f443098f0e 0x10de113843e87d3 0x5a150c2990541) (w 0xe9422f40178a0e 0x65628e8194887f 0x5fa035c50700d5 0xa643cb417f844e)) (q (w 0x1dfc274846a88bf 0xd2c11a845e88d7 0x98c1f887a6846b 0x5dc00480528993) (w 0x1d8c0fe87d7012e 0x1082029c1dd0a4a 0x152203c40707ca 0x199c00984910ae2))) (q (q (w 0x20540ad8234899f 0xaf4320415b8696 0x19c414c850502b6 0xd7c23587890cde) (w 0x1e5423082db0696 0x4ec11a415b8cc6 0x56c3c486710cde 0x197c16d835f08d6)) (q (w 0x1184008415b899e 0x157c2a683ce846b 0x99613283cf8aba 0xcde19b84b70999) (w 0x4c11a831b00a9 0x8d439a405582b6 0xfc413242358026 0x22540a2865b0322)))) (q (q (q (w 0x74c11282310146 0x19841f0874308aa 0x17b42e48589071e 0xd2c22f84650bee) (w 0x51611a801302ae 0x17d42ea83cd0da5 0x7c41bb85bd052a 0x894284804f047e)) (q (w 0xd7c330866f03a6 0x51416d80130696 0x15411a83850022 0x19c2027c01302b6) (w 0x19bc009801108ca 0x13c2d38483028b 0xd7c0ad805505b6 0x15613b86d0809f))) (q (q (w 0x18841058383089d 0x131a0adc51b0b86 0xbec06d84b70aae 0x19b206dc343080e) (w 0xe8c1d286670eea 0x1cda027c673009e 0xd0418084c7096a 0x14421e81290562)) (q (w 0x4a624f84770852 0x8c62fb87b90bd9 0x19b211ac629089d 0xc6e336831b0746) (w 0x199a129c25302f1 0x19ba1bbc5250eee 0x4c43388377014a 0x1e2c142877b0436)))))) (q (q (q (q (q (w 0x8e4096809d02fa 0x77439d814304a6 0x1ec1a583810a4a 0x296026831b009e) (w 0x1f142a6818b0199 0x1c8c13180e10abe 0x29433140cd87e2 0x170c3df8484814b)) (q (w 0x156c11e83cd0936 0xf52070c2990aba 0x10742ae41438aaa 0x186420e85f88473) (w 0xa6428287590be6 0x157c18681c884c7 0x152c13183cd0bde 0x19bc32d86250472))) (q (q (w 0x1ec06684810cce 0x76437383c48473 0x21c41e241d989c2 0x60c2078423056e) (w 0x17740ec820d0262 0x1d642fb85f30b92 0x12d40c8829908e6 0xafc07b87308307)) (q (w 0x60c2f782b90802 0x2a42bf82390e6e 0x4c134851f0696 0xa64239847b0a42) (w 0x196c03e80830cde 0x33444e84810cce 0x1c241c641d980f6 0x170c2fd84ef0416)))) (q (q (q (w 0x147c1a5823d01c2 0x10fc2bf818281c3 0x13d20c1c51f0696 0x13bc0a14239808a) (w 0x8e42f784010032 0x76407087370306 0x11cc14c808300fa 0xd2c23d866f0cb6)) (q (w 0x14840098269113a 0x1ec06684810cce 0x100c05381608033 0x120433380190cba) (w 0x197c00982690a3e 0x1daa00cc07b019a 0x8042ad81070936 0x1cda03ec4ed09ce))) (q (q (w 0x19640dd807d01b6 0x14cc27381a901ee 0xbfc324407d8922 0x36e28f8403014e) (w 0x1a8406d807d0cb9 0xb0c2f782a10cce 0x119c212813b0882 0x19bc32d86710a0a)) (q (w 0x294134865f0032 0x13c03d834b019a 0x4c18d889d082a 0x21943314019809a) (w 0x2962468666809b 0xd7c05282db08d5 0x44200cc0190636 0x119c1bb866304ee))))) (q (q (q (q (w 0x120407986710cba 0x19bc33088af0a2e 0xe9444e865f0cce 0x33600c831b009e) (w 0x29c26384ab0429 0x10bc32e849b0806 0x1b141a1849100fa 0xd841b1826902b6)) (q (w 0x1ec0f4815d0cca 0x1bd4331813b084a 0x120433884670742 0x197c33783a50cce) (w 0x6418d889d019a 0x641d280a5009e 0x1b0200cc6730636 0x180c2ff85c90c2e))) (q (q (w 0x22bc17382a280fb 0x1e543318661044a 0x64009801108c2 0x642d0804f070a) (w 0xd7c2d381448023 0x441c2848301ce 0x6421684cf0032 0x17ac34540118ce6)) (q (w 0xe9c2b780128033 0x11bc34740118022 0x19c2009c5eb0032 0x5f200cc66f08c6) (w 0x1a9a027c7370f5a 0x1aea052c46f08c6 0x29605286a508d2 0x43c37e86c5048d)))) (q (q (q (w 0x36e37e8630819b 0x1332070c3f5105d 0x5441158291096a 0xfb4294834308fa) (w 0x36e23880da81cf 0x3de25282ad0885 0x5bc00f818b025d 0x5161e3855c8287)) (q (w 0x54612182490b61 0x224a0adc3050565 0x6ec0b4415d8a0e 0x5a615682fa82c3) (w 0xfd412f814501c1 0x15cc2c8808881c3 0x9d409987408113 0x2a605487b28267))) (q (q (w 0x334268807b0c75 0x60e159886a828b 0x8ac2ab82910539 0xf0c1d586728353) (w 0xde20ddc3a90cce 0x5fa0ecc3e706ae 0x15d430b815d0102 0x74c2e185c50dfa)) (q (w 0x2042c74215844e 0x12c4317857702ea 0xb426d85650346 0x3a41c4838b062a) (w 0x1bf42cd87470cae 0x171c2e480bd017e 0x89c368883d0b86 0xb60e98277014e)))))))) (q (q (q (q (q (q (q (w 0x1b4205ec56d0ce5 0x2fe13b80a70eaa 0x1b32016c3fb0059 0x191431e85c9071e) (w 0x7ea074c5110a62 0x9f427981198232 0x96c0e686f705e6 0x68e113865e82eb)) (q (w 0xbea112c0a70cb9 0xaf405f4239894a 0x68c33e868b017f 0x19ec0168690847b) (w 0x1a92123c50b0d0a 0x156a05fc683017e 0x85432442638986 0x197409d865b0cde))) (q (q (w 0x97c338865f04d3 0x3c0ae427d8346 0xfdc30e85a90b12 0x141c233810f00d6) (w 0x2fc007c13b03a6 0x126c12383c3047a 0x9f42ae855b07ea 0x139c1c086810346)) (q (w 0x1ae29286630a42 0x19e202ac6c900a9 0x1542db88a3005a 0x9f432f865d088a) (w 0x74c28f823f04be 0xb432d40558346 0x197c134851f0cba 0x124419b402d8346)))) (q (q (q (w 0x1a4417d8265047a 0x19c4007866e817f 0x15342a587df017e 0x1c04417855d0936) (w 0x15401683f501c2 0xb61c086810346 0x874098809d10ed 0xcec0d440558436)) (q (w 0x2fe1f383f305f6 0xcec26584ab0b0d 0xf9c1f9853d05f6 0x22c4251855f0ab6) (w 0x6ca11ec29304ce 0x184c031845b0262 0x128425e83f705f6 0x118440683cb0936))) (q (q (w 0x31c05f84f709e6 0x8ac146805503ca 0x105408281cf04a2 0xaf408281cf047a) (w 0x1184283810f084a 0x14d433786630cce 0x26c340851b10ba 0xb432f84150702)) (q (w 0x83a031c0df00d6 0x128c27986631162 0x38412f882f0aba 0x1ac016806307ea) (w 0x11c2bc402d830e 0x60413785af037a 0x5940ed80a90266 0x119c10a800f0e82))))) (q (q (q (q (w 0x147c09d80170896 0x19bc06f810f03a6 0x68c32f828b0cb6 0x204033400f81e2) (w 0x116c0fa8389027a 0x17842ec8589071e 0xccc13182e3047e 0x196439881d109e6)) (q (w 0xa0407a82bd00aa 0xfec283810f0a4a 0x198c06f866708c2 0xf0c39a865b0cde) (w 0x3c400780e30cbe 0x6ec3308187005a 0x15c4332400f817a 0x156a007c00f005b))) (q (q (w 0x50c0b7801f05e2 0xb8c0b98430808f 0x19640d383330936 0x197417980f50456) (w 0x21dc2ec8613014e 0xa0c23282bd08b6 0x216c29780110df6 0x124c098885f09ce)) (q (w 0x141c1fd8425039a 0x124c0e680470cde 0x10f2023c85f09ce 0x15624f86d706e2) (w 0x15424180470ce1 0x124c42f885b09d2 0x3c0dd802d0cc2 0x152c0b4400f817a)))) (q (q (q (w 0x1fda023c7f70baa 0x137c11a40638a96 0x6e2033c57b0422 0x1ae12d85370872) (w 0x128c26080650209 0x6242ad82f30fb2 0xa4c0fe820309e6 0x1e9c29a87df06e6)) (q (w 0x1ac04881b904a6 0x13a402a406584b6 0x1ac03284870efe 0x2f420a85710cca) (w 0xd4c0cf4055801e 0x217c276802d04b6 0x154007849310b6 0xa542f3400f817a))) (q (q (w 0x156278849b06fa 0x13c427088b90ab1 0x1b141f681451146 0x1542ae4065821e) (w 0x1ec032823f1036 0x15636283ed019a 0x74c0f786e50c21 0x1ae007866c80cb)) (q (w 0x191431f858900a9 0x179c41981ec80ab 0x2ec14a849b00f6 0x152c1ab81d90ab2) (w 0x912040c10f07da 0xfdc2f4861d00f6 0x132c0d9849b029e 0x20420984b7064a)))))) (q (q (q (q (q (w 0x198c14680e70ce2 0x199c03283430a92 0x14c41d083ad0ca6 0xe04238810f00aa) (w 0x8ac11f83ed0a2e 0x3e433782510fbe 0x1ec053858480cb 0xe8405d86530cc6)) (q (w 0x11c408780550a62 0xa4c13388b10cde 0x128c278854d0fbe 0x18e4032881b0aba) (w 0x19cc44e83ed0a2e 0x15603586610cbe 0x19622188a506f9 0xce426584b70455))) (q (q (w 0x1f7c14e40818522 0x5a204dc2510456 0x13c42a580650102 0x206c2ac825d09de) (w 0x15424f866d07da 0x2a02ac727001e 0x154339406580da 0x206393867280ab)) (q (w 0x29c201827701d1 0x1541f688aa8153 0x2fe339872700d6 0x12dc263843b03fd) (w 0x13c41be81690672 0x10340e2810281c3 0xce425b84210996 0x3dc3c282fb06ea)))) (q (q (q (w 0x24402780e103f2 0x13bc24f880d04c2 0x1fdc0fb825b0a96 0x1ac1f68055017e) (w 0x24611583ce80ab 0x5f205fc2290151 0x153408e81c110c2 0x386245849f09de)) (q (w 0x14b423f8149081d 0x108c0f382d509f2 0xacc2178007000a 0x7c403d837d052a) (w 0x15642ae849b047e 0xfb417b854b06ae 0xd0426540e782f6 0xcfc07382fb0942))) (q (q (w 0x12f40a140e7839a 0x3a61f6854b0ab2 0x125433883e90ccd 0x6b407482fb110e) (w 0x1c6407384ab096a 0x18fc31e85890d8a 0x8a40e983870c8a 0xfb404881cd0702)) (q (w 0x2fc0db82050c72 0x3a2073c6390cc2 0x152419f8413035a 0xeb4329866701c6) (w 0x2440e6838101ce 0x48c02f40e387da 0x51c38784950f16 0x3e408088b103e6))))) (q (q (q (q (w 0x198a073c177039a 0xfb404880e701c6 0x72c33340e38702 0x19bc0e6846f0032) (w 0x1ac1f6809101c6 0x88440d40e380aa 0xfb4071825b0df2 0x2fc3dd40e380d6)) (q (w 0x1334230800f0cc2 0x24425b81cd0672 0xeb433340bf87da 0x39c05f866281d3) (w 0xcfc07483810c72 0x7341f68091096e 0x1ff43098430817f 0x13ec0548403084a))) (q (q (w 0x198c33787bb0ce2 0x41c0b5803f056e 0x23404981fb0016 0x162c05c84f3035e) (w 0x1be437b87cf03be 0x3a405f825b02ea 0xcfc24d846108fe 0xce425b84cb099a)) (q (w 0x3c1c0809101c6 0x1ac02a81cd07da 0x20a40c1400f8ce6 0x3c040403f87da) (w 0x1fdc0708046801f 0x1ac1f6800f008f 0x13cc0fd400f80aa 0x15612d86f90242)))) (q (q (q (w 0xe42040c06d0129 0x216443540938c2e 0x2a61f681690472 0x3e007830900d5) (w 0x3e00780110cd1 0x8aa035c1290589 0x2e602d80d50386 0x452025c04b02c1)) (q (w 0x127c3fb81f709de 0x35605188a8817f 0xc42070c2950f09 0x13dc275822b051a) (w 0x11e1f6804681c7 0x1c643be820908a1 0x346068844e81d3 0x3c639b864f009d))) (q (q (w 0xa642a184e3092d 0x132a07bc10f08e6 0x203411582910512 0x1d9208ac4a10abe) (w 0x1cbc1b4411d8966 0x1abc2b486ac8247 0x8cc1e980888253 0x1e6a044c5790bca)) (q (w 0x1c12099c5190806 0x31a0a1c10d0536 0x3ac03a823b01b2 0x20b20a7c55d028b) (w 0x130429d416187ca 0x5a62a583e50ab2 0x149c01e81b302f9 0x19ac17c880f072e))))))) (q (q (q (q (q (w 0x3b40b084c5097e 0x3c06180eb01de 0x15642ae818d0842 0x19aa01ec54b07ca) (w 0xf6007803d033a 0x1572061c2290cc5 0x2416b40d981b2 0x8ec0a280c7072e)) (q (w 0x3640ce40c78aba 0x19aa06cc3e50a96 0x40c06c80eb8022 0xf942108347007a) (w 0x3be1d8866681db 0x227432f80db0bb5 0x157c0eb82df0936 0x1d40a280b5056e))) (q (q (w 0x149c40783950076 0x6742378299018e 0x19ac337866106b6 0x108419482f90cce) (w 0x5840778011007a 0x152c37c88af0fee 0x3b61f280ed01fe 0x31c293814f101d)) (q (w 0xf41f2854b05f2 0x1aca063c0d9033a 0xf9421080c702d2 0x10841a180ed0022) (w 0x3c35540d987ca 0xf2c11d80d681db 0xf942a583570176 0x152c063855d01da)))) (q (q (q (w 0xd0c06c803d07ca 0x212201ec3e50842 0x88c0be40c78a96 0xe7c16b884b1162) (w 0x2403a80c500ee 0xbe407c80ff018e 0x152c295819d07ca 0x101401e83b906b6)) (q (w 0x1de12e855e80eb 0x1d433540c58946 0x3c3354075801e 0x1d740738090818f) (w 0x49c3e140d787da 0x39e446802481b3 0x7ac1f684190d56 0x3c06c84c91156))) (q (q (w 0x206c37787ea81db 0x9740a986690c56 0x2bc459821f02ee 0x79400480070a56) (w 0xe52081c00f0cd6 0x25405d41278592 0x5161aa83b30482 0x40c33480ff0cd6)) (q (w 0x215a076c0ed001e 0x9040548409111a 0x19ac29583550766 0x3c076866900ea) (w 0x3b2081c04701db 0xbea06bc10301ae 0x874204828d0602 0x5140f280af111a))))) (q (q (q (q (w 0xecc315875d01fe 0x3b403a80d70a56 0x9405788b281af 0x19a2076c1dd0fa6) (w 0x14ac07640d781ae 0x1e413d80ca81db 0x7941ae80af043a 0x1c3c11540798a56)) (q (w 0xc7c0d940cb851a 0x10741ca82fb0642 0x1f02081c3ef0832 0xa4400a41458532) (w 0x10ca00ac28f038e 0x13cc3fa855d083a 0x2cc379814b0196 0x6c0eb818e8167))) (q (q (w 0xc7c265401b8236 0x107420f82fb072e 0x75c2af83ef0832 0x26403c80c9002a) (w 0x143c06b835f01da 0x1d424e80cf0516 0xa4c458801b042e 0x2cc00580c9002a)) (q (w 0xd7c076809900f2 0x33c145850f01ae 0x39200dc075093a 0xf4406084d304e2) (w 0x7d402c811307ba 0x18742ce85890b2e 0x6cc0a2830d00ba 0x199c337867105f6)))) (q (q (q (w 0x122c23f84a1097a 0x744230849b092a 0x27410d801f101a 0x32c0c881470206) (w 0x8fc146822b01c6 0x19cc27e852b0036 0x1964457865d0f02 0x32400a86610202)) (q (w 0x26403c80b30016 0x143c06b835f01da 0x1d424e80cf0516 0x5606b80110cd6) (w 0x49a00dc0eb01ad 0x157a00fc4090772 0x8400540598522 0xcd416487e5111a))) (q (q (w 0x19ca010c4090772 0x1e600d805d8f02 0x35c1af81eb01cd 0x19ba04cc01b002a) (w 0x1984457865f10f6 0x4c07784fd113a 0x5406b84090132 0xfc41e680790036)) (q (w 0x26603a83ef05f6 0x198428680cd10c5 0x2274457865f0cde 0x4c06b80ef09fa) (w 0x5404c88ab00f2 0x9981fe 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(7,2072663),(8,16979255381),(9,1026930677478531177),(10,1139534413736370345),(11,10957829906074121445417),(12,126459139006569),(13,1139534415145738423),(14,103366240837765),(15,9076811512392852299977),(16,8560302678328783478967),(17,8302007727800893153481),(18,76472380379407893694480530),(19,74659729681894429093699748),(22,1572961),(23,108203214755541699262603271),(26,999917878961578119),(29,9076798002144061571207),(30,1139534415682822360),(31,626466576952128180762808254664),(35,1139536614907355305),(37,732891938021772502625274855441),(38,16711983158),(39,1139531664151920812),(40,129757876101284),(41,5050889512643931194787782383173788),(42,9335083946570933510313),(44,1139540462862344369),(45,1139536613296578748),(46,15101255800),(47,54408155911284314405404804),(48,27203967239142594794635270),(49,139103590645979),(50,83023128215684),(51,160630559239934251580816217814850313961494),(53,626467483794107376170585039016),(55,108312298430598),(58,1139534415481282743),(59,1139540462862344365),(60,1139534413736370296),(62,6957158679337665959704388629356582),(64,810733704968315012),(68,309513120224685469469543284740),(71,8117540287063193264261),(72,139102986444974),(73,13245154096577637564447),(76,9335079445720555069623),(77,9335115465172194959549),(80,31133566480215799031472148),(82,1035953272043544681),(84,76473007712840831697854670),(85,6442975262),(88,968380035039142047),(91,15099961385),(92,1139536614907257025),(93,9335065929974743187604),(94,2031713),(95,9335097462319429984424),(97,100063678767157),(98,139102986444973),(99,2072790),(104,160630559239959010684460686725998973337622),(105,8302021240249378193558),(106,1787976884513071108),(107,1139534413736370260),(108,1139536612759625909),(109,1032478566755002106071914717204),(111,2039910),(112,9335115476717939228741),(116,68623788879107757350288349883804409911),(117,16980295765),(119,109959283679317),(120,1139531664151920805),(123,2048766032816022954160487756275732),(132,762606125262424593148619890729),(136,19608222563472465505014597166687494185),(138,76473634879615841389256887),(140,846776247694762153),(142,9076843046387611984070),(145,56498437090246746967971531993240739860),(146,1035937876733272169),(148,138553499222100),(153,12617964806319058116639),(155,31131795439656287464644612),(156,1785067471473855432441669295087623),(161,157905641483476941663405030148112050716677),(162,881448370804924730888380129353),(166,8376927355219875934825392908984358),(168,1819487788119474205),(172,1139536614907035805),(173,1026935627428962436),(174,93091014604860055328464916),(175,1130533264211607716),(188,1026924081684324520),(191,7261835529744121302002566739337220),(194,2064632),(201,93091014604860055328292869),(202,886458763716739079472035536943),(204,108203214755541699262930991),(205,93696104703966975552249871),(208,881448370657337257603008897060),(210,128452426897000134244352014),(212,9335047911177784402109),(218,812120101421584147895967621137),(227,106115355779241),(228,139104127500494),(234,25994783138088232987705348),(235,9335119960524209971369),(239,1139531664957284500),(246,11363464596172608667668),(251,139103590645948),(259,844307751627136604152753627156),(261,11437260579666835849238),(263,609136019684333936175377432744),(265,138552692973652),(268,2031741),(272,139105067180238),(274,86867257516055),(277,139101174472878),(280,6916593860130362618856494126784550),(281,1783494178157273166),(283,31133566511758590756855830),(288,1139534415213011077),(295,106115557138606),(298,1139536613699035293),(323,13134545706772720951337),(336,31133566511758590756855849),(338,1032478869355378396349382189109),(340,1031445275377049801),(341,761165517469425716),(355,107598198429891477224464425),(359,1139536612759666865),(364,76473819464163364680597673),(372,8523409190730717511876),(374,11363739317949035880468),(384,139101979844796),(388,139104932864213),(389,103366958029716727928602697),(391,108203214755541699263078479),(393,13208332683068297371689),(398,9076770979996205965462),(408,139101174472756),(415,1071980419862626473),(418,139103322218702),(435,12544200349672429617172),(439,3088693),(447,762606126184779812882075762717),(451,13872496536165005320245),(459,999917878962077846),(462,1013428127551529110),(474,1139548159376588957),(481,16711852233),(507,107598678076772488547999780),(508,89464975227449398050234376),(520,13208364209366676987945),(531,113643491687314119574593577),(539,11437445230550093045801),(553,139105000005820),(556,933434598162037657476048125972),(559,102762421305909871135760404),(565,1139547610292060360),(582,136904567431369),(587,2109620692289638961272484285153300),(595,59489605696771159777096836939048624165),(605,131407076188334),(617,3320765255823988736044),(618,113643491678315717419753528),(620,945894392933638166542572634174),(647,15100796992),(668,103367511454560235886788630),(676,1013431976714739913),(681,69218825511269061470003365),(698,3481897),(702,213858904293420),(703,222652312633348),(705,107598678076773038304157764),(706,36572293687334791498874900),(708,3547445),(709,106115489980583),(711,93089354384378223936118804),(713,16711876809),(716,13208332683068834390054),(724,3547433),(726,222657145061452),(728,222105241501740),(732,2064481),(733,128150748948012475185659933),(735,2140029502323630850052),(736,11363739315200122454036),(740,3547447),(741,103366958002694580072947734),(743,886400735498763035595321565225),(745,1035953266741813289),(746,1139536614571671721),(750,3481929),(751,3514697),(755,107598382910851808959569961),(760,3449173),(762,3514709),(766,1040435979809603759),(768,3449189),(771,129757876101316),(778,85770296336469),(779,3481959),(780,3481957),(788,2941239),(789,1139534415213011140),(793,574473093641755076055350427813),(795,1013431976714764495),(803,103366241173637),(805,3136320334185749331972),(806,6896645719727638112269359454502980),(809,15101075486),(831,869294790083526686),(835,1134975282261262366),(848,119305065463880),(860,136903760986196),(866,3416421),(871,93696104730989123407880214),(878,2393557093766823631470802110021652),(879,103669669072943054303297556),(881,2941271),(884,3416405),(886,16711876823),(890,16711876791),(891,106115624304809),(892,1139548159443738805),(894,3416373),(895,139102986543292),(896,139101979811997),(904,1013416024869363735),(905,1785062519713513823478733091405844),(906,138544975421525),(907,139102986403949),(908,3383655),(909,2941285),(911,123709689569481),(912,102762974708232081482604564),(915,1572985),(917,116561655111769),(920,109960826789897),(922,16712007734),(927,116558702747783),(928,93696104730989123407880230),(930,2064449),(931,3514711),(935,107598124629397786098835497),(937,136904768676053),(940,102762421323925919114084425),(944,2924873),(948,1785067471473744778998824801976342),(950,59157542297214160414181783057531052100),(951,8458230324885248585012813404741700),(954,16711950537),(959,16712122597),(960,16711950551),(963,136905708282069),(964,2040039),(966,74357239914028594649227462),(967,9076811514592278274246),(968,972895730301067411),(969,9076811512392852226198),(970,16712007863),(972,2064505),(976,1032468592268291441402105470996),(978,16711868629),(980,9261373529272213880982),(983,108202698242201285109932073),(984,1139528917520589001),(987,89466598545432033404174344),(989,12952797214),(992,107598678076773038438522948),(995,9335043399330074755220),(996,107598678058758090038738980),(998,9335165015761937146024),(1000,7969961829224622252167),(1006,1121517267924459668),(1007,12953534641),(1009,981902929958609095),(1010,8191327264457543311495),(1011,16711868617),(1013,1067478469435760772),(1015,767558491468895913001336619015),(1019,139105000005852),(1020,129661574212671980068962324),(1021,812120101569158107083049582600),(1023,4990042280206309504225034221305990),(1027,9076770979996407218326),(1028,129754184147025),(1031,9076798003793396162710),(1036,136904298897591),(1037,1139540463198052540),(1038,1062977070509400240),(1040,102762421346446116274118676),(1041,8302025743849005637833),(1042,3088695),(1044,990910679573217413),(1047,1139540462862344349),(1048,1139548159443738781),(1050,1121518367436087446),(1052,16712007895),(1053,1121518367436087431),(1055,136904768757975),(1056,1139538264443338916),(1057,16711983320),(1058,1139541011276013700),(1062,1130525566757953671),(1065,1835129),(1069,16711876777),(1071,16712122537),(1074,16711983287),(1076,8458066897759923964227587458506773),(1079,586853704731496090487578239174),(1084,881448370657337264749968695332),(1091,1139538264174731440),(1093,1139534415213011092),(1094,999917878961954963),(1101,954875284611965077),(1102,15100870713),(1107,1139540463197888669),(1110,762601591975068479025706147860),(1111,98966516178965),(1112,106115691372716),(1115,1062973220607885481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676429,get4 s2676429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xce424f809b03ed 0x41c070409b8132 0x162411f81ed0f42 0x1294322863f0abe) (w 0x197c33382fb084e 0x26c28688af01de 0x3fc03c889d00ea 0x35c00a809901b2)) (q (w 0x26e04c80d90cc2 0x2ce04c80d90cc1 0x1ba432184d506d1 0x30627e85a50aea) (w 0x19c2064c06b0249 0x59c0cb844d00d6 0x16b40228151026a 0x137c1a6864b03e2))) (q (q (w 0xd9c1b4829709c6 0x16243748719021a 0x191431f863d08b2 0x196c286830d0a62) (w 0x13f432f866705f6 0x3bc1af80c90182 0xfc445780b3113a 0x36404d83cd07de)) (q (w 0x1e400a80750132 0x164443406b81ae 0x8417d83ef0942 0x6c035807508c2) (w 0xfbc19e811480b3 0x26600d806b0a56 0x574020813702c9 0xa542c482eb0b1e)))) (q (q (q (w 0xfdc2d2836d0c3a 0x19c424d80db040e 0x43c0d4847d0ab6 0x19ba020c3cd09fa) (w 0x22bc33080410912 0x2c012865b001a 0x22341f884f10692 0xb2400f80210fca)) (q (w 0xbec2048823066a 0xee402c865f0132 0x6c295807900d6 0x35c1af8015113a) (w 0x20943a0400d80ea 0x6e18b82fa802b 0xad2010c4050079 0xd417582ef0912))) (q (q (w 0xbec411840907da 0x843f1800b0e3e 0x43c2c240258772 0x197c330866f04ee) (w 0x3445786630ca6 0x5b4334867301fe 0x96c148812f0f02 0xbac18082a704ba)) (q (w 0x1ec404e80330072 0xce16683b9067a 0x12842ac84e70f51 0xcc16683b907de) (w 0x2d2012c0250016 0x960128033800a 0xb6201ac24b0211 0x13dc1ca403988fe))))) (q (q (q (q (w 0xec43fd403d89da 0x1660f187de8083 0xc2a035c00f0d71 0x216a03ac35107fe) (w 0x7340b640798776 0xfdc0c081628133 0x1b1432285a90216 0x1a40ea409b8c7e)) (q (w 0xfe4105820d0056 0x8b428981950332 0xae2d485c90276 0xb7a028c49f00a1) (w 0x2ce18780698576 0x10ba060c2290d9d 0x32626f83cd0e2e 0x32e22f823f06ce))) (q (q (w 0xea066c4090075 0x6841b2403b880a 0x33e28286e90d8a 0x19a06bc2d10239) (w 0x36628f813b057a 0x36e18f8323072d 0x1e32070c1b10975 0x181a071c52705a2)) (q (w 0x203a028c0510aa6 0xb2c17440e5880a 0xd64046837a81cf 0x3b60028094811b) (w 0xa4a081c2c105c1 0x8ac167405980b2 0xf2427c41098386 0x1c603680710732)))) (q (q (q (w 0x1fba06bc52701ad 0x221c3f1402f805e 0x35e23b80d68217 0x19641d80651069) (w 0xf2a076c00901d9 0x1f72037c37900de 0xd541db882900ca 0x4362c1845e80cb)) (q (w 0x19a2089c5690cd9 0x12a403b40eb81d6 0x45612b811880ef 0xea011c3bf0045) (w 0xee4073403b86b6 0x46611788ac81cf 0x512020c46f0081 0x141443c411b8a0a))) (q (q (w 0xd62818034823b 0x5fa01cc4e70071 0x147403e412583a6 0x49e28e823080fb) (w 0x14204dc4670135 0xa640674051893e 0x44628e8110819f 0x362074c51d01d1)) (q (w 0x147401740d988da 0x19e28d8066805f 0x1e62097c0870285 0x73400941358022) (w 0x127c0af84528027 0x13f41d88530826f 0x516243883e8287 0x21341ca833d05ad)))))) (q (q (q (q (q (w 0x13c427382f50842 0x52e2048636828f 0x53e1a586df0b95 0x125a0a8c4df0ff1) (w 0x1820a9c71309c2 0xd9c1b4834d069e 0x117c181864a82bb 0x1f7a0afc29906ce)) (q (w 0x73412d810902f2 0x58e127866082c3 0x18a00ac015070d 0x33417d406387ca) (w 0x442dc40cd8076 0x5560d5815482cb 0xef435080eb0b71 0x199c29783c30b26))) (q (q (w 0x4fc0ca81a482cf 0x4fe13a819b095e 0xc9a02cc059041d 0x8a0b4c2c90812) (w 0x343cc402386aa 0x1e4407287e282d7 0x2be29583b9015e 0x1ac20b5c16b10a5)) (q (w 0xabc17d416d801e 0x5d613f85fc82e7 0x3de07b84df02a5 0x18642de81510e9d) (w 0x93404285bb03da 0x3da042c3df021e 0x3de14c8473021e 0x5460a481bf02dd)))) (q (q (q (w 0x176a0a9c7810cd9 0x1982067c1b5019e 0x1ba40ae416f8eda 0x6fc319815082f3) (w 0x1e3a0a4c1770292 0x96433041518a46 0x148c1aa801e82ef 0x5ee3238660803f)) (q (w 0x19820bfc1e10cc1 0x7f4330418183f6 0x61e10086608307 0x198204ac1e90129) (w 0x484330411f823e 0x4ae0f4812a8243 0x198200ec01d0cc1 0x1dbc33041898c9a))) (q (q (w 0x2c60588660831b 0x19820c7c7c70cc1 0x1be433041918f9a 0x65e0f488ae832b) (w 0x198202fc1e900bd 0x9c330419983be 0x14e0298660804f 0x198202ac0550cc1)) (q (w 0x454330404f809e 0x3c60788660822b 0x1982040c1e90101 0x7a4076408d811a) (w 0x5860b0866081db 0x64a0a4c1e90291 0xdfa0c9c29f0e42 0x9cc2d8419b83a6))))) (q (q (q (q (w 0x15fc2ca80ad04da 0x20a400540038006 0x2b61dc83550fa2 0x2b60568023015d) (w 0x2041ce806f05f5 0xd541dc84e71052 0x1f8c1cd406f8046 0xee406680b501ca)) (q (w 0xe7406982fa815f 0x1522066c2cd0772 0x2c066c0cd0726 0xd541dc80af1052) (w 0x203a069c023015a 0xe7417d840500de 0xee4004808d00da 0x102c2a440098046))) (q (q (w 0x332004c00901a6 0xee4047800b0046 0x2ba037c0090116 0x24045806f01e6) (w 0xdec01180ad06aa 0x22da004c3550772 0x7c0c24023839a 0xfb41f583e305f6)) (q (w 0xfbc3f140098012 0x13843d7401f87ca 0x18f42e48719041a 0xd74012406f8c8a) (w 0x961dc80e3073a 0x61a045c3310305 0x4dc18384f31136 0xcc40fb845300b6)))) (q (q (q (w 0x13dc0bf80ae80b7 0x2114315408d89da 0x23e004881b0482 0x19fa008c0110ce9) (w 0x5ac34d40ad801a 0x9d43328687015a 0xa056c26b04f2 0xd3c108820d005e)) (q (w 0x1474037400389c6 0x17d41b3406f8276 0x1ba409140af8c36 0x1f22066c5090dfa) (w 0x3c35940d38c32 0x197c116866281cb 0x2fe2ea80be81e7 0xeec0a8803b05ad))) (q (q (w 0x51c00d403b8a46 0x6e27883950842 0xea091c56b0021 0x64a01dc78905f2) (w 0x27c2df4147810e 0xac001814d0062 0xc4c037809b0416 0x9dc09d829f084a)) (q (w 0x1c6433186710cde 0x14c4322863d0b92 0xb6c05c80e70ba6 0x22741c082950cbe) (w 0xe28684fd001a 0x1bc02d82dd0f6d 0x181c338813b086e 0x191424f85c90b52))))))) (q (q (q (q (q (q (w 0x11d414c81430cde 0xa54331866704ee 0x197c015c50d06be 0x194c006889d0006) (w 0xe1c1b785c08007 0xcfc070886e8063 0xcc437b84950046 0xd0c06180f302c2)) (q (w 0x42c437405b8172 0x2424a8023039a 0x2e41a183b90042 0x1f8c00f86fe8047) (w 0xe5200fc3b90042 0x157c27384f10832 0x4b40c3406f8ab6 0xdc05a800700da))) (q (q (w 0x23425e839d02d2 0x128c250886f05f6 0x444198801f00de 0x6402d80230cbe) (w 0xd0c05c86730cde 0x19a410284450fce 0x3e41dc80210012 0x105406387bb04ee)) (q (w 0x207414883008013 0xbec23e80e70942 0x3e40048671004a 0x81406383b90042) (w 0x6600380328013 0xdec18b8081072d 0xd541d980ff0842 0x3c33584090482)))) (q (q (q (w 0x52c075401f87da 0x4dc3374023803e 0x3341b3823f0532 0x16142e181070dd2) (w 0x6415882770182 0x144c17a8205013a 0x199c33483b10452 0x5040bc40258cba)) (q (w 0x11a40a180150c7e 0xe5c168867104ee 0xec407c865d004a 0x3ac3348409032e) (w 0x7c18680090cce 0xf3411484ff0a26 0x1eea00ac02307e2 0xc1b5402384ee))) (q (q (w 0x13fc1a480ff032e 0x149c168839e8007 0x27400184370ce2 0x144c20a80230182) (w 0x7c07584090cd2 0x18fc37486450b92 0xe00a83a10cbe 0x126c0af88a7032d)) (q (w 0x10940a3811b005e 0xf74269402383a6 0x45c000815d07a2 0x90c124857d0b3e) (w 0x196c0cb819b0062 0x1ba4322858909fe 0x144c11481430c7e 0x8c33782550003))))) (q (q (q (q (w 0x13fc18681d3027e 0x1ba432285890b92 0x18f438c863f0d8a 0x50c00181570c86) (w 0x199c00f86690452 0x541d085130012 0x83405680008047 0x117425c813102b2)) (q (w 0x19bc214847908ae 0xc340e9854f082a 0x8a40a186450b92 0x66a000c1570a26) (w 0xa6432d81970196 0xb4400080ff004b 0xc01186710a4e 0x18fc2c486e90d8a))) (q (q (w 0x13fc28981430c8a 0x19a400486670452 0x7c00a83a101d6 0x19bc06b86708003) (w 0x3ac000846f08d2 0x600f80090cce 0x400f805d01d5 0xe00988868003)) (q (w 0x242009c0090ccd 0xbec1f280158292 0x11d432f81cd110e 0x14400084610026) (w 0x197c0e688870012 0x7e009846108ea 0x7c052806305f5 0x400481cd110e)))) (q (q (q (w 0x4c23a865f08c2 0x8e023816c803f 0x84054800305f5 0x197c00f80230766) (w 0x4004847508de 0x197a001c01308c2 0x11cc2ac86bf0072 0x1af43f5807708ca)) (q (w 0x1d4c01080a905f6 0xfb431582410766 0x5435f401f88c2 0x119417d83e50076) (w 0x2400080130006 0x5623081cd110e 0x197a011c83f0d79 0x11840118473002a))) (q (q (w 0xac200ac0030026 0x2fc2a5888702e6 0x127c1a285590212 0xc00f8461002a) (w 0x4e00480010026 0x394009830901d5 0x31a001c0030026 0x12d4115401380ba)) (q (w 0xa4444384cb0932 0xfbc250855f0682 0x7e1d88668802b 0x7e00f80ef0d45) (w 0xbb4011c1970cd1 0x1284380855f047e 0x14c4322858907de 0x144c1148009003e)))))) (q (q (q (q (q (w 0xbe009800309fe 0x1fdc33788310049 0x199c17d83e50a96 0x19142c480010012) (w 0x14c431f86c50dd2 0xc27f85130452 0x7c01786690026 0x17a001c0130012)) (q (w 0x5f402b84cb035a 0xfc00a815b0fd6 0x94412f829101da 0x2ec01080a90202) (w 0x9041aa83b3011e 0x3c062866b0c56 0x4c297800307da 0x31a000c0010012))) (q (q (w 0x19a40008331011e 0x1024071801a8007 0x19ca009c4f109ce 0x4c0e4401581de) (w 0x419881950abe 0x6e20c80138042 0x64200fc17f0115 0xcc41cc84e708a6)) (q (w 0xa6405787c0804b 0x13f4333866f0ce2 0x73426684610ce6 0x114c2ad849b004a) (w 0x1b41cc80db09ce 0xd74071801f00f6 0x43c080150662 0xbec19c83cd0006)))) (q (q (q (w 0x8400983ef0036 0xf40c1401f8012 0x7c04b800b05a6 0xc1af80010662) (w 0xfbc00d82fb07e2 0x262005c0210026 0x1bdc08f801d02aa 0x1334265849f0932)) (q (w 0xe5c06d82d102c2 0xce400580050032 0x24102801b05f6 0x8400087810662) (w 0x2e07c801307de 0x12417e832d0c95 0xb7c1b3845f0086 0x186c2ef85f50082))) (q (q (w 0x19643378299086a 0xadc33984fd0cce 0x1b40b8839f08c2 0x15c04b81070b16) (w 0x5ec0c081c7009e 0x13cc2a6849b022a 0x1ec39f84e709e2 0x6640ca855f00aa)) (q (w 0x3fc080841d0836 0x1e0400a835f0662 0x2c00480030002 0x2e20e800a8027) (w 0xcc42af82210329 0x1e4a00cc0010016 0x133405a849905a2 0x12dc003800501f2))))) (q (q (q (q (w 0x62c09683390fbe 0x1ec0c780f1093e 0x157c3c08009040a 0x153427884e70662) (w 0x4c000800b032a 0xac08640058032 0x7dc07c865d0cde 0x18fc37486c5000a)) (q (w 0x5410284750286 0x227432f80090f02 0x17427e85130026 0x2c2af849b0006) (w 0x2433380010662 0x6001835f01d6 0xa640c680c90311 0x173a001c6c50dd2))) (q (q (w 0x34c2f94005857a 0x1414410829908ca 0x19b443280bc800f 0x344294009801a) (w 0x1b1414380028017 0x1592001c2990a0a 0x182c32884171012 0x156c32f853d0006)) (q (w 0x314251885f079a 0x145429a84610fbe 0x1f9c33883a10cce 0x2c33987890dea) (w 0xff433480eb0a56 0xe337800d0cda 0x2f41af806b0de9 0x24001800d0cda)))) (q (q (q (w 0x9ec13f82670456 0xe140865d1162 0x20640894009830a 0x2600186750012) (w 0x19ca005c0030f31 0x1b72005c00b10ca 0xe843358403057a 0x19c428a885b00f2)) (q (w 0x227404240138f12 0x14040cb80130cbe 0x4e32d83df0532 0x4c0b1885f00a5) (w 0x1e24292816701fe 0x44c10c866f0cd2 0xc33a80090016 0xe13f82810cba))) (q (q (w 0x197a004c4650235 0x18a43d7400b8242 0xebc14c80ce8027 0x18040b7401588e6) (w 0x111c26c40198be2 0xa9430b86550892 0x6e2fd85ff0e8e 0x49200ac10f0029)) (q (w 0x5c30980870e32 0x166200bc2c70142 0x5d402c401d8126 0x31404881d71162) (w 0x8642f865e803f 0x53a012c07300e1 0xaf400e402b874a 0xbe284812e803b)))))))) (q (q (q (q (q (q (w 0x8dc004855110d1 0x197c15584250a36 0x17fc30b85dd094e 0x17ec36287c90056) (w 0x11941a583a50b96 0xae14c80110a02 0x197a018c4930cbd 0x122c32f4033891e)) (q (w 0xe60ab812a806f 0x10942cc871b0239 0xf6018853a8077 0xed201fc5230041) (w 0x198a020c54b04be 0x1ffc403400d801a 0x4e00984368087 0x222021c3550085))) (q (q (w 0x11e38c85df0166 0x32024c49b105d 0x13e42987270002 0x199a014c0290071) (w 0x19d2002c671000a 0x19d201cc567009e 0x74c01a400d801a 0xbec2158024806b)) (q (w 0x10c18e87b10552 0xd5404080ed012a 0xce0198534804b 0x13bc42080290879) (w 0x20a401240298fee 0x1e241aa83b70fba 0x127c01440258a46 0x3740474029890e)))) (q (q (q (w 0x15c40a940439116 0x960128668809f 0x19b2027c04f0ce5 0xb92028c67507ae) (w 0xccc14c85e70ec2 0x1cc435c86590cde 0xc8c266846101f6 0x10424d82fb0632)) (q (w 0xe841c0882f0e02 0xa404881c3077a 0xf6432d4041818a 0x59c02086b900a7) (w 0x8433683cd0702 0x1bb4291804f0cca 0x1c541db82128083 0x10637680410cda))) (q (q (w 0x1574279801f105d 0x5c331401f84be 0x1e2400f866f0ce2 0x5e01080c50052) (w 0x1ae400b80530cd9 0x13c1c081670cca 0x5e37683cd0a46 0x19400b80510251)) (q (w 0x19a200bc3cd0082 0x5c339401f8e2a 0x1854334401780ba 0xa619580688043) (w 0x1dfa020c7a50ce5 0xfc339404f8a46 0x196407d819680a3 0x43c3348015000e))))) (q (q (q (q (w 0x104003c0df0cde 0x59c0288017090e 0x1dfc00340158ce6 0x148c00b80150ea6) (w 0x54c339816700a2 0x15c4003c6650ce6 0x10c1f68024802b 0x54336874506be)) (q (w 0x196a00ac673000e 0x19b407e80230232 0x162402586590ae2 0x19a4163861d0b52) (w 0x19bc236810f002a 0xfc11786710cce 0x1c3398789009e 0x19a003c6730fce))) (q (q (w 0x560e982270276 0x1f41b2807500c1 0xaf41d2834b024e 0x8e00380c6802f) (w 0x1c012c0c70ce9 0x74c11280d88083 0x12e40c86628087 0x92011c0230e89)) (q (w 0xf2012c0070ad2 0x13e339866d0782 0x19ac06f850f0085 0x15ac05b8673000e) (w 0x10c02586728087 0x94336804f0082 0x940b38672804b 0x59433540258cd2)))) (q (q (q (w 0x1da2020c025000e 0x100c13b81330036 0x14fc32e822503a6 0x4443280f90cc6) (w 0xaf428d80250696 0x199433587890ce2 0x19cc00380410cda 0xac38887348037)) (q (w 0x19ac332801b0cde 0x19b43388031004a 0x19cc3c480070082 0x1c33580250246) (w 0xc2c37180048037 0x146c16d8401095a 0x158c074400588da 0x9d42d880350b6e))) (q (q (w 0x14119801704de 0x4ec00885090f12 0x54051857f01aa 0x19cc06f846d057a) (w 0x19b405b8139005e 0x941a581d30082 0x13400d80070cd6 0x4f402340058ce6)) (q (w 0x21c01d86130c36 0xb1c21283db00fe 0xa8407b8299021e 0x146c23680050cde) (w 0x94008867301be 0x19b400d80b70cd6 0x19cc0b380070082 0x4c03e8538800b)))))) (q (q (q (q (q (w 0x4ec28d840304ee 0x2dc02587bb014e 0xaf4236866d0cd2 0x59c01e83a9074a) (w 0xe84003866b0cca 0x8c33980df000a 0x340008674800b 0x1601c80048003)) (q (w 0x19ca003c0450205 0x1e94063400d8072 0x4e2b4800d0cea 0x36427084e301a1) (w 0x210a00ac2bd0276 0x4c006866d0782 0x5e16d81668027 0x11ac357401b801a))) (q (q (w 0x20e433540238026 0x6c24380230022 0x8e2b4801b801a 0xcc2012c0130cd1) (w 0x140c6402f800a 0x9e0028026806b 0x2c201dc00502c1 0x140bb4041800a)) (q (w 0x2e002800a8087 0x32002c0050031 0x20fc0064019828a 0x11601b80230cda) (w 0x19cc019848d004d 0x19b4022866b026a 0x8c009800b006e 0x64336400b804a)))) (q (q (q (w 0x210c33940138046 0x15ac2874019826a 0x11b400a8027844a 0x4d400c83a10d42) (w 0x19b405b80130cd6 0x147401280230016 0x1e24006400b8036 0x2e331800b0ce2)) (q (w 0x19ca009c56b0035 0x159c000401590a6 0x4c00a86650ce6 0x32000c00b10ca) (w 0x32005c66b007e 0x12400f40138f4a 0x1b1401a8009079a 0xa6432c81b50bb6))) (q (q (w 0x19bc33880fb08ce 0xb6c39587890cd2 0x56000804302ce 0x1d6441080830c95) (w 0x126c004861b0bea 0x105c194832f0996 0x12ac07a865d07fa 0x6d400384110cb2)) (q (w 0x18342ed86210052 0xbc01d8005006a 0xa6423385690cea 0x1600083d90cde) (w 0x73c149802f0b71 0x198c0208003020a 0x19a4338865b000a 0x59c16d872b0f12))))) (q (q (q (w 0x2c009802d002a 0xe335866d001a 0x19b4001800f0b71 0x6000866e8007) (w 0x19ac33987810005 0x3c3a240058072 0x9c0084007800a 0x19a433386630056)) (q (w 0x1e2400280010ce2 0x1e5401e83c10eea 0x2600680030062 0x5c333801d0155) (w 0xc0028001082a 0x2400680df0276 0x82005c0070cc6 0x19c433282a101fe))) (q (w 0x19a400381670022 0x2400585250f0e 0x4001800d0f12 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  intro h12 h63 h64 h76 h80 h92 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2676429 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1339 u122 122),(R u63 Z2399 63),Z3722⟩,⟨Z476,Z1585,Z2681,Z3971⟩,⟨(R u80 Z823 80),(R u37 Z1911 37),(R u57 Z2952 57),(R u80 Z823 80)⟩,⟨(R u21 Z1080 21),Z2170,Z3327,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1392 u92 92),(R Z2482 u128 128),Z3786⟩,⟨Z525,(R Z1734 u33 33),(R u120 Z2793 120),Z4077⟩,⟨Z924,(R u101 Z1997 101),(R u121 Z3027 121),Z924⟩,⟨(R u21 Z1144 21),Z2223,Z3505,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1501,(R Z2591 u122 122),Z3861⟩,⟨Z622,Z1775,(R u120 Z2897 120),Z622⟩,⟨Z956,(R u120 Z2051 120),(R u57 Z3111 57),Z956⟩,⟨(R u120 Z1215 120),Z2261,Z3572,(R u120 Z1215 120)⟩⟩,⟨⟨Z309,Z1544,Z2647,(R (R Z3923 u12 12) u76 76)⟩,⟨Z722,Z1842,(R u57 Z2927 57),Z722⟩,⟨Z1003,Z2132,(R u64 (R u63 Z3213 63) 64),Z1003⟩,⟨(R u121 Z1271 121),Z2353,Z3660,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1358,Z2413,Z3756⟩,⟨(R Z481 u12 12),(R Z1603 u127 127),(R u120 Z2685 120),Z4017⟩,⟨Z894,(R u101 Z1937 101),(R u57 Z2956 57),Z894⟩,⟨(R u85 Z1108 85),Z2192,Z3339,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1398,(R u121 Z2516 121),Z3792⟩,⟨Z532,Z1752,Z2799,Z4111⟩,⟨Z929,Z2011,(R u121 Z3040 121),Z929⟩,⟨(R u85 Z1159 85),Z2228,Z3515,(R u85 Z1159 85)⟩⟩,⟨⟨Z154,Z1517,Z2607,Z3868⟩,⟨(R Z666 u69 69),Z1796,(R (R u120 Z2907 120) u128 128),(R Z666 u69 69)⟩,⟨Z969,Z2064,(R u57 Z3124 57),Z969⟩,⟨(R u120 Z1221 120),(R u101 Z2316 101),Z3579,(R u120 Z1221 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1560 63),Z2655,(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z749 u16 16),Z1865,(R u121 Z2936 121),(R Z749 u16 16)⟩,⟨Z1015,Z2140,(R u64 (R u63 Z3267 63) 64),Z1015⟩,⟨Z1288,Z2365,Z3668,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1365,(R Z2433 u127 127),Z3774⟩,⟨Z504,(R u80 Z1646 80),(R u120 Z2690 120),Z4027⟩,⟨Z899,(R u37 Z1961 37),(R u57 Z3002 57),Z899⟩,⟨Z1129,Z2196,Z3412,Z1129⟩⟩,⟨⟨(R u1 Z103 1),Z1409,Z2563,Z3823⟩,⟨Z557,(R Z1760 u97 97),(R (R Z2829 u53 53) u56 56),Z4125⟩,⟨Z936,Z2024,Z3076,Z936⟩,⟨(R u85 Z1170 85),Z2237,Z3524,(R u85 Z1170 85)⟩⟩,⟨⟨Z177,Z1530,Z2619,Z3882⟩,⟨Z678,Z1808,(R u57 Z2917 57),Z678⟩,⟨Z980,(R u57 Z2076 57),Z3166,Z980⟩,⟨Z1235,Z2336,Z3637,Z1235⟩⟩,⟨⟨(R u65 Z440 65),(R u63 Z1569 63),Z2662,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u80 Z806 80),(R u37 Z1873 37),(R u121 Z2940 121),(R u80 Z806 80)⟩,⟨(R Z1040 u92 92),Z2154,(R u64 (R u63 Z3274 63) 64),(R Z1040 u92 92)⟩,⟨Z1311,Z2371,Z3710,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1388 u92 92),(R u80 Z2465 80),Z3780⟩,⟨(R Z508 u76 76),Z1726,Z2697,Z4042⟩,⟨Z920,(R u101 Z1986 101),(R u63 (R u57 Z3012 57) 63),Z920⟩,⟨(R u21 Z1140 21),Z2219,Z3463,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z2580,Z3841⟩,⟨(R Z561 u76 76),Z1770,Z2851,Z4139⟩,⟨Z944,(R u120 Z2045 120),(R (R Z3102 u92 92) u122 122),Z944⟩,⟨Z1194,Z2254,Z3564,Z1194⟩⟩,⟨⟨Z261,Z1538,Z2642,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u80 Z700 80),(R Z1817 u97 97),(R u57 Z2923 57),(R u80 Z700 80)⟩,⟨Z991,(R u121 Z2100 121),(R (R Z3205 u122 122) u128 128),Z991⟩,⟨(R u57 Z1248 57),Z2342,Z3652,(R u57 Z1248 57)⟩⟩,⟨⟨Z455,(R u63 Z1573 63),Z2677,Z3953⟩,⟨(R u80 Z813 80),(R u101 Z1895 101),(R (R u121 Z2945 121) u122 122),(R u80 Z813 80)⟩,⟨(R u85 Z1062 85),(R Z2164 u122 122),Z3321,(R u85 Z1062 85)⟩,⟨Z1331,Z2377,Z3716,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1340 u92 92) u122 122),(R u63 Z2401 63),Z3724⟩,⟨Z477,Z1587,Z2682,Z3973⟩,⟨(R u80 (R Z824 u76 76) 80),(R u37 Z1913 37),(R u57 Z2953 57),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u21 Z1085 21),Z2179,Z3328,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1393,Z2488,Z3787⟩,⟨Z528,(R Z1735 u33 33),(R u120 Z2794 120),Z4103⟩,⟨Z925,(R u101 Z1998 101),(R u121 Z3028 121),Z925⟩,⟨(R u21 Z1145 21),Z2224,Z3508,(R u21 Z1145 21)⟩⟩,⟨⟨Z148,Z1506,(R Z2592 u122 122),Z3862⟩,⟨Z660,Z1782,(R u120 Z2898 120),Z660⟩,⟨(R Z957 u17 17),(R u120 Z2054 120),(R u57 Z3112 57),(R Z957 u17 17)⟩,⟨(R u120 Z1217 120),Z2263,Z3574,(R u120 Z1217 120)⟩⟩,⟨⟨Z336,Z1545,Z2649,(R (R Z3924 u12 12) u76 76)⟩,⟨Z724,Z1843,(R u57 Z2928 57),Z724⟩,⟨Z1011,Z2133,(R u64 (R u63 Z3220 63) 64),Z1011⟩,⟨(R u121 Z1274 121),Z2356,Z3661,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1362,Z2415,Z3759⟩,⟨Z492,Z1606,(R u120 Z2686 120),Z4022⟩,⟨Z896,(R u101 Z1939 101),Z2999,Z896⟩,⟨(R u85 Z1109 85),Z2193,Z3341,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1399,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨(R Z533 u12 12),Z1753,Z2806,Z4114⟩,⟨(R Z930 u81 81),Z2016,(R u121 Z3041 121),(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2229,Z3517,(R u85 Z1166 85)⟩⟩,⟨⟨Z160,Z1518,Z2615,Z3875⟩,⟨(R Z668 u69 69),Z1799,(R (R u120 Z2909 120) u128 128),(R Z668 u69 69)⟩,⟨Z970,(R u57 Z2067 57),(R u121 Z3137 121),Z970⟩,⟨(R u120 Z1223 120),Z2325,Z3620,(R u120 Z1223 120)⟩⟩,⟨⟨Z429,(R u63 Z1562 63),Z2656,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u80 Z751 80),Z1866,(R u121 Z2937 121),(R u80 Z751 80)⟩,⟨Z1031,Z2141,(R u64 (R u63 Z3268 63) 64),Z1031⟩,⟨Z1296,Z2366,Z3670,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1366,(R Z2434 u127 127),Z3775⟩,⟨Z505,(R (R Z1654 u92 92) u128 128),(R u120 Z2691 120),Z4031⟩,⟨Z901,(R u37 Z1970 37),(R u57 Z3003 57),Z901⟩,⟨(R u21 Z1130 21),Z2215,Z3424,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1412,Z2565,Z3830⟩,⟨Z558,(R Z1761 u97 97),(R u120 Z2838 120),Z4130⟩,⟨Z941,Z2029,(R (R Z3099 u122 122) u128 128),Z941⟩,⟨Z1180,Z2250,Z3540,Z1180⟩⟩,⟨⟨Z183,Z1533,Z2627,Z3883⟩,⟨(R Z694 u16 16),Z1809,(R u57 Z2918 57),(R Z694 u16 16)⟩,⟨(R Z985 u81 81),(R u57 Z2083 57),Z3183,(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),Z2339,Z3639,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z441 65),Z1570,Z2663,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u80 Z807 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2941 121),(R u80 Z807 80)⟩,⟨(R Z1041 u92 92),Z2156,Z3317,(R Z1041 u92 92)⟩,⟨Z1312,Z2372,Z3712,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1389 u92 92),(R u80 Z2468 80),Z3782⟩,⟨(R Z511 u76 76),Z1727,Z2753,Z4056⟩,⟨Z921,(R u101 Z1987 101),(R u57 Z3013 57),Z921⟩,⟨(R u21 Z1141 21),Z2220,Z3465,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2583,Z3854⟩,⟨(R Z563 u76 76),Z1771,(R (R Z2858 u117 117) u127 127),Z4141⟩,⟨Z945,(R u120 Z2047 120),(R (R (R Z3104 u92 92) u122 122) u128 128),Z945⟩,⟨Z1199,Z2255,Z3568,Z1199⟩⟩,⟨⟨Z262,Z1539,Z2643,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u80 Z701 80),Z1818,(R u57 Z2924 57),(R u80 Z701 80)⟩,⟨Z992,(R u121 Z2102 121),(R (R Z3206 u122 122) u128 128),Z992⟩,⟨(R u57 Z1251 57),Z2346,Z3653,(R u57 Z1251 57)⟩⟩,⟨⟨Z459,Z1580,(R u120 Z2678 120),Z3954⟩,⟨(R u80 Z817 80),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2948 57),(R u80 Z817 80)⟩,⟨(R u85 Z1066 85),(R Z2166 u122 122),Z3322,(R u85 Z1066 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u63 Z2388 63),Z3718,(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,Z2409,Z3742⟩,⟨Z478,Z1591,Z2683,Z3974⟩,⟨(R u80 (R Z825 u76 76) 80),(R u101 Z1932 101),(R u57 Z2954 57),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u85 Z1103 85),Z2188,Z3331,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1395,(R u57 Z2490 57),Z3789⟩,⟨Z530,Z1749,Z2796,Z4106⟩,⟨Z926,(R u101 Z1999 101),(R u121 Z3029 121),Z926⟩,⟨Z1154,Z2225,Z3509,Z1154⟩⟩,⟨⟨Z151,Z1511,Z2594,Z3864⟩,⟨Z663,Z1785,(R u120 Z2901 120),Z663⟩,⟨(R Z959 u17 17),(R u120 Z2056 120),(R u63 (R u57 Z3117 57) 63),(R Z959 u17 17)⟩,⟨(R u120 Z1218 120),Z2266,Z3577,(R u120 Z1218 120)⟩⟩,⟨⟨Z402,Z1546,Z2650,(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z745 u16 16),Z1844,(R u57 Z2929 57),(R Z745 u16 16)⟩,⟨Z1013,Z2138,(R u63 Z3237 63),Z1013⟩,⟨(R u121 Z1277 121),Z2358,Z3665,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z35,Z1363,Z2417,Z3760⟩,⟨Z495,(R u80 Z1635 80),Z2687,Z4025⟩,⟨Z897,Z1958,(R u63 (R u57 Z3000 57) 63),Z897⟩,⟨(R u85 Z1111 85),Z2194,Z3351,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1403,Z2541,Z3817⟩,⟨(R Z534 u12 12),Z1755,(R u63 Z2823 63),Z4115⟩,⟨(R Z932 u81 81),Z2018,(R Z3050 u127 127),(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2231,Z3519,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1519,Z2616,Z3876⟩,⟨(R Z670 u69 69),Z1800,(R (R u120 Z2910 120) u128 128),(R Z670 u69 69)⟩,⟨Z971,(R u57 Z2070 57),(R u121 Z3138 121),Z971⟩,⟨(R u120 Z1226 120),Z2329,Z3632,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1565,Z2657,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u80 Z752 80),Z1867,(R u121 Z2938 121),(R u80 Z752 80)⟩,⟨(R Z1036 u92 92),Z2142,(R u64 (R u63 Z3270 63) 64),(R Z1036 u92 92)⟩,⟨Z1309,Z2367,Z3707,Z1309⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1367,Z2435,Z3776⟩,⟨(R Z506 u76 76),Z1712,(R u120 Z2692 120),Z4038⟩,⟨Z903,(R u37 Z1971 37),(R u63 (R u57 Z3010 57) 63),Z903⟩,⟨(R u21 Z1131 21),Z2217,Z3427,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2567,Z3833⟩,⟨(R Z559 u76 76),(R Z1763 u97 97),(R u120 Z2839 120),Z4133⟩,⟨Z942,Z2042,(R (R (R Z3100 u92 92) u122 122) u128 128),Z942⟩,⟨Z1182,Z2251,Z3545,Z1182⟩⟩,⟨⟨Z186,Z1536,Z2630,Z3885⟩,⟨(R Z697 u16 16),(R Z1813 u97 97),(R u57 Z2921 57),(R Z697 u16 16)⟩,⟨(R Z988 u81 81),(R u121 Z2093 121),Z3193,(R Z988 u81 81)⟩,⟨(R u57 Z1242 57),Z2340,Z3641,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z443 65),(R u63 Z1571 63),Z2667,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u80 Z811 80),(R u101 Z1889 101),(R u121 Z2943 121),(R u80 Z811 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2158,Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1313,Z2374,Z3713,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1390 u92 92),(R u80 Z2474 80),Z3783⟩,⟨Z512,Z1729,(R (R Z2777 u53 53) u56 56),Z4058⟩,⟨Z922,(R u101 Z1995 101),(R u57 Z3014 57),Z922⟩,⟨(R u21 Z1142 21),Z2221,Z3467,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1496,(R Z2588 u122 122),Z3858⟩,⟨Z619,Z1773,(R u120 Z2886 120),Z4145⟩,⟨Z946,Z2048,Z3105,Z946⟩,⟨(R Z1206 u56 56),Z2257,Z3569,(R Z1206 u56 56)⟩⟩,⟨⟨Z300,Z1541,Z2644,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u80 Z709 80),Z1822,(R u57 Z2925 57),(R u80 Z709 80)⟩,⟨Z995,(R u121 Z2106 121),(R (R Z3207 u122 122) u128 128),Z995⟩,⟨(R u121 Z1265 121),Z2347,Z3656,(R u121 Z1265 121)⟩⟩,⟨⟨Z466,Z1582,(R u120 Z2679 120),Z3963⟩,⟨(R u80 Z818 80),(R u37 Z1907 37),(R u57 Z2949 57),(R u80 Z818 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2168 u122 122),Z3323,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u63 Z2392 63),Z3719,(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1349,Z2412,Z3746⟩,⟨Z479,Z1596,(R u120 Z2684 120),Z3979⟩,⟨Z883,(R u101 Z1936 101),(R u57 Z2955 57),Z883⟩,⟨(R u85 Z1107 85),Z2191,Z3333,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1396,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3791⟩,⟨Z531,Z1750,Z2797,Z4107⟩,⟨Z927,Z2009,(R u121 Z3039 121),Z927⟩,⟨(R u85 Z1156 85),Z2226,Z3512,(R u85 Z1156 85)⟩⟩,⟨⟨Z153,Z1512,Z2598,Z3866⟩,⟨(R Z665 u69 69),(R Z1787 u33 33),(R (R u120 Z2906 120) u128 128),(R Z665 u69 69)⟩,⟨Z967,(R u120 Z2057 120),(R u63 (R u57 Z3118 57) 63),Z967⟩,⟨Z1219,(R Z2271 u76 76),Z3578,Z1219⟩⟩,⟨⟨(R u1 Z408 1),Z1553,Z2651,(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z747 u16 16),Z1855,(R u121 Z2935 121),(R Z747 u16 16)⟩,⟨Z1014,Z2139,(R u64 (R u63 Z3265 63) 64),Z1014⟩,⟨(R Z1282 u81 81),Z2361,Z3666,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1364,(R Z2431 u127 127),Z3763⟩,⟨Z503,(R u80 Z1640 80),Z2688,Z4026⟩,⟨Z898,(R u37 Z1959 37),(R u57 Z3001 57),Z898⟩,⟨Z1128,Z2195,Z3410,Z1128⟩⟩,⟨⟨(R u1 Z102 1),Z1405,Z2562,Z3820⟩,⟨Z554,Z1757,(R u63 Z2824 63),Z4122⟩,⟨(R Z934 u81 81),Z2022,Z3052,(R Z934 u81 81)⟩,⟨(R u85 Z1169 85),Z2234,Z3521,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1527,Z2618,Z3881⟩,⟨Z671,Z1801,(R (R u120 Z2911 120) u128 128),Z671⟩,⟨Z979,(R u57 Z2074 57),Z3158,Z979⟩,⟨(R u120 Z1228 120),Z2335,Z3635,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z437 65),(R u63 Z1566 63),Z2661,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u80 Z753 80),Z1869,(R u121 Z2939 121),(R u80 Z753 80)⟩,⟨(R Z1037 u92 92),Z2143,(R u64 (R u63 Z3271 63) 64),(R Z1037 u92 92)⟩,⟨Z1310,Z2369,Z3708,Z1310⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1384,(R Z2457 u16 16),Z3778⟩,⟨(R Z507 u76 76),Z1723,Z2693,Z4041⟩,⟨(R Z906 u17 17),(R u101 Z1985 101),(R u63 (R u57 Z3011 57) 63),(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2218,Z3458,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1462 21),Z2579,Z3835⟩,⟨(R Z560 u76 76),Z1765,(R u120 Z2842 120),Z4134⟩,⟨Z943,(R u120 Z2043 120),(R (R (R Z3101 u92 92) u122 122) u128 128),Z943⟩,⟨Z1188,Z2252,Z3563,Z1188⟩⟩,⟨⟨(R Z189 u76 76),Z1537,Z2641,Z3886⟩,⟨(R u80 Z698 80),(R Z1814 u97 97),(R u57 Z2922 57),(R u80 Z698 80)⟩,⟨Z989,(R u121 Z2096 121),Z3204,Z989⟩,⟨(R u57 Z1245 57),Z2341,Z3651,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z449 65),(R u63 Z1572 63),(R u120 Z2674 120),Z3943⟩,⟨(R u80 Z812 80),(R u101 Z1891 101),(R u121 Z2944 121),(R u80 Z812 80)⟩,⟨(R u85 Z1060 85),Z2161,Z3319,(R u85 Z1060 85)⟩,⟨Z1314,Z2375,Z3715,Z1314⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1391 u92 92),(R u80 Z2476 80),Z3784⟩,⟨Z524,Z1732,(R u120 Z2790 120),Z4070⟩,⟨Z923,(R u101 Z1996 101),(R u57 Z3015 57),Z923⟩,⟨(R u21 Z1143 21),Z2222,Z3488,(R u21 Z1143 21)⟩⟩,⟨⟨Z139,Z1500,(R Z2589 u122 122),Z3859⟩,⟨Z621,Z1774,(R u120 Z2888 120),Z4151⟩,⟨Z954,(R u120 Z2049 120),(R u63 (R u57 Z3106 57) 63),Z954⟩,⟨Z1213,Z2260,Z3570,Z1213⟩⟩,⟨⟨Z305,Z1542,Z2645,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u80 Z710 80),Z1839,(R u57 Z2926 57),(R u80 Z710 80)⟩,⟨Z997,Z2117,(R (R Z3210 u122 122) u128 128),Z997⟩,⟨(R u121 Z1268 121),Z2348,Z3658,(R u121 Z1268 121)⟩⟩,⟨⟨Z469,Z1584,(R u120 Z2680 120),Z3965⟩,⟨(R u80 Z819 80),(R u37 Z1910 37),(R u57 Z2950 57),(R u80 Z819 80)⟩,⟨(R u21 Z1078 21),(R Z2169 u122 122),Z3325,(R u21 Z1078 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u63 Z2394 63),Z3721,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
