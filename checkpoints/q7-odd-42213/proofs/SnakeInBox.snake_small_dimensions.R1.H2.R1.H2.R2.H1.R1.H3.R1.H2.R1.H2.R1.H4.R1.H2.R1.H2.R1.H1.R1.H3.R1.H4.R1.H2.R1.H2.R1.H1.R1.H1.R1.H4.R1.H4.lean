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
private def s2677568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 100949364644900102929432590) (lf 16980484325)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 93091568025196665124454420) (lf 103366625961301253300994070) (lf 974935)) (node (node (lf 188437) (lf 1925315) (lf 188437) (lf 188437)) (lf 7084401006900703232156) (lf 68725718491165) (lf 3178765)) (node (lf 55528894308389) (lf 113812943986823) (lf 1044961022799544484) (lf 3473751))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 53331750363153) (lf 16040714415)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 135802505322663) (lf 1777753) (lf 16712122584)) (node (node (lf 981886983952629915) (lf 125358553464916) (lf 981886983952629915) (lf 981886983952629915)) (lf 860289795624386718) (lf 9298167940976811278492) (lf 3408159)) (node (lf 8412490009117514285188) (lf 99135164195684672269221896) (lf 8781695141208057757862) (lf 3539301))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 1728595) (lf 974931)) (node (node (lf 29139004465157) (lf 125356540198966) (lf 29139004465157) (lf 29139004465157)) (lf 4362510377) (lf 8120967257) (lf 139105067180253)) (node (node (lf 52228882915351) (lf 136354475212896) (lf 52228882915351) (lf 52228882915351)) (lf 55530505183301) (lf 122609976598687) (lf 3408183)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 136904835916005) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 15033720928) (lf 110510650499207) (lf 110510650499207)) (lf 12953460881) (lf 102762974726248130400632852) (lf 1859795)) (node (node (lf 5838659603) (lf 136352327729216) (lf 5838659603) (lf 5838659603)) (lf 68723570810909) (lf 1794139) (lf 794689)) (node (lf 12953297041) (lf 7822338331541218279556) (lf 1013431976714764496) (lf 3293515)) (node (lf 89464347790445215167578120) (lf 7315496973) (lf 16712016041) (lf 98965710602256)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 14966972615) (lf 16980484269)) (node (node (lf 113809185431687) (lf 123156577386536) (lf 113809185431687) (lf 113809185431687)) (lf 99517749035156) (lf 122610110881943) (lf 7986667575)) (node (node (lf 1261056275651919880) (lf 16913031292) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 4362592287) (lf 121510733455517) (lf 3522835)) (node (lf 55528894275589) (lf 127008023109831) (lf 108203214782563847118798918) (lf 3318163))) (node (node (node (lf 13221601413) (lf 109961766567966) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 114912858284177) (lf 16040960209)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 1107989974220161190) (lf 5973401685) (lf 1024123)) (node (node (lf 10478020865789331144716) (lf 138552693194836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12953575601) (lf 6510338079) (lf 3211559)) (node (lf 56628003282983) (lf 114912455614661) (lf 1908841) (lf 3457383))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 6107619411) (lf 1007667)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (lf 532521) (lf 136903762043093) (lf 139105000063196)) (node (node (lf 10551960982613777367054) (lf 15772450916) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 55531042021381) (lf 1004422578034032798) (lf 3350935)) (node (lf 6715398561535624495238) (lf 1794253) (lf 15638257865) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 15436374118) (lf 110512261177481) (lf 110512261177481)) (lf 3557187603) (lf 117112149942421) (lf 8121131109)) (node (node (lf 5838659591) (lf 14227767363) (lf 5838659591) (lf 5838659591)) (lf 103916399665309) (lf 16846151899) (lf 3162371)) (node (lf 123155906789520) (lf 1630279) (lf 8634112179769926238370) (lf 3440975)) (node (lf 128104984289445) (lf 15906513101) (lf 893035) (lf 109960827043856)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 16040714383) (lf 139104127393965)) (node (node (lf 927837191354310790) (lf 15771959336) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405351) (lf 122609976533143) (lf 16577781975)) (node (node (lf 50029725442067) (lf 125357748158536) (lf 50029725442067) (lf 50029725442067)) (lf 106115691405495) (lf 123709890928797) (lf 3424537)) (node (lf 125905692598437) (lf 8486430125394151096454) (lf 128108608643271) (lf 3473761))) (node (node (node (lf 1105927) (lf 125354929586206) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 14027432137) (lf 130857723298000)) (node (node (lf 7748434236364146507923) (lf 138550545711156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653868811560468630) (lf 5973401673) (lf 16980598971)) (node (node (lf 10537361557) (lf 14362173526) (lf 10537361557) (lf 10537361557)) (lf 581699) (lf 6376054863) (lf 3457321)) (node (lf 56628540137479) (lf 114912455598217) (lf 66527500755017) (lf 3342701))) (node (node (node (lf 1140924421) (lf 1597603) (lf 1140924421) (lf 1140924421)) (lf 11879702673) (lf 14295916691) (lf 111830139851395718072385586)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 123709622493385) (lf 909407)) (node (node (lf 10671546511) (lf 15772467302) (lf 10671546511) (lf 10671546511)) (lf 112713432342661) (lf 6510321745) (lf 3375433)) (node (lf 1384489) (lf 1925327) (lf 128108608430249) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 16643981347) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 121510330671253) (lf 8389566517)) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138589) (lf 51133398294557) (lf 3260675)) (node (lf 417827) (lf 56630687899719) (lf 107598678076773038304280644) (lf 3391829)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 1941739) (lf 126453501706256)))) (node (node (node (node (lf 2483134469) (lf 136349911810076) (lf 2483134469) (lf 2483134469)) (lf 7315234829) (lf 44535523123217) (lf 7449927727)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 93696104730988573316399126) (lf 9076798002144061571222) (lf 991337)) (node (node (lf 120409073901723) (lf 136352864600136) (lf 120409073901723) (lf 120409073901723)) (lf 106115691307167) (lf 121510330736797) (lf 3375389)) (node (lf 99517413499013) (lf 48933166964805) (lf 127008828350631) (lf 3391845))) (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 123709085524113) (lf 130857454665904)) (node (node (lf 3557007381) (lf 109963377180726) (lf 3557007381) (lf 3557007381)) (lf 532535) (lf 66526426865737) (lf 68727732019293)) (node (node (lf 14832345237) (lf 125359358771296) (lf 14832345237) (lf 14832345237)) (lf 1630403) (lf 123710025195679) (lf 3244331)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 66527500738601) (lf 3391859))) (node (node (node (lf 4899086345) (lf 14228414548) (lf 4899086345) (lf 4899086345)) (lf 11879686289) (lf 8043744303020015894674) (lf 2023603)) (node (node (lf 954862087519248530) (lf 125357211287616) (lf 954862087519248530) (lf 954862087519248530)) (lf 16845889723) (lf 1008925627905638600) (lf 1024097)) (node (node (lf 15100797085) (lf 16644923512) (lf 15100797085) (lf 15100797085)) (lf 125908377247941) (lf 15101321425) (lf 3490121)) (node (lf 3288670245) (lf 1679437) (lf 136904835899593) (lf 3473791))) (node (node (node (lf 774704907479523460) (lf 98967321215016) (lf 774704907479523460) (lf 774704907479523460)) (lf 1482805) (lf 990909030104334484) (lf 2023543)) (node (node (lf 118209782145159) (lf 15435874371) (lf 118209782145159) (lf 118209782145159)) (lf 103915996946589) (lf 53332555767837) (lf 3391749)) (node (lf 1466531) (lf 56630687883271) (lf 130307766132933) (lf 3539285)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 1941613) (lf 10469269532))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 14027448519) (lf 15906676941)) (node (node (lf 43432789811215) (lf 109962437656616) (lf 43432789811215) (lf 43432789811215)) (lf 103915996881045) (lf 103367511432038939215151126) (lf 974903)) (node (node (lf 188425) (lf 16643981379) (lf 188425) (lf 188425)) (lf 9298023808194401632412) (lf 123709890978005) (lf 3326221)) (node (lf 55528088969221) (lf 127008023060679) (lf 1062975421309026468) (lf 3490135))) (node (node (node (lf 13221568645) (lf 100066161770526) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 12396644407632502292496) (lf 131407143362735)) (node (node (lf 82814444134824463330082835) (lf 117659824472116) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 135802505322647) (lf 53332287348821) (lf 136905708339416)) (node (node (lf 1286173) (lf 126458065109076) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 9298154428528259072156) (lf 3440927)) (node (lf 8412526037914533249156) (lf 99135754527523827993837576) (lf 9076843046387410583718) (lf 3359079))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (lf 16040583343) (lf 5839167571) (lf 974899)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (lf 532533) (lf 8120901705) (lf 139105067180221)) (node (node (lf 34636696870927) (lf 138553498501216) (lf 34636696870927) (lf 34636696870927)) (lf 55531042054213) (lf 1008928926708973726) (lf 3473719)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 128108608659657) (lf 3219847))) (node (node (node (lf 110512261111943) (lf 15301640227) (lf 110512261111943) (lf 110512261111943)) (lf 7084346957107568115856) (lf 102762974708232082422267924) (lf 1859763)) (node (node (lf 2080563207) (lf 138551351017536) (lf 2080563207) (lf 2080563207)) (lf 68723570745373) (lf 6107586587) (lf 8389599329)) (node (lf 15101075613) (lf 8412634141899923931268) (lf 1859683) (lf 3342667)) (node (lf 128104447402149) (lf 100344827939109294114897932) (lf 15638012073) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 16040714439) (lf 15906480301)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 846776247694688404) (lf 119311441649815) (lf 16712130791)) (node (node (lf 17044376608787) (lf 116561655005256) (lf 17044376608787) (lf 17044376608787)) (lf 4228341791) (lf 139103053766813) (lf 3277077)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 108203214782563847118798886) (lf 3375457))) (node (node (node (lf 11074183301) (lf 116558836432926) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 15101206735) (lf 15906709713)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 1107989974220161174) (lf 53332287348809) (lf 8389615707)) (node (node (lf 10478164980977407000588) (lf 123159664394326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953559217) (lf 6376087639) (lf 3309863)) (node (lf 56628540153895) (lf 114912455614601) (lf 66527500755045) (lf 3506535))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 106114751783081) (lf 5839151123) (lf 811091)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (lf 991297) (lf 123709622509769) (lf 139105000063164)) (node (node (lf 10671579287) (lf 136354743648356) (lf 10671579287) (lf 10671579287)) (lf 97926681079912863791333380) (lf 1843297) (lf 3547567)) (node (lf 8486322024707362447522) (lf 1925325) (lf 15638257833) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 1925155) (lf 756683911430455428) (lf 756683911430455428)) (lf 3959840787) (lf 121510599237829) (lf 8121131093)) (node (node (lf 5838921751) (lf 14228676692) (lf 5838921751) (lf 5838921751)) (lf 139100906021045) (lf 9224371956933029675162) (lf 3187075)) (node (lf 1335331) (lf 47834058006599) (lf 1876069) (lf 3539279)) (node (lf 128104447385737) (lf 14832738501) (lf 909419) (lf 117657408552976)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 8781650092566125265038) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 3691405335) (lf 135804653068439) (lf 16577781943)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 106115691405471) (lf 139103322218701) (lf 3473689)) (node (lf 99517145063557) (lf 8486466154191170060422) (lf 128108608643239) (lf 3514795))) (node (node (node (lf 1006706695) (lf 126454441230366) (lf 1006706695) (lf 1006706695)) (lf 7449468943) (lf 15101206733) (lf 130857723297968)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 3691421737) (lf 8120901719) (lf 16846119099)) (node (node (lf 12684861595) (lf 15772336214) (lf 12684861595) (lf 12684861595)) (lf 680003) (lf 6376054815) (lf 3506473)) (node (lf 88858040197222780681601030) (lf 119310502109321) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 40133315338245) (lf 13422362659) (lf 40133315338245) (lf 40133315338245)) (lf 106114751766697) (lf 14698602707) (lf 2056439)) (node (node (lf 117110136283269) (lf 116561118134336) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 136904298930389) (lf 909375)) (node (node (lf 14966579351) (lf 136354877866086) (lf 14966579351) (lf 14966579351)) (lf 125908377215173) (lf 12986944728738600517712) (lf 3408201)) (node (lf 2751782949) (lf 1794243) (lf 16712016101) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 16644333688) (lf 42333143965709) (lf 42333143965709)) (lf 12550856883) (lf 990910679573217476) (lf 7852564565)) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472885) (lf 68725718605853) (lf 3293443)) (node (lf 811043) (lf 47833655336967) (lf 107598678076773038304280612) (lf 3424597)) (node (lf 1044928033423917192) (lf 15906480269) (lf 1958123) (lf 136349106503696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138548935098396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879686309) (lf 53331750412305) (lf 7449731119)) (node (node (lf 7674638247921714299016) (lf 12080144436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015642841239) (lf 9076770979996205891734) (lf 136905775456473)) (node (node (lf 120409073868947) (lf 138551887888456) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309471) (lf 139103053717661) (lf 3391773)) (node (lf 125906229502117) (lf 48933703852103) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 14027399313) (lf 129757943038128)) (node (node (lf 5704491029) (lf 116560447045686) (lf 5704491029) (lf 5704491029)) (lf 450601) (lf 5973385289) (lf 8389501021)) (node (node (lf 14832345229) (lf 126458870415456) (lf 14832345229) (lf 14832345229)) (lf 1728707) (lf 123710025162959) (lf 3309867)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 57731139051561) (lf 3506547))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 106114751733905) (lf 1744981) (lf 2056419)) (node (node (lf 954862087519248516) (lf 126456722931776) (lf 954862087519248516) (lf 954862087519248516)) (lf 9224227824150620029082) (lf 1117015867454570708) (lf 1024065)) (node (node (lf 12953313425) (lf 16912449643) (lf 12953313425) (lf 12953313425)) (lf 117111747289221) (lf 15101305049) (lf 3162443)) (node (lf 3288670217) (lf 7315529805) (lf 136904835899561) (lf 3506559))) (node (node (node (lf 918828892453707908) (lf 100066832859176) (lf 918828892453707908) (lf 918828892453707908)) (lf 29140480991253) (lf 990910679573102740) (lf 991351)) (node (node (lf 819742003734659206) (lf 15436636262) (lf 819742003734659206) (lf 819742003734659206)) (lf 139100905971885) (lf 68725987057693) (lf 3449251)) (node (lf 1859747) (lf 98531217821735768159698950) (lf 130307766132901) (lf 3359063)) (node (lf 1433773) (lf 7449747535) (lf 68726792429645) (lf 10940022812))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 16040730831) (lf 15906676909)) (node (node (lf 9961593105863934074886) (lf 116559507521576) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103366241173668) (lf 103367511405016791359471638) (lf 7986798679)) (node (node (lf 172041) (lf 16644595832) (lf 172041) (lf 172041)) (lf 9298010295745849426076) (lf 139103322218715) (lf 3293455)) (node (lf 55528894341157) (lf 118210990497927) (lf 1062977070777794724) (lf 3539287))) (node (node (node (lf 10000375941) (lf 105563719991326) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 123709085573321) (lf 1076488969238724782)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 135801968320663) (lf 48934106603593) (lf 16712007896)) (node (node (lf 51129237069845) (lf 15772319828) (lf 51129237069845) (lf 51129237069845)) (lf 106115691421873) (lf 1826911) (lf 3522847)) (node (lf 8412526040113556504708) (lf 99135754527527676485877768) (lf 9076870068535266164902) (lf 3408231))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 6107603027) (lf 1007715)) (node (node (lf 83418980840616371454885892) (lf 12214689846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 434217) (lf 123709622509781) (lf 139105067049149)) (node (node (lf 10551960965571011592206) (lf 126459138850916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 55530236715013) (lf 1008928926708908190) (lf 3522871)) (node (lf 127005875364007) (lf 1695949) (lf 128108608659625) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 15302156388) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 102762974726246480931749908) (lf 1728691)) (node (node (lf 3691241495) (lf 13422362691) (lf 3691241495) (lf 3691241495)) (lf 106115557187765) (lf 104576584825608357357961242) (lf 8389599297)) (node (lf 15101075601) (lf 8412670170696942895236) (lf 6913040483) (lf 3391821)) (node (lf 128104984289447) (lf 14027432133) (lf 136904835670185) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 13893165199) (lf 139104127590605)) (node (node (lf 113811198697607) (lf 126455112319016) (lf 113811198697607) (lf 113811198697607)) (lf 103366241058964) (lf 122609976631495) (lf 16712130775)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 4228309023) (lf 123709890928845) (lf 3375385)) (node (lf 99517413531813) (lf 127008023044231) (lf 108203214755541699262988326) (lf 3408225))) (node (node (node (lf 13221666949) (lf 117658348077086) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 14027448465) (lf 15906709681)) (node (node (lf 14161207443) (lf 15772057652) (lf 14161207443) (lf 14161207443)) (lf 1107986125593821334) (lf 6510288983) (lf 1007707)) (node (node (lf 10478164998020038606868) (lf 125358687682646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115624304816) (lf 52232909938719) (lf 3375401)) (node (lf 56627600613383) (lf 128107668906183) (lf 57731273498697) (lf 3539303))) (node (node (node (lf 1140924423) (lf 1597475) (lf 1140924423) (lf 1140924423)) (lf 11879702697) (lf 14430150867) (lf 811059)) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (lf 991273) (lf 136904298930391) (lf 139104999932092)) (node (node (lf 10671579279) (lf 138553766936676) (lf 10671579279) (lf 10671579279)) (lf 117111747322053) (lf 6510338141) (lf 3178821)) (node (lf 8486285992611741450374) (lf 1695939) (lf 136904835915977) (lf 3506557))) (node (node (node (lf 900799099506311300) (lf 1335403) (lf 900799099506311300) (lf 900799099506311300)) (lf 12282405043) (lf 121510599237781) (lf 8389566565)) (node (node (lf 100615985488019) (lf 14362001475) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 1810525) (lf 3227907)) (node (lf 303139) (lf 56630151028807) (lf 59930162520101) (lf 3244369)) (node (lf 792726454291169416) (lf 15906480325) (lf 876643) (lf 123154966773776)))) (node (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201997) (lf 1712209) (lf 1957999)) (node (node (lf 10035244958226898321416) (lf 138549740404776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3691307031) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 102814874558611) (lf 13422649416) (lf 102814874558611) (lf 102814874558611)) (lf 106115691372719) (lf 139103322218653) (lf 3490073)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 131407277777063) (lf 3539297))) (node (node (node (lf 2617368583) (lf 10604077086) (lf 2617368583) (lf 2617368583)) (lf 11879702695) (lf 14027432081) (lf 1071986469257216176)) (node (node (lf 5704425491) (lf 12214362166) (lf 5704425491) (lf 5704425491)) (lf 450613) (lf 53332287332425) (lf 1135045110511911098)) (node (node (lf 14832345243) (lf 136353804124246) (lf 14832345243) (lf 14832345243)) (lf 811075) (lf 6375989279) (lf 3162411)) (node (lf 88859811120685952352403462) (lf 119311039013001) (lf 57731273269289) (lf 3482023))) (node (node (node (lf 4899020805) (lf 13423108168) (lf 4899020805) (lf 4899020805)) (lf 11879686313) (lf 14430134419) (lf 2023651)) (node (node (lf 810733704834072708) (lf 117660629778496) (lf 810733704834072708) (lf 810733704834072708)) (lf 12685107355) (lf 136903762026697) (lf 14093861976347205419070)) (node (node (lf 8191210140077751713934) (lf 138553901154406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 117111478853765) (lf 15101321437) (lf 3424585)) (node (lf 22542605918217) (lf 1925339) (lf 15638241481) (lf 3408255))) (node (node (node (lf 24740957888517) (lf 16912449571) (lf 24740957888517) (lf 24740957888517)) (lf 12282388627) (lf 990910679573217428) (lf 7852564533)) (node (node (lf 118208171532423) (lf 15301640259) (lf 118208171532423) (lf 118208171532423)) (lf 139101174472877) (lf 53332555767885) (lf 3326211)) (node (lf 1351843) (lf 56629748359175) (lf 107598678058756990325784612) (lf 3473749)) (node (lf 1044931881915957384) (lf 8707854109071898083468) (lf 1925347) (lf 138548129792016)))) (node (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 53331750395977) (lf 16040911055)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 9076798002144061472918) (lf 136905708339416)) (node (node (lf 837756402579759250) (lf 117661971955796) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642808479) (lf 139103053652125) (lf 3440925)) (node (lf 125906229436549) (lf 48933703852101) (lf 9076870068535266394310) (lf 3457381))) (node (node (node (lf 10134560903) (lf 11274616867) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 15101206673) (lf 958563)) (node (node (lf 5704425477) (lf 117659958689846) (lf 5704425477) (lf 5704425477)) (lf 8120623145) (lf 8120901717) (lf 8389500989)) (node (node (lf 1302559) (lf 15033262176) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 123710025162911) (lf 3391797)) (node (lf 100616656707719) (lf 8560262138234951729288) (lf 66527500509225) (lf 3252619))) (node (node (node (lf 4899282953) (lf 14362632278) (lf 4899282953) (lf 4899282953)) (lf 12953460905) (lf 102762974726248130400632900) (lf 2056403)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 1117015867454570696) (lf 991329)) (node (node (lf 15100797073) (lf 16913358972) (lf 15100797073) (lf 15100797073)) (lf 125907840311429) (lf 15101305041) (lf 3195211)) (node (lf 7046832169) (lf 7315497029) (lf 128108474212521) (lf 3539327))) (node (node (node (lf 1171471) (lf 105564391079976) (lf 1171471) (lf 1171471)) (lf 4094074917) (lf 1761367) (lf 8121147479)) (node (node (lf 963857191810515078) (lf 1925187) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100905971869) (lf 51132995575837) (lf 3547567)) (node (lf 1351717) (lf 118211393167559) (lf 1062977070778040516) (lf 3408215)) (node (lf 1417379) (lf 5436465167) (lf 68726792429613) (lf 92369446043676))))) (node (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 14027448463) (lf 16980484301)) (node (node (lf 96216999387271) (lf 117659019165736) (lf 96216999387271) (lf 96216999387271)) (lf 103366241173652) (lf 103367511432038939215052822) (lf 7986798647)) (node (node (lf 729097) (lf 16912449603) (lf 729097) (lf 729097)) (lf 1564735) (lf 139103053766869) (lf 3408145)) (node (lf 55528357404677) (lf 127007083520135) (lf 1892455) (lf 3391835))) (node (node (node (lf 11074117765) (lf 10603749406) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 14027448521) (lf 16040960233)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 855784546461073558) (lf 66526426882133) (lf 2056315)) (node (node (lf 51131384569883) (lf 136353669906516) (lf 51131384569883) (lf 51131384569883)) (lf 12953575613) (lf 6510338135) (lf 3178789)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 9076870067985174806694) (lf 3424615))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 5704933395) (lf 1007699)) (node (node (lf 99516339626131) (lf 15772074038) (lf 99516339626131) (lf 99516339626131)) (lf 991285) (lf 119311441764553) (lf 139104127525053)) (node (node (lf 10551960982613777399830) (lf 15301697636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 55531042086981) (lf 1008928926440472734) (lf 3211577)) (node (lf 127005875298439) (lf 1679555) (lf 16712016103) (lf 3391869))) (node (node (node (lf 110512261111941) (lf 15435874339) (lf 110512261111941) (lf 110512261111941)) (lf 3691421747) (lf 102762974726248130400518164) (lf 1126035161941164210)) (node (node (lf 5838725143) (lf 13423370312) (lf 5838725143) (lf 5838725143)) (lf 139101174472891) (lf 14967087323) (lf 8120967233)) (node (lf 105563720745104) (lf 8412670172895966150788) (lf 15504023779) (lf 3490125)) (node (lf 97318121808009) (lf 14832771277) (lf 9150634525732254580904) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 16040845519) (lf 139104127590573)) (node (node (lf 113811198828687) (lf 11275165736) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 118211661586583) (lf 16712130743)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 4228243487) (lf 139103322218709) (lf 3408153)) (node (lf 95119098552453) (lf 7896134315035445444742) (lf 108203214782563847118569510) (lf 3440993))) (node (node (node (lf 13221798021) (lf 123155906297886) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 123709085556937) (lf 15906513073)) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (lf 1107989974220062870) (lf 66526426882121) (lf 16980599003)) (node (node (lf 10478164998020038557708) (lf 126458199326806) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 565315) (lf 6376087583) (lf 3408169)) (node (lf 56628540203047) (lf 119311039013061) (lf 57731273498665) (lf 3178861))) (node (node (node (lf 4899020807) (lf 1335363) (lf 4899020807) (lf 4899020807)) (lf 12953460911) (lf 14698586323) (lf 679987)) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (lf 11511308769138041061416) (lf 136903762043081) (lf 139104060407996)) (node (node (lf 12819095707) (lf 15435915366) (lf 12819095707) (lf 12819095707)) (lf 125907840344261) (lf 6510338137) (lf 3342663)) (node (lf 8486322024707295297670) (lf 1794255) (lf 136904835915945) (lf 3539325))) (node (node (node (lf 15944059559941) (lf 1925283) (lf 15944059559941) (lf 15944059559941)) (lf 12550840499) (lf 119311307415701) (lf 8389566549)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138605) (lf 53332555817045) (lf 3252619)) (node (lf 319523) (lf 43435608825863) (lf 59930430971941) (lf 3375445)) (node (lf 1044931881915957412) (lf 13758931085) (lf 1007723) (lf 125353990062096)))) (node (node (node (node (lf 1089541) (lf 15771861020) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 53331750412361) (lf 7449927759)) (node (node (lf 11879456905) (lf 100067638165556) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 8191327264458147414166) (lf 2039929)) (node (node (lf 120407194820755) (lf 15772221512) (lf 120407194820755) (lf 120407194820755)) (lf 106115691372703) (lf 139103053717709) (lf 3522841)) (node (lf 125905424130181) (lf 1646665) (lf 128108608413863) (lf 3375461))) (node (node (node (lf 4764852231) (lf 15771877406) (lf 4764852231) (lf 4764852231)) (lf 12819243183) (lf 15101206729) (lf 130857723101360)) (node (node (lf 1946329093) (lf 13087719478) (lf 1946329093) (lf 1946329093)) (lf 8120623157) (lf 6510288981) (lf 2072701)) (node (node (lf 12684861589) (lf 138552827412566) (lf 12684861589) (lf 12684861589)) (lf 1614019) (lf 123710025195735) (lf 3195179)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 2751602697) (lf 14227767331) (lf 2751602697) (lf 2751602697)) (lf 12953460909) (lf 14698569875) (lf 2023635)) (node (node (lf 954848892909928580) (lf 123158187999296) (lf 954848892909928580) (lf 954848892909928580)) (lf 16845873339) (lf 136904298930377) (lf 1024121)) (node (node (lf 12953313437) (lf 16643981419) (lf 12953313437) (lf 12953313437)) (lf 125907571875973) (lf 15101321433) (lf 3457353)) (node (lf 3288670247) (lf 1053962173398220994) (lf 15638241449) (lf 3441023))) (node (node (node (lf 9887797121270329483268) (lf 16912769148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 972894631594852500) (lf 7852433461)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472861) (lf 68725987057749) (lf 3350935)) (node (lf 1368227) (lf 56630687948871) (lf 107598678076773038304034852) (lf 3490133)) (node (lf 1044931881915941000) (lf 1695823) (lf 2056427) (lf 86871887822876)))) (node (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 44535388905489) (lf 16040911023)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 9076798001593970114710) (lf 16712122600)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 864796144299262110) (lf 8265136760400524181660) (lf 3522845)) (node (lf 6641602578041397330052) (lf 99135754527527676485877828) (lf 9076870068535266394278) (lf 3506533))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 8265082710607389065360) (lf 958547)) (node (node (lf 5704687637) (lf 123157516910646) (lf 5704687637) (lf 5704687637)) (lf 991287) (lf 6510288969) (lf 114852565098911132447113276)) (node (node (lf 34636696870935) (lf 15772418144) (lf 34636696870935) (lf 34636696870935)) (lf 1613893) (lf 123710025097375) (lf 3522869)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 15638257893) (lf 3449251))) (node (node (node (lf 92918464454791) (lf 15033172003) (lf 92918464454791) (lf 92918464454791)) (lf 11879653521) (lf 102762089264516544363790356) (lf 2056371)) (node (node (lf 2080563219) (lf 15772155968) (lf 2080563219) (lf 2080563219)) (lf 68723570860061) (lf 1117015867454554312) (lf 991297)) (node (node (lf 15101075615) (lf 138555109113976) (lf 15101075615) (lf 15101075615)) (lf 125908377182341) (lf 15101272273) (lf 3244363)) (node (lf 7046766601) (lf 5167947789) (lf 16712016073) (lf 92368640737296))) (node (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 3557072917) (lf 103367511432038939215151174) (lf 974951)) (node (node (lf 963870386419851410) (lf 1597547) (lf 963870386419851410) (lf 963870386419851410)) (lf 139100905906333) (lf 68725718556701) (lf 3383707)) (node (lf 55528357437477) (lf 127007486189767) (lf 1062977070778040484) (lf 3424599)) (node (lf 1532077) (lf 7449731087) (lf 13429788191944845393964) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25861b884ab08fd 0xa9e1538659055d 0x3340cc82f90519 0x258e13682aa855f) (w 0x259606681930519 0x22ba4b3c4430905 0x1e624b4c677050e 0x1904240496b8f92)) (q (w 0x1f4c3bd4481890e 0x1204320c751090f 0x25b61b885b50746 0x167a4b7c7c90f8d) (w 0x26a4b8c6590cc6 0x25ce1eb807b0112 0x11d4300802d06c5 0x113c35786c908e6))) (q (q (w 0x25de053811c92eb 0x121c38641318262 0x1b2432e847492f3 0x110c252846092f7) (w 0x25fe3e987d092fb 0x125e24b86570939 0x11da4c0c53b06fa 0x2616069898386aa)) (q (w 0x261e4588601114d 0x1b224c4c6c912bd 0x57c41d498b8ca6 0x263e4a1898d91c6) (w 0xc4e18983190419 0x234a18cc5650b11 0x264647088d109aa 0x1a9238dc7c90e35)))) (q (q (q (w 0x1f4c3b749938bca 0x57c47049958ef6 0x1b524cbc9411072 0x118a4ccc6ff0fa2) (w 0x1edc328499b932a 0x1f0c39b46ff8dfe 0x1ede3da87808e6f 0x192c2ba499d8f52)) (q (w 0x26863eb86d4933f 0x1dc24d1c7a70df6 0x176c46c49a58f92 0x15f24d3c87d11c2) (w 0x6fc2d149a98c02 0xaaa4d5c3830d22 0xe0c24d49ad8d2a 0x26c63df8772935f))) (q (q (w 0x117a4d9c34d08e5 0x8324dac4430946 0x5d40c681951292 0x26e61c28496936f) (w 0xa1a4ddc5df0d49 0x94c10649bd8cb2 0x27061a6847a937f 0x1b2a4e1c6010d9d)) (q (w 0x6540fb49c58cbe 0x1cec3c48760938f 0x27260fc83c30ec3 0x24344e5c68d0d41) (w 0x6f415649cd9232 0x274634786a0939f 0xa1a4e9c6d912bd 0x275e06589d584e2))))) (q (q (q (q (w 0xcb24ecc0cb0029 0xe1400a49db84ba 0x277e17986cc93bb 0x117e22f863f08cd) (w 0x4ac38e86fb0ee6 0x6f4153412b89f2 0xbf43664467862e 0x2786304820c8df7)) (q (w 0x11d24f1c6b10419 0x86c10649e58a36 0x1cf63e4873c93cf 0x27a643989050029) (w 0x14744f5c6070d9d 0x1e743da877493db 0x27c62ba846313df 0xa1a4f9c3850935))) (q (q (w 0x6dc15349f585fa 0x27e63c9877693ef 0xf5a4eec33913b9 0x5dc0f949fb884a) (w 0x1f4c3d149fd82ea 0x18c2500c79713ff 0x1abc2754a038c02 0x281e2898560940b)) (q (w 0x235a39dc73b03f1 0x145437d4a098dbe 0x283620586249417 0x94e129818d03ed) (w 0x283e30482550c75 0xab2508c6530d99 0x9b44fa4a138d2a 0x178c12e81f4942b)))) (q (q (q (w 0x28663df87ca942f 0x1a724ecc0d313b1 0x14644e04a1b8d16 0x28761a985809383) (w 0x11fa359c6b30ccd 0x135434e4a1f8a4e 0x1f5c3df877e9443 0x1d563df87549447)) (q (w 0x2896185830f03f1 0x1ce43dec7bd0dd9 0xbec1064a278002 0x1ef43af4a2985d6) (w 0x1ad23dec3c30002 0x9d433382ab05b2 0x28b6345869e9457 0x9b414445978b2e))) (q (q (w 0x1dc43e48752945f 0x1836306857e9463 0xbb617682ff0419 0x1d6a17fc6f70de9) (w 0x1bd61e187010f82 0x1e0a37bc64b0ae1 0x31c4ea47018f26 0x27560638a148f07)) (q (w 0x2852519c2730419 0x1abc3334a35819a 0x13e40618460946f 0xd0c4684a398cee) (w 0x132434e4a3b91b2 0x28fe3c98758947b 0x1bf438b4a418e66 0x29161a1845c9487)))))) (q (q (q (q (q (w 0x1f2a523c0bb0ffd 0x1bb400049b19362 0x265450f46ed8dde 0x1bbe221868108c2) (w 0x287e11d82350659 0x18c221fc43f0c61 0xfa43094a49882a 0xe8a525c6330c72)) (q (w 0x105431c4a4d8b76 0x294622986b2949f 0x229a526c05d1499 0x22e2529c89f0686) (w 0xaaa52ac8c10686 0x28ce0bb81c51466 0x199a52bc26d0509 0x9b44564a5985b2))) (q (q (w 0x1d1637e874494b7 0x1cfa52ec1bb0419 0x289c0fc473f8dfa 0x297e0cd8a56944f) (w 0xe8a530c73903f1 0x1d7c1e14a6380ba 0x2996172820c8ebf 0xbe617c82e90419)) (q (w 0x2022533c96b0ea5 0xac1434a698176 0x29b6110828694d7 0x29be16182b9112d) (w 0x22cc538c2b51131 0x1b8444c4a6f94de 0x29d63da875694e7 0x2fc5234a778e26)))) (q (q (q (w 0x29e6307857e948f 0x1c3a53dc6e110f9 0x1ba40004a7d934a 0x13e423046e98dd6) (w 0x1c4c3da87308dd7 0x2a0637088e294ff 0x21ea541ca7d08c1 0x21f2542c8b30592)) (q (w 0x2a1654282b90576 0x1de2543c7bf0e21 0x13e440046fd8dfa 0x2a2e07388229513) (w 0x1c9a546c6e111a5 0xd7c2c047278f82 0x2a4636c88ca951f 0x11ea549c6d91251))) (q (q (w 0x149c4434a9586be 0x114413a8666952f 0x22cc0df887c9533 0x2a763e987509537) (w 0x1cb254fc4590ccd 0x27bc2304aa18fa6 0x113424c4aa38ae6 0x29961778a64954b)) (q (w 0x15fa553c0ad08b1 0xe8a554c58107da 0x113423b4a419482 0x2ab63e987969557) (w 0x2abe31c83e90c65 0xa1c052802b0029 0x7141368a6514ae 0x2ac6024833902ee))))) (q (q (q (q (w 0x7fc196815f0641 0xac0d0821b03f6 0x135c4dd4ab3850e 0x2ade26b86a0956b) (w 0x1eac2ba81d30b19 0x19cc3ac87930f3e 0x294c45383a30aca 0x208255cc89f0b6a)) (q (w 0x37407382a7062e 0xdc42e98ab89577 0x228c45086851573 0x1a7c25084cd09a6) (w 0x22a444f805d0d42 0x35a55ec68f058a 0xac0528abf82c6 0x2994560c28714ae))) (q (q (w 0x2a9c3334ac384da 0x17dc1ea85f51202 0x4400680fc954f 0x134c5538ac3158b) (w 0xc5c18a86a1099a 0x28ea553c26d0d1e 0x1f4c3a883a30ba6 0x110c1b884850ef6)) (q (w 0x134c46a88d30d0a 0x1a7c35084a1099a 0x2b1e46880dd0d1e 0x12c41b885330901) (w 0x121432585889593 0x16d402e8ac69597 0xaa455388db11a2 0x1a3c55e826d055a)))) (q (q (q (w 0x57c4114ac7956a 0x2b3e05d8800959b 0x25f2568c1630212 0x11ca569c0bb09fe) (w 0x134c28786a10cae 0x1b2c2bd828495ab 0x1a9435086530cb2 0x2b5e05280d68af7)) (q (w 0x272a56cc5d30d3d 0x2a2c5684adb899a 0x1bf45694ad182be 0x58c56888010e2e) (w 0x295237ec66f0962 0x1f4c3a883a30ba6 0x22f41b884b10ef6 0xa1238bc8b915b6))) (q (q (w 0x87c365865f0436 0x2b760738acc95a3 0x22ec2218717090a 0x1a14350869f09a6) (w 0x2b6c45e83710962 0x25e408447179172 0x15ea56fcac912f3 0x1b341428ab30ab6)) (q (w 0x22f2559c84705e6 0x2b8645c8adb0dfa 0x1c34571c0b30211 0x1dec19f87d308ee) (w 0x39c2998ac912da 0x2b34572c4b100ba 0x232c57088bb09a6 0x194c32b86591566))))))) (q (q (q (q (q (q (w 0x17456d88bd0e2e 0x2a1446188b90b6a 0x74455a8ac7112e 0x295a563c2bb058a) (w 0x120a535c26d14d6 0x1dc43e485330efa 0x19bc27f80bb08c2 0xbcc178895f1032)) (q (w 0x2b9e254844301ce 0x2b061368ac1054d 0x118427686bb1311 0x15942d786730ae6) (w 0x8940cd80b31296 0x194c52b828702fa 0x13fc230498984da 0x58c40c80bb15d3))) (q (q (w 0x2b0c1564aeb8cde 0x1f4c3b787971312 0x83429984830ef6 0x2b9c5608311062a) (w 0x256422d84430952 0x39c342826d10e6 0x2626470815f1072 0x24643f984390135)) (q (w 0x12c02e805700fa 0x1c3439181090292 0x1dec3bf87d30f7e 0x2bb621b86369583) (w 0x191c36a8aef8c2a 0x1fcc21c83b895e3 0x15d40258057067e 0x1f4c38687970212)))) (q (q (q (w 0x18fc2688af10fa2 0x2b0456484831232 0x159429980e70d0a 0x43c4e44af18b5e) (w 0x6a41ee8af3821a 0x7842ba8573028e 0x1d2c39687970e4a 0x1b543e887dd0fa6)) (q (w 0x143c4af86a90cda 0x18941fb840f0ac2 0x21c4481895912ae 0x18dc4a985af0aca) (w 0x246457784371296 0x2bc425084b1020e 0x66c11185331296 0x83410782250436))) (q (q (w 0x25641838311062a 0x39c4a9868510e6 0x20640598a5702fa 0x2324136828701a2) (w 0xb3416288af0576 0x143428189fa8353 0x13441a984730772 0x1742588ade87bb)) (q (w 0x86c0d083dd1232 0xaa401e8657065a 0x276406981a9054e 0x74452b82870166) (w 0x254c482887312b2 0x57c41c80e704da 0xb1445782bb1192 0x156c23c49fb859a))))) (q (q (q (q (w 0x1f4c38681090166 0x2b944b6877b067e 0x39c02e84b11592 0x276423b4af58a66) (w 0x13441ee8353007a 0x2be621b83b895ef 0x1c41e187611449 0x50c04a476180e6)) (q (w 0x1c1c38e87610252 0x1e643cd87c90f7e 0x1b541bb81d30aea 0x1e8c3e885890b16) (w 0x16bc2b285330d0a 0x1ce408586ec812b 0x1b5435d8a25025a 0x162c3d387bf0fae))) (q (q (w 0x15c40e9817f0306 0x1f4c38c87970aea 0xf5c02b84e1012a 0x2bbc04d86210fe6) (w 0x184c03d824f0c6e 0x10c57c833f069a 0x27640698031007a 0x21cc4ac89570166)) (q (w 0x22bc4388903120a 0x13443548819058a 0x16bc21b866d0aca 0x1a144af85331296) (w 0x68204ac2cd12a6 0x254144847706aa 0x2bd448c84d115ee 0xc5415382a90cae)))) (q (q (q (w 0xbcc1788a6505de 0x262449389fb05ba 0x25640e8815f1072 0x254c470890510e6) (w 0x232416288af04da 0x25615d82cd158e 0x422094c4cb15f1 0x66452b470794fa)) (q (w 0x27a4532820d0333 0x3e40788311062a 0x24d434a82ad0552 0x22bc464826d012a) (w 0x2b1c4ac887311c2 0x25615d82cd058a 0x3e4078819913d1 0xc541068a65055a))) (q (q (w 0xaa4188887312b2 0x1b520ccc26d0d26 0x2b0a38cc9671446 0x172421b83bf09a2) (w 0x259a39cc87312b2 0x1ce23b0c4a91582 0xc5c05280fd007a 0xaa418a82ad0332)) (q (w 0x1ce6470826d0d26 0x6d40fc87370e51 0x1b540f0810d0466 0x1f5c3998149028e) (w 0x1efc3c986470e46 0x2b0438887150906 0x1a0443889570212 0x58c40c41b58a66)))))) (q (q (q (q (q (w 0x12c42dd81b50467 0x3f448c803100ba 0x2cc05287391296 0x86c11182870336) (w 0x66449a8a5702fa 0x20e4532820d041e 0xc1c18b8311062a 0x1a4c15682a901ba)) (q (w 0x238445788c904da 0x6662c3895910e6 0x1a820dacaa70551 0x171c34f472989a6) (w 0x3fa39cc68b0e6f 0x1f46517828904e2 0x27ee002800301f9 0xa1c138826d01fd))) (q (q (w 0x2b140d181a10442 0x28c41d340ff93f6 0x2ec38384628347 0x289656d88bc9447) (w 0x6d613681b50559 0x235250cca190f35 0x14ec24a4a3195b6 0x25439c819894fb)) (q (w 0x25615d82cd058a 0x4220cccadb1145 0x1cc405d87b50e26 0x5f417881e1101a) (w 0x3f405287d1050e 0x69c022815f01ba 0x1a7c2d484a104da 0x243402e84d3123a)))) (q (q (q (w 0x2b6c34786a109ae 0x24dc27f845e958f 0x156c3da86cf0eea 0x78440683430e62) (w 0x5f40598163125a 0x295c14382250336 0x8ec1888a65041a 0x243402e8ac712c6)) (q (w 0x134c26b85a9123a 0x1a8434f89330942 0x1a3c0bb81a715b6 0x6645188ac784da) (w 0x2aaa57dc095058a 0x15d41a18927098a 0x78439787c90f32 0x15942d7891900ba))) (q (q (w 0x844a581290cda 0x3c44f4819d005e 0x8ec0e282ab12a6 0xbcc532895f0386) (w 0x69c144828702fa 0x1a54136895902ee 0x62c39387348253 0x43410a834303f2)) (q (w 0x4bc09681e108be 0x1f2438e87330ee2 0x1c5438787bf0f26 0x16d425d81090e22) (w 0x14dc24a418b80ba 0x10bc1eb872788a6 0x1cce26583b9084a 0x3dc41c818b1232))))) (q (q (q (q (w 0x13fc155895301ba 0x257c116823b038a 0x206416e82f314ca 0x7c016892714ae) (w 0x5c069802b019a 0x25644ab8177034e 0x1a541368871120a 0x62e45781290166)) (q (w 0x1a5407884550935 0x126c2348abe95fb 0x27a401f80450e66 0x24144ac84cb15fa) (w 0x113455f4aff8d2a 0x2c0634a8afd0936 0x19cc1a1899f08c5 0x2c0425084c5124e))) (q (q (w 0x1ed43e487750f32 0x16ec0f087310e5e 0x295c0cd817d1296 0x8ec1888a65041a) (w 0x25640bb81a712c6 0x2bfc48c80b30d2a 0x2c0e07889e88f33 0x1743cc8b05808a)) (q (w 0x4a40c58aff1232 0x165431d4129915e 0x374084418b8c6e 0x95c10683110556) (w 0x17e450f81cd0316 0x126a2cac95902ee 0x24d23ccc49f0aae 0xb1457d88e10252)))) (q (q (q (w 0x2baa094c095059a 0x2bae3bd87d30ede 0x24140d481c713b1 0x9b418b8839050e) (w 0xb14457823b14ca 0x6a6166895902ee 0x2cc0d48761124d 0x295c14382230436)) (q (w 0x83407386810a66 0xc5c1888a651072 0x25640bb83070476 0xb3416288af04da) (w 0x3f405282868353 0x2bee022826d02be 0x259c583c533132d 0x1a143b887c90efa))) (q (q (w 0x2ec27f895308c2 0x257c40c81c50cde 0x2bec17982f114ca 0x5dc2a584430952) (w 0x374470895908fa 0x246257dc26d0556 0x11441ee8b0995ea 0x27ec07e806b0342)) (q (w 0x152c0af899702ca 0x24144ac847d03a2 0x27a2585c22111c2 0x2c2c4a94b0d88a2) (w 0xa241438a65038a 0x11457d892713b2 0x24144ac81770556 0x2c22585c26d11c2)))))))) (q (q (q (q (q (q (q (w 0x11dc41c8b0989a2 0x2764144802f02be 0x134423a4b0f920a 0x48457a85031232) (w 0x2c40af82051072 0xa1c1788b0f13d2 0x5dc0e881cd13b2 0x1dea587c953120a)) (q (w 0x16d456481e11542 0x6841ee891900ba 0x20e4073832d0436 0x299452b817d02be) (w 0x2c3c001803f0386 0x25640bb81a703a2 0xf764a9826d120a 0x2994550cabf050d))) (q (q (w 0x5dc00580030386 0x26542304b1184da 0x287c4704b1392ce 0x2c5e2998966962b) (w 0x1f243be899701ce 0x2ec27f84610ee2 0xbc44af88190cde 0x2c440e68b1505e6)) (q (w 0xf7449384430952 0x195c33c82a50d26 0x238445781a91616 0xb140e8854b12b2) (w 0x4a404a8177059a 0x17402b87e88353 0x2ec29987f687bb 0x248a3f4c68112ce)))) (q (q (q (w 0x1fa4415890b1592 0x2b4e3378ad28fd3 0x1c4c3c087e90211 0xf740f087310f6a) (w 0x3f405287d102fa 0xbc40af816501ba 0x8ec0e28a1f0556 0x16a4136847d034e)) (q (w 0x135c26984a10d3e 0x11623e8c68f0d42 0xf5448086670152 0x295c5178a650bee) (w 0x299222cc26d0d1e 0x20ea3f4c2f312ba 0x156c08486cf01ce 0x2941128963062e))) (q (q (w 0x29ac14380d70342 0x128405d8ad30fd2 0x58c34786a109a6 0x2cc143490184da) (w 0x19cc1a18a6508c6 0x1c4c4808811102e 0x78439887b50eea 0x12842d481a700ba)) (q (w 0x5f413685c102c6 0x7440e6859308b2 0x1a8426987d10d3e 0x110c0bb847d0d1e) (w 0x78453f81089203 0x59441483dd01ce 0x35c0528963062e 0x299405d8a6b050e))))) (q (q (q (q (w 0x69c48089171012 0x58c26b84a10b52 0x164c22c817d04da 0x1f4434f81d1039a) (w 0x11f434786a109a6 0x39c41543dd82ee 0x258c38983170212 0x2cc39880a50f6a)) (q (w 0x29ac14381e101ae 0x24944858a6500ba 0x58c22c817d07ba 0x7443e881cd0b26) (w 0x9b423e8177034e 0x134c250869f0b52 0xf7634786a109ae 0x1a84269826d1541))) (q (q (w 0x17d454f44598d1e 0x116453285f707aa 0x2c001800f0386 0x9b435084d307ba) (w 0xf56347847d02ee 0x2ae21eec7930f55 0x135c450889f00ba 0x1a7c35084a109a6)) (q (w 0x116645486850d1e 0x7322c9c2c5038e 0x5dc0e887318e72 0x4222c9c3d50b26) (w 0x291c4bc47d19486 0x134c29988a112ce 0x39c02b86a10942 0x59434288210fc2)))) (q (q (q (w 0x714454816302be 0xf5434782c50b26 0x164e541810880af 0x28ec480c67308c5) (w 0x17643514a7f91b2 0x26742424a8389ae 0xf761ee8758953f 0x1741b883a30b1a)) (q (w 0x23644688a3b0aca 0x236c2d485d30bbe 0x12a434787390d3e 0x1a0402b81a70eb3) (w 0x2a8439488d29543 0x4a40d4868f00ae 0x2bd445d4129812a 0x1c5c37e88230cae))) (q (q (w 0x1742da815f1196 0x2ad450f88b905e6 0x28940bb81cb1186 0x74454282c5112e) (w 0x6a615d82cd1192 0x7fc13781a10509 0x232439c81a88397 0x25409482bb059a)) (q (w 0x4a634781b4812b 0x6a609483d5158d 0x6d61d28a770211 0xeb42d487171185) (w 0x12121eac69f0d42 0xf5237ec7570f6e 0xeb445c805d0e72 0x2b8446543ad8d42)))))) (q (q (q (q (q (w 0x22ec45c805d1566 0x194c32c84d309ae 0xf560e8869f0d4a 0x57c45d8ae51045) (w 0x17455988cb15c2 0x195c32981d1072e 0x230c1ea869b0cb2 0x177c45c47178d16)) (q (w 0xeb438bc3d50e2e 0x232444b8a2507aa 0xeb615d82cd058a 0x2b0c1eac9d9050d) (w 0xab418a804714ca 0x1d5e13683390552 0x16ec1a18a4103c1 0x249c0cd894b0976))) (q (q (w 0xc440be89d9041a 0x29944b18285050e 0x69c02481c51562 0x9b419c83690eae) (w 0x1740d4887312b2 0x31c06689e88f6f 0x2cc22f84ff1032 0x11c02482ac9483)) (q (w 0xc54582896294ef 0x1d5c14481cd033a 0x9b453b887312b2 0x123c35a86669543) (w 0xc5450f896305e6 0x9b453b81cd040a 0x148e2918560891f 0x2a842b4848f0ead)))) (q (q (q (w 0x123e43989590672 0x1d5e43989590ead 0xbcc178848b0a45 0x73418a8a1f12c6) (w 0x100c24789d90eae 0xe4c1e283cf0812 0xce40e887b70722 0x9b453b81a910e6)) (q (w 0xac4f4448f872e 0x9b41438a57014a 0xeb4166848e8a47 0x16340e98572891f) (w 0x1f243df87a50f36 0x16bc2b287c70f96 0x185c30c89c88eaf 0xc5453285228c33))) (q (q (w 0x21cc4ac82a9055a 0xeb40d4826d14ee 0x43409647b7859a 0x2ec49a80f71072) (w 0xb7c4b18afb09fe 0x1134242893485bf 0x78423b81070882 0xa240be81a1005e)) (q (w 0x21cc0e889d909a2 0x17e45764aa1859a 0x287a558c6a90d7e 0x8d43368ab105ba) (w 0x13fc1194ab3847e 0x2a844938ab31573 0x1ed43e2872d0f02 0x1e8c3d480dd0fa6))))) (q (q (q (q (w 0x7ec18a858d12c6 0x73433f85650b5e 0x21cc13681d112a6 0x15ac0d382cd0352) (w 0x39c57584848e5b 0x110c25483171072 0x249a550c68115f6 0x299449a8aa107aa)) (q (w 0xce41b481c50706 0x9b453b887312b2 0x11dc0ce8b0c87ab 0x276426883530512) (w 0x192c2c64aa190e6 0x42423081df158f 0x2b8621b83c083bf 0xf7c2324aeb8b52))) (q (q (w 0x854325861907bf 0x2bac0f0858d0b1e 0x43408781df020e 0x1dcc097812d003e) (w 0x1c3c39787a50e3e 0x1f243a587bf0512 0x1f2c41c8357033a 0x2c1424587c70f9e)) (q (w 0x2ec49a8ab101ee 0x249c3378afb09fe 0xb7417888191542 0x252c4b180dd0a46) (w 0x19fc18a8235047e 0xf544a981cd0e5a 0x255c19c836903a2 0x29dc438890310e6)))) (q (q (q (w 0x6a4247891904da 0x1edc0d382cd075a 0x86c3b04107812a 0x1a0407385330446) (w 0xc4449a8839041a 0x249c1c18307062e 0x2cc4ec81cd12c6 0xa1c52b8a1f0a46)) (q (w 0x1edc083895f05e6 0x74453b848f1232 0x21cc4ac826d0672 0xb3404a83ad0352) (w 0x11844d88ab0820f 0x20640efc66f09fe 0xb7417982f112be 0x73411a823f162a))) (q (q (w 0x262422184a90092 0x7864a9887303a2 0x257c3df86a91341 0x16bc2c486cb0f4e) (w 0x86c4a58aef0aca 0x299452b819b044a 0xc4418a8533041a 0x57c1538839060e)) (q (w 0x8560d4887312b2 0x2cc4ec81e1124d 0x6821eac8730672 0x13445508477005e) (w 0x782247c28910e6 0xf5424789270176 0x7ec58a82f11032 0x74410a8049039a))))))) (q (q (q (q (q (q (w 0x21cc136833906d2 0x2b020f0c1a912a6 0x295c05982230436 0x2b241068a65050e) (w 0xc4418a80e70a66 0x57c1538839060e 0x24641c984b10092 0x2564136833903c2)) (q (w 0x6a449a895310e6 0xbbc247892683c3 0x148c4c4839307aa 0x24d40f082a5008e) (w 0x19e4349869512a6 0x6a408386530cae 0xce416681d104da 0x2af2083c095075a))) (q (q (w 0x2541d6868f156e 0xb341628107115e 0x110c37e83a28353 0x2aec45388a10686) (w 0x12c42d485c109a6 0x66434f86a100ae 0x2541d6868f06d2 0xb341628107115e)) (q (w 0x227c340805d0352 0x6a40cc869f0b9a 0xeb408388af0d1e 0x15e04a82cd058a) (w 0x167a083c6410745 0x1ce447041a98ace 0xe4a0f0c057059a 0x1a8419c84cd09ae)))) (q (q (q (w 0x1a3c1368a7703c2 0x15c4708899150a 0x74416282cd012a 0x25f44ca848480af) (w 0x110c3428371094a 0x1b543248298812b 0x1efc3da87d70e86 0x7862c587a70f52)) (q (w 0x119410ac9b10d7d 0xf563df879a875b 0x15c22e0c7930f3d 0x43c096464193de) (w 0x1bf63da87a88c93 0x242a396c4ff0129 0x204579472f8bbe 0x1fc0408a268e87))) (q (q (w 0x51c0a4810d0216 0x24dc299883a8f37 0x69c06e82ac8f53 0x25f634586a08f6f) (w 0xa1a3cec7b50f39 0x2cc36687b58cbe 0x268622e846309da 0x35a4d8c1c50551)) (q (w 0x2c366850f0a2a 0xc441064a278006 0x2ade2ad84989543 0x52552c4c51549) (w 0x126424e80a914ee 0x2aee2cc8a2a893b 0x2af653b83830399 0x2bae00f80210519))))) (q (q (q (q (w 0x2bb634980a512c5 0x2bd62de85b31225 0x24da582c6010d95 0x1b5c4944b0d8dae) (w 0x2ab6556877a9623 0xdc41a184850aea 0x1b5c48d4b158aca 0x2c6e36b89549633)) (q (w 0x231a58ec6d71195 0x279a15ec959057a 0x1042d149e7846e 0x2c863318284963f) (w 0x1dc43e4877d162d 0x2c9633182889647 0x21f9c3f300f5 0x1c457942ff85fe))) (q (q (w 0x125a593c12d025e 0xb8c5934b298a6e 0x51c041808115e6 0x20638e87230292) (w 0x2ba202dc05b074d 0x2382591c4431646 0x6741444b2b8db6 0x11740928146965b)) (q (w 0x1efc3b7872308c6 0x120c3bd877f0fa6 0x19cc22184a50686 0x1dee11f82a8824b) (w 0x9b44b1823b0559 0x1ac43e9c20d0eff 0x1b5c4714b2f8ca6 0x2cce2b2858a9663)))) (q (q (q (w 0x258a4d8c6931361 0x29b41444b358d26 0x230409288b894db 0x163259bc5d30bbe) (w 0x2ce634283710aca 0x83428782250d9d 0xc5401580a501ae 0xa1c14281630622)) (q (w 0x2cee13682f3065a 0x2cf616689d111c1 0x15c0eb86810eb1 0x133446a84d311a6) (w 0x1d6616688e1167a 0x123c056815f01f9 0x2c2c493839313b2 0x11415281c515f6))) (q (q (w 0x241423e826d03a2 0xd4c0d04b0b862a 0x15d259ec28908ee 0x2ccc33685651402) (w 0x2be430a894b067e 0x11c01e824715ee 0x246459e89d90086 0x254c573892715ca)) (q (w 0x195c349883913f6 0xc5458582a902be 0x2564482895f14ca 0x74417782f304da) (w 0x1d5a500c68108fa 0x10dc1b486370bf2 0x292c2f38ab315f2 0x2cb4010802f1296)))))) (q (q (q (q (q (w 0x256417781d10512 0x19bc4a9867f047e 0x257c178881909fe 0xf7c579475785e6) (w 0x4b430b864b0422 0x1dcc2c7858d025e 0x1d2c3df87a50e3e 0x1f3c3e583690f92)) (q (w 0x92455887330f8e 0x240c482895912ae 0x13fc337867f10e2 0x192c30c858a8423) (w 0x118410983e1021e 0xb7c35f812f025a 0x1f2c38e87ab0ee2 0x1c3c3df87930f92))) (q (q (w 0x12ec08487110e2a 0xb400f82111232 0x19bc05d84ff0eae 0x75c0ee81db0492) (w 0x21c4481895705ba 0x8b4179895f0d52 0x19fc1788819047e 0x1a5415481c512a6)) (q (w 0x8464e8831504da 0x1134144802f08ed 0x9b4108892701a6 0x3c441c801513a2) (w 0x299449a80f901ee 0x27444ac89051402 0x3743ac81dd03b2 0x15c12481d7059a)))) (q (q (q (w 0x2b9c58489268423 0x195c349883912a6 0x1a0458582a902be 0x299418a82ef04da) (w 0x157c31b421392b2 0x1efc3e586bf0bf2 0x2ec27f81090e22 0xaa4493823f0cde)) (q (w 0x84c49a8695098a 0x206453286a9062a 0x374136895912be 0x128417882f305ba) (w 0xb7e05d872c8427 0x29414485d301fd 0x1a7c022815f01fa 0x84c094868f099a))) (q (q (w 0x76c12481d10422 0x1d6413682cd00ae 0x9b457d82a881ff 0x84418a8ac28423) (w 0x2cca108c95908b6 0xefa109caef1346 0x84c4a984370b92 0x17ec57943df8492)) (q (w 0x5240a38573045e 0xdac32587230f3e 0x120424187bf0f26 0x42456087110e2a) (w 0xf7c48c84b1045f 0x8940cd894b0cda 0x14cc106820f0446 0x20e41838311062a))))) (q (q (q (q (w 0x11c01e88190552 0x2cc068804501e6 0x249c14382850a46 0x37413686810422) (w 0x1aa4438890312ae 0x9244ac8b3b12be 0x163e124832c86d7 0x1c4649a80f90a45)) (q (w 0x19b4117436b86d6 0x66c48c88191296 0x134405980d10446 0x14cc4938287050a) (w 0x37413686810422 0x257c438890312ae 0x83c18382491676 0x25641888315041a))) (q (q (w 0x163c18b88390546 0x1c1c22f42118942 0xdac1088710845f 0xcb2108c58f0546) (w 0x92407f8211154e 0x75c0ee81d903b6 0x3fe3ac82cd00ae 0x77a108c0a90ccd)) (q (w 0x77e05d84a90886 0x77c49389d9091d 0x39c4cb41df920a 0x2ec33784ff012a) (w 0x77c48c8b0f124e 0x70c11f8953126a 0xa9c32b86930d2a 0x257c40c83150efe)))) (q (q (q (w 0xbcc17882ef14ca 0x9b40e8854b05ba 0x1a043b041df92b2 0x88c14380b30a66) (w 0xa8e13680e7050a 0xf7c23486a70ccd 0xdae268894b15f2 0x2bc41efc4b11231)) (q (w 0x71c4a9856906d6 0x249c4ec803f14ee 0x8940cd894b0546 0xa1c14280b30446) (w 0x9b412486810a66 0xc5c41c8307120a 0x163c18a8311041a 0xac57f42a392b2))) (q (q (w 0xab455e8287050a 0x144c367436b84da 0xe444f485991456 0x14ec53b848d07ae) (w 0x256424e8b010a6e 0x15d2234c2ad120a 0x42432587150b82 0x1b3a246c6731446)) (q (w 0x1652247c95f0ab6 0x1e7c1d38577082a 0x1f243c9870f0ea6 0x9b452087710eee) (w 0xd0c33980b30976 0x12740058abe893b 0x66c4a58469091e 0xa1c142802b044a))))))))) (q (q (q (q (q (q (q (q (w 0xab44ac8311041a 0xc541b5891904da 0xdae22d81d10b1e 0xa1c24d8a7713b1) (w 0xdac49384c5089a 0x9b415682a3126a 0x2b0456442a3920a 0x1aa410989190962)) (q (w 0x249c4ec8a2712be 0x262407385331296 0x2cc11182250336 0xa1c1428953126a) (w 0x19e434986950542 0x20e410682a30ca6 0xc1c18b8311062a 0x9b412481df0b1e))) (q (q (w 0x1c1a0efc90512b2 0x2b4c05d821381ce 0x24cc4928917106e 0xbc453287e9102e) (w 0x35c00587308547 0xa8c535828702c6 0x128426984d7062e 0x274456d89630efe)) (q (w 0x1d640ef81290d1e 0x76c0e8826d01fe 0x15c0eb81dd03b2 0xaec46440ff859a) (w 0x2b4c109882283af 0x232c400815f0176 0x2cda0ecc2f305e2 0x208c07385330d02)))) (q (q (q (w 0xc1c0b1815f1002 0x22ec45c81d9065a 0x1a7c25084d309ae 0x289438b82490d42) (w 0x3fc54281d70576 0x74402b81db059a 0x1e8c54e83a280af 0x76600180d681ff)) (q (w 0x11415441db8016 0x77e252896683bb 0x15a109c7bf0f4d 0x1b5c43b40578592) (w 0x21cc09488468493 0x5dc42582cd0576 0x11d202bc2c900ae 0xb9c10641298a1e))) (q (q (w 0x30c57442a385ea 0x81418240c38cee 0x159c2ce430583f6 0x11a62218b1286d7) (w 0x1c92247c317054d 0xb34457449d8e96 0x1ce422c4577858a 0x15c2bb82bb112e)) (q (w 0xb1402b85770332 0x66632d858280af 0x116648d83431299 0x5d401382230341) (w 0x16562fb86b48b1f 0xe522ccc5f30c49 0xce41c843958672 0x15a619e85688723))))) (q (q (q (q (w 0xd9a1c7c339071d 0xcdc1b04367866e 0xd8e19b836286c3 0x26021b2c33706c9) (w 0x5dc0e445c18996 0x73e0bb81ce8393 0xe4a0e6c1770399 0x17c430943938672)) (q (w 0x6860ba81a08c27 0x6920cfc175033d 0x17cc50641a582ea 0x1ad634789628c4b) (w 0x1a7a383c68d1479 0x5d44f347118d1e 0x17fe2f485fe8e2b 0xd2a0d9c16f0365))) (q (q (w 0xcc41bd434b865e 0x119e079846686f7 0x258238bc5ad1671 0x19ac4b4471d8d0a) (w 0x1c960738ac88e47 0x2b42396c66f15d1 0x128c377473185f6 0x1cce3498a328ddf)) (q (w 0x25d20e5c2090395 0x17ac30c475787a6 0x78634381e08c33 0x12323acc00f12e5) (w 0x1a1458a448d8176 0x1bce37980008ec3 0x6a000c6f10001 0x1c24051401b8df2)))) (q (q (q (w 0x7e639a81f88147 0xf0a378c75b0785 0x1d8c1e146f98eba 0x1c263b283e28787) (w 0x10021f1c76707c5 0x1da420047358ed6 0x13963c384e48803 0x19423adc7b90ca1)) (q (w 0x1f2400d46518f76 0x1c263e487088037 0x1d6a272c7c909c9 0x1e4c1f1475b8f92) (w 0x1c7e3a5871e87c7 0x7e2051c74b0145 0x1f0437841f98f82 0x1be63e186f88de3))) (q (q (w 0x1c12000c7b30001 0x1e2437947058f12 0x1c0e3a487028de7 0x521e6c3cd0029) (w 0xcdc00a433b8676 0x1d264268014866f 0x523a5c8ff0029 0xcf400a43398672)) (q (w 0xf1e1e38014867b 0x521e9c3d30029 0x23dc00a475d9102 0x1d9647380148ec7) (w 0x523b3c8eb0029 0x242400a4769919e 0x1dc647780148ed7 0x523b9c8b70029)))))) (q (q (q (q (q (w 0x23cc00a477791f6 0x1e2644e80148f0f 0xf5a00ac8070029 0x21441eb40138026) (w 0x2600483d68f27 0x1e4a007c00f07ad 0x5ec2b443d790de 0x1d260b587488ad3)) (q (w 0xcf23a5c86d0e95 0x20fc3ae433d82f6 0x1d8e43287628ebb 0x1d9a3b2c8550ec9) (w 0x212c3b4476790b2 0x1dae43b876a8ed3 0x1dca3b8c85d0ee1 0x21a43bb4773908e))) (q (q (w 0x1e1e43087868eef 0x523c4c8430f11 0x1ccc15340158ff6 0x1d5e1e487568e67) (w 0x1d823acc0030eb1 0xd4c1e047618b5a 0x27a23c9c4370baa 0x2564004800f0026)) (q (w 0x1e9e4b585728f47 0x6fc3d9c6930b45 0x65413882888f73 0x10dc2f183be8f77) (w 0x227c1b888a88f7f 0x112c1b986ec8f83 0x1c221b9c4830902 0x14041a08073083e)))) (q (q (q (w 0x64c144441f8bf6 0x1582384c26d0a03 0x16dc45347c38856 0x1d0c0a447c7913e) (w 0x1d0e0a48083028e 0xa123e4c4b7124d 0x72c13787fb8056 0x111c22287bc8397)) (q (w 0x201e05d845e888f 0x192c146817d0ae9 0x19cc22f845d0166 0x278a40bc9a512d6) (w 0x20de36786cd043e 0x1a34426c4c90d41 0xac11281a090a3 0x1b3432f8285050e))) (q (q (w 0x72c14348558d9e 0x197424d486984de 0x115407780b090df 0x44e063811304e2) (w 0x3dc440c3170555 0x117244ec69504da 0x1ac436648b789de 0x6000870a919f)) (q (w 0x1632385c3ef00f5 0xe041dc48e78356 0x23be28b89b291d7 0x1da2479c0d308e9) (w 0x23de004800f0026 0x23ee02e8343074d 0x1c3247fc0f51371 0x3d44f9490592fe))))) (q (q (q (q (w 0x258607c8b029213 0x17fa4b4c6150c6d 0x1bc62f486f10f5e 0x28a24b9c26d050d) (w 0x25d60bb85f3047e 0x1632000c0010189 0xbc440d403b8076 0xbcc4b940c585e6)) (q (w 0xe601c803a9303 0x295a01dc5650ae1 0x197c366498985e6 0x16724d1c2f30516) (w 0x113423c49b98706 0x278e21d83ba93b3 0xe924f3c5f90d91 0xbc19b49f380ba))) (q (q (w 0x283621083a69403 0x682512c1c50561 0x1a544b14a278c12 0x28ce069876a9457) (w 0x1fa617988770fd1 0x28f622680d108f1 0x23da500c1751401 0x17b42b848f791be)) (q (w 0x4c19c4a418bd2 0x187c0e2859e953b 0x240078770954f 0xcb2558c9330026) (w 0xc5c1964ab3862a 0x2afe048809a957b 0x2b0634a89610931 0x9c40658a6d1679)))) (q (q (q (w 0x3e424d4ac3930a 0x2382564c695070a 0xe8a568c6dd0dc2 0x3444b94ae5868a) (w 0x8fc1064ae785e2 0x196c35885a30b3a 0x2ba636786cd0c12 0x2bbe2e48383077d)) (q (w 0x2bc621384310f45 0x11d423b83eb06c5 0x2be600280cb15ef 0x295a57dc6b10d95) (w 0x2bfe51a82fd0342 0x2c0652b8a6b0341 0x1b2a581c61f0b49 0x2c261068a290c12))) (q (q (w 0x126424a804701f5 0x2c3e0078a009617 0x2902222c445116d 0x10742a948b792d6) (w 0xbf44f64b1389ea 0x95c127820c962b 0x5e40ba8284966f 0x2cee36c894c9673)) (q (w 0xcb259ec13901ad 0x25ac2b84b3f966e 0xdf41c28a9c9683 0x2d0e2268984953b) (w 0x15a21a8c3510781 0x8c1db45698bea 0x32c23b4b45877e 0x1fee3fd8286968f))))))) (q (q (q (q (q (q (w 0x125a5a4c6151665 0xcea5a5c38501f2 0x133c4e54b4d88aa 0x2d4625086a0969f) (w 0x2cfa5a9c0e51059 0x177c26c4b3f90d2 0x1fec513828496ab 0x289e32986590d96)) (q (w 0x28321bdc74f06f5 0x2ec396474f80b2 0xd042fd8570941b 0x12fc48c45fb8cda) (w 0xfb41b14b578982 0xfec1fc858896b3 0x17c032876887f7 0x2d760db82a896b7))) (q (q (w 0x289a5afc4d51375 0x3741534b61960a 0x274443d4b63834e 0x2d9e299846896cb) (w 0x1b325b4c6d71129 0x1a040924b6b8aaa 0x18043644b6d8a66 0x2dc62e9888a96df)) (q (w 0xeb6322864b0759 0x191c3cf89f908c9 0x19b41d686bf0ae2 0x19161a183a288cb) (w 0x1632323c03f163d 0x11fc240864b052a 0x1862325c48713fe 0x1b744494b1f883a)))) (q (q (q (w 0x2dd6294881e96e7 0x102624c84090721 0x2dde44185b11119 0xd2e374874d0695) (w 0x1d361448a6d0341 0x15fa563cac70e39 0x2da25bcc6050336 0x121c0ef4b7b85e6)) (q (w 0x118c13f857483bf 0x16742cb859e84ff 0x26944b5827e8b2f 0x19cc522427f8ce6) (w 0x2df62b3857e948b 0x2dfe3ba879d0ae9 0x126a3bdc2430ef5 0x1a144b34b81889a))) (q (q (w 0x1a3c0ee86b49707 0x105431b41dd84da 0x201e1a18806970b 0x1d725c3c0450399) (w 0xaac15480a5008a 0xad418a887a9713 0x1ac443c832d041a 0x1b3442a862d0c12)) (q (w 0x1ff417b862d8d9e 0x224427b84f9112a 0x1b8443e84ed107e 0xc544f086ce9717) (w 0x1bc24f0c311064e 0x3a417f4217842e 0x1d7c1e1837301c2 0x12044ce858886e7))))) (q (q (q (q (w 0x18044c58ad8971b 0x20fc448862c971f 0xe9408184808c5b 0x3f25c8ca3f0e02) (w 0x2a6412381510086 0x1b2207ec6270d86 0xaa407e86c38cbe 0x1eac2c681a7054e)) (q (w 0xad443d83151722 0xb9c1518879166e 0x221c1b8862d05e6 0x15445c5888510a2) (w 0x21f441f889109da 0x220c2b485a90dc2 0x2b6444585650bbe 0x1a7c2e3888d0cfe))) (q (q (w 0x15465b986d9112a 0x69c240899d0b19 0x2e2e15582a901ba 0xdca07ec29d01f9) (w 0x1c7420e841709c6 0x1c7c3808b91025a 0x1d743d687ab002e 0xa9c0d381c30b1a)) (q (w 0x197c13a86c901fa 0x2e443d83151716 0x21e459b87fd056a 0xbcc17382f70546) (w 0x20f4448862d05ba 0x21f441f888f10fe 0x15942b485a90dc2 0x154433f8ad91116)))) (q (q (q (w 0xdc4350854b09b2 0x220c2e3888d110e 0x1b6444a869f0bbe 0x10545c840fd96e6) (w 0x8fc2c686370f56 0x2e1214ec371034e 0x1e2c2c485530c2a 0x12043c084870dfa)) (q (w 0x1b1c14e82a701ba 0x9cc59b832d0546 0x2c7a14ec3711716 0x16242a9810d021e) (w 0x127437e878b028e 0x39c3c28781090e 0x83440f820f0e4a 0xc1c1888315062e))) (q (q (w 0x21fc41e8891053a 0x16a4370887d107e 0x19fc56c888b0aca 0x223444383710aa2) (w 0x146c3fe88830b8e 0x1a7c2ef84d901fa 0x22545b986a10a96 0x2bac04d429d8db2)) (q (w 0x18241b9c2410342 0x10843658b090fbe 0x1c542c7865f082a 0x2cfc43482870aa6) (w 0x21e43c582f3051a 0xa7443d82b50c96 0x13641b880fd08da 0x152c41f8891110e)))))) (q (q (q (q (q (w 0x2b6435086e110fa 0x19fc2ef88830b52 0x225434f85c7111a 0x3f62a88b730db2) (w 0x43c01980550f79 0x51c0a481090216 0x1ff440f80bb01ca 0x1f7c20b816102b6)) (q (w 0x1e343a785531626 0xc1c38787210ea6 0x21e41798b3f102e 0x21fc41e8891056a) (w 0x1b8443e883f111e 0x22141a185510b52 0x177c44180fd10a2 0x225456c888b0d3e))) (q (q (w 0x147a019cb730db2 0x1f7c2cc8161078a 0x152c20a84210c6e 0x117c05f8878853b) (w 0x154c3c689a5102e 0x182436586af053a 0xca418a89e1041a 0x171c2d48311064e)) (q (w 0x214444283430aa2 0x1a7c2ef888301fa 0x21ec5b98ad91116 0x21f436c88950066) (w 0xce448883f0dc2 0x1d5422f8105074d 0x154c3c6878f134a 0x15c410c8af2820b)))) (q (q (q (w 0x1c7c3ce812f025a 0x201c11687790eea 0x207c16e82a30176 0x5840ad832d0ffa) (w 0x107420b87df04c2 0xd0c01981050842 0x3f442888850ce6 0x223444185650aa2)) (q (w 0x16a42e385df1116 0x20f4448869f15b2 0x21f441f888f10fe 0x2dcc36c88950dc2) (w 0x3f61798b608067 0x1a3c43d82b510f2 0x1b6444a80330ca6 0xce5b986e110fa))) (q (q (w 0x12dc44388511109 0x11a2082cb73095a 0x133c351429d8d02 0x41401944e38bb2) (w 0xcc0ab8b748067 0x1d3c0ad87de820b 0xd0c403877514ea 0x222c26785a91106)) (q (w 0x2b6435088850d3e 0x207c449868d10a2 0x1ff454b85290dba 0xcc2a7854d020a) (w 0xd0c4f8403394f6 0x19cc2b285ad020b 0x1fec5c489728a9b 0xd4c239454f84da))))) (q (q (q (q (w 0x1c9440f455189a2 0xcc55a88888c5b 0x121c4ff8aca8c97 0xd1405b801a8ebb) (w 0xbfc0c3807500aa 0xffc1e181b11392 0x1c5c085810f021a 0x51c0a485fb0b12)) (q (w 0x1e0424e896b0dfa 0x14cc18687850efa 0x57c2b2881f0e4a 0x220c1b885d31116) (w 0x21ec44680eb0c96 0x274433c868b0b52 0x20f426987290d4a 0xbc43fe888f10fe))) (q (q (w 0x20fc4488a65045a 0x2b6c44382f3112a 0xcc4448b7b1126 0x22340af862c80eb) (w 0x121c55a87391106 0x13fc22184610ede 0x221c254866f0176 0x2214019888915b6)) (q (w 0x22545bd889300ea 0x1d617882f30ffa 0x1ff402c80bb0211 0x22240b281630fbe) (w 0x14cc0ef40b78066 0x57c05b881f0e1a 0x2de34080331112 0x135c44184a101d6)))) (q (q (q (w 0xcc4448adb110e 0x207c07380b6830f 0x21ec347854f062e 0x135c4438883030e) (w 0x1d4019888915b6 0x8943e941878942 0x1b3436786530d62 0x156c5b483ff94ae)) (q (w 0x61c44982bf10f6 0x2224448883f00ea 0x39c5b3462d8066 0x18b23d6c8870c97) (w 0x22240b180d7014a 0x25cc13687fb0066 0x61c44982bf10f6 0x1c520c3c075110a))) (q (q (w 0x14dc55d462d8622 0x2bf41568499039a 0x13fc3d6800b0d2a 0xcc44488910d6e) (w 0x155424c87ac8e2b 0x22543678a2709da 0x35c05280a90e2a 0x66c11281630ffa)) (q (w 0xc5c188820d103e 0x295c41f8891062a 0x25cc059826d0ff6 0x221433584bd00ea) (w 0x22244e888930cf6 0x7320c3c1870066 0x2c05282a7046a 0xcb4349816301ae)))))))) (q (q (q (q (q (q (q (w 0x25cc3fd81870a9e 0x1d4019888904da 0x2dc55a8882830f 0x2b6c44384a901d6) (w 0x224c44280331112 0x2de0c3887b057e 0xa1410d85d30341 0x1ca435286590ff6)) (q (w 0x2dc019888909a6 0x18b63168a56830f 0x72c0d081fb0641 0x1fec14382850ba6) (w 0x134c39486a50cb2 0x222443d82bf1126 0x134c4e841cb8066 0x1eb628786ce8e2b))) (q (q (w 0x2da23dec4370c75 0x89438a88930f5a 0x295c18a8311041a 0x1d441f88910396) (w 0xcc444815f016e 0x72c0c3832c8397 0x143c508418780ea 0x1b5c43d88950a9e)) (q (w 0x72c0c38893057e 0x2dc03a80331112 0x2de320846280eb 0xb1c44982b516c9) (w 0x12120c3c07510f2 0x1df4081c3a30206 0x1a141b8827f0ea6 0x222c44683430aca)))) (q (q (q (w 0x12842d485d30b8e 0x221c22184d71106 0x1a3c3948885099a 0xcc44482b510f6) (w 0x1d443c82c71126 0xad443d868f0d3e 0x1d443c82c71126 0x29d40814075830e)) (q (w 0x118c3b78775090e 0x5f43b041038886 0x40c0598101145e 0x1a1422186730686) (w 0x135c4418b7106e2 0x1a842508729110a 0x222456d88870d1e 0x2a1438885a90066))) (q (q (w 0xb2c44982c310f2 0x2232019c07510fa 0xb2c44980330e72 0x201a019c07510fa) (w 0x3e45c040758976 0x61e37b84628203 0x72e25a834308bd 0x9fe29d84250ac1)) (q (w 0x1f9a2a7c0eb0909 0x105421e83a100b2 0x2a8237bc32f0662 0x11d23e9c32d1566) (w 0x23c23efc473005a 0xad444d47fd8db2 0x207e26c86a0900f 0x158241fc5a90d3d))))) (q (q (q (q (w 0x13e422f488d886e 0x239c43f49e18176 0x16a42e385e111f2 0x284637e83350662) (w 0xccc19884a90a9d 0x132c2b04a7b8d12 0xafc45a4a97886e 0x11ea55dc9031543)) (q (w 0x2392565c0cf06aa 0xdfc2ce4b13886e 0x2cfe0ca828c963f 0x67a4dcc6911371) (w 0xbdc3674b61844a 0x26be34889ae96cb 0x239e19a833111cd 0x11da5b4c2f70d99))) (q (q (w 0x1bdc5894b7186a6 0x2c4e15c88b48def 0x11da5b9c4b713c1 0x239a5bac47507d6) (w 0x23e2473c6870b6a 0x134c3524b7b8e72 0x29ec05f899a9713 0x133426988ed11d2)) (q (w 0x2e4e19783330942 0x2e5624a80470931 0x3d607a838b092d 0x2e5e40282fd1341) (w 0x2e525ccc68d0d3d 0x2e6e346844d0992 0x2e7634684cd0d39 0x16025cfc6010afd)))) (q (q (q (w 0x2ec5cb4ba186c2 0xccc5c9889b08c6 0x269448384a1065e 0x2e4e4788a7b0efa) (w 0xccc33b80bf08c5 0x173434f4b97865e 0x6543b088f48b9b 0x1a7c32c828902fa)) (q (w 0x19bc23180b30bc2 0x21fc075832f0666 0x226c3c086fd11ce 0x29ec3be89a5172e) (w 0x239425084d311d2 0x174c3524a7b89ae 0x180430383629747 0xcc4256854e974b))) (q (q (w 0x21fa5d3c6890666 0x97c31c4ba98576 0x108430a87e71757 0xcc41cf8589082a) (w 0x23ba19ac335065e 0xf023f3c44d098e 0xb543664bad884e 0x2ec617a86cc975f)) (q (w 0x2e525d7cbaf0239 0x1d6a5d9c6530cba 0x14f447f426784ce 0xccc198854e91ff) (w 0x2ede2288474976b 0x281257dc60115f5 0x239c47c4bb98a6e 0x2eee2ef85c711ca)))))) (q (q (q (q (q (w 0x2b6c47684b11769 0x21fc47387ab0e02 0x1a9455a85e111ca 0x22d44be88f90d0e) (w 0x1a92473caa11206 0x29ec5bd4bb58bc2 0x22d426688ed120e 0x29ee550890311ce)) (q (w 0x83432d821b14f1 0x8e45148afb0d96 0x18042e986310c76 0x23d447e884f0dee) (w 0x29ec35b8b930ce6 0x269453a8b971136 0x1a242a7877d0f02 0x133426988ed11d2))) (q (q (w 0x2a8448188e70942 0x22d419983310a96 0x213e2ef869e8def 0x26d23fec6f70ff9) (w 0xbc414384ed0166 0x278444d880513be 0x194c32c88e9172e 0x241c4dd884f09aa)) (q (w 0x12b43be89a50ffa 0x23c445a832f174e 0x23345a788ed0dee 0x178434f47fd9626) (w 0x239e26c86a4900b 0x11bc14448fd88b6 0x241e0ca846f8b02 0x23e419a85ad11ea)))) (q (q (q (w 0x195432c868b0d4a 0x23f447488070d3e 0x29d437e8a1108fa 0x239425f8ba70f02) (w 0x1a2437b88f10ffa 0xcd645a8ba9116a 0x23b2403c2fd1385 0x2eea474c3351732)) (q (w 0x17447485a901fe 0x12fc45a832f0662 0x1bdc47887fd11ca 0xcbe346880481ff) (w 0x3fc43f833511da 0xcd60be81f681ff 0xeda07fc0ff1575 0xdf421385d506a6))) (q (q (w 0x1ff60be85848def 0x179a43fc6210c65 0xe4424a48b583a2 0x23a6229849891cb) (w 0x15f247ac6610af9 0x23e6330858116c2 0x2b6247ec6950561 0x13b44f349b58d1e)) (q (w 0x9ec3ad49e18ae2 0x2846273854493cf 0xab253dc50f08e5 0x198c1564aa1837e) (w 0x2c4e0ca8a2e9577 0xedc5a283ed06cd 0x24009876696c3 0x2d325bdc925001e))))) (q (q (q (q (w 0x1a4424b8499071a 0x6541378284969b 0x26fe12589be9727 0x2e9e0dd824d03e9) (w 0xe525d4c6930551 0xedc1e0840b0082 0xb423883669777 0xdc40ea83a2977b)) (q (w 0x1bec44c41d58e2e 0x2efe05d80bf1006 0x8845e0c02f033d 0x23625e1c57f0afa) (w 0x29d40ca83a50b5a 0x2a1405987810512 0xdc4084848114de 0x22cc07580590842))) (q (q (w 0x2f1e17e8802978b 0x2f2605980bb137a 0x236440186730dd5 0xa244de819505fa) (w 0x110c26b88d70942 0x1bae32c84cf11aa 0xa0c0fb823503e5 0x19cc46c4bcb9452)) (q (w 0xa14276819508c2 0x12c0844bcd8d9a 0x26943758bcd1796 0x2e0c3c2877d1486) (w 0x29bc5428bc90a4e 0x1a2c347869b11b6 0x237c42586530cb2 0x110c26b88d70942)))) (q (q (q (w 0x6ca34dc4cf11aa 0x6ce2c4858d0462 0x8c628284531771 0x1bae212842f001d) (w 0x76013801d03d9 0x2ee6015801f03d9 0x21124d9c50d1365 0x1c044b34bc98d06)) (q (w 0x128c34085270ca2 0x2f2e0b981710886 0x1d825e6cadb10bd 0x267424047618886) (w 0x28825e7c3710e2e 0x2acc1064a218bbe 0x21540f486b1044a 0x1a8423686cd0d9e))) (q (q (w 0x2604179869f1312 0x2f46347886b02d6 0x29ac14380a50e91 0x77415481b71452) (w 0x9b4435816b0d6a 0x2ee43844bd38d1e 0x219c2588bce97ab 0x173c299886310a6)) (q (w 0x7d442d85db0bca 0x3740b7803d01f2 0x214c5e7886697af 0x2f660b785e50b9e) (w 0x2f6e299868f0d3e 0x1eec42d886316a2 0x2f5c3a480f1014a 0x2f5606e868f17aa))))))) (q (w 0x215c42d8b6d10a5 0x1a842698adb09ae 0x2f76370885e96db 0x218c57f87f916da) (w 0x37440e8bd5136a 0xc7411d82371092 0x1a3c0fd83150efe 0x7f9860e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1703885830509216145507382959587332),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(13,126033025614159698469126149),(14,792726454290980997),(25,1376296),(28,108203214755541699262603271),(29,107598678076773038438522948),(43,1843241),(45,812120101089506725772176728081),(58,12544240884268099248157),(64,314292731255246468189317730161955249549109068986220561),(74,287233222348656069942127542292),(81,130869245464505973024653331),(91,19275996696640531701773557191911440404),(97,102763306749625409194074141),(98,869298644079050780),(122,8191327264457945768071),(126,9335178537006515265704),(127,1491011),(128,74356907868130567932797063),(129,19608465954859660468607265971806699540),(130,19275915559573569796066474858685693972),(131,103669226351078687398985736),(137,968373436358566035),(146,19608161693956502602547372067463077910),(148,9335065929974743187604),(149,240186967125648048422222200844),(152,102265185853589),(195,59157542118928731860879054290394054676),(197,1062976519612530855),(204,1130533264211607716),(207,810742502202318980),(208,1026915284316102788),(209,103064763441275221303656456),(210,1026919682631049348),(212,9076870068535266418854),(217,59488916131983744046680402108340305926),(218,257518127491198472071571210248),(228,819750800968704134),(229,102762421346446116274118676),(230,1035923583082487942),(231,1035927981531652230),(234,487338849888236706186831970438570788069413),(235,136351656640553),(236,954848892909928583),(237,116558702747783),(238,1121500773102297223),(239,124825944730198057176080406),(240,2231322579063310946018978504687638),(252,14352044302795457003554),(264,9224480046619869487251),(265,3449191),(266,103065538357668497993728060),(267,37480722203628425615786021),(279,27808540860936797097721864),(280,1139534415481462938),(281,1117016415599001628),(292,16912769145),(297,8560158544446727987336),(307,1032478869355459468289500438581),(319,8302025743849005637833),(334,287230502265566441726428758036),(337,9335106449725394895010),(339,104465886920854),(343,99517413433477),(350,136355213918249),(367,309520072470535032056739766294),(374,9335106447525364908189),(380,8633927506343123763357),(383,15089733908562725355524),(386,1135011022027219100),(393,8633945526239057166495),(396,108203214782563847118823494),(407,16711868585),(410,1044931881915711525),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(421,2028429149014349121198275170451460),(424,70125667467949770584162437),(432,954875284611965060),(433,1026932878649892996),(434,1026937276696404100),(435,1026937276964839556),(437,9076870068535266418886),(441,2542568099300901199494519804879232591740412044),(445,15053002578593220976646),(455,963883583378350214),(456,1035941177416278150),(457,1035945575462789254),(458,1035945575865442438),(470,2535588435190223010516664742019092),(481,15053020595190753755202),(483,923326993851793540),(486,932334193106534532),(489,986377388634980484),(490,3449189),(491,119860593524899),(494,2941257),(495,1117002666804453463),(497,129661279064764051601522700),(505,1067447680156934276),(509,108203214755541699263078479),(511,626468390156264044685287506070),(512,126941269766614630185615374),(516,4990042280206309504225034221305990),(527,126035128835749417312296977),(543,589330793883496443754443243664),(546,102762974748767778006278212),(547,2150145892881844370974053398265860),(556,9298185943824139460677),(559,12544200349672429617172),(562,63140865368410444705342629295335899156),(563,869295344739147911),(564,2393611563733162676467502080507924),(567,574473397570495104619438817444),(576,12617996333166656798742),(579,3383639),(582,2109620689267213655184984040980488),(583,869295344537821334),(587,999917878962077846),(590,3547423),(625,1121531562515161289),(626,126035018123768025208995866),(640,815249400431542405),(657,74960337616136971368841336),(678,255046176716743414041964478484),(679,103367511405016791359471671),(680,8449622216635707965641),(692,15436906723),(699,16644472873),(701,9335174023512826806453),(711,125355601207437),(713,287229897655069168270275936264),(714,138555311210682),(715,9187586565073144701154),(716,131407076245678),(736,1013428127551529110),(742,136905708331209),(765,107599010100150317097787465),(767,1639378441399271468),(774,9335097462319832735908),(777,1135037413527748780),(780,274853821881965740856030101538),(786,131407076188334),(790,70729281750959153810415793),(800,103065206253218178899132484),(802,812120101569158107083049582600),(803,9076843046387410083975),(804,85837127803408787481796628),(805,292188911514715843286486212628),(808,129359564235807841105625138),(845,5132066198522612890095979745247254),(857,9076816018191502762162),(858,1121500773102297238),(865,139104060407987),(884,14351864145614343290884),(885,8634089656273023344775),(886,14647012050793696116740),(887,35062427851553545898213396),(888,37480722203628425615786028),(889,14942159955973048942596),(890,9924825742699498405954),(891,8449581681490282537161),(892,14499618272979467206722),(893,1139548159443640477),(894,3481959),(895,124826092412252981700476978),(896,3514711),(897,3350797),(898,3318031),(899,136904768676053),(900,824258248953725061),(901,887303695062114436),(904,16712007863),(906,136904298897591),(907,13208332683068834390054),(908,2474746158743703565119202219507734),(909,3416349),(910,103366958043230825345597513),(911,3547421),(913,9150431835156351197269),(914,1540287703248609311),(915,9076811514592278274246),(916,136905708282069),(918,102763306749625409193877524),(919,1121524414547656776),(920,139100369068205),(921,8634116662475879710870),(922,130568047225458517709733902),(923,16712122599),(924,2040039),(925,14905446625006743552034),(926,3416373),(927,3547445),(929,3189150858733424164177580376735060671508693009),(930,3547447),(932,80273342496803),(933,80273342496875),(934,8412530547011919970436),(935,99135754568064471178706961),(938,3449161),(939,9335043413626075128008),(940,38884340957047103400135936313234882695),(941,126035018231867610875183154),(942,8376927353406708660923870835425302),(943,14610298737421724516418),(944,2353014560200310521600771635838998),(945,1026900988382969956),(946,900800198816596040),(947,954843394345042004),(948,864771401797632064),(949,1134987379439861884),(952,963850593599782998),(953,819735405523927094),(955,1035908187637710950),(957,1108016912255041711),(959,1107986125795221654),(961,103366241001619),(963,1008886589873487968),(964,810728206269186100),(969,8449622214436684636296),(972,9076811512392852226198),(973,3189150858733221330172583010611119795462086660),(974,3481957),(977,1117012568181407864),(979,126034796825896133218549796),(980,1135024764445753439),(982,1139540463198052540),(985,8560329705973257527462),(986,138001327235220),(987,1107986125592780823),(988,8560329705973257527465),(989,1031423831812767891),(990,1062977070509400240),(991,8302007721203017785480),(992,8486403092793753395252),(993,1013431976714764495),(995,8412616116501197168692),(996,1117009263874285657),(1000,1950107018639605768),(1001,70729281737445605679399074),(1007,990910679573217413),(1011,1139528917520589001),(1012,869298644079460476),(1020,76473745429462148946714659),(1021,103366241173637),(1022,1062977070777794597),(1026,16712122537),(1027,1139536614571548829),(1035,8458230324885248585012813404741700),(1039,9187586557375355191496),(1051,76473192157747075364536482),(1055,16712122473),(1062,136905708200149),(1063,16712122569),(1064,16711868629),(1066,9335079442970970595496),(1076,1026924081684324520),(1079,9261373529272213880982),(1087,1062977069301235887),(1088,9076667379610442522774),(1094,1013431976714764489),(1102,968380035039142047),(1114,9150634525732254580777),(1115,15385107033861393260612),(1127,139102986404027),(1138,4990042282019735149658621567631494),(1139,9187523506980572004552),(1140,9076798003793396162710),(1141,65289669037080275546341511),(1143,9335025395928628043977),(1145,8117540287063797440645),(1146,1062977070777917636),(1147,981897982156210240),(1148,70126147096801536703266948),(1149,812120101569158107083519369257),(1150,7932955736241568268438),(1151,8302007728899800424583),(1152,102762421305909871135719444),(1154,3137817),(1155,574473397570495104619438817449),(1156,74356907868128918866485383),(1200,9150553435095270719608),(1201,1107989974220185750),(1202,846776247090651269),(1203,103367511432038939215175702),(1204,129756332163183),(1205,3416421),(1206,2089320948503085798949074168365064),(1207,3416445),(1208,1071984270166614182),(1209,103366375415956),(1210,1139542110049312935),(1211,837756402579759253),(1212,1544783052176261128),(1213,9335115471769868869780),(1214,16711999704),(1215,3383679),(1216,1139516820879220884),(1217,7969952822025367224453),(1218,7969952822025367494789),(1219,1067452076055625780),(1220,1139516820879220900),(1221,139104798736604),(1222,1135030809477513246),(1223,1134975282261262366),(1224,8006751685094735937600),(1225,136903694819497),(1226,2810197),(1227,1116958684728524830),(1228,15237560108917197619262),(1229,103669669072943054303297556),(1230,2941271),(1231,107598678058756989319151652),(1232,6896645719727638112269359454502980),(1233,9335043399330074755220),(1234,3416405),(1235,8597047495454515265576),(1236,1139538264443338948),(1237,70126220951342272721903785),(1238,968378385771675798),(1239,8523368657784919367830),(1240,1040435979809603759),(1241,8302007727800893153481),(1242,16711983287),(1243,6863004042621361627236),(1244,8781695141208057897161),(1245,16711876809),(1246,135802303979668),(1247,8633945523490613698722),(1248,7969952819276588228756),(1249,139103590645948),(1250,139104060145843),(1251,8560320674033514651784),(1252,2150158270771006118241827568320546),(1253,16711876823),(1254,972887478728573000),(1255,9076622340864785694855),(1256,16711876791),(1257,138555109081185),(1258,1139511323186667667),(1259,117110606307475),(1260,990910129817288852),(1261,106115624304809),(1262,7933005284632488460420),(1263,1139548159443738805),(1264,7221164292122016912313637610954820),(1265,8560194582591139094664),(1266,9335025395928627650708),(1267,8458066897759923964227587458506773),(1268,1116972980930379896),(1269,139102986543292),(1270,139101979771037),(1271,2924885),(1272,19275915559573569796066474858350149652),(1273,99135754527527676485877801),(1274,1139510223473713300),(1275,855784546259771542),(1276,3514709),(1277,117658348609669),(1278,127554691555464),(1279,3383655),(1280,108312969494662),(1281,1139541563179573456),(1282,9335052421375286984858),(1283,9335065933273479381197),(1284,123158188204128),(1285,1139548159779184797),(1286,12544348968460132958237),(1287,1139538263033618601),(1288,1008928926910234782),(1289,968374537145335958),(1290,1139511323186667668),(1291,905329639316308104),(1292,3121509),(1293,136904768807128),(1294,8560320698775009566884),(1295,106115489980583),(1296,136905708183753),(1297,287228688618555570703850192904),(1298,74357461157846294518423702),(1299,9335165015761937146024),(1300,9335106447525834768546),(1301,968378385771700374),(1302,16712007911),(1303,100617461989524),(1304,1121520015158984768),(1305,76170185763930494244798588),(1306,1139511323186667653),(1307,9335160511064878760114),(1308,102762273731957281459183645),(1309,8412616123095850721344),(1310,8117535783463230546077),(1311,3514697),(1312,13134604256868827963460),(1313,3547417),(1314,102762421323925919114084425),(1315,98966516178965),(1316,130857723297873),(1317,76171108339870595208839340),(1318,99135643847059385736527913),(1319,130857454403665),(1320,9076816018191838306482),(1321,8412616116498780954676),(1322,8412616117598292582454),(1323,103366375415972),(1324,9076816013242425368754),(1325,129204898652212),(1326,70730683680981960566825122),(1327,1031427681043259565),(1328,14610298719827390726178),(1329,99135754527523827993837609),(1330,8633945525140149616802),(1331,2924873),(1332,900805693085909013),(1333,103366375415941),(1334,99517749108884),(1335,12886393012),(1336,105565196386359),(1337,105565196656692),(1338,3481929),(1339,1107994922022486151),(1340,9335097462319832473764),(1341,9335065929974743187652),(1342,74357239914028594649227462),(1343,6896583826352857004366684597256212),(1344,138551351017569),(1345,1121531562515243209),(1346,12886393000),(1347,3449113),(1348,6715317457704702353462),(1349,819741999438938135),(1350,116561118240852),(1351,8560320698775009263749),(1352,138550679707702),(1353,138552692973652),(1354,8449599696438547349637),(1355,1013431976714756297),(1356,9224480046622218576019),(1357,8523260544995784310824),(1358,579421832775745762476176982148),(1359,108505446138378965351972886),(1360,9076838516396282683542),(1361,157908964938879235701076567981177285410836),(1362,9076811516241478590614),(1363,9076843046387410460847),(1364,1044961022799618212),(1365,972895731307806868),(1366,2924887),(1367,130857454641328),(1368,981902380337037398),(1369,869298094457880751),(1370,16711950537),(1371,74357239941053491283902614),(1372,74961702720203633743077461),(1373,1108010315185176726),(1374,869298094457880735),(1375,4219251282054889266484086431613062),(1376,614085362838499057492575682680),(1377,534854480019716591760165847187),(1378,117658684211351),(1379,487341176321185540725606491530273262977062),(1380,7969961829224622252167),(1381,8117540287063193264261),(1382,1013416031244697630),(1383,819740899793092629),(1384,16644571233),(1385,12544348967910377070621),(1386,1139547610023633092),(1387,954848893044170884),(1388,16712122597),(1389,16711950551),(1390,8301904127958777774103),(1391,255042247670882107113229942792),(1392,8560302678878136598664),(1393,1261089815185768456),(1394,812120101569158100485777981445),(1395,959372835784401053),(1396,5132058766953921801512386387476642),(1397,103366240837765),(1398,8523251546600475107475),(1399,8523368657784785150088),(1400,1117012568382709880),(1401,17613853160286055090968586459025743899),(1402,1035937873579024425),(1403,68916741670855888258367620),(1404,68916741670855888258637971),(1405,139103590383803),(1406,972895730301067411),(1408,8412562074958963245224),(1409,9076843046385531347110),(1410,139105000005820),(1411,9150125545298156249152),(1412,76473782516606729610182818),(1413,609133602681357536392912289938),(1414,138552827387990),(1415,70730204155725630730969234),(1416,138552693170260),(1417,1031424932129874068),(1418,139101979713693),(1419,103367511405016791560478742),(1420,138551887863880),(1421,138553901129830),(1422,138550679904310),(1423,74357719601440902302261449),(1424,124807187701924),(1425,20771581045701230103588048549137530900),(1426,124806717800596),(1427,25942836127355921462632720756362311845709443399697),(1428,8302021240249378193558),(1429,136352327770232),(1430,1031423832416747653),(1431,626473528607483721824894992534),(1432,138551350992960),(1433,108203214782563847118823462),(1434,1040435979809628310),(1435,1053948428160475298),(1436,12617949347),(1437,138553766740065),(1438,995412075881840772),(1439,1031427680908943508),(1440,126034796825896133218549828),(1441,7969961830873889677445),(1442,8560262142083443769477),(1443,7969952822025031950483),(1444,108207678930658481849278502),(1445,8191327264457543311495),(1446,69823657410009289765077124),(1447,16711868617),(1448,16712122457),(1449,963857187447693335),(1450,9187528010580400718036),(1451,136352864411737),(1452,1067478469435760772),(1453,7084310912915574169664),(1454,9076653868811560542377),(1455,16711852233),(1456,586853704731496090487578239174),(1457,104465885880343),(1458,1139540462862344349),(1459,2393611563128552188202895053864980),(1460,1139548159443738781),(1461,1139548159779528892),(1463,139105000005852),(1464,8449581680390569533588),(1465,1531277205324726301),(1466,972894631594926228),(1467,8486403086198965608488),(1468,1044961022799421613),(1469,981901280825409620),(1470,1062977070912282788),(1471,103065206235202130920636452),(1472,9076770979996407218326),(1473,103366958029716727928627222),(1474,130857722839121),(1475,1035923583082487959),(1476,136904768757973),(1477,2743250304427827524315811245377854589056507974),(1478,19608344260406572436277187413438677014),(1479,139104932896988),(1480,1062183989246550506680720367686),(1481,1031427681311695017),(1482,9076798002144061571207),(1483,1531272257522393141),(1484,16712007895),(1485,1121518367436087431),(1486,136904768757975),(1487,1139538264443338916),(1488,574473397570472581674774593668),(1489,16711983320),(1490,1139541011276013700),(1491,1044962118888398984),(1492,1040435979809603750),(1493,1071984268623028369),(1494,8560262141533687939208),(1495,76473782453540939986329746),(1496,1139548159443738797),(1497,1130525566757953671),(1498,16711876777),(1499,990910679572709523),(1500,792726454291046533),(1501,591805464962424588981524570308),(1502,1026942224767164565),(1503,76473782453559626918526997),(1504,887308094182588581),(1505,71335183677961894706446504),(1506,3122365694895629948616194548064593285896208401),(1507,9334917296341484306460),(1508,12214788131),(1509,36876517579768288759799830),(1510,136903626850339),(1511,255046176938117856474140295190),(1512,626472923923348100212422254627),(1513,76473745424958549319295011),(1515,5050773130562616194964636496584735),(1516,5050896922448415467178689846075414),(1517,5050773128444486902129048923922454),(1518,15032918051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677568,get4 s2677568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6c0f484a10d45 0xc8c18f886917ae 0x37443182850d1e 0x216c079881d053e) (w 0xa1c052874901f2 0x1fe45148a6b04da 0x215257fc16b10d6 0x18b406b8bd70272)) (q (w 0xa7c57f884917a2 0x2943a480f3103a 0x28a4535826d050e 0x2bfe0b5886b0ff2) (w 0x1d242b482d90421 0x6340de81bf041a 0x1a3c136886b02d6 0x84439b81cc8423))) (q (q (w 0xa143478aff055a 0x1fe4514828714d6 0x1cde136816b10d6 0x5ac5e88b3d07fd) (w 0x9b41438a6b10d6 0x1b84394885e96db 0xa1c535868f01ae 0x2c5b6884904da)) (q (w 0x1fe45148aff0e6e 0xffa5e8c16b10d6 0x2f44370885f0a2a 0x1cdc0058b6d1092) (w 0x21ac3fc8a2915fe 0xffe3478ad902d6 0x2f4c39bc2c91079 0x26043fcc84907fe)))) (q (q (q (w 0x29ac17987f895ff 0x77457f80a50e92 0x21d21ffc3ff0d6a 0x2f5a3fcc3ff0db6) (w 0x3cc40e804503d2 0x2bfe3478b50903b 0x163239bc5cf0e6d 0x219c3428371153e)) (q (w 0x215c42984430e6e 0x1ca42d484d710b6 0x5bc38886a115b6 0x2bfc5ee868f02e6) (w 0x1b6442f473781ba 0xffc43a8a9f80ae 0x207431681f495ff 0x1d240ee803d008a))) (q (q (w 0x29ac1438285014a 0x2d7240ec26d10d6 0x20745328b51862a 0x1cdc4248aff107a) (w 0x1a3c136886b02d6 0x29943fc88488e6f 0x1a3c39b877f10d6 0x65410847f982d6)) (q (w 0x84454f883c8423 0x1fe45358287050a 0x1cdc35a877f055a 0xffc43a868f04da) (w 0xffe06985008423 0x21c2280c0f9139d 0x2d0a35ac2110dae 0xd0c2ba4737898e))))) (q (q (q (q (w 0x84436e88708ff3 0x6340f487d2903b 0x21ac0b582f31312 0x20f20f4c6b510ea) (w 0x217c0f486b580ae 0x1b7c43841e9903a 0x7a60f488490422 0x18b440ec6df1091)) (q (w 0x273e0fa81f30506 0x21d254fc6dd10bd 0x1b7c36b88491302 0x21d4372884895ff) (w 0x15a452c46e594ca 0x5ac0c68195041a 0xb4c1424a5990d6 0xbec3724b4384da))) (q (q (w 0x29645a1820d050a 0x1dfc435816b0152 0x9b415681bf12c6 0x1fea372c21110e2) (w 0x7dc5a1820d043a 0x1b943a48193003e 0xab43bf8963037a 0x7a4136886b02d6)) (q (w 0x64c00f81f28dcb 0x1d2401e89ce94b3 0x21c4435829f14b2 0x273e05281e90422) (w 0x2d0e165825d1091 0x1d240c9801f03ee 0x2944e782a9008a 0x844438826d0dca)))) (q (q (q (w 0x2d0c0fa46e583d2 0xa9452c8749007a 0x21c437281e9014a 0x9743e941e98422) (w 0x21ac0b58283031a 0x1b9618a89f6854b 0x5ac152828514ca 0x20740f4826d10d6)) (q (w 0x21c457f821110e2 0x7140d4416b8422 0x5ac166883c8353 0xa220b5c21110e2) (w 0xafc42241e98cca 0x156c4ef421182d6 0x21c434f86530d4a 0xae442442a58422))) (q (q (w 0x21142d482a5854a 0xa94422474982d6 0xaec42242a582d6 0xcfc56a47d382d6) (w 0x18fc221857510ae 0x1eac4b587010a9e 0x1c5c1b884b10f4a 0x218c433885b0d0e)) (q (w 0x176c2e78adb10a6 0xa943e9883d0bca 0x5bc10888710e92 0x5ac422817302da) (w 0x219c2938bce82db 0x2f62152c16f0d16 0x18fe152869f0a4e 0x195432c846f09b1)))))) (q (q (q (q (q (w 0x176c0ca869f0d4a 0x11f4075863f10c6 0x12fc1cb816b108a 0x216a237c16d10be) (w 0x276a237c46f065e 0xae434d830705e6 0x120c3c287450532 0x215c07584430a4e)) (q (w 0x1a7c25084d510b6 0x214c2f28993169e 0x21140b8816f08de 0x5be0b6885f02d6) (w 0x1a1c34f85cf10cd 0x6545cf446f8cf2 0x2114237816e8c7f 0x66c53c416f82d6))) (q (q (w 0x5bc3e9883c88df 0x21c40b68a9e82df 0x131c5b8416d82de 0x29c16d416f889a) (w 0x1a6e0c681ee8d0f 0xd823a2c16b1791 0x1b6443a474987da 0x153a40ecbcd02da)) (q (w 0x19bc221875b0efa 0x128426988570d52 0x21140b981710d4a 0x1d140b6887502d6) (w 0x219c55a885306e2 0x5c640e885b0e72 0x5c60b885e10d69 0x1f4c0b9c5e11079)))) (q (q (q (w 0x1aa40758bca8d6b 0x21145af88570cde 0x216c0b6887502d6 0x5b60b8885f103a) (w 0x1364152890710c5 0x5b442984ab01d6 0x1954352881d10b6 0xaec41e869f0cb2)) (q (w 0x211435a817110be 0x844438416b82d6 0x6ec581416b82d6 0x5c62288ac282db) (w 0xe3a108c2e51725 0x7da152c59f0816 0xad442046b5831e 0x1c44422474582d6))) (q (q (w 0xb1c43847458e8a 0x210416281728fa7 0x6a20b9c74502d6 0x5cc3e941a98d26) (w 0x26aa0b5c16b1082 0x10142cc41738ace 0xd823a2c6330c76 0x10cc31d47d3805e)) (q (w 0x1314094481d8c0e 0xbdc4f6483d889a 0x21161f58bbc9083 0x1e4a424c4cb11fd) (w 0x1a2c2cb479389a2 0x40634a81008b2f 0x2e9a280c6950a01 0x131c37b48538b96))))) (q (q (q (q (w 0x5b62e5816c8def 0x1d5a0b9c5c502e5 0x440b845c58a0e 0x1d3e25f874e82e3) (w 0x9fa2a7c6890a9d 0x12943b047578996 0x215e2dd88fa8ec3 0x1d721d6c63d0759)) (q (w 0x12c45c8463d8d0a 0x40e25881028ebb 0x36606c800501b5 0x36e2a183cf0a8d) (w 0x150e2d086550b49 0x1d822a3c45115f1 0x12ec42b45a18ce6 0x224c03189e88b4b))) (q (q (w 0x215e0c689888ec3 0x216e001800b1679 0x217e27784f50785 0x15940c086750ae9) (w 0x19d628a88068303 0x1bea403c013161d 0x146c06882fd0f6a 0x219e57a8b7690c7)) (q (w 0xd2a435c9e708c5 0x96431d434b82d6 0x65454242598c12 0xcfc46c86010b0a) (w 0x2694234845f0ce6 0x1a2407589670efa 0x194c34f48719166 0x13e440186fb10eb)))) (q (q (q (w 0x235c293887109da 0x177c38884a109ae 0xe5c4c884cf11aa 0x197c4fa48fb8d2e) (w 0x2ec5df880311ff 0x145440149078166 0x235c05d89071323 0x1abc28586fa920f)) (q (w 0x194c40288549357 0x273e17e86fb1386 0x2cc0be8b7f08bd 0x12d45428a1514ae) (w 0x234451d85650ce6 0x174c2ef88db11b2 0xbf42d485e10b8e 0x2cc293887093eb))) (q (q (w 0x1a3425089bd11aa 0x27d4388869f0d4a 0x15a4333487185fa 0x235c43888d293eb) (w 0x273c27685150a36 0xf3c02b851e90e3 0x178443e8871078a 0x1d3c03b812a939f)) (q (w 0x1c0c289811111ae 0x1ebc3d888f70dd2 0x5fc37885ff09c2 0xf6c1fc83750306) (w 0x169452685750ae2 0x2ec3ba8a750f3a 0x13b44e784bb00ea 0x21c440186b7119a))))))) (q (q (q (q (q (q (w 0x23442f0887d0b52 0x28ec2e388db0aca 0x236446986730bbe 0x1942088c16b0ba6) (w 0x8b433f81f904d6 0x1ebc3538a290dd2 0x17fc22386c90d9e 0xdd40c1817f0bf2)) (q (w 0x15d42b883db07f2 0x29d43ce85a5149a 0x12ec03a877513f2 0x233446e88df1096) (w 0x5ac33985650d6e 0x19fc30b85888257 0x15c40bf86f106da 0x23343ce86fd0aea))) (q (q (w 0x28c20bfc5650d6e 0x1dd425d8a7f0886 0x13f446b890702fe 0x44409584f109f2) (w 0x200c4698a3b0ce6 0x178443e85a910e2 0x174c46c85c711b6 0x1b3a088c5df11a2)) (q (w 0x214446a412b87da 0x28bc5218ae282ff 0x27ec24081a10f0a 0xbec3bf831d01ba) (w 0x7e6347847d1452 0x2154135c46d050d 0x1a842938b8b03f2 0x15c347826d11ae)))) (q (q (q (w 0x237c425805d150a 0x1a1446c85650b52 0x21f4088817f06e2 0x171c46d85d30bc2) (w 0x5fc25885df11a2 0x4462ef88d10222 0x5fe08887111509 0x69c0ca871711b1)) (q (w 0x293a0fcc1f503ee 0x16b45c683a50c2a 0x32c3dd88d90aca 0x97c0fc804b16b6) (w 0x29d437e8bc50fca 0x12043c287811486 0x1a2c46888db06e2 0x5fc34f8b5f0cb2))) (q (q (w 0x149c256868901d6 0x2e2438388d711aa 0x5fe08887111166 0x1df44d2863f14fd) (w 0x23441b884430a9e 0x128447d88db11aa 0x1a9432a868b0d1a 0x44438888b30d3e)) (q (w 0x200c0bf88d30176 0x4443888a8510e2 0x15fc1f587d28223 0x5fe3008b8f0afa) (w 0x254a0fcc5e10e21 0x16221edc67d0d0a 0x13862b283f986e2 0x17fe30482fb0d9d))))) (q (q (q (q (w 0x18fe21b84d10ac1 0x194634283710909 0x246a374c6d9126d 0x1b644aa46f18db2) (w 0x1ebe1b184788e07 0x250a3d8c2f30de1 0x131453d47bb8dae 0x114024849690e3)) (q (w 0xf4020849691f7 0x1a441c18726920f 0x1e6e0b5879a8e4f 0x2024e7c16b15e5) (w 0x5ac593408182d6 0x18660b586189463 0xbfa223c16b088d 0x5ac37642ff82d6))) (q (q (w 0x1bce0b586f28ddb 0x1d0a39dc16b0e75 0x5ac530474382d6 0x27260b589c8949f) (w 0x18ea000c16b0001 0x176c4a2416b882a 0x2840a34a618b9e 0x166431a409f813e)) (q (w 0xab40db820c8143 0x2a7e329865f0d62 0x2b0e112821b0c69 0x18c2082c5650209) (w 0xf0a56ac6070862 0x15b41d64ae385fe 0xeb6338864d0502 0x115434a80f10931)))) (q (q (q (w 0x2bce300863a8adb 0x147a095c3eb0255 0x2bd636586cf0d5e 0x2be60fa802103dd) (w 0x249a57fc5770065 0x2972581c4c30976 0x2c3e2a18a5d82ee 0x125a593c4a912cd)) (q (w 0xc025a1cb4d0722 0x2a82180c1fb040a 0x34c23c4aa18d26 0x17c42fb86ca969b) (w 0x15f43e9857e8bef 0x2d6e2fa85f10796 0x15f25b6c041071d 0xb344ac4b77875e))) (q (q (w 0x2e2632c87fa96ff 0xf2c2f98261087d 0x2d6a1e5c5f107a2 0x1a941d783cb09a6) (w 0x17cc2e9857d0c62 0x22421d7c5f50be2 0x138a1d7c3af16fe 0x113447243cb8d1a)) (q (w 0x25221e8c68d1736 0x73415443af875e 0x1b7402b893e887f 0x2e1c15544e39122) (w 0x9b421f48e58552 0x224221fc68f03ba 0x1fa42fb4b5b8576 0x231a2fbc20712ba)))))) (q (q (q (q (q (w 0xca4103843f16b6 0x1b5c3f4443f8b0e 0x2e1c1544b5b9712 0x25725bfc26d12c6) (w 0xaf24aec6d71312 0x2d6a15ec891087e 0x6844ae4b5b840e 0x256415e8b7f16b6)) (q (w 0xca41038201087e 0xaf61d7856b0b0e 0xaf41d7c2c51159 0x2ea215ec25d1122) (w 0x171c4a8443f94b6 0x17d42f98597057a 0x231a4aec2bd12a2 0xafc4ac4a5b857e))) (q (q (w 0x6fc2714b5b92ba 0x2d6c46386930b3e 0x17cc15e89510bea 0x25625adc95d12b2) (w 0x138a52dc95d14b6 0x7964ae895903ca 0x296c0f282c7087d 0xaf44a8832916b6)) (q (w 0xd820f2c95d12b2 0x15c01942bd805a 0x79436f88de887f 0x257621e863089c7) (w 0x165e2fa85f30b2d 0x98c2f885f312b9 0x25760f282070402 0x25644ae86e7127d)))) (q (q (q (w 0x165e0f288df0b2e 0x257601680a70671 0x171c52dc6df12b1 0x165e0f288df0b2e) (w 0x7945adc6e111bd 0x26dc2bf4b7f927e 0x17c410582071292 0x173c516420b8bea)) (q (w 0x165c27189590beb 0x21c622688708b2f 0x2526287844d0fbd 0x25624dbc26d0551) (w 0xe7a5c3c4e30e22 0x82c2d683431492 0x1e0453a82b5115a 0xdc45c388c70a9e))) (q (q (w 0x249449989170886 0x17cc26984cd09ae 0x254427189590be2 0x1b8449f420b8b2e) (w 0x79446f820b0b2f 0x82e27189590d4a 0x256410584a10d49 0x10f42cb420b89c6)) (q (w 0x98c2f885f30c62 0x79446f82070402 0xdc456342018416 0x178421f8b7e840f) (w 0x196414242018402 0x237c1008a5a8417 0x27fc10341e583ca 0x1241c84201890e))))) (q (q (q (q (w 0x17c42f98632840f 0x121c32841e583ca 0x165e2f081e489c7 0x178444885f7075d) (w 0x1b6449f43af83ca 0xebc0f285e1087e 0xebe1a1810283cb 0x17c62b88a67073d)) (q (w 0x2d6a2cbc5971121 0x10fc49f41e583ca 0x7962cb81d103ca 0x7944ac86d70bed) (w 0x165c16388ac8b2f 0x165e0f2895911be 0xcd22f9c04b03e9 0xcd61d385750096))) (q (q (w 0x60e0c183490ae9 0x7962cb81e514b5 0x1bb22cbc05d074d 0x3a417f444b8896) (w 0x33c54a45f781c2 0x69c0be81ec819f 0x22b61a1899e9123 0x17dc17f83790909)) (q (w 0xeec21b84da86f3 0xbcc5e34485877a 0x237e1798854918f 0x26044c4802b01ad) (w 0x24961668032922f 0x20ba499c5d515e5 0x226249fc15702c6 0x10dc1db49518dbe)))) (q (q (q (w 0x79459749598b92 0x296e0e385a2933f 0xc4418a81770419 0x299e0f282ab055a) (w 0x169a54ac6df1661 0x183c2c14ac78c3e 0x18042ea85848b07 0x26464c888d695e7)) (q (w 0xaa2597c2f31609 0x15f25adc17902ee 0x16fc2be4b7f8cb6 0x7941064b878ace) (w 0x1d660f28758841b 0x1cca189c1e50625 0x794525473383ca 0xbb60f282ec9497))) (q (q (w 0x299217cc1e505f1 0x7941514a6583ca 0x28a60f28a288547 0x20da004c1e50011) (w 0x794007483783ca 0x4e0f28012801f 0x2c22574c1e515d1 0x79459b4b0983ca)) (q (w 0x2a760f28a9c966f 0x26fa316c1e50c59 0x79437549bf83ca 0x201e0f288068dd7) (w 0x2972587c1e5161d 0x79454f4a5d83ca 0x203c178897283cb 0x243c44a9f917e)))))))) (q (q (q (q (q (q (q (w 0x2e2e07982a69713 0x1dca5c8c1d11249 0x1daa5cdc0090026 0x3c3bb4ba78026) (w 0x28a5dec0090026 0xfb430940a38216 0x178c31d83bb04a6 0x19425dfc25d086e)) (q (w 0x57c3fb4995932a 0x2e223fbc93f101e 0xa225c4c013001e 0x291a5e2c17902ea) (w 0xe40d94bc782c6 0x240078ba68073 0x2f2605f88a4974f 0x2f2e2eb86010b09))) (q (q (w 0x7ca5e6c5650ae9 0x2fc4534bd18372 0x2f562f187bc97a7 0x2f5e12f85e303e9) (w 0x2b160bb8ac50559 0x2f6612682550419 0x295a0f8c5e303e2 0xc6c1064bdb832a)) (q (w 0x197c505431b863a 0x142e28588f697bb 0x1b2c31d82391451 0x2b56303843115aa) (w 0xe9a272c6ab09c9 0x178c31c46ab882a 0x9a40514bdf886e 0x9a6151832c8147)))) (q (q (q (w 0x8325cdc00f1735 0xcb45598be18622 0x215c179825d17c7 0x2f9e1368aa097cb) (w 0x22cc4718a151005 0x2fa62fc8572942b 0x1fda5f5c1bf1751 0x2f741434bed8176)) (q (w 0x238c05d88c71006 0x2f760598bed11ae 0xafc566cacd117d 0x2fbe4c7898117db) (w 0x2fc645f89811285 0x123c16d81b70419 0x2eec5ef4bf38626 0x20a45fac25d0bc6))) (q (q (w 0x4142ae855b108a 0x20bc418883313be 0x29c5f381e517e6 0x245c5ed817d014a) (w 0x116c136898910ae 0x129c335844308fa 0x2fb41798b39127e 0x262443b493f931e)) (q (w 0x24fc5f7498f82ea 0x14cc36b8bdd127f 0x1da25f6c9250dba 0xa9c0798bef81da) (w 0x25cc51481b7063a 0x1f42384c84b0e12 0xde417f8785009a 0xd1c1a483c30bee))))) (q (q (q (q (w 0x2f9c46d856513e2 0x5f406b809d014a 0x2f6c52b87fb11b2 0x19f4335844308b6) (w 0x9b4298852b094e 0x27646682bf1166 0x29406b824d1771 0x28a40db831d054e)) (q (w 0x5640ae87e5013a 0x22cc384884b08b6 0x2762998825057e 0x238a1a4c1bd1715) (w 0x2f745f688d7013a 0x1b5c29986dd124a 0x22640af8820813b 0x14cc36e809d114a))) (q (q (w 0x206c4c08800813b 0x2cc5f880bb02c6 0xde636e86d7057e 0x1b5c49286dd127d) (w 0x1ed44ef452b86f2 0x6fc31245f785e6 0x285c5df87b5836e 0x2a8a3e8c25d17be)) (q (w 0x285a49fc4ed0bf2 0x2954106804b0476 0x17fc3588109065a 0xbcc4ef825d1386) (w 0x1f42551c8471196 0x16448d85e3138e 0x59408487f50096 0x2aca3e8c94304ba)))) (q (q (q (w 0x277c358820d137e 0x263c3e882f310ae 0x290c4d284631546 0xa743c2877d09da) (w 0x110c29580e712ce 0x2494253867d0cd6 0x2741bc86d70dba 0x1b5c50a4379857e)) (q (w 0x14ae15f80b30176 0x1b343b480a503c9 0x1f46136884b0ff6 0x9341538bb917dd) (w 0xd243e88a29036e 0xa7427685ff0636 0x1c2442584a70cd6 0x29c16d820c8feb))) (q (q (w 0xd241538769036e 0x1fec0c6831b03ca 0x1c24136884b14ae 0x28a418d89f683cb) (w 0x3740f2870985f6 0x17ca0f2c84b0fea 0x17ce08481b7049a 0x25cc53f8a290bc6)) (q (w 0x238c459884b1626 0x178c5ec81f48feb 0x29fc35881bd00c6 0x212c5ed86cd0fa2) (w 0x12c0f647d18bfe 0xa0c0db824d0212 0x26943fa87d11452 0x1e143be84ed1486)))))) (q (q (q (q (q (w 0x20940738967053a 0x14ac36b88e303ca 0xde442582bf1166 0x129c33e866b0886) (w 0x22620f2c09d124a 0x1ed42424379978e 0x227c2f18bdf142e 0x118c0258059067e)) (q (w 0x290c4d2825d0212 0x39c4b387850efa 0x5943f0815f1042 0x226415f889706f2) (w 0x1b7404e81e5114a 0x1a5c221847d08b6 0x2494253867d0cd6 0x17744df81f6813b))) (q (q (w 0x2f820f2c1950422 0x1b7446b4379862a 0x7d42eb81a4890b 0x2f417f452b83da) (w 0x1b7c04e40b5816a 0x19f60af88da813b 0x1ee204ec2c70139 0x1ed655086630b96)) (q (w 0x1f460ba8bcb10ed 0x2dbc2eb860116fd 0x271e0d281ee8feb 0x1ed446d4a1595f2) (w 0x2a8e213859894ff 0x1b5c46e8be512b5 0x21b415f88c50dbe 0x2744558b91111e)))) (q (q (q (w 0x13fc1708214813b 0xb1c04e40c38186 0x3cc07689e8813b 0x19444ce8716842b) (w 0xa9615285a290db 0x264a4cec0bb1031 0x1b6c4af4b7f89ae 0x2e4605d880e9717)) (q (w 0x7625a8cb5114c9 0x9b45a841d9814a 0x17841268af896a3 0x2db65b681f4977f) (w 0xa9a5e3c4f908d1 0x7cc11b8761014a 0x7442ee8a5903de 0x28a40db81951626))) (q (q (w 0x257c4a5891917b6 0x64453c4a5990e6 0x2f5e0348bd697bb 0xe8a5f0c61f0b3d) (w 0x6e40fa4bed8096 0x2fc629f87a297df 0x254c2d0889110d9 0x214e126844310a6)) (q (w 0x1b3c35786070f45 0x2fce31086369123 0x2fde51486c7049a 0x265622189951489) (w 0x15fa5fcc03f13d1 0x8325fdc6010bae 0xfac1b04bfd8c1e 0x30061e4854897ff))))) (q (q (q (q (w 0xcdc106876117a1 0x160453c8271005a 0x2e4c1468b21050a 0x17740ca887303a2) (w 0x1836306836094f3 0x2da0f9c1a703e5 0x1b6445f40b78ce6 0xe7c30a8a489727)) (q (w 0x40a524c37109c2 0x20143298a0b159e 0xdc434283430ce6 0x282a081c5f51186) (w 0x2ec40488ff91fe 0x23fc4084bd18166 0x1d22601c0b30176 0x1d262c0857f005a))) (q (q (w 0x301632a86590512 0xa34137818d0419 0xbe617c8c07850e 0x92c3b5806317dd) (w 0xa1c4b282f904e2 0x2ec5e280c51036 0x2d244aa42f98166 0x285c2fa8a4b034e)) (q (w 0x2d264a685e504ba 0x277c0be80b3127d 0x82c4de85650d96 0x1a7c179893b0ca6) (w 0x24e446b86730bea 0x21d643a89de927f 0xa2432c85e50d3d 0x13fc2c94bc5832a)))) (q (q (q (w 0x1e1c063880f17df 0x794025806300ce 0x218446b866f01d6 0x2cc2218943117e) (w 0x1f0408386509813 0x7ca083c89f1152 0x110c2d0886d02fa 0x1906320845c83e7)) (q (w 0x2fec2be819717fd 0x261c5c78ad90caa 0x302e2ed856b0d6e 0x278633989e108b9) (w 0x30363ff82f71131 0x13b427c86cd0572 0x1e8c3108bde981f 0x1abc3038bd9041a))) (q (q (w 0x21cc36686cf0d62 0x30462f18437141e 0x15fc1f2819706c1 0x176c364865b0afa) (w 0x20640b18b2a9827 0xa7260ac09d09fe 0x30660738c178a66 0x23840b1899d132e)) (q (w 0x305433789410db6 0x214a60ac09d1282 0x246410680dd007a 0x3044358899f1296) (w 0xbf4505867513d2 0x17fc4398a3513aa 0x254c271870c8ceb 0x7bc02585cb0212))))))) (q (q (q (q (q (q (w 0x1a4c5f044e383da 0x27c40f589530ac6 0x252c1a18853020a 0x6dc271817d032a) (w 0x110c1758a2917b2 0x267a0f5c09d10e6 0x1fec36680d7014a 0x20e2429c26d12e6)) (q (w 0x21cc06e80e70e12 0x19cc0ca894a93ab 0x2f6422181eb09c6 0x21cc51481b705d6) (w 0x1c3a0f5c09d13aa 0x254c08485650f4e 0x187c0be804b0bf2 0x2f7c0f781f50f7a))) (q (q (w 0x296448c86730bc6 0x2f640db89d503d6 0x267442982eb1452 0x21cc22d85ff0cea) (w 0x2fa20f5c09d12be 0x254c365879d0aca 0x11845f3899f0eea 0x63406b8673014a)) (q (w 0x295c3fd894b02fa 0x21cc22d8bdb12e6 0x2fda271c99d04da 0x1e8c27186758856) (w 0x13b428a85050a26 0x250460a895f03d6 0x27422188c910e6 0x2b32271c1f903d7)))) (q (q (q (w 0x13fc04a87a781ce 0x19bc0b18acf1002 0x22e436d88b3117e 0x138c45f88c316fe) (w 0x212a271c1eb0bea 0x301434f4853931e 0x23044f8c5db032a 0x232c5bf88b90206)) (q (w 0x7ac27181f9117e 0x2382081c4a908b6 0x1b644af86e117ca 0x7ae04e88c910e6) (w 0x39c23444e383f2 0x230418986731046 0x13b458280b3031a 0xcb432989bd0416))) (q (q (w 0x178412e880510ea 0x1a1442384a30a4e 0x22cc17985f51186 0x138c36c88cb0dc2) (w 0x2d02081c10303d6 0x17e432041eb8d76 0x27fc1a185651492 0x29143ba8a750ede)) (q (w 0x3ac5b344e38886 0x13fc3378689133a 0x265c25481631032 0x40c36d88e11282) (w 0x14546084641813a 0x2c5a522c95f05fa 0x164084870d090e 0x13b460b4a598952))))) (q (q (q (q (w 0x58c4ce84a91822 0xbcc53c894b0ce6 0x42c0418ae2959b 0x51c0a48051009a) (w 0x13f4521849d0212 0x259c14e878509e2 0x3fc344830d0a66 0x2c5e07584a9051e)) (q (w 0x246453c894b0ce6 0x20644ce87f314b2 0x265c0b1816501d6 0x257c15c88e105e6) (w 0x250408186890c82 0x29663708641813a 0x2d0633983431341 0x2cfe59f8b210e91))) (q (q (w 0x2d044a581950bae 0x2d06179845b1232 0x1e0c57887610781 0x178c0e889ab12ca) (w 0x20644ce8bc692cb 0x19cc4d0833f12ca 0x26945a08a791296 0x110c2938b270efa)) (q (w 0x11f426d82f30946 0x3ac4b2c54b08b6 0x257c52c88e11343 0x1a2404e86410db2) (w 0x2fb40f946418206 0x29d41b8894d08b2 0x110c48d86510f02 0x7ae0f5877c94b3)))) (q (q (q (w 0x13625a0c2b90205 0x57c4194b678bca 0x13fc05d829d0a66 0x236c07581631026) (w 0x7ac52c4bc792aa 0x159427180eb0a9e 0x19cc1a18bc706e2 0x20420f5c6890886)) (q (w 0x19bc0b180eb05be 0x7ac4a688d9128a 0x1bfc1488b3283d7 0xa743b786d113fe) (w 0x13fc05d846105bf 0x58c33786a91012 0x246c48880eb0aca 0x27c40f5891311a2))) (q (q (w 0x1a24221845b16fe 0x178435284a10bea 0x285c0d381e083d7 0x14cc52580630c2a) (w 0x20bc0c68787060e 0x1fec1058783065a 0x1a7c32c82f102ae 0x15942b5825d0bc2)) (q (w 0x1cb20f0c5f51276 0x203c5c884ff05be 0x1a24221856503c2 0x13642fa893b0942) (w 0x19bc352845b08fa 0x3ac2f089430d52 0x24e46048bc483c3 0x7ac46b84d903c2)))))) (q (q (q (q (q (w 0x116c2f086a50942 0x19045a0828f08fa 0x156c49f41e18206 0x194c1798875160a) (w 0x2ed440281110942 0x110c5a081e10bc2 0x12845da41e18c82 0x14cc186812483d7)) (q (w 0x58c0af88131066 0x244c4a288db01d6 0x65410541258d12 0x138e02c8a2285bf) (w 0x42402582531691 0x238c2f082f90946 0x1e1452186e10db2 0x149c59387810dfa))) (q (q (w 0x16041d981e484a7 0x13640758253032a 0x178434f86a50caa 0x1b8436c887711c6) (w 0x40c344847d08b6 0x40e0f0854b0c82 0x5a41ca806913c5 0x211428f8313079e)) (q (w 0x4e41f8860910b6 0x1b2c59c89bd160a 0x136432982f3065a 0x2014088825d10ea) (w 0x94e2fa85e1176a 0x152c23e845b0dc2 0x40e32081e10206 0x78604e81f9115d)))) (q (q (q (w 0x22a4083804b03e5 0x294c453889f0886 0x2b4c0b187fe820f 0x19440f9c77d134a) (w 0x225c07585f51152 0x2ed444f84a103c2 0x1b6c452889916fe 0x27445784430db2)) (q (w 0x41a0f0c1031162 0x2dfc605810781d6 0x2ed425086e1114a 0x225c2f0845b0bea) (w 0x78404e88af03f2 0x2dfc08342f98206 0x73a083c09d115e 0x7bc0fb803f143e))) (q (q (w 0x1b2c2fc857302fa 0x303c14e8a4705ee 0x3ac593877d12d6 0x159408388a50a4e) (w 0x225c34488a70ce6 0x17d4454825d03f2 0x2ed4250869f0ca6 0x17840f082f91132)) (q (w 0x41e081809d115e 0x18041d9cb770c75 0x2ed432a81071816 0xbe444c825d0d3e) (w 0x22bc0f0845b0bc2 0x21aa081c09d0206 0x19442d0877d134a 0xd0c25286770886))))) (q (q (q (q (w 0x9ec2ba41078aca 0x26944b5875b08c6 0x2f645b641e18cee 0x1ed413989710816) (w 0xe5213dc1bf1542 0xbe61de83c10806 0x1a0429883771719 0x109421787a286ef)) (q (w 0x15d63ad87a48a63 0x244a320c6550b01 0xce22e7c5cf0bca 0x266c38e46ff94ee) (w 0x1daa38ec4430686 0x1a8a079c0ed01e6 0x2745c546a38bb6 0x254a396c09d11c2))) (q (q (w 0x11fc1b483710f6a 0x21ae36c89408f6b 0x39c2998ab90539 0x19dc04e815f1072) (w 0x274081886b017e 0x25c6218863a927f 0x1cb404e893f12bd 0x24fe0fc872d8952)) (q (w 0x29ba4f1c4ed0539 0x40c49f8a2384f2 0x29242fc80b6927f 0xad44654a498aca) (w 0x2b4e2ed871094b3 0x1a2634286891185 0x1b6c5a0c6d911ad 0x2db62ed869e9693)))) (q (q (q (w 0x5aa5bbcbb50e59 0xeb419a816b8bf2 0x1cfc27f82e10186 0x1dd43ce8a750ef2) (w 0xcd633b834308c6 0xeb62fa81631025 0x7ba5e2c5f51025 0x2f125e3c17502ee)) (q (w 0x2fc22186a9066a 0x292219ac5e104ba 0x13640b183350d0a 0x11f422d85e10d4a) (w 0x29d43b789ff072e 0x110c1a184630eea 0x1cb449f80bf0cee 0x1c4445c43358206))) (q (q (w 0x22fa524c5e1056a 0x29245bf81f9056a 0x1b6419a81030e5a 0x2f1615a88c0866b) (w 0x2b7404a4bed83f2 0x230c0b1880109fe 0x40c15a80bf0cee 0x2b4c35285f509b2)) (q (w 0x116c1cb8bed0bb6 0xcd4396893f08fa 0x2dfc48840958206 0x2dfc45c4add9272) (w 0x2fde15a8bed917e 0x1cb404a8add15a6 0x25636c8103066a 0x17d44aa87251319))))))))) (q (q (q (q (q (q (q (q (w 0x121c5bf891b0646 0x2b4c52c43358ede 0x2dfc19a846308b2 0x1cb449f86770886) (w 0xcd608180bf012a 0x11661cb84d91769 0x1c4249fc47d08b6 0xad4465898d8bca)) (q (w 0x40c19a893f1236 0x2dda04ac0950e5a 0x1e8a04ac0950942 0x1ed219ac5050a26) (w 0xd0c231876f090e 0x2fea396c6810886 0x40a3dacb6f0cb6 0xcac5ea493f8586))) (q (q (w 0x19342b985f90d9e 0x49c39d81850502 0x5240a2830b061e 0x1bcc48c83c30106) (w 0x134028805905fe 0x1cfc051896b0212 0x1e143be8a43093a 0xa7459384fd09e2)) (q (w 0x240c33b84430d02 0x58c40c8103017e 0x14cc07381650fe6 0x24fc470815f1072) (w 0xd2a093c09d012a 0x118c026805100b2 0x290c05189a50212 0x2c9c27e87850efa)))) (q (q (q (w 0x19dc2218681053a 0x49c026c0e7017e 0x58c40c89030206 0x20e429981650fe6) (w 0x27449f88e102be 0x20e4073853313c6 0x40c05f867702be 0x14604e893f11c2)) (q (w 0x2502051c1631281 0xe52028c09d00a2 0xa8c5b086210c3e 0x18ec19686390c02) (w 0x108448c825d0bc6 0x26943c68553082a 0x1fcc40c8a3909f2 0x119c18b815b02ae))) (q (q (w 0x21cc221847d08b6 0x18245f141278a4e 0xd2e367814584ba 0x13c6340846909da) (w 0x13f6293887305ee 0x13f440c84f90539 0x149c093883901ce 0x152c26d80bf0cee)) (q (w 0x2322093c45b08fa 0x14409384fd856a 0x40c04e893f11c2 0x1c444614051812a) (w 0x7e45f640958bc2 0x23042768b6e8c9b 0x194c1b8871d0dde 0x149c2fa869f012a))))) (q (q (q (q (w 0x135c50d46ef8bc2 0x1c4445f88b91186 0x25ac4f045cf8b9e 0x41c3be86a7134a) (w 0xd0c34284430ca2 0x1a9c4f041078aca 0x7864d2896b03c2 0x1bcc3d2872b0071)) (q (w 0x6240f080e101d2 0x4141a18565020e 0x1a1405f86770886 0x13644e8403986e2) (w 0x15941a181e081c3 0x41628e850a81d3 0x271a083c17517f5 0x1804151823f177e))) (q (q (w 0xc4c31c863b065a 0x211c4118a0f04ba 0x17842a98711082a 0x11a44d280e70f1a) (w 0x9e422184f91472 0x78629380bf0cee 0x142e400898d1011 0x55c411898d1051)) (q (w 0x2d9c34f451d81ce 0x13b436686530d42 0x142c17b851d08d2 0x19dc23e845b03c2) (w 0x786293854b017e 0x784459898d11a1 0x1bba0f0c2b50d0a 0x2fc33b81e103f2)))) (q (q (q (w 0x2d9c4e8450b856a 0xad4461451d8e22 0x152c28e85f50a16 0x40a285c45b08fa) (w 0x147445f46ef856a 0x208c56988308e3b 0x26365c788c09063 0x594408804d0fdd)) (q (w 0x57c418898d15a6 0x269423084ed172e 0x1a041b8847f0efa 0xbdc05f86770886) (w 0x116c23e850b0e3a 0xdc423f877d01d2 0x2012074c4430d02 0x13b407486cd0ca6))) (q (q (w 0x11fc3be89a508c2 0x1a0405f86770886 0xe441840e986e2 0x14cc0af81d1104e) (w 0x1bbc38e864d01d2 0x116c23e81030a16 0x1c4401c89a681d3 0x3a445988cd11a2)) (q (w 0x1c745bf81d10d2e 0x11f4081850b0dde 0xd0c271403988b6 0x20cc53087f101ce) (w 0x19f41d6871102ca 0x110c46d88c30b9e 0x116c23e871d0bea 0x142c33b86ef0072)))))) (q (q (q (q (q (w 0x1a3c46140398206 0x16a074c69f145a 0x15ac4c3405b8842 0x11fe0888898875b) (w 0x1a7a271c2c50065 0x11f422d86a116aa 0x294156450b8a96 0x35c326c1cd0b9f)) (q (w 0x215409c885b03f6 0x9b44c08b0114d6 0xaec45f467d85e6 0x19f23f7c033087e) (w 0x229426c85cd0bb2 0x1fbc21f869f0d42 0x11f422d850b09c6 0xe427145cd8072))) (q (q (w 0xaec07e88968bb3 0x173434786530072 0xe601c80330bb2 0x239207ec2f3144d) (w 0x15ca2e6c2a9143e 0x176423f467d955a 0xd0c05b40398072 0xfe22ecc947016f)) (q (w 0x2ec05b43f98d0a 0x2db448a8815128e 0x24f421f84d702c6 0x17a422186a10a16) (w 0x2de01c88dd0bda 0x120c2c582970da9 0xa5e3be87a50faa 0x223a133c67704cd)))) (q (q (q (w 0x19cc4a382bb032a 0x26f410580b308c2 0x22ac17989df09da 0x149c14b89a504ce) (w 0x17b42f585ef0886 0x1a2c4a786790ca6 0x1c62133c68f118a 0x57c41a8533061a)) (q (w 0x2314133893d01d6 0x237405b86790d1e 0xe601c85ef0bd6 0xeea05bc61d0a85) (w 0x20fc01c426786ce 0x118635786cc852f 0x22e2082c10511ee 0x220a285c8bf09ae))) (q (q (w 0x16bc2d6888909ae 0x17be17a81a48b17 0x1b2c19686090625 0x180412e83b28fdf) (w 0x22a412980fc8767 0x11f422d854b056a 0x2056347868b1186 0x24ec35284d70249)) (q (w 0xe42d488c3102a 0x15ac14b868f0d16 0x3f415a8878824b 0x1b5240ac68f10f6) (w 0x2d430a83c30d5a 0x105420d807f0c72 0x154c0a487e1068e 0x13b4183816108ba))))) (q (q (q (q (w 0x55c366832d1042 0x1fe3398a4705ee 0x97403f8c0f08d1 0x127433985a90886) (w 0x1e2c3be89a50f0a 0x259c38087db090e 0x94c44b80eb0a4e 0x116c2a5881503c2)) (q (w 0x3fc33c865308fa 0x16b42d7856b0d1e 0x1fe01c8297024a 0x7864528ab5113d) (w 0xd1e43a855b04a5 0x162c28582b503c2 0x4942d686a500fe 0xe42d4847d08b6))) (q (q (w 0x138a03fc2970d1e 0x2cbc460412583a2 0x194c09282bb112e 0xecc0bf41e18d1e) (w 0x21ec46083b38d4a 0x1a3c32a845b056a 0xa5c03f81e10b52 0x2cbc43c441b8072)) (q (w 0x229a2c5c6531116 0x162c1d986a5068e 0xe42d4847d08b6 0x1fc0f0841b0caa) (w 0x444538407f852e 0x1fc14b868f1166 0x94c15a88aa80ff 0x16bc48a888f16fe)))) (q (q (q (w 0x231422d847d0b5a 0x7862d4869f0d1e 0x251c15a8b2f1155 0x194c34788c503c2) (w 0x2374516894f0d3e 0xe601c85a900fe 0x2cdc03fc61d0c71 0x1abc35887a315e2)) (q (w 0xbd409541e190e6 0x15fc0178bc106c2 0x159c30085bf0afa 0xd1e11a8542852f) (w 0xd5e1ab819d0b01 0x6741d9c12b06c1 0xde413a8ba88837 0x201c213863a8b17))) (q (q (w 0x15f43578b37069e 0x26fc0fa46798afe 0x196c33c46ad93fa 0x19e63008b0515f6) (w 0x15fc2be82f30835 0x222c2b38601052e 0x15f214bc5a910ce 0x2fec30081970766)) (q (w 0x1cc51843b38ace 0x9e42bb441b825e 0x13c2403c0390aef 0x49c4cb80e70a66) (w 0xe443982b51192 0x224c278c0bf0cee 0x2d82403c039100e 0x1b2c505837f09b6))))))) (q (q (q (q (q (q (w 0x210457881e10f46 0x2c1a0f0c9ab0b92 0x26040eb44db8a4e 0x29439948158166) (w 0x2af40738838904f 0x19cc2768731053a 0x26244a588550342 0x2ea402285229063)) (q (w 0x20c40cd837914ce 0x262434985270ff6 0x10fc0eb894104da 0x22bc4a98873102a) (w 0x20d60e88039100e 0x1fca0f0ca7903c1 0x25040b28997162e 0xe44ab80eb12ca))) (q (q (w 0x2ea241fc6810ce6 0x9b40df885706f2 0x20644ce883e90b7 0x252c23e845b03c2) (w 0x21cc42d88c914f2 0x22bc41a88930072 0xe44a98919100e 0x15de2bb88ae83c3)) (q (w 0xe40f0880785e6 0x23242c58760906b 0x26fc15a86ad15f2 0x20d444985d114ba) (w 0xbd417382f3115e 0x254c48c887303c2 0xe42bb41e18072 0x162e2ea86788aef)))) (q (q (q (w 0x9b429387fb1062 0x10fc0eb88151282 0x15dc01c81d110e6 0x25040af88388cf3) (w 0x20d642b83788d5b 0x25944a08acd132d 0xcb441a88c901d6 0x21cc27888af04ba)) (q (w 0xe433c88930d0a 0x13c60f080391232 0x13c233cc4371265 0x2e0a403c039100e) (w 0x374299804b12f2 0x6dc4fb899703ea 0xad4464812706f2 0x224c02889bf0b52))) (q (q (w 0xbd40f08957100e 0x291c43982a305ce 0x13c417988af05ee 0x58c40841e18072) (w 0x201e01e806c89e3 0x59413d81f515f2 0x204615f889684f7 0x2723d3c0eb0f4d)) (q (w 0x9745e346998d32 0x21ee18b8b5a90cf 0x28520f0c69903c1 0xb1c421488b836e) (w 0x6fc13d8940911f 0x97415a88c9024e 0xe5c23e85ad12a6 0x255c02885a910e6))))) (q (q (q (q (w 0x1fcc299804c84f7 0x58c0b289971032 0xad446481271282 0x22bc2bb889304f6) (w 0x1360f080391206 0xecc319861f0545 0x1f1c454898704ba 0x49e2d486b71086)) (q (w 0x5ec432860d0fa1 0x9ee35b800702ea 0x16c414b82c7024d 0x13404e85bd0b6e) (w 0x1360f0839708b6 0xcb4093cafb166d 0x21cc179819b06f2 0x136c41843b39312))) (q (q (w 0x9b440a87fb0766 0xbcc0e882bb1192 0x25021d9c039009a 0x26040b188c91342) (w 0x136e34080b3133a 0x28a2bbc195167d 0x3ac41f881912ca 0x15dc4a584db0d02)) (q (w 0xe5c02682f30b52 0x224c02881e108b6 0x28e01c89570766 0x254c051885b1191) (w 0x16a42bb894b0b5a 0x116c1d9889300a2 0x13417981e1072e 0x14601c887312ae)))) (q (q (q (w 0x251442d82bf1181 0x116c14b827b0aee 0x16dc2de82f3072e 0x14404e85b10b52) (w 0x2da026c1e1009a 0xb1c44c405186fe 0x13401c88e10147 0x1fe213807e816f)) (q (w 0x23dc21886070c75 0x1abc3588bd900fe 0x7641e941e19096 0x1fec47b8105014a) (w 0x25cc3498051055a 0xafc4598a9b04da 0x236c0f08ad508b6 0x212c2dc887d0b56))) (q (q (w 0x16dc46880b70b52 0x13401c88e1013a 0x9345ef848480a3 0x212c0288a290c3e) (w 0x23442dc887d016e 0x2742d588db0b6e 0x146026803911c2 0x23dc30f84270c61)) (q (w 0x2c1457d86af041a 0xd1a082c6011096 0x187c31886330752 0x15f41a781051452) (w 0x234446d856708de 0x16a442585bd0b66 0xec40f841058c02 0x2344319863b12ea)))))) (q (q (q (q (q (w 0x28a417585b1049a 0x196c2b38b0511b6 0x21f40ca8bcb0afe 0x14446c8601020a) (w 0x238404e85a91096 0xe605b8039009a 0xdfc574404d8dc2 0x21cc35786c10f46)) (q (w 0xb2401c40518ca6 0x416304820c816f 0x7662e385c91231 0x2c7a0f0c2c10071) (w 0x8d431941f18c3a 0xa5e310863084f7 0x2c1213dc23f04f5 0x180432986551786))) (q (q (w 0xe2160cad90ba6 0xda42f843478586 0x8321d8c4150bf2 0x196c35883b3954e) (w 0x78421f88a4890b 0x4ac3e941e1809a 0x2c1432d857d0afe 0x21e226dc5d30c02)) (q (w 0x25020f0c1e1068e 0x16fc5be4577809a 0x109429f85608b67 0x1b3c3588bfc8b73) (w 0x16f628a82ed0d9a 0x1c9a2e3c0290e15 0x9b41ff460d8996 0x1c2e262894887ff)))) (q (q (q (w 0x41a0c0c5af0301 0x1a4c553410782f6 0x7c62e481f08e4f 0x18b2199c333088d) (w 0x1a142704325864a 0xf4626483d0888f 0x2b120c1c6730305 0x12944ca44e182f2)) (q (w 0x1f1e59c8c068c5b 0x30a100c6850401 0x174c0bf40c38ce2 0x1f463428b8c82ff) (w 0x1e0a0eac5ad03a9 0x2d7c1b1481585fa 0xfb435285790fbe 0x1b24269865708e6))) (q (q (w 0x20c639486530a1e 0x2402223c5ad088d 0x19540bf483f8686 0x1a3c427417f95b2) (w 0x7ec005864c90b7 0x29ac1438b0101ae 0x1582326c26d0d1e 0x802432c5390a0a)) (q (w 0x2dc019487d834e 0x179448a893e816f 0x1ac408248e58b52 0xbb4082c6cd0d9e) (w 0x116c026871c9203 0x1c445f6471d88fa 0xe4472871d0a96 0xae401c471d816e))))) (q (q (q (q (w 0x17b42ec471d8e3a 0x3a22ecc93f0bd2 0x17a601c893f0b5a 0x17b6609824d0c75) (w 0x17a4388817f1181 0x23122f4c39708b6 0x17622f4c5e90e22 0x176622185a90bb6)) (q (w 0xe42ec82b90bd1 0x17a639c88a88bb3 0x12a405b85d90e39 0x136254804c816f) (w 0x14e45f845d99282 0x231637089408e3b 0xd1e45784a9068d 0x2dc2bb48e5816e))) (q (q (w 0x1dbc06e81de9267 0x1a04221883f0e5a 0x1cb62ea89a883bf 0x24ca0efc67303bd) (w 0x1a1c06b483f887e 0x27dc4b987fb1612 0x21cc06e89d5133e 0x17cc514468784da)) (q (w 0x13b43c28c111486 0x21cc22184690906 0x120e2f188e5016e 0x39c343831b1071) (w 0x178c5228a0f0906 0x21cc22d86b7107e 0x10dc464868111ca 0x120e05b86731266)))) (q (q (q (w 0x9342f9caf90429 0x21cc5148709036e 0x29c16d8b088d0f 0x148c06b899f13ee) (w 0xd2434389730ff6 0x20fc2f18a0f0636 0x120c299883902b2 0x2324136887308b6)) (q (w 0x24cc21b88e5016e 0x83432d846e814f 0x8e45148afb160a 0x19e430085d50c62) (w 0x21cc21b80a71296 0x29e49988e5016e 0x20e410a86870ff5 0x77c4a9853317ce))) (q (q (w 0x255c49f85a90b5a 0x239413680b70072 0x246449988c9087e 0xcd2053c0b7014e) (w 0x6545ed87b50cea 0x29c4a5883f10e6 0x24cc05b88c911ca 0x10bc2128008814f)) (q (w 0xe415c80a6816f 0x1b845c840a78952 0x2cc42789bd05fa 0xc8c42d8a8483bf) (w 0x21b219ac4a90072 0x25f449c893b0356 0x243c221845b09b6 0x222445f82fd01d6)))))))) (q (q (q (q (q (q (w 0x13644e8804d1722 0x11f4254833503c2 0x1362ec80a708b6 0x1320d5c2eb10d1) (w 0x1b845e4404d887e 0x1320f0c039014e 0x17a217ec1e116fe 0x22ac0818bd30b5a)) (q (w 0x2fc17e889f009a 0x261c2f64335814e 0x15ac28a845b0d6e 0xcd452388430b7a) (w 0x22ac08185a905fa 0x29c0f0804d017e 0x1b8448741e18952 0xe40ef80a685fb))) (q (q (w 0x116401c82fd03c2 0x77e026845b08fa 0x7845bf8bd1014d 0x204a17ec04d03be) (w 0x3ac2d043358176 0x2b3c0be83351806 0x194c32c8a0b0512 0x29c059869f0e22)) (q (w 0x17d45bf845b13e2 0xbf402681e103be 0xd0c45b87a4866b 0x253c4a384470ce6) (w 0xcd42d4893f0bd6 0x2dfc4f885f505fa 0x78422d803903be 0x13602681eb009a)))) (q (q (q (w 0x184400441df8aee 0x7ae026834683c3 0x77c05380b311fd 0x134053899d03d6) (w 0x1b7c01c404d8952 0xd8201cc04d094e 0x832026c3a907ca 0x244a053ca29119e)) (q (w 0x25120efc5b70b56 0x77e0ef89110b62 0x3c00980090679 0xbf632d86cc83d7) (w 0xcd643c85bb114d 0x27921a3c6af0d91 0x1caa1d4c0c908a2 0x146c5b244598e0a))) (q (q (w 0x129e015847a8907 0x2dea2bbc35f151e 0x28722d0c5050a26 0x6922dec5670b86) (w 0x17660f78af9044a 0x17ae28385170f45 0x1e8a11bc2370419 0x17b632e86af11de)) (q (w 0x1f7c1e0844f0a61 0x7b21aac35500ce 0x137423b80231402 0x26fc57c8bb90ba2) (w 0x3b410a866504e6 0x119c18b848f0552 0x3b643981bf0d26 0x119e12e81450c75))))) (q (q (q (q (w 0x1382298c3e506c5 0xf1460044e190f6 0xf7e25983de8ba3 0xf5c0078013066d) (w 0x2a2a1acc35f06b2 0xd8c53d435f81d6 0x1b1c1958bf28c23 0x18241bc46758546)) (q (w 0x2dc2382c32d0c76 0x18041a985d511ea 0x141c22784728e13 0x1b1c5c285528e57) (w 0x25dc23a47b589da 0x204e357844f09d6 0x14ac48c804b15bd 0x5a44fd80b917ae))) (q (q (w 0x206441c827908fa 0x152c0db89f701ba 0xbd41bc82a312a6 0xbdc43982e7166e) (w 0x213e13c8afe907f 0x16a4123887d1231 0x18cc20384270f16 0x1b1c31086750f6a)) (q (w 0xb9c59b82a30bd6 0x2d8c240440790e6 0x29d43a887810402 0x20fe41f884e8f6b) (w 0x252c3eb8213088d 0x178c2eb86d51232 0x111e31b8a0f0c2a 0x121c10087b70901)))) (q (q (q (w 0x18cc3c583710b52 0x109c20285531232 0xc1c1bc8447082a 0x17ac329865f0d4e) (w 0x1b3c365832d09da 0x149c439825d028a 0xe0457884128403 0xcdc5ac8621011a)) (q (w 0x1abc23987df0f46 0x240436689c30cba 0x146c4208b650752 0x804427408d90e6) (w 0xea64a98681107e 0x2ee457c862712f5 0x101c0a88215048e 0xa8c18b81b713ee))) (q (q (w 0x213c43982e7166e 0x5441008afe82a3 0x254c15a88c90752 0x149c3408279095a) (w 0x100c40987a282a3 0x18e45878aaf0d8e 0x36c42785cb0c66 0xbdc17a854b08fa)) (q (w 0xa8c30f82e7166e 0x3b427e421590e6 0x213c076c54b08fa 0x7d210ac2150753) (w 0x6fc23381690132 0x21cc2a582b51192 0x36c04685cb04ba 0x213c10a854b08fa)))))) (q (q (q (q (q (w 0x2b4436e81510752 0x6dc5eb8168811b 0xbdc15182b51192 0x13f204cc8730a96) (w 0x137404c81518402 0x8062a5847d109e 0x1b3c366860700a1 0x97404c807f0bd6)) (q (w 0x254c26e85c9109e 0x1a042a5847d0402 0x178c2f9848e80a3 0xad4464884f036e) (w 0x21cc17382a3166e 0x3b40a889528133 0x14426e8099109e 0x152c23e86810dba))) (q (q (w 0x146568808d095a 0xbf40538653158d 0x23617989df0bfe 0x197c04cc18d0509) (w 0x9744ed87ef0626 0x49c0d040ed85e6 0x16448c41518e62 0x1842f342018fe6)) (q (w 0x10b404487050136 0x17fc0cd82230bd6 0x27a4130832d06f2 0x262406580d302d2) (w 0x161c15d88c91302 0x224c179886310e6 0x10b430e86368113 0x2341bc85eb0c12)))) (q (q (q (w 0x9840e38a77065a 0x32c069816913d2 0x23244c0826d0d26 0x224c04489530576) (w 0xbcc43188730a96 0x17ac44889de8113 0x17c3ac408d85e6 0x17dc06580d313d2)) (q (w 0xf1412e88630bfe 0x856046842d079e 0x27a4111c0410eb1 0x90413881930826) (w 0xa1c14681fb0486 0xea61e783c50f8e 0x10160fd81ff0641 0x34c4f4805f0eb2))) (q (q (w 0xf3c21683a90196 0x5a441a808d078a 0xbcc044825d13b6 0x152c23e8ad101b6) (w 0x1b74457886310e6 0x1fec0a8408980a2 0x3b44c4826d157a 0x3b444981d705e6)) (q (w 0x21cc457808915a2 0x11e2028c0510dba 0xacc019408996b2 0x69c06e8bce81b7) (w 0x19d20a8c2a90556 0x43c57141d7885a 0x4240a3809f0002 0xd041a28a43093a))))) (q (q (q (w 0x1e140d686d30c2e 0x1c945e787d112da 0x1f042b285af00ba 0x1ce45af85e9113e) (w 0x144256803901ce 0x6293889b1156 0x1f8421087b513e5 0x56c44f87c10b5e)) (q (w 0x1ce45af85e9062e 0x441082bb112e 0x138c43c88a70a4e 0x602884ad0582) (w 0x600084e314e5 0x7bc57c85ef0d95 0x146c5b4409f8bb2 0x56c21087e2835b))) (q (q (w 0x2f3c3d5835f0eba 0x22e42d683710e2e 0x69c5e28527056a 0x9745af81f9013e) (w 0xace40286530bc2 0x18045c7846b0af9 0xacc15a80948583 0x2ed432a82c10bea)) (q (w 0x2f3a04ac5e1100a 0x17a444f852701d6 0x69c04a88a7112e 0x194c32a82c1013e) (w 0x9745af8bb5100a 0x12b453781f90bc2 0x6028800103f2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139527815793483863),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,126033025614159698469126149),(14,792726454290980997),(25,1376296),(28,16979255381),(29,107598678076773038438522948),(38,954878033323925636),(40,1139547059461562455),(43,1843241),(45,812120101421584147895967621137),(58,12544240884268099248157),(63,1044962121036144816),(64,38365811920806453636391324482660539411576364630033),(68,586852495510515058780119662724),(70,76473708635065838518837368),(76,846776247694762153),(78,66527433515093),(80,71335183682455599869984942),(81,105565196853312),(83,9335043392732535292066),(90,1842018981268070406),(91,1013429776953188485),(97,309521886043736398337828888605),(98,869298644079050780),(103,8449599696438547423365),(108,116560313417877),(109,11274739765),(112,9187487472685860585655),(116,136904767750198),(118,9334921795542260662431),(121,9297983259302731743356),(122,8191327264457945768071),(126,9335165015762272690344),(127,1491011),(128,7969961830873688367239),(129,6235476935654773530676),(130,1139531664621682850),(131,139103590228131),(136,1139547607808778304),(137,968373436358566035),(146,434217),(147,9335083931727190958242),(148,9335065929974743187604),(149,139101979844796),(152,102265185853589),(162,76473302716614328085455010),(168,40877614981350712287078843122203680841),(181,127555160875089),(182,1108012515215138985),(183,1031442526463664276),(184,7969952817076222886035),(185,8523427204579471057065),(191,1139547610292060360),(192,13134545706772720951337),(193,107598235323386772274356229),(195,59157542118928731860879054290394054676),(197,1062976519612530855),(204,1130533264211607716),(207,810742502202318980),(208,1026915284316102788),(209,103064763441275221303656456),(210,1026919682631049348),(212,8781695141208258961583),(213,1139536062601142440),(214,1139548158973976733),(217,59488916131983744046680402108340305926),(218,257518127491198472071571210248),(228,819750800968704134),(229,102762421346446116274118676),(230,1035923583082487942),(231,1035927981531652230),(234,59489605696771159777096836939048624165),(235,76472712483857113344655505),(236,128108607766600),(237,116558702747783),(238,1121500773102297223),(239,1035953272043544681),(240,9335119974269313196165),(242,69218419633349396719222920),(244,116010624778388),(245,124809201172684),(248,1108012517094449353),(249,6957423625407513563807792797130804),(252,16711606441),(256,1117002668415320073),(259,1035941177416278183),(261,135802303979684),(262,102266259734690),(264,1031430430090764457),(265,3449191),(266,5132063714482137426949254646210680),(267,37480722203628425615786021),(273,4422080338314966267830386014953607),(279,27808540860936797097721864),(280,1139534415481462938),(281,1117016415599001628),(283,860289795288826018),(292,16912769145),(297,626472923775778661667599360064),(300,1139538263033618577),(307,4706083592785844875715963922743428),(308,9334921800490532847778),(309,8154438278809367519410),(317,129757942767783),(319,8302025743849005637833),(331,1062977069368598703),(334,287230502265566441726428758036),(337,1139516821281816738),(338,609136625549358436973267959942),(339,104465886920854),(343,99517413433477),(350,954875284611965077),(352,76473745614135025456586965),(367,1112515014659842217),(374,1139514621251829917),(380,574473699433001609407595872390),(382,139103456428220),(383,1842008532686258180),(384,864795044384989340),(386,1135011022027219100),(393,869299742987010207),(396,108203214782563847118823494),(397,860288145685758111),(402,869299743725363377),(407,16711868585),(409,32039670540121858879045636),(410,8412526037910505988148),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(419,139104060408027),(420,855784545857036423),(421,76472675527315821960700066),(424,70125667467949770584162437),(426,41210773945499955816009120015621070968),(427,8560320698774204096645),(428,1031444175731146949),(431,100066162040855),(432,954875284611965060),(433,1026932878649892996),(434,1026937276696404100),(435,1026937276964839556),(437,9076870068535266418886),(441,2542568099300901199494519804879232591740412044),(443,272378244514564321168350371862),(444,869299743725289634),(445,15053002578593220976646),(455,963883583378350214),(456,1035941177416278150),(457,1035945575462789254),(458,1035945575865442438),(470,1067479017848799284),(471,2393611566755809262392701845291028),(472,39382618891470494255621747568169001028),(473,609136625549358421578964369570),(481,15053020595190753755202),(483,923326993851793540),(485,136904567349449),(486,932334193106534532),(488,75264118773201901591314632),(489,986377388634980484),(490,3449189),(491,119860593524899),(493,136354877857879),(494,2941257),(495,136352864346199),(497,129661279064764051601522700),(505,1067447680156934276),(508,108202919607636519910301769),(509,108203214755541699263078479),(511,959367338091946117),(512,126941269766614630185615374),(514,105015575683230),(516,4990042280206309504225034221305990),(525,386578382959305066761281567924922548912145),(527,126035128835749417312296977),(543,1843368),(546,102762974748767778006278212),(549,14647106653327127003140),(556,2416911),(559,12544200349672429617172),(560,139102986657980),(562,63140865368410444705342629295335899156),(564,2393611563733162676467502080507924),(567,9335097462319832539309),(575,1139547607807819828),(576,12617996333166656798742),(577,1139540462392582301),(578,626473529050426283464194359458),(579,3383639),(582,2109620689267213655184984040980488),(587,999917878962077846),(590,3547423),(595,8117540287062857785477),(621,9335174023512558469308),(624,1108003169030824099),(625,1376309),(626,126035128804232467466305562),(632,1026944423051427868),(638,136351656640565),(640,968374537145360519),(645,9187455929888497270838),(654,9187487472685860446377),(657,74960337616136971368841336),(661,54408155911284314405404804),(664,1026935627428962436),(673,1071984270166769830),(675,8412688192242479177875),(678,255046176716743414041964478484),(679,12617969311018801217591),(680,8449622216635707965641),(692,15436906723),(694,999917878961954963),(698,108505593847455487841943602),(699,70126147164368727669645445),(701,9335174023512826806453),(705,9335083949869669654692),(709,9335083936125573103778),(711,125355601207437),(713,287229897655069168270275936264),(714,138555311210682),(715,99135754527527676485861417),(716,131407076245678),(720,9335065932723455115348),(722,12101519022650443767849),(729,129757876101284),(732,8302025743848468717727),(734,1040457422299799716),(736,1013428127551529110),(738,1139531116745236680),(739,108313439338637),(742,609136019684333936175377432744),(743,9076622340864584360083),(744,122609909473438),(756,136901278089268),(757,9335169515514951745656),(758,626473529124141192270933729400),(760,19275996696640531701773554442528407620),(763,1139531664957284500),(765,107599010100150317097787465),(767,139102986346669),(774,1040455223679312073),(776,5132014198391834056808925222207620),(777,1135037413527748780),(780,33551491928950896100589612),(786,131407076188334),(790,31133566511758590756855830),(798,1022571721747150195846537592854),(799,1013431976714739913),(800,1112516666678870180),(802,812120101569158107083049582600),(803,9076843046387410083975),(804,85837127803408787481796628),(805,292188911514715843286486212628),(806,5050889512643931194787782383173788),(808,103366958002694580072947734),(828,1139536614907257008),(830,103669669163025493486485540),(835,5132063718108029397041607838261368),(836,126456051982423),(844,8120885333),(845,8560104498502420471974),(849,1121531562515169449),(853,99139628415845147576139784),(854,1116998818513813534),(857,9076816018191502762162),(858,8560081978854747472005),(865,139104060407987),(882,869295345141883030),(884,138552827191382),(885,1013429776953188487),(886,1787965337157812228),(887,6235476935654773530679),(888,138551887667272),(889,1823994134176776196),(890,9924825742699498405954),(891,1031442526463713481),(892,14499618272979467206722),(893,1139548159443640477),(894,3481959),(895,74356280534697629862477956),(896,3514711),(897,138553900974177),(898,626467785250654900348721168546),(899,136904768676053),(900,9335083944373252595860),(901,1139534415213011077),(904,16712007863),(906,136904298897591),(907,13208332683068834390054),(908,2474746158743703565119202219507734),(909,3416349),(910,9150598493085333971064),(911,3547421),(913,9150431835156351197269),(914,1540287703248609311),(915,1044962122311065775),(916,136905708282069),(917,1139531116745236676),(918,1139536614974365892),(919,1121524414547656776),(921,1040435979809554582),(922,130568047225458517709733902),(923,968391031363379333),(924,2040039),(925,1819512527466643500),(926,3416373),(927,3547445),(929,389300641935232441916208542080267184160785),(930,1062977070844739758),(932,70126147164364328548991125),(933,80273342496875),(934,8412530547011919970436),(935,12101532540045925842961),(938,3449161),(939,1013430876867518665),(940,4422080338314117699579800034803847),(941,126035018231867610875183154),(943,14610298737421724516418),(944,74960817064825511073480744),(945,1026900988382969956),(946,900800198816596040),(947,954843394345042004),(948,864771401797632064),(949,1134987379439861884),(952,963850593599782998),(953,819735405523927094),(955,1035908187637710950),(957,1108016912255041711),(959,1107986125795221654),(961,103366241001619),(963,1008886589873487968),(964,810728206269186100),(969,1031448024021803144),(972,9076811512392852226198),(973,389300641935207681905832873525591345864708),(974,3481957),(977,1117012568181407864),(979,869294790083797015),(980,1135024764445753439),(982,1139540463198052540),(983,564567156693471053444235296900),(984,7379566928127899476040),(985,8560329705973257527462),(987,1107986125592780823),(988,8560329705973257527465),(989,138553498476640),(990,1062977070509400240),(991,8302007721203017785480),(992,8486403092793753395252),(993,1013431976714764495),(995,846776247426293908),(996,1117009263874285657),(1000,2231322579063310946033274303594518),(1001,954875284611965093),(1007,990910679573217413),(1011,1139528917520589001),(1012,869298644079460476),(1015,76473782331960244063977631),(1018,1139536614571671721),(1019,106109314777116),(1020,881448370657337264749968695332),(1021,103366241173637),(1022,1062977070777794597),(1026,16712122537),(1027,900802948266795140),(1032,100067638714420),(1034,139100368904339),(1035,8458230324885248585012813404741700),(1038,1139538264174731440),(1039,9187586557375355191496),(1043,8523251546599871127699),(1048,139104932864213),(1050,76471679394125893476884642),(1051,9335043396581027332258),(1054,1139534415213011092),(1056,139101979811997),(1058,125359158239381),(1060,1013428127148531847),(1062,136905708200149),(1064,16711868629),(1065,824258248550875200),(1066,9335079442970970595496),(1067,9334921796642577686697),(1069,16711753911),(1071,123314344747336099095494722),(1073,139102516584605),(1074,9335065931624211939487),(1075,127556302217379),(1076,1026924081684324520),(1077,136354475253880),(1079,9261373529272213880982),(1080,1139534415213011140),(1082,9335174025162362724533),(1087,1062977069301235887),(1088,9076667379610442522774),(1093,574473093752453557095543177385),(1094,1013431976714764489),(1095,12080930937),(1102,968380035039142047),(1110,881448370657337257603008897060),(1114,9150634525732254580777),(1122,136354475212865),(1123,1139514621720789020),(1135,9335079442971306139816),(1139,9187523506980572004552),(1140,9076798003793396162710),(1141,65289669037080275546341511),(1143,9335025395928628043977),(1145,8117540287063797440645),(1147,981897982156210240),(1148,70126147096801536703266948),(1149,999917878961823879),(1150,7932955736241568268438),(1154,3137817),(1155,999917878961578119),(1156,74356907868128918866485383),(1163,76472380379407893694480530),(1170,1376377),(1192,105565196853300),(1196,8523409190730717511876),(1198,7342691439533838475398),(1200,9150553435095270719608),(1201,1107989974220185750),(1204,129756332163183),(1205,3416421),(1207,3416445),(1208,1062977069167222960),(1209,103366375415956),(1212,1544783052176261128),(1215,3383679),(1216,1139516820879220884),(1217,7969952822025367224453),(1218,7969952822025367494789),(1219,1067452076055625780),(1220,1139516820879220900),(1221,139104798736604),(1223,869295345544487036),(1224,9335047902374241239068),(1225,136903694819497),(1227,1116958684728524830),(1228,15237560108917197619262),(1229,103669669072943054303297556),(1230,1116978477548609557),(1231,76473819180408546650243222),(1233,9335043399330074755220),(1234,3416405),(1237,139102919237789),(1238,968378385771675798),(1239,8523368657784919367830),(1240,1040435979809603759),(1241,8302007727800893153481),(1242,16711983287),(1243,1107989974220185766),(1244,8781695141208057897161),(1245,16711876809),(1246,135802303979668),(1247,869296994543542434),(1248,7969952819276588228756),(1249,139103590645948),(1250,139104060145843),(1252,262470492037476332793191841836),(1253,16711876823),(1254,972887478728573000),(1255,2150128559605231334346751075393563),(1256,16711876791),(1257,138555109081185),(1258,5132063705111855466241660082118679),(1259,117110606307475),(1260,990910129817288852),(1261,106115624304809),(1262,7933005284632488460420),(1263,1139548159443738805),(1267,8458066897759923964227587458506773),(1268,1116972980930379896),(1269,139102986543292),(1270,139101979771037),(1271,2924885),(1272,9187509989583680348329),(1273,99135754527527676485877801),(1274,9224480048822248685746),(1275,855784546259771542),(1276,3514709),(1277,117658348609669),(1279,3383655),(1280,108312969494662),(1281,1139541563179573456),(1282,9335052421375286984858),(1283,9335065933273479381197),(1284,123158188204128),(1286,12544348968460132958237),(1287,1139538263033618601),(1288,1008928926910234782),(1289,968374537145335958),(1291,905329639316308104),(1292,3121509),(1294,8560320698775009566884),(1295,106115489980583),(1296,136905708183753),(1297,12886392885),(1298,74357461157846294518423702),(1299,9335165015761937146024),(1300,1139514621721690274),(1301,968378385771700374),(1303,100617461989524),(1305,76170185763930494244798588),(1306,1139511323186667653),(1307,9335160511064878760114),(1309,8412616123095850721344),(1310,8117535783463230546077),(1311,3514697),(1312,13134604256868827963460),(1313,3547417),(1315,98966516178965),(1316,1121506269720018997),(1317,9298230997419579277484),(1318,99135643847059385736527913),(1319,1783483730447679532),(1320,9076816018191838306482),(1321,8412616116498780954676),(1322,8412616117598292582454),(1323,103366375415972),(1324,138550679928885),(1325,74357498236005667501957255),(1327,1031427681043259565),(1329,99135754527523827993837609),(1330,869298644079460514),(1331,9076667379610442629270),(1332,900805693085909013),(1333,103366375415941),(1334,99517749108884),(1337,105565196656692),(1338,3481929),(1339,1107994922022486151),(1342,74357239914028594649227462),(1343,59848912444900099224289344),(1344,138551351017569),(1345,1121531562515243209),(1347,3449113),(1348,6715317457704702353462),(1350,116561118240852),(1351,8560320698775009263749),(1352,138550679707702),(1353,138552692973652),(1354,16913006713),(1355,1013431976714756297),(1356,9224480046622218576019),(1357,8523260544995784310824),(1358,65894390187793823386845316),(1359,67706967156864588527878172),(1360,1040432131183288470),(1361,1076486768806142126),(1362,9076811516241478590614),(1364,1044961022799618212),(1365,972895731307806868),(1368,981902380337037398),(1369,869298094457880751),(1370,16711950537),(1371,74357239941053491283902614),(1372,74961702720203633743077461),(1373,1108010315185176726),(1374,869298094457880735),(1375,4219251282054889266484086431613062),(1376,614085362838499057492575682680),(1377,1071984268623061157),(1380,7969961829224622252167),(1381,8117540287063193264261),(1383,819740899793092629),(1384,16644571233),(1387,954848893044170884),(1388,16712122597),(1389,16711950551),(1391,255042247670882107113229942792),(1392,8560302678878136598664),(1393,262470492037476332790507159556),(1394,812120101569158100485777981445),(1395,959372835784401053),(1397,103366240837765),(1398,8523251546600475107475),(1399,8523368657784785150088),(1401,1139536613296603300),(1402,76473265962750964663812252),(1403,68916741670855888258367620),(1404,1044931881915957381),(1405,139103590383803),(1406,972895730301067411),(1409,136353669652553),(1410,139105000005820),(1412,9335178503470605254818),(1413,609133602681357536392912289938),(1414,138552827387990),(1416,138552693170260),(1417,1031424932129874068),(1418,139101979713693),(1420,138551887863880),(1421,138553901129830),(1422,138550679904310),(1424,124807187701924),(1425,20771581045701230103588048549137530900),(1426,124806717800596),(1427,12618104422856248696854),(1428,8302021240249378193558),(1429,136352327770232),(1430,1031423832416747653),(1432,138551350992960),(1433,108203214782563847118823462),(1434,1040435979809628310),(1435,106115355779234),(1436,12617949347),(1437,138553766740065),(1438,995412075881840772),(1440,123158188236864),(1441,4503229787095005882048728666259588),(1442,8560262142083443769477),(1443,7969952822025031950483),(1444,15033958525),(1445,8191327264457543311495),(1446,8117526774614708363397),(1447,16711868617),(1448,74356059200793093166407842),(1449,963857187447693335),(1450,9187528010580400718036),(1451,136352864411737),(1452,1067478469435760772),(1454,9076653868811560542377),(1455,16711852233),(1456,586853704731496090487578239174),(1461,1139548159779528892),(1463,139105000005852),(1464,8449581680390569533588),(1465,1531277205324726301),(1466,972894631594926228),(1468,1044961022799421613),(1469,981901280825409620),(1471,136904298799273),(1472,9076770979996407218326),(1475,129757876101316),(1476,981897982156111924),(1477,138555109081153),(1480,1008892084881104917),(1481,123157517148214),(1482,9076798002144061571207),(1484,16712007895),(1485,981897982156128310),(1486,136904768757975),(1487,1139538264443338916),(1488,574473397570472581674774593668),(1489,16711983320),(1490,1139541011276013700),(1491,1135026966690889852),(1493,1071984268623028369),(1494,8560262141533687939208),(1495,76473782453540939986329746),(1496,1139548159443738797),(1497,1130525566757953671),(1498,16711876777),(1499,990910679572709523),(1501,591805464962424588981524570308),(1502,1035947774888738918),(1507,127555161366691),(1510,107598678058758090038738980),(1511,255046176938117856474140295190),(1514,1062973220607885481),(1515,110512261349521),(1516,102266461036706),(1517,1031427681043259561),(1518,9335097462319832473769),(1519,1071980419862626473),(1520,9076843046387410395302),(1521,7121289989798959087778),(1522,9334921796642577653922),(1524,107603142224867673034735652),(1525,1040435979809603753),(1527,2535588429145077358542669314424840),(1529,1062963875161702575),(1530,4665511347147453021144332090482857),(1531,9187298296754713722933),(1532,9150337241971252297848),(1535,995412079304810628),(1538,74659729681894429093699748),(1542,9334903780586948034588),(1544,626472621581244261708644819064),(1548,35062243366098410292895764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dbc3fa86af06b1 0x27e26a8992812b 0xbcc350857b01f9 0x18ac1b981688567) (w 0x1b2c3f78b090c12 0xa1c146865f0b1e 0x1a7c59b846d065a 0x218c07e81ab10aa)) (q (w 0x6ae1798b390566 0x174c56c86550581 0x6ae08882b30356 0x4028854b0dc2) (w 0xbcc13588748583 0x9ac370811084d7 0x17845da88050cb2 0x602882c10002))) (q (q (w 0x2fca028c40f0c6d 0x44617382a3166e 0x2502160c88f10e5 0xb9e0008889059a) (w 0x556047853f02a9 0x26a173c43f05cd 0x59c1288061010e 0x11cc2e388ef0e3a)) (q (w 0x134431f84370a1e 0xa8c08240878a1e 0x416388a4820b 0x20d415f88be84a3) (w 0xb9c12882f313b6 0x2824000894110c2 0x832128c0011282 0x1ac45ee8bd910fe)))) (q (q (q (w 0xdce2eb86010cb6 0x178c4fd88070a55 0xde444581b713ee 0x7ec12e815f02ca) (w 0xafc16388968753 0x11f428781050752 0x111e1738251080f 0x1abc30382bf1735)) (q (w 0xbcc4ef87ad1566 0x143c082825d088e 0x1c92223c2e704a2 0x208c33485650cfa) (w 0xafc46088b91186 0x2acc32f828502fa 0x101c17980ed13be 0x2f7c2fc85a90b96))) (q (q (w 0x10ac31086370c72 0x9742878105088e 0x222203c25105ce 0x178c0d686c901aa) (w 0x13845e386530cae 0x1c008825d0a1e 0x22415b88468113 0xa12044c47d1086)) (q (w 0xade0ba817905e6 0x94417384070112 0x232415a88ae8113 0x21cc28781050752) (w 0x121c392440788fa 0x172c3868953088f 0x2cc02c86390212 0x10ac310891907be))))) (q (q (q (q (w 0x2acc2fb835f0fe6 0x8540468c110d5a 0x41420382f301da 0x412e808910e6) (w 0x226128850f05ce 0x1eba046c2c712a1 0x85608e80050196 0x12c01e8adf14fd)) (q (w 0xa0c3b481ed0082 0xd8c23c80b30196 0xafc45983ff036e 0x1da2203c8d101ce) (w 0x22cc1ff831b0692 0x14e42758117057e 0x113c3668407104a 0x29c12683c90d5e))) (q (q (w 0x45e28785ff1096 0x194c15f877b1165 0x10cc36486c30c6e 0x12cc08b88f70c0e) (w 0x17fc42580a7049a 0x59a08bc50f0146 0x8fc47b886517ae 0x10dc2f18bdf103a)) (q (w 0x29c126811709a2 0x212c05188630bfe 0xe4a051c50f0dbe 0x59a08bc4130446) (w 0x97c41b822385da 0x1842176cbdf049a 0x2b8a1a4c50f0fbe 0xd0401a810f0216)))) (q (q (q (w 0x15c40a48147068a 0x1f4424e896b0da6 0x39c3c2877d179e 0xdc42b285330e4a) (w 0x101e15f88b28683 0xe4c0dc82470636 0x209429f808f0826 0x17e42e588db0682)) (q (w 0x93431086370c72 0x218c2ff80a71006 0x234425785b7011a 0x10ac1fb850f08fa) (w 0x19a446688dd1096 0x23605186df11b2 0x18fc2dc840f05d9 0x1b7c425808d09a2))) (q (q (w 0x1712046c50f0146 0x28e23e85490aae 0xbb647082c3115d 0x9421a0c3710fa1) (w 0x275446440a38146 0x15941b887d101d6 0x16a42e5861512a6 0x10cc40e87ad0c6e)) (q (w 0x1494051871d0c0e 0x9341ef89191296 0xbb42ff8873014e 0x9442878089011a) (w 0x85427540a385ce 0x8563d186af089e 0x18544a985650681 0x207431b85a90b96)))))) (q (q (q (q (q (w 0x39c10a86070866 0x24644a588390a66 0x934102886307be 0x143c2ff8873014e) (w 0xd0615c88c8842b 0x5340a78247036e 0x21cc053824d08cf 0x1a1c1a0446b8bfe)) (q (w 0x1b24366846b0c4e 0x143c357844f09d6 0xfd45a6807888d7 0x1eac51f83a3067e) (w 0x15941b883f900b2 0x18540ae89530fe6 0x18dc2d485cb0cba 0x181c219881d0d92))) (q (q (w 0x28c10a846b0f46 0x218c2ff80a7049a 0x143c48c83df05da 0x234470894b10e6) (w 0x1e604482e704a2 0x2c12f8069157d 0x10dc18080d502ce 0x21c4f440a3826e)) (q (w 0x1ec05180a70196 0x1c742278475026e 0x283c36486070f46 0x178c31f85ed06aa) (w 0x1e426884371822 0x22404688730a1e 0xbb203cc2e704a2 0xb9c1288089011a)))) (q (q (q (w 0x21422c81b280f7 0x24c15c8149006a 0x1e040b3849d0dfa 0x39c3928bcf0f0a) (w 0x149429f88390612 0x16a447083f703a2 0x254c1b8856507b6 0x22c08b40358b96)) (q (w 0xd02042c3cf078a 0xe4c02381550636 0x59c04784670826 0x18e42e58035010a) (w 0x8b4126862107be 0x1ec43185ff014e 0x21cc287847d1232 0xb9c04688e11296))) (q (q (w 0x94403c842b0112 0x93412f8222806b 0x18fc2dc840f17be 0x1e401a84d11822) (w 0xb9c044808d10e6 0x25201ac2510a1e 0x41c03ccb6f06e6 0xb9c128850f006a)) (q (w 0x1ee17982de806b 0x277c0ca865f0509 0x29406a408585e6 0x13442178560810f) (w 0x23615a88a48113 0x22fc0fc82c91111 0x25615d8888811f 0x201432c826b0119))))) (q (q (q (q (w 0x235c04a85e1176a 0x6ac16288a4811b 0x23445f81f91112 0x23a046c001006a) (w 0x401a808d0572 0x2362cc86368003 0x2047c3d70675 0x2282000c0351062)) (q (w 0x3f401ac8bb01b6 0x401c89270d1e 0x249c23e881e812b 0x448f86dd012a) (w 0x448f8a8d0072 0x11f447340958072 0x1b7449380950bc2 0x2560008039123e))) (q (q (w 0x1b7c46940a3887e 0xb1c5f288a0822f 0xafc45d86df11a6 0x28c01c800110b2) (w 0x55601c8001124e 0x29a0aec7391245 0x156c43a41ab8bfe 0x234c4508bb50bc2)) (q (w 0x7e445d82b9056a 0x404a81550146 0x249c0bf80958072 0xe4000891f0dba) (w 0x2dea0aac43f0147 0x18ec21585a1068e 0x18042eb825d103a 0x55405180950072)))) (q (q (q (w 0x401c81170002 0x28c0bf89268147 0x2560008039012a 0x4051c6dd123d) (w 0x3f434f41178072 0x216c06d88ba81fb 0x249c39780fd1142 0xe404a8397022e)) (q (w 0xbcc01a40db8002 0x249c42c858b10b6 0x28c04a80390002 0x2a34000803901b6) (w 0xd60008039123e 0x448f86dd124d 0xad445040a38072 0x28c28e88bb04a6))) (q (q (w 0xd4000803908fa 0x448f8a8d0646 0x28e21f80358072 0x162c33c824f0545) (w 0x1c1415f88ba81b7 0x216416388a105e6 0x234c12e85e3086e 0x25401a80a30dbe)) (q (w 0x249a07ec0390002 0x401c80fd16fe 0x60518035012a 0x303201ac5c900fd) (w 0x2ce4421407f918e 0x17741a983ba812b 0x3f613d8a168147 0xeda08bc37114c5))))))) (q (q (q (q (q (q (w 0x2d720aac3c10082 0x199432b82a3064e 0x109c21880088367 0x88e02a8ae4842b) (w 0x1e6083850f00f1 0x26da083c2b71095 0x6a128c1bf0d26 0xd14060806f00a6)) (q (w 0x34c596401b8312 0x3064f7803a80a7 0x62622684c50929 0x2902129c77b0c6d) (w 0x18741b5425f8686 0x9ee36c891e84d7 0x72203bc3e100ed 0x1262cf859d0092))) (q (q (w 0x2ac16a81330239 0xade36681c98296 0x223216fc4370b89 0xb7c49342e78a0a) (w 0x15942fc85f085bf 0x254c33983430b5a 0x1a441b4894b0d92 0x23a424b8b0316de)) (q (w 0x8c4173814b1232 0xb7c22d8039126a 0x14142b084150d5e 0x1b2431586a485bf) (w 0xb7c176c6af0a0a 0x83216fc5050ac2 0x81c1c88247001a 0xf3c47484970d22)))) (q (q (q (w 0xd0616588d48613 0xb9c31786290612 0x4640a5814f029a 0x15840af82df0002) (w 0x141436486cd044e 0x8c41a041198d5e 0x57c16f80010232 0x52e104811c8233)) (q (w 0xe42099c1330d99 0x72408e84970016 0x8c20a6c6cd05aa 0x4ce28286af0266) (w 0x59c09980390681 0x14142b0843d0232 0xc44317832c829f 0x72407d811d0d9e))) (q (q (w 0x1a444748b950156 0xf3c2298231029a 0x58c08c85610d5e 0xb1c45141c98a0a) (w 0x1abc0a789df0392 0x53e17380390a0a 0x53434882b711d1 0x46428286af079e)) (q (w 0x24d2099c1330462 0x14142b0813305da 0x158421b814f0072 0x448e414d8a0a) (w 0x13ac16a8130829f 0x1414357844f0252 0x1abc09986cd029e 0x10dc0a681190a0a))))) (q (q (q (q (w 0x229a08cc5050ac2 0x77a098ca53030e 0x5ec333413396de 0x2be421f414d82f2) (w 0x7261658406830f 0x2eba0a5c0110295 0x289410641df8d5e 0x127c1c88bb106f2)) (q (w 0x2c055811b015e 0x57c0b1814b03be 0x1a541188505079e 0x46426584530d5e) (w 0xbd436740ab8a6e 0xe445140af8c12 0xb1c49a411b9142 0xb1c347887283bf))) (q (q (w 0xea2118c4e11086 0x277c36682a316de 0x8c405586af0a0a 0x1abc28289df087e) (w 0x27441ef40ab8156 0x442e42318942 0x2f941d48104856f 0x26fc19642d58a1e)) (q (w 0xb9e1be849485bf 0x131438580d50251 0x2b6c49342ed889a 0x1e603c843e8613) (w 0x1e421f885d05a9 0x263c5f240798002 0x4ac00942d58d6e 0x15b4155853b064e)))) (q (q (q (w 0x58c176827501e2 0x1a54262887105aa 0x1e621f80ab00f2 0x2b6c49382c71141) (w 0x245c0788a6685db 0xbb41a3c26d10ae 0x1e448e869502c6 0xd1a03cc001087e)) (q (w 0xc4409042ed8d2a 0x115407882ab0162 0x1b3a1a3c69504ea 0x126c2aa833903c2) (w 0x78626585c10932 0x14ec24c855b0695 0x2ac0f08799040e 0x2c0c48c41e18d2a))) (q (q (w 0x5143654207897a 0xab419381e10cba 0x140455082ab14ce 0x58c0af83470d2a) (w 0x27dc15141e18156 0x2adc366434b864e 0x197c332834b16d6 0xb7a0f0c69503c2)) (q (w 0x26fa14dc2730536 0x15a216dc32d05b6 0xb7e24a86670b22 0xcec2c98067040d) (w 0x7b402582df0882 0xa7c307822503de 0x156c16d83790652 0x1b2c5b586cd09da)))))) (q (q (q (q (q (w 0x47c56d869508b6 0x374055815f02c6 0x8aa08fc29b01f2 0x125419c818f003a) (w 0x19742aa855b0d82 0x1e8c1638b88803b 0xa7c00e810485b7 0x26fc196831506f2)) (q (w 0x291c34a811f0d62 0xa6c39180f902c6 0x57c0b1834715b6 0x91a00ec1e10156) (w 0xce4004840d0816 0x144c2aa855b092a 0x100c1f48008823f 0x81a14dc4950ac2))) (q (q (w 0xb1c3f0420788b6 0x164163889e85bf 0x2216fc20105be 0xa6e14d853b0c0e) (w 0xa6c1e683c705b5 0x27a214dc11f15b6 0x16a43dc8af90266 0x2be403681f48267)) (q (w 0x17e41d6813085b7 0xea098c2c70cd6 0x175c4a543298686 0x19dc0b689530652) (w 0xb6c09888af1232 0x42438789a512d6 0x132c245813305be 0x1b0c2fc829b0942)))) (q (q (q (w 0xaa432f8663023e 0xcac15181b3036e 0x37407c801d064e 0x364523834703c2) (w 0x58c0af816505da 0x1e422d80ab0d6e 0xb0200ecadb0d2a 0xc8c35b801d10a6)) (q (w 0x102c31b401d95b6 0x2f940ef88a28157 0x1e401c885d03f2 0xb9a00ec43f003a) (w 0xcea03cc53b0996 0x1e45a5856d168a 0x1a54265842506fa 0xe45bd40d98a76))) (q (q (w 0x198424a411f9562 0x100c00783908263 0x46629b81188267 0x3ea0b6c53d01f5) (w 0xafc3b941b382be 0x5b424d41df803a 0x77c3d1868d092a 0x46454e801d079a)) (q (w 0x17541b341df8996 0x78648383b9077e 0x3c13f853b0a1e 0x46454e81df0dd6) (w 0x6cc2e041df8996 0x7820d9c00d07ae 0xcec375800f0a76 0x6cc54e81df089a))))) (q (q (q (q (w 0x6ce2658119003a 0xcac0d281ed087d 0x4ac1a782f505e6 0x10bc01e80450772) (w 0x21ba022c3850996 0x181c36481df8ca6 0x1141c284cb0a26 0x268c15a8788808b)) (q (w 0x1141e3877302ea 0x144c3f3816301ae 0x24022c01d0366 0x6ce26581190026) (w 0x274a0f0c00301f5 0x3c419b427f8002 0x13043e4429b81f2 0xb6e18b89ac8583))) (q (q (w 0x2a3a16fc66516e9 0x2c2173c19d164a 0xbb622a827501e2 0xbd632c86650929) (w 0xd1e19c833b0929 0x1da21a5c4b90c89 0x28f400a43558db6 0x13b427b84fb0ece)) (q (w 0xdae36f8768802b 0xdce45e80391175 0x2cda1c9cabb0c8d 0x152c07043a984e6) (w 0x247a070c47d072e 0x2212070c0e100ae 0x2ed2070c0e103f2 0xf9405043ad899a)))) (q (q (q (w 0x29943e343e1878a 0xfe612e81ec87d3 0x227c43c83350b2d 0x168a19ac8a114a6) (w 0xe0c206c17702f6 0xd5222cc85d0d22 0x119e00680070022 0x16ca235c00110ed)) (q (w 0x34152448f8c02 0xdaa152c17b02ee 0x12be008800d000e 0xdb61fd836d073d) (w 0x5ec0ba85d51439 0xfee2f08866873f 0x252260c4030721 0x27a2280c84305e6))) (q (q (w 0x5d4554451d8dba 0xf3c2ca452b82f6 0x82434683d1029a 0x14dc2ca43d1889a) (w 0x11340a6820907a2 0x344181414d8d1a 0x5e40fe80950512 0x256421820902ea)) (q (w 0x826286850307ad 0xc0e1368a65050d 0x2f6a1e8c4c508e5 0x1354239453996a2) (w 0x155e29d8b948a7f 0x257a2b6c5371729 0x257a2bdc0390cde 0x6f40f645918002)))))))) (q (q (q (q (q (q (q (w 0x25ac456845c8b2f 0x9aa2d0c673134a 0x8943a2426b8712 0x129a2dcc1fb0436) (w 0xd4c47c44a7805e 0x171e301857c8b8b 0x8322e2c5c516e1 0x125a2ecca6704e6)) (q (w 0x1892207c40b081e 0xe2453e45dd8486 0x184c5ea45ef8d22 0x17ce2288b468be3) (w 0x7ba2fac53711d1 0xe0c4ac45ff84ba 0x184628484748c1f 0x189e22880cb08e9))) (q (q (w 0x25c226dc58b09b5 0x12c408b462f8c16 0xf141e78520822f 0x2a741be80088c8b) (w 0x198e36d88988c8f 0x242334c0011161 0x2d3c08d4091848a 0x19d644f88b108b6)) (q (w 0x227c33a8b5f1141 0x16b406080748ceb 0x18044c38a530ce6 0x3061cb88b10bf2) (w 0xcbe334832f1145 0x1f84599826112d1 0x1fe43a7841503a6 0x294c19a86730aca)))) (q (q (q (w 0xb2456c8899114e 0x1dd44ff8a750f3a 0x228c34683970ede 0x19fc22d84bf0cd2) (w 0x19d419788790b6a 0x2dcc0bf8a5283a7 0x22c42f480c103a6 0x13e422d8675072e)) (q (w 0xc06a40c18ffe 0x30442688a083a7 0x30633488a30d1a 0x30417b884309b5) (w 0x15e424142619162 0x113428d84730e0e 0x228c45882610992 0x98653980c10cd2))) (q (q (w 0x154c0ab85291041 0xca42fc86cf09da 0x1d4c53a896b0f22 0x5843f0842100b6) (w 0x12fc091889900fe 0x1ce445485b50182 0x294c458832f10f2 0x22843398675072e)) (q (w 0x229c33488a30992 0x293203fc6e104c2 0x15942da858d07ba 0x1a3403f86a08183) (w 0x46a03fc6691146 0x2294458845b15b6 0x20c4450411b80fe 0x22c403f88a50236))))) (q (q (q (q (w 0x46e2f0843e80ff 0x228422181f30a9d 0x1a9444b84b109a6 0x2dfc388889f0f82) (w 0x46c56d88a300fe 0x3dc552411b887e 0x1ce408d41f38d2a 0x229436c807e8237)) (q (w 0x40208dc8af0236 0xea41964261871a 0xcd62678992865f 0x49e12782a3024d) (w 0x9aa13bc2770161 0x1044048426b8d22 0x46e08d86628123 0x1fc457801d1021))) (q (q (w 0x1b7445743a98d6e 0x25421eec6b700fe 0x22bc1ee88a50752 0x2eaa1d4c6b700fe) (w 0x9aa1eec43b0bc6 0xccc22e426b8b7e 0x3c415640bd817a 0x28a199c69504ea)) (q (w 0x1d7a051c0630702 0x1b5c08d44118896 0x74a08dc3a91162 0x257427541d38016) (w 0xfbc1b043a988e6 0x87411b40298052 0x38c376421d85a6 0xe1c52d40df81be)))) (q (q (q (w 0x89c52b40e38d26 0x159c11bc19b0afe 0x115c35943878b86 0x7c43938ba7041a) (w 0x1cca225c69310ee 0x2a4056897305a6 0x115e13686930cce 0xb5c16c882712e5)) (q (w 0xac222bc20d08ae 0x16541218667015a 0x115c10281c50352 0x1a4c43b844b0792) (w 0x38c1ab876b04da 0xe1e1c385c30ace 0x7140d482430561 0xb4c4b9444b8d26))) (q (q (w 0xb4c0568b3485a7 0x2bb44b940a98152 0x2a433382d705b2 0x2a613685670d26) (w 0x159c0e282370419 0x173a056c0a90022 0x8de34980ad04da 0x66c2bf82270515)) (q (w 0xb4c3bd820c85a7 0x2a4056859f046e 0x9b42b386930022 0xd5c3a48b2c8153) (w 0x2ffc2be40ad833a 0x28a430084850d9a 0x71c3d980470896 0x11bc136869301c6)))))) (q (q (q (q (q (w 0xe43b842378ace 0x8de05482370ece 0x27a2225c175091d 0x11763b584578dae) (w 0x21da237c6df11c5 0xe3c3d9444b8896 0x28a40e281a90c46 0x6741ab87490516)) (q (w 0x9b42b382370006 0x1d2407183368353 0x66c1698581005a 0xb6054826d0ace) (w 0x1a4c0e38a770f65 0x115a11bc26d0ace 0x8dc169c76b0e22 0x159c05681a90152))) (q (q (w 0x1b5c43940ad84da 0x2b40d4c44b0e22 0x8de1cf82a4815b 0x113c1ac85c7001d) (w 0x11c15882d90cce 0x834136859b071e 0x8dc2b3872716f2 0x11e30e8693015a)) (q (w 0xa960e3819d08b9 0xac62c08a8f066d 0xac430087110549 0x2a402385a3038e) (w 0x1a4c05682370ace 0x71c1588a010afa 0x2a42b380470b46 0x11e34980ad046e)))) (q (q (q (w 0x71c19c819d0561 0x2a42b3859f0b3a 0xa9634980ad046e 0x134416cc6d90f0d) (w 0x18043148387076e 0xd5c1a983390afa 0x8dc152804701c6 0x2a42b38693015a)) (q (w 0x66c24282d2808f 0x199c05482b1033a 0x159c1368047089a 0x296a056c1a90d26) (w 0x22071c693071a 0x6a619b835d0c3a 0x15f40ce860105a5 0x83452881a90b02))) (q (q (w 0x167420681c5005a 0x2a413686930b46 0x159c02380e3015a 0x2452883b28353) (w 0xce40ce858106ba 0x2a41368693005a 0xe242b380e3015a 0x2e82016c0470352)) (q (w 0xb400381750a56 0x38c05681a90706 0x28da016c567008e 0x16fc016404788a6) (w 0x12cc261890c805b 0x297a054c3df126a 0x160a056c37914ca 0xd642be419b8336))))) (q (q (q (q (w 0x249c01c89348353 0x11cc28481d2838b 0x15fa11bc44f08ee 0x5ec0ba86010baa) (w 0x2f605e845e82f7 0xa96281850d0f45 0x1da158c66b0af5 0x14f40f940778432)) (q (w 0x266177809883e7 0xb9a044c50d0111 0x13444d9421981a6 0x97e339825e85a7) (w 0xb6a173c68f1101 0x114c2b642db81ee 0xe1e265860e86bb 0xd2a056c3150159))) (q (q (w 0x19cc194434b8b6e 0xe3633987f88653 0xdda08bc5b5022d 0xfb41f043778c2e) (w 0xece1a185a0871f 0xf8648d85b112a9 0x10364aa85ab1299 0xc441bc89bf0d35)) (q (w 0x94643381bf04a2 0x122225c37917d5 0x12631a859f046a 0x8d630282550f79) (w 0x2482229c42b0825 0xaa2242c92d0072 0x1a6446a448f86f2 0x2c12267c8e111a6)))) (q (q (q (w 0x2eda0ccc6010332 0x13402444db8192 0x1a442ce819d032a 0x16fc5c385b30ace) (w 0x1362e98b9c8093 0x2ecc24a842f0721 0x197432983c50ac2 0x10be29d87c2833b)) (q (w 0x2e7228dc4d31769 0x266c328454f8bbe 0xb9c41d456d8886 0x15fe5bf88948af7) (w 0x25344f882b51161 0x2554377891b0b5a 0x15fc0fc87391196 0x24dc44a895b1252))) (q (q (w 0x15c56d88950a36 0x160e42889368aff 0x15ea2cdc73912a9 0x2b2a2bdc0dd01ce) (w 0x140c2a8459d8a22 0xafc4af4551889e 0x26fc0f7459f8afe 0x1daa2d0c1950422)) (q (w 0xa2401e8065014a 0x137457b45a383da 0x2f5c196828302ca 0x64c206809d1252) (w 0xa9c34b85a3032a 0x24dc32b8beb04b6 0x22c204ec2a90d2a 0x257c237809d058e))))))) (q (q (q (q (q (q (w 0x1ad204ec2a90d1e 0x1a644af440d80ce 0x250a26ec57f08df 0x65c0fb45a38dba) (w 0x170e1828a1e8b57 0x1c422e3c2bb1129 0x116c23e86a116aa 0x232c2e7c68f09ba)) (q (w 0x11ba2f4c46f0b8e 0xeea2e7ca590b9e 0x1664312833f084e 0x292c339823f08c6) (w 0x12c50b81e5129a 0x118e12e88770212 0x2cc05d80c5050d 0x1df452189a508c6))) (q (q (w 0x3ac26c8b270f0a 0x128c221845b08fa 0x149c34081f91196 0x1a9434584dd1286) (w 0x2644ad81030b52 0x1fc2f488050cb2 0x250c540846f0b9e 0x1fa452b407f89ba)) (q (w 0x118e1368a12818b 0x1b943b5803d0b2d 0xe5c21f84d888df 0x22f2251c1d108b6) (w 0xb3415d893513a2 0x2d41bd44a38946 0x13761ad847a86f7 0x28721a8c06706a1)))) (q (q (q (w 0x165e33088f90042 0x12022d5c0670b55 0x8a41f9448181ce 0x4c609889b88453) (w 0x191a1f9c03f039d 0x21a459b45cf87ae 0x17a612e82f3024e 0x1b2a307c9c310a9)) (q (w 0x1b7449541118222 0x18a6532811a8c47 0x188c00e82bf1179 0x18d621b8bf48c47) (w 0xd04331c6231619 0x19a6179811a8683 0x11ba251c4a31239 0x2c4c1ff80c50196))) (q (q (w 0x84643b8211137e 0x29941f489d71465 0x167c2d143e990ee 0xb4c2f8446f8002) (w 0x178c12e85a102d2 0x123c32b809d15ce 0x2641bc82a701e6 0x232c1ff887704da)) (q (w 0x232a04ec00108de 0x40ca82bf0422 0x1fa403e82468423 0x12744ed825d0292) (w 0x1f443c286150da6 0x3cc41d87a90e4a 0x2641bc82a701ba 0x21dc23e826d07fe))))) (q (q (q (q (w 0x246c1b883e10966 0x8444a68565013a 0x232a04ec00112aa 0x404e8211857e) (w 0x9b404c844a813b 0x84600088770422 0x232c0db81bd07d1 0x4108809d057e)) (q (w 0x8460658a32813b 0x1d321f0c2cd1129 0x11f413689fb136a 0x13544e843e98422) (w 0x149c0a883ff9236 0x250c256868f04da 0x3cc029894d0afe 0x1dfc0e1895507d2))) (q (q (w 0x1a3c13683151362 0x2f3c1ff40f392be 0x2b44aa8527129a 0xc0c10881dd038e) (w 0x15ec43b81a701e6 0x15fc4a184ad04da 0x10540da40f392be 0x246c04d805d06e2)) (q (w 0x16bc4e884d502d2 0x15fc4a18317095a 0x163c021803d0b36 0x3140598211129a) (w 0x7ec53680ad064a 0x3cc24782a9055a 0xf844af868f0af6 0x2b9c136889510ee)))) (q (q (q (w 0x257a021c5831196 0x171c44a8043059a 0xd742ab800e8087 0x159c2df8b7881e7) (w 0x70e27c8928836b 0x1a441c184cb0261 0x71e28684dc8263 0x77631387df0ed1)) (q (w 0xc9601c86d900fd 0x20141aec2bb1105 0x24a21f0c4d90d1a 0x1b641f4c93700fe) (w 0x2fc254829c87ff 0x73e11d81ce853b 0x24aa225ca4909c5 0x13fc400446f8db2))) (q (q (w 0x1b645fb44ad82c6 0x155e15a88bc89bb 0x15ee31d8aa30c65 0xdca26ec1f909b9) (w 0x7e404f8335056a 0x15ec1da80fc86e7 0xfa207ec25d0c76 0xcd404f84dd06e6)) (q (w 0x276a19ac44b09c6 0x14cc019882f0626 0xdce43084690576 0x65436a86151495) (w 0x1c0401987db04ba 0x14cc1868b270576 0x16e41b984ff0fee 0x1aa414382850166)))))) (q (q (q (q (q (w 0x8fc52543738cde 0x12c0198a1703ca 0x203c27f85930576 0xbc41778a651722) (w 0x1e9c43083730656 0x110c33786d90a16 0x1a244dd84a1156a 0x1a7c32c87390e22)) (q (w 0x11f45af83e90bbe 0x2d7c1f48ab504f6 0x79608d800108fa 0x134c48780010de1) (w 0x22e42f0835c84f7 0x30621aec9d10d4a 0x2024534882909fe 0x1fc337816302be))) (q (q (w 0x9ec48584d90072 0x79423e835d0942 0x183c37841e5866a 0x9ee17889730272) (w 0x22e413d87b10c99 0x201456c890f07c2 0x27343468adb10a2 0x9ee39c8697121a)) (q (w 0xd7638882bb1179 0x3b642e80ed07fd 0xf3c1b9c2430b31 0x4e40b4851f07ba) (w 0x21d430389db050e 0x3b436c83e905e6 0x19641ae888701fa 0x26ec55a869f1256)))) (q (q (q (w 0x9ec2ef8b4f16be 0xcd408d873903ca 0x3f61c083b681db 0x16ac1a8840d0c25) (w 0x10fc12e85e30f7a 0x170c2ec41e5886e 0xde434a8a2b054e 0xcbe19785cc84f7)) (q (w 0xcd600e84cb03c9 0xb4a1a8c3f10c25 0x95c31742d3889a 0x7436b83e886bb) (w 0x2240af85488703 0x7426881e48113 0x1ff20f2c3350702 0x202a19ac5f9067e))) (q (q (w 0x2e9a1dac80d0d32 0x6fc2ff43dd8dae 0x184c0fd82250b32 0x9742f18bdf17aa) (w 0x1cc1f143e1803a 0x184c1a9863487c7 0x74136809904a2 0x134412e8bd50bc6)) (q (w 0x944163811a84a3 0x1662128c381087e 0x8d41bc832d060a 0x1a5400e853902e6) (w 0x36412e8bdf02c6 0xf8421f85e310ce 0x10fc2f1886701b2 0xa6c19c83b682e7))))) (q (q (q (q (w 0x191a11ac0f901e2 0x132c0788afd0bea 0x14dc54b429b8d2a 0x113403c83d70412) (w 0x5ce0b982508413 0x922128c5c908b1 0x3e44d64305803a 0xf862658ac90cca)) (q (w 0xc5459b860b0119 0xf84046c31106f2 0x232188c3c5086e 0x3c4155808d878a) (w 0x161c18883c704ea 0xc461828695086e 0xf8600e85c91635 0x23f21f8c01d1635))) (q (q (w 0x2bf43328337007e 0xe0c4d7838715de 0xf841ae837907e2 0xf8618284cb086e) (w 0xf8407c80f1078d 0xe02182c3050622 0xf141e483050112 0x2c62044c1e502e6)) (q (w 0x243a044c089003a 0x46a0b9c0890dba 0xbcc30741e59612 0x274021430585aa) (w 0x202a04ec93707d2 0x1eea188c4f709f6 0xf8604483818dba 0x10c431785c90119)))) (q (q (q (w 0x1841e68598811b 0x18dc12c83b90b92 0x11b40b486ff0876 0x18240468af513ae) (w 0x4e44228a270342 0x162c1968ab3157a 0x26042f483050ff6 0x140416a82f31312)) (q (w 0x22408d826d07c2 0x4311408d82e6 0xb5600f83cc82e7 0x1652179c0011255) (w 0x15fc4a143e189d2 0xffe01c892a87e3 0x2032070c0e11215 0x26c2206c80b0072))) (q (q (w 0x44a1444b862a 0x436d83f088b3 0x386070891c88d3 0x26ba26ec6db0afd) (w 0x89c3094235846a 0x9c4065828a844f 0xffe1ff891e89d3 0x13ee02d83b30ea5)) (q (w 0x2d12285c44f0c21 0x3ac5a940b7816e 0x23e004808e8a73 0x24aa2bdc2bb110d) (w 0x129c0f4446988d2 0x242a0f4c8f301a6 0xca25fc4b7097e 0x3c04745838576))))))))) (q (q (q (q (q (q (q (q (w 0x163e37083f0811f 0x13722cdc0ed11a1 0x2ed4266890d0072 0x2ad4468851b1216) (w 0x3bc24c44dd81da 0x2d24471451b88aa 0x141c1d484748b3f 0xbc408d45a18d5e)) (q (w 0x168e1ac847285e3 0x16ae346844d00f1 0x2da2dcc7fb0235 0x34408d40b78c1a) (w 0x16fe2198a0681a3 0x46a138c2710235 0x63408d45c394d6 0xa16142811a831b))) (q (q (w 0x46a144c2890235 0x258c08d42af855e 0xa1e143811a8b8f 0x46a172c2e50235) (w 0xa2c08d42ef85de 0xa36146811a8517 0x46a06ac27901a9 0x31c08d40cd819a)) (q (w 0x32e065811a818f 0x46a069c0d30235 0x9b408d41938326 0x9be137811a84db) (w 0x46a174c2e90235 0x65408d42eb85d6 0x67e13c819e832b 0x46a0d2c2790349)))) (q (q (q (w 0xbec08d42838506 0x173637d811a85f7 0x46a2ecca570235 0x28bc08d45f1946a) (w 0x1836575811a8bff 0x46a307ca6d0235 0x148c08d46119452 0x188e3bf811a8a47)) (q (w 0x46a317cb2d0235 0x44c08d46659642 0x19d640b811a8227 0x46a33cc9810235) (w 0x25cc08d467d9312 0x1a2658a811a8d0f 0x46a2a3c5470235 0x227408d417182e2))) (q (q (w 0x1a6e4c2811a8d17 0x46a353ca270235 0x9e447c46ad93be 0x1ad639b811a8d67) (w 0x46a372c9bd0235 0x218c08d46eb9356 0x82e105811a8ddb 0x46a180c2790601)) (q (w 0x237c08d46ef933e 0x1bee3c1811a8de3 0x46a380cbdb0235 0x17dc08d4705953e) (w 0x1c7643a811a8bef 0x46a391cc050235 0x193408d472793e2 0x1cbe40a811a8c9b))))) (q (q (q (q (w 0x46a1abc3570235 0x21408d407b80f6 0xace159811a810b 0x46a053c0a70235) (w 0x41c08d40998132 0x6ae0d5811a820f 0x46a10cc2190235 0x9e40434015802a)) (q (w 0x189e313811a810f 0x46a181c3030235 0x275c08d45f38be6 0x2b6056811a8e63) (w 0x74a11bc279046d 0x14c08d41d384f2 0x66e0cd811a80a7 0x46a016c02d0235))) (q (q (w 0x118c08d40498092 0x316062811a88c7 0x46a2cbc2790b2d 0x27408d41dd83ba) (w 0x13a6274811a813b 0x46a108c2110235 0xc1408d45e98bd2 0x9e613c85c4860b)) (q (w 0x46a021c0430235 0x7a408d41b5836a 0x7a61a089348237 0x1d20aec15d124d) (w 0x17e4276832913de 0x28322e2c6cb0d9a 0xa2a399c4a90886 0x168a174c26f05d2)))) (q (q (q (w 0xa922d1c4c5089a 0x286423247378a76 0x2382232c66d0076 0x238c1a6853f0dae) (w 0x257a3a2c44d0fce 0x7438a83970112 0x1f7c4f440898dae 0x132c2268ac90112)) (q (w 0xb4c14d40898e2a 0x2e2a044c0890022 0xd343a2853f0dbe 0x1134008829b0fce) (w 0x1b7c3a2474d8112 0x1d1429f8b8b0112 0x22422687e7069a 0x158421c81668a7f))) (q (q (w 0x7cc2ce80090a6e 0x113434a80790996 0xcda044c53f0112 0x1b5c3b588710412) (w 0x1a54044854f13d2 0x1d34265844d1592 0x1f7c04340898a7e 0x441d4801283e7)) (q (w 0x21c06a85c1092e 0x113426586530fbe 0x173c24d408785a6 0x1e407980fb0bea) (w 0x14dc27542098996 0xcdc2e0814b07ae 0x52e104865301f6 0x132c2e08b29001d)))))) (q (q (q (q (q (w 0x124c31f43a9870a 0x11cc0a583a98752 0x113426582090fbe 0x23a20a5c2d30112) (w 0x17040098537010e 0x132c0058627014a 0x14f431f408785a6 0xea2043c0870296)) (q (w 0x58c1b5414b85a6 0x2b2c346814b13d2 0x52e04380c90996 0x3240a581590411) (w 0xb4c044844d010e 0x21e22684cb08ea 0x2f52044c2c709f9 0x89c0b380c984ba))) (q (q (w 0xbd43df8069050e 0x16ac29d80ef0112 0x5bc26585110c8e 0x140c00985c1014a) (w 0x143c28680110536 0x16ac0448171010e 0x4c26580110536 0x226043850d0a06)) (q (w 0x11c41dc890705a9 0xad40218a9481df 0x224a021cb1d0dae 0x1efc02188c90576) (w 0x21c28780fb007a 0xdf42e0854f0112 0x113403c86950996 0x3bc4c183cc8087)))) (q (q (q (w 0x922077c37d089a 0x10c42480ef0a1e 0x21c04484370a76 0x212407788730996) (w 0x22404384cb0086 0x10e29d854f086e 0x153c02183dd0549 0x21c28785030a1a)) (q (w 0x21e33482868087 0xfac32f82bd0515 0x270c582858b0332 0x2e9443840898cd2) (w 0x3be02187ad0e16 0xaaa03fc03900fd 0x2a520a5c20d04e6 0x212c1a380a50252))) (q (q (w 0x13142268b95154a 0x4a639c88e10d22 0x2384094870b1529 0xb1c47041298e72) (w 0x98420341598e72 0x23dc286815903ba 0x113426285ef0a6e 0x4a6094873911c2)) (q (w 0x1ce447085131661 0x5be29d853711ee 0x238c40e824d0355 0x5640b786d71096) (w 0x23dc39c88e10b96 0x56621f853b0a6e 0x20620b7c0b30511 0x17542be4171876a))))) (q (q (q (q (w 0x67a0ccc34f0c06 0x15f423b802b044a 0x77632a86570c82 0x8262ea82150781) (w 0xd9a10ac6e11255 0x1e745e64249871e 0x72c0be816e84e7 0x5be25a89a50766)) (q (w 0xd0215ec57b1179 0x449a42d38002 0xd3e21488ea85ab 0x6a21c7c9d31281) (w 0x6a629081eb0c02 0x10dc04f82c7071d 0x141c5b8801f00d6 0x10ec21381a9089e))) (q (q (w 0xef41db83e7086e 0x6a204fc5d506a6 0x17541a987e70e56 0x143c17941eb8dee) (w 0xea636e87bb05e7 0x4c0f3840b0c71 0x8411280d5033e 0x195c320857d16e2)) (q (w 0x10dc2ea83530caa 0xece3c9850d0aa2 0x5945b8801f00d5 0x17541a986350b2e) (w 0x4c19c43b58f26 0x159c2de81f10042 0xed454a41f1873e 0x1b7417983b303e2)))) (q (q (q (w 0xea43c985510a1a 0x165c5b841f1813e 0xbce1a98067003e 0x7c402181eb0f75) (w 0x1c1c1c741f18dba 0x10c0f580430baa 0x79c5ef41eb83e2 0x19142058ac3033e)) (q (w 0xbe41ca83ab05e6 0x7ac04f85d506a6 0xdfc152886a833f 0x7c404f895f033e) (w 0x7ac0f889350002 0x19141da8b2a833f 0x16f4579839512be 0x7c404f8353033e))) (q (q (w 0x774510419f83d6 0x17541a9839709ba 0x774501864483bb 0xbe41ca83ab0816) (w 0x27c0f5819f0e72 0x148204fc5d506a6 0x198403181990f26 0x8dc5b8870904f2)) (q (w 0xd4c04f800303a6 0x15dc06a409f8baa 0x11cc23d866108a2 0x27e2ea8353013e) (w 0x6640318bad001d 0x198422786b30676 0xe7c23980cf09b6 0x33e04f85d506a6))))))) (q (q (q (q (q (q (w 0x1acc19d84270145 0xd4c1cf8451011e 0x109c07e40a38baa 0x4e45b840fd801e) (w 0x33c28c85090146 0xbcc10440a3813e 0x27c06785090146 0xf3204fc5d506a6)) (q (w 0x198404780fd06ae 0x3444e08b710a16 0x27c2f985d5073e 0x10dc0d4408f86a6) (w 0xf3419d83b708e6 0x17541cf8339078e 0x23c1a9809f0be6 0x3f42188154811f))) (q (q (w 0xd5c330869a8147 0xd4c051808e819f 0x23e2ea809f019e 0x1544051c381071d) (w 0x34604783530e56 0x3f61af85391179 0x175432a869d01a1 0xe1448383bc81a3)) (q (w 0x66613f893482ab 0x2d7c0aa89251282 0x139c0688a1d032a 0x154422783d308e6) (w 0x27c2f980cf011e 0x23e2ea8353073e 0xb4c04784d10701 0x250204fc08f098e)))) (q (q (q (w 0x27c49a84d104fe 0x23e04784d5098e 0x184204fc2290135 0x1841a740cf852e) (w 0x3465f188c880c3 0x12542b0819d0265 0x14d41e141338cba 0x144c4f541558a5e)) (q (w 0x67e01c8662833b 0x2d820d4c2130631 0x178c0648bdf0bba 0x24942f4866913b6) (w 0x32606d8437058e 0x194c32e85550929 0x4aa06dc6cb0d9e 0xe1c30387bd0656))) (q (q (w 0x1014196412b8b92 0xee42f1806a83bb 0x59402283670016 0x6cc212837d16c2) (w 0x7820f3c0430996 0xad403d4005800a 0xee42bc83be80f7 0x115403c807b00d6)) (q (w 0x1402281e70016 0x10942e0816502be 0xa3c30381b306fa 0x44088406b8996) (w 0x1406d80450d8a 0x10942e0875702be 0x1ac265828f06fa 0x1b3c15a8668808b))))) (q (q (q (q (w 0x1ac02281b30a26 0xaca035c173008b 0x71426e84d7056a 0x1ae022839700d6) (w 0x194c350804505a9 0x1ac268850f0d5a 0xb52035c04502e6 0x42ab407982e6)) (q (w 0x1160358045051e 0x2ef2035cadb1295 0x1e8a03dc7a30e72 0x1a5c58140db8a6e) (w 0x44425e890a8223 0x245412f89468223 0x2b6c15f892682e7 0x134c03c414f829e))) (q (q (w 0x3bc30389c30692 0x197433487ad008a 0x53c15a850f0d5a 0x14ec2f7813280f3) (w 0x77a099c65d0ca6 0xf5c19c834702da 0x181c07980090026 0x1b3c329865d0266)) (q (w 0x19a4022828f0d5a 0x1554079c119056a 0xf5c07d8b428267 0x53e00780090026) (w 0x35c0bc81750515 0x9c4043416d879a 0x194c58286a682eb 0x254a0bcc6690932)))) (q (q (q (w 0x252c40c89190b8a 0x97431c85a9057e 0x103c3298b0502f2 0x17bc0ba80a50932) (w 0xad456d866908aa 0x53c215851500f2 0x46407985130266 0xa1a052c28f008a)) (q (w 0x35c0b6838b05ea 0x116c15a8669014a 0x4cc0a7851500f2 0x11408c80f30a26) (w 0x73c1fc40a5851e 0x179c4ed81930c1a 0x17a431c86370c02 0x1424b840f0712))) (q (q (w 0x10ac05280070006 0x1141478133029e 0x46415a8adb0cd2 0x160af80f30a26) (w 0x252c07283430919 0x206441c89190402 0x287c0fa85a9057e 0x26fc053806d02fa)) (q (w 0x1ac404c85b9050a 0x1ab404281db0cbe 0x5940af855b0bee 0x19a4191810702c6) (w 0xad456d820708b6 0x10fc002804500f2 0x114393843e800b 0x116c15a819f038a)))))) (q (q (q (q (q (w 0x1232042c00500f2 0x5940be87eb00b2 0x16b42e2865f050a 0x103404284850686) (w 0x24bc0af816301fa 0x24340e284bb0e72 0x116c01c8005033e 0x11415a866900f2)) (q (w 0xae446a4005851e 0x1e60008045800a 0xd0c2d682730ee9 0x2aaa042c6730396) (w 0x17240984099803e 0x29e3808032814b 0x206a079c5ad0651 0x22ea083c3110386))) (q (q (w 0x1a6445e41319512 0x4e432641339176 0x1bc433487390cf2 0x11438888bc829f) (w 0x243441884a282db 0x7e4019816d0bbe 0x854022c045117a 0xf141e7851e82db)) (q (w 0xde440282bc82eb 0x2bc366832d0ca6 0x235442e8105049e 0x7e42ab417982da) (w 0x23540bc866909c6 0xad4043417982da 0x22f432c84d908da 0x1140fc8805176a)))) (q (q (q (w 0x5b446a80ed072e 0x19e415e419f82f2 0x138c15984d908da 0x5b446a80ed072e) (w 0x1160cf8179008a 0x5b6002801d1179 0xca0bcc04503d1 0x276c019419f83ee)) (q (w 0x6560ca80328387 0x13ea0e7c2710511 0x77e2dd84b50686 0xea0f0c6a30065) (w 0x3a0f3c58d0732 0xca0f5c5170a0e 0x3e415341f1942e 0x1f9c2d0864683ef))) (q (q (w 0x8aa0fcc385089a 0x17b4366420984ae 0x112c19742158bd6 0x2bc082814506f2) (w 0x18ec1268598828b 0x1b7c4a042378c62 0x7e4385890e84af 0x11345ca8495068e)) (q (w 0x1514508846083f3 0x9ce36e878684bf 0x1ce4026814d06c9 0x8de1e28236829b) (w 0xd9c1f684370bc6 0xcdc23e82510086 0x13422e4251887e 0xcdc128817b04f3))))) (q (q (q (q (w 0xcf45cf827882f7 0x143b942519402 0x175c21f4279803a 0x53422b425184a2) (w 0x5360bd83370d6e 0x272c145c6df13d1 0x53443b82791096 0x5ec1288365098a)) (q (w 0x1784318414d866e 0x80c39c85990b06 0xf143b98457066e 0x43b583ed07ca) (w 0x21ca0bdc14d0ee2 0x1dac0bd86d70e2a 0xcdc0a687710002 0x1b5c4da887282f7))) (q (q (w 0x115a128c583108e 0x94419b42978ba6 0xcdc43382790ed6 0x94613c876b052e) (w 0xd8c1cb80ed08ad 0x5ec13c876b04a2 0x1dc4235833708ce 0x1dca0bdc337029a)) (q (w 0x2a0c26e868f0b06 0x174c2958361072e 0x5ec3b3869910e6 0x94619b814d0ee2) (w 0xe541318097077d 0xfb407684dd0c76 0x10dc26b85df078a 0x9441b28367072e)))) (q (q (q (w 0x1d9c34c88730e72 0x7f40a6877102f6 0x18c204bc3370406 0x1ce42ef82030b32) (w 0xf141b28431066e 0x1e1c28e836707da 0x25c139414d812e 0x5ec428887282f7)) (q (w 0x7f63b8814d066e 0x80e00086e30ed5 0x25c3c380ed13d2 0x212a128c39703fa) (w 0xcdc12882638dc2 0x252128c0970f0e 0x25ac347818109c2 0x45c15d8753108e))) (q (q (w 0xcdc19f87390eee 0x7f423e814d0ec6 0x25437189e8812b 0x9443b280010ed6) (w 0x2560fe80970f0e 0x7f404b82030f0d 0x14c45ac8236822f 0x25401985e106c6)) (q (w 0xcdc08b88730e72 0xe5c0768262812b 0x21cc04b8787012a 0xb6204ac337022e) (w 0x2545cf876b012e 0x2542e9833d1402 0x2540bd89e8812b 0x25e164884a812b)))))))) (q (q (q (q (q (q (q (w 0xca08bc0010ee1 0x98c3c34097812e 0x25c2578873075a 0x147204bc76b056e) (w 0x25c13c878707f6 0x138c280414d8ed6 0x25e04b876b029a 0x5363b5827904e5)) (q (w 0x5343d18851022d 0x25c1e383d3079a 0x1b9c4f441178ed6 0x5ee000876a829b) (w 0x21c43c388510299 0x1dac04a81170ed2 0xdaa08bc17b0ee2 0x178c019414d84f2))) (q (q (w 0x1b740a6878682f7 0x2014019414d8ed6 0x49634681250303 0x45c08f814d0f46) (w 0xf341e3876b07a6 0x53c3b9414d812e 0xcc16482bb0ed2 0x45c08f868d100a)) (q (w 0x25c1e683c707a6 0x1120a7c76b029a 0x4404b41fd8002 0x80e36e827e812f) (w 0x1fa07ac54101e9 0x14042f442378e66 0x98e008829a84a3 0x52139c26d091d)))) (q (q (q (w 0x12942b64015812a 0xa5e198837a84ff 0x33a14dc6770539 0x1b5c0a640cf8d8e) (w 0x3cc35c89e6853b 0x40c2b286850c5a 0x1bf453a81d50066 0xe5c2b581730f02)) (q (w 0x1df44b58bcd04fe 0x16b422184a50ca2 0x40e1a1807f0cde 0xca0b9c5e10065) (w 0x63c01941d584aa 0x6360c68032831f 0xca125c24b0065 0x974019425584b6))) (q (q (w 0x9762ed803284b7 0xca13fc5e50065 0x172c01942b38bae 0x9361268032856f) (w 0xca034c0690065 0x17c019406580ca 0x18e031803280bf 0xca0c9c1930065)) (q (w 0x6e401941b7836e 0x6ee0dd80328373 0xca0e0c1c10065 0x64401941bf837e) (w 0x65e0cb80328323 0xca033c0670065 0x6f401941e383c6 0x7be0f78032837b))))) (q (q (q (q (w 0xca0f6c1ed0065 0x7440e6403383ea 0x6860e881a0839b 0x14720e8c5ad0b89) (w 0x141b541f5829e 0x27a43b581f50f0e 0x53c14541f5829e 0x19e459e8304829f)) (q (w 0x7d43b9814f0ed2 0x53e0a681170ed6 0xd1c559815301f5 0x137c10686530936) (w 0x9e40938afb160a 0x47c19d83390cd2 0xf1c08b83cd07a6 0x174c396819b012e))) (q (q (w 0xcf404a86010afa 0x27a41b5814d0ed6 0x254300857d0ba6 0x3ee0a7876b067a) (w 0x2b42e341178dae 0x49e08b89e8823f 0x1b6407d414d8ba6 0x54e0ca8580829f)) (q (w 0x53408b8b9913d1 0x66e12d8032829b 0xd520a9c2b302a5 0x1aac05041f581da) (w 0x6dc02585f9079a 0x67c2328a7502ee 0x5f413e877503de 0x1e1c27b80850396)))) (q (q (q (w 0x3b426685ad0686 0x1dcc3b486a504b6 0x2fc07d82b50586 0xb140b9814d0ec6) (w 0x45c4f487390eee 0x28425d81f48143 0x28607d811713d2 0x2843b381730e0d)) (q (w 0x72e15d877282ef 0x1d9c264817713a2 0x5ca050c1270142 0x195c3b9869d0576) (w 0x49c04a84770e2a 0x1da20bbc16301aa 0x5de0bb81f58586 0x49e0bb84d3024d))) (q (q (w 0x49c0bbc14f0f0d 0x1d8c2d683ae824f 0x19c415a8773136a 0x49c3b380bf01f6) (w 0x1ddc07683710d0a 0x7d405087710e72 0x302050c29d13d2 0x1d8c1a181030f6e)) (q (w 0x1dcc136868f15b2 0x12a434280a10576 0x1ddc55a876506e2 0x3ac08140c18e72) (w 0x54c38887630ee6 0x2ad43b280c102e6 0x1ddc050833d012a 0xc943c340958e72)))))) (q (q (q (q (q (w 0x8940f74095812a 0x18540d386331496 0x49e0b986a48183 0x53c3c384d30576) (w 0x5da0a7c0950ece 0x53c3b9868f0e52 0x2564f480950ece 0x1dc40a7c68d0301)) (q (w 0x1dc20a9c9e9012a 0x35a0a6c095029a 0x5f414485d905e2 0x2f43ba879d071a) (w 0x293420b841d06ea 0xd0c0b787530b4a 0x1d2c3b3866f096e 0x1ddc3b185650b5e))) (q (q (w 0x3ec00a826d0e72 0x1e1c164876901da 0x254050877115b6 0x21444f4814d02a6) (w 0x72c04a877113d2 0x25608b801582a6 0x1922050c0210666 0x83205ec819133a)) (q (w 0x2b4207dc1d5049a 0xd0c23241178646 0xdc4240414d89fe 0x2a648c89350152) (w 0xf4206dc53b01b5 0xacc31d4153889a 0x5be219860304b6 0x2c420bbc23d0b4d)))) (q (q (q (w 0x63c0f641cb8d32 0x7de0de81f683eb 0x9da094c12911b5 0x10245c04115822a) (w 0xe1401e8b80847b 0x9e613f86a484ef 0x12a44a089cb1255 0x24aa13ec4a1097a)) (q (w 0x3b413fc8510962 0xa2e13e891f11ae 0x211403080f502d1 0x194c37286ad03d6) (w 0x19a439880950dda 0x109c3ac40618d6a 0x97c0b48405079e 0x1840fc82771212))) (q (q (w 0x1f9c398832d012a 0x2184376866904a2 0x23c35a844d0942 0x12cc4958381121e) (w 0x247c46b84c3011a 0x186145894104fa 0xe5c07682c71281 0x2502030c06111ae)) (q (w 0x18448784c304fe 0x52030c27d123e 0x247a046c6ff0202 0x12c449584bb10a2) (w 0x3d648784c31282 0x3d45a7846900c1 0x8f2030c06104ae 0x1045c040f5889a))))) (q (q (q (q (w 0x26601180988083 0x732020c03d0081 0x3c419982ab0476 0x6542ff410184ea) (w 0x6fc15b803283d7 0x8ee36d845883f3 0x876154821d03dd 0x19c42fe81850ae5)) (q (w 0x8f60be8284830b 0x127a055c4030155 0x146055842d00a2 0xcb41bc82cd0319) (w 0xb1c334867d04a2 0x95e43082bf117e 0xbbc31481b704e5 0x282412b838084bf))) (q (q (w 0x1c006809684af 0x2f341b68216812f 0x66a139c56501e6 0x9de031817b037a) (w 0x6e4236804103d9 0x9bc04a86cd03ca 0xa3414280d30cbe 0x96c33484e90416)) (q (w 0xadc0dd8be083cb 0x9fe0bd897084fb 0x25212bc6dd04ad 0x26004800f0026) (w 0x1f4a007c5130a0a 0x3ec2be8b9f103a 0x270c5b782d70cb6 0xacc30086b7012e)))) (q (q (q (w 0x18cc1d886388027 0x9f412685430ac6 0x6ee15b81bb0c3e 0x9fc318824d0b31) (w 0x7445d427f82f6 0x4a145c8d3000a 0x94a009c25700ae 0x23dc30382cd049a)) (q (w 0x72434a826d008e 0x6ac36f80010682 0x3ca023c6b7012e 0xe9c2fc875312d6) (w 0x1f9435780590d92 0x1054219843d11ee 0x95c36f828b008e 0x22d407d40478b62))) (q (q (w 0x104a129c6310c6e 0x188c154848b0482 0x7240db869504da 0x10ac217862100ae) (w 0x236451d80470a76 0xb1c0d580130ad2 0x1adc04b88d111b6 0x1b7c14580010682)) (q (w 0x114a009c11104ae 0x164120834b06d2 0x1e7c3f18a3f065a 0x14ec31080f302ca) (w 0x1b3c4608b9b0bf2 0x1abc12789c3033a 0xb1c35681ab0cd2 0x1400e88b91186))))))) (q (q (q (q (w 0xd0435b80970026 0x95c36f828b0002 0x33c3328b9e8027 0x1adc04b82b3032a) (w 0x18443108252808f 0x1adc04b86c705d6 0x1e7411e8bcc819f 0x1d40e887750cbe)) (q (w 0x11c46c8a3b019e 0x26442d882c700ae 0x152c34b88d111b6 0x13b436f828b0cd6) (w 0x95c009800f0856 0x1b040558494819f 0x156c0e886530cba 0xb1c33480471182))) (q (q (w 0x230c400805704b6 0x33c002801d1172 0x1454007853b0856 0xa2c00083410026) (w 0x122009c2570dbe 0x6ea016c601005a 0x236451d85b700ae 0xb1c0d5861f005a)) (q (w 0x1adc04b88d10972 0x95c36f828b0cd6 0x41a080130d22 0xe240bb8412805b) (w 0x6745cd853b0856 0x19a432d86af0c3e 0x7416386ad0356 0x1adc04b802d000a)))) (w 0xd04009869104ae 0x2d8002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(2,139103321989175),(4,14631420108),(7,139103322218702),(9,1139537163790647417),(10,80273342496888),(13,126034243265919892595023877),(14,139103321989303),(20,116561655931021),(22,1139531666232508537),(25,1044931881714384936),(26,127007486189744),(28,16979255381),(29,107598678076773038438522948),(32,9076770979996406718599),(33,123709488275657),(34,139104932773974),(38,136904567431383),(40,609137833884810179799797645457),(41,1031441424602669108),(43,1843241),(45,812120101421584147895967621137),(47,79723788034088),(48,15033172057),(49,110510113611816),(50,79723788017704),(51,110510113595432),(52,110510650499112),(53,1026944424527986788),(58,12544240884268099248157),(59,1207024624592855044),(60,139103322161207),(61,981897982155620454),(63,8322211925),(64,38365811920806453636391324482660539411576364630033),(66,255046177048816334215395442708),(67,1139516820543406132),(68,76473007654280289156612148),(70,40878142403239150797521697701683560568),(71,15369674953),(72,131402243891334),(74,9798992004),(75,1335420),(76,972895731307323525),(78,9298122889581065871412),(79,586846449257846766231025156228),(80,7932924201697455186054),(81,16913465568),(82,8781690634309627207881),(83,1031427681042202664),(84,846825948168123464490605592607),(85,129756265242800),(86,8449478085502699847732),(87,139102986444973),(90,1842018981268070406),(91,574474001996506921287833665669),(94,5760818392849094546946796638666783),(96,76170886951889318751567911),(97,309521886043736398337828888605),(98,7121267466852214210612),(99,86321663205428),(100,5132019150151991193821476650500217),(101,117107988783156),(102,86321663090740),(104,614076597093113522025726410806),(105,117107988668468),(106,702643465285042229),(108,70125999540869394259697826),(109,9150598493086072537208),(111,1787965338030366724),(112,9187442435589269807188),(113,8560329705974398378119),(116,136904767750198),(118,16711688264),(119,1139534415213011132),(121,13134568225872584286281),(122,609136020532996767301737037958),(125,102266460979240),(126,117659959279639),(127,1491011),(128,74357424376948135702872105),(129,3800484190580992712726),(130,1139531664957227170),(131,1135023664799686749),(137,968361341596360756),(138,7748474770410060284051),(139,16643792961),(140,1139534415481471191),(141,990910679572586548),(143,74357387384380797488382004),(146,16711868469),(147,16711876648),(148,8302003224200056979520),(149,76473081499815476530323649),(152,7822239228153448603702),(153,963886880704634934),(162,5132058767860173273211210206429346),(165,74355948493302104738513046),(166,20771378191899166632367094494142898196),(167,16711868456),(168,40877614981350712287078843122203680841),(169,1013430876867567812),(170,15053020597939398524959),(172,8523409194579947683904),(174,116556286443604),(181,127555160875089),(182,1139534415145738326),(183,1031448023484866600),(184,1117010369560412188),(185,16712015912),(186,1008927826794635420),(188,16980295766),(189,15638011944),(191,1139547610292060360),(192,16712122408),(193,107598235323386772274356229),(194,107599010100150317097590829),(195,1044958820420599941),(196,9076811516241478590662),(197,1062976519612530855),(198,95118829191208),(199,95118829854760),(200,125905692565544),(201,90718635196456),(202,125905154768936),(203,125905155432488),(204,136353804124257),(205,1044941227563221032),(207,1044931881580167208),(208,1026915284114505769),(209,103064763441275221303656456),(210,1026915284114505781),(212,127243796441494256620445766),(214,1139548158973976733),(217,76472860093845647872565441),(218,127008962355252),(219,100617059360808),(220,96218475716648),(222,100616522227752),(223,127005875298344),(224,127004801294376),(225,106115624304680),(226,1139547059529613432),(227,8302007727800557142149),(228,12886392953),(229,138552693170263),(230,1035923583015108649),(231,90169886793780),(232,626473224678568031429828616221),(233,85771907293237),(234,11879686184),(235,76472712483857113344655505),(236,128108607766600),(237,116558702747783),(238,7121289989249203282078),(239,250093207781356225952919879697),(240,1121531562515169320),(241,128104313167912),(242,626462647500388965716274348072),(243,3992317972235942923474882492781687933116162086),(244,16644751446),(245,1031424929914322984),(246,792724804889280552),(247,1044931881714614312),(248,905329639114735656),(249,544758907139085328025107210293),(250,6494033127949890265128),(251,968378385771323432),(252,1040432131048800296),(254,16980582614),(256,1117002668415320073),(257,16643792983),(259,136352864346197),(260,8707732500884695056524),(261,135802303840308),(262,102266259734690),(264,9298118361792853803060),(265,3449191),(266,626472621249171345934132936824),(267,37480722203628425615786021),(268,1044961021926613044),(270,4990047223805036627592787354992680),(273,99135754586078869688205317),(275,1135037413527748797),(276,130302598029444),(279,27808540860936797097721864),(280,109963444428887),(281,1117016415599001628),(282,38552297649236088332736271831444766852),(283,186922815889437),(285,123151745474625),(292,574473699875714457777005248644),(293,106114751782952),(294,11879702568),(296,139101174374452),(297,5030626912499423992621875676528802),(298,106114751537192),(299,1835129),(300,1139538263033618577),(301,12953460776),(302,136904835899432),(303,74356059200793091890380840),(304,8523368657785120546951),(305,8302003219252859297939),(307,4706083592785844875715963922743428),(308,9334921800490532847778),(309,127008962699471),(310,12282388532),(311,12550823988),(312,12013690932),(313,17979801889247713653753705176914877562318742765005438741676098),(315,905329640255578152),(316,136903694819368),(317,623986766683903410619867693206),(318,1108012517094187048),(319,71335109796399013651095592),(321,103914923008052),(322,103366039732276),(323,103366039601204),(324,97867541938228),(325,1139534415010627648),(326,103365100077108),(331,30830781623002576042762246),(333,3468402264857574285334),(337,1139516821281816738),(338,9150598491986426708088),(339,104465886920854),(343,95118292983860),(344,136347294294101),(345,15638241320),(347,15638257704),(352,136353669718105),(362,139104865665144),(365,968380035039117471),(367,972894631259168916),(370,106115557187636),(371,9187347844052699832470),(372,842263300809064500),(374,968374535534575763),(375,106115557072948),(376,106115556941876),(378,999917878962077875),(381,139100905906228),(382,139103456428220),(383,1842008532686258180),(384,864795044049289269),(385,7121267466852080189492),(386,1139531664957300788),(388,1013428127886409812),(393,869299742987010207),(396,108203214782563847118823494),(397,860288145685758111),(409,118209782268051),(410,1044961014946766885),(416,14362288214),(420,626466576952128180762808254664),(424,1135037413527888044),(428,1031444175731146949),(430,1044947826982265005),(431,100066162040855),(432,954875284611965060),(438,59489605733910268203474826212166672452),(441,131407076245695),(443,31435871780660690543042582),(444,869299743725289634),(454,107598235323386772274618404),(455,138555109933176),(456,1035941177416278150),(457,609136625549164755797656281223),(481,15053020595190753755202),(485,136904567349449),(490,3449189),(493,136354877857879),(495,136352864346199),(496,138555311251642),(497,1062185198098547110719674097681),(500,138552828133500),(504,138555176222816),(505,1035927981531652233),(511,1139533865390080096),(512,126941269766614630185615374),(514,105015575683230),(520,2150158273491347520844867620093956),(525,386578382959305066761281567924922548912145),(527,126035128835749417312296977),(535,1013430876934693071),(546,102762974748767778006278212),(547,1860043276791914527),(556,123153624596567),(559,12544200349672429617172),(561,968374536339898420),(567,123159664631894),(575,1139547607807819828),(577,1139540462392582301),(579,3383639),(590,3547423),(593,963886874261790761),(595,990910679572848773),(598,68009198616259200864133174),(607,116561655111769),(608,1035942826683719814),(615,1117010369560707136),(626,126035128804232467466305562),(632,1026944423051427868),(638,136351656640565),(653,9076798002144061153427),(657,74960337616120477553459252),(664,1026935627428962436),(673,1071984270166769830),(675,8412688192242478899252),(678,255046176716743414041964478484),(683,117659958689845),(692,15436906723),(698,108505593847455487841943602),(703,138555177050236),(711,138555176222785),(712,136347764326487),(713,287229897655069168270275936264),(714,138555311210682),(716,131407076245678),(717,136902620020800),(719,138553499058240),(721,69219305198682468769243342),(729,129757876101284),(732,103366039478324),(735,1139534415682797773),(737,103366375022644),(739,1107989974219931700),(742,1139548159443443764),(744,122609909473438),(748,103366375276596),(757,9335169515514951745656),(760,1139511321575858228),(765,107599010100150317097787465),(767,100616321007668),(774,103363288014900),(775,97868145918004),(776,1139514621251829812),(777,1135037413527748780),(780,33551491928950896100589612),(785,1107986125392363572),(786,131407076188334),(788,869298643609600052),(791,1031422181135917108),(798,1022571721747150195846537592854),(799,1013431976714739913),(803,8043748802220925706402),(805,292188911514715843286486212628),(808,103366958002694580072947734),(817,117660697174102),(818,124807187562548),(820,139101174472756),(826,8458230301613315836432163663282228),(828,1139516820878950452),(830,1139516820879081524),(835,103366375145524),(836,139101979516980),(837,968380035038961716),(854,1139548159443738676),(858,968391031362986036),(865,139104060407987),(884,138552827191382),(885,139102919041076),(886,139102516387892),(887,76473819180403598176731188),(889,1823994134176776196),(890,9924825742699498405954),(892,14499618272979467206722),(893,103364630306868),(894,3481959),(895,74356280534697629862477956),(897,138553900974177),(898,67706967008217210703740956),(901,1139534415213011077),(904,16712007863),(906,136904298897591),(907,13208332683068834390054),(908,2474746158743703565119202219507734),(909,3416349),(910,9335174025162362724404),(911,3547421),(913,74659729681894429093560372),(914,1540287703248609311),(919,139098758209588),(920,117110606028852),(922,130568047225458517709733902),(923,74961702855364405498650744),(924,2040039),(925,1819512527466643500),(926,3416373),(927,3547445),(929,389300641935232441916208542080267184160785),(932,70126147164364328548991125),(938,3449161),(939,1013430876867518665),(940,4422080338314117699579800034803847),(941,126035018231867610875183154),(943,14610298737421724516418),(944,74960817064825511073480744),(957,1108016912255041711),(973,389300641935207681905832873525591345864708),(974,3481957),(977,1117012568181407864),(990,1062977070509400240),(1000,2231322579063310946033274303594518),(1007,990910679573217413),(1048,139104932864213),(1054,1139534415213011092),(1056,139101979811997),(1064,16711868629),(1071,123314344747336099095494722),(1077,136354475253880),(1080,1139534415213011140),(1122,136354475212865),(1139,9187523506980572004552),(1147,981897982156210240),(1149,999917878961823879),(1154,3137817),(1155,999917878961578119),(1200,9150553435095270719608),(1205,3416421),(1207,3416445),(1212,1544783052176261128),(1215,3383679),(1221,139104798736604),(1227,1116958684728524830),(1228,15237560108917197619262),(1230,1116978477548609557),(1234,3416405),(1242,16711983287),(1250,139104060145843),(1252,262470492037476332793191841836),(1254,972887478728573000),(1255,2150128559605231334346751075393563),(1256,16711876791),(1257,138555109081185),(1260,990910129817288852),(1262,7933005284632488460420),(1270,139101979771037),(1273,99135754527527676485877801),(1274,9224480048822248685746),(1276,3514709),(1279,3383655),(1280,108312969494662),(1282,9335052421375286984858),(1295,106115489980583),(1297,12886392885),(1313,3547417),(1317,9298230997419579277484),(1319,1783483730447679532),(1320,9076816018191838306482),(1322,8412616117598292582454),(1331,9076667379610442629270),(1338,3481929),(1339,1107994922022486151),(1344,138551351017569),(1347,3449113),(1350,116561118240852),(1352,138550679707702),(1353,138552692973652),(1354,16913006713),(1355,1013431976714756297),(1356,9224480046622218576019),(1357,8523260544995784310824),(1362,9076811516241478590614),(1369,869298094457880751),(1370,16711950537),(1372,74961702720203633743077461),(1376,614085362838499057492575682680),(1380,7969961829224622252167),(1383,819740899793092629),(1384,16644571233),(1387,954848893044170884),(1388,16712122597),(1389,16711950551),(1392,8560302678878136598664),(1393,262470492037476332790507159556),(1402,76473265962750964663812252),(1403,68916741670855888258367620),(1406,972895730301067411),(1409,136353669652553),(1413,609133602681357536392912289938),(1422,138550679904310),(1425,20771581045701230103588048549137530900),(1429,136352327770232),(1433,108203214782563847118823462),(1437,138553766740065),(1440,123158188236864),(1441,4503229787095005882048728666259588),(1444,15033958525),(1451,136352864411737),(1452,1067478469435760772),(1456,586853704731496090487578239174),(1472,9076770979996407218326),(1480,1008892084881104917),(1481,123157517148214),(1482,9076798002144061571207),(1484,16712007895),(1485,981897982156128310),(1487,1139538264443338916),(1489,16711983320),(1501,591805464962424588981524570308),(1510,107598678058758090038738980),(1511,255046176938117856474140295190),(1524,107603142224867673034735652),(1527,2535588429145077358542669314424840),(1532,9150337241971252297848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xafc15b8a9b0a85 0xadc31c404780ae 0xb1c023805704a2 0x3c215861d0712) (w 0x41a08013005a 0x9fa009c2570dbe 0x56454b402d80ae 0x1b7c47b8607005a)) (q (w 0xd0426587570232 0x95c00984370002 0x6cc09580c8805b 0x1adc04b8757005a) (w 0x4c00083410996 0x3640e4402d84ae 0x1adc04b82cd02f6 0x41a08013001e))) (q (q (w 0x292023c02d04ae 0x11a024c53b0c3a 0xb400780490192 0x25c12b80130996) (w 0x3e00083410d6e 0x59c04a80410135 0x91418082390a8e 0x4dc35882530b32)) (q (w 0xfbc4c586c90a7a 0xd245ac85310b7e 0x1a5c077842f06b2 0x20f422686b7012e) (w 0x21c438580430a1e 0xd0400784c50232 0x4a2009c2570002 0x3c00985870dbe)))) (q (q (q (w 0x4e12b80010682 0x3c07782c70cd1 0x95c00083410026 0x6437a8076801f) (w 0x4e096812f021e 0x232a00cc00f1529 0x35416f402d8576 0x3c58e404784ea)) (q (w 0x6340624049857e 0x97c1968ab306f2 0x27434a82cd04b6 0xb1c0078049012e) (w 0x6341bc400f8032 0x96c12f832d0bb2 0x3e36b800e8033 0x16141b08023033d))) (q (q (w 0x87c112819e8047 0x1de0c685d88093 0x25e0de80f908c5 0x25203bc2fb00ed) (w 0x1e0088007001a 0x3612a8069033d 0x1d24106826f0511 0x159c0da819504fa)) (q (w 0x2942008c2b7000e 0x7ec0e640a584de 0x33e28380088193 0xa9c04a84890fbd) (w 0xa8a06ac44d0666 0xa42c240ef836e 0xa630281910412 0x52a088c25d0d3d))))) (q (q (q (q (w 0x40208cc0070636 0x2e34687390016 0xb2080c1f308e9 0x3bc3664129936a) (w 0x248a095c65f054e 0x2aca09bc95509ee 0x514464414b8496 0x6b4329865f056a)) (q (w 0x238417b84ed0906 0xb6a0a2c0070586 0x1c18b80f70256 0x9c045809a8257) (w 0x66c0f687a30c56 0x1b0c50280650c0e 0xaa406a811d002a 0x6dc0b481f70666))) (q (q (w 0x232434a812b06f2 0x41412d8205056a 0x13b41628145015e 0x113409282c311c2) (w 0xad40684015800e 0x1c05782f704b6 0x13e440c84ed058a 0x23844a08015124e)) (q (w 0x25044e982c3024a 0x744644015824a 0x14ec2d1401d800a 0x74c5a140278a6e) (w 0x11343ef84750202 0x249c262842f000e 0x257c276881909fe 0xb0c4708015003a)))) (q (q (q (w 0xb0c470801502c6 0xe6418c408b872e 0xc0238a7681a3 0x54a023c0f51702) (w 0x1c3c4b58571067e 0x1a5402340d58aca 0x19c406a8108808f 0x42c01b82fe81ab)) (q (w 0x27fc0a381490b1a 0x1e843cb86d3093a 0x185c30c83c3030a 0x100201bc5650cfe) (w 0xe6418789c90106 0x6142b886d5073a 0x1bf4109896b0fb2 0x35401b8b330f4a))) (q (q (w 0x69c0db820d05a2 0xfd40f685f90c16 0xd6c0e38025003e 0x3744b08017094e) (w 0x16b415a88c9008e 0x255c4a9867f0aca 0x1aa412d86711206 0x252c21983d90a4a)) (q (w 0x13cc05c80db02de 0x1fcc045853d1072 0x249c26281650402 0x744af881909fe) (w 0x5427682c311c2 0x54a01bc007072e 0xdc15b863b07da 0x13b440c84ff124e)))))) (q (q (q (q (q (w 0x238412d801d12be 0x22c06d84330586 0xb0c4708163002a 0x2ae44934037802a) (w 0x20e00e895f0086 0x20c48c82c5006d 0x2b6c00a82c311c2 0x3bc1964015802a)) (q (w 0x3dc18b8037854e 0x1c01b4083800e 0x182402885ea806f 0x96c01b8379015e) (w 0x146003844d0d2a 0xbc4ec81d70bd5 0xa8c0db81ed0056 0x1444b0806504b6))) (q (q (w 0xa7c0fa402b800e 0x194015832d06f2 0x1c12d805112c2 0x18dc21a8af48057) (w 0x2bc30481750b32 0x1c1bc8315064e 0x5f4042894a805f 0x19401981ed0566)) (q (w 0xdc1518961036e 0x250448c802f065a 0x5a4015892712a6 0xae003825b0106) (w 0x9640db837904d1 0x5ec21d80690336 0x5a4015800704b6 0x23244e9825b0106)))) (q (q (q (w 0x206405c8941056a 0x20c27e402b802a 0x17c050402f84b6 0x6fc0fc81ef02d2) (w 0xbc27e82b704b6 0xae4a089d30056 0x258404a81bd0559 0x271411582ed031e)) (q (w 0x182409c813b026a 0x1a541968379015e 0x96c17b82b51192 0x2b441c780070056) (w 0x832015c2c51282 0x1c189402f800e 0x1460038628806f 0x191a032c0070c21))) (q (q (w 0x1c3774083800e 0x286003831a8117 0x362057c0070209 0x1c18140d5800e) (w 0x2b600380ac81b3 0x8d2077c0070dfd 0x1c13d40f5800e 0x22600380888203)) (q (w 0x47a082c00713b9 0x1c046411d800e 0x3ee00380fa811b 0x79208fc00704a5) (w 0x1c00c4125800e 0x4ae003825e8033 0x67a003c0070439 0x26615981970132))))) (q (q (q (q (w 0x4d615b81bf030d 0x4ee1b784190e69 0x27fc3cd86d10b11 0x1f3c3e28307093a) (w 0x89c35f820f065a 0xf1405585f906a2 0x19fc2b285ad0ac2 0x252c4a984c10722)) (q (w 0xda400b8099026a 0x6245ca8ac101ba 0x24644818957154a 0x1fcc0b188190d2a) (w 0x257c354825b02ca 0x11340af8839003a 0x4ec3794017898a 0x42c038873b139e))) (q (q (w 0x1b4c185830f0286 0x6c040812d025e 0x1c3c5218a870e36 0xf540f3401b85c2) (w 0x1afc3e287cb13fe 0xfd40f685f9034e 0x71c1ad8025003e 0x15942d68961094e)) (q (w 0x544a980470cfe 0x206417089190ce2 0x9601584c50d52 0x7e4130813500d9) (w 0x6c0844099898a 0x264023802501ba 0x156401383d91296 0x5c292873701b6)))) (q (q (q (w 0x240c4ab8015098a 0xb8405c89190ce2 0x1fcc100801d12be 0x58c40c825b02ca) (w 0xad4464815f1072 0x1afa00bc02b11c2 0x25bc140845f066a 0x1c3c327873d134a)) (q (w 0x6e33881090b26 0xa430282210045 0xacc00d80dd0202 0x6e0b1825b02de) (w 0xe9c321856f0501 0x1d7c30d84190daa 0x1c403980df149e 0x43409f814100de))) (q (q (w 0x4b409780bd0d7e 0x25fc53a87cd0212 0x27e4521873f0e3e 0xd0c3bc876f0eea) (w 0x2c0c00d894b00ea 0x57c41c8017124e 0x240c4ab80150d52 0xb8405c89190ce2)) (q (w 0x1fcc100801d12be 0x23240b1881902ca 0x5601588e1056a 0x19c0cf8a0115c1) (w 0x40200bc17b012a 0x5c13180f106ba 0x5ec0b184fd04ee 0x7412d80150996))))))) (q (q (q (q (q (q (w 0xb0c162802b11c2 0x6e1c180b6802b 0x2302011c1a308bd 0x324156402593a2) (w 0x1a3456c402794ce 0x560a780148053 0xae0f783f3033d 0x66400ac2c50029)) (q (w 0x1be1008108808f 0x1c600a85911269 0x24d409e8203132d 0x111c3864073802a) (w 0x59440c80b900de 0x20e4073895302c6 0x250400a893500e6 0x2664708919008e))) (q (q (w 0x84036803d0725 0x6fc0fc816503de 0xadc15a88c90d26 0x11c4a0825b0132) (w 0x30a010c2c511c2 0x241436a403d8886 0xcb402583070212 0xd3430982270092)) (q (w 0x249c04784d11776 0x39c3548533007a 0x24d41ed801d12be 0x18543de85f9002a) (w 0x8421b817b0c72 0x58c40c80b904b6 0x20e4023894111c2 0x692024c2c500e6)))) (q (q (q (w 0x4d404781ef044a 0xf44648927037e 0x744af86a9056a 0x1ef42fc8015126a) (w 0xe5c02481d904b6 0x238402389410042 0x11c4a088e10466 0x165454c4021858a)) (q (w 0x5c1508599079e 0x13f413b832d03de 0x89c0fd81ff044a 0x2eec2b4834d0c26) (w 0x249c04784a1003a 0x96c31c87bd0952 0x23840238941086e 0x24d401083df02f6))) (q (q (w 0x6fc0f7403d802a 0x184c11282b51192 0xa9431f85490792 0x96c3de803d006a) (w 0x249c047807302f6 0x24d401083df0952 0x11c4a0801d002a 0x1c2010c2c511c2)) (q (w 0x1392010c0210db6 0x1ba201ac52d021e 0xf60108015008a 0x24da023c4d704f1) (w 0x18c04a4045808a 0x1a3c088404980ce 0x1c612e86a480cf 0x22ea039c7151179))))) (q (q (q (q (w 0xad4039408f81c2 0x5448e803d1256 0x542ab403d8042 0x1640b5802280e7) (w 0x16b4170814d09fe 0x24b440687eb0686 0x1cc4da816302ca 0x96c1cb84bb09b2)) (q (w 0x24bc46a80ed024e 0x116c00a80450e72 0x840b9803d017e 0x8400a80450db6) (w 0x235425180ec80e7 0xf422d80150042 0x5402286db00e6 0x7f4465403d8042))) (q (q (w 0x540b98711056a 0xad45c940738042 0x26601081730e22 0x1ca055c0ed1691) (w 0xad445d40738132 0x49c02384d301c2 0x11e0398021002a 0xd7c29984ad0535)) (q (w 0x136403f815f1046 0xe5c00a845b024e 0xf401082b501da 0x5601081730e22) (w 0x288a01ecb4100fd 0x5cc3888047002a 0x22ea00ac2c50042 0x22fc03f83f11062)))) (q (q (q (w 0x11e21a80088043 0xe601c828b07fd 0x1ce49b816d11a9 0x25200ac00f0029) (w 0x9d4533409981c6 0x33a05bc69501e2 0x1cc49540b98a2e 0x96c31c40738002)) (q (w 0x2fe33188d4817b 0x45415581b7063d 0x1a5413a84550666 0x29600a80a48187) (w 0xfc10881cf0129 0x96c10c81ef033e 0x32600a81950566 0x7ac02980cb0129))) (q (q (w 0x33e00a826d012e 0x540ca80150249 0x163c06488e281c3 0xaec07088e08193) (w 0x386007895f0572 0xb244b0811d11c1 0x1a5413680cf00a6 0x2322029c015001e)) (q (w 0xb54007805301c2 0x324029c00f12be 0x7f2064c0530252 0x14e02980c910a2) (w 0x1b6402940c98db6 0x38600788e0819f 0x82c0f6824b00a1 0x545ca890711f6)))))) (q (q (q (q (q (w 0x1124279803481c7 0x9c40658288806b 0x2fe40f74101802a 0xacc12d8219033e) (w 0x238400a81950202 0x252086c00f0192 0x67c0f78219007e 0x65408082b304b6)) (q (w 0x15c4354101802a 0x14e029800f021a 0x134c46b407180e2 0x1c6029810100e2) (w 0x1c2080c4d31745 0x1c606480cf0576 0x1c40678101117d 0x26d4029407180a6))) (q (q (w 0x183404a405380e2 0x1c600a82f10df6 0x67c03880630e91 0xbc412d828d0cca) (w 0x54159819500a6 0x22415d819480e3 0x23844e9801500a6 0x22600788c9022e)) (q (w 0xe5c07680531519 0x1fc1e580448193 0x24a2064c0890192 0x112067c05302fe) (w 0x174c067807f1732 0x22636c80890192 0x32634f868d11cd 0xa12067c07f0089)))) (q (q (q (w 0x541444101802a 0x45600a82ae821b 0xb9208bc015050d 0x54177411d802a) (w 0x4a600a828c824b 0x34a065c0150195 0x5413840d3802a 0x4d600a82ce825f)) (q (w 0x9ba09dc01504d9 0x54141413d802a 0x50600a8668827f 0x17c20a1c0150b99) (w 0x542ff4145802a 0x56600a85c2829b 0x1832028c01500a1 0x543074167802a))) (q (q (w 0x19600a806482d7 0x188a0b6c0150a45 0x543174175802a 0x44e00a811282ef) (w 0x171a0bfc0150ce9 0x5433c4185802a 0x62600a867c830f 0x1a1a0c7c0150bb1)) (q (w 0x543444191802a 0x66600a8546832f 0x1ab20cdc0150b71 0x5435a419d802a) (w 0x69600a86ea8347 0x11fa0d5c0150dd9 0x5404541ad802a 0x6ce00a87048117))))) (q (q (q (q (w 0x1c8a0ddc0150e39 0x5437d41bd802a 0x73600a872e838f 0x1cc206cc01501b1) (w 0x5405641cf802a 0x31600a80c4815b 0xc1204ec0150139 0x540da41d3802a)) (q (w 0x75e00a8462836b 0x1a2a063c015018d 0x5408d41d9802a 0x79600a82f08237) (w 0xba2066c0150199 0x540ca41e7802a 0x21e00a8086832b 0x6320c9c0150325))) (q (q (w 0x54053418d802a 0x1de00a8076814f 0x25a00cc0150031 0x540954097802a) (w 0x4600a80108257 0x250200ac00f1281 0xa6044800f0052 0x3220f5c0890475)) (q (w 0x7ac46b80ed072e 0x25042e980291256 0xa60448053001e 0xbc30180a500f5) (w 0x9ac348827d0b66 0x6544a98567036a 0x296066809480f7 0x5e2064c2650219)))) (q (q (q (w 0x6f408840cd8002 0x446159819500a6 0x2f4015823f03dd 0x7c0bb402b84b6) (w 0x1304036855f05ea 0xac01f8437087a 0x161c0f7819f01b6 0x238403d825b02de)) (q (w 0xae40ca82b3001e 0xfe15d8029009a 0x14c06681cb017d 0x2fe55a811080f7) (w 0x33602984cf0576 0x110c025c04b17dd 0x267421b82b107be 0x249c075819f02e2))) (q (q (w 0x96c038802b126a 0xfa40ca82b3017e 0xaec088c053000a 0xfc03d8587019a) (w 0x133a066c0290572 0x12a0b7c8db0e72 0x1c40cf8171133a 0x19bc029819504b6)) (q (w 0xaec49a84a90886 0x1754076893501d6 0x5bc00283e9072e 0x1603d805302ba) (w 0xacc08881bd0021 0x1415d8053032a 0x1ec02980cd02de 0x1601482b9007e)))))))) (q (q (q (q (q (q (q (w 0x4634684cd03c1 0x22fc026800f1191 0x2fa014c089000a 0xa409988c900ae) (w 0x22400288bf00a6 0xa61f8895e800b 0x71201fcadb12a5 0x1a025c3e9019e)) (q (w 0x19432a804d836e 0x14c49482b3173e 0x1405381950276 0xacc026806480e3) (w 0x29c0ca813b12be 0x1a540078067000a 0x3c025404d800a 0x1360298071009a))) (q (q (w 0x1c4449340678db6 0x1402982b3001e 0x1440db81ee80e3 0x4ac5a0407b84b6) (w 0x19c00280a70d2a 0x44070404d809a 0x29c34a812b009a 0x2352008c067000a)) (q (w 0x654159807b007a 0x1c40338005014e 0x1ec267403d8022 0x65402982b3017e) (w 0x440338005014e 0x3c4624011807a 0x11a01ec01100ae 0xf2023c09b085a)))) (q (q (q (w 0x274a01ec005136a 0x61407c816d0282 0x24d44a080ad0d2a 0xf4002800f11c2) (w 0xf402b8010807b 0x249c435804a807b 0xf423e8053001e 0x144da801100ae)) (q (w 0x19ec34188c8800b 0xf656880148023 0x1d841df84270429 0x2d5c0d1817b020a) (w 0x66c04a404b8942 0x34c04a404d839e 0x64c08640538196 0x454050406781a6))) (q (q (w 0x3dc08982ab012a 0x1c604b86950276 0x1ee0e681450129 0x4a2044c1410385) (w 0x28604a809b8326 0x29e03181b903e1 0x1a5404b812b0099 0x34c04d40ad8276)) (q (w 0x1ec56b409b812a 0x61c03b819b14ce 0x50409d8695012e 0x64c05b8094817f) (w 0x26a05bc097031a 0x7040f8409b839e 0x271408040cb80c6 0x22401b818d0c12))))) (q (q (q (q (w 0x31c05240378282 0x64c2138266814b 0x6940cf80830012 0x12412d817b1082) (w 0xeea024c005039a 0xe1406580a70492 0x5ec12d800300c6 0x73c0254063800a)) (q (w 0x12e4a082c10282 0x232409d8ac90099 0x2d5c226804b0576 0x24d44a084a10582) (w 0xf40518141001e 0x29d42d682728097 0x1c4c4a9896b13fe 0x4242d3870f0e1a))) (q (q (w 0x2d450f86210ca6 0x217c057814305fa 0x240c27684f509de 0xfdc33986b712ae) (w 0x6940a089ed0012 0x136002894b0686 0x4242d682970741 0x1e3c521817f0eaa)) (q (w 0x1342a987950f1a 0x241fb80310716 0x1fcc21081a513da 0x252c1a1814102c2) (w 0x1449a81ab124e 0x2405280a08013 0x80448c852901ca 0x55c0b080491072)))) (q (q (q (w 0x73405f80111192 0x3c49a89410356 0xf402580a30282 0x141c21687588013) (w 0x11a024c0b90a2e 0x1b3c12086af0452 0x17c02480af033a 0x2b404d84050006)) (q (w 0xdc044825b0282 0x126059806e808f 0x18ec0c98091013d 0x10ec006863900c6) (w 0x3612d817b00d2 0x43c085841d15c5 0x154c027805507fa 0x1e340848149028e))) (q (q (w 0x1de44d28a43093a 0x394006891900ea 0x2fc27c899d1192 0x5a42948047124e) (w 0x22401b83071072 0x255c48180091032 0x3c49a89411296 0x1402580a3007a)) (q (w 0x61c09c81d28013 0x73c236808c806f 0x62a023c6950276 0x76c57a8027086a) (w 0x1a540e98169008e 0x89410d818703b2 0x50409d819b0342 0xdc00281d70312)))))) (q (q (q (q (q (w 0x232409d819b12c2 0x28c0a080090576 0x2601e800f126a 0x5f40804027829e) (w 0xf60e880850cbe 0x9c023c46f0089 0x214400440278012 0x1b840d6859e8097)) (q (w 0xdc549404d8012 0x1459d404f9176 0x199c1f0849e80ab 0x3e42a681ff0882) (w 0x5f40d080b300bf 0x63c0c8809501de 0x154548813b02b2 0x12fc34687390ad2))) (q (q (w 0x3b40f281c7072e 0x85a034c005009e 0x1114079838d09ea 0x1d4c4d2896b02fe) (w 0x16c1fb85650ce6 0x2e6c07f88c114aa 0x5840cb80370fc6 0x13c03486b7034a)) (q (w 0x3b41cb84bf0b6a 0x77a027c00503ca 0x63c3f8813702fa 0x248c4618161006e) (w 0x79415d804f128a 0x13e00280ed0e72 0x16e0c3815901ad 0x22ec0058a930282)))) (q (q (q (w 0x24025804d009e 0x5d2034c0270576 0x290c062810901ba 0x1d4042877902fa) (w 0x2a4436c881b0176 0x12fc004868d00aa 0x9c15d805d072e 0x3b4025804f020e)) (q (w 0x1a40138009009a 0x504005805a80ab 0x2304098803c8017 0x5040058acf1002) (w 0x13c076806900aa 0xaec004804b009a 0x1c0a01ec005004e 0xaec01e88c30016))) (q (q (w 0x1ce4025804d009e 0x9a01ec0270012 0x12e01e88d70592 0x3bc0be805f0341) (w 0x5640c780b3014a 0x22fc0d9813b006e 0x48c0f281c70576 0x18449c868d0ad2)) (q (w 0x9c07687391276 0x240258851123e 0x108a01bc005007a 0x60c2fd80df0eda) (w 0x29d43ce810906da 0x1dbc3ba8a4313fe 0x24c03a80230ef2 0x20bc1f8816909fe))))) (q (q (q (q (w 0xaec45f81d90016 0xd0c01b880f1722 0x3b4428805d123e 0x15942d7867f0096) (w 0x24e403088f11276 0x9c0048739007a 0x260048047000a 0x2e0db831d054d)) (q (w 0x7f2011c2030011 0x8c540800908fa 0x447140278db2 0xf604e895e806f) (w 0x11e0dd846d010d 0x5cc025c0c10fa1 0x15942d68bcf04b6 0x25344aa802d06e2))) (q (q (w 0x12ac39c847d03fa 0x149c00280eb051e 0x9c01180ed0012 0x16b40258bce809b) (w 0x12e00283710aca 0x232a026c6d90099 0x5cc32c868f008e 0x61a023c181024e)) (q (w 0x9446081d308da 0x25e2012c005129a 0x64407387250166 0x54418b83271076) (w 0x2554016813b0d1e 0x149c23e802503fa 0x11c02e84ab0e72 0x11f4067808f01da)))) (q (q (q (w 0x9c01180ed072e 0x8e36c804d0012 0x9601184590011 0x8c00a40279692) (w 0x18f40608716802b 0x142d6837113fe 0x18ec1a88478805b 0x2cc20a833f02d6)) (q (w 0x1d4408483a50746 0x1fb402c802d0e1a 0x12c299882f02b6 0x96c0b986570cb2) (w 0x18407582bb0302 0x241b880250d6e 0x24e439c893b0b5a 0x9c00a80ed0046))) (q (q (w 0xc5c154402d800a 0x1c9438b882f034e 0x8c49c848713fe 0x11e002813b0012) (w 0x37407382e7105d 0x2fa431b404d8276 0x534127877b02fa 0x13408480b301b2)) (q (w 0x1d443cb89f3082a 0x60402e80470e1a 0xb445f813b0d1e 0x24ec2b283710b5a) (w 0x9c00a873901da 0x9433680610012 0x5600280231272 0x1ce449d81030155))))))) (q (q (q (q (q (q (w 0x24e407582571282 0x8c00a891f00fe 0x40a012c0050012 0x24ec01380ed009a) (w 0x22fc00789410e72 0x247c49c8009004a 0x260028023002a 0x24496800f00d5)) (q (w 0x8dc2784015800a 0x2364328877d134a 0x248415c80eb0886 0x1c4425084d31182) (w 0x2ad40b981271222 0x252c39c894500ae 0x140048015001e 0x10dc0bd80bc802b))) (q (q (w 0x9609281dc8047 0x1422681991615 0x22c0df89f4804f 0x25422a80f10666) (w 0x1a5404b80770336 0x79a016c0050276 0x5c04a80fb0326 0x3c40614047814a)) (q (w 0x262023c0a5008e 0xe0c07a8afd0cc2 0x10dc26585c90036 0x132c04b80468037) (w 0x6a404040478012 0xda41c1852512a6 0x184c5b08a9707b2 0x1ef430a87f306a2)))) (q (q (q (w 0x5ec011800d004a 0x3fc34186b704b6 0x10dc2658957051e 0x249c0b1881909fe) (w 0x57c41c830d0086 0x2662006c0050012 0x252026c6150a4a 0x25c05289610186)) (q (w 0x8c0a58598809f 0x1a540bd80d50256 0x1ea00dc0090036 0xa44648023812e) (w 0x72202ac2cb0572 0x15447088e30046 0x1b6c02b81630a96 0x240b180e10012))) (q (q (w 0x2d641b986368047 0x13140a9842f0a62 0x15600280090086 0xadc0e080410065) (w 0x3445e640338d22 0x290c4b5821300de 0x1063ee87d50fae 0x1af417f810b0259)) (q (w 0x2f342b98155068a 0x19b438d896b083e 0xf8c4e4405b8aca 0x1c7c20d86bd05c6) (w 0xe6c5e687a10f3e 0x6bc037866d0732 0x1c3c3d28b330632 0x10436a852f00b6))))) (q (q (q (q (w 0x1854121832105a2 0xfdc071863702fa 0xa9439b83510aba 0x255c2c3805509da) (w 0x4401188191206 0x9441c830d01ca 0x744af866d0d52 0x96c19681650fe6)) (q (w 0xc446482b911c2 0x26c0018af70166 0x10c22684c500ae 0xfa001c0050012) (w 0x96c04d80030066 0x15c46482b911c2 0x1d0a001c009098a 0x1343cb40318bfa))) (q (q (w 0x2d6401d8561023e 0x54c08d833f0a62 0x19b435484ed0d76 0x161c0048043098a) (w 0x157408f4033800a 0x1afc05985f908ea 0x1438d896f0836 0xa6402980c88083)) (q (w 0x91c0d381b903c6 0x1d04390814900fa 0x1b4430b8a4b0082 0xc3400480570c2a) (w 0x142c3822d0d52 0x25409f80e28083 0x2c2c32c806715ee 0x1360028199089a)))) (q (q (q (w 0x12744b580310075 0x10436a87dd0faa 0x19b4354830d0066 0x2402184c5089a) (w 0x18ec15b803e8063 0xf6419f8b590062 0x36c2ac81530236 0xc9c02685250e6e)) (q (w 0xc16e8051023a 0x10c0b289cd0fe6 0x20644818957098a 0x20e407280110046) (w 0x96c012801d12be 0xae4470800900ae 0x1ba001c0051192 0x1d43bc8a4302ca))) (q (q (w 0x13fc0068919040e 0x257c0018309133a 0xae407288e1003a 0x206400480571192) (w 0x7b2001c8390046 0x25840c9810d003e 0x19412681b702ea 0x1a5409d8029005a)) (q (w 0x152c02b8b2b001b 0x1a5400c80118012 0x15c00a800f0006 0x1b6c00640038012) (w 0x3c47082b91192 0x15c2a5800302be 0x4a001c1e90012 0xe342fd80590d7a)))))) (q (q (q (q (q (w 0x1e74084836d01e6 0x290c38f89ff14ea 0x117c3bc876f0eea 0x20b407e80bb09fe) (w 0x23540b1815f101a 0x22f448e82b90686 0x19fc2b284a109a6 0x24c4022890d0e22)) (q (w 0x5cc497812711da 0xc39c8adb156a 0xe0048057002a 0x4a44a981bf000d) (w 0x29448c81930b5a 0x1c404b8047009e 0xae4464813b0d2a 0x2402b816311c2))) (q (q (w 0x4fc05840078b52 0x8141218121065a 0xe0c31284910056 0x184c5b08a970792) (w 0x1ef4097845506a2 0x132c21b8063002e 0x96c0128a4b0086 0x36002800900ae)) (q (w 0x15640a98b590c75 0x15c01382a500ce 0xd0c1174013800a 0x249c581899d09fe) (w 0x1314009401f9032 0x59409e8201003e 0x1a4430e861f005e 0x3448c85ad007e)))) (q (q (q (w 0x96c4af80251496 0xae407288e1003a 0x16a400480571192 0x1e00280071072) (w 0x5940cf816700d9 0x96c05b812b0036 0x1c34a80970022 0x1e2d4800900ae)) (q (w 0x2464265851b002d 0x4644a981d50b5a 0x3dc156800b037e 0x232409d8695012e) (w 0x14f40af88e10572 0x15c00a800f000e 0x2456d80030012 0x24bc2d6890c800f))) (q (q (w 0x1c0f48739156a 0xe00480150006 0x152c039803d006d 0x4014400788fa) (w 0x3c36d80090a96 0x174431f40018006 0x5ec31d83510c26 0x2e0028009086e)) (q (w 0x9dc00581250135 0x3612d800902be 0x152c01080790afd 0x460b9871108fa) (w 0x3a445d81031171 0x96c02540138e22 0x20ca00bc15d11a6 0x1c5a00dc82b0206))))) (q (q (q (q (w 0x40c14a82930aea 0x2a00ec4430aca 0x240af825b004a 0x17ec208875a8017) (w 0xa440d880350446 0xddc3be87510f2e 0xdc40548447179e 0x1a0423e85650b5a)) (q (w 0x255c00a866d0d52 0x14cc48c83df01d6 0x12408b401f8006 0xbc3ee813d1486) (w 0x185430f86d500a2 0x254c15b8a4b02ca 0xf7c299830d003e 0x2c40c8839004a))) (q (q (w 0x3ac0b1815f04b6 0x1aa400788c911c2 0x1a0423e80070d6e 0x407f800900ae) (w 0x4ca005c0050006 0x2674591401f857e 0x7c49388390952 0x57c336817106be)) (q (w 0xe426783e902c6 0x11f400a854b0016 0x400480030d02 0xd420f86f88017) (w 0x16b405483770efa 0x39c3f989530aca 0x59434989190a66 0x8c43a388191072)))) (q (q (q (w 0x58c0af8019001a 0x255c48188e1026a 0x5400386b7001e 0x2402b800308fa) (w 0x1e005828f0002 0x12a44ce84ff0c95 0x5c400789271072 0xfa40b1815f0cda)) (q (w 0x152c0038039099e 0xc340847d002a 0x234a003c0010012 0x11f40b788b3003a) (w 0x185438c80168017 0x6c5258533061a 0x96c1af80250026 0x1284269800b02be))) (q (w 0x1c4435b86a90cda 0x5cc00881270b36 0x1c39c8697156a 0x5400480570002) (w 0x280030d02 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h63 h64 h80 h92 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2677568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z1983,(R u120 Z2790 120)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,Z1313,Z2192,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4094,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,Z1547,Z2349,Z3372⟩,⟨Z898,Z1798,(R Z2591 u122 122),Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2029,(R u120 Z2842 120)⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1385,Z2223,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z668 u69 69),Z4116,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1605 u127 127),Z2379,Z3462⟩,⟨Z932,Z1840,Z2643,Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z2064,(R u57 Z2921 57)⟩,⟨⟨Z476,Z4057,Z476,Z476⟩,(R u28 Z1405 28),(R u12 Z2242 12),Z3192⟩,⟨⟨Z737,Z4138,Z737,Z737⟩,Z1724,Z2426,Z3574⟩,⟨Z972,Z1870,Z2675,Z3866⟩⟩,⟨⟨⟨Z174,Z4000,Z174,Z174⟩,(R u120 Z1228 120),Z2140,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z516 12),Z4076,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1519,Z2276,(R u64 (R u63 Z3274 63) 64)⟩,⟨(R u80 Z817 80),Z1760,(R Z2482 u128 128),Z3668⟩,⟨Z1012,(R u37 Z1915 37),(R u120 Z2691 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u101 Z1995 101),(R u120 Z2794 120)⟩,⟨⟨Z333,Z4025,Z333,Z333⟩,(R (R Z1338 u92 92) u122 122),Z2203,(R u57 Z3015 57)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4100,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u63 Z1563 63),Z2362,Z3410⟩,⟨Z903,Z1808,Z2615,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3969,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2044,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1389 u92 92),(R u12 Z2227 12),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z692 u16 16),Z4122,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u80 Z1640 80),(R u63 Z2392 63),Z3500⟩,⟨Z943,Z1845,Z2647,Z3789⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,(R u28 (R u12 Z1411 12) 28),Z2252,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z749 u16 16),Z4143,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1732,(R Z2434 u127 127),Z3613⟩,⟨Z983,(R u101 Z1891 101),(R u120 Z2679 120),Z3875⟩⟩,⟨⟨⟨Z186,Z4004,Z186,Z186⟩,(R u57 Z1245 57),Z2152,(R u57 Z2948 57)⟩,⟨⟨(R u12 Z521 12),Z4081,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1532,(R u101 Z2316 101),Z3317⟩,⟨(R u80 (R Z825 u76 76) 80),Z1765,Z2537,Z3683⟩,⟨Z1028,(R u101 Z1934 101),(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1079 21),(R u101 Z2000 101),Z2799⟩,⟨⟨(R Z352 u69 69),Z4029,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1343 28),Z2214,(R u121 Z3039 121)⟩,⟨⟨Z625,Z4106,Z625,Z625⟩,Z1580,Z2368,Z3434⟩,⟨Z922,Z1814,Z2623,Z3761⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R u21 Z1142 21),(R u120 Z2049 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z455,Z4048,Z455,Z455⟩,Z1393,(R u12 Z2232 12),(R u121 Z3138 121)⟩,⟨⟨(R u80 Z698 80),Z4127,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u37 (R u1 Z1672 1) 37),(R u63 Z2399 63),Z3512⟩,⟨Z956,Z1857,Z2655,Z3817⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3992,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1218 120),(R u121 Z2100 121),(R u57 Z2929 57)⟩,⟨⟨Z504,Z4067,Z504,Z504⟩,Z1447,Z2260,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u80 Z755 80),Z4149,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1751,(R u64 Z2449 64),Z3652⟩,⟨Z989,(R u101 Z1896 101),Z2683,Z3880⟩⟩,⟨⟨⟨Z261,Z4011,Z261,Z261⟩,(R u121 Z1271 121),Z2161,(R u57 Z2953 57)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,Z1538,Z2336,Z3323⟩,⟨(R u21 (R u1 Z847 1) 21),Z1773,Z2562,Z3708⟩,⟨Z1038,(R u101 Z1939 101),(R u101 (R u85 Z2736 85) 101),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3958,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1086 21),Z2018,(R u63 Z2824 63)⟩,⟨⟨(R u80 Z397 80),Z4035,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1367,Z2219,(R u64 (R u28 Z3070 28) 64)⟩,⟨⟨Z660,Z4111,Z660,Z660⟩,Z1587,Z2373,Z3451⟩,⟨Z926,Z1820,Z2636,Z3776⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3978,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2055,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u12 Z471 12),Z4053,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u28 (R u12 Z1400 12) 28),Z2237,Z3166⟩,⟨⟨(R u80 Z710 80),Z4133,(R u80 Z710 80),(R u80 Z710 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2412,Z3521⟩,⟨Z968,Z1866,Z2662,Z3835⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3996,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u120 Z1224 120),Z2112,(R u121 Z2938 121)⟩,⟨⟨(R Z508 u76 76),Z4071,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u85 Z1488 85),(R Z2271 u76 76),(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u80 Z807 80),Z4157,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1755,(R u80 Z2470 80),Z3658⟩,⟨(R u28 Z1000 28),Z1905,Z2687,Z3884⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4017,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1288,(R Z2168 u122 122),Z2999⟩,⟨⟨Z558,Z4089,Z558,Z558⟩,Z1543,Z2342,Z3330⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2579,Z3715⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z2753,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u101 Z1985 101),(R u120 Z2791 120)⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,Z1331,Z2193,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4097,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z1550,Z2356,Z3380⟩,⟨Z899,Z1799,(R Z2592 u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R Z2035 u56 56),Z2851⟩,⟨⟨Z429,Z4040,Z429,Z429⟩,Z1386,Z2224,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1606,Z2380,Z3463⟩,⟨Z933,Z1842,Z2644,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z478,Z4058,Z478,Z478⟩,(R u28 (R u12 Z1406 12) 28),(R u12 Z2243 12),Z3193⟩,⟨⟨Z738,Z4139,Z738,Z738⟩,Z1726,(R Z2431 u127 127),Z3577⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),Z2676,Z3868⟩⟩,⟨⟨⟨Z177,Z4001,Z177,Z177⟩,Z1229,Z2141,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z517 12),Z4077,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1520,(R u37 Z2294 37),(R u64 Z3276 64)⟩,⟨(R u80 Z819 80),Z1761,Z2488,Z3670⟩,⟨Z1019,Z1931,(R u120 Z2692 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1996 101),(R u120 Z2795 120)⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,(R Z1339 u122 122),Z2205,(R u121 Z3027 121)⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,(R u63 Z1569 63),Z2365,Z3417⟩,⟨Z908,Z1809,Z2616,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u120 Z2045 120),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1390 u92 92),Z2228,(R u57 Z3111 57)⟩,⟨⟨(R Z693 u16 16),Z4124,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u80 Z1646 80),(R u63 Z2394 63),Z3505⟩,⟨Z945,Z1851,Z2649,Z3791⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z1213,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z495,Z4063,Z495,Z495⟩,(R u28 (R u12 Z1413 12) 28),Z2254,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u80 Z751 80),Z4145,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1735,Z2435,Z3620⟩,⟨Z984,(R u101 Z1892 101),(R u120 Z2680 120),Z3876⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4006,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1254 57),Z2154,(R u57 Z2949 57)⟩,⟨⟨(R u12 Z522 12),Z4082,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1533,Z2325,Z3318⟩,⟨Z830,Z1770,Z2541,Z3688⟩,⟨Z1031,(R u101 Z1936 101),(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),Z2009,Z2804⟩,⟨⟨Z353,Z4031,Z353,Z353⟩,(R u28 Z1344 28),Z2215,(R u121 Z3040 121)⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,Z1582,Z2369,Z3436⟩,⟨Z923,Z1815,Z2624,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1145 21),(R u120 Z2051 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,(R u28 Z1396 28),(R u12 Z2233 12),(R u121 Z3150 121)⟩,⟨⟨(R u80 Z700 80),Z4128,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u37 (R u1 Z1677 1) 37),(R u63 Z2401 63),Z3514⟩,⟨Z957,Z1859,Z2656,Z3823⟩⟩,⟨⟨⟨Z154,Z3993,Z154,Z154⟩,Z1219,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z505,Z4068,Z505,Z505⟩,(R u85 Z1475 85),Z2261,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u80 Z757 80),Z4151,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1752,(R Z2457 u16 16),Z3653⟩,⟨(R u28 Z991 28),(R u101 Z1898 101),(R u120 Z2684 120),Z3881⟩⟩,⟨⟨⟨Z262,Z4012,Z262,Z262⟩,(R u121 Z1274 121),(R Z2164 u122 122),(R u57 Z2954 57)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,Z1539,Z2339,Z3325⟩,⟨(R u21 (R u1 Z849 1) 21),Z1774,Z2563,Z3710⟩,⟨(R Z1039 u92 92),(R u101 Z1941 101),(R u101 (R u85 Z2742 85) 101),Z3915⟩⟩⟩,⟨⟨⟨⟨Z61,Z3959,Z61,Z61⟩,(R u85 Z1103 85),Z2020,(R u63 Z2826 63)⟩,⟨⟨Z402,Z4036,Z402,Z402⟩,Z1379,Z2220,Z3086⟩,⟨⟨Z663,Z4112,Z663,Z663⟩,Z1591,Z2374,Z3452⟩,⟨Z927,Z1823,Z2639,Z3778⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u120 Z2056 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u12 Z472 12),Z4054,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u28 (R u12 Z1402 12) 28),(R u12 Z2238 12),(R u64 Z3172 64)⟩,⟨⟨(R u80 Z712 80),Z4134,(R u80 Z712 80),(R u80 Z712 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2413,Z3524⟩,⟨Z969,Z1867,Z2663,Z3840⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,Z1225,Z2117,(R u121 Z2939 121)⟩,⟨⟨(R Z511 u76 76),Z4072,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1496,(R Z2272 u76 76),(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨(R u80 Z811 80),Z4158,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1756,(R u80 Z2474 80),Z3661⟩,⟨(R u28 Z1006 28),(R u37 Z1908 37),Z2688,Z3885⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1296,(R Z2169 u122 122),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R Z559 u76 76),Z4090,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1544,Z2345,Z3333⟩,⟨(R u85 (R u65 Z875 65) 85),Z1791,Z2580,Z3716⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),Z2770,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u120 Z2792 120)⟩,⟨⟨(R Z323 u5 5),Z4023,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1336 u92 92) u122 122),Z2194,(R u57 Z3013 57)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4098,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1551,Z2358,Z3388⟩,⟨Z901,Z1800,(R Z2593 u122 122),Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3966,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),Z2042,(R Z2858 u127 127)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1387,Z2225,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z678,Z4119,Z678,Z678⟩,Z1634,Z2382,Z3467⟩,⟨Z934,Z1843,Z2645,Z3786⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,(R u28 (R u12 Z1408 12) 28),Z2250,Z3194⟩,⟨⟨(R Z746 u16 16),Z4141,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1728,(R Z2432 u127 127),Z3579⟩,⟨Z980,(R u101 Z1889 101),Z2677,Z3873⟩⟩,⟨⟨⟨Z179,Z4002,Z179,Z179⟩,Z1235,Z2142,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z518 12),Z4079,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1527,Z2299,(R u64 Z3277 64)⟩,⟨(R u80 Z823 80),Z1762,(R u57 Z2490 57),Z3672⟩,⟨Z1022,(R u101 Z1932 101),Z2693,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2796⟩,⟨⟨Z345,Z4027,Z345,Z345⟩,(R (R Z1340 u92 92) u122 122),Z2207,(R u121 Z3028 121)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,(R u63 Z1572 63),Z2366,Z3432⟩,⟨Z920,Z1811,Z2618,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u120 Z2047 120),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u92 92),(R u12 Z2230 12),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z694 u16 16),Z4125,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1654 u92 92) u128 128),Z2395,Z3508⟩,⟨Z946,Z1852,Z2650,Z3792⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3990,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1215 120),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨Z502,Z4065,Z502,Z502⟩,(R u28 (R u12 Z1414 12) 28),Z2255,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u80 Z752 80),Z4146,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1749,(R u64 Z2438 64),Z3632⟩,⟨Z985,(R u101 Z1894 101),Z2681,Z3878⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4007,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1265 121),Z2156,(R u57 Z2951 57)⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,Z1536,Z2329,Z3321⟩,⟨(R u21 (R u1 Z836 1) 21),Z1771,Z2548,Z3691⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R u37 (R u21 Z2719 21) 37),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1082 21),Z2011,Z2806⟩,⟨⟨(R Z374 u16 16),Z4032,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u28 Z1349 28),Z2217,(R u121 Z3041 121)⟩,⟨⟨Z650,Z4108,Z650,Z650⟩,Z1584,Z2371,Z3437⟩,⟨Z924,Z1817,Z2627,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1156 85),(R u120 Z2053 120),(R u120 Z2908 120)⟩,⟨⟨(R u12 Z463 12),Z4051,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u28 (R u12 Z1397 12) 28),Z2234,(R Z3155 u127 127)⟩,⟨⟨(R u80 Z701 80),Z4130,(R u80 Z701 80),(R u80 Z701 80)⟩,(R u37 (R u1 Z1678 1) 37),(R u63 Z2402 63),Z3517⟩,⟨Z962,Z1862,Z2657,Z3830⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3994,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u120 Z1221 120),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨(R Z506 u76 76),Z4069,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1481 85),Z2263,(R u63 Z3237 63)⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,Z1753,(R u80 Z2465 80),Z3654⟩,⟨Z992,(R u101 Z1901 101),(R u120 Z2685 120),Z3882⟩⟩,⟨⟨⟨Z264,Z4013,Z264,Z264⟩,(R u121 Z1277 121),(R Z2166 u122 122),(R u57 Z2955 57)⟩,⟨⟨Z556,Z4087,Z556,Z556⟩,Z1541,Z2340,Z3327⟩,⟨(R u85 (R u65 Z862 65) 85),Z1775,Z2565,Z3712⟩,⟨(R Z1040 u92 92),Z1957,(R u101 (R u85 Z2745 85) 101),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),Z2022,(R u120 Z2838 120)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1381,Z2221,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z665 u69 69),Z4114,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1596,Z2375,Z3454⟩,⟨Z929,Z1829,Z2641,Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u120 Z2057 120),(R u57 Z2916 57)⟩,⟨⟨(R u12 Z474 12),Z4055,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u28 Z1403 28),(R u12 Z2239 12),(R u64 Z3173 64)⟩,⟨⟨Z724,Z4135,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),Z2415,Z3564⟩,⟨Z970,Z1868,Z2667,Z3854⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3998,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1226 120),Z2138,(R u121 Z2940 121)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1500,(R Z2274 u76 76),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u80 Z812 80),Z4159,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1757,(R u80 Z2476 80),Z3663⟩,⟨(R u28 Z1007 28),(R u37 Z1911 37),Z2689,Z3886⟩⟩,⟨⟨⟨Z300,Z4019,Z300,Z300⟩,(R u28 Z1299 28),Z2170,(R u57 Z3002 57)⟩,⟨⟨(R Z560 u76 76),Z4092,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1545,Z2347,Z3339⟩,⟨Z883,Z1796,(R Z2588 u122 122),Z3718⟩,⟨(R u85 Z1061 85),(R u37 Z1962 37),Z2771,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u120 Z2793 120)⟩,⟨⟨Z332,Z4024,Z332,Z332⟩,(R (R Z1337 u92 92) u122 122),Z2195,(R u57 Z3014 57)⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4099,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,Z1553,Z2361,Z3393⟩,⟨Z902,Z1801,Z2594,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u120 Z2043 120),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1388 u92 92),Z2226,Z3105⟩,⟨⟨Z681,Z4121,Z681,Z681⟩,(R u80 Z1635 80),(R u63 Z2388 63),Z3488⟩,⟨Z936,Z1844,Z2646,Z3787⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4060,Z491,Z491⟩,(R u28 (R u12 Z1410 12) 28),Z2251,Z3204⟩,⟨⟨(R Z747 u16 16),Z4142,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1729,(R Z2433 u127 127),Z3582⟩,⟨Z982,(R u101 Z1890 101),(R u120 Z2678 120),Z3874⟩⟩,⟨⟨⟨Z183,Z4003,Z183,Z183⟩,(R u57 Z1239 57),Z2143,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u12 Z519 12),Z4080,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1530,(R u101 Z2304 101),(R u64 Z3283 64)⟩,⟨(R u80 (R Z824 u76 76) 80),Z1763,(R u121 Z2516 121),Z3677⟩,⟨Z1027,(R u101 Z1933 101),Z2697,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u101 Z1998 101),Z2797⟩,⟨⟨Z346,Z4028,Z346,Z346⟩,Z1341,Z2211,(R u121 Z3029 121)⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,(R u63 Z1573 63),Z2367,Z3433⟩,⟨Z921,Z1813,Z2619,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),Z2048,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z449 65),Z4047,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1392 u92 92),Z2231,(R u121 Z3137 121)⟩,⟨⟨(R Z697 u16 16),Z4126,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),(R u63 Z2398 63),Z3509⟩,⟨Z954,Z1855,Z2651,Z3810⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3991,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u120 Z1217 120),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,(R u28 Z1416 28),Z2257,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u80 Z753 80),Z4148,(R u80 Z753 80),(R u80 Z753 80)⟩,Z1750,(R u64 Z2441 64),Z3651⟩,⟨Z988,(R u101 Z1895 101),Z2682,Z3879⟩⟩,⟨⟨⟨Z258,Z4008,Z258,Z258⟩,(R u121 Z1268 121),Z2158,(R u57 Z2952 57)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1537,Z2330,Z3322⟩,⟨(R u21 (R u1 Z842 1) 21),Z1772,Z2554,Z3707⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),(R u37 (R u21 Z2720 21) 37),Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,Z3956,Z35,Z35⟩,(R u21 Z1083 21),Z2016,(R u63 Z2823 63)⟩,⟨⟨(R u80 Z396 80),Z4034,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1358,Z2218,Z3052⟩,⟨⟨Z657,Z4109,Z657,Z657⟩,Z1585,Z2372,Z3439⟩,⟨Z925,Z1818,Z2630,Z3775⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1157 85),(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u12 Z470 12),Z4052,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u28 Z1398 28),(R u12 Z2236 12),Z3158⟩,⟨⟨(R u80 Z709 80),Z4131,(R u80 Z709 80),(R u80 Z709 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2409,Z3519⟩,⟨Z967,Z1865,Z2661,Z3833⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3995,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R Z507 u76 76),Z4070,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u85 Z1482 85),Z2266,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R u80 Z806 80),Z4156,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1754,(R u80 Z2468 80),Z3656⟩,⟨(R u28 Z994 28),(R u101 (R Z1904 u69 69) 101),(R u120 Z2686 120),Z3883⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4014,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),(R Z2167 u122 122),(R u57 Z2956 57)⟩,⟨⟨Z557,Z4088,Z557,Z557⟩,Z1542,Z2341,Z3328⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2567,Z3713⟩,⟨(R Z1041 u92 92),Z1958,(R u101 (R u85 Z2746 85) 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2024,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1384,Z2222,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z666 u69 69),Z4115,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1603 u127 127),Z2377,Z3458⟩,⟨Z930,Z1839,Z2642,Z3782⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2059,(R u57 Z2917 57)⟩,⟨⟨(R u12 Z475 12),Z4056,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u28 (R u12 Z1404 12) 28),(R u12 Z2241 12),Z3183⟩,⟨⟨Z736,Z4136,Z736,Z736⟩,Z1712,Z2417,Z3570⟩,⟨Z971,Z1869,(R u120 Z2674 120),Z3861⟩⟩,⟨⟨⟨Z173,Z3999,Z173,Z173⟩,(R u120 Z1227 120),Z2139,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z513 12),Z4074,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1510,(R Z2275 u76 76),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R u80 Z813 80),Z4165,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1758,(R u80 Z2479 80),Z3665⟩,⟨(R u28 Z1009 28),(R u37 Z1912 37),(R u120 Z2690 120),Z3900⟩⟩,⟨⟨⟨Z305,Z4020,Z305,Z305⟩,(R u28 Z1302 28),Z2191,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z561 u76 76),Z4093,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1546,Z2348,Z3341⟩,⟨Z896,Z1797,(R Z2589 u122 122),Z3719⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R Z2777 u56 56),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
