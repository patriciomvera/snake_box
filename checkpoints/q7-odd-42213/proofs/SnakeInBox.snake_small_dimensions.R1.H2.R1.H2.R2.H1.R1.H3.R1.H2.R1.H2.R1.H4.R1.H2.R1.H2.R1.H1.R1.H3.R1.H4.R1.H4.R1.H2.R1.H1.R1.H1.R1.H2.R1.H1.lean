import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 127008023044231) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 123155906297886) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 14966989007) (lf 1085498367650955440)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642742935) (lf 1540282755446259734) (lf 1148555360443678910)) (node (lf 85837127663781805736230924) (lf 140200551833759) (lf 69825364418591) (lf 3473723))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 119311039013001) (lf 128108474212521)) (node (node (lf 44532435656713) (lf 98967321215016) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 132505178579145) (lf 2056439)) (node (node (lf 87421443301511) (lf 16107724912) (lf 87421443301511) (lf 87421443301511)) (lf 450585) (lf 123709622509721) (lf 14167666970339222224960)) (node (lf 88521357615255) (lf 106115489988768) (lf 8265145767599913156766) (lf 3293515))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 128104447402121) (lf 1794255) (lf 110016382146554406048989228)) (node (node (lf 12013707411) (lf 109963242962996) (lf 12013707411) (lf 12013707411)) (lf 106114751733905) (lf 14430150867) (lf 8389566549)) (node (node (lf 1253401) (lf 14228095060) (lf 1253401) (lf 1253401)) (lf 16845856923) (lf 14832853203) (lf 3244301)) (node (lf 87046201075363972785569808) (lf 55531042021381) (lf 123709622460577) (lf 3359067))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 1532079) (lf 14027432077) (lf 140203907735727)) (node (node (lf 86321931657363) (lf 117659958689846) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025196665124454420) (lf 134704738771141) (lf 17114816731)) (node (node (lf 972861642219094152) (lf 131956697071716) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216672799) (lf 123709890978005) (lf 3440927)) (node (lf 7084274890716363292816) (lf 47834058006599) (lf 13134604257418382180388) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 8486466154191170060422) (lf 8781695141208057757862)) (node (node (lf 918828892453707908) (lf 10604216350) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719375) (lf 16040714439) (lf 1007715)) (node (node (lf 47830433718291) (lf 12885917760) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220161190) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 121506840682645) (lf 9371806279240076607646) (lf 123710025195679) (lf 3178821))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (lf 127005338427527) (lf 8560262138234951729288) (lf 1049465172316979368)) (node (node (lf 82209907429036952849055752) (lf 116559507521576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783081) (lf 123709085524113) (lf 2056419)) (node (node (lf 118207768879239) (lf 17047249022) (lf 118207768879239) (lf 118207768879239)) (lf 532521) (lf 119311307448473) (lf 3227907)) (node (lf 122608365592727) (lf 811075) (lf 9371950412022486253726) (lf 3375445))) (node (node (node (lf 40133315338247) (lf 123155503644696) (lf 40133315338247) (lf 40133315338247)) (lf 792726454291169416) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 125356405981236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 14430134419) (lf 16443547861)) (node (node (lf 10330320810210796666888) (lf 15772336214) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557187765) (lf 16846151899) (lf 3522835)) (node (lf 88521357598865) (lf 112713432342661) (lf 1013431976714698912) (lf 3342685))) (node (node (node (lf 92919001391241) (lf 125354795368476) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 117108525670547) (lf 12214689846) (lf 117108525670547) (lf 117108525670547)) (lf 134702859460773) (lf 134704470204565) (lf 8389501021)) (node (node (lf 32437673631771) (lf 15772467302) (lf 32437673631771) (lf 32437673631771)) (lf 140200686117051) (lf 123709890928797) (lf 3309861)) (node (lf 417827) (lf 56629748359175) (lf 130307497435301) (lf 3359079)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1477220814650114056) (lf 132506789404901)) (node (node (lf 9961593105864873598982) (lf 12214255651) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 91277957943850287122137102) (lf 53331750363153) (lf 811059)) (node (node (lf 47832446984211) (lf 14362894422) (lf 47832446984211) (lf 47832446984211)) (lf 9076653868811560468630) (lf 9076798002144061571222) (lf 1040481)) (node (lf 8117414157133615890572) (lf 106115691421857) (lf 140202833862863) (lf 3408201))) (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 1035927981531652230) (lf 745549) (lf 1007723)) (node (node (lf 7674638256168252850316) (lf 15771959336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 8855378520966094717072) (lf 1859763)) (node (node (lf 118209782145171) (lf 15772221512) (lf 118209782145171) (lf 118209782145171)) (lf 4228341787) (lf 977398781112287384) (lf 3326211)) (node (lf 1318945) (lf 1859779) (lf 123710025212121) (lf 3490133))) (node (node (node (lf 40134926016521) (lf 15771828248) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 6241755205) (lf 1957999)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 12544308438262509879364) (lf 17114783959)) (node (node (lf 88520954929289) (lf 125359358771296) (lf 88520954929289) (lf 88520954929289)) (lf 106115557138589) (lf 68725718605909) (lf 3473689)) (node (lf 106113677893785) (lf 125908377247941) (lf 6913040483) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 131951865233436) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315234829) (lf 1695823) (lf 132507192107217)) (node (node (lf 117108525703317) (lf 139650191573046) (lf 117108525703317) (lf 117108525703317)) (lf 1098981675319574692) (lf 9002984002601856041108) (lf 8523735135)) (node (node (lf 120409073901723) (lf 16108052592) (lf 120409073901723) (lf 120409073901723)) (lf 106115691307167) (lf 995415378645057692) (lf 3244331)) (node (lf 55528894275589) (lf 127007486189767) (lf 9003056068993060733092) (lf 3539303)))) (node (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 110514274869385) (lf 132506789404841)) (node (node (lf 927837191354318991) (lf 1925155) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 132505178595529) (lf 2056437)) (node (node (lf 84022336846697872777953286) (lf 15436636262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450613) (lf 123709622509781) (lf 1024065)) (node (lf 52228882915351) (lf 106115624304816) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 92919941079177) (lf 1679555) (lf 2056427)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 6107603027) (lf 1024117)) (node (node (lf 118209782145159) (lf 123159530176596) (lf 118209782145159) (lf 118209782145159)) (lf 12685107379) (lf 6241869851) (lf 3547567)) (node (lf 18144022437905) (lf 55531042054213) (lf 123710025113761) (lf 3424599))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 7315496973) (lf 140203907735783)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 12544308438262509764628) (lf 16577650871)) (node (node (lf 119307817394325) (lf 131956428636256) (lf 119307817394325) (lf 119307817394325)) (lf 864795044787617948) (lf 68725718556749) (lf 3375389)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 59930162520101) (lf 3514795))) (node (node (node (lf 42333143965709) (lf 98966650126366) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 7449731143) (lf 132507057660081)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319459988) (lf 52232641372183) (lf 140204310388927)) (node (node (lf 981886983952621714) (lf 17047576702) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866551) (lf 69825364451415) (lf 3309875)) (node (lf 125905692598437) (lf 127007083520135) (lf 1612349146651181126) (lf 3244399))))) (node (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 8486466157489772093634) (lf 131407277777063)) (node (node (lf 774704907479523460) (lf 125354929586206) (lf 774704907479523460) (lf 774704907479523460)) (lf 15906218125) (lf 16040730831) (lf 1085497268139327664)) (node (node (lf 7822122132367603810436) (lf 12885778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 135802505322663) (lf 12617996332616565440534) (lf 1148555360443547838)) (node (lf 88521223397525) (lf 140200551768223) (lf 105785658228184424664121374) (lf 3244351))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 127004935774343) (lf 8560262142083443769540) (lf 132506789159081)) (node (node (lf 44533509398537) (lf 100066832859176) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 132506252353741) (lf 2023651)) (node (node (lf 100615985504407) (lf 1015875) (lf 100615985504407) (lf 100615985504407)) (lf 532533) (lf 119311441666201) (lf 3162371)) (node (lf 122606352326811) (lf 565315) (lf 9371954918371161194654) (lf 3342667))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (lf 97318121808009) (lf 1925327) (lf 110016824881924623630434348)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 14698586323) (lf 8389566517)) (node (node (lf 1677910037) (lf 139652204838996) (lf 1677910037) (lf 1677910037)) (lf 9224227824150620029082) (lf 16846135515) (lf 3244303)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 1013431976714764496) (lf 3440987))) (node (node (node (lf 92919001325701) (lf 13087506460) (lf 92919001325701) (lf 92919001325701)) (lf 1925295) (lf 14832738501) (lf 132507191861423)) (node (node (lf 99516071190675) (lf 123157516910646) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995749) (lf 119311307415701) (lf 17114816699)) (node (node (lf 972865490711134344) (lf 15301836900) (lf 972865490711134344) (lf 972865490711134344)) (lf 96114251527134608856891438) (lf 123709890977949) (lf 3522847)) (node (lf 8264866511433774596240) (lf 56630151028807) (lf 130307766132933) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 1026915284316102788) (lf 8486466157489704943750) (lf 9076843046387410583718)) (node (node (lf 1171471) (lf 139648580960286) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 16040845519) (lf 1007699)) (node (node (lf 47830836387863) (lf 139650862661696) (lf 47830836387863) (lf 47830836387863)) (lf 1107989974220161174) (lf 135804653068439) (lf 1040509)) (node (lf 121508719730837) (lf 1581121) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 123154966773776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298439) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 97317584773257) (lf 117659019165736) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 132505178546321) (lf 2056403)) (node (node (lf 118209782161559) (lf 116561655005256) (lf 118209782161559) (lf 118209782161559)) (lf 532505) (lf 123709622395033) (lf 3252619)) (node (lf 8191075032088930599054) (lf 1614019) (lf 1843297) (lf 3391829))) (node (node (node (lf 40133315338245) (lf 125354526933016) (lf 40133315338245) (lf 40133315338245)) (lf 1044931881915957412) (lf 1679437) (lf 1080994218402152620)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 8043744303020015894674) (lf 16443547829)) (node (node (lf 88520954929301) (lf 131955757547606) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187741) (lf 14967070875) (lf 3211543)) (node (lf 106113677910169) (lf 125908377215173) (lf 1013431976446263456) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 4094042157) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 117110136283283) (lf 15772074038) (lf 117110136283283) (lf 117110136283283)) (lf 134702859460757) (lf 9003002018649834406084) (lf 8389500989)) (node (node (lf 50029859676187) (lf 131956831289446) (lf 50029859676187) (lf 50029859676187)) (lf 106115691372719) (lf 123709890863261) (lf 3211559)) (node (lf 811043) (lf 56630687883271) (lf 9003074085041039229124) (lf 3408231)))) (node (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 1477224663142154248) (lf 128108608659657)) (node (node (lf 113811198713999) (lf 12885426211) (lf 113811198713999) (lf 113811198713999)) (lf 11879702695) (lf 62127843385361) (lf 679987)) (node (node (lf 47830836371463) (lf 15033172035) (lf 47830836371463) (lf 47830836371463)) (lf 4362526773) (lf 9076770979996205891734) (lf 1040449)) (node (lf 1302559) (lf 106115691323553) (lf 123710025097375) (lf 3424585))) (node (node (node (lf 4764917767) (lf 86871619387416) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 745551) (lf 1941739)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 100615985488007) (lf 131954818023496) (lf 100615985488007) (lf 100615985488007)) (lf 3959840795) (lf 1008925627905540248) (lf 3350935)) (node (lf 18144022470681) (lf 1613893) (lf 123710025212065) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 131951596797976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915941000) (lf 7315497029) (lf 62129856897071)) (node (node (lf 46731190542357) (lf 12080611380) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 12544308438262509879316) (lf 17114783927)) (node (node (lf 119307817394327) (lf 126458870415456) (lf 119307817394327) (lf 119307817394327)) (lf 106115557073053) (lf 51133398294557) (lf 3522841)) (node (lf 123705863938201) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3375457))) (node (node (node (lf 7379454313395251101828) (lf 10469998620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 5436465223) (lf 132507192107185)) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 8523735103)) (node (node (lf 837756402579759250) (lf 1015915) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117039) (lf 1826911) (lf 3309867)) (node (lf 88253503491431971867082756) (lf 113812943986823) (lf 9003074083391570215076) (lf 3309933)))) (node (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 96218610196615) (lf 128106595147913) (lf 128108608430249)) (node (node (lf 927837191354310790) (lf 16107044899) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 132506252353743) (lf 2007267)) (node (node (lf 87421443301523) (lf 1925187) (lf 87421443301523) (lf 87421443301523)) (lf 532535) (lf 119311441764553) (lf 925793)) (node (lf 86441664234464075638292494) (lf 106115624304800) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 128104447402149) (lf 1794253) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 105565196386356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766673) (lf 5704933395) (lf 958565)) (node (node (lf 6715326495144419672198) (lf 126458065109076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107355) (lf 8255168603) (lf 3383707)) (node (lf 53328528793625) (lf 46734143692805) (lf 123709890961617) (lf 3473751))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 14027432133) (lf 132507192058063)) (node (node (lf 46731190509573) (lf 13087719478) (lf 46731190509573) (lf 46731190509573)) (lf 3557187621) (lf 119311307530389) (lf 2056315)) (node (node (lf 119307817394313) (lf 15033401440) (lf 119307817394313) (lf 119307817394313)) (lf 851282596235411612) (lf 51132995575837) (lf 3440925)) (node (lf 123705863905425) (lf 8412670170696942895236) (lf 13134604257418382426180) (lf 3342691))) (node (node (node (lf 9887797121270329483268) (lf 100066161770526) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 5302181903) (lf 1085498367919587536)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 1499191) (lf 1540282755446358086) (lf 140204310257855)) (node (node (lf 1286173) (lf 16107143280) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 52232909938719) (lf 3522869)) (node (lf 99517145063557) (lf 127008023109831) (lf 1612349146651181094) (lf 3285391))))) (node (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 7896134315035445444742) (lf 9076870068535266394310)) (node (node (lf 918820095555379332) (lf 15771877406) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 14027448463) (lf 958563)) (node (node (lf 7822230220957683957892) (lf 15772155968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 135801968320663) (lf 122610110881991) (lf 1148555359906676926)) (node (lf 103914654638235) (lf 7084410014100092207262) (lf 123710025195735) (lf 3350935))) (node (node (node (lf 11074183301) (lf 100065222246416) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 7969930299079227113608) (lf 1080992019110461640)) (node (node (lf 82209907356971112272592904) (lf 105564391079976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 8781505959783715618958) (lf 132505178579089) (lf 2023635)) (node (node (lf 118208171548823) (lf 1597564) (lf 118208171548823) (lf 118208171548823)) (lf 434217) (lf 123709622493385) (lf 3187075)) (node (lf 105014166282391) (lf 581699) (lf 9371954918371161129118) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 116558433779736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104447385737) (lf 1794243) (lf 132507057823949)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 132503030800529) (lf 14295916691) (lf 7852564565)) (node (node (lf 2214797333) (lf 123159664394326) (lf 2214797333) (lf 2214797333)) (lf 1548349) (lf 14832853147) (lf 3522833)) (node (lf 106113677910173) (lf 117111747322053) (lf 8302034753247350751392) (lf 3178845))) (node (node (node (lf 110511187370117) (lf 109961632350236) (lf 110511187370117) (lf 110511187370117)) (lf 1925307) (lf 15906480325) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 125356540198966) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995733) (lf 134705007206597) (lf 8389615725)) (node (node (lf 972865490711117960) (lf 139653278580836) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405495) (lf 121510733455517) (lf 3326241)) (node (lf 303139) (lf 56630687899719) (lf 130307766132901) (lf 3506533)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1026919682362613892) (lf 1646665) (lf 9076870068535266164902)) (node (node (lf 17043571204103) (lf 11274616867) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 16040714383) (lf 1007667)) (node (node (lf 47832447000599) (lf 13423370312) (lf 47832447000599) (lf 47832447000599)) (lf 1107986125593821334) (lf 9076798002144061571270) (lf 8523849825)) (node (lf 8117288054694580748428) (lf 532543) (lf 140202833862871) (lf 3342663))) (node (node (node (lf 1105927) (lf 9664692240) (lf 1105927) (lf 1105927)) (lf 819750800968704134) (lf 8560262142083443753096) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 132506252353681) (lf 2056371)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 335897) (lf 1008925627905638600) (lf 3260675)) (node (lf 8191210140627843104918) (lf 1630403) (lf 6510338141) (lf 3424597))) (node (node (node (lf 40133852209157) (lf 126454038577176) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 46730922074131) (lf 12080472116) (lf 46730922074131) (lf 46730922074131)) (lf 92484965266054652776169490) (lf 1744981) (lf 16443416757)) (node (node (lf 84122774184073) (lf 14362312790) (lf 84122774184073) (lf 84122774184073)) (lf 103916399665309) (lf 9224371956933029675162) (lf 3375385)) (node (lf 123705863954585) (lf 117111478853765) (lf 1013430876934635680) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 10469859356) (lf 110512261243017) (lf 110512261243017)) (lf 3288702989) (lf 15906480269) (lf 1974385)) (node (node (lf 86321931657349) (lf 131953610063926) (lf 86321931657349) (lf 86321931657349)) (lf 134702322458773) (lf 8117540287063797563540) (lf 114852565098911132447113276)) (node (node (lf 10404369013426366930962) (lf 15436054630) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115691372703) (lf 121510330736797) (lf 3260711)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 9003074085041039229092) (lf 3457383)))) (node (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (lf 56628540137479) (lf 1477224663142137864) (lf 128108608659625)) (node (node (lf 113811198697607) (lf 1597475) (lf 113811198697607) (lf 113811198697607)) (lf 12819243183) (lf 101553901350691461298487312) (lf 13651140117477859147826)) (node (node (lf 47832447049751) (lf 15033983072) (lf 47832447049751) (lf 47832447049751)) (lf 3691421737) (lf 9076798002144061472918) (lf 1024113)) (node (lf 52229017165847) (lf 106115557105825) (lf 140202833862815) (lf 3457353))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 2751782949) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 1204243) (lf 11275305000) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 1728595) (lf 9224480056518695862450)) (node (node (lf 118208171532423) (lf 13422788680) (lf 118208171532423) (lf 118208171532423)) (lf 94905178124558541550665754) (lf 1008925627771322520) (lf 3391749)) (node (lf 18144022470673) (lf 46734412161093) (lf 123710025179345) (lf 3359063))) (node (node (node (lf 84122371432583) (lf 10201563160) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 5167947789) (lf 110620845065368920025317422)) (node (node (lf 46730922074117) (lf 139650057355316) (lf 46730922074117) (lf 46730922074117)) (lf 12550856883) (lf 12544308434414017740820) (lf 16577781975)) (node (node (lf 119307280507017) (lf 15033262176) (lf 119307280507017) (lf 119307280507017)) (lf 103915996946589) (lf 68725987057749) (lf 3162395)) (node (lf 106113677893777) (lf 125908377182341) (lf 15504023779) (lf 3408225))) (node (node (node (lf 15944059559941) (lf 139648446742556) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 7449747535) (lf 132507192074449)) (node (node (lf 117108257235077) (lf 13087801408) (lf 117108257235077) (lf 117108257235077)) (lf 1098977826827436180) (lf 9003002018649834291348) (lf 14093884496544365527102)) (node (node (lf 981871590655615122) (lf 1925244) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117023) (lf 69825498701911) (lf 3522863)) (node (lf 99517413531813) (lf 127008023060679) (lf 9003074085041038983332) (lf 3342701)))) (node (node (node (node (lf 13221568645) (lf 3244417) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 128107668906181) (lf 132506789388489)) (node (node (lf 1187857) (lf 1015843) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 123709085573265) (lf 2007251)) (node (node (lf 100615582834835) (lf 1925315) (lf 100615582834835) (lf 100615582834835)) (lf 3691323417) (lf 119311441764505) (lf 925761)) (node (lf 86441664369572614550798358) (lf 869299194305052832) (lf 140202699579551) (lf 3244363))) (node (node (node (lf 13355835527) (lf 105563317338136) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 1925325) (lf 62129722662989)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (lf 132504104607917) (lf 6107619411) (lf 958549)) (node (node (lf 7895918115861830975622) (lf 15772319828) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845873339) (lf 104576584825608357357961242) (lf 3211529)) (node (lf 18143888220177) (lf 55530236715013) (lf 123709890961569) (lf 3490135))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 14832771277) (lf 132507192058031)) (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 3557187605) (lf 121510330785941) (lf 8389615707)) (node (node (lf 720660063086346376) (lf 139653010145376) (lf 720660063086346376) (lf 720660063086346376)) (lf 864795044384964764) (lf 68725718556701) (lf 3522845)) (node (lf 123708011454617) (lf 8412670172895966150788) (lf 13134604257418382426148) (lf 3375461))) (node (node (node (lf 9887797121271134789636) (lf 105563719991326) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 7449862223) (lf 1085498367919587504)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 3691405351) (lf 1540282755446358038) (lf 140203773386943)) (node (node (lf 51129237069845) (lf 139654083887216) (lf 51129237069845) (lf 51129237069845)) (lf 105015642808479) (lf 69825364418639) (lf 3473719)) (node (lf 125906229469349) (lf 118211393151111) (lf 1612345298024710182) (lf 3342703))))) (node (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 8486430125394151096454) (lf 9076870068535266394278)) (node (node (lf 918828892453732493) (lf 131951999451166) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433647) (lf 14966972615) (lf 958547)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 122610110881943) (lf 1148553160883421374)) (node (lf 103914654638229) (lf 9371810785588751483038) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 13221666949) (lf 105562780467216) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 8560226109437932765320) (lf 1080992019110461608)) (node (node (lf 82209907429036952849072136) (lf 13087604776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 91882494649641645491191848) (lf 132506252353737) (lf 2023603)) (node (node (lf 100615582834823) (lf 17046683715) (lf 100615582834823) (lf 100615582834823)) (lf 434201) (lf 123709622493337) (lf 3195139)) (node (lf 122606352326807) (lf 680003) (lf 9371954918370892693662) (lf 3342673))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 128104984289417) (lf 1925339) (lf 132507057823917)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 132504104607889) (lf 14698602707) (lf 7852433461)) (node (node (lf 1677893641) (lf 126458199326806) (lf 1677893641) (lf 1677893641)) (lf 68723570810909) (lf 14967070931) (lf 3490067)) (node (lf 123705863954589) (lf 125907840344261) (lf 1013431976714764448) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 123155772080156) (lf 110512261111941) (lf 110512261111941)) (lf 128655344124076) (lf 13758931085) (lf 140203773255855)) (node (node (lf 99516339626131) (lf 126456051843126) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 121510330671253) (lf 8389615677)) (node (node (lf 17044376608787) (lf 15435915366) (lf 17044376608787) (lf 17044376608787)) (lf 106115691405471) (lf 123709890928845) (lf 3227941)) (node (lf 319523) (lf 47833655336967) (lf 128108474179749) (lf 3539301)))) (node (node (node (node (lf 106662426886276) (lf 3375485) (lf 106662426886276) (lf 106662426886276)) (lf 1026919682631049348) (lf 1477224663142154308) (lf 9076870067985174806694)) (node (node (lf 25840603766799) (lf 12080021539) (lf 25840603766799) (lf 25840603766799)) (lf 7449600047) (lf 1712209) (lf 811091)) (node (node (lf 47830836371475) (lf 14228676692) (lf 47830836371475) (lf 47830836371475)) (lf 1107989974220062870) (lf 8191327264458147414166) (lf 1040497)) (node (lf 8117414157133615939732) (lf 532513) (lf 123710025162911) (lf 3375433))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (lf 1035923583082487942) (lf 647245) (lf 876643)) (node (node (lf 7674638247921714299016) (lf 11275165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (lf 11511056562061215858712) (lf 1008925627905638552) (lf 3293443)) (node (lf 8191210140627843072142) (lf 1728707) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 40133852274697) (lf 10201423896) (lf 40133852274697) (lf 40133852274697)) (lf 1044928033423917192) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 46731190509587) (lf 15772057652) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 51132995510293) (lf 17114783975)) (node (node (lf 119307280507029) (lf 139652339056726) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138605) (lf 1810525) (lf 3408153)) (node (lf 123708011454623) (lf 125907571875973) (lf 1859683) (lf 3293535))) (node (node (node (lf 6198790635083801870468) (lf 15771861020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 8707854109071898083468) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 12214829110) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 9003002018649834406036) (lf 2089087)) (node (node (lf 87421711769747) (lf 139653412798566) (lf 87421711769747) (lf 87421711769747)) (lf 140200686117047) (lf 1008927827197264028) (lf 3309863)) (node (lf 55528088969221) (lf 118211393167559) (lf 8707908163813707907236) (lf 3506535)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88858040197222780681601030) (lf 119310502125765) (lf 132506789404873)) (node (node (lf 927837190414786694) (lf 15033172003) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 123709085573321) (lf 2023669)) (node (node (lf 47832446984199) (lf 15302418532) (lf 47832446984199) (lf 47832446984199)) (lf 3691421721) (lf 9076798001593970114710) (lf 1024097)) (node (lf 34636696870935) (lf 869299194305052832) (lf 140202699612375) (lf 3490121))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 1695949) (lf 1925347)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 5839167571) (lf 2007157)) (node (node (lf 118209782210711) (lf 139651399532616) (lf 118209782210711) (lf 118209782210711)) (lf 12819341499) (lf 6376104027) (lf 3416479)) (node (lf 53328528793629) (lf 55530505183301) (lf 123710025179297) (lf 3408215))) (node (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 7315628109) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 105565330604086) (lf 46732801155093) (lf 46732801155093)) (lf 12282388627) (lf 102762974726246480931749908) (lf 16577781943)) (node (node (lf 88520954912905) (lf 15772418144) (lf 88520954912905) (lf 88520954912905)) (lf 864795044787683484) (lf 53332555767837) (lf 3244315)) (node (lf 123708011454621) (lf 7822338331541218279556) (lf 1876069) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 92369580261406) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 6375989319) (lf 132507191877809)) (node (node (lf 117110136316053) (lf 109964048269376) (lf 117110136316053) (lf 117110136316053)) (lf 9002857884217955877012) (lf 1761367) (lf 140204578824383)) (node (node (lf 981886983952629915) (lf 17046683755) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911309471) (lf 53332690001951) (lf 3244337)) (node (lf 95119098552453) (lf 118210990497927) (lf 1892455) (lf 3211631)))) (node (node (node (node (lf 10000375941) (lf 3309953) (lf 10000375941) (lf 10000375941)) (lf 100616656707719) (lf 128107668971721) (lf 132506789388457)) (node (node (lf 44531361898505) (lf 17046683683) (lf 44531361898505) (lf 44531361898505)) (lf 12819226767) (lf 123709085556937) (lf 2007219)) (node (node (lf 118207768879251) (lf 16107044931) (lf 118207768879251) (lf 118207768879251)) (lf 450601) (lf 123709622509769) (lf 794689)) (node (lf 86441664369572614550765582) (lf 106115624206496) (lf 140202699514015) (lf 3260747))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 128104984289447) (lf 1695939) (lf 68726792429645)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (lf 132503030833297) (lf 5839151123) (lf 8389566565)) (node (node (lf 7896026205551422750854) (lf 131955623329876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325083) (lf 14967087323) (lf 3178765)) (node (lf 53328528777241) (lf 55531042086981) (lf 123709890896033) (lf 3539287))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 15906513101) (lf 140203907735759)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 3557072917) (lf 121510599237829) (lf 8523833435)) (node (node (lf 972865490711134356) (lf 15772450916) (lf 972865490711134356) (lf 972865490711134356)) (lf 1564735) (lf 105181121531399715726917660) (lf 3408159)) (node (lf 123708011454609) (lf 1630279) (lf 13134604253569890156580) (lf 3391845))) (node (node (node (lf 95117487743109) (lf 13087522846) (lf 95117487743109) (lf 95117487743109)) (lf 12684992653) (lf 14027448519) (lf 1085498367919390896)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 1148555360443678942)) (node (node (lf 85837127663781805736280084) (lf 17046683772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833775) (lf 52232641437727) (lf 3277113)) (node (lf 125905424130181) (lf 127007486173319) (lf 1612349146650951718) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a4c0c3e509f5 0xc3a4c1c05500ba 0xbe2183c3070d4e 0xd54177c2ef0d3e) (w 0xc2a17cc0f90402 0x7ec177430f859e 0x12dc27e40f981f2 0xda41b98266930b)) (q (w 0x164032800e930f 0x262e40987de9313 0x14324c6c35105e5 0x1ed24c7c6d10b36) (w 0x264e3c789919032 0x17d2408c8131021 0x25a2f7c5ef0d36 0x1ac430345f58546))) (q (q (w 0x1b4c1c249958d4e 0x1bfa4cbc6ff0e0a 0x5ca4ccc6a50d56 0x11220c1c183017e) (w 0x13b24cdc5910b0e 0x134a276c4f50d3a 0x1b4428844f5896e 0x3a4cfc125133b)) (q (w 0x13fa4d0c0e301e6 0x14524d1c4b7022a 0xfbc287c50f0d4a 0x1a5c17945158b16) (w 0x269e1e684f0934b 0x1fec3b649a981fe 0x24240e788888edb 0xdc413349ab92b6)))) (q (q (q (w 0x72c0b1436786ce 0x26b62e885f886e3 0x1ea24d7c0f709dd 0x22024d8c7b51032) (w 0x13524d9c1dd0396 0x12dc35e84fb1362 0x1cec4008694936b 0x24bc29489388e77)) (q (w 0x14ac293892a9003 0x148c4a248019002 0x14ac49649b7925e 0x1eea4dbc9b70a42) (w 0x26ee3f689b98ffe 0xc2a4dec68f0bbd 0x1eaa4dfc6d30702 0x270e3ea89c19026))) (q (q (w 0xc2a4e2c6210bd5 0x26fc46b49c78db2 0xfd428949c99216 0x273640487ac9397) (w 0x273e0c084d70eb6 0x1af426c89c30b5d 0x13aa4e8c5571387 0x14ac47e49d3878a)) (q (w 0x14ac4ae49d591ee 0x1b344d749d7926e 0x7f44af8266935f 0xfdc28749d983ea) (w 0x4624eec58d13b7 0x7d413341198e96 0x277e15a82668e97 0x278649e89871285))))) (q (q (q (q (w 0xe824f1c3c509d9 0x70c0d549e58586 0x279e25385cc8357 0x27a646a80f71285) (w 0x24fa4f5c1fd04a5 0x1e824f6c8d101ee 0x96421a87730fa2 0x18d433082668ee7)) (q (w 0x27c610f830c93df 0x27ce07582d305e5 0xe624fac987073d 0xfdc00749f78586) (w 0x27ee0fa82ee93f3 0xe7a26cc6bd09b1 0x22ea4fec1cb06ea 0x13ba4ffc1d101de))) (q (q (w 0x27fc4394a018982 0x280e369830a93ff 0xdb4502c21f060d 0x28261ba81ae940f) (w 0x267a505c9870731 0x116c215499f8b3a 0x9cc1334a0d8852 0x1f8c3ff87ae941f)) (q (w 0x3a508c5df09aa 0x8641834a1385ae 0x285e1bc8266942b 0x22ea50cc7d90f61) (w 0x27e250dc8c703ba 0x77447d49f9875a 0x74447e4a1d928a 0x70c4404a1f83a6)))) (q (q (q (w 0x163c2874a2183a6 0x289640c87e89447 0x289e35286b30619 0x172a514c6d30619) (w 0xe22515c1cd0b2a 0x942516c3370532 0x19aa517c61b0446 0x119433d4a318912)) (q (w 0xfe4509830c9467 0x1122509c2210dae 0x121c51ac53f08c6 0x94a51bc5cb0b9a) (w 0xe7a51cc2b503ea 0x16545044a3b8586 0x3bc0b24a09839e 0x21fc0074a3d83a2))) (q (q (w 0x28fe36c830c90ff 0x2906093811d001d 0x290e31182c304a1 0x29164948a4111e1) (w 0x13ba523c56d13c5 0x59251ac4f1146a 0xf2c2f84a4981da 0x293640487b89497)) (q (w 0x1e4e3eb88090f25 0x1dc43ebc8070e51 0x1f5c3ce4a4f8002 0xbd23ebc4350002) (w 0x80417a474b8e96 0x1eac409879094a3 0x1cc6399873094a7 0x1e62399c2d30191)))))) (q (q (q (q (q (w 0x1cfe21a873f1016 0x1f7c268868f0bb5 0x99a3efc7370f56 0xbd4179837704f2) (w 0x1ad252ac2cf061e 0x1f643de4a5785aa 0x296616a82668f7b 0x1b1c2ab80dd09a5)) (q (w 0x29761b2839a94b7 0x297e47f83b911ed 0x19f423f86490891 0x19ea530c3ad0d02) (w 0x193c531c68104ee 0x1b8c1334a658cf6 0x1e5e3ec879694cf 0x13423a9c7390ea5))) (q (q (w 0x34c42e4a698772 0x27364e6881494d7 0x1ca639587290001 0x1cae14c82930731) (w 0x19f4340845f0c9d 0x23041dc88c894db 0x23941dc88dc94df 0x89c52c830a94e3)) (q (w 0xf6e01483da94e7 0x99a53ac2cf05e1 0x1ce43bd4a77843a 0x1dee52782588e73) (w 0x962527c20314e9 0x1e7421a42598ee2 0x1e761a482668ee3 0x29e61aa834d04cd)))) (q (q (q (w 0x1d2a53dc90510c2 0x1d2e31c86ad067a 0xbca53ec98b0f21 0x1ffc3ca4a7f84f2) (w 0x29aa3a8c7511503 0x1eac26c4a6b81ae 0x27043a747378e6e 0x1c9439180008e9f)) (q (w 0x1c961b787008e47 0x134a533c63914cd 0xb541a1474f8e9e 0x2a16085887a9507) (w 0xd62543c3d50be1 0x1d52544c281067a 0xf5427647559016 0x235c11088a49517))) (q (q (w 0x2a3e2608510951b 0x13fa548c06d02c9 0x1e3c2074a93820e 0x1e761a7879c952b) (w 0x9e41ac4a9785e6 0x31e06384ca9533 0xd5e1ab825d06b9 0x1f721aec4c109e1)) (q (w 0x117c33e4a9b9032 0x31c35a4a9d8d02 0x18e42238637123a 0xf942c08500818f) (w 0x13fc34785f8953f 0xe6c157879c9543 0x34c42f4aa3873e 0xe8415d8986954b))))) (q (q (q (q (w 0x32c0a44aa78736 0x2aae2ae84d29553 0x1dce0b4816b0ee5 0x109421484a70c4d) (w 0xa12557c51f155b 0x4f2558c2bd0cde 0x99a559c0050006 0x294c20a4ab58cca)) (q (w 0x131c2c2850c94a7 0x2ae62648512956f 0xbba55dc6d90262 0x1a0a55ec3a104e6) (w 0x1c0a55fc67f0c06 0x2b0636c836f0b1a 0x2b0e28b85b70a25 0x2b164c289b109a5))) (q (q (w 0x99a563c9750f39 0x1c0a564c34b06a6 0x1d3c0a44acb8b2a 0x297c36284d48e9f) (w 0x272443e4acd91fe 0x17fc4dd84fe959f 0x41c0858ace95a3 0x2b4e0eb83a0959f)) (q (w 0x1d4620987510291 0x1e563ca89b909fd 0x26e602080430619 0x104256ac1ed05dd) (w 0x1a3c2fe4ad794fa 0x1e563ca841095b3 0x1e524c9c9930821 0x1e5620684b714be)))) (q (q (q (w 0x8ba56dc5d50c0d 0x8442fd4add8532 0xc2c4dc8adc95bf 0x2b760958513061a) (w 0xf9427a89b109fd 0x6c17a44f5896e 0x140a570c0f302ca 0x1df43dd82ff0d26)) (q (w 0x140e158839e85ff 0xe7c1d0836b1591 0x99c5648a5c8d27 0x1a4e34982bd0562) (w 0xd8408a858105fd 0xd8624f85cc85ff 0x1bb23bec16b0a79 0x297626b89cd939a))) (q (q (w 0x1d623f0c8090fc1 0x1df40bf87c11032 0xd9a25ec4bd02d6 0x1d661cd83a1057a) (w 0x172a3bec7ff0fd9 0x163c2e547c18936 0x126c2c585ca8fdb 0xa4c093822e95c7)) (q (w 0x1dea572c3090616 0x5a40b3808d011e 0x2360da819d033e 0xdbc38086030611) (w 0x25fc2c088888c07 0x41c186477b929a 0x1ba42f04ae78422 0x2ba63d487dd09a2))))))) (q (q (q (q (q (q (w 0xc3401b801900e5 0x1f8a575c16302be 0x640af47e38ffe 0x153c27647ff82c6) (w 0xbcc19b8a9895db 0x38c4c14a9985ea 0x260e0ed816302be 0xe82577c293073d)) (q (w 0xdcc4c3879d0576 0x99a578c1df1546 0xe841b2836b057a 0x89c1844af38736) (w 0x1c1c2db839e95eb 0x1b4c184829d0526 0x1c2c42b4af786d6 0x1e741678af715f3))) (q (q (w 0x215418f883b10a2 0x17ea57dc3251072 0x215211ac5df046a 0xecc2374afd8e16) (w 0x1ea437684d10c76 0x13f43da8819101e 0x28d4422855d096e 0x4f44238083017a)) (q (w 0x16542c685b31566 0x15cc2dc899b0b22 0xe7c34c86ab0db6 0x89414987010e0e) (w 0xc3c1848107053a 0x2bf442b86d315e2 0x20c41b586b915f6 0xd441a7879d10aa)))) (q (q (q (w 0xb3c4288841068a 0xc9441c831f1076 0x2bc657e8856946b 0x1cac1848afb8da6) (w 0xc7c41d82cf06d6 0x99a57fc3251072 0xdbc1844b0186ca 0xb3c5788b038da6)) (q (w 0xc9441c831f1076 0x2c1e28c8a8e960b 0x214a584c3b30bbd 0xdbc5784b0b8e1e) (w 0xbba586c31f1076 0x214a587c0190036 0x1c0432c8b118e2a 0xfc117870b10ae))) (q (q (w 0x1a5c34c830f10aa 0x20ec19288390466 0x28d45828aff063e 0x2f41874b13961a) (w 0x2c56117800f0dae 0x2c5401f8afb061d 0x2c4c53a82f3004a 0x28d457f8b05161a)) (q (w 0xc7c41c883b059e 0x8cc420883d064a 0x7741cd4a35865a 0x2bfe385897895f7) (w 0xc7c475830f0da6 0xe7c149879d158e 0x2bbc3ce4b0583ba 0xfc4d0891d161b))))) (q (q (q (q (w 0x2c1657d81dd160a 0x2b82589c1dd15dd 0x24740638a410a4e 0xc140958b130f3a) (w 0x2502589c2cf03ba 0x2a8a58ac6b90d7a 0x1b5c039822f04c6 0x574187852b0036)) (q (w 0xdc0ee823302be 0xb3c17a8b1302ba 0x23ac5864b1383ba 0x2c140ee831f1626) (w 0xdc1164afb95f6 0x2c16179815d059e 0xa64180803f0459 0x23b415e8986961b))) (q (q (w 0x23ac385871511e2 0x1e741d088ef1627 0x2c5e14c81dd11d6 0xe84139897504cd) (w 0x58a58ccac714ea 0x268426580370a42 0x111c31b891d0d6a 0x3dc13982670c72)) (q (w 0x2c1453a83a101c6 0x1e7248ec2cf03ba 0x77458c891d15fe 0x2c5c1b783650606) (w 0x2bec14c8b0d063e 0xb3c58143038466 0x250c18f88df123b 0xc7c48e88e095f7)))) (q (q (q (w 0x247657d84b7129e 0x1e7453a82730741 0x1c2c4a64b0584ce 0x149c290891d161b) (w 0x2c6e3858940962f 0x149c48e8b17096e 0x77458c491d8a42 0x2c5e385836b06ca)) (q (w 0x2c1658b89791609 0x2c5e0ee836506d6 0xee440c87dd0bbd 0x13fc4b287b50ba2) (w 0x291435e83e5040e 0xbec57d893712de 0x7b408382cf1606 0x177c54d87b495f7))) (q (q (w 0x17441f283b909fe 0x2c6638589349537 0x41c58d86bb1536 0x1c2c4b14b1d860e) (w 0x2c86385896c963f 0x2c8e520870b1249 0x2c8458e8b1f040e 0xbd40f6830715f6)) (q (w 0x149c58b8307029e 0xb3c581891d0a56 0x31c54b491d8606 0xc24186836b029e) (w 0xc0c167891d0dae 0x23aa063c5210a4e 0x2c4c1d0491d863e 0x23c254bc987069e)))))) (q (q (q (q (q (w 0x77454b8afb8e16 0xa545074a9791de 0x2a5e18f8a96941f 0xe6a589c0390c15) (w 0xe7a58bc1dd0f3a 0x1c544774b1d83ba 0x2c5c15888ed163f 0x247418f8a97163a)) (q (w 0x253a063c0c7123b 0xb3c5818a97961a 0x1484063831f11c2 0x2c0c58240c78606) (w 0x7741b58365059e 0x2c3607b84f0960b 0x2c141838b231489 0x7741678b0315c2))) (q (q (w 0xc7c4774b05863e 0x183c3548700962f 0x1aa43824b238d9e 0x1a6c35882f4964b) (w 0x1b342608b0c964f 0x2cae14b87009653 0x1a02596c987073e 0x2597c61d094e)) (q (w 0x1dc3b947318e62 0x1dce0da817f0302 0x143a598c5850a1d 0x14420a4b338b1a) (w 0x2cde158879c966b 0x2bbe1b58aef0611 0x2c3c570879d0d2e 0xb3c0af81651482)))) (q (q (q (w 0x1a5c1828b049673 0xd945074b3b923a 0xe6c1d082ef167b 0x57c59d8aef0f3a) (w 0x2cee48e82cf03ba 0xc0e48e83031609 0x2c1617d870b1489 0x144c2b885a90b8d)) (q (w 0x10fc1d68439088a 0x2c140b18aeb1312 0xdb41b282670576 0x38c1cd83a106de) (w 0x2cec3ce80ef01e6 0x2bbc366869d0466 0x247416783030d2e 0x1a5c3924b0583ba))) (q (q (w 0x18d457f8b3b8d32 0xc0c48e8b0515ff 0x2cfe38a897c960b 0x1c2c4a14b418e16) (w 0x2bcc1b78b409687 0x2bbc57f879d0736 0x2c140638697059e 0xc3257fc91d03ba)) (q (w 0x26845208163006e 0x24944ba8b3901e6 0x2bfc16783030d2e 0xc32181c1dd123a) (w 0x1c3c4bf4b058456 0x2bcc1b7897b1673 0x2bbc4ba8ac70736 0xb3c18180c70d2e))))) (q (q (q (q (w 0x31e0ee891d15fe 0xe841cf836b0f39 0x247638589748607 0xf942ff4aff92f2) (w 0xe1e19b83869683 0xc243308659045d 0xcf45a2c6d30e02 0x118c1ee4b4786f2)) (q (w 0x1a0c37e861d0b86 0x2d2625384250cfe 0xd6250bc37f142d 0x9d41648b4b84c2) (w 0x1b2c10382f4969b 0x2d463288700969f 0x1354268817d0339 0x206440487a90ec2))) (q (q (w 0xee427e87b50f72 0xc220bec6c5096e 0xa641864761853a 0x24223dac2cf061e) (w 0x174411a47b98e16 0x265c32886591202 0x1fac3f2808d0ae6 0x1ec440987d90ebe)) (q (w 0xac1d984d10f56 0xd7c1bf826904fe 0x8cc5a38b4506b2 0x21f448188f31126) (w 0x2184484855d0022 0x23638a89068023 0x242447c84b70022 0x1aec34c86cd05d2)))) (q (q (q (w 0x235c1678b4f11fe 0x266a008c329063e 0x192c2dc85b308de 0xde419e8b470e06) (w 0x8401486d306b2 0x8cc00882f514a2 0xb3c5a7890511ea 0x8d6194831f11ae)) (q (w 0x242450b8b450119 0xbcc17786990402 0xb3c4828233046a 0x8d6194831f11ae) (w 0x2bd2174c5d10bf5 0x1ee4485475f8dae 0x5444138235132f 0x48c08381d303b6))) (q (q (w 0x2684520812b11f6 0xc7c46b88f5024e 0x183a11ac329018e 0x2345a286590602) (w 0xf94480870b1216 0x23e447b879507be 0x1b3402389891212 0x59434b86990d36)) (q (w 0x23ec5a7823515c2 0x4ac08e8a411342 0x23d41198107024e 0xca418f88d7059e) (w 0x1ed41c34235818e 0x1c3c4834387861e 0x29461fc842a8f2b 0x2bd606383290f71)))))))) (q (q (q (q (q (q (q (w 0x13ea53fca7f05e9 0x5fc1f284f50332 0x2d243db875b11ee 0x1eb448388131012) (w 0x157455587150f56 0xd145a682811212 0x12dc35e886111ea 0x297c2ef4b5391f2)) (q (w 0x241c3ec8b490fca 0x242455587150f62 0x80c13e88ff0ba2 0x2d4c17881ed141e) (w 0x2ccc48088fb096e 0x23e44dc822b0d7a 0x3cc07b81571342 0x260c1198a7f0196))) (q (q (w 0x73443e81b111ea 0xb3c18681d310c2 0x1b4c1878a1706f2 0x2afc4834b33920a) (w 0x1e4420a848f0926 0x297c26887ab1026 0x1964046449391ee 0x3240bb85870dfe)) (q (w 0x23d425b84931312 0x124e02388610aba 0x124a5a4c58d1339 0x209c1198b4d0502) (w 0x2d365a488fb1212 0xbbc507827d0925 0x58401b822f169a 0x260c41389050466)))) (q (q (q (w 0x2d2447d890911ea 0x7bc25e87d68927 0x176c2ef86e50dd6 0x13f422583b3021e) (w 0x23dc2b9899b155a 0x194423c83e50dfe 0x1fac3f282e90bfa 0x204c3ec85d10f6e)) (q (w 0x8ac3d587b11202 0x2684555802d1372 0x12dc24980cb02ae 0x23e42ae8b4911f6) (w 0x1b2c366890911fe 0x2ccc34c869d0d6e 0x1ed41bc8a170422 0x242c369830f061a))) (q (q (w 0x74c43e886115ea 0x23d411981b1039a 0x240c4798893120a 0xca418f88d7059e) (w 0x265a0f7c235018e 0x38c4c48aeb0da6 0x260c0f7815f02c6 0x23d446b82cf046a)) (q (w 0x31c1198329063e 0x14001813e83df 0xca418f88d6846b 0xc1c14d81ae88f3) (w 0x31c3dc449386fa 0x1ade50b830e897b 0x99c18482271201 0x7b45a38a171536))))) (q (q (q (q (w 0xb3c17a82f314fe 0x1ec636984b7120a 0x9d441384ad0165 0x804177827f0022) (w 0x1a645a28a1705f2 0x8cc38a89070f62 0x23e435e85ab13aa 0x242429088fb0a4e)) (q (w 0x41c48284bd1216 0x54c0aa81270246 0x23d45208b4f11fe 0x7bc23c82cf029e) (w 0x16d437f4011818e 0x17f20a7c659157e 0x260e1f287b18ba2 0x1fac0a789899202))) (q (q (w 0x157426887ab1026 0x12dc53d82750502 0x1fa44c149978422 0x2ba40a788191202) (w 0xbbc0f68a0f04fa 0x241438a8907132e 0x297c10884b70d7a 0x29fc34c86cb11fe)) (q (w 0x23e42d589d50a56 0x53e29088fb0a4e 0xd14365820305e1 0x6642e8817f11fe) (w 0x1d6c27d85fd032a 0x204c40487b70fd6 0x1eac3d683e509ea 0x8ac2ae8aab1202)))) (q (q (q (w 0x32c07789a110c2 0xde450b8211029e 0xc3c18687b510fa 0x1b4c48480111392) (w 0x1af425b84bd1216 0x24144ea88f911f6 0x148429385ab11ea 0x7bc23c82cf05f6)) (q (w 0x29541c34011818e 0x31e16782f30f6a 0x420a7c6d30d6d 0x1b4c18740118652) (w 0x1e741cc419586de 0x460088a3483df 0x82a115ca670e01 0xbd427883878796))) (q (q (w 0x129c30b842a88f3 0x1ade1b3839e897b 0xc081475b839e 0xca400841038012) (w 0x1ae425b8aaa8023 0x1eb638788d48f57 0xb545a381270615 0x9d41b782b104ce)) (q (w 0x202638a88d08fd3 0x23541b7839f0fd2 0x286c45d82330e16 0x234c46783290b56) (w 0x23523f4c3250022 0x1fa436988198e16 0x1fa6008832511a6 0x23424cbc70b11a5)))))) (q (q (q (q (q (w 0xe6c579836f0f5a 0xca42d58a1b1176 0x1fa40088325119e 0x1b1c06e8aaa8f5b) (w 0x96c130835a8d8f 0x266e35687008fd3 0x2b124d0c5d50c09 0x7427849c9896e)) (q (w 0x29061b68306946b 0x22e23b1c7870ec5 0x1eb452ac325063e 0xcb441c47ad8022) (w 0x443d68aad864a 0xfe61fc84bc8023 0x1c1c381866114cd 0x1c4c38e897c897b))) (q (q (w 0x1c6438e897a8f5b 0xb3c09189be958b 0x222408a88ee95d7 0xc0c59b8af295eb) (w 0xd3c15e83a08607 0x99c1bd87029667 0x1c5459c4b3794ce 0x1c1435087069673)) (q (w 0x24d41dc89628e0b 0xb3c169813e8e0f 0x8413d820a968f 0x17d624685f4969b) (w 0x102a335c6350cd5 0x18d4334440b875a 0x100e1d684028cd3 0x1012203c3ad080d)))) (q (q (q (w 0xebc2654405875a 0xf761d583dc8997 0xf621ebc3ab07ad 0x147c28a43d98756) (w 0x10261d684088a2b 0x192a326c6330c99 0x18cc327464b8c66 0x28c631a8a308c9f)) (q (w 0x2ca21edc3ab07b5 0x3bc4c64b298a3a 0x190e3158642931b 0x2692320c62b0c81) (w 0x79c10b49a58d4e 0x7a60f482cc83cf 0xfb210bc3a30785 0x7940f942cd874a))) (q (q (w 0x7ce316865683cb 0x174a1e1c62d0ca9 0x147c4ee43ed8c5e 0x19560998a068ba7) (w 0x292a32bc05b145d 0x1b2454349dd8d92 0x28be3668b0c940f 0x2aaa525c10b153d)) (q (w 0xeac51b4a878d82 0x29ce36b8a72946f 0x1d2a12fc25f14c1 0x434567474b8d32) (w 0x284e1d68a1294c3 0x2ba2301c6d30c05 0x1cbc0004a9f8d8a 0x1c9e39380008e5f))))) (q (q (q (q (w 0x5a000c72d0001 0x1d1c05d40178e6a 0x2ee3a480ba8e5b 0x7a2148c7750521) (w 0x1e0419a41e98ef2 0x1cd63cc8434866b 0x10d23a3c79b0869 0x1e8421a47498f3e)) (q (w 0x10d63d184348eeb 0xfb229ec7c30a79 0x200c34a43ed8fb6 0x1a5640286948ef3) (w 0x1de200bc813002d 0x1f6439647799026 0x1d763c3875c8e5b 0x2ea3a2c7870e89))) (q (q (w 0x1e1c14840bb8f0e 0x1cd640587348523 0x1d1a393c80d0e4d 0x201c3b34747901a) (w 0x63fd80008ecf 0x1f3a3a4c7fb0e91 0x1f4439747818fa2 0x1dd63e887748e5f)) (q (w 0x3a3b2c7850ec9 0xebc007443f887e 0xeae1d5800e875f 0x3a3c2c895001d) (w 0xec400743ad875a 0x10e621c800e8763 0x3a222c445001d 0x245c0074787914e)))) (q (q (q (w 0x1e6e486800e8f33 0x3a3cfc90f001d 0x249400747a191ea 0x1f0e494800e8f47) (w 0x3a3e7c921001d 0x236c00747d19222 0x1f6e48c800e8fb3 0x3a3fdc841001d)) (q (w 0x22fc0074803922a 0x201e414800e900b 0x1122007c863001d 0x1c224400d801a) (w 0x2e0058448800f 0xc1a0f5c1eb07d9 0x1b6456e43ed94e6 0x49c08e87a08893))) (q (q (w 0x18741e5842c9017 0x6c105480d894e 0xeaa409c2f514fe 0x182a414c127023a) (w 0xd62305c2210dae 0xbd42f682d10c8e 0x7f43658b2705de 0x128c33d48418c3e)) (q (w 0x164400548638c8a 0x9cc10748958b0e 0x88c30d8657049e 0x29fc1ac82f28caf) (w 0xbd2453c6ad0dc6 0x280a45fc1fd05a6 0x188c21548db942e 0xf9446548f5894e))))))) (q (q (q (q (q (q (w 0x196433e490d9182 0xc8c469490f8c32 0xf9c39449118e32 0x245627e8501097e) (w 0x245e2bf857b0ee9 0x24664b283b9126d 0x49c41483ad0851 0x7ec17a4921823a)) (q (w 0x25fa494c2cf124b 0x229a539c7190e26 0x126c2e148a78d32 0x13141d54aab8b22) (w 0x2b7627689af159f 0x1b141e08075139d 0xc241bc8a0e8783 0x18644ca8251049e))) (q (q (w 0x273e11086d30cb2 0x265632c86191329 0x2ba6093811d1009 0x2c3632c82210c0d) (w 0x2d4e369861f0baa 0xbc25aac373073d 0x2d340c84b57804a 0x12e43eb4b4d85de)) (q (w 0x34c26c44bb8976 0xaec15782668faf 0x2d6e355851296b3 0x2d7632885730dfd) (w 0x2d7e478837510f5 0x2d7c1b6836f1115 0x226233808896bf 0x263a233c3f30849)))) (q (q (q (w 0x343d04b6187de 0x1f0a5b1c0070016 0x2d964bc80070016 0x1f0a1cbc36d072d) (w 0x4d44ed4b678272 0x26a636689a893b7 0x13425b4c53f0add 0xbca5b5c3a70746)) (q (w 0xd3c25e4b6d859e 0x1e8a5b7c36f0732 0x1f7a5b8c1390262 0x17f23efc63f077e) (w 0x2b1c1774b738066 0x2dde1a8887296eb 0x1a025b9c03116e5 0x17442ed4b798cb2))) (q (q (w 0x2df61b7839896f7 0x115e22884570bc1 0x6725bfc6cd1281 0x67612b836302da) (w 0x2dca12bc3f50c09 0xa41d543638ba2 0x2e06248841496e7 0x2e0e260851b1395)) (q (w 0x1e8a5c2c6d9061d 0x1c4449b4b8781fe 0x2e2e15882669713 0x66c0cf833102d9) (w 0xcc64828b6282db 0x2d8e38f87171211 0x2e36315862f0bb5 0x2e3e27884630add))))) (q (q (q (q (w 0xe725c8c00d0759 0xdd40e284bd057a 0x1dd43f986409727 0x197411386068c83) (w 0x2dbc15e84bc8eeb 0xe623f9c6d306de 0x26c0574b6f86d6 0x3ac53f8478972b)) (q (w 0x11e64d486cd05a6 0x1b641fb81390a25 0x2e661e28424972f 0x12f225cc4b909a1) (w 0x1a243764b9b930e 0xac44c3822a973b 0xef4208422b857a 0xd4407e8b6c973f))) (q (q (w 0x196454e4ba18d9a 0x2e8e32c822b0c2e 0x2e9630b83f50855 0x13bc278846307b1) (w 0x2ea600280eb174f 0x2dca5d5c3b30821 0x1aa43024bad8016 0xe0c25e4baf8dfe)) (q (w 0x2ece1aa8a791763 0x2d964bc800d16c9 0xe625dac137137d 0xaf45c54bb786a2) (w 0x18e437f89789717 0x1ab417a4bb98c6a 0x261c33287049777 0x16ba5dec34f0f3a)))) (q (q (q (w 0xb1c1d04bbf8faa 0xfbc1fb8b909783 0x3400587ce9723 0x3ac1d64bc392e2) (w 0x2f1e1e4842c978b 0x2f2650683dd0851 0x12ce2158a0d0965 0x2836215801d0845)) (q (w 0x13c25e5c3dd0845 0x2d5c1794bcd81d6 0x2f3e150866896af 0xba25e8c0350849) (w 0x13241d74bd38ca2 0x2ed61678bb497ab 0x1c025ebc65f14c9 0x13c5c04bd98cc2))) (q (q (w 0xedc31f85da9703 0x11941ec43b78d7e 0x11d423985f897b7 0x1fde3fb81f288eb) (w 0x14325eec2190611 0x9bc0f24bdf8b2e 0x2c3630c8b0c84df 0x10125f0c6bd1391)) (q (w 0x142602084870a12 0x102a5f1c4970b95 0x1c2c45b4be5890e 0x194079816497cf) (w 0x2fae38a88b297d3 0x2af64c3834f1579 0x22925f6c7191169 0x22825f7c1dd0e32)))))) (q (q (q (q (q (w 0x2fbc45a4bf18632 0x2c1636b8b0497df 0x1a26344868f14b9 0x1a2c3f28a1909ad) (w 0x1afc34486ed0bb6 0x2976095815e8d7f 0x228a5f5cbeb1169 0x19641154bf38632)) (q (w 0x2b945f9422b8d9e 0xe6c3ce88a10672 0xac45f78b8b06d2 0x22c45f688a50456) (w 0x2fd43698bf297eb 0xda41cd879d1142 0x2fbc45882b11716 0x228a5f9cbed114a))) (q (q (w 0xdbc1b9879d17e2 0x22c45f9839f0742 0x2fb44528beb17de 0x2fb638588b497d7) (w 0x2fae5f58bef916e 0x144c2c58039080d 0xdc5894bf18a22 0x2fce32286829627)) (q (w 0x5825fac7171169 0x14425fbc30d006e 0x1740b24bf98256 0x2fac5fa88ac97f7) (w 0x4ac513851297fb 0xd4c5968ac897ff 0x300602c83ae965b 0x58a601c487080d)))) (q (q (q (w 0x301602a81c90242 0x301e59989870735 0x592604c1151309 0xe1a605c15f006a) (w 0x2c9c2f84387879a 0x1c8c3c48216981b 0x1e262fa87088e47 0xbd4607ca7f0415)) (q (w 0x304e26184f29823 0x1c0a04bc097035d 0x1ab43c44c158ae6 0x305e36682f28f13) (w 0x17b256ccad91301 0x29a260cc6470406 0xa843b04a698d8a 0x306e26085128ec3))) (q (q (w 0x1f5a60ec3271141 0xf9428047d78772 0x308619088a2983f 0x89c332899b1605) (w 0x309601f822e9847 0xc2405e803f0f0d 0x26ec2fc47878616 0x1d9c3b84c278a02)) (q (w 0x30a626084ea8ecf 0x299a615c32b1149 0x285c38287030ec2 0x28461dc8a10985b) (w 0xb3c5ab878716d9 0x30be38a88b48f0f 0x22d434c8ac117cd 0x2ff441b83211146))))) (q (q (q (q (w 0x22da618cbf5115a 0x2f842b985810fe6 0x34c61888ab0216 0x73c42d88770aba) (w 0x30bc4598af303ae 0x22d45fa88ad1162 0xc8445186cd1152 0x22da43bcbfd106e)) (q (w 0x1e743b0870b1676 0x22d419088a310ee 0x20dc45886970d3e 0x34c4e4487797fa) (w 0x2f427788a90aba 0x1c04455813d0d56 0x73c2b985b30b1a 0x30b40838761044a))) (q (q (w 0x6543698b0315de 0x21dc5fa88ad15ee 0x1ae41a8885b069e 0x228c1b582cf116a) (w 0x1e745fe88370642 0xf2c27548a99162 0x22a45f748ab8a4a 0x26445128aa09153)) (q (w 0xdbc36987869167 0x21dc5fe88371842 0x1e1e45a8be71152 0x29d243bc293045d) (w 0x129c34148a9967a 0x20dc3c38c1c9393 0xd54527478797fa 0x20dc3c38c2a949f)))) (q (q (q (w 0x170a550cbfd0f0f 0x172a57bc58b092e 0x2f9e28f8b3d894e 0x2c061cc8b6f1601) (w 0xe841cd833f141d 0x2ff62ea86b497df 0x3076275802709dd 0x2dca524c0631491)) (q (w 0x308617782f305a6 0x30ae069855709b1 0x6ba617c6610e09 0x248a618c7050546) (w 0x149c4d74c338e2e 0x129c28f85c2986b 0x3ec1e684ec986f 0x144434b84ee9873))) (q (q (w 0x30f618d88f29877 0xbba61fc3f10c09 0x196437f4c4183fa 0x1c644914c438d9e) (w 0x95e36a8256988b 0x197c623c5910e09 0x2fbe5f782ee9893 0x22fa5f1c58b17c5)) (q (w 0x72c0ba48bf8d96 0x1b54289417583a2 0x313613e82089897 0x57a627c2c313f9) (w 0x1b40b04c518396 0x272e36a89ca98a7 0x5da62ac3cb09e1 0x167c3824c578676))))))))) (q (q (q (q (q (q (q (q (w 0x28345e5459f8cbe 0x144424385129797 0x316e0ee815e98b3 0x31760e4806902b9) (w 0x317e277846309e1 0x1c0a5c7cb8f09dd 0x13b21a0c341067e 0x1e5c2084c618ace)) (q (w 0x1434020851098c7 0x319e1fe850e98cb 0x171a634c03f0a25 0x2f3c3814c6b83a6) (w 0x15c1284bcf8dfe 0x31563648c5498db 0x1c12637c4990859 0x1aac6324c718cbe))) (q (q (w 0x7742e34c738d42 0x276e2c789da98eb 0x236263bc3511881 0x16542e44c798642) (w 0x2ccc16189f498f7 0x1c2c45e891f124e 0xc7c18c8beb0e2a 0x30f448d81dd1246)) (q (w 0x22f646c8c79107e 0x3cc011818d1081 0x17c42f6846507ae 0x13b246cc6cb03fa) (w 0x3224fac0f70796 0x47c07182d30992 0x30f62c685c297d7 0xe7a63cc4c509dd)))) (q (q (q (w 0x19fa63ec24b0532 0x4a46334c7f852a 0x1936141864c98cf 0x3152640c7151245) (w 0x1b842a64c83898a 0x120c3824c858b0e 0x7742e54c878902 0x322e2638c649913)) (q (w 0x1a02646c4c91395 0xf2c2114c8f8932 0x32461f784990c3a 0x1432649c2330c51) (w 0x110429f8c95880e 0x244a64bcc5f0ade 0x22f645e89139866 0x30ce0e880ef031d))) (q (q (w 0x28024fac52913e9 0x30a2500c0f70a3a 0x131c2884c298796 0x326e16b830c9933) (w 0x1abc2f88c4d0bd5 0x129c2164c4d8d3a 0x327e110824e993b 0x2e2c16182d515c9)) (q (w 0x1b4c1b7839f0456 0x246c491870b124e 0x3114479491b917a 0x320448f891b1247) (w 0x246c0ee89229237 0x247e0728c829237 0x49c491c05902c5 0x244e48d891295cb))))) (q (q (q (q (w 0xc4248dc12717ed 0xdbc1834bf78db2 0x3206110830c988b 0x320e07b86cd05e9) (w 0x328600e802702c1 0x1b6401b803917fd 0x328e21d85a497ff 0xbd2547c6d9151d)) (q (w 0xbd2652c2cf0d96 0x329e36581fd01c6 0x14ac654c06d02c5 0x32b62c686fe9957) (w 0x93a657c1fd1949 0xf72658c61b00ce 0x32ce2118a0d08ca 0x2f5e21b849b17ad))) (q (q (w 0x143c288840117a9 0xb441784bd58daa 0xaa44ef4cb583fa 0x874156825093bf) (w 0x32e636b8308996f 0x10b424480390815 0x139c1ee4cbb8846 0x1b3c3024cbd804e)) (q (w 0x2e0e36a8b82997f 0x183252bc6d714ad 0x79a660c6590d9e 0x17f62fc85fd051a) (w 0x1cc2661c5d50c15 0x1fea662c0d101be 0x2144003800b001a 0x13140758732998f)))) (q (q (q (w 0x125c24f800a9993 0x333619b82669997 0x2f0e4b880071785 0x2f7a614c6c91851) (w 0x5925efc6d1098e 0x143a667c06d0a52 0x330a668c12b0a42 0x159c4e94cc38c2a)) (q (w 0x334e357869b13a7 0x2b2459686ad15dd 0x2cb6369836f0736 0x140254dc4b71535) (w 0x26ee1f289831376 0x335617980bd0f09 0x1e1466bc0f3169d 0x33661678127023a))) (q (q (w 0x2f7266dc2750491 0x4ac2894cdd86d6 0x1b3407f892499bf 0x27c609c89f0924b) (w 0x20d2670c7191125 0x1c5c44b4ce3865a 0x33462c68cd099cb 0xbc2673c21f0f09)) (q (w 0x226410c823b0f3a 0x227c38c88931606 0x226a674c2cf0e16 0xcb44464ceb8e2a) (w 0x1b2c66c883519d2 0x227c38c8893032a 0x2d5c66a4cd98e16 0x20d40ee8ce499ab)))))) (q (q (q (q (q (w 0x89c3138303065a 0xb3c58188990f3a 0x1c2c44f87191126 0x8ba66cc88d19b2) (w 0x1a64581872b0c06 0x2c0c01f8cd919aa 0x1c644498195059e 0x7ba117c70b113e)) (q (w 0x2c0c1178219047e 0x227c38c889306de 0x227416788990e16 0x49c08e878483df) (w 0x8fe3898892845f 0x1b4c44f870b1139 0x8643ce8ce099ab 0x18c177824f113a))) (q (q (w 0x226411780f303f6 0x9d4666422f83de 0x7ec03182ef04a6 0x338444e4cd99132) (w 0x22641778ce18f3a 0x339666a822f0f6a 0xcfc063869d0191 0x7d40a7826706ca)) (q (w 0x226466c878519ca 0x87c18787b503de 0x3354167822f061a 0x38c0798784867f) (w 0x8bc186821f067e 0x227a117c2cf19aa 0x1c2c44f433f847e 0x1c6444981950f6b)))) (q (q (q (w 0x641274cd9913a 0x285c19f4ce583f6 0xbb417381f51152 0x1e1401a824f04a2) (w 0x7bc44c830119ca 0x1c6444e42ed817a 0xb0c675889c867f 0x64129832b1126)) (q (w 0xc2401f878503f6 0xb3c66c80bd05da 0xbb6117883503de 0x224c161870f1135) (w 0x1e1401a82510e26 0x7bc05e830519ca 0x7be17686d3113e 0x1c3c44d82c31601))) (q (q (w 0x227c44c82e703ea 0x28523c2c2ed0da6 0xbc43ce88a986d6 0x1a5c16788990f0a) (w 0x227c11f81ef05da 0x4f20f7c2ed0da6 0x20d211fc21f018a 0x339a117c22f0656)) (q (w 0xd0c1878309018a 0x7ec0fa826706ca 0xbcc17786970d32 0x7bc16788990f3a) (w 0x1ed20f7c22f1126 0x22740f782191606 0x7be167822f1126 0x2bba117c5291351))))) (q (q (q (q (w 0xb3c38b889703ba 0x224a176ccd5113a 0x223441a82ed0652 0x7bc446832d03de) (w 0x89e1138ada85db 0x33823c2c1dd15e5 0x226a176c2ed1132 0x1c5444988970f0a)) (q (w 0x227444c87190e2e 0x7bc4468ce305da 0xbb65ff816283df 0x22423c2c6b305e9) (w 0xe6a0f7c1ef0642 0x146c62a47b58396 0x7d41254adb8982 0x2ffe38a889c9603))) (q (q (w 0x33560ee80f7199d 0x29b223cc4c508f1 0xd2465a4cd98cb2 0x261c2814ce18d96) (w 0x140e6038b330f3a 0x1c5c44f889703ba 0x22645ff889b0e16 0x224c0f78835113a)) (q (w 0xdbc51d41ef867e 0x227c44d81dd1133 0x1c5c3858715112e 0x49c02b815c912f) (w 0x1b241e584f29137 0x15a40eb85cc913f 0x323a5ffc4a70a4a 0x7dc1294c078cbe)))) (q (q (q (w 0x224444b8834991f 0xc9418c8327111a 0xcfc44981ef111e 0xcfe16a830883df) (w 0x2a4241ac52b13cd 0x1b4296488d8a56 0x1732296c15f02ba 0x14942e6488f8902)) (q (w 0x1b5c1134891894e 0x7be0f7889c844f 0x3232449c06302c9 0x12b42e54897823e) (w 0x20fa4f3c1db113b 0xea40f5483f9226 0xea6236864c83d7 0x276a326c4631979))) (q (q (w 0x146c61449138a3e 0x247e294891e93b7 0x334a500c6cd1401 0x148c44b4a918a4a) (w 0x2036292880c912f 0x293a586c6cf1619 0x1b244554a4f8d96 0x27c636c89f09157)) (q (w 0x30ca614c619196d 0x146c6484c3386a2 0x32463658cb4991b 0x2bda5d4c6cd1751) (w 0x110c5eb4af78a3e 0x195e001865697af 0x2e8a56ec0f715b9 0x1b043ef4ba38d9e))))))) (q (q (q (q (q (q (w 0x1a1634286888fbf 0x308a344c2a918f9 0x7445964c238dae 0xf0606d83c0965b) (w 0x2362616c6d31859 0x11042d348d98c3e 0x1a8c30645a38b46 0xca455045a78c12)) (q (w 0x18261698ca68653 0x2a6a306c4c51751 0x16c32b4a9b8d8a 0x2e8e21e8ba28caf) (w 0x308a3efc5590fbd 0x9c5e44ba986fe 0x2f455c4bc98852 0x2eb60068bac9573))) (q (q (w 0xf942fc8b5d09f5 0x1fac3db86990d2e 0x294e52984d09847 0x13fa391c1ef0e45) (w 0x4261f284bf0212 0x171c2e484a70a61 0xa42f383d898fb 0x1b345178ca798be)) (q (w 0x15c1d74cb581ee 0x32de359801b1026 0x17442fcc3e50bf1 0x334e385897c997b) (w 0x170a671cb3912f6 0x2222672c4a70a4a 0x2154477897f15d6 0x87c1274ce791a6)))) (q (q (q (w 0x1c5c4bf4ce980ae 0x33b618f88f099d7 0x33be094811f0f85 0x23c2678c71b12f9) (w 0xc8442b4cf38642 0x24001810499eb 0x1d1c3e5858299ef 0x33e61f284fe8f97)) (q (w 0x13ba5e2c0ff1789 0x105e5e284f3082e 0x33ee36884c70a2d 0x1c8c21a855109a1) (w 0x2fea67ec1ef0e62 0x38c0af4bfb81e6 0x261c6174cff823e 0x320a680c34f0f3a))) (q (q (w 0x303e07b86cd181e 0x168e0e587010b45 0x574681c1071375 0x168e2b989450b46) (w 0x1b34500851d192d 0x72c1cf4d0581ee 0x1df44ae82ff1102 0x168c1f289830e12)) (q (w 0xa644a98d05128a 0x924108821d053a 0x238c497879d13be 0x1a9c031895712a2) (w 0xd4416882cf0d5a 0x8bc07b81fb05de 0x5922d1c9250d66 0x325a682c52703ba))))) (q (q (q (q (w 0x8d4124879d043a 0x2e3c0e58395088e 0x1b340b28c1d02c2 0xb3c35380630006) (w 0x3dc0fd82ef06a2 0x325e49286b3045e 0x137c015846b010d 0x2534386894e9a0f)) (q (w 0x239417f88829a13 0x2a043f7898312ca 0xbfe1f2840f0f2e 0xbfc4b6870d12dd) (w 0x19fc2478d091712 0x87414e87010c4a 0x1c2c5b242ff8422 0x110c22387010e1b))) (q (q (w 0xbfc3ce8ac70c6a 0xecc1ea83d30c9e 0x9241298d0709e6 0x7640e58391072a) (w 0x1ab435380630d9a 0xbbc1a8834f059e 0x1acc11780f703f6 0x338a17fc51d124a)) (q (w 0xe7c38088838586 0xdd457f83669713 0x341e14e824886cf 0x342631a879d13be) (w 0x342435686a71711 0xb3c11a836705a2 0x7ec177834f124a 0xac30f83a89713)))) (q (q (q (w 0xea61ea8a070be6 0x168c17f8b8902b9 0x2c9c64b851d0752 0x1b34001806303f6) (w 0x15bc27942ff81ee 0x10e422283ab0753 0x2e261ec84f28b47 0x25ea64bc70b19e1)) (q (w 0x325e64b8cf18e36 0x33c2685c71b12e1 0x1c444bf4d0d8e2e 0x34464ba85031a1f) (w 0x344e0a98d0d0e2e 0x92410d8717158d 0x168c02b815d072a 0x18240fe82f50d66))) (q (q (w 0xd4417f80f70d9a 0x12bc33f4d159a26 0x1e7421e84430c66 0x94c111821b0c4a) (w 0x34240ec83950492 0xb4c2d1805702ba 0x3dc36682f50d66 0xd441a4852905fe)) (q (w 0x5741c887008887 0x1a942628979196e 0xf642b784f30e16 0x18d421e844712ea) (w 0x14a407b86cd0c72 0x1c5c6874d0986a2 0x100a68cc7011a2f 0xa8c02286010912)))))) (q (q (q (q (q (w 0xebc10d8c6d1a32 0x112300c6a50d56 0x198e15186630806 0x168421d853f1711) (w 0x34643828d169a33 0x189433182a5012a 0x343204ac21b0d9a 0x86c63680951852)) (q (w 0x14a436686010b46 0x277c3ce83510a3a 0x110c1a482ff1a12 0x5741c881cb1a2a) (w 0x2e2204ac0f71a26 0x33240bb843b0a8a 0x72c04a8601898a 0xbfc07b86cd02ba))) (q (q (w 0x344c1a883490a52 0x1b3430040959a2a 0x1b3465b85a28c03 0xf641d44b8981ee) (w 0x2e2435b86008753 0x277c04a815b00ae 0x344c68a84431a12 0x3dc1a7834906a2)) (q (w 0x325a04ac52905fe 0x98c1548399130e 0x325e07b82ef03ea 0xb4464b8d0b04cd) (w 0xbbc0fa86cd05e6 0x25d264bc0f7012a 0x11041d44cb78e2e 0x11420183a9886e)))) (q (q (q (w 0x56c14f8c290b46 0xe6439581d102a6 0xb0c65b826713ca 0xb4c16881f5192e) (w 0x310417982ef0d66 0xbfc07b86cd012a 0x256a04ac51d0a52 0x325e4ae84038e16)) (q (w 0x277c1cc8957130e 0xbcc17782d103ea 0x2544ab80f70d9a 0x130c33385a09a13) (w 0x342e35a87010e06 0xd3c5de84bd0c49 0xea61d48d18977b 0xea435586af1a15))) (q (q (w 0x1e741a886cd177a 0x18943318704977b 0x2ef435286cf0752 0x86c636870b12ba) (w 0x110c30082e31006 0x14a417f80f70d9a 0x256c3ce83510a3a 0x2544ab834913be)) (q (w 0x56c0a98d090722 0x110e10d82488753 0xea430481fd1006 0x277c3ce82ff02b6) (w 0x2544ab8d090692 0x1806385895c8753 0xd3c1d4839f130e 0x34241a489df12b6))))) (q (q (q (q (w 0x200a1d4c09512ae 0xd3c35b4d0b823a 0xea40e5834913be 0x25604a89571a12) (w 0x333c40186090c19 0x25621d4c0f71816 0x257468086b78e2a 0x256c5c7853f0e16)) (q (w 0xb4c2628add05e6 0x255c07b86cd0012 0xbfc04a83a903a2 0x340633086b6999f) (w 0xe441ca895b054a 0x282a684c9570f3a 0xbbc16881f513be 0x255c3668d0905e6))) (q (q (w 0x58401f803b0752 0x200c04a80f700ae 0xee64b82ff199e 0xbfc1288c6d1711) (w 0x5921d4c1fd06a2 0x1832505c3950486 0x7f412883a900da 0xea607b80951416)) (q (w 0x99a259c40b0965 0x111c02b89df0886 0x1acc1698b8f0b46 0xbd41a7834906a2) (w 0xbfc07b86cd05de 0xebc2d14443812a 0x87453684b28b47 0x111c2208267053a)))) (q (q (q (w 0x1314306811f171e 0xbfc36683490b46 0x8ec11b81f503fa 0xfc0b281d9147a) (w 0x3dc221823902c2 0x2ca45a344b3812a 0xfc25982f31842 0x8e40b281610396)) (q (w 0x110c04a80f70d9a 0xe644c38ce28967 0x7d45c7844713be 0x7f41ec8a4305a2) (w 0x302c0e884b318be 0x1acc27883ab00ae 0xbfc17982d3012a 0x282e36680f70886))) (q (q (w 0x1c5c4ba8bbd12fd 0x290c65a86a50e22 0xec17f81291a1a 0xe440e581fd05c6) (w 0xea4122816102ca 0x3dc22184b31416 0x290c68642e3812a 0x91417185a30c1a)) (q (w 0x12cc50583510752 0x25401d844303fa 0xee07b86cd05fe 0x1b3c30786351569) (w 0x91644785c6812b 0xb8e368858d0a2d 0xbfe251856b0b91 0x33321d4c2211605)))))))) (q (q (q (q (q (q (q (w 0x6340c7829f04fe 0x18320c6c1ad0356 0x143a0d5c0eb117e 0x143a14fc03f0086) (w 0x2ada221c0350072 0xb32259c6d507ea 0x32a455042cd8f1a 0x13ca2d1c52b0022)) (q (w 0x1dca3c6c69b0d5e 0x7bc000477383de 0x1c9e0f787268003 0x1cc225dc1ef0975) (w 0x7bc394473183de 0x1cbe0f7872e8e53 0x245212cc1ef04b1 0x7bc662488f83de))) (q (q (w 0x22fe29f85a083df 0x20b22d2c53f0b49 0x2842248c9350922 0x2c40149158ba2) (w 0x282e4ab800d000e 0x1fea508c7310869 0x2ad61788b0f05a6 0x1a12569cac915a5)) (q (w 0x1cec2ecc2e10bb2 0x135c3d987a90e72 0x1a442ec44d78d86 0x4c428845d98d86) (w 0x92a342c4c90db2 0x2a82348c2510036 0x2b5c2ed46c3955a 0x2a3e0958a8e955b)))) (q (q (q (w 0x2b5e5ea84070a1d 0x1745ac807f0159 0x81610285ee815b 0x296208cc7270231) (w 0x296618388db0432 0x24225acca170e11 0x32025c4c71d0e2a 0x14a42764bbd8dae)) (q (w 0x1092636c3cd01ea 0x32061e684ed0032 0x23aa65ac71512e1 0x18443034cc58632) (w 0x30843598a2e999b 0x1b3407b8c0b05e6 0x255c00888b0999f 0x1c544b887170586))) (q (q (w 0x15cc60488849163 0x25e45dc899106ea 0x25c63d5870b0f52 0x592458c8b112e9) (w 0x23aa5dcc163017a 0x30941854d098642 0x8bc6074c258612 0x344e07a8d04845f)) (q (w 0xf942074d1580ca 0x335666a803a9a33 0xb3268dc6cf0e01 0x9c1eb42cd8e62) (w 0x34760088aa087af 0x58268fc0e50759 0x25d2690c11f01ca 0x2fc1d64d238e32))))) (q (q (q (q (w 0xb3c6074027804e 0x289e5138510817f 0x13ca607c123060d 0xb3c1844b099612) (w 0x18e43688cac9a4b 0x1a7c1844cad8c6a 0x2b661f28ad89a4f 0x22c4691cd231209)) (q (w 0x1a5c35382f09163 0x31a60218c689a53 0x2b664c88a2515b1 0x1dba695c043080d) (w 0x103a3b7c5fd0e5e 0x57a53ec5db14fa 0x1ffc5ea4d2d81e2 0x58a697c1cd024a))) (q (q (w 0xecc576405580aa 0x18e4369872495db 0x2bfc68487258c6a 0x176a57fc851120a) (w 0x1712137c5df04de 0x34262b4858f0a32 0x12e61dc85510971 0xd8c27c810d0bf9)) (q (w 0xcac57f43638ba2 0x1b4438044f990a2 0xdb61b6839e90a3 0x17ba07dc0fb1515) (w 0x25a220cc41b0832 0x1ae44b884f50d9e 0x19fc65a441b8aba 0x22c431986350b6a)))) (q (q (q (w 0x7b454d89d88b6b 0x1a9c36782f512d2 0x32c2da86ff0d2e 0x24c449e8d1d0836) (w 0x18d431c852b0a4e 0xe7c4ba826504c6 0x23ac4fe8885022a 0xe841a8886f0e4a)) (q (w 0x98e27c81dd1162 0x15c435a86fb0b8d 0x3dc17582e50996 0x111c21e863901c6) (w 0x294a132c4f90c6e 0x15742e682e5891e 0x24f42b883b9096e 0x182449881ab12be))) (q (q (w 0x4fc0238d1d111a 0x994605815f02ca 0xe841a8886f04c6 0x1c9435c89fd073e) (w 0x10f4691897503ba 0x255c27c88b1088e 0x98e27b891d12f2 0x98c46783231209)) (q (w 0x9943928cc484cb 0x98c467891d12f2 0x98c656894884c7 0x98e4ab891d12f2) (w 0x98a132c52318a5 0x148c6544263996e 0x106e0e88d2c85d7 0x157a21ec3b91379)))))) (q (q (q (q (q (w 0x14ba223c7490f8e 0x132e2148427094e 0x21d442f819510c1 0x158c2b5833089f3) (w 0x16d61968aa08ad7 0x2202319c70b1215 0xe6a31ac1c503ae 0x18de1a881d706de)) (q (w 0x21a4472895112ca 0x21d43f988708c73 0x26fc46a46b590be 0x1c6445d46fb90f2) (w 0x1b5c369896e8e4b 0x1cbc0f44749861a 0x2e4c1a984bc83d3 0x1f1e38b88d28e5f))) (q (q (w 0x108a437c263029d 0x22c630b8885894e 0x2d32467c71d11a1 0x1643d148eb86aa) (w 0x3bc1a88b4c920b 0xeec1f08a10923b 0x25fc4fe88888777 0x24760e8891c9263)) (q (w 0x21ca49ec36f0615 0xb3c4c64949923a 0x255e1c584f911de 0x219c4afc55d12b5) (w 0x21242a7891d12d3 0x65464b491d8b6a 0x24744b8cbe1020e 0x26344b449758bae)))) (q (q (q (w 0x25444b882cf0d96 0x212447e88e312ea 0x21524b4c5b5118e 0x234c4a4c9091292) (w 0x65447749718aae 0x234c484897592fe 0x1c444dec10712f3 0x3a4eccbe10e2e)) (q (w 0x26345ab80e3024e 0x1b2c1678b6d12ae 0x1c444a4885511de 0x153c2da890916ee) (w 0xc7c4b485570aaa 0x99a4a4c0110652 0x98c185836506d6 0x15544a488d292af))) (q (q (w 0x44194831f12d2 0xca418f896913b2 0x156c50849498022 0x27522a9c0db0aa6) (w 0x17242e3848f082a 0xb3c514496991fa 0x1c6453988ef13b3 0x23bc4ec897e9423)) (q (w 0x1bd438783c294a7 0x1ee21e1c4330dbe 0x4420146f58e26 0x175465f47b98e22) (w 0x24f2545c6110cb2 0xc944a44aff8da6 0x2e4e41a8934969b 0x285a656c1dd0b99))))) (q (q (q (q (w 0x15443b84a1784c6 0x2bfc47f45518ab2 0x2cb447f4cb591ca 0x98c472884b10d2) (w 0x22ec4ec88d6996f 0x121c643842493b3 0x29a42d083b3125e 0x5440a9854909a2)) (q (w 0x2d144e08951123a 0x1edc5a783030fe6 0x1c544c2880312b2 0x256c0838127023a) (w 0x2bac1b78195059e 0x257447188fd118e 0xc9419480111092 0x16d425b84f70d7a))) (q (q (w 0x98c5a680cb0f72 0x29a45c68552923b 0x154e25b83e10772 0x217248ec31f1239) (w 0x81c3d144f989f2 0x25d46528127023a 0x2154469896311de 0x1c7c18f87171212)) (q (w 0x16d419289490196 0x1a4a4a4c91d0f72 0x21d4478897d03a2 0x25c2575c26310ae) (w 0x25d446949718a9e 0x123c2438424969b 0x54c2a485af0b42 0xc0c3f98b450362)))) (q (q (q (w 0x49c08e87a300ca 0x24d40c9836f059e 0x234c4bd8ce711de 0xecc484885512fe) (w 0x27043e98a6909a2 0x41c4c287b71322 0x16ac25b84f712f2 0x1c6c13185d712e2)) (q (w 0x24743dc85b50d7a 0xc7c19483251292 0xeea3dcc91d0e2e 0x2cf21dac3b507ce) (w 0x73442c43bb8a56 0x23b45968870923b 0x98c429897d120e 0x25c6575890a9293))) (q (q (w 0x21544778b2d10e5 0x25e6131897f1212 0x346a59eccb712c9 0x287c1dd4b8d8cb2) (w 0x20f443088fd11ee 0x175432c8ccc996f 0xdbc3814cc58d9e 0x238c47e8ccd8da6)) (q (w 0x212463e88529a47 0x34c609388029a5b 0x1cb2699c01112b5 0x339a396c167021e) (w 0x16d469985770aea 0x1e8a699c3250f72 0x53c08e8d35824e 0x1b2c1678b4f14fe))))))) (q (q (q (q (q (q (w 0x21544b188ef12fe 0x17aa0a7c26311a6 0x18442f54d378d46 0x541da82cc9a73) (w 0x77455e839a876b 0x175469c4d3b84c6 0x261e13189869a73 0x28da133c26304cd)) (q (w 0x98c1f64a3784c6 0x29b61318a6c87db 0x1e7253cc26314f1 0x98c564479d84c6) (w 0x29961318a649593 0xc0a3acc2630eb1 0x98c507430384c6 0x2bce1318af2941f))) (q (q (w 0x2cda3adc2630eb5 0x98c0634b3784c6 0x2a8e1318aa2818f 0x273a46dc26311b5) (w 0x98c00349cf84c6 0x2a9e1318aa6800f 0x32005c2630015 0x98c44a400d84c6)) (q (w 0x2e6e1318b9a912b 0x2af25d9c2631765 0x98c5c54abd84c6 0x140e13185029717) (w 0x1a4a115c2630455 0x98c5c8469384c6 0x30b61318c2c9723 0x2cb25f7c26317dd)))) (q (q (q (w 0x98c4ef4b2d84c6 0x332e1318cca93bf 0x2eb20c6c2630319 0x98c66c4bad84c6) (w 0x2b4e1318ad299b3 0x2b25acc26316b1 0x98c53b40ad84c6 0x98e1318a5894ef)) (q (w 0x34c252cc3bb11a1 0x2dc08c4d31823a 0x1e7417740b7907e 0xe6c3328ac68233) (w 0x1e8a69ec3750e0a 0xa5c3ce4d3f8236 0x35060ee8d3b073e 0x20ca6a1c3510735))) (q (q (w 0x35164d98849039e 0x351e47187f312b1 0x1b4c1b78aef1849 0x7744334d49859e) (w 0x35043824d4b83a2 0x1c546964d41957a 0x353e00388049a9b 0x231c47e8d4712b9)) (q (w 0x29bc50d8a589a8f 0x19644764a599072 0x1c5468e8d469aa3 0x15cc19287170e16) (w 0x2d623dcc2330f72 0xd5453c8d538ec2 0x3bc17a82ef0d32 0x238c43386d3059e))))) (q (q (q (q (w 0x355642488c712ba 0x1ee26abc3bb11d9 0x32dc48347b98e32 0x1ee618f87b8996f) (w 0x1ee63dc82331a65 0x22244bf8d3d12d9 0x1ee618f87b89a67 0x34f6003800d0fb1)) (q (w 0x2d926acc00d0f45 0x1f6a6adc49f092e 0x1f6e003800d0016 0x21523c3c7b90f0d) (w 0x1fcc4774d5d8e2e 0x357e38b8d0d16c6 0x239c48087f312d5 0x186432c8bae9ac3))) (q (q (w 0xb3c1d44d638d9e 0x357e2b98d5e9acb 0x33aa6b3c7171111 0x19843ce4d5f9abe) (w 0x35ae1908d5c9ad3 0x1e741cd4d5f9abe 0xdd416786d315de 0x215c419883b1a8a)) (q (w 0x50c27f4aef907a 0x11f44d687ef0f7a 0x2dac1df87cb08ee 0x1af425b84d309a2) (w 0x18f431f87208287 0xe943e583bf0bb6 0x1db440f836309fe 0x12dc2c187cd0f02)))) (q (q (q (w 0xd8e2e887b90d7a 0xd8c23b847d1359 0x1ebc4c88a250fc6 0x350a0a1c1430f52) (w 0x1c121b1c1c706ea 0x11de5af8d651aa2 0x2a3416783811971 0x358423b887d11ae)) (q (w 0x2e244d58d3288ef 0x1ee423bc4770e2a 0xdb20a1c5730286 0x217c438847d8586) (w 0x27921b1c363039e 0x2164443863506a2 0x27ec616436386c6 0x218416786d31766))) (q (q (w 0xd8c43e88d7120e 0x28ea1b1c0cb01a6 0x2c0c43d88ed039e 0x1c1432885fb0422) (w 0x8445e9458396be 0x1b4c1c083090e0a 0xb2c2c1887d11ae 0x134c3d48a250e76)) (q (w 0x174435e84b706c6 0x2b1a1b1c2d91a8e 0xdb41cd85838552 0x26ac44488ef16be) (w 0x11dc1b187151712 0x15cc3dc81430a76 0xd8e1818ce28287 0x2574445890b039e)))))) (q (q (q (q (q (w 0x1e1c577814311e2 0xd244ef41439abe 0xdd41cf839b08ef 0x20f442b88331a8a) (w 0x357c0a183210a77 0x1a6453a41438f0e 0x30b466681f5069e 0x8545684635859e)) (q (w 0x1a04394865107d6 0xefc25386230ee2 0x29a426880cf1086 0x1e1c35e84b709a6) (w 0x59c05d4215907e 0xefc3b88729019e 0x1f8c27f85db07d6 0x1ecc3d487af1322))) (q (q (w 0x1b9c37283c1042a 0x4542e884b70d1a 0x85205dc6bd107e 0x1af425b84d301b6) (w 0x188c3288680842b 0xbf442182e9094e 0x2644512873b19f2 0x174405d82150f52)) (q (w 0x4543c386bd096e 0x2a743708cc68177 0x186432c8bd70dfe 0x208405d884d0d9e) (w 0x6c40eb81df1062 0x21542eb82c30a06 0x2c443c386351076 0x2ee41e88551092)))) (q (q (q (w 0x193a10ac63511d9 0x1a0c2138a3908ca 0xbf616184a70c46 0xefe1a881d713c9) (w 0x209431ec1df1139 0xbf446e8531009e 0x11c4c884ff07be 0x6cc269874f0f52)) (q (w 0x1fcc1df86b501a6 0x13dc2668d47042a 0x42c16c86bd096e 0x18fe38a895a8a63) (w 0x175c2988635163d 0xbba346c7870176 0x1b9e06580d314f6 0x1a04125865115bd))) (q (q (w 0x13d447b84a70c46 0x134c3d48a250ba2 0x330239dc4b70d7a 0x1e06110876d8c32) (w 0x13fc1ef873b1ac2 0x1b9c26987a91322 0x30b412d81f50572 0xb3c35e84b7120e)) (q (w 0x23f45c486e791ae 0x2ec08583210d1a 0x15fc2bb87870ae6 0x13fa05dc1430af6) (w 0x24dc4c882fd07be 0x134c023804f0f52 0x77c069874f105e 0xefc18186b50362))))) (q (q (q (q (w 0x215c35e84b712fa 0x42c1908b3911e2 0x2ec42b895d1216 0x175c2b981430aee) (w 0xc9c46940bb8f0e 0x2ec6ae87170287 0x1cee37189de8d1b 0x35143e5cccd073e)) (q (w 0x28ec46847cd9076 0x21e44638715039e 0x2d7c3e6832711a6 0xc6441c47cd8f0e) (w 0x2ec2b987cd0642 0xc9c41e468d8d1a 0xc9c42b47cd9176 0x2704363481f91aa))) (q (q (w 0x2b4c17488310fd6 0x1d844ef884d0422 0x1b8c32883a91606 0xdbc66687050d5a) (w 0x20e418c883b0da6 0x1f343c388551092 0xaa4564482f896e 0x22761b7839f0736)) (q (w 0x22e44638adf83ae 0xba2577c0d714d6 0x194458188cb0422 0x234438286ad0cb2) (w 0x22e438a836f199a 0x1ea4512832711a6 0x20bc1908aef09a6 0x1f3440f868d0aee)))) (q (q (q (w 0x1af425b87870176 0x1ee45fa40bb8ae6 0x2224627897a8d1b 0x1a34417c71b0e2e) (w 0x3504456468d8176 0x2c7e281895895df 0xdd44fe84770f69 0x160c3da4477910e)) (q (w 0x1c54444893106ea 0x3514550850308ee 0x2ec0a087b90d1a 0x256c446893488ef) (w 0x1ed618c89788b07 0x24c643c8c4f11a1 0x221c47686d3166d 0xe7c15482c3056a))) (q (q (w 0x2a84498831916be 0x17d450448878f72 0x1c1416081230caa 0xc641ba89fd11de) (w 0x1c54469888912b6 0x1a346a28aa1110e 0x5042b987b908ee 0x32f448044778176)) (q (w 0x29fa2fac6510cb2 0x1d2c37f86970d4e 0xdec13381f505de 0x28942fa87050706) (w 0x241c47b8a690f52 0x229425b8715111a 0x32ac1cd0f72 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1843241),(11,126033025614159698469126149),(19,896324638145159302),(29,8265100717857529208985),(42,7969714099905612619911),(68,887303695062114436),(70,131954281259072),(74,77077544414117043620905126),(75,4503205020737253030085446568378502),(86,477901076598062975933941399685),(91,16321605477540953281576964),(93,3083238252685214710252367208161344),(95,68916630855267512113897604),(99,628947897897755379059177734292),(124,846776247090651269),(125,8449599696438547423365),(129,954848893111279751),(132,12618036865012607426579),(140,869294245563105428),(161,12080611353),(167,44734904463749187270770712),(182,47525620721578901624694724067850338318),(186,8043649699386536173714),(190,16783410208714565355257269412828520470),(193,837758051981418645),(198,4503239673990855957787666187206804),(202,1148524020133961878),(206,1949548364349539699473732258543848147249860582330306052114),(213,7969952816526467080339),(242,10773132750418941878276),(243,10846928735012546469894),(244,163425616602537183589726994436),(245,224307217989731),(247,15089819494550180372486),(249,13503584177088541343790),(258,8707908163811694452869),(266,631421963775944480921303777334),(267,11953940561512800755716),(275,8781695141208258961583),(277,1148550411634352305),(279,564565040962565718358415966361),(282,963870386419851397),(287,529893651406141811864989008023),(290,1013430876934627488),(299,8781695141208057897161),(300,1783483730447679532),(303,72846562326915467196104877),(305,9408695262137929769110),(306,7933005268139210096788),(307,12483674284),(311,7221260810945512785523048309915652),(328,130870278536229392593764366),(335,999917878961823879),(358,252563344724350999821138575364),(369,9408852905719624155286),(370,517493998664641539769660637192),(372,1612349146651205670),(373,7933005268139679883414),(374,65289927183388373549236359),(375,103366241058964),(380,99517413433477),(382,4888625283147460541836005117075592),(383,8892344075503711551645),(385,1085473625350774944),(387,104465886920854),(391,1107989974220185750),(404,1376321),(408,981897982156210240),(410,128150638163960843855085594),(415,1107989974488637606),(416,1148553159809392795),(427,105565801316508),(430,9002984003701568995476),(432,8302025743848334500000),(433,1144020420506591392),(435,106115691282591),(438,869295345208918175),(440,7969862721992052097160),(451,7859218307238809895077),(459,7121289989798958989471),(468,9408879915220948369577),(469,108311694327940),(470,109411205955716),(471,116008275722372),(472,124804368744580),(474,1182078345683406502083690742530483288358928390),(475,13134644785966536564809),(477,8892344075503443116185),(479,8892344059559182409885),(480,2048751176628746425861783922286597),(481,945896811412457682159788343342),(491,954875284611965077),(492,1026932878649892996),(493,1026937276696404133),(494,1026937276964839556),(502,1040435979809554582),(508,72846304040972138493051015),(513,15033426016),(514,963883583378350214),(515,1035941177416278150),(516,1035945575462789254),(517,1035945575865442438),(523,604181237950603220591672991878),(524,8707894637619850805385),(525,7969952812676565639318),(538,15053020595190753755202),(540,112709740839044),(542,107598678045237394344058916),(543,113809252466820),(545,999917878961578119),(546,120406322233476),(547,2515281263158786803703400460992540),(548,569517707998579924663146971289),(555,13134604253569554685988),(563,65289669037080275546341511),(570,1612345298024800335),(571,347120084440601627705397118983756770181150),(572,7969952817076222886035),(574,8892199938872743035039),(584,900799098633592913),(585,8191178623676855869590),(601,8523409192380991725769),(604,102763306875734995457712201),(605,262468981064678267941168398340),(606,9408947495606255337644),(613,4888635183343634662821144357437576),(619,170161456236156128327495548679529095905300),(620,1531274456545656852),(630,990910679573102740),(634,287233222348656069942127542292),(636,47153641555681391724101660),(641,1148550409084117152),(644,122608969900183),(647,999917878962077846),(650,1013428127551529110),(662,554661822953380429376729038996),(664,104912366323792707062918210780648201472527183467616747261689847833),(669,448185376945564082337720025112),(670,126941712488478997090025498),(680,119688268305299409180672066),(681,32522202715204141655508387599834660230389647425542),(693,8302030241949530955840),(705,51083019525953784858280008),(719,1148550410023714975),(721,1013420427815624854),(722,9371954918371362455710),(723,1071984270166769830),(730,1376281),(745,9408852905719019782279),(748,51177813389013529809865595747207389204),(759,1062977070777794724),(762,7261734060373932595908615086874688),(764,13208364209366475923529),(766,886453927976544622506294968326),(768,139653010137184),(769,77078245421935184387170482),(772,1031423831812808851),(773,8560329705973257527465),(774,8412688192242479177875),(793,139650862653504),(794,9408839382824302059689),(795,9408852893623184171165),(796,564558995263218674429610868764),(798,8892344075504450019473),(799,15033311328),(800,2271899778577775274351287710793772),(801,13429788193594314162220),(805,131957302001836),(806,125359158239381),(807,130307430383788),(810,190834208612341734794663467142891712577798513032339520),(811,8523422693281852891271),(817,40047841438432966402568670886589694087),(820,1080995317645164718),(821,1144045712428351662),(834,999917878961954963),(836,8560158541147924627616),(840,1044931881915957381),(841,1085473625350602909),(842,15790962430028167135282),(858,549703714791929233414367395868),(859,131956428742752),(863,7707625167042179892444456842395668),(865,12080971928),(867,12544348966810663952413),(883,1563313836952303491439543826134129966712589857310040596502),(890,1572991),(893,55314997876959025681563678),(898,140203706269886),(899,1026930674525446213),(902,1144034165945630845),(913,247610980104290664207699984388),(914,105565196886068),(915,1769950938648330244),(916,1787965337157812228),(917,106115489980583),(918,1062178850868924119162109984787),(919,631423777865780788653701980317),(920,1842008532686258180),(921,7748447747163028619411),(922,14352044320389790793794),(923,1878051627853185044),(924,3547445),(925,1148555906642223273),(927,9924825742699498405954),(930,3547409),(931,14499618272979467206722),(932,6752310062980900307046),(933,9261116804849248575636),(935,2352987320683521356116354364768264),(936,198092471764557110219083251720),(937,3547417),(938,3186971),(940,1085473625686147231),(941,1013416030843011231),(942,3547421),(943,1040435979809603759),(944,1108016912255041711),(945,3547423),(946,3350817),(947,10810269458237556883522),(950,9408924972108949561510),(951,59485042142221567771490256506192969732),(952,14610298737421724516418),(953,3166850113202627131669033295454382120826470417),(954,74357830281905344559374511),(956,15385134060406556999730),(957,1144031963700494431),(958,3481959),(960,9408924972108949676201),(962,1098994319703179412),(963,92369177993301),(964,631423777164660390964994629766),(966,1022438075987951764),(969,2892105),(970,131954281275456),(971,3514697),(972,1026900988382969956),(973,900800198816596040),(974,106115557138606),(975,954843394345042004),(976,864771401797632064),(977,80273342496892),(981,12544348967910376710164),(982,17047617601),(984,1612345298226036774),(986,4649137988116530036760),(988,5839167529),(990,3514711),(992,8892344075504450134176),(993,1143994578694602878),(995,12080390196),(997,77077212224100530897887392),(998,105565197107264),(999,1080944183911415920),(1000,963850593599782998),(1003,102762421323924269040902169),(1004,819735405523927094),(1005,1035947774888738918),(1007,1878069770868924493),(1008,3449189),(1009,3481957),(1012,103915929854108),(1014,8302007728900270194847),(1017,9408924967160811806901),(1019,14462814868921438027822),(1021,684627416702812184),(1023,972865490711134341),(1024,977365238222061640),(1025,1008886589873487968),(1026,810728206269186100),(1027,657604719426961424),(1028,131953475952692),(1029,7084373967159050666048),(1030,8892362091552025682056),(1032,3416445),(1033,73752887527039391577047177),(1036,139650057347124),(1039,139650057568382),(1044,887309742174822532),(1047,9408708765238954827806),(1050,8892344074403931488409),(1055,548888),(1056,72846230105357812350812308),(1064,1148555359906619582),(1073,8892402627798036652237),(1079,1148518522441531542),(1083,1035925232349929606),(1087,711649014467035166),(1089,139650930188457),(1090,72846340934460285912662212),(1094,8301940149613870915732),(1095,983027757818548728225922727940),(1096,8892344074404737130656),(1097,7969754636150751002757),(1098,1148541615004549255),(1099,1040449724912705683),(1100,9408924951217222000800),(1101,6752269527285920596103),(1102,9408708772936610480285),(1103,8449599694789079015572),(1107,9408969986663605567636),(1108,869295345141883030),(1109,8449622216635707965641),(1112,72846304040972138493558980),(1113,15237506057473788264470),(1118,1491011),(1119,8265145769249180598430),(1127,131953475461172),(1132,2687551532626193204171293312367289681812078745),(1133,1148518522240204950),(1141,564567155512712779746717704340),(1146,72846082639502610793832584),(1154,7416280248647771259004),(1158,8486403092793753395252),(1159,9408924974859943280809),(1160,1474625),(1161,1013428127148531847),(1162,287233222680688454420377403412),(1163,122407650373614628820762655),(1164,9371972920119111884869),(1165,74356907723996135383269511),(1166,8301759998481479745564),(1167,1031441426146336915),(1168,574469467639090998014450401412),(1169,7969898751338826875015),(1170,959366238378991749),(1172,9002835366219214913669),(1176,631407757347929405048853266462),(1182,9408947469215358926998),(1188,72540198260822671551070232),(1195,9076667379610442629270),(1199,1008859099330945053),(1204,54502851066865213088446236028446441480),(1208,76771438629473873662541848),(1210,7121258446456269799478),(1212,4649137988116597145624),(1216,12618036868861838114889),(1217,13208332683068834390054),(1218,1540282755446382614),(1219,140200686117036),(1220,886434588446964753705806069798),(1221,3416421),(1222,9002880402216092672153),(1223,9408812373322977894598),(1224,3383639),(1225,1544774809060671496),(1226,9408924972107674493094),(1227,12080635956),(1228,140203706269907),(1229,1148553160883159219),(1230,9408839395470833500310),(1231,9408812373322977501337),(1232,9076870068535266418886),(1233,12617964806318856790047),(1234,135802303979668),(1235,73752444949314405024301189),(1236,7969952822025367494789),(1237,725147716170547230),(1238,1612349146651205702),(1239,8117540287063797440665),(1240,2810197),(1241,869283249036984350),(1242,3468379745758919294996),(1243,977365238222078024),(1244,1107994922022486151),(1245,31133566520765789206003734),(1246,4649137988116597342231),(1247,1148518522240098454),(1248,3416405),(1249,240188780772708476631948460052),(1250,73753182891143743537709225),(1251,968378385771675798),(1252,8892393620598513279152),(1253,8523368657784919367830),(1254,103065538357668497993728060),(1255,9408924972107942928520),(1256,240188780514431535002392174612),(1257,73752777004220180550230217),(1258,8006751703237483102272),(1259,9371923354684687646792),(1260,77076105297836920166334516),(1261,1031445275377049801),(1262,8560320698775009566884),(1263,106115355779241),(1264,7822288786995836600404),(1265,8117540287063462060180),(1266,1085473625686220960),(1267,8892344075504449691793),(1268,9371635122109512581172),(1269,8560320674033514651784),(1270,8855126288044705611828),(1271,1148550412171165868),(1272,968374537145360519),(1273,1098995419684708499),(1274,8449599694788474871961),(1275,1085473625820594345),(1276,968384434159108228),(1277,846776247359185044),(1278,1148524019664019609),(1279,48664909614279897899237404),(1280,990910129817165977),(1281,1148522370866495638),(1282,855784545856962695),(1283,8560320698775009263749),(1285,1008926177124515936),(1286,8560262142083443769477),(1287,105015844151461),(1288,815242802086027318),(1289,69822882570179408582328452),(1290,855784546259771542),(1291,140200551833772),(1292,3514709),(1293,6641553030194527731764),(1294,7895931627206777421888),(1295,725165861937872960),(1296,725165861937872926),(1297,8302007728899599098006),(1298,3383655),(1299,74357129233564150579642518),(1300,1148518522240155798),(1301,9408852906269245431961),(1302,9371806280889343991966),(1303,7969952822025031950489),(1304,1144045712428294318),(1305,8892402627796627202245),(1306,73752444949314401467441285),(1307,8302007725051375820960),(1308,8560158544446727987336),(1309,1085473625820438688),(1310,7969862734086948462728),(1311,968374537145335958),(1312,869295344537821334),(1313,8892235973167320187016),(1314,9371635123209427206198),(1315,7969952819276588228756),(1316,7969754636151019479173),(1317,103367843513964111937658905),(1318,3449175),(1319,1031424932129906845),(1320,70126220906302428157116551),(1321,6678469034692830003254),(1322,12215287849),(1323,75566866777478066511241399),(1324,310374907672417953715801739482271362482200),(1325,12544222866021097578525),(1326,7969961814378463568020),(1327,8412616123095850721344),(1328,58035006949893827085934615),(1329,1085498367650955437),(1330,8892402627797969404108),(1331,140204578291884),(1332,12544240884268099321929),(1333,810733700538114069),(1334,8892402627797969141932),(1335,8412616116498780954676),(1336,8412616117598292582454),(1337,2080833),(1338,1098981675453816996),(1339,1040433780048076967),(1340,103915996954781),(1341,7084401004151520624668),(1342,287234733838021518402490253380),(1343,1098977826827509908),(1344,3481929),(1345,9224227824150620070042),(1346,6715326459403781218327),(1347,12544348966810663755796),(1348,1130533811484336284),(1349,1148550411634647238),(1350,8523260544995784310824),(1351,8191327264458348617881),(1352,1022440824767094985),(1353,1540314091527749702),(1354,1855527031841275972),(1355,17047404630),(1356,73751559406503730701631636),(1357,31133566489239492302766102),(1358,1085498367650930864),(1359,124523971561235529494724644),(1360,1376296),(1361,869299193835159697),(1362,6715317451105014849557),(1363,1148524020469334161),(1364,10330847735215691055112),(1365,9408924968811891458255),(1366,287234733838021514553998213128),(1367,4665518777507808689520197888180360),(1368,596759340850327303037004316812),(1369,963857191877664901),(1370,604171565363247490315808981016),(1371,9076811514592278274246),(1372,9076770979995400183955),(1373,972895730301067411),(1374,9408708777335462297748),(1375,8892393620047616409767),(1376,9408965501208202059959),(1377,74357239909522245437104278),(1378,1966145),(1379,869298644079460476),(1380,106115557081245),(1381,9408965512753745215647),(1382,841868142865338988141386137620),(1383,959382732328190084),(1384,33249260460539738727956502),(1385,1013416030843027613),(1386,103366240927781),(1387,549710667369995835210221011076),(1388,15237474527328594370598),(1389,1031442526463664276),(1390,66498890031610683836121220),(1391,9408852893623184072861),(1392,73752444805181622010978437),(1393,8892344072205848141984),(1394,7969898763983680381063),(1395,1107986125592780823),(1396,6752319063033396625460),(1397,76773910556256533804711960),(1398,972894627433259077),(1399,42373645538475769375963983246799929384),(1400,17046896664),(1401,1085473625686335648),(1402,819742001922236439),(1403,1013430876867518665),(1404,139648178298904),(1405,139650191564854),(1406,10201587736),(1407,1148524020133937302),(1408,8560104498502420471974),(1409,1148524020133937318),(1410,1040432131183132807),(1411,9076811516241478590614),(1412,59155595265130047685563764752272605220),(1413,131951596920856),(1414,9408924972110828724393),(1415,103366240837765),(1416,131951596904472),(1417,9076843046387410083975),(1418,1736821),(1419,12214829097),(1420,13422813256),(1421,14228119636),(1422,1013416031782568089),(1423,77077286011071876389797984),(1424,15436079206),(1425,9408911461310067622054),(1426,1148548762098712766),(1427,124806717800596),(1428,968391031027835033),(1429,9408965512751396298927),(1430,1148524020133765273),(1431,8892402626148500578480),(1432,8302021240249378193558),(1433,1085473625216491680),(1434,12101424440460393652241),(1435,9408947485157673500831),(1436,2080881),(1437,1148552611127369911),(1438,68913420747935588498505752),(1439,139654083887229),(1440,13208364209365737611302),(1441,139652204830804),(1442,631424986791456282596437459078),(1443,7896021713497137275014),(1444,9408852906269715611798),(1445,864795044049420444),(1446,7121118821673546989620),(1447,1031423832416747653),(1448,1148555360443285615),(1449,9408924972111030050985),(1450,1148524019664150688),(1451,1098981675319574661),(1452,77078245480485829779841196),(1453,9261373529272213880982),(1454,1148555360442638431),(1455,869299739899117598),(1456,9408812373322977894601),(1457,1572961),(1458,1144034165945630846),(1459,76774722469722402436710526),(1460,1008928926910218396),(1461,1531287651155091523),(1462,1098981675453816980),(1463,869298094457880751),(1464,968374535333118076),(1465,108312969494662),(1466,7121258459652959666300),(1467,869298644079050780),(1468,9408924972660920287408),(1469,13134604257418516668484),(1470,1148524020469522608),(1471,134702322122836),(1472,12101501001654058819601),(1473,1040449725718405270),(1474,968378385771700374),(1475,7859128208856238309500),(1476,1572977),(1477,132504104681649),(1478,1148555360108077246),(1479,604182447060917304153515196564),(1480,8043748802220925706372),(1481,72846082657494466294677576),(1482,4219251282054889266484086431613062),(1483,7969961829224622252167),(1484,65289853509026811628535944),(1485,9408947495606255362220),(1486,114852565071885136032399420),(1487,12101519016052702380037),(1488,959372835784401053),(1489,9408924972109419585729),(1490,72846304000439192561197192),(1491,604183655912936430039030988932),(1492,1148544911525994671),(1493,1477288984572379144),(1494,981897982156251301),(1495,77078097870501145153880262),(1496,77078097884006442719346847),(1498,1148536114761867423),(1499,869299193835290781),(1500,972865490711109768),(1501,1130537659036631188),(1502,1040432131183288470),(1503,15348127970173423058976),(1504,1085473625686147217),(1505,1080983771162443888),(1506,959376134184804486),(1507,70125667467949770584162437),(1508,574473094970082794893888102536),(1509,574473094970082798742581878982),(1510,73752444949314404689027219),(1511,77078245480486929828659406),(1512,65289669010057028514799751),(1514,8523395679932774531204),(1515,9408924972660719100111),(1516,9408965512754818957487),(1517,1067478469435760772),(1518,9076653868811560542377),(1519,1148538315999994054),(1520,3468402264857574031380),(1521,8302007728900203421856),(1522,1035950524204638342),(1523,8892344075504382976160),(1524,7969898762884168753285),(1525,968373436022988947),(1526,11275329576),(1527,7121289988698373578900),(1528,4990042282926429514369593045598345),(1529,8892375604549595537584),(1531,7932955736241568268438),(1532,74357129233564152391721113),(1533,7969808679346279424133),(1534,75566940623003906559590578),(1535,8892344070555641061533),(1536,7785431306752970793092),(1537,1035950523265114246),(1538,972864940955279495),(1539,9408924972659309617328),(1540,12617996332616766644255),(1541,972865490711117959),(1542,73753035317174659844440212),(1543,855784545655709849),(1544,73752887527039391577047172),(1545,9003002020299101733012),(1546,1148555360443285599),(1547,959370086871089300),(1548,73753367372096930460377261),(1549,9076770979996407218326),(1550,9003002018649834406021),(1551,12618036868861838041110),(1552,9002898420463094104198),(1553,1030043190745805342087167230025),(1554,74357424264358147099312296),(1555,33249260510085932839911446),(1556,1085494515534733448),(1557,12544222866020157857817),(1558,1148539963052540076),(1559,1148550411030347951),(1560,77077212210581484134981782),(1561,8117436686676624883865),(1562,8302025742199402438809),(1563,8892344075504718635209),(1564,8117540287063193264261),(1565,549711876332749477534313398420),(1566,9408852908468806017232),(1567,74357719601440902302261449),(1568,1031427680908943508),(1569,1148555360108077278),(1570,1148524020133838998),(1571,1148548761964372158),(1572,1148550411231813822),(1573,8523368657784919343254),(1574,70126147096801536703266948),(1575,9408924951216282394777),(1576,7969862721992052097172),(1577,7969898756286629200020),(1578,8449581680390569533588),(1579,981888633220071579),(1580,9076770979996205965462),(1581,8302007716801951219860),(1582,6235715653377287422097),(1583,9002984002601856114836),(1584,8302007727800557535380),(1585,1932084377014534152),(1586,9076798002144061571207),(1587,8191327264457945718919),(1588,9076770979996205637767),(1589,8302034753247350333593),(1590,990909029500002437),(1591,72846340893922941463986312),(1592,1148550411030487230),(1593,1130525566757953671),(1594,8302034753247350628505),(1595,8449478080004202143892),(1596,9003002018649833898131),(1597,9408852908468268695711),(1598,596755109204251893699490087064),(1599,8892402629995650343087),(1600,66498890031625530464845957),(1601,959366238378950809),(1602,9408852908469007302810),(1603,140201759989950),(1604,8302034751047790502041),(1605,9076798003793396162695),(1606,8892362086054467592393),(1607,8560081978854747472005),(1608,1031427681311695017),(1609,1049465172316979241),(1610,4990042282019735149658621567631494),(1611,17047486560),(1612,9076798003793396162710),(1613,1107986124788383891),(1614,72846340934460285912645768),(1615,8560329682331811217544),(1616,972885831676248197),(1617,9371954918370355814558),(1618,1031424932129833108),(1619,4949484888639168088682494141178004),(1620,7969898756287098986646),(1621,8301940149613870915734),(1622,8302025743848535761049),(1623,1031424932129874068),(1624,8523301078498788278405),(1625,586853704731496090487578239174),(1626,77077433517453425198497846),(1627,549703410014553401917477978136),(1628,1040435979809603750),(1629,591805464962424588981524570308),(1630,13208364209366677250121),(1631,9408911461862038323398),(1632,9408924972660920205478),(1633,1040457421293019305),(1634,1148550411634647206),(1635,981897982155882520),(1636,959366236768223379),(1637,1013429776953188487),(1638,1148555358832697527),(1639,7969952809929397239961),(1640,9408852905718818726041),(1641,139654083879024),(1642,7859218305040390627481),(1643,1031423832416788613),(1644,77077913376038260336623788),(1645,6973648475517619568776),(1646,9076667379610442653865),(1647,74356907868128918665355417),(1648,1031430430090764457),(1649,2081008),(1650,8892344075504718618825),(1651,4649137982618904805400),(1652,8560113501852780404871),(1653,17046683745),(1654,139650191573033),(1655,9371914347487110922366),(1656,16107143265),(1657,139650191573017),(1658,139648178307127),(1659,954862087519248519),(1660,12618036865013211799574),(1661,9408839397120100843670),(1662,254429624301692745535370697258088378467820620463783940),(1663,7969961813278951940243),(1664,9408915961059860258912),(1665,45640750174646680762785830),(1666,8301994206003069091976),(1667,8818336396986193051784),(1668,68010010412655666762342557),(1669,67706598095883976588689504),(1670,1966177),(1671,17046667361),(1672,8892199937772627132513),(1673,8301994206003068993669),(1674,8301994210403799998597),(1675,2080865),(1676,12101528030949210136644),(1677,1148555359906750654),(1678,1843368),(1679,7859209275848755560580),(1680,7969961830870668173448),(1681,77078245381397833427976246),(1682,1107989974220185766),(1683,1108020211259728038),(1684,135802303979684),(1685,1035941177416278183),(1686,4503239690313309890966669876789272),(1687,69823768117495883099267225),(1688,8264965587876461969504),(1690,6752197464743610450044),(1691,9113790580479540109508),(1692,9003096605238333579460),(1693,77077322904563873509220500),(1694,8043708269823003770934),(1695,5866753749204746666108),(1696,631417430304120926061294985364),(1698,869283245211238424),(1699,554664237631922937587929890868),(1700,77077507372001861825790112),(1701,869283249036984348),(1702,4503239690313309890966670749204504),(1703,65894058146388948185825332),(1705,631424986976067838521608888492),(1706,4543809446166024499887865000591384),(1707,557140120477820596358422069302),(1708,8043708269819782529148),(1709,9371959419221405409406),(1710,10201341976),(1711,815235103894282335),(1713,9408924972110560411817),(1714,9408879915220948394153),(1715,10603995166),(1716,9408924976506660692149),(1717,10201342007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25241c085f50e09 0x289418c871511ae 0x1a3625b8a690f52 0x3743468715196d) (w 0x15cc06586551176 0x1a3643e88fd0282 0x92430c82111311 0x3cc3d0805704a6)) (q (w 0x22ec32a81f501c6 0x235c13383190572 0x1c141c0838306f6 0x241c1dd88f70bea) (w 0x134c3d48b89144a 0x2d8c47e81cd0d1a 0x11dc452890910fa 0x15cc3dc86bd096e))) (q (q (w 0x2ccc3ad437b8176 0x1a3667184778586 0x2baa443c7b9116e 0x50406e87150632) (w 0xc641b688f09313 0x221c46a8ce30586 0x242c0e5871712ba 0xdec45b897f1116)) (q (w 0x2a821b6c0bb0f72 0x1984118437b8f72 0x28e45218a6d19b2 0x1cc40368623005a) (w 0x1f7c5348435125e 0x50441f85d71382 0x35a41cc48878586 0x188c51c898714da)))) (q (q (q (w 0x2eba504c2c300da 0x358c4a94a398c32 0xf7c504892f19f2 0x221c3db8baf89fe) (w 0x36c0678635022a 0x7746a58d4712b2 0xdec16c85d7096e 0x350458f48878e2a)) (q (w 0x221e0658715110e 0x256c58fc1dd1a81 0x2eba443c0cb110e 0xb646a38959022a) (w 0x2ece1a78986975f 0xe6a5e9c39f0742 0xad43ce8bf5930e 0x7745e9cbd30552))) (q (q (w 0x1ea44c88baf1a67 0x2ebe25b86bd09a6 0x350638a8d3312b5 0x175c1bd8887175e) (w 0x2c341f58952910f 0x13fc21a86a90e62 0x59c03c88e31a46 0x5fc0c083190332)) (q (w 0xf044ac875d1322 0x1c5441587b30f52 0x76406e86c7068e 0x6c450d81dd1a96) (w 0x50441f8573096e 0x59e2bd857f0aee 0xe7c1d08353130d 0x1c540ccc9590586))))) (q (q (q (q (w 0xfae1b7839e8783 0x256418c82c311c6 0x25225d7c8c70e2a 0x350e46880dd0632) (w 0x134408a89b119f1 0x296446088b91196 0x217a4d8c6bd096e 0x243c4d880dd0632)) (q (w 0x175c56989870502 0xe841b9836f0586 0x2ebc6a182c3073e 0x504065888d0e2a) (w 0xdbc3e54d43975e 0x234418c88ed0f97 0x1afc31d890e9aa3 0x1c542eb8a591362))) (q (q (w 0x1af42698a19102e 0xb6c26b49b1896e 0x1afc2ec86e50bbe 0x26c418c8a7109af) (w 0xe7c1d0836f068a 0x205c6a882c30776 0x286438a87390fc6 0x350c26987b30f5e)) (q (w 0x1af425b8167175e 0x15dc0a085d70ae6 0x1b8c15a835a82cf 0x5ec1cf839b0bb3) (w 0x23bc4bc836f199a 0x234c4ad81dd0632 0x221c1bd814102ce 0x15dc2bf857b0ae6)))) (q (q (q (w 0x25ba0b3c0bb06da 0x264467c8a6d0c32 0x1e743d481150542 0x2ccc534839f11e2) (w 0x24dc161830313ca 0x12dc38a888d12fa 0x1ee445b897f0bae 0xa6412446bf83ba)) (q (w 0x27941cf879d05ce 0x1f0c67180570586 0x22dc35f80e301e6 0x135a35fc1dd0f72) (w 0xeec1d08919068a 0x1ce43f188170586 0x1ecc3d78a1919c6 0x1afc46a898909a6))) (q (q (w 0x22dc4bf895d03ba 0x1ee435e84b702ce 0x15dc05d85d70ae6 0x188c64e416786da) (w 0x27541d984d780da 0x23f453484d111ee 0x5841ef8a928dcb 0x221e295806d11ea)) (q (w 0x1bfc34b86a71531 0x221c47b85f50e0a 0x1b943d48991144a 0x12dc38a88a7120e) (w 0x23f448488a50d7a 0x19342e149898f72 0x193631184a7193a 0x26c646b821f13b1)))))) (q (q (q (q (q (w 0x240430c82231981 0x4544d184f507be 0x193447b89b113b3 0x1e843d489071322) (w 0x5640ab84d30e2a 0x32c07180f30296 0x1af425b8a1f1312 0x24243dc88a50bae)) (q (w 0x29fa4c4c2d911fa 0x1b4c50b86ff0d32 0x28e252cc705059e 0x33e41ef89010d9e) (w 0x296446b81151346 0x1ea44c88a250bea 0x223448388f70dca 0x229435e84b70e2a))) (q (q (w 0x26c24d1c7b911fa 0x23dc4ec88d7024e 0x2e244c889070776 0x3cc26987a10f52) (w 0x26244d180cb01c6 0x229435e84b705b2 0x262647e89090f72 0x173c2e88b0d1201)) (q (w 0xb7c46b89490bbe 0x1ebc3f183190e2a 0x12dc47b8a5f14d2 0x1ee445285d70d7a) (w 0x287c44680dd1216 0x50406580dd10c2 0x268e47e87b9114a 0x2754036864d110d)))) (q (q (q (w 0x1a52443c8fd11ee 0x24042e8891505b6 0x1bfc35486db161a 0x235c36988870bea) (w 0x264451289070632 0x134c3d48a191712 0x242c4c488bb1346 0x15dc0b388a51212)) (q (w 0x12dc2eb80bb06da 0x2ee2b987b90d7a 0x3104069835110e1 0x59e065896110a6) (w 0x7f430f86cb1819 0x31040698b7685b7 0x219a1b6c96310aa 0x2124069895118ee))) (q (q (w 0x1a9c5cd46958196 0x1b2c62082f5069e 0x2456425888783fa 0x2454069888710d1) (w 0x15cc38a8167077e 0x59e3c386950196 0x34c620835110e9 0x1a56065885712ca)) (q (w 0x32c34a816706d9 0x59e6af87870176 0x21ea1b6c91510a5 0x2d7c1cf81cf0c6a) (w 0x1a5444385308d2b 0xc846a382150586 0x23c21b6c2d906da 0x215c4b28321195e))))) (q (q (q (q (w 0x262619088ee922b 0x1c544b18855195e 0x2cba1b6c91506da 0x2ad4038879d0cc2) (w 0x92c1298019006e 0x1b2c30f82c303be 0x214c4248bd303fa 0x11c3a749159096)) (q (w 0x7f430f81b304a6 0x1a5408585310d6a 0x351c10a82c3077e 0x1af425b89150642) (w 0x18d4477421585b2 0x85438a88550642 0x8643ce421586da 0x23c41258a7506db))) (q (q (w 0x7f4365861f13be 0x2594671832119c2 0x357c0b3821510ae 0x59e3c380bb0ae6) (w 0x856006800b1a9d 0xe6c1d082b5130d 0x1a5632385ec8a63 0x2e6c34c86a904f2)) (q (w 0x1b4c1b78ccd0732 0x214c41d82c30c3e 0x212c41c87150632 0x1a5235ac78710aa) (w 0x1aa434ac61f03f2 0x33344688b9b0d32 0x232445c87150da6 0x1ad4193832111a6)))) (q (q (q (w 0x15cc3c38167103e 0x261c38141678176 0xbd41a786a70d5a 0x25840fe86cb1882) (w 0xecc16d46b58ae6 0x24562bb8d668e9f 0x140c0ee888712a1 0x2c7c38d863e910f)) (q (w 0x24524b0c5730196 0xb0c443891593fa 0x32c2b989610d6a 0x21c40e88d508d6b) (w 0x25862b988d101ba 0x268e50d80dd1a95 0x92c48780570461 0x7e432389b184a6))) (q (q (w 0xb0c464861f130e 0x26c24ecc37306de 0x26c60fc86470c3e 0xb0c564898710d2) (w 0x276406e837306de 0x24544d183a1073e 0xdec35a89610586 0x234a434c0bb02ce)) (q (w 0x1c543da49158e2a 0x21a448a80dd0282 0x59c1bd80bb0d6a 0x1ed638a87a28d6b) (w 0x187c0fc86470bdd 0x7f4344879c90d3 0x37418c897092c3 0x7741d0896111aa))))))) (q (q (q (q (q (q (w 0xb0c30f871712ba 0x2ce44b2814112fa 0xdec05d86b512fe 0x15dc41746b582ce) (w 0x7f40ab8252905f 0x2544161861f110e 0x35045e981dd12b2 0xb0c4ec839e910f)) (q (w 0x234c50d87151aa2 0x190437649a3910e 0x20ac36d807900ee 0xd1c0c0857f0af6) (w 0x352c4d981d91a46 0x20fc2b981b103ba 0x26c447240778282 0xe7c1b78373130e))) (q (q (w 0x256a320cd510586 0x1d7432081dd00ee 0x221c50c88170f66 0x15cc41789a30632) (w 0x1de35e84b709a6 0x256c47781dd0f95 0x268c18c80770e2a 0xb9203bc573105e)) (q (w 0x94c34183b3008e 0xd6c0fc864710d2 0x235418c88f10d26 0xe7c49b8961066e) (w 0x25740ee83bb0742 0x338c38b861f0586 0x1ad403b897f12ca 0x1af425b816706f6)))) (q (q (q (w 0x241a03bc0bb0ae6 0xc8446b41679712 0x20f40658caf0c83 0x23fc3e687b9114a) (w 0x23da35ac0bb00ee 0xae432384f51392 0x2d4c6168a611202 0x187c19088d7059e)) (q (w 0x1c5c5c488fd120e 0x1af441e87cd0d6a 0x24243dc88a50ae6 0x1dc48580bb11fe) (w 0x26fc356870289eb 0x1ad636981230702 0x1a9c35686610dfd 0x310442082f514f2))) (q (q (w 0x12f23e5c1fd0d96 0x6ba25ec6d3142e 0xe044df8c5d0f12 0x6be369889b0246) (w 0x1c1435186730bd9 0x299c64883370e06 0x94c10d82b904ce 0x3cc3d08057049e)) (q (w 0x18240fe86cb0f96 0xb9447b45ed8c3e 0x94c4e48683008e 0x21a415c86470766) (w 0xc6446b84bd03f2 0x241c30f85ed1176 0x13d438b8b8911fa 0x229448488ff1216))))) (q (q (q (q (w 0x1af425b80bb00ee 0x20ea03bc5730f72 0xe7a05dc3270632 0x277a172c98713be) (w 0x13d61d0839b06ca 0xd0c18481a1047d 0x1b4c131826705aa 0x6be0e181ae847f)) (q (w 0x35620e1c71f00ed 0x23ba339c0070016 0x1dc38c87898636 0x205e38c80768f97) (w 0x8643d18a7901f1 0xc24099812d105f 0xb3c3698381137e 0x23961958076910f))) (q (q (w 0xac177827f1859 0x58408e87a303f6 0x14ac16786d31236 0x1934562491b80da) (w 0x1c1c295806d1236 0x19363dc88b50766 0xf7c1f2878112d9 0x8443d8896c8f03)) (q (w 0x13fc0838a11177a 0x23d23d8c2cf05f6 0x24d448dc52b00da 0x2b143d883df0f02) (w 0x13443d48991144a 0x175c47288550c9a 0x1dc2b986bd096e 0x256c4bf87b9116a)))) (q (q (q (w 0x70e3e581c3102e 0x182466b8ce90f45 0x2b1430f832b10aa 0xb3c0e1896303fa) (w 0x205c45a87cb00ee 0x1de03b89110f72 0x135a0e1c31b1075 0x17442ef44d78a56)) (q (w 0xe0e1c18c308c9b 0x35e42980d711a1 0x29ac41880dd1071 0x288448e88668f03) (w 0x1f2e31189c88f63 0x1da0e1c32b0385 0x221c43945ad8b5a 0x87c18448179112))) (q (q (w 0x23960eb8bd2910f 0x1e1c47181c311ae 0x75c38c883c9223 0x244419088491a9a) (w 0x153c2b984f7099a 0xc84418491180ee 0x2152488c91110be 0x2586477891d8642)) (q (w 0x15744b049119222 0x20f2488c0771222 0x24420e1c3210386 0x157447749118b5a) (w 0x160e2c188b49347 0x2fba4d8caef1149 0x26fe0778c3306a2 0x256a510cbd31211)))))) (q (q (q (q (q (w 0x256a51cca1f0e32 0x94252cc8670782 0x23f2535c2c50c46 0x256c52c8a718e32) (w 0x1ee445688671472 0x24442d6807712be 0x74c38c89b09473 0x15cc3dc885b01de)) (q (w 0x1c6443049b18aba 0x15740ee81d314b3 0xf942e88a7c9527 0xcc43708c431202) (w 0xbfc24d88ff14be 0x1c5437489070bda 0x1af447b85c9091e 0x3bc446854f137e))) (q (q (w 0x2a4c2d689b10e32 0x1dc4888a390ae6 0x2ad65e98a5885ff 0x15744d88a9305fe) (w 0x28e448885ad00ee 0x24224d8c8ef05ff 0x2bbe18d8a9383ba 0xdec577831b1441)) (q (w 0x244451c82ff1362 0xbec38a8d4685ff 0x212417f85730656 0x24462d6895b0b5a) (w 0x7d40fd8d3110dd 0x26c44af8d549363 0x1ee445689110282 0xbec2d680770ae6)))) (q (q (q (w 0x293c475491185fe 0x216c07781d3185a 0x23ae16787b90f0e 0x8fa4afc7190f41) (w 0x1a640fa8a171aa6 0x1b4c1678b6d05de 0x29ec50b8bdc9443 0xd5636982cf06aa)) (q (w 0x7d412482b90119 0xc341848035142e 0x288407387a1043e 0xb3c27b835501f2) (w 0x15744758a218da6 0xbfc2b980770a9e 0x28e638c891103ae 0x314184821f0f41))) (q (q (w 0xbbc13d886f142e 0x1b4c1678191031e 0x31f4046418f81f2 0x23ac31a8a591472) (w 0x153c488855d05fe 0x133427b857300ee 0x285c53c89fa9473 0x1c6451c437f86fe)) (q (w 0x63e1aa818e93f7 0x3bc0e989bf0e32 0x293e66d82ee9473 0xc240a88a1703ea) (w 0x2bbe36982cf1452 0x296258fc21f1451 0x18c5274a5983ba 0x49c58f4a4f83ea))))) (q (q (q (q (w 0x28e452c8ab4965f 0x15cc2ae88eb13f6 0x244417f80770a9e 0x27ee3dc88b491d7) (w 0x18d451cc32b1211 0x1c0a52cc9fb10aa 0x58255ac6d30602 0x7925a9c06d0a56)) (q (w 0x262c26a85df01b6 0x1c1c4c187eb1382 0x21bc1348b53126a 0x8844b685d1156a) (w 0x1af425b8aef0422 0x74c4538caf0f72 0x50417d814f03ba 0x52c58f87a283cb))) (q (q (w 0x1da40f280e301e6 0x74c439855b122e 0x339c41f89fb059e 0x24444758a590282) (w 0xbfc17d857300ee 0xc2408e882e83cb 0x3bc1bf889b061e 0x1e8a2adc6d3059e)) (q (w 0xc2408e8a17149e 0x1da636982cf1452 0x5743f7804718c5 0x25b455a898307ca) (w 0xee43b482110442 0x53c44d88a70b06 0x156c0a082fb0f72 0x3cc59787a28ab7)))) (q (q (q (w 0x7945e9855b01c6 0xb3c47589fb14b2 0x7962b985ad05fe 0xbfe0f283211071) (w 0x14c41a5835305c9 0x1ee4450872505cb 0xbfc2ae885d03a6 0x79403b8555118e)) (q (w 0x22ea17fc1e511a6 0xd4e0eb834b8656 0x20e41a98c7d1011 0x153c2b984f7099a) (w 0x157442e85ad118e 0x1c921a9c1e500ee 0x157442e8353165a 0x79403b82ff1172))) (q (q (w 0xd4e4e08c2285ff 0x7960f282ff11a5 0x79417fc3271091 0x287a2adc0770aaa) (w 0x49c502482f8e32 0x384076880290df 0x1ee41e088ac91d7 0x1574433855b105e)) (q (w 0x155453880770aaa 0xae413343c180ee 0x16b44ad455b855a 0x2b7c41e43c18782) (w 0x7922d6c8311076 0x1c642d6482f864e 0x21541e08787105e 0x73c43d482f905e)))))))) (q (q (q (q (q (q (q (w 0x245e19388549223 0x79403b882f0aba 0x217c17288d6905f 0x2cb445248a39146) (w 0x3b43d0485b90b6 0xe040d7886f01c2 0x2162070c89d10fa 0x228c42d80e10d6a)) (q (w 0x228a070c5ab0f62 0x6be2d5885f143e 0x1ad60ee81d310c1 0x104438a80490929) (w 0x13fc3dd8a81081e 0x223408988f707ce 0x12dc06584cf03de 0x15640a0883f0b56))) (q (q (w 0x21664348a5e89ff 0x27ee1d984bd106a 0x310c5408d191201 0xcc426a86e10f5e) (w 0x123c251849b13f6 0x1c542e48cb71292 0x5042d586bd096e 0x1ad43dc81af10b6)) (q (w 0x275465488f693f7 0x227427f89fa93ab 0x6bc42d80e10a9e 0x299a27fc6b50f72) (w 0x17641cf4a05856a 0x17661b784f5199a 0x1cd43d284ff10c2 0x1dc29b8559086a)))) (q (q (q (w 0x50441f81e505b2 0x216c2b980e10afe 0x20bc35a87b9035e 0x20bc0a089790782) (w 0x2422070c1e50646 0x1dc07084ff8aba 0xc8c41783c103ba 0x176448443c183ca)) (q (w 0x1ee445a88ef0a6f 0x7940bd82d90ae6 0xf0403b80e10aba 0x79418c81e50646) (w 0x1b2c0fe8a7481c3 0x25740eb836283cb 0x1dc2ae88750aaa 0xf0607088f111aa))) (q (q (w 0xdf61be837704cd 0x242a2acc5d10bf9 0x3841e085d98e32 0x1c5457543c1864e) (w 0x38403b855d0782 0x26fa1e0c0e10bb2 0xc6446a45fd83a6 0x25742a7890b0bfa)) (q (w 0x1dc2ae88750aaa 0x3841e0832110ae 0x1de070897f0e32 0x2f82070c81711dd) (w 0x24244ba80d3020e 0x1c5c3c380e11aba 0x27da070c71711a6 0x2424686837f16ee))))) (q (q (q (q (w 0x234c1e0c8ef10e6 0x2f8406580d30bfb 0x1e1c42a80e10216 0x3432070c71f0e2e) (w 0x298239ac9090a06 0x2f41e047a5832a 0x714581821f027a 0x242443982cf032a)) (q (w 0x15543c384f711de 0xea433441c58aae 0x15540e288d28783 0x155439a41c581c2) (w 0x3842aa81c511a6 0x8fa070c0770e3e 0xdbc1cc82a9056a 0x38438b8916838b))) (q (q (w 0x2de06f80b681c3 0x339a070cd6b01c1 0x32bc504423f8282 0x234c4778d0d0922) (w 0x2f4c469473583b2 0x6dc2d78735102f 0x1f4c2fe823f1212 0x26145f089910196)) (q (w 0xcba11fc71706f6 0x8fa000c0010efe 0x205a11fc717137a 0x155c48485fd13fe) (w 0x8fe1bd823f0aaa 0x74447786931a19 0x1562197c71710e6 0x156639387230ed6)))) (q (q (q (w 0x17f60af8a491015 0x121c391c4890dfd 0xcbc48447358816 0x2f8438b80dd0eff) (w 0x94c13c8262902f 0x188c1b7806d0732 0x343447784910586 0x6c40ec85af0e2e)) (q (w 0x23bc44c8d0c905f 0x296c4e087d5105e 0xcbe38b84b7065e 0x2422131ca1704c5) (w 0x41c1bd8717065e 0x155c3bf432f902e 0x8fe11f832f0aaa 0x343416d8a090e0d))) (q (q (w 0x13441d9871711a6 0xc643db80cb1382 0x1af425b898517c2 0x34346278af4865f) (w 0xcbe17d832f0e2e 0x21cc46981d117a5 0xcbc2aa85570632 0xdec03b80e1047e)) (q (w 0xdfc18740e196c6 0x21cc46986d301de 0x38211fc8b511de 0x75c45140e18e3e) (w 0xcbe0bd88e311ae 0x256406b88e5120d 0x15562d6884881af 0xa9c2fd826b1739)))))) (q (q (q (q (q (w 0x29414481e703e6 0x113422984550152 0x1d143dc8435076a 0x1eec3be88110f7e) (w 0x1ca43fc87770e62 0x134400a87270ed6 0x27045b58be1096e 0x1af403b89850f6e)) (q (w 0x29c136807c83cf 0x10bc239847b014a 0x1d043df874503ce 0x12dc26880150e52) (w 0x1edc4e08b6b17c2 0x1f635e8077130a 0x208c41583bf104d 0x1de419981e8814f))) (q (q (w 0xb3467e853d0ba2 0x1f421984310dba 0xf7c265806b014e 0xecc52684f7099a) (w 0x1ca440e872102f6 0x2f8425b84d1002a 0x26143db89c116d6 0x188c20680770d7a)) (q (w 0x674048407d8f0e 0x2940548289054e 0x24621a844d08aa 0x16dc0eb8a210f99) (w 0x13dc297817b0f0e 0x63c3e640a5899a 0x5ec3c380a5113a 0x23f46b289528153)))) (q (q (q (w 0x1b9c3e6419d918e 0x294054889d0b62 0x298c50b40a58f0e 0x2c3432c86a91a36) (w 0x3274211805b0816 0x67425380a5814a 0x11c421782170ab2 0x1d8c06584f70122)) (q (w 0x1eec3be87bf0e8a 0x1e0c3dc832f0766 0x1e2c3bb87570e86 0x1ca440e87210e62) (w 0x2dac25b84d1002a 0x1af44c287b71382 0x33403e8623081a 0x5ec2aa8145028e))) (q (q (w 0x1e1c03b8be101ae 0x87c205409181c2 0x29ac26589cf180e 0x2a6311806b058a) (w 0x6742538bd70149 0x10c467e85590bae 0x2a405380910866 0x1334206862300fa)) (q (w 0x1eec3be80cb09ee 0x35c3dc832f0766 0x20743908147028a 0x5ec2aa80cd0e52) (w 0x12dc26880150f0e 0x1edc4e08b6b17c2 0x1dc07086bd130a 0x23dc31b88c080fb))))) (q (q (q (q (w 0x32bc4a84091925e 0x18e447f40a5918e 0x2b7c45d40a79192 0x2940538caf0153) (w 0xcbc03e809114d2 0x3843dc84b702f6 0x27045f080cb0f0e 0x1f603b89850f6e)) (q (w 0x2c0a048caa51075 0xdbc161839906da 0xb3c4308871014b 0x34c0678000819b) (w 0x1f43c08091019a 0x545b587870f72 0x26143db89c109a2 0x1dc5f086bd096e))) (q (q (w 0xdfc1618bb68003 0x132a00ac8c711fa 0x1a6411082390e6a 0xdfc5b682ef0612) (w 0x5ec16783bf06aa 0x297c03ec6230da6 0x540548caf077e 0x32c266832f01ae)) (q (w 0x29442940d78766 0xb3c06680d3107a 0xb406b87810122 0x3843dc84f70002) (w 0x27042688be10f0e 0x12dc03b89850f6e 0x2b7c4ad40018d7a 0x34c4398091865e)))) (q (q (q (w 0x438a88551212 0x38403b87b917c2 0xb3c3d240018f0e 0x2a446340a5820e) (w 0xcbc2aa80a50153 0x42c48840cd82f6 0x20ec46b88b917a6 0x29441e40d791c6)) (q (w 0x2b2a052c107032a 0xdbc37d88790d5a 0x20e445d88c70216 0x41c06b86d3014a) (w 0x63c380e10002 0x24241aa8ad5153d 0x544ac414582f6 0x51404886370e2a))) (q (q (w 0x32c2678caf014e 0xe6200ac32f02f6 0xd4427a81c50e76 0x221c03e409186de) (w 0x1f616786d306fe 0x1e844dc805b0995 0x2b34311807d01ce 0x2e240f280f9120e)) (q (w 0xecc04888fd06aa 0x1334167801509aa 0x5ec35e84b709ee 0x1ee43c3832f0da6) (w 0x1e1c3dc832f0152 0x1f64d1885e802b 0x1e740e28a050731 0xdbc581821917a6))))))) (q (q (q (q (q (q (w 0x13fc4304091859e 0x234a048c091014f 0x2443c0885d0f56 0x26444e0801500fa) (w 0x1e1c27b89850f6e 0x2942ae88d2802b 0x41c06680d709f2 0x1dc3dc8001002a)) (q (w 0x1772000c78701c2 0x1e742e882ef03da 0x18ec32c8661109a 0x188c25386830d02) (w 0xb6c4258a691086 0xb0c26880cb0766 0x20c4429855d150e 0x75c4e0898b0e2a))) (q (q (w 0x14ec6048bd30f6e 0x212441c8855107a 0x12dc3c380010642 0x607080770d7a) (w 0x238c46b8d331171 0x7744d88118802b 0xb3c5818bd30432 0x1c54372890680fb)) (q (w 0x32bc03e890911fe 0x2f843db80cb1382 0x5435e84b7130a 0xd4c268409186f6) (w 0x32d452f88f70ba2 0x12dc6578b5314fe 0x1b4c1878a170d7a 0x6541678bbd1202)))) (q (q (q (w 0x38c07987a0814b 0x65410f88fd014a 0xb3c04881071452 0x2022048c37b002a) (w 0xdbc469839f0586 0xdec00a8a1b1176 0x1f40a58bd2814b 0x3bc0c7407d832a)) (q (w 0x1f4053817b143e 0x294048854f002a 0xee4497401586f6 0x256416d8a0912a2) (w 0x34cc1d9895b0e2a 0x297c16d816680fb 0x23f41d98a1f111a 0x210437288fe8123))) (q (q (w 0x242435e8715120e 0x2704268807d0122 0x26145f087b70196 0x2f4a03ec6bd096e) (w 0x195448440a59366 0x15c3d0860911fe 0x7342ca815d00c6 0x92415c81668153)) (q (w 0x1b3c1118b3703ea 0x264427d83e51202 0x134c3d087a900ae 0x2a406580e301e6) (w 0x16540e689d50706 0x45405288fd10fa 0x1af425b807d020e 0x2f4c2ae8d4a80fb))))) (q (q (q (q (w 0x1ad2052cd3312b6 0x1f405288fd09fe 0x181a054c07701c2 0x29e4367821d0c32) (w 0x173c2e882ef1202 0x17d454f85db03da 0x1c5448386bd096e 0x161c0bc88d8819b)) (q (w 0x17b4593834d0b2a 0x23fc0fe86091882 0x21844838091019a 0x13342ae86e90e2a) (w 0x23f444688f70a9e 0x262c4c880a51212 0x26143dd877d0f6e 0x29e07780a68123))) (q (q (w 0x1f405280a90122 0x632048c07701c2 0x13ec2a9886102de 0x27044c58991159a) (w 0x297c4b487910f1e 0x15c3d0860911fe 0x12dc0ae804700c6 0x10340a0883f0d7a)) (q (w 0x29c47e81cd13aa 0x44408b887d0b2a 0x23f40488107022a 0xdec03e854f014a) (w 0x1dc0708001002a 0x13444468a6e80fb 0x27644e080cb0bae 0x4541cf87b717c2)))) (q (q (q (w 0x234449882c31812 0x234c42e855d0e2a 0x286c45d88c705ca 0x400a837b00fa) (w 0x38403b86bd096e 0x5619588548003 0x246000807d8e32 0x1e8a052c2cf163d)) (q (w 0x2d4417440a7843e 0xbd44b686990153 0x7ec10883010442 0x47409387a30ed2) (w 0x23bc0a786d3059e 0x188c34040cd8282 0x3341bd40d7894e 0x3364c287bb0efa))) (q (q (w 0x3cc07ccd3511dd 0x24d2066c0cd01c6 0x339c11f814f02fa 0x3341bd8b530282) (w 0x29c50841118f72 0x44407180f311de 0xdec1c6838f019a 0x1fbc3de84fa819b)) (q (w 0x8844b6898307ca 0x53c52989350422 0x12dc5a9814111de 0x256c066810706f6) (w 0x1dc07080010e32 0x29c52941118122 0x44407180f311de 0x256c1bd80cd020e)))))) (q (q (q (q (q (w 0x38400080910e32 0x234c000831b00ee 0xbfc000c0010e32 0x664433409181c2) (w 0x256c36387151a96 0x41c4c287b71382 0x1ee445688fd096e 0x219c475852c814f)) (q (w 0xf9449740cd9a96 0x25644c8862309f6 0x12dc36387150f52 0x3344ad87b9115a) (w 0x254c03181f704a6 0xad416b82211006 0x98c437893d060e 0x13dc26686d306de))) (q (q (w 0x29c3dc88ad11fa 0x29c18c88e2814f 0x38403b80910646 0x1b1c42a40918002) (w 0xc9c3db85ad1382 0x1e1c25b8985014f 0x210c1e4846e819b 0x161c2d983e5198e)) (q (w 0xa0413f85b90b22 0xe7c66687fb109a 0xb5c10f82210732 0x280c18382b50d5a) (w 0x20f441d836f04c6 0x1dc0668107064e 0x33600080910f0e 0x12dc06680a709f5)))) (q (q (q (w 0x1e1c048800100ee 0x25b2053c0010632 0xc8c05340cd9986 0x227447b40a78002) (w 0x2cb4435411190ca 0x29a459e8cc31202 0xf841f387290aa2 0x20fc25b83df07ca)) (q (w 0x299c5a841178282 0x86418082b915a2 0x7fc12782530422 0x240454d8b3d0c3e) (w 0x17f44058155139e 0x1b4c0a084b7113a 0x6bc42d888d0222 0x216208cc6b50f72))) (q (q (w 0x98c02384110766 0xb7c08c414582ba 0x22644308145020e 0x1eec54087151292) (w 0x2234088811709f6 0x1ee425b81af10b6 0x344065814100ee 0x406e86b501be)) (q (w 0x418c8091014e 0x46616b8bbc822f 0x22640a2c7a11202 0x252444d806307ca) (w 0x1c540d7815d0222 0xc640838aa10b46 0x1ea44c8898509f6 0x1dc3dc84b7022e))))) (q (q (q (q (w 0x37435a80cb0282 0x45e04880a70002 0xc640a3c14112f1 0x29c00080dd022e) (w 0x1c040802a822f 0x16442c3806301da 0x27ec3d083b303fe 0x226426a8861159a)) (q (w 0x153c4a489c1106a 0x26145f087150f6e 0x12dc083811d024e 0x216c35a81410d7a) (w 0x232040c7b9035e 0x135456683b310d2 0x1db2046c6bd096e 0x2524076c901151a))) (q (q (w 0x13ec38a83df07ca 0x227404687a91322 0x216c0888141096e 0xe7a046c6b5035e) (w 0x232088c36f056a 0x4444ea8861081a 0x6bc42d808104c6 0x23da040c7b90d6a)) (q (w 0x1ca43b883e11236 0x1e403a80b902d6 0x5fc483882710fa 0x7740ed81cd0302) (w 0xf7c0a0883f0362 0xa0448740338066 0xf941cf88e7130e 0x14c447688dd0586)))) (q (q (q (w 0x2340888262811b 0x241c1f280ec811b 0xcc2d1808d13aa 0x41c27d83df1542) (w 0x1ea45f0875d1322 0x15741a387150f66 0x1ee425b80810d8e 0x24400080e100ee)) (q (w 0x418c8117014e 0xb541e087008067 0x1fa41ad8a670b22 0xdbc44c81110a6e) (w 0x242447786d30a62 0x5ec54987b9116a 0xb640198319028e 0xce05380910002))) (q (q (w 0x34f2040ccab1269 0xc8c019408d8016 0xd9413340018002 0x24619388d48067) (w 0x4053cceb12b9 0x21d406987aa8173 0x27044bf8ce3077e 0x22dc42b89850f6e)) (q (w 0xe5a070c8d50f72 0x1a5c3ce82f1046e 0x29040e7830f0432 0x41c085888b16be) (w 0x23c446a82cf01c2 0x1ee445b88570642 0x1dc42b80b9064e 0x2592070c0011216))))))))) (q (q (q (q (q (q (q (q (w 0x1afc06584d10e9e 0x21d444587ab0aba 0x1edc1df84771382 0x1af425b898519c6) (w 0x25fc0ee87b9116e 0x275c654893681db 0x454346888a8223 0x774076836311e2)) (q (w 0x38403b88d50172 0x448587b9116e 0x45e18c88f081db 0x51e363871512e1) (w 0xc643db89c112fe 0x338a0aac4b7130a 0x2ef4358860b0c32 0x22dc1ef83e512de))) (q (q (w 0x27040a341678f72 0x23c40b384fb0f6e 0x41c0888319096e 0x1dc0a080ed02aa) (w 0x242c05c85ab03ba 0x43dc88b701c2 0x25fc38c800112fe 0x1ac430540018002)) (q (w 0x2e630d8077977a 0x32e2070c7110001 0x1c2c00040ed8442 0x188c65d80d68223) (w 0x1bbc1b141478586 0x5564d588ef0002 0x38400085810222 0x242408888550642)))) (q (q (q (w 0x59e08888d30222 0x21cc0eb84f511dd 0x21544ad80d316ee 0xdec0708111123a) (w 0x444070815482f3 0x8641108a3082ab 0xb0c06b8a4305fa 0x13c49a862313d6)) (q (w 0x77c0a4882d008e 0x338c16183030362 0x1efc3a988ef12b6 0x55442a810b130a) (w 0x3841bd80010dde 0x24740b381790222 0x44448441558222 0x234a0aac15502cf))) (q (q (w 0x1dea0aac1550222 0x277c12941798d1a 0x6360fe8ce10c42 0x26cc37784f702f1) (w 0x44400085750b02 0x444000857512b6 0x5e60b3815506f6 0x1d6a0c7c2b506cd)) (q (w 0x5e44cb419993be 0x1c4420141798002 0xca0d7c1dd033b 0x1c444ad403386d6) (w 0x5540d78000838b 0x79e4f28ce2835f 0x7f44b68a9b12c5 0x7a61248c2903da))))) (q (q (q (q (w 0x258c03186090f45 0x15c41681b502fa 0x222457a81e900d2 0xe7c3ad835f0532) (w 0x160c4ef836319c6 0xd3c1a48ac712b6 0x1bbc08881e716ee 0x5e40d780e10002)) (q (w 0x1a61bd81550f72 0x38600086ef03cd 0x5e610d80570491 0x2b1c17387a313be) (w 0x3cc08880e10692 0xdec0d7806901c6 0x2ab2034c16702aa 0x1a44cb40e18c76))) (q (q (w 0x14ac57240698002 0x59e1be8c0e82ab 0x5f64ad81cd0101 0x1a6000871300d1) (w 0x8840d7ca410de9 0x48c385896d03cf 0x17fc01880b683d3 0x270451288b309aa)) (q (w 0x123c20787910f1e 0x7340f485c907ca 0x1c2c378888912b6 0x1a435e84b70282) (w 0x42c085750ae6 0x351469640318a9e 0x1c4c3878327107a 0x15cc03484f7099a)))) (q (q (q (w 0x153c00085810aea 0x7ce38588ee816f 0xc600080b70062 0x1ac448386190c15) (w 0x25b41108bbd1482 0x79a05bc3df07ca 0x8440d741e78246 0x2dc0f3896d0bfe)) (q (w 0x1c2c2c088890246 0xc9c42a86f10e1e 0x1a419187a9144a 0x12dc01884d10e16) (w 0x1c2c47780010d7a 0x48c0be40318002 0x1c2c2c085751112 0x5720d7c0010062))) (q (q (w 0x79e06580dd0f62 0x85e4ea847d1265 0x1a40d7832715f9 0x1c3c6ab41af8002) (w 0x23744718573039a 0x8fe193883a8473 0xc40d7887b0472 0x42c0857500d2)) (q (w 0x2018c7b91542 0xdf404b41af8e26 0x104c023815d19ee 0x1724247849b095a) (w 0x734091849310d2 0x48c05b896312f6 0xf7c1f280cc812f 0x241c4348266819b)))))) (q (q (q (q (q (w 0x8446078a4106ee 0x289437881e90bfe 0x48c24980970f1e 0x1c3c0668573039a) (w 0x111c0bd81af0e0e 0xb6426683b90222 0x153c1d9857500d2 0x42be857908a2)) (q (w 0x48c65580310746 0x1c2c0be4097839a 0x42ba8123012e 0x5f60888888812f) (w 0x25e04b80010b02 0x21a40b7837d0359 0x32ac1d987070f46 0x25ec0e6889b0246))) (q (q (w 0x3740f3806310e6 0x160438780690196 0x408885730aea 0x25b20b7c0310246) (w 0x59c1f682110bfe 0x338c091886906fa 0x5bc26987a9144a 0x1c3c3788707016e)) (q (w 0x1bbc35e84b70e26 0x48c65581110766 0x40188097039a 0x1c4c38782168063) (w 0x7340918cab0062 0x16040be80010aea 0x4444ad40318002 0xc600085750062)))) (q (q (q (w 0xc6018811111dd 0x25e42a832700d1 0x22d2018c1110062 0xc63dc80310222) (w 0x2dc0b3c99309f5 0x48c0ae80470102 0x220c1cf40b78d6a 0x9541e1835f0dea)) (q (w 0x1de40f585e10c86 0x111c3fa87fd0dbe 0xf9c1f083e503de 0x1c3c37786bd096e) (w 0xb7416f80dd0002 0x206c3db898b00d2 0x66a091c9850f7a 0x14c29c80a1013e))) (q (q (w 0x1c9c3e4873d0abe 0x374068883f03de 0x7040b6405381be 0x1f143e487550eca) (w 0x1d940e0409f8abe 0x14e424a819b0f4e 0x124017809f0866 0x48c208840f00a6)) (q (w 0x1c3c389883f0f72 0x1a406e80d10002 0x1eec54087bf0ec6 0x3344b1402f930a) (w 0xbc2278457081e 0x1a416f81110d7a 0x1eec54087b71316 0x41c49a8031130a))))) (q (q (q (q (w 0x222435a888d0282 0x32c03480dd016e 0x44438984b70062 0xbe2d580010e1e) (w 0x14e671869310e5 0xf940b3409f828a 0x11c031809f0102 0x1ad444d802f02ba)) (q (w 0x1bbc25b80cb01ba 0x1c4c088803100d2 0x14c37a402f8002 0x186403b40478d6a) (w 0xf9403bcce312da 0x27e08383df0dde 0x77447b891b120d 0x41c04f80818102))) (q (q (w 0x1ea41ef8991130a 0x1c3c01784d5136a 0x435e84b70e26 0x40e281110062) (w 0xbe08888ef0222 0x25a04fc71111c5 0xd6a017c02f0222 0xb0c434839f06ca)) (q (w 0x13d4029817b19c6 0xee437a81dd12c6 0x241a029c3b30dde 0x338a050c8f709ae) (w 0x14c05081dd1726 0x437787130e1e 0x153c088806905b2 0x2e2017c02f0766)))) (q (q (q (w 0xbc04b40539426 0x714000402f8222 0x444477802f0222 0x1dc1f28080805f) (w 0x41c1ef83230e1e 0x1ea44c8898509f6 0x1a400086ef096e 0x11a018c1110062)) (q (w 0xc426980dd0e26 0x44400086ef0d7a 0x71425b8069005e 0x457e81110002) (w 0x4444778069064e 0xc6400087b917da 0x1c2c4b9400180d2 0x774190884e805f))) (q (q (w 0x11e01780008063 0x84411085fb12cd 0x25ca034c62f0c5a 0x18d403bc9030e32) (w 0x22bc2b988e912ee 0x446680470f72 0xb3c58180768103 0x41c0ca8076812f)) (q (w 0x1a43f787bd130a 0x22bc4748081012e 0x11c4bb88cd0f72 0xc45e940698002) (w 0x1c6438b890312aa 0x25dc46687b9115e 0x25cc0348001008e 0x11e19180318002))))))) (q (q (q (q (q (q (w 0x1b1c2ae83471399 0x255456f886d12e6 0xbc4bb86310c56 0xc6447480471206) (w 0x1ee44578031096e 0x25ca017c0010d7a 0x6000802f0e2e 0xbe24f83c90849)) (q (w 0xb3c53f8957018d 0xb3c66e879c8063 0x1a60358a6a808f 0x299a03bc65d0c0d) (w 0x12b42e6408194c6 0x28602b87c2812f 0x2de03180570f45 0xbbc16881f504cd))) (q (q (w 0x2ec459b40b985e6 0x1ea451289ac819b 0x37e11a8ca081a3 0x44632283c70bdd) (w 0x102a091c1211a7d 0x516214842d08fe 0x59e34b86a30be1 0x486090811b0f85)) (q (w 0x8c20b6c9b90759 0x94c127816f8526 0x4b409987a282fb 0x66e30a8c9e825b) (w 0x129c48d8a3709ad 0x6be25185cc835b 0x14c20e0c4a10d05 0x2b241d041e79592)))) (q (q (q (w 0x7440f341e983a2 0xdcc154839e83cf 0x99a0f3c1d103ce 0xe6a0f5c2b70556) (w 0x63e0e783a1031e 0x7be184872b1849 0x109a10bc29d0cd1 0x81c2f8423587ba)) (q (w 0xc945504207879e 0x95633286068473 0x1dca135c2970cd1 0x1e6a03cc18100f2) (w 0x9b600680070016 0x1b3c1338a7704a9 0xa2632d8c3e84ab 0x123c31d83df14f9))) (q (q (w 0x89e3328226854f 0x12ca011c0230111 0x165c67d40898a3e 0xb1616789248557) (w 0x335a166c51d151d 0x187408842dd859e 0xb9628e8d208223 0x81a0e3c1c71a11)) (q (w 0x1b5c3ba42078d96 0xa2630b828885fb 0x2d62197c3a70975 0x1b6451343338da6) (w 0xd4e36284b8869b 0x1a4a1aac4bf0e59 0x14ac0d6436383ae 0xdb63668416835b))))) (q (q (q (q (w 0x198a1bbc58f1a5d 0xdd4397437b8cba 0x2b60ec80ac86fb 0xdea1bbc52106ed) (w 0x1cdc3f5437b853a 0x22540068d4e86ff 0xc2a1c1c5910b0e 0x9521c6c6a30d62)) (q (w 0xec21c7c55b04be 0xe5e005800d000e 0x32e435882d504a9 0x13b212ac221142e) (w 0xf5450383a3804a 0x175430989dc876b 0xf0614a8266877f 0xf0e1d883ad0c15))) (q (q (w 0xeaa1e7c45b07b1 0xf541e8800b001a 0xf860868a8487bb 0xf9e21b843b0b41) (w 0x44e3948113111d 0x11208cc11d0231 0xffe1ff860f091a 0x105e07280f51005)) (q (w 0x8ba1f6c03307d9 0x23b2117c6a50d4e 0x3943e7442f8632 0x10ce19388528863) (w 0xc22223c06d1485 0x2c22226c6a50d66 0x22da227c4b50d1e 0x7d41784451865a)))) (q (q (q (w 0x96c12e838888a7 0x45408688328713 0x96c12e8384821b 0xc2c1088d0288ab) (w 0x8e446a44578612 0x11de2c38c4288e7 0x113a23dc2131305 0x2b9c4c1444f8d0e)) (q (w 0xf944c88a250a02 0x123619088e288fb 0xd2a249c373188d 0xc7c471434b864e) (w 0x12ce1908848892b 0x12de471831f1159 0x242a25ccb0b10ad 0x124a25dc7ad0f2a))) (q (q (w 0x233c45d44938cce 0x132e3348704897f 0x170a267c0bd0201 0x19fa269c525093e) (w 0xc8442244d58cd6 0x6b60ee81ac89af 0x99a27ac3271089 0xe9c27d42b38566)) (q (w 0x7641cf43a5874a 0xf2c29484ea874f 0x13fe2948c5489f3 0x43e447810f0225) (w 0x10c2089c0f51009 0x14a4629443181ea 0x18b465e89668a5b 0x1d1c14687f68a5f)))))) (q (q (q (q (q (w 0xa362978cbd1306 0x14be31083cb084d 0xeba298c6510bf1 0x4cc1d84537800e) (w 0x14e607a8c4c8267 0x14ee21680390845 0x58229ec9e910ad 0x3fc3fd45519242)) (q (w 0x28607280a08aa7 0x1a2aac7ff02c6 0x2e7a2acc4990942 0x4243b7404d809a) (w 0x1314064410987ca 0x181c02184048abf 0x1b5c69245758c0a 0x112c3b845798442))) (q (q (w 0x12c00b457d8e52 0x7c41de80d900ea 0x163428f850c802f 0x181412f826680eb) (w 0x1aa437086e305fa 0xdbc32c822b1a36 0x2b04355807481b3 0x3fc5a741f18db2)) (q (w 0x130428c850c85fb 0x160e32d89a08b03 0xe622d1c69d0a19 0xd0c5c54237846e) (w 0x14e427545ad8732 0x116403d453989da 0x258c406893480f7 0x2e2a22cc95b1282)))) (q (q (q (w 0x2ccc3ac875b0692 0x177619388c48bb7 0x2ec41c83211171 0x17b663284068bc3) (w 0x34722eec5dd108d 0xcac32045f58d22 0x17ee02183108bf3 0x17f646180011189)) (q (w 0x13d22ffc327108d 0x349a27ac5ff0002 0x161c66645ff8d2e 0x182e1f7850c8c13) (w 0x19fa315c3b916f5 0x147c305462d8912 0x147c5f1460b8b16 0xeac5c888b08c5f))) (q (q (w 0x340038bc30fb6 0x337a318c51f0016 0x2c20346358db2 0x1a5c2d1463788fe) (w 0x1d636880748b47 0x4ea31cc6a116b5 0x4c41d546418006 0x15042b746438272)) (q (w 0x195636684ed09e2 0x196e54580431989 0x317a331c56709d5 0x662343c69f0d66) (w 0x34740c7834f0692 0x1a9c359850c831f 0xeb41d7850c8333 0x299c19c86028d1b))))) (q (q (q (q (w 0xe7c1cd827504ce 0x2e2a301c36f1752 0x2d74280468f85aa 0x4f2348c9911166) (w 0x18c1e14693817a 0x464110824f19d2 0x11c22980328233 0x2e21e1cb85059e)) (q (w 0x14842e540b98f3a 0x1b1e38987a08d7f 0x4ac1668c030a25 0x1b7628e84c10db2) (w 0x11d623a83e3081d 0x1aac32f84070a2d 0x145e36887030e0a 0xd8236fc47f080d))) (q (q (w 0x163435f43618ace 0x1b962b484ec8d7f 0x1fb2373c58d160d 0x143409d86df039e) (w 0x15842e346f18a22 0x12241b787048df7 0x163436884070de2 0x14840928a228de3)) (q (w 0xc2411b8a748e43 0xe8211bc2cf008e 0x13aa1cdc39b141e 0x11c0f247278d9a) (w 0x1b9629386e48e53 0x3192396c58b18c9 0xe3c65f472f8b0a 0x186435486e10dc6)))) (q (q (q (w 0x304a1c7cc430cb2 0xdcc1ac47378d9a 0x92239dc33704b6 0x3d4278473d843e) (w 0x65401f8b028e83 0x1c644a64743859e 0x29609380a48e8b 0x1d1e08e81270fa1)) (q (w 0x13423a7c0f7182d 0x1b144e0898b087a 0xf940268108887b 0x249c47889f1129e) (w 0x13601685d10466 0x160a084c74d0291 0x329c27843fb87f6 0xe8e01483a28b07))) (q (q (w 0x1d3662a83cb1899 0x2860b180a102bd 0x6c0b241218242 0x4860e6812101ea) (w 0x3c4170834710e9 0x4d43e142e18196 0xb541334135825e 0xd409d475592ae)) (q (w 0x109409a80bd0db2 0x2d946ad85150c16 0x13044e985611722 0x198c5b241358a36) (w 0x13042c5858507ba 0x33bc28a46638d92 0x274c09a856116ca 0x22da09ac51b0982)))))))) (q (q (q (q (q (q (w 0xc9c19688d503fa 0x9409a80a68eaf 0x1b2456d83cb13b6 0x1d5c42b41359286) (w 0xb3433180a68eb3 0x159c31b47658a3a 0x1da62e385cb0ac2 0x1d644f48765022d)) (q (w 0x1c644bf41179286 0x1d94644890a8ecb 0x15842878bd50c6e 0x4d462f84ef0cc6) (w 0x1474278802919de 0x250c36481170982 0x1c5c4ae4117814e 0x18de0988b66826b))) (q (q (w 0x1a08bc1170eb1 0x198e1d185670ac2 0xcb442b80bf19d9 0x250c08b88b7041a) (w 0xcb45948856817f 0x22dc05f802908e6 0x14545d640bf9286 0x16142b08c3a841b)) (q (w 0x75c2ec44738982 0x1f0c06481770322 0xc9c0b088568193 0x9e413d80c90072) (w 0x2354107858f04ba 0x1b3427285130a22 0x25fc01486970d3e 0x2e9a064c4730982)))) (q (q (q (w 0x11cc0648c5f041a 0x32605380290982 0x23c20c8c64f0f95 0x8363218cef19ea) (w 0x33ca064c0290192 0xc446a44738c86 0x33d447886d9064e 0x1474270885708e6)) (q (w 0x207a018c0290192 0x10043e18bc501ca 0xa426086d50a26 0x25fa064c03109c6) (w 0x23c44f882cb05c2 0x14f407283190f86 0x259435d81ed10ae 0x45c05f80310052))) (q (q (w 0x1b641e142e19286 0xc9c478890b11aa 0x1ce417083210656 0x25bc2e885df0fce) (w 0x259435d81ed0192 0x2fc01884e90766 0xa41068943022e 0x3263668bcc8063)) (q (w 0x242a08bc567035d 0x2ca446a41af94e6 0x836190831910ae 0x28633181dd0141) (w 0x4d2170c55502bd 0x25fc191890b0142 0x2ca409588d518b2 0x23c436c84c10a3a))))) (q (q (q (q (w 0x18dc1e140a1841a 0x242c46a86cd03f6 0x28442b832b064e 0xc410688f10db2) (w 0x1f0a018c943017e 0xc24050c9f3043e 0x2fe16786cd008e 0x1c5c4ae85bd0605)) (q (w 0x324279871512fa 0x1a0a106c6cd12fe 0x16fc306864f0c46 0x19fa1e1c4df08c6) (w 0x170449b8bdb0a62 0x25741e184ef0a4a 0x25f451287170606 0xecc2ef87150fba))) (q (q (w 0x2f405c82a9041a 0x1b344a7897f0d72 0x25942bc896f0ba2 0x83601980bf0d4a) (w 0x1e5c521804d126d 0x1f944be8991144a 0x1ae42ef87150fba 0x27dc59f404d8ba2)) (q (w 0x1b344bf84f305ce 0xb9c2c143c38766 0xc0c4fb82510b7a 0xf0c67182c31486) (w 0xcc05f86a50d9a 0x13409a81fb03ea 0xc1410687c3006a 0xcc2bc896f017e)))) (q (q (q (w 0x23540fa81fb059e 0x1d5c19388b712ca 0xbec4bf81ed065a 0x282026c9430062) (w 0xcc50a83070f3a 0x1b3422881f503f6 0x1364a1804d0122 0x33ca048c4c50191)) (q (w 0x224a026c1af009a 0x291417040a1804a 0x302c306813e817f 0x14f466a81fd02be) (w 0x2fc17d831911aa 0x149c0ee81210142 0x242c0188943014e 0xc6026885714e6))) (q (q (w 0xc60188d1d014d 0x22c2026c5851931 0xf343a040a187ea 0x3262b284ee817f) (w 0x13ba090c0f10dc9 0x4d636684c501d6 0x30601280c10759 0x2b3a106c58f15ad)) (q (w 0x302c0b284ef003a 0x4860e985690242 0x1a0a0e0c6490381 0x15ba170c6450c3e) (w 0x1a1e1c4370882 0x852228cb9107de 0x11ce29f848108ba 0x8521e8c3d118c1)))))) (q (q (q (q (w 0x76c04b44df8ac2 0x76e1508266812f 0x402150c4510a25 0x133c5d344e18006) (w 0x7560ea8bc089c7 0x139624d84a30429 0x13a62e385cd0b0a 0x1a0c340828103b5)) (q (w 0x4dc58341db866e 0x45c26f41378db2 0x137e28c84e915c6 0x13a633d82b10cd5) (w 0x13ce2d787931669 0x9ae380826b0731 0x172a1cecac90739 0x16741be4531990e))) (q (q (w 0x14f6347839886fb 0x15560e88b5503d1 0x231a274c4e90d05 0x176646985bf8e2e) (w 0x4ac18586ad1582 0x23543688a5506de 0x8cc3618001118a 0x18de2508bf28bbf)) (q (w 0x137e4638a1b09bd 0x34e21fdc6d507f5 0x198e1ee86438c8a 0x101a347c71b118d) (w 0x17f235dcbdf1916 0x2fe2372c5210a4e 0x1d0629187398db2 0x1d5e545865b0809)))) (q (w 0x8523acc71911a5 0x2e6a3b2c4970112 0x2454468476b8da6 0x150c62188188edb) (w 0x1db4469847309ca 0x2022239c8d30b7e 0x231c469856109ca 0x76f8f8e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1843241),(10,10201563201),(11,126034243265919892595023877),(17,108313439338637),(19,896324638145159302),(23,68010047270111171421732997),(24,139649050722388),(25,106115691372716),(29,8265100717857529208985),(35,9076667382909313130665),(38,9076811514592278274198),(41,8523301086195570884740),(42,7969714099905612619911),(52,1085478022457639057),(58,9408852905719624179910),(59,74357830281905344559308966),(60,3166850113202627106908418604445470220431294481),(61,9887945740058032709636),(62,1245249),(64,77078282351455979733385390),(68,1040455223679312073),(70,981897982156128310),(72,972894630655205523),(74,77077544414117043620905126),(75,8892344074404938064017),(79,123157517164598),(80,72846304040972139433107652),(82,9408663735840825090183),(83,17047486590),(84,886442146373812736261287092262),(86,58337533764408135539343493),(91,761192459464155260),(92,9002880402215824334996),(93,12215058485),(95,73752444949314405024342149),(96,896314743211597958),(99,628947897897755379059177734292),(100,73752555643291296035217556),(102,9408947495606255190175),(104,1535787952985907270),(107,8892402623947866505385),(108,77078097884011944035754167),(111,65289890352962715876794501),(112,586818641196722770337935687688),(118,1040435979809603753),(124,5645383810372063952950),(125,8449599696438547423365),(129,954848893111279751),(132,15200261245670118293512),(134,711652309847171095),(135,983027757818548728225922801668),(136,1085493418036633764),(137,64381941411478205394632756),(139,8892344072205713907872),(140,8560329682331811217561),(144,73752777004220176993034388),(145,716156463525953660),(150,824246153117728892),(153,8375646055617254277252),(154,990910679572979859),(155,8302034750498370150559),(161,12080611353),(162,574473699433001609407595872390),(163,40047658884367738124248332023035863209),(167,44734904463749187270770712),(170,8301940157310452310151),(179,1112516666678870180),(182,9076694401208206639236),(183,1035927981732978822),(186,8043649699386536173714),(188,6494042136800291659911),(190,70126183859670450447646854),(193,837758051981418645),(198,8449514115399096279176),(199,123708011618463),(200,596756016009225004370349097129),(202,1148524020133961878),(204,999917878962077875),(205,8523427186985137373320),(206,1835135),(213,7969952816526467080339),(214,8892344063958034227353),(215,17047224446),(224,8892375591354986004653),(225,105565331324983),(226,15033426044),(227,8302003224201131188381),(234,1085473625686122641),(237,8892375593003582464176),(242,1031427681043259561),(243,1148524019194241177),(244,869291496783978649),(245,102266461036689),(247,609136019684333936175377432744),(248,77077323003650213278130359),(249,12214853686),(258,8707908163811694452869),(259,8560320698774204096645),(262,4564077015905960893318921152675972),(266,981897982156111924),(267,1080995317645164711),(275,9408884439714383716527),(277,1148550411634352305),(279,74659582035878196790231193),(282,4706083592785844875715963922743428),(283,74357940786706858475167913),(284,1376309),(287,100065759117365),(290,1013430876934627488),(298,9408884439711296618665),(299,8781695141208057897161),(300,1783483730447679532),(303,72846562326915467196104877),(305,1148518521837527190),(306,7933005268139210096788),(307,12483674284),(309,5172633493308612027640250415694012),(310,981897982156275784),(311,7221260810945512785523048309915652),(324,9076883578784056991945),(326,3992146471252161624255490651304732565120294978),(328,130870278536229392593764366),(335,999917878961823879),(336,609132393755537921765214331030),(339,586846752337671729101654270020),(341,1148538315932745878),(345,1085469776657350801),(354,959367338091946117),(358,999917329071923353),(365,8892362075606959333524),(366,1031424932129742981),(368,8892362082205639770281),(369,9408852905719624155286),(370,968391028141875336),(372,1612349146651205670),(373,7933005268139679883414),(374,65289927183388373549236359),(375,103366241058964),(380,99517413433477),(382,1031441424804364421),(383,123155503644725),(385,1085473625350774944),(387,104465886920854),(391,1107989974220185750),(404,1376321),(407,32039670540121858879045636),(408,981897982156210240),(409,9408965508355497320620),(410,128150638163960843855085594),(415,1107989974488637606),(416,1148553159809392795),(421,12886376473),(422,8191327264456335212694),(425,12544348975607361216585),(426,129660504112334830194294803),(427,105565801316508),(430,9002984003701568995476),(432,8302007727800557576352),(433,1085491218207924381),(435,106115691282591),(438,66498779337646440900370566),(440,7969862721992052097160),(443,1040455223410417817),(445,596759340149382546285063635079),(446,77078097884002595636502685),(447,1616842849465696276),(449,9408852910117267865652),(451,7859218307238809895077),(452,1144019320927789214),(454,124807321936022),(455,1148550411634589865),(459,124809201172684),(461,869298094659117216),(462,7121298993149788815517),(465,990910679572848773),(466,188022797295683),(467,869299193499558033),(468,9408879915220948369577),(469,108311694327940),(470,109411205955716),(471,116008275722372),(472,124804368744580),(474,70126147164368727669645445),(475,13134644785966536564809),(477,8892344075503443116185),(479,1040457422299799716),(480,105015844151468),(481,123160135065756),(487,1026935627428962436),(488,8449622214436684669076),(491,954875284611965077),(492,1026932878649892996),(493,1026937276696404133),(494,1031444175731146949),(496,819741999438700567),(499,1008928926440464542),(501,1148524020133920928),(502,1040437629076996246),(508,72846304040972138493051015),(509,8892375605650516533455),(511,609136323133350497794323972231),(513,15033426016),(514,963883583378350214),(515,1035941177416278150),(516,1035945575462789254),(517,1035945575865442438),(523,8265100695865148883040),(524,8707894637619850805385),(525,7969952812676565639318),(535,131953610063925),(536,8855396506223854534768),(537,131951596798005),(538,15053020595190753755202),(540,112709740839044),(542,126034243351505880654315556),(543,113809252466820),(545,999917878961578119),(546,120406322233476),(547,8892235973167320187033),(548,569517707998579924663146971289),(550,116011228913830),(551,881487060563713988631305281572),(552,981902929958609095),(553,9002857884217955950761),(554,864796144030818462),(555,4989943235028163120981304092057673),(556,72842798704670792592556104),(563,65289669037080275546341511),(569,1040453023984681012),(570,108210962383546307593183300),(571,9408965510005369086171),(572,7969952817076222886035),(573,108202661339699891323461673),(574,8377244288122392044371283758735433),(582,123157516910617),(584,900799098633592913),(585,1148541613930717359),(586,123157516910633),(601,123155503644727),(603,123157517500512),(604,139654084100120),(605,17047617728),(606,1148550411030290604),(607,131954281709620),(613,77077876473537964384174254),(615,6641530511650326749316),(617,8302034753247149400265),(618,628946386445504106124769886382),(619,116558433779767),(620,1531274456545656852),(623,596752086557481286271796510772),(624,6641530511650192507015),(625,332153477494243710764112797055557597061252),(626,8892344073304956895284),(628,628946386445513125418786996417),(630,990910679573102740),(633,1967626492089843341602987901714449),(634,117661972496437),(636,73752924596187168736092313),(639,8449568167941815607444),(641,1148550409084117152),(644,122608969900183),(647,999917878962077846),(650,1013428127551529110),(651,5172611205551537461992838841680006),(662,7859218291844371890324),(663,69218862422772157221511304),(664,77077323035183657610887328),(667,8043730788922128744582),(668,40546159957511018193840255936633307289),(669,8560262142083443753095),(670,8892199942722308989107),(680,574469467639090998014249074820),(681,64381978300462753186365464),(682,1148524019664003225),(684,1085487370991116421),(685,132503634845865),(687,7859114700806403817619),(693,8302030241949530955840),(698,609138438975003871660595593416),(700,1040435979809628329),(702,507587455961990950705516560388),(704,9076811516241478590662),(705,604185167070210948325499510932),(719,1148550410023714975),(721,1103503968993730758),(722,9371954918371362455710),(723,1071984270166769830),(726,75566755925857045728084122),(730,1376281),(735,123157382930484),(745,9408852905719019782279),(748,15033860148),(749,8892344059559182336159),(750,117659825012822),(751,7121253929659750842409),(752,12215287960),(758,4990042282019735149658621567631559),(759,1062977070777794724),(762,1044958820420599941),(764,12886392857),(765,74356280566225577106915463),(766,117661972725812),(767,134702926586022),(768,139653010137184),(769,9408888943311595167904),(772,9408965501208470495415),(773,9076811512392852299977),(774,8412688192242479177875),(789,107598678076772488548360265),(790,8892393607403165769904),(791,1013428127551529120),(792,557138912068617926376648736870),(793,139650862653504),(794,7969961829224420925593),(795,8892375604549394178224),(796,1130522268155822230),(798,8892344075504450019473),(799,15033311328),(800,6715326495144419672197),(801,9003096602489420095684),(805,131957302001836),(806,13134604254669603110948),(807,130307430383788),(810,554662427453341370618781859988),(811,8523422693281852891271),(813,1148550411634647175),(817,604187585475324561788092661965),(820,1080995317645164718),(821,1144045712428351662),(825,119860593524860),(834,999917878961954963),(835,972894631259168916),(836,8560158541147924627616),(838,74357129233564148096352388),(839,123157382832180),(840,1022615550695204518670360952854),(841,7895918115861831000198),(842,9003096601389706879145),(858,1013398437112578076),(859,131956428742752),(861,5172623584951930333818784113606856),(863,9408852905719489626265),(865,12080971928),(867,864771401797632127),(878,69521167687169556727668870),(879,1035942826683719814),(882,1013429225250824244),(883,9408947486809692741782),(888,2843658109979140628235030948469887656466202758),(890,1572991),(893,8302034752697594978464),(898,140203706269886),(899,1026930674525446213),(902,1144034165945630845),(912,1013428126947205273),(913,9408965512753544028359),(914,105565196886068),(915,8117540287063797563573),(916,9076829514694921724073),(917,106115489980583),(918,74357239914028594649227399),(919,74357239927539943622721671),(920,1842008532686258180),(921,7748447747163028619411),(922,77078245480481431196590214),(923,8117553797861740028052),(924,8191327264458147291289),(925,1148522921024938140),(926,6752301057431852613767),(927,9924825742699498405954),(928,8191322758109136871577),(929,1148524020133961863),(930,14362001473),(931,7896030706402270937174),(932,6752310062980900307046),(933,9261116804849248575636),(934,4706086069875033720009534223843460),(935,959370086871089305),(936,198092471764557110219083251720),(937,3547417),(938,9076667379610174193814),(939,77077913371533560258347208),(940,12080128052),(941,1013416030843011231),(942,3547421),(943,1040435979809603759),(944,1108016912255041711),(945,3547423),(946,571996308160240326075376631860),(947,10810269458237556883522),(948,569520428339955512702639071392),(949,9408924967160811806892),(950,16107601972),(951,995412629664464948),(957,1144031963700494431),(958,3481959),(960,810733705034899477),(962,1098994319703179412),(964,12214829121),(966,1022438075987951764),(971,3514697),(972,1026900988382969956),(974,106115557138606),(975,954843394345042004),(976,864771401797632064),(977,80273342496892),(986,80273342496881),(990,3514711),(992,8892344075504450134176),(993,1143994578694602878),(995,12080390196),(997,8892393616748611764393),(999,1080944183911415920),(1003,102762421323924269040902169),(1004,819735405523927094),(1007,1878069770868924493),(1008,3449189),(1009,3481957),(1012,103915929854108),(1014,8302007728900270194847),(1017,9408924967160811806901),(1021,684627416702812184),(1023,972865490711134341),(1024,977365238222061640),(1025,1008886589873487968),(1026,810728206269186100),(1027,657604719426961424),(1028,131953475952692),(1029,7084373967159050666048),(1030,8892362091552025682056),(1033,73752887527039391577047177),(1044,887309742174822532),(1050,8892344074403931488409),(1055,548888),(1064,1148555359906619582),(1073,8892402627798036652237),(1076,1085493417432424617),(1083,1035925232349929606),(1087,711649014467035166),(1090,72846340934460285912662212),(1094,8301940149613870915732),(1096,8892344074404737130656),(1097,7969754636150751002757),(1098,1148541615004549255),(1099,1040449724912705683),(1100,9408924951217222000800),(1103,8449599694789079015572),(1107,9408969986663605567636),(1108,869295345141883030),(1109,8449622216635707965641),(1113,15237506057473788264470),(1118,1491011),(1119,8265145769249180598430),(1133,1148518522240204950),(1146,72846082639502610793832584),(1154,7416280248647771259004),(1158,8486403092793753395252),(1161,1013428127148531847),(1163,10201563189),(1164,9371972920119111884869),(1165,8892344063958369771673),(1166,10201563191),(1167,1031441426146336915),(1168,574469467639090998014450401412),(1169,7969898751338826875015),(1170,959366238378991749),(1172,9002835366219214913669),(1199,864771401797632125),(1200,12215058556),(1210,7121258446456269799478),(1216,12618036868861838114889),(1217,13208332683068834390054),(1219,140200686117036),(1220,12214829081),(1221,3416421),(1222,9002880402216092672153),(1223,9408812373322977894598),(1224,3383639),(1226,9408924972107674493094),(1227,12080635956),(1228,140203706269907),(1229,1148553160883159219),(1230,9408839395470833500310),(1231,9408812373322977501337),(1234,135802303979668),(1235,73752444949314405024301189),(1236,7969952822025367494789),(1238,1612349146651205702),(1239,8117540287063797440665),(1241,869283249036984350),(1243,977365238222078024),(1245,31133566520765789206003734),(1248,3416405),(1249,240188780772708476631948460052),(1250,73753182891143743537709225),(1251,968378385771675798),(1252,8892393620598513279152),(1253,8523368657784919367830),(1255,9408924972107942928520),(1256,240188780514431535002392174612),(1257,73752777004220180550230217),(1261,1031445275377049801),(1262,8560320698775009566884),(1263,106115355779241),(1264,7822288786995836600404),(1265,8117540287063462060180),(1267,8892344075504449691793),(1270,8855126288044705611828),(1271,1148550412171165868),(1273,1098995419684708499),(1274,8449599694788474871961),(1275,1085473625820594345),(1276,968384434159108228),(1278,1148524019664019609),(1280,990910129817165977),(1281,1148522370866495638),(1285,1008926177124515936),(1286,8560262142083443769477),(1290,855784546259771542),(1291,140200551833772),(1292,3514709),(1293,6641553030194527731764),(1294,7895931627206777421888),(1295,725165861937872960),(1298,3383655),(1301,9408852906269245431961),(1302,9371806280889343991966),(1303,7969952822025031950489),(1304,1144045712428294318),(1305,8892402627796627202245),(1306,73752444949314401467441285),(1307,8302007725051375820960),(1308,12885917721),(1309,1085473625820438688),(1310,7969862734086948462728),(1311,968374537145335958),(1315,7969952819276588228756),(1317,103367843513964111937658905),(1320,70126220906302428157116551),(1323,75566866777478066511241399),(1326,7969961814378463568020),(1327,8412616123095850721344),(1329,1085498367650955437),(1330,8892402627797969404108),(1331,140204578291884),(1334,8892402627797969141932),(1335,8412616116498780954676),(1336,123158188236896),(1337,2080833),(1338,1098981675453816996),(1341,7084401004151520624668),(1343,1098977826827509908),(1344,3481929),(1345,9224227824150620070042),(1348,1130533811484336284),(1349,1148550411634647238),(1352,1022440824767094985),(1354,1855527031841275972),(1355,17047404630),(1356,73751559406503730701631636),(1358,1085498367650930864),(1360,1376296),(1361,869299193835159697),(1363,1148524020469334161),(1364,10330847735215691055112),(1365,9408924968811891458255),(1367,4665518777507808689520197888180360),(1368,596759340850327303037004316812),(1369,963857191877664901),(1371,9076811514592278274246),(1372,9076770979995400183955),(1373,972895730301067411),(1374,9408708777335462297748),(1375,8892393620047616409767),(1376,9408965501208202059959),(1377,74357239909522245437104278),(1378,1966145),(1379,869298644079460476),(1380,106115557081245),(1385,1013416030843027613),(1388,15237474527328594370598),(1389,1031442526463664276),(1390,66498890031610683836121220),(1392,73752444805181622010978437),(1393,8892344072205848141984),(1394,7969898763983680381063),(1396,6752319063033396625460),(1398,972894627433259077),(1400,17046896664),(1401,1085473625686335648),(1403,1013430876867518665),(1404,139648178298904),(1405,139650191564854),(1407,1148524020133937302),(1408,8560104498502420471974),(1409,1148524020133937318),(1410,1040432131183132807),(1411,9076811516241478590614),(1415,103366240837765),(1416,131951596904472),(1417,9076843046387410083975),(1418,1736821),(1419,12214829097),(1420,13422813256),(1421,14228119636),(1422,1013416031782568089),(1424,15436079206),(1425,9408911461310067622054),(1426,1148548762098712766),(1427,124806717800596),(1428,968391031027835033),(1429,9408965512751396298927),(1432,8302021240249378193558),(1433,1085473625216491680),(1434,12101424440460393652241),(1436,2080881),(1437,1148552611127369911),(1440,13208364209365737611302),(1441,139652204830804),(1442,631424986791456282596437459078),(1443,7896021713497137275014),(1444,9408852906269715611798),(1445,864795044049420444),(1446,7121118821673546989620),(1451,1098981675319574661),(1456,9408812373322977894601),(1457,1572961),(1460,1008928926910218396),(1462,1098981675453816980),(1463,869298094457880751),(1464,968374535333118076),(1465,108312969494662),(1466,7121258459652959666300),(1467,869298644079050780),(1468,9408924972660920287408),(1469,13134604257418516668484),(1470,1148524020469522608),(1471,134702322122836),(1472,12101501001654058819601),(1473,1040449725718405270),(1474,968378385771700374),(1475,7859128208856238309500),(1476,1572977),(1477,132504104681649),(1478,1148555360108077246),(1479,604182447060917304153515196564),(1482,4219251282054889266484086431613062),(1483,7969961829224622252167),(1484,65289853509026811628535944),(1485,9408947495606255362220),(1488,959372835784401053),(1489,9408924972109419585729),(1490,72846304000439192561197192),(1491,604183655912936430039030988932),(1492,1148544911525994671),(1493,1477288984572379144),(1497,1148524020670898357),(1498,1148536114761867423),(1500,972865490711109768),(1501,1130537659036631188),(1503,15348127970173423058976),(1506,959376134184804486),(1507,70125667467949770584162437),(1508,574473094970082794893888102536),(1509,574473094970082798742581878982),(1511,77078245480486929828659406),(1512,65289669010057028514799751),(1513,1148524019999645856),(1514,8523395679932774531204),(1515,9408924972660719100111),(1516,9408965512754818957487),(1519,1148538315999994054),(1522,1035950524204638342),(1523,8892344075504382976160),(1524,7969898762884168753285),(1525,968373436022988947),(1528,4990042282926429514369593045598345),(1530,1148524020469432480),(1531,7932955736241568268438),(1533,7969808679346279424133),(1534,75566940623003906559590578),(1535,8892344070555641061533),(1536,7785431306752970793092),(1538,972864940955279495),(1539,9408924972659309617328),(1541,972865490711117959),(1544,73752887527039391577047172),(1546,1148555360443285599),(1548,73753367372096930460377261),(1549,9076770979996407218326),(1550,9003002018649834406021),(1551,12618036868861838041110),(1552,9002898420463094104198),(1555,33249260510085932839911446),(1557,12544222866020157857817),(1559,1148550411030347951),(1562,8302025742199402438809),(1563,8892344075504718635209),(1564,8117540287063193264261),(1566,9408852908468806017232),(1569,1148555360108077278),(1570,1148524020133838998),(1572,1148550411231813822),(1573,8523368657784919343254),(1574,70126147096801536703266948),(1576,7969862721992052097172),(1578,8449581680390569533588),(1579,981888633220071579),(1580,9076770979996205965462),(1581,8302007716801951219860),(1586,9076798002144061571207),(1587,8191327264457945718919),(1588,9076770979996205637767),(1589,8302034753247350333593),(1590,990909029500002437),(1591,72846340893922941463986312),(1592,1148550411030487230),(1593,1130525566757953671),(1594,8302034753247350628505),(1596,9003002018649833898131),(1597,9408852908468268695711),(1599,8892402629995650343087),(1600,66498890031625530464845957),(1601,959366238378950809),(1602,9408852908469007302810),(1603,140201759989950),(1604,8302034751047790502041),(1606,8892362086054467592393),(1607,8560081978854747472005),(1609,1049465172316979241),(1610,4990042282019735149658621567631494),(1611,17047486560),(1612,9076798003793396162710),(1613,1107986124788383891),(1614,72846340934460285912645768),(1617,9371954918370355814558),(1618,1031424932129833108),(1622,8302025743848535761049),(1623,1031424932129874068),(1624,8523301078498788278405),(1625,586853704731496090487578239174),(1629,591805464962424588981524570308),(1630,13208364209366677250121),(1632,9408924972660920205478),(1633,1040457421293019305),(1634,1148550411634647206),(1635,981897982155882520),(1636,959366236768223379),(1637,1013429776953188487),(1638,1148555358832697527),(1639,7969952809929397239961),(1640,9408852905718818726041),(1641,139654083879024),(1642,7859218305040390627481),(1644,77077913376038260336623788),(1646,9076667379610442653865),(1648,1031430430090764457),(1649,2081008),(1650,8892344075504718618825),(1653,17046683745),(1656,16107143265),(1663,7969961813278951940243),(1664,9408915961059860258912),(1666,8301994206003069091976),(1667,8818336396986193051784),(1669,67706598095883976588689504),(1670,1966177),(1671,17046667361),(1672,8892199937772627132513),(1673,8301994206003068993669),(1674,8301994210403799998597),(1675,2080865),(1678,1843368),(1679,7859209275848755560580),(1684,135802303979684),(1685,1035941177416278183),(1691,9113790580479540109508),(1693,77077322904563873509220500),(1698,869283245211238424),(1700,77077507372001861825790112),(1701,869283249036984348),(1710,10201341976)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c40484a70b7d 0x150439786de8ee3 0x16ec27286d117be 0x1c5c38588c711aa) (w 0x11ce3b8847311a6 0x20222a0c999131d 0x230a239c8d308e6 0x11cc46280010ede)) (q (w 0x120c23f854088e7 0x16ee0328c008a83 0x34723b7c4371945 0x18441fd47718c46) (w 0x1dce4cb88d487f7 0x4120f3c85d03ce 0x4a40ae81630a3a 0x171a3bac0030012))) (q (q (w 0x2022239c5cb08e6 0x23542398895022e 0x231c46186e50e16 0x23143e3800111a6) (w 0x79c0bd80570eea 0x79c3e38a1a83cf 0xcbc26841e78716 0x1b445cd40d581aa)) (q (w 0x13462008c4a865f 0x1b6416b81310619 0x16c1f9852e8eeb 0x1dde07a8a348a5f) (w 0x11ca3bcc7171435 0x137c468477f8b1a 0x234c38c87170e2a 0x1e0e2b3821489bf)))) (q (q (q (w 0x1532270c00909c1 0x1532013c4eb004e 0xdf440447878d32 0x265c46a88d30da2) (w 0x235428c877e86fb 0xdf443c478b932e 0x6c43c588c70376 0x6fc42e84df1072)) (q (w 0x20e40d8878b118e 0x116c25841bb89be 0x32c36184ed071e 0x230436f804f0ea2) (w 0x123c23f83df1072 0x1b845e741bf9046 0x1d94253821506fb 0x11fc0ef81bf093e))) (q (q (w 0x11cc63281070b86 0x14645a4858d0b02 0x235436884df0982 0xcca0ddc1bb132e) (w 0x15843c141bf93de 0x1bfc371855a89bf 0x4941b8455b8d02 0xcdc13a83c086e3)) (q (w 0xa362fb828c84eb 0x1f0a1e0c6f512fd 0x44a147518e16 0x1e0e38989088ecb) (w 0x1f3a3c5c6cb1831 0x2b1448347938f6a 0x4e458247959712 0x29fc46d80c68f37))))) (q (q (q (q (w 0x442340c7859e 0x18fc4ac47a5908a 0x13823d5cd0d0f4f 0x130c27884eb0aca) (w 0x154e07585528f5b 0x1ec61e284a10859 0xe3e483838f1149 0x1b9a3dbc6c917f9)) (q (w 0x163426546e78da2 0x1b6466e836f0752 0x35606a84d88753 0x1d1a03dc27100f5) (w 0x1b344f942718256 0x4de2c781368997 0x2b22a9c0f70aa5 0xd3c22940ad84ba))) (q (q (w 0x134e2b384d288a7 0x274a27cc6c909f1 0x77435f47478a4a 0x182637086088d7f) (w 0x18da397c4c70e5d 0x147c05046378c3a 0x15062cd85408143 0x362315c6c50c55)) (q (w 0x9d40ed40d98da6 0x9d609382ec83b7 0x43a176c3b90879 0x1b2429c410f874a) (w 0x1e60da8078874b 0x2c020dac6f10811 0x15e41b2803313be 0x129c5bc44098442)))) (q (q (q (w 0x14e65888854887b 0xeea2bcc03301d9 0xf1c32146c583ba 0x11de37084768c87) (w 0x774362853f1069 0x1ee6385896e8de3 0x331a19fca17067d 0x29923e2c857180e)) (q (w 0x8ac5bc47c79466 0x299c14986068f93 0x1e4a149c6cf0d52 0x96c5a547cd800e) (w 0xebc31a87d88f9f 0x19a41994635875a 0xc223e8c25d04c2 0x447d47d58066))) (q (q (w 0x4a440147db91f2 0x3cc17747dd823e 0x158e2b18c6a8feb 0x1fde368858d18c9) (w 0x8323fcc0e918f1 0x7343ff81630072 0x83609287210a42 0xe3450a869504cd)) (q (w 0x202618582d50ffb 0x20464a080011299 0x1bea40bc5270a42 0x15042e545898b12) (w 0x171c22e85ca8df7 0x17b62f685a29033 0x2f2a40dc4a30ce5 0x30e240ec42308c6)))))) (q (q (q (q (q (w 0x1584455481f8ad2 0x277c125482f8986 0x1e8a41ac1fd19c2 0xbd401a805f017a) (w 0x14cc5d3405f8492 0xe641cf82e703be 0x2504387897b00d2 0x17c0fe81fb0002)) (q (w 0x1a9416085ff060e 0x1b644a68b0312fe 0x28e40a081430612 0x6ac67f881080bf) (w 0x205c0368151016e 0x2534095878880d3 0x5940ee89090002 0x5920a1c81701e6))) (q (q (w 0x323a160c817039a 0xb0c5b142e780ce 0x3cc07187a28a67 0x2d8c4ad40a5814a) (w 0x7fe0ff82529083 0x2412395c7e90e55 0x1664381485980ca 0x47407c485b8dc2)) (q (w 0x242242fc8ef1252 0x45bf885f0636 0xec0348d0490bf 0x217e000894110be) (w 0x29fc19d87cf04cd 0x131416987330996 0x58440b884090cb 0x217c5bf8865016e)))) (q (q (q (w 0x316a420c0011282 0x210401d8865902e 0x2106000894110be 0x217e01b8307162d) (w 0x217c3d1891f00e5 0x204c17982fd0722 0x22d40008b7f1282 0xbf60af81d902c2)) (q (w 0x16449a849109e5 0x26bc3d183b30a9e 0x1acc1698777145e 0x20b4444857705fa) (w 0x5840d881d90396 0x45bf894102be 0xbf6432895b116a 0xa9242fc2cf162d))) (q (q (w 0x184411485a7007a 0x2b64109814e90d7 0xf94209878f0e22 0x25ec1bd886a829f) (w 0x175c0a7896d0e36 0x304456383950722 0x13dc3d1885f05e6 0x56c0a08b7f05b2)) (q (w 0x76441680510922 0xbf42948935116a 0x22242bb80011282 0x84e432895b0396) (w 0xdee10083ed162d 0x1a9c35687011a1d 0x2dd417a83910cba 0x1c6c4bd837b05de))))) (q (q (q (q (w 0x442088b516fe 0x2d321bdc86512b6 0x1e3c3888a2508f6 0x53e1f2814f0826) (w 0x17a438d868312f5 0x151425787370bce 0x5dc1ca84410876 0x132c17a8c110676)) (q (w 0x84c26282d30e66 0x15dc0a7896d06f6 0x20b4248888900a2 0x2dfc16c81d90396) (w 0x21944ad88b50282 0x250417e8529126a 0x25ea028c8410002 0x1440a7c71b1a22))) (q (q (w 0x2c5a028c86512b6 0x2dfc42088b516da 0xc7c07c42138002 0x210423c88b51352) (w 0x102a07cc0011282 0x343402082fd8c2e 0x10dc22e8425085a 0xbd41c3865509da)) (q (w 0x84c1a780f90d66 0x1440a9815109ee 0x44a08b7f1082 0x16ba07cc1dd12b6) (w 0x2a043e98b3515da 0x13ca109c7bb1322 0x28bc4d783b30a9e 0x124410984fd096a)))) (q (q (q (w 0x22242bb80f9126a 0x7640e5895b105a 0x25040d881dd02a6 0x41c42088b50002) (w 0x24c05840f980a2 0x24e2b083dd093a 0x8c049814f12b5 0x1cc56e8091055e)) (q (w 0x2d1c4098ae10f46 0x1445bf84f70326 0xd3c5638c0b1082 0x5940008941199e) (w 0x1acc570409381f2 0x84e09180b18eee 0x25040b280931112 0x3e4028800116fe))) (q (q (w 0x256c07c814e8127 0x1e8a049c093102e 0x14a423c8be91816 0x250407c8093055f) (w 0xf72049c8410002 0x256c4f385610b22 0x1834562871f14e6 0x1e8c0398add0122)) (q (w 0x44a081651816 0x2b1c53a40f99082 0x4a408f87a286f7 0x130c2b08c34870f) (w 0x4844208c1087db 0x2804276894d07a6 0x3dc2b3868707a2 0x3472209c5270d9a))))))) (q (q (q (q (q (q (w 0x3dc36681211082 0x256c500894d0a4e 0xb2614a82c88243 0x19fc34085e30c9d) (w 0x266422a84f10592 0x164432f89e70e0a 0xbec3ca849b0a4e 0x104c33986cd01ee)) (q (w 0x2b120c9c19307da 0xb3c0938a99168a 0x64c47786d3018e 0x3dc45389090d9a) (w 0x64e4ad81210ad2 0x734160821302bd 0x256c29386cd01ee 0x77455e85308427))) (q (q (w 0x149c07b85910326 0x256c1f684130ce6 0x24220c9c2131112 0xe1c4a6809301f2) (w 0x57c0b282af0162 0x15a429386cd01ee 0x1bd207cc95b0242 0x64c4bf80f903ba)) (q (w 0x1c8c4c740f992b6 0x1d2c3c1897f0da2 0x25342c581dd0f9e 0x1a40b241939082) (w 0x319c610819302be 0x253459484c10b16 0x4842b480f91082 0x149c1f684130ce6)))) (q (q (q (w 0x1a636680f712b6 0x1c7c484898d0125 0xe1c091894d168e 0x57c60581650162) (w 0x2c603486cd01ee 0x584296847910b1 0x14fc22140f981ee 0x130400e8b8f00e6)) (q (w 0x1444a68a011652 0x16ac36681d903a2 0x3dc0b080b100d2 0x4865b1806880a3) (w 0x582028c0f900a2 0x14407b81ab016e 0x1c0c687405181f2 0x150c29f83910d4e))) (q (q (w 0xa45c78c2105ea 0x2ca42608129070e 0x28f4049894d1402 0x16ac36680f70242) (w 0x2c4028815100d2 0x1ddc00d878480a3 0x1a2058c6cd01ee 0x7440a740f98e3e)) (q (w 0x3dc07c89090126 0x14428e894d00d2 0x77438e890880a3 0x188c4bd871b12b6) (w 0xbac03681fd1792 0x148c07187a307ee 0x2504000894d070e 0x95a034c0f300a2))))) (q (q (q (q (w 0x5f450682530cee 0xfd40be40938c46 0x2c9c68686230126 0xe1c0a181fb12b6) (w 0x148c132812b0252 0x1444a08001129a 0x174c671409380da 0x38c3d18d0d12b6)) (q (w 0x44a680f3070e 0x94a07cc0511282 0x23d4311895b0a66 0x1e8c1fb806d01f2) (w 0x2534079852301c6 0x1a402889410002 0x1a645dd40698126 0x4428894c8127))) (q (q (w 0x2f4a07cc0511282 0x16344ad8b630722 0x253436880f90dfe 0x48602889410002) (w 0x341a091c69d0f09 0x256c5b18ac7072a 0x1e8c0b081650286 0xbbc0498121016e)) (q (w 0x5da090c0511282 0xcec0c2817d8a96 0x47c3998cff133a 0x44a6899f0242) (w 0x48c17780511282 0x14440d1817c8243 0xbd419d81850d2e 0x58405b82d30e66)))) (q (q (q (w 0x1444a08001129a 0x7120bec12305de 0x5f41c381510286 0x1444a08001129a) (w 0x33fc05b414392fe 0x2534090814302ca 0x48602889410002 0x3e20a1c14f16c5)) (q (w 0x2b1c1c8897f0cc2 0x50c5b187111a1a 0x24c090852112b6 0x2504000894d05de) (w 0x315c4fb40f980a2 0x25fc19789870b2e 0x1c4468681cb03a2 0xe1c39981f516c6))) (q (q (w 0x3e40fd87a30992 0x1444a08001129a 0x2d241e041218286 0x4844ad852110ca) (w 0x7ec1c387a30992 0x2504000894d01f2 0xbb45df40f980a2 0x7f419789630ae6)) (q (w 0x44a681ed03ea 0x4840bc8b748243 0xb0c24888730aae 0x34340ec81d112fe) (w 0x6c44ad8b630e22 0x15c0b0815d0a42 0x44a680f90252 0x1a449a80511282)))))) (q (q (q (q (q (w 0x1c1c2b989c281f3 0x94c124861f053e 0xb0c4bf84910242 0x34345b1871103b2) (w 0x32c000894d0aae 0x1e8c05b80ef10e6 0x3e40ac80f301c6 0x250403489350362)) (q (w 0x2943c4406980a2 0x242407c86f5035e 0x1a6034895b03ba 0x58c290814312b5) (w 0x38c1c380b700d2 0x44a680f901e6 0x256a034c0511282 0x29603481431a3a))) (q (q (w 0x2de09485231245 0x2d22077c2cf147d 0x3e6290811f0992 0x48603483291211) (w 0x1a445a831f12e9 0x2c5a0a1c6ef0242 0x44a681430256 0x1444a08069116a)) (q (w 0x7744ad8d0f00a3 0x1cf2052c0a50242 0x48645487a3006a 0x50e141846d0c9d) (w 0x53e08b838308e5 0x5764638a1b08e5 0x5f61198d1d0d1d 0xaca0c2c3d309d9)))) (q (q (q (w 0x1a6437f4193857e 0x71634e85ec8347 0x27720e8c067178d 0x84e3578c4d0036) (w 0x224212bc1f71961 0x7e408c4265839e 0x311425f41198c2a 0x17dc3778749132a)) (q (w 0x812141c7730442 0x9dc20c8071003a 0x464125819b056e 0x1854020825503f2) (w 0x12fa00ec2211986 0x1db208cc2b50572 0x88408c824b0c32 0xb5c581834a8233))) (q (q (w 0x2ba441c8035100a 0x1c745be88ba8337 0x9cc0cd89cf11a2 0x88408c81f704f2) (w 0x1c2208cc7730506 0x99c04a86650a12 0x3b435686b105aa 0x1dcc36b8119142e)) (q (w 0x1c9204ac2830442 0x95c40282d71606 0x186c32b88d304aa 0x1dcc141801d012a) (w 0x1de4301401d8442 0x1b0c45d88d30ee6 0x23443ac88bb01b2 0x74450877302fa))))) (q (q (q (q (w 0x99c5338a56803b 0x1c142c685be812b 0x46637785de81db 0xf7c48685811189) (w 0x66e03381fe82fb 0xea20fcc10b0a01 0x2b040f886ad07de 0x137c2d88c7083ff)) (q (w 0x228408c88c3029e 0xdbc38a88d11132 0x22ec469870b11aa 0x188c0da414f8eb2) (w 0x31cc28686831142 0x17f423481190d0a 0x1aac26f82151186 0x1c1466682bd0cbe))) (q (q (w 0x7742d985bd097a 0xdbc369801d029e 0x1c2c46a860909ca 0x22ec469871511a2) (w 0xdfc17441198eb2 0x147c10888c914de 0x299c2e18b030d2a 0x194434c86a90d5a)) (q (w 0x15740768ac10b1a 0x232c46185fd0f02 0x1824272836f003a 0x1fa442e81dd0232) (w 0x1c5446882c316fa 0x75c469870b11aa 0x11ba076c7591176 0x22cc10a878f1756)))) (q (q (q (w 0x9fc328865f009e 0x1c14460817d0502 0x744658ce5097a 0x1824272836f0da6) (w 0xb0c5be81df1046 0x1c2c46a871511a2 0x6ec462810b11a6 0x77441c811901da)) (q (w 0x1d6445d81cf10f2 0xf143118cba829f 0x232c3288c27121a 0x1924533417d918a) (w 0x17440be867f0e02 0x16dc10a82e11192 0x42c0a785730b22 0x1fa407681bb118a))) (q (q (w 0x7446582c316fa 0x1824272836f0da6 0x1c54468870b11aa 0x20e40eb811911a6) (w 0x22ec0e7887903ba 0x347200ecd1d0eb2 0x2354468801d1132 0x22ec469870b0e2a)) (q (w 0x44a00ec5d90eb2 0x1b942ec40ed81ca 0x34740f380ec8217 0x22e418d88bb0bb2) (w 0x13b2076c01d0bc2 0x3b426f85cd08b6 0x231410a80011186 0x5743bf85870b22)))))))) (q (q (q (q (q (q (q (w 0x286c085899711aa 0x7445c85e10636 0xdf200ec5d90b56 0x16443e040ed8882) (w 0x44e19088468217 0x4664a587151299 0x23ea0a7c6191a39 0x140c00e415d8e8a)) (q (w 0x6d651d8d1c82fb 0x226400e831911c1 0x23ec08c8d1d17a6 0x31d208cc94d0e32) (w 0x79e2b081bb8b0e 0x7210ac79d0039 0x1c5c4a64255864e 0x46654b8119128a))) (q (q (w 0x95e25386170f91 0x253438b8a1d0225 0x72089c1190716 0x129c0a3428399c2) (w 0x2df402385dc828f 0x23843698d1d0586 0x252c385894f0226 0x25141c58a1d0e2a)) (q (w 0x57408c894d0e2e 0xdec07581208227 0x277c3668caf058a 0x1a448e411999c2) (w 0x2e42658b868243 0x64205cc6cd0f3a 0x20d41cf81e30e8e 0x17c5d086230586)))) (q (q (q (w 0x1f54352806910aa 0x114c0198307025a 0x57616286cd059e 0x25fc0ae870f12f5) (w 0x48447782cf1606 0x48408c88ee82bb 0x22c152411983fa 0x27dc161819f158e)) (q (w 0x338c32886f30ec6 0x6f45258c270f7e 0x4b441688890ef6 0xcc183805f020e) (w 0x2c0c229887312fe 0x13dc16782c51742 0xf9403488550d9a 0x258c2e8815d126a))) (q (q (w 0x21544c4896d0232 0x29448e405f80d2 0xb3c229857880d3 0x29442a86cd1312) (w 0x86410f80b88117 0x22c02f806911de 0x1a60758b8680bf 0x29442a832d1169)) (q (w 0x1cbc396800a8117 0x46618e88b48173 0x48636786e10e05 0x31e34e86a5018d) (w 0xcc2096c33d04cd 0x6120aec6c90cc6 0x4a426841858ace 0x67e453801c8323))))) (q (q (q (q (w 0x1e4a0dec2cf1905 0x165c076411b8236 0x2f9401c8c9c853f 0x171a157c4a7146e) (w 0x24fa159c1d70ad2 0x165c64c42b78002 0x159c4f142bf8da2 0x33fc05b87928583)) (q (w 0x302c3c942c597d2 0x24fc4f68cd508f2 0x2fa4162894b0002 0xb1600e81dd0a56) (w 0x214a164c3f30845 0xc64162831d8642 0x34344ac42c59266 0xd72162c2c50653))) (q (q (w 0xd0a19ec6cd1842 0xd0e133898714ce 0xb5c44b84c90891 0x2dc17587ff0f26) (w 0x57a05bc12b0a46 0xbae2948ae50862 0xade1678925056d 0x641fa86270859)) (q (w 0x127c2b381851902 0x334a1a5c3cd0a3e 0x7fc671437d83fe 0x345408e879283ff) (w 0x252c000893f05d6 0x2de0ee8155016e 0x5563c9874319c5 0x132c02386d319a5)))) (q (q (q (w 0x449f897b02aa 0x5541be894a82ab 0x7fc4a5415592f6 0xc9c00e8155056e) (w 0xca405b88531a3a 0x2de49982c511da 0x66c0e882e70c9d 0x347416186231392)) (q (w 0x163425e4155894e 0xc1c39587548337 0x74601986d9170a 0x193a0f7c53d03dd) (w 0x16042b841ff88d2 0x11041f7858b15ee 0x147c0aa42b7886e 0xb9e15e81c0858b))) (q (q (w 0x19464e82fd005d 0xf2421b80030a56 0xbae0008b42805f 0x2acc0ca82fd8226) (w 0xc9c00e8303039e 0xb1401788110f4a 0x16a45d1840a805f 0x134c2b382651902)) (q (w 0x10dc21d802f0a4a 0xbe1628003094e 0xdbc3048c49000d 0x55629281548653) (w 0xdf62e5853f0b99 0xca6408832905f9 0xca21c1c765129d 0x2dc162802f02aa)))))) (q (q (q (q (q (w 0x55617e8810805f 0xc1a162c3030039 0x51a194c037006a 0x114c204864f0796) (w 0x1f2c31182cf0d9a 0x331a1d4c5250586 0x20bc2118cbb07e2 0x2be21e0c5250796)) (q (w 0xf04327828116fa 0xea400e832710aa 0x35c31181ad094e 0xea668e82c30f96) (w 0xb0c1408b7d05f9 0xc143fe43c19022 0x1ca467088350d96 0x741e080330c9e))) (q (q (w 0x1f2c1d487a5064e 0x34741618623035a 0x16343a841ad816e 0xc1628f868d0f46) (w 0x4c455d804d08a1 0x2a1d4c6d90a3e 0x147c09c872f0a2a 0xea418243c18db2)) (q (w 0xbc0d683c10db2 0x1acc09c89c6835b 0x1352182c51f172e 0xcc1b58b8b0c92) (w 0x174c182836586ca 0xc1621b84a70272 0x2d24185843706c9 0x10e416b81310992)))) (q (q (q (w 0x147c25385f7060a 0x2d243dc43658db2 0xc144b684390992 0x25b2182c51f0c2e) (w 0xc14173819b0f72 0xeac01b8bf68783 0x2845d28abb0d66 0xcc1e083f51396)) (q (w 0x147c253830505ce 0xf060988438860b 0xc161b283050272 0x24ea160c5250581) (w 0x5521b2c9470002 0x2f4160836504ae 0xfe4292815487e3 0x14945cc43f984ae))) (q (q (w 0x10401a83f906ca 0xd9625383f10872 0x133c2d487430279 0xb0413281dd017a) (w 0x2ffc269856706c2 0x99621d84370a4a 0x13a21f8c8f51a39 0x107423282e7097a)) (q (w 0x1dc421343f9886e 0xfc425385b707f2 0xfc4181825487e3 0x49c02080350f4a) (w 0x22640aa43f18bee 0x16dc3b582fc87f3 0xfe43e582e71966 0x3474161862305c2))))) (q (q (q (q (w 0xd942fb83f10816 0x9944088437094e 0xb9c131866a84cb 0x188c02988a901ae) (w 0x99468e84370586 0x2dc01781ad060a 0x14e3858936805f 0x114c01982370da6)) (q (w 0xc9c00e82cf0d9a 0x24d40ee88431a3a 0x74193884281af 0x35c08b83030a4e) (w 0x14a06bc0b7005e 0x312413641ad86de 0x24d40d680530c12 0x35e01780b701ae))) (q (q (w 0x24d40238b7d00a5 0x954000892d0db2 0x2dc4218d1d0586 0x14e01780d71256) (w 0x1dd42518abf17e1 0x9b415e82810992 0x58c02681d10c6a 0x9d45718af30ffe)) (q (w 0x7741b1812b0a42 0x449686d900a6 0x2dc01780d71256 0x1c5c49a402f85f6) (w 0x22a029c02f125e 0x17e4a6881100be 0x1fd206bc0a510a9 0xbc0ce41ad8402)))) (q (q (q (w 0x27dc1158876833b 0x4c440141d18732 0x193c05783e700c2 0x1a0433f861d0286) (w 0x449c41318956 0x4ac5c789450403 0x4c40f1814b02a6 0x2d1459d86ab0a92)) (q (w 0x11c1ca86610536 0x7441a8834f0f3a 0x6543a18b03034e 0x1b4c1b785030fe6) (w 0x142023c2cf12ba 0x1841e040518e2e 0x50c32780af07ce 0x12ac340867f0c3a))) (q (q (w 0x6540d3805103c6 0xd3c1a885030fe6 0xa6c11283491716 0x11c675879d053a) (w 0x1445818cea80a3 0x11a028c047059e 0x2dc017805319d6 0x1d0c0e88b02808f)) (q (w 0x674028804706de 0xb3c029802f016e 0x6421f4047803a 0x14e158839880a3) (w 0x1d7a030c2270129 0xa04327409586d6 0xb4c07582f6815f 0x46e08d815e8263))))))) (q (q (q (q (q (q (w 0x50e5ea81290f25 0x218435a856b0b8d 0x69e19e801c833b 0x50e0a1811f17a9) (w 0x8965538bb31545 0x2942064c4c30191 0x2fec08d42279626 0x14da08dc1c9180a)) (q (w 0x72624f84971996 0xbda11bc00b0f99 0x1bfc4cc86ad0b06 0x8de006823684ab) (w 0x8da131c00b0a6d 0x1c8c0e24265893e 0x16340e2c6990b46 0x172c0e9857084db))) (q (q (w 0xa6e22084370b86 0x3b20a2c3cd0289 0xd4400e42b18da2 0xa361db828c857b) (w 0x1a645b0858d179d 0xd3c17842e18d3a 0x49462843038406 0xc165ab801c824b)) (q (w 0xcf629483cb0749 0x721a8c6170879 0x31fc38040fd81fa 0x1d9c13743658cc2) (w 0x3362ce80cc84df 0xe9622085970d75 0x612169c2d30039 0x1afa0c2c52701ea)))) (q (q (q (w 0x2f45a443c18a82 0x7d400e40c38186 0xbc6178801c83eb 0x7217ac2f50039) (w 0xbcc00e42f985f2 0xd261a4801c85e7 0x721a7c34f0039 0xbdc00e40f781ee)) (q (w 0xbbe177801c85ef 0x412080c2d90201 0x39c00e410585b2 0x38e071801c81cf) (w 0x72075c0eb0039 0x3fc00e40f381e6 0xfc6366801c81ff 0x721fcc6cb0039))) (q (q (w 0xb3c00e41fb83f6 0xd6e16c835a859f 0x72168c2d10039 0x80c00e41fd83fa) (w 0x82616c82088407 0xd5a107c2d9041d 0x26bc00e435785b2 0x104e51e801c8813)) (q (w 0x7220cca750039 0x2ccc00e441d94f6 0x6560ca801c8863 0x7221dcb0f0039) (w 0x2ca400e443d945e 0x116e53f801c8893 0x72236ca990039 0xb643f444739546))))) (q (q (q (q (w 0x12765a3801c88f7 0x7225acb7f0039 0x2e1400e430f861e 0x13465b6801c897f) (w 0x72269cac70039 0x26a400e447988f2 0x137e5bb801c89ab 0x72272cbb50039)) (q (w 0x308400e44e993ea 0x13ce61a801c89e3 0x7227ecbeb0039 0x332400e45039906) (w 0x143616c8c4c8a13 0x72288cca50039 0xdb400e452d9402 0xee01d801c86db))) (q (q (w 0x72299ccff0039 0x2f1400e41ab8356 0x14f666a801c8a6f 0x722a4cd290039) (w 0x34ec00e42dd85ba 0x15e66a4801c8aaf 0x1e020c6c18d0039 0xb6c00e459d85b2)) (q (w 0x7960f2801c85b7 0x722d7cbd30039 0x81c00e45b1934a 0x114e229801c840f) (w 0x72117c22f0039 0x176c00e418f831e 0x133e16c84ce8b7f 0x722e9c74f0039)))) (q (q (q (w 0x1c9c00e4135826a 0x176e608801c8bb3 0x72048c0910039 0xb6427144cb8996) (w 0x17763a1801c89c7 0x1eb22efc78b0039 0x154c00e45e185b2 0x138616c84e08aa7)) (q (w 0x721f6c3ed0039 0x29400e40ef81de 0x24e049801c814b 0x84a1bdc37b0039) (w 0x48c00e421385b2 0x2c6058801c8247 0x720dec1bd0039 0x17c00e40d781ae))) (q (q (w 0x31e063801c80bf 0x72098c1310039 0x1a400e41ad835a 0x178e16c874c80d3) (w 0x72045c08b0039 0x46c00e4225844a 0x95612a801c8237 0xcf200ec3030039)) (q (w 0x14841d242d985b2 0x16441b785308607 0x99624b8264867b 0x5da298c7610cd1) (w 0x22415845e78a8a 0x16342e58be704ca 0x1cec1ca82a48563 0x2d82130c26106b2)))))) (q (q (q (q (q (w 0x33921acc4c10a36 0x163467245e98b0a 0x30e407484388bdb 0x7ac12d8b948bfb) (w 0x1f441a5864b03c2 0x242c2c685ed0b8a 0x7c1fa846f0e16 0x276c0c28c810032)) (q (w 0x127c36c860b026e 0x24241e287470d32 0x13045cb82c10bfa 0x30c31941eb8a3e) (w 0x2e5c48481eb0872 0x30e260851f0582 0x7ae206870f005d 0x2b042068b39005d))) (q (q (w 0xd2e26087470d32 0x180e2068715005d 0x25fc56086991839 0x103401786030f6a) (w 0x180e28f84c1172e 0x147c6408ab704c9 0x7ae0f586028c1b 0x7ae0f5834b0751)) (q (w 0xea42c68a730185 0xd2e0f5851f0d0a 0x78412d82771729 0x16342f685c50c96) (w 0x7c237871312fe 0x1e8c2fe8c6d0032 0x182c5cb813713b6 0xb0424f834b0db2)))) (q (q (q (w 0x30c260851f078a 0x7ac061871903d6 0x12a40f085c6803f 0x31b400385850b86) (w 0x182c28f8137103e 0x7c0f584c10db2 0x1f0c38587a2803f 0x2e5c00f87930bda)) (q (w 0x7e1a5851f0982 0x30e318866d046d 0x25b42f4871512d5 0x17b417040898112) (w 0x1d1c34b8b2112de 0x30a09bc4c10a3e 0x4dc044caf70112 0x109401a87928187))) (q (q (w 0x2e0c1fa860d017a 0x1d1c34b80c30142 0x22424f83c50582 0x306a044c4c10a3e) (w 0x23ba050c3f717a2 0x31b468f40c395f6 0x31b40728438826f 0x176400f80ba83d7)) (q (w 0x1d1c34b80a103d6 0x147c24f83c50982 0x1e1c00340a18582 0x2c1c26781a1183a) (w 0x284260851f0c16 0x143c013800c8343 0x307426781010a2a 0x130428f86970d42))))) (q (q (q (q (w 0x6842e340278142 0x7ae67287928343 0x2e409d804d0541 0x2cc4005404d8a3e) (w 0x9de1fb851f0a2a 0x9dc2858ce519c5 0x1b4460e84eb0756 0x130428f804d0d2e)) (q (w 0x3262150c0a1003e 0x14540068585004e 0x147c0048135017a 0x30740f540278142) (w 0x244c260851f0d2e 0x4d601382a10b1e 0x1604260891306d9 0x163c09a81a10b1e))) (q (q (w 0x9e28f80270542 0x306c48d814d155d 0x2e409b87930756 0x17dc4ed84c10a3e) (w 0x2240728c6d0142 0xeac09482768113 0x394044869709d6 0x284260851f18da)) (q (w 0x20dc47a84b88113 0xacc25d4135864a 0x1b4405082770a16 0x339428f8089004e) (w 0x4de05082770a16 0x1e4c3e18bff0d8d 0x147c61c86d1026e 0x4de044802701d2)))) (q (q (q (w 0x1343c984a7038d 0x30e407481370172 0x130428f8089004e 0xeaa00fc0a1003e) (w 0x1a5c05c84ed079a 0x284260801f09de 0x3142a640278a3e 0x9c00685851932)) (q (w 0x13bc34b86990c16 0x130428f80a1003e 0x9e16187ca803f 0x2bc01381e10b95) (w 0x66447a806b05e6 0x162c09785a30176 0x147c2b48451092e 0x145408f80bd15b6))) (q (q (w 0x159c1d48561001a 0x47c05d8479003e 0x3428a851f0752 0x338c00f85670ac2) (w 0x159c2b0800d06b2 0x110c0284027803e 0x241a026c4e7084a 0xd646714051816e)) (q (w 0x7c2b38561046e 0x7cc385811880d7 0x23c418b85da8113 0x1c2c06b40898112) (w 0x23d40448857026a 0x4ec0018035009a 0xd642538027003e 0x168c28a806b191a))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c28f83ef0b16 0x226260860b0db2 0x130402689a7087d 0x244c026c3ef0b46) (w 0x9c00f851f0112 0x2262c5806b094e 0x162c0448c670099 0x129c013801f0a3e)) (q (w 0x1d4386404d80d6 0x2c0038673075a 0x15842b38027009a 0x5f200fc4c1003e) (w 0x165c37f402783b2 0x235a026c6d10dc2 0x1584198406b8386 0x4ac06340758ace))) (q (q (w 0x1a9c17a40898e72 0x163437d40a18d2e 0x2e624b829a816f 0x834390847f0fd9) (w 0x11042b88244818b 0x117463a4119886e 0x17aa097c58d0d7e 0x4d61e386450c3a)) (q (w 0xe6209bc2710329 0x4ee4c382671656 0x53630e85590859 0x1c120ccc9f703dd) (w 0x73c2df41a1930e 0x3c607884fe838f 0x1aac260873519c5 0x184c21283f30d4a)))) (q (q (q (w 0x16ec294842d0c3a 0x5820f5c3cb123e 0x102c020852909ba 0x109421686130982) (w 0x7ac2dd85290796 0x32b44ad41eb923e 0x14a468687950e2a 0x7ac562840d00a2)) (q (w 0x14a41e5842d0c3a 0x15ba0f5c91f0b76 0x1c5c35b41ef88ba 0x12640e487aa83e7) (w 0x247c261845d04c6 0x18743d5420d83d6 0x7ac0e4820d05b2 0x98a0e4c91f0986))) (q (q (w 0x2714214845f08fe 0x14a41e586c90c42 0x247c2dd84c30d5e 0x338a0e4c1c903d6) (w 0x126424184810dfe 0x724274845d04c6 0x1a9435584c303d6 0x119c11b41c9923e)) (q (w 0xf2c41785671996 0x247c3c9805909f2 0x1b2429481c9017e 0x1641d641eb8f56) (w 0x1162106c42d0846 0x175c2238b6314e2 0x83425384cd081a 0x72448f86c9017e))))) (q (q (q (q (w 0x7ac30e84290086 0x8e41e5852900b2 0xf2c29481c9087a 0x164222856e80b3) (w 0x1874106845d094e 0x3c427c80bf03d6 0x1b2448f85290392 0x68401840598796)) (q (w 0x19c417f871116c6 0x1b2426689c513ba 0x21a4253861d00b2 0x2e6c4bf40bf8796) (w 0x21a438b871116c6 0x2fc35182ff0796 0x14fc62a801900de 0x129c255856f0986))) (q (q (w 0xf2c214842308ba 0xc205fc61d00b2 0x3043db86cf0e22 0x15bc261854318aa) (w 0xf0c20583bf0c86 0x2fc36484cd09ee 0xb0c10440f18b56 0x44431b82e7004a)) (q (w 0x191c10241a18c3a 0x14fc15f832f099e 0x2d8c4bf81a10ade 0xf2c56d87170e22) (w 0x44c2d5861d00b2 0x1b3c4ae40f181e2 0x3154060870b0f6e 0x190c2b784c30a86)))) (q (q (q (w 0x256c1e1840b077e 0x30607880bf0d92 0x3412184890d01 0x6c13e81010412) (w 0x1a940b385eb18aa 0x1641e586c90d46 0x159c41784a70c3a 0x6403741a1901a)) (q (w 0x172c10981df18aa 0x1641e58be5028e 0x51e40684a70c3a 0xa2400d800d0759) (w 0x6ba0e4c5d5077e 0x129c2ad81af8dea 0x172c055868083d7 0x2f9402c81eb00de))) (q (q (w 0xf2c30e84a71976 0x159c0d081c9028e 0x2fc060880d105e 0x641098c5480df) (w 0x1bc055c3cb00ce 0x1be30e80c1101a 0x7c260899d0c01 0x9cc1218208817f)) (q (w 0x14fc2b781110c6e 0x187405584cf017e 0x7c02c895b15b6 0x2fa060c0f100de) (w 0x180205fcadb017a 0x942f78671009a 0x7bc29f80bf088a 0x7c4ad80c1085a)))))) (q (q (q (q (q (w 0xf2c078806f15b6 0x190c205406f8c3a 0x20342b740bf886e 0x178c357805b026a) (w 0xc27085e118aa 0x1641e586c900de 0xed4080406f8c3a 0x13ac27686af098a)) (q (w 0x1641e586c900de 0x31bc005406f8c3a 0x14341d7813500b6 0x3ec3fc86af0986) (w 0x18741e586c909d6 0x126429740c180de 0x1314131850d075e 0xb22078c61d0796))) (q (q (w 0x2d8a07dc00b0932 0x108c2f586790742 0x6241d683b11006 0x3c462a80e90316) (w 0x159407d85690d92 0x187403780c10ada 0x2ac0a640e98796 0x1bc060856501d2)) (q (w 0x10fa037c61d0796 0x1abc13180fb040e 0x3f45238c550192 0x1bc048861d0d92) (w 0x129c2b740ab8796 0x10e41d784230bb2 0x1bc048861d075a 0x14ea055c0ab0796)))) (q (q (q (w 0x1352060c0fb0942 0x2aa064c2070d5e 0x1bc06483cb0182 0x1c5c47740ab8c3a) (w 0x3ee6ae884881d3 0x20bc07ecd17192d 0x29c44ad41478156 0x80c5cd8b63029b)) (q (w 0x51c37f86710bde 0x150c29f882f0d46 0x111429d84c30bb2 0x1bc04880c90156) (w 0x22a048c3cb0c3a 0x16d407d408b8e2e 0x20bc04889dd03fa 0x187402c806f0156))) (q (q (w 0x2a84192808a80df 0x2e6c3388d368123 0x261c4fb40ab8e0a 0x78c0c3889e8193) (w 0x2ac1cf853f0b32 0x2d8c16189870192 0x187402c86c901fa 0x21a4255806f0a4a)) (q (w 0x126433983cb0122 0x98a048c7170942 0x23f2055c4c50986 0x1084193832b031a) (w 0x2ac04880591092 0x1bc29284a10932 0x2442da884881f7 0x149425084990156))))) (q (q (q (q (w 0x24607d805900de 0x198413383270505 0x1c6447e82c30d02 0x2124048861d01fa) (w 0x1bc292895b00b2 0x18da07dc3cb10d2 0xd418841478586 0x1c020c3c427006e)) (q (w 0x1042fd4189942e 0x191c10185ee8083 0x212407d85b48317 0x3ee02c806f0a4a) (w 0xb6c0c6805b0aa5 0xf2c05d83210386 0x22a0c6c2fb00b2 0x22e0c680fb0632))) (q (q (w 0x2a0a078c4c301e1 0x15143b581bf06ae 0x285c37085650a7e 0x1bc29280fc831b) (w 0x23bc0c686728343 0x6840a38c070e2e 0x21a404580fb0c3a 0x3ec5b182c30796)) (q (w 0x1c0432f8396828f 0x1aa407e8a17031a 0x27742f7864701d2 0x18741e581670222) (w 0x1bc04580fb0a4a 0x1c24384bc82cf 0x109c05f81a1031a 0x1b2410480030036)))) (q (q (q (w 0x24428d861d0796 0x2fe0a3816700de 0x191c0a3c2730d05 0x59c048861d017e) (w 0x2fe04580fb01d2 0x10340b3c04716c5 0x3a405f80fb0cda 0x3ea05fc0fb0116)) (q (w 0x3ea045c08b01d2 0x216c339418d8e2e 0xe04369818d0b3e 0x5c40df418d8116) (w 0x5c637085990a9a 0x4d41c680bd0265 0x22c1c086c9031a 0x2f9432f8b24817b))) (q (q (w 0x277421380070267 0x9400c83bf0222 0xf2c0b880bd0006 0x2fc048851b0c3a) (w 0x22c1c0806f09b6 0x191c0a385ee817b 0x446048861d0796 0x1040c340bd817a)) (q (w 0xa9401e84268083 0x1984156821900b6 0xb544ee82670412 0x18741e580410d62) (w 0x44450b86d30122 0x202410440418116 0x44450b86d30d92 0x2f402086930116))))))) (q (q (q (q (q (q (w 0x16e02c806f0a36 0x2772099c1330815 0x104349805b071a 0x1bc28d861d00b2) (w 0x22c0888a17017a 0x277409984268083 0x10400180250032 0x1bc28d861d0796)) (q (w 0x22c0888a170122 0x942ea8060804b 0x22c30e86c90222 0x149407e806f09b6) (w 0xccc07e402580de 0x6c2138be50912 0x3c432382890006 0x4d435286ab0156))) (q (q (w 0x1e3444f89dd0bd6 0x18741e586c9004a 0x24403785250a36 0x22c0b3808b017e) (w 0x96336840d01f6 0x1902020c5210e71 0x7ec177405b800a 0x13b441480c680c3)) (q (w 0x6f407b84f30746 0x22e0f28aa080df 0x24646f800111c1 0x2f647e858d071d) (w 0x2fe29081dd1125 0xeac3ee83f71835 0x8bc23c84d5003e 0x1474224853d00b2)))) (q (q (q (w 0x1c0c07e40c78982 0x2841c8856f0a7e 0x59468284130126 0xc3bb802909e2) (w 0x147407b83f1174e 0x14b422484630982 0x13f2014c113018e 0xeac15e83490bce)) (q (w 0x112429683f109e2 0x31e07b851d024a 0x106c0ee8b690885 0x3dc0948c0b02c2) (w 0x14b422484630a3a 0x31c1ea802881e3 0xa6089844901e2 0x292063cd010e01))) (q (q (w 0xc7c55040f18e16 0x31a088c1fb01f7 0x24c10a83910da2 0x2574052811105de) (w 0x4ac471816501e2 0x2a82088c0f302c2 0x544289412584a6 0x199414b8407073e)) (q (w 0x25744c387010cce 0xd3c10a80a50e16 0x19409180930142 0x3cc088801b0876) (w 0x1960be86b68037 0xc3c24a4111814a 0x2a84088812382a6 0x4461a789870da2))))) (q (q (q (q (w 0x924049829d0e01 0x4440fd80630552 0x3cc1a78215130e 0x6b45fa41118da2) (w 0x1844c38aa10246 0x1b440798111035a 0x6e089801b01fa 0x3cc00d80bf1a39)) (q (w 0x5f43c9401b8226 0x1d4429081dd0a66 0x7742908533014a 0x1c2c032895c80c3) (w 0x6c0308065814a 0x48407640bf8226 0x3f4076c6d1065e 0xd241c881770a96))) (q (q (w 0x32435b40f3869e 0x3ea064c2ef0416 0x4dc47180c903ea 0xbcc1fc80f112ba) (w 0x287c0e580f305de 0x29427e838b017e 0x18440180e305a6 0x31a00dc01b0226)) (q (w 0x3ea030c2150722 0x25642d6898708a6 0x1acc05280610e2a 0x1b4431c85130d3a) (w 0x3c44ae82bf02ea 0x1ada030c0090252 0x294139834300a6 0x2fe34c86ad05e2)))) (q (q (q (w 0x9ac2d682d11715 0x98205fc399017e 0xd3c10a80a51a02 0x922063c38b143e) (w 0xe4c18f8aa103ea 0xf406380bf130e 0xff420080390086 0xafc471817500c2)) (q (w 0x3c44ae81370da2 0x6c09480030012 0x261c07e403d8226 0x3ec1c882ef03ea) (w 0x18611180fa8087 0x10c471813701f9 0xf40ac801b0006 0x2fe38a80a48087))) (q (q (w 0x2a841cc82c312b2 0x24c38040c7863e 0x36c067857c8193 0x286403c8a0b06a6) (w 0x11d42cb859b0eba 0x1fac61787e70fca 0xbb4312864d0f22 0x254412883b90ba2)) (q (w 0x5e40fe821b03da 0x1c2c4ae831f1542 0xe5405282870aba 0x254c0638345042a) (w 0x25540168141107e 0x20ac6a589b30d7a 0x4a425f88e303b2 0xa8c591895c80f3)))))) (q (q (q (q (q (w 0x29411480450e16 0x1ac417940c7842a 0xa8c04c40cf8d36 0x18402283ff0c1e) (w 0x7640e580c7019e 0x238c03c86d50802 0x5640ad8043097e 0x4a401e8523136e)) (q (w 0x44c00d80291272 0xf60fe8aa08053 0x3472014c02900c9 0x1484094816300ae) (w 0x44c00d802903ba 0x29200dc0a50e2e 0x76402a40298e2e 0x1a6435682f28087))) (q (q (w 0x6c0148200808b 0x1862e9855700ab 0x19fc1f38481095d 0xa424a40658dfe) (w 0xb4409d81f51542 0x18416785b1008a 0x24e2014c2ef0aae 0x7cc05240618e2e)) (q (w 0x26601480fc80f3 0xa42e982eb0035 0x7741cd82d1014a 0x16a2014c2ef0132) (w 0x4fc23c817d0232 0x77415e801b09ee 0x71c37886c50a56 0x103405f80508133)))) (q (q (q (w 0xa40af80990716 0x14ac0ee888d1816 0xc428189e08133 0x4052834f0e16) (w 0x13dc24e822508e6 0x57c60580290036 0x6a41cf40c783ba 0x31c08d863d058e)) (q (w 0x6a063c1dd02be 0x8941c140cf8002 0x13dc06385270e16 0x31e0ee80a50036) (w 0x5f406dc715127d 0x774052870b1286 0x2c4605807281c7 0x1ce0ee8d050a4e))) (q (q (w 0x1cc00d800101c5 0x2d0a039c099018e 0x90c3ad813f0356 0x852058c34f09ee) (w 0x6ac17540c78d12 0x29400d84f7027e 0x31c123839f06ce 0x302c0b2815f0162)) (q (w 0x774052834f0036 0xa404c8073019e 0x26429382ea8133 0x1cc2d780a50036) (w 0x94030407383ba 0x2a743408c87095e 0x261c013866114da 0xa4052834f042a))))) (q (q (q (q (w 0xd245c580cf00e6 0x102403040998052 0x16842578547083e 0x2c61f38c87117e) (w 0x193c2f280a10191 0x30bc1f380b10cfe 0x8544c380270cc2 0x2941a7801b09ee)) (q (w 0x26406780730052 0xa41a48b8b13fa 0x3f2013c07300f2 0x652013c02700e6) (w 0x1802039c5dd1a16 0x9c16780a51606 0x26414e8a6c8133 0x2e2c01d834f0c52))) (q (q (w 0x85404a840d0692 0x11c167802900aa 0xee01380790cda 0xec16e807301f9) (w 0xee0528717004e 0x338c02ac5af0af1 0xb141678215012a 0xa401d802703ba)) (q (w 0xa602b8aa0804f 0xbf201dc7171005 0x2fc4f681dd02fa 0x33c00d80a509ee) (w 0x294030802701ee 0x6e067802701ee 0x2b405984850135 0x1740ec825b0576)))) (q (q (q (w 0x15e06f83d8804f 0x311402ec0e911c5 0x18d409486d118d2 0x1ce323867e80c3) (w 0x1cc3d3870b19e1 0xcc1b583931462 0x58c0ee805d060e 0x169425784eb07b2)) (q (w 0x306c62c876f13f2 0x1840538c6518d2 0x4a40b181dd0086 0x10e1b882e50c6a) (w 0x29c02186d9013d 0x4a40b181dd00c2 0x172021c2e50c6a 0x1a5c34f8c1b02da))) (q (q (w 0x6440b1804303ba 0x10e17286350252 0x10c02ec3190035 0x1861278aa08087) (w 0x1c545508a3b12b1 0x85203cc01b064a 0x78a04ac399012a 0x2661cf830b0256)) (q (w 0x12dc35682390129 0x25611586cf0e02 0x26e18c801b0965 0x282a04fc36f11c6) (w 0x8ac54e8b79190e 0x1b3c04f87010dc2 0x27c04a40a18cb2 0x25605086190cb2)))))))) (q (q (q (q (q (q (w 0xe2204fc5210781 0x149c0ee81bb0b12 0x73c63d40a18ac2 0x2b63118aa0814f) (w 0x992058c3270ff5 0x6c42a40b3894e 0x31e1f88130817f 0xd82064c6d1053d)) (q (w 0x1b441d240cf8a4a 0x761fc801c81bf 0x4ba071c51f0561 0xdcc02940e98a42) (w 0x3c61b98bd880a7 0xc0a079c2cf0fa9 0x1b4406640fb8da2 0x4463698188819b))) (q (q (w 0x9a044c01b0111 0x1a5c0e240278006 0x46e368826c8233 0x3b2037c01b00dd) (w 0x4b402240ed930e 0x116356869908b6 0x2a82090c2b51541 0x7dc55041238572)) (q (w 0x4b60fa8aa08253 0x2a82097c2a91541 0x187c55041318586 0x4d630c8aa08267) (w 0x2a8209bc2ad1541 0x1b4550413b847a 0x18e0318aa080db 0x2a8209fc1fb1541)))) (q (q (q (w 0x86455041478482 0x56e10d8aa082b3 0x2a820b2c21d1541 0x88455041678446) (w 0x19e0338aa082e3 0x2a820bac23b1541 0x92c5504179843e 0x61e1248aa082fb)) (q (w 0x2a820c4c2511541 0x8cc116418d849a 0x68611982088323 0x1e8a0d4c3f104a9) (w 0x1c643d141ab8e2e 0xfe401e85f0835b 0x6f609881888377 0x1f620dfc01b12bd))) (q (q (w 0xc9c19087a1008e 0x1e82023c7b50656 0x4920e1c8d702f2 0x299c088415782ae) (w 0xdbc0cc41c58ca2 0x1b4c4cd83088393 0x1e4c098895e83c7 0xdbc3a841e58f46)) (q (w 0x1e8c18c87d903d7 0x6b43d081dd073e 0x6ae0d5880303ca 0x6b63d181dd0075) (w 0x1e8c0df83250355 0x6ee09981ba8357 0xb12058c1ab0161 0x1464275868d0b66))))) (q (q (q (q (w 0xeac3c983f10982 0x1f6436c832b0f42 0x2c40d587fb0642 0xf7c1d78ac2837f) (w 0x2a040a48411020e 0x13643d987af0ea6 0x3c02780d30aba 0x1e8c0ef81d7100e)) (q (w 0x1e8419087d90db2 0x6fc3cf83b90656 0xcb40dd8799008e 0xec405881ab0ff6) (w 0x6d2023c7930756 0x1f643d0804703d6 0x1e4c3d183210656 0x752023c1ab0ff6))) (q (q (w 0x6e40078807057a 0x6ac3fd87930366 0x71c43f400f8162 0x2c43c98047001e) (w 0x1e8c01d87a312be 0x102c2928884801f 0x63c09e403b97ae 0x1c2c40187c3032a)) (q (w 0xcac3ec87a10e2e 0x6ac3fd87a30642 0xbda007c00f0162 0x64409a404787e2) (w 0x196435486050c1e 0x4dc13341499886 0x14a40a2418f8246 0x2b421541458006)))) (q (q (q (w 0x326c007419580da 0x51e0318029028e 0x1a0a0d5c1711605 0x128c32281310266) (w 0x9ec01081a0836b 0x2372010c5f308de 0x68647088e7183e 0x8625186450041)) (q (w 0x344a072c0e502bd 0x49c007415f80c6 0x3920b1cbb902c6 0xca400740e5823a) (w 0xa400741b982c6 0x159c663416382c6 0xa402141bb8ac2 0x5e409c83068087))) (q (q (w 0x23f409883ea837f 0x25447e41d58e32 0x79638a871912b2 0x1ab405441eb92b6) (w 0x1b4c6228aff0422 0x52c5c740a986de 0x1aac35686e115fe 0x5e462241ed8d32)) (q (w 0x13040214127824e 0x5bc03040438006 0x5641334061824a 0x236c50b82d5060e) (w 0xc6400d88fc82df 0x4d40c441ef8636 0x7ac4ae41f382e2 0x16449741eb8806)))))) (q (q (q (q (q (w 0x24e41748b4112a2 0x1ba40bf41f58002 0xecc0cb82df16f6 0xac4dd84fb089e) (w 0x6b432f8573117e 0x1a7c16b80650e06 0xa0413c827f0d5a 0x13dc0b78aff028e)) (q (w 0x49c369835f0d72 0x6c1928131015a 0xd140ec81cb0362 0x7b460a406587ca) (w 0x51e08381530a02 0x352c4a883e500ca 0x105c4978d45143e 0x2b40ea81330332))) (q (q (w 0xc943698959024e 0x1ef418c88e30e2a 0x1fac3f7875d1316 0x7ac4a981f50fe2) (w 0x256c0a080011272 0x6c1c5840312ba 0xa3c145835f029a 0x51e3698146832f)) (q (w 0xb5c09280630359 0x51c0b78aff04f2 0x15420d6c12707ca 0x24bc400806d028a) (w 0x66420b8a1f035a 0x256409381d50262 0x238c38a83250da6 0x1fbc49c87bd0632)))) (q (q (q (w 0x256c4a882e90002 0xe2c201895d09ee 0x6620e5c9530036 0x287c3698131035a) (w 0x1c5403c88e312b2 0x1fbc3de8319064a 0x256c02c892f1682 0x6c1c5840312ba)) (q (w 0x80402cc1cb12a6 0xa3c145835f029a 0x25744ad81e5032e 0x1fc01341978806) (w 0x1fe192801a804f 0x54c57f41ad829a 0x7a41cf86ad03da 0x194c4ac81310e02))) (q (q (w 0x72e36982870ca2 0x58405681451241 0x105c03685290f4e 0x8440de4161824e) (w 0x449c81cb00b2 0x6c18c88e306de 0x25740a681ad12a6 0x28c20741ed8806)) (q (w 0xa4401583b30822 0x9fc16b8211001e 0x5bc57f8c4504f2 0x1fbc3cb87bd028e) (w 0x4cc4a88cbd0fe2 0x49c20b819703da 0x58449783e50396 0x254c27b80011272))))) (q (q (q (q (w 0xa1c0f486d30332 0xe9c415808f073e 0x6c18c88e306de 0x100c4ae89fd1102) (w 0x23e0a681ad0262 0x200c051c2d715fd 0xe7c047806302a2 0x238c093836f0262)) (q (w 0x100c4ae801b0632 0x256c35b81ad029a 0x100c4ae895b03ca 0x6f42c18186811f) (w 0x1e44ac81530262 0x47440180630e2a 0x11342ff8161082e 0x256c1b78127188a))) (q (q (w 0x7ac201895d09ee 0x1e6000893900fe 0x65e4ac813113f9 0x1e402ec05d11c5) (w 0x7bc47140798422 0x24bc000893902c2 0x7ac201895d09ee 0x9e40e2416180fe)) (q (w 0xdbc0cc815900b2 0x49418c88e30da6 0x449c80790312 0x100c4ae807f03d6) (w 0x5a419a40598036 0x2604087868b04b2 0xb2c3568ccd0ae6 0x2bfc032801704d2)))) (q (q (w 0x51c20b882b02de 0xdbc0938199074e 0xc6447181d50da6 0x1df43ae898b0f7a) (w 0x260c3f887eb0fde 0x23c4aa813312a2 0x449c83e500f2 0x22040f5895302c2)) (w 0x219c1a3866d032e 0x100c4ae807f0aaa 0x32c95b0036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9798992004),(8,1843241),(10,10201563201),(11,126034243265919892595023877),(13,12953264180),(14,1031430429486719028),(15,123709488275657),(16,40546342499199264779676416878695587881),(17,108313439338637),(18,132506520821961),(19,7121222422059109458053),(20,84121834545192),(23,1013416031312281672),(24,139649050722388),(25,106115691372716),(29,347128061958818802705645856804774409175174),(30,125905154768936),(32,8302034750498168823961),(33,65289927318514504312086568),(34,138000387440692),(35,7859159749997756579892),(38,140203706245335),(40,131948912115776),(41,1148550409084174511),(42,9408875411621320851508),(43,4624924244414610662731703643259033),(44,4888635186365248122968182608363607),(45,819742003801809029),(46,1008912431618138208),(47,117660697198644),(48,70126183859667699789512744),(49,84121834528808),(50,596757527129556481168057827415),(51,110510113595432),(52,959348643239788596),(53,105565331324992),(54,110511187370024),(55,68010194893609953062494260),(57,8892402626147359522989),(58,8302030245798761463872),(59,74357830281905344559308966),(61,1207024624592855044),(62,1245249),(63,12953264169),(64,77078282351455979733385390),(68,67103352950426297189957684),(69,1031427681042202664),(70,981897982156128310),(72,117661972742198),(73,137999716352052),(74,9408924972110694588512),(75,8892344074404938064017),(76,334875071795281392763403960008682652270736),(77,123158255108151),(79,9408852905719422787737),(80,557139214226227299795848241305),(81,1148524020133707923),(82,10268672052),(83,9408852908468268966047),(84,108208269564282246471147621),(85,117112150016204),(86,132506789158952),(87,130307430383805),(88,80273342496821),(89,123709689569481),(91,9408852906269715587232),(92,68010268680585699755892889),(93,12215058485),(94,631419243434591389436049096744),(95,106111194005528),(96,72846340902935088521052295),(97,17047142454),(98,68010047315146615389675673),(99,959370085729984564),(100,1148549861811642583),(102,1148550410560438431),(103,1013427027905683616),(104,1535787952985907270),(106,56494542842844044950830547780260536326),(107,8321925144),(108,9408924972660920164535),(109,131955623436372),(111,9408875425917187055816),(112,586818641196722770337935687688),(113,1148541614467653792),(114,7969952807179208827027),(115,86321663205428),(116,9408852905719288570009),(117,117107988783156),(118,9408839397120100802732),(119,968374536339898420),(120,9408965512754818982063),(121,9076667379610039926836),(123,117108257234996),(124,1148541614467260563),(125,77077507516136843392909465),(126,2080992),(127,117107988668468),(128,5756068780064155664437),(129,954848893111279751),(130,7822122130718134927413),(132,15200261245670118293512),(133,9408924968811622949024),(134,711652309847171095),(136,1148555359906357420),(137,1753174),(139,8892344072205713907872),(140,77078060940978702150983880),(141,77078060940980351418425544),(144,106114751766568),(145,132503030833192),(146,1044931881580167208),(147,9408708772935536533544),(148,95118829854760),(150,95118829191208),(151,106114751782952),(152,132504104607784),(153,132506789388328),(154,132506789404712),(155,132503030849576),(157,97317987360808),(159,90718635196456),(161,72544072572557683256926340),(162,574473699359210129510244614277),(164,5172623588276808392653242178584710),(166,15033958496),(167,132506789404897),(170,17047404756),(171,70124191530241297738801192),(172,100617059360808),(173,96218475716648),(174,596756922851226724925772922944),(175,8301994206003068969000),(177,65288746488181015947804712),(178,127005338427432),(179,127004801294376),(182,9076694401208206639236),(183,1148518521837371432),(184,127005875298344),(186,128104313167912),(188,100616522227752),(190,1044931881714614312),(193,837758051981418645),(194,1013427027905290373),(195,792724804889280552),(196,1044931881714384936),(197,8892375604548789968948),(198,8560081975006121230376),(199,132503634845736),(200,819750800901324841),(201,132503634845841),(202,72845750562080487002808360),(205,9408924968811555643564),(206,557140121031331022552951160860),(207,9408969986661927780404),(208,846820508001935232743575568406),(209,1148553161353314526),(211,65289927318511755197464628),(212,347128892848018051726491381183502127104052),(213,9408879915220948369448),(215,2080960),(218,8892362091551488745512),(220,65289004846184688071622788),(221,8302030245798761136152),(223,968378385771323432),(224,8892375591354986004653),(225,58034601211620937035071528),(227,1085491218207727668),(228,77078097884010841973948599),(232,77077913200375332196376710),(237,1085495067505320125),(241,1148548759615365286),(243,77077323021672859131453593),(247,123155570753591),(248,77077323003650213278130359),(249,8892371075659052679208),(252,12617996332615759814681),(255,130307430523052),(257,125905692565556),(263,1026915284114505781),(266,106115557081140),(267,1080995317645164711),(274,1148524018590162996),(275,609136625549358438073316745351),(282,4706083592785844875715963922743428),(283,131956026753228),(287,100065759117365),(299,9408924972110761763009),(303,72846562326915467196104877),(307,12483674284),(311,32519705018130611771997883612756118769364868857860),(314,7969961814378463568007),(326,32705068839447375633198688172007076402433165434946),(329,77078282337941882249027756),(333,68010268680585699823050905),(339,586846752337671729101654270020),(341,1148538315932745878),(343,40047699461569066235614544853124833440),(345,8302034751048126046365),(347,9076811512392650924188),(350,106115556941876),(352,1013427027905683604),(354,1085473625350602804),(358,999917329071923353),(359,12282388532),(360,12550823988),(369,9408852905719624155286),(371,8892375591354986143917),(372,1612349146651205670),(375,103365100077108),(376,1098981675118133300),(378,1098976176620339252),(380,95118292983860),(382,139652339761277),(383,123155503644725),(386,1098981675117879348),(387,104465886920854),(391,1107989974219931700),(398,131951596798007),(404,104465886683271),(407,9408924967162288283820),(408,981897982156210240),(414,77077323008157111104757920),(415,9408947465916823994534),(416,1148553159809392795),(420,106115557187636),(422,8191327264456335212694),(423,106115557072948),(424,9408924972110761762992),(426,129660504112334830194294803),(429,851282595698409525),(430,9002984003701568995476),(433,1085491218207924381),(434,77078245480487479987011759),(443,1040455223410417817),(445,73751596263959231871287348),(446,1013430327178821792),(447,1616842849465696276),(451,968358042658701436),(452,1144019320927789214),(455,77077544396099341609599016),(462,7121298993149788815517),(465,990910679572848773),(467,869299193499558033),(475,13134644785966536564809),(477,8892344075503443116185),(487,1026935627428962436),(488,8449622214436684669076),(491,954875284611965077),(493,1026937276696404133),(494,1031444175731146949),(496,819741999438700567),(502,1013430326977044532),(504,16443416628),(508,16443547700),(509,1085494519158989007),(513,15033426016),(514,963883583378350214),(515,1035941177416278150),(516,8117540287063797211188),(524,1098981675453677620),(526,7084401000295847854108),(535,131953610063925),(536,1085473624679514164),(537,131951596798005),(538,15053020595190753755202),(541,103363288014900),(542,7969952822025031721012),(554,864796144030818462),(555,4989943235028163120981304092057673),(557,1098976177224319028),(566,73751559406502079957729332),(570,108210962383546307593183300),(571,1148550411634614491),(573,103915594154037),(574,8377244288122392044371283758735433),(582,123157516910617),(584,900799098633592913),(585,1148541613930717359),(601,123155503644727),(602,134698496589876),(606,1148550411030290604),(613,117110606028852),(615,5756068781163868618805),(616,1098981675453546548),(617,869298643609288756),(619,116558433779767),(620,1531274456545656852),(623,869298640253255708),(625,332153477494243710764112688966967449649205),(626,1148536114761687092),(630,990910679573102740),(634,117661972496437),(644,959351393092788276),(648,1031424930988851252),(651,5172611205551537461992838841680006),(664,74357793419941843433873586),(667,959376132037197876),(668,16107372568),(672,1148536666665394383),(676,135802303840308),(682,1148524019664003225),(687,7859114700806403817619),(689,8302034752697594519705),(693,8302030241949530955840),(698,609138438975003871660595593416),(704,9076811516241478590662),(705,604185167070210948325499510932),(708,8302021240249243664543),(718,702645110458195989),(723,1071984270166769830),(750,1148524020133584948),(751,8892375604550803234868),(759,1062977070777794724),(762,1044958820420599941),(764,12886392857),(772,1148541614736023735),(789,13134568225872584286281),(790,8892393607403165769904),(791,1013428127551529120),(799,15033311328),(805,131957302001836),(806,13134604254669603110948),(807,130307430383788),(813,1148550411634647175),(820,1080995317645164718),(825,119860593524860),(834,999917878961954963),(835,972894631259168916),(840,1022615550695204518670360952854),(841,7895918115861831000198),(863,9408852905719489896601),(878,69521167687169556727668870),(879,1035942826683719814),(883,1148541614467752086),(890,1572991),(898,140203706269886),(899,1026930674525446213),(920,1842008532686258180),(927,9924825742699498405954),(928,8191322758109136871577),(937,3547417),(938,9076667379610174193814),(939,77077913371533560258347208),(942,3547421),(948,569520428339955512702639071392),(949,9408924967160811806892),(952,132506789355721),(958,3481959),(970,1966272),(973,1040449723704950919),(978,117661972496408),(979,16107962464),(984,72846340893926240267346056),(994,4888635184552265334518496598409240),(995,8892402627797969404101),(1003,102762421323924269040902169),(1005,117661972824128),(1007,1878069770868924493),(1008,3449189),(1009,3481957),(1019,9408852906269715611783),(1023,972865490711134341),(1025,1008886589873487968),(1029,7084373967159050666048),(1032,14363033724),(1035,123709622001788),(1036,1013431976446238880),(1037,8892344073304957108348),(1038,574473095154568256077478568134),(1055,548888),(1073,8892402627798036652237),(1098,1148541615004549255),(1113,15237506057473788264470),(1118,1491011),(1119,8265145769249180598430),(1163,10201563189),(1164,9371972920119111884869),(1200,12215058556),(1219,140200686117036),(1220,12214829081),(1221,3416421),(1228,140203706269907),(1230,9408839395470833500310),(1238,1612349146651205702),(1248,3416405),(1252,8892393620598513279152),(1256,240188780514431535002392174612),(1276,968384434159108228),(1278,1148524019664019609),(1281,1148522370866495638),(1291,140200551833772),(1292,3514709),(1298,3383655),(1301,9408852906269245431961),(1302,9371806280889343991966),(1326,7969961814378463568020),(1327,8412616123095850721344),(1329,1085498367650955437),(1331,140204578291884),(1334,8892402627797969141932),(1336,123158188236896),(1344,3481929),(1348,1130533811484336284),(1349,1148550411634647238),(1352,1022440824767094985),(1354,1855527031841275972),(1358,1085498367650930864),(1364,10330847735215691055112),(1365,9408924968811891458255),(1368,596759340850327303037004316812),(1369,963857191877664901),(1372,9076770979995400183955),(1376,9408965501208202059959),(1377,74357239909522245437104278),(1380,106115557081245),(1385,1013416030843027613),(1388,15237474527328594370598),(1393,8892344072205848141984),(1400,17046896664),(1407,1148524020133937302),(1409,1148524020133937318),(1418,1736821),(1420,13422813256),(1421,14228119636),(1422,1013416031782568089),(1436,2080881),(1440,13208364209365737611302),(1457,1572961),(1460,1008928926910218396),(1463,869298094457880751),(1464,968374535333118076),(1465,108312969494662),(1468,9408924972660920287408),(1469,13134604257418516668484),(1472,12101501001654058819601),(1476,1572977),(1477,132504104681649),(1478,1148555360108077246),(1479,604182447060917304153515196564),(1485,9408947495606255362220),(1489,9408924972109419585729),(1492,1148544911525994671),(1500,972865490711109768),(1511,77078245480486929828659406),(1515,9408924972660719100111),(1539,9408924972659309617328),(1555,33249260510085932839911446),(1557,12544222866020157857817),(1559,1148550411030347951),(1563,8892344075504718635209),(1566,9408852908468806017232),(1569,1148555360108077278),(1572,1148550411231813822),(1602,9408852908469007302810),(1604,8302034751047790502041),(1609,1049465172316979241),(1610,4990042282019735149658621567631494),(1614,72846340934460285912645768),(1629,591805464962424588981524570308),(1630,13208364209366677250121),(1632,9408924972660920205478),(1634,1148550411634647206),(1635,981897982155882520),(1638,1148555358832697527),(1640,9408852905718818726041),(1644,77077913376038260336623788),(1649,2081008),(1650,8892344075504718618825),(1670,1966177),(1685,1035941177416278183),(1698,869283245211238424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17403cc11d0145 0x1640148063001e 0x1fc201895d00ca 0x1fc31f89590262) (w 0x166369833e8053 0xa64ad802914e1 0x61a02ec509001d 0x109a032c30d006a)) (q (w 0x18b203fc42d0a0a 0xee41bf408f88fe 0x24e405480dd0aba 0x4cc49786dd12a2) (w 0x200c0318125015a 0x9e44338325024e 0x3c45c582671592 0x4ac57f86ad05aa))) (q (q (w 0x6c0f788e300f2 0x28e368809512a6 0xcb40ac40a985fe 0x2a41a7821501e6) (w 0x123405188490da2 0x28e4ad80a31092 0xb3c2ee81d10611 0x72447140a986de)) (q (w 0x25436880a30136 0x25436981c88137 0x2560148849091a 0x3ca051c0290965) (w 0x43e1a7821502b2 0x2540148849064e 0x251405188e30da6 0xcb407e87a70136)))) (q (q (q (w 0x26c4a280291092 0xa60a687a701fa 0x2674342811f00d5 0x3744e840958992) (w 0x4c409481248137 0x19c03f40a3865e 0x101c155407f815a 0x165c26387410256)) (q (w 0x476096898681bb 0x47e06b85dd1311 0x8d2093c1c911dd 0xaac19780350c8e) (w 0xc4fc800b0b2e 0x26338866f0012 0xd6192832d01ad 0x35a094c36f037d))) (q (q (w 0x4a447783190642 0x2fa06bc4cd1022 0x35a0a3c32d064a 0xa45b18717006a) (w 0x35e18c88ee806b 0xdc133812d0249 0xca40c4414d82b6 0xc64477836f02f2)) (q (w 0x1c5c5b18131023e 0x215428e8042823f 0x250409488ef0642 0x61c13c820e8087) (w 0xdbc0e481790652 0x17c18c88ef0da6 0x17dc09880030086 0x1c5c5b1811f0266))))) (q (q (q (q (w 0x9f401c818c8007 0x59c66c867d1982 0x25b432c865b026a 0x2d8c38b81310006) (w 0x23bc19285dc8007 0xc38b8b63063e 0x19ca001c029006a 0xd632c8ba3009a)) (q (w 0xa45b18717028d 0x301c29a85408073 0x2de40268a9d0ce6 0x20440988659026a) (w 0x197c2a086808087 0xc9c26f8398823f 0x18ac3f28a191856 0x19244b18707130e))) (q (q (w 0x24d4098863b0c8a 0x51e096817c8253 0x7241cc8231130e 0xc9c0adc131042a) (w 0x47c3398a9d0cc2 0x1b44098853501be 0x50426680431022 0x23bc5b88754823f)) (q (w 0x1a0c232832100fe 0x4c40e084a1065e 0xc5c477407f8da2 0x20442cb86e1199a) (w 0x198403f4161899a 0x20440b08673153a 0x1fe0988c07099a 0x19840268a9d0ce5)))) (q (q (q (w 0x47c603807f02b6 0x10c40886d10262 0xbc203fc141099a 0x1ab408fc34f025a) (w 0x166c37f832f0232 0x49a0b0c6d10cbe 0x270461584df0642 0x133440886d10f22)) (q (w 0xc8410a812682cf 0x20b4252867f0cc2 0x19cc09481671702 0x25b4368813102c2) (w 0x133440880df126a 0x2b43838535064e 0x1334021807f0266 0x5640f140438282))) (q (q (w 0x474177407f8cc2 0x141c02e40df8732 0x24c5c78177027e 0x33419780f10b2e) (w 0xd2415e834f09a6 0x17c36884c101be 0x250419384b500d2 0x4c400187170086)) (q (w 0x10e0148b630072 0x2672029c47b00a5 0x35a02ec51d070e 0x1c5c06b40cd86de) (w 0x19fa08ecb6306de 0x49e324828508c2 0x10c05f811d0731 0x1c5c5b180390262)))))) (q (q (q (q (q (w 0x1e406b411d8052 0x2d8c094c063001e 0x2b6454a413f8e2e 0xac2bb83e50766) (w 0x3c248811301ea 0xdbc03c83a70dba 0x4fc0c382110462 0x4d4056896d126a)) (q (w 0x155402989fd1112 0xae5b187170262 0x9fc015813f0249 0x3a0b0cb630262) (w 0x55c03181510abe 0x54c0b74063824a 0x61c07a823109da 0x21c011846b0106))) (q (q (w 0x18c09a802b027e 0xe7c19d833903b2 0x14c0b0898704ce 0x8e5b181310aaa) (w 0xae0ba805901ad 0x54c0a588bf09d9 0x4440b78b730cbe 0x1e406c86dd0ed6)) (q (w 0x622031c13113fa 0xe7c031813f0462 0x299c5c682670056 0x261c098855500a6) (w 0x2fc42a802304f2 0x47400180390086 0x18e014871716c6 0x5143d88b690145)))) (q (q (q (w 0x14a4036820f0746 0xac5c68063004a 0x9e44c3826714ce 0x14c001811d0046) (w 0xe409888550aaa 0x2d8c38b8043017e 0x26406b40238052 0xe641cf833903b2)) (q (w 0x14c4fe898704ce 0xae36881310aaa 0x62433980dd0461 0x1b460380350382) (w 0x26a01ac131015a 0x4ac38385170ae6 0x49424882310266 0xe7c13c81d9030e))) (q (q (w 0x22240db80cd0732 0x14c01a887313fa 0xd609481310aaa 0x97c339859b0291) (w 0x4d406c8a9d009a 0x1b4401580350cb2 0x14c01189411022 0x10c05f88550aaa)) (q (w 0x2d8c00180390262 0x1da001c0290e2e 0x3f2011c13502ca 0xc8447640038006) (w 0xa40018d0c8057 0x1a02014c0110007 0x169c2e7867d054e 0x59432e8023026e))))) (q (q (q (q (w 0x128c1984035826a 0x10e041846e8073 0x19ec33f8c93031d 0x30f4555881a80a7) (w 0x1a0a031c52101f6 0x1de09986470246 0x1e5438c80630029 0xe2031c1af0006)) (q (w 0x148407d8c3d1556 0x17e403b84bc8073 0x6bc3ca80030022 0xc0d7858d010f) (w 0x1a7409c82e28133 0xbe420c800f02da 0xb3c3688861083a 0x1cfc03d409b84b6))) (q (q (w 0x5fc0c0816b0026 0x19345bd86eb01a6 0x2a043f18475076e 0x1ea43d7875d144a) (w 0x7843eb809d0f66 0x6c4360817b0aba 0x39c177407b8ba2 0x26e430841d0136)) (q (w 0x21f412d812d00f6 0x442fc84e5097a 0xc0d7858d0f2a 0x20f4484890311e6) (w 0x172404c8a5f11fe 0xc9c00181af0b1a 0xbd203dc8f7107a 0x177c0c586b107ae)))) (q (q (q (w 0x35204cc3f90406 0x26b437483e907c6 0x262c3ef8a2516f6 0x10543c8878f1382) (w 0x99c04c8a5f11fe 0x194433086750682 0x131c026804f190a 0x128c2568331104e)) (q (w 0xc9c03d848f0936 0x24043608039107a 0x23e448188f71212 0xc2c6879500c6) (w 0x29201cc1af0da2 0x54026c7190646 0x34ac1a640638e32 0xc6446b8cd10256))) (q (q (w 0xc0d785210b1a 0x26624d829a80f7 0x276099803d0bdd 0x5fc009816b04dd) (w 0x19345bd86eb0302 0x289454087e308ea 0x1ecc3d487af0eba 0x4e2e886c109b2)) (q (w 0xd941c282d108d9 0x32c0cf80890e06 0x27452f88ff0026 0x23cc368858d0022) (w 0x21f448488f71206 0x3252044c5211456 0x28e368858d0fee 0x206423481b10111))))))) (q (q (q (q (q (q (w 0x1ec22584a308c6 0x2640ce856b0662 0x1e5429080fb0236 0x153c0d780030b1a) (w 0x18c48088f90072 0x4c3f183b680f7 0x34c3eb81b30f5e 0x96c04d40138ba2)) (q (w 0x297c00988fe8113 0x26647b890311e6 0x144425183d70315 0x22404c80870266) (w 0x139425e887d025a 0x16343ca80110bf2 0x23e44848003035e 0x240403d883d064e))) (q (q (w 0xe601c854f00c6 0xf242b880dd00c1 0xfdc4fc8c9d16e6 0x147c056819500da) (w 0x440e980f9094e 0x30dc071851f0172 0x6bc2c687950072 0x1ee03e80618006)) (q (w 0x16343ca84a7010d 0x21e41e8003035e 0x1f1c26c865101a1 0x3c0338c9d0766) (w 0xfdc43080d3012a 0x2f5c40e856b07be 0x153c253851f015a 0x6bc2c68795186e)))) (q (q (q (w 0x4447f88f90006 0x240441e8003010e 0xe601c806100f6 0xe440887190fb5) (w 0xf540ff808e8073 0x11541c2835d052a 0xb3402e814b00c3 0x1bfc37181a50982)) (q (w 0x11a02ec6d10912 0x23c29b85831512 0x21540c983270d02 0x46c3fb805d03c2) (w 0x1b9c62481a508fe 0x1e545558569016e 0x122437f86e30d5a 0x146426080a30b02))) (q (q (w 0x16343688039003e 0x3a023c1af0006 0x3e4166814b00c2 0x69455584c10fee) (w 0x146405b86e71892 0x160424486ff0dc6 0x6a202ec58d0da2 0x1a0404785371512)) (q (w 0x78441e8193064e 0x1b8c023871900ba 0x2aac37f81a50ad2 0x2dc23f84891892) (w 0x16043fb80a30236 0x130428c801f0dce 0x1e54001858d0da2 0x68a023c039035e))))) (q (q (q (q (w 0x12f446b405d8d2e 0x13bc0c1831904ba 0x1b84055854d0b8e 0x2aac2e184a30662) (w 0x1860d787950006 0x60c00283cf09d9 0x1a5c364834102e6 0xfb4370854d00c2)) (q (w 0x73425183310156 0x2aac2e385c303a6 0xc29381af0f2a 0x12f41928076800b) (w 0xbba030c31911ae 0x44099803d03b6 0x6bc3ca806101ee 0xa32030c0390006))) (q (q (w 0x289423e87e10af6 0x18ec376880f102a 0x1bfc02986ad0db6 0xc6446b86d306f2) (w 0x1ae40a0883f068e 0x240447f85d111ee 0x15c167846c80f7 0x18403d843d01ee)) (q (w 0x28ac4cc805d10fa 0x126c624865f10c2 0x1d42b3856908e2 0x2e243ca80050a9e) (w 0xc29386f5035e 0x11c08989090072 0x8403b4005809a 0x11bc07b86af0106)))) (q (q (q (w 0xf741e8864509d6 0x128c0c280970d92 0x86293811703a6 0x280c18382d70385) (w 0x97432480530dfa 0x4446b880b02de 0x8425181850632 0x16442c380750662)) (q (w 0x1e5401c81af000a 0x1c0202bc04d0006 0x454613865108da 0x235c35286ab0d66) (w 0x1bc1f8840901ee 0x8447f85d100ae 0x1d4198811703a6 0x16542c8858710fa))) (q (q (w 0x24041f280050ae6 0xc293804d11ee 0x44c01c81af0f2a 0x8603e8005808e) (w 0x3ac00781c300c9 0x116c091812d01fe 0xc9c1f882cf0022 0xe43ca8003097a)) (q (w 0x20f42fc86d305f6 0x1360d780050042 0x15e1ee86450139 0xde450b864900a5) (w 0x23fc65e84570ca2 0xc9c167801100ae 0x7e425187bb0efa 0x16442c3887d0662)))))) (q (q (q (q (q (w 0x1b4c02685730b2a 0x240441e83e50bf2 0xc002802111ee 0x44c01c81af0f2a) (w 0x1dc45eb4005808e 0x6bc0318ce500ea 0x1e540028039004a 0x30401d40218006)) (q (w 0xf143b880250a4a 0x842c885870662 0xe4023800500c6 0x160d787950006) (w 0x18441fd88630ce5 0x181412f8a668043 0x196409a8035031e 0x4437186a90d9e))) (q (q (w 0x1964010870712c6 0x1af4408858d1886 0x11dc38c89351282 0x1e540d780050006) (w 0x11fc14c8080806b 0x2a2c6628021080a 0x310c23b86110cb6 0x52010c6590e0a)) (q (w 0x128c2e180158a4e 0xd423b86730ace 0x1e540d780050e32 0x53c5eb40398006) (w 0x1438c80210072 0x860018795035e 0x1a6c357801509d5 0x1b3c32c85750f8e)))) (q (q (q (w 0xd42b3858d0eae 0x842c886730946 0x6bc00284770e32 0x140a787950006) (w 0x1a200ac7950006 0xb0454882270626 0x23bc40886730a4a 0x1bfc088858d0b22)) (q (w 0x185c1a88a630526 0x11dc38c8015094e 0x1b3c3ca86590006 0x2f200ac1af000a) (w 0x1f6c5c485ab0022 0x6bc0028003002a 0x2de453182928043 0x441c740358cb2))) (q (q (w 0x140d78b890006 0x149c0354039802a 0x1a6c357811109d6 0x298c3e38575006a) (w 0x1d5c3678659026a 0x128c2c6802100ea 0x5401c85910662 0xc0d7800508ee)) (q (w 0x8600180110f2a 0x10b430381910275 0x14943e38a91044e 0x16443ed815d0662) (w 0x1bfc08882950b1a 0xd445318035171a 0x5401084a70c2e 0x1423b86590d9e))))) (q (q (q (q (w 0x160018795035e 0x61c0ef801900e1 0xaf414e839f0206 0xbc40498705025e) (w 0x7401e898714ce 0x338c00280030176 0x8da00ac6ad0d32 0x36a00cc0c901d2)) (q (w 0x7608988110002 0x2f3c00280190029 0xc00e858d0da2 0xf6c021401599c6) (w 0xaf42de85c103be 0xe641cf817d0bea 0x96c097829d0c96 0x261a010c6f70cd2))) (q (q (w 0x2ec0108705023e 0x32411b80050032 0x1aac05186ad0d32 0x742c686d1179e) (w 0x54312800319c6 0x2c0c10b8704802b 0x1ab4002801506de 0x742c686d1179e)) (q (w 0x560148ce30006 0x6638a831d11d9 0xc671809f12c1 0x6400a8005003a) (w 0xc6718015013e 0x10ca010c005003a 0x85401ac9170e2a 0x333453381210732)))) (q (q (q (w 0x124c2c6802106de 0xc6718015013e 0xc0088005003a 0x12c401380ec802b) (w 0x3a41bb8143046e 0x163404f85210d7e 0x9e0ef82248043 0x7400a802112c1)) (q (w 0xe6001800519c6 0x7400a80210639 0x23b4001800519c6 0xe6201cc0390e2a) (w 0x199413382150242 0xee38187050dc6 0xe466686ad0355 0x338c00e858d000a))) (q (q (w 0x5601480150006 0xa606b8715085d 0x14dc24980450dfd 0x160405187f70912) (w 0x163436884c10a32 0x17c38a802a8073 0xa400d85390072 0x5467180050006)) (q (w 0x1c1424480a28057 0x163426085190b02 0x57c03c81b8807b 0x10e1b7852703ba) (w 0x177426881cf0d25 0xfc40878055061e 0xc0218539064e 0x14671836f0da6)))))))) (q (q (q (q (q (q (q (w 0x6e40c282368087 0x149c0ee8079067a 0x10a022c60906de 0x1b4c1b7803d0022) (w 0x338c00280030056 0x8401a402b802a 0xc0028ce30056 0x261c1a781a68043)) (q (w 0x1fdc010803b0a6e 0x163426085190b02 0x1b3c00a80050006 0xe82010cce30056) (w 0x6402f403b83ba 0x1401080290036 0xd200cc0030022 0x338c00a8019008a))) (q (q (w 0x3a010c003000a 0x2ea410a84cb060a 0x841f885dd059e 0x338c00a802b0032) (w 0x2c0584015800a 0x3ec00cc007001a 0xc00280bb013e 0x8407480ba8043)) (q (w 0x242010c003000a 0xe62010c0210632 0x1c2014cc2f042a 0x8c40c3802b8876) (w 0x9c56982ef0206 0x261c1b9812d069e 0x54098801b0006 0x4c40148021000a)))) (q (q (q (w 0x16340028021002a 0xa600180110006 0x44c048800109ad 0x14010801b0052) (w 0x1cc27180388043 0x197c04f839300b6 0x1da44c383750dbe 0x4643fb80a30566)) (q (w 0x14643738581007a 0xc2c686d10982 0xa60108015000a 0xd6c050810b0031) (w 0xec58e8117066e 0x149c00d81dd0aaa 0x75c1ce40398262 0x8401c80ba8087))) (q (q (w 0x1160018005002a 0x11943a98aa909d9 0x684046867f0f7e 0x161c2d985b90b6e) (w 0x13c3308c2f0ae6 0x237441283e1042a 0x73c0d88c491076 0x1aac078404783be)) (q (w 0x19fc23284eb0d4a 0x161c2dc85b7198e 0x6ec10a8661185e 0x11c1908c4907e2) (w 0xe40988399073e 0x44c00180150042 0x11e0028029008a 0xf9402786910211))))) (q (q (q (q (w 0x2374473882507c2 0x5340be404d9076 0x225455886fe80a7 0x12c2084055810a) (w 0xd5421a8731077a 0x1fbc3c7857b0afe 0x174465e8691184e 0x20c4410884b07ca)) (q (w 0x213c42688431066 0x49c328810d0642 0x14c09980550896 0xb2c356802d009a) (w 0x6c406580ff001e 0x152406f80c705e2 0x4b42188ad3004e 0xda41ba8373069e))) (q (q (w 0x1141f88047130e 0x1400181310072 0x44c01088bd002a 0x79c00c40218052) (w 0x6629381dd022e 0x9e2b085870b91 0x8600180110041 0x340058007001d)) (q (w 0x2de454e849b000f 0x196423b81350262 0x84006c0110017 0x860018005002a) (w 0xa625186490cfd 0x4c2016c5271911 0x7741cf8039864a 0xc002802106de)))) (q (q (q (w 0x15741bf4045802a 0x212c418859d05d2 0xecc1938845109a 0x245c2de821108de) (w 0x9fc32880a30612 0x1c1435586ad0c92 0x128c2c68ac10336 0x1c0da86d3008a)) (q (w 0x182400a836f1892 0x13d400280030042 0x1fc1cc839f0086 0xc010801506de) (w 0xe41928045000a 0x324a01cc015000a 0x198454e867f0c8a 0xd2408782151716))) (q (q (w 0x1cc2021c6d30152 0x5c21a84110092 0x1fac2bd857f0f1e 0xf945a084571166) (w 0x20c44108d451096 0xc9c41f884f109a 0xecc00bc13d016a 0x41c01f8211008b)) (q (w 0x9fc5018b0308de 0x2e6c35686510c92 0xbc2d58ccd0e0a 0x128c053844b0cda) (w 0x44c3048c49000e 0x77c369836f06c6 0x13b201fc003000a 0x133c1088179008a)))))) (q (q (q (q (q (w 0x41c55982d500b2 0x44c2d5816f06b6 0x140ef86d306de 0x40434340458006) (w 0x5e400b404785ae 0x280c58181070422 0x11bc1d983d3008e 0x16ac022864904fe)) (q (w 0x29c225866d005e 0x1b4c1b181130946 0x6d401f85b703be 0x312400385670032) (w 0xc002860906de 0x1c040148a66802f 0xe641cf80170ca2 0x10c01c803d00fe))) (q (q (w 0x182462480070946 0x841b786d3002a 0x10c1928003000a 0x182462480070946) (w 0x14010836f002a 0x4409840178006 0x540018005002e 0x540028003001a)) (q (w 0x148417e8816801b 0x2c6c4a140178006 0x3458c89368033 0xe242b1835a8043) (w 0x20640628337000e 0x77400b803b15c6 0x4c400681550006 0x2bc2014c005002a)))) (q (q (q (w 0x15840034039864e 0xb408b85c70936 0x30a01ec52703ba 0x10e006803f8632) (w 0x11600d832115e1 0x3400280c30086 0x101c55c81048087 0x9d45718a5d0ffe)) (q (w 0x1b640ee80170256 0x541b1800d02aa 0xe402180050006 0x57c0b14039801a) (w 0x11e29381dd01ca 0xc42a80498022 0xc9c01c8043000a 0xc02488568097))) (q (q (w 0x1c2c01c8043000a 0xe6193800d0096 0xf7c69580e1011d 0x12636c80ef1586) (w 0xc045b8843b030d 0x4b41bd869d0092 0x258c38380330ba2 0x43c045839916de)) (q (w 0x2c5400c832d0262 0x13c02f86d912da 0x10c16281df105a 0x2bc40108003002a) (w 0x3400280390036 0x106409680328093 0x44098810f0732 0x17c36c804907e2))))) (q (q (q (q (w 0xe402180150006 0x24640094033800a 0xcb4087808b12ca 0x55400c86d90aba) (w 0x249c010801b15e2 0xd8c43a896f12ee 0x5402181c71116 0x1c2c00280390006)) (q (w 0x61a009c00d0066 0xcb400781590652 0xe5410a80ff01d6 0xc417882f50722) (w 0xb1400984cd07e2 0xb3c57880330e16 0x1402180390036 0xa2009c00d002a))) (q (q (w 0x1c2c284c70082 0xec58e81db0946 0x1400181350262 0x340aa8013002a) (w 0x55400ccae3064a 0x140ee8015102e 0x860068af10006 0x140068047007d)) (q (w 0x164c00340298006 0x4401440338b12 0xc0068af10042 0x55400b80188043) (w 0x3457881dd002a 0x2c7200bc003000a 0xec023817d145a 0x45c01981350262)))) (q (q (q (w 0x440ee8527007a 0x1c2c00b84cd0062 0x140018af10042 0xc9c009800d002a) (w 0x8c2ea8a6c802f 0x10c41d082150cba 0xaa00cc131026a 0xb3c08781f30f36)) (q (w 0x640ef832111de 0x2bc4001805f0daa 0x4c4009800d0036 0x6600b8005002a) (w 0x1b5c0b8814701e5 0x64385832111e2 0x4c00a81350262 0x1400b801b15e2))) (q (q (w 0x360018011001a 0x2b429582af0329 0x211425383bb04ae 0x44c0008005003a) (w 0x6001800d01c6 0x4e2e385610165 0x2ee40588895005a 0x1494002806d02be)) (q (w 0x560068003019e 0x2b409880270f89 0x33c00a8539094e 0xc37780050002) (w 0x60018011001a 0x19b401783170121 0x42068005003a 0x6006800301c6))))))) (q (q (q (q (q (w 0x4e29280130b95 0x4c2c88587000d 0x340018001019e 0x173423480068003) (w 0x5628f862f06fa 0x4c1be848b000d 0x540aa8525019e 0x2b409886811392)) (q (w 0xc67184a7000a 0xc540614013801a 0x10340018b39005e 0x40098005001a) (w 0xfd435685308003 0xdbc0f88ac10e0a 0xadc4c486d10b1a 0x14e438a86d10027))) (q (q (w 0x10341c58051003a 0x40ee81d7001a 0x5f200ac003000a 0xb9c13e80090462) (w 0x272412b858d065e 0x4c43408661180e 0x1e92004c0ad094e 0xbc11f8009062e)) (q (w 0x3420680150cda 0xc002800103ba 0x40ee80348013 0x339200ac003000a) (w 0xf1400385610b0e 0x4c460386811976 0x542538257015a 0xc004801f0a4a)))) (q (q (q (w 0xc008800d000a 0x77418b8af0800f 0x2ce401780c30002 0x14006840d0006) (w 0x75c0094001800e 0x14e438a86d101c6 0xe2c0018051003a 0x400d800d081a)) (q (w 0x40c0ad4007800a 0x2b4c1cc80df0df2 0x2c3408661042a 0x1c25380ad0262) (w 0x400d800d0006 0x1e0018011000a 0xbc06180010089 0x1c006840d1672))) (q (q (w 0x56a003c0050006 0x974096854900a6 0x32ec1e2864f015e 0x94292800b0cc2) (w 0x4c44e484a70d02 0x17c38a8051015a 0x40018007003e 0x141c5800d081a)) (q (w 0x3c10a84ca8013 0x49401b829d00ce 0x1a04004803102fa 0x14425380ad0262) (w 0xe2c02f87150e16 0x1334000840d000a 0xc0068007003e 0x30022))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h81 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1811,Z2626⟩,⟨⟨Z291,Z3972,Z291,Z291⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R Z2910 u128 128)⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,Z1384,(R (R Z2195 u44 44) u59 59),(R Z3259 u128 128)⟩,⟨Z697,Z1598,Z2401,Z3594⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,Z1862,Z2689⟩,⟨⟨Z371,Z4017,Z371,Z371⟩,(R u85 Z1170 85),Z2049,(R u121 Z2935 121)⟩,⟨⟨Z543,Z4096,Z543,Z543⟩,(R u60 (R u28 Z1404 28) 60),Z2256,(R u64 Z3288 64)⟩,⟨Z751,(R (R Z1658 u92 92) u128 128),Z2430,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,(R u101 Z1895 101),Z2776⟩,⟨⟨(R u65 Z440 65),Z4038,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1225,(R u121 Z2093 121),(R u57 Z2952 57)⟩,⟨⟨Z565,(R Z4122 u126 126),Z565,Z565⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3375⟩,⟨Z803,Z1732,Z2479,Z3733⟩⟩,⟨⟨⟨Z180,Z3946,Z180,Z180⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z2841⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,Z1313,Z2157,(R u121 Z3143 121)⟩,⟨⟨(R Z615 u92 92),Z4144,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1572,Z2356,Z3463⟩,⟨Z824,Z1770,(R Z2567 u52 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),Z1815,Z2643⟩,⟨⟨(R Z298 u69 69),(R Z3979 u126 126),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z516,(R Z4077 u126 126),Z516,Z516⟩,(R Z1389 u92 92),Z2214,Z3263⟩,⟨Z710,Z1605,Z2412,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,Z981,Z1868,(R Z2697 u124 124)⟩,⟨⟨Z379,Z4023,Z379,Z379⟩,Z1213,Z2055,(R u121 Z2939 121)⟩,⟨⟨Z547,Z4102,Z547,Z547⟩,(R u60 (R u28 Z1412 28) 60),Z2264,Z3321⟩,⟨Z769,(R u37 (R u1 Z1678 1) 37),Z2434,Z3707⟩⟩,⟨⟨⟨Z148,Z3931,Z148,Z148⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,Z1229,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨(R Z587 u44 44),Z4128,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1527,(R u101 Z2316 101),Z3410⟩,⟨Z808,Z1751,(R Z2485 u128 128),Z3749⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z1076,(R u101 Z1939 101),Z2855⟩,⟨⟨Z492,Z4059,Z492,Z492⟩,Z1332,Z2163,(R u64 Z3172 64)⟩,⟨⟨Z621,Z4149,Z621,Z621⟩,Z1583,Z2368,Z3495⟩,⟨(R u21 (R u1 Z847 1) 21),Z1775,Z2586,Z3784⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,Z936,(R (R Z1842 u44 44) u52 52),Z2674⟩,⟨⟨(R Z326 u5 5),Z3985,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1154,Z2029,(R u57 Z2927 57)⟩,⟨⟨Z528,Z4084,Z528,Z528⟩,Z1393,Z2219,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z723,Z1635,Z2416,Z3653⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z988 u81 81),(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z403,Z4029,Z403,Z403⟩,Z1217,Z2060,(R u121 Z2943 121)⟩,⟨⟨Z554,Z4109,Z554,Z554⟩,(R u21 Z1461 21),(R Z2273 u124 124),Z3327⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2462,Z3713⟩⟩,⟨⟨⟨Z160,Z3935,Z160,Z160⟩,(R Z1040 u92 92),(R u37 Z1910 37),Z2806⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,(R u121 Z1268 121),(R Z2138 u44 44),(R u121 Z3037 121)⟩,⟨⟨Z596,Z4133,Z596,Z596⟩,Z1538,Z2335,Z3436⟩,⟨Z815,Z1755,(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨Z189,Z3957,Z189,Z189⟩,(R u21 Z1086 21),Z1958,Z2888⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,(R Z1336 u92 92),Z2167,(R u64 Z3219 64)⟩,⟨⟨Z660,Z4155,Z660,Z660⟩,Z1587,(R Z2380 u126 126),Z3521⟩,⟨Z903,Z1797,Z2591,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,Z1848,Z2680⟩,⟨⟨(R Z350 u69 69),Z4006,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),Z2043,(R u121 Z2931 121)⟩,⟨⟨Z533,Z4090,Z533,Z533⟩,(R u60 (R u28 Z1398 28) 60),Z2250,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z737,(R (R Z1654 u92 92) u128 128),Z2424,Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1018,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1221,(R u57 Z2070 57),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,(R u85 Z1478 85),(R u37 Z2285 37),Z3339⟩,⟨Z782,Z1726,Z2470,Z3719⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1915 37),Z2837⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,Z1288,(R Z2143 u44 44),(R u121 Z3041 121)⟩,⟨⟨Z604,Z4137,Z604,Z604⟩,(R Z1550 u126 126),Z2346,Z3451⟩,⟨Z820,Z1761,Z2548,Z3763⟩⟩,⟨⟨⟨Z262,Z3964,Z262,Z262⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z2901⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,(R Z1340 u92 92),Z2188,Z3255⟩,⟨⟨(R Z670 u69 69),Z4161,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1592,Z2394,Z3560⟩,⟨Z922,Z1801,(R (R Z2615 u52 52) u59 59),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,Z1812,Z2627⟩,⟨⟨(R Z294 u69 69),Z3973,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R Z2911 u128 128)⟩,⟨⟨Z507,Z4073,Z507,Z507⟩,Z1385,(R Z2196 u59 59),(R Z3260 u128 128)⟩,⟨Z698,Z1599,Z2406,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,Z972,Z1865,Z2692⟩,⟨⟨Z372,Z4018,Z372,Z372⟩,(R u85 Z1171 85),Z2051,(R u121 Z2936 121)⟩,⟨⟨Z544,(R Z4099 u126 126),Z544,Z544⟩,(R u60 (R u28 Z1407 28) 60),Z2258,Z3317⟩,⟨Z754,(R u37 (R u1 Z1666 1) 37),Z2431,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R u101 Z1896 101),Z2777⟩,⟨⟨(R u65 Z441 65),Z4039,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1226,(R u121 Z2096 121),(R u57 Z2953 57)⟩,⟨⟨(R u28 Z568 28),Z4123,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1496,(R u101 Z2310 101),Z3385⟩,⟨Z804,Z1735,(R Z2482 u128 128),Z3737⟩⟩,⟨⟨⟨Z181,Z3948,Z181,Z181⟩,(R u85 Z1068 85),(R u101 Z1936 101),Z2842⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,Z1319,Z2158,(R u121 Z3144 121)⟩,⟨⟨(R Z616 u92 92),(R Z4146 u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1575,Z2359,Z3467⟩,⟨Z825,Z1771,Z2579,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z932 u81 81),Z1817,Z2644⟩,⟨⟨Z300,Z3980,Z300,Z300⟩,(R u21 Z1140 21),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨Z519,Z4078,Z519,Z519⟩,(R Z1390 u92 92),Z2215,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z716,Z1606,Z2413,Z3641⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,Z982,Z1869,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z396,Z4024,Z396,Z396⟩,Z1214,Z2056,(R u121 Z2940 121)⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,(R u60 (R u28 Z1413 28) 60),Z2267,Z3322⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z2435,Z3708⟩⟩,⟨⟨⟨Z154,Z3932,Z154,Z154⟩,(R Z1037 u92 92),Z1905,(R Z2801 u126 126)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,Z1235,Z2112,(R u121 Z2981 121)⟩,⟨⟨Z592,Z4129,Z592,Z592⟩,Z1529,(R u101 Z2317 101),Z3424⟩,⟨Z809,Z1752,(R Z2486 u128 128),Z3752⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R u21 Z1078 21),(R u101 Z1940 101),Z2858⟩,⟨⟨Z495,Z4060,Z495,Z495⟩,Z1333,Z2164,(R u64 Z3173 64)⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,Z1584,Z2370,Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2588,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,(R (R Z1843 u44 44) u52 52),Z2676⟩,⟨⟨Z336,Z3987,Z336,Z336⟩,(R u85 Z1156 85),Z2030,(R u57 Z2928 57)⟩,⟨⟨Z530,Z4085,Z530,Z530⟩,(R u28 Z1395 28),Z2220,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z724,Z1640,Z2417,Z3654⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3919,(R u1 Z103 1),(R u1 Z103 1)⟩,Z989,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1218,Z2061,(R u121 Z2944 121)⟩,⟨⟨Z555,Z4110,Z555,Z555⟩,(R u21 Z1464 21),(R Z2274 u124 124),Z3328⟩,⟨Z778,Z1712,Z2465,Z3715⟩⟩,⟨⟨⟨Z162,Z3936,Z162,Z162⟩,(R Z1041 u92 92),(R u37 Z1911 37),Z2813⟩,⟨⟨Z472,(R Z4048 u126 126),Z472,Z472⟩,(R u121 Z1271 121),(R Z2140 u44 44),(R u121 Z3038 121)⟩,⟨⟨Z598,Z4134,Z598,Z598⟩,Z1540,Z2336,Z3439⟩,⟨Z816,Z1756,Z2511,Z3758⟩⟩,⟨⟨⟨Z190,(R Z3959 u126 126),Z190,Z190⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2889⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,(R Z1337 u92 92),Z2168,(R u64 Z3220 64)⟩,⟨⟨(R Z665 u69 69),(R Z4158 u126 126),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1588,Z2382,Z3524⟩,⟨Z904,Z1798,Z2592,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z968,Z1854,Z2683⟩,⟨⟨(R Z352 u69 69),Z4009,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),Z2045,(R u121 Z2932 121)⟩,⟨⟨Z539,Z4092,Z539,Z539⟩,(R u60 (R u28 Z1401 28) 60),Z2251,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z746,(R (R Z1655 u92 92) u128 128),Z2425,Z3663⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1019,(R u101 Z1891 101),Z2753⟩,⟨⟨Z429,Z4035,Z429,Z429⟩,Z1222,(R u57 Z2074 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z559,Z4117,Z559,Z559⟩,(R u85 Z1481 85),(R u37 Z2290 37),Z3341⟩,⟨Z784,Z1727,Z2472,Z3721⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z2838⟩,⟨⟨Z477,Z4052,Z477,Z477⟩,(R u28 Z1290 28),Z2147,Z3105⟩,⟨⟨Z609,(R Z4139 u126 126),Z609,Z609⟩,(R Z1551 u126 126),Z2347,Z3454⟩,⟨Z821,Z1762,(R Z2562 u52 52),Z3774⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3965,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R Z2906 u128 128)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,Z1341,(R (R Z2191 u44 44) u59 59),Z3256⟩,⟨⟨Z671,(R Z4163 u126 126),Z671,Z671⟩,Z1595,Z2395,Z3570⟩,⟨Z923,Z1808,(R (R Z2616 u52 52) u59 59),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1813,Z2641⟩,⟨⟨(R Z295 u69 69),Z3976,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,(R u101 Z1988 101),(R u57 Z2916 57)⟩,⟨⟨Z510,Z4074,Z510,Z510⟩,Z1387,Z2201,(R Z3261 u128 128)⟩,⟨Z700,Z1600,Z2409,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3902,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,Z1866,(R Z2694 u124 124)⟩,⟨⟨Z375,Z4019,Z375,Z375⟩,Z1180,Z2053,(R u121 Z2937 121)⟩,⟨⟨Z545,(R Z4100 u126 126),Z545,Z545⟩,(R u60 (R u28 Z1409 28) 60),Z2260,Z3318⟩,⟨Z756,(R u37 (R u1 Z1672 1) 37),Z2432,Z3689⟩⟩,⟨⟨⟨Z139,Z3929,Z139,Z139⟩,Z1031,(R u101 Z1898 101),Z2791⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1227,(R u121 Z2100 121),(R u57 Z2954 57)⟩,⟨⟨(R u28 Z577 28),Z4124,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1500,(R u101 Z2311 101),Z3399⟩,⟨Z806,Z1749,Z2483,Z3742⟩⟩,⟨⟨⟨Z182,Z3949,Z182,Z182⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2850⟩,⟨⟨Z489,Z4057,Z489,Z489⟩,Z1320,Z2160,(R u64 Z3160 64)⟩,⟨⟨(R Z617 u92 92),Z4147,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1580,Z2362,Z3475⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2580,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z933 u81 81),Z1818,Z2645⟩,⟨⟨Z305,Z3981,Z305,Z305⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨Z522,Z4080,Z522,Z522⟩,(R Z1391 u92 92),Z2217,(R u64 Z3267 64)⟩,⟨Z719,(R u64 (R u28 Z1613 28) 64),Z2414,Z3651⟩⟩,⟨⟨⟨Z88,(R Z3916 u126 126),Z88,Z88⟩,(R Z983 u81 81),Z1870,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,Z1215,Z2057,(R u121 Z2941 121)⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,(R u60 (R u28 Z1414 28) 60),(R Z2270 u124 124),Z3323⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),(R u64 Z2438 64),Z3710⟩⟩,⟨⟨⟨Z156,Z3933,Z156,Z156⟩,Z1038,(R u37 Z1906 37),(R Z2803 u126 126)⟩,⟨⟨Z463,Z4044,Z463,Z463⟩,Z1256,Z2117,(R u121 Z2982 121)⟩,⟨⟨Z593,(R Z4131 u126 126),Z593,Z593⟩,Z1532,Z2325,Z3432⟩,⟨Z810,Z1753,(R Z2487 u128 128),Z3754⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R u21 Z1079 21),(R u101 Z1941 101),Z2859⟩,⟨⟨Z496,Z4061,Z496,Z496⟩,Z1334,Z2165,Z3183⟩,⟨⟨(R Z643 u5 5),(R Z4152 u126 126),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1585,Z2373,Z3503⟩,⟨Z883,Z1788,Z2589,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,Z956,(R (R Z1844 u44 44) u52 52),Z2677⟩,⟨⟨Z345,Z3990,Z345,Z345⟩,(R u85 Z1157 85),Z2035,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u28 Z1396 28),Z2221,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z731,Z1646,Z2418,Z3656⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u28 Z991 28),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z406,(R Z4032 u126 126),Z406,Z406⟩,Z1219,Z2064,(R u121 Z2945 121)⟩,⟨⟨Z556,(R Z4112 u126 126),Z556,Z556⟩,Z1470,(R Z2275 u124 124),Z3330⟩,⟨Z779,Z1723,Z2466,Z3716⟩⟩,⟨⟨⟨Z172,(R Z3938 u126 126),Z172,Z172⟩,(R u21 Z1044 21),(R u37 Z1912 37),Z2829⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,(R u121 Z1274 121),(R Z2141 u44 44),(R u121 Z3039 121)⟩,⟨⟨Z600,Z4135,Z600,Z600⟩,Z1543,Z2341,Z3441⟩,⟨Z817,Z1758,(R u121 Z2516 121),Z3759⟩⟩,⟨⟨⟨Z258,Z3960,Z258,Z258⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2891⟩,⟨⟨Z500,Z4066,Z500,Z500⟩,(R Z1338 u92 92),Z2169,(R Z3237 u59 59)⟩,⟨⟨(R Z666 u69 69),(R Z4159 u126 126),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1589,Z2388,Z3543⟩,⟨Z920,Z1799,Z2593,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3889,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,Z1858,Z2685⟩,⟨⟨Z353,(R Z4013 u126 126),Z353,Z353⟩,(R u85 Z1168 85),Z2046,(R u121 Z2933 121)⟩,⟨⟨Z541,Z4094,Z541,Z541⟩,(R u28 Z1402 28),Z2253,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z747,(R Z1656 u128 128),Z2427,Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3925,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u101 Z1892 101),Z2765⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1223,(R u57 Z2076 57),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z560,Z4119,Z560,Z560⟩,(R u85 Z1482 85),Z2299,Z3352⟩,⟨Z788,Z1728,Z2474,Z3722⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1933 101),Z2839⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R u28 Z1291 28),Z2150,(R u57 Z3111 57)⟩,⟨⟨(R Z612 u92 92),Z4140,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1552 u126 126),Z2348,Z3458⟩,⟨Z822,Z1763,(R Z2563 u52 52),Z3775⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3966,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R Z2907 u128 128)⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,(R u28 Z1343 28),(R (R Z2193 u44 44) u59 59),Z3257⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,Z1596,Z2399,Z3577⟩,⟨Z924,Z1809,(R (R Z2618 u52 52) u59 59),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,Z1814,Z2642⟩,⟨⟨(R Z297 u69 69),Z3977,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1129,(R u101 Z1995 101),(R u57 Z2917 57)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R Z1388 u92 92),Z2203,(R Z3262 u128 128)⟩,⟨Z709,Z1603,Z2411,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3903,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1867,(R Z2695 u124 124)⟩,⟨⟨Z378,Z4021,Z378,Z378⟩,Z1204,Z2054,(R u121 Z2938 121)⟩,⟨⟨Z546,Z4101,Z546,Z546⟩,(R u60 (R u28 Z1410 28) 60),Z2262,Z3319⟩,⟨Z757,(R u37 (R u1 Z1677 1) 37),Z2433,Z3696⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z1034,(R u101 Z1901 101),Z2792⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1228,(R u121 Z2102 121),(R u57 Z2956 57)⟩,⟨⟨(R u28 Z579 28),Z4126,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1519,(R u101 Z2313 101),Z3408⟩,⟨Z807,Z1750,(R Z2484 u128 128),Z3746⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),Z2852⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,Z1331,Z2161,(R u64 Z3162 64)⟩,⟨⟨Z619,Z4148,Z619,Z619⟩,Z1582,Z2366,Z3491⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2583,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3873,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z934 u81 81),(R (R Z1839 u44 44) u52 52),Z2646⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,(R u21 Z1144 21),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z525,Z4082,Z525,Z525⟩,(R Z1392 u92 92),Z2218,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z720,(R u64 (R u28 Z1625 28) 64),Z2415,Z3652⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3917,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z985 u81 81),(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z402,Z4028,Z402,Z402⟩,Z1216,Z2059,(R u121 Z2942 121)⟩,⟨⟨Z551,Z4105,Z551,Z551⟩,(R u28 Z1415 28),(R Z2272 u124 124),Z3325⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3712⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R Z2804 u126 126)⟩,⟨⟨Z466,Z4045,Z466,Z466⟩,(R u121 Z1265 121),Z2135,(R u121 Z3036 121)⟩,⟨⟨Z595,Z4132,Z595,Z595⟩,Z1537,Z2329,Z3433⟩,⟨Z813,Z1754,Z2488,Z3755⟩⟩,⟨⟨⟨Z188,Z3956,Z188,Z188⟩,(R u21 Z1083 21),Z1957,Z2886⟩,⟨⟨Z497,(R Z4063 u126 126),Z497,Z497⟩,(R Z1335 u92 92),Z2166,Z3211⟩,⟨⟨Z645,Z4153,Z645,Z645⟩,Z1586,(R Z2379 u126 126),Z3505⟩,⟨Z899,Z1796,Z2590,Z3791⟩⟩⟩,⟨⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z957,Z1846,Z2679⟩,⟨⟨(R Z349 u69 69),Z3999,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),Z2042,(R u121 Z2930 121)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,(R u28 Z1397 28),Z2222,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z736,(R Z1653 u92 92),Z2420,Z3658⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u57 Z2067 57),Z2946⟩,⟨⟨Z557,Z4113,Z557,Z557⟩,(R u85 Z1475 85),(R u37 Z2278 37),Z3331⟩,⟨Z781,Z1724,Z2468,Z3718⟩⟩,⟨⟨⟨Z175,Z3939,Z175,Z175⟩,(R u21 Z1046 21),(R u37 Z1913 37),Z2830⟩,⟨⟨Z475,Z4050,Z475,Z475⟩,(R u121 Z1277 121),Z2142,(R u121 Z3040 121)⟩,⟨⟨Z602,Z4136,Z602,Z602⟩,(R Z1549 u126 126),Z2342,Z3445⟩,⟨Z819,Z1760,Z2541,Z3760⟩⟩,⟨⟨⟨Z261,Z3963,Z261,Z261⟩,(R u85 Z1106 85),(R u37 Z1969 37),Z2895⟩,⟨⟨Z501,Z4067,Z501,Z501⟩,Z1339,Z2170,Z3252⟩,⟨⟨(R Z668 u69 69),Z4160,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1591,Z2389,Z3547⟩,⟨Z921,Z1800,Z2594,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3891,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,Z1861,Z2686⟩,⟨⟨Z360,Z4015,Z360,Z360⟩,(R u85 Z1169 85),Z2048,(R u121 Z2934 121)⟩,⟨⟨Z542,Z4095,Z542,Z542⟩,(R u60 (R u28 Z1403 28) 60),Z2254,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z749,(R (R Z1657 u92 92) u128 128),Z2428,Z3666⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1022,(R u101 Z1894 101),Z2770⟩,⟨⟨(R u65 Z437 65),Z4037,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1224,(R u57 Z2080 57),(R u57 Z2951 57)⟩,⟨⟨Z564,Z4120,Z564,Z564⟩,(R u85 Z1487 85),(R u101 Z2304 101),Z3372⟩,⟨Z790,Z1729,Z2476,Z3724⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2840⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,(R u28 Z1302 28),Z2154,(R u57 Z3117 57)⟩,⟨⟨(R Z614 u92 92),Z4143,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1553,Z2353,Z3462⟩,⟨Z823,Z1765,(R Z2565 u52 52),Z3776⟩⟩,⟨⟨⟨Z285,Z3968,Z285,Z285⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R Z2909 u128 128)⟩,⟨⟨Z505,Z4071,Z505,Z505⟩,(R Z1367 u59 59),(R (R Z2194 u44 44) u59 59),(R Z3258 u128 128)⟩,⟨⟨Z694,(R Z4167 u126 126),Z694,Z694⟩,Z1597,Z2400,Z3585⟩,⟨Z925,Z1810,(R (R Z2619 u52 52) u59 59),Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
