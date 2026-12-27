import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2609900 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 92369580261406) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 7315628109) (lf 2023669)) (node (node (lf 96217938927759) (lf 13087719478) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622097) (lf 9003002018649834406084) (lf 139104127525053)) (node (lf 47832447049751) (lf 105565331554456) (lf 1826911) (lf 3260715)) (node (lf 8191210140077751713934) (lf 9371810785588751548590) (lf 1007723) (lf 3449251))) (node (node (node (lf 10000343173) (lf 12214255651) (lf 10000343173) (lf 10000343173)) (lf 11879653543) (lf 14966989007) (lf 1024117)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 53332287348761) (lf 9445881521099734106334)) (node (lf 10330573011789929414664) (lf 35738221912093) (lf 140202699514015) (lf 3375425)) (node (lf 53328528777233) (lf 565315) (lf 15906480301) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 1925283) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 132505178595473) (lf 974903)) (node (node (lf 29139004497941) (lf 17047249022) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 14698569883) (lf 1157564759124345024)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 9445746397716005126304) (lf 3277139)) (node (lf 123705863938201) (lf 14295801989) (lf 8855513644349823500462) (lf 10939990040))) (node (node (node (lf 10268844169) (lf 131952670539816) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 102157552558725185994768402) (lf 17114833147)) (node (node (lf 99516339626117) (lf 126458870415456) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503480342) (lf 139103053766869) (lf 3375385)) (node (lf 121506572230805) (lf 69823216672799) (lf 7449927719) (lf 3195235)) (node (lf 1859747) (lf 114362498449544) (lf 1153054011731837104) (lf 86871887822876)))) (node (node (node (node (lf 1106053) (lf 10603749406) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 14027432077) (lf 2007219)) (node (node (lf 113811198828687) (lf 126456051843126) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446957) (lf 9003002017000365523092) (lf 9445872513899808129212)) (node (lf 100615582834835) (lf 4228358203) (lf 53332690001951) (lf 3375413)) (node (lf 35736342749213) (lf 11806208975238779502624) (lf 2056427) (lf 3391869))) (node (node (node (lf 11074117765) (lf 1597475) (lf 11074117765) (lf 11074117765)) (lf 11879653513) (lf 16040714439) (lf 8389566517)) (node (node (lf 14161191059) (lf 704579) (lf 14161191059) (lf 14161191059)) (lf 132504104607889) (lf 5973385241) (lf 9445881518900173848766)) (node (lf 10268893321) (lf 68723570810925) (lf 1144036915530023070) (lf 3506497)) (node (lf 53330676293657) (lf 1614019) (lf 69826572574767) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686309) (lf 132506252353741) (lf 7986798679)) (node (node (lf 46732801122309) (lf 14227955796) (lf 46732801122309) (lf 46732801122309)) (lf 93091568025196665124454420) (lf 53332555816989) (lf 3252619)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 1892579) (lf 3490133)) (node (lf 123708011454617) (lf 13893165191) (lf 62129856946225) (lf 105563317338136))) (node (node (node (lf 15944059559941) (lf 105565196386356) (lf 15944059559941) (lf 15944059559941)) (lf 12819243183) (lf 981901281160872082) (lf 17114816699)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 139103322218709) (lf 3522841)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 1108016365720846502) (lf 3260777)) (node (lf 99517145063557) (lf 647245) (lf 1153054011597390000) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 15906480269) (lf 2056419)) (node (node (lf 44533509398543) (lf 12885450816) (lf 44533509398543) (lf 44533509398543)) (lf 97318524493969) (lf 103366625961301253300994070) (lf 14093884496544902529118)) (node (lf 100615985488019) (lf 12550824091) (lf 69825364418591) (lf 3522869)) (node (lf 53328528793625) (lf 1441187619047604256) (lf 16980517101) (lf 3539325))) (node (node (node (lf 1543626759) (lf 14228414548) (lf 1543626759) (lf 1543626759)) (lf 1433773) (lf 8781650092566125265038) (lf 16980549813)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 14564368537) (lf 141304359002305)) (node (lf 10805780617) (lf 139100906021021) (lf 12986944728738600517664) (lf 3293511)) (node (lf 123705863954589) (lf 1613893) (lf 132507192058063) (lf 9664380944))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 15101206673) (lf 17114783927)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 12148056213) (lf 53332555702301) (lf 3350935)) (node (lf 981886983818403986) (lf 35738356211759) (lf 134156258132132) (lf 3539287)) (node (lf 1335331) (lf 14027382981) (lf 7583965233) (lf 10201251864))) (node (node (node (lf 95118293082253) (lf 12080300084) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 51132995510293) (lf 14020088513050675347548)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 12953510057) (lf 139103322218653) (lf 3522847)) (node (lf 86441664369572614550798358) (lf 140200686117023) (lf 9076870067985174806694) (lf 3285391)) (node (lf 12148056197) (lf 1679555) (lf 958515) (lf 10469687324)))) (node (node (node (node (lf 1597587) (lf 11274616867) (lf 1597587) (lf 1597587)) (lf 2751782921) (lf 7449747535) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 103367511432038389123694614) (lf 14093884494345342271550)) (node (lf 819742003801809030) (lf 68723570860085) (lf 140202833862863) (lf 3506487)) (node (lf 18143888220177) (lf 12953559201) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 1433763) (lf 16174948559) (lf 2023543)) (node (node (lf 29138736029715) (lf 16107724912) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 16846135515) (lf 141304224686305)) (node (lf 50029859676187) (lf 139101174472861) (lf 123709890896033) (lf 3293515)) (node (lf 106113677910161) (lf 1745093) (lf 132507191861423) (lf 139647641436176))) (node (node (node (lf 9731907717) (lf 116559507521576) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 1728595) (lf 8523849851)) (node (node (lf 117108525703317) (lf 1925206) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579116744491030) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 51131384569877) (lf 69823350956079) (lf 134156257886372) (lf 3440993)) (node (lf 811043) (lf 14564335813) (lf 141303419347153) (lf 15771828248))) (node (node (node (lf 918828891648401540) (lf 138550545711156) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 102762974726246480931749908) (lf 139105067180253)) (node (node (lf 30238247673863) (lf 17047576702) (lf 30238247673863) (lf 30238247673863)) (lf 12953493657) (lf 139103053652125) (lf 3211559)) (node (lf 122606352326807) (lf 105015642808479) (lf 197919610028072) (lf 3359091)) (node (lf 56628540137479) (lf 1794255) (lf 1007699) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 98966650126366) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 14027432133) (lf 2056437)) (node (node (lf 113810124972175) (lf 116560447045686) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446959) (lf 8117540287063797563540) (lf 9445872513900345131228)) (node (lf 47832446984199) (lf 100067639099544) (lf 69825498701915) (lf 3309867)) (node (lf 1318945) (lf 9371810785588751548574) (lf 1941739) (lf 3187075))) (node (node (node (lf 11074084997) (lf 12215148598) (lf 11074084997) (lf 11074084997)) (lf 11342766217) (lf 16040730831) (lf 958549)) (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 5973401625) (lf 9445881521099734106302)) (node (lf 10330573015638421454856) (lf 68723839311917) (lf 1008928926708908190) (lf 3408193)) (node (lf 53330676293661) (lf 581699) (lf 9298240007368015970476) (lf 86871082516496))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 15101206733) (lf 8523800679)) (node (node (lf 46732801155093) (lf 14227783764) (lf 46732801155093) (lf 46732801155093)) (lf 11363716799950764785700) (lf 16846119067) (lf 1157564758318907584)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 9445746397715736690848) (lf 3375445)) (node (lf 123705863938193) (lf 1630279) (lf 9372026984762365821102) (lf 92369177608216))) (node (node (node (lf 11342585993) (lf 138549740404776) (lf 11342585993) (lf 11342585993)) (lf 7449468967) (lf 14698586323) (lf 16980599003)) (node (node (lf 117108525670533) (lf 15772418144) (lf 117108525670533) (lf 117108525670533)) (lf 12282388647) (lf 121510733455517) (lf 3408153)) (node (lf 121508719730843) (lf 69823216607263) (lf 6912794663) (lf 3342691)) (node (lf 1351717) (lf 118760544960648) (lf 1085498367919390896) (lf 10469269532)))) (node (node (node (node (lf 1204357) (lf 116558836432926) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 14832738501) (lf 2056439)) (node (node (lf 783713206245908614) (lf 131953610063926) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416572945) (lf 9003002018649834291348) (lf 9335178535360133824700)) (node (lf 87421443301511) (lf 12819341499) (lf 69825498701903) (lf 3391797)) (node (lf 53328528793629) (lf 1441187619047702576) (lf 1941613) (lf 3416479))) (node (node (node (lf 11074183301) (lf 1335363) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 13893165199) (lf 7852433461)) (node (node (lf 10403111059) (lf 1597526) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 6510288921) (lf 9408965512754617893054)) (node (lf 14563877015) (lf 68723570810909) (lf 1843297) (lf 3522881)) (node (lf 53330676293649) (lf 1630403) (lf 69826438291535) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 17046683683) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 123709085556881) (lf 7986798647)) (node (node (lf 86321931657363) (lf 15772319828) (lf 86321931657363) (lf 86321931657363)) (lf 11363716799950764670996) (lf 68725718605909) (lf 3260675)) (node (lf 837756402579759250) (lf 1564735) (lf 15906660549) (lf 3359063)) (node (lf 123708011454609) (lf 15503777927) (lf 7584211025) (lf 10201096216))) (node (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (lf 11879702671) (lf 1744981) (lf 16846119099)) (node (node (lf 1237015) (lf 15435915366) (lf 1237015) (lf 1237015)) (lf 12953510069) (lf 123709890928797) (lf 3326235)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 1071983720075411622) (lf 3309933)) (node (lf 12148088997) (lf 647235) (lf 974965) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 131951999451166) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 8707854109071898083468) (lf 2056403)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 103367511432038939215151126) (lf 14093884496544902529086)) (node (lf 100615985488007) (lf 16845856923) (lf 69825364353055) (lf 3359031)) (node (lf 35736342749201) (lf 1441187618913386528) (lf 16175177933) (lf 3359103))) (node (node (node (lf 2617434119) (lf 704547) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 1712209) (lf 2007253)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 15101272217) (lf 141304358904033)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 12986944728738332016672) (lf 3162443)) (node (lf 88521357598865) (lf 14295867589) (lf 132507192058031) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 105564391079976) (lf 9731907719) (lf 9731907719)) (lf 15906218149) (lf 16174948497) (lf 16577781943)) (node (node (lf 117108525670547) (lf 15033172054) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 68725987057693) (lf 3416479)) (node (lf 981886983952621714) (lf 35738356211743) (lf 129757540286628) (lf 3178845)) (node (lf 303139) (lf 14564253893) (lf 13577312605488510795824) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 123157382692916) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 102762974726248130400632900) (lf 14020088513050675347516)) (node (node (lf 17044108140551) (lf 16107044971) (lf 17044108140551) (lf 17044108140551)) (lf 12953510041) (lf 139103053717709) (lf 3227941)) (node (lf 86441664369572614550798350) (lf 105015911309471) (lf 925799) (lf 3342703)) (node (lf 6641602578041397330052) (lf 1794253) (lf 1007735) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 11275624488) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670245) (lf 7449731143) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 1777753) (lf 141304358985951)) (node (lf 1253401) (lf 35738221977645) (lf 123710025097375) (lf 3522871)) (node (lf 35736342732825) (lf 12953460897) (lf 132507057627309) (lf 3506559))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 1532079) (lf 14027448465) (lf 1040503)) (node (node (lf 29139004465171) (lf 16912449603) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 14832853147) (lf 141304224686273)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 9445746397716005191888) (lf 3342667)) (node (lf 123705863954577) (lf 14295801989) (lf 140203773452495) (lf 85772107743256))) (node (node (node (lf 10268778629) (lf 11274993704) (lf 10268778629) (lf 10268778629)) (lf 1433647) (lf 5839167571) (lf 8389615675)) (node (node (lf 99516071190661) (lf 16107044950) (lf 99516071190661) (lf 99516071190661)) (lf 11437512784544503578662) (lf 123709890978005) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 69823350956063) (lf 1892455) (lf 3490145)) (node (lf 1351843) (lf 14564335753) (lf 141303419347121) (lf 131951596797976))) (node (node (node (lf 918828892453707908) (lf 139650057355316) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 119311307530389) (lf 141304224653533)) (node (node (lf 47830433718279) (lf 138554572243056) (lf 47830433718279) (lf 47830433718279)) (lf 12148088985) (lf 8265136760400524181660) (lf 3309863)) (node (lf 8191075032088930599054) (lf 140200551833775) (lf 893035) (lf 3391859)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 1007667) (lf 139648446742556))))) (node (node (node (node (node (lf 548871) (lf 100066161770526) (lf 548871) (lf 548871)) (lf 127004935774343) (lf 14832771277) (lf 2007267)) (node (node (lf 96217938911367) (lf 12214517814) (lf 96217938911367) (lf 96217938911367)) (lf 35737416605737) (lf 9003002018649834406036) (lf 9445872513900345131196)) (node (lf 84023517438318590189256710) (lf 105565331456152) (lf 53332690001999) (lf 3326251)) (node (lf 18144022470681) (lf 9371810785588483047582) (lf 1958123) (lf 3219847))) (node (node (node (lf 13221568645) (lf 12885426211) (lf 13221568645) (lf 13221568645)) (lf 11879653541) (lf 14027448463) (lf 958517)) (node (node (lf 10403094675) (lf 14227767363) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 6510288981) (lf 9445881521099733975230)) (node (lf 10330573015638421438472) (lf 68723839311901) (lf 1144037465621479582) (lf 3440961)) (node (lf 35736342700049) (lf 680003) (lf 1957999) (lf 9663963152))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 16174948557) (lf 8523800663)) (node (node (lf 29139004465157) (lf 123159530176596) (lf 29139004465157) (lf 29139004465157)) (lf 11363716799950764785684) (lf 9224371956933029675162) (lf 1157563658807279808)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 9445746396616225063072) (lf 3391829)) (node (lf 123708011454621) (lf 12027736546106338197510) (lf 1974385) (lf 98966247473176))) (node (node (node (lf 11342651529) (lf 139649252048936) (lf 11342651529) (lf 11342651529)) (lf 7449600047) (lf 14295916691) (lf 16980598971)) (node (node (lf 117110136348821) (lf 131956428636256) (lf 117110136348821) (lf 117110136348821)) (lf 12819292327) (lf 139103053766813) (lf 3424537)) (node (lf 121508719763613) (lf 96114251527134608856825886) (lf 61029808136231) (lf 3178857)) (node (lf 10773096719422698307588) (lf 118761216065672) (lf 9445818464107209818288) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 10603905054) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 15906480325) (lf 2023651)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446929) (lf 52232775720983) (lf 9445872510601273245884)) (node (lf 100615985504407) (lf 12685107355) (lf 69825498701855) (lf 3424565)) (node (lf 18144022437905) (lf 1441187619047702560) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1597603) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 16040845519) (lf 2072821)) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 15101272277) (lf 141304359002353)) (node (lf 10805780629) (lf 139101174472891) (lf 53332690051105) (lf 3547567)) (node (lf 88521357631641) (lf 1728707) (lf 110620845065368920025317422) (lf 9664225296))) (node (node (node (lf 22541666164743) (lf 17046986878) (lf 22541666164743) (lf 22541666164743)) (lf 15906250925) (lf 132505178579089) (lf 7986667575)) (node (node (lf 99516071190675) (lf 131955623329876) (lf 99516071190675) (lf 99516071190675)) (lf 99517816152213) (lf 68725718605853) (lf 3293443)) (node (lf 981871590655615122) (lf 35738356244511) (lf 15906414757) (lf 3424599)) (node (lf 7084274890716363292816) (lf 127007486173319) (lf 7584210993) (lf 13087473688))) (node (node (node (lf 42333143965709) (lf 13087703092) (lf 42333143965709) (lf 42333143965709)) (lf 16040468655) (lf 51133264076883) (lf 9372081034554964132026)) (node (node (lf 17044108140563) (lf 131956831289446) (lf 17044108140563) (lf 17044108140563)) (lf 12282405033) (lf 139103322218701) (lf 3490077)) (node (lf 8117414157133615890572) (lf 106115691307167) (lf 1108012517094375590) (lf 3211631)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 1007733) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 138549069316126) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1695823) (lf 2056371)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 103367511405016791359471638) (lf 14093884496544902398014)) (node (lf 711652314142883974) (lf 9224227824150620029082) (lf 140202833862875) (lf 3408183)) (node (lf 53328528793617) (lf 106115691421857) (lf 16175177901) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1335382) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 12396716465226540220432) (lf 2007221)) (node (node (lf 1220629) (lf 1925187) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 6376104027) (lf 141304358904001)) (node (lf 1269787) (lf 139101174472885) (lf 12986944727638820388896) (lf 3195211)) (node (lf 106113677910169) (lf 1679557) (lf 140203907735759) (lf 131951059927056))) (node (node (node (lf 10268778631) (lf 11274838056) (lf 10268778631) (lf 10268778631)) (lf 12684992653) (lf 132506252353681) (lf 7919796312)) (node (node (lf 117110136283283) (lf 15435874390) (lf 117110136283283) (lf 117110136283283)) (lf 9002857884217955877012) (lf 68725718556701) (lf 3449251)) (node (lf 1286173) (lf 69823350956087) (lf 134155586797732) (lf 3318163)) (node (lf 319523) (lf 14564335815) (lf 141303419363565) (lf 126454038577176))) (node (node (node (lf 112710479093893) (lf 126455917625396) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 102762974726248130400632852) (lf 14020088513050675216444)) (node (node (lf 30238650343447) (lf 16108052592) (lf 30238650343447) (lf 30238650343447)) (lf 12282306713) (lf 121510330736797) (lf 3309861)) (node (lf 105014166282395) (lf 140200551866551) (lf 843817) (lf 3457393)) (node (lf 1368103) (lf 1925325) (lf 974931) (lf 126454307012636)))) (node (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 11342766245) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 7674638256168252833928) (lf 15772155968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 5973401685) (lf 141304358756543)) (node (lf 10330320810210796666888) (lf 35738221977629) (lf 140202833862815) (lf 3277119)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 16980484301) (lf 3539327))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1925295) (lf 132506252353743) (lf 974951)) (node (node (lf 46732801122323) (lf 16913031292) (lf 46732801122323) (lf 46732801122323)) (lf 6863008549520194945170) (lf 16846151899) (lf 141304224555201)) (node (lf 87421711769747) (lf 139100905971869) (lf 8302034753247350751392) (lf 3178833)) (node (lf 123708011454623) (lf 1613957) (lf 140203773452463) (lf 86871619387416))) (node (node (node (lf 11342520453) (lf 123156577386536) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 6107619411) (lf 8523833435)) (node (node (lf 117108257235077) (lf 16912449622) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503578646) (lf 139103322218715) (lf 3293455)) (node (lf 85837127663781805736230924) (lf 69823216705591) (lf 6913024039) (lf 3514795)) (node (lf 1368227) (lf 118761216065732) (lf 132507057660081) (lf 138548666662936))) (node (node (node (lf 9961593105863934074886) (lf 105565330604086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 117112149942421) (lf 141304224653501)) (node (node (lf 47832447000599) (lf 139654083887216) (lf 47832447000599) (lf 47832447000599)) (lf 12953395353) (lf 9298167940976811278492) (lf 3195179)) (node (lf 8191210140627843104918) (lf 140200551833759) (lf 909419) (lf 3539315)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 679987) (lf 10603487262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105563719991326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 15906513101) (lf 2007251)) (node (node (lf 113810124955783) (lf 123157516910646) (lf 113810124955783) (lf 113810124955783)) (lf 35737416605713) (lf 9002984002601856041108) (lf 9445872513900345000124)) (node (lf 87421443301523) (lf 105565197238424) (lf 69825498701911) (lf 3309873)) (node (lf 18144022470673) (lf 1581121) (lf 1925347) (lf 3375485))) (node (node (node (lf 10000375941) (lf 12886237248) (lf 10000375941) (lf 10000375941)) (lf 11342749833) (lf 14966972615) (lf 8389566549)) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (lf 132503030800529) (lf 53332287332377) (lf 9445881521099197104318)) (node (lf 10268893333) (lf 33538661785629) (lf 1144037465621381278) (lf 3473729)) (node (lf 53328528744465) (lf 811075) (lf 69826572574823) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 14027432081) (lf 8523800631)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 11363716796102272647188) (lf 1810525) (lf 3227907)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 13060772241828601151522) (lf 3424597)) (node (lf 123705863905425) (lf 15503843527) (lf 7584211053) (lf 100065759117336))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 14698569875) (lf 17114816731)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (lf 12282290327) (lf 123709890928845) (lf 3490073)) (node (lf 8117288054694580748428) (lf 106115691405471) (lf 1108016365720846534) (lf 3211625)) (node (lf 11611218085) (lf 118761216049288) (lf 1153054011731607728) (lf 92369446043676)))) (node (node (node (node (lf 1597573) (lf 123155906297886) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 15906611405) (lf 2023635)) (node (node (lf 927837191354310790) (lf 139650191573046) (lf 927837191354310790) (lf 927837191354310790)) (lf 91882494582086001678942224) (lf 103367511432038939215151174) (lf 2089087)) (node (lf 100615582834823) (lf 12819325083) (lf 69825364451359) (lf 3506485)) (node (lf 35736342749209) (lf 11806208975238779502624) (lf 13429734148749316948012) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 14227767331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 16040714383) (lf 16980549845)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 123709622493337) (lf 141304359002337)) (node (lf 10268876937) (lf 139100906021045) (lf 12986944728738600517712) (lf 3227975)) (node (lf 106113677910173) (lf 1859779) (lf 140203907735783) (lf 116557896908816))) (node (node (node (lf 22541666164741) (lf 98967321215016) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 16175079633) (lf 17114783975)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 12685058213) (lf 68725987057749) (lf 3326211)) (node (lf 981886983952629915) (lf 69823350956091) (lf 134156258132164) (lf 3490135)) (node (lf 8265006124671624741008) (lf 1035941177349128326) (lf 7584194609) (lf 116558433779736))) (node (node (node (lf 86321394720901) (lf 116560312827956) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 51133264076821) (lf 2072701)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 12282405017) (lf 123709890863261) (lf 3359007)) (node (lf 1302559) (lf 140200686117039) (lf 1108016365720617126) (lf 3244399)) (node (lf 12148121765) (lf 1695949) (lf 958547) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 139648580960286) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 5436465223) (lf 1859795)) (node (node (lf 7674638247921714299016) (lf 12885606464) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 103367511432038939215052822) (lf 14093884496544365527102)) (node (lf 819742003801809042) (lf 1548349) (lf 123710025195679) (lf 3424567)) (node (lf 53330676293663) (lf 12953575585) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (lf 1925293) (lf 15101206735) (lf 16443416757)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 14967087323) (lf 141304358772929)) (node (lf 32437673631771) (lf 139101174472877) (lf 141302345490653) (lf 3244363)) (node (lf 123705863954585) (lf 13758931077) (lf 140203907735727) (lf 138548129792016))) (node (node (node (lf 11342520455) (lf 13087604776) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 8855446076609906966672) (lf 2056315)) (node (node (lf 86321931657349) (lf 876630) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 51129237069845) (lf 35738356146207) (lf 1099008066618687652) (lf 3375457)) (node (lf 417827) (lf 14564253833) (lf 132507192107217) (lf 10201423896))) (node (node (node (lf 112711552966797) (lf 131953475846196) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 102762974708232082422267924) (lf 14020088509751603462204)) (node (node (lf 47830836387863) (lf 16912449643) (lf 47830836387863) (lf 47830836387863)) (lf 12953493673) (lf 139103053717661) (lf 3162407)) (node (lf 122606352326811) (lf 140200551866527) (lf 925737) (lf 3482023)) (node (lf 56628540153895) (lf 1695939) (lf 974899) (lf 131951865233436)))) (node (node (node (node (lf 9463472261) (lf 12080930868) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 14027448519) (lf 2007157)) (node (node (lf 1204243) (lf 131954281152576) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 6510288983) (lf 140204578824383)) (node (lf 10330573015638421454868) (lf 68723839311925) (lf 140202699612319) (lf 3350935)) (node (lf 35736342732817) (lf 1597507) (lf 16980484269) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 1925155) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 123709085573265) (lf 974935)) (node (node (lf 15944596496389) (lf 17046683715) (lf 15944596496389) (lf 15944596496389)) (lf 1482805) (lf 14967070875) (lf 141303419248833)) (node (lf 102815008792731) (lf 139100905906333) (lf 9445746397716005191840) (lf 3227987)) (node (lf 88521223381137) (lf 14295867589) (lf 131407143362735) (lf 10200834072))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 5839151123) (lf 8523833403)) (node (node (lf 117110136316053) (lf 17046683734) (lf 117110136316053) (lf 117110136316053)) (lf 11437512780695877238806) (lf 123709890977949) (lf 3277079)) (node (lf 103914654638235) (lf 69823216672815) (lf 7449927751) (lf 3539297)) (node (lf 1466531) (lf 972891882010476680) (lf 1153054011731837136) (lf 139648178307096))) (node (node (node (lf 87420906365063) (lf 12214362166) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622121) (lf 121510330671253) (lf 141304224522429)) (node (node (lf 30238650327047) (lf 139654889193596) (lf 30238650327047) (lf 30238650327047)) (lf 105565331554472) (lf 9298154428528259072156) (lf 3244331)) (node (lf 8191210140627843072142) (lf 140200551768223) (lf 876643) (lf 3252619)) (node (lf 96218610196615) (lf 6241787981) (lf 111830139851395718072385586) (lf 10940039198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24060c483530719 0x240e44b849f1131 0x2416442849f110d 0x241e44485731115) (w 0x2312484c6230ca9 0x234a485c8c3093e 0x242c486c4a5093a 0x1b943c087589217)) (q (w 0x243e32c86948eb3 0x8fa488c64706c2 0x1a52489c36906de 0x151248ac5f50bf2) (w 0x17d424849178d6e 0x1b6c3a58491892e 0x246609184978dc2 0x1a2248dc5090942))) (q (q (w 0x1242344c68d0c06 0x1d2a346c5090942 0x1e54389491d8f2a 0x1e2248fc6e10e27) (w 0x18142ac49218f16 0x9e404645538aa6 0x248e2d386928ab3 0x249630786130d41)) (q (w 0x59c0b6830d02a5 0x249e48e86e082a7 0x17ec16e49298926 0x1e6438c892b8d2a) (w 0x1d343a786d50dae 0x17dc2fe8492925b 0x122c3038482925f 0x122e30984848907)))) (q (q (q (w 0x404498c2ab05b9 0x18bc33086829267 0x24de3ca8792926b 0x24e6083810b0035) (w 0x121a49dc1010929 0x24fe073893d8776 0x21e2346c0f70d19 0x233a4a0c8770b22)) (q (w 0x214a4a1c8cd0b22 0x8fa4a2c2fb05f2 0x154a1b3c36706da 0x19524a3c3b903d6) (w 0x1ac434349498c42 0x37c242494b8cc2 0x1d2c3ca8742929b 0x253e3c587228e87))) (q (q (w 0x219443185911269 0x1cd24a8c85910c2 0x6d440749538f0a 0x198434349558392) (w 0xcd4318894a92af 0x256e3ca875692b3 0x1d0c23b495d8f26 0x116c311849d091e)) (q (w 0x1b6c3bc85fe88b7 0x1de624f85328db7 0x23124afc37f047d 0x1c324b0c4b30962) (w 0x12cc46949638f02 0x259e389870892cb 0xf8a4b4c6250ca9 0x16442a7496b8772))))) (q (q (q (q (w 0x12c444a496d8772 0x25c624f865492df 0x123c3a5c95b0e95 0x1d6e3ae875a92b7) (w 0x253c38549738e52 0x1a424bbc38912eb 0x1e043a349798cb2 0x25f62fc869092f7)) (q (w 0x25143e182f70f91 0x26061d9848092ff 0x1a124c1c6590d25 0x18dc4a649858cc2) (w 0x261e1aa8694929b 0x195222dc63f08b5 0x262e16d89898be2 0x255a4c6c7950e41))) (q (q (w 0x113c1f2498f8d5e 0x264e31184789323 0x120a4cac7130e41 0x6b40bd49978766) (w 0x266e22785449333 0xb024cec2ab058d 0x213a160c2cb0be2 0x1a22165c85901be)) (q (w 0x1b5c376499f8b22 0x21a417e884e8ddb 0x18bc4374945928a 0x1d5439c49a18c62) (w 0x268e11783ed0e06 0x16144d2c5b7047d 0x26a61968337134f 0x16444d5c5b70bc1)))) (q (q (q (w 0x26be19a8686935b 0x1b4438249b18c62 0x190432a4705845e 0xcf431886869367) (w 0x26de332823e936b 0x12124dcc6251365 0x20024ddc4f70c5e 0xbd443349bd835a)) (q (w 0xbbc42849bf909e 0xf924dfc9bf05f6 0x1c2a4e0c3e30806 0x165c34449c38f16) (w 0x1d7438749c589f2 0x19844da49c78e92 0xdd411f49c989ee 0x1e4e4c6879286eb))) (q (q (w 0x1d743a4498d8722 0x21cc0e488689397 0x23140e48894939b 0x234c0e48896939f) (w 0x274e24e865493a3 0x13a429f49d58c46 0x197434a49d7836e 0x27662c885de8cbb)) (q (w 0x13124edc6b9089e 0x18fc4ea49dd8cc6 0x1c0e381822e93bf 0x278631784e9131d) (w 0x278e0db851d0a85 0x26d24f2c4bb0a7d 0x1afc2f349e789e2 0x12dc20583fc93d3)))))) (q (q (q (q (q (w 0x27ae2a18545084e 0x27b623381430989 0x27be2cc829d0bd1 0x20324f8c9150925) (w 0x27ce41a88ab1272 0x229c41889391015 0x27d624f84909273 0x1e324fbc9950719)) (q (w 0x19d416289f992c6 0x18a406084d30656 0x27f64fc867493f7 0x13d44cb49ff8582) (w 0x280e03081329403 0x8ec25e869b0cd9 0x1c4c3c3423d847a 0xd54323867505b6))) (q (q (w 0xd5416d469b8cb2 0xd544fb82da940b 0x253c3c449f78c8e 0xb0a503c38d129f) (w 0x1b643a84a0993f2 0x1552505c71b0932 0x19ac30e4a0d8772 0x28464fe82c2941f)) (q (w 0x1db2509c1810f79 0x254e2d683ed12a6 0x1a823a6c7810e99 0x1e0438b4a158cc2) (w 0x1a5416d87178f32 0x286608087bc942f 0x153c2aa82530b45 0x287619d823e9437)))) (q (q (q (w 0x287250fc4c70911 0x1e2433a4a1d865e 0xaac1614a218da6 0x1914283848e9447) (w 0x289e2ce854e944b 0xb6a514c59d0aa1 0x28b63238a2b8556 0xcc6198833f047d)) (q (w 0xc3c1c04a2f82da 0x1b3a1c0c17f02f6 0xad405946cf8da2 0x28c615b861c8da3) (w 0x1c643a7c75d0e9d 0x28b61aa8a2c9467 0x19d251ac6590ce9 0x256c2984a378f0e))) (q (q (w 0xb144ba838c92b7 0x107c2cd83fc9473 0x28ee1d585e70bc2 0x28f62f3824d0bbd) (w 0x24ca51fc74b0a61 0x88410649338c9a 0x19a411f422184ce 0x290e4a786729483)) (q (w 0x19ca519ca3305bd 0x3dc48d4a458b1a 0x291e2e486729237 0x1e32374c6d90dd1) (w 0x17e423a497b92f6 0x1b5c3c687490cea 0x1b5e386870f0daa 0x1b1e36486c7000d))))) (q (q (q (q (w 0x11d2364c6270dad 0x1e342fe86d50e8e 0x189c3648675058a 0x1b5e02881228dab) (w 0x1dca386c31f0da9 0x30c38647478e0a 0x1c6e36c871a8e1b 0x1c423a4c201047d)) (q (w 0x162c33846d98db2 0x1b2636482c48ce3 0x189c386831f0bf6 0x189c364470d8186) (w 0x1bfe37f822e8e23 0x19d239bc73707d9 0x1d143c484730bf2 0x1ddc3ba47458da6))) (q (q (w 0x147c0a084c48eeb 0x1e2c37147778cce 0x2bc15e478d8e16 0x292e037816c9493) (w 0x1a52526c59f0aa1 0x28cc24a4a4f8bf6 0x294e1b586a294a3 0x1aaa520c5891481)) (q (w 0x64448d4a558a3e 0x1b963c086e49237 0xadc18a47818e4a 0x19341a982e094af) (w 0x141c51f8a2494b3 0x297633086a294b7 0xb62110c1dd0441 0x201216cc2e10bee)))) (q (q (q (w 0xd3c3a342e181ee 0x1a4434a82650b5a 0x1d1e390839284cb 0x1252402c3c10aa9) (w 0x17bc24a4a5f8bfa 0x298e1be86aa94c3 0x19d2532c13d02d1 0x1e24533c2c50bf6)) (q (w 0x14ca369c6d30e16 0x120a385c4910e96 0x2d424447898782 0x119415c861c94d3) (w 0x29b609e80b294d7 0x119415c8a6f81a6 0x29ce1bb86aa94e3 0x18a43c7870f14cd))) (q (q (w 0x29d627b84848f1f 0x1b22528c64d14a1 0x1b26314832b018e 0x187253bc3531455) (w 0x19ca53cc3130622 0x187253dc58d0652 0xc341a1423d847a 0x29ce3348a728687)) (q (w 0xd2253ec2710119 0xb121a2c345046a 0x265416c434992ce 0x10342a84a7f8722) (w 0x13543644a818aaa 0x14441ad86948d93 0x179c20385e09507 0x2a1e138808e950b))))))) (q (q (q (q (q (q (w 0x2a2600b80130229 0x11d2545c0810135 0x4e44d1447589aa 0x14743524137826e) (w 0x2a3621485c28273 0x2442547c5490ad1 0x110c2a24a918a22 0x151254ac4ed1527)) (q (w 0xdc44014a9789de 0x7d41e1856c9533 0x2a762ba87d49537 0x5a254fc49b0a85) (w 0x15dc4454aa1827e 0x188431188ce9547 0x2a9e2c88684954b 0x121a554c03d0ad9))) (q (q (w 0x113c2f34aab81be 0x1b3e3678006955b 0x56c0ae806b026d 0x193c2b44137830e) (w 0x180c3008a5282b7 0x2abe3228a8294a7 0x19d21bac37b06e9 0x15dc44f437b89aa)) (q (w 0x113c1e583e49563 0x1e6c3a784989567 0x1cae396872a956b 0x5b21c7c35b071d) (w 0x29043514ab78052 0x2aee1dc84869573 0x45e08c8011022d 0x153a08cc4e90909)))) (q (q (q (w 0x8fa55ec593076a 0x21d255fc337065a 0x15242b34ac18aea 0x1bc639686f09587) (w 0x2902396c6591505 0x2a0e35486a50b6e 0x2636396835b1319 0x152424184e71435)) (q (w 0x15dc2ba88ed0772 0x29cc4af8a82958b 0x155a4afc64f0b5e 0x1a92563c6830c22) (w 0x2b26520823f06ee 0x1a9e353860b0d51 0x2a1a2acc42f0ab1 0xfc53e46a9807e))) (q (q (w 0xaf60ef82bc807f 0xf3a2c4c5890cd9 0x16142e043cf8756 0x11a61d684688b83) (w 0x842106c1dd0419 0x774107421183ba 0x170e2c285c2841f 0x7ca2d1c5830b45)) (q (w 0xc4452441f383b6 0x16162c28a8c8cdb 0x7ea2c7c57b0b1d 0xe9423041fb83aa) (w 0xf161d183c488c3 0x151a2d6c57d0b59 0x74c0f245478afe 0x15fe312899c83cb))))) (q (q (q (q (w 0x28324cec62d1451 0x18b45264a0d8c66 0x201631988049453 0x1a52524c6371555) (w 0x191c4c34a4d8c76 0x28163238a04930f 0x2b1a52cc10114b1 0x189c23a4a7d8c5a)) (q (w 0x1cb6322872c88eb 0x27aa496c6471259 0x8dc51d49eb8752 0x262e320898a846f) (w 0x263250bc647142d 0x18ec32a498d8c8a 0x1b3636680069477 0x8ba003c6cb000d))) (q (q (w 0x1c0411746cb8dfa 0x1bf639983ec845f 0xfb2380c73507d9 0x1cec1f647338e72) (w 0x1cd639f846087db 0x151a230c74108c1 0x1d842a347398ec6 0x1cee3bd85fe8a8f)) (q (w 0x1bba2ffc77d0bfd 0x1e2c39d46ef8f2a 0x1b9e3ae86e68e77 0x1bf237bc7830ded) (w 0x1e1436546fd8f06 0x1c063c287008d97 0x1bca2a3c7850a8d 0x1dfc39746f38efe)))) (q (q (q (w 0x1cd63bf87348e5f 0x1a39fc7710ed1 0x1dc411740078ee2 0x1b763aa86dc845f) (w 0x1b32398c7550e61 0x1d5439946cd8eaa 0x1bae38f86ea8e67 0x6a1fbc3f70035)) (q (w 0xea400d43ad875a 0x1c7e414801a8753 0x6a1cfc39f0035 0xebc00d43ab8756) (w 0xfc61f8801a875f 0x6a1fdc3fb0035 0x229c00d474190ae 0x1d76449801a8eab))) (q (q (w 0x6a3b0c8bd0035 0x22e400d47639182 0x1dc6455801a8ed3 0x6a3bdc8810035) (w 0x1f3400d477d9166 0x1e0e457801a8eff 0x6a3c2c86d0035 0x641fe401b8fda)) (q (w 0x1e2e41683fc8033 0xff2007c00f07f9 0x21043c54015802a 0x19b60ef866c87fb) (w 0xe7a38fc1d10e3d 0x7841d7439f9056 0x1ce60ec8738875f 0x1d022a3c1d90a8d)))))) (q (q (q (q (q (w 0x20c43aa47419036 0x1d76413875c8eab 0x1d8a3b0c8490ec1 0x21143b44763909a) (w 0x1dc641a87708ed3 0x1df23bdc8230ef5 0x1f043bf477d907a 0x1e0e41c87828eff)) (q (w 0x6a3c2c81f0f09 0x26541c4401b8fca 0x2aca1c4c3531266 0xeec1d6478b80aa) (w 0x13a4242848308ca 0xee41f347958c5e 0xf9a3f6c44f0f9b 0xb72414c44f077a))) (q (q (w 0x1fb2416c3530202 0x194c2b6484180ca 0xb72436c20310af 0x224e3ce88818e36) (w 0x40415583611522 0xa741a048a78c7e 0x1a2434185e90cca 0x177a455c62d0b22)) (q (w 0x52457c5930892 0x1a1a459c5150a32 0xd8449948b984ae 0x33c06e8740917b) (w 0x2a1e2d785e09183 0x2a361ad8353111d 0x120c4a684650751 0xe2618e83889557)))) (q (q (q (w 0xd2615583491265 0x15a42ca82011481 0x193c2d78a870d46 0x80c2b44ac78a92) (w 0x1524566c5af1597 0x16943494acf8ca2 0x1a1c12689b695a3 0x17ec388424d8d12)) (q (w 0x198435246d58daa 0xa7c14a823e8e23 0x26de07786c6853f 0x49232ec5030cb9) (w 0x195c3434ad3817e 0x140e281853095ab 0x1a1a56bc5fd05b9 0x13242814ad98cca))) (q (q (w 0x354073839e8a07 0x2b761e483de95b7 0x1b3256fc4f31301 0x643ae40b7816e) (w 0x1d8a570c00f002a 0x2b8e47c800f002a 0x287a07cc0f9136d 0x1bc40b849b7816a)) (q (w 0x160433988f6943f 0x8bc38e4ae58af6 0x19d2117c30906ca 0x18dc49f43098cb6) (w 0xe941d0847286cb 0x1c76358898488e7 0x1cf2038c07106cd 0x1c4221ac4350dfa))))) (q (q (q (q (w 0x16bc2f3473d86fa 0x22dc35d8890927f 0x16641b34ae79176 0xb5430a868695d3) (w 0x16042be869095d7 0xd3c32f8a4c8b03 0x1ab4358889e95db 0x228c35d88fc95df)) (q (w 0x1ad447f4aef95de 0x2bbe57788fb1142 0x1a9a575c63115d5 0x18dc4674af18b5e) (w 0x14cc20c869095e7 0xb41d4450b8a16 0x2bde2d786aa95eb 0x2bd2579c63115e5))) (q (q (w 0x22745704af583b6 0x2b8632f8692913b 0x121a57cc0f505bd 0x13dc3db4afb8752) (w 0x1ab44ab4afd8f42 0x1dac2c749578c62 0x244c3514aff8e66 0xe7457485e89603)) (q (w 0x2c0e2d7856895d3 0x2c162d982070ad1 0x6400780150ee1 0x18443554b0791b2) (w 0x2c2e1d983de9613 0x1a5a3c0c7810249 0x24dc34bc6990be6 0xb742fd89868d33)))) (q (q (q (w 0x2a0a586c713126e 0x2ae2587c6b51226 0x1ad415082971226 0x2c4649b86949573) (w 0xaa422981b915d1 0x16bc54241b98d76 0xaa635a85af1572 0x15b42b38273047d)) (q (w 0x1a1c2cc86110cca 0x281c51a4ae98d12 0x2c4e3328684940f 0xe4258ac5b30add) (w 0x166434247818f02 0x2bd258bc23f143a 0x18442b34af5802a 0x290c1c64b198d42))) (q (q (w 0x48c48f82d89487 0x23e400c8ae2923f 0x2b8e323869291f3 0x14c234cc6990ead) (w 0xa5c11f497392e6 0x1d6429942a18542 0x543b44759824a 0xb7258dc8f50032)) (q (w 0x2c3258ec7210e26 0x3541d54b0d8c8e 0x2c8602983e4963f 0x2c32591c75f0a69) (w 0x941ee4b0d86aa 0x1c841c8402587ca 0x121a592c355161a 0x9dc2e04b2781aa)))))))) (q (q (q (q (q (q (q (w 0x2ca625c85888b83 0x2576298895d0d21 0x1a8a595c2490125 0x13cc49a4b2d8b6e) (w 0x11fc16a4b2f8b2e 0x2cce07a880c9663 0xb7259ac4230b85 0xe4a59bc0f506a6)) (q (w 0x18f432a4287850e 0x2cee18f86729673 0x26404d801f00f5 0x2cf621b8542803f) (w 0x9d40464b3f8a36 0xfe428b817d02f6 0x2d0639d8796811b 0xe0e1c1823b0709))) (q (q (w 0x29721c2c427079d 0x113c1f34b438ca2 0x2d1e35c8682968b 0x1a0a5a4c4e90905) (w 0x16bc55c4b4b8b22 0xc340a84ab98c9e 0x2aa601d8aa8969b 0x20125a7c5930bd1)) (q (w 0x17e42494b518046 0x14c43a5849296a7 0x2d563588a5c8e97 0x1a5a5abc0550759) (w 0x15cc43045a78b4e 0x18342aa4b5990be 0x118c2444b5b8c02 0x2d7e2f6869496bb)))) (q (q (q (w 0x15425b0c625109d 0x14ca5b1c59503de 0x15425b2c1970a12 0xee42414b678a92) (w 0x39c06a874096d3 0xce427b894a96d7 0x12b41dc848096db 0x2dc62568b6896df)) (q (w 0x28ea5b9c4e90d11 0x113c2a14b758c42 0x7540eb82da96ef 0x2dee07e849496f3) (w 0x24225bec63f0ca9 0x2e0631f8b7f8952 0x12025c1c5490c39 0xd5445f4b858776))) (q (q (w 0x1fac0a08808970f 0x2e2e060811e9713 0x2e225c6c1a9023d 0x22425c7c191033a) (w 0x24b424c4b87970e 0x2941cf4b918a22 0xe2c52386929727 0x1b6c39187970f0e)) (q (w 0xe94155831f0e76 0x291e1aa8659074e 0x40439685111569 0x2ad632683a50746) (w 0x2e4a5cac5b70d4d 0x126c32a4b9381ba 0x2e662528654972f 0xbe44354b9b914a))))) (q (q (q (q (w 0x187c3178b9a973b 0x2e7e3108b989737 0x22a25d0c49f1151 0x12bc4a64ba3893a) (w 0x2e9e2548654974b 0x1a1a5d4c64116fd 0x2dec4544bab8c5a 0x2ebe2518b7c975b)) (q (w 0x21fa3c4c0e30f11 0x19044a44bb19372 0x21525dac4ab1767 0x2ee617b8bb78aee) (w 0x25a25ddc9091149 0x19045cd4bbd894a 0x188c5cc4b9b9176 0x19045dfc8a51733))) (q (q (w 0x22a45bd87ca9783 0xee42444bc38962 0x18942558654978b 0x2e4c43587cb178f) (w 0x13045e08bc515b6 0x2e6e5cd86410976 0x1894162831d0fd5 0xe7c43580e30556)) (q (w 0x2f0605a80a515b6 0x2f0e1d283a31785 0x2dbc5e4cba31149 0x2e6c45684bb0982) (w 0x2dbc4524bcb9366 0x2f2c5e7c623179b 0x2e6c45684bb0982 0x2f2e5e786549737)))) (q (q (q (w 0x12ec2608b930909 0x64c0cf8b88979f 0x22ec3168b9a97a3 0x18cc5e44b9b90fe) (w 0x21fc320865517a7 0x2f225eacb9b0c42 0x190432a849b179e 0x2ebc4544bcf8c42)) (q (w 0x2f3c5ecc7cb17af 0x2f545cd862110fe 0x2f3e4e988a49737 0x24ee1d283a31275) (w 0x14fc29e844f0d81 0x2bde3278af697ab 0x28ba5edc49f1765 0x22d4415806f0102))) (q (q (w 0x1aac3078bc480df 0x1562040c62f0cc2 0x4ac241406f80de 0x204037817f0782) (w 0x6b409e84f7073e 0xd5445f8b930696 0x2060f882d480df 0xc344b4812b90d6)) (q (w 0x4aa2acc1510622 0x2c2ac412b8c4a 0x22ec317849f0c82 0x127c4d94559914a) (w 0x2f763178bc4945f 0x20ac3568b95162d 0x159a5efc661116a 0x193c2dd8be1878e)))))) (q (q (q (q (q (w 0x22c45f2c54917c7 0x645ef88b70ae6 0x18944358bdd09e6 0xe7c0588145145e) (w 0x2e4c1a588b50ab2 0x1bc3178355117e 0x1be4528bdb1176 0x2c400c84f317b9)) (q (w 0x292c1cf4559916a 0x1eb409e84f7067a 0x292e0d181ab0fd6 0x3c0f886171339) (w 0x1564263839f17ba 0x25a44358a4b12b6 0x1bc280852102ee 0x22945c98bdb1176))) (q (q (w 0x19041d288b50746 0x277c1aa88bf093e 0x5de4ef88a480df 0xe7c0a883110101) (w 0x193c2d786a08103 0x22dc45886ad133b 0x2f9e33085770aea 0x2fa6186833d02a1)) (q (w 0x21ac5f382fb10a9 0x19525f5c64112d2 0x141c3a7879b16be 0x127c1d283a3144a) (w 0x7c430b880496bf 0x1564263839f17ba 0x1404290886b12b6 0xe941d18beb12d2)))) (q (q (q (w 0x22fc0bb8b93093e 0x1be320806f16be 0x292c5f5c9b910d5 0x2e4c24f806f0306) (w 0x21fc5cd889102ee 0x5de4a488ba80df 0x127c43f864100de 0x287e50f875080df)) (q (w 0x65c49d85090202 0x127c037880906a6 0x224443f8641026a 0xa3c36e870680df) (w 0x2442e8821700fa 0x5cc299824304ba 0x1d5c1c683911316 0x2474395871b0de2))) (q (q (w 0xd4c00283eb0ea2 0x1b6c51b4005832e 0xe9c1d282ab063e 0x22b403788a880fb) (w 0x7040db814c80df 0x90e4b4886a8123 0x4041d283a31721 0xe8c50f849884bb)) (q (w 0x255c45b428f874a 0xc94146886b1176 0x1c6c48083911266 0x22921f5c3530e56) (w 0x126624d849d132e 0x12744528bd30909 0xfac3a884950936 0x4041478511117e))))) (q (q (q (q (w 0x294058830d06a6 0x1fac0a787ad1012 0x7040e381b70122 0x4d41d283a30306) (w 0xbfa147c8a90c82 0x2aac055813300ca 0x120c41583bb073e 0x1bc14784af1726)) (q (w 0xa3e43f8b9b1122 0x22a414789d51149 0x2eea147c87f0c82 0xfae320849b095e) (w 0x1b762da85190d4d 0x5340a78019061e 0x24ec3a184728de3 0x22a43118641093a))) (q (q (w 0xe7a239c9e31012 0x10f4383c019001e 0x1bc23a1c8b5080a 0x11cc45284e709d6) (w 0x131c45a86b313c6 0x264118807a88e7 0x2ac00c80830702 0x2d3404043818016)) (q (w 0x243c13e85010702 0x18dc39589370716 0x1e443c388090f5a 0x60c0c4819f10d6) (w 0xc94503807d0cea 0x22ec3f586210cb2 0x22d427484e709d6 0x22fc1aa8641098e)))) (q (q (q (w 0xa3c1f5874308e6 0x21fc4488b9b00de 0xb144e3899280fb 0xaac063831d0103) (w 0xe0631183a1074a 0x188c239c9d31151 0x21fc03e88a50c82 0x7b40f882fe80fb)) (q (w 0x121c2d186170aae 0xe7c0a883c1046a 0x2aea378c6331736 0x13ac31986f10162) (w 0x11cc45284e909ce 0x1904037828f07d6 0x229203ec07d10fe 0x188431188bb09d2))) (q (q (w 0x36c1c0886a87d7 0x2e4c1cf87eb114a 0xfac03e80a502c2 0x2244037828f098e) (w 0x31c162406f90fe 0xc34199815080fb 0xa3e12981f282c3 0x1fb4506854f00b6)) (q (w 0x22c42a486330772 0x21542bb8575116e 0x195424f88ad0667 0x11ce19c86888703) (w 0xcca378c3390d0d 0x127c456833385fa 0x190417c86550936 0x21fc32088a9179e))))))) (q (q (q (q (q (q (w 0x18945ce474380de 0x1be03787430f0f 0x188c452861f1789 0xb7c10c81228e87) (w 0x1d4407e871b0dd2 0xee42438bc31152 0x22b43f5819d0956 0x19043a183eb09ee)) (q (w 0x188445d861f0be2 0x12223a1c623114a 0x2c43a1498b8a9a 0xbdc42a81f1073e) (w 0x1d0e31188a515b6 0xe7c27b83c10911 0x186c15982b502a2 0xcd456d874305aa))) (q (q (w 0x188431188bb114a 0x26cc43f47438c3e 0x22b44cbc4ab1327 0x275625188a8938f) (w 0x1bc3e5874317ad 0x1a9a3a1c87f1736 0x1a2a50fc5b50a42 0x1a1251bc62f09ee)) (q (w 0x167c3168661066e 0xc3427986869497 0x294071839e9557 0x21ac3128bd6969b) (w 0x1d0e03787cb0e86 0x1f2c5c8c62117ad 0x2e7645d806f1727 0x2eee16a81eb0609)))) (q (q (q (w 0x18c405780a5067a 0x2ebc1f58bca9787 0x22a45e5c6410946 0x22043a84bcf8c62) (w 0x2ebc5bd80fd0be2 0x2c45e748818946 0x53c1868bba979f 0x1f2c5e7887e829f)) (q (w 0x53a5e7cb9d00de 0x2eea0a7c0af014a 0x2eee448838d062e 0x28324cbc9970f95) (w 0x2fb60f58bd38a92 0x2f9c2b988551162 0x15642908bdf116e 0x2941a58355117e))) (q (q (w 0x2eb22acc1450c62 0x2eec3908bdf923a 0x265c31188a50ab2 0x2f3c45684ab029e) (w 0x18c45e187eb0336 0x19045cd83a50746 0x224443f806f0f96 0x2bc0528b9d0e86)) (q (w 0x53e3208bc6815f 0x2cdc38c874f1759 0xe941d1813d1012 0x2f7c38445598556) (w 0x1fac18e80c1058a 0xaac1d283a30ab2 0x229431781188ab3 0x22b42ac849b0952))))) (q (q (q (q (w 0x2bc4358625029e 0x1f2c32080a50162 0x1d0c448887f00de 0x12b45c240af973a) (w 0x4ac5f4886a8ab3 0x2f045d7812b8c4a 0x22a45bd87510db2 0x18bc27485590c36)) (q (w 0x275432083a50746 0x7a41824559873e 0x188c4c941e985aa 0x22943e5899393aa) (w 0x1bc3e58b9b0ab2 0x2e743a1889110fe 0x19044844559815e 0x1f2c59bc4ab132f))) (q (q (w 0x7a656d81e8970b 0x90a5d6c6d90589 0x544188830d03d2 0x12ac3208b9b02aa) (w 0x2e14452862f0f96 0x2bc1cf8559115a 0x2e7443f806f0e86 0x186c0958bd683d3)) (q (w 0x1fac5a684f717ba 0x2e14452862f03d2 0x2bc1cf8559115a 0x21fc03787cb173a) (w 0x249c08f406f9736 0x193424a40af96f6 0x280a095c3a50746 0x1c2416241e98366)))) (q (q (q (w 0x3d416e45598db6 0x31c04047438556 0x2061d083a50c56 0xe8c0ce84a1015d) (w 0x2be07e864d074a 0x1a9258ecb1d0719 0x261a5a6c313061e 0x19345054b858cb2)) (q (w 0x22a41a981011266 0xe941d1851d1012 0x2d045c24b9b8a02 0x2e6c45f86470cb2) (w 0xaac1d383a50a02 0xd843a14b418c52 0x2eee2738482973b 0x2f061a981970721))) (q (q (w 0x15425e1c4210029 0x18a45234bcf8b22 0x244085817e948f 0x17043524bd78022) (w 0xee42a745c18d42 0xe8c2508b7a97bb 0xb125efc64d074a 0x2d7a5f4c2ab0c52)) (q (w 0x22925afc64106aa 0xbdc42a445b88b6 0x2b9c5dc886a97df 0x190432a86210c4a) (w 0x2e32573c891093e 0x1ba430b867b14d2 0x7ac3a88a0d0aa6 0x1f2c18280fd16f6)))))) (q (q (q (q (q (w 0x21fc32083a50746 0x22ec30f8387093e 0xee4312886b0c42 0x153a182c623114a) (w 0x292424186170cf6 0xee418284b101be 0x189445d88a510d6 0x2b9c30f86210c46)) (q (w 0xc74162430590fe 0x1904182865494d3 0x2aea182c87f093e 0x262416e4abb8c66) (w 0x2b9e3178ade9313 0x2ee632085ed0ca9 0x130e33284c302a1 0x29d631780d914e9))) (q (q (w 0xf9a182c3051151 0x188c5174bf18872 0x2fd64ef88a897e7 0x14840a88aab0029) (w 0x2aae3308011097e 0x2fde26084bb0909 0x183c45f8aab1699 0x15344488a4916be)) (q (w 0xc3416a868505f2 0x22d426181510622 0x2fdc31088bb0022 0x187c312886b01be) (w 0x13dc30989b48623 0x22ec435831114ea 0x229451786210c4a 0x1952188c8a50962)))) (q (q (q (w 0x1444886410f0e 0xc4440485091276 0x4d4454849f17ea 0xc1443f864100de) (w 0x17c410c8a50800b 0xe8c07e8baf1232 0x4d645484ab074a 0x14c04980710739)) (q (w 0x1eb403f813f053e 0x69c40481610fd6 0x60c0c88b8f033a 0x4d400888b51056) (w 0x21aa038c2f710aa 0x1c63e58071029e 0x22ec4358be717dd 0x141c3108625117e))) (q (q (w 0x1c428088a9175e 0x2dfc45240718f96 0x5dc09fc62f026b 0x5da0a7c4ab0c82) (w 0x143e584ab0c82 0x1834506416190fe 0x2154555871103d6 0x8644e488090696)) (q (w 0x21ac41682dd0246 0x1c6c37482df114a 0x17c43118625117e 0x2f7c5d78b5f0ea2) (w 0x53c0b088a901fa 0x12ac03888910352 0x22d418280050f96 0x1643f864100de))))) (q (q (q (q (w 0x13045d28bcb0f95 0xc3412b81510682 0x13a426186870d06 0x2202038c3870c5e) (w 0x53e32083a50746 0xee40b0c3cb07c5 0x12bc02a85731162 0x22dc1aa814f0f96)) (q (w 0x1c435786b9117e 0x22b443f806f0022 0x3045d64071800a 0x126c09587cb0ea2) (w 0x5fc29f80eb0216 0xdb404284bf037a 0xaac31281510296 0x21ac18b830d157e))) (q (q (w 0x224435e89af0d0e 0x20ac274862f00e2 0x14456887f116a 0x1bc00884c30fd6) (w 0x4ae3168b4a80e3 0x22940bbc49d132d 0x21fa038c87f00e2 0x10345e1417782ee)) (q (w 0xa7e34185450a7e 0x202408580550265 0x224445f835504ba 0x184c14f86bd0d5e) (w 0x3645fb84851692 0x5dc452862f095e 0x190403788b50382 0x22b403884f110fe)))) (q (q (q (w 0x2e1c0a74177800a 0x22fa12ec6bd0d5e 0xd5443588a51392 0x2ebc0a789690c46) (w 0x53e12e84a30c82 0x2f2c14fc6130d0d 0x224419c86550c3e 0x1f2c251825d029e)) (q (w 0x190403884f102ee 0x1c600288ad10fe 0x53e35e81c90a7d 0x2f52038c0711151) (w 0x1a3c55a8809036e 0x12ec25f88bb070e 0xd4c1928b8882ef 0x2f4414683910726))) (q (q (w 0x1acc22888b70f5a 0x12ec25f853f0a7a 0x24044ca882c860b 0x6dc0e088090fd6) (w 0xb1405a8aba8623 0xc4418287231386 0x253443582ab063e 0x22fc32a849d114a)) (q (w 0x22ec310864102ee 0x22a45cb84bb0982 0x2f6445d86210c82 0x22ca0bbc8bb0c42) (w 0x202455a88bf1382 0x15445a80450216 0x37c22d43058966 0x21ac1828133016a))))))))) (q (q (q (q (q (q (q (q (w 0xe841d185011682 0x52182c4b300aa 0x2f5c02080871382 0x3640a68151061e) (w 0x15445a89df114a 0x24445483050966 0x5465c887cb0022 0xe2c0f1827d0455)) (q (w 0x1c4c4e187210586 0xc7c49982ff0e2a 0xe1c31082bf0556 0x113c45b430586a6) (w 0xbec42a857707ca 0x42c404830510d6 0x54409980450086 0x24402a84b31152))) (q (q (w 0x4445d8b910f96 0x14456807102ee 0xb12021c87f00de 0x37c19940918556) (w 0x12fc4f241518966 0x14fc22188b282ef 0x5dc0a684eb122e 0x21ac45388bf0d6e)) (q (w 0x42c17c88a91012 0x4445a81510266 0x53625980550392 0x18840a8cba31365) (w 0x22445c9814d114a 0x22ec00288ad0086 0x1643f806f00e2 0x2292021c4430a79)))) (q (q (q (w 0x1be25688a91702 0x17a2038c18f0719 0x12cc3e5414d854a 0x54443f406f80de) (w 0x37c5b441518c46 0x1bc0a888a5060b 0x119401e83ac861f 0x2dbc506802307ba)) (q (w 0x20ac22787ed0772 0xc3c3e58641026a 0x4d631a887f00de 0x185c4a681511149) (w 0x265a0a8c13500de 0x21fc0a887cb13aa 0x18d409a8617179a 0x5462328484826b))) (q (q (w 0x21fc09a83eb1365 0xc3e00a8706826b 0xc3a199c5911625 0xd54503430f916a) (w 0x119402d83ac8743 0x2b6c4ea8abb0f96 0x1fb41dc83dd007a 0x20a222dc44f1056)) (q (w 0x116c5e444bf80b6 0x168a09ac06f026a 0x7ac5db445b84b2 0xbec5db44c38aaa) (w 0x2aea383c135116e 0x15242aa478788ca 0x1f2c25489b29103 0x245e43f86230e0e))))) (q (q (q (q (w 0x224412e8613135d 0xfac0cd88bb0902 0x1ba432a811f0c42 0x128c07e8b7b0ea2) (w 0x2d407287eb1152 0x97632083a50746 0x2d2427386171435 0xee412e84831576)) (q (w 0x1c1c3e58917114a 0x1bc43f88b50c6a 0x146c29e4135826a 0xfae35e89ae84bb) (w 0x2faa383c62d154d 0xe2a45ac87f026a 0x18bc5b6491786aa 0x145433384c49233))) (q (q (w 0x108421186a69267 0x253623189329277 0xee44cac3c707b9 0x136c18785731162) (w 0x210442a49af89ce 0x22c425185750f96 0xf72420c3c71152 0xc3c42089c18772)) (q (w 0x26bc45b84e709b6 0x20619580809083 0xc3a420c8411791 0x101426e89af886e) (w 0x10dc26f830e9393 0x101426380810fd6 0x26ba040c9c91176 0x101404088a509b6)))) (q (q (q (w 0x22a2040c2ab1082 0x1fac448831d0622 0xaac32081c10392 0x27543e5484190d6) (w 0x10dc29e8841135f 0x22f2420c86b0102 0x22a44e4c1011416 0x146c28c8809117e)) (q (w 0xe941d188410a02 0x2722420c86b0c82 0x272632083a50746 0xe7c4f2c05507cd) (w 0x110c1d980dd019e 0x20428b830f0932 0x1bc09a884110d6 0x22d425187cb10fe))) (q (q (w 0x1adc0e48a929417 0x2e6c28a8891061e 0x282c40489c9117e 0x21ac04084a30f96) (w 0x1bc09a88b51082 0x2026454850110fe 0x12044e4c6130d05 0x282e3178403080e)) (q (w 0x2776187846313b9 0xcac3f580d9135d 0x1b6c05a8709058a 0x13143018657090a) (w 0x18941d383a508c6 0xeb422189e4935f 0x120c23287cb01ba 0x18cc1df898113aa)))))) (q (q (q (q (q (w 0x202441589af061e 0xaac45a80811082 0x1904037813510d6 0x153a415c00510fe) (w 0xc7418849af8c2e 0x53c29e87eb1122 0x12643e5844301b2 0x20415586410946)) (q (w 0x20ac45d89dd1152 0x20400288411012 0x1bc09a886b116a 0x1645a8bc910fe) (w 0xb72037c3231489 0x33c1cf408186aa 0xc4618f82c2826b 0x24b2191c4a70e19))) (q (q (w 0x2721cfc50706aa 0x1c1a226c44d00e6 0x179a24cc661067a 0x144e344a78872) (w 0x17a421185e08e1b 0x145da88ac9013 0x15242a7482b90fe 0x22c4448c3b91083)) (q (w 0x16444a388550aea 0x190432a86211176 0x1445684ab10fe 0x2fac4c988a50c6e) (w 0x1445684ab10fe 0xf841e388b0916b 0x14d402584330ae6 0x247437487570246)))) (q (q (q (w 0x22a45ef80fd0ea2 0x13cc18787eb033a 0x22ec26384e109ee 0x188c45283b91056) (w 0x22d445b84ab0e1a 0x264e00288ad10fe 0x4fc5e286170985 0x21ac320882b1176)) (q (w 0x188c45283b90c4a 0x21fc45a88b70e1a 0x2bc454413f9326 0x4fc05a80e50fd6) (w 0x188c31288a510d6 0x14456887f0e1a 0x4fe0f18552815f 0x2aea261c5b90bc1))) (q (q (w 0xf24011870d826a 0x154c1ee83e70c2e 0x20ae25883b90a9e 0xe3245ac3c707c9) (w 0x15409a49938346 0x185c1f18abb0046 0x20ac2a78553083e 0x1c3209ac3b90962)) (q (w 0x108c02a805b124a 0x12c41ee83e30842 0x7cc50644238772 0x2924306806500b6) (w 0x107c49286a107ce 0x198421184270852 0x4d42cf83b90962 0x10ec1f344238c5e))))) (q (q (q (q (w 0x296c0d087ad00c2 0x4d433d8423117e 0x131c1d283a30772 0x1fac45484b10c5e) (w 0x13cc270830f09ee 0x2bc3e58005115a 0x4d600288ad1742 0xc3e0028ba11159)) (q (w 0x19521d1c0dd1279 0x188443f8641061e 0x14c209ac1351176 0x24ec2f2430f8a12) (w 0x22b409a8bbe8847 0x4d643f8641000a 0x2294182c4b10609 0x22b424f8bb08e1b))) (q (q (w 0x188c38647ad800a 0x1f2c43f86410caa 0x14456849f015e 0x22a409a87ad10d6) (w 0x2be1778242800b 0x185c2aa828f0a9d 0x18944e941358c0e 0x18941c042438c7e)) (q (w 0xbd412188a50c7e 0x22a400282ef10d6 0xa3e31f89688487 0x33c3c34381893e) (w 0x1eb634089ae8e1b 0x123f5c63f1151 0x1fac121849b015e 0x90e35c899e815f)))) (q (q (q (w 0x19842c886ad0d05 0x18fc4b8482b8c5a 0x22b603283e690ff 0x18bc24048bf889e) (w 0x1abc49a492589d2 0x9440f9493d89d2 0x119c0a180b2938f 0x277624d896893ab)) (q (w 0x251a522c65114c5 0x22dc42a8a5b8b22 0xba2531c5730aea 0x229253ac65106fa) (w 0x188431188bb14c6 0x298e4ee886b172e 0x22de2bb896d116d 0x152445b82ed10a9))) (q (q (w 0x188431188bb114a 0x21ac24d86550c3e 0x1453188b113ba 0x24bc16f47eb8fd6) (w 0x3c00c875490ab 0x1d52435c8cb002a 0x1d52452c0cd01b6 0x285a45bc0cb01ae)) (q (w 0x19644fb869b0a5a 0x9b42e1452d86aa 0x10a401e83ce9177 0x159a4fbc3dd07ce) (w 0x12d41f64a638c9e 0x194c5184aa78802 0x2aae01681f29463 0xb7255ac54910d9))))))) (q (q (q (q (q (q (w 0x1b3a56dc5f10bd6 0x1d12589c0bd0192 0x643bf4745899e 0x2d063ec800f002a) (w 0x2d2e23280d50da1 0x184c30786af0271 0x10dc2218014969b 0x2d0e1ba8b4296bf)) (q (w 0x3f4326892f05b9 0x8fa5b4c91d0e26 0x1a0c12b8b6d8616 0x3c58d4b818d0e) (w 0x127c29848f591ea 0x2e1e0c28b8a9637 0x26025c4c63f1731 0x141c4f8498189ce))) (q (q (w 0x75c1884b8b86aa 0x2aba188c62903a6 0x1d3c3cd86550bda 0x17bc32a4aaf8c76) (w 0x2abc5c8c493171f 0x2abe28884a30c76 0x1e06028828b0f01 0x2a3a557c0f7155d)) (q (w 0x1cbc3b74a8f840e 0x211c4b6882e8e5f 0x20ca3b7c6210c46 0x131c338496d8c7e) (w 0x18d43b786548ce3 0x15d441d854912da 0xbb440c85771086 0x2e4e386871e92db)))) (q (q (q (w 0x20cc25182ef0f7d 0x2e6e24f88329733 0x124a4b6cb9912d9 0x1644423497d92fa) (w 0x1440924b998c42 0x2e8e007871e9743 0x2d9a459c8b30032 0x210a5d2c1eb0b22)) (q (w 0x2ec635c8bad8aee 0x1c7a4ebc51d13ad 0x2ed600780150032 0x7bc2d98333047d) (w 0x16442a885df059e 0x210c41d844f0a92 0x20645d885770aea 0x18c441f81d105f6))) (q (q (w 0x28345bf882e976f 0x15cc41d854903d6 0x210c3208bb11032 0x1efc4b688210d72) (w 0x3f44194bb1976e 0x19040eb81d505be 0x2edc5d487be977f 0x4625d4c96d1042)) (q (w 0x47c24980b508b2 0x151429d81830a02 0x2fb441d4bc389d2 0x210c2bb85731032) (w 0x128c07e8bc3089e 0x190431884ad1066 0x2efc38c874f0dce 0x20845db87bf1762))))) (q (q (q (q (w 0x2ea65d4882f12da 0x28325d8c1ef1451 0x15243b74bb78c2e 0x18c432a85751076) (w 0x2eb44b688210c82 0x16bc3278a5c8edf 0x20644a3882e975b 0x19543b786231732)) (q (w 0x2e6c4b688210c82 0x20ba3b7cba9106e 0x152432a8a0d0c46 0x206441d81eb1736) (w 0x208432085770ae6 0x20dc3b7884312da 0x545d1476f9752 0x1dbc5ed8846928f))) (q (q (w 0x20ba5ccc96d1042 0x188432080df13a6 0x25b4410876f108e 0x2e8e32786a49737) (w 0x211c310864113a5 0x2ea64b688210ede 0x20ec3c584bf1725 0x20fc2ba8ac51727)) (q (w 0x12bc31b8b9b0ede 0x2e6441b8ba9105e 0x1952562c2fb1032 0x2b143df8b998946) (w 0x1dbc42386210c82 0x1dbe419896d1042 0x1f8a4b6c2011629 0x2d406c82c90656)))) (q (q (q (w 0x207431481d303ae 0x12c455d42c98ede 0x20bc4e182c9158b 0x2074314873b08b2) (w 0x7660eb81d90ede 0x1952164c0150e3d 0x2c563b7881d0c52 0x7643df8b9b8946)) (q (w 0x2ea63198bc483b3 0x2aea5dfc191061d 0x1dbc40e8629172e 0x1dbc188881c9787) (w 0x129e2da84a68623 0x28342c981ed0591 0x118c30b883f0bd2 0x251a164c4a708ca))) (q (q (w 0x1ad425382c9088a 0x1194231883f054a 0x251e1e5856c8593 0x28340f6871f040a) (w 0xb2442185731076 0xb26307861708ca 0xb245e180b5058d 0x74c0eb8311104a)) (q (w 0x212c3b7881d0c52 0x1ad458042c98cb2 0xee42a4854f0b2a 0x210c32785af0c66) (w 0x20942ba85771076 0x74416488190622 0x19644258657107e 0x7664e1882f03b2)))))) (q (q (q (q (q (w 0x37438f804112d5 0x5f40bf8133014a 0x20dc0db851d00ca 0xbfc4b4849b093e) (w 0x20744128a2d1096 0x2e6c3df882f0ede 0x1ff40758b790696 0x1c5441082df0202)) (q (w 0xb260eb81d503b2 0x7cc06e80230265 0xee4506854f0b2a 0x20ec25885490c66) (w 0x20642bb88430aea 0x1ff416482fd036a 0x208416f810101d6 0x20bc3b781d703aa))) (q (q (w 0x2e6c3df81d90e2a 0x15d45c9883683b3 0x210c4b4849b093e 0x76417a88190aee) (w 0x1dbc40e8b9b0f7e 0x101c2a741d9905e 0x76424e8b148593 0xc46259899a83b3)) (q (w 0x20ee3b789691039 0x12bc4eb499b893a 0x28b44258971106e 0x266c41781d9108e) (w 0x1ff43b7881d0c4a 0x75c0ea82df0202 0x146c28b8bb493af 0x13a42a2853f1416)))) (q (q (q (w 0x2afa580c83f095e 0x127c41d4b158b6e 0x6d458088371077 0x4043fe89d7104a) (w 0x20bc0eb81d505be 0x6d60ec88471336 0x1af44ebc971106d 0x207431281d9108e)) (q (w 0xa445454b798ede 0x212c35789d69517 0x6d45bc8825145a 0x18940ec884703aa) (w 0x6d63df876f103a 0x127c41b83b91691 0x76442386550936 0x2074312899b105e))) (q (q (w 0xa7c08c41d58ede 0x46631784af09d2 0x270c2bf80b503a9 0x20740e981b50e2a) (w 0x10842a241b58ede 0x540e4814f03ab 0x249418e840d104a 0x184c331871f0fc6)) (q (w 0x1a1c06e80d9019e 0x20fc18b811916e6 0x12bc317876f103a 0xd6c1c6411989d2) (w 0x145441f88b2853f 0x2d0c388842d0b3a 0x263c49a825706ea 0x18bc41f81d10ca2))))) (q (q (q (q (w 0x6dc58041d189d2 0x151422887a48e3f 0x1ff414f81830326 0x20940e8884b0e3e) (w 0xb0c4e1872305e6 0x20dc25784e90232 0x211c0e981d71076 0x18944cd882f03b2)) (q (w 0x20843df876f103a 0xbd440c4119836a 0x211c35c88430aee 0x6d441087bf03b2) (w 0xffc26c41198232 0x189408c89d6836b 0x2c6a08cc76f103a 0x2e620e8c5070352))) (q (q (w 0x1dbc40e81d38c4a 0x12b42a241198232 0x17e451241d7889e 0x2a3a0ecc50b082e) (w 0x26bc56f44d98ca6 0x1c7e1df859d0962 0x466419863f0231 0x13c43b7c1c10621)) (q (w 0x1efe31d89688f4b 0x1ce2057c0af0f95 0xe9c2a34739874e 0x1046208845a8a8f) (w 0x2eb222dc6b11495 0x37c45247cb8d5a 0x1c36258870c8fc7 0x1e2a3f6c4ad0fd9)))) (q (q (q (w 0x193c566478b8966 0x20663198b6e8ffb 0xcca40ec4051415 0x12cc25f43338c5a) (w 0xfae31883ea897f 0x2a9a24cc6ad0931 0x12b43ca48218af6 0x2096326882c8f2b)) (q (w 0x2dea1c4c1890711 0x193c154482d8c9a 0x1e060d287808553 0x2152417c631162d) (w 0x19144be48338c9a 0x20ee3238b8a906f 0x149629283f90a4d 0x149e2b5860d0add))) (q (q (w 0x291a154c3f50551 0x2fc05b43f58c8e 0x184c4c540b78232 0x15ae343868915d6) (w 0x15be072833d09ee 0x285241fc01915e9 0x103434448438d5e 0x1c4c48e8832908f)) (q (w 0x1cf6328873c9067 0x17f433a897b08e9 0x48223ac6270bf6 0x1ac45d1412181fa) (w 0x194430e484b8cc2 0xcec34448558cc2 0x12b429d433b8b32 0x3c424948a5889e)))))))) (q (q (q (q (q (q (q (w 0x13ac0e285449167 0x71635f844f095a 0x1212073c0e7163d 0x39c244897b87a6) (w 0x143428488de92fb 0x203428388169317 0x1904447498b9316 0x1904442499b8c76)) (q (w 0x16f435549d78c7e 0x1e8c0d087e09417 0x62c0ca87a08f47 0x18a429641958f46) (w 0x14fa296c2ab063e 0x69414341d583aa 0x9d412a8b6c850f 0x5f44cc816702d2))) (q (q (w 0xb6c01981048f47 0x2ee4349410585ba 0x291e546892c9333 0x1a0a525c6af0e79) (w 0x185c2444a8d8b3e 0xffc2984a8f8c0a 0x46413243ff8a66 0x4de08c813684cb)) (q (w 0x1b3a003c119000d 0x46436346cf8232 0x1b3608c86cc8d8f 0x1c12381c1190e05) (w 0x46437f47058232 0x1b2e08c86ca8dff 0x8ba4d1c1191345 0x46407c422f8232)))) (q (q (q (w 0x46608c8b1281f3 0x293a038c35b00e1 0x65c51c4a4f8bee 0x143434a85ed149e) (w 0x1bec0fd4aa786b6 0x3fc13185610d9a 0x14345868a2d0142 0xbd43e84acd8e26)) (q (w 0x21fc566852b120a 0x17b434b80af12d2 0x74109850d0d2a 0xd6c553838d0e42) (w 0x1b3a566cbc7032e 0x2ec0b881730062 0x5ca05dc0c502ae 0x46409d81710062))) (q (q (w 0x1d4c05d81b5017a 0x10641f686fd0dd6 0x15f4298853307fe 0x1ca43ad87210dde) (w 0x2b344b182c28063 0x143452786950bda 0x1c941c640bb86b6 0x2ee1ad81970176)) (q (w 0x2352062c87f10b5 0x14ac485413b97a6 0x78c43f85750276 0x65c0578031018a) (w 0x17b432e890f0d2e 0xd6c28686950cbe 0x1c8c4e182c3178e 0x293c0cb80bb071a))))) (q (q (q (q (w 0xd6c28686950bda 0x15245654031954e 0xc631d80308177 0x3163ce872b0719) (w 0xc60cb835b0062 0x55e0f286cd0de9 0x6400780150f05 0x11142ef417191c6)) (q (w 0x127c51241738b2e 0x16ec25b8b40836b 0x1ac43278b550e22 0x18c438e8959081e) (w 0x1ac43834419866a 0x1f52286c3350cc2 0x14343ed84190ae6 0x106422d89128833))) (q (q (w 0x17a220cc7d90f82 0x211a286c44f0b22 0x2c545aa457d8816 0x6340cc87e08cbb) (w 0x96412b816c831b 0x197e0ee874884b3 0x1d4c26b46cd8a4e 0x740ab44d78dfa)) (q (w 0xd0200ec2c3058a 0x299a0abc2310476 0x24844e184d5018e 0x1aae1ba86aa8463) (w 0x1f6315831d00f9 0xeec06e84b10905 0x120c01083de8dd7 0x3f416e46ef8776)))) (q (q (q (w 0x2ea37ac2ab0c9a 0x18cc5ee46fd8ca6 0x28aa2c1c5870b06 0x1964491458783ee) (w 0x1d4e4ef88ca8e93 0x12423ecc64f0d45 0x160c3a9484781fa 0x2aac2a7458391b2)) (q (w 0x193c5aa47538aa2 0x236631089709197 0x141c0d480fd1649 0x141c1cf849091c7) (w 0x17b449b8a4c921f 0x18ec1c886550e42 0x35c06583aa9247 0x20b24b1c1bf0266))) (q (q (w 0x18f44b44a6795ae 0x5ac0138168954f 0x5ae4ba838a804f 0x7e42d581191041) (w 0x261c1628673146a 0x270c4908a2b0d26 0x1c843918713126e 0x190c1aa82ab0716)) (q (w 0x46618f86590c56 0x19ca191c4cf0645 0x224c34b45ab8cb2 0x3f41aa839f125e) (w 0x72410c5070942 0x161c16282dd0142 0x28b403781f90556 0x1c6c32c8629063e)))))) (q (q (q (q (q (w 0x1e5c490879d0db2 0x285a037c3550e92 0xe7c487892f0aca 0xd5441084a10a0e) (w 0x25cc1c940a181fa 0x161e497889283f3 0x211a037c64300dd 0x44453746438a0e)) (q (w 0x14f23a4c4650572 0x3ec367484788a2 0xc6433946cf81e2 0xa241c5465b8cb6) (w 0x243e22885409127 0x1be60fd86cb0df1 0x1c0e1ac834f0e05 0x1424080892f1049))) (q (q (w 0x28ac10a82c2904b 0x1cac38d86d90716 0x41400386de842b 0x41615c8a6c800f) (w 0x292a36fc04102f5 0x1fc1e749738a3a 0x25d61f0809b0856 0xf72425c3711095)) (q (w 0x1543b04a4b889e 0x29be330812a94db 0x15b20f4c4b303d1 0x16a434b4aab8416) (w 0x16bc2a48a629597 0x2b3632882e894c7 0x160c1b5882706e9 0x16442a94ad7959a)))) (q (q (q (w 0xd341ab86fe95bf 0x2284537889e869b 0x21e4415887686af 0xc2c4d24a6f90f6) (w 0x93c3068a83142a 0x18b456f854f03b6 0x160c33087070b22 0x2bae2598b76934b)) (q (w 0x1b6a4e3c029138d 0x16bc3ec42ad855a 0x193c2a48b028db7 0x19441b586a495eb) (w 0x2c0e308854e9603 0x2c3632785bd1085 0x2102589c59f03e5 0x2c5643a89410c5a))) (q (q (w 0x8fa489c5831225 0x160c4f5423f8b06 0xd9e2c1836693d7 0x286a198c5830661) (w 0x160c4af4a1b8b06 0xdd62c1837492bf 0x287255fc583157d 0x160c5644a1d8b06)) (q (w 0x3e2c1800e9593 0x52126c5830499 0x160c00c40158b06 0x6e62c181b88033) (w 0x20ba574c58315d1 0x160c587482f8b06 0xa862c182a0961f 0x2e0255cc5831571))))) (q (q (q (q (w 0x160c5a14b178b06 0x2c962c18b5e963f 0x20fa3d1c5830f45 0x160c355483f8b06) (w 0x1b362c186cc8d57 0x197232fc5830cbd 0x212c43a45838b06 0x1976401886910f6)) (q (w 0x25543e981bd0f79 0x255600787849097 0x2d0e00780190ef5 0x1df25aac0190ec1) (w 0x2d7e0078019002a 0x2db635b86b511c9 0x255600c801512a9 0x2dbe0f385950aa5))) (q (q (w 0x2dce00780190e81 0x28745bbc37f1729 0x2dee1bf823e96f3 0xb0a33bc31f0ced) (w 0x545aa4b818bf6 0x9041c54b55801e 0x19d200ec2c3003a 0x1944c842419702)) (q (w 0x13b45a04b818966 0x1c442de85bb162e 0x19843e0864f1086 0x12cc45f4b8b8d5e) (w 0x269635689a4917f 0x282e327837f1415 0x255a4dec9bd0fcd 0x22024abc6ad16f2)))) (q (q (q (w 0x5a25bcc63503d6 0xa7411f4b938156 0x3dc5c34b998526 0x211e2598846970f) (w 0xdce1bc8373047d 0xf3c21384290d41 0x297421685229737 0x9b450e4ba38e22)) (q (w 0x11140b986850bd2 0x22720b9c6310b2e 0x122136c51f0a42 0x6a042c1ff010a) (w 0x6e0078019002a 0x1a1a0ffc13d0f45 0x1782342c631143a 0x2dca3d1c5af053a))) (q (q (w 0x545a14b73802a 0xcc4550823e9687 0x2eb613081fa9543 0x2ab25dac86d0ef9) (w 0x7fa5e1c2a513ee 0xebc5da41ff820e 0x16a62d48692976b 0x2ea0ffc01703fd)) (q (w 0x2ee3298ab50b0a 0x2f1635c843d0a81 0x4ac2c8862d1605 0x2f2e3ee87db1793) (w 0xe725e6c4330a65 0x16142b44bd18542 0x154c208802e97ab 0x28a60f38a28805f))))))) (q (q (q (q (q (q (w 0x2f125ebc5b30ad1 0x51c0464bc58a36 0x2f6635c812a811b 0xf9a5efc59f047d) (w 0x17ec3494be78762 0x137c27780188bf7 0x1b7e02286de97d7 0x210a5f7c2630d25)) (q (w 0x154a2ddc5bb0c9e 0x149a421c593076a 0xef42a94bf58b4a 0x1b6400e4bf783da) (w 0x41c3b1401d8e56 0x7d416f4bf98216 0x8be130822e97f7 0x113c5c089eb117d))) (q (q (w 0xd36363834c84c3 0x2ec1bcc37905d1 0x11242a248bf8406 0x2ff60c7811e9703) (w 0x2fd25ffc58510d9 0xa4411f4bf58786 0x194c45f42918536 0x20615580808537)) (q (w 0x18b45ec8611179d 0x30062cf8984917f 0x8fa601c3751745 0xba430c82b717ae) (w 0x20fa602c65306e6 0x2f24331843d0892 0x22fe5ec88bf1156 0x16741da8b030d05)))) (q (q (q (w 0x18c4ba4b038c5a 0x25b41988ae892eb 0x2ba607b8bfc92db 0x2ff628f85211685) (w 0x2c5a603c3310d0d 0x1c445c58b0d09ba 0x124a5c5c7c10cc2 0xf0c5284a339466)) (q (w 0x29462b4856703ea 0x1c4222dc45b1225 0x302633086a3085a 0x2e8236bc1a70dad) (w 0x30045644c0b834e 0x2b26388837f143a 0x244a600c5b10a4d 0x18c5454c0d8b32))) (q (q (w 0x1f2c2cc83749517 0x30460de8800981f 0x304e3e58c0d1309 0x149a60ac5b10bcd) (w 0x2c4c2aa4c1784ce 0x1782589c62d0a9e 0x2ae42d787cb181a 0xef40f88554981b)) (q (w 0x172e2e586909833 0x1d3c3ab879b0a5e 0x16942f0452f923a 0xed4404883e9837) (w 0x15442a786630542 0x7843168bce9013 0x15dc3fb483f83b6 0x18444044bcf8fce))))) (q (q (q (q (w 0x164431687070666 0x21942bb88fc9013 0x2afc2de88ca983b 0x12dc5d148cb88b6) (w 0x193c22d894b0e22 0x16f42b44c1f8c5a 0x2afc15089aa9843 0x23b42c88707065a)) (q (w 0x26ae330883d0aee 0x23c44d582fd10bd 0x30962bb87da9847 0x15dc4274c278f86) (w 0xbf43e04c2990ee 0x2e9631a8ba49857 0x30b642f857711d9 0x30be1de81ed1101))) (q (q (w 0x1f6a618c3ab1569 0x4da619c7c11012 0x15b2036c15d00da 0x2024445413797aa) (w 0x20fc4224bd59046 0x2f4261ac577107f 0xbac428436786ce 0x30de330870697a3)) (q (w 0x2f5261cc44f13dd 0x1e341604bd585e2 0x30f619982a09877 0x178433185b11139) (w 0x93c124857d0e0e 0x15242a887530a9e 0x227c44d862d0b22 0x15f610985770aea)))) (q (q (q (w 0x1e8a600c3c71801 0x197c61047a38b32 0x289a32fc64f047e 0x10e460a4a27876a) (w 0x308621c85de982b 0x8fc44e8c3f8b66 0x209c38383330cc6 0xf4460b4c418b22)) (q (w 0x28742d985df0bc2 0x2ec42a783b51882 0x209c2ba889b0a92 0x8fa60bc5910c62) (w 0x92c2f04c418b32 0x16c45f04c438b32 0x311621c895497c3 0x293a623c5b90bbd))) (q (q (w 0x139434547938f26 0x7d45fa44e58cc6 0x2dee1bb8b7a9893 0x18443328b05047d) (w 0x2c7c2de83309897 0x19945ef4c4d867e 0x167427c868297bf 0x313e399870289f3)) (q (w 0x1a22026c04d0245 0x2f7e198868717be 0xde2628c30b0681 0xaac03e4379840e) (w 0x31562de84d898a7 0xef4099802b0aa9 0x1e4c51c4c5780b6 0xde632983788f27)))))) (q (q (q (q (q (w 0x2c605884c108d1 0x11a615b8a31062a 0xaac1aa816b0589 0x22de06c88b682d7) (w 0x25e22b7c6350add 0x1ae43d249798c76 0x211e0e388468f4b 0x3062040c6470101)) (q (w 0x1ae42864c198c6a 0x24631280908a1b 0x13e2582c6531609 0x12845df44f98c5a) (w 0x4862518120977f 0x2c52355c6510d55 0x12843214b158cde 0x29ee3148a7a8c87))) (q (q (w 0x19da59dc6291675 0x4404646778c52 0x9862598260811b 0x2f7a62cc6b51819) (w 0x189c3a24bdf8c5a 0x25f631b897c8e8b 0x8c223ac4d508e9 0x192c05042318c52)) (q (w 0x192e3268a328143 0x15f2519c64f1715 0x18ec4cc4b8b982e 0x291e16b8a469333) (w 0x2362132c58104c9 0xcac11845818c7e 0x7fe06581fe8463 0x28ca410c6471041)))) (q (q (q (w 0x1a3c5234a338d5e 0x1c445868b16948f 0x148428f8b40982f 0x20be1bb882e98b7) (w 0x310262ec1b7167d 0xcc434386890cca 0x31061e483e08663 0x1252345c6110d15)) (q (w 0x170a62fc2df0ac6 0x2141f28527084a 0x2161e582050092 0xc52212c72f0b59) (w 0x66c08f472f8292 0x318e0a0817c98c3 0xe32632c5191679 0x6a43dd47938f26))) (q (q (w 0x12dc3534c678346 0x5cc2f084fb04d2 0x16dc24c812b0b22 0x1ab43308707143a) (w 0x12662298a8a82e7 0x238227dc87f11d1 0x31a642e8a8b8aea 0x218254eca9d0f85)) (q (w 0x2392635c5730aea 0x23c2636c85d0aee 0x2002637c8650aea 0x206a638c8130aee) (w 0x16dc2ef4c35986a 0x5cc383844f143a 0x5ce2c886610d5a 0x31ce26e85170a7d))))) (q (q (q (q (w 0x1d4a12ec43704b9 0x93e2a48b67049e 0xdd263ac3cb0755 0x1e8e35687cb0f46) (w 0x1e8e3d181e10ff9 0x1694174834b0d2d 0x3ac2b685270c32 0x24dc51284930786)) (q (w 0x1ff62838653123a 0x8fa63bc87f10e5 0x2b663188a1d15b2 0x78442685af02b5) (w 0x3c1d7415b83ba 0x1a1a63cc0150032 0x21d2302c6110c0a 0x25a463dc8770ae6))) (q (q (w 0x31fe28a88f498fb 0x3c4494c929023d 0x125c08f40f188be 0x44c0888784892f) (w 0x2c4c0158b489903 0x15241dc8a0d095a 0x13842798b729907 0x34c23289ba990b)) (q (w 0x32261b58c08990f 0x140428385090cb9 0x11ce27b84728cbb 0x2ada645c8cb1295) (w 0xee45068b130056 0x120a55bc54909ee 0xf044028c8d8056 0xe7414a824c991f)))) (q (q (q (w 0x198445c8934849b 0xee443742958c5e 0xe7632a8625162a 0x18fc2ad88b993be) (w 0x2e4258ac577093e 0x3dc08f86e1123a 0x324624f863f0a12 0x2c54649c969109d)) (q (w 0x1d5258ac49f0c7e 0x3400987e509ee 0x15dc1ce4c95802e 0x2d8632a8b61192f) (w 0x21aa64cc08302fd 0x2d8264dc4dd09da 0x18fc2ad89df0946 0x277c64187ce993b))) (q (q (w 0x2c5658a8c9d0fa6 0x20da64ec269047d 0x149c48e89370b4a 0x1c2c29983c30eae) (w 0x30e4602470b8a0e 0xde42c24c398406 0x181430a856910da 0xde610186530d0e)) (q (w 0x5e60eb81791149 0x277c64fc96910dd 0x6a650c4a30c7e 0x1ff2651c4e109e6) (w 0x329e3ab8ca5971e 0x329a654c96910d1 0x312c0954ca78c7e 0x1de4263843313de)))))))))) (q (q (q (q (q (w 0x6a42838ca703a2 0x25a440f887310f6 0x80c32984a30c7e 0x18fc65447a38f46) (w 0x128c14749ef8946 0x1e8e3d189ee9897 0xf0c08f892713e9 0x18141bc886d01d6)) (q (w 0x141c65381d1098e 0x200c10184a310f6 0x25521bcc1a91922 0x1a1c20785210a3e) (w 0xde433089850e7a 0xde60d48c911006 0x17bc2e887fd0e8d 0x141c3bc863f0caa))) (q (q (w 0x18160d484a3194e 0x2554279859d1269 0x21ec39e85210a3e 0x200c1bc83170c0a) (w 0x21cc43b81a91922 0x1e8c1018ca11896 0xde6251863f1952 0x1714251863f1171)) (q (w 0x7b4402473d8ab6 0x4443c287478a92 0x28a432f47a38226 0x1e8c53a8619056e) (w 0x21cc0d48c911006 0x1b0c625886f103e 0xde410189df0e7a 0x128c31f8ca9162a)))) (q (q (q (w 0x13c43f743798c5a 0x2ffc2b4465f89d2 0x80c32981e10472 0x1ae440f8c388473) (w 0x5e627486b902f2 0x1e8c14d861b1031 0x21bc4b984e902f2 0x29820bcc9df1896)) (q (w 0x247455a86550786 0x200c07b8ae90dc2 0x128c31f8c4b02f2 0x2c54251863f1952) (w 0x5e658a82f106f2 0x193c357851d182d 0x25a4433429b8cc2 0x5e631f84a302f2))) (q (q (w 0xde608980570109 0x1d1c40c84651861 0x1f1c3e08ab50796 0x5e44ef87cf09d2) (w 0xd6c3c9461b962a 0x186c43f87d28e7b 0x5e60bc87c50c4a 0x262230dc4a31371)) (q (w 0x3f432687938e26 0x197c14d47a38946 0x2ba463088731006 0x207c25180fd171a) (w 0xf9a3fec9df1342 0x12b4493c3b908a2 0x69443987a9126b 0x48408f8b8d0096))))) (q (w 0x21a41aa87a30dc2 0x128c07e861b10de 0x12542a48a9a8243 0x19542f885ef05be) (w 0x1ff43708713123a 0x186c434887b0c9e 0x3f432689df0242 0x90c1790946))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,3456776133339973017135667135255494038388785156),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(14,589388334651804284785403324724320158236678),(15,515044718053547161499015979150),(18,118761216065669),(19,8117414157133615939717),(23,76171181955672715442585733),(24,4685909879624235917343),(31,113260906021007),(33,8302034753247350726816),(38,84628054184646193696653319),(54,3166850113202627106908418604445470220431294481),(55,314474553079777614694311190581),(56,11806488200064943775769),(62,11363577191111095369757),(64,11437553318590417379350),(66,5152326320369817107594989039321223),(70,68010157747890537482051728),(72,1387141674270367764),(80,314473646016451012195346997273),(87,548888),(88,14228807835),(91,14942159953224739758086),(93,9372026980360896495785),(98,1724914395572043808),(115,7859209291242790887558),(120,292182262275129476396125159443),(124,14647012062339038109700),(130,63475357754257671850197139),(139,100066162573463),(140,2576175535806559587752570792615984),(144,626467482428845619739913035796),(149,1153060609606951132),(154,950367285595668612),(155,76775866424604137023193254),(156,77380661420849020926410911),(157,117108995047510),(159,15839297573),(166,9445818463005819019433),(167,76472860125378542650794137),(168,9003002018649833898131),(169,544759509646406076895413289100),(171,864795044384989340),(173,132506654630014),(176,1040450274332835975),(181,314471831225602389870454898708),(184,1008926177124515936),(185,9408979020802975768738),(187,9445746396066468855963),(188,76473081297118850762326036),(198,711654505246302225),(202,711654512695975969),(218,12618144956902162448454),(220,76473450290566916352499857),(226,1085491219550183581),(232,106390158035981836829073433),(233,64877024944153),(234,9445746396616225054880),(235,9445818456959310536864),(236,520009949623907065356184682592640187359264),(242,1315075283132653572),(244,8301750989632757203089),(249,810742502202318980),(252,240188780772721979183956623392),(253,10847144907794660253702),(255,67103500276667713489936531),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(266,71946858883413538964472055771764768809),(272,100067437764742),(279,311992928795602618697113722910),(280,1878069769794920477),(283,77380144857956366622785709),(284,9372026980360896454819),(286,5213203264276220065956782671282351),(287,102266259734690),(288,940927521757207821935511511076),(289,1139543211977179324),(294,42540427918928269018182463084981125265),(295,9003074084488598683816),(300,8744747577974843482260),(302,8302025743848468381855),(304,9445818456955887550617),(306,63473212966842433723142138420552802348),(310,9408843892471847182400),(323,11806208974138261053457),(327,5906292789),(328,837766848812695697),(330,9445881522747256512685),(333,631425893596686128687860695199),(335,11806488200064943783967),(336,1085473625552068770),(340,9408924972109419520162),(342,1022575349041176426090307477557),(350,837769598330101906),(352,1387141674136010772),(356,1099002567919771844),(357,6198795141428650868776),(364,1396149973036613654),(368,6715326459403781218327),(386,120960574726297),(388,14020088509750529458235),(391,106389051208817217095598111),(392,9445818456959310102681),(401,4612122914324849532953),(408,633901773675301922482066571421),(409,1153060609002537147),(413,9445872508950931742893),(417,9298023808193998979227),(418,1135012671898681500),(420,287228385538451353318900097044),(422,2150098845719631791801134055735300),(427,77380661285711338512711744),(434,972894631594729605),(435,5192893603971370791764669741924511),(441,860288145685758111),(442,1148522920622260386),(444,628946084029518697589218992263),(445,114852565098911130903347229),(448,6510272565),(449,1144019871287656606),(450,126458804101254),(452,26296534901074886576562205),(455,96718751334932020552007711),(462,76471199449978166265446484),(463,103670074941846170930438166),(464,314474553190408538990576066592),(465,9002984002601855688837),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(482,1468229558850871302),(487,126457663250566),(501,9335178524913699397813),(502,15053020595190753755202),(504,923326993851793540),(506,38388006967726499579748405),(507,932334193106534532),(509,986377388634980484),(510,119860593524899),(511,12986944728738331992096),(520,138554573168781),(524,9408978994412616089624),(529,633902378027517763353822347440),(530,12064675088394053337134),(538,277330608654923736974124138512),(550,72845344589573134576918664),(557,1148557006153965730),(560,14757800630218742456338),(564,5071206585475893837494702375919799),(569,9445872506201683009693),(570,37782178872753091688767508),(577,990910679573102740),(581,9261364524272049627284),(584,12617996333166656798742),(587,232759326963731751916120752148),(588,8892118866382264983697),(595,1153061708514320560),(607,132506251894917),(609,9445818463005751771311),(619,2150173130585465956269840052797468),(620,130857387352239),(626,9335151509363181977757),(636,1153060609606656157),(637,1144037459111084119),(641,106390158035981287140098077),(645,7748752016770491319457928652120096),(646,139104395993264),(658,139653010940062),(659,130857387475110),(662,38388006895667805359087654),(663,6957180967699092880811407367176280),(675,26374619235),(681,15839297700),(684,2474746160557239841457292339200020),(693,633901773675207343042540773524),(695,1153060607123431581),(702,9445872482010211549225),(703,1387138925356941332),(704,8389402711),(705,631425893670518123384773517474),(706,1144046262788087982),(707,7769009664852241035361846418661398),(708,1144052860663316666),(711,1639371844329504812),(721,1135039063399170220),(723,14093884491596093440062),(724,115457101795695841719599151),(725,14020097521899197530172),(726,13503521126143398363182),(733,9408979015306290381007),(736,633902378359595187678180262094),(737,1144046262788145326),(741,115457101795695841719861329),(765,14093884494345342009395),(767,130568490055422470280331314),(770,38385170470281394692705084610718433305),(781,47832447229977),(801,103367843486942513972305945),(805,232759326963785807757710770198),(813,14020088509751603191861),(814,626452065303857769845063417908),(815,1139534415614607388),(822,100067639189659),(824,14020592970635370512500),(827,14020088505352482988085),(834,77380587633858429484122274),(836,1153060608667254972),(837,9335151509363719110844),(838,12618009843414641926169),(843,1720444884026638398),(844,1589840494832894014),(845,2576175539735826751410799137669158),(851,1153061708313116862),(852,113260906135695),(853,77078245444448234050519202),(867,1787965337157812228),(868,4612082381927397867549),(869,1769972931565568044),(870,8781690619463803961513),(871,15089828501747556081668),(872,7748447747163028619411),(873,126035128903311657187844116),(874,37782326460230224746815508),(875,84628386437713650757320721),(876,3547445),(877,9445881521099398504638),(878,9445881516150522241214),(879,8191250673024489439367),(882,3449113),(883,3514649),(884,3547417),(885,120960574496901),(886,3514653),(887,8117540287063663362181),(888,77380587633871626241056925),(889,3252517),(890,11437373172956055117849),(891,3186983),(892,262474118076930293647676858374),(894,130857387352233),(895,1783483730447679532),(896,14499618272979467206722),(897,14905541226988472623148),(898,1842030525603495980),(899,1153060609606951100),(901,4685647652923552451662458839629846),(902,14295441555),(904,9445881522749001416894),(905,3383607),(907,3137847),(909,3547447),(910,9408979022453853921468),(911,1139544860439191705),(917,3547457),(918,14093884498192089227295),(919,75565944255605904046964895),(920,3318087),(921,14942340130748496445506),(922,14647120165776485146642),(923,14610298737421724516418),(924,27381252195),(925,126035018231867610875183154),(926,2576153250165031459983562205552660),(927,3285353),(928,756685010740740136),(929,93696104730988573517668377),(930,126035128817741066922393660),(931,127007888580741),(932,959367336615452819),(933,2393564522011669832017055712542742),(934,3449175),(935,3514711),(937,9003074081739215569064),(938,954843394345042004),(940,240188780625111979652970348552),(941,3514721),(942,864771401797632064),(944,1134987379439861884),(945,1143994578694602878),(948,1080944183911415920),(951,9445818456959310078105),(952,80273342496854),(954,3481969),(955,9408830389920510238877),(956,12986944728738264907808),(957,819735405523927094),(958,1035908187637710950),(959,684627416702812184),(960,26598766387497142648471569),(961,1008886589873487968),(962,810728206269186100),(963,118761551200403),(964,990910679572783237),(965,1085494518890045575),(966,2531609),(967,15790975927630359339028),(969,15237542078022792175638),(970,9335065928322052685958),(977,1860034479021023257),(978,1139543211976663193),(982,9335151501116307964093),(991,8523546677),(997,1148557009375518910),(998,118761551691912),(1004,9445881521099197178046),(1009,815235655193903188),(1013,1777731),(1014,132506252386440),(1026,124259109470341),(1028,9445872508949119860898),(1036,123709823819986),(1038,9445872495206566863053),(1040,38387453493357689371549721),(1042,846844682201284956692020650015),(1044,1085491219751043205),(1045,140204713058524),(1046,103366404595866019574505497),(1047,42540468506039465743199196474737180831),(1049,124825059259460919339827222),(1051,945889557857576023181557948438),(1053,7748727257968783139535257269100566),(1055,16979878000),(1056,134156258173124),(1057,16174915748),(1059,1013431976714248337),(1061,869283245211238424),(1066,77078356151936474907336882),(1067,1040455772025577638),(1077,981901280825409620),(1078,1040455772025577641),(1087,7785422935),(1088,134155922342052),(1096,134156258173141),(1097,11806425149670295044141),(1102,981897982156210240),(1106,9445818456959444811989),(1107,4686035992508094652447),(1109,5192923329040604166977722955145372),(1110,972891881876037785),(1111,1153054011731747021),(1113,846786653651262990050518048787),(1114,1040450275138723976),(1115,707149264137011284),(1116,76471199449978166265446487),(1117,1144046262788145329),(1118,11437553330685045284895),(1119,5192923329040788688461655579107484),(1120,7859069664260307075112),(1125,9408979015304142626978),(1132,68727396376663),(1137,38386973832963681350451225),(1146,1080983771162443888),(1148,1144034165945630846),(1152,11806208974138932191261),(1153,123158187941952),(1154,123157516853302),(1155,131956831862838),(1156,7919566933),(1157,15034122329),(1158,15033114709),(1159,9445746397716004733073),(1160,14093884498192558907423),(1161,1148524020670759074),(1162,1720444882952806462),(1163,11806488200064943972400),(1164,1148557007496159389),(1165,3579060201952221798408),(1166,3383639),(1167,217896187293743957622208512008),(1168,3416445),(1169,38386863157002839190274080),(1170,9335065929974743187652),(1171,1013428677709537416),(1172,2393557092557860895820887300947988),(1173,945879886451055134943434170390),(1174,12655038443398636167190),(1175,12617996333166656643094),(1176,11437512784544503603222),(1177,9408852908469007302810),(1178,123709353500808),(1179,3383679),(1180,7822108621017824526366),(1181,1153061706366836926),(1182,1148557009039925461),(1183,9445881516150924902576),(1184,1067452076055724084),(1185,1067469668241768532),(1186,84116934918184),(1187,1108012517094113415),(1188,8389574744),(1189,9408979022452780179644),(1190,9408852908469007327386),(1191,3121473),(1192,633891797232867035849656270888),(1193,2271904730338006202848682145497134),(1194,981897982156111924),(1195,631425893485965129097560735903),(1196,1148557007965921461),(1197,2393564522011669832017055712854048),(1198,2576168112700718175857000131002400),(1199,633902378027486230457500319903),(1200,119307280056404),(1201,4381493223491685054086858595696774),(1202,119307280056406),(1203,2548021),(1204,7919566901),(1205,118761551609992),(1206,348491185552484634634762389217829207687325),(1207,977386682524008512),(1208,64878971461719),(1210,569515289445811290518714572945),(1211,11400380605617169367072),(1212,1720444885033402462),(1213,73752592523266994566897812),(1214,66498779337645340180627590),(1215,99510097608728),(1216,9003024536647971258573),(1217,14093884498194169970750),(1218,9445881522748867313852),(1219,14093884496543291547703),(1221,139648580722783),(1222,38388006850631808615448607),(1223,9408979022453115945148),(1224,1085491219751551112),(1225,11806353092076257116189),(1226,1040450275138724036),(1227,5906276407),(1228,14093884489945819103287),(1229,17047142519),(1230,9445881521099398504670),(1231,1153060609002799292),(1232,139104663273524),(1233,262470492037476332793191841836),(1234,1148557009375445188),(1235,9408924976506190790818),(1236,77078356138432821710004386),(1237,77380661434351021567295529),(1238,9445881522748665495727),(1239,134156258009284),(1240,9445872513898734166197),(1241,7785349175),(1242,9445872513898734067869),(1243,9002970490152766119957),(1244,5906030645),(1245,9335025395928627650708),(1246,6198831172421740118044),(1247,84116263829544),(1248,118761551691974),(1249,3416373),(1250,9445872508949925167261),(1251,98967322140813),(1252,9445872510601273245907),(1253,3514709),(1254,6641553030194527731764),(1255,7822144650911939199040),(1256,725163659089330240),(1257,64878971379797),(1258,8080475631340185878675),(1259,1491063),(1260,1153060609002946768),(1261,139104396099809),(1262,14563590197),(1263,712789),(1264,1148557008301629628),(1265,77380661308242536426627225),(1266,972891881875906695),(1267,9445872513899069612189),(1268,8892402623948336406704),(1269,77379554463061318557016224),(1270,9224371956933029240979),(1272,7748727257969557929808502066757654),(1273,689133764974657566),(1274,12618009847264073793558),(1275,1076486769275961540),(1276,3121461),(1277,37783433305389451108917273),(1278,11400650854583918886972),(1279,309521886338902304169849552916),(1280,972894631258988692),(1281,7969714099905612644497),(1282,11437553318590417354790),(1283,314474553190408538990710325280),(1284,14056941434712359321636),(1285,9408965504507206557855),(1286,15168348324),(1287,74357940935341590908985522),(1288,309521886338902304169849667620),(1289,549702807101422341259813699608),(1290,9445881522749001547998),(1291,38387896201690914952200230),(1292,5829855722268025618455),(1293,9298258023415256023236),(1294,1139514621721690274),(1295,9445881516149314142367),(1296,15385147574505182036028),(1297,11363716799950899028004),(1298,103367843486943064869191750),(1299,139104597328077),(1300,139103388934313),(1301,11437512784544503603238),(1302,11437553318590417379366),(1303,63778184683575),(1304,75566866777478066511241399),(1305,631425893596686128687994830872),(1306,14020097521899197399100),(1307,9335178530960543547549),(1308,287221736446443471758726266900),(1309,8523776088),(1310,1153054011731607725),(1311,12654903335411828588576),(1312,1148555905367113890),(1313,309521886338974364513270726688),(1314,9408965508355497320607),(1315,103670074928323276749135894),(1316,7969952822025031950489),(1317,1085491219751551172),(1318,1720444884831944766),(1319,1720444882952634419),(1320,40878588655868437895025695325323411478),(1321,9445881518350417797303),(1322,77078245480485829578571935),(1323,9224227824150620070042),(1324,11437373174605322436639),(1325,1139543211171553449),(1326,9445881522749001547966),(1327,103367511405016790554009622),(1329,140203907670214),(1330,66497856775239681491239059),(1331,56830784658962734433899197080849817622),(1332,93091568047714663261249556),(1333,75566940623001156706558099),(1334,9297848144166145523836),(1335,8117378109642684366900),(1336,7859137221553789517971),(1337,9408947493956987871391),(1339,93696104744499372399837215),(1340,9076897086833086128283),(1341,14020088513050473570349),(1342,9445872506202152796324),(1343,19647332212727234408218646),(1344,134155586871460),(1345,633902378211998707192077582498),(1346,1153054011731583152),(1347,9445881516151260635312),(1348,89620802109591),(1349,126458870366249),(1350,9445872513900345000109),(1351,1022438075987951764),(1352,14093884498192089145375),(1353,9445746396616225038496),(1354,9445872500154570481824),(1355,77379554463061318959366301),(1356,9408708777335394304030),(1358,126455112728600),(1359,9445746397715199426649),(1360,5131994375935777747448446611333268),(1361,131953609588777),(1362,16913170549),(1363,6912933941),(1364,1108012517093875847),(1365,9076838540037124972679),(1366,1153054011731746992),(1367,572004985794191385),(1368,131954280759337),(1369,8892371098751481217159),(1371,626467483203644915031332880541),(1372,9408924972108614082722),(1373,118761551708308),(1374,134156593676493),(1375,1139516821281816738),(1376,126455917215785),(1377,135255904018630),(1378,117112082473108),(1379,633902378027486212865582768290),(1380,5192928284428498160180622299250847),(1381,14093884491595489198127),(1382,9408695262138332397718),(1383,1148550411634270377),(1384,14094388902452215595070),(1385,84628054144112147782762501),(1386,9445872510600199241851),(1387,77075773310498890396647488),(1388,77380587498728999716487330),(1389,1396180210076278806),(1390,7969930302377627287687),(1391,139104395755684),(1392,14093884494345342009403),(1393,14093884496544365264951),(1394,1711506404651393084),(1395,1139529467276443853),(1397,9445818456959444320409),(1398,1720444882952659003),(1399,1157494381789184064),(1400,9445881516150925017278),(1401,134702322122836),(1402,140203907670182),(1403,9408965510005369061566),(1404,93696104699460626340372505),(1405,4949442797771027124376360593703044),(1406,8154420226473410658320),(1407,277331515939624790701357154348),(1408,9445881521098123124919),(1409,140754468700365),(1410,1085494518957400239),(1411,119860593524822),(1412,9408947493957323702462),(1413,7969952820926124441736),(1414,9408979015306290380975),(1415,77078097884006443927306402),(1416,15237582629114894598206),(1417,9335070422577039343748),(1419,633901773896676362166604251298),(1420,77380661402830224773333190),(1421,12986944728738600509472),(1422,292173496603584993957834391574),(1423,77380661434355418943291554),(1424,972891882010058887),(1425,15938423779432348647456),(1426,123709689569415),(1427,73752444949314404689027219),(1428,1144052860663341242),(1429,52292129844532700460974216),(1430,77380661420849022000152751),(1431,9445881522748665798861),(1432,604181540181999570305777287332),(1433,711616023815725079),(1434,1144046262788169902),(1435,53332018651161),(1436,7785472088),(1437,14020088513050138124341),(1438,9445746397715736682656),(1439,9445746394416597434527),(1440,981897982155882520),(1441,981897982156128310),(1442,1085491219751534728),(1443,76473782561672966145056988),(1444,9335065929974743072916),(1445,959366236768223379),(1446,9408979012006815711391),(1447,1153054009718317232),(1448,124259109249157),(1449,103367696007569365969592342),(1450,1135026966690889852),(1451,7785255666367503343748),(1452,131956831748136),(1453,16577495204),(1454,9003002020299101733012),(1455,1035947774888738918),(1456,76471199675161446168854612),(1457,1099010815397634221),(1458,106389051190802268360810527),(1459,134156258173092),(1460,124825059259460919809728537),(1461,7859128219301800099880),(1462,1157565304919687264),(1463,132504305901737),(1464,123709823819924),(1465,981897982156013608),(1466,8523849816),(1467,9445881516150320652447),(1468,127006747828393),(1469,1148522919883980959),(1470,7785349207),(1471,7919542297),(1472,77380144799410672119685280),(1473,9224480056519031406770),(1474,14093884498192558989367),(1475,84628054391823321830498329),(1476,6510272597),(1477,9445872508949051736105),(1478,84628386437726844896854036),(1479,7919566931),(1480,12618104422856315822102),(1481,66497856775238581576958099),(1482,9445881516150320775343),(1483,14563590260),(1484,1085469776657326242),(1485,77380661420849021262028934),(1486,93696437024583479422345241),(1487,68727396376661),(1488,84628054184646193696636945),(1489,633902378470275643323538981022),(1490,1139543212379513001),(1491,64878971363353),(1492,120960574963860),(1493,1153060609606779068),(1494,10847144917140509089798),(1495,7785340953),(1496,139103388999853),(1497,8389328951),(1498,59848580340443732211957862),(1499,14295916708),(1500,8255111223),(1501,8302007727800557535380),(1502,64877696294965),(1503,12986944727638752878617),(1504,11806353092075787255839),(1505,5192893615155299817389226427162793),(1506,76473450434699699634307231),(1507,64877696032793),(1508,1153060609002799300),(1509,77379369905517797554651160),(1510,12987449133546267672608),(1511,131952670900252),(1512,869294245159551016),(1513,15503892644),(1514,77380587377135657732145206),(1515,9076883578784056729766),(1516,1139548160853287132),(1517,68725987008567),(1518,134156258132181),(1519,9445872497402972487837),(1520,1108018014988288207),(1521,140203236540623),(1522,17114652879),(1523,118761215557701),(1524,11363757332347545362452),(1525,1013431426018943123),(1526,127007888679081),(1527,115457101795695838296924199),(1528,1085486271345229960),(1529,53332153114679),(1530,127004733988935),(1531,15839076485),(1532,9371662145907978174590),(1533,11437733491712570310678),(1534,9408843892471176093750),(1536,132506654990502),(1537,42540468506038256190311881628754133150),(1538,596756921153919078720158818454),(1539,633901773896676362165463302301),(1540,9445881522749001294014),(1541,84628386437713650757304337),(1542,77380661434357071432130722),(1543,77078356138431724748464290),(1544,8301904120267162320926),(1545,5192928284428424359698477186777250),(1546,1153054011261837488),(1548,15168086149),(1549,1153054011597127791),(1550,139654084231294),(1551,5192928284427944667770476016451742),(1552,1153054011731837135),(1553,77380587543771591650295910),(1554,131951596216344),(1555,131952670867480),(1556,131953476304948),(1557,106114214813720),(1558,131956831748198),(1559,134155922120837),(1561,77380587377135656591294488),(1562,16979919011),(1563,1153061709319905468),(1565,1265544484197007380),(1566,77380587593311189900599458),(1567,9445818463007362637999),(1568,936862535100989575),(1569,9445872508952139767981),(1570,8892312543159427432500),(1571,9445818463005819134127),(1572,127001042673703),(1573,5838905369),(1574,633902378470208070085325897885),(1575,2576128490155799620174094575067180),(1576,7084410015749225414812),(1577,11363577191111229612061),(1578,140203236188335),(1579,73752813897679187085541509),(1580,9408979020804250935458),(1581,9408843892469632532504),(1582,9445746394416597426329),(1583,56830784658967267942692812276455850006),(1585,67103463518288104782012566),(1586,9445881507353825239200),(1587,702645111263600673),(1588,126458870956128),(1589,16107503719),(1590,131956429095008),(1591,139653413142654),(1592,131952670916638),(1593,77380587521267891392741535),(1594,1040440926202380420),(1595,1008905280362831924),(1596,124809201172684),(1597,131956831846452),(1598,1080990366486675544),(1599,77077876451020516003250288),(1600,6752319066331931508788),(1601,9335092956520309489832),(1602,9335047913926496157736),(1603,1139529467276009619),(1604,77380661434359818600587447),(1605,77078356151939224357576866),(1606,8117540287062857785477),(1607,1017934476562047109),(1608,3579060181061500870676),(1609,810740299822989352),(1610,1139532212699037724),(1611,76471199449972667767750697),(1612,67103020796430335752716433),(1613,9335065932723455115348),(1614,860289795288826018),(1615,954862084968611924),(1617,9335047913926496059420),(1618,8377207149920770869201004862832727),(1619,874055489953817217254959022167),(1620,864790092421201984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609900,get4 s2609900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c4198c49106d 0x119437880e88ffb 0x13a440c84830c26 0x25ce1dc86bd095a) (w 0xf2c5d480d30f09 0x1fa452885270c1e 0x47c348819d0b4a 0x7d4374879b098e)) (q (w 0x192c3a8874f0a5e 0x25cc439865d0926 0x17b42f78549185e 0x193432a839d0be2) (w 0x4841c384a301fa 0x186c4ef89a110de 0x2a623a8c55b02f2 0x25540ce8c091922))) (q (q (w 0x13a427084f310e6 0x193c48c8c8b0fd2 0x26843a8887b0d62 0x48430d886f103e) (w 0x128c5b0817913be 0x5e4326855b13be 0x1d460698a648243 0x3f448e89370ff9)) (q (w 0x2b5434a47fd8a0e 0x1c6c1a4879d062e 0xc6c144816a8693 0x5e416b83008513) (w 0x31cc54a8b408603 0x14ac3de884b167e 0xd841a446958d7a 0x126c34a88bd0a22)))) (q (q (q (w 0x13a464587df0caa 0x18bc3e0864d0d7a 0x18940bc89df0f9e 0xc0618081210f8a) (w 0xc043e9849f1371 0x4860bc81210f8a 0x5e631784f7180d 0x2c1430b897b151d)) (q (w 0x194c317896d0662 0x19140e9430189ee 0xd2632286548663 0x13a434ac6131031) (w 0xd2631283489097 0xff400a80190751 0x32921e0c3c1077e 0x1e5245ec6450406))) (q (q (w 0x8e611c84ad06f2 0x26ec1e5861710d9 0x8e21bcc4ad0f2a 0x2abc401868f016a) (w 0x277c43788690473 0x1914090855b16c2 0xcc4251886713be 0x2d8427488be8f2b)) (q (w 0x128c322855b0f2a 0x1e564ef833110de 0x277c437881f06f1 0x48405a855b16c2) (w 0xcc425188670c8a 0x7421bcc79513be 0x80c653860502b2 0x277c43b8b610946))))) (q (q (q (q (w 0x1e5625186450ab6 0x74421984c71155 0x128c45e87570ef2 0x1e545b081a90a0e) (w 0x1914090855b0fd2 0x21cc251886713be 0x1e56198886906f2 0xc5c34386131751)) (q (w 0x48405a82030c0a 0x21bc27b88671342 0x2d84198887713be 0x128c4ef86450ab6) (w 0xcc41bc887310d2 0xc0418343798f2a 0x48405a879506f2 0x219c4ef881f10de))) (q (q (w 0x8e443743018662 0x3ec026423993be 0x277c11c8b60809b 0x1b0c25186450ab6) (w 0x21a4433868f0242 0x22e207dc3010662 0x17142ad84a30c8a 0x117421a40fb81f6)) (q (w 0x1b5c24988370836 0x141c251864513ea 0x277c1788b608473 0x128c43386450ab6) (w 0x2f3207dc33101f6 0x128441d43018eae 0x1734471437981fa 0x13a45b8445d9042)))) (q (q (q (w 0x2d422e88730f2b 0x117643b89df10de 0x21cc274884b17b1 0x1c6c3a7879d06f2) (w 0x191432a8adb0e32 0x128c4ef886f01fa 0xcc4434845d06aa 0x1e5222ec0fb0242)) (q (w 0x20864ef886f016a 0x183c23289470f09 0x15245d48c2f03ea 0x19542f885ef0c96) (w 0x131c2978492906f 0x195441b85ed0bde 0x21dc41088730cba 0x3f432280b50ab6))) (q (q (w 0x277c4d0886f070e 0x156c1ce452f8946 0x277c322852f0b8a 0xcc42518b610946) (w 0x156c4ef80fb08ba 0x27c207dc6450242 0xdb412643318c8a 0xdb63708122849b)) (q (w 0xb821cec9ed0031 0x13a414d42e181fa 0x25542318ba888bb 0x2a3c2a7452f97ca) (w 0x21bc29783b30b3a 0x48405a89df1342 0x14be62580fb10f6 0x13842798be512a9)))))) (q (q (q (q (q (w 0x21ec4ef886f0a5e 0x1f1207dcc4b01f6 0xd2607d87df0692 0xd2424f87950fa5) (w 0x277c3e78121016a 0x2fd4512434981f6 0x281448a869703ea 0x141c389891d126e)) (q (w 0x25a43e2452f86aa 0x3ec3cac63f0cbb 0x146428a83c09043 0x20de3178a331692) (w 0x126c41b849f0fa5 0x3ec3e783491042 0x4864ef8121016a 0x248a1a4c42f0091))) (q (q (w 0x10be288835b0312 0xa3c09082f51851 0x20de06e8b709043 0x2e42042c4af0109) (w 0x212e2888101148e 0x1e14097808505fd 0x200c1c380cf01ba 0x18fc43d88671096)) (q (w 0x118c40c40858242 0x15140ea881d12aa 0x4be43489cd0d7a 0x48425784e9010a) (w 0x13a45b88821051e 0x42c41b8784810b 0x13a44258803020e 0xa3c43d8867025e)))) (q (q (q (w 0x48427484af010a 0x21ca042c8210c7e 0x18fc042810792d2 0x1ae42748310810b) (w 0x19942cc83668217 0x213a097c6870d12 0x219c145836785ea 0x71c3d4884b085e)) (q (w 0x7043f481b71006 0x42c4e681210216 0x214147887b10e6 0x327a042c1210c7e) (w 0x277c04288d10c8a 0x42e3168b66810b 0x21520e3c1c10fdd 0x26bc55d442f88c6))) (q (q (w 0x1a2631785910772 0x18bc27084630901 0x20860678768903b 0xb1457c831717a9) (w 0x2474346892f0ac6 0x1b8463589c30e26 0x3dc2848b870dc6 0x1f6c06086250c7e)) (q (w 0xc9c117468d91da 0x1c4c04886f505be 0x47c37186e11386 0x30431f80fd0556) (w 0x222c1788c6a845f 0x1a3c476868d045e 0x24643fb819d11e6 0x304a117c7db113e))))) (q (q (q (q (w 0xc5c40443279196 0x47c37189c30122 0xb5c17080c1033a 0x47c3c6809085c3) (w 0x328c2da85e08d1b 0xb8437ac82b0b22 0xb843f382a51232 0x15d44d5478d9232)) (q (w 0x158c248478d8f1a 0x1c24248c91d1066 0x1a042118b408ac7 0x24405a848509c2) (w 0x244c2db85830c1e 0x30dc18b8337157e 0x158c597862f054a 0x15d43e148338faa))) (q (q (w 0x1ef428481011066 0x171441f878d0faa 0x20de18b87069067 0x3f4060819d0d1a) (w 0x246415286f48d1b 0x1a343fa85750fce 0x252a346c9190cc2 0x2afc5a086f589c2)) (q (w 0x1f0431785b70b6a 0x212c62d86a69097 0x2cbc41983710d1a 0x20ce33088368d1b) (w 0x20cc04880b50d11 0x20ce28481010ac6 0x200241bc9ad157d 0x308c41982fd0aea)))) (q (q (q (w 0x26a435348338d1e 0x3214425c51f1296 0x287c597862f16e6 0x1384425485586e2) (w 0xbf442a857516be 0xdc450f8b2f0c5e 0x1384415484b9066 0xdc450f884b07fa)) (q (w 0x1a36597868d1066 0x1a2418b80b50121 0x142408085630e0e 0x1a1c0a483409067) (w 0x183c27084c5052a 0x18bc50f86a5113a 0x2cbc1368b7702f2 0x26120bcc8270cc2))) (q (q (w 0x22742cc85b51886 0x2c5c1bb84e1047e 0x201c1368b7702f2 0x1a34413889b1066) (w 0x2cbc33082bf0c5e 0x171441b8bd484db 0x2a2456b4295854a 0x8cc0ef81dd1046)) (q (w 0x19446448c848467 0xa542ba885112a2 0x1a3c2e289df0cde 0x160c37a42338466) (w 0x108c29142959746 0x108e35384e10d02 0x2142291c5b71056 0x8cc17982fd0aea))))))) (q (q (q (q (q (q (w 0x19441b582948d1b 0x18bc3468889107a 0x2ff214ac26d0a56 0x2afc2c18b770ca2) (w 0x3a457d468d86e2 0x3c00c82f3075a 0x252c2708b43002a 0x2464597862f0d1a)) (q (w 0xff2346c371143e 0x77c0f08823085e 0xa541b88a1f0d1a 0x9b459782bf0c5e) (w 0x13845b78c0283bf 0x15f442983570772 0x194441385c50cde 0x77c43e82bf0a56))) (q (q (w 0xdf40bc429584da 0x9b40ef887d052a 0x17bc1624179857e 0x270c48e8493125e) (w 0x77e08f86e30dc2 0x4ba136c591049d 0x4be31784f7035e 0x6be07b80c103bd)) (q (w 0x1f543de81010ac5 0x22220efc78d0122 0x122405a81df0466 0x179c307850107b2) (w 0x160c3538423163e 0x18bc55f89130b6e 0xcdc18b83870a56 0x14240c581ae83bf)))) (q (q (q (w 0xa940ef87ff0f82 0xc5c31f8387045e 0xb84119418b8962 0x129c1fe8b5f1682) (w 0x13841c3822f054a 0x18bc0c5894b09e6 0x1e34119418b8962 0x1f943fa83870f76)) (q (w 0x62c3fb84b11232 0xa840ef418b9232 0x194418141df865a 0x13842cc89131746) (w 0x18bc0ef894b0e3a 0x8bc61a852b057e 0x62e258818b070e 0x56e347815b064d))) (q (q (w 0x56c42288cb183d 0x56e295862f0316 0x244c1508523047d 0xcd419b832d103e) (w 0x192a0c5cc370a56 0x2dda0efc5f10bde 0x207c4aa823f0a3e 0x287c19a8337065a)) (q (w 0x8be5978c3706e2 0x193c47682f718d5 0x138427988f51812 0xdc4117887712b2) (w 0x8ce07e86d6845f 0x209214acb310aad 0x1792170c713123a 0xc0e21085990496))))) (q (q (q (q (w 0x541d680e90911 0xf041fe8019001e 0x2c5a193c62f0b3a 0x492196c66106fe) (w 0x13dc37843579876 0x198c1e043718c5e 0x2d021bec12b1792 0x184c240437f89c2)) (q (w 0x14440c281ae87b3 0x6be1368c68830b 0x194458f83031429 0x14544ce43038b6a) (w 0x108e2908b768843 0x616251863f0309 0x10be27084f302e1 0x28a45cc84c3047d))) (q (q (w 0x148e2c886110cca 0x130e15284c3157d 0xdf22abc0c10121 0x12c457345638a46) (w 0x8241e685708afb 0x10dc29d42098b7e 0x28c07443cd895a 0x12b4221853a8ae3)) (q (w 0xc9c4e489248b07 0xc9e274862f0782 0x542ccc3fd0759 0x321c3c4861309f2) (w 0x13a41e08327124a 0x10f428d8542864f 0x16ee28c85ba89f3 0x1c4c48e83c314cd)))) (q (q (q (w 0x48c0fa86e10a4e 0x1a3607e864d123e 0x16cc64d833b15b1 0x21aa19dc8310b62) (w 0x28f41ba45978b2e 0x9860e482608dc7 0x255a0adc15b02f1 0xce409741798a3e)) (q (w 0x9fe13f8390825f 0x62a05fc0bf0d9d 0x219442a8c0d02b6 0x56e429881b0b8a) (w 0xcc205fc0bf1815 0xd84080892d0b0e 0x1ff410c836c8317 0x108c41743318c96))) (q (q (w 0x5e219cc661143e 0x2cbc19c8b73190a 0x206c432884f1002 0xc3e0cb830e82f3) (w 0x98c20d84250789 0x293c16d81b50aca 0xd5408189150d2e 0x40e283863f1076)) (q (w 0x10d44d18321050d 0x76631f81d884c7 0xa1e1708757061d 0x1c4c48e89370205) (w 0x17b410b8a168207 0xd54491887f0be2 0xd6413f42db8a0e 0x56e24f815a84ff)))))) (q (q (q (q (q (w 0x267c19cc3351925 0x30f460d436d8c7e 0x213c2f6833512ba 0x206c2c889690caa) (w 0x1096147884e8847 0x108c0ce87c305f2 0x56c283836d098e 0x18fc42984730fce)) (q (w 0x7a0adc49f0b22 0x1d4a00fc09904aa 0x267c3088337066a 0x21d204cc5910256) (w 0x20242c88335049e 0x15d45c58c350702 0x2b020adc62f02b6 0xb4c244424f84da))) (q (q (w 0x9561dc862f14fa 0x4ac3098591109e 0x93a19bc381133e 0xcdc1c0899f0c5e) (w 0x4ac4cf861304aa 0xb843ab43378b22 0x3214181830f10a2 0x131c40d886502f2)) (q (w 0x641d7854e82f3 0x18bc1e08015001e 0x213450e430f8b22 0x31ba1b6c5b90b6a) (w 0x99c20f893b0a4e 0x17842ef8a1d04d2 0x93c187836d186a 0x13cc27085910c5e)))) (q (q (q (w 0x127c19b838102f2 0x8fc61f8c6e82f3 0x23e443d829503de 0x26143088615109a) (w 0x18bc0bc87070666 0xcdc27984e10b22 0x306c34841798702 0x9f449b887f0bda)) (q (w 0x18fc58d81f90eae 0x7a0fcc507093e 0x287404484410532 0x325465187e115fa) (w 0x65c0d181ab0fd2 0x19bc18b81f90306 0x13cc27b84c713be 0x1c1c3088bdc803f))) (q (q (w 0xcdc1c08179003e 0x7e2c8862f02b6 0x7c31782bf035d 0x22412a88728113) (w 0x7c2c8812b0c26 0x56e06f86888113 0x6bc50e85b91841 0x16443178089085e)) (q (w 0x3082044c01f1072 0x267c2178c690b62 0x7e2c8801f0112 0x2263dd81a10f3d) (w 0x127c31f833910a5 0x6864b4887682f3 0x7c31f889f066a 0x5e60bc8577093e))))) (q (q (q (q (w 0x3214604864f16b1 0x214c432845b1296 0x23b20d7c62f1036 0x227c1178c1f18d6) (w 0xe040bc801f108a 0x7c0bc81af0aee 0xf9a0d7c01f183a 0x1c2a0fcc4b100c2)) (q (w 0x1d3c0fa879b0b96 0x17bc61684930c96 0x195463585f10bda 0x141c430863f01fa) (w 0x93e5e8822f893e 0xe0442782f90f86 0xee4258848084ab 0xa5617c887684d3))) (q (q (w 0x3f4198429992d2 0x82c3b443318a0e 0xcc4175888a866f 0x31ac2f885ef185a) (w 0x1f6c1c088770caa 0x95424f863f0532 0x9542bb801f035e 0xa520d7c1af003e)) (q (w 0x9345ef42558702 0x1fdc3da824d89ee 0x6440ce81a71026 0x18bc42282550fb6) (w 0xf6434342558306 0x15dc4a242958c5e 0x9343d342998702 0x6740d388010fce)))) (q (q (q (w 0x18bc40d87c30322 0x82400a424d8306 0xa642bb824c8663 0x6bc0bc801f04aa) (w 0x5e4558885282f3 0xbbc43b4179803e 0x15241678a0c835f 0xe0443b8c6b185a)) (q (w 0x127c212424d803e 0x1f64137856884ab 0x30b42a4864f0b7a 0x206c12a8a1d18d6) (w 0x95600f88650cc2 0x213c18287ad1491 0xee431784b10702 0x15dc21242998aee))) (q (q (w 0x81c3024339893e 0x8bc4288c6b185a 0xa643e18339143a 0x7c2bb881b04aa) (w 0x8be126831702f2 0x18fc3f3856f1925 0x8bc0d18577093e 0x30b2117c179049a)) (q (w 0x138447a8c6b17ca 0x19844c286870b3a 0x6ba126c62f11fa 0x16fc47a41af8702) (w 0x1a1c56c866309b2 0xcdc6534255908a 0x131c33c81d114d6 0x1f6c0908c1904aa)))))))) (q (q (q (q (q (q (q (w 0xb6c4458653035e 0x2f4c1298a27093e 0xee431785490a9e 0x7462b78ab6835f) (w 0x6bc0c181a30fee 0x21841268c6b185a 0x6be1178179003e 0x3212126c62f0ad5)) (q (w 0x30b4343854917c6 0x15dc60e8c6b0cc2 0x6bc117801f0c5e 0x2dac1048b7284ab) (w 0x93456c860b0cc6 0x152440d862f0d0e 0x169432985668413 0x17b4297895d10a2))) (q (q (w 0xf1c3ab887f0be2 0x8242638c850a62 0x127c31f8381109e 0x2f4c1298a270a0e) (w 0xee431785490a9e 0x68c0e88bce8413 0x31ac61682090306 0x8bc0d782550aee)) (q (w 0x7c636801f02f2 0x8e405f8434803f 0xffc29981d907da 0x141c24f819d0a06) (w 0x13e0278ad2817f 0x247449b86e5017d 0xd6413187210e4a 0x10d41458923069e)))) (q (q (q (w 0x141c24f85030ef2 0x1b3c3b940bf8352 0x17bc34884930b5a 0x9fc027887f0bda) (w 0x1cac374891d126e 0x18fc05f875f0eae 0x15d40d48507093e 0x1e643a681b4817f)) (q (w 0x18fc3bc850b082e 0x1a420bcc507093e 0x247449b848f0836 0x17b42f781790eae) (w 0x141c24f863f10fe 0xa141c940bf817e 0x17b413281798642 0x1cac49b887f0aea))) (q (q (w 0x68c1ff875f0eae 0xfa4283849f0c7e 0xc143758b12835f 0x93c09041b58772) (w 0x153c33d81b50f86 0x18bc6358c2d0a92 0x1aec35883b910ca 0x746295801f10a6)) (q (w 0x120a0fcc3b903f1 0x19ec0da420981b2 0x30b41dc85490a9e 0x224444d422f8c5e) (w 0x8e631786bb0b22 0x48c32a821903bd 0x222c07e87fd0dc2 0x8bc0908c2705d6))))) (q (q (q (q (w 0x141c11c889f185a 0x7442bb857515de 0x7c24f863f0cde 0x13dc10441d18a56) (w 0xeb20efc3b90962 0x2a8430784630662 0x19ec3a880e50912 0x2ec460c8bcf18e2)) (q (w 0x6442a78a27066a 0x309c2a48121033a 0x31ac1178c2d0772 0x14ac00f862f0d76) (w 0x227a104cc350306 0x214c2bb85750472 0x14ac00f81d10412 0x826105804883a3))) (q (q (w 0x12c434489690595 0x86624f863f13be 0x277c258815b192d 0x8642ba849f0c7e) (w 0x56c635822e82b7 0x256a0adc52b003e 0x2ea4263895d0abe 0x185c2a4885f05a2)) (q (w 0x17bc1dc8adf0a9e 0x25a443f884f0bda 0x18bc3e188650352 0x56c0e8849f0c7e) (w 0x1644295801f0d5a 0x23ac0d780be8433 0x31bc45887d50fea 0x15d41dc854f0a92)))) (q (q (q (w 0x744317821918ce 0x7c35685c502b6 0x7ca05fc5910a56 0x28dc07180e5067e) (w 0x2b7c2a78611151e 0x164405f84f70772 0xb345d440bf8c5e 0x541d641af8c3a)) (q (w 0x6bc232821988c6 0x153c5f18c190cf6 0x193c5e98121144e 0x30b41dc86610a92) (w 0x56c05f8c6b0d86 0xe1c295801f0c5e 0x31ba05fcc3503a2 0x1ab42c8815b9122))) (q (q (w 0x51410c42398c5e 0x6bc1bb82b3062a 0x7c40f7867b047e 0x2874513854f17c6) (w 0x282c2a4864f0242 0x30b41dc8bd30cc2 0x31ac361822f18e2 0x140428385090472)) (q (w 0x7441c38c35017e 0x2fe295801f0c5e 0x5320a2c0dd1041 0xee4456414d8d76) (w 0x6be2c8814d12de 0x7461dc84b11159 0x111c40e843b0035 0x1e841dc84b103a2)))))) (q (q (q (q (q (w 0x86621d88b48037 0x22424c8abf0371 0x1f040c186bb025e 0xf1439886fa8113) (w 0xee41f0412f83f6 0x15c02e87688373 0x8be03f876283f7 0xdfa11cc2fd017d)) (q (w 0x5342618bcb088a 0x8e461985910772 0x30ac2b9866f0d76 0x15cc0d0424d817e) (w 0x1d7440e8014849f 0xee406e8439088a 0x25bc34481af0e1a 0x277c127824d0f92))) (q (q (w 0x6be05f849f0c7e 0x8e4126c1210fa9 0x31d41f141af835e 0x12c4032870d0772) (w 0x6bc65442398e8e 0x25520d7c49f0c7e 0x130c222837d09c2 0x207c4a08809029a)) (q (w 0x95635d85730cde 0x952131c49f12d1 0x31ea12ac0bf0702 0x46c07d82550702) (w 0x186c43a4255835e 0x3ec12a82659112 0x18fc65481af0236 0x31140e841af893e)))) (q (q (q (w 0x19bc1c08a6f09c2 0x2cbc2b9868f017e 0x127c31f865d0d5a 0x93e24f863f049e) (w 0x127c31f896910e9 0x101c201854e84ab 0x2f4c0ed8238850b 0xe0440f82388533)) (q (w 0x93c11cc24d04aa 0xc040e8424d817e 0x219c43d85070206 0x6bc05f849f0702) (w 0x127c3ca41038ae6 0x8e41268103049f 0x18346044103817e 0x2dbc2a7895518a2))) (q (q (w 0x1c1c1dc84f709c2 0x2cbc1c0894114de 0x19bc34786610d5a 0x6bc1c380bf0c5e) (w 0x2ee405042398b8a 0x8e41c0886710f6 0x68408181af093e 0x46c07d82650ae6)) (q (w 0x40e24f863f0206 0x40c0d0ca5b017d 0x15cc17b889e835f 0x8e417b889a8473) (w 0x2fc126cbed0473 0x21fa12ac1af0206 0x18fc48e84930bde 0x4ba132c0fd093e))))) (q (q (q (q (w 0xb7c24a8351006a 0x1c4c2f885ef15b6 0x1f6a01ac87f123a 0x2c6a097c7d50ae6) (w 0x1b843ab8b8d136e 0x3f424f84910597 0x17c42f78c5e859b 0x1b84389891d10fe)) (q (w 0xb5216dc49f0c7e 0xc0605a8ac90cfa 0xb6c2838b8d11fa 0xb3428085091026) (w 0x154c24f862f0ae6 0x185c30c83b916b6 0x78417d812f01fa 0xb3605f81eb141a))) (q (q (w 0x3f424f82650595 0x18fc01a86e084cb 0xc044784035893e 0x204401a8507171a) (w 0x99428085050a12 0xbec09780fd059a 0x2d6c30c81e10c2e 0x18bc1dc8a0d0aa6)) (q (w 0x2fc0f58213093e 0xd605f81eb17a6 0x95401a8bed120d 0xd605f8103035e) (w 0x15f440e84391139 0xee425881d105fa 0x11cc22981948207 0x1f2404486bb029a)))) (q (q (q (w 0xee42a786170206 0x22605f85910c5e 0x53423984530f41 0x114c4ba41038d76) (w 0x40c40387ab054e 0x6740c881a70772 0x60c05f85910112 0x84c4bf4089806a)) (q (w 0x53614c81208207 0x40e04480bf0206 0x40c08d8ba501f5 0x6a044c0bf0112) (w 0x68c12780bf03be 0x22401a81a90356 0x1c7c00a401b8342 0x20741f1841f079e))) (q (q (w 0x18bc258806503a2 0x186c09740898772 0x241c11c8c7b0112 0x53207dc01b017e) (w 0x6c05f80fb049a 0x40e044812e81f7 0xd407d81a90532 0x4820a6c0bf0036)) (q (w 0x6a4081814d17da 0x2fc01a801b01f6 0xbb41788ca88037 0x6c05f849f0c7e) (w 0x2e9417a8120806b 0x53600783ac81f7 0xc0c00c8015075d 0x20ac4c28b2f09c2))))))) (q (q (q (q (q (q (w 0x6862c8862f0d5a 0xba20d4c96910f5 0x320430c860d043a 0x1f14557880306e6) (w 0x127c31f81a90702 0x2dbc56f854f0342 0x18bc1dc808917ee 0x20fc2c880350036)) (q (w 0x2fc17680bf0b8a 0x6c05f80fb0036 0x18fc1768c7c806b 0xd400d80bf093e) (w 0xa640f581208037 0x2fc00d803597a6 0x2d1a05fcc690037 0x164405f84e90d2a))) (q (q (w 0x304442940bf8c5e 0x68606e813481f7 0x6a6357832d1699 0xf720d7c4630eed) (w 0x31aa0efc3e7007a 0x2fe05f8c2d017e 0x8e621c8445001d 0x2f62126c45f1165)) (q (w 0x171441f84e90ac6 0x2243e9424f8d72 0x2062081c103049e 0x6c0814255976e) (w 0x7ac0834103817e 0x15cc47283b915be 0x41e251801b0c7e 0xf9a132c51918fd)))) (q (q (q (w 0x7ec3b482cb964a 0x95440e846503da 0x15cc25683b91032 0x40c08384e9049e) (w 0x15c1654103817e 0x207423281ed0efa 0x12b41dc881904aa 0x2fc08188e109d2)) (q (w 0xd543d140bf8036 0x6d433d801e8207 0xee42a781211906 0x2fc01a85490c5e) (w 0xd400d8c6c803f 0x18bc1dc854f0b22 0xf7200dc0bf0a92 0x3541d68b250796))) (q (q (w 0x12b45b88819103a 0x7c0f8801b09d2 0x2fc5e983b903b6 0x2841cf8b528037) (w 0x141c250864901fa 0xd6288818a803f 0x2c142b38237047d 0x1f6430886670cd2)) (q (w 0xdac35a85af1572 0x2fe18f8a428143 0x2b0a083c61f0ca9 0x18ec5d3418b8b62) (w 0x63c1ad80be836b 0x7ee31d8bc6817f 0x118c2a7859309f9 0xee455d84830c2e))))) (q (q (q (q (w 0x1a4c2e48b3a849f 0x1c2436c89370f22 0x18a415582c502d6 0x14f212ac6470cb2) (w 0x1202165c51709b6 0x233a0d0c4830342 0x832166c8e70fda 0xb6e2b48567008e)) (q (w 0x286a180c6471739 0x2062181c6010c1a 0x2de2182c46309ba 0x231c42c86cd07a2) (w 0x174c2b985770b4a 0x1c9c4378775065e 0xc5c32a83930c4a 0x23342198687151a))) (q (q (w 0xa3408386830b16 0x1ebc251844f119a 0x277c00d87cf112a 0x41e26e86630c7e) (w 0x230a196c573118d 0x6f40db81bb020e 0x137429d853f0306 0x188c5d387d08663)) (q (w 0x18ec09c88de866f 0x41c09cc3370c72 0xc141988183036e 0x6f40ba853b0376) (w 0xce633184dd0a7e 0x237c19fc63b066d 0xce426288350352 0x6f40db81070cc6)))) (q (q (q (w 0x6ec18283310306 0x6a626e853b0a7e 0x181c26281750271 0x41c18283310352) (w 0x198c0de81b70376 0x137429f81830a76 0x4e64ef8336820f 0x275c46f8c4d11a9)) (q (w 0x2eac31e863b106a 0x14fc33181cd0272 0x14ec22889df020e 0x216a09cc38709ba) (w 0xd0417d81758aee 0x1a1c546830d0353 0x6ee46d83870c02 0x152c1e7813107c5))) (q (q (w 0xfe4341861d0a92 0x52c15a80110cc6 0x1a1c546830d0682 0x6ec31684c10cc6) (w 0x7041c384dd0cc6 0x216a098c44f13be 0x15cc2bb88d50176 0x237c063816b110a)) (q (w 0xc2c197871110e2 0x277c46d86230476 0x1a1c54681a9062e 0x4c4262860f0c0e) (w 0x7043f888db051a 0x14fc33183870272 0x14ec22789df020e 0x198c5d540bb89ba)))))) (q (q (q (q (q (w 0x137429f88970732 0x11443d880bb13be 0x2ee4ef84dd0a76 0x4c644a801b112d) (w 0xbec09cc57710b1 0xe640e683410297 0x14fc262830d02be 0x114418288cd020e)) (q (w 0x14ec2278a8d0176 0x57e33184dd0d0e 0x21bc388818511a1 0x1fbc0e689b1072a) (w 0x6163e783171016 0x128c0c289b5193d 0x231a0c2c63f0f9e 0x220c59a88590dfa))) (q (q (w 0xe2438885770ae6 0x2334437815718a2 0x273c146814b0fde 0x230c0c2814f0382) (w 0x1a1c546815f0c1e 0x1ebc29f852b0cc6 0xc1446681071016 0x137429d844f08a2)) (q (w 0x233205dc62d0176 0x230a083c57317b2 0x26d408388c70242 0x2ec256866309ba) (w 0x53e25688c28297 0x243c3d741578176 0x57e3e781830332 0x55c31f801b193d)))) (q (q (q (w 0x1c820abc0bb0936 0xd541c681038206 0x41e08388c6830b 0x6c0c288d11416) (w 0x21642bb8942830b 0x1a0c0c2888305da 0x6c4188a1d062e 0x13743378af30d0e)) (q (w 0x2c3408341858cc6 0x41e00d8aaf11a2 0x57c08381851015 0x20c43e787ef143a) (w 0xfac098814b0036 0x19bc0ab8af30d0e 0x2ec0a7866309ba 0x236a083c0bb0966))) (q (q (w 0x11c17441318aee 0x53e4ef88708297 0x15d446a415790de 0x6162ba885882bf) (w 0x57c42d41a9918e 0x6ee28a8b0082bf 0x73600d89df0ea9 0x340098305906a)) (q (w 0x15dc4664331802e 0x231c1788184866f 0x616175801b0242 0x230a19cc4270ddd) (w 0x26446d4341830a 0x13a442d862d0aee 0xbc40c283410d7a 0x61625487be8133))))) (q (q (q (q (w 0x2354316826d1011 0x20d42bb857511b6 0x237a136c9df10b6 0x1af413643418c76) (w 0x26604c82eb05e2 0x2c1a136c3630b51 0x2621a8c86b13be 0x138c0d7409985e6)) (q (w 0xd8e1958556835f 0x2bd21b6c0610f51 0x62a1bbca63008e 0x139c240418b878e) (w 0xc341a3437d8782 0x277c441416382c6 0x145c083430d910a 0xd1e5888720820f))) (q (q (w 0x231208ac0a30229 0x55a1bfc9df0036 0xff21c4c8710036 0xc7c1c5439589be) (w 0xf062c8810a8733 0x135a1cac4ef0729 0xd544cc43c58802 0x5c5e9875487b3)) (q (w 0x274c0ed8013001a 0x20f431088350c7e 0xfa4182884887d3 0xc16009800d002e) (w 0xfa60f081db1419 0x18f41f489d31061 0x7344248621060a 0xc16009800d002e)))) (q (q (q (w 0xfae33086ad0e0d 0x1a021c4ef0085 0x1e15580bd0192 0x3400b83050ee1) (w 0x139c54940138026 0x7840ed8a808193 0xc161ae8ae083c3 0x2e821aec4db0a7d)) (q (w 0xc7c58e41a5834a 0x9cc2e143ed8556 0x12021ffc56d0ace 0x171450d44038c6e) (w 0xa3c58344178c6a 0x4c1fb83f107f6 0x186c3bf441b8936 0xf8c5da80650ef6))) (q (q (w 0x2c1c1d583a90ae6 0x4c1f883f707f6 0x106e20d85770e82 0xea41d781cd082d) (w 0xfc41fb83fb160e 0x73620d87850026 0x2d7220bc1931319 0x1abc05d441b8c6e)) (q (w 0xb261648a1a8177 0x101c0f9802307c1 0x108e50d854f04a6 0x1dc2212c0f50dad) (w 0x2352066c0cd01b6 0x43c3b840db8ae6 0x2484120442f8212 0x112c47c42419386))))))))) (q (q (q (q (q (q (q (q (w 0xb46464435887e 0x2aec1dc8134805b 0x24c067822e8877 0x286a117c1b30266) (w 0x12fc47e443f89ce 0x11060f688650aee 0x2c9a13cc2790b85 0x139c5c044478c6e)) (q (w 0x117e3108b7c8897 0x128c239c01b11fe 0x111a247c8d111be 0x2ecc47f444788ca) (w 0xf2c02983e0892b 0x18cc0ad449988a6 0x13062758b7082b7 0x237a261c4ad0a79))) (q (q (w 0x223a26bc8d108e6 0x140e24787df05ea 0x249c47e828d0f71 0x270c39183930fda) (w 0x140c17d887b1446 0x126c24f88e900ca 0x1f7c31081e309ae 0x6c47f8325091e)) (q (w 0x1d8a26bc8d111be 0x1c3425f87ed00aa 0x1416030809c8a07 0x188427d85031839) (w 0x1f7c26b801b11fe 0x135e46888df091e 0x13ea0ffc1ad03fd 0x130447444fb89d6)))) (q (q (q (w 0x140e32a80d9093e 0x188431f84d70ff6 0x6c24787df11fe 0x140a26bc8d111be) (w 0x6c31f88ff0c42 0x234424787df11be 0x924014807a8a07 0x10d4041809b012a)) (q (w 0xa627384db11f2 0x271c0f9807f1655 0x4cc06780df0ec6 0x184014802d17f2) (w 0x1ee440b88e9095e 0x1fec0cf81890346 0x123c3ef88d10a06 0x74203fc4d70306))) (q (q (w 0x8bc128807b0812 0xa4016822517f2 0x205c474805f095e 0x67c0c481a30f72) (w 0x23a2014c1830ff6 0x364239849f16e2 0xd0c0b6402d8052 0x13ec016405f82ce)) (q (w 0xa400d88ff0c42 0x237c46884d700fe 0x228a014c48f0fbe 0x123c3ef802905fa) (w 0x6c2c088fe805b 0x1fe46f88d111d2 0xa445182f910f5 0x56a014c48f0fbe))))) (q (q (q (q (w 0x110415f81f304a6 0x1f7c016807f0052 0xe4a014c8d1091e 0x1212016c325033e) (w 0x13ac261407f89c6 0x119406a84848107 0x29c1d540df8c6e 0x16c1f3415b8056)) (q (w 0x12cc0308b44845f 0x1026359893e8687 0x10d61f783f909f9 0x4ca220c3bf1775) (w 0xd6c503447381ae 0x105e1458416890b 0x12845b48757177d 0x130e00480e8891f))) (q (q (w 0x28ea0e1c1c30a89 0x11145a744d78946 0xa5c55f8c3c89f7 0x1c8c2f98a208a07) (w 0x18cc1be89548a17 0x14be2c9884086fb 0xd9a2a5cbb310f1 0x286a1b3c8750aea)) (q (w 0x155e1dc86330a92 0x117e1c4845f10f1 0x1944587455f893e 0x15961aa8ae28ac7) (w 0x140a2b5c5951081 0x16c5ab45038d76 0xedc03a84128adf 0x11940698ba880eb)))) (q (q (q (w 0x15c1e481b88afb 0x16a635f844a8b0f 0x16aa261c0110985 0x199c2e045ab8c42) (w 0x16fe35a8af08b73 0x28522e0c6ad165d 0x19843528b1704ee 0x172e4d386aa8b93)) (q (w 0x25c04d81bf00f5 0x26e13b85c2812f 0x8220dfc3550721 0x762104c0550796) (w 0x141c2998937123a 0x43c084875483b3 0xc2c1258c9c8723 0xd0631f83408497))) (q (q (w 0x174e3e880c10fe1 0x3b607680f30699 0x3ce32983cb1555 0x168c25c8be116a9) (w 0x153c0f78489081e 0x2f4c23280d514d6 0x1d8431a86530772 0xd362a480f31832)) (q (w 0x122647d857710c5 0x7bc2a8859505da 0x283a300c6350a92 0x2d5411f860588ce) (w 0x21242d18be1160a 0x26c2b446158ca6 0x194c23482e506ea 0x1b4230fc2cf0c37)))))) (q (q (q (q (q (w 0x15a416882e785ce 0x184c52083130b86 0xc4e329823f0c3e 0x9dc30e80ad05d1) (w 0x81c62a84d90b12 0x164c2aa83130476 0x18541f783f3076a 0x18d415886531092)) (q (w 0x3cc60c8761069a 0xba2189c6010a92 0x194c10384d904ee 0x6455e861a84ef) (w 0x215c17484290616 0x18d415885490ca6 0x11943098235002e 0x62185c467015a))) (q (q (w 0x154420685a317c2 0xcbc167834d8aaa 0x18d42a4865308d2 0x119c2328613046a) (w 0xb941858568859f 0xb3e2a48653059e 0x10a42c28abd0031 0x290433588570ad2)) (q (w 0x152415882cf0c3a 0x8ec00b86350ca6 0xb441a6423b846a 0x1994335823b05ce) (w 0x8d4167861d14f2 0x18d415885490ca6 0xfe45f18588846b 0x225419287ee8477)))) (q (q (q (w 0x18844858654859f 0xf4429d82e78682 0x199c36083ff07a6 0x8ec00c84b9097a) (w 0x35405486010c3a 0x95c2ca82d505d6 0x2ec42aa8551081a 0x194c103823f03de)) (q (w 0x5c31a82b10a92 0x165404d4207846a 0x8fc168869f0aa2 0x2a413b82e90c3a) (w 0x5c31a82b10146 0x15a442b8429046a 0x26e3298549040e 0x7bc2a8825705a9))) (q (q (w 0x198c00c40a98c6a 0x277c46e423b944e 0x14ec1738257919e 0x25f450d83d107a6) (w 0x162459483f3097a 0x2b430e823b0d82 0x31545eb827705d6 0x10a404d80a9047e)) (q (w 0x8d410388570ad2 0x15243298011002e 0x3ca008c6350562 0x277c3b8409b8a92) (w 0x4404d82078eaa 0xeaa04dc5491832 0x159c0ee820b1832 0x442a486530ad2))))) (q (q (q (q (w 0x8d631a8b6283bb 0x8ee2aa88050751 0x7c40e6c1cd0ed1 0x155211dc6350476) (w 0x18740f780a908fa 0xba42c2869f06ea 0x82c42b804504ee 0x18d415885490476)) (q (w 0x194c04d83e90022 0x16043c140a983ba 0x175c18983dd095a 0xeac3b8854f0b22) (w 0x2a40798c190772 0x152404d83e903ba 0x732008c0110c6a 0x1f4204dc0d101c2))) (q (q (w 0x3463e780a993be 0x38636480c708e9 0x121c24084e30985 0xe9c15641dd88c6) (w 0x1db438086cb074a 0x173420082450b5a 0x2b9420e84b504be 0x1a4c1c58a351676)) (q (w 0x24dc3918791149a 0x18ec38489c30db2 0xc7c32c86210cde 0x33c0a380b28417) (w 0xecc1d48b7308ca 0x3741fb40b38776 0x16c1fb40cf819e 0x26f43f3813314e2)))) (q (q (q (w 0x91606784b11002 0x55421a843707b9 0xf1c0678483048a 0x33e42d801b0962) (w 0x91626d84e716e5 0x120c12288d910b9 0x6c431863f0962 0xea415c80b284bf)) (q (w 0x2304400825f0776 0x33e1dc80ce8167 0x200406780870411 0x154258896a810f) (w 0x216c04380b30796 0x21e00987c310b2 0x15aa059c28b0059 0xf9a067c6330772))) (q (q (w 0x97e1d98209888a 0x20a462b81ad049d 0x286c0f980dd00b6 0x6842a7840f04a6) (w 0x18cc2a48bd30772 0x43433782130962 0xbd404340dd85de 0x4340b7846b01ba)) (q (w 0x9f428640878236 0x21aa06ec19b037e 0xcf40d88bc5138a 0x37408387ef0cbe) (w 0x6c55781031016 0x46c09086b913be 0xcd4418880881bb 0x277c08d81210d72))))))) (q (q (q (q (q (q (w 0x165c34141038036 0x16ec3508c9b0a2a 0x37446886610c9e 0xcec5798103112a) (w 0x277c337811b0242 0x1b1a06ec6b90036 0x244a081c04f009a 0x18cc5c141078026)) (q (w 0xb745d682de8343 0xe2c4a78a34837f 0x285a127c355064a 0x30b2129c2ab06c2) (w 0x13a464d427798d6 0x2ee28a80ba855b 0x31720adc1db02b5 0x18b451341db8966))) (q (q (w 0xc2e273858285cf 0x9a2130c6bf04c1 0x12b44c042698c66 0x6ee33381ba8627) (w 0xc1219dc6290cb5 0xfd403743058c8e 0xcf635d880880df 0x1172198c3310a45)) (q (w 0x191401a434d8c5e 0x28632880a0806b 0x8ca070c32b01c1 0xa6404442338942) (w 0x90631482408113 0x1ff214cc509091d 0x18a405f43a58942 0x1b60c3806c817f)))) (q (q (q (w 0x23a003c0af000d 0x23e04e809504d6 0x237c4428917112d 0x2762278408812b) (w 0x19dc120858b027d 0xc7c49083b108e2 0x104412c805e827f 0x90624e89b8830f)) (q (w 0x2baa12cc02300cd 0x14ba135c6bf0392 0x199c21043a7876a 0xae44ea43d38d66) (w 0x9ac25b831087eb 0x104635f840d8392 0x108632883751505 0x102222ec01306e9))) (q (q (w 0x99c2b444699572 0x11c632786111482 0x73223ac43d0861 0x1acc4f1447d801e) (w 0x1dc2cd8412890f 0x22544ef889680ef 0x12761de8554891f 0x162c49b8ad10bc5)) (q (w 0x19641c68a430e42 0x34c0a844bd8c42 0x277c00d88c682a3 0x2162291c8d509b3) (w 0x2d52297c8630036 0x15563018667074e 0x6b628f81ad18c5 0x28e21aec51706b9))))) (q (q (q (q (w 0x16c239456b8556 0x160e065816888e7 0x1eda2c2c9eb1689 0x137c262458980a2) (w 0x136c40c41418282 0x69c3db459788c6 0x1ba43af81d88b47 0x165408345ad8dc2)) (q (w 0xa9435a8a87158e 0x114c2c48758820f 0x16c53645898866 0x199c28f86a48b87) (w 0x104e26384128bc7 0x2d52300c6b5127d 0x192c27181f51802 0x6742f885ef0ff2))) (q (q (w 0xe9437081231476 0x298c07e88ff0a0e 0xf5c44688dd11ce 0x445d4849b095a) (w 0x7cc23280d50f0e 0x2f4c02580590ec2 0x126431983a7019e 0x15d447784890772)) (q (w 0x28fc321405990c6 0x67432788ff0a0e 0x12e415a87f90342 0x22343b084c709c6) (w 0x4460c80e70836 0xf0c1dc85491092 0x2dec57b412388c6 0x1424283881511fe)))) (q (q (q (w 0xb8c0d046159092 0x223440a8c050ca6 0x125c07580fd01ee 0x1fe40ce80c10c2a) (w 0x2ea427184b9096e 0x48c43c81f30056 0xf1c46e8b5508c6 0xb341f0849b0786)) (q (w 0xe9c24c805907ce 0x18cc5e983b9019e 0x15d4477884908d6 0x95c431848908a6) (w 0x7e446740598fba 0x114c02c88dd13be 0xac55d40598912 0xf2c5aa876108c6))) (q (q (w 0x170c1f383e30872 0xee45e984b10e1a 0x162207bc633074e 0x12dc3fc86150182) (w 0x2ea443c84e30972 0x33c5e9802b03e2 0x118c22788e70946 0x18cc1d3843916aa)) (q (w 0x1a8a0cec9df119e 0xe9447f864f0aaa 0x8cc34686e10696 0x6740f98011111a) (w 0x175c2ec88e7034e 0x33c5e9844f0872 0x1441dc86331082 0x1f7425180590f6e)))))) (q (q (q (q (q (w 0x23bc4ef88cf01ee 0x67624488630aea 0x147c5398a450579 0x7cc0d088150016) (w 0xf0c09184631236 0x298c2d7855516aa 0x15245f1864f06ee 0x18cc1d380cf17a6)) (q (w 0x128c02c87b700a2 0x277c46780f70fba 0x1224431857511de 0x8cc1d286e08017) (w 0x19ac23181a080a3 0x2f8411f8b55056e 0x15244248653160a 0x48e31983a7019e))) (q (q (w 0x1edc005805111fd 0x223407b87dd00b2 0x23bc4ef88cf0246 0x2e24488630aea) (w 0x165c256899516a9 0xe9c0ce800b11ce 0x277c46786330772 0x218c2ba88ef0912)) (q (w 0xee4211400b91ba 0x146319854917a6 0x24aa02cc2fb0015 0x141c24940f786c2) (w 0x2352091c5ef0bd6 0x6762ba88710022 0x121a0f8c3890a95 0x1c343c241f9889e)))) (q (q (q (w 0x1fb4437805b00aa 0xb202dc14f10de 0xf2c590414f851a 0x247452f82dc8467) (w 0x2a5a15ec64d0e26 0x135412742e38362 0x1741f3424f8c4e 0x185c5a88134874b)) (q (w 0x1ca43ad81d88847 0x74442741d98e42 0x2c4336861c890f 0x1afc0de81d68163) (w 0x12262518b7483af 0x21ec08d812110f2 0x21c43c449390e2 0x124c3e2886f0712))) (q (q (w 0x1ea41b68934810f 0xdb64ef886f082e 0x21ec1b680871005 0x1f144ef838910f2) (w 0xbcc43440878926 0x124c3e28871010e 0x157c438408790e6 0x1f12043c08706db)) (q (w 0x21c427849305ea 0x117c2518870810f 0x84c16b89bf0f8a 0x22bc4aa441790e2) (w 0x117e2d783d30d66 0x124e11f8a411461 0x2f8c614845f18ed 0x18844388417010e))))) (q (q (q (q (w 0x21e2a4838910f2 0x21e220bcba70f89 0x21c1b3445f8712 0x21d431e8623082e) (w 0x15d42434367810e 0x21d425187c5089e 0xd9c4378871010e 0x21c43a863d0caa)) (q (w 0xd9e1c488790c42 0xd9c1b6c36d10e5 0x6e2043c08718f6 0x219a0dcc45300c6) (w 0x16c1b641f183e2 0x21c425181f080b7 0x16e02d87c5010e 0x20e28e81b10105))) (q (q (w 0xf72043c3f90b71 0xdb422184ad0766 0x16c22f866f0aae 0x55e02d8c7b02ae) (w 0x165c1be84650f09 0x277c43784ad0e8e 0x30a41e383cb10e2 0x31ec0ab805b06da)) (q (w 0x1ae44ec405b80b6 0x7c6281850c82af 0x2a5405d8c6506a1 0x101c05d8b0686cf) (w 0x24f4256854503aa 0x92c2f2436d89d2 0x14642da843d0d4e 0x1c1c26e84ed160e)))) (q (q (q (w 0x198441a8bd90b22 0x31c195809086fb 0x1a9c1b482a08123 0xa8628c85b5094e) (w 0x193c2d7854905b5 0xda641a81f085b7 0x11a21c4c7cb11a9 0xbdc02d43f9889e)) (q (w 0x117e2278bc2882f 0xaac18e89770589 0x13b45834469818e 0xcd402d448789ba) (w 0x145428c8b06892f 0x10b433885de8933 0x8d2281c43d03aa 0x1e4c37042358a92))) (q (q (w 0x4402d454b8c82 0x99459e88f48023 0x84613782108aab 0x5022afc4a311b5) (w 0x277c46641418a2e 0x26e22dcc01b0b13 0x1c5c488455f8abe 0x162446d45c38602)) (q (w 0x236a2f5c4ad0b13 0x236a30ac8fb0b02 0x27f230ac6150b72 0x1894048832b09aa) (w 0x23b417e8c6a8c37 0x27940a2461f878e 0x110c27383b30906 0x12cc2cb861f11ea)))))))) (q (q (q (q (q (q (w 0x239446d89df119a 0x190e45388fa8c3f 0x1622322c9df11b5 0x3242aa46498b2e) (w 0x190a2aac8e516da 0x75446d881309d2 0x9da321c4b303b6 0x1af415f82fd00a2)) (q (w 0x512321c1c90c86 0xecc1ef848300aa 0x190c47a844309ce 0x1914466855511fa) (w 0x724259861f0c92 0x157c3ed861511ca 0xf7e17c805a828b 0x25322afcb7511f9))) (q (q (w 0x2db42aa817709b6 0x23ec466855f0a56 0x236c25185b913be 0x5de0a283df0fb6) (w 0x120c28080b51251 0xece27383b30616 0xecc13283970d49 0x128c01a88fd16da)) (q (w 0x183c309845911b6 0x3d40c1852b0c82 0xf72132c1bd1026 0x11fc0e683978792) (w 0x136c47a8abb01aa 0x18dc18983650a72 0x1f6c02d82651032 0x2dfc466426587be)))) (q (q (q (w 0x1f6c320817704ca 0x5162f5814507be 0x23ec0a2858111c9 0x23920a2c8db0b72) (w 0x252447d41778c2a 0x11fe175805a84cb 0x128c31f809904c9 0xbcc3ed88db1116)) (q (w 0x5160a2888b02ee 0x5de3ef84a911a1 0x99631f863d11a9 0xf3c1fc83410ca9) (w 0x18841f7844f07c2 0x340118b450936 0x95c42183b70012 0x12a446143b78132))) (q (q (w 0x157e32a85558946 0x1bbc29482a9079d 0x12b418584e703ae 0x1afc1f783f3076e) (w 0x36004800d089e 0xdac0dd86dd001d 0x845a243b78d7e 0x12b400784db0906)) (q (w 0xf1c52545eb8776 0x150c1cd85e68c2b 0x113c35f83850852 0xeec2f586150012) (w 0x113c2568025095a 0x150c25b85448737 0x187e2af80d08bd7 0x18841a086bf081a))))) (q (q (q (q (w 0xd040e4861e8c6f 0x109c012461f8c42 0x18dc007861f0a86 0x95c1db844f0d7e) (w 0x277c46840258132 0x126c5ba863791be 0xedc1cd8257004a 0x360a28099001a)) (q (w 0x18dc012c55516e9 0x20d21cdc09904ae 0x190e41883b793be 0x19263f889df0fdd) (w 0x192e179839b01a1 0xdac0dd86dd06a1 0xf720ddc6bf0c96 0x5400c83a90756))) (q (q (w 0xea6256844f07fa 0x27da1fec621175d 0xa945568c150772 0x12b422786bf0c97) (w 0x2641fe800b0cb7 0x62a32ec1bb0752 0x62e0e48a9d0ca6 0x62c2a184271381)) (q (w 0x192c256844f0d7e 0x113c35f83a90cba 0x6ec2cb81bb095a 0x15d41e388d48317) (w 0x113c32d885b1382 0x62c2cb8b07095a 0x62e00681450376 0x231a0ddc4ad0881)))) (q (q (q (w 0xe6a1d4c8d513be 0x6ec06883a907f2 0x1502220c1090146 0x12b420582570c3e) (w 0xfe455983e10a52 0xfbc22786bf0132 0x12b4585454187e6 0x11401c85410752)) (q (w 0x113c22083f10226 0x72417585708227 0x12b40e280c90376 0x155459c44418d7e) (w 0x188408780d10a83 0x1502087c09904ae 0x34404c82570c42 0x44c08783f10212))) (q (q (w 0x42622086430882 0x95c31085410751 0x190c1cd82a90132 0x43c17980d0821f) (w 0x83c1398a52821f 0xbc41548acd0626 0x130c00b82b908ca 0x14a41b582eb01d2)) (q (w 0x3240dd81d70392 0x12b40e2830b09ce 0xfbc1f98109021e 0x51435f800d0316) (w 0x16ac12382c0801b 0x17cc4fd40178652 0x2a084cbc70bee 0x1643ee410f85ee)))))) (q (q (q (q (q (w 0x44e19a833c80b3 0x1f3a0c5c90b12d1 0x234a0ebc4ab094a 0x157c3e8424786fe) (w 0xae6302801884e7 0x40a160cc550925 0x137c0074103849a 0x27e451a424d89de)) (q (w 0xc2e227858485d7 0x70a189c18f0e79 0x35416a41c389e2 0xd5412a42d5856a) (w 0x204019800684ab 0xc451a87910e36 0x18ac32383550a5a 0xaac10a4007863e))) (q (q (w 0x1dac116858e8063 0x100420e873312a6 0x8565c28693096a 0x8b627684e906a1) (w 0x28d457282151675 0x196401887910f3a 0xc7c16b80050c8e 0x118c03f40318c52)) (q (w 0xc61aa803080ff 0xc210ac3bd045d 0x13dc3f840318cde 0x9345f583aa845f) (w 0xca607e8b32849b 0x110c21b8b250299 0xf2c55483e2829b 0xe6e007859886ff)))) (q (q (q (w 0xc9644b83250fe1 0x137c1f9c01508f9 0xfca20ec4ef17d6 0x541cd43f38032) (w 0x110634c85308737 0x11f627084f307e5 0x7d437c825b026d 0xaec15c41378ab6)) (q (w 0xae622183f284b7 0xfb212ac31f04a9 0x27e45f442bb86a6 0x30419586290ce6) (w 0xe3e146838e87db 0x532252c4eb02a1 0x165c40c83e708ca 0x13e45b944b58772))) (q (q (w 0x200407d835d0b52 0x1b7c1e744ed870e 0x13e600d885a89e7 0x216a296c71b1261) (w 0x13e627c88630b02 0x13e442c8b8910b5 0x1604311852e89f3 0x14c631f849f0caa)) (q (w 0x14ba2a0c5211931 0xff642d89df07fa 0x150c2a285190489 0xff43e184af0a8b) (w 0xff642d89df10b2 0x219427c885d0d6e 0x15c64ef885a895f 0x110c21b859716e5))))) (q (q (q (w 0x163e2b888590b0b 0x12be27c885d095e 0x21722ccc57110b1 0x9622c7c4f90b1e) (w 0x193c2a483e706fe 0x171413b83b917a6 0x217425781c90396 0x15c442c858f09f2)) (q (w 0x15c442c84ad10ca 0x14fa12cc4f910ba 0x10f41228b730a2a 0x12cc2cc844b0a8a) (w 0x218443286b70392 0xdfe27c885d04b2 0xa821fec44f07f9 0x116440c42a18d6e))) (q (q (w 0x229428a8b730766 0x216c25182a1048a 0x3d42b88859095a 0x1f0c1fe818301f6) (w 0x217c428863d06fe 0x96443083f9001a 0x219427c885d0d6e 0x14a207ac3871036)) (q (w 0x724135840d0a06 0x128c3cb87c31242 0x13b40b780351522 0x21643108659095a) (w 0x1a3c42d89df0a5e 0x3442886bf01ea 0xfb8b8a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(3,172884213550892417266390324625393731174421),(5,16912810108),(6,123708011634800),(7,119860593524869),(8,15503646772),(9,163),(10,119860593524871),(11,114859316629765052390809620),(12,119860593524883),(13,16980287575),(14,589388334651804284785403324724320158236678),(15,38387195238940657437827097),(18,116556756394009),(19,8117414157133615939717),(20,139649050722388),(22,11806479192864883712017),(23,76171181955672715442585733),(24,314474553042879622396837797929),(26,572005537026596895),(31,113260906021007),(33,8302034751047588905117),(38,84628054391816724827807751),(39,84628054184646193965113349),(40,76171182113325643791237288),(44,138550612819992),(45,1474612),(47,5111711971772587458231506138464396),(54,386578382959305066761281567924922548912145),(55,38388006967746290789048373),(56,11806488200064943775769),(58,8707854109071897763973),(59,72845898136035275568423069),(62,11363577191111095369757),(63,9002997515050206601364),(64,11437553318590417379350),(65,9408852904619977990301),(66,76776124638460726039216215),(67,77380661402831324217852123),(68,139102516486297),(70,68010157747890537482051728),(71,515045321926098099812703469702),(72,11363757346091440709661),(74,96723437379950968213831728),(75,4219246330294658315468693994274948),(76,139103321989303),(77,1080963426908545158),(78,1148550411634614448),(80,9408924972108614131874),(84,10201243672),(87,548888),(88,619044377583625475190301294747),(89,11806479192864413949969),(91,14942159953224739758086),(93,1148557008301678808),(95,314474553411841525468658655257),(98,1724914395572043808),(100,9445746394417000456352),(102,815235655193903190),(103,132506655039661),(104,14228324376),(109,15435964502),(110,76473450461724038123675673),(111,990910679572979859),(112,562998337637621789),(115,7859209291242790887558),(118,2150098845719631791801134525636612),(120,292182262275129476396125159443),(121,127008761110663),(122,106114147401768),(123,945879886451055134942964211734),(124,14647012062339038109700),(125,1085491218207801384),(129,4427163474711649946977471386040681769197608985),(130,63475357754257671850197139),(131,9408924972108614017186),(132,563003283292266521),(133,139104060498084),(135,138551418593404),(137,1139543209829376162),(138,711652314142908550),(139,100066162573463),(140,2576175535806559587752570792615984),(144,1139537711398584407),(145,103367843577020005286076438),(149,1153060609606951132),(151,131956831617048),(152,16106831913),(154,950367285595668612),(155,345767763420894166524650919855268951285766),(156,116559507759188),(157,117108995047510),(159,126035128763687424691183637),(160,9224385467181551575197),(162,16107708528),(165,74356280566225577106915463),(166,8302016733900568805522),(167,11806479219254303629329),(168,9003002018649833971859),(169,544759509646406076895413289100),(171,1139543212849635536),(173,896314743211597958),(175,15436415062),(176,1040450274332835975),(177,9298154414233064145051),(181,314471831225602389870454898708),(184,1008926177124515936),(185,9408979020802975768738),(186,11275214934),(187,1144030863786229849),(188,11806208965891655467037),(194,69824693051417),(195,5111761502976050173715964948095124),(197,123159530356789),(198,711654505246302225),(202,711654512695975969),(206,100611085729833),(208,9224480049370997866674),(210,84628054292737532555853841),(212,126458065649748),(214,77077101530108245583274134),(215,1148538315798208669),(218,69826773688345),(220,1085484621473587345),(221,123709353992340),(223,6288274921542192697173355966676998),(225,77380587521266241588404369),(226,1085491219550183581),(227,8301989684811255152668),(230,131951194325124),(232,117111948386457),(233,64877024944153),(234,9445746396616225054880),(235,116558433886297),(236,97020982933966261701959712),(237,1153045213557809305),(238,604180935829842289425464361095),(239,118761216049287),(240,16376242339),(242,1315075283132653572),(244,8301750989632757203089),(248,1139543211976958114),(249,810742502202318980),(252,9408924968811622555801),(253,69825498357785),(255,8191345248066774179987),(259,116558031536260),(260,1085486271211012232),(261,93394205601230858849075253),(262,819750800968704134),(263,1035923583082487942),(264,1035932929870848134),(266,118761215697029),(268,1040450275071107208),(272,100067437764742),(278,1139534415615705294),(279,1139532216054497308),(280,1878069769794920477),(281,1040450275138216071),(282,132506654777517),(283,77380144857956366622785709),(284,132505782591621),(285,72543888064565304504762502),(286,5213203264276220065956782671282351),(287,102266259734690),(288,47834460512309),(289,1139543211977179324),(290,8302030245798761267240),(291,16980377696),(293,105016045478050),(294,68010231742054406217244806),(295,38388006841624609830600733),(297,38387896201687066527186975),(298,38388006967725399397015572),(299,16913170556),(301,74357940935334443680751763),(302,8302025743848468381855),(303,1085486271747956872),(304,1085491218207809689),(305,64877696311349),(306,1884279),(308,120960574963865),(309,1085491220154163353),(310,115457101795695841719476255),(313,954846691806052438),(315,16108011688),(316,1144046262788145295),(319,11806488200064071442464),(322,134155586904269),(323,29319845722928920371060767),(324,314471832996512338944708681748),(327,5906292789),(328,837766848812695697),(330,77380587498748243787415740),(332,29319845718411576177057817),(333,631425893596686128687860695199),(335,11806488200064943783967),(340,9408924972109419520162),(342,1139534415615606868),(348,1080987620258488526),(349,309520675531348156986387849238),(350,124824837894019089818902550),(352,631423173033954123608812257442),(356,9298258023415256064196),(357,68010158000121807321170079),(358,9298244455434923278420),(359,7822284264151601283133),(362,9002970478057132163219),(364,1396149973036613654),(365,9408924972107875860648),(368,124825169939925362268364831),(369,77379554463061318959358109),(371,16980394189),(373,11400659863432441069628),(384,11437553313092724842521),(385,1135042911891194052),(386,1720444884026351671),(388,14020088509750529458235),(389,77380144799408471955210376),(390,14228570166),(391,9335137988668292710604),(392,9445818456959310102681),(393,2576153250165031459983562138394644),(401,4612122914324849532953),(402,864776898751414333),(403,5192923324204827137583255054090392),(404,86865109786647),(406,126458065199188),(408,9445872514449899380905),(409,1153060609002537147),(411,131955623100457),(412,67405731983802640153305221),(413,1711436585125765173),(414,1139543209829433506),(415,83571407241301),(416,2080887),(417,1085491218409005201),(418,1135012671898681500),(419,11843381719552337100862),(420,72240955565824604694970503),(422,77078356093389130196861087),(424,119860996194508),(427,217895582757038166813528195080),(430,77379554476576516424859807),(433,11363757329598631878681),(434,972894631594729605),(435,77380661434348274332631200),(436,1139543211976958038),(438,77380661434348274130878550),(440,9445872513898264404125),(441,860288145685758111),(442,1148522920622260386),(443,140203907670151),(444,945889557857517472536567668761),(445,114852565098911130903347229),(446,9445881522748665897046),(448,6510272565),(449,1144019871287656606),(450,126458804101254),(452,9408979020801498726486),(455,792320012706673068033370742801),(456,7822243730107432730708),(458,1013431426018992285),(459,972891882614456455),(460,11806479192865823432752),(461,981900731069595794),(462,75566055071188231870718099),(463,103670074941846170930438166),(464,314474553190408538990576066592),(465,9002984002601855688837),(466,972891881876037765),(467,134156593717453),(468,15436775526),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(475,1335381),(480,139104396042404),(482,2211045119104011747347490360803356),(486,9445746397716005167311),(487,126457663250566),(489,1148550411634614491),(492,14093884489945819127863),(495,12953264180),(500,1745059),(501,140204713058492),(502,37783433354930146722947097),(504,923326993851793540),(505,131956026753228),(506,8080498149338322731155),(507,932334193106534532),(508,9408924972110761697442),(509,986377388634980484),(511,76775866424604137023455430),(513,8117540287063797563573),(516,9408924972110761820336),(518,9445818456959243264153),(520,1085491219952836761),(521,8707800064226497757277),(523,12953395252),(524,9408978994412616089624),(525,8117553797861740028052),(526,1080987620459790493),(528,77380661380303427321823394),(529,7859263342685864657033),(530,693275741697813286195451600913),(535,824242854582845526),(538,1135030266232430748),(541,7969952805530478215300),(543,623995533130283243535077122244),(544,314470019017617731374748778528),(547,972894630655205523),(550,72845344589573134576918664),(557,1148557006153965730),(558,140200551833772),(559,633898146381262184739090473129),(560,14757800630218742456338),(564,2352969983477604496554597858672669),(568,77078282337941328869294242),(569,7969714102104837243013),(570,72846562295392469364818062),(574,1139542661952872654),(575,12953509940),(577,990910679573102740),(578,314474553190408538990575878175),(579,1139534415615606870),(580,69827377684505),(581,9261364524272049627284),(583,14228652096),(584,124825391327876395779416086),(585,5172618633494152180603390147264674),(586,1144052852273643575),(587,139101174472756),(588,1148541615004549206),(590,134155586535557),(594,9003024536647970824339),(595,1153061708514320560),(602,8302025743848871051400),(606,40047212550011432054119468881708285984),(607,132506251894917),(608,123709353599124),(609,810733705035423879),(619,69826773704729),(620,139103656788055),(626,9335151509363181977757),(633,69521425910060839970529434),(636,11275083816),(637,140753663271088),(642,7674638256168789745804),(645,11843372710703680684092),(646,139104395993264),(657,16980426854),(658,139653010940062),(659,130857387475110),(662,15975411826677053300758),(663,756672912958324776),(664,92365487005736),(672,77076658808251026444042385),(675,26374619235),(677,1265559877963931670),(681,15839297700),(682,14227808281),(683,1135039062996590796),(684,2474746160557239841457292339200020),(687,116556152340505),(689,77077913330981370322059426),(690,14093884496544365289527),(693,287221736446443472858439221268),(695,950348592085876873),(702,120960574529683),(703,1387138925356941332),(704,8389402711),(705,66497856775238581778325651),(706,1013427028173848616),(707,959381083732123783),(708,16107864176),(715,15101288661),(716,14228455464),(721,9297807599672186118169),(723,14093884491596093440062),(726,84931724737819969954897952),(732,139104327958615),(733,1148557008704381135),(735,9408924972110560370878),(736,1148557009375371469),(737,38388006882151508784439321),(740,633902378470275654318923940002),(741,631424986791600399434116333730),(745,702645110525304853),(753,9445881518898898518175),(757,9445746396066469249184),(765,14093884494345342009395),(767,130568490055422470280331314),(768,9408924972109620846768),(778,8892371098751481798852),(781,4612235504314862706717),(795,17047388286),(801,1736867),(802,16107044949),(804,14228357148),(815,1139534415614607388),(827,14020088505352482988085),(834,77380587633858429484122274),(836,1139543211373142164),(837,9335151509363719110844),(843,1720444884026638398),(845,2576175539735826751410799137669158),(851,1153061708313116862),(852,113260906135695),(853,77078245444448234050519202),(867,1787965337157812228),(872,7748447747163028619411),(873,126035128903311657187844116),(874,37782326460230224746815508),(876,3547445),(877,9445881521099398504638),(878,9445881516150522241214),(881,633902378027517747959585759394),(882,3449113),(883,3514649),(884,3547417),(886,3514653),(889,3252517),(891,3186983),(892,262474118076930293647676858374),(895,1783483730447679532),(897,14905541226988472623148),(898,1842030525603495980),(899,1153060609606951100),(902,14295441555),(905,3383607),(907,3137847),(909,3547447),(917,3547457),(918,14093884498192089227295),(919,75565944255605904046964895),(921,14942340130748496445506),(922,14647120165776485146642),(923,14610298737421724516418),(924,27381252195),(925,126035018231867610875183154),(927,3285353),(928,756685010740740136),(929,93696104730988573517668377),(930,126035128817741066922393660),(932,959367336615452819),(933,2393564522011669832017055712542742),(935,3514711),(945,1143994578694602878),(951,9445818456959310078105),(952,80273342496854),(958,1035908187637710950),(959,684627416702812184),(960,26598766387497142648471569),(961,1008886589873487968),(963,118761551200403),(964,990910679572783237),(965,1085494518890045575),(967,15790975927630359339028),(978,1139543211976663193),(991,8523546677),(997,1148557009375518910),(998,118761551691912),(1004,9445881521099197178046),(1009,815235655193903188),(1013,1777731),(1014,132506252386440),(1026,124259109470341),(1036,123709823819986),(1038,1139531116745236676),(1045,140204713058524),(1046,103366404595866019574505497),(1056,134156258173124),(1057,16174915748),(1059,1013431976714248337),(1087,7785422935),(1088,134155922342052),(1097,11806425149670295044141),(1107,4686035992508094652447),(1111,1153054011731747021),(1115,707149264137011284),(1117,1144046262788145329),(1120,7859069664260307075112),(1152,11806208974138932191261),(1153,123158187941952),(1154,123157516853302),(1155,131956831862838),(1156,7919566933),(1157,15034122329),(1158,15033114709),(1163,11806488200064943972400),(1166,3383639),(1168,3416445),(1169,38386863157002839190274080),(1176,11437512784544503603222),(1177,9408852908469007302810),(1179,3383679),(1180,7822108621017824526366),(1181,1153061706366836926),(1188,8389574744),(1196,1148557007965921461),(1199,633902378027486230457500319903),(1200,119307280056404),(1201,4381493223491685054086858595696774),(1202,119307280056406),(1203,2548021),(1204,7919566901),(1208,64878971461719),(1212,1720444885033402462),(1217,14093884498194169970750),(1218,9445881522748867313852),(1219,14093884496543291547703),(1221,139648580722783),(1223,9408979022453115945148),(1224,1085491219751551112),(1225,11806353092076257116189),(1227,5906276407),(1229,17047142519),(1234,1148557009375445188),(1241,7785349175),(1244,5906030645),(1249,3416373),(1253,3514709),(1256,725163659089330240),(1259,1491063),(1261,139104396099809),(1262,14563590197),(1263,712789),(1264,1148557008301629628),(1267,9445872513899069612189),(1268,8892402623948336406704),(1269,77379554463061318557016224),(1273,689133764974657566),(1276,3121461),(1278,11400650854583918886972),(1279,309521886338902304169849552916),(1280,972894631258988692),(1281,7969714099905612644497),(1282,11437553318590417354790),(1284,14056941434712359321636),(1285,9408965504507206557855),(1286,15168348324),(1288,309521886338902304169849667620),(1289,549702807101422341259813699608),(1291,38387896201690914952200230),(1292,5829855722268025618455),(1293,9298258023415256023236),(1294,1139514621721690274),(1297,11363716799950899028004),(1301,11437512784544503603238),(1302,11437553318590417379366),(1303,63778184683575),(1306,14020097521899197399100),(1308,287221736446443471758726266900),(1309,8523776088),(1310,1153054011731607725),(1313,309521886338974364513270726688),(1316,7969952822025031950489),(1318,1720444884831944766),(1322,77078245480485829578571935),(1323,9224227824150620070042),(1324,11437373174605322436639),(1326,9445881522749001547966),(1329,140203907670214),(1332,93091568047714663261249556),(1333,75566940623001156706558099),(1337,9408947493956987871391),(1339,93696104744499372399837215),(1341,14020088513050473570349),(1343,19647332212727234408218646),(1346,1153054011731583152),(1349,126458870366249),(1351,1022438075987951764),(1354,9445872500154570481824),(1358,126455112728600),(1359,9445746397715199426649),(1360,5131994375935777747448446611333268),(1361,131953609588777),(1362,16913170549),(1363,6912933941),(1366,1153054011731746992),(1372,9408924972108614082722),(1373,118761551708308),(1374,134156593676493),(1378,117112082473108),(1381,14093884491595489198127),(1383,1148550411634270377),(1389,1396180210076278806),(1390,7969930302377627287687),(1391,139104395755684),(1398,1720444882952659003),(1402,140203907670182),(1407,277331515939624790701357154348),(1409,140754468700365),(1411,119860593524822),(1412,9408947493957323702462),(1415,77078097884006443927306402),(1417,9335070422577039343748),(1420,77380661402830224773333190),(1422,292173496603584993957834391574),(1425,15938423779432348647456),(1426,123709689569415),(1430,77380661420849022000152751),(1435,53332018651161),(1437,14020088513050138124341),(1439,9445746394416597434527),(1442,1085491219751534728),(1445,959366236768223379),(1450,1135026966690889852),(1458,106389051190802268360810527),(1463,132504305901737),(1464,123709823819924),(1466,8523849816),(1468,127006747828393),(1469,1148522919883980959),(1471,7919542297),(1476,6510272597),(1479,7919566931),(1481,66497856775238581576958099),(1482,9445881516150320775343),(1483,14563590260),(1484,1085469776657326242),(1485,77380661420849021262028934),(1487,68727396376661),(1491,64878971363353),(1492,120960574963860),(1495,7785340953),(1496,139103388999853),(1497,8389328951),(1502,64877696294965),(1504,11806353092075787255839),(1507,64877696032793),(1513,15503892644),(1515,9076883578784056729766),(1517,68725987008567),(1520,1108018014988288207),(1521,140203236540623),(1523,118761215557701),(1524,11363757332347545362452),(1525,1013431426018943123),(1527,115457101795695838296924199),(1528,1085486271345229960),(1529,53332153114679),(1533,11437733491712570310678),(1536,132506654990502),(1540,9445881522749001294014),(1543,77078356138431724748464290),(1548,15168086149),(1554,131951596216344),(1568,936862535100989575),(1571,9445818463005819134127),(1573,5838905369),(1575,2576128490155799620174094575067180),(1577,11363577191111229612061),(1578,140203236188335),(1580,9408979020804250935458),(1588,126458870956128),(1591,139653413142654),(1596,124809201172684),(1605,77078356151939224357576866),(1607,1017934476562047109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ee07d84f910b9 0x216a12ccb7501e9 0x127c42d42a18a5e 0x259c1b1425984b2) (w 0x9145b8437f8e86 0xece12c885d1182 0x15cc42f83c700a1 0xbe433780fb10c2)) (q (w 0x12d207dc3b300a3 0x1540288245095a 0x96442e881b01f6 0x1d0406f81f280a3) (w 0x286c01185a109ce 0x2f4c2a483e70a9e 0x9dc2c286330772 0x12243e140df895a))) (q (q (w 0xa8407a885b00a2 0x126c51d405188d6 0x3ee2548bb281eb 0x1b4a072c0e500b5) (w 0xc7c36a42458c52 0xa8615a805a84b3 0x20c44b4811300b5 0x7c4485411393be)) (q (w 0x19344ef88310226 0x155413087ce8227 0x25a420b42619216 0x277c130864d056b) (w 0xcbc4b4805a84c3 0x1ae42868b990666 0x128c31f801f048e 0xbe4130848e85f3)))) (q (q (q (w 0x231c2b981a9119a 0x21620d4c9df1062 0xcd417b833d066e 0x6a409089df1062) (w 0x26c55042618236 0x81410086490cbe 0x29fc29781830336 0x23340fa85770b9a)) (q (w 0xf0c2d280dd0a4e 0xde441683d9048e 0x15243a7879d1762 0x2b6c2f787190e36) (w 0x984247835509ae 0x202c07e88310cde 0x4844ef84a3006a 0x8aa01ac11b0352))) (q (q (w 0xafc074409b85a2 0x35606a805a81bb 0x16a074c2d100b5 0x18d402d41a98c62) (w 0xb4617d805a84c3 0x16a176c2ed00b5 0xac402d42ef85de 0xace159805a8563)) (q (w 0x16a17bc32f00b5 0x7bc02d41eb83d6 0xbe615f830683df 0x7ca17dc2bf05fd) (w 0xafc1a241f3857e 0xb4e169805a85ff 0x16a183ca4900b5 0xd9402d432f943a))))) (q (q (q (q (w 0xd164ac805a866b 0x16a1b2c9e700b5 0x1b4402d43798fc6 0xf665a5805a8767) (w 0x16a09ac2bf0269 0x106402d40e781ce 0x10665bc805a87fb 0x16a225c2bf1625)) (q (w 0x306402d44599762 0x5ce0b9805a895f 0xc9a042c2bf0109 0x1a1402d4327857e) (w 0x48615f812089af 0x16a02fc2bf00bd 0x111c02d44038806 0x106e20d805a888f))) (q (q (w 0x77211dc23b00b5 0xafc26141dd857e 0x61e15f81868987 0x2c2211c2bf0845) (w 0x16402d40b1857e 0x336066805a80b3 0x16a087c10f00b5 0xafc21d42d585aa)) (q (w 0x8d611a805a857f 0x195202dc09b00b5 0x40415d409b93ae 0x10ee16d88d48577) (w 0x15d431b83f911a9 0x216c41a861b0cb2 0xf7c179888505fa 0xfe646184a90fa2)))) (q (q (q (w 0x20d41fc81f111b9 0x7dc60088d483e3 0x1964406825303ea 0x12645838637167e) (w 0x19243d284ef04ae 0xc44206850103e2 0x72424d826b0d7e 0x221417e885b07be)) (q (w 0x230c25487d105e6 0x1f4417e885b0262 0x12720f8c8c30952 0x242446141f78a92) (w 0x7c64eb81f104a7 0x7c4006817505e2 0xfe65d988dc82eb 0x236c006888506d2))) (q (q (w 0x10364eb896886d3 0x127627184f507e5 0x364162862b1185 0x155c46a44ed816a) (w 0x203227cc5c50ae6 0xae2281c80b13be 0x185c55d42b9886e 0xf9c01e80e70476)) (q (w 0x313a073c44707ba 0x5640d287810b5a 0x1324250819b0642 0x1b94081415989a2) (w 0x40e3908725123a 0x40c4c981790e05 0x141c0d187330e6e 0x40e26884c90942)))))) (q (q (q (q (q (w 0x13436380b701e1 0x13c1a787030dfe 0x16b44c9817904fe 0x141c0d1810303b2) (w 0x841d5404d8942 0x11940a683dd0986 0x20641dc84b516e2 0xeec1d2404f8b2e)) (q (w 0x3c60a2889e816f 0x482081c2b30e5d 0x15dc42c841705fa 0x5e64638113119a) (w 0x20c419e419b9186 0x105c09c41a5892e 0xaac16f4139919a 0x8ee2b988cc83b3))) (q (q (w 0xdea077c0ef037d 0x9b20dfc6270656 0xc7458e426d8c76 0x8bc46e427f8556) (w 0x154a117c31f063a 0x8e41f342b383d6 0x1c17582c48473 0x1e26782ab063e)) (q (w 0x92e52e824b0bc1 0xa8c2a9840b00bd 0x17e226859300e6 0x96418f813f0e89) (w 0x10ec46d413f899e 0x96642d85770aea 0x6744424297852e 0xa8e1798896833b)))) (q (q (q (w 0x1804542893b160d 0x2ae42d787d90cce 0x1ad441a857511aa 0xdbc12c42df90b6) (w 0xbf444b82df05d7 0xa8e46d88970546 0x12ac1dc845f11a5 0xb7e3e8849b0aaa)) (q (w 0x16bc16f840d082d 0x236c44b82a30d6a 0x12ac55688d285bf 0xa9416f82b50fa2) (w 0x275c46d88970d6a 0x1ad42f342b58546 0x12ac22788d285bf 0x1ba421242f38fa2))) (q (q (w 0x147c299880d0ebe 0x11143d88b07034e 0x24ec280843308a6 0x234c22484988643) (w 0xbcc17586a70642 0x216c3e888850d6a 0x9662db825885d7 0x96414b82eb05bd)) (q (w 0xa8c46d8897056a 0x20d4050815e84b3 0xa5e2ba885a8143 0x96444b80a111b5) (w 0x28644b825905e2 0x225a06cc0d91589 0x12c43e6422f845e 0x96638683e90ade))))) (q (q (q (q (w 0x912151c40509f9 0xe6a15ac32b09a6 0x153c1f18407083e 0x185c25883b90c66) (w 0x1c341f4856f08c6 0xad446e425984b2 0xfca15ac8d30fe2 0x165c2738b2515ba)) (q (w 0x73402a82690772 0x12c412c83a30e1a 0x79c03d42df8c66 0xc54148822b0126) (w 0x21c096817b0706 0x186417e86c505fe 0x286c25b84bb0972 0x11c02084570606))) (q (q (w 0x10d420282a3008a 0xbd404481d107c6 0x2aec18383e904ee 0x73416f805502c2) (w 0x18cc25883a30e1a 0xee412c80d904d2 0xf7402a83aa810f 0x4b4279408987ce)) (q (w 0x221c0cf82ba8127 0x1fcc3d98899101e 0x2402096c8d3059a 0xad4117880d0e46) (w 0x127c48189050fe2 0xbf4049812d12d2 0x364183846b05ea 0x114c2278abb016a)))) (q (q (q (w 0x5427084bb096e 0xe8c0448439080a 0x9a41f4870d0c66 0x21c1f1826504b2) (w 0xee4258805502c2 0x25a424f815e8127 0x5840498c6904ca 0xe8c044844f00aa)) (q (w 0x21c1f4870d0c66 0xee42588259060e 0x13f4032844a80ab 0xeac1fd83af07c6) (w 0x224202844f00aa 0x36413483a3010e 0x1c342588259060e 0x1561dc863307d2))) (q (q (w 0x1f42043c30f09f9 0x2263f888dd0212 0x128c1ab409384c6 0x1ecc3e9832b0332) (w 0x24c46988e70fe6 0x283430e863903c6 0x113c02580550c66 0x74c3e940d988a6)) (q (w 0x1524132809311a6 0x8406e80a701b2 0x138425c8abb016a 0x113c21c808708c6) (w 0xee41f183dd080a 0x28ec014409380aa 0x56c0d0864f014f 0x13f423184b91576))))))) (q (q (q (q (q (q (w 0x10d41e78bd3074e 0x18cc235801b093e 0x36629586250126 0x2f1a096c63d178d) (w 0x1f442c8884104ca 0xee431980d90112 0x13a412340d980aa 0x68432788e883a3)) (q (w 0x12e455d815b16ea 0x2f4c1d384fd08c6 0x234c21a84a3079e 0x15431988e70fa6) (w 0x68606c81d10126 0xd2c07681811019 0x3b645488d7071a 0x225c0c0c6bf08bd))) (q (q (w 0x574035806901da 0x2940518199023a 0x18c1d587b10f0e 0x1c8c2ba885b016e) (w 0x91446a86e70dda 0x1854213842b0f1e 0x1fc446e8b070656 0x1541dc83e90ba6)) (q (w 0x1fb40258597089e 0x2aec010806680d3 0x6042a184230396 0x113c02a83b9070a) (w 0x1a2035c6bf0fda 0x3640e884c71896 0x1a604981a109ce 0x17401084231575)))) (q (q (q (w 0xd2c50940b78772 0x67c140838d00da 0x2a74031879f005a 0x1e3c12286ed0e46) (w 0x10ac195806b0f92 0x2d420a8615084e 0x2bc3ee87d70f76 0x1e1c05280a30032)) (q (w 0x139c05b83ab00d2 0x7440d087ed0b2e 0x131c02a83b907d2 0xf3a016c0d90126) (w 0x13f2031c3ef074e 0x185c02b8abd0fda 0x77455d8689057e 0x18cc01680090986))) (q (q (w 0x372016c0550772 0x120c30b8465191e 0xee4319802d0902 0x2fc400a402d80aa) (w 0x4d41d68abd00ae 0x1e240a8861708c6 0xee431983e90902 0x10e42c34069805a)) (q (w 0x11941cd8135075a 0xe5a035c3b907d2 0x1df2036c0150872 0x19c10f8527025a) (w 0x28342a784530bae 0xebc3c183e307ba 0x2aec06983ab0efe 0x15431983e900d6))))) (q (q (q (q (w 0x13d4271806d09d6 0x19e1dc802d00d2 0x138c03380b70471 0xb61dc802d00d2) (w 0xe6c03684af07ed 0x280455d807f0c2e 0x111c31983e901ca 0x21a033c3b9005a)) (q (w 0xeb41ee8403089e 0xfa41d583f107ee 0x19c1dc802d088e 0x1b422281de80d3) (w 0x12bc30b833480db 0xee4036806880ff 0x2a034c02d00fe 0x24e255806d96ea))) (q (q (w 0x2aec051c0e90aa5 0x1a423183b9005a 0x31a40498c6e814b 0x2de25182f28127) (w 0x175c35080931539 0x20742cb8055014a 0x18342a481df0972 0x111c1f4807f07f6)) (q (w 0xee40168403096e 0x2a049c06908c6 0x28a052c6550c42 0x77c55d80930bb2) (w 0x111c1f4807f07f6 0x1a423183b9005a 0xacc2ee805a8127 0x77c01e80470126)))) (q (q (q (w 0x111c1f4807f07f6 0xb403484631576 0x1604005403d8772 0x6543d9404798d2) (w 0x16e0c1817b031a 0x4943748b2318d1 0x15454e805b016e 0x131c05a859700ce)) (q (w 0x152422984330976 0x2aec0ef8403096e 0xe402b804b08c6 0xfec01e83e3006e) (w 0x111c1f4807f00d2 0x283201ec3b9005a 0x118c55d803d01d2 0x292016c02d00d2))) (q (q (w 0xb424d803d84ca 0x16e13289688097 0x19e00d82970a45 0x1644052404b8096) (w 0x12c53188410682 0xf5424d83b90c66 0xd044b4404b805a 0xee420c8a6300d3)) (q (w 0x12c01683d50936 0xb424d8b7480ff 0x28e1328b968127 0x296016862100fe) (w 0x21a05bc5a30fb9 0x1ec2043c4f709c2 0x2dc00d87d1034e 0x3664b482b2816f)))))) (q (q (q (q (q (w 0xb424d83b90b22 0x2e542ec82b281cb 0x13140a4823f1896 0x23fc40a866716f6) (w 0x1f745aa85070a12 0x131c28080e511ba 0x126c1f485350a66 0x2dbc21c84450866)) (q (w 0x1fc13283b90096 0xb422980a5016e 0x3f45fd40b780aa 0x223446e87dd0456) (w 0xbb42f88adf0bba 0x25a432a81eb0566 0xee405b875f0e36 0x12c1ed849b00aa))) (q (q (w 0x294016807f04ca 0x1fe24886e08097 0x29623284630735 0x1884469863f172d) (w 0x12c05bc24711ce 0x12b42228439014a 0x18fc4ee404b805a 0xb425680b681cb)) (q (w 0x3a602b8c40816f 0x3b62f185d514a9 0xf8401d803905d1 0xee022814a8073) (w 0x1162ca81ef0aa5 0xb424d859100d9 0x126c5ba88dc823b 0x2282092c591005a)))) (q (q (q (w 0x1064477801f021e 0x49404987dd12d2 0x1541dc8591023a 0x2dc320802d0936) (w 0xb424d80d88127 0x3661dc80930c82 0x43e32089dd0059 0x4762ba8b7511dd)) (q (w 0x14442f801f10a5 0x57c54e801b023a 0x18cc049884101b2 0xb424d80550772) (w 0x2ecc005401f816e 0x2e00d802d0936 0x20ac2ef842d010d 0x16442e089a50d5a))) (q (q (w 0x14601684ad0772 0xfe2043c60d1611 0x237c24d804b00a2 0x2c049c02d003e) (w 0x19044a488148017 0xf640b18a8e81b3 0xfdc4b480d505aa 0x1ad408b83e100ba)) (q (w 0x21c3518521070a 0x126c02a863307d2 0x2dbc32082d7005a 0x184430680930036) (w 0x12c00580e90a92 0xf8206ac5b50772 0x1a741c284a70452 0xee4005804b01d2))))) (q (q (q (q (w 0x10c413a808a822f 0x45c1dc80e90372 0x16d4025802d07ae 0x2c5b783e916f6) (w 0x176c5cd408b8772 0x84404583e10456 0xb5c02580e901aa 0x1524308860d0016)) (q (w 0x2862045c3b90aa6 0x131c54740d58652 0x64408f8299016a 0x45e5d987dc81d3) (w 0x3542a580d901d2 0x3a600d834b16f6 0xb424d8055022d 0x47a08bc0930036))) (q (q (w 0x2c3c450407f80fe 0x2a3c26384b7050e 0x2ecc477807f016a 0x152400d81170322) (w 0x2dbc07480ed01aa 0x18441f4849b0016 0x31e41dc85530c1a 0x15401688430116)) (q (w 0x36405b80930a12 0x154c0458c7901da 0x1844306801b1086 0x2c5b7809301d2) (w 0x154016849b016e 0x7aa03fc3e90772 0xb424d807f1372 0xb424d84950016)))) (q (q (q (w 0x7e049801b003e 0x7aa035c46300d5 0x7c0058a0d021e 0x172c17f8a568017) (w 0x138c25b84bb0ac6 0x1a200fc3750cce 0xd0203fc02d0936 0x25a44eb8265159e)) (q (w 0x16a045c02d0936 0x24e016849b17a6 0x7c00783c700b5 0x8c1f0806300fe) (w 0x18cc1f481f30012 0xb4025849b0772 0xbe200fc08b0126 0x33c02d40638d6a))) (q (q (w 0x7e016849b003e 0x164400d884102bd 0x22c1dc8633003e 0x22e2c0888c803f) (w 0x7c049c8850036 0x223200fc00b016e 0x2214447801b16ea 0x33e016800b0936)) (q (w 0x1b447f858111bd 0x33c00882ed00ce 0x7c01680b70936 0x44176803c80cf) (w 0x14400f802d0936 0x22a00fc04b00ce 0x7c442804b00a2 0x7e03380b70016)))))))) (q (q (q (q (q (q (q (w 0x2e05b800b0125 0x21a01ec0e50059 0x17a2033c3850b6a 0x16542a9824900c6) (w 0x12c02a83b916de 0x25a41bb826480c7 0x2243a480e30ee2 0xb424d8055007a)) (q (w 0x12c028800b016e 0xe601d8038807b 0x15c13d804107c1 0x7cc2db829303fa) (w 0x186415b8a0d047e 0x194402583b90072 0x2c1f4806306ea 0xf840ad82e88077))) (q (q (w 0xee40f98227043a 0x18c1ba86510096 0xec08a800b07d2 0xf3a020c055007a) (w 0x1ad4596405180ce 0xf8411182f9041e 0x184430c82e900a2 0xec08a8041141a)) (q (w 0x194402580550772 0xfa40318375007a 0x1441f0403b8016 0x240158021141a) (w 0xdd402583b90076 0x8600583e900c6 0x18c01085490581 0x11ec005863307d2)))) (q (q (q (w 0x29a010c07f005a 0xf841c284290d56 0x16545f080090046 0x183c30980a500d6) (w 0x2ea4506854f157a 0x11ac3128021151e 0x126c1dc863307d2 0x2c00f804b005a)) (q (w 0x1fe40ac804c8013 0x23dc43188a10f6e 0x2dd422087dd11ba 0x10c40a985a5032a) (w 0x14c01b8079039e 0xf84014898b0a4a 0x1fac1a5837506e6 0x16441d680390792))) (q (q (w 0x12bc3078465014a 0xbb4506854f157a 0x11ac5478ba90836 0x126c02a863307d2) (w 0x7c05b804b095a 0xac423f83b9008a 0x2c004801104ca 0xbb40234021805a)) (q (w 0x2c008802d095a 0x1a2a011c8dd0012 0x164456f854f05a6 0x2400f83b90c66) (w 0x44051401f8042 0x1884016800b0012 0x1a8a004c01f0046 0x311c197400b86ea))))) (q (q (q (q (w 0x14c442e401f8cfe 0x8e4ef852e8043 0x77a014c6b30db9 0x6c06f85850772) (w 0x18845cb800910b6 0x8442d863f0046 0x8e3128a688043 0x9fa010c02110b5)) (q (w 0x312015c3530202 0x6d2016c72d06b6 0xd6456540378c46 0x8601085988073) (w 0xce51580331261 0x17e403e89f9037d 0x1e3c4e584790bfa 0xf626e822c8077))) (q (q (w 0x237c4ef801b11a1 0x1164ef81748083 0x15cc291404788d6 0x7c4274862f1916) (w 0xe1c16b88350142 0x69420b82768097 0x5e42ad84a31372 0x10402580470036)) (q (w 0x12cc0e483668083 0xdb2025c6bd0f9e 0x12c00d87d113a2 0x1af41c3852b008e) (w 0x277c02a88d08097 0x10402587df11be 0x3c42b9819a8083 0x72435e83870622)))) (q (q (q (w 0x1e72025c055008e 0x4e432385a70a5a 0xd84080811301e2 0x76c2a185030a02) (w 0x66c02582ad086e 0x1af41c380551186 0x11c0e484b30082 0x1f4400d80d0808f)) (q (w 0xd40ba4047808e 0xa52020c0470082 0x13a435e84970772 0xc9a025c041095a) (w 0x372026c4ad0b2e 0x5341e683710672 0x2dc4026861308ca 0x12c1f488190b2e))) (q (q (w 0x46c02084e9095a 0x82020c6bd008e 0xab44c7404785fa 0x624015404b8b76) (w 0x2fbc515402b8c9a 0xd7c3238713126e 0x14600487ce809b 0x1f4a029c2ed0041)) (q (w 0x277c02840638b02 0x19e195867480a3 0x1ae3d789df0f61 0x20d4340801f090d) (w 0x10404c8884803f 0x1984357868280db 0xee063803a80ff 0x148a043c52b016d)))))) (q (q (q (q (q (w 0x2a7c3df408997c2 0x237c0ab801f085a 0x121c21e86b906fa 0x237c07a81d48117) (w 0x2c1a049c6b906fa 0x18443318093157a 0x230c311808b0256 0x14ac05b86b90c5a)) (q (w 0x237c0db833e8117 0x28e2049c4e91186 0x24dc2d280c70bf6 0xa7c3908157003e) (w 0x188c049880d06b6 0x13a429c87f11186 0x237c036889702ca 0xc5c35c837d0682))) (q (q (w 0x276a00fc08b0306 0x1c8449b86930b4a 0x22c0c18317053e 0x237c036889706b6) (w 0xd0400f812b0cae 0x9ca00fc6b906fa 0x7c311880d036e 0xd0404580871186)) (q (w 0x221200fc6b906fa 0x15d4044406d85de 0x182c30883310042 0x7c1218707090e) (w 0x7ac010401f8d72 0x2261688020810f 0xb6a045c659037d 0x20e41b7836b020e)))) (q (q (q (w 0x180449d81708127 0x199c41c8ab9150a 0x16bc32780930d46 0x15448540938d6a) (w 0x12dc2078b068147 0x2de25684a4814f 0x95a062c5750751 0x6c18640cf96ea)) (q (w 0x113c15c40d5910a 0x3761ef83fc81b3 0x7e206fc6411261 0x44408240e38966) (w 0x32625680c881cb 0x762074c3950499 0x240b940ed8c82 0x416357837c81eb))) (q (q (w 0xca083c01b0069 0x194400540338c82 0x43e31688808017 0x12d2089c57b15fd) (w 0x19041bf411587d2 0x4760c9838e822f 0xaea05fc659017d 0x191c07b411f8c9a)) (q (w 0x496356824a81ef 0xea027c4ad009d 0x18ec25e403b8656 0x4d614e80208257) (w 0x8209cc2a50041 0x105c010414985e2 0x53615380208297 0x820a8c2930041))))) (q (q (q (q (w 0x15c010406580ca 0x54e17a802080af 0x820acc2010041 0x80c010415b840a) (w 0x57e0f3802082bb 0x820b1c1ed0041 0x894010405d80ba 0x86115802082cb)) (q (w 0x7ca0b8c2130419 0x84c17d41738426 0x5ee00481cc82f3 0x81a0c0c26f02e1) (w 0xeac2b3417b82f6 0xebc0e685af0026 0x18a451d418d8ec6 0x1d8c327818c832b))) (q (q (w 0x9601288ce831b 0x5f20cccc4b11b9 0x8fa0a3c1470a2e 0x2fa20a8c13502a2) (w 0x5e4032417d863e 0xef401741798266 0x1941f2419b82c6 0xa140ef83ac833f)) (q (w 0x120430b8465191e 0x12b431981e1077e 0x6c3e741a189ce 0xc6c44941a78fba) (w 0x2e415782c6836b 0x6e61a9856a8173 0x6fe1e5815b0a4d 0x72e2a481631009)))) (q (q (q (w 0x28c3e984a311a5 0x3de49b80f68147 0x8220e6c0111515 0x78c01041cf876a) (w 0x28c32a41d583ea 0x91c47386210c7e 0x18840518a3a83b3 0x7762d781be83b7)) (q (w 0x220a0f0c15917ad 0x10644a80410132 0x2662ca81350bd1 0x79e2048a3d08e1) (w 0x540bd41eb8b5e 0x10f4007c00f0032 0xf4c09c8601150a 0x166c2f240158b5e))) (q (q (w 0x146c00740198892 0x136c06c41ed86ba 0x7be25685430a7e 0x18b42cf815f0aa1) (w 0x7c60ec88d282bf 0x231a0f9c2651211 0xfac12b41f98476 0x62a0fec317063e)) (q (w 0x704324420184ca 0x1924263803a8407 0xec424c81c10a76 0x67c5a281cf0616) (w 0x113c31284b300ca 0x277c08282570d66 0x1f442548968820b 0x277c2b988db020a))))))) (q (q (q (q (q (q (w 0x123c13282010752 0x6b42a0800e820b 0x16d415641b38366 0x210a0abc82b02ae) (w 0x14541a884fb02ca 0x26422e84210052 0x47a014c44f0d66 0x67c405830b0306)) (q (w 0x1554068806501c6 0xa444189690936 0x113c3598157119e 0x230c2b988cd0316) (w 0x9940828895118e 0x19841b240998026 0x4162b988da81c7 0x7ca0abc9df0a46))) (q (q (w 0x24344844165921a 0x7ce1db80f48317 0x95c18680fb01a1 0x236c0f980290112) (w 0x5944ef83a90ae6 0x7e4014c099076e 0x7e604c808883e7 0x3d4100caa50ca9)) (q (w 0x18f446184a31062 0x231c0f981f90f9e 0x25a2014c0990052 0x1141328099921a) (w 0x2cdc47040f58052 0x5142b98907025e 0x14c01480f507be 0xcb4014804501ea)))) (q (q (q (w 0x28207ac029028a 0x3d42e2838713be 0x242c4dc41458052 0x26420f9c1451106) (w 0x19425981c90616 0x1f3c2aa89b883f3 0x1ad444181f303f2 0x5240a2802901ea)) (q (w 0xa6014814b0052 0x103207ac16303ed 0x18fc04c4145921a 0x5140a987d103e7) (w 0x119c07a83ac83f3 0x57c1738493001e 0x234c19182570c5a 0x2640798be30c7e))) (q (q (w 0xa4321854918aa 0x225a04cc1f9028a 0x2664868099051e 0x51605d82e706a1) (w 0x2ac1da893306a1 0x4cc0c68553015a 0x10740e0819b030e 0xb0c32480b503c6)) (q (w 0x188c347807d02fa 0x54c18682ab00ca 0x2f8c0a28257063e 0xa404c84b30a92) (w 0x64c4b1806a80fb 0x190c48081b90c92 0x7fc239818c8157 0x2b60db84b3083a))))) (q (q (q (q (w 0x17e423c845117cd 0x53c30d84d500d6 0x203428e80ad0fe2 0x236c311868f0156) (w 0x54c186806513be 0x2f8c0a28257063e 0xa41e584b30a92 0x31c10181328157)) (q (w 0x12cc03280ab016a 0x58c093802e8157 0x37c1a989f3077a 0x272c39180ab01d6) (w 0x1c2438789c30e26 0x193c2b683cb00fa 0x54c186806513be 0x12cc2a48be3028a))) (q (q (w 0xfa017c0290132 0x6dc1f2817f08a2 0xd2c40680ab0a3a 0x3b45158a7701d6) (w 0x270c38989cb0e46 0x56c03e87090e1e 0x15245f1802f03ea 0x275c259806513be)) (q (w 0xa404c8153061a 0xb9c24c85c8805f 0xfe357862d007a 0x3cc0c6811105d1) (w 0xd2c40689d702ba 0xe640b18609031e 0x173c2a9854f0726 0x11dc59d83b10b16)))) (q (q (q (w 0x1b644e587230f22 0x17d4162870f1386 0xc7c4b485f70be6 0x15245f1803f04ae) (w 0x277c311864f0d1e 0x30c25486430052 0x277c46d802f0fa2 0x2612017c48f0132)) (q (w 0x193c3568c0f024a 0x4d400c403f8b5e 0x1844350800b0932 0x16bc327815d0ad2) (w 0x15543e8400b8d66 0x29c32a86490ede 0x1464406819308d2 0x1a845bd87b10696))) (q (q (w 0x177c13e814d0d46 0x113c04e81eb147a 0x1acc2d786230c9e 0x277c005888513ae) (w 0x190c014802f0132 0x524206400b891e 0x2c022890d0016 0x663278b188017)) (q (w 0x2c31180530135 0x96c0c6402f921a 0x7dc0f08be3047e 0x8d40438261074e) (w 0x774327868f0a92 0x17242ce8498808b 0x6a42dd848700fe 0xa432786430d5e)))))) (q (q (q (q (q (w 0xbe01789df0016 0x1f4203ec00b00a5 0xc34005808901f6 0x277c017825700fa) (w 0x189443f88c28017 0x230a017c00b118a 0x1f3a03ec00b051e 0x1fe005855502a6)) (q (w 0xf405d8b03001d 0xbc24d86af0b76 0xd4204cc02900fa 0x1074039853d0a2a) (w 0x114410c8233011e 0x64c0c187ef0f5e 0x126c0b7811f0056 0x230c017807f1106))) (q (q (w 0x15543e780650052 0x2c04c88cf00fa 0x4cc0cd893880e7 0x233c032817d016a) (w 0xd2c49c81ac811f 0xa341648399077a 0x199c0a087af0c0e 0x10741a8853d108e)) (q (w 0x147446788cd0086 0xe62021c80b036e 0xd442e781470696 0xed433b818d1272) (w 0x8cc1f384c7042a 0x53c3d78451108e 0x15245f180430c92 0x270c36c87230f22)))) (q (q (q (w 0x202c28e81b7011e 0x126c466868f00e6 0xa4017807f1106 0x1f42aa87cf00ca) (w 0x10e0058099119e 0x1f3c02180471129 0x10e005807d0aaa 0x257c00c8151046d)) (q (w 0x16bc327851d14e6 0xc2a00cc6b307a6 0x194015819f038e 0x155444187cf089e) (w 0x202c4b4849b00fe 0x230c44a863f0032 0xbc02186b3002a 0x5600580290c86))) (q (q (w 0x17445b2401980a6 0xb8439087571782 0x131c5c7874a805f 0x225406e83450322) (w 0x18fc2848101005e 0x2c00a80531106 0x19f4081823e805f 0x2dec28f85e31416)) (q (w 0x2f8c2a8845907e6 0x190c2a4808705ce 0x540d486610c9e 0x242c017880b0052) (w 0x2c46688c51186 0x230c51788c4805f 0x64441802f154a 0xf0c15e402f8016))))) (q (q (q (q (w 0x4041a985270e42 0x202c2de81591202 0xa6c26b8649062e 0x16ec01e80e30096) (w 0x190c35786610352 0x220c01780150052 0x80400588c30032 0x2c00c88830c82)) (q (w 0x10e04487ce807b 0x2c00a803d0aaa 0x2a942af87ce807b 0xf444a804107be) (w 0xbc00c88830c82 0x28ba005c0150016 0x1140054019954a 0x2e3218029002a))) (q (q (w 0x152417340158aee 0x36424c8542805f 0xf635780bb152a 0x2c19b80150c89) (w 0x15d41c48256802b 0x277c1a580150016 0x25a428583928083 0x188c0cb84cf008b)) (q (w 0xa3c469404b863e 0x12e020890d0096 0x2822022c31f0089 0x6cc02f867503c6) (w 0x43403085f70be6 0x1f443f8880d177a 0x19bc31180150f62 0xc8c267831f070e)))) (q (q (q (w 0x60c0d5840d10fe 0x133c36a80b5008a 0x2434070834b0c46 0x1160258041063e) (w 0x11602289df11a5 0x2c311887f0339 0x734443404b808a 0x11600580450096)) (q (w 0x12e43e83df0f8d 0x542e285810141 0x2a2a020c0450082 0x11402088990126) (w 0x62a020c0150016 0x5ca020c0410c82 0x79c36d40458492 0xea422786b30b5e))) (q (q (w 0x5400586430aea 0x1061a5804100bf 0x1ce57a83770301 0x95a03ec667001d) (w 0x234c0f1813f0782 0x19542fb863f0586 0x7f41c587231386 0x24340208623002a)) (q (w 0x221c43f88848083 0x594020807f8022 0x25a423f40418c46 0x2c2ba88891136) (w 0x1714050863f121a 0x109c03e4093802a 0x16fc1548a630db6 0x28203ec87d0d6a))))))))) (q (q (q (q (q (q (q (q (w 0x26600a85c503e6 0x264008807300f9 0x190c020809300fb 0x24344d9800b002a) (w 0x31400540418c46 0x1cc06c86e28127 0x190c04985af07a6 0x17c00a86b30016)) (q (w 0xc6418440418082 0x95c316803e80bf 0x26cc00a8643110a 0x594486862313be) (w 0x26618f8a108127 0x188c5de85f70be6 0x594311807f099e 0x24c00580410436))) (q (q (w 0x59400a864300fa 0x24340498bb30016 0x10241d4407d83e2 0xa2c03584550aea) (w 0x10413e80150016 0x17144ef80a100fa 0x25a40084041802a 0x15d446388c30c7e)) (q (w 0x6203ec0410016 0x1f444180730f96 0x15d446380151186 0x3a00cc0410016) (w 0x16bc35983d3115e 0x2314485801880e7 0x231c53183c700e6 0x10400a800b0aea)))) (q (q (q (w 0x5603a81728017 0x2e200cc0f901d9 0x1dc00a404183ca 0xe3200ac3b51086) (w 0x27f45f44073868e 0x1740cd40758c52 0x1f6009823e80ef 0x116a03fc01318b1)) (q (w 0x4c64540938026 0x276009834c8137 0x39a027c013009d 0x4c01f40a78026) (w 0x7407f82dc8027 0x191c51a87910e36 0x7618f83530556 0xfe04589f90121))) (q (q (w 0x20a045c6030915 0xf14339408381b2 0x1e2048c659146a 0x1da055c59d0b3e) (w 0x135401d407781ae 0x624016403b8c52 0x17402b817a805b 0x176165800e80af)) (q (w 0x1437f86f90031 0xcc37c400585ae 0x2b629188ee8033 0x17a050c0a111bd) (w 0x17e312833b078a 0x22ba05cc0d51119 0x6451640c58b4a 0x15f40bd401986aa))))) (q (q (q (q (w 0x152407980d58396 0x2dc02b811481af 0x2de27884ad0c5e 0x1efc2aa81d1009e) (w 0x37646e81fb11a6 0x26c23e80931811 0x193c44b807f0d62 0x1fe46f800b0c5e)) (q (w 0x72c0798a6b02f5 0x18bc330864f0a92 0x6e2049c8df0016 0x60c18b880d0ba6) (w 0xf44f0809d016e 0x26e424d84ab0146 0x2c03f8093110a 0x235446e80dd11be))) (q (q (w 0x2f8c24e403d8c4a 0x1fe004854901ae 0xf2041c1af0105 0x7c46d403d9896) (w 0x12ac05185770127 0x2b4090803d0f7e 0x221400981308137 0x237c005862f1372)) (q (w 0x16ec19340138242 0x12ac05180bb0d5e 0x237c00580130936 0x2b401e81210136) (w 0xf609680138332 0x24a04dc00b0c6d 0xf42b982471896 0x3240f6403d8026)))) (q (q (q (w 0x2372049c4ad03de 0xf4009863d03a6 0x12ac01ec1950027 0x12ac5d98012813b) (w 0x237c03f800a816f 0x1fc446a80b7110a 0x2760098109013a 0x27205bc00b11a1)) (q (w 0x12ac55380130b02 0x1adc0de8092813b 0x2ee05b88d311be 0x11ac064c00b11bd) (w 0x2ee44b880d0176 0x2ea06bc1c5112d 0x225a01ec09d007a 0x1206ec8d306d2))) (q (q (w 0x17fc39a80010006 0xc1438286ff0e72 0x13343898937009a 0x1c2436c858d0b8e) (w 0xcac1b183ed00ea 0xaac32c863b0c4a 0x35422181de800b 0x1fc427584f90772)) (q (w 0x126c009866f0aaa 0x13604e80a311aa 0x162548013000a 0x225c06fc1491109) (w 0xf405d800501c7 0xc0774005813a 0x151c37b85ff08c2 0x15e43b387650e7e)))))) (q (q (q (q (q (w 0x1c2436c84cd0e26 0x1894195836300ea 0xe15586590c76 0x28c2aa80d70fe1) (w 0x344424075813a 0x1d400180d7912e 0x12a4051800501e2 0x27405d8013007a)) (q (w 0x2940a0800e8007 0x12b40dd825d0116 0x134078400589d6 0xc060803d00ea) (w 0x12a400488c28007 0xc2b980f101ba 0x235a001cc4b013a 0x102001c0031896))) (q (q (w 0x1bcc39d87350002 0x17c38286ff0e72 0x1e7453d803704da 0x143c28989c31242) (w 0x170c08b87150e36 0x189415583610602 0x4c07186590c76 0x64548003013a)) (q (w 0x113c44b813913d1 0x19544c180a30b4a 0xd84180871b0f3a 0x234a01ec63b0c4a) (w 0xf6078803d01ae 0xc04e80130002 0x42b9803c8003 0x6001809d0026)))) (q (q (q (w 0x19bc05b81a109f1 0x18943208ba711a6 0x28406f809d0026 0x312c46b8001112e) (w 0xe0d880048003 0x248428785130121 0xd6c391857b00e6 0x18940c78071017e)) (q (w 0x18ec06080c3063e 0xc40640058cb2 0x1446180b50ba6 0x462580c31152) (w 0x2da002c013013a 0x312c00287f10982 0x234c06080c3016a 0x242002cc4b013a))) (q (q (w 0x144c25489211152 0x1efc391857b0a1e 0x189403880bf0626 0x97c02e403d863e) (w 0x97402b86c1089e 0xc0d880d30126 0x12b43f8880d09d6 0x1a3c1c3866f1186)) (q (w 0x27fa001c185007a 0x4ec0f1804f098e 0x4c000831f0c4a 0x55432c80051896) (w 0x14625809d0006 0x412001c0130002 0x230c62580030012 0x2740ed8c4b030a))))) (q (q (q (q (w 0x18cc21f40038026 0x19bc2a4804f0772 0x312c04e88d30026 0x312c00488db01b6) (w 0x384468403d82aa 0x4c01e800b02ee 0x1fc442403d8006 0x20c406818f0372)) (q (w 0x36c46f831f0c4a 0x1fc4064800911b6 0x1400188d3007a 0x4c04e80011896) (w 0xe00481308003 0x61446140058002 0x1060ba8896807b 0x28a002c0050079))) (q (q (w 0x1224002403d8956 0x2446d40058026 0x42bb80c90027 0x63128baf000a) (w 0x270c49080170225 0x1004265846f0a26 0x290c24280730e46 0x196431d8625053e)) (q (w 0x43e8400586b6 0x1360008051002f 0x139c0ef80d5009d 0x165c3198a1b01b2) (w 0x6c25685490772 0x134000801701a2 0x402687d3025e 0x189400b863f12e2)))) (q (q (q (w 0x13e4ef81a6802f 0x5c000804d1849 0x237200bc1530003 0x27ca026c1f1003e) (w 0x11bc00ec133003a 0x1fc416284ed0382 0x186c5d9809f0416 0x196418f817b06aa)) (q (w 0x1e2c25f80410556 0x236c442804d11be 0x259400588c303e2 0x2bc312805500ca) (w 0xc12028c0010236 0x7d409b85690b4a 0x14600b805080af 0x235202ec0e90739))) (q (q (w 0x1dc00e405180a2 0x2d423780bd0382 0xfc12a87f11766 0x46c05786250cde) (w 0x10446180650b8a 0x402a800b0c6e 0x17341828018803b 0x5ac38989370506)) (q (w 0x31c18e87090512 0x15a01fc62518a6 0x1c8c5168033036a 0x1c244e18713126e) (w 0x160a019c3550b8a 0xf2c331817b0162 0x2c00083ff001e 0xf1c21b83e480af))))))) (q (q (q (q (q (q (w 0xf4433e81c280bf 0x43c08581f70156 0x13b40f1816902ce 0x18b415586251446) (w 0x1c627880010382 0x1c418b802700ad 0x171401983ff0162 0x10444288d70a92)) (q (w 0x18b402a800b0c6e 0x198c27880010382 0x122013c02f001e 0x5ec1e581bf04f2) (w 0x3ac23981790196 0x194516808103ea 0x1aa404b40338002 0x1ac0fb802108a2))) (q (q (w 0x25408e81e304fa 0x19444286251446 0x2c31b804102ea 0x15240af802f0c5a) (w 0x12600080550a06 0x15e065814302d1 0x58445d854d0041 0x5ea010c15b037e)) (q (w 0x139402b802101ea 0x270c3908049062e 0x50401987150e26 0x3c33180270c1e) (w 0x1fc40e084f100be 0x2374316802f007e 0x5d40208637003a 0x154032800b1186)))) (q (q (q (w 0x5c46b81f1110a 0x14400089650b8a 0xe400c401791aa 0x7602a80008033) (w 0x9e00081530619 0x6dc324802b1015 0xbe4ef80010382 0x24e40be80b502f1)) (q (w 0x1ae412b88a70416 0x12fc25989910616 0xd541c382d700ca 0x9c017800b11a2) (w 0x40ec801d13be 0x82c0474033802e 0x23441aa8257114e 0x277c013802f0016))) (q (q (w 0x7642598033003a 0x6201cc001002e 0x24dc040848d15da 0xd2401040198e26) (w 0x42c0ad81bf0796 0x15fc32481e3116e 0xa2400c87090046 0x23443128179016a)) (q (w 0xe1c15582d71192 0xcc4668027005e 0x764259806513be 0x2c01c80850002) (w 0x200cc017003a 0xc5c5c94021824e 0x17340df891702f6 0x1a5c324865f0b4a))))) (q (q (q (q (w 0x3d449c85110056 0x1c6c390879d0042 0x6407580810e26 0x23441aa80390c5a) (w 0x2334013802f0016 0x7644ef801d0066 0x123a00bc0170002 0x400e8017008e)) (q (w 0x5c02a83a8802f 0x2c03440178002 0x5c00cc52b1216 0x2010c01d0ab6) (w 0x9044474023808e 0x8400e802911a2 0x28142b08564804f 0x5f43848713126e))) (q (q (w 0xef449c8179016a 0xbc03788cd168a 0x277c24782ab114e 0x5c0f8830d0966) (w 0x19400e86590b02 0x67a00bc0270002 0x1ae42278b4513d6 0x25840178573119a)) (q (w 0x2e42478381048e 0x5c12b80ad13be 0x4032801d0042 0x5e00081530046) (w 0x189404c81d50d35 0x8e18f82ab0cb2 0x1564280855d142d 0x131c237846d0a7a)))) (q (q (q (w 0x126c032844f0046 0x236c13e81c11372 0xd54037811911a6 0x2bc3128007063e) (w 0x235413280010236 0x196430d87f10556 0x230c010802911be 0x7c2003c017003a)) (q (w 0x9940038041173e 0x8400e80171186 0x8e010805a800f 0x400381531109) (w 0x7c0ab4007802e 0x230c01080231216 0x740038257002e 0x5e02688da800f))) (q (q (w 0x14041a880c512f1 0x2584208826b167e 0x2c31b852b0002 0xb8c1a840218d7e) (w 0x2584208844f167e 0x8e35f852b0002 0x62013c51706a1 0x1142864019803a)) (q (w 0x5c2dc84bf0782 0x95c056801903e2 0x1c2ba85770002 0x111400a4017803a) (w 0x248403340158b26 0xc443cb8649098e 0x1afc40580210046 0x123c4ef88a70392)))))) (q (q (q (q (q (w 0x1964018804101e2 0x640f8830d0c6e 0x15dc3128001002e 0x7400580070aea) (w 0x1ac0658a028043 0x60c0c481930fe2 0x46c0578969000a 0x12cc00586370682)) (q (w 0x5c006848f063e 0x12fc0bd842f1186 0x1524079857711b6 0x640f883a90042) (w 0x1c2ba801d0002 0x181c1d38b06800b 0x2f8406580e507ea 0x12fc0bd842f0ca6))) (q (q (w 0x1524079857711b6 0x640f883a90042 0x1c2ba801d0002 0x1aa002c005101a) (w 0x1c8c1d880b30686 0x1432482310076 0x123c00b88db1186 0x400c81f1001a)) (q (w 0x7400385770042 0xfd400a8350800b 0x194c5f088b717d6 0x233425f817b0722) (w 0x3cc2bb800513be 0x7c41d480210a92 0x15d400e80010032 0x9442094015800e)))) (q (q (q (w 0x210c49081730cea 0xd443918593076a 0x1894035808d0166 0x194c5f0844f0cb2) (w 0x233425f817b0722 0x15d41d4854901e6 0x1924016880b036e 0xc7c0058637002a)) (q (w 0x15dc010800d091e 0x144ef8017000e 0x400c81f1003a 0x16943cb89828047) (w 0xb942638569048a 0x145c0a388470696 0x7a40e780b5001e 0x202c0db802300c2))) (q (q (w 0x5ec00a8649005a 0x233425f8be10722 0xc7c079800513be 0x3424785490ca6) (w 0x7c431b83a90966 0x15dc00080170032 0x2c1a080070aea 0x26ca000c021003a)) (q (w 0x12ac07e839f0246 0x242b988fa800b 0x1c5e980ac800f 0x23ec2bb8001010e) (w 0x6c08240078012 0x6c04380090276 0x6c0018001000e 0xbdc1994003800e))))) (q (q (q (q (w 0x2243e840078002 0x364053400d8002 0x41dc8597095a 0xa00bc009002b) (w 0x5c02a87d100c6 0xc01e8bb2802f 0x128c5d94019802e 0x4e00b80030026)) (q (w 0x6400985c50029 0x403687d08027 0x2ebc0098884802b 0xe00b80030c42) (w 0x23b2009c00100a5 0x4c2bb85750012 0xe00080030022 0x1f1c3e781d7132d))) (q (q (w 0x2600080030112 0x2c4cd890b04a5 0x139200bc52b0006 0x68c48b8649062e) (w 0x3004491872b06a2 0x261c0fa82170f3a 0x28bc2f885ed142e 0x9842ba84d9074e)) (q (w 0x16441aa8507093e 0x40018bdb04ae 0x645ba80b88033 0xc004809b093e) (w 0x40444009802e 0x95c2bb85b88033 0x64551800317b6 0x13a004c0170012)))) (q (q (q (w 0x243e3801b97b6 0x277c44a4009802e 0x6c000800307be 0x4004804b002e) (w 0x2c00288d08013 0x2e24441400597e6 0x240018017000a 0x5e5d988ce800b)) (q (w 0x5c00080030349 0x12ac4848003112a 0xc005899b0012 0x40a54017800a) (w 0x223c01b80088037 0xc00b88830016 0x22542bb801a802f 0x5c0028003119a))) (q (q (w 0x266c00484ab1212 0x222002c0030016 0x400187cf0aea 0x400180428013) (w 0x1f42d989da802f 0x8d402c86b9000e 0xc5c02b40078002 0x85c600891706a2)) (q (w 0x9a00dc1c103ea 0x6c52c880b04ba 0x29343ce872b0e36 0x230c29e817b0a02) (w 0x12fc227878b074e 0x22541aa826112c2 0x70405b865907be 0x231c0008003118a)))))))) (q (q (q (q (q (w 0x760018005119a 0x99c23a85370bcd 0xf1c600817104e2 0x862d8843d0f16) (w 0x7427784df001e 0x23344638005118a 0x13fc12e401d8006 0x6dc0f4808d001e)) (q (w 0x5ec016880b1272 0x1e2c1d388c306f2 0x1fbc1678961097e 0x5c003866f003a) (w 0x225405b8009118e 0x1f3c46688c507be 0x4002800304c2 0x2600082a0800f))) (q (q (w 0xeca00bc00104c1 0x4008401d8002 0x8e00080588023 0x8d2013c0010199) (w 0x41ef40298002 0x1c4ef800c8003 0x266c484402b8aea 0x1400180a30016)) (q (w 0x277c00f402d800e 0x1c4c07b40238046 0x1c8407589f30a02 0x70400d801d0a7a) (w 0x192423384df0286 0x85c600824f001e 0x123c005863703ea 0x9c259844f0002)))) (q (q (q (w 0x6e3c5817b13be 0x140416c87171499 0x17c099805d01d6 0x12cc3c583551322) (w 0xc5c095402f8382 0x84600816d0442 0x50c40683510326 0x1ac03c801d027a)) (q (w 0x183c01780610252 0x18dc1aa86590c16 0x113c000848f0016 0x7043c5817b004e) (w 0x17ac11e853c803b 0x3c5f5807d08ce 0x70400e8be104b6 0xa42a4866f0006))) (q (q (w 0x12cc2278017074e 0x1e2c25f817b0012 0x60c28287b08013 0x93c1d0827d0516) (w 0x1924192807b09aa 0x12fc227801b0012 0x8c3138017074e 0x4247800b0c6e)) (q (w 0x2354014800d0006 0xac016800713be 0x1c32280070152 0x2c01b88e88003) (w 0x1400188c50002 0x18dc01a801e800b 0x18dc06780030016 0x14001800b0aaa))))) (q (q (q (w 0x600185890002 0x15dc00080030619 0xc00c80d08003 0x140838024800b) (w 0x32002c0031186 0x400289df006e 0x2c4cd8b7e800b 0x3400180b70006)) (q (w 0x1405b89df000a 0xc18680010006 0x231c2ba80130003 0x1600180010022) (w 0xc46180370191 0x600082d7002a 0x89df0009 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h60 h64 h92 h100 h107 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2609900 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3963,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,(R u37 Z1913 37),(R u121 Z2930 121)⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,Z1190,Z2164,Z3204⟩,⟨Z531,(R (R u92 Z1443 92) u124 124),Z2382,Z3522⟩,⟨Z776,Z1601,(R u37 (R u21 Z2720 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1020 92),(R u101 Z1986 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u1 Z408 1),Z4077,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2230,Z3258⟩,⟨(R Z589 u28 28),Z1514,Z2428,Z3614⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),(R u114 Z2798 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z2047,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z471,Z4102,Z471,Z471⟩,(R Z1309 u28 28),(R u101 Z2320 101),(R Z3312 u124 124)⟩,⟨Z648,Z1547,Z2485,Z3703⟩,⟨Z816,(R u114 Z1758 114),Z2855,Z3921⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4030,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1140 21),Z2086,(R u121 Z3132 121)⟩,⟨⟨Z502,Z4134,Z502,Z502⟩,(R Z1366 u28 28),Z2361,Z3432⟩,⟨Z704,Z1572,(R u52 Z2601 52),Z3767⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1867 100) u116 116),(R Z2907 u116 116),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3967,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z1935 101),(R u121 Z2934 121)⟩,⟨⟨Z346,Z4058,Z346,Z346⟩,Z1197,Z2168,Z3208⟩,⟨Z541,(R u21 Z1449 21),Z2389,Z3563⟩,⟨Z780,(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101),Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u92 Z1032 92),(R u101 Z1996 101),(R u57 Z2953 57)⟩,⟨⟨(R u65 Z441 65),(R Z4083 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1228,(R u60 Z2239 60),Z3262⟩,⟨(R u92 Z599 92),Z1518,(R Z2434 u107 107),Z3618⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),Z2815,Z3901⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u85 Z1103 85),Z2051,(R u57 Z3013 57)⟩,⟨⟨Z479,Z4118,Z479,Z479⟩,Z1313,Z2333,Z3322⟩,⟨Z660,Z1552,(R u121 (R u114 Z2516 114) 121),Z3713⟩,⟨Z822,(R u100 Z1798 100),Z2863,Z3925⟩⟩,⟨⟨⟨Z258,Z4035,Z258,Z258⟩,(R u85 Z1157 85),(R Z2112 u107 107),(R u121 Z3144 121)⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,Z1393,Z2367,Z3439⟩,⟨Z720,Z1583,(R Z2642 u116 116),Z3797⟩,⟨Z923,(R u37 Z1873 37),(R Z2911 u116 116),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1941 101),(R u121 Z2939 121)⟩,⟨⟨Z363,Z4065,Z363,Z363⟩,Z1214,Z2192,(R Z3232 u64 64)⟩,⟨Z550,(R u85 Z1490 85),Z2401,Z3570⟩,⟨Z784,(R (R Z1631 u28 28) u64 64),(R u114 Z2790 114),Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3996,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1060 85),Z2009,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),(R u100 Z2264 100),Z3294⟩,⟨(R u92 Z608 92),Z1536,(R Z2458 u64 64),Z3649⟩,⟨Z807,Z1712,Z2838,(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,(R u85 Z1108 85),(R u100 Z2055 100),(R u121 Z3038 121)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,(R u92 Z1328 92),Z2344,Z3328⟩,⟨(R Z669 u69 69),Z1558,(R (R u114 Z2589 114) u116 116),Z3724⟩,⟨Z830,(R u100 Z1845 100),(R u52 Z2878 52),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4040 u107 107),Z287,Z287⟩,(R u85 Z1167 85),Z2135,(R Z3179 u64 64)⟩,⟨⟨Z516,Z4153,Z516,Z516⟩,(R u92 Z1425 92),Z2371,Z3467⟩,⟨Z747,Z1589,Z2646,Z3823⟩,⟨(R u114 Z929 114),(R u101 Z1890 101),(R u57 Z2918 57),(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3981,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z999 52),(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,Z1218,Z2196,(R Z3236 u64 64)⟩,⟨(R Z563 u107 107),Z1507,Z2416,Z3578⟩,⟨Z788,(R u92 Z1644 92),Z2794,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1065 85),(R u100 Z2043 100),Z2999⟩,⟨⟨Z462,Z4096,Z462,Z462⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3304⟩,⟨Z622,Z1542,Z2476,Z3668⟩,⟨Z811,(R u114 (R u100 Z1752 100) 114),Z2842,Z3917⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4023,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1112 85),Z2064,(R u57 Z3106 57)⟩,⟨⟨Z498,(R Z4128 u107 107),Z498,Z498⟩,(R Z1362 u28 28),Z2354,Z3339⟩,⟨Z690,Z1562,(R (R u114 Z2593 114) u116 116),Z3760⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1855 100),Z2899,Z3935⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),Z2142,Z3192⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,(R u92 Z1432 92),Z2375,Z3500⟩,⟨Z757,Z1596,(R u52 (R (R Z2670 u36 36) u50 50) 52),Z3833⟩,⟨Z956,(R u101 Z1895 101),(R u57 Z2924 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3964,(R u1 Z9 1),(R u1 Z9 1)⟩,Z971,(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨Z335,Z4054,Z335,Z335⟩,Z1191,Z2165,Z3205⟩,⟨Z532,(R (R u92 Z1444 92) u124 124),Z2385,Z3524⟩,⟨Z777,Z1602,(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3986,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 Z1023 92),(R u101 Z1987 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,(R u60 Z2233 60),Z3259⟩,⟨(R Z590 u28 28),Z1515,(R Z2430 u107 107),Z3615⟩,⟨Z793,(R u37 (R u1 Z1672 1) 37),Z2803,Z3897⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u100 Z2048 100),(R u57 Z3010 57)⟩,⟨⟨Z475,(R Z4114 u107 107),Z475,Z475⟩,(R Z1310 u28 28),(R u101 Z2322 101),(R Z3315 u124 124)⟩,⟨Z651,Z1548,Z2486,Z3707⟩,⟨Z818,Z1765,Z2856,Z3922⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4032,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z503,Z4136,Z503,Z503⟩,(R u92 Z1369 92),Z2362,Z3433⟩,⟨Z707,Z1573,(R u52 Z2604 52),Z3774⟩,⟨Z883,(R (R u100 Z1868 100) u116 116),(R Z2908 u116 116),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1936 101),(R u121 Z2935 121)⟩,⟨⟨(R Z347 u69 69),Z4061,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1199,Z2169,Z3209⟩,⟨Z543,(R u85 Z1475 85),Z2390,Z3564⟩,⟨Z781,(R (R Z1628 u28 28) u64 64),Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1038 u116 116),(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨⟨(R u65 Z443 65),(R Z4084 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),(R u60 Z2242 60),Z3263⟩,⟨(R u92 Z601 92),Z1519,Z2435,Z3619⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2823,Z3903⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u85 Z1104 85),Z2052,(R u57 Z3014 57)⟩,⟨⟨Z486,Z4119,Z486,Z486⟩,(R Z1314 u28 28),Z2335,Z3323⟩,⟨(R Z665 u69 69),Z1553,(R u114 Z2573 114),Z3716⟩,⟨Z823,(R u100 Z1801 100),(R u52 Z2865 52),Z3926⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,(R u85 Z1158 85),Z2117,(R u121 Z3150 121)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u92 Z1421 92),Z2368,Z3449⟩,⟨Z721,Z1586,(R Z2643 u116 116),Z3816⟩,⟨(R u114 Z924 114),(R u37 Z1878 37),(R u57 Z2914 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3977,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,Z1957,(R u121 Z2940 121)⟩,⟨⟨Z400,Z4066,Z400,Z400⟩,Z1215,Z2193,(R Z3233 u64 64)⟩,⟨Z555,(R u85 Z1493 85),Z2402,Z3572⟩,⟨Z785,(R (R Z1632 u28 28) u64 64),(R u114 Z2791 114),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3997 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),Z2011,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R u121 Z1268 121),(R u100 Z2267 100),Z3298⟩,⟨Z613,Z1538,(R Z2460 u64 64),Z3661⟩,⟨Z808,(R u100 Z1749 100),Z2839,Z3909⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4019,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1109 85),(R u100 Z2056 100),(R u121 Z3040 121)⟩,⟨⟨Z492,(R Z4124 u107 107),Z492,Z492⟩,Z1331,Z2345,Z3331⟩,⟨(R Z670 u69 69),Z1559,(R (R u114 Z2590 114) u116 116),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1846 100),(R Z2883 u64 64),Z3931⟩⟩,⟨⟨⟨Z288,Z4041,Z288,Z288⟩,(R u85 Z1168 85),Z2138,(R Z3180 u64 64)⟩,⟨⟨Z517,Z4154,Z517,Z517⟩,(R u92 Z1426 92),Z2372,Z3491⟩,⟨Z748,Z1591,(R u60 (R u52 Z2652 52) 60),Z3825⟩,⟨Z930,(R u101 Z1891 101),(R u57 Z2919 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3982,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z1002 52),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,Z1220,Z2223,Z3240⟩,⟨Z565,Z1511,Z2417,Z3579⟩,⟨Z789,(R u92 Z1649 92),Z2795,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1066 85),(R u100 Z2044 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z465,Z4099,Z465,Z465⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3305⟩,⟨(R Z643 u5 5),Z1544,Z2482,Z3670⟩,⟨Z812,(R u100 Z1753 100),Z2849,Z3918⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4024 u107 107),(R u100 Z182 100),(R u100 Z182 100)⟩,Z1129,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨Z499,(R Z4129 u107 107),Z499,Z499⟩,(R Z1363 u28 28),Z2356,Z3341⟩,⟨Z694,Z1563,Z2594,Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1862 100),Z2900,Z3936⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4049,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,Z2147,Z3198⟩,⟨⟨Z521,Z4163,Z521,Z521⟩,(R u92 Z1434 92),Z2377,Z3505⟩,⟨Z772,Z1597,(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨Z959,(R u101 Z1898 101),(R u57 Z2925 57),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3965,(R u1 Z11 1),(R u1 Z11 1)⟩,Z972,(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨⟨Z343,(R Z4055 u107 107),Z343,Z343⟩,Z1193,Z2166,Z3206⟩,⟨Z534,(R (R u92 Z1445 92) u124 124),Z2387,Z3525⟩,⟨Z778,Z1604,(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3987,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1026 92),(R u101 Z1988 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u65 Z437 65),Z4081,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1226,(R u60 Z2235 60),Z3260⟩,⟨(R Z591 u28 28),Z1516,(R Z2431 u107 107),Z3616⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),Z2806,Z3898⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u100 Z2049 100),(R u57 Z3011 57)⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,(R Z1311 u28 28),Z2325,(R Z3316 u124 124)⟩,⟨Z656,Z1549,Z2487,Z3708⟩,⟨Z819,(R Z1788 u36 36),Z2859,Z3923⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4033,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨Z504,Z4137,Z504,Z504⟩,(R u92 Z1372 92),Z2365,Z3434⟩,⟨Z713,Z1577,Z2613,Z3793⟩,⟨(R Z906 u50 50),(R (R u100 Z1869 100) u116 116),Z2909,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3971 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1937 101),(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1202,Z2177,Z3210⟩,⟨Z544,(R u85 Z1481 85),Z2392,Z3566⟩,⟨Z782,(R (R Z1629 u28 28) u64 64),Z2768,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u101 Z1998 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u65 Z447 65),Z4085,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u100 Z2260 100),Z3292⟩,⟨(R u92 Z603 92),Z1530,Z2439,Z3620⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z2829,Z3904⟩⟩,⟨⟨⟨Z149,Z4016,Z149,Z149⟩,(R u85 Z1106 85),Z2053,(R u57 Z3015 57)⟩,⟨⟨Z488,Z4120,Z488,Z488⟩,Z1322,Z2339,Z3325⟩,⟨(R Z666 u69 69),Z1556,(R u114 Z2586 114),Z3719⟩,⟨Z824,Z1810,(R u52 Z2866 52),Z3927⟩⟩,⟨⟨⟨Z262,Z4037,Z262,Z262⟩,(R u85 Z1159 85),Z2118,Z3155⟩,⟨⟨Z513,Z4150,Z513,Z513⟩,(R u92 Z1422 92),Z2369,Z3456⟩,⟨Z723,Z1587,(R Z2644 u116 116),Z3820⟩,⟨(R u114 Z925 114),(R u37 (R Z1888 u5 5) 37),(R u57 Z2915 57),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,Z1958,(R u121 Z2941 121)⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,Z1216,Z2194,(R Z3234 u64 64)⟩,⟨(R Z560 u107 107),Z1496,Z2411,Z3574⟩,⟨Z786,Z1635,(R u114 Z2792 114),Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3998 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R Z2034 u36 36),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3299⟩,⟨Z618,Z1539,(R Z2461 u64 64),Z3663⟩,⟨Z809,(R u114 (R u100 Z1750 100) 114),Z2840,Z3914⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4020,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1110 85),Z2057,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩,⟨⟨Z495,(R Z4126 u107 107),Z495,Z495⟩,Z1339,Z2348,Z3333⟩,⟨Z671,Z1560,(R (R u114 Z2591 114) u116 116),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1849 100),Z2887,Z3933⟩⟩,⟨⟨⟨Z291,Z4043,Z291,Z291⟩,(R u85 Z1169 85),Z2140,(R Z3181 u64 64)⟩,⟨⟨Z518,Z4155,Z518,Z518⟩,(R u92 Z1428 92),Z2373,Z3495⟩,⟨Z753,Z1592,(R u60 (R u52 Z2656 52) 60),Z3829⟩,⟨Z936,(R u101 Z1892 101),(R u57 Z2921 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1017 92),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,Z1221,(R u60 Z2226 60),Z3247⟩,⟨(R Z586 u28 28),Z1512,Z2418,Z3610⟩,⟨Z790,Z1656,(R u114 Z2796 114),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1068 85),Z2045,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,Z1282,(R u101 Z2316 101),Z3306⟩,⟨Z645,Z1545,Z2483,Z3689⟩,⟨Z813,(R u114 (R u100 Z1754 100) 114),Z2850,Z3919⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4025,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z500,(R Z4131 u107 107),Z500,Z500⟩,(R Z1364 u28 28),Z2358,Z3388⟩,⟨Z697,Z1566,(R u52 Z2598 52),Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1865 100) u116 116),Z2901,Z3938⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4050,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,Z2152,Z3199⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,(R u92 Z1437 92),Z2379,Z3519⟩,⟨Z773,Z1598,(R u37 (R u21 Z2716 21) 37),Z3841⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,Z1196,Z2167,Z3207⟩,⟨Z539,(R (R u92 Z1446 92) u124 124),Z2388,Z3550⟩,⟨Z779,Z1606,(R u101 (R u85 Z2745 85) 101),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 Z1029 92),(R u101 Z1995 101),(R u57 Z2952 57)⟩,⟨⟨(R u65 Z440 65),Z4082,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1227,Z2236,Z3261⟩,⟨(R u92 Z594 92),Z1517,(R Z2433 u107 107),Z3617⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),Z2811,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u100 Z2050 100),(R u57 Z3012 57)⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R Z1312 u28 28),Z2329,Z3321⟩,⟨Z657,Z1550,(R Z2511 u50 50),Z3710⟩,⟨Z821,(R u100 Z1797 100),(R u52 Z2860 52),Z3924⟩⟩,⟨⟨⟨Z188,Z4034,Z188,Z188⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨Z505,Z4139,Z505,Z505⟩,(R u92 Z1375 92),Z2366,Z3437⟩,⟨Z719,Z1582,(R Z2641 u116 116),Z3794⟩,⟨(R u114 Z922 114),(R (R u100 Z1870 100) u116 116),(R Z2910 u116 116),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1939 101),(R u121 Z2937 121)⟩,⟨⟨(R Z352 u69 69),Z4064,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1205,Z2191,Z3211⟩,⟨Z546,(R u85 Z1487 85),Z2398,Z3569⟩,⟨Z783,(R Z1630 u64 64),(R Z2776 u50 50),Z3878⟩⟩,⟨⟨⟨Z87,Z3995,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R u121 Z2978 121)⟩,⟨⟨(R u65 Z449 65),Z4086,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),Z2262,Z3293⟩,⟨(R u92 Z605 92),Z1533,(R Z2456 u64 64),Z3645⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),Z2837,Z3907⟩⟩,⟨⟨⟨Z155,Z4017,Z155,Z155⟩,(R u85 Z1107 85),(R u100 Z2054 100),(R u121 Z3036 121)⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,(R u92 Z1325 92),Z2341,Z3327⟩,⟨(R Z668 u69 69),Z1557,(R (R u114 Z2588 114) u116 116),Z3722⟩,⟨Z828,(R Z1817 u107 107),(R u52 Z2872 52),Z3929⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,(R u85 Z1166 85),Z2130,Z3158⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,(R u92 Z1423 92),Z2370,Z3460⟩,⟨Z724,Z1588,(R Z2645 u116 116),Z3821⟩,⟨(R u114 Z927 114),(R u101 Z1889 101),(R u57 Z2917 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u52 Z996 52),(R u37 Z1959 37),(R u121 Z2942 121)⟩,⟨⟨Z402,(R Z4069 u107 107),Z402,Z402⟩,Z1217,Z2195,(R Z3235 u64 64)⟩,⟨(R Z561 u107 107),Z1500,Z2412,Z3575⟩,⟨Z787,(R u92 Z1638 92),Z2793,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3999,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1064 85),(R u100 Z2042 100),(R u121 Z2982 121)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3300⟩,⟨Z621,Z1541,Z2464,Z3665⟩,⟨Z810,(R u100 Z1751 100),Z2841,Z3916⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4021,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),Z2061,Z3105⟩,⟨⟨Z496,(R Z4127 u107 107),Z496,Z496⟩,Z1341,Z2351,Z3337⟩,⟨Z678,Z1561,(R u114 Z2592 114),Z3758⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1853 100),Z2888,Z3934⟩⟩,⟨⟨⟨Z293,Z4046,Z293,Z293⟩,(R u85 Z1170 85),Z2141,(R Z3184 u64 64)⟩,⟨⟨Z519,Z4158,Z519,Z519⟩,(R u92 Z1431 92),Z2374,Z3498⟩,⟨Z754,Z1595,(R u60 (R u52 Z2665 52) 60),Z3830⟩,⟨Z945,(R u101 Z1894 101),(R u57 Z2922 57),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1018,(R u101 Z1985 101),Z2946⟩,⟨⟨Z406,Z4075,Z406,Z406⟩,Z1222,(R u60 Z2229 60),Z3252⟩,⟨(R Z588 u28 28),Z1513,Z2424,Z3613⟩,⟨Z791,Z1659,(R u114 Z2797 114),Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z470,Z4101,Z470,Z470⟩,Z1288,(R u101 Z2317 101),Z3310⟩,⟨Z647,Z1546,Z2484,Z3701⟩,⟨Z814,(R u114 Z1755 114),Z2851,Z3920⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z501,(R Z4132 u107 107),Z501,Z501⟩,(R Z1365 u28 28),Z2359,Z3427⟩,⟨Z700,Z1571,(R u52 Z2600 52),Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1866 100),(R Z2906 u116 116),Z3939⟩⟩,⟨⟨⟨Z331,Z4051,Z331,Z331⟩,Z1187,Z2161,Z3200⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R (R u92 Z1442 92) u124 124),Z2380,Z3521⟩,⟨Z775,Z1599,(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨Z968,(R u37 Z1907 37),(R u57 Z2929 57),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
