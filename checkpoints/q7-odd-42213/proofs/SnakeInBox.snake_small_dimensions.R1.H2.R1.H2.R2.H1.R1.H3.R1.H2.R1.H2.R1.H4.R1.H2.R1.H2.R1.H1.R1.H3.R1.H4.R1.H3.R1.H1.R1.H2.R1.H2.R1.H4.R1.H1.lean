import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 6241869851) (lf 140203773386943)) (node (node (lf 6493974569610265067656) (lf 589891) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723570810909) (lf 12986944728738600517664) (lf 3211569)) (node (node (lf 8117288054694580748428) (lf 136354743648356) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56629748359175) (lf 136905372803303) (lf 3473761)) (node (lf 6715398561535624495238) (lf 62127843418185) (lf 9445818464107210014928) (lf 98965710602256))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 132503030833297) (lf 68725718556749) (lf 1157564759124410592)) (node (node (lf 46732801122309) (lf 16107724912) (lf 46732801122309) (lf 46732801122309)) (lf 8523341855) (lf 6913040483) (lf 3408193)) (node (node (lf 2214846481) (lf 138554572243056) (lf 2214846481) (lf 2214846481)) (lf 99135754527523827993837576) (lf 68727060930661) (lf 3457383)) (node (lf 1044931881915957384) (lf 6107603027) (lf 13651140118577370775602) (lf 92369446043676))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 33538661720085) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 1499295) (lf 16912449608) (lf 1499295) (lf 1499295)) (lf 4228358177) (lf 108203214755541699262988326) (lf 3490121)) (node (lf 303139) (lf 7315529805) (lf 69826438291535) (lf 3539313)) (node (lf 3288703013) (lf 12617996333166656897094) (lf 8523800663) (lf 139648446742556))) (node (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 4228358203) (lf 69825364418591) (lf 3195173)) (node (node (lf 50029859676187) (lf 15772336214) (lf 50029859676187) (lf 50029859676187)) (lf 55531042054213) (lf 57731273498665) (lf 3539285)) (node (lf 125905424130181) (lf 5302181903) (lf 62129856946257) (lf 3416479)) (node (lf 15906218125) (lf 53332287332425) (lf 2072701) (lf 131951999451166)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702993) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996946589) (lf 123710025212121) (lf 3309875)) (node (node (lf 10551816850933027127310) (lf 15772467302) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 127008023109831) (lf 132506789388457) (lf 3228003)) (node (lf 2751782949) (lf 62127843385361) (lf 9445818464106941382832) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 1080961229026328720) (lf 105181121531399715726917660) (lf 3187075)) (node (node (lf 14295408787) (lf 16913031292) (lf 14295408787) (lf 14295408787)) (lf 69823216607263) (lf 55531981545509) (lf 3547567)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 12175328519692063703106) (lf 68726792429645) (lf 3195245)) (node (lf 876603) (lf 51133264076821) (lf 2039989) (lf 13087506460))) (node (node (node (lf 1368199) (lf 12080144436) (lf 1368199) (lf 1368199)) (lf 1499191) (lf 53332690034719) (lf 3293461)) (node (node (lf 1761463) (lf 125358553464916) (lf 1761463) (lf 1761463)) (lf 499745) (lf 128108608413863) (lf 3260747)) (node (lf 1351843) (lf 100344827939109294114897932) (lf 110621361574202983892762670) (lf 3252619)) (node (lf 4094009381) (lf 12618104422856248672326) (lf 7986667575) (lf 98966650126366))) (node (node (node (lf 95117487743109) (lf 12214403126) (lf 95117487743109) (lf 95117487743109)) (lf 12819325083) (lf 123710025195735) (lf 3326245)) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 55531042021381) (lf 57731273269289) (lf 3473751)) (node (lf 1368103) (lf 14966989007) (lf 62129454063665) (lf 3539325)) (node (lf 7449485359) (lf 123709622509781) (lf 1711436586065559612) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 7583703081) (lf 68725987057755) (lf 141304359002337)) (node (node (lf 1220755) (lf 15301640259) (lf 1220755) (lf 1220755)) (lf 1564735) (lf 141302345474265) (lf 3506485)) (node (node (lf 10671579279) (lf 139653412798566) (lf 10671579279) (lf 10671579279)) (lf 44535120453701) (lf 1117024664621449384) (lf 3391845)) (node (lf 97318121824421) (lf 123709085573265) (lf 974931) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 116559507521576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3691405331) (lf 123709890977949) (lf 3293443)) (node (node (lf 12147925125) (lf 14362001480) (lf 12147925125) (lf 12147925125)) (lf 105015642808479) (lf 13134550210374361710628) (lf 3211591)) (node (lf 88521357631633) (lf 1925325) (lf 8855504637150434525356) (lf 3285391)) (node (lf 1925293) (lf 12544200349672429731860) (lf 1876181) (lf 123155772080156))) (node (node (node (lf 40134926016521) (lf 117659824472116) (lf 40134926016521) (lf 40134926016521)) (lf 450613) (lf 69825498701903) (lf 3293467)) (node (node (lf 1319061) (lf 131955623329876) (lf 1319061) (lf 1319061)) (lf 581699) (lf 1071984270166769830) (lf 3178833)) (node (lf 55528894341157) (lf 15906480269) (lf 140203907735727) (lf 3449251)) (node (lf 11879686309) (lf 122060287959238) (lf 17249018073) (lf 10603790366))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 8389107771) (lf 123710025162911) (lf 3309863)) (node (node (lf 981886983952621714) (lf 131956428636256) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747289221) (lf 66527500738633) (lf 3440987)) (node (lf 88859811084653856798556166) (lf 13893165199) (lf 13577312605488242360368) (lf 3441023)) (node (lf 11879702695) (lf 15101272279) (lf 1153060608667254972) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 16107462768) (lf 1597587) (lf 1597587)) (lf 132503030849705) (lf 68725987057749) (lf 141304224751857)) (node (node (lf 46731190509587) (lf 876611) (lf 46731190509587) (lf 46731190509587)) (lf 4228309023) (lf 9445746397716005191840) (lf 3391803)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 48933703852101) (lf 1007723) (lf 3539301)) (node (lf 128104984289417) (lf 132506252353681) (lf 1007667) (lf 138548129792016))) (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 33538661834773) (lf 139103322218701) (lf 3449251)) (node (node (lf 1302675) (lf 876616) (lf 1302675) (lf 1302675)) (lf 860289795624386718) (lf 1892455) (lf 3375433)) (node (lf 10805813393) (lf 1794243) (lf 62129856897103) (lf 3408241)) (node (lf 1532067) (lf 990910679573102740) (lf 8121147495) (lf 15771861020))) (node (node (node (lf 9731907717) (lf 12080472116) (lf 9731907717) (lf 9731907717)) (lf 991287) (lf 52232909938719) (lf 3359007)) (node (node (lf 1777801) (lf 123159664394326) (lf 1777801) (lf 1777801)) (lf 1630403) (lf 1908841) (lf 3391829)) (node (lf 95119098552453) (lf 7449747535) (lf 8855513644349823500462) (lf 3187075)) (node (lf 12684992677) (lf 66526426882133) (lf 8389615707) (lf 125354929586206))) (node (node (node (lf 43432789811215) (lf 131953610063926) (lf 43432789811215) (lf 43432789811215)) (lf 4094074909) (lf 8265145767599913156766) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 47834058006599) (lf 62129453998121) (lf 3318163)) (node (lf 127005875314855) (lf 62127843434569) (lf 132507192074449) (lf 85771570872336)) (node (lf 11745419407) (lf 16711950553) (lf 14093884496544902398014) (lf 589859))))) (node (node (node (node (node (lf 548869) (lf 14362632278) (lf 548869) (lf 548869)) (lf 1450033) (lf 104576584825608357357961242) (lf 140754603065566)) (node (node (lf 7674566190327676371080) (lf 1597512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723570745373) (lf 12986944728738600452128) (lf 3244337)) (node (node (lf 8117414157133615939732) (lf 138553766936676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630687948871) (lf 132506789404841) (lf 3490145)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 9445818464107210014896) (lf 100065222246416))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 132503030800529) (lf 51132995575837) (lf 1157564758855909600)) (node (node (lf 10182836931262867980292) (lf 16643981379) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3473729)) (node (node (lf 53328528793617) (lf 139654083887216) (lf 53328528793617) (lf 53328528793617)) (lf 99135754527527676485877768) (lf 62129722662989) (lf 3506535)) (node (lf 1044931881915941000) (lf 6107619411) (lf 2072825) (lf 98966515908636))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 11363464594523139899412) (lf 1826911) (lf 3457287)) (node (node (lf 1761439) (lf 17046683720) (lf 1761439) (lf 1761439)) (lf 516145) (lf 108203214782563847118569510) (lf 3162443)) (node (lf 319523) (lf 6241755205) (lf 69826438291503) (lf 3359091)) (node (lf 4094042157) (lf 12618104422856315822162) (lf 8523800631) (lf 10603487262))) (node (node (node (lf 24740957921293) (lf 139650057355316) (lf 24740957921293) (lf 24740957921293)) (lf 94905178124558541550665754) (lf 69825364353055) (lf 3227941)) (node (node (lf 32437673615379) (lf 131955757547606) (lf 32437673615379) (lf 32437673615379)) (lf 46734143692805) (lf 66528037642343) (lf 3359063)) (node (lf 99517413499013) (lf 7449862223) (lf 62129856946225) (lf 3441021)) (node (lf 1433647) (lf 66526963769429) (lf 68727732019293) (lf 136350046027806)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 7583703085) (lf 122060556427418) (lf 140203706269886)) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (lf 139100905906333) (lf 141302345490653) (lf 3375413)) (node (node (lf 10551960982613844549658) (lf 131956831289446) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 963883583311200390) (lf 136904835899561) (lf 3309923)) (node (lf 22542605918217) (lf 62128917192721) (lf 9445818463007429755056) (lf 117657408552976))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 3691421747) (lf 105181121517887267174711324) (lf 3195139)) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (lf 105015911309471) (lf 59930162274341) (lf 3178821)) (node (lf 6509830173) (lf 1695949) (lf 68726792429613) (lf 3309933)) (node (lf 10994736881380318609442) (lf 48933972254741) (lf 2072805) (lf 10469572636))) (node (node (node (lf 1630343) (lf 13087703092) (lf 1630343) (lf 1630343)) (lf 11437512784544503578662) (lf 53332690001999) (lf 3326229)) (node (node (lf 12282224787) (lf 126458065109076) (lf 12282224787) (lf 12282224787)) (lf 1441185969645944864) (lf 131407143297191) (lf 3293515)) (node (lf 1368227) (lf 14832771277) (lf 140203907735783) (lf 3375481)) (node (lf 3020201997) (lf 122610110881991) (lf 2039929) (lf 100066161770526))) (node (node (node (lf 112709673787525) (lf 116560447045686) (lf 112709673787525) (lf 112709673787525)) (lf 104466222637210) (lf 140202833862875) (lf 3211559)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 97926090784102505085681668) (lf 66528037642341) (lf 3490135)) (node (lf 56628540153895) (lf 16040730831) (lf 13577312605488510992464) (lf 3359103)) (node (lf 7449468967) (lf 136903762043093) (lf 14020088513050138345532) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 7583703057) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 4228341791) (lf 141302345474257) (lf 3522869)) (node (node (lf 12819095707) (lf 16108052592) (lf 12819095707) (lf 12819095707)) (lf 48933166964805) (lf 893035) (lf 3424613)) (node (lf 128104447402149) (lf 132505178595473) (lf 974899) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 117659019165736) (lf 2617319431) (lf 2617319431)) (lf 92484965266054652776169490) (lf 121510733455517) (lf 3326211)) (node (node (lf 14295408773) (lf 15033172040) (lf 14295408773) (lf 14295408773)) (lf 140200551833775) (lf 13134568224772871192612) (lf 3227975)) (node (lf 123705863954589) (lf 1695939) (lf 9298226494919463764140) (lf 3309935)) (node (lf 1433763) (lf 12544182333624451366932) (lf 1876149) (lf 125354795368476))) (node (node (node (lf 9740061023700435124228) (lf 123157382692916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691421737) (lf 53332689936415) (lf 3326235)) (node (node (lf 1777813) (lf 136353669906516) (lf 1777813) (lf 1777813)) (lf 680003) (lf 127558852591782) (lf 3211601)) (node (lf 55528894275589) (lf 1695823) (lf 140203773452495) (lf 3473785)) (node (lf 12685025453) (lf 1777753) (lf 141303956185305) (lf 116558836432926))) (node (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 68723570860085) (lf 140202833862863) (lf 3326247)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 1026937276964839618) (lf 66527500738601) (lf 3178845)) (node (lf 100617059377319) (lf 16040714383) (lf 13577312604388730732592) (lf 3473791)) (node (lf 12819243183) (lf 16711885015) (lf 2089087) (lf 12215148598)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849681) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 1597547) (lf 46732801122323) (lf 46732801122323)) (lf 8523341879) (lf 9445746397716005126304) (lf 3522875)) (node (node (lf 18144022470673) (lf 16913358972) (lf 18144022470673) (lf 18144022470673)) (lf 57729796874309) (lf 1941739) (lf 3359079)) (node (lf 792726454291169416) (lf 1080987069898670284) (lf 811091) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 123709890863261) (lf 3482023)) (node (node (lf 1499283) (lf 1925192) (lf 1499283) (lf 1499283)) (lf 1144019321196232862) (lf 61029942616135) (lf 3408201)) (node (lf 15100813469) (lf 1925339) (lf 62129856897071) (lf 3441009)) (node (lf 1925307) (lf 1761367) (lf 8121147479) (lf 131951865233436))) (node (node (node (lf 92918464454789) (lf 15772057652) (lf 92918464454789) (lf 92918464454789)) (lf 434217) (lf 69825364451359) (lf 3408159)) (node (node (lf 118757994430600) (lf 125358687682646) (lf 118757994430600) (lf 118757994430600)) (lf 1613893) (lf 62129454243941) (lf 3424597)) (node (lf 125905692598437) (lf 5436465167) (lf 9372026984762365821102) (lf 3219847)) (node (lf 11611185293) (lf 53332287348809) (lf 8389615675) (lf 126454441230366))) (node (node (node (lf 96217938927759) (lf 136351656640566) (lf 96217938927759) (lf 96217938927759)) (lf 8389107765) (lf 1843297) (lf 3260715)) (node (node (lf 85837127663781805736230924) (lf 15301697636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 56630151028807) (lf 66527500509225) (lf 3375457)) (node (lf 127004935774343) (lf 62128917192783) (lf 141303419363505) (lf 86871082516496)) (node (lf 16040452263) (lf 1117015867454570708) (lf 14093884496544365527102) (lf 1335368))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 7583703087) (lf 14967087323) (lf 140754603065534)) (node (node (lf 7674638256168252850316) (lf 14227767363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103916399665309) (lf 12986944728738332016672) (lf 3309873)) (node (node (lf 8117414157133615890572) (lf 139653278580836) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 56630687883271) (lf 136904835915945) (lf 3514795)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 8892402629997261095088) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 797232803100295312) (lf 68725718556701) (lf 1157563659344281824)) (node (node (lf 10537312403) (lf 16644595832) (lf 10537312403) (lf 10537312403)) (lf 69823216672815) (lf 1876069) (lf 3506497)) (node (node (lf 6509830175) (lf 138555109113976) (lf 6509830175) (lf 6509830175)) (lf 99135754527527676485861384) (lf 68727060930637) (lf 3260777)) (node (lf 876589) (lf 5839151123) (lf 2040037) (lf 100066027552796))) (node (node (node (lf 1171591) (lf 139649252048936) (lf 1171591) (lf 1171591)) (lf 12685058213) (lf 53332690034775) (lf 3178761)) (node (node (lf 1499271) (lf 117661971955796) (lf 1499271) (lf 1499271)) (lf 516129) (lf 131407277777095) (lf 3195211)) (node (lf 417827) (lf 7315497029) (lf 110620845065368920025317422) (lf 3391859)) (node (lf 3288702989) (lf 12618104419557713788998) (lf 7986798679) (lf 10940039198))) (node (node (node (lf 42333143965709) (lf 12214362166) (lf 42333143965709) (lf 42333143965709)) (lf 12819341499) (lf 105784551419033653416149022) (lf 3260709)) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55530236715013) (lf 62129454243913) (lf 3408215)) (node (lf 8412490009117514285188) (lf 7449731087) (lf 62129856716849) (lf 3473789)) (node (lf 3288719399) (lf 66526426865737) (lf 1711436586065690716) (lf 138549069316126)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 62125695672337) (lf 1810525) (lf 141304359002361)) (node (node (lf 1812111379) (lf 15033172035) (lf 1812111379) (lf 1812111379)) (lf 1135011022429913260) (lf 141302345490649) (lf 3391797)) (node (node (lf 10551960982613844549646) (lf 136354877866086) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1035941177349128326) (lf 136905372803241) (lf 3342691)) (node (lf 3288670245) (lf 101553901283135817486237712) (lf 1007735) (lf 123154966773776))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 3959857203) (lf 123709890978005) (lf 3227907)) (node (node (lf 12147990677) (lf 17047249022) (lf 12147990677) (lf 12147990677)) (lf 140200551866551) (lf 13134568226422340206660) (lf 3227973)) (node (lf 6509830161) (lf 1679555) (lf 110016382146554406048989228) (lf 3211631)) (node (lf 1433773) (lf 51132995510293) (lf 2072789) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 12080185396) (lf 13356032135) (lf 13356032135)) (lf 12819292327) (lf 69825498701911) (lf 3244315)) (node (node (lf 12282224775) (lf 14227955796) (lf 12282224775) (lf 12282224775)) (lf 1597507) (lf 130857454854342) (lf 3342667)) (node (lf 1351717) (lf 15906513101) (lf 132507192058031) (lf 3408249)) (node (lf 7315234853) (lf 14564384967) (lf 1693419988264484952) (lf 10603749406))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 1548349) (lf 123710025162959) (lf 3227943)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 97926681079912863791333380) (lf 62129454227529) (lf 3539287)) (node (lf 56628003266567) (lf 14966972615) (lf 13577312605488510992432) (lf 3383707)) (node (lf 7449600047) (lf 14564384981) (lf 1711436585126035516) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 91882494582086001678942224) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 1269907) (lf 15435874371) (lf 1269907) (lf 1269907)) (lf 8523341883) (lf 9445746397716005191888) (lf 3408183)) (node (node (lf 12819095695) (lf 16643981419) (lf 12819095695) (lf 12819095695)) (lf 57729259987013) (lf 909419) (lf 3457381)) (node (lf 97318121824393) (lf 132506252353741) (lf 1007715) (lf 131951059927056))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 123709890928845) (lf 3350935)) (node (node (lf 99516339626117) (lf 15301640264) (lf 99516339626117) (lf 99516339626117)) (lf 140200551833759) (lf 13134568226422339960868) (lf 3260743)) (node (lf 10805829777) (lf 1794255) (lf 1957999) (lf 3342703)) (node (lf 1532079) (lf 12544200348022960848916) (lf 1745077) (lf 126454307012636))) (node (node (node (lf 9731907719) (lf 125356405981236) (lf 9731907719) (lf 9731907719)) (lf 8120623157) (lf 69825498701855) (lf 3440925)) (node (node (lf 1319049) (lf 138552693194836) (lf 1319049) (lf 1319049)) (lf 811075) (lf 1071984270166769830) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 140203773452463) (lf 3506553)) (node (lf 11879686285) (lf 53332287348821) (lf 140754200363224) (lf 117658348077086))) (node (node (node (lf 17043571204103) (lf 12214689846) (lf 17043571204103) (lf 17043571204103)) (lf 68723570860061) (lf 140202833862815) (lf 3162411)) (node (node (lf 33537051025429) (lf 138553498501216) (lf 33537051025429) (lf 33537051025429)) (lf 1026932878448541828) (lf 57731139051561) (lf 3277149)) (node (lf 127005338443943) (lf 1712209) (lf 132507192107217) (lf 3506559)) (node (lf 11879702671) (lf 15101272277) (lf 14093884496544902529118) (lf 1597475)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 97318390276241) (lf 68725987057741) (lf 141304224686305)) (node (node (lf 46731190509573) (lf 1925315) (lf 46731190509573) (lf 46731190509573)) (lf 4228243487) (lf 9445746397715736690848) (lf 3350935)) (node (node (lf 2214846493) (lf 17047576702) (lf 2214846493) (lf 2214846493)) (lf 57729796874249) (lf 1958123) (lf 3408231)) (node (lf 1044931881915957412) (lf 1080978823360118928) (lf 811059) (lf 10469269532))) (node (node (node (lf 9666409167489381498887) (lf 15771959336) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 4094074901) (lf 139103322218653) (lf 3514795)) (node (node (lf 1761427) (lf 16107044936) (lf 1761427) (lf 1761427)) (lf 516157) (lf 108203214782563847118798918) (lf 3424585)) (node (lf 15100813457) (lf 1053962173398220994) (lf 69826572574799) (lf 3457393)) (node (lf 1053944579064430754) (lf 52232775721031) (lf 8121147447) (lf 136349911810076))) (node (node (node (lf 11342520453) (lf 131953475846196) (lf 11342520453) (lf 11342520453)) (lf 991285) (lf 69825364418639) (lf 3440927)) (node (node (lf 17044376608787) (lf 126458199326806) (lf 17044376608787) (lf 17044376608787)) (lf 46734412161093) (lf 66527500755045) (lf 3473749)) (node (lf 99517145063557) (lf 6375989319) (lf 1974385) (lf 3375485)) (node (lf 12684992653) (lf 66526963769431) (lf 8523833435) (lf 10604077086))) (node (node (node (lf 927837191354310790) (lf 138550679928886) (lf 927837191354310790) (lf 927837191354310790)) (lf 8389107757) (lf 12986944728738600517712) (lf 3309867)) (node (node (lf 88521223397525) (lf 15772450916) (lf 88521223397525) (lf 88521223397525)) (lf 56630687899719) (lf 108807751488355205353373736) (lf 3408225)) (node (lf 127005875364007) (lf 53331750412305) (lf 132507057660081) (lf 10939924496)) (node (lf 16040583343) (lf 1794139) (lf 14093884494345342271550) (lf 14227767331))))) (node (node (node (node (node (lf 548883) (lf 15033720928) (lf 548883) (lf 548883)) (lf 62125695688721) (lf 14832853147) (lf 140754602934462)) (node (node (lf 7674638256168252850312) (lf 14228676692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021021) (lf 12986944727638820388896) (lf 3277107)) (node (node (lf 1302559) (lf 15435915366) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 136905372803301) (lf 3539297)) (node (lf 1384489) (lf 53331750363153) (lf 9445818464107209818288) (lf 9664266256))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 1080961229026328744) (lf 68725718491165) (lf 3162371)) (node (node (lf 12147925139) (lf 16912449603) (lf 12147925139) (lf 12147925139)) (lf 69823216672799) (lf 59930162520133) (lf 3522881)) (node (node (lf 2214830097) (lf 139654620758136) (lf 2214830097) (lf 2214830097)) (lf 876623) (lf 68727060930605) (lf 3178861)) (node (lf 876591) (lf 1744981) (lf 2040021) (lf 10469531676))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 103366241058964) (lf 69825498701915) (lf 3178773)) (node (node (lf 1761415) (lf 123159530176596) (lf 1761415) (lf 1761415)) (lf 499761) (lf 131407277777063) (lf 3244363)) (node (lf 811043) (lf 7315628109) (lf 110621361578709332567638062) (lf 3506547)) (node (lf 7315267629) (lf 12618104422856315822150) (lf 7986798647) (lf 92369580261406))) (node (node (node (lf 86321394720901) (lf 13087719478) (lf 86321394720901) (lf 86321394720901)) (lf 12685107355) (lf 105785658228184424664121374) (lf 3309861)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55531042086981) (lf 66527500755017) (lf 3424599)) (node (lf 8412526040113556504708) (lf 14027448519) (lf 62129722499121) (lf 3506557)) (node (lf 4228259887) (lf 66526963769417) (lf 1711436586065690684) (lf 139648580960286)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 3288670225) (lf 53332555817045) (lf 141304359002353)) (node (node (lf 3422724115) (lf 15033983072) (lf 3422724115) (lf 3422724115)) (lf 1135011022429847708) (lf 141302345490593) (lf 3424565)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 1035945575395639430) (lf 1117024664621465828) (lf 3375461)) (node (lf 2751766537) (lf 132506252353743) (lf 974947) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 11274879016) (lf 11074183301) (lf 11074183301)) (lf 3959873587) (lf 139103322218715) (lf 3252619)) (node (node (lf 14295474325) (lf 14227767368) (lf 14295474325) (lf 14295474325)) (lf 140200551866527) (lf 13134568226422340206628) (lf 3342661)) (node (lf 10805829789) (lf 1794253) (lf 110016824881924623630434348) (lf 3260783)) (node (lf 1532077) (lf 12544200349672429731908) (lf 2072757) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 12752183462) (lf 53332690001951) (lf 3277083)) (node (node (lf 14429905055) (lf 15772319828) (lf 14429905055) (lf 14429905055)) (lf 565315) (lf 130857454854310) (lf 3391821)) (node (lf 55528894308389) (lf 14832738501) (lf 140203907735759) (lf 3424633)) (node (lf 7315365933) (lf 14967038151) (lf 17249018089) (lf 13087522846))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 4094124085) (lf 140202833862871) (lf 3260711)) (node (node (lf 837756402579759250) (lf 15772418144) (lf 837756402579759250) (lf 837756402579759250)) (lf 97926681115943859833552900) (lf 62129454227497) (lf 3391835)) (node (lf 88858040197222780681601030) (lf 16040714439) (lf 111225344864161882050265136) (lf 3408255)) (node (lf 7449468943) (lf 136904298930391) (lf 141304224522429) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16107044899) (lf 1335443) (lf 1335443)) (lf 97318524493969) (lf 53332555767885) (lf 141304358904033)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 4228309039) (lf 8302034753247350751392) (lf 3522871)) (node (node (lf 14966841503) (lf 16644923512) (lf 14966841503) (lf 14966841503)) (lf 57729796874311) (lf 876643) (lf 3506533)) (node (lf 128104984289447) (lf 123709085556881) (lf 1007699) (lf 136349106503696))) (node (node (node (lf 2617368583) (lf 125355600674856) (lf 2617368583) (lf 2617368583)) (lf 3557187621) (lf 123709890928797) (lf 3416479)) (node (node (lf 117110136348821) (lf 15435874376) (lf 117110136348821) (lf 117110136348821)) (lf 140200551768223) (lf 1062977070777794724) (lf 3342663)) (node (lf 15100813471) (lf 1925327) (lf 69826572574823) (lf 3375473)) (node (lf 1925295) (lf 12544200349672429617172) (lf 8523817079) (lf 10469859356))) (node (node (node (lf 11342520455) (lf 126455917625396) (lf 11342520455) (lf 11342520455)) (lf 450601) (lf 69825364451415) (lf 3522845)) (node (node (lf 1777825) (lf 139652204838996) (lf 1777825) (lf 1777825)) (lf 1614019) (lf 130857387475110) (lf 3375445)) (node (lf 99517413531813) (lf 6376005711) (lf 131407143362735) (lf 3539321)) (node (lf 15906250925) (lf 48934106603593) (lf 8523849851) (lf 123155906297886))) (node (node (node (lf 25840603766799) (lf 15772074038) (lf 25840603766799) (lf 25840603766799)) (lf 4094074925) (lf 140202699579599) (lf 3195179)) (node (node (lf 51129237069845) (lf 139653010145376) (lf 51129237069845) (lf 51129237069845)) (lf 1630279) (lf 66528037642313) (lf 3211615)) (node (lf 100616656707719) (lf 53331750412361) (lf 132507192107185) (lf 3539327)) (node (lf 12819226791) (lf 16711885013) (lf 14093884496544902529086) (lf 1335363)))) (node (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 132503030833321) (lf 68725987057693) (lf 141303956250849)) (node (node (lf 46732801187861) (lf 16107044931) (lf 46732801187861) (lf 46732801187861)) (lf 8523341871) (lf 9445746396616225063072) (lf 3375425)) (node (node (lf 53328528793629) (lf 136355548954736) (lf 53328528793629) (lf 53328528793629)) (lf 99135754527527676485877828) (lf 1941613) (lf 3424615)) (node (lf 1044928033423917192) (lf 5839167571) (lf 679987) (lf 10940022812))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 3557072917) (lf 139103053717661) (lf 3547567)) (node (node (lf 1302663) (lf 16643981384) (lf 1302663) (lf 1302663)) (lf 4228358193) (lf 108203214782563847118798886) (lf 3457353)) (node (lf 1335331) (lf 6241787981) (lf 69826572574767) (lf 3482023)) (node (lf 1417261) (lf 103367511432038939215151174) (lf 8523800679) (lf 138548935098396))) (node (node (node (lf 11342585993) (lf 136351522422836) (lf 11342585993) (lf 11342585993)) (lf 991273) (lf 52232641437727) (lf 3522847)) (node (node (lf 32437673631771) (lf 14362173526) (lf 32437673631771) (lf 32437673631771)) (lf 55530505183301) (lf 57731273498697) (lf 3490133)) (node (lf 125906229469349) (lf 7449731143) (lf 62129856946281) (lf 3391869)) (node (lf 15906349229) (lf 66526426882121) (lf 8523833403) (lf 15771877406))) (node (node (node (lf 97316510998665) (lf 139650191573046) (lf 97316510998665) (lf 97316510998665)) (lf 8389107741) (lf 106389051217826615441096736) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 131956697071716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 47833655336967) (lf 128108608659625) (lf 3440993)) (node (lf 127005875298439) (lf 53331750395977) (lf 141303419314353) (lf 92368640737296)) (node (lf 16040452239) (lf 6376104027) (lf 141304358887615) (lf 14228414548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ae12f82591051 0x24b61f383e3115d 0x24be17e83db077d 0x24c646283dd118d) (w 0x24c41f183d911b1 0x15402c801a9263 0x58c144824680ab 0x5741234933816a)) (q (w 0x175c2fc40b5816a 0xa9e2e182a7126b 0x3fa49bc39f0785 0xeba0ecc1d903b6) (w 0x1b7449cc5e50b2e 0x1c5431c863b0ec6 0xb8427684b50e26 0x165c2fc463b8a42))) (q (q (w 0x1d84388493b8b22 0xf0249fc739127b 0xf421e0c3c70b22 0x1db437143c788ee) (w 0x1d7a35cc6b91283 0x251637e89438ec2 0x17da4a3c4810bca 0x24c07749498a6e)) (q (w 0x99c078409381fa 0xcf2077c101020a 0xec207ec47308d6 0x6a4a5c39f07ae) (w 0x1daa4a6c0a70162 0x25463ae894f8eda 0x170423085e90bf2 0x2fc00d49538bae)))) (q (q (q (w 0x255e03389558172 0xe7c2e483d70789 0x256e4a1873892b3 0x19ba4aec56b0bca) (w 0x168c430466f8e62 0x24924b0c85f12bf 0x12f24b1c5a90b5e 0xfdc45749658942)) (q (w 0xfe44594967917e 0x1d2a4b5c8bf12d3 0x1b5a4b6c76b0eda 0x1a824b7c6e30eda) (w 0x1d6c36249718ec2 0x20c41fa883492e7 0x25de3b686fa92eb 0x25ee24289798ed6))) (q (q (w 0x16824bec96f0765 0x17523a1c6410e86 0x1cfc374497f8c2a 0x12c24c1c7211303) (w 0x1d8436c49858b36 0x1b8a4c4c6fd130f 0x262e23f897792ee 0x134a4c6c977077d)) (q (w 0x1c14381498f82f2 0xb2c24286a51323 0x26563a886da9327 0x265e07d83b50caa) (w 0x17e24ccc5970be9 0x1db434f499b8536 0x267e3b6875c933b 0x257a4d0c76d0e6d))))) (q (q (q (q (w 0x16b446949a38b52 0x213a4d3c5a3134b 0x12124d4c5af0b5a 0x1be436549ab8df6) (w 0x26b60d583290cfa 0x26be2d785a310bd 0x91a4d8c5a91099 0x18d433f49b382ae)) (q (w 0x1bf4243467f8356 0x26de2e08926936b 0x1a324dcc1d10379 0x229400d468d8ec2) (w 0xfcc45849bb903a 0x1cfc36e49bd917e 0x12c41d989bf8e2a 0x270e4c484869383))) (q (q (w 0x1daa4e2c2ad0379 0x1c1436f499d933a 0x4ec09787d6938f 0x272e3a8874e9393) (w 0x1c6a4e6c9870e99 0x274638789cf8eda 0x6aa4e9c5dd0bf1 0x26843b549d58cfa)) (q (w 0x17324ebc5f71343 0x1f3c00d49d9939a 0x2ec00d47c58f8a 0x22b443f87cf818a) (w 0x27763a8876293b7 0x1484471861311d1 0x277e2f485ed0bae 0x278646083e111a9)))) (q (q (q (w 0x278e42683e1109d 0x21aa4f2c58d0bd1 0x278a4f3c86907c2 0x27a62d485a704b6) (w 0x27ae05580a50035 0x27b641783e11061 0x279a4b8c9710ebd 0x278c4f6817904a2)) (q (w 0x27a64f485a70b52 0x36a4f6c25110d5 0x96c41849ef8156 0x1cb24f9c17913e3) (w 0x27d62a2832912e6 0x1dc44fbc7510dcd 0x1af24fdc3bf13f3 0x27fe37f89fd8ea2))) (q (q (w 0x18b2500c4850646 0x280e00486790e92 0x281631b875f0bd1 0x121c503c9450bd1) (w 0x282e3a486c69413 0xefa506c595095d 0x28462e08a0f889a 0x284e36c87610d75)) (q (w 0xa1e143828b0379 0x17e2145c14f0961 0x11542428a1592f2 0x18d43194a178542) (w 0x18d62cd84ac8c67 0x18dc36c8711075e 0x286e4a0875c9433 0x24d250ec7050dd5)))))) (q (q (q (q (q (w 0x1dc424085e90582 0x190431c86fb0eba 0x17041df86e30dce 0xb0620c85d7073e) (w 0x1792320c14f0c75 0x27c1d84a1f8bae 0x25142434a218836 0x53c27a84b0928b)) (q (w 0x180c1e585d49447 0x28964c684808797 0x21e2513c9890901 0x1202514c8710a42) (w 0x75c2c04a07940e 0x75e2c085330b12 0x9ec515c5270bcd 0x28be38286c0945b))) (q (q (w 0x1d8a518c2e1075d 0x165c1d84a33932a 0x1d8c36f8a358bd2 0x1a3c34886390c7a) (w 0x18bc31680088c73 0x18be2d288da8c5b 0x25bc507414f829e 0x1a3e1cf85c10762)) (q (w 0x20da507c3750b01 0xd342994a378b4a 0xb02299c5830b12 0x148445e42c1889a) (w 0xb8442a4a39916a 0x19fc39a4a3b909a 0x28f617088688e6b 0xd142f24a3f90e2)))) (q (q (q (w 0x290e1c387809483 0x6f234bc63f0d2d 0xa442fb4a4582ea 0x18fe31f8692948f) (w 0x1a4e17482e31169 0x6aa501ca030355 0x28cc1d846798cf2 0x21a2525c5e51493)) (q (w 0x12b2526c82f02f2 0x1b1c1944a4f8b2a 0xa2414281bc8d8f 0x25c64b885ec94a3) (w 0x1d7c1d785970bd1 0x1cf231bc6370db2 0x294e380873d8e7e 0xc7a52ac4870ae6))) (q (q (w 0xb84276848713fe 0x53412349ff870a 0x29662cd84b114af 0x296e17084ed063d) (w 0x297630686131241 0x1afa52fc93d0d75 0x19c0824a618e7e 0x29962cc85f894c7)) (q (w 0x22533c417075d 0x18ba313c6290c4e 0x2842314c75f13be 0x18f43b349df873e) (w 0x29a613d85e68c7b 0xf04535c9770909 0x29be157860a94db 0xe145364a71837a))))) (q (q (q (q (w 0x277c1c28a6a94e7 0x1134435886910f2 0x29de12d884294eb 0x20ca53cc25b1089) (w 0x96c3d04a7b84b6 0x29de2d18a7694fb 0x1f1a53fc0590105 0x5e453b4a81824a)) (q (w 0x29dc4d14a839346 0x2a16128882894ef 0x1e0c02f89570105 0x2a1e02f808692af) (w 0x4b43e589570f49 0x29d408c81250256 0xbdc0a5825110da 0xb64185837106ce))) (q (q (w 0x18642c44957809a 0x2a26128887e94eb 0x2882545c25110f9 0x2a361cf841b1386) (w 0x21f4547c2511345 0x1752541c5a31506 0x4945034a9187e6 0x106422a8a9384f6)) (q (w 0x30c4364a958bae 0x21fc54a87cb0582 0x27a417b825110d6 0x288a54ac5a71506) (w 0xe340a387fd05c2 0x1ca436a81ab0a5a 0x1ccc3ad86f90cee 0xd642b085450e5a)))) (q (q (q (w 0x73c13981230552 0x17e42fa85130682 0x17942f4848108fa 0x1d7437d870f0ee2) (w 0x1b8c373876d0ea2 0x11542eb85c10782 0x11542eb8a929447 0x2a6615085f8952f)) (q (w 0xf0437387510ee2 0x2a5c20c88c50b82 0x11542eb82f70192 0xa0408f8a06952f) (w 0x29e42d38a969537 0x2a7629085e4952f 0x30454b825b0f8d 0x2a0c4f48a9502f2))) (q (q (w 0x15140a38734952b 0x8e41ac81ed0b42 0x144c0e7856104e6 0x17a423e85f5126a) (w 0x1bec3b887470bca 0x1db43a887050eba 0x1a3c37186e70dd6 0x175c2e0839f13be)) (q (w 0x1a3e22682398832 0x19f40d58a2d0a89 0x1be415482a30e5a 0x1b2c2fa89350eb6) (w 0xca43ae87710d8a 0x1074208876d0ea2 0xf0451186e30dce 0x221446685c10bae))))))) (q (q (q (q (q (q (w 0x8e622a82390ffa 0x29e2151c97708f9 0x1b8c1e042a982f2 0x1cd637d867d8eda) (w 0xefa3a3c38508fa 0x16344c64a2393ee 0x113c0928a930902 0xaa61548a88931b)) (q (w 0x27a417b839f1319 0x22c24c6ca830832 0x1bf42438a79870a 0x9ec09286290ec2) (w 0x184c4f4898d11c6 0x26365418419152a 0x25ce19489730ded 0x29fa549c1f90101))) (q (q (w 0x296c3174a9780ce 0x1d8435d88b1070a 0xbdc471827b0c52 0x99c14646298832) (w 0x41408081d304cf 0x174406d4085810a 0xab4305407f80fe 0x18be0a581b50302)) (q (w 0x3ac3ec86410f8d 0x17c317828d0206 0x1b42d2807f010e 0x27ac54b801b010a) (w 0x1fe11a85e10296 0x29c2042c05f14f9 0x21c04181f103aa 0x1fc042c79b010a)))) (q (q (q (w 0x4ac08c84190296 0x304128878281d7 0xdc422080eb0ef6 0xcac19a836d06ce) (w 0x13416c830b066e 0x4b41d385e108f6 0x756096878681d7 0xd9c1b88a9712a9)) (q (w 0xc2c3e887ab051b 0xb640a580eb03aa 0x2a544c684cb009a 0x4ac08c8a8313d2) (w 0x75616c828c81d7 0x1f843ca828d8616 0x4ac09680eb0f76 0x13416c814b0232))) (q (q (w 0x3ae4c68a950c26 0x1f443cd83851519 0x18be09a81390fc2 0x20c1c2805f107d) (w 0x94412d8061149a 0x1b6c3a8865501f6 0x1064510809f151a 0x1f82030c27b073e)) (q (w 0x1f4232ac7bb03aa 0xb640a581d500fe 0xdc41b3836d009a 0x18bc0308655010a) (w 0xdb41b383710882 0xc2c19b832b066a 0x132c02682d90296 0x10641d385e108f6))))) (q (q (q (q (w 0x2a54309898d0c52 0x1860758a8313d2 0x1e3c03fc2130595 0x1a9430585a50522) (w 0x27fc24387030e0a 0x2932042c419070a 0xbdc042825104b6 0x2a0c13d89e90996)) (q (w 0x7562d288fe810b 0x1d8436c83af05c2 0x22f41c384870dfa 0xc2c1b680850f2a) (w 0x10644f4804d05b2 0x94443c40859506 0x3ac030808486e3 0x2a543098629073e))) (q (q (w 0x182a030c9e91506 0x27cc4354085822a 0x18603082510b4e 0x3ae12880c910d5) (w 0x21c408ac12513fd 0x30c06487cb10d2 0x94443c84190b4a 0x3ac30982f70192)) (q (w 0x27a454a80610b4e 0x4543e440619506 0x21742d280c310aa 0x10642d4884d0c26) (w 0x1b6449d83ae81d7 0x1bf438287610eea 0xa8409284810e06 0x28ec06187c908aa)))) (q (q (q (w 0x16a443184190b4a 0x213a075c2f701d6 0x16a407581158b4e 0x3ae0308a8313d2) (w 0x209c314c257108d 0x18be030817502fa 0x1f243d1828d0f01 0x464092812b025a)) (q (w 0xa3602682d90296 0x215432ac7671539 0x163438185a50e0a 0xe7c20c8a250902) (w 0xb0430588628db7 0x213c14686db0886 0x1c0e42882f70b4e 0x1e3e3b686e30789))) (q (q (w 0x25561c584870df6 0x17c0d181db0101 0x25543c08135043a 0x211c0c080850b92) (w 0x1c0c53782b5037a 0x1b6c221844f0f92 0x184c42e862f051a 0xbdc0a582c110c6)) (q (w 0x216c4f484cb009a 0x213c1cf8a830832 0x3ac42884c90b4e 0x18ec46d406180c2) (w 0x2a1a042c9bd11c6 0x16a403040eb8446 0xb044ab885080c3 0x1340a5818105ee)))))) (q (q (q (q (q (w 0xa345448862851b 0x213c4ab88d6851b 0x1340a58181051a 0xdb41b3860303ae) (w 0xfcc18583370656 0x16a42d385d50b4a 0x132c264804d05b2 0x18454185e113d2)) (q (w 0x21343a3885c851b 0x18be20c844d0d1e 0x2144042814f1065 0xbdc2e584b90c5e) (w 0x2112042c41907e6 0x230c48289230c82 0x21620c808510c6 0x53e2fa89a10ad9))) (q (q (w 0x20c406082390fa5 0x21442788c511ae 0xdb41b3860303ae 0xc2c19b832b06a6) (w 0x17542d285a907e6 0xbdc25c81790b4e 0x132c264804d05b2 0x18454185e113d2)) (q (w 0x11342eb899a8473 0x1b9c1e0462f8b82 0x21ac31787710ea2 0x19062d382f7089a) (w 0x169c3208a911189 0x212320c5a711ae 0xd9c2c485a50b52 0x175416c83f30616)))) (q (q (q (w 0x1340fb86050c82 0x8e414681f102ea 0x132426589e900c2 0xfe42ea40619506) (w 0xc2a11cc8f7010b 0xb641e5860306da 0x132c264804d0472 0xb6c1dc423980c2)) (q (w 0xa362ca840d095a 0xaa62d482a910c5 0x17b41e5ca33075d 0x16a442944c985c2) (w 0x190643782510997 0xaa430a806102f2 0x96c265468f8472 0x1854030868f106a))) (q (q (w 0x12b211cc2390552 0x1db438742a98b1e 0x1a3e2308a988997 0x10944a58a330bd1) (w 0x1f236dc281013e 0x275c2b641f983f2 0x12c40c484c08e07 0x1b0438287170e46)) (q (w 0x28ec42a83210942 0x12f2360c84d09d2 0x25561e287478b36 0x17d24abc4251295) (w 0x10941d8498d8a6e 0x37c07089ac937b 0x27a6265876a93af 0x4124f5c7510ee1))))) (q (q (q (q (w 0x93c42349f380da 0x15540de49ff8b52 0x29c65098324949b 0x179c53ec9dd0e25) (w 0x11b41e84a83896a 0x2a4623483d0950f 0x2a5649b896f0761 0x12fc2f3899f0e35)) (q (w 0x17a238dc4a10a42 0x2926212899f9492 0x260c1e24a998bae 0x26041e24a9f8986) (w 0xdbc2ad46bf8d7e 0x2a8652f83209303 0x6262608189095d 0x2a8e2a085431359))) (q (q (w 0xc82552c59b0981 0x1d4439d4aa78d7e 0x175c29b871a9553 0x252c4b783c48e37) (w 0xe7c2e282fd07ae 0x2ab623082a69557 0x17aa557c93f0ad9 0x2ace1da8ab19466)) (q (w 0x1c4a55ac2e70a52 0x26fc25647138ea2 0x2ae607080f8956f 0x12724f5c9eb0e3d) (w 0x1c8255dc3750886 0x3140c147218e7e 0x2af6127814b03e2 0x280a55fc07713ad)))) (q (q (q (w 0x37c06e807500ee 0x280e08d810b021a 0x2a0a560c5210bcd 0x1f92541c2e10a42) (w 0x2b0e473892908c2 0x2b1625a8a7d0bd5 0x175238ac73f0e29 0x1af2563c61f0a02)) (q (w 0xc942b98ac99552 0xc92565c0510712 0x1c4435e84b5031e 0x1ce439d87610ea2) (w 0x5f412746bd8ae6 0x17a44ee874e8e23 0x27762eb873b8b9a 0xf04566c9410e95))) (q (q (w 0x2b3e1ef82fd0b9a 0xf0a4b6c96d0b99 0xe7c566c5cd159a 0x3b41354ad187b2) (w 0x2b4e4fc893681db 0x2b562db896d1269 0x9e0138029048d 0x2b2a56bc09714ad)) (q (w 0x27341d84ad98a42 0x1240c049cd8b9a 0x23720c0c1f7049a 0x22f20fbc8cb073e) (w 0x1b8a56dc8e305fa 0xb841e284b10996 0x26e2265c4a105fa 0x2b4c55649b983e6)))))))) (q (q (q (q (q (q (q (w 0x134a56ec5c908c2 0x16ec56840438086 0x17944ad857295a3 0x2b862308ad095bf) (w 0x275a319c6330011 0x46c07c80fb00c6 0x2b8e1eb8adc80c7 0x2382572c5d715bd)) (q (w 0x30406487df15c2 0x2ba61708aca95cf 0x3245618ad111cd 0x15406d4aeb8182) (w 0x2bb606280bb129a 0x2392577c5c10d1d 0x1dac5778af18192 0xa84165869f0eda))) (q (q (w 0x60a3b5c7e30bae 0x181412785510a96 0x161c300849495e7 0xc41798395069e) (w 0x99414781df03ba 0x61c2d9824515e6 0x178412b887b114a 0x2bd61568af2848b)) (q (w 0x3143e785b50489 0x1dac49388a501a2 0x4dc09d87bd04fe 0x35412b887b0232) (w 0x254e1508952848b 0x2bcc4e2c2b31389 0x234c2128953124e 0x91c47285b502c6)))) (q (q (q (w 0x34406280c90f9e 0x2bde13f88a5122e 0x2bda57cc4250bd1 0x95c43d8187048a) (w 0x4ec3de81370fc6 0x8940da828e848b 0x61c1228af703a6 0x1f8c2f0825710f6)) (q (w 0x4ec3de813d026e 0x91621285ec836b 0x2bde48088d30a42 0xa4457dc5350c09) (w 0x1a8439c82cb0ada 0x17b4493875f0ec2 0x16d4469842512a6 0x16cc48084ef0a42))) (q (q (w 0x1f8c08c80c911ca 0x4ec3de827f026e 0x16cc2da8af695fb 0x6d457e891e95ef) (w 0xc920dac25710f6 0x196c35d8a031576 0x10941d786d90ec2 0x6f452881bf0f7a)) (q (w 0x2bcc57a82910566 0x206c4518917122a 0x1b6456c891e8db3 0xf5c170876b124e) (w 0x22fc1cf812109ea 0x13c02a88d30f2e 0x16cc06d85b51202 0x1f8c4a688e5003a))))) (q (q (q (q (w 0x31406480bb0f9e 0x9b445281870182 0x253401380da8db3 0x6d436c80c50f9e) (w 0x6d612b887b114a 0xebc36cc0f70215 0x1d4436b865d0766 0xf0c37186e70eda)) (q (w 0x1dae1cf83d705c2 0x17f255dc1fb049d 0x267629b82cb133a 0x1c1438787230311) (w 0x138437186eb0eda 0x6d44b141898942 0x1e5c09e8aec836b 0x95c43d81b5041e))) (q (q (w 0x128425f41b5914a 0x1bae554874e8dc7 0x6d2382c74d0b99 0x295a0dac5a904be) (w 0xf5c45f472384da 0x1d4437389370e9f 0x17044b189350ee2 0x3043f182a108c2)) (q (w 0x295e29a860a8dcf 0x1ce4165856d0522 0x2bdc3af87610d42 0x4ec24787bd04fe) (w 0x247c30889250232 0xf5c574448f8c2e 0x36c02a8797117e 0x8442778521091e)))) (q (q (q (w 0x184430b8925123e 0x16d446986e7124e 0x2ec4a685b31202 0x97c57888a5018a) (w 0x83c3ca4055836a 0x10944a941b58422 0x16a402a448f84fe 0x97c12b887a80ab)) (q (w 0x15602a85a909df 0xb2c353c6a90d4d 0x93a3afc7770dcf 0xe242b947958522) (w 0xbf425084c0929b 0x1a3c4fc83c29553 0x27e62e085d708c2 0xd3c2c386010935))) (q (q (w 0x77c01882f3072a 0x58c12381dd03a6 0x16cc30b8af3138a 0xbf40c483c482c7) (w 0x7e453f41898b8a 0x181c07e847300d6 0xdbc185406b849e 0x2bda07ec4d3099e)) (q (w 0x29443de84250796 0x89a0eec91704da 0x774043824703a2 0x1234305855303f2) (w 0x3f40c0817d00d6 0x1e5c1ba8189121a 0x8442908acb0d7a 0x249c0b1891f0a22)))))) (q (q (q (q (q (w 0x240417084f513f2 0x35c3e787e30b66 0x30406280d301b2 0x229448b83d3030e) (w 0x23941cf847b12d6 0x234c277896307e2 0x1541fa83f904be 0x1ae2e28aa880ab)) (q (w 0x24da06bc5d70bd1 0x1d4438f40fd87ae 0x6062d4881c82c7 0x26f202ac05504be) (w 0xe7c54a4189813e 0x77e17e83be83bb 0xd3e3b884611445 0x97c02a825b10bd))) (q (q (w 0x7ec26385588797 0x181c3028af308e6 0x25c416541fb849e 0xbf436044c78a42) (w 0x144642683d70b8a 0x1442888ac710ad 0xa44263885d109a 0x10944a9886303f6)) (q (w 0x2154427827f041e 0x1f243d187811346 0x175402a818710b6 0x31412d85a70b4a) (w 0x4f409d81370232 0x1a3a107c3cb07f2 0x170415085d70ebe 0x218c0da827f0b0f)))) (q (q (q (w 0x96c3e487a310c2 0x83c30a861b0c3e 0x46409b813b027a 0x132a0dac3cb00aa) (w 0x171428883d7031e 0x13645638857109a 0x63e1cf805510aa 0x1a4239807d14fd)) (q (w 0x12740fd89c50566 0x2b2c1ba88630f02 0x28ec1eb86bd13f2 0x21741088521109a) (w 0x3143e787c9031e 0x13640da81870182 0x218442d884b0baa 0xe7c2d288550b46))) (q (q (w 0xf2c1fc85a7109e 0x18f42f6406980aa 0x96c034418f8dbe 0x6d62eb8a8280d3) (w 0x1f220fdc6a90cbd 0x27e43e4420f8182 0x21341eb85118182 0x185402a886110c6)) (q (w 0xe7c1e580690c36 0x15408a406984b6 0x1a612d80690796 0x1541e5c0c910a1) (w 0x154314825b00d2 0x96c3f7406984b6 0x26da02ac05500d2 0x175c34740698b76))))) (q (q (q (q (w 0x21f413f87a48c53 0xca450586ac8c7b 0x240a347c2ed0cbf 0x24d2356c8c105c2) (w 0x76c0b246bd88c2 0x11c0fc4165805a 0x5960a48164808f 0xc320edc51d0ab1)) (q (w 0xb6418541f985b2 0xbce16b82f28617 0x61217ac2d705e9 0x52c0c141858296) (w 0xc3616c830e8307 0x14c2187c51d0ab5 0x5240b345318a36 0x15660a489b882cf))) (q (q (w 0x14ba2adc51d1301 0x144c296452f8a26 0x5be0a1816e8a5b 0x8ca0b8c14302e1) (w 0xb3c1774233828a 0xbb616782ec85df 0x552183c2d1060d 0x14542a341558282)) (q (w 0xbae16782ea8a8f 0x15122a4c5150a91 0x145c25145458a2a 0x1b0641289da8947) (w 0x2a5a36fc3d513bd 0x137c035471f8272 0x1d462e2892e80d7 0x266a3e7c5bf1291)))) (q (q (q (w 0x170431448a58b86 0x24be2db89dc8c53 0x2a3235ec5c10d79 0x136c38d497187aa) (w 0x6d627681b48e37 0xb024c0c4211569 0x107c54d42c187aa 0x26de2e28a9e9337)) (q (w 0x2a0a4dcc5c5159d 0x16a457b49db89da 0x26762df899c93bb 0x132a4efc5151545) (w 0x18c400444cb8b8a 0x2631580088c63 0x6aa01ec6430079 0x19dc0d5462b8cea))) (q (q (w 0x6ae33d81aa8c87 0x8ca33ac6870465 0x1a6413142338d12 0x98e34d82628cef) (w 0xca233dc6c30651 0x1b2419446878d8a 0x1a6636583288d13 0xd22194c6cd0651)) (q (w 0x1bbc20143498d9e 0x100e37884028d37 0x128a361c7090945 0x1c2c25146c58e1a) (w 0x16863a285a08947 0x19da32cc76d0cb1 0x1d841a446778ec2 0x1a6e3b0869a8693))))))) (q (q (q (q (q (q (w 0xf22d0c7610b41 0x1aa432b403d8e7e 0x98e35482628caf 0x19ea315c7590c55) (w 0x1d6c330467b8eb2 0x1aa63ad87288cc3 0x190a004c75b0011 0x1d6c34346438eb6)) (q (w 0x198e3a486628d0f 0x1aca336c7490cd9 0x1d2436146b38e92 0x199639886648d87) (w 0x1c92364c7310e5d 0x1cc435a46cb8e62 0x6ae39881aa8d6b 0x1922344c7310d11))) (q (q (w 0x1be432846498df2 0x1b3637c86d48ca3 0x1a62318c6f90c61 0x1a7433446998df2) (w 0x194e34e86528cd3 0x192a339c69d0ce5 0x227400d464b8d3a 0xcce199801a8d3b)) (q (w 0x6a16bc2d70035 0x226c00d46cf8fea 0xb36166801a8dab 0x6a16cc2d90035) (w 0xce400d432d865a 0x1bbe416801a8673 0x6a378c8930035 0x221c00d46f99106)))) (q (q (q (w 0x1c2e454801a8e13 0x6a386c8ad0035 0x222c00d47259142 0x1cbe433801a8e53) (w 0x6a398c8970035 0x212c00d473f911e 0x1d263c2801a8e8b 0xcf200dc7a90035)) (q (w 0x4419e40198032 0x5600a833c8023 0x1b3a19ec8150d39 0x204c36a469d827e) (w 0xb363fb82cc8d9f 0x128a362c1470d89 0x51c36144a3828e 0x1b563f586ee8d87))) (q (q (w 0x1be2377c80b0de1 0x1ffc38446f18ff6 0x1c26410870a8df3 0x1c92385c8250e19) (w 0x200c394470d9032 0x1ca63f9872e8e4b 0x1cfa397c80f0e61 0x1fbc3a24731900e)) (q (w 0x1d163be87488e7f 0x1c6a00dc79f0035 0x49450b471b8b7e 0x1d6627389b88e93) (w 0x132a3adc9dd12c5 0x9ec3df44cb89be 0x644dd476184f2 0x1db648b8011002a))))) (q (q (q (q (w 0xb5e06280bb05ad 0x1df606280bb1375 0x1e16212809f1555 0x1ea623584730029) (w 0x1fd610985211299 0x1fde1ec83df115d 0x144c0e383451359 0x211a1a2c4af0962)) (q (w 0x215a3fdc25904ba 0x160a40ac84d05fa 0xae2416c5030a96 0x212e301860703fa) (w 0x219e22f84590d31 0x220e42e853710ad 0x221e48282e11185 0x222e150829910fd))) (q (q (w 0x223e27584f71169 0x224e43884f110d1 0x225e46484f1115d 0x226e13d827f0f45) (w 0x227642684f110a9 0x67c12782ad0ab1 0x15660bc85030342 0x250c2f6828d1581)) (q (w 0x1fd42908739127a 0x42c55f810c851b 0x1b5203cc10d00f2 0x1cfa450c0c50176) (w 0x15ca454c0c50176 0x13dc1c485cd0dd6 0x22f410987868dd7 0x25360bc84ce915b)))) (q (q (q (w 0x277628489b98a96 0xbaa505c3750111 0x5940824a178d56 0x16542f24a23848e) (w 0x29fe49e8943095e 0xedc1d7809714b1 0x274a52cc987127a 0x112424049d3888e)) (q (w 0x2a0e22186028893 0x25e42404a8d8a6a 0x103c22389d3152b 0x11262078448888f) (w 0x261c4a7893b0761 0x2a5e24086fd0df6 0x22254dcac90649 0x14dc25e4a9f80ce))) (q (q (w 0x12bc4044aa38942 0x12b2554c141028e 0xb5444888a70a42 0x175c5604ab5859e) (w 0x2b2646a88c9157f 0x17a2565c5190bc9 0x9d613a8acf8bb6 0x79e0f381e90bed)) (q (w 0x2b6616982cf075d 0x144c33d87270a5d 0x19ec3684ae9838e 0x18cc35746d1871a) (w 0xbae167802305d6 0x12ba357c2b50c0d 0x144c5654aed8a2e 0x2bce25085a09597)))))) (q (q (q (q (q (w 0x2bd629581c30bd9 0x2bde29482e71431 0x1b8a57ec271159d 0x1d4a57fc1e903ca) (w 0xd8c25e4b018e2a 0x1284256436386ba 0xd0c1a384b49607 0x2c161a38ae88687)) (q (w 0x2c1e28c85150be9 0x12b2175c3ad05d5 0x16d446a4b09868e 0x2bb62898aec9617) (w 0x70e29581c30bcd 0x70a527ca4f0bcd 0x18920e1c52b141a 0x2c36303860b0a96))) (q (q (w 0x2c2a587c5b90dc5 0x53425a4b0b8b5e 0x144c28b84ac9623 0x2c562ef85f69627) (w 0x1d4a58bc54f0c05 0x14d45234b198e42 0x1a64395852c948f 0x162e28f858a9637)) (q (w 0x6400880150e49 0x16fc2a24b1d91c2 0x181a58fc5f90bf6 0x177c58f4b21938a) (w 0x1a1c4d6872d052a 0xe861d083ae963f 0x17ee2fe858d0bf5 0x27ac2fd45fd929e)))) (q (q (q (w 0x2c8e53e84ac93d7 0x24d2592c2a513a9 0x152c3014a95952a 0x2ca62a684d4964f) (w 0x17da595c5d7140d 0x17f437d4b2d8b86 0x2cbe1b3839a8bfb 0x2472598c41f0901)) (q (w 0x21f2599c51d0c06 0x9b431b4b358832 0x148450c4b3794b2 0x294c2414a198832) (w 0x17642f24a538ae6 0x2cee4c483b09673 0x181c30181fd03b5 0x12044bc85f483b7))) (q (q (w 0x2cf62eb85f492f3 0x86c0de82af0c09 0x153c0eb421b8442 0x86e10d858883af) (w 0x12b2110c4190c75 0x22122a7c2df0a52 0x8640de458995b2 0x29be2c28a6f043e)) (q (w 0x29ba1b1c3630909 0xd5425e4a6f8a96 0x29ba1b1c36306b2 0x1cb42a34a6f8a06) (w 0x114e2298484967f 0x93a5a0c1690341 0x140c4dc4b4382e6 0x182c29a84be9373))))) (q (q (q (q (w 0x250c4e785e90b2a 0x16e42e6874d0e96 0x16442cb873a968b 0x133411c84ce8e77) (w 0xdbc0fc42398be6 0xf3c1854b47898a 0x1d521b6c04b06da 0x175c4ae43cf9322)) (q (w 0x168c421495d8a6e 0x14dc2eb814e9693 0xb1c2b6414f8b7e 0x209a163c5211582) (w 0x123c4224b4b8b52 0x2d3630d86151086 0x1c0e29085d70e05 0x27361ec839f1399))) (q (q (w 0x168c5a7c25d1081 0x20fa5a8c5af104e 0x1b74280873d0fea 0x10943c2894b1072) (w 0x20ca5a9c09f09b2 0x20a45a98b558192 0x1694413883704a2 0x20bc1fc85d50b52)) (q (w 0x4ec3d08b511086 0x27925a9c13d0efe 0x1d344e385cd0ece 0xb8459b83af13cb) (w 0x27925abc3e50e76 0x16cc41b49e5930e 0x2d6e2128b5716b3 0x209c5ad84f116b1)))) (q (q (q (w 0x20bc5a9884104ba 0x210c09d87a104fe 0x16d44134b5396a2 0x2d665a9883104ba) (w 0x20c45ac85a71081 0x2b0451b4b5396a6 0x84c16586a11286 0x211441f85d70542)) (q (w 0x20c25acc6150c3e 0x13c45ad8b5d8b6a 0x97441385b3106e 0x9fc5a98b591082) (w 0x4f43e387a10efe 0x20bc08c81370276 0x209a5a9cb511086 0x185c1ce4b5d96ba))) (q (q (w 0x102442284970932 0x4045708335065e 0x9402c883301de 0x36c45080c90176) (w 0x2d5c3d0840d015a 0x41c41784f116b6 0x36c01388a0804b 0x9b413f87a1015a)) (q (w 0x102606087c6804f 0x209c5ae8027004a 0xbf441c4025906e 0xacc12783c502fa) (w 0x18a44228a2314a2 0x25c3d080c10f8e 0x253c1d9840d084a 0x1d2c4c38b371282))))))))) (q (q (q (q (q (q (q (q (w 0x16ec1cf85cd0e9a 0xfc44ba883305c2 0x20dc278802507a6 0x20bc23d87eb107a) (w 0x24ac41385b3104e 0x2d4c5a8884304ba 0x9e22188a4804b 0x25d61c48a9b0fe9)) (q (w 0x20e42e282fd154d 0xb844ba883f158e 0x20c441b839f07ae 0x17542d384d90b4a) (w 0x1643bf812116b2 0x293a4bac3f9009e 0x20fc1708a9b8a42 0x2b1c38a8767106e))) (q (q (w 0x1b744e384d90b4a 0x2aac4a585d51072 0x1e844188425169a 0x36c04b80ab0166) (w 0x30441987c712ea 0x9ec41488a10192 0x21041fc8b4b04a2 0x2d44421882f004a)) (q (w 0x166c559402596a6 0x165c2f5494b8b2a 0x1c544e38765076a 0x17322f5c4ad0e2e) (w 0xaa42e6497587ca 0x180a154c9cb0e26 0x10402149cb968e 0x2a6e13d8a9a8087)))) (q (q (q (w 0x9ec2908b230bd9 0x12044bb83c2954f 0x2ace2278b5492ef 0x2d1e2e683cf0909) (w 0x2d362eb8a050edd 0x17325a7c5a7169d 0xe145a34b5389ee 0x113c2044b4789ee)) (q (w 0x2d5e02c80da96ab 0x48c3d0877f0156 0x228406087c7023e 0xb8451b48a18232) (w 0x120420c8b4896b3 0x9ec51a4b5b87c2 0x261c1f08b490832 0x4945ad86fd1286))) (q (q (w 0x10645ac8636946b 0x28d411e85a31086 0x20c41f08b5b0dfa 0x49412e8841169e) (w 0x2acc4178025106a 0x175211ec025106a 0x8f42044a358c26 0x113c4bb423d950a)) (q (w 0x1f1c1cf85bb0813 0x32406088a11066 0x210420c892b07c6 0x20d42d785a91086) (w 0x228611e8827004a 0x2a16109838b14a9 0x12f2450c8a11061 0x17ea559c53905f6))))) (q (q (q (q (w 0x2d2615084550a6e 0x228201fc03f01b5 0x8f611e88270b6a 0x210a450c0c11501) (w 0x1aac1764a818b5e 0x25142f642ed8c4e 0x25164c38a208d57 0x113c2e683cf08f9)) (q (w 0x2a943a84b4f8b76 0x25c60958970954b 0x2d661d9823f0961 0x1862668061099d) (w 0x2d664c3893d16b1 0x2d6e092844f0909 0x28c25aecb590dc9 0x20dc5afc75112de))) (q (q (w 0x2d8628085071072 0xfea5b1c9410785 0x24ac41380c90b6a 0x9411e884104ba) (w 0x28925b2c5a91257 0x2d545124b67824a 0x209c12888291142 0x20e42e282fd16ca)) (q (w 0x20c420c839f07a6 0x8f41f9883307ee 0x20bc5a888431256 0x20a2450c025106a) (w 0x113c3e382510182 0x24ac11e83f31066 0x28da5aac025106a 0x2d2a51bc9871462)))) (q (q (q (w 0x24d25a5c92b16aa 0x184c10d4b558b82 0x2d845aa88450a96 0xb143bf883f0f8e) (w 0xdd41c38385024a 0x1bf43b7847d0902 0x10644508b4b146e 0xfdc4198831073e)) (q (w 0x2d44421892b07e6 0x20d411e83d3105e 0x963f5883d004a 0x24da10dc1fd1575) (w 0x165c5b1423d8b8a 0x170424287490df6 0x1d2617e83c0858b 0x15b23bfc0490305))) (q (q (w 0x1202419c5350406 0x260c25e48a1942a 0x26362df898c9257 0x14dc4c689a10ad5) (w 0x28562e081dc9343 0x25564a089cf12a9 0xeda51bcab70765 0x12ba55dc3e105c2)) (q (w 0x25da5a5c4a109b6 0x2d4620884450746 0x2ad4580cb010b99 0x27ba5b0c89109d6) (w 0x168c4534b6580ba 0x9442d4884896d3 0x106456c4b6b90ca 0x106c095848096db)))))) (q (q (q (q (q (w 0x228a5b7c3d5089a 0x21964328b6b04b2 0x3ba5b5c15f048d 0x9fc06b407180e2) (w 0x1b5c4a086de96e3 0xf4c1f983af1112 0x2dce16782d305a2 0xa2e16a82cf0515)) (q (w 0x12025bac9e90959 0x16944484b77824a 0x2dee2eb88a496f3 0x15aa5bec04b07a1) (w 0x63a49fc4ad127e 0x9ec1ea8b6d0832 0x16a42d38849110a 0x168c4538b790a42))) (q (q (w 0x13b438a8ab4831f 0x152c5b6889f0dba 0x169411c88a71122 0x169c4424b798b46) (w 0x4f406d4b7f87aa 0x102e235840a9703 0x1d0a515c27d1455 0xe242b84b838bae)) (q (w 0x143444f4b858426 0x187c28685d4970f 0x2e2e13d85ec9713 0x25ec2fd4b8d8ece) (w 0x2e3e0fc83d092f7 0x17324ecc9d9075d 0x16cc4244b9189e2 0x2e4e2d288a304ba)))) (q (q (q (w 0x113c5cac0c10f99 0x5e40cf4b9790ca 0x1f325cdc1611733 0x113c29a860b056a) (w 0xefc25e88ab0886 0x1f364a089cf1422 0x284645582c1114d 0x1d2c4a08b97077d)) (q (w 0x16ec1ee84eb0b9a 0xb4c168818f1146 0x22020c7cb931122 0x1d2c2e68b9d89e2) (w 0xb445cb83bf1282 0x2e5e1ee85bb05a6 0x169c4428b6d16d1 0x8ec2d04b698dae))) (q (q (w 0xb443e68b6896db 0x171443282d505a6 0x28463098a108f9b 0x2dfc3e684df1101) (w 0x168c50885d48f9b 0x14042d3888505a2 0x2de44554a11912a 0x168c453841916e6)) (q (w 0x169c4428a111102 0x2dfc3e688950a02 0x63c44f8b971146 0x21920c7cb931122) (w 0x2c642e647cd8192 0x28460648888912b 0x20aa0c7c865031e 0x22441458ab5170e))))) (q (q (q (q (w 0xf5c190428b89b2 0x4ec06d804f1102 0xed2415c2cf05a2 0xb3c169809f084a) (w 0x1e9c055882a956b 0x31405d82cd156a 0xa2c38b8a2f138e 0x168c45383f909b2)) (q (w 0x2e4c432818f111a 0x16a442487cd1112 0x2e52145c5a7110a 0x2b043ae894f0c52) (w 0x227c455827b0bae 0xa2c2ea861f0c2a 0x1f3444485a91092 0x21941fc85a3114e))) (q (q (w 0x63c4468b931122 0x2e4c5ce88908517 0x228a3e6c28b1146 0x28a415c28b04ba) (w 0x162445383b3084a 0x16d42d78649110a 0x12c40e681550cce 0xb4c4c3893d095a)) (q (w 0xb5416780070006 0x20ac4248b931122 0x228c2dd8a108007 0x1c12003c8650516) (w 0x1c14588a30006 0x228c1ec8a108007 0x2212003c8650516 0x20ac42480070b6a)))) (q (q (q (w 0x223402a8002800f 0xe00387cd031e 0x180a003c2650be1 0xf5c46a418f88de) (w 0x23e20e6c8c111ce 0x75a145c8db0b8a 0x75e30b832b071e 0x5400880190df1)) (q (w 0xabc07642d3919e 0x153410c858281db 0x682157c5f1050e 0x289a2a6c1750432) (w 0x162620d8a21023e 0x1ac17e818b0641 0x13562a584d48317 0x192620c85d7128d))) (q (q (w 0x12f426081eb02dd 0x148458084ac8ccf 0x10642eb89788e0b 0x20ae2728ab28f9b) (w 0x223609681250ef5 0x224604d80a10c65 0x242a44fc4190c6d 0x12024a3c4e709ee)) (q (w 0x48c242497987ba 0x13fc4c74a11870e 0x2ad606488009567 0x132a580c72d0a89) (w 0x9fc50344cb873e 0x5e41274b19883e 0x2dce0e9819a96d3 0x13025bccb831045))))))) (q (q (q (q (q (q (w 0x51c0a185c505fa 0x2e1e2da87fc96ff 0x2ad25c9c25f0fd1 0x51c40b87050b76) (w 0x2ad640484d91036 0x173428185b91019 0x12c449e874d156a 0x5042d9880905c2)) (q (w 0x1fe41f284d9028e 0x2ad65c385a91036 0x51c0a082e10961 0x206c55a8b92970f) (w 0x16bc40f4ab58b52 0x2ec34e4ab5956a 0x110c5a2469d818a 0x1e74411842515a2))) (q (q (w 0x5cc26e8a5115c2 0xf64136880d049a 0x91c5cc819f103e 0x57402e85af0ffa) (w 0x20043e185b50162 0x50c06480c10d3a 0x202455a8811027e 0x2e4c2d4881b0b66)) (q (w 0x2b3209fc5a91036 0x1a762dd860b0886 0x1e761cc813d010d 0x1fc23e1c9990785) (w 0x4fe40d813f04b2 0x17d2408c9eb097d 0x4fa4ccc5d7089a 0x1d344ba413f8b52)))) (q (q (q (w 0x27ae17084f1166e 0x2ca255ac387090d 0xdbc1854acd82ea 0x148440b4ae1899e) (w 0x142c28688091552 0x9743f64aa989b2 0x2d1640d8b29827e 0x206a3f4c25b0fd1)) (q (w 0x2e4e3fe8b290b4e 0x208c5cac54b0471 0x1d0c03585d7101a 0x1fe451886d7139e) (w 0x5140a185a51012 0xf5420c839f028e 0x27445c34b979726 0x1fe4404880d00d6))) (q (q (w 0x13640a185070a02 0x20344e78b7e8287 0x2aa4282870f0ff2 0x1fb42ea87e909b2) (w 0x169440d4507827e 0x50c5cb47e99652 0x1fa44048221102e 0xf4c1fc88050ff2)) (q (w 0x206c5c981410a0e 0x184c5bc41439652 0x88451888170dae 0x51c0a081450832) (w 0x208c0da8816828b 0x51440286150c3e 0x2e4c1cf814107ae 0x1fb413d8b291036))))) (q (q (q (q (w 0x50e3fc8143027e 0x20220a2c2f71565 0x2ca440d81430b4a 0xd440f085308287) (w 0x7864df8a30828f 0x50c40f85a31689 0xd461b4849e8287 0x2e52215c33f0855)) (q (w 0x276c3fc45078a02 0x1ff4404881f04f6 0x5042d385a50b46 0x205c2c6813f0fda) (w 0x208c2dd881b0a0e 0x50c2e2880d0b82 0x94406487f08283 0x504400813f0fda))) (q (q (w 0x50616a84a2827f 0x1b120a1c2d50d85 0x137458742d585aa 0x14c6281854c8947) (w 0x2a8a2a6c5031599 0x13b43fa46c389b6 0x75e19b81d68d8b 0x132a110c3e10441)) (q (w 0x16ec4e644cb87ae 0x1fb62e289548fd3 0x70a382c4eb0e09 0xf9c5a341c38382) (w 0x1f0e2e087c28fe3 0xaba162c44d0589 0xf944f542af8a06 0x1fe612f80248feb)))) (q (q (q (w 0x2662361c5bf0d85 0x108457b47fd8b82 0x20162df88109003 0x202620784170651) (w 0xefa406cb6d0765 0x1b9417e84bd151a 0x51c08248118e3a 0x277c0a141478be2)) (q (w 0x73c0f682610cf2 0x2b2c2f28b550bea 0x250c2d0869b0eea 0x23449b86e5143a) (w 0x170c12488650462 0x2c920a1c13f073e 0x17945aa81cf04c2 0x28744a187751596))) (q (q (w 0x392118c13f0dca 0x14f434c840301ea 0xa9431587270a5a 0x2d542fa81cf04c2) (w 0x1dd43288acb0bca 0x28744fb82311286 0x21940a189370dca 0x2b741cf85c30492)) (q (w 0x4fc16e82e107ae 0x3d62e18b6281cb 0x1b5c2f480e50761 0xe7c1eb80f50eba) (w 0xebc5b186d681cb 0xe7c1eb85c301ca 0xb8453883ae81cb 0xbb207ac39f07ae)))))) (q (q (q (q (q (w 0x18443014143827e 0x1c540c584b08463 0x1b5c36e89cf14c2 0x12841eb839f1462) (w 0xecc4488808854b 0x672176c13f1462 0x148435544038a16 0x1714486462b870a)) (q (w 0xbf425e46798b76 0x5ba393c4a10d37 0x3043f248178066 0x67a40fc87d1037) (w 0x121a411c05702ee 0x119a1e7c5cd079e 0xf12233c6870dee 0xeba37bc5c505fa))) (q (q (w 0x250c4c384211482 0x189c32380a292ab 0x2c45ab4647827e 0x115422788e89333) (w 0x1f5422687e6937f 0x113c3f849bf937e 0x23fc27888bc8fe3 0x1554268488f911e)) (q (w 0x16ec2de886c939b 0x27ae2aa860a93a3 0x274443d85c911c9 0x1bae29086ea93a3) (w 0x1e6a506ca0d1581 0x1de2094c77b0252 0x47e094811f0246 0x48e26b851d1499)))) (q (q (q (w 0x5400880190e89 0xd4424c41298f26 0x7940f5857086a3 0x1e4e13e85e883cb) (w 0x4fc22b845d1359 0x293630886ae9483 0x29c6242833f0901 0x275a501c13f1405)) (q (w 0x4fc03149d7827e 0x277e09f89de80c7 0x189a1a2c13f0689 0x4fc0044627827e) (w 0x18ce09f86328013 0x18c2316c13f0c59 0x4fc4ea4631827e 0x1e609f807893ab))) (q (q (w 0x190a33fc13f0cfd 0x4fc0d54643827e 0x2a8e09f8b1e8357 0xbaa4d6c13f1359) (w 0x4fc44842eb827e 0x22462028478827f 0x29d22c9c59314c9 0xfb44724a658a1a)) (q (w 0x169c4924a7587ee 0x16943564aa98b5a 0x168c46a8acb8766 0x13042848b40959b) (w 0xb84188831b1202 0x247c3cb83b300be 0x15145548acd11a6 0x1b4c3968209071a))))) (q (q (q (q (w 0x15941ac8687135a 0x165428a848514e2 0x1b4e0f482030006 0x14f433f88090905) (w 0x7a428a820b0aca 0x26941ea8af09553 0x24d4492887b159b 0x23e257bc4550542)) (q (w 0x243a587c5050a16 0x239a58fc5a300c2 0x23541ea8b258192 0x2ca62d185a710fa) (w 0x2bda5a0c5ad11a1 0x1a8416586d31652 0x1a344e789c71322 0x24ec092868b0d22))) (q (q (w 0x177c4e989350bf6 0x1a2e15084550bf2 0x1a364d682df0959 0x14f42b18b0f116e) (w 0x16544e985151692 0x17ec0f485f90bbe 0x141426c84550542 0x1a4649a8b288ac7)) (q (w 0x1e42369c2a108aa 0x17c3c14b4580be 0x84c5a48b4502f2 0x2d1612d802504a2) (w 0x2c7a5a3c3f31189 0x115449a85fb0a6a 0x259c3a888c496af 0x2a5e4048a9696c7)))) (q (q (q (w 0x2d8e1fb83f316c5 0x169c46a861911a1 0x250454b8b630baa 0x15044ef8a710df6) (w 0x68c0ce8b4516ae 0x274c49a893b024a 0x96c012800304ba 0x14540f4867f0406)) (q (w 0x11542fc85df0bf6 0x15044854a978542 0x3244714b458a7a 0x21e445e890b0ea2) (w 0x1bec49e89410ac6 0x2d144d68a710dfa 0x1b4c54b850d0a0a 0x145449d81e90382))) (q (q (w 0xc2ef89d30bf6 0x943458243029a 0x49412e825104b6 0xa8422a85f90b26) (w 0x1b4e4ce8b1e8ac7 0x169c54bc5a311a9 0xa8422a893516af 0x168c1e98aca96c7)) (q (w 0x2b2e16586a1130e 0xed25bcc5a31241 0x19fc4d6880905ce 0x18642d2890302a2) (w 0x2c7c2a0854316f2 0x14d449d8acb0baa 0x274c49a85fb0a2a 0x261c2fc80030bbe)))))))) (q (q (q (q (q (q (q (w 0x14d436982cb0d42 0x22da369c9350bf6 0x277a565c99d070a 0x2b2c48588ff02a2) (w 0x1a944c8899314e2 0x267445b49938596 0x142c4c983e1117a 0x2d8c369850d0a0a)) (q (w 0x177c4e985fb0ac6 0x9434582430006 0x49412e825104b6 0xa8422a85f90b26) (w 0x15cc1a389ac8ac7 0x24041c281510906 0x14f448684ff117e 0x136428a899d0a7e))) (q (q (w 0x1a944c886a30e7a 0xd1c24146a38596 0x26b416f837f095a 0x24042a0854302a2) (w 0x140c284890d117e 0x24f44c886a3123e 0x145416586a10d4a 0x2bdc50846a389b2)) (q (w 0xed44d246d388aa 0x261c49e84ad068e 0x277c16f86d30dfa 0x142448688bf1202) (w 0x24ec48f82150a06 0x2494001859513a6 0x190c34084d9126a 0x177c2fd81e90a2a)))) (q (q (q (w 0xd1e15084550bf2 0x243402f81790335 0xd1c1098b490f2e 0x17ec35182030382) (w 0xc2ef859513a6 0x943458243029a 0x9742b1887b04b6 0x11542c985f904a2)) (q (w 0x1df21a3c2a1024a 0x80c0d183b580ba 0xf844d246a390f6 0x1b4e22a88bf1422) (w 0x68a4c9c3b51731 0x247c3cb805f0446 0x264c48685370da6 0x1a8c16586a51322))) (q (q (w 0x158c492887b068e 0x943458243029a 0x49412e825104b6 0x115449a85fb0b26) (w 0x1a2437a43478542 0x3a408545638856 0x1b64215809b0b27 0xca433d86530de6)) (q (w 0x12042428a7106b2 0x1a7c32c85150857 0x2bc2345c6a51322 0x249443d8acd0786) (w 0x24ec4fb825d04a2 0x1a7e1508455126a 0x9741288af70855 0xc34f865d0dfe))))) (q (q (q (q (w 0x24d42fd8515024a 0x11542fc85df13a6 0x92215c3470542 0x19c40b7465d84b6) (w 0x43404680370c62 0x169448140378216 0x18b43268592811b 0x1a44215464d8006)) (q (w 0x19c6150845504a2 0x1434348c5a711a1 0xbb418084c08d3f 0x7ec4e789c7006e) (w 0xb8438c870f0e2e 0x2d1447f88bd068a 0x1434282850b1216 0x7a428a845509b2))) (q (q (w 0xd6440443458142 0x196437d8481090a 0xc28a813f0c9a 0x1936050809b013e) (w 0x121438381fb0219 0x1a8e22a836506b2 0xdfc16e83490df9 0x20240e381c514e2)) (q (w 0x193c32981ab0d12 0x12cc532808c8357 0x12141d68b0506ea 0x196449e86fb0902) (w 0x6ac074810b0cb6 0x80c28a85350d46 0xc04d809f03d2 0x26b20d5c4550bf6)))) (q (q (q (w 0x121453886d10412 0x130401c810c838b 0xebc01b82e709fa 0x1b2c34488090a8a) (w 0x3a432786530d92 0x7ec4c389cf0216 0x71438386fd0df6 0xe60f48515024a)) (q (w 0x193401c8541163d 0x26c04f85cb0b2a 0x17e42ef80030142 0x17ec29a812513a6) (w 0xa8422a89351276 0x24ec1a28b790356 0x177c0018595126a 0x4942fd89d30bf2))) (q (q (w 0x164a01cc2a108aa 0x1c1c4ea81fb0ca2 0x26c01c8aa90416 0x274c28a8125013e) (w 0x7a400185f90bbe 0xe622a82a10bf6 0x3a62e58a75168d 0x1a2c165803916ad)) (q (w 0xc128825b0cba 0x274c49a85fb024a 0xa8422a85f90bbe 0x8fc338842b068e) (w 0x32443d4039868e 0x141403041ab91ca 0x71406488dc838b 0x16fc2e085fb0a6a)))))) (q (q (q (q (q (w 0xd1615084550072 0x14d41a281c510e5 0xe42e185bf0bf6 0x71632e82a108aa) (w 0xd160bc84ff099d 0x16dc2e081c50355 0x232a01cc0390b86 0x17c0cd41ab8b4e)) (q (w 0x279a1a3c169038b 0x168c43e43498b4e 0x169c43584190857 0x21aa259c4550902) (w 0xc4c25844fd8b4e 0x12ca189c4a10d86 0x9443ba89910692 0xc4a1a4c1250072))) (q (q (w 0x1dc40b1876f127a 0xc4c2d388c88627 0x1a440a683e109b2 0xd1c371431387c2) (w 0x14dc2d388c90f12 0x16fc189869f0426 0x1dc40b183e10356 0x141428684d90406)) (q (w 0x2ba425641ab8a16 0xc4e224841905c2 0x23fc48584a10d3e 0x12145388377070a) (w 0x24f422a81ab0902 0xb2c3ba89910ede 0x141428684d90006 0x1ddc353865d0a16)))) (q (q (q (w 0x6ae09282a10072 0x120c12180e305d5 0x148c2ef822d0cee 0x12bc25886430ace) (w 0x66c0b7814d0cd6 0x17c37181690076 0x1b0c102820b0a6e 0x22f445685bf0942)) (q (w 0x6ac45c88b7116a 0x1dbc49e863f08aa 0x1dd44c8877102c6 0x96c12882cb0406) (w 0x142c282850d09b2 0xe43bb86a70cba 0x90a01dc1250542 0x35c59441ab845a))) (q (q (w 0x2ec38442eb8902 0x6840bb83478b46 0x128440244b38406 0x15942b488b7116a) (w 0x12841894565870a 0x243c481837709be 0x15942d188d51182 0x5a40bc84b302c2)) (q (w 0xc49e81a30342 0x1dbc4a1825105d6 0x26442428a710b4e 0xd2401d84550eea) (w 0x1a9c16582030cba 0x49415080390eee 0x23041c387988627 0xc4c02f85a30967))))) (q (q (q (q (w 0x11543ba8991090a 0xc4e09280390cba 0x6840438373008d 0x1e242c2805f0272) (w 0x147c2b3838711a2 0x10642f387ad115e 0xdd418985d71336 0x94432e82eb090a)) (q (w 0x1dd44c882cb0406 0x41c22a876f1286 0x1ddc353803b0b4e 0xee09282a10072) (w 0xf6c189c0c91189 0xec5948419115e 0x11541a482eb0b4e 0x1dd44c8876f1286))) (q (q (w 0xee092803904a2 0x21ec45f83db15e1 0xecc09f832885d7 0x175c2c585e68693) (w 0x15962f989250c42 0x13022b3c5ab02cd 0x137c25084b10622 0x1dc40b1876f127a)) (q (w 0x56c0b085668ad3 0x16fc2b285691202 0x5340b48179121a 0x247c02f81a30342) (w 0x22fc50883850f2e 0x8d4175848506ea 0x1dbc4a1845508f6 0xb2c10187751322)))) (q (q (q (w 0xec128887b0cba 0xe43bb86a704ba 0x247a2b2c1250542 0x159e28488bf070a) (w 0x1a0401b81ab0c85 0x12c40e382e5042a 0x12842b48aff095e 0x247c281890d0b7e)) (q (w 0x7ec22a8385070e 0x1dbc49e87770c7e 0x136448a877102c6 0xde45f85671202) (w 0x14bc2ed80e30ced 0x18b425686a90c86 0xc0418886810d06 0x5a457f84c1042a))) (q (q (w 0x24340cd85bf0942 0x247c3cb850300be 0x22fc1c2838706fe 0x53411b81c102a6) (w 0x24f42b38901006e 0x80c3b881630ede 0x121201bc4d9122a 0xec2b2803705d6)) (q (w 0x94412d865d0006 0x1a9c4c882cb04ba 0xa8401c87770eea 0x15c201bc12508aa) (w 0x2d6438e4039870a 0x1714250872705c2 0x38e5b2877c8077 0xc7a0d5c6330651))))))) (q (q (q (q (q (q (w 0x2cc211bc37705f2 0xa40ce42e58256 0x52c52240298342 0xc0655084ac85d7) (w 0x14f42fa83570ad5 0x1d4c39e874b129e 0x112c22286c686af 0x7a60f485448a5f)) (q (w 0x23122a2c9c50c15 0x15963fb88b107ca 0x135a2b3c41916ed 0x12dc47e456982f2) (w 0x5fc02584d68b0b 0x1acc183417f8a3a 0x1134072458b8d8e 0x24406d40e58bae))) (q (q (w 0x2ec062833c8b27 0x109429085ea8beb 0x175c4a445eb8502 0x164c063833c8c9b) (w 0x194e29389ac8ca3 0x194606d80b30ca1 0x36a32cc77f049d 0xbf418f46718166)) (q (w 0x1a062d6891a8cef 0x21da341c0550049 0x94442d468b84b2 0x21dc34fc5a90d23) (w 0x187c1cc85808d47 0x146c28e806111de 0x1a962da88ce8b03 0xb842c246a9873e)))) (q (q (q (w 0x1f7a2c2c51b05b6 0x110c227860b056a 0x1fe448b46b38a3a 0x89c11285810d93) (w 0x1b22112c1b70362 0x6c411382250a02 0x96448b4225836e 0x1b2e12e885a8b03)) (q (w 0x245a368c51d1299 0x21da34fc2590d3e 0xc2a369c69f0192 0x5e426b86d302fe) (w 0xcdc28e869f10ee 0x14742b4417f844a 0x15a634f8876844b 0x22ea340c27b0d01))) (q (q (w 0x97442d86a90dee 0x17343a5894111c2 0x5fc48485b909ba 0x1b4e06082ba8d3f) (w 0x23f236cc24f10ed 0x840aa46f38b66 0x216c34f86f28eff 0x73c257469f84ba)) (q (w 0x32434541c98392 0x1a9234fc69f0fef 0x1b2c34f88bb07ca 0x63e28e818e8d3f) (w 0x1a9612e85af10b5 0x216a402c3f912fd 0x3043ef48ad8b52 0x21dc3598a25024a))))) (q (q (q (q (w 0xbf42d4885b04a2 0x22ec20c85c5073e 0x169c1f988cf11c2 0x2014477817f1212) (w 0x1a7c48b85a31236 0x2a9c17088ba9293 0x233c26d84a10832 0x169c489885b11fa)) (q (w 0x253630985a90b4a 0x23bc0bf89090baa 0x264e2d1891b100a 0x245c4c983d31291) (w 0x168c48d49498d3e 0x266e12888769327 0x6ec0db86d3049d 0x1740ae819e8da7))) (q (q (w 0x245c36986a2933b 0x1b4e4a486a38d3e 0x1b624a4c5a9122d 0x2e3a36cc2910536) (w 0x9f44d649a596fa 0x30406484789423 0x2a92522c33b066e 0x10644c94a6585fa)) (q (w 0x16a412d885a9327 0x29d6522860294e3 0x95c43b4aa18a3a 0x21da550c47b1542) (w 0x11ec28e825914ea 0x49408b87de94eb 0x45e28e86030c0a 0x2a961f085a7119d)))) (q (q (q (w 0x15cc554c5211235 0x1214380873d0b46 0x110c1c28117154a 0x23f445d86031226) (w 0x29d448b850b0a1a 0x80c28e8aa1107a 0x23f208bc6d309b2 0x29d6285860d1552)) (q (w 0x1a9648b86a50c49 0x1b4c08b857f08f6 0x216c05b83b89543 0xb2c256868105b6) (w 0x1a9c49e87b9119e 0x1ce4206841f0832 0x15cc52a84a10e82 0x174c53a88fd1236))) (q (q (w 0xe14550850b0c1a 0x5fc48482031176 0x15fc113891309b2 0x6dc0d886d3022e) (w 0xb2c13f87b8816f 0x1d0432886a70272 0xf842b988e1119e 0x22ec48d838507b6)) (q (w 0x1364101860d14ea 0x89c0cc82291226 0xf4c0db81b10afe 0x15fc23d80b70d4a) (w 0xcf205bc6d3022e 0x19462c980bf16ca 0x40407f85ef0c49 0x19c05581110ba6)))))) (q (q (q (w 0x2e405f833d0e3e 0x1f7c3dc86510736 0xcc408c81250256 0x1602088c47b066e) (w 0x30432888770ba6 0x8a409c82270332 0x6dc36981170afe 0x291430543318362)) (q (w 0x1f7c14c88770b03 0xa4423d851d0662 0x89c0cc8111016e 0x15fc0d881b70452) (w 0x294a198c6d3022e 0x182c48d8443083e 0xe14550860d14ea 0x1364101851d1176))) (w 0x44405b82911226 0x6dc11482270332 0x1b4c08b857f0362 0x5bc3310f72))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,9445872506202152755387),(4,1769950938648330244),(8,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,1376296),(19,1720497661725851703),(20,1044931881915957381),(27,572010483016966175),(28,111225344864159682557190192),(29,18278994567687549742903860484079427637),(30,15680047735518695325703),(31,118757994430599),(33,127558852092039),(35,113260906135695),(42,1843241),(48,1121527164670107745),(49,3166850113202627131669033295454382120826470417),(52,139654620700759),(53,13208332683068834390054),(56,4462669916623847844076646281920645),(60,389300641935232441916208542080817074249745),(63,11806425148020893155345),(66,140754200363233),(70,138555176222820),(73,837758051981418645),(90,846776247090651269),(91,1148547109475369057),(107,1711437685778513980),(113,74961370633798502638133368),(114,314474552489432276285918879799),(116,136903760986196),(117,8892267485169968095374),(118,1148521271623147677),(119,544759509646406076895413289100),(122,257522056942897136030431387656),(126,12618104422856248696905),(138,136901277941812),(143,711654512695975969),(145,77077544288009656045191330),(148,981897982155816976),(159,15089819494550180372486),(160,222108194734179),(161,247610980104290664207699984388),(162,1040457420286271559),(163,5192923328738667914020240177209492),(167,314474553079800153585719427120),(170,10773132750418941878276),(177,3449191),(178,125355601207437),(179,1026919682631049348),(183,10846928735012546469894),(184,10847144907794660253702),(191,15772475569),(192,12148039800),(193,1035923583082487942),(194,1035927981531652230),(196,102763306749625409194074141),(197,487338849888236706186831970438570788069413),(199,1153061708111814871),(213,262470492037476332790507159556),(218,314474553079768617940953825316),(225,114861087508177387602190381),(226,792726454291169425),(228,13134550210374361653293),(230,1135024768069632089),(234,136905304703076),(235,77078319244940828349309135),(236,6383316631413488566420),(237,9445881515601102094542),(238,35666780080896968118411284),(239,846786653983331405525146026057),(240,107900356057288093106585673),(242,13577312602188096593959),(243,14093884496544902029359),(244,13503521126143398363185),(251,1035945576267300947),(252,126457663250566),(253,3547423),(263,100617393963038),(269,16040517807),(272,37783101282034714451451940),(274,1058472919314129065),(280,1148557009174143198),(281,14905230450026009223186),(283,812120101421584155593287475268),(284,1148554810150944999),(286,12618036868861905264725),(290,14020088505352013185053),(305,130870721258093759498174490),(307,1135011022027194523),(314,1711436584052023325),(323,9335106447525364908189),(325,1035953272983052388),(326,35893476405906341103971200473785401361),(337,12654903335411828588624),(338,2109625644956638050465994297081897),(339,14093884498192558907423),(340,127243907112951499488690244),(343,42540427911505465998566319173846450333),(352,4686035998007800537158),(354,38386973837479377283317791),(355,940945655644529074519124279397),(358,80273342496835),(361,981901280825409620),(362,224307217989731),(363,108314177585284),(364,896305396087570564),(370,12987070831177568550941),(373,8634116660276118233255),(374,31058091870267404045425355146334599523536998932486),(375,11953940565911115702276),(377,125358554316997),(378,125358017388676),(384,2190757759251544668348219971371016),(387,12027736546106405347334),(389,117661570228358),(390,126458200121478),(391,1144046262788145326),(393,116560514170964),(404,15053020595190753755202),(406,923326993851793540),(409,932334193106534532),(412,986377388634980484),(414,129202415255684),(417,13134550210374026240036),(418,1071983720276615337),(419,1121496921522864252),(420,3791270978429380427069598030200042401133142022),(423,948300457841202021045948170271),(424,9445746396616225054880),(427,933445177517486532621052477519),(433,59490092511740755843565005894603890720),(438,1827015),(440,131953610063925),(464,12544200351321898524740),(474,1116993324244344952),(480,1540282755513507910),(483,1148536666665377990),(485,100617394241588),(487,299617156656100325165124681760),(513,9187509969790390550692),(516,292183169117072673797705039903),(517,1148541614803345562),(533,136901412487222),(547,314472436869243447634991497248),(548,106389051204313617334009887),(553,106389051190798420002734111),(563,2555846082366163931527589801771038),(583,4686035992510107738141),(593,13208413752811003355174),(601,1134986279256858705),(611,309519165702405850142901403680),(612,2535568626033715987675235796721724),(613,3800484190580992712740),(618,9408924972660920205478),(631,16644489257),(638,136901412159542),(643,140204444623079),(648,453140460726367831985939431476),(662,13429734148748914294828),(663,119687567288493311217205314),(664,1085494515534733448),(665,5192920853161189796119410466226348),(674,77077802704576066511798434),(675,13503584177088541343790),(676,13503584176538181550126),(678,1085494517078286505),(679,107599010100150317097787465),(684,77077913385045456571408520),(685,1144046262788087982),(689,20605184100368234344513846969725632540),(690,117661972242521),(691,106390084249006641569767455),(692,1925302),(704,9408911463510835708087),(706,8671014639922697543749),(707,38388006850629059836379167),(708,240188780625134525140777033757),(709,2150187984958800258232302042628102),(713,118757994422408),(720,15385134061506068627506),(757,20771479603946580317128939724305834004),(762,15772082308),(765,1720444884026638398),(766,1589840494832894014),(787,1751936540138848260),(788,1720444885033213983),(789,2535581005434293326934769056317472),(790,1787965337157812228),(791,14093884498192760496183),(792,1823994134176776196),(793,1842008532686258180),(794,13134568226422340083780),(795,126035128795223068785541180),(796,93394131665628081068408852),(797,309519165702405864438230491172),(798,1135007172124975158),(799,3547445),(800,136904231534688),(801,1769972931565568044),(803,19949194611137382822494212),(804,314474552895283167754157989920),(805,3350805),(806,115457101809206640602046526),(809,20771479616327491572077834781940203566),(810,15790975944126590918748),(811,3547421),(812,1035932380182200488),(814,1376309),(815,11990861078954968186946),(816,3219749),(817,3252517),(818,3285285),(819,59488916131983744046680402108340305926),(820,3350821),(822,3252519),(823,3285287),(824,972894628238917765),(825,3350823),(826,14757656497436332810258),(827,812120101642945084477869203524),(828,136354877857879),(829,14352044320389790793794),(830,1860038329056813126),(831,1842030525603495980),(833,1843368),(835,14499618272979467206722),(836,14794766178158820032578),(837,15772074105),(838,32519615815150316170870776291770212797987491790892),(839,2150183033198643116711202311913476),(840,15772057655),(841,125350030385157),(843,3547447),(844,14942340130748496445506),(845,886400735498763035597200875593),(846,631421358132118751379500752978),(847,15772033145),(849,139653748760742),(851,3547457),(852,129204763680851),(853,309517654397557393561750044704),(854,1135032458745126981),(855,1153061707239055519),(857,9408897924116127670359),(858,3285319),(860,2810185),(862,14093884498192089202719),(863,12138489073641265446982),(864,139646836129846),(865,13208440776058035019846),(866,13577366650332836864017),(867,14610298737421724516418),(868,16644923560),(869,15772057721),(870,3318097),(871,80273342496875),(872,1058473471284535465),(873,129208186970278),(874,756685010740740136),(876,129203757375551),(877,37783433260371048564957213),(879,12618144956902162473030),(881,108203214782563847118823462),(883,1950092727538810912),(885,2535600817613446962724096786694161),(887,1026900988382969956),(888,80273342496840),(889,15772065892),(891,12618036865563303231561),(892,954843394345042004),(897,2576175540341064627155385100779568),(898,309521584181328974942577557572),(900,1134987379439861884),(901,1143994578694602878),(902,1080944183911415920),(904,127006345191599),(905,3449189),(906,3481957),(909,38388006967746293205008422),(912,3481959),(913,99515734925349),(914,963850593599782998),(915,886400735498763035597402202185),(916,819735405523927094),(919,1035908187637710950),(920,1008886589873487968),(922,1589822351414583366),(925,37783396443447944108728380),(926,3481969),(927,810728206269186100),(929,15237560108916392214578),(930,657604719426961424),(931,108203214782563847118676038),(932,12618036868861905264713),(935,1116958684258951253),(936,103366958043230825345597513),(940,544992186069606473),(941,14020340713530094747677),(943,1724912746170286112),(944,138548934582325),(949,19608161693956502602547372067530203165),(950,1117012568181407864),(958,136351723847800),(959,10773132750418941878293),(962,37782732284096247601995805),(967,15237542078024470118470),(969,1711436586065559597),(970,12282282047),(974,8892344050210917433480),(980,9408893443614701092999),(993,115465033918161135642280023),(994,711649014467035166),(998,2576175540340953888138649257287712),(999,14093884496544566927422),(1012,4464580490782332067860),(1014,124825649627337670391423046),(1016,299617156988141715742110515231),(1018,448172077617814162800445661257),(1019,15772344441),(1020,1376377),(1021,12215287929),(1022,14093884498193632993367),(1024,126035128849273411341033549),(1026,140204444549345),(1028,123314344747336099095494722),(1030,567647482688692371098211988829132670017573),(1032,566272399024613354727307357104507089207369),(1034,1035926876180766772),(1035,10846928735012546469897),(1037,138550747037726),(1039,138546787041310),(1041,1044935730206638215),(1045,108203214796074095909396553),(1046,77380661380311127124476073),(1049,13577880095875534782568),(1061,9445881505702544326814),(1074,1491011),(1075,122407650373614628820762655),(1089,8855473082259450224692),(1091,1144039658134085701),(1093,139650191056927),(1094,86871083065377),(1095,131956697145449),(1096,8265145769249180598430),(1097,1026920778719633462),(1098,1616858794599186520),(1099,1026937271394050132),(1101,98966516506685),(1102,1026919679208005684),(1103,126035128817741066922393660),(1104,2576168112700238546999185020272672),(1106,1720444884831944759),(1108,100617394618420),(1110,16712032308),(1173,103669742959008987713650758),(1174,116556353511513),(1175,38388007003775639376035900),(1176,1008923978503233625),(1177,99517413433477),(1178,14093884498194169839678),(1179,12618104422856315822165),(1180,940937193163728710173769506884),(1181,1720444882952806462),(1182,3416421),(1183,279807698323500494243930701892),(1184,3383639),(1185,3416445),(1186,126034095759538893072277533),(1187,1080990362527146057),(1188,15772065912),(1189,309517654471344368206515503124),(1190,77682892871243024567165025),(1191,3383679),(1192,3137917),(1193,4686035995259021262879),(1194,126035128930331057606770765),(1195,102763306745121808962527252),(1196,12617964806319058239543),(1197,3121521),(1198,314474553079800153585719410768),(1199,136901278269492),(1200,98964368982068),(1201,12147720312),(1202,108203214782563847118823494),(1203,119305065365576),(1204,136903761068104),(1205,119305065463880),(1206,1724945185656078424),(1207,2810197),(1208,3579060210201847570461),(1209,12950091770787864870978),(1210,13872496543862660702281),(1211,292183169190877665041144496160),(1212,106389936675054052161806368),(1213,314470019017617729175188652064),(1214,12654862798066708676628),(1215,1148554809748234456),(1216,309521885785468468857410125844),(1217,2941271),(1218,13134550210373355077668),(1219,3416405),(1220,2892117),(1221,103668968123693699798007840),(1222,14093884496544566927454),(1223,1044962120432017577),(1224,3514721),(1225,1121525506341838933),(1226,3449173),(1227,1866192158128120523177374324523020),(1228,972877036052947077),(1229,15772074037),(1230,1044934630695026821),(1231,309521885453440587979123294228),(1232,314473646385435442613838397520),(1233,16711122996),(1234,1035949974583173326),(1235,16979525716),(1236,16979230772),(1237,15200554017583478210592),(1238,262470492037476332793191841836),(1239,16979525684),(1240,16710697012),(1241,846776247359185044),(1242,15348127969073642995744),(1243,272378244514519284621985234982),(1244,1148550411634270377),(1245,1116972980930379896),(1246,102763306749625409193877524),(1247,1144031963700273247),(1248,2109620692289638961272484285153300),(1249,12581116358017210253344),(1250,9408893424920318804130),(1251,3514709),(1252,88521222914078),(1253,9445881511752274337926),(1254,9408884439712303276198),(1255,3383655),(1256,136353804632183),(1257,14093884494344469831742),(1258,1819512527466643500),(1259,2150128559605231334346751075393563),(1260,299617156656077804967763263556),(1261,309521886228262385869476298788),(1262,9408924972111030050985),(1263,314470321470415540720478142508),(1264,1135023662652203097),(1265,954862083559333940),(1266,103065538353158300222816316),(1267,954863183070961718),(1268,3137893),(1269,1148544913472209071),(1270,116560447045685),(1271,972865490979455109),(1272,116559507521589),(1273,66497856833787026402869393),(1274,2271904730338006202848682145497134),(1275,3449175),(1276,4686035993059998187551),(1277,115759001083088888255889478),(1278,3449161),(1279,1121500771960406068),(1280,2109610787560398836092710112460808),(1281,47522051017481406482645614444041871364),(1282,1878069772278267964),(1283,309521885637935054162676383776),(1284,309521885637926044763861516320),(1285,6493974569610130817105),(1286,7708197100478707265419444872511524),(1287,9445818464107210014801),(1288,2535563670948496279326199804018734),(1289,2793801),(1290,38386863175029883761500180),(1291,14315051745353585434628),(1292,8458074323888559693652228924153924),(1293,3121495),(1294,3514711),(1295,1711437685778645084),(1296,102762273731957281459183645),(1297,564567155771003225575670390932),(1298,2393564522011669832017055712854048),(1299,12581116359116990382112),(1300,8855464076159572877366),(1301,1711436586065731629),(1302,14020088513050473570349),(1303,3514697),(1304,102762421323925919114084425),(1305,3121493),(1306,1148554810352271576),(1307,2190757759251544668354817846444052),(1308,1080989263283986504),(1309,1026919676791791668),(1310,819710663223451702),(1311,1026920776303419446),(1312,2576128491667288936085707345477676),(1313,6641476438213530296372),(1315,14094388937636923261046),(1316,309521885305853122939820679188),(1317,309521886043754414385807376404),(1318,9408979012007553851551),(1319,940942028867007175288410374204),(1320,8633927506343123763357),(1323,140202632265839),(1324,8458230324885248585012813404741700),(1325,812122821652252239999162458182),(1326,1157565308677881968),(1327,2924873),(1328,3481929),(1329,66497856775238581375606917),(1330,59489889687644719326856261173129060390),(1331,102762273731957281459380292),(1332,1711436586065690677),(1333,12654903335411560087584),(1334,29319919509905216216023072),(1335,42374031010737102727923642424743968927),(1336,16712032297),(1337,279803768798005847342948335648),(1339,16711483516),(1340,963832449174519889),(1341,117659019165749),(1342,3121509),(1343,126035128867289459990429732),(1344,99517077618728),(1345,140754603065439),(1346,279807093712985204193801535505),(1347,1013428677844263110),(1348,139650191573045),(1349,138550679928885),(1350,140754602025055),(1351,16711122999),(1352,1013430327178879174),(1353,53199193175658590463164552),(1354,2576175540340474259280834415018016),(1355,136903425753172),(1356,314474552157359355011298205716),(1357,940942028867029693286547226677),(1358,14020088513050473963612),(1359,62870636594536924620849285),(1361,519972560421519405021911862392804667146284),(1362,1121525506341806153),(1363,309519165813126866775161995317),(1365,3800443658184346378260),(1366,14093884498192089145375),(1367,13171484235866900856880),(1368,12581242475300793319484),(1369,1040457421293019305),(1370,106389051208817216156074001),(1371,12581165904211053658180),(1372,703177750965524787600768081940),(1373,102762421346446116274118676),(1374,1035932380182225064),(1375,14020097521898996146236),(1376,14020088513050473963580),(1377,9372081014208897974367),(1378,2535603290470878943056945564057636),(1379,1121528813870391512),(1380,940910600596194861120471334972),(1383,1711436584052031547),(1384,544992735825420373),(1385,14130737436900499054677),(1386,38388007003775639510253630),(1387,103366240018453),(1388,1531274456747122755),(1389,1080981565830127687),(1390,38388006855147505353941023),(1391,309521886228293921513503588400),(1392,8560329699376254730374),(1393,38388006850642805409636383),(1394,314474553079800153584981114928),(1395,8670793943202407448661),(1397,76776087528769011858604117),(1398,1603340298196131876),(1399,1720444884831887391),(1400,136351723749462),(1401,126035018231860464250929202),(1402,14020088501504192159789),(1404,14020088513048594579485),(1405,140754602672239),(1406,208915598639163),(1407,108203214755541699464142895),(1408,14462751817976295047214),(1409,13134568226422474448964),(1411,1720444884563615838),(1412,107598235323386772811522116),(1413,12147720276),(1414,77078319276465475716628670),(1415,1121524411662123108),(1416,13134824933800324931652),(1417,1603340298196131908),(1418,14093884494345342009403),(1419,1153061708514443471),(1420,37783433305411993647448093),(1421,2271899778577775274351287710793772),(1422,981902380337037398),(1424,77380661348778229930229922),(1425,14056905430107817787460),(1426,138550747037782),(1427,1153061708514517214),(1429,314474552489441286234153910304),(1430,14093884496544365264951),(1431,1080987069898653895),(1433,140753260757118),(1434,9297978721614351212598),(1435,8458212976799737115084156371116100),(1436,1711436585126035547),(1437,13023815695588878073876),(1438,14093884498194169970782),(1439,14462814868921438027822),(1440,139104327958612),(1441,104465886994601),(1445,13134590746619634556964),(1446,1724948484660625468),(1447,299612925157454736733852270623),(1448,37783285731457754704044064),(1449,13872496543863264706633),(1450,14093884498192559169598),(1452,8458022326779910829354518493823029),(1453,12986944725439730024479),(1454,6957124016109687217982421898657845),(1455,17115859209289541455071325853751853129),(1456,76170738896019683243917379),(1458,972870438983278725),(1459,2393564522011669832017055712854047),(1460,127006345191593),(1461,1031427680908943508),(1462,1032478869355378394698168442901),(1463,12987079838376353505309),(1464,1711437685778513949),(1465,6973648475517619568776),(1466,14130692406402655993924),(1467,12986944728738600517663),(1469,1720444885033271351),(1470,122060287959175),(1472,1013428673347461256),(1473,124826276911220015699214386),(1474,13577312605488242302993),(1476,1121528813467664553),(1477,1711436585126035509),(1478,1927609367239819317),(1480,13872496543862459400265),(1484,8560329682331811217544),(1485,70126220964835477270102149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44612e85b310b5 0x18542bf89170a1e 0x2dc47786d302fe 0x110c56888ce822f) (w 0x97442d86030b6a 0x238436984d90a3a 0x2dc4778117031e 0xb845ae83be8333)) (q (w 0xe7c42d84a105fa 0x16a447e88bb07ae 0x1a0c2d3850b119e 0x110c47085c509b2) (w 0x63c0cc89170c06 0x147405b88ef022e 0x2de369817f1212 0xa6c3ef80cf10ed))) (q (q (w 0x2b9c46740cf8542 0x2dc35141178b6a 0x1240648184816f 0x2dc0bf81b70093) (w 0x1040ca81828333 0x25044e78a648083 0x6562dc85cc8307 0x2382088c11111f9)) (q (w 0x137408842278fee 0x22ea198c9090223 0x15fe1f888e105fa 0x25222e9c53b1359) (w 0xf5424045ef8d3e 0x17bc348460d8832 0x1a7c2e889168ca3 0x2aac21287b88d03)))) (q (q (q (w 0x168c45d80ab1236 0x36c2c98097067a 0x10448488e10d02 0x233c0bb81b702fe) (w 0x2dc32888770b4e 0x12408c869f122e 0x10605b81b702fe 0x161c48e897f0b01)) (q (w 0x9ec060824d0fbe 0x80c28e85a31236 0x17bc42d80b7032e 0x1a7c48b865110ee) (w 0x17440cc88e10082 0x2472020c69f122e 0x250436f87511506 0xbf42c283af0dae))) (q (q (w 0x238445d8993073e 0xfdc1f988ef119e 0x1042ea83d307f2 0x245c0bf89090a3a) (w 0x2dc0c881970d3e 0x13a415240418cba 0x245c02088ac8093 0x175c2f340418d3e)) (q (w 0x264c1cf84c8816f 0xfcc47788e11176 0x233c13d852107f2 0x169c48d885b11fa) (w 0x244c2d185a90b4a 0x146c28e80410b06 0x23f2020c5d507a6 0x2534020417f8b4a))))) (q (q (q (q (w 0x18448485a31236 0x30443b41978a3a 0x9ec01b87df04a2 0x65c48e85a910b6) (w 0x266a0cbc5a31236 0x5a436c41998da2 0x24242df871b0c9a 0x2b043ae894f0332)) (q (w 0x9ec30a891d0bae 0x187c48985a910b6 0x168c48d819711de 0x16a442d865d0082) (w 0x10444ef404182fe 0x65e226847c82ff 0x11f20ccc38507b6 0x110c1c28aa51326))) (q (q (w 0x1c5c4c8833703b6 0x169c46782e1095a 0x143448985211176 0x12842d1891b09b2) (w 0x142c47e85051212 0xf5c40841b78082 0x63c47085c5073e 0x12b449e81b711de)) (q (w 0x13642d388cf05c2 0x141448484a11176 0x23f42d1891b0a42 0x10428689130a16) (w 0x15b415f87ce831f 0x250c39b87731582 0x148438e89cf0e42 0x2dd20dbc5d70a6e)))) (q (q (q (w 0x33c467864d05c2 0x6dc39388e10b4e 0x63c48e85bf0a6e 0x13642d1891b0a42) (w 0x128428689131176 0x1414484850b11fa 0x297c18f40cf8082 0x173c067418f895a)) (q (w 0x1065388041107a 0x28c2067c1870cb9 0xafe2f282a59466 0xcf62df89fb1319) (w 0x1dc42cd81630d35 0x14dc2df898d067a 0xb841d944e985fa 0x160620c87f48a37))) (q (q (w 0xe8617084130741 0x17922c1c2110ae5 0xc2a2c2c5d907fe 0x175c4c645cf8096) (w 0x128417087048ba3 0x2ccc15a84788bdf 0xcec19b851d0c0a 0x1acc48e4337923a)) (q (w 0x105c243433b889a 0x896112890888f3 0x275228ec5210ad5 0x255214fc29f052a) (w 0x45c48b4651873e 0x15fc11241178082 0x4ec147422585ee 0x1740ae80db048e)))))) (q (q (q (q (q (w 0x15fe3c7874a851f 0x16ec1e982250b9a 0x8963548041122e 0x17d42d780b1051d) (w 0x1a0c12c8877044a 0x10448b81bb0362 0x10448b86cb11de 0x6c60208917044e)) (q (w 0x10448b84f10de5 0x22ea0ddc1b11176 0x6c4020891709f6 0x1040888916844b) (w 0x95443b41118362 0x20f408889090da2 0x245c0d884d9044a 0x4460dd885b0082))) (q (q (w 0x245c36581171239 0x10448b868b0082 0x6c602086c8822f 0x1d2c4a087511175) (w 0x18944dc85cd1212 0xf742dd86a90b5e 0xcdc19d8041122e 0x11ec08b85f30776)) (q (w 0x245c36581b10222 0x2382088c5690082 0x245c34581110192 0xb844c241118082) (w 0x13643688330822f 0x6c402089170222 0x10602089170d16 0x181a088c4751499)))) (q (q (q (w 0x2c241d741b18c22 0x19d43a141bb85ce 0x10a2112c5190352 0x892113c6890dea) (w 0xe8418342258a2e 0x18cc12ac6b70652 0xcc62ed85e6851f 0x218a19bc2130ae5)) (q (w 0x1f2443088530222 0x18c4119433b908e 0x175c32883288743 0x1f5a214c45708ba) (w 0x3043e845698182 0x288a318c8690beb 0x15a443746758512 0xb8c17c81aa8ad3))) (q (q (w 0x1a0606087e085c7 0x27420a84230355 0xd541af856a882b 0x18cc14782d486ab) (w 0x177c13085f885ab 0xbf434c814084c3 0x104c363414185f2 0xbfc171435f8842)) (q (w 0x26c1cf83c505ba 0x4dc3cd42e388b2 0x1a2e0a5824e8bbf 0x1cc2348c35d0789) (w 0xbfc1e2469f818a 0x1a96000868f0d47 0x240a354c0c50e11 0x1ade43086b38b66))))) (q (q (q (q (w 0x6f220ac0990829 0x10429941bd8082 0xa1e02082868a67 0x2712364c04114a1) (w 0x1042ac46cb8082 0x4602080108ab3 0x6200ac0410029 0x1043d440198082)) (q (w 0x1b4e0208a6e8da3 0xaba36cc0411641 0x1042a242af8082 0x10602082ea8a8b) (w 0x1a7a175c1870ff1 0x2e0c233469f8176 0x23c1ae858b0282 0x25040018647078a))) (q (q (w 0x191e05c87088283 0x8c00186f70d1d 0x1bd6008873e8de7 0x1e94382c0c10f35) (w 0x1e4c32889ac8e37 0x1c7e4a18afd07b2 0x17b23a0c5b30f65 0x1512391ca7f0e46)) (q (w 0x91c14486c90436 0x23dc43787b1015a 0x18b210dc80710a6 0xf1404e8099060a) (w 0x20044a083b10d8e 0xe7c3a6874b130e 0x1c8a04ec3d90b76 0x14842e6874d1286)))) (q (q (q (w 0x1e3e4c38a308e47 0xf123d4c96f0ded 0x5437a47b985ee 0x16cc3ec47df8032) (w 0x16cc40547f7889e 0x8c42ba81469003 0x51e24d85f10b56 0x28fa069c0d30931)) (q (w 0x18c22bac5b304b2 0x92406087f71462 0x261c1d7844f0aea 0xe7c2dd85cd0e9a) (w 0x19c01847f787b2 0x20f612e820e900f 0x1fde3fb844f0ff6 0x1d344c38575075d))) (q (q (w 0xf641cf85bb0b9a 0x216e2d988708aeb 0x216a43bc25d10c5 0x96443e485b947a) (w 0x9bc13b89d4915b 0x15d62ba87fa9177 0xe7c1ec8a311165 0x1b62467c74d130e)) (q (w 0x314378800f1266 0x8d405187ab0116 0x27459388b691c3 0x233c45e861711c2) (w 0x110c1ae83290c96 0xebc0118ad90fee 0x1d344c3839f1462 0x1fa404b87230b9a))))))) (q (q (q (q (q (q (w 0xf142ba85bb07b2 0x17341cf874b1282 0x28c446185bb07b2 0x17343a68987073e) (w 0x1b2a04ec5bb07b2 0x5e4377824f1266 0x1d0437988f9018a 0x1a94316808b0132)) (q (w 0x3043ec845f0d8e 0x16cc04e8801120a 0x2b643a589410ff2 0x1d344c383af0046) (w 0xf641cf85bb0b9a 0x22d204cc5750fd2 0x26417382dd0b66 0x17343a68987075e))) (q (q (w 0x2661ec839f0b76 0x30431887f50fb1 0x92404c84590b66 0x28ea04cc5bb0aea) (w 0x215a04ec25d094a 0xe7c37983c5028a 0x51642a83d90b76 0x11640a282dd1099)) (q (w 0x26404e820f08be 0x25041cf8987075e 0xf642e6874d0e96 0x15d43fc87e90b76) (w 0x1ab44ec409984ba 0xf642dd839f094a 0x27604c86b30132 0x3043f282e31181)))) (q (q (q (w 0x261c4a083b1075e 0x1734430874d0e96 0x15d404c88a7013a 0x2661ec85bb073e) (w 0x26204ec4a10961 0xadc4f542e38b5e 0x27242ef87b08aeb 0x1a9617187fa8bbf)) (q (w 0x36a359c44f1079 0xb740a246f380be 0x116451d884d094a 0xbac413833b08be) (w 0x1a9435982490bc2 0x25043f4809905c6 0x1d344c383af0e96 0xf641cf85bb0b9a))) (q (q (w 0x16bc456409984ba 0x207a0a2c0990832 0x10640a282490b5e 0x15fa0a2c099089e) (w 0x108423385cd06ba 0x16ec1cf85af103e 0x219404c83ff07b2 0x16bc43e42e3828a)) (q (w 0xb8e12c82e287ff 0x5142bfc25910dd 0x21c45148b108d4b 0x48a359cb6b048e) (w 0x1acc14282890082 0x2b443487f30622 0x28fc359412385ee 0x147443846b396d6))))) (q (q (q (q (w 0x78c4e6854909fe 0xa1414486c90082 0x1fcc43c81230d66 0x10643982f7015a) (w 0x182408182690571 0x185c2a6854b0d92 0x1bdc17b88730082 0x21a43f9839f078a)) (q (w 0x24f41758829015a 0x1cf43a589410e9a 0xf6409d85cd0ea6 0x12d2020c7a50b76) (w 0x96402041238a42 0x109421088670e66 0x110c206810708be 0x26443282e30d4a))) (q (q (w 0x1a7a020c25907fe 0x16bc47a428582ba 0x20d4142821b084a 0x51404c844305d6) (w 0x19d20a2c0410492 0x5f441c421b8b66 0x20dc51186c90bde 0x93c30b85b3107e)) (q (w 0x20bc10d86cb0db2 0x1fac3d080ad0276 0x5f617583d90b76 0xacc36586c91365) (w 0x1bc417e872e8437 0x5e41e286c9016a 0x86c12780bb02e6 0x26e43864285815a)))) (q (q (q (w 0x293c37b8521101e 0x1bc412382e104da 0x5c00781491002 0x24f44a18941050a) (w 0x3142e6874d0e96 0xf642dd839f015a 0x1745b982468293 0x1b2c00d828582ae)) (q (w 0xae63cf824f0176 0x5a40bc806b0f69 0x3143d987ab0572 0x31400d42b98b66) (w 0x273c15c80a70162 0x5f40a485cd0e96 0x110c1ec85bb084a 0x5140208099081a))) (q (q (w 0x5261758a80828b 0x1a7429a88950945 0x243c0b485bb049a 0xa14384417d82f2) (w 0x208412780bb0d96 0xe7c35b80c502fa 0x2c4354417d87b2 0x5242d7817d014e)) (q (w 0x51a020c041028a 0x83a0a2c611050e 0x9644238147889e 0x9f40aa41498082) (w 0x21542908a4f096a 0x7417b88151566 0x5f641388a9078a 0xc9440a804f0ab1)))))) (q (q (q (q (q (w 0x185c24d8375063e 0x209c426817d10ba 0xbdc559881482fb 0xe7c0be8a3b078a) (w 0xbac413840d0886 0x1d344a1893d0276 0x1d54517874b1282 0x211c21287a30b9a)) (q (w 0x16ec1ec885304b2 0x2641af86630292 0x1f220bec0411092 0x211c060817d08be) (w 0x4220bec04104b2 0x1d620a80f700ea 0x1d407bca3b0765 0x1d5c3a681fb130e))) (q (q (w 0x46442483d9073e 0x4f43c0813b0f46 0x117c1ec85bb0b9a 0x51203ac8610b56) (w 0x184430382b301a6 0xc7c17f841481a7 0x1d544c38a2f0766 0x17341ec839f0e9a)) (q (w 0x213451d80d30f46 0x16ac03a849b06ea 0x184422f86070522 0x214c0be88610676) (w 0x1fbc12c88470292 0xf642dd80411092 0x10604c840d0886 0x10203ac2931359)))) (q (q (q (w 0xaac0de404184ba 0x7cc36441098562 0x1740ae80b50336 0x20940bc824f0d82) (w 0x1284333414590fe 0x51448882fd0293 0x16cc46189050d46 0x273c348835f0cda)) (q (w 0x218c2e6874b1282 0x21141ec85bb073e 0x10943e088ab05d6 0x1b0204cc0410132) (w 0x97404c414596ca 0x16bc43b409984b2 0x2b4402080991252 0x50c33581488083))) (q (q (w 0xdbc30140098012 0x50e0a684ae8133 0x13320a4caff0595 0x28c43ec417d89fe) (w 0x1aa443e427d8fa2 0x4ec09e8778850b 0x30405d87c4850f 0xac610c819a8557)) (q (w 0x24cc36481091685 0x23c11942b9816a 0x2bf450f84a70e86 0x175c01183ad0d1e) (w 0x14fc2fb40238d32 0x287c170829f0a5a 0xeb401187930e3e 0x253c4a185bb073e))))) (q (q (q (q (w 0xf6432886990e56 0x2bcc18340238bae 0xc1a119c005011e 0x28c0008021013a) (w 0x24f42d988b50466 0x179c2988a288043 0x50413686c9094a 0x1ca400e805d016a)) (q (w 0x1e9443980bf0172 0x1cba0a0c7f30f96 0x1ed43ed880f0572 0x93c52384d68467) (w 0x8ce045823302f2 0x8cc051801d0555 0x1bdc17f8141018a 0x250c1e282f70042))) (q (q (w 0x1ac42eb894f1282 0x115c001845d0d0e 0xebc212844d08c2 0x261c3a5839f0046) (w 0x194422e84570ff2 0xc214864b0bae 0x16ec02085cd0e9a 0x3043ec402187b2)) (q (w 0xb8442d85b30047 0xe7c01083b30c62 0xf642e6874d130e 0x8602084610b76) (w 0x17cc1ff85af15d5 0x2b4412c80210082 0x1f2406088468043 0x8402084610147)))) (q (q (q (w 0x2acc2ad83448043 0x9640108ad08083 0x14fc2b6402184ba 0x284316835e8283) (w 0x8ce1d983af0136 0x22c25682e90741 0x2d42d986cf11f6 0x10942f387b704da)) (q (w 0x145c0d485190a26 0x241a045c8591132 0xbdc18288fb1566 0x12b20d4c3c515da) (w 0x241c55988fb05c2 0x145428985bb0d36 0xbac010883b0a2e 0x5bc25f83068557))) (q (q (w 0x24620b7c66f0d6a 0x1fa42d780c50116 0xaac0b78225011e 0x25044e783c505ee) (w 0x1d2c49e89430b42 0x16ec1cf85cd0e9a 0x69c193851907b2 0xbac41d85170a2a)) (q (w 0x22e010885910ea 0x89433281550351 0x14000893d1282 0x1734045874d0e96) (w 0x6941ec85bb073e 0x8443a82eb1076 0x1ee4155400184b2 0x8ac43a8941127a)))))))) (q (q (q (q (q (q (q (w 0xe7c28c874d0b42 0x1d2c4e780010a2e 0x16ec01083d90b9a 0x34a000c0211172) (w 0x2ac2010c43d0276 0x22e0c484250502 0x23e3f185a90f91 0x6043f741558182)) (q (w 0x33406589ba82df 0x2654518884c8303 0x35c201876310aa 0x3fc206826d03a6) (w 0x44c0ec806f0202 0x32c39f824f0212 0x260c03540cb819a 0x215442680cd8dee))) (q (q (w 0x5e442b81138b4a 0x5bc1cf80cb02d2 0x4ce000885f0266 0x14140d2cae109a5) (w 0x42308154834f 0x7664b189608353 0x26ec0de809504d5 0x1b2412380b502ae)) (q (w 0x86c127817302ee 0x8ae2d48225924e 0x2d94454426b8002 0x1bda155c13b07f2) (w 0x20542e289651306 0x12c26942e390ae 0xeec1718505034e 0x180c42a824d0a6a)))) (q (q (q (w 0x21341cf85a50c0e 0xb8e000885f0c2a 0x40b7826b10c6 0x217c1cf811284d7) (w 0x5a40bc88570002 0x218c3e482b5049e 0x9ac1158853089e 0x44e221800102de)) (q (w 0x93c0cd81d30d95 0x1c744a1875a8457 0x185c29a84bf123e 0x2434303860b0942) (w 0x5a40bc824d0cf2 0x1740ae82470456 0x9fc2d989010efa 0x249c3de85af124a))) (q (q (w 0xba62d480970002 0x23cc060844f0fc5 0x110c00082e90b52 0xb8c0a3885285d3) (w 0x6a408982e910c6 0x404b816f0886 0x6a61cf89f8828f 0x602174c39f12ed)) (q (w 0x249215cc7e30572 0x3043f185af13f2 0xd1a175c001073e 0x16a41754307818a) (w 0x27e4099808e85d7 0xbac04b8001073e 0x4175885f1346 0xcee40a82c0864f))))) (q (q (q (q (w 0xbdc19d8505131d 0xc9c42989a30582 0xc9e00082eb10be 0x1e8c4b0848f02a9) (w 0x55600082eb064e 0x5e448680cd117d 0x574123822b02d2 0x16cc480877d00ba)) (q (w 0x41cf85a9124e 0xaac42f42eb812e 0x141c42e42ab8002 0x171454e832790ae) (w 0x1bf44bb89430b1a 0x3043e48567024a 0x10642d28855073e 0x442f88631346))) (q (q (w 0xaae155833b90a6 0xf0442b82f7131d 0xbac1554347847a 0x40b7814702aa) (w 0x1324290885c8557 0x21542ea884d0a1a 0x18541fc889b084a 0x1e8c42f89610b4a)) (q (w 0xbac43182ab0676 0x5bc1cf814702aa 0x27e415c41478002 0x20741cf85af124a) (w 0x106c59d41558002 0x29220b7c39f16de 0x265a155c5d704fe 0x19621182e700ca)))) (q (q (q (w 0xe7c3de82ab12c5 0x5560a381550002 0x55440e80ad0449 0x110c52b42258002) (w 0x24344e781dd0dc6 0x5e412686d70cf2 0x8ac21289bd02d2 0x1742d7815d124a)) (q (w 0x440e839f0efa 0xae600085b31202 0x91a175c15d0ef9 0x417587bd0572) (w 0xae4058877c8573 0x55449382250002 0x5562d481470002 0x2852065c10f0195))) (q (q (w 0x4cc429844d0832 0x1cfa087c9f90f92 0x1f22099c1770156 0x268c4ff89f90196) (w 0x217c3f78249073e 0x3da065c00102aa 0xe7c11e86e5130e 0x159c42940f78b4a)) (q (w 0x18044a0826b0df6 0x215c28284cf068e 0x27fc15a87c901ee 0x442f82491346) (w 0x51c065811310c6 0xe7c08740cb82aa 0x43e000885f1346 0x215c087811301ed)))))) (q (q (q (q (q (w 0x217c0a380cb02f2 0x268a065c00102aa 0x55442f839f0a22 0xb8c429410f8002) (w 0xb62089c443089e 0x14144c7804b0156 0x1f2408980f710ae 0x1fbc12489ff056a)) (q (w 0x218c048800110be 0x32c0aa8147021e 0x55406580910266 0x3de1a786288197) (w 0x43e1cf82ab1345 0x184c42b88111099 0x1654290885d0a0e 0x1d9c2f485ed0b1a))) (q (q (w 0x10944de8987138e 0x16944d188551136 0x1e8c0878863073e 0x51c065800110be) (w 0x445f40cb82aa 0xf5c42683d70b52 0x256c56040cb8196 0x8643cb891f0d8a)) (q (w 0x334486410f842e 0x66c089c16902ea 0x17413686c9021e 0x2fc4dd815d016a) (w 0x35a099c81d0172 0x9fc2128147854a 0x55409987bc82ab 0x1f8c2eb839f117e)))) (q (q (q (w 0x4ce000887b15ba 0x5de05c80bf1375 0x143a099c0cb0265 0x5a44ce819b0432) (w 0x1b242ba890d019a 0x5dc0ae80b500ba 0x2d645f84a5103a 0x4493839f08ea)) (q (w 0x8f60278320844b 0x5a4374819b14c2 0x132c06686f7029a 0x14cc281890d05fa) (w 0xe7c30b85510432 0x9ae17084a50002 0x66c362805f0f2d 0x276c3b2814d0e7a))) (q (q (w 0x952087cac1021e 0x1bdc0b8835d0ce6 0x92c1e289370d46 0x1c5c34b8941138e) (w 0x165425687190e1e 0x956170839f0b32 0x108412a8113021d 0x9ac48f85210992)) (q (w 0x9b4364828903c6 0x440e8187073e 0xdb4268410f8bc2 0x140c2998b270322) (w 0x243425286170a96 0x445f814d0996 0x15b41348a568227 0x6460f18205037a))))) (q (q (q (q (w 0x64412a8549058d 0xd7422188670e66 0x1d9408183c5126e 0x103421089410e72) (w 0x18ec387893d0e2a 0x44c48f85210246 0x91c0a681570996 0x2b409d8299021e)) (q (w 0x61c1cf82250fc6 0x274440e887b10ca 0xb8449385e10776 0x6f2081c001117e) (w 0x32c08140ed81da 0x2d43f141038266 0xe7c49b8443089e 0x2cdc37283bb13a2))) (q (q (w 0x106400088bf05c2 0x43e0968ab4816b 0x2d600080b511e5 0x44e227812512ed) (w 0x249c06581030169 0x119a05ac0010266 0x24dc2f4835d0bb2 0x14a43728767078a)) (q (w 0x28c42648b37138e 0x445f839f05c2 0x41c13f847b084a 0x80c416890c8207) (w 0x247c16586f70c2e 0x147c29086a10dca 0xe7c17084c9166e 0xa6408e88bf0002)))) (q (q (q (w 0x249c13f81030fc6 0x219400087bd084a 0x32c1dd89d110f6 0x40e00080b50266) (w 0x1b4c14b81491219 0x110c2228375135a 0x8dc172848704ea 0x1aec37e871d0ece)) (q (w 0x14ac294891f0d42 0x18ac59b89c70a3e 0xe7c1708a310992 0x4ac2128001103a) (w 0x40c47988bf04fe 0x274409989270f7a 0x21ec05a88650776 0x1f8a083c0010196))) (q (q (w 0xe7c09581070812 0x109406583bb13a2 0x40c47980b50f7a 0xe144e140b58002) (w 0x44b141039462 0x4ce5698aee820f 0x5261cf87a91461 0x41a0c8c2130dcd)) (q (w 0x16cc48040b5816a 0x131a05ac0b50002 0x1d3c05a41078426 0x2e439440b58002) (w 0x95615285e8844b 0x392134c61f0ba9 0x15c38440e58832 0x2e43ec426b80ba))))))) (q (q (q (q (q (q (w 0xa5e3ec80bf0dde 0xa9605686c9048d 0x1bda15cc057034d 0x262451842c7873e) (w 0xbae0b4819e85c7 0x1c9c18f8535141d 0x1494329433b85fa 0x2d62d480b4868f)) (q (w 0xe2406d813d0f01 0x28dc0c7804f012e 0x215c40a84a10602 0x28ec42a884d073e) (w 0x63e000885f07f2 0xc0605f80b90e7d 0x1e8c2ef83f916ca 0x218c57181550f92))) (q (q (w 0x63c28285d50c2a 0xfe45c4885d0a42 0x442f839f10a6 0x215a0aac855109a) (w 0x442f8505058e 0x14d401c885c831f 0x7c40c280610a0e 0xe60cf81a30406)) (q (w 0x217c2658221064d 0x1ac42b41858002 0x67c01c816902f6 0x17c52180f48073) (w 0x53401c404f809e 0x218c000885f030a 0x63c39e89cf01ca 0x28c436b89410dba)))) (q (q (q (w 0x13c0658847073e 0x211c0aa80b50832 0x2d442a884d0196 0x69c00581668073) (w 0x534175404f83a2 0x32e1cf84cb019a 0x13e0cf804f0341 0x169405a803910c1)) (q (w 0xe600080b510be 0x1952066cab7075d 0xebc06689c70b2a 0x168c01c41558a42) (w 0xe600080b510be 0x21320b3c12d0f01 0xe605a803907ae 0x33205ac3f91711))) (q (q (w 0xb84250833b0a3e 0x1b7453086d7139e 0x1db20c2c39f1462 0x32a0c7c46b08e6) (w 0xbf448186ad047a 0x230437b86e914c2 0xb8406640cb873e 0x10bc21c87de819b)) (q (w 0x1b944c3880c83a3 0xf5c1cf86f70996 0x12c20f8c4a105c2 0x24f42d083b30476) (w 0x7c401c423b930e 0xb1e128887a847b 0xd3e3f182eb8182 0x22fc1eb839f13f2))))) (q (q (q (q (w 0xe40008617124e 0xbfc04d82d486bb 0xf141d984ad06aa 0x25044ca87130e7a) (w 0x54c3ae87630eca 0xb844ed8ac103e2 0xe7c29084c90842 0xd5417f828e85ab)) (q (w 0x271c39c86f7078a 0x1c3c38b893d1282 0x28dc256809b0142 0x132421082d50b2a) (w 0xa3e290839f05c2 0x4ec5b2877d058d 0x2e3216ac47b12d6 0xe860c48425138e))) (q (q (w 0x9ec451828f05a9 0xe429083a10f7a 0xb521ffc001073e 0x1d8c38984ad05c2) (w 0x42c6858f1582 0x1ef41ff852104f6 0x148401c839f0742 0x275216ac001123e)) (q (w 0x219c00484c102da 0x1d3c16a4009877a 0x20cc267416d8002 0xea41d58aa685ab) (w 0x24041ae816c8753 0x1f821aec001124a 0xdc41cf80c113f2 0x30413e43ab9246)))) (q (q (q (w 0x2bbc461427d90d2 0x276c09183ad04fa 0x1d744a7839f047e 0x2b043b18713132a) (w 0x39a13ec25104f6 0x162c1168263000a 0x81416185371482 0xdd42b9856b0416)) (q (w 0x110c34484970c9e 0xe7c1e2893706aa 0x9ec23d86290bbe 0xe7c01c83a10006) (w 0x103420982e11186 0x9f44c08a4b0766 0x1da41cf852107f2 0x26543ae894f1282))) (q (q (w 0x2b043b2873d0ec6 0x502002c03904f6 0x141d540e7840a 0x9440a240058072) (w 0x14841d087c10276 0xfe400285d71246 0x1854002c039073e 0xb540ce41418c3e)) (q (w 0x1c4c39e84af029a 0x14140bc87630eca 0x244443f85211582 0x17042e285c91246) (w 0x18540a0858d0b1e 0x50601c827b0c3e 0x1efc09d8b65060d 0x13a0a2c3f9013e)))))) (q (q (q (q (q (w 0x2b0c099422d8572 0x17041dd80c10fca 0x4ce128887d1252 0x1b9449b80c11585) (w 0xe7c1dd82e116b2 0x21f446089290b82 0xe4099859504a2 0x944183887c8267)) (q (w 0x98e09d83f916ca 0x1b0a13ec0bf0c8d 0x50409942b985fa 0x1bba099c35d0c2a) (w 0x2d9401f81418176 0x27c3d983f90276 0x2d9414b42c3812e 0x1ecc1fc89f90276))) (q (q (w 0x2414161839f0556 0xaae01c8615052f 0xaac16ac25110e1 0xd7409989030072) (w 0x253c31485f48267 0x175c45e8ac10eba 0x187c30a88c307ae 0x21a2155c27b07ae)) (q (w 0xaac1eb830784a2 0xaae1dd83a7039a 0xeae06285930ddd 0x4cc1eb82ab1169) (w 0x1f8a099c03906ba 0xe7c4fc82ab8182 0x26da1aec001124a 0xde42b082330066)))) (q (q (q (w 0x17a41d6831f0642 0x261c17e827b14d2 0x1ba453086e51286 0x412119c39f0dee) (w 0x15140cd806f03a6 0x1a6c260853502d2 0x1d21ffc2fd0b2a 0x2e1416585390a76)) (q (w 0x19c3cb81210426 0xecc018c2db0062 0x28b42f482330826 0x124424683ff0ca2) (w 0x1ef409d80ab01c6 0x250c390873d0312 0x1b9437486a7130e 0x1bdc02e81610dda))) (q (q (w 0x2074451839f0efa 0x1f8c48f803904f6 0x243433c86170182 0x22fc27f80758002) (w 0x1745cd43ff8002 0x445f877d00ea 0x154c185407587fe 0xd7403a892687ff)) (q (w 0xb1c00089250266 0x69a03ac0390002 0x1694099440382f2 0x2fc112407580ea) (w 0x1d42d2874e844b 0x19e203ac0010266 0x1f8c02e81130ab2 0xe7c16380c10efa))))) (q (q (q (q (w 0x2432099c41907aa 0x10260b4817900d6 0x18821c6c12d0719 0x249431288f30266) (w 0x4ce03a80390002 0x105647b89f90fad 0x44c092858d140d 0x35c50d89368847)) (q (w 0x108c3f385c10853 0xeec20a8419137e 0x9444374415873e 0x21c40a3887e88bb) (w 0x106413d839f04a2 0x10642268428828f 0x119e13d8a890853 0x119c2e085c910fd))) (q (q (w 0x184c20a80c108ba 0x22ca20ac03904f6 0xe4001827b051e 0x2e64389814288cf) (w 0x2b0447687630a0a 0x119c2c6858f0b8a 0x1cc4478805d0a42 0x119e01c827b11d6)) (q (w 0x1f643f0828f0fa1 0xe413d839f0226 0x22da246c4190006 0x113c21144918a0a) (w 0x14840a18b988847 0x1d8c38982550922 0x1f6c02e87d90bd2 0x171421187e10f8a)))) (q (q (q (w 0x1064246858d0b1e 0x30406280bb08ce 0x105401c827b073e 0xdc61b880388287) (w 0xc1b8828f060d 0xe416a803904f6 0x21c412a886886e3 0x10641b8858d0b92)) (q (w 0xe7c20a814308ba 0xe413d813300ea 0xdc62278b768287 0x2d9a20ac0c10fb5) (w 0x1aec52d4467889e 0x125e22e8038891b 0x10a2251c12d1509 0x7bc4d6442984f6))) (q (q (w 0xb1408685fb06b2 0x9dc1378417081e 0x49415081fb0eea 0x1bb450e80370226) (w 0xe7c06089370fca 0x1d421acc44d114e 0x12c16c44a796ba 0x5be04f816e896b)) (q (w 0x24a225fc39f16bd 0x1d447a803906b2 0xe1446043598286 0x24dc4a086fb090a) (w 0x3043f2844f024a 0xbf435f8a5a898f 0x2972265c39f070a 0x1d447a8359098e))))))))) (q (q (q (q (q (q (q (q (w 0x50c54581330286 0x1ae449b43598072 0x18b4404852f046e 0x105c04d80a1027e) (w 0x143e1288038898f 0x1b2c127451190fa 0xa145cc81590a2f 0x14140bc80bb04d6)) (q (w 0x1724494890f10fa 0x4cc1ac85c10b8a 0x13020a1c1431042 0x1c842ca83210066) (w 0x1a8c374823314c2 0xc7a019c2fd073e 0x117c1bc83bf0d72 0xeb401986330652))) (q (q (w 0xbf41cf84210826 0x50a019c0a10136 0x1f2a099c1330b4a 0xf5c459414384a2) (w 0x1d4099826b87aa 0x4ce27f8b9880eb 0x26b2142c521146d 0x552190c4210826)) (q (w 0xa8c3a8415585c2 0x165449542a3870a 0xeb64fc87e286b3 0x401c835d058d) (w 0x14662f184ac86bb 0x128417081f10292 0xe7c37b86e5127a 0x93457d84c283e3)))) (q (q (q (w 0x14240b0819f02d2 0x1ba439081f11202 0x19e448682fd0dee 0x130e000839f0ab2) (w 0x1cf41d98a2b0061 0x104c35389871286 0x1bb437286e90842 0xe7c11986f71556)) (q (w 0x1b6c3de827b1146 0x1bc07740318002 0x180c365846b0912 0x14d434d406f8c0a) (w 0xc42ca806f0cf2 0x4ec0558b650e42 0x1e1437b87bd0dd2 0x24040b08133121a))) (q (q (w 0xe7c261891f02da 0x1f8c05d881d0072 0x43be805d0182 0x23cc4928075117e) (w 0xb1c000835d124e 0xd3a018c0010072 0xe413d839f0846 0x1be00089250832)) (q (w 0x4ce06b89510c5d 0x106413d839f0845 0xc6037803082db 0xc2037c395093d) (w 0x2d4018c0010e9e 0xe400282968467 0xfe428285d4800b 0x142e085c51222))))) (q (q (q (q (w 0x1d401885a50466 0x1740f8872e800b 0x55214bc0db0176 0x1eec3da839f0066) (w 0x11ec14b813b0bbe 0xce01c809f012e 0x4ec5b280bb0de1 0x141406280330f56)) (q (w 0x27c16183f90baa 0xc401c85a50006 0x1284408403380ea 0x1c543b38a9b1216) (w 0xecc36e8987138e 0x1bba14bc39f05c2 0x15c0a042c3818a 0x1ecc09d8b650756))) (q (q (w 0x169414b8b0f0f0a 0x5061fc85d50a0a 0xa5e05d80c50de1 0xd7609d834f96ca) (w 0x50451c83a10f56 0xcc2d2839f07f2 0xce03a80310072 0x4ec5b280bb0e5d)) (q (w 0x175428280c50f6a 0xa120a0c09f07f2 0x1244587890b05c2 0x17140a080850a0a) (w 0xe41cf80330b1e 0x8cc00280750062 0xa3c0f8890a800b 0xe416a830704f6)))) (q (q (q (w 0x17142e488728067 0x17542828033010b 0xc403a83f90b4a 0x1611980050006) (w 0x273c40886c31251 0x5141d986d7130e 0xbf42e286ad073e 0x141448784a11182)) (q (w 0xfe42ea850b1206 0xe400289211516 0x16119803100ea 0x5e42018043009d) (w 0x23b2019c5a50a0a 0xe42eb8429047a 0x244420c81848087 0x2442021c04311ee))) (q (q (w 0x10e02185c10b8a 0x106444f86fd06e1 0x8ea027c8ed0fb6 0x1284408893d0a32) (w 0x30402785c5030a 0xeec17080330086 0xe413d8235073e 0x10e01880750a1a)) (q (w 0x13e06081130fa1 0xeec01988b70b8a 0x25ac20c8235073e 0x175401c80010086) (w 0x10e03a80310a1a 0xa2c3ec82fd08cd 0x22d401980c111f2 0xeec02188eb0832)))))) (q (q (q (q (q (w 0x169401c8235073e 0x10640aa40438062 0xe20a0c8ed1216 0xe7c0a085c503e2) (w 0x22cc0b685f48283 0x8d41dd80330282 0x50602180310072 0x23e4151844f0045)) (q (w 0x23fc20c88b50066 0xeec021814111d6 0x169401c8235073e 0xcea021c0050062) (w 0x94443c88730a1a 0x227c28f86bb0e3a 0xe7c17081550992 0xe413d803100ea))) (q (q (w 0x125c1838419010a 0x141c43c40858072 0xe7c0aa814704a2 0xc1c20c84a50072) (w 0xc40428039092e 0x5062d28870810b 0x21401c803104a2 0x32a021c043000a)) (q (w 0x8d4019890f0a1a 0xc42d283bb0072 0x132c49040858086 0x240c48785c5010a) (w 0x8d41dd85a50066 0x230400288f50072 0x10c28880430062 0x21cc283887e800b)))) (q (q (q (w 0x22d428585d48087 0xc0c0d5408592d6 0x241e480cb860a 0x72c07080df01ba) (w 0x1c4c07d80f9095e 0x1d8c32b8941139e 0xb9c34987690eba 0x109408e85eb0bda)) (q (w 0x3043e8835d0f56 0xc0c3839f0492 0xea42858a3904f6 0x12442e288bd0942) (w 0x404285d50a1a 0xc403a88b30072 0x141e983d507ae 0x141eb8039060e))) (q (q (w 0xeec1d38005039a 0x14f40dd8226800b 0x2bbc2fd85950bba 0x261c49e87751462) (w 0xa8449b86e5143a 0x27c06087e308c2 0x142f08039073e 0x24da004c0011146)) (q (w 0x250406087e308c2 0xe7c00483b30dae 0x249c03488bf05c2 0x23cc30e891f0c22) (w 0x188a004c001000a 0x128425340318a06 0xb8401c839f121a 0x17cc0188001117e))))) (q (q (q (q (w 0x3043f1844f08f6 0xbb2018c0010012 0x27f411b8a5b05fe 0x2d6c37e86ff130e) (w 0x249c307891f070a 0xe7c06087e30062 0xb8445180050072 0xc60048001117e)) (q (w 0xb1409c83870f2d 0x1ef445f812501c6 0x113406087e30b12 0x11ec1fd8001073e) (w 0x243203ac3a70776 0x21600086790996 0x56417b89cd0451 0x4e42278b9914da))) (q (q (w 0x1f8c02e80290232 0x5e4060877d01c6 0xe144b887bd010a 0x1d4493860f123e) (w 0x2423d83fb0062 0x1401c83bb074e 0x1ef2004c001117e 0x3f45b286e5128a)) (q (w 0x17e2018c39f02ee 0x143c43d40758b2a 0x2402004c0010012 0x2400280858b56) (w 0x7bc55140098002 0x1dd408685fb06b6 0xcfc3768a1d03f6 0xe7c1628113126e)))) (q (q (q (w 0xa840928447089a 0x3ee01b82770b82 0x249c0a2c4610555 0x2074128887b01a6) (w 0x1ef409d843d0886 0x23cc0028039013e 0x156449341478002 0x1f8c3be846100ba)) (q (w 0x250437b890d0182 0x22fc17083b30dae 0x9343034155873e 0x516000814482db) (w 0x4743de843d01a5 0x51449380c10fc6 0x440e80050232 0xb8445f40d38886))) (q (q (w 0x9340cd41858766 0x6ac0ac877c8357 0x80c109879700be 0x61437086a70596) (w 0x1b2c01087bd04f2 0x51449386070522 0xe7c0aa891f01a6 0x2440e80050072)) (q (w 0x51c00088f30886 0x34e0008039058e 0x36428f822b0be1 0x126c24c83750ade) (w 0x1db20a2c2310a6a 0x154c0a2842f0872 0xe7c01d8409121a 0x8c429a8001103a))))))) (q (q (q (q (q (q (w 0x249c35782c68077 0x2422787e3089a 0x34c01c80010886 0x89c11f834281a7) (w 0xa84090810b0802 0x94443d80c10fc6 0xbe4313864500a6 0x28c418f832505fe)) (q (w 0x7ec4c3893d14c2 0x24dc37686e50dd2 0x61c1cf8069124e 0x26c06988a30bc2) (w 0xb8424d83750142 0x1421e849912d6 0xe404f87bd0276 0x14e000800911e6))) (q (q (w 0x20740298021058d 0xe404f87bd000a 0x2d62029c00111e6 0x1dd4372839f00ea) (w 0x1d61708937143a 0xdb4014857709a1 0x207428182af0efa 0x1f8c15080748137)) (q (w 0x94443d88bf0182 0x401c8069124e 0x2ec038877c80eb 0x1db4163813b087a) (w 0x1d423a847308d6 0x25c04f87bd00a6 0x23cc06980050072 0x261c0c240538002)))) (q (q (q (w 0x1a449b86e500eb 0x51600080a1873e 0x148c1b0820513ad 0x43408583c10076) (w 0x273c39e814d123e 0x28dc59381fb1282 0x1b8436b86dd1382 0x1dac1d9858f0cf2)) (q (w 0x228c1cf88bf05c2 0x1ef408e80390522 0x6fc08887e30042 0x1400486070d96) (w 0x34c4798053028a 0x196a01dc001103a 0x1e5c032807900ea 0x4740df803b027a))) (q (q (w 0x1ef414886cb04f2 0xe41cf80210c0e 0x1f8c004881d1146 0x14c0a280050222) (w 0x8600088f301a6 0x147c2f883b50455 0x163c4e08a37029a 0x25044e789370812)) (q (w 0xe7c17083b30dae 0xee45f8001103a 0x11cc235876d0872 0x51400480050042) (w 0x406988f300a6 0x860008039058e 0xeec1d383fb01c5 0x1963de805388f6))))) (q (q (q (q (w 0x1d6000803902de 0x1e5c3f1838b01f5 0x46409c812f090a 0x249c0b787bd1146) (w 0x1a449b89410df6 0x94443d807501c7 0x1d601c8001124e 0x401c809f00c9)) (q (w 0xc9401a831e80cb 0xb845188387098e 0x261c53088bf073e 0x228c49b86e50dd2) (w 0x27c3de81390f2e 0xd603280010072 0xbe4081813f1011 0xe2c53688bf05fe))) (q (q (w 0xd433c8559123e 0x1d4451839f01aa 0x19409c87970232 0x401c809f0f7a) (w 0x774206803a806b 0x4029403b8002 0xb844c382ec80cb 0x22fc17f82f90dfa)) (q (w 0x247c1c58a6d090a 0x228c1cf80d50ab2 0x1e5c01d86790232 0x401c80650272) (w 0xd400280750012 0x106c0958a268013 0xe7c00487bd1442 0x416380390002)))) (q (q (q (w 0x21401080d30072 0x12004c0050002 0x1272002c0090b46 0xd641df402187f2) (w 0x170429b82fd067a 0xee4e38a20806b 0x247a032c5c50d35 0x23aa03ac90109da)) (q (w 0x1622069c83509e6 0x1bf423e4103889e 0x217c12d88408217 0x2abc5a541118b46) (w 0x51e2e281de828b 0x174a0aac12b0f45 0x2ac531416f8a72 0x6ae0608224830b))) (q (q (w 0x6da0ddc5c50e4d 0x16fc32641b789b6 0x3b636480ec837f 0x5220e5c5c90d45) (w 0x494162414987ae 0x60e2e2818283bb 0x12fa0efc5b90bdd 0x144c1a341f187aa)) (q (w 0x32e16880ca844b 0x17aa0b7c51502dd 0x13942744227813e 0x8c61ed82a28453) (w 0x44a01ac4e50069 0x136c0a242338b92 0x62e26f818a828b 0x6ea03cc11b00f1)))))) (q (q (q (q (q (w 0xb84024411b89be 0x6ee1f281de8093 0x217a0efc4df0009 0x22fa11bc5a305d6) (w 0x28211dc91f09da 0x8dc3f1892708c2 0x2862d180850b46 0xd14559836f0b9d)) (q (w 0x2c9c1b684d4846f 0x22fc26f890d02f2 0x2426c823d8c1e 0x168c43d80a1122a) (w 0x444004823b0222 0x94404285a3122a 0x2402050c5a310be 0x21ec26c85ab047a))) (q (q (w 0x21627680848477 0x8ee11d891f117e 0x16ac48684df1201 0x2862d780a0847b) (w 0x282142c5dd1359 0x442050c5a30e9e 0x27c42641118b5e 0x6437a428b8f56)) (q (w 0xa3e239846b0da2 0x19fa151c5a3117d 0x1f8a162c20b040a 0x113407d80e30062) (w 0x228c48a892700d2 0xe9c1dd83fb11e6 0x156406a80528063 0x240426f890d11e6)))) (q (q (q (w 0x1ef42ae80310b56 0x44400480a1013e 0xb1c2d182a3122a 0x16bc42f40318b46) (w 0x247a018c5a30062 0x241518031010a 0xc62d189150222 0x26c014857d0935)) (q (w 0x207415781790efa 0x8f430e843d0276 0x2416388bf09b2 0xc404f87bd122a) (w 0xc62d180a10222 0xd1402085570615 0x21ec11d80c51566 0x139448684ed1202))) (q (q (w 0xc412888bf123e 0xeec08889150012 0x1d3c2d785a310be 0x13cc3ec40098b46) (w 0x137448840318f8e 0x22740004041920a 0x16ac004825d0012 0x137445b40538b5e)) (q (w 0x139c47c408589e2 0x145a042c085116a 0x138c42b409b82f2 0x138c45b40a190ba) (w 0x13d442a40d5917a 0x12c4c740e3904e 0x6f207dc5050806 0x14c4d3411183e6))))) (q (q (q (q (w 0x8ee12e89a883e7 0x135a11ec2d9131d 0xf043e182f70a6a 0x203a151c941129e) (w 0xf7c45942af8a0e 0xb5617e867c85a3 0x68206ac94701a9 0xf7416842d98446)) (q (w 0x21e101808685a3 0xd611485970069 0x8a629c830312c9 0xbb628a811b120d) (w 0x1ac34381eb167d 0xbba176c2ed0236 0x7e191831f003e 0xbbe43c84f710d1))) (q (q (w 0x2132182c25910e1 0x51a191c85709ce 0x250457784610b2e 0x1341854325929e) (w 0x22fa026c4cd099e 0xd2185c8f307b6 0x4b43bc4035889a 0xb8450c433b8256)) (q (w 0x2a4c0cd433d89da 0x19c0ae82a5042e 0xcfe02f8139001e 0x5e40ae822b048d) (w 0xd161f785d48687 0x17541e88b7d1395 0xd1e1f7846f0c2a 0x2c4a1acc3e907a1)))) (q (q (q (w 0xb84113435b85c2 0xd861408a0686bb 0x28d21b6c12d0909 0x107c315438b8a1a) (w 0x46c0a8816e8743 0x1ba449e87211696 0x165c2ec83c50dca 0x171429085e70662)) (q (w 0x2a343f643a985fa 0xea21d5c2fd05aa 0xeac3ae870f0a9e 0x20c401988cb0942) (w 0x18542d4884f04b6 0x231445784ed110a 0x18a44a88ac88067 0x80c0e243a98bc2))) (q (q (w 0x5342c185731062 0x2c0c5a581690632 0x1c4c3ae89cf00d6 0x1e2427685210ec6) (w 0x1ae3b2873d0d8a 0x3f62e1846101f9 0x24941eb839f0759 0x97442840098012)) (q (w 0x16bc3fd41c58b5e 0x71602981c50192 0x23941d5c0b50d05 0x2b1c16389ae875b) (w 0xe741d689a50192 0xcd402981c5027a 0x10bc24a8499065e 0x71411d89a6838b)))))))) (q (q (q (q (q (q (w 0x213c0298850838b 0xe760f988e48477 0x2c0a1d6c93d1605 0x94c39f43b585c2) (w 0x2f406386d50e52 0x71623481c484a7 0xa5a1f4c4e50ced 0x21214bc179133a)) (q (w 0x136414b84018b66 0x6c623781b0852f 0x100e436805310d5 0x213a204c25b109d) (w 0x1022211c5a913e2 0x14144f844098b52 0x20c2214c5a9109e 0x8e412d85ff16d2))) (q (q (w 0x16a442784290baa 0xfcc07d423991ae 0xc4a11cc4230472 0x16943e9827b0752) (w 0x213c2d180c111aa 0x2b1a189c2390b52 0x9ec01b442387f2 0x231c06087d30853)) (q (w 0x23442d188d50846 0x16a442782390626 0xdfc2b18a248473 0x7744e9893b06ee) (w 0x1dd409282a10c52 0x77622783c1143a 0x153c5a8836305d9 0x137c25085a311aa)))) (q (q (q (w 0x1bec0ee85a51192 0x1ba44a0893d0e42 0x113c09283c10dca 0xfe44b388c705fa) (w 0x172c466888507a6 0x171406087d30aba 0x8e446580c9118a 0x1be45b289f083bb)) (q (w 0x77406287ad0176 0x27c2189c5a9109e 0xdc46b83638716 0x9ec189813b118e) (w 0x1eb40ee85a311aa 0x3043e985a9109e 0x16a41b1884e83bb 0x113c39a82e48627))) (q (q (w 0xfe44b388c705fa 0x232c2e5831307a6 0x1f4c06488c50472 0xb9654b81dd0182) (w 0x235c01b83ab118d 0x213c0ee827905ca 0x77606087d30b52 0x29ca01ac3db0069)) (q (w 0x281c20e88af0196 0x744668597074a 0xb962e28b51089e 0x1bec5ad8385115d) (w 0x9ec17283c31282 0x2a5c092844f0b8a 0xb941ed88ae85cb 0x8e446585a9109e))))) (q (q (q (q (w 0x32446281dd11a2 0x31437c80c10fa6 0x2a3408d42e58176 0x17144a089cf0792) (w 0x5bc2b5431385fa 0x2a6c257831902a2 0xc4c38787370a9e 0xcc430a85970bb2)) (q (w 0x148403588d71582 0x221446483a90942 0x235a035c4e504f6 0x23241d4806b0066) (w 0x235413d88af0b4a 0x1f4c17288c70b46 0x234406480c1118a 0x213c11c88cb03ba))) (q (q (w 0x153c4d640338b52 0xe8c22b814680d7 0x7761f78b88828f 0x67c411805d0479) (w 0x231a11cc0bb02f2 0x8ea11ec0530b5a 0x94439442e58b5a 0x3c00b83138192)) (q (w 0x5c2d4873f0026 0x1b5218cc013001e 0x6ac15d433184b6 0x3c00b87290d16) (w 0x9440dc81b30026 0xf5c002865c8357 0x1bc43ff84df0367 0x4c39f88130b4e)))) (q (q (q (w 0xc644018017001e 0xabc0d541b98b52 0x20742d4873f0372 0x6ae00b800f0026) (w 0x20740d585a51015 0x1bc427281b28357 0x3c00b85a70ffe 0x29b20d9c8130026)) (q (w 0x6e617e838507b6 0x1cfc18c81b31005 0x3c009881d0b52 0x6ae0d58819002e) (w 0xcc40a58013034d 0x16a439f81ab101e 0x3c00b881d0632 0x96439441a78026))) (q (q (w 0x6ce39281ab8192 0x4c00780170355 0x52c00981a4855f 0x1fba0a5c80f055e) (w 0x437c825d0b6a 0x4c0078803034b 0x52e0a584d9002e 0x52a15dc97308c9)) (q (w 0x10342f6414b855e 0x139c0d242af8772 0x4c00780170de2 0xaba0a5c1a70296) (w 0xc7a0d2c2db0956 0x52c0d942af85f6 0x4c0078017034e 0x4e2d386f8801f)))))) (q (q (q (w 0xe1420c833d0215 0xb742928938802f 0x52e2088b388217 0xf420d3c4370771) (w 0x104c2f441b387de 0xc662d4873e85f7 0x5a198c0c90e51 0xc4c18c401787c2)) (q (w 0xcb419981ab0eda 0x26ea189c00f0672 0xc44256431984ba 0x42e210810a8623) (w 0x1b520d9c46f0365 0xcf42464363800a 0x96c1b143a5870a 0xc4c58e83d70d9e))) (w 0x3c19c832d0666 0x169437786f109da 0x4e00985a90e7e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,6235476935654840655957),(3,9445872506202152755387),(4,74959230559257430262980681),(7,163),(8,119860593524869),(9,1121476580557750385),(10,119860593524871),(11,37783101282034715055530057),(12,119860593524883),(13,702641815212294172),(15,54504919585414888494128214616442478662),(16,9445854485756463677600),(17,125356607307806),(18,1376296),(19,1720497661725851703),(20,1044931881915957381),(24,8412471989218493407262),(25,136903426236500),(26,4685981958111478079561),(27,572010483016966175),(28,6235476935654773530676),(29,129660873218382780596396061),(30,15680047735518695325703),(31,118757994430599),(32,9371981942711529709673),(33,9187564016281567674422),(35,113260906135695),(36,31133566511758590756855849),(38,1071984270166900942),(39,453121721269210542023455162440),(41,16979255381),(42,1843241),(48,1121527164670107745),(49,3166850113202627131669033295454382120826470417),(50,108202919607636519910301769),(52,139654620700759),(53,32519805371484503681167479345375530309060292624428),(55,77380144799410672119685280),(56,4462669916623847844076646281920645),(58,9150666049822886010953),(60,47522051017484428944849675546907615249),(63,11806425148020893155345),(66,126459139006569),(67,7674566190327676338225),(69,309521886043736398337828888605),(70,138555176222820),(71,86869472083998),(73,837758051981418645),(76,1153061707239252167),(77,9408879909722651959458),(78,13134550211474074664996),(80,8855473082259047522356),(81,98959670804510),(90,136905372737705),(91,1711437685778645052),(101,262474421489161483201370275844),(102,2190757759251544686370865824809033),(103,434217),(105,8412724196295184293984),(106,131956831363177),(107,1711437685778513980),(113,8412526037910505988148),(114,38388006895679902000422967),(115,13577375657532561621039),(116,136903760986196),(117,8892267485169968095374),(118,77075699505508196780597405),(119,544759509646406076895413289100),(122,257522056942897136030431387656),(123,314474553264177512983009214495),(125,1121523315171057833),(126,103367843441905418388299807),(129,240186967199511615049595871261),(131,309519165702405850142901272593),(132,860288145685758111),(133,940937193163751225972681711689),(135,12986944727638820331537),(136,860289795288826018),(137,35666890761361410375696415),(138,136901277941812),(139,107598235323379625314820132),(141,13208364209366677250121),(143,711654512695975969),(145,107599010140684363212816420),(148,981897982155816976),(153,38388006895682650913603639),(159,15089819494550180372486),(160,136901412290614),(161,100066161762334),(162,34156213174254881670037540),(163,103367843513966311968006217),(164,3800484193329906098249),(165,1711436585126076507),(167,314474553079800153585719427120),(170,810733701343641633),(177,3449191),(178,125355601207437),(179,810727104273874977),(182,1153061707239055527),(183,279808000370424893023302664236),(184,10847144907794660253702),(187,136350113235064),(190,1071983720276738217),(191,21104030009139818081447655068085469228),(192,1116993323573215352),(193,1022569908321500267456127115302),(194,8117414157133615865989),(196,102763306749625409194074141),(197,59489605696771159777096836939048624165),(199,9408956494009484279928),(200,15975389308679251820561),(202,1693419987324952664),(203,106390158035981836896362576),(204,106390158108042179981795401),(210,7707850503865366739109016880250917),(211,8302007727799953236116),(212,4686035993059998212127),(213,968354193227153529),(216,1148557008301646014),(217,1148554809278390470),(218,314474553079768617940953825316),(219,13245334270803194994789),(220,34155954870293305093595168),(221,37783396483986388941447241),(222,102266259734690),(223,14093884498193834369086),(225,114861087508177387602190381),(226,9445872500154771898583),(228,13134550210374361653293),(229,103366404595866019775832071),(230,1135024768069632089),(232,9335065932723052249140),(234,136905304703076),(235,77078319244940828349309135),(236,8322482228),(237,9445881515601102094542),(238,1121528813467656361),(239,418455773613162511719916544073),(240,107900356057288093106585673),(242,13577312602188096593959),(243,14093884496544902029359),(244,13503521126143398363185),(248,255046177048825345263880806473),(249,16979525719),(251,1035945576267300947),(252,126457663250566),(253,3547423),(263,100617393963038),(269,631407152995754114171500994708),(272,37783101282034714451451940),(274,309519165997544756919495245870),(275,2535581006341135292618278774939677),(276,886400735609443500039659511887),(277,631406548532790262012252012680),(278,616564265785079725820575293606),(280,279805582297442758076450619465),(281,29319845722928921511911455),(283,1040457422366761129),(284,8560329682331811217570),(285,1139528367697461300),(286,139103254085719),(290,14020088505352013185053),(297,968373987523756164),(298,2535603288354815978322932972199996),(304,14093884494344268259387),(305,76171514127673180791210037),(307,1135011022027194523),(308,1121528813937500376),(309,123151275712597),(314,1711436584052023325),(318,138549136490620),(322,2576170584952838601561957374214188),(323,123705862881296),(325,810733700538499093),(326,35893476405906341103971200473785401361),(327,9408852910117267865652),(331,6752323575427103531080),(335,1819524075560099884),(337,124830114018639879542079575),(338,815247201072857245),(339,14093884498192558907423),(340,127243907112951499488690244),(341,136351723749406),(343,812120101642945080629511397444),(344,8892118866382667677832),(348,108203546837467422882717769),(349,2150173131189928875084353894891550),(351,2535603290470768222057908778188873),(352,4686035998007800537158),(353,1026921330153390180),(354,1842034377115516977),(355,136351656640565),(358,80273342496835),(360,123153423212631),(361,981901280825409620),(362,15237474527328661594185),(363,108314177585284),(364,8892375571561427640456),(369,106691430237673463931879497),(370,139102583685172),(372,292183169190877665041144520736),(373,136350113136693),(374,3992146471252161624255490651304732565120294978),(375,1080963974248079414),(377,125358554316997),(378,125358017388676),(381,14020088513048997437500),(384,98966717890612),(386,125356540371044),(387,12214403125),(389,1117015860943986775),(390,126458200121478),(391,1144046262788145326),(392,881445952805698035491350847559),(393,118207298977924),(396,1116972980930379829),(400,2535563671855448907461402672087084),(401,1035926878462746676),(402,124826276812124330484375583),(403,9408960972862650105908),(404,15053020595190753755202),(406,923326993851793540),(408,968354193227153462),(409,932334193106534532),(411,13577312604388730732561),(412,986377388634980484),(413,85771571437601),(414,1032479775865289183980522479689),(415,815244451823886469),(417,5172586432544360533714927474507909),(418,1153058409375604951),(419,140204444491991),(420,3791270978429380427069598030200042401133142022),(423,7969817691493806350408),(424,9445746396616225054880),(426,13577312604388730724423),(427,933445177517486532621052477519),(428,1013431976379195590),(429,13134563722822712729673),(430,2535581006341135292618279110483997),(431,119688268305299409180672066),(432,2535603287145963963700644466130973),(438,12986944728738332016657),(440,12986944727638820446239),(453,1148554810352140457),(454,831929559901757939104627621921),(462,139104865665144),(464,2535581005434293308912123336982557),(466,309519165702428382436367343686),(469,16712081633),(470,15385071003415039746116),(474,107598382910852910686052425),(483,1148536666665377990),(485,100617394241588),(487,299617156656100325165124681760),(500,812122821726039217393512292420),(511,9408915964910768808070),(512,126455984889961),(513,1139528367697477686),(516,136903425425449),(517,1148541614803345562),(522,126456118951966),(529,136905372786913),(532,572025878662783007),(533,136901412487222),(547,314472436869243447634991497248),(548,106389051204313617334009887),(553,106389051190798420002734111),(558,123157516910645),(563,292183169117072673797705351199),(572,106389051190801168849281056),(583,4686035992510107738141),(584,1121524411662123080),(593,34156139369260889183813649),(601,1134986279256858705),(602,109412279795844),(612,2535568626033715987675235796721724),(631,16644489257),(638,136901412159542),(643,140204444623079),(653,102762421305909871135760404),(675,13503584177088541343790),(676,13503584176538181550126),(679,107599010100150317097787465),(684,9408924972107942928520),(690,117661972242521),(691,106390084249006641569767455),(692,123151745204254),(703,123157517115488),(704,448172077617814162800781205577),(706,1711436585126060123),(707,38388006850629059836379167),(713,118757994422408),(744,14093884498193834369118),(762,12281511966),(765,1720444884026638398),(766,1589840494832894014),(774,106390084249006641502658592),(788,1720444885033213983),(789,2535581005434293326934769056317472),(792,4832280606),(794,13134568226422340083780),(795,126035128795223068785541180),(796,93394131665628081068408852),(798,1135007172124975158),(799,3547445),(800,136904231534688),(801,1769972931565568044),(804,314474552895283167754157989920),(811,3547421),(812,1035932380182200488),(814,1376309),(815,11990861078954968186946),(816,3219749),(820,3350821),(822,3252519),(824,972894628238917765),(828,136354877857879),(829,14352044320389790793794),(832,131953677172766),(833,1843368),(835,14499618272979467206722),(837,12752183459),(838,32519615815150316170870776291770212797987491790892),(841,125350030385157),(844,14942340130748496445506),(851,3547457),(853,309517654397557393561750044704),(854,1135032458745126981),(862,14093884498192089202719),(864,139646836129846),(865,13208440776058035019846),(866,13577366650332836864017),(867,14610298737421724516418),(868,851279847053607069),(869,1148522920622260386),(870,3318097),(876,9445881505702342918306),(877,37783433260371048564957213),(879,12618144956902162473030),(881,108203214782563847118823462),(885,2535600817613446962724096786694161),(887,1026900988382969956),(888,80273342496840),(889,972870438983205009),(891,12618036865563303231561),(892,954843394345042004),(897,2576175540341064627155385100779568),(898,100615783170076),(900,1134987379439861884),(901,1143994578694602878),(902,1080944183911415920),(904,127006345191599),(905,3449189),(906,3481957),(909,85765531090972),(912,3481959),(914,963850593599782998),(919,1035908187637710950),(920,1008886589873487968),(925,37783396443447944108728380),(926,3481969),(927,810728206269186100),(929,15237560108916392214578),(930,657604719426961424),(931,108203214782563847118676038),(932,12618036868861905264713),(940,544992186069606473),(943,1724912746170286112),(944,138548934582325),(950,1117012568181407864),(958,136351723847800),(959,10773132750418941878293),(962,37782732284096247601995805),(967,126034243351507530727178313),(969,1711436586065559597),(970,12282282047),(974,8892344050210917433480),(994,711649014467035166),(998,2576175540340953888138649257287712),(999,14093884496544566927422),(1007,981897982156111924),(1016,299617156988141715742110515231),(1018,448172077617814162800445661257),(1020,1376377),(1021,12215287929),(1022,14093884498193632993367),(1026,140204444549345),(1027,59243416400319521383055493),(1034,1035926876180766772),(1035,10846928735012546469897),(1037,138550747037726),(1041,1044935730206638215),(1045,108203214796074095909396553),(1061,9445881505702544326814),(1074,1491011),(1089,8855473082259450224692),(1091,1144039658134085701),(1093,139650191056927),(1094,86871083065377),(1095,131956697145449),(1096,8265145769249180598430),(1097,1026920778719633462),(1099,1026937271394050132),(1101,98966516506685),(1102,1026919679208005684),(1103,126035128817741066922393660),(1104,2576168112700238546999185020272672),(1106,1720444884831944759),(1108,100617394618420),(1110,138550679928953),(1117,1819512527668027438),(1174,116556353511513),(1175,38388007003775639376035900),(1176,1008923978503233625),(1177,99517413433477),(1178,14093884498194169839678),(1179,12618104422856315822165),(1182,3416421),(1183,279807698323500494243930701892),(1184,3383639),(1185,3416445),(1189,309517654471344368206515503124),(1191,3383679),(1192,3137917),(1193,4686035995259021262879),(1195,102763306745121808962527252),(1196,12617964806319058239543),(1198,314474553079800153585719410768),(1199,136901278269492),(1202,108203214782563847118823494),(1204,136903761068104),(1205,119305065463880),(1206,1724945185656078424),(1208,3579060210201847570461),(1210,13872496543862660702281),(1211,292183169190877665041144496160),(1212,106389936675054052161806368),(1213,314470019017617729175188652064),(1214,12654862798066708676628),(1215,1148554809748234456),(1219,3416405),(1221,103668968123693699798007840),(1222,14093884496544566927454),(1223,1044962120432017577),(1224,3514721),(1226,3449173),(1228,972877036052947077),(1230,1044934630695026821),(1231,309521885453440587979123294228),(1232,314473646385435442613838397520),(1233,16711122996),(1234,1035949974583173326),(1235,16979525716),(1236,16979230772),(1237,15200554017583478210592),(1238,262470492037476332793191841836),(1240,16710697012),(1242,15348127969073642995744),(1243,272378244514519284621985234982),(1245,1116972980930379896),(1247,1144031963700273247),(1251,3514709),(1253,9445881511752274337926),(1255,3383655),(1259,2150128559605231334346751075393563),(1261,309521886228262385869476298788),(1262,9408924972111030050985),(1263,314470321470415540720478142508),(1264,1135023662652203097),(1265,954862083559333940),(1266,103065538353158300222816316),(1267,954863183070961718),(1268,3137893),(1270,116560447045685),(1271,972865490979455109),(1273,66497856833787026402869393),(1274,2271904730338006202848682145497134),(1275,3449175),(1276,4686035993059998187551),(1278,3449161),(1280,2109610787560398836092710112460808),(1281,47522051017481406482645614444041871364),(1282,1878069772278267964),(1284,309521885637926044763861516320),(1285,6493974569610130817105),(1286,7708197100478707265419444872511524),(1288,2535563670948496279326199804018734),(1289,2793801),(1291,14315051745353585434628),(1295,1711437685778645084),(1296,102762273731957281459183645),(1297,564567155771003225575670390932),(1298,2393564522011669832017055712854048),(1300,8855464076159572877366),(1301,1711436586065731629),(1303,3514697),(1304,102762421323925919114084425),(1306,1148554810352271576),(1308,1080989263283986504),(1309,1026919676791791668),(1311,1026920776303419446),(1312,2576128491667288936085707345477676),(1319,940942028867007175288410374204),(1323,140202632265839),(1324,8458230324885248585012813404741700),(1328,3481929),(1331,102762273731957281459380292),(1333,12654903335411560087584),(1334,29319919509905216216023072),(1339,16711483516),(1340,963832449174519889),(1341,117659019165749),(1342,3121509),(1347,1013428677844263110),(1348,139650191573045),(1349,138550679928885),(1351,16711122999),(1352,1013430327178879174),(1353,53199193175658590463164552),(1354,2576175540340474259280834415018016),(1356,314474552157359355011298205716),(1358,14020088513050473963612),(1359,62870636594536924620849285),(1363,309519165813126866775161995317),(1366,14093884498192089145375),(1369,1040457421293019305),(1372,703177750965524787600768081940),(1373,102762421346446116274118676),(1374,1035932380182225064),(1375,14020097521898996146236),(1376,14020088513050473963580),(1378,2535603290470878943056945564057636),(1379,1121528813870391512),(1383,1711436584052031547),(1386,38388007003775639510253630),(1387,103366240018453),(1389,1080981565830127687),(1391,309521886228293921513503588400),(1394,314474553079800153584981114928),(1399,1720444884831887391),(1400,136351723749462),(1402,14020088501504192159789),(1404,14020088513048594579485),(1406,208915598639163),(1407,108203214755541699464142895),(1408,14462751817976295047214),(1411,1720444884563615838),(1413,12147720276),(1414,77078319276465475716628670),(1418,14093884494345342009403),(1419,1153061708514443471),(1420,37783433305411993647448093),(1421,2271899778577775274351287710793772),(1422,981902380337037398),(1425,14056905430107817787460),(1426,138550747037782),(1427,1153061708514517214),(1429,314474552489441286234153910304),(1430,14093884496544365264951),(1431,1080987069898653895),(1434,9297978721614351212598),(1438,14093884498194169970782),(1440,139104327958612),(1445,13134590746619634556964),(1446,1724948484660625468),(1447,299612925157454736733852270623),(1449,13872496543863264706633),(1450,14093884498192559169598),(1453,12986944725439730024479),(1456,76170738896019683243917379),(1458,972870438983278725),(1460,127006345191593),(1462,1032478869355378394698168442901),(1464,1711437685778513949),(1469,1720444885033271351),(1470,122060287959175),(1472,1013428673347461256),(1474,13577312605488242302993),(1476,1121528813467664553),(1477,1711436585126035509),(1480,13872496543862459400265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa1b1c53700c9 0xc621d4c3a30b0a 0xfd40d343198026 0xc642da873e834f) (w 0x1bc427b80010df2 0xc4c58e80131376 0x3c19c832d0666 0xc662348b7c8027)) (q (w 0xf121e0c617164d 0xfa21e1c58d0b2e 0xe7c1eb83af1426 0x165c2ca80cc878b) (w 0xd0a1f4c5e5019b 0x31439280b100ba 0x16e447488dd0176 0x22c21a1c8030b6e))) (q (q (w 0xa943d784250fea 0x91c473822b02e6 0x57402e85af118a 0x236c1a188030b6a) (w 0x21b412e88510b66 0x1c9221ec7f904b2 0x1c9222bc0bb018a 0x10f2232c0a70162)) (q (w 0x10f612e88510162 0x31421e80bb0e49 0x11ce0ae8456887b 0x119612380c508c9) (w 0x2b040b982b111c5 0x1d343d789430d92 0x13c43fa8975084a 0x236c47385d71162)))) (q (q (q (w 0x200c2d9805d0b5e 0x9b42da88c50686 0x11cc474845708ca 0x964436825d10a2) (w 0x10943fa42b18ff2 0x21b421e82b08687 0x167c4cf42b184b2 0x10f631c82430b32)) (q (w 0xeba1b8c3d506e1 0x45e4c3893d022e 0x2b020dcc44f0371 0xc2454344658b32) (w 0x1be21a806e8613 0x246048809501fd 0x17b204ac40701e1 0x412078c2830a4e))) (q (q (w 0x1252080c10104ce 0x90a133c38f0c3e 0x1c5431f876508ca 0xa0e2908b4b0e32) (w 0x2caa0d3c0af034d 0xd2c3ef4407889a 0x28a1b4c40506d2 0x10162eb88a50c52)) (q (w 0x119644d8b4d16f5 0x11ce42a804910ad 0x12261cb83910fbd 0x1c6197843b00e1) (w 0x213221dc3d71461 0x216401c848d89da 0x4745b287a2892f 0x211c14c82cb0232))))) (q (q (q (q (w 0x214406180c90f92 0xbc5c04497892e 0x80c10981a30f02 0x1a9c24b402f80ba) (w 0x175c29085e70ed2 0x4ec5b24497805e 0x15441384971136 0x268c2d2885507f2)) (q (w 0x218a24bc5a7109e 0x125e1fc849712fe 0x108e24b842310b9 0x1c0a0ffc1ff00f9) (w 0x5ac10888470f2a 0x136c0db86e302d2 0xfe42ea861f10ba 0x5ae2df85a510aa))) (q (q (w 0xbc0cf814d0289 0x5a40b5882700ba 0x148426d81b70dc6 0x175430f885d1106) (w 0xfe440288630b7e 0x108c42b85a510aa 0xac044402f9346 0xf44428402b81b6)) (q (w 0x5ae1d5885c828b 0x108e15389511539 0x214423789cb0365 0x18542d3884f0072) (w 0xbc26c800b10b2 0xed44f481be8367 0xd64423884f0536 0xae417b88510192)))) (q (q (q (w 0x213426c81b70d86 0x268c2d288550a42 0x218c017850510ae 0xd6602a88270366) (w 0x80c3c0813d0055 0x26840a783750712 0x218c2eb83590886 0x141402e88570366)) (q (w 0xfe42908055104e 0xbc26c85a510aa 0xae0b5884d1346 0x21642d38039109d) (w 0x218c40284d90d06 0x124426402f90a2 0xafa024c50110ae 0xe7c1eb814f819a))) (q (q (w 0x11bc01741b38a42 0x10ec426402f90c6 0x217454e8763132a 0x218441385d70092) (w 0x213c11d839f0072 0x169c26c83bb10b2 0x103401785a510aa 0x1261fc848b0baa)) (q (w 0x217211dc0b504a5 0xac124823b0846 0x21542eb84710f92 0x1034221802f0b4a) (w 0x214423681d110c2 0x32442341d18092 0x12442881d10477 0x74645488468093)))))) (q (q (q (q (q (w 0x1b1442642538056 0x110c2328252857f 0x3d44274359805e 0x11a40d3805110a2) (w 0x38c3ef82f50f02 0x21341ba83950732 0x187c413849f06a2 0x169442a83f9016a)) (q (w 0x12609d80490056 0x2a743ae894f004d 0x175c1ac804910ba 0x7442d28855005e) (w 0xde442640278056 0x9c4190853d0ad6 0x1cf45608a2b01ce 0xa9c3b787731286))) (q (q (w 0xe442884710f92 0x175c22188591092 0x154413848d0a42 0x215412985a7109e) (w 0x5ac013802f0b4a 0x13642b940279346 0x17b43b2873d0baa 0x2184290889b084a)) (q (w 0x1e043d182130b46 0x125409e813b06ea 0x169442a83f90932 0xbe427885d004e) (w 0x17b43b2873d057d 0x4f409d87811136 0x1262d288550a42 0x165449e8a3b0959)))) (q (q (q (w 0x84c2b98adf0e72 0x136442e88550a42 0x1694427878106ea 0x12401083f90baa) (w 0xbc013885d081a 0x6cc262814480a3 0x169442a81db0c06 0xfe42ea84d9109e)) (q (w 0x84028884d0722 0x2174017840d0092 0x8444134051804e 0x2b944ae88570a0a) (w 0x841ba805110c6 0xfe42ea84d90092 0x1484017840d004e 0x21742d2885510c2))) (q (q (w 0x1cfa010c5a70b46 0xeac0104027817a 0x9e06380268043 0x452017c1b70d85) (w 0x1dc44fb884d01fa 0xc0442387c9155a 0x218401388511152 0x8430a88630c36)) (q (w 0x30c3e440218056 0xae2d28854804f 0x1f7a024c257104d 0x2592028c38f072a) (w 0x1d8c4e787130622 0xaa071c4a10eba 0x63456f40e789da 0x13e420c8221019a))))) (q (q (q (q (w 0xb8a07ac521070a 0x137c19340fd8b22 0x169401c885501ce 0x141c239414590b2) (w 0x166c591416b8b4a 0x6ce3af8934831b 0x2b520e8c5b11139 0xdcc0ff42218542)) (q (w 0x2144000884e83ff 0x59a129c3f107ea 0xfb41e841678726 0xa9e06487fa84af) (w 0x4941e742bf85ca 0x13ec4ee882685c7 0x8ec42842f5913a 0xc8a180c5bb0b7a))) (q (q (w 0xd2c426839b05ea 0x1bec4a0893685eb 0xf2c188c44d08fa 0x10341ba82f510c6) (w 0x1fec180885307c6 0xafc1a58441066a 0x96442342f5909e 0x1f2406087fa8643)) (q (w 0x10c443187a3091e 0x13dc42e80510782 0xafc4308369109a 0x213c42882f50646) (w 0xc9e064832085eb 0x21420e8c1d105ea 0xbd64278001064e 0x7441a587df085a)))) (q (q (q (w 0x81c106806a86a3 0x15cc2ca85d90bb6 0x250c49e8521153a 0x1ae3a9873d0e9a) (w 0x2124035817d10a9 0xdac1a9837510b2 0x1ae1c8878106ce 0x1a0c03583010b99)) (q (w 0x21740e8840d06a2 0x1ae42682bf10c2 0x16ec0bec25710a1 0x218c3128602841b) (w 0x21342e5840d0332 0x1d544c8836b10a6 0xcd4220820d0b9a 0xd2c0358b2f0736))) (q (q (w 0xafc42e81d106d2 0x2cbc19a844102fa 0xd2c1b4806b0736 0xc243ef406b857e) (w 0x2144429884f085a 0xf4c1ef83e707ca 0x1ae1a5884d00d6 0xf94431889b125d)) (q (w 0x10b4218884f164e 0x10342498051109a 0x74415f886106d2 0x16f4171419980d6) (w 0x32406188470f92 0xdd420681d110a6 0x10cc0aa420d8332 0x5540b387de82ab))))))) (q (q (q (q (q (q (w 0x42dd884f079e 0x10341ba820d10a2 0x214c03581d10696 0xf9c426406b8332) (w 0x664429806b02ab 0x21341ef817c80d7 0xda421687df06ce 0xbd40aa88530696)) (q (w 0x2d3c107416783a2 0xdac301417d881a 0xda4249842d0fbe 0x2144000884f0696) (w 0x214a0ccc1d1064e 0xdd43fd819902fa 0x744193885102ce 0x666216805082fb))) (q (q (w 0x14942b882071481 0x220c13a8781131a 0x6643d1848910ba 0x65c4298437085a) (w 0x264439e8a1f039e 0x1d543a98943129e 0x24bc2e6874d0e96 0x213c0be88630bae)) (q (w 0x59c19388510002 0x74403588570b72 0x216442482bf10c2 0x214a035c40d06ea) (w 0x59e035885f0042 0xe6a0bec367078d 0xcd42ea86030af2 0x1ac42f816708f6)))) (q (q (q (w 0x209a0cbc3690696 0x21440b58145828a 0x103442683f30736 0x11ec035885f0696) (w 0x65c2d3884f02ce 0x65e19a806b10be 0x2c020ccc29b1659 0x17943c98643044a)) (q (w 0x16fc1b281ef15fa 0x253c08689350bf6 0x1bf437d81fb1286 0x115415084830e0e) (w 0x113420241cf8bae 0x74637d894f12be 0x212406181cf0f91 0x73e1fe895f10b2))) (q (q (w 0x214422681d10905 0x30c42841d1839e 0x170418841ef87aa 0x213c0f780c310a2) (w 0x4943d187c90866 0x65c43181d10256 0x217c0b3840d06ea 0xfac1e8419780d6)) (q (w 0x7be2d3844083a3 0x11ec2f0834b032e 0x1ac42f895f02ce 0x11ec19a81ee832f) (w 0x257c2f0834b02ce 0xe6a0f7c06b10be 0x81e0b3847b0696 0x170442783d50621))))) (q (q (q (q (w 0x81c30988630b4e 0x59c206837503de 0x7be0cb806b10be 0xcd40e8c1d10881) (w 0x81e1a5839b165e 0xd2c19a836703a1 0x218c20681ce83a3 0x1f7c0cb82070c26)) (q (w 0x7bc428834b03a2 0x257c2f0837506d2 0x59c23d806b10be 0x65e092802680d7) (w 0x59c0f7885100d6 0x59e2d8885480d7 0x1fea0e7c5a710bd 0x1fe442f41d19152))) (q (q (w 0x81e16e8a6683df 0x126202dc05b153d 0x1ce2035c49d00d6 0x1b14290820d875a) (w 0xa9c0e7425789be 0x9d621a87de839f 0x2cf40f682611421 0x114a130c5d70bf2)) (q (w 0x10b413a42bf86ee 0x175c20f836084eb 0x24f44a18a4e85c7 0x7f60fe830e85eb) (w 0x14dc26d820d0ad9 0x340558070841b 0x18d428d40718276 0x24f44c382e10a42)))) (q (q (q (w 0x31405d86f88603 0x9940e981108613 0x74e25c82ec8223 0xb62176c12b1631) (w 0x16a411642d980be 0x1c32116c50507e6 0x4843eb430f8026 0x47e08f83118f1a)) (q (w 0x2142129c25310bd 0xc9e427885f0002 0xd2e469805311c9 0x7b65aa81ed1679) (w 0xc2a1a8c5a30739 0x32422b42d185a2 0xd4e11a80388617 0xb620c2c1390309))) (q (q (w 0x8412942d98a1a 0x8a62e2822884a7 0x173219ec3e10679 0xf841d2435989d6) (w 0xd8e272836286c3 0x45a103c3e1040d 0xf8407a411785c2 0x38e26f80e281eb)) (q (w 0x1f2130cb0704c1 0x1f6044808303ea 0x224a041c2971099 0x267416140898b66) (w 0x2acc0bc80bb113a 0x7d604184f109b2 0x139c0fa840110ad 0x22442341f58106)))))) (q (q (q (q (q (w 0x1bba0fac1f50113 0x8e405d815d0096 0x13c426c889d010a 0x57c41142978106) (w 0xa5c11b830d10ae 0x22426c808309ce 0x3c12e825903ea 0x243c26e89028107)) (q (w 0x404186828113 0x3c36540838776 0x8de1bf847883eb 0xa5e20c83d505d1) (w 0x2a72161c1c1095d 0x169451c42e98bae 0xd121b2c5ed061b 0x25f437b43458c2a))) (q (q (w 0x3245454367873e 0x1efa1b5c9a306d3 0x23544d1809f04c6 0xd9a131c8430b4e) (w 0x230446a88e7039a 0x23542d286ad06d6 0x21f20e6c2630b4e 0x243c1b48a8f01f6)) (q (w 0x73642189a3039a 0x732131c13d0de5 0xa8440d436980aa 0xda4041892486d7) (w 0x267425a898e86e7 0x5e405d825d10c2 0x249400084d91042 0x21821c7c9250ff2)))) (q (q (q (w 0xe3c044825d0b66 0x249445689250002 0x1efc08187e48113 0xe3e53b80888207) (w 0xe3c48c83d50009 0x2321ccc37311ea 0xe64460808d89da 0x4d408143a58112)) (q (w 0x23d41ea839f0272 0xc5c23f410386e6 0x261c4a086fd0dbe 0xc5e22683d50dae) (w 0xc5418d898b0dbd 0xf541cf8317075e 0x5a401e4317889a 0xecc16c8073027e))) (q (q (w 0xc6c25980eb0652 0x29ac1ba8377063a 0xf541cf88a71232 0xe6418b8417081e) (w 0x2241c788c1089a 0xdcc47a83a51242 0xf637289870dd2 0xbfc17c83150691)) (q (w 0x24643728987007a 0x103c1ea839f114e 0x23041cc8317082e 0x113449b837311ea) (w 0xdcc47a83d50b82 0x240c0ef890e807b 0x24a42d2850700e7 0xf5448c88c1007a))))) (q (q (q (q (w 0x2241c7837311ea 0x230201ec3a51242 0x24642d2850700e6 0xe3c1b988f507aa) (w 0x1ce1d289210112 0xdc08680771175 0xdf43f2836b0d32 0x1bec3df8485025e)) (q (w 0x106c20b887d03f6 0x9443768941081e 0x40c3cc893712ee 0x1cc49485c1089a) (w 0xe7c4538919007a 0xf61b988f507aa 0x2464490808d0009 0x2241c788c107aa))) (q (q (w 0x2a2a039c37311ea 0x9f203bc38f02f2 0x243c26f890302c2 0xe3c00288c100ee) (w 0x4943f283d51232 0x68c1b988f5007a 0x1e6402f82d90446 0x23d4044838f025a)) (q (w 0xf601e807306e6 0x268c01e84d90731 0x2354592803d8112 0x21f2039c8ad0b6a) (w 0x1cc49240778192 0x72405b40738b52 0x2264a1893d0a56 0x652046c44d03d9)))) (q (q (q (w 0x1aa050c8570142 0x1aa05bc13708ea 0x1ae30b806f051e 0x8442f83c10645) (w 0x214c30b8b1680df 0x40e0b7806481d7 0x3d408a410d8a4a 0x1a0c429895f109a)) (q (w 0x97c42f40f5830e 0xb9207ac0f5026f 0x285a09fc8610192 0x73c42741958cf6) (w 0xee20f6c41903bf 0x774341427d85e2 0xa3e05e831283bb 0xbc609284551141))) (q (q (w 0x278c4278419004e 0x175c2e1829b039e 0x9e010885312be 0x65e010819710a5) (w 0x121c37e833d0055 0x84429895f070a 0x21341c5885d03be 0x9e0cb802710c6)) (q (w 0x257a0cbc1cf13c5 0x77e010885303da 0x8ea0f6c2a105e1 0x214c0cb81df004e) (w 0x29f41da40278042 0xbdc1e8419787d2 0x5e00b83610886 0x9e11d80270091)))))))) (q (q (q (q (q (q (q (w 0x12619583350881 0x175c2e081ed041d 0x9c428884d07b6 0x84429895f0832) (w 0xe2c0b5882683bf 0x257c20c802710a2 0xe211dc02110a6 0x9c428885901ce)) (q (w 0xae07a802a81cf 0x8ec42e80e7104e 0x211c0ef80e790c6 0x39407340f5909a) (w 0x84429895f01ea 0x454426802710a2 0x4ac13f83a0804f 0xae015885c81cf))) (q (q (w 0xaa07ac5971409 0x257c20c884d02d6 0xfdc427802110a6 0xae01383f310a2) (w 0x170407281ed0145 0x106442683d30bae 0x213c010885312be 0x9c1f9885107ee)) (q (w 0x218c01581448043 0xfdc428884f0042 0x86426802707e6 0x9e22283a31449) (w 0x113416084bb0f99 0x8409b402b8b8a 0x93c1488b548147 0x1d2c4a783cb089a)))) (q (q (q (w 0x209c0bc85b70b9a 0x217c0aa88630146 0x280a072c13f0042 0x7ec49e89430386) (w 0x226c3bb876f0366 0x4ec31482a10f46 0x36c23087810232 0x2cc3e4885504c6)) (q (w 0x30400e805d0b62 0xb9419388611152 0x214c12980c910a2 0x16dc424885901ca) (w 0x209c010885f10c6 0x58444e401d8146 0x8e4010885f1152 0x209c3f7801d09b2))) (q (q (w 0x56c11c401d8146 0x2182051c09b09fe 0xb942dd83df0dd6 0x8743c080c910a2) (w 0x15640cd885d0406 0x74051885502f2 0x28e010885f0fde 0x2134051805d1151)) (q (w 0x28c0ac88a88147 0x7600e87ef0136 0x7600e802103dd 0x44a04dc3770909) (w 0xf41cf88530832 0x2144172808307b2 0x7442b85b90192 0x28e107802110be))))) (q (q (q (q (w 0x1184072c7591099 0x7442b80c10f92 0x28c42781cf10a2 0x392089c02110be) (w 0x215c06087c9089e 0x213c0e78851003a 0x214c010885f0146 0x98c05981d0822b)) (q (w 0x8442f83f50ff2 0x21343628166826f 0x217405087530e7a 0x26a4430802110be) (w 0x45409b8781003a 0xee2050c0a3109e 0xc7c20582db0126 0x28bc426837500a2))) (q (q (w 0x9d40d78755092a 0x1ac36c80b70b9a 0x28430b806f01d6 0xa9c1fa8851102a) (w 0x11ec00e88570b72 0x44c43181150886 0x217c3f780a3109e 0xf7c42640518042)) (q (w 0x217c02881cf10a2 0x146051884f0042 0x214402880e510ad 0x74010885f039e) (w 0x179200ec0a3109e 0x14620e847d0682 0x8442f801d0641 0x8625b88da803b)))) (q (q (q (w 0x2c6a035c41b11a9 0x1732037c9ad040a 0x9f2049c5bb07be 0x165c50440a1886a) (w 0x1bf44c382811442 0x2352051c419090e 0xec205bc8e7007a 0x31c18740e58832)) (q (w 0x16e446e40eb817a 0x20c46b41138b76 0x20c3d6411591d2 0x20c16941378f5e) (w 0x115449a413f963a 0x106420f87ac828b 0x56e11e88d882ab 0x720b3c41d02fd))) (q (q (w 0xda447a416b8cba 0xf342ff85d482ff 0x133c1b780fb03fa 0x5e4282824f131e) (w 0x1484276814e8367 0x21ac002886c829f 0xf4c43a85a707e6 0x73e2d4801c8387)) (q (w 0x21e40e184ed10d1 0x70e2d281b310e2 0x21b42d1801710f9 0x21a44f384ed000a) (w 0x16944388875074e 0x6cc43781c310f2 0x1e920e8c1b309fa 0x5ec009842516ca)))))) (q (q (q (q (q (w 0x25c0cf85931296 0x1e0c131805f027a 0x1c4c39e84ad0d8a 0x2afc0a687630eca) (w 0x21fc13d81b5147e 0x185400e886b0a42 0x168c2d485a7039a 0x13b428281870baa)) (q (w 0x7442d2887110d2 0x61e0d988790386 0x720cfc419029d 0x6d62d481b384b6) (w 0x5aa0e1c2b30e21 0x61e0c3816b8b52 0xf5422685c1126d 0x2ec02c8012839b))) (q (q (w 0x4e40e8c0db007e 0x28320efc0af07ee 0x7be290893d1286 0x3ea0fec09501fd) (w 0x21bc06788350192 0x3ec34140cf839e 0x83e0c38ac707de 0x15410780b51051)) (q (w 0x73a067c0cf030e 0xfcc436420f84f6 0x4d41cf809701b6 0x1e0c51883b700be) (w 0x1bf43b1810f132a 0x10a444f85e90f96 0xb8420c85d704f6 0x169c43589e7039e)))) (q (q (q (w 0x33c0c384b90086 0x6d441485a510e2 0x1752021c42b10d2 0x10c2d28179045a) (w 0x6d60b581870a02 0x10a07dc0fb0085 0x3f42b3422d8192 0xa444df87d505e2)) (q (w 0x10642eb824f0182 0x5e40b540fd87c2 0x61c0da861301fa 0x22c411680cf0086) (w 0x3f62d2822d11b6 0x3f402185a70065 0x3f411688e681fb 0x3f60c381b50c32))) (q (q (w 0x197407e83bb01f5 0x3043ea40fb839e 0x5e401486c081fb 0x1842bd81b3108a) (w 0x33c28080430b52 0x61c0da861301f6 0x10e128801c8053 0x392014c2510051)) (q (w 0x14c01e839f07aa 0xa601481ce80c3 0x732021c5a90085 0x252a067c75d1282) (w 0x18fc3a182430952 0xa042f487690eba 0x22a072c425013e 0x13b42908425019a))))) (q (q (q (q (w 0x3362d1817e8117 0x113409982c9052d 0xbd207dc4190b92 0x1a32099c52105c2) (w 0x16d400e416b8392 0x67e1cf819e830f 0x33e20c80cf05d1 0x148417a81a503dd)) (q (w 0x175c0f641a59286 0x2964136889e8367 0x6340a741b58832 0xc7a0c6c52105d2) (w 0x1ce435d837906aa 0x48c1368ad68393 0xb8449e81330602 0x11dc301412389da))) (q (q (w 0x13b40c641cd8aa6 0x17f4240418d85c2 0x8b64a18abe83df 0x11ec2e5896b1711) (w 0x136c1e980048473 0xd1445a85d51162 0xa445b88b90b4a 0x22f430a85a7115e)) (q (w 0x8a403142398472 0x1d7414e8657139e 0xb9c1b281070ed2 0x1eac1458227084a) (w 0x220409e813b0f0e 0xda413d84a11172 0x12f2031c8bd00a6 0x37c070816f0196)))) (q (q (q (w 0x195c4e780f901ba 0xd940a887690eba 0x109414182e70d26 0x22043d5828b044e) (w 0x22d425088bd1172 0xd3c02983690b8a 0x142c45a849100c6 0xe413d83d306a6)) (q (w 0x14286805306d2 0x1eaa031c8b909b2 0x18c08c811d069e 0x141e980c10fa2) (w 0xd1c2d388b1115e 0x18e11c88b909b2 0x2661e880991349 0x18c43482511361))) (q (q (w 0x32e237809880c7 0x2afa06ec5a51169 0x3862e880df92a2 0x16943b7822d1169) (w 0xa445b88c30ba2 0x22f41b4844300c6 0x2d42d18369041e 0x89e23d8968841f)) (q (w 0x22c41e882f7005d 0x168c1b48029116e 0x9ec1de80e0845b 0x136c1168005005e) (w 0x2d42d188bd06d2 0x22dc45c820f1362 0x89c03188c30052 0x162d380dd115e))))))) (q (q (q (q (q (q (w 0x2a9a017c25110e5 0xeba031c4a109b6 0x83e1cf83d50832 0x89e02989570079) (w 0x7e2908525003d 0x26a013c411004d 0x2b400e409b8896 0x6ce2df81b2815b)) (q (w 0x282103c987040d 0x72050c3f50166 0x55c00e422d8512 0x8e6499801c82af) (w 0x7211dc2470039 0x2c400e40a7814e 0x8f62d7801c8163 0x72121c5b30039))) (q (q (w 0x57c00e415d82ba 0x91e364801c82bf 0x72129cb0b0039 0x266400e42759446) (w 0xa0e3fa801c84fb 0x72144c5810039 0x86c00e40ed81da 0xa2e152801c8437)) (q (w 0x40214ec33f0039 0x1cc00e4101846a 0x8d61a1801c80e7 0x720dac1b50039) (w 0xa4465401d8246 0x2445f412391a6 0x201a152c8e5124e 0x25b459e42a78156)))) (q (q (q (w 0x53411d42b38b6e 0x91c4f980ec8593 0xb4e10d8b6881db 0x2402172c59705d9) (w 0x9740c342e7860a 0xbc6058823a85db 0xf2161c1c70585 0x4f413e403d80a6)) (q (w 0xbe61408af885eb 0x41209bc1370f79 0x694462410583fa 0x1b1412b873905c2) (w 0x7f627282630f16 0x2cc3d7835d1189 0x9ec25081fd0156 0x168c2d288e711b6))) (q (q (w 0x2d447184e5039e 0xa446e8683000a 0x12841ae426387f2 0x2c5414242ff89ca) (w 0xde41c0894f0f9e 0x24fc38782050416 0x128417083b5041a 0x81629b84df0b7e)) (q (w 0x7f417f80a50f5d 0x31413d88c50e4a 0x168c47381cf0b4e 0x2374002826307f2) (w 0x2d605a88e30052 0x21b206fc0df037d 0x239434180b50086 0x2d647285a511b6))))) (q (q (q (q (w 0x65a021c04311c9 0x1c920cbc4e50a42 0x2fc2c980db0166 0x239a0dfc05f026a) (w 0x10a407e41fd86a2 0x21b4472838b11d2 0x3f605a88d90086 0x65e20c83e1032d)) (q (w 0x4ac4eb823f01f1 0x77c0df87af0faa 0x5443c5853b0a72 0x1cf425786c50ad6) (w 0x1d8c3b286570e26 0x2a9c2f682df0ed2 0x137c250888911be 0x23141c2852104f6))) (q (q (w 0x236c07e88e3032e 0x22c4021886d0b4a 0xa446e80b511b2 0xa343c5415191ca) (w 0x107c3d781df015e 0x238c0cb88c502a2 0x2d446c827b01fa 0x21b42d288db09be)) (q (w 0xa446e88b10086 0x168c47340fd91ca 0x3f647280fd02a3 0x4ac1c280a302a1) (w 0x6fe0a6843c8147 0x143411188e70346 0x27c05188e30b46 0x11a051c41b04f2)))) (q (q (q (w 0x16c06080810726 0xb640d1830b005a 0x1ebc09c850d0446 0xf4c074805f0146) (w 0x10c43688b101fa 0xb647280b511b2 0x1f5444f81251369 0x58440380c105b6)) (q (w 0x16e20c805f0616 0x10f4392814d1045 0x16c04b80ab014a 0x10640cb88db0a16) (w 0x1ebc01488dd04f6 0xf4c074805f0146 0x2394021886d01fa 0x22c401688e3070a))) (q (q (w 0x1f2016c0b511b2 0x3bc19a832f0736 0x2c05580c100ce 0x7f2005c139001a) (w 0xb6c010400d805a 0x1bf44c386371462 0x1aac08785970a3e 0xe1c096827b1412)) (q (w 0x10c185886c8043 0x142c0b08020805b 0x1bf44c38a3111b6 0x1064504810f0b2e) (w 0x7f41c3812d04f6 0x3f407483d3005a 0x22c4006878b11ca 0x23940e780b511b2)))))) (q (q (q (q (q (w 0x3453d81ce801b 0x29e41e7400d91ca 0xb6158800c8043 0x21f2021c0ad01b5) (w 0x98202dc7a50502 0x1d1c1df407d80a2 0x14e41818941139e 0xe1c1b640818896)) (q (w 0x2a4418c81f88147 0xdfc18f40a587de 0xcd405240b585ba 0x3ec01e40a58052) (w 0x22fc3a488e481d3 0x22e41ad88fa81df 0x3f6128823c81f7 0x18a20efc25d0485))) (q (q (w 0xbea0fccabf12a2 0x137c1da41fd8bb2 0x83659a886a8417 0xa449284190245) (w 0x1ac3df42618972 0x14c474406b82aa 0xffc269415591ae 0x20c4364263899e)) (q (w 0xf22142c86f10d6 0x27dc0b183630b36 0x7cc49285d10ee2 0x249c486806905fa) (w 0x6a4469416391ca 0xf4c1f883f511ca 0x7ce1c483368353 0x92146c2b111c9)))) (q (q (q (w 0x57c01242d98346 0xb7e13e879682bf 0xbee05e80c71375 0xf2180c23d00e5) (w 0x113c3e9420f841e 0x20c1524303918e 0xcc46942a58776 0x15e02b8024860b)) (q (w 0x17b2002c0050d05 0x2432189c281083e 0x91a18ac4e509ee 0x5ce345824f02e6) (w 0x1f4c3ec82890fa1 0x3042dc81870486 0x30411e8073011e 0x41218bc125082a))) (q (q (w 0x6bc116806d0122 0xe406487ae80db 0x1f52048c7ad0f6e 0x1f743e980390192) (w 0xa2c26c8091023a 0x8740ab81a3030e 0x522048c05f035a 0x1f643e887d3084a)) (q (w 0x8f4121818700e6 0x32408e84150faa 0xa743e241058182 0x73c09b41a38f36) (w 0x1e720d6c29d0f62 0x1cc41998223008e 0x6b2023c05f061e 0x41402381ad830e))))) (q (q (q (q (w 0x1b2c064824f0176 0x30418b800f0122 0x4dc08f4047818a 0x8ac064824d02e6) (w 0x61c02e82f1039e 0x1f12048c0c102ba 0x24405d87450242 0x1dea048c0c50182)) (q (w 0x11c0488127023a 0x1f8a023c0c1001e 0x2463ea87d30106 0x13843e980010fc5) (w 0x9f43ec83f507f2 0x2ec3ea87c50486 0x10543bd80c9018a 0x464093811d0fae))) (q (q (w 0x11c01280c1062e 0x30434187d6820b 0x5ce16f89ba823f 0x6c16b81a70611) (w 0x1e220d3c0bb018a 0x6be0d3827d030e 0x20c3c5827d0e49 0x3240e78173035e)) (q (w 0x1a0a0d7c0bb018a 0x2a4c32c422b808e 0x1643658abd049e 0x1cc4056806700da) (w 0x2ec11587b10f1a 0x484060800f018a 0xc5c0238105023e 0x61c3e940478232)))) (q (q (q (w 0xad45b4868280db 0x2b410d4105808e 0x11c3418b69001e 0x4dc1fa81ae823f) (w 0xa408c811d0242 0x9f20d7c11f008e 0x20c3bd87d307ea 0x1f8c3ea87c5024e)) (q (w 0x6ba10dc1190e36 0x31405d821b001e 0x11c0148249023e 0x252082c0c9020a) (w 0x224407f8b0d055a 0xa2c13a804902ca 0x70c1698247030e 0x3c05d823d015a))) (q (q (w 0x90c01481190182 0x11e08280c9008e 0x12609581250f35 0x1242b4811d0f61) (w 0x11c08282490182 0x6c08e87c4808f 0x1f5204ac0b1014e 0x242053c7d30106)) (q (w 0xfe41f88137023a 0x1643bd409187ea 0x3fe3cd87c5024e 0x48400d80590ef1) (w 0x36c05d80ff023a 0x25200dc119007e 0x6e048801b018a 0x1e2c3cb80830f11))))))))) (q (q (q (q (q (q (q (q (w 0x6e060801a807f 0x4643f1812102e5 0xc2c04181a68123 0xfc09080a6812b) (w 0x24404a8059030e 0x31405d80d9039e 0x6c079800f0192 0x118411040918182)) (q (w 0xac404187d3112e 0x8f40398047022a 0xf4c12180c90182 0x46404880db07ea) (w 0x249a04ac01b015a 0xfe404a87e30352 0x1cc060809101b6 0x46400d823d015a))) (q (q (w 0xe7c463401b808e 0x8f40bf83f713f2 0x11c09288f311ee 0x30404783d30036) (w 0x1f12047c0c9001a 0xc42048c731024a 0x2b540394095911a 0x56c23082a101a6)) (q (w 0x49447b88d9035a 0x90c0648047023a 0x25413e808f07a6 0x30406280bb0122) (w 0x1b2023c1190036 0x4ac0d180310002 0x23c02387d70faa 0x244121809504fa)))) (q (q (q (w 0x32406080c50176 0x100a00dc01b0232 0x168c3b640318b5a 0xcb4384833904ba) (w 0xf2023c00f0666 0x136c114406d8582 0x16602c82a6811f 0x76a048c6db0079)) (q (w 0x183401e40958052 0x34e1f08236814f 0xf2046c5c10119 0xf5c0cf40cf819e) (w 0x26e1ed809a81b3 0xf205ac3e10169 0xa458640f38f0a 0x4161eb836681ff))) (q (q (w 0x65208ac51513e9 0x13b4099411f859e 0x2062e280808267 0x3b2015c3d50055) (w 0x71c03740ed8262 0xe7c1ea803a80df 0xf42eb82f90ece 0x82c2f18b6c8077)) (q (w 0xe425085c50292 0x1c84530818b004a 0x41425280fb0dd2 0x1bdc372893d013a) (w 0xf426f839f07ae 0x1434012403985c2 0x41610e802481f7 0x92098c21f0049))))) (q (q (q (q (w 0x55c012414982b2 0x566285802482af 0x920adc5090049 0x140c012416589fe) (w 0x62e111802482e7 0x920cac2190049 0x17c012419f842e 0x17602e802480bf)) (q (w 0x920aec15d0049 0x5ec012417582ea 0x5e60bc802482f7 0x920b0c1610049) (w 0x67401241938326 0x66e0cd8024833b 0x8f2012c1a10049 0x1c92023c709008e))) (q (q (w 0x6862dd85bd0662 0x163c2c881e10961 0xf8c14482e109e2 0x69e4f283ae8347) (w 0x1be437881a10505 0x90c377804705da 0x1cc40d5813e8343 0xbb437c81a10832)) (q (w 0xccc19c832d008e 0x90455d413f801e 0x10644c38117113e 0x97409f411785c2) (w 0x3ec1fc8268827f 0xb6404b81be8343 0x62c02f813501b6 0x1d9c4c8810f0252)))) (q (q (q (w 0xf8420c827b01ae 0x1c2c0d987c5039e 0x1754378861307c2 0x106407d83330e5e) (w 0xce419685a70df2 0x6843988029001e 0x11c187813f1376 0x111405a81d28253)) (q (w 0x7c435d871d0896 0x1bbc0e784df022e 0x1bc417e806d0b4a 0x4a41e983f30e4a) (w 0x1cc42d386f90832 0xc3c00982cd0342 0x26ec014872f008e 0x26ec0e7825b027e))) (q (q (w 0x3ec2ea4013827e 0x4c40ca81bc808f 0x45e20c8b8a816b 0x4a62b28b53115d) (w 0x4fe2c980c50025 0x4a0d4c1790545 0x4a062c0c50176 0x3242bf41ab8172)) (q (w 0x6be1768931035b 0x6bc47980c90c81 0x6fe064845c8367 0x9ac0e1c5a7118d) (w 0x6bc47981b311b2 0x4744eb80f8835f 0x3ee07d8a3481f3 0x11a09fc671027d)))))) (q (q (q (q (q (w 0x57411d40478c32 0xe447641b38162 0x70c2d288eb0052 0x71e02e80da8387) (w 0xb620e1c1c31165 0x13c445941db8262 0x231c121800111d6 0x7860e188f3030e)) (q (w 0x82e0bc81730049 0x70c479825d03c1 0x5e40b284d283c3 0x6760ab819c842f) (w 0x4400a80190025 0x6621c842f002b 0x44425834d000d 0x30c06481c5092a))) (q (q (w 0x640d883f101d6 0x4a003c46f039a 0x6602b801180ba 0x8f202bc92d035d) (w 0x78446c41b184ba 0x73606187ca838b 0xe142dc83cf024a 0x21a443c8873041a)) (q (w 0x21bc0d880d500ae 0x443642198192 0x84471421b90d6 0x1f4a010c0010832) (w 0x22bc46888c50fe2 0x30400d81c50042 0x1cc10c81130436 0x35402b825d0362)))) (q (q (q (w 0x86616283288227 0x21ca089c2590225 0xb6210ec5b90192 0x56c0af818b00be) (w 0x3240afc8710f06 0x106414483cf070e 0x4158823d00e6 0x4158821d04ba)) (q (w 0x87e0648868843b 0x15c00082b1043a 0x16e4144421d8226 0x18c4039887302be) (w 0x4b412e823d062e 0x44e089821d024a 0x96408981df0109 0x44e12c886a810b))) (q (q (w 0x57e042812d8192 0x44c060830305a9 0x57c46285cd0e96 0x232c27385b900ae) (w 0x236202bc085115e 0x23b42738001035a 0x15e02b88c71166 0xfc423786110131)) (q (w 0x15c04182b100e6 0x4406d408584ba 0xfc4056813b018e 0x6ec12188708023) (w 0x32412c887910e6 0x20c158808504ba 0x964434408580ae 0x15c04188b10192))))) (q (q (q (q (w 0x4b60968085810a 0x90c46483c31581 0x25043a6894305fa 0x232c46880930e96) (w 0x97411e88d50aca 0x214457812d118a 0xea40b5415f81aa 0x23c25085210a76)) (q (w 0x23220b5c2fd0236 0x57c138816b0486 0x24f44a18941139e 0x2354049874d0e96) (w 0x1594462825d047a 0x232c46885b9025a 0x21445788cd110a 0x974180408581aa))) (q (q (w 0x185c1f8809881ab 0x4b602b846f010a 0x15e02b80830562 0x153c22c845f03a5) (w 0x90c46484a105aa 0x9744e788850be6 0x24c3a6874b127a 0x3043e981b111aa)) (q (w 0x2314273855d10d6 0x232c096856504b2 0x15e0428057115e 0x6ba042c0671415) (w 0x32443c409387c6 0x57e0ab81da825b 0x5ae31e82450f49 0xa12021c13b0085)))) (q (q (q (w 0x4440cd41ad84b2 0xbbc10d4111849a 0x1e3088006835f 0x69a0d8c1f5049d) (w 0x21bc51f820d0e76 0x82a0d3c5e11126 0x2ec1568019016a 0x520ddc179049e)) (q (w 0x11bc59341db872a 0x2e400c421d8c2e 0xb22110c0db0173 0x9b431e81a3015a) (w 0x83412181a710e2 0x24c064886f10d2 0x96412e823d00e6 0x6540ba80248347))) (q (q (w 0xf4158419582e6 0x16440a741a78346 0x8447188b111b6 0x90c00d888f0002) (w 0x9640d740218832 0x24c12e81a70042 0x860d181c50346 0x133a0d3c8930435)) (q (w 0x97412181a702f2 0x68c02b81730a96 0x42010c2590042 0xaa43b1816b017a) (w 0x223c51f8a2910e2 0x87a008c23d0192 0x9740ef801107ca 0xac412c80d50042))))))) (q (q (q (q (q (q (w 0xac2008c0210106 0x20c02b8011043a 0x12c13140118042 0x860bc816509a6) (w 0xadc03d819f0401 0x66a025c55502ea 0x1b143c4810500be 0x22bc09487530e7a)) (q (w 0x55c06488c50b76 0x93c46a88c90d96 0x3c11e81790486 0x44468825d00ae) (w 0xfc417a80ea80f7 0x4403d811281ab 0x1b2c05a819c80f7 0x5cc0bc824f055a))) (q (q (w 0x15c12e807b0226 0x4612f8011001e 0x112406982bf0d31 0x1ee1398ace80af) (w 0x4a05ac2ed0021 0x2ae408f40b38166 0x3ae0c5820a81a7 0x1dc06485a310f5)) (q (w 0x168c163411f8832 0x15044bd41298192 0xb1a0b2c45106ee 0xc144f6416b8192) (w 0xc14128820c833b 0x4a40b585a70832 0x2354128811e8347 0x4a40b581a30b4e)))) (q (q (q (w 0x4a606187e2823f 0x169c0d1c03313d9 0x29605281da835f 0x11bc24a817d0129) (w 0x47c0df40958c2a 0xe441cb801482fb 0x2561f78094802b 0x36c06380ab0025)) (q (w 0x4e09d80bd0032 0x31e0be83ef04b6 0x25424a82670149 0x2561f7861508de) (w 0x2963d884250199 0x38441582a10575 0x1425081b701be 0x1f043dd87b30b7e))) (q (q (w 0x104c21087b50f6e 0x168c0bf8761084a 0x25412d81a10b4a 0x31c00181af014a) (w 0x47c20683bb0052 0x1064468409582d6 0x106446540a59242 0x17417d40c7921e)) (q (w 0x38600781bc81bf 0x42208fc00f048d 0x3c36c4109801e 0x3b600780ec82fb) (w 0x4420dbc00f0375 0x1154094400f801e 0x6ee1bb82ae8223 0x1bf42a182071359))))) (q (q (q (q (w 0x9dc13781650b2e 0x7b4223848103de 0x49422a80370542 0x13b447c41658b7e) (w 0x38c4ae41bd89ca 0x148417485370b7e 0xbe014802e83b7 0x21c2096c2510259)) (q (w 0xcc43541df8192 0x7bc00b807683df 0x168c2d2825103be 0x6fc2d3812d07e6) (w 0xa1c06d401782d6 0x252c36280e5012e 0x1ce42ce858f0b36 0xb840998521154e))) (q (q (w 0x244446588f90bae 0x18a03bc27b037a 0x36e48288d7110e 0x36c0ed825103bd) (w 0xa409681bd00ee 0x5fc05e80190b4a 0x169c1f985a308f6 0x11bc30a809880ef)) (q (w 0xa404a801700ee 0xc1a00bc16b07e6 0x5e12d80170192 0x24644f081650fc9) (w 0x243c46088d51252 0x2a24214814280ef 0x169c06480c300ee 0xc1f98029008e)))) (q (q (q (w 0x6840df404784b6 0x3ea023c25b008e 0x5c1f9804704b6 0x26aa00bc09502d6) (w 0x1df2023c08106f6 0x14e432f4077830a 0x7e2b98571003e 0x11f411880f50df9)) (q (w 0x2d6c1554081870a 0xb4422681a90df6 0xd4486838508f6 0x247c12d88bf11ca) (w 0x5c128887b124e 0x25605480b2806b 0xb8c04cc9a71249 0x249c226812b0076))) (q (q (w 0x11ec00b88e505a2 0x28c03b87968077 0x249413686fb087e 0x1f8c2148037064a) (w 0xbf403688d30182 0xb4445f8927089a 0x21ec23d801711ca 0xde01d87bd04a2)) (q (w 0x28c02e80eb0f2d 0x24340d486fb0efa 0x21ec493844d006e 0x239416888bf04a2) (w 0x96c01a847b002e 0xc540108074806b 0x3ba01bc91f117e 0x2394227847b05a2)))))) (q (q (q (q (q (w 0x39c04c403b9282 0xec48680211202 0xe144b88b5b0df6 0xb4445f8035123e) (w 0x1f8c128887b08f6 0x1de00b88e505d6 0x4ac20f82e51449 0xbf407980990147)) (q (w 0x1dc0db890d0cf2 0x11ec16888bf006a 0x1f8c128887b089e 0x96c00b88e505d6) (w 0x17c005877c80ef 0x26600b839c8017 0x18ac3cb840d0015 0x243401089010d8a))) (q (q (w 0x1bec380873d0076 0x3043f1812516b6 0xb1c04c892504f6 0x5c47282d1006a) (w 0xe1403b87bd08f6 0x2e12d88bf123e 0x11ec168838714d9 0x2c0db890d05fa)) (q (w 0x1f8c22788bf006a 0x5c47282c70182 0x1df40428a6c8077 0x1e5c09c805f0316) (w 0x1f8c17e844f0076 0xd40db80c1121a 0x5c47282d1117e 0x1ef4163800b08f6)))) (q (q (q (w 0xaaa005c25b00ee 0x2e163800b024a 0x1b1439c80d10349 0x249c01b85b11202) (w 0x84c4d389250b0e 0x239409f813d0f2e 0x5c1fa88bf123e 0x1f8c3de811d04f2)) (q (w 0x23cc16388d30182 0x2ec00c40358016 0xd616380350077 0xd409d803b027d) (w 0x2c47988d307ea 0x4344864035858e 0x8401b80f11716 0x240449389cf0ece))) (q (q (w 0x17642ed86d7138e 0x6240458a990b2a 0x228c04f84250122 0xf5c1cf891f058e) (w 0xd401e827b117e 0x85a03bc01711ca 0x3dc0b1890105ee 0xbac3f1846103f2)) (q (w 0xe7c163892700d2 0x239401e827b07ae 0x295c4db4069802e 0x5ba042c169049a) (w 0x2e1403f85270526 0x6c204cc12103e6 0x66c04c8797020a 0x1cf408581fd010a))))) (q (q (q (q (w 0x1ba435389871286 0xbf437b86ed0dca 0x228c0108161121a 0x22fc1eb803d073e) (w 0x402010c7e311ca 0x1e5c02c80670292 0x53c39c81f3081a 0x240417981330a42)) (q (w 0x1c4055818f0042 0xdc060877d00ba 0x1dc3de813b00d2 0x14c01e83d704f6) (w 0x22fc01a83a7073e 0x2c479801711ca 0x1e2010c91f058e 0x1ddc213820903f6))) (q (q (w 0x18a423089530b0e 0x5b40cd40358542 0x63c0be81310292 0x28401a89270c2e) (w 0x9e42d689250efa 0x4f409d87970f7a 0x2454451813f0232 0xfd4010801711ca)) (q (w 0x23cc16380c10fc6 0xd6163803b0016 0xb640c7813102f9 0x1ef40ad816100e2) (w 0x243401c80f31202 0x27e44938617036e 0x23cc060877d0fc6 0xe7c01082c70016)))) (q (q (q (w 0xd446983d7007a 0xec00b88e5117e 0x2c4798055058e 0x127c23580148017) (w 0x107c50440158932 0x168c00540218502 0xde00b800c806b 0x1bc39e816f0ae1)) (q (w 0x1c042ed85270a4a 0x39c24380210d56 0x204222844b0256 0x16c1c284e5083e) (w 0x21d443c887310fa 0x219401b83db04a2 0x8601a800b0052 0x9244b885a703dd))) (q (q (w 0x169c005403b870a 0x8401d803680a7 0x113c340403b8016 0x248456d85c50146) (w 0xdc1ed803b1216 0x2c01480170042 0x113c3824021806a 0x19b410888168077)) (q (w 0x1cf4363801f03ca 0x1bfc380818313fa 0x11c50084850df6 0x17141c283db004e) (w 0x25200fc4e505fa 0xcec02481d1017e 0x10641fb801f0232 0xec040806b083a)))))))) (q (q (q (q (q (q (w 0xf6c13d82510f4a 0x1ed43df87a70f6e 0x5c01087af0f76 0x7e01a800b0052) (w 0xc4a010c44f0be9 0x120437e8943061a 0x9e005812b083e 0x8fc0a9838301a5)) (q (w 0x26440478b4b0906 0x1d9c32b89cf0e26 0xc4c3b4875d0ec6 0x1f4445a8a3900c6) (w 0x22dc45c80c10b4a 0x22f420f82810052 0x5c45880210256 0x84013826b0016))) (q (q (w 0x23043d5825110d2 0xd400b801f1162 0x7c00b81c4803f 0x11ec066800a803f) (w 0x21ac17f81408043 0x8401785a704a2 0x9e183801f0016 0x22a017c47b0199)) (q (w 0x169c01981f707ae 0x2c01485a511f2 0x89201ac017001a 0x13044158b8b03d6) (w 0x176c4e7876700ca 0x1b5c4e385950bb2 0x27c21282270122 0xbf427285a70066)))) (q (q (q (w 0xc00580350b8a 0x2c0028017001a 0x8600f80270042 0x242c2d380f311a1) (w 0x3401088bd0052 0x1eca010c00b002e 0xa43da85a50072 0x1ebc02980050f5a)) (q (w 0x8400f800b002e 0xa42d6890e803f 0x9e09782208043 0x1f9409281b91181) (w 0x16b405783f7004e 0x54400f8021038a 0x8612d80170016 0x5c0a8803d0345))) (q (q (w 0x2482010c0210016 0x54401e80211682 0x7ba010c0170016 0xbc010402781fa) (w 0x36445b40218016 0x23e2017c8ed1196 0x2c014802f0b4a 0x5c006802100a6)) (q (w 0x149c2ca8102805f 0x1c8408b85e900f6 0x9ec37286e91286 0xe141e282dd09ca) (w 0x10641cf8231088a 0xf6c0d1839f0dee 0x14c00580dd0006 0x5c00681c50042))))) (q (q (q (q (w 0x65c0d14033805e 0xd601080530016 0x1f4405f88070355 0x2d2c1b88097029a) (w 0x1c4c4c8805f00c2 0x1d9c16d8787132a 0x45c03184a30ec6 0xd445783d50832)) (q (w 0xbc019852109b6 0x7140108053003e 0xbe12d8017001a 0x1bda019c0530339) (w 0xd61ea839f0dca 0x56425b81610189 0xb6c28f8a3111fe 0x261c4a1889f022e))) (q (q (w 0x22f41288879006a 0xe7c05280291216 0x5c47188d107aa 0x1784478800b04f6) (w 0x96c01780530042 0x27e420a8872805f 0xd61eb839f04a2 0x103436280150f21)) (q (w 0x23e4099814f0e72 0xd448886150b4a 0x22dc1fc813b07ae 0x561cf827b0052) (w 0xd62d2803910e1 0x2ec062801913dd 0x94401a813b07f2 0xbc01b8033002a)))) (q (q (q (w 0x14005801f0042 0xbc02a802f0016 0x242c01c81d4800b 0x238c46888bd0052) (w 0x2c00b8053000a 0x562d2800a800b 0x227c37e83710829 0x21cc00a88f905c2)) (q (w 0x2c12884190052 0x34019803d04f6 0x8c4384015802e 0x119c00582510b4a) (w 0x106400a85c505fa 0x34019839f007a 0x1c740e94019802e 0x227c222844b0a52))) (q (q (w 0x6417081f10992 0x9ec00a82fd00da 0xe7c00180050aba 0x5c006803d0832) (w 0x6840e240158066 0x140058017002a 0x5c00a81c500aa 0x661c6847c802b)) (q (w 0x1714128804f10d1 0x541cf8029116e 0xcc0f0803d0832 0xeac0058017001a) (w 0x6ba00ac0050016 0x2c0d081c307aa 0x5400b800d000a 0x21a002c25d04b6)))))) (q (q (q (q (q (w 0x2e2b5856d06ea 0x15ac2b683790431 0x5605a887e801b 0x21f200bc0b511ed) (w 0x440aa401f8062 0x8e00888d68043 0xbe08d814713bd 0x73a018c005030d)) (q (w 0x141214033800a 0x104416a8114806b 0x144240809b011a 0x250c1ef844d0ffa) (w 0x26443a5894f0e9a 0x5201bc5d70eaa 0xf40a8401584b2 0x11e12c88d28077))) (q (q (w 0x8ea024c0050471 0x14058404f800a 0x166002823c80a7 0x47a02dc00503b1) (w 0x141294061800a 0x196002827c80c7 0x8d2033c0051361 0x140394069800a)) (q (w 0x1b600281b480d7 0x72037c0050159 0x14076401d800a 0x1ce002815c80e3) (w 0x55a00dc0050035 0x140d94077800a 0x10e002804280f3 0x1dfa03dc00502bd)))) (q (q (q (w 0x1406a4081800a 0x19e03388be800b 0xd2a042c17f1249 0x234a01dc0b70076) (w 0x5c47940238046 0x239400888e8802f 0xfc406f8042810f 0x17c0cf819a8087)) (q (w 0x1fe093807e8117 0x8605b80210075 0xee2db85c310f5 0x23612c863d01ad) (w 0x2360468b710f79 0x23e2f9888b0289 0x246018811311a5 0x24204ac03111a5))) (q (q (w 0x1aa048c28d0192 0x253c047809780b2 0x224c0e685cd0e96 0x244049803b04b2) (w 0x4a2047c57f006a 0x165c3c74093824a 0xf8445084810dfa 0x23cc20c805a8133)) (q (w 0x16c088809880b7 0xec04888bf0126 0x23cc43d829b1202 0xa3a02dc035011e) (w 0x32402d408f80f2 0x1cc16c405b851a 0x26613f82548123 0x240202dc03300b5))))) (q (q (q (w 0x27e01a809b84b2 0x16c12c80e90129 0x1b3400c89788143 0x14414f8167005e) (w 0x2244a089cf1322 0xa5428a85411286 0xacc3a6874b0eaa 0x137425085cd15aa)) (q (w 0xf742eb844d0b82 0xae01580008033 0xac017c0311191 0xc00c88710036) (w 0xdc5c84019806a 0x29a015c3dd0b82 0x23240d4801b0df6 0xd422688f910e2))) (q (w 0xd41dd81a6806f 0x2a5415e840680a3 0x178422685c1018e 0x29c457408987ba) (w 0xac04481a90df6 0xf7401b844d0036 0xc00c803100a2 0x33)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,67),(2,131956496588945),(3,9408979020254495383767),(4,74959230559257430262980681),(5,7464322918785186486599476400980072),(6,500914421684394363645333125108622640562234),(7,7047507517102942650408),(8,17114497145),(9,1013428677843853352),(10,12214845561),(11,136354475262048),(12,314474553374966069314216968232),(13,1499169),(14,126035128889805807987368009),(15,117659959001142),(16,963886876946563157),(17,136353669955668),(18,1044931881714384936),(19,139104932757588),(20,2040039),(22,1753174),(23,15301640276),(24,213),(25,249),(26,229),(28,463926292795531337),(29,136351656697975),(30,8322211925),(31,9150598488138068394000),(32,9371981942711529709673),(33,9150598488684133023784),(35,136353669611575),(36,11611119749),(37,9408879905323732836392),(38,1071984270166900942),(39,12617810068),(41,1220741),(42,1843241),(43,67299306957264459480380537973057519647),(44,253),(45,15033426006),(46,9195003944),(47,9731907624),(48,12685000861),(49,1015892),(50,118757994406021),(51,983112),(52,37783396506503286492831773),(53,2064508),(54,1032479775533247790653750550596),(55,1286293),(56,77077138351538798964408465),(57,11074052136),(58,9150666049822886010953),(59,11611185192),(60,12617556008),(61,1085495065156059176),(62,285881050824717964453704521780609528907154425010208829),(63,11806425148020893130769),(64,1315075283132653589),(65,123703179010133),(66,138546787582048),(67,1117010369560166486),(69,788221205261983784),(70,940910601333929532023890747484),(71,118210117550120),(72,1044931879701094440),(73,1117010913141727265),(74,16643981396),(75,124),(76,2535603288354815978322932972199965),(77,136354743484471),(78,13134550211474074664996),(79,16643817527),(80,1117015861413814327),(90,2089081),(92,10671431720),(98,1499268),(101,9445881510103208362199),(103,4685981957011966451797),(112,12483674284),(113,943345977305908542641271349321),(116,572010484829167671),(124,3166850113202627131669033295454389267786342420),(127,9408974511706595901630),(131,309519165702405850142901272593),(132,105015642783903),(135,12986944727638820331537),(138,277332120254960645426268094510),(145,116556286443604),(155,9150598488138068492316),(165,1711436585126076507),(167,309519165702405864438230564937),(184,10847144907794660253702),(185,132506789404712),(186,127005338427432),(187,136350113235064),(188,127005875298344),(189,127004801294376),(192,1116993323573215352),(197,132503030603816),(198,314474553079768621790251360329),(200,15975389308679251820561),(201,128104313167912),(202,1085494515534463016),(203,37783101291044113534853193),(204,1720444884832075831),(214,963886880704634976),(221,812120101642985617424204243012),(227,972865490375450664),(228,1030000268824805644656580304964),(229,103366404595866019775832071),(235,77078319244940828349309135),(238,136905372737751),(239,125358754791478),(240,15033172055),(243,14093884496544902029359),(244,13503521126143398363185),(246,38387896309796549945917471),(250,140200551833772),(252,38388006967745192753856543),(255,131402243891334),(258,21103786612797840941451959653362057278),(263,1531277205459083332),(270,1148550411634614487),(281,29319845722928921511911455),(299,37783101291044111924101137),(304,9298199461219823001693),(326,16644751446),(331,37783285731459403904360480),(338,9372063005857702142037),(341,136351723749406),(348,108203546837467422882717769),(353,13134550210374361554989),(371,136354744156260),(381,136353871331448),(388,116560514547796),(404,15053020595190753755202),(414,126035128889805808591347785),(421,1139547059529613432),(427,933445177517486532621052477519),(428,13872496543863264813144),(431,119688268305299409180672066),(440,12986944727638753320991),(516,136903425425449),(631,16644489257),(675,13503584177088541343790),(676,13503584176538181550126),(679,107599010100150317097787465),(690,117661972242521),(795,126035128795223068785541180),(798,1135007172124975158),(804,314474552895283167754157989920),(811,3547421),(816,3219749),(820,3350821),(822,3252519),(835,14499618272979467206722),(851,3547457),(862,14093884498192089202719),(866,13577366650332836864017),(905,3449189),(998,2576175540340953888138649257287712),(1074,1491011),(1097,1026920778719633462),(1099,1026937271394050132),(1176,1008923978503233625),(1185,3416445),(1189,309517654471344368206515503124),(1191,3383679),(1196,12617964806319058239543),(1219,3416405),(1224,3514721),(1242,15348127969073642995744),(1261,309521886228262385869476298788),(1304,102762421323925919114084425),(1359,62870636594536924620849285),(1375,14020097521898996146236),(1378,2535603290470878943056945564057636),(1399,1720444884831887391),(1400,136351723749462),(1402,14020088501504192159789),(1407,108203214755541699464142895),(1456,76170738896019683243917379),(1469,1720444885033271351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1704018829711a5 0x6443d801b089a 0x66050805b012e 0x16c015c03d00c5) (w 0x660198018806f 0x3a40f682ab10f5 0x97c469841907aa 0xc42eb805b0b82)) (q (w 0x660198019006e 0x264455f814b00f9 0x1d541ab8943129e 0xd64275874d0e96) (w 0x178422685c116c2 0x14601a85210bae 0x1f602380cf013d 0xeec1ea893111a5))) (q (q (w 0x21ec00d86488113 0x157c324409f91a6 0x21c400d80010f9a 0x11342e089011192) (w 0x27a00dc03500fa 0x22400d852100a2 0x113401b803100fa 0x66019801900b6)) (q (w 0x6600c81e100b5 0x77c01a80330135 0xba00dc03511b6 0xd400d80190106) (w 0x6c01989008037 0xd4449402f806a 0xfc400940378192 0x14600c801380aa)))) (q (q (q (w 0x21a4034803110d5 0x16e03582590f4a 0x3e419486690101 0x128404e854f0586) (w 0x704040406984fe 0x1cb4562894b0cc2 0x4540f485290a9e 0x79c231845b00d2)) (q (w 0x1c4c1658b7b0332 0x1d8c3538657129e 0xb8404687690eba 0x9fc0338095084a) (w 0x1ef443d811d0542 0xec02d89150fc6 0xbc028801900aa 0x16403585d70006))) (q (q (w 0xcc14680c30192 0xc12c80368007 0xbec02e8090806f 0x1da435382cb0406) (w 0xa8404a8425011a 0x1ac13f87e3023a 0x1643de80c30192 0x136400c80550086)) (q (w 0x640ee8003006e 0x237426f88b0806f 0xc01b828d0052 0x96443c4003805e) (w 0xa600188e30192 0xc0148033123d 0xa603c81768007 0xa9201bc0b90329))))) (q (q (q (q (w 0xee00180190be6 0xde014803700c1 0x602028c4250131 0x7a024c1090092) (w 0x7e1dd803d008e 0x243401b8051026d 0xe7c00483d70072 0x6b42eb88d300ce)) (q (w 0xbc23d8031003e 0x6402a80030776 0xac00140098066 0x2bbc06087d2803f) (w 0x15942e6874b129e 0x17041dd8083112e 0xd42eb80190006 0x234c060803a805f))) (q (q (w 0xc4004801f005e 0xc446840098066 0xc00c891f0106 0x71a001c0330012) (w 0x1e0a004c2fb00a6 0x1da4353807f000a 0x18f43e58abf0542 0xc2ae88710f4a)) (q (w 0xd42f080190186 0x1e5c0c88768803f 0x9fc08e813d157e 0x24043de87e30012) (w 0x25c00f82590536 0xc00983f10186 0x32401a801900aa 0x22a009c033005a)))) (q (q (q (w 0x1cc007401f829a 0x640418062805b 0xc40d6402f8026 0x6400983bb08f6) (w 0x1e413681f8806f 0xc406083090fa6 0x20c00180370036 0x6402a802f0026)) (q (w 0x21401388d28037 0x4c00c847b007a 0x7c01f40278036 0x18436289db02ea) (w 0xa4486873904da 0xa941eb8205003a 0xeec00c85f3117e 0x24542eb88650026))) (q (q (w 0x148443d829b11a6 0x9c001801b1202 0x63200fc0350062 0x4dc21288bf07ae) (w 0x6448088d3003e 0x6c00983bb0006 0xcc01a8031004e 0x4a00fc01900aa)) (q (w 0x1243f140278056 0x5e412782910d7a 0x1dbc09b82b9121a 0x53c00e84250e3a) (w 0x234c1cf88bf07ae 0x4c1dd80190062 0x9c00d8901003e 0x6402a80350006)))))) (q (q (q (q (q (w 0xd417340038066 0x5600180148027 0x121c1ba8a9f05f5 0x2bd200cc0930272) (w 0x8542a3852b01c6 0xb2c342873315fe 0x30c3f1829900ae 0x1ef413f812b090e)) (q (w 0x1e5c0c5805f0032 0x1bf438e81bb021e 0x247c03686a10d76 0x65c20c82e107c2) (w 0x22fc26f80310046 0x2454009809710ca 0x5443d85c711ca 0x185c06540198006))) (q (q (w 0x8c1708257123e 0x4f43cb88bf0062 0x6400b83f10012 0x12e400a892711ca) (w 0x260018013012e 0x400cc0310045 0xc004801309ba 0xc401c80228037)) (q (w 0x6c0048013117e 0x32404340098006 0x2009c0030062 0xc401180110082) (w 0xd400484b90026 0x32400440018006 0x260018031010e 0x244808039117d)))) (q (q (q (w 0xc00080310046 0x12c0384001806a 0x239403c82fa8013 0x17c08787968027) (w 0x18431b81950dfa 0xf84170801304da 0x2404018812304c2 0x5c02c8925117e)) (q (w 0x243449388e5043a 0x4e01a80030002 0x87400b83e10031 0x660018927117e) (w 0x3fc0bd8265011d 0x65403d802501c2 0x1e5c221805f0316 0x18dc37e810f0902))) (q (q (w 0x64018812305c2 0x1ef413f812b083e 0x22fc02c89250026 0x24040b9821d002e) (w 0x23944938001121a 0x26d2009c0350006 0x24c4928261067a 0x247c1c2890100b2)) (q (w 0x4c45f812307c2 0xd44728001121a 0x41a00cc0150062 0x1e5c14c811d04fe) (w 0x143f18925084a 0x30c00381230f7a 0x6400b80310086 0x249c4808013123e))))) (q (q (q (q (w 0x2394000890d10f6 0x1601a8003002a 0x1e5c09a806502ed 0x28c44c386fd021e) (w 0x1f8c48088bf07f6 0xeec01084190466 0xe7c43d847b0112 0x1400080310246)) (q (w 0x1e01a8003002a 0x5cc2a581d70099 0x1c4798927121a 0xeec018834b0002) (w 0xc01a8015000a 0x2c02281fe8027 0x64c26b400b8a6a 0x8bc0064017809e))) (q (q (w 0x78c0b885490496 0x2c266801700c2 0x1f8c14c895905ee 0x4ec3cb805f0012) (w 0x1b14336872d00de 0xd7c34387bd0396 0x109434a86e50e72 0x72420684130842)) (q (w 0x2454432814f003a 0x21ec2e48927121a 0x14841cf800711e6 0xf5c1dd8021123e) (w 0xb840098075000a 0xc40918901117e 0xd40018001002a 0xc05a8910800b)))) (q (q (q (w 0x1740168078800f 0x1c0bc824f018a 0x1e2003c0050002 0x1dc062805d001e) (w 0x24340bc824f03ea 0x40028007124e 0x13bc000c0330006 0xc42048022800b)) (q (w 0x249a003c0030002 0xe001800104be 0xc0088af10009 0x4445f40098062) (w 0xaaa005c0310006 0x10644c386fd06e2 0x14004803d041e 0x23cc005890105c2))) (w 0xc400380030022 0xcc0008055006a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h75 h76 h100 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,(R u37 Z2285 37),Z3257⟩,⟨⟨Z400,(R Z4079 u100 100),Z400,Z400⟩,Z1519,(R Z2458 u64 64),Z3546⟩,⟨⟨Z719,Z4145,Z719,Z719⟩,Z1775,Z2678,Z3761⟩,⟨Z983,Z2023,Z2906,Z3901⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1224,Z2346,(R Z3313 u96 96)⟩,⟨⟨Z479,Z4096,Z479,Z479⟩,(R u32 Z1563 32),(R u57 Z2490 57),Z3615⟩,⟨⟨(R u32 Z785 32),Z4163,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1842,Z2764,Z3789⟩,⟨(R Z1040 u92 92),(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1305,Z2376,Z3341⟩,⟨⟨(R u76 (R u75 Z544 75) 76),(R Z4112 u100 100),(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u32 Z1609 32),Z2618,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z2823,Z3832⟩,⟨(R u21 Z1077 21),(R Z2192 u11 11),(R u57 Z3011 57),Z3960⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R u21 Z1449 21),Z2401,Z3489⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1726,Z2651,Z3715⟩,⟨Z925,(R u37 Z1971 37),Z2862,Z3875⟩,⟨(R u85 Z1112 85),Z2234,Z3158,Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1196 32),(R u101 Z2317 101),(R Z3261 u125 125)⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,Z1543,Z2462,Z3560⟩,⟨⟨(R Z745 u11 11),Z4149,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1808,Z2686,Z3769⟩,⟨(R u28 Z991 28),Z2030,Z2910,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1232 u96 96),Z2353,Z3318⟩,⟨⟨(R u76 Z489 76),Z4100,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1573,Z2551,Z3620⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,(R u37 (R Z1888 u5 5) 37),Z2770,Z3811⟩,⟨(R u21 Z1057 21),Z2130,(R u122 (R u121 Z2976 121) 122),Z3948⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4036,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1341,Z2386,Z3418⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4116,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,(R u32 (R u28 Z1618 28) 32),Z2630,Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),Z1931,Z2832,Z3854⟩,⟨(R u21 Z1081 21),(R Z2196 u11 11),(R u57 Z3015 57),Z3964⟩⟩,⟨⟨⟨Z285,(R Z4053 u100 100),Z285,Z285⟩,(R u85 Z1487 85),Z2409,Z3496⟩,⟨⟨(R Z643 u5 5),Z4132,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1732,Z2657,Z3721⟩,⟨Z936,(R u101 Z1986 101),Z2878,Z3879⟩,⟨(R u21 Z1133 21),Z2250,(R (R Z3181 u58 58) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1200 32),Z2332,Z3293⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4087,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1553,Z2473,Z3569⟩,⟨⟨(R u75 Z761 75),Z4153,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1819,(R Z2699 u100 100),Z3776⟩,⟨Z1016,Z2046,(R u57 Z2921 57),Z3911⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,(R u57 Z1251 57),Z2359,Z3325⟩,⟨⟨(R u76 Z499 76),(R Z4104 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1596,(R Z2565 u58 58),Z3644⟩,⟨Z805,(R u101 Z1892 101),Z2802,Z3823⟩,⟨(R u85 Z1064 85),(R Z2140 u58 58),(R u122 (R u121 Z2980 121) 122),Z3952⟩⟩,⟨⟨⟨Z160,Z4040,Z160,Z160⟩,(R u32 (R u28 Z1395 28) 32),Z2390,Z3447⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4120,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2643 u113 113),Z3689⟩,⟨Z901,(R u101 Z1941 101),Z2841,Z3861⟩,⟨(R u85 Z1103 85),(R (R Z2217 u105 105) u123 123),(R u122 Z3090 122),(R Z3969 u100 100)⟩⟩,⟨⟨⟨Z291,Z4057,Z291,Z291⟩,(R u32 Z1504 32),Z2415,Z3505⟩,⟨⟨(R Z670 u69 69),Z4137,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1756,Z2661,Z3737⟩,⟨Z959,(R u101 Z1997 101),(R Z2884 u64 64),Z3883⟩,⟨(R u85 Z1156 85),(R u76 Z2256 76),(R Z3208 u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1215,Z2341,Z3301⟩,⟨⟨Z466,Z4091,Z466,Z466⟩,(R u32 Z1559 32),Z2484,Z3591⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1829,(R u37 (R u21 Z2720 21) 37),Z3783⟩,⟨Z1034,Z2057,(R u57 Z2925 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1294,Z2369,Z3333⟩,⟨⟨(R u76 (R u75 Z539 75) 76),(R Z4108 u100 100),(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R Z1600 u96 96),Z2594,Z3652⟩,⟨(R u76 Z814 76),(R u101 Z1898 101),Z2812,Z3827⟩,⟨(R u85 Z1069 85),(R Z2165 u105 105),(R u57 Z3001 57),Z3956⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4044,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 (R u28 Z1401 28) 32),Z2395,Z3460⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4124,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2647,Z3708⟩,⟨Z921,(R u37 Z1961 37),Z2855,Z3866⟩,⟨(R u85 Z1107 85),Z2226,(R u57 Z3111 57),Z3973⟩⟩,⟨⟨⟨Z309,Z4061,Z309,Z309⟩,(R u32 Z1512 32),Z2430,Z3521⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1770,Z2666,Z3756⟩,⟨Z971,Z2017,Z2891,Z3896⟩,⟨(R u85 Z1167 85),(R u76 Z2268 76),(R Z3234 u64 64),(R Z3993 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3998,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,Z2299,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4080 u100 100),Z401,Z401⟩,Z1520,(R Z2459 u64 64),Z3547⟩,⟨⟨Z720,Z4146,Z720,Z720⟩,Z1782,Z2680,Z3762⟩,⟨Z985,Z2025,Z2907,Z3902⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1227,Z2347,(R Z3315 u96 96)⟩,⟨⟨(R Z480 u12 12),Z4097,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1569,Z2511,Z3617⟩,⟨⟨Z786,Z4164,Z786,Z786⟩,Z1843,Z2765,Z3791⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),(R u122 (R u121 Z2973 121) 122),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1313 u58 58),Z2382,Z3345⟩,⟨⟨(R u76 (R u75 Z545 75) 76),(R Z4113 u100 100),(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,(R u32 (R u28 Z1611 28) 32),Z2619,Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z2824,Z3833⟩,⟨(R u21 Z1078 21),(R Z2193 u11 11),(R u57 Z3012 57),Z3961⟩⟩,⟨⟨⟨Z261,Z4049,Z261,Z261⟩,Z1470,Z2402,Z3491⟩,⟨⟨Z630,Z4129,Z630,Z630⟩,Z1727,Z2652,Z3716⟩,⟨Z926,(R u37 Z1972 37),Z2863,Z3876⟩,⟨Z1129,Z2235,Z3166,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1197 32),(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z406,Z4084,Z406,Z406⟩,Z1546,Z2464,Z3563⟩,⟨⟨(R Z747 u11 11),Z4150,(R Z747 u11 11),(R Z747 u11 11)⟩,(R Z1813 u100 100),Z2688,Z3773⟩,⟨Z992,Z2031,Z2911,Z3908⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1239 57),Z2354,Z3319⟩,⟨⟨(R u76 Z496 76),Z4101,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1591,Z2560,Z3632⟩,⟨(R u32 Z793 32),(R u101 Z1889 101),Z2771,Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2132,(R u122 (R u121 Z2977 121) 122),(R Z3949 u100 100)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4037,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R Z1367 u11 11),Z2387,Z3420⟩,⟨⟨(R u75 Z550 75),Z4117,(R u75 Z550 75),(R u75 Z550 75)⟩,(R (R u32 Z1630 32) u64 64),Z2639,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1933 101),Z2837,Z3858⟩,⟨(R u21 Z1082 21),Z2201,Z3052,Z3965⟩⟩,⟨⟨⟨Z286,Z4054,Z286,Z286⟩,(R (R Z1496 u89 89) u125 125),Z2411,Z3500⟩,⟨⟨Z645,Z4133,Z645,Z645⟩,Z1734,Z2658,Z3722⟩,⟨Z945,(R u101 Z1987 101),(R Z2880 u64 64),Z3880⟩,⟨(R u21 Z1142 21),Z2252,(R Z3183 u58 58),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1202 32),Z2335,Z3295⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1556 32),Z2475,Z3570⟩,⟨⟨(R u75 Z762 75),Z4155,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1820,(R u37 (R u21 Z2710 21) 37),Z3778⟩,⟨Z1019,Z2047,(R u57 Z2922 57),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1256,Z2362,Z3327⟩,⟨⟨(R u76 Z500 76),(R Z4105 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1597,(R Z2566 u58 58),Z3645⟩,⟨Z807,(R u101 Z1894 101),Z2804,Z3824⟩,⟨(R u85 Z1065 85),(R Z2141 u58 58),(R u122 (R u121 Z2981 121) 122),Z3953⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4041,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u28 Z1396 28),Z2391,Z3449⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z4121,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u113 113) u123 123),Z3690⟩,⟨Z903,Z1958,Z2849,Z3862⟩,⟨(R u85 Z1104 85),Z2223,Z3095,Z3970⟩⟩,⟨⟨⟨Z300,Z4058,Z300,Z300⟩,Z1507,Z2416,Z3506⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,(R Z1759 u100 100),Z2662,Z3742⟩,⟨Z967,(R u101 Z2000 101),(R Z2885 u64 64),Z3884⟩,⟨(R u85 Z1157 85),(R u76 Z2259 76),Z3211,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1218,Z2342,Z3302⟩,⟨⟨Z469,Z4093,Z469,Z469⟩,(R u32 Z1560 32),Z2485,Z3596⟩,⟨⟨Z779,Z4159,Z779,Z779⟩,Z1830,(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨(R Z1036 u92 92),(R Z2058 u100 100),(R u57 Z2926 57),Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,Z2370,Z3335⟩,⟨⟨(R u76 (R u75 Z541 75) 76),(R Z4109 u100 100),(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R Z1603 u96 96),Z2600,Z3653⟩,⟨(R u76 Z816 76),(R u101 Z1901 101),Z2813,Z3828⟩,⟨(R u85 Z1073 85),Z2170,(R u57 Z3002 57),Z3957⟩⟩,⟨⟨⟨Z179,Z4045,Z179,Z179⟩,(R u32 (R u28 Z1405 28) 32),Z2398,Z3462⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4125,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,Z1712,Z2648,Z3710⟩,⟨Z922,(R u37 Z1962 37),Z2856,Z3868⟩,⟨(R u85 Z1108 85),Z2228,(R u57 Z3112 57),Z3974⟩⟩,⟨⟨⟨Z334,Z4062,Z334,Z334⟩,(R u32 Z1513 32),Z2435,Z3522⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,Z1771,Z2667,Z3758⟩,⟨Z972,Z2019,Z2894,Z3897⟩,⟨(R u85 Z1168 85),(R Z2270 u100 100),(R Z3235 u64 64),(R Z3994 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1191 32),(R u101 Z2304 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z403,Z4081,Z403,Z403⟩,Z1532,(R Z2460 u64 64),Z3550⟩,⟨⟨Z723,Z4147,Z723,Z723⟩,Z1785,Z2682,Z3763⟩,⟨Z988,Z2028,Z2908,Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1229 u96 96),Z2348,(R Z3316 u96 96)⟩,⟨⟨(R u76 Z486 76),Z4098,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1571,Z2541,Z3618⟩,⟨⟨(R u32 Z787 32),Z4165,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1844,Z2767,Z3797⟩,⟨(R u21 Z1048 21),(R u57 Z2080 57),(R u122 (R u121 Z2974 121) 122),Z3945⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4033,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u122 Z1332 122),Z2383,Z3351⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z4114,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,(R u32 (R u28 Z1612 28) 32),Z2626,Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z2829,Z3835⟩,⟨(R u21 Z1079 21),(R Z2194 u11 11),(R u57 Z3013 57),Z3962⟩⟩,⟨⟨⟨Z262,Z4051,Z262,Z262⟩,(R u85 Z1475 85),Z2404,Z3493⟩,⟨⟨(R Z639 u5 5),Z4130,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1728,Z2653,Z3718⟩,⟨Z932,(R u37 Z1974 37),Z2869,Z3877⟩,⟨(R u21 Z1130 21),Z2237,(R (R Z3179 u58 58) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1198,Z2329,Z3291⟩,⟨⟨(R u1 Z411 1),Z4085,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1548 u96 96),Z2467,Z3564⟩,⟨⟨(R Z749 u11 11),Z4151,(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1814 u100 100),Z2691,Z3774⟩,⟨(R u28 Z1000 28),Z2034,(R u57 Z2919 57),Z3909⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1242 57),Z2356,Z3321⟩,⟨⟨(R u76 Z497 76),Z4102,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1592,(R Z2562 u58 58),Z3635⟩,⟨(R u32 Z797 32),(R u101 Z1890 101),Z2776,Z3820⟩,⟨(R u85 Z1060 85),Z2135,(R u122 (R u121 Z2978 121) 122),Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u75 Z1384 75),Z2388,Z3445⟩,⟨⟨(R u75 Z555 75),Z4118,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1659,(R (R Z2641 u113 113) u123 123),Z3670⟩,⟨Z883,(R u101 Z1934 101),Z2839,Z3859⟩,⟨(R u21 Z1083 21),(R u75 Z2205 75),(R (R Z3073 u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1500,Z2413,Z3501⟩,⟨⟨Z647,Z4134,Z647,Z647⟩,Z1735,Z2659,Z3724⟩,⟨Z955,(R u101 Z1995 101),(R Z2881 u64 64),Z3881⟩,⟨(R u21 Z1144 21),(R u76 Z2253 76),(R (R Z3184 u58 58) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1205,Z2336,Z3296⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4089,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u32 Z1557 32),Z2482,Z3574⟩,⟨⟨(R u75 Z767 75),Z4156,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1821,(R u37 (R u21 Z2716 21) 37),Z3780⟩,⟨Z1021,Z2051,(R u57 Z2923 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4025,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,Z2366,Z3328⟩,⟨⟨Z502,(R Z4106 u100 100),Z502,Z502⟩,Z1598,(R Z2567 u58 58),Z3647⟩,⟨(R u76 Z808 76),(R u101 Z1895 101),Z2806,Z3825⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),(R u122 (R u121 Z2982 121) 122),Z3954⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4042,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u28 Z1398 28),Z2392,Z3454⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4122,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3694⟩,⟨Z904,(R u37 Z1959 37),Z2850,Z3863⟩,⟨(R u85 Z1105 85),Z2224,(R (R Z3103 u92 92) u123 123),Z3971⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,Z1510,Z2418,Z3517⟩,⟨⟨Z677,Z4139,Z677,Z677⟩,(R Z1761 u100 100),Z2663,Z3746⟩,⟨Z969,Z2011,Z2888,Z3885⟩,⟨(R u85 Z1158 85),(R u76 Z2262 76),(R Z3232 u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,Z1220,Z2343,Z3304⟩,⟨⟨Z477,Z4094,Z477,Z477⟩,(R u32 Z1561 32),Z2486,Z3613⟩,⟨⟨(R u32 Z780 32),Z4161,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1837,(R u101 (R u85 Z2742 85) 101),Z3786⟩,⟨(R Z1037 u92 92),(R Z2060 u100 100),(R u57 Z2927 57),Z3941⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4029,(R Z113 u11 11),(R Z113 u11 11)⟩,(R u28 Z1300 28),Z2371,Z3337⟩,⟨⟨(R u76 (R u75 Z542 75) 76),(R Z4110 u100 100),(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u32 (R u28 Z1607 28) 32),Z2615,Z3654⟩,⟨(R u76 Z821 76),(R u101 (R Z1904 u69 69) 101),Z2814,Z3829⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2175,(R u57 Z3003 57),Z3958⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4046,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u32 (R u28 Z1407 28) 32),Z2399,Z3463⟩,⟨⟨Z619,Z4126,Z619,Z619⟩,Z1723,Z2649,Z3712⟩,⟨Z923,(R u37 Z1969 37),Z2859,Z3873⟩,⟨(R u85 Z1110 85),Z2229,(R u57 Z3117 57),Z3975⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4063,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1515 32),(R Z2456 u64 64),Z3524⟩,⟨⟨Z698,Z4143,Z698,Z698⟩,Z1773,Z2673,Z3759⟩,⟨Z980,Z2020,Z2901,Z3899⟩,⟨(R u85 Z1170 85),Z2276,(R Z3236 u64 64),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4000,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1192,(R u101 Z2311 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z404,Z4082,Z404,Z404⟩,Z1536,(R Z2461 u64 64),Z3559⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,Z1788,Z2684,Z3764⟩,⟨Z989,Z2029,Z2909,(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1230 u96 96),Z2349,Z3317⟩,⟨⟨(R u76 Z488 76),Z4099,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1572,Z2547,Z3619⟩,⟨⟨(R u32 Z791 32),Z4166,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 Z1880 37),Z2768,Z3810⟩,⟨(R u21 Z1052 21),Z2117,(R u122 (R u121 Z2975 121) 122),Z3947⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1335 u89 89) u92 92),Z2385,Z3412⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4115,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,(R u32 (R u28 Z1617 28) 32),Z2627,Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z2830,Z3840⟩,⟨(R u21 Z1080 21),(R Z2195 u11 11),(R u57 Z3014 57),Z3963⟩⟩,⟨⟨⟨Z284,Z4052,Z284,Z284⟩,(R u85 Z1481 85),Z2406,Z3495⟩,⟨⟨(R Z640 u5 5),Z4131,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1729,Z2655,Z3719⟩,⟨Z934,(R u101 Z1985 101),Z2875,Z3878⟩,⟨(R u21 Z1131 21),Z2240,(R (R Z3180 u58 58) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1199 32),Z2330,Z3292⟩,⟨⟨(R u1 Z414 1),Z4086,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1550 u96 96),Z2471,Z3566⟩,⟨⟨(R u75 Z756 75),Z4152,(R u75 Z756 75),(R u75 Z756 75)⟩,(R Z1815 u100 100),(R Z2694 u100 100),Z3775⟩,⟨(R u28 Z1003 28),Z2045,(R u57 Z2920 57),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1248 57),Z2358,Z3322⟩,⟨⟨(R u76 Z498 76),(R Z4103 u100 100),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1595,(R Z2563 u58 58),Z3641⟩,⟨(R u76 Z804 76),(R u101 Z1891 101),Z2777,Z3822⟩,⟨(R u85 Z1062 85),(R Z2138 u58 58),(R u122 (R u121 Z2979 121) 122),Z3951⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2389,Z3446⟩,⟨⟨(R u75 Z557 75),Z4119,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3672⟩,⟨Z898,(R u101 Z1936 101),Z2840,Z3860⟩,⟨(R u21 Z1085 21),(R u75 Z2214 75),(R u122 Z3089 122),Z3968⟩⟩,⟨⟨⟨Z290,Z4056,Z290,Z290⟩,(R u32 Z1501 32),Z2414,Z3503⟩,⟨⟨(R Z665 u69 69),Z4136,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1737,Z2660,Z3735⟩,⟨Z957,(R u101 Z1996 101),Z2882,Z3882⟩,⟨(R u21 Z1145 21),Z2255,Z3200,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,Z2340,Z3298⟩,⟨⟨Z459,Z4090,Z459,Z459⟩,(R u32 Z1558 32),Z2483,Z3579⟩,⟨⟨(R u75 Z769 75),Z4157,(R u75 Z769 75),(R u75 Z769 75)⟩,Z1824,(R u37 (R u21 Z2719 21) 37),Z3782⟩,⟨Z1022,Z2052,(R u57 Z2924 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4026,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u28 Z1290 28),Z2368,Z3331⟩,⟨⟨Z504,(R Z4107 u100 100),Z504,Z504⟩,Z1599,(R Z2590 u113 113),Z3651⟩,⟨(R u76 Z810 76),(R u101 Z1896 101),Z2811,Z3826⟩,⟨(R u85 Z1068 85),(R Z2143 u58 58),(R u57 Z3000 57),Z3955⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4043,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u32 (R u28 Z1399 28) 32),Z2394,Z3458⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z4123,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2646 u113 113) u123 123),Z3707⟩,⟨Z920,(R u37 Z1960 37),Z2851,Z3864⟩,⟨(R u85 Z1106 85),Z2225,(R u57 Z3106 57),Z3972⟩⟩,⟨⟨⟨Z308,Z4060,Z308,Z308⟩,(R u32 Z1511 32),Z2425,Z3519⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,Z1765,Z2664,Z3752⟩,⟨Z970,Z2016,Z2889,Z3886⟩,⟨(R u85 Z1166 85),(R u76 Z2265 76),(R Z3233 u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1221,Z2345,Z3307⟩,⟨⟨Z478,Z4095,Z478,Z478⟩,(R u32 Z1562 32),Z2487,Z3614⟩,⟨⟨Z781,Z4162,Z781,Z781⟩,Z1839,Z2753,Z3787⟩,⟨(R Z1039 u92 92),(R u57 Z2067 57),(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4030,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u28 Z1302 28),Z2374,Z3339⟩,⟨⟨(R u76 (R u75 Z543 75) 76),(R Z4111 u100 100),(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u32 Z1608 32),Z2616,Z3656⟩,⟨Z830,(R u37 Z1907 37),Z2815,Z3830⟩,⟨Z1076,Z2191,(R u57 Z3010 57),Z3959⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4047,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u32 (R u28 Z1412 28) 32),Z2400,Z3467⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,Z1724,Z2650,Z3713⟩,⟨Z924,(R u37 Z1970 37),Z2860,Z3874⟩,⟨(R u85 Z1111 85),Z2231,(R u57 Z3118 57),Z3976⟩⟩,⟨⟨⟨Z391,Z4064,Z391,Z391⟩,(R u32 Z1516 32),Z2457,Z3525⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,Z1774,Z2677,Z3760⟩,⟨Z982,Z2022,Z2903,Z3900⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3246,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
