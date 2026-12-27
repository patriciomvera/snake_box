import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2743821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214403126) (lf 57349) (lf 57349)) (lf 3691405331) (lf 6376054807) (lf 16443547861)) (node (node (lf 10537312403) (lf 14362173526) (lf 10537312403) (lf 10537312403)) (lf 16845889723) (lf 123710025162959) (lf 9445881521099733975230)) (node (lf 29140078370853) (lf 140200551833775) (lf 7584161895) (lf 3285391)) (node (lf 1532079) (lf 1925339) (lf 140203907735727) (lf 12080021539))) (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 6936804533563976614036) (lf 6376104027) (lf 17114783927)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 68723839311901) (lf 17248821471) (lf 3187075)) (node (lf 125906229436549) (lf 17248559295) (lf 132506789404841) (lf 117657408552976)) (node (lf 15906218149) (lf 6376005711) (lf 141303419363565) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 15301640259) (lf 9597689991) (lf 9597689991)) (lf 1107986675685277862) (lf 68725718556749) (lf 2072701)) (node (lf 10537361557) (lf 139100905971885) (lf 4280131071041755185188) (lf 3211559)) (node (lf 100617059377319) (lf 55530236715013) (lf 68727060930637) (lf 13087506460)) (node (lf 12819226791) (lf 62127843385361) (lf 811059) (lf 105564391079976))) (node (node (node (lf 783713206245908614) (lf 1925192) (lf 783713206245908614) (lf 783713206245908614)) (lf 12416639157) (lf 8265136760400524181660) (lf 9445872513899808129212)) (node (lf 15100780689) (lf 34638576148511) (lf 4353900032388126785574) (lf 3195211)) (node (lf 3837174995301750325284) (lf 127008023109831) (lf 9298240007368015970476) (lf 105563719991326)) (node (lf 91882494582086001678942224) (lf 14430134419) (lf 1859763) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 12550856883) (lf 122060220809414) (lf 1040503)) (node (node (lf 117110136283283) (lf 139652339056726) (lf 117110136283283) (lf 117110136283283)) (lf 1548349) (lf 140202833862815) (lf 141304359002353)) (node (lf 55528894341157) (lf 9371810785588751483038) (lf 57731273269289) (lf 3219847)) (node (lf 1053944579064430754) (lf 7315529805) (lf 131407143362735) (lf 12885426211))) (node (node (node (lf 10000343173) (lf 15772155968) (lf 10000343173) (lf 10000343173)) (lf 9002857884217955877012) (lf 14832853203) (lf 2056315)) (node (node (lf 10256777031044682629126) (lf 139653412798566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570745373) (lf 1859683) (lf 3293443)) (node (lf 8412526037914533249156) (lf 1597507) (lf 131957033582760) (lf 15771762704)) (node (lf 3288719399) (lf 14966989007) (lf 8892402629997261095088) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 35737953558581) (lf 123709890978005) (lf 563017031416119356)) (node (lf 1302559) (lf 9298023808194401632412) (lf 9003074085041039229124) (lf 3195179)) (node (lf 127005875314855) (lf 125908377247941) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 1450033) (lf 132505178595473) (lf 2056437) (lf 116559507521576))) (node (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 12953526453) (lf 69825498701915) (lf 69827243663455)) (node (lf 1843393) (lf 69823216672815) (lf 131407143297191) (lf 3342673)) (node (lf 3837174995301750308872) (lf 963883583311200390) (lf 62129856897103) (lf 116558836432926)) (node (lf 132503030849681) (lf 51132995510293) (lf 958565) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 2213861519564692815892) (lf 1108007568553951430) (lf 8523800679)) (node (node (lf 12147925125) (lf 15772418144) (lf 12147925125) (lf 12147925125)) (lf 33539064504349) (lf 122609976598687) (lf 141304358904001)) (node (lf 99517413531813) (lf 292768064666533936) (lf 7047258185) (lf 10939924496)) (node (lf 7315267629) (lf 14027432133) (lf 9372022478413690945710) (lf 1597603))) (node (node (node (lf 11074183301) (lf 589891) (lf 11074183301) (lf 11074183301)) (lf 4353710855362368127014) (lf 14967070875) (lf 8523833435)) (node (node (lf 32437673631771) (lf 16913358972) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 8634112179769926238370) (lf 3178773)) (node (lf 56628003282983) (lf 811075) (lf 1007723) (lf 86871887822876)) (node (lf 3154436111) (lf 16040845519) (lf 1007733) (lf 16107044899))) (node (node (node (lf 40134926016521) (lf 17046683715) (lf 40134926016521) (lf 40134926016521)) (lf 4362543159) (lf 123709890928845) (lf 139105067180221)) (node (lf 1302685) (lf 35738356244511) (lf 9003074083391570215076) (lf 3326251)) (node (lf 127005338427527) (lf 954875284410613892) (lf 132507057823917) (lf 131951865233436)) (node (lf 35737416605737) (lf 1080978823360118928) (lf 2056439) (lf 126455112319016))) (node (node (node (lf 945853788618653843) (lf 14227955796) (lf 945853788618653843) (lf 945853788618653843)) (lf 1531963) (lf 69825364451359) (lf 572024230805094462)) (node (lf 319523) (lf 140200686117051) (lf 9076843046387410583718) (lf 3211615)) (node (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 69826438291535) (lf 126454441230366)) (node (lf 132504104607913) (lf 1098999269653364932) (lf 8389566549) (lf 12080472116)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 4279914871868140847124) (lf 794709) (lf 7986798647)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977629) (lf 1843297) (lf 141304224555201)) (node (lf 125906229469349) (lf 35738289111088) (lf 7584161833) (lf 105562780467216)) (node (lf 11879686309) (lf 15906480325) (lf 508967238281003088) (lf 14228414548))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 105015777091751) (lf 68725718605909) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 139654083887216) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138589) (lf 59930162274341) (lf 3178789)) (node (lf 56628540137479) (lf 1859779) (lf 2056427) (lf 98966515908636)) (node (lf 4058562945784431820814) (lf 1712209) (lf 974899) (lf 17046683683))) (node (node (node (lf 11342520453) (lf 15033172040) (lf 11342520453) (lf 11342520453)) (lf 3825639465) (lf 139103322218653) (lf 139104127525053)) (node (lf 1843359) (lf 69823350956087) (lf 61029808365639) (lf 3342661)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 139104127590605) (lf 10940039198)) (node (lf 62126769446953) (lf 14430150867) (lf 2056419) (lf 138549740404776))) (node (node (node (lf 29139004465157) (lf 139652204838996) (lf 29139004465157) (lf 29139004465157)) (lf 12685107379) (lf 69825364353055) (lf 141304358756543)) (node (lf 1368227) (lf 105015911309471) (lf 62129454243941) (lf 3178861)) (node (lf 1433773) (lf 1695939) (lf 140203907735783) (lf 138549069316126)) (node (lf 3691421747) (lf 9003002017000365523092) (lf 7852433461) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (lf 12282405043) (lf 52232641372183) (lf 16443547829)) (node (node (lf 12147925139) (lf 15772336214) (lf 12147925139) (lf 12147925139)) (lf 12550824091) (lf 140202833862871) (lf 9445881521099197104318)) (node (lf 29139809902597) (lf 140200551833759) (lf 62129454243881) (lf 3342703)) (node (lf 1925295) (lf 1053962173398220994) (lf 132507191861423) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 9002857885867424759972) (lf 6241869907) (lf 16577781975)) (node (node (lf 30238650327047) (lf 15435915366) (lf 30238650327047) (lf 30238650327047)) (lf 33538661785629) (lf 15101305041) (lf 3227907)) (node (lf 6641602578041397330052) (lf 17248559293) (lf 132506789388457) (lf 123154966773776)) (node (lf 15906349229) (lf 7449731143) (lf 132507192107217) (lf 15301640227))) (node (node (node (lf 11208302727) (lf 15302418532) (lf 11208302727) (lf 11208302727)) (lf 1107989974287311014) (lf 68725718556701) (lf 68727732019293)) (node (lf 12684861589) (lf 139100905971869) (lf 130307766132933) (lf 3227943)) (node (lf 96218610196615) (lf 55531042086981) (lf 68727060930605) (lf 10469572636)) (node (lf 11745419407) (lf 62128917192721) (lf 679987) (lf 11274838056))) (node (node (node (lf 216182128902242312) (lf 16107044936) (lf 216182128902242312) (lf 216182128902242312)) (lf 106115288719529) (lf 9298167940976811278492) (lf 9335178535360133824700)) (node (lf 15101075613) (lf 69823216705591) (lf 4353927054535982366758) (lf 3260747)) (node (lf 3837138962656239321096) (lf 118211393151111) (lf 9298226494919463764140) (lf 10603749406)) (node (lf 97318524493969) (lf 14698569875) (lf 1728691) (lf 13087703092)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 12282388627) (lf 135254830145746) (lf 974951)) (node (node (lf 10537312389) (lf 125359358771296) (lf 10537312389) (lf 10537312389)) (lf 35738222026805) (lf 140202699612375) (lf 141304359002337)) (node (lf 55528894275589) (lf 1581121) (lf 7584161893) (lf 85771570872336)) (node (lf 1417261) (lf 6241755205) (lf 9372026984762366017710) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424645268) (lf 14832853147) (lf 8523849851)) (node (node (lf 1220745) (lf 16107044971) (lf 1220745) (lf 1220745)) (lf 95509714830349899919622172) (lf 6913040483) (lf 3326211)) (node (lf 8412526040113556504708) (lf 565315) (lf 893035) (lf 131951059927056)) (node (lf 4228259887) (lf 16040730831) (lf 9445818464107209818288) (lf 1925155))) (node (node (node (lf 891803995215036551) (lf 16107724912) (lf 891803995215036551) (lf 891803995215036551)) (lf 31339772813353) (lf 139103322218715) (lf 563017031415988284)) (node (lf 52231030431767) (lf 9298010295745849426076) (lf 9003074085041039229092) (lf 3244331)) (node (lf 127004935774343) (lf 117111747289221) (lf 110016824868412175078228012) (lf 125354795368476)) (node (lf 35737416622121) (lf 132506252353741) (lf 2007267) (lf 117659019165736))) (node (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (lf 12416622761) (lf 69825498701855) (lf 69827243663423)) (node (lf 1008911880251736208) (lf 69823216672799) (lf 9076870068535266394310) (lf 3227987)) (node (lf 6789194545579406164104) (lf 1035941177349128326) (lf 62129856897071) (lf 117658348077086)) (node (lf 132503030833321) (lf 4280059003001081724948) (lf 958549) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 4279914871868140961828) (lf 712789) (lf 8523800663)) (node (node (lf 14295408773) (lf 131956428636256) (lf 14295408773) (lf 14295408773)) (lf 68723570860085) (lf 140202699579551) (lf 141304358772929)) (node (lf 95119098552453) (lf 292768064666533936) (lf 7047258153) (lf 92368640737296)) (node (lf 4094009381) (lf 14832771277) (lf 1974385) (lf 589859))) (node (node (node (lf 13221666949) (lf 1597512) (lf 13221666949) (lf 13221666949)) (lf 4353710855362368126998) (lf 14698569883) (lf 8523833403)) (node (node (lf 10404369013426366930962) (lf 17046683755) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139100906021045) (lf 1876069) (lf 3227927)) (node (lf 30239321546759) (lf 1614019) (lf 1941739) (lf 10469269532)) (node (lf 7449468967) (lf 14966972559) (lf 958515) (lf 16107462768))) (node (node (node (lf 9731907719) (lf 17047249022) (lf 9731907719) (lf 9731907719)) (lf 3825655849) (lf 139103322218709) (lf 141304224653533)) (node (lf 15100797085) (lf 69823350956091) (lf 9003074085041038983332) (lf 3178801)) (node (lf 127005875298439) (lf 1026932878448541828) (lf 139104396091597) (lf 138548935098396)) (node (lf 35737416605713) (lf 1728595) (lf 2023651) (lf 11275165736))) (node (node (node (lf 1220629) (lf 15772319828) (lf 1220629) (lf 1220629)) (lf 4228358203) (lf 69825364418639) (lf 572024230804963390)) (node (lf 417827) (lf 106115691372719) (lf 9076870068535266164902) (lf 3318163)) (node (lf 8560118009301034123400) (lf 1695949) (lf 69826438291503) (lf 10604077086)) (node (lf 7084346957107568115856) (lf 990909030104334484) (lf 8389566517) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 12885491776) (lf 1089541) (lf 1089541)) (lf 103916265447589) (lf 696393) (lf 7986667575)) (node (node (lf 117110136283269) (lf 15772450916) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 53332622934096) (lf 141303419248833)) (node (lf 125905424130181) (lf 35738154893360) (lf 7047028777) (lf 13087408144)) (node (lf 12685025453) (lf 15906611405) (lf 508967238281003056) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 855785096552530086) (lf 68725718605853) (lf 17114816731)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 4280131071041755430980) (lf 3195173)) (node (lf 88858040197222780681601030) (lf 1613893) (lf 1941613) (lf 100066027552796)) (node (lf 11879702695) (lf 53331750395921) (lf 1007715) (lf 17046986878))) (node (node (node (lf 11342585993) (lf 15301640264) (lf 11342585993) (lf 11342585993)) (lf 4362543145) (lf 139103053717709) (lf 9445872513900345131228)) (node (lf 1286289) (lf 35738356146207) (lf 61029808365607) (lf 3293511)) (node (lf 8486322024707295297670) (lf 56630151012359) (lf 139104127590573) (lf 92369580261406)) (node (lf 62125695639569) (lf 14698586323) (lf 2056403) (lf 139649252048936))) (node (node (node (lf 46732801187861) (lf 123159664394326) (lf 46732801187861) (lf 46732801187861)) (lf 12685107355) (lf 105784551419033653416149022) (lf 140204578824383)) (node (lf 1466531) (lf 140200551866551) (lf 7047274597) (lf 3309933)) (node (lf 1532077) (lf 1794255) (lf 132507192058063) (lf 139648580960286)) (node (lf 3959857203) (lf 1098999269653250196) (lf 16980549861) (lf 105565330604086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550840499) (lf 4353854987594686316566) (lf 16443416757)) (node (node (lf 14295408787) (lf 131955757547606) (lf 14295408787) (lf 14295408787)) (lf 16845856923) (lf 123710025162911) (lf 9445881518900173848766)) (node (lf 55528894308389) (lf 140200551768223) (lf 7047274569) (lf 3252619)) (node (lf 1532067) (lf 1679437) (lf 140203773452495) (lf 12214255651))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 9002857885867424759956) (lf 6376087635) (lf 16577781943)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 17248821469) (lf 3252619)) (node (lf 8412526040113757855906) (lf 17248559289) (lf 131957033582820) (lf 125353990062096)) (node (lf 8707709976289488437388) (lf 7449862223) (lf 9445818464107210014928) (lf 15302156388))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (lf 1107989974220161190) (lf 68725718491165) (lf 68727329366109)) (node (lf 14832607389) (lf 139100905906333) (lf 128108474179749) (lf 3309863)) (node (lf 127005338443943) (lf 55531042021381) (lf 68726792429645) (lf 116558702215196)) (node (lf 16040452263) (lf 101553310987325458780586000) (lf 4501537042519412064306) (lf 13087604776))) (node (node (node (lf 1543675923) (lf 16912449608) (lf 1543675923) (lf 1543675923)) (lf 12953526455) (lf 9298154428528259072156) (lf 9445872510601273245884)) (node (lf 1581201) (lf 69823216705567) (lf 131407277777063) (lf 3293515)) (node (lf 3837174991453258285064) (lf 127007486173319) (lf 1957999) (lf 13087522846)) (node (lf 132503030849705) (lf 8043744303020015894674) (lf 9224480056518695862450) (lf 12080185396)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 12550824083) (lf 135254360342726) (lf 974935)) (node (node (lf 12147990677) (lf 126458870415456) (lf 12147990677) (lf 12147990677)) (lf 35738222026781) (lf 122610245099679) (lf 141304359002305)) (node (lf 88253503491431971867082756) (lf 35738356260913) (lf 62129454227529) (lf 86871082516496)) (node (lf 3288703013) (lf 7315497029) (lf 8855513644349823500462) (lf 1597475))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 14967070931) (lf 8389615707)) (node (node (lf 1515669) (lf 16108052592) (lf 1515669) (lf 1515669)) (lf 106115557187765) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 1368103) (lf 581699) (lf 909419) (lf 138548129792016)) (node (lf 3288719375) (lf 14966972615) (lf 9445818464106941382832) (lf 1335403))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 3825655861) (lf 139103053766869) (lf 563017030879117372)) (node (lf 423372451913875470) (lf 1564735) (lf 8707908163813707907236) (lf 3260715)) (node (lf 100617059360903) (lf 125907840311429) (lf 139104396091621) (lf 126454307012636)) (node (lf 35737416622097) (lf 132506252353681) (lf 2007251) (lf 123156577386536))) (node (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (lf 12953526441) (lf 69825364451415) (lf 69826975227999)) (node (lf 1335331) (lf 69823216607263) (lf 9076870068535266394278) (lf 3277139)) (node (lf 8560118009301034123428) (lf 5436416071) (lf 69826572574799) (lf 123155906297886)) (node (lf 132504104607917) (lf 117112149942421) (lf 958517) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 4279914871868140961812) (lf 794711) (lf 8523800631)) (node (node (lf 14295670933) (lf 138553498501216) (lf 14295670933) (lf 14295670933)) (lf 68723570860061) (lf 9371954918371161129118) (lf 141304224686305)) (node (lf 125905692598437) (lf 35738289143864) (lf 57731139051561) (lf 98965710602256)) (node (lf 7315234853) (lf 15906513101) (lf 62129856946257) (lf 1335368))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 4353683833214512447510) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 87421711769747) (lf 17047576702) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 59930162520101) (lf 3277079)) (node (lf 56628540153895) (lf 1630403) (lf 1958123) (lf 10940022812)) (node (lf 4228243471) (lf 16040714383) (lf 1007735) (lf 16912449571))) (node (node (node (lf 92918464454791) (lf 14227767368) (lf 92918464454791) (lf 92918464454791)) (lf 35737953542185) (lf 123709890928797) (lf 141304224653501)) (node (lf 1302673) (lf 35738356211759) (lf 1892455) (lf 3211569)) (node (lf 6715398561535624495238) (lf 1630279) (lf 139104396091565) (lf 139648446742556)) (node (lf 62126769446957) (lf 5704933395) (lf 2023635) (lf 15771959336))) (node (node (node (lf 29139004465171) (lf 131955623329876) (lf 29139004465171) (lf 29139004465171)) (lf 4501284810151336230938) (lf 52232641437727) (lf 572024230268092478)) (node (lf 811043) (lf 140200686117047) (lf 9076870067985174806694) (lf 3228003)) (node (lf 8560118009301034107016) (lf 1679555) (lf 110620845065368920025317422) (lf 15771877406)) (node (lf 8855301943827497320592) (lf 1098999269653364884) (lf 7852564565) (lf 131953475846196)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (lf 101716973625493) (lf 794697) (lf 17114783975)) (node (node (lf 7822230220957683957892) (lf 131956697071716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738221912093) (lf 15101321437) (lf 1157564759124213952)) (node (lf 125906229502117) (lf 12953575613) (lf 132506789404901) (lf 9664266256)) (node (lf 15906250925) (lf 1695823) (lf 508967238012370992) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 15033172035) (lf 4764917767) (lf 4764917767)) (lf 9076653869361651925158) (lf 53332555702301) (lf 17114816699)) (node (lf 981886983952629915) (lf 139101174472877) (lf 4280131071041755430948) (lf 3227941)) (node (lf 88859811084653856798556166) (lf 55530505183301) (lf 68727060930661) (lf 105563585773596)) (node (lf 12819243183) (lf 62128917192777) (lf 1007699) (lf 98967321215016))) (node (node (node (lf 756683911430455428) (lf 15435874376) (lf 756683911430455428) (lf 756683911430455428)) (lf 106115288719541) (lf 121510330736797) (lf 9445872513900345131196)) (node (lf 1581213) (lf 69823350956079) (lf 4353927054535982596166) (lf 3342663)) (node (lf 1384489) (lf 98530627489893313900199942) (lf 130307497500845) (lf 98966650126366)) (node (lf 62126769446929) (lf 14295916691) (lf 2056371) (lf 100067638165556))) (node (node (node (lf 46732801122309) (lf 125358687682646) (lf 46732801122309) (lf 46732801122309)) (lf 16845873339) (lf 123710025195735) (lf 9445881521099734106334)) (node (lf 1859747) (lf 140200551866527) (lf 57731273498697) (lf 3342701)) (node (lf 1925293) (lf 1925327) (lf 132507192058031) (lf 11274616867)) (node (lf 3557187603) (lf 1761367) (lf 16980549845) (lf 12214362166))))) (node (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 12148170899) (lf 1108007568553951430) (lf 2023543)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150620029082) (lf 140202833862863) (lf 9408965512754617893054)) (node (lf 55528088969221) (lf 7084410014100092207262) (lf 7047274537) (lf 3187075)) (node (lf 1925307) (lf 6241787981) (lf 140203773452463) (lf 12215148598))) (node (node (node (lf 4630814725) (lf 12885778496) (lf 4630814725) (lf 4630814725)) (lf 9002839869819446395028) (lf 14967087323) (lf 16577650871)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 1153045214564942032) (lf 3260675)) (node (lf 8412490009117514285188) (lf 9445602264933595545776) (lf 128108541542568) (lf 126453501706256)) (node (lf 1433647) (lf 14027448519) (lf 9445818464107210014896) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 1515577) (lf 105180088500219139439820828) (lf 563017031416119388)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 130307497435301) (lf 3162411)) (node (lf 100616656707719) (lf 97926090784102505085681668) (lf 68726792429613) (lf 117658213859356)) (node (lf 16040583343) (lf 132506252353743) (lf 2023669) (lf 11274879016))) (node (node (node (lf 5570207763) (lf 17046683720) (lf 5570207763) (lf 5570207763)) (lf 12416639145) (lf 1826911) (lf 2089087)) (node (lf 1843345) (lf 34638307647519) (lf 128108608413863) (lf 3342667)) (node (lf 3837174995301750325256) (lf 127008023044231) (lf 69826572574823) (lf 10603790366)) (node (lf 132504104607919) (lf 1744981) (lf 1024117) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 1482805) (lf 135254830145734) (lf 974903)) (node (node (lf 14295474325) (lf 15033262176) (lf 14295474325) (lf 14295474325)) (lf 68723839311931) (lf 140202699579599) (lf 141304358904033)) (node (lf 88255274378863047984037892) (lf 35738356228145) (lf 62129454227497) (lf 9663963152)) (node (lf 4094042157) (lf 7315628109) (lf 9372026984762365821102) (lf 1335363))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 2287648496959042666518) (lf 16846151899) (lf 8389615675)) (node (node (lf 12349243528) (lf 16912449643) (lf 12349243528) (lf 12349243528)) (lf 139101174472891) (lf 15504023779) (lf 3293455)) (node (lf 30239724216359) (lf 680003) (lf 876643) (lf 139647641436176)) (node (lf 7449485359) (lf 16040714439) (lf 9445818463007429755056) (lf 1925283))) (node (node (node (lf 40134925950983) (lf 16913031292) (lf 40134925950983) (lf 40134925950983)) (lf 35737953558569) (lf 121510733455517) (lf 563013732344234044)) (node (lf 14966841503) (lf 35738356244535) (lf 9003056068993060733092) (lf 3309867)) (node (lf 127005875364007) (lf 125908377182341) (lf 132507057823949) (lf 15771861020)) (node (lf 62126769446959) (lf 1008921229322190992) (lf 2007219) (lf 125355600674856))) (node (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (lf 864792845495992488) (lf 52232909938719) (lf 572024230805094494)) (node (lf 303139) (lf 106115691405495) (lf 8781695141208057757862) (lf 3178845)) (node (lf 8560081976655523119240) (lf 745551) (lf 69826572574767) (lf 125354929586206)) (node (lf 132503030833297) (lf 121510330671253) (lf 8389566565) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 4279896855820162596884) (lf 712777) (lf 7986798679)) (node (node (lf 117108525670533) (lf 139653010145376) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977645) (lf 9371950412022486253726) (lf 141304224686273)) (node (lf 99517145063557) (lf 35738289143856) (lf 7584161865) (lf 100065222246416)) (node (lf 7315365933) (lf 14832738501) (lf 62129856946225) (lf 14227767331))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 4353710855362368028694) (lf 1810525) (lf 16980599003)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 106115557138605) (lf 59930430971941) (lf 3244315)) (node (lf 56628540203047) (lf 1728707) (lf 1925347) (lf 92369446043676)) (node (lf 7449600047) (lf 8781650092566125265038) (lf 974931) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 14362001480) (lf 11342520455) (lf 11342520455)) (lf 4362543157) (lf 139103322218701) (lf 141304224522429)) (node (lf 1581215) (lf 35738356211743) (lf 61029942616103) (lf 3277117)) (node (lf 8486322024707362447522) (lf 56630687899719) (lf 132507057627309) (lf 10603487262)) (node (lf 35737416572945) (lf 102157552558725185994768402) (lf 2023603) (lf 131952670539816))) (node (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 69825364418591) (lf 572022031244836926)) (node (lf 1351843) (lf 140200686117039) (lf 1908841) (lf 3309923)) (node (lf 10994736881380318609442) (lf 1794253) (lf 110621361574202983892762670) (lf 131951999451166)) (node (lf 1466419) (lf 1098995421161226388) (lf 7852564533) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 103915996881045) (lf 1794139) (lf 17114783959)) (node (node (lf 30238650327059) (lf 138553766936676) (lf 30238650327059) (lf 30238650327059)) (lf 68723839311917) (lf 15101321425) (lf 3162371)) (node (lf 125905692565637) (lf 12953575601) (lf 128108608659625) (lf 116557896908816)) (node (lf 12684992677) (lf 5436465223) (lf 508966138500743216) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 15033983072) (lf 4765048839) (lf 4765048839)) (lf 1107989974287311026) (lf 68725987057693) (lf 16846119099)) (node (lf 1286173) (lf 103915996946589) (lf 4280113054993776934948) (lf 3309861)) (node (lf 88859811120685952352403462) (lf 55531042054213) (lf 62129722662957) (lf 10469531676)) (node (lf 16040468655) (lf 53331750363153) (lf 1007667) (lf 100066832859176))) (node (node (node (lf 9961593105864873598982) (lf 876616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 101717107974313) (lf 139103053717661) (lf 9445872513900345000124)) (node (lf 1843357) (lf 69823350956063) (lf 4353927054535982596134) (lf 3162443)) (node (lf 26940786663461) (lf 98531217785703672605851654) (lf 8855504637150434525356) (lf 100066161770526)) (node (lf 91880723694654925561987088) (lf 14698602707) (lf 1859795) (lf 105565196386356))) (node (node (node (lf 10182981046450943836164) (lf 126458199326806) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819325083) (lf 140202833862875) (lf 9445881521099734106302)) (node (lf 1351717) (lf 105015642808479) (lf 57731273498665) (lf 3211631)) (node (lf 1433763) (lf 1794243) (lf 140203907735759) (lf 11275624488)) (node (lf 3959873587) (lf 6376054855) (lf 16980549813) (lf 13087719478))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1efa45ec2d70629 0x215245fc25b04a2 0x201a460c41d0832 0x21aa461c805082a) (w 0x21ea462c869082a 0x231646284190826 0x8ee11d85d70485 0x88611085cf0455)) (q (w 0x19ca115c203047d 0x185417582438c56 0xbc417b8188918f 0x16dc2de867285e3) (w 0x19942e486609193 0x187c24784068cc3 0x13842e082348ccb 0x233623588c69197))) (q (q (w 0x133626685cb09a5 0x5dc174812f0461 0x1a9435c86cb021e 0x1434f86a30d42) (w 0x178427644d38c2a 0x159c33848cf8bae 0x17542ed867c91a3 0x1534019835291a7)) (q (w 0x18dc32d83f107ea 0x2e246ac3db0bfa 0xfca034c0c100d2 0xfd2060c3fb0b9a) (w 0x17f432d83f38bb6 0x235e0fc823287f7 0x18d432d48d9814a 0x187c20548db8bfa)))) (q (q (q (w 0x20c048801891bb 0x2386315864a91bf 0x102620485d5081d 0x21b2471c68d11b5) (w 0x239643a88770a9a 0x1f02473c5d10cb5 0x1372474c26b04d2 0x1a3432f48eb8956)) (q (w 0x2541fa48ed8c6a 0x1b8638486e091df 0x23c607480d70ed9 0x622479c6350cbd) (w 0x124c46e48f5860a 0x14042ce48f787b2 0x23ee478882091f3 0x3a447ec0d90ec1))) (q (q (w 0x8fa480c8fb11ff 0x85a481c6210606 0x18ac3374905849a 0x2426242840a920f) (w 0x1972485c62b0ce1 0x1814477490d8c6a 0x243e16c867291df 0xfaa488c68b11e5)) (q (w 0x182433843eb8bd6 0x245606e87309227 0x1d1248bc1110311 0x89248cc739012a) (w 0x7e4482491b8bae 0x6c411849058bda 0xb3418c41b1836a 0x8642d98210836b))))) (q (q (q (q (w 0x1f2404a87bc8423 0x215404a87e48433 0x1f7404a88028b67 0x247e2a68660923b) (w 0x23a43ef826d0f79 0x248604a887891d3 0x182433949238ff2 0x249e3148672924b)) (q (w 0xdc436786f30dc9 0x51c120492982ee 0x22410382249257 0x24be166823e925b) (w 0x197a498c2bb0cbd 0x1ab436849338512 0x173420646d182ee 0x24de1ec83f4926b))) (q (q (w 0x8fa49cc621047d 0x170425f493b8416 0xb0c2ff865e927b 0x1ace38286b2927f) (w 0x2464046808f0fcd 0x1ef413387dc9233 0x9ac13087be9283 0x6640c449419282)) (q (w 0x25162a986609287 0x6224a3c2c30449 0x3a43ef42fb85f6 0x3a440e49498fd6) (w 0x207a4a6c86b1297 0x254643d894f81d2 0x20824a9c4ab097d 0x197a4aac0df01ba)))) (q (q (q (w 0x3443b649578942 0x14ec330495981be 0x257614c874292b7 0x19ca4afc4850811) (w 0x178c12049618c62 0x18dc21a49638baa 0x259e22b84a692cb 0x188412049698796)) (q (w 0x1b3e367817692d7 0x25b62fe84531221 0x16424b7c5670ced 0x173c32d4971875e) (w 0x12ac2b384dc92e7 0x1d643b2801892eb 0x25de31382408ecb 0x25e607c80fb0f0e))) (q (q (w 0x251e10185ff128d 0x25ee21f82a70c95 0x192a4bec1050421 0xb64118497f886e) (w 0x18fc2f249818c2a 0xdc437086fe8c7f 0xc624c2c5751307 0x18d433e498785be)) (q (w 0x1b2c38286a29313 0x6842b0498b800a 0x6224c6c4c9099e 0x192a4c7c2b30582) (w 0x245c11349918542 0x264e0fc8212922f 0x8c24cac5bb0979 0x2666124899783f2)))))) (q (q (q (q (q (w 0xb140c4499b8c2a 0x1ab435542b5856a 0x1aae1038070858b 0x89417c819f0311) (w 0x1ab6101822b044e 0x5824cec2090bc9 0x622287c50f020a 0x18ac323499f8412)) (q (w 0x266e16c899a9343 0x268e411833f1035 0x2696404853d1021 0x169c1d385570705) (w 0x16924d3c3350b5a 0x23624d4c5ad033a 0x76418c48d98c36 0x16944d485629357))) (q (q (w 0x26be31e8188935b 0xc6a4d8c5430c91 0x165c32449b38392 0x1a943518004936b) (w 0x1a962f8864a8d47 0x26de42d853d10c5 0x191a4dcc3df0c7d 0x267c11f49bb871a)) (q (w 0x88a4dec0f9029e 0x262c0bb49bf8406 0x1b2e36581769317 0x12ea4e0c5c10461) (w 0xab40c449c38b76 0xafc1588188938b 0x177413e8916857f 0x76428749178a72)))) (q (q (q (w 0x271e0cf82248a1f 0x27261de83c30e39 0x19ca4e5c55b0995 0x1a7c00249cd8b7e) (w 0x14e44d7469f8d42 0x186c16b82368d43 0x273e31a867e935f 0x8be11b85b9045d)) (q (w 0x8de039843707e9 0x1dda4e8c34f099d 0x14f432349d385d6 0x275e233840a93ab) (w 0x8544ecc5bf0c95 0x27760fb823e93b7 0x82c04380b500e1 0xbf434349df87ba))) (q (q (w 0x243e30a890e93c3 0x8524f1c45f07e9 0xb5c4cc49e580f6 0x279e1ec840a9333) (w 0xa0e14282830bc9 0xa161b886e10de1 0xc5a31ec63d13c1 0x75c18d46e183ba)) (q (w 0x2786153873c8de3 0xb224e2c2b71389 0xe6426549e9833e 0xcec06049eb899e) (w 0x27be29d859a93db 0x19ca4f8c3d907ed 0x12f24f9c47705be 0x27de10b89f58b82))))) (q (q (q (q (w 0x27e62d683950b4d 0x19742ee81990445 0x159c33749fb833a 0x5e40bd830893fb) (w 0x2806240840693ff 0x189c501c3e10819 0x16ac27285ae940b 0xbd4241868089cb)) (q (w 0x22c44e24a078c4e 0x12ac26f4a098576 0x18ac221864a9417 0x1241204a0d8be2) (w 0x284607f8220941f 0x24a2509c3af0b1d 0x13b250ac5710ae6 0x159c26f4a17895e))) (q (q (w 0x286e23b88c69433 0x192250ec5bb09b9 0x14f42604a1f8a7a 0x89413b89e89443) (w 0xd5c27049e9844e 0x179c4704a238956 0x90a513c437144b 0xbd411e4a298c12)) (q (w 0x17342054a2b8c42 0x28be2ed840a945b 0x103c0368a0f0031 0x1a4c503440f8816) (w 0x28c6312822a940f 0x28ce28d850710b9 0x28d62f385eb10ed 0x21ba51bc54d0cb9)))) (q (q (q (w 0x25ba51cc8750ace 0x6f44a14a3b8c12 0x28f604a83f69287 0x241a51fc4671451) (w 0x104c4014a418ace 0x17841114a43900a 0x17841134a458b96 0xf6451e4a478b96)) (q (w 0xb140024a498c0a 0x292e23e8408858b 0xe0a526c4830811 0x292e2048a4b0902) (w 0x167a527c41b1001 0x54c1204a518782 0x2956209888694a7 0xc2252bc61313e5))) (q (q (w 0xc0417d4a5984ee 0x180c015812685f7 0x296e1128221015e 0x89a52ec1810591) (w 0x8f252fc6030242 0x18d4180867f038a 0x7041204a618c42 0xeda531c2030456)) (q (w 0x160c00c80450082 0x127405e838300e2 0x196c22b844b0946 0xac09380418a9a) (w 0x37c06c80af044e 0x174432e4a658312 0x299e4ff85550456 0x174431c8a630311))))))) (q (q (q (q (q (q (w 0x299c093854d0cba 0xe0a533c2030446 0x112c251849d076e 0x162c140865f08ae) (w 0x283c0a980470612 0x80c115824114c6 0x162e209881c808f 0x9dc2e88a650591)) (q (w 0x10c11d824112c6 0x8940cf802b00ba 0x39c10180af044e 0x104c40f4a6981be) (w 0x298c536c62714d7 0xb04159818914df 0x29c6333882914ce 0x29ce1158a6314b1))) (q (q (w 0x49a53ac2891419 0x292c2c885ab0a9e 0x120424f89ff02a6 0x8ac1208a63141e) (w 0x104c40f8627081e 0x29c44168a750446 0x24404a88df103a 0x80c414881914d2)) (q (w 0x199c06f873d01b2 0x283c206881e893f 0x292e52d88df0826 0x20b440e89ff14ea) (w 0x17342ff86050456 0x76c415849f0b8e 0x1fec101815d0392 0x2064073871904a6)))) (q (q (q (w 0x37c39e80d9048e 0x127e33380e904b6 0x159c22589ef0cb5 0x209441580bd0a0e) (w 0x1754312804100e2 0xacc0c48a630ba2 0x37c06c88291032 0x574057802b024e)) (q (w 0x80c1128227033e 0x27be2ea80708083 0xb2413b827b0456 0x89c0cf80df0082) (w 0x20aa020c203044a 0x207c532847712de 0x189431382c9104a 0x258c16682770ba2))) (q (q (w 0x64021823b0482 0x8940cf802b0082 0x20a40ae80af044e 0x1d8406f88190406) (w 0x29ba020c60901b2 0x96c12987fb048e 0x299c53680468593 0x91c0ae82c9131e)) (q (w 0x94c3fd88291032 0x28a2023c66704b6 0x103c1158467059a 0x20b4209881f0c4e) (w 0x25446f881d008e 0x206412380410122 0x36412987fb0406 0x10624f80e904b6))))) (q (q (q (q (w 0x27fc18482771495 0x18141158a63103a 0x199c02085c70b9a 0x80c40c824702ba) (w 0x3a412d82530ff6 0x271c113404181b2 0x283c5268a6a808f 0x11c04a88df103a)) (q (w 0x8ac17d82031032 0x2372164c8290c42 0x2074535849f8906 0x20bc16485cd0c0a) (w 0x94c3fd82470082 0xc5a020c0e904b6 0xb3411d42c985be 0x58c33b8317825a))) (q (q (w 0x1a5441581db0ace 0x20742838a0d105a 0x175431283f5104a 0x89407f828914e6) (w 0x18243338203044e 0x296a46fc76108ee 0x8ac4b7ca7313fe 0x13439e88df0b8e)) (q (w 0x2bc06c80df094a 0x1c64333820302ba 0x159c2cd48df81ce 0x237c04a858a938f) (w 0x80c06c896e8b17 0x128420748df8456 0x207c31388df0122 0x80c0ae86670b16)))) (q (q (q (w 0xa2450844a19032 0x110c29e864f02c6 0x181439e8823103a 0x11c06f804d0c06) (w 0x58e28c85e7015e 0x103c2c5ca6b1039 0x76c0b18091012a 0x1c6417d8679025a)) (q (w 0x20ac073822b0482 0x1a2c3478621105a 0x206441484a1105e 0x3a4123825b0406) (w 0x9f42f240418082 0x103e1508a0c82c7 0x128612d82530ff5 0x110c46fc2a111c1))) (q (q (w 0x3a402084a092df 0x284617d822a8083 0x27ca525c4ab09c1 0x29ca4f9c6130c56) (w 0x80c1128a630d5a 0x28463108a108d5b 0x263a30bc6171445 0x19fa511c20314c2)) (q (w 0x8b44bc4a5b8d42 0x2986209879892f3 0x3dc07d8227012a 0x1814506879894cb) (w 0xae43db873514ca 0x28ac3dd82890576 0x25e43ce80f901f6 0x26fc3028a60941b)))))) (q (q (q (q (q (w 0x25e43ce80f7141a 0x28341298786941b 0x96c020878b048e 0x283622983f48083) (w 0x622532c209047d 0x8fa533c2bd055e 0x105c3f24a6985ea 0x96412d894894db)) (q (w 0xb2a020c0410932 0x19fa165c1790302 0x12bc2754a6f8bba 0x29ce01683f694e3) (w 0x1c3453ac2a10de1 0x1cea53bc7790e62 0x1a8253cc8130542 0x29ee34286810b02))) (q (q (w 0x29f645382a10e99 0x219453fc2a10e85 0x146c28c88629503 0x240e10189029507) (w 0x15e431e88f514f5 0x176426848f58c3a 0x62417e8680950b 0x174434242fd8d42)) (q (w 0x3e40ab46838d06 0x164629a859082af 0xdaa2c6c5350b19 0xce4258436b866a) (w 0xda619a83688963 0xd421f2c33707c9 0xccc1a943518666 0x55607c815486a7)))) (q (q (q (w 0x5620adc0f902b5 0x14d42c7415981f2 0x157e299855e8b1f 0x158a2b0c5330ac1) (w 0x3dc09345638a66 0x48e07b8122824f 0x4aa094c0f70251 0x3dc092412b81ee)) (q (w 0x1a1629a8970824b 0x250a481c2611205 0x14d4509494381ee 0x152e295854a92e3) (w 0x4ea2a4c52b0a91 0x3c409f413b81e2 0x4f6078813c827f 0xd72197c32f07ad))) (q (q (w 0xcb41af435d865a 0x436077810c865b 0x15da1a3c32b068d 0x14b42ba435f8a5a) (w 0x12b629784ac87af 0x272a087c0ef021d 0x18044e845758bf6 0x272e3028a3c8aef)) (q (w 0x234227ec4fd0c2d 0x95428746178c22 0x26be05289ae8a1f 0x26f24e8c2c113f5) (w 0x5f44d349bd8c4a 0x245e2e4891682fb 0x25f246ac37f11a9 0x14b450a497d84aa))))) (q (q (q (q (w 0x27ee12d8a76934f 0x12269c0ef09a5 0x1a9c00246a98d52 0x1a9e3638176800b) (w 0x5da363c6c902ed 0x1b7c1b841778d9a 0x1b3637183708d93 0xdc236fc6e506e1)) (q (w 0x1bac19743718dce 0xcbe376832e8dc7 0x12b2372c6f50959 0x1c1c35344ad8dee) (w 0x1b2638386c88d4f 0x1b1a35dc7090d75 0x1c1435e46c78e12 0x1b0e38286c28d7b))) (q (q (w 0x1b92371c7050dc5 0x1c0400246e58e0a 0x5de3808176800b 0x1aba366c7010d99) (w 0x1bcc36d46af8de6 0x1aa637986a88db7 0x6236fc6f30dbd 0xde400c46e79092)) (q (w 0xcde19b801886f3 0x62199c3330031 0xca400c46eb8f1a 0xcd619a80188653) (w 0x6219cc3390031 0xdfc00c437586ea 0x1bb63e2801886ff 0x62379c8430031)))) (q (q (q (w 0x20dc00c46f59066 0x1c0640c80188def 0x62382c84f0031 0x212c00c470790a6) (w 0x1e3641d80188e13 0x623e2c7ff0031 0x20fc00c47ff908a 0x1f8e3f180189033)) (q (w 0x6238dc71b0031 0x5c1c140198e82 0x1d063c88382802f 0xe0a006c00d0705) (w 0x1ebc3a040138026 0x1b9e3d786e68707 0x1baa258c0fd0961 0x1e3c19440ed81da))) (q (q (w 0xce607e83388653 0x1b92256c0f50959 0x1dfc37646e581ea 0x1bb63d286f28dd7) (w 0x1bda379c7950de9 0x1e2c38046f58f32 0x1c063db87048def 0x1c22382c7bb0e0d)) (q (w 0x1e743c647078f66 0x1d063c387c48e13 0x20623c6c7a90ffd 0x1e0c3f147918f42) (w 0x1c46388871a8f5f 0x274200cc7350031 0x26f411d471b8bfe 0x1f161bb88d48e6b)))))))) (q (q (q (q (q (q (q (w 0xcda3f1c10513ed 0x15fc3ffc013001a 0x236240cc3dd11a6 0x414260483385ae) (w 0x41449e8212906f 0x206424387fe9077 0xf741ed85330aa6 0x17f422983f507f6)) (q (w 0xa6414d87528fff 0x146c289885a9033 0x7f40fd898a907f 0x7f610882150206) (w 0xc6a41dc5f71075 0x17cc50f48438532 0xb5c0528232908b 0x212e2f78a1e9093))) (q (q (w 0x524427c62509e1 0x153c1e585a490a7 0x24f60d1865e91ab 0xe642ed855f8abe) (w 0xfec2fe83f50182 0x6f40fa49bd88a6 0x27de0cc812a93a3 0x852509c24d11b1)) (q (w 0x287e1268a1583f2 0x28f608c8207044d 0xc5253bc2fb1271 0x2a2612b8a8785be) (w 0x2942421c2571085 0x2152545c1dd0a7a 0x2a22546c413082e 0x95c3ee4a8f8532)))) (q (q (q (w 0x71c1834a9184a2 0x2a4e31a89890d02 0x11be23a846f0dbd 0x2a563fa85670fdd) (w 0x2a5e16f82d71029 0x22f254cc1dd0631 0x45c1134a9b84a2 0x219c28888a0953b)) (q (w 0x1dbc2888766953f 0x142c28b885a9543 0x202428888009547 0x21b42858874954b) (w 0xa6c1508738954f 0x157e2af865a9553 0x2aae2f385e9113d 0x121c556c3c7094d))) (q (q (w 0x1d9c16b8800955f 0x17a42f687ec9563 0xfc41cc855e9567 0x17f446d8635156b) (w 0x14443f64ab788a6 0x14444324ab98fca 0x9244194abb913e 0x2af615088bc9067)) (q (w 0x22f2528c51714a1 0x17dc1094abf8532 0xcec1fc4ac1820a 0x21142df8ac09587) (w 0x2b160188222908b 0x1a02563c0ff097d 0x4d426f4ac98c6a 0x2582565c4ab0ace))))) (q (q (q (q (w 0x176c206446988d2 0x2b3609a8a0a92c3 0x166a567c1d90635 0x1c2568c52b0a5a) (w 0x152a569c20707c2 0x2b2237dc6df0df6 0x9744df4ad58c3e 0x2b6631c865e95af)) (q (w 0xd4a56dc29d0635 0x119c3394add806a 0x2b8609a84e095bf 0x11ac33b4ae38956) (w 0x18545654ae585d6 0x117c04c83f49597 0xe6c32f4ae78bfe 0x4c00b86f68737))) (q (q (w 0x16fc1184ae9801a 0x2bb6099823495d7 0x22d400680130e09 0x2bc6172867295df) (w 0x3bc07a84bd0f45 0x213429e84ba95e7 0x2bd619583311082 0x14ac2988649115d)) (q (w 0x2be6315884a95ef 0x192a57dc4910811 0x187c343462f8c5e 0x15ac09884de95fb) (w 0x6ac0d786708ad7 0x19c42b285aa95ff 0x6a45758afe9603 0x1a244c44aeb8356)))) (q (q (q (w 0x2c1629784bc9607 0x1382583c68915a9 0x6ac1184b098b82 0x3c407781649617) (w 0x18be147862e961b 0x2c3e01d803d09c1 0x16b2588c2cd0461 0x12ac25d4b138af2)) (q (w 0x2ce05980cc962b 0x3361c5838f0981 0x1306298852d0cdd 0x2c5e16986331249) (w 0xfe258cc60510ed 0x182c5254b1b87b2 0x2c7614483149497 0x2c1258fc53b0cb5))) (q (q (w 0xb4c18a4b058a56 0x190c25a85c49643 0x190e4e18648896b 0xc52591c0350665) (w 0x2ca592c28f05a2 0x155409340b3835a 0x2c9e0118164835b 0x3400b80130dd9)) (q (w 0x2cae3058a0a9653 0x2c62596c46b1451 0x1edc5044b198bfe 0x3dc5914a098576) (w 0x2cbe23384089647 0x292a574c82915d1 0x178c2054a4b826a 0x2cce1aa8b2e9663)))))) (q (q (q (q (q (w 0xc6202fc05f00c5 0x18cc338406385b6 0xfdc1cb8462966b 0x2ce62bf8988966f) (w 0x17fc16085551219 0x23ce34488f29677 0x1c0c1eb4b3d8bfe 0x2c861478b20967f)) (q (w 0x2d060e581d10d9d 0x13b25a1c2dd0631 0x2b325a2c57d029e 0x4c3844b478c1e) (w 0x2d264418017001a 0x19d633b85b50ce9 0x19de11985bf121d 0x2d2e34882f114f5))) (q (q (w 0x7b40f382f114b5 0xe8c2704a5b8d22 0x186425584ff159a 0xd542044acd826a) (w 0xfdc1cb8352969b 0x240448b4f87ea 0x2d4e31c865c96a3 0x2b544c481c705f9)) (q (w 0x11ac45d42fd9676 0x155432e4b3b8ef2 0xd4a5aac189131e 0xfdc1cb8b57801a) (w 0x17642754b5987ea 0x10fc4c84b5b8cfa 0x22d400b8aee9323 0x2d7630a867095df)))) (q (q (q (w 0x2ba25afc5650ce9 0x2b825b0c48d0922 0x13fc5254ae18c32 0x7b40f381889497) (w 0x10442ef84f096c7 0x2d9e1b3840c96cb 0x19de16c86150ced 0xc62258c5370961)) (q (w 0x2b14112453785ae 0x2da60e3858c958b 0xcda56acad51312 0x15fc4d64b6b87c2) (w 0x154c22d88da935b 0xfbe1f7822896db 0x197456281ad0445 0x18a0d6c5d10bae))) (q (q (w 0x151425d4063839a 0xd4a0e6c5ef067a 0x4e411a433d8732 0xd6c09c84e096df) (w 0xa6c32441398c32 0x1386053813c86b7 0x2b9c3e44b718462 0x18ac3ec85d50832)) (q (w 0x1f041078941121e 0x37c3e64ae78fb6 0x2dc433b4ae795ce 0x114c4774b7185b2) (w 0xc4a5b9c4130f92 0x1b0436381d5053a 0x1f4431187cb16e2 0x1f4c3be85670ade))))) (q (q (q (q (w 0x197a5b8c2d90c0e 0x174434a85c7163a 0xb0c573822496eb 0x2dde2eb85c7011a) (w 0x1efc48785bf16e1 0x2c5c2b387d10c4a 0xc2c3338b770e6e 0x4b428084de96ef)) (q (w 0x1efc312823b0fa2 0x19d42dd82cd05b2 0x22fa5bcc6070cde 0x159c5bb87d10c4a) (w 0x28dc0d64b7796f2 0x171c5bb87d70d2a 0x10643e641ad8ba2 0x171c1128219035a))) (q (q (w 0x12ea0d6c20f0bae 0x269c26b87cf0686 0x4f429d854d0f92 0x2dd4361865d08a6) (w 0xec3eb86cb0d2a 0x2dc45758289053a 0x19d418c83150462 0x16fc2d885bb0c62)) (q (w 0x1cdc48782d90cee 0x91c5738941162e 0xc2c3e987c30efa 0x181c2e885ff041e) (w 0xb6418a47d38cce 0x2b9e3df88bf1283 0x2b9c3138b730f95 0x1f4c2ea81ad0512)))) (q (q (q (w 0x1f4e3088a40835b 0x273a520c53d0b35 0x10dc4774ae78c42 0x17544b788e10f92) (w 0x119c492496f8542 0x255e24e895696e3 0x6b25b9c6950cb5 0x6b631387cb08ee)) (q (w 0x1a2c53b81a11219 0x2dd62ff89bf0406 0x15343eb81dd14a1 0x2dde29d81a1024e) (w 0x298c5bcc309047d 0x2dee10185d10c72 0x2dde2ff8b770cb9 0x198c0ee853b14a1))) (q (q (w 0x2ddc34a84a50fae 0x26fc5628b7516f6 0x17fc101877f0faa 0x1f04073871301b2) (w 0xb7c3704a5181d2 0x1a2c34a87db0fae 0x39c38980d90eb6 0x294414480e90f82)) (q (w 0x1f6c0d68a628dc3 0x29444c786e11446 0x364074875b0f82 0x91c3e3877f0faa) (w 0x1b8622980c0835b 0x1f02389c54d0cb5 0x1ef412b87d581d2 0x22fc3e041ad835a))))))) (q (q (q (q (q (q (w 0x1f1a0d6c1ad01d2 0x25bc3ed4a518836 0x18144f4822b0c42 0x179c3de82190406) (w 0x1f041238257117e 0x1f6406f873701d2 0x6b652887c9035a 0x190a45fc62514a5)) (q (w 0x17bc321496f8a7a 0x296a529c53d0c87 0x25fa52dc61d0af2 0x1141b5497f8512) (w 0x2dd6205840d0902 0x1f2a5bbc54f0999 0x2ba5bdc7c7082e 0x25ba5bec2410086))) (q (q (w 0x12ea4b7c5f70536 0x1a344e74b7f8a76 0x2e0e4b1840c9703 0x102c5c2c3ad06d5) (w 0x282e09b8a0a970f 0x2e263e385050fa1 0x8825c5c41d0f8d 0x1f325c6c0350646)) (q (w 0x6b63e381ad083a 0x271a5c7c047024d 0x18cc3394b918a02 0x2e5630282249727) (w 0x2e5e2a8811d0995 0x132a3ebc5170fad 0x184c1214b99895e 0x2e761ec840c9737)))) (q (q (q (w 0xfc24fec61113f9 0xcfc25f4b9f87b2 0x2e862298660867f 0x8c2489c62b1225) (w 0x8ca5d1c0f101e6 0x17925d2c1f90c1e 0xa6c4224ba7895e 0xfc401983f49753)) (q (w 0x8941038b229757 0x26d43384bad8442 0x2ebe2c08682936b 0xfd25d8c41b1061) (w 0x12ea5d9c40b0b8e 0xcc419585e90a16 0x2ede5d88834976b 0x102a5dcc2a11535))) (q (q (w 0x144c25f4bbb8b8e 0x9ac08c8220977b 0x18742bc867c977f 0x2f0e14d8a9a9783) (w 0x20f45e2c41d1061 0x20e420b8830978f 0x2f2e24386829793 0x341944bcd8afe)) (q (w 0xa6410a4bcf802e 0x7e45e9c07b17a3 0x20d25eac5eb04a2 0x179c2f5884d08a6) (w 0x28f63018a3c97af 0x10325ecc41d1079 0x4145de4bdb8c46 0x2ef62f683310656))))) (q (q (q (q (w 0xaf432e4bdd9082 0x2f7e2ad85fb0c6a 0x28325f0c2a70429 0x15643314be38bfa) (w 0x102c1d6840c97cb 0xfd41cb83f697cf 0x2cde59b83f497d3 0xc625f5c3610cc9)) (q (w 0x18ac4874bed83ae 0x21042f78af4921f 0x2fbe22880c095eb 0x132a5f8c3630811) (w 0xd442674bf38a9a 0x15342a9835297eb 0x19f45b4868097ef 0x17cc124821496d3))) (q (q (w 0x9b40b94bf983f2 0x23c4f14bfb80ae 0x2ff61ec89e38bfa 0x2fea192c325015d) (w 0x10ac1fa4bfb83e2 0xa6450f4bff8866 0x1c4e2fd87129803 0x28ba601c5db0cbd)) (q (w 0x17b46004a2f8ba2 0x159c4894c0180e6 0x301e0f885ae980b 0x20d447783d91791) (w 0xf644774c099762 0x2b4e0418ad29817 0x2f3a606c483094d 0x15345a94bcf8026)))) (q (q (q (w 0x2f3e4238bce96a7 0x2132607c1bd0b55 0x205c39f87631772 0x3a406f80d908a6) (w 0x1ff4418841b106a 0x12045f84c099812 0x259623e89649823 0x24c2609c41b1069)) (q (w 0x17ec51b49318d32 0x11f42408bce946f 0x305616c8312979f 0x305e23f863b0869) (w 0x30661d483ab0d05 0x1d8c60dc2991535 0x3a406c873f102e 0x1ff460487e101be))) (q (q (w 0xfc42ed865a8ffb 0x30262fe8391072a 0x26c260ec0d9092d 0xb6411949b1853e) (w 0x7741e0859c983f 0x308e0d185609843 0xca2612c3df0815 0x2bd44264c27810a)) (q (w 0x16760ec859c95eb 0x309a614c29b0425 0xb0c48f4c278126 0xbf634482fc8587) (w 0x149a615c5830b4d 0x1ff45e3452782ba 0x15c02c83288ffb 0x30b61b584068653)))))) (q (q (q (q (q (w 0x24da617c5111061 0xb341224937812a 0x30ce5e78bd89863 0x189c20583d91825) (w 0x20c461988310ffa 0xfc42288bd89867 0x30cc60983d90c02 0x82c1204bd99062)) (q (w 0x9040a48b749827 0x189c194820b07c2 0x2f645e443298ffa 0x30ce14c831497b3) (w 0x91261ac695123d 0x1a2432d4c378c4e 0x30e62fd86350a9a 0x8ea5decbbd0f85))) (q (q (w 0x30bc4204c3b85ea 0x173c5074c2f97b2 0x114406083f1184e 0xf64205840d179e) (w 0x20e4313841b106a 0x20f43fe8831082e 0x99c5de4bc5978a 0x2f6442087fd178a)) (q (w 0x2f1614c8a86977b 0x30f622985fd07e1 0x30fe229868b11b5 0x89a620c1490481) (w 0x2b1c621c0950c0a 0x9846178bb1106a 0x17a45de87e10406 0xcc41958bd91082)))) (q (q (q (w 0x2384426432b8ffa 0x23bc506843717ae 0x3a442886ad0baa 0x11c11282891422) (w 0x211c3c780950c0a 0x2ba420c7fd0406 0x2eda423c02d0066 0xca402e48419082)) (q (w 0xcac42380af01ce 0xca613b866080bb 0x17602e8c27176d 0xfb424f8a8710a1) (w 0x1cfc04e82570532 0x3a406f8763102e 0xcac42387e101b2 0x1145c1473f801e))) (q (q (w 0x2ba3b1c6270086 0x1ff402e87630e7e 0x7dc10a405d9082 0x205e0eb88428e7f) (w 0x2f7202ec05d1791 0xf642058bcf0692 0x106c41c88350c4e 0x1f843e18831082e)) (q (w 0x1ff402e826104ce 0x125202ecbc70656 0x724189432b86ee 0x1f8631389e68f87) (w 0x20e61018603044d 0x180c08c8083044d 0x2136241867c9083 0x20e2428c4871671))))) (q (q (q (q (w 0xc52563c25f0232 0xf1c4d64b398536 0x1bd24d6c68f06e6 0x2daa5d8c0830122) (w 0x188c204840b06ce 0x2ede312823c96d7 0xdc25dec61d09d5 0x26725e3c38f0842)) (q (w 0xd4091499d8c4a 0x2f3e25788529793 0x259622583df12c9 0x2f5e28285171149) (w 0x622573c2fb15cd 0x197c32d81a304ee 0x8c1628bc697b3 0x84c32582150c92))) (q (q (w 0x2f1e132823a858b 0x2f3a4bdc62b12f5 0x2bb40874bcf8a3e 0x1b2c35486bd014e) (w 0xe7c19646bd8d9e 0x3bc0798c28873f 0x14f45794bdd8be6 0x309e20b879295e7)) (q (w 0x28643d84c298f36 0x31163138b9c985f 0x2a76302809b1539 0xcfa623c2a10629) (w 0x13dc3c980f501de 0x10743c9433f8bd2 0x285e0a78a169893 0xf64477849d0815)))) (q (q (q (w 0x107420d879f0f2e 0x30a661486270f26 0x312e3be851b0f25 0x24de2ff8453126d) (w 0x1e22626c5e3044d 0x5c0764c4f81d2 0x15d2628c00d0026 0x31243cf4c53823a)) (q (w 0x14ec144866298ab 0x3c434b8c2e98af 0xe641a84c2f81ea 0x316e2ed841098b3) (w 0x3d607a80f11431 0x315250cc50709bd 0x11544774c5d81b2 0xb5c5d14c5f87b2))) (q (q (w 0x183c1288c5d0eae 0x3152614cc290f0a 0x142c5794c5d81d2 0x2bce3d885e70f46) (w 0x1e22630c41d0f3d 0x30a66148c5d98ba 0x13b4631c3af06d1 0x1e0412b8bdc98cb)) (q (w 0xa244ad4bdd9852 0x27b603989ec92b7 0x2832633c58114cd 0x28362fe84531806) (w 0x23c3998299189d 0x30a43c08289141a 0x1e9c28080f49807 0x285e3128a1698d3))))))))) (q (q (q (q (q (q (q (q (w 0x31ae1d6814906d5 0x3d23d5c7ab18a1 0x1cca07ac5010c16 0x300c3cb807b01be) (w 0x17b40778213042e 0x31840798c290f02 0x233c179858e9807 0x2e0c120823b06c2)) (q (w 0x1d5a628c6270292 0xd423abc2eb01ae 0xf2c2d74c61806a 0x95c62e4c6d8aa6) (w 0x1e4a62ecc290f02 0x2f8a3c9cc5d1806 0x1e4c3da4c0387b2 0x31243cf8c4f17ba))) (q (q (w 0x1e245ee87b48f27 0x3d607a87a697bb 0x1e6c3d88c5118d1 0x98c3048667184e) (w 0x313c34d8c54989f 0x18041fa4c4f8f26 0x11345f387aa98a3 0xf6431383f517d2)) (q (w 0x1eae2fe8c270f36 0x51c190c3210475 0x1eac049808501da 0x1e9a3d5c79304c6) (w 0xcfc61787a30a3e 0x18243c987ab0f2e 0x1a6c579433f89ee 0x147c07a47978f26)))) (q (q (q (w 0x1ec419f87b50f2e 0x1e4c624879f0d36 0x1d5c5d140f5989e 0x3d43c2824d0c12) (w 0x90207acc290f02 0x2814105840b18d6 0x1d8c02c80ed07c2 0x1e143138267015e)) (q (w 0x1e6c07980f11302 0x3d43c48257184e 0x85c0398c290f02 0x3cc07a878904ae) (w 0x30a43c085ed01de 0x1a2c3498bdc81db 0x3b43dc8c550f26 0x1c3a07acc4b01db))) (q (q (w 0xa640eb873301b6 0x3c40b083250f12 0x1cc586804d0426 0x1df412c8793042e) (w 0x1e0407985ed01da 0x13607a80ef1852 0x1b92076c3310959 0x1a345ef40ef8662)) (q (w 0x3ce04a8bb081e3 0x2caa07ac68f155d 0xe4c604432589f6 0xcfe2fd8b528663) (w 0x24aa256c5ff1261 0x9ac42046e58c4e 0x1cce22687c48e1f 0x2b2a3abc61515c9))))) (q (q (q (q (w 0x13e44ba477d8a06 0x1e1630d88488f03 0x2a2a3c4c5f7106d 0x18145a8450d8a1a) (w 0x1e5e3138b828f27 0x25ea1bec37d1359 0x1a3c3ff479b8be6 0x1e8e3458ab68f3f)) (q (w 0x2baa37dc52b0df5 0x187c56a47a78c2a 0x1ec60198b8c8f57 0x1f8a3dac2511749) (w 0x17fc5aa47b98bee 0x12d632284b48f8b 0x13be27785d309e5 0x1c3a279c25b0359))) (q (q (w 0x13fc5a34645840e 0x1e0630887808e1f 0x287a3c9c3dd0f25 0x9a43d847e38bda) (w 0xbf630f82fc8f63 0x1ffe28385131131 0x12ac08285f7097d 0xb0e22c82c2906f)) (q (w 0x117c04c83f3127d 0x28cc5c448418bfa 0x20de27d88369093 0x9cc0328b0f1315) (w 0x58410b82130356 0x18640fc8997046a 0x84a495c04d026a 0x7e44958161031e)))) (q (q (q (w 0x7410b492b826a 0x8b43fe81f91256 0x13fc2fb816582ca 0x14b408284ab026a) (w 0x42c10b44ff8e1e 0x24ae34589888e1f 0x3182498c1350469 0x270426f493f872e)) (q (w 0x6ae0d781ab12eb 0x179244dc89b1651 0x19824bdc6350c42 0x5c24c5c5550582) (w 0x1f6a4d6c057028e 0x1c04e49c18a26 0x2e3c621409d801e 0x289250fc0950c0a))) (q (q (w 0xd4c1fc4a8b887e 0x18243078814955f 0x22742888862956f 0x183c402489d9546) (w 0x26544254acb8c1a 0x2b5602b80ae932b 0x215a572c415110d 0x2bce20a8aeb883a)) (q (w 0xf0e1e183bf10c5 0x2c3630f84830821 0x192a594c425065d 0xec0544b2b853e) (w 0x1e4a5a3c2330462 0x102251ec089147a 0x1142044b518092 0xe3429f892896a7)))))) (q (q (q (q (q (w 0xe3602684bf097a 0x14fe318846d0cdd 0x13423684731251 0x269e02689a688db) (w 0x1a7a0fec04d03f9 0x134002469f809a 0x1a8e02686a2800b 0x1b3a354c04d0d51)) (q (w 0x13436846cf809a 0x1b2e02686ca8da3 0x1b1a353c04d0d4d 0x1340bb46c7809a) (w 0x24a6026892882ef 0xb125a0c04d1681 0x13435e42c5809a 0x16e62dc89cc809b))) (q (q (w 0x1af602b814702e5 0x4f24e6cbfd0e99 0xc52362c6a90d8a 0x109c24a4b5584ae) (w 0x2e2620683ad1707 0x13b25c6c8cf0481 0x2e3e25781490a3e 0x1cb25d1c12d02d5)) (q (w 0x1afa1dfc865077e 0x2ca35fc10f0d52 0x1aa435186cf0d6e 0x1b2c361813a8167) (w 0x3400987908277 0x2d0235bc891002e 0x2e9618a831b059e 0xf845d8c6270815)))) (q (q (q (w 0x2f7e082821697bb 0x25ca604cc671701 0x182c45449738bba 0x9845314c278c12) (w 0x1754132823e9853 0x1bbc2234c2f8bc6 0xdac2044c498d92 0x8c35f4c4b96d6)) (q (w 0x166235fc213042a 0xe862b6866f0742 0x313e0bc8181058d 0x4262f681090425) (w 0x13c262ac25f137d 0x3176311814b06ce 0x267a633c1af07ad 0x267e11d8a770282))) (q (q (w 0x31a6221807b13b5 0x297e048826114bd 0x2f4a635c2fb0d0d 0x106c4344bd38bf2) (w 0x2182637ca8d10ae 0x18946204c718836 0x31ce3128b8e9883 0x90a63ac41d10c1)) (q (w 0xda263bc7e108ce 0x28fc2054c79808a 0x31f628e84ec98f7 0x31fe276804909d5) (w 0x13f2638cc7110e5 0x17fc32e4c81826a 0x21ca641c5330a72 0x8c2642c0950826))))) (q (q (q (q (w 0x4d40b34c87826a 0x321e0fc8c869913 0x235a645c2590c16 0xdac20648d7849a) (w 0x218620b8860991b 0x2902468c62b11a1 0x11c44d34a418ace 0x32465a684e2991f)) (q (w 0x3222649c5431251 0x187433f4c8984a6 0x60c5048c82992b 0x2f242644a099162) (w 0x1cc3f14bc98996 0x24ee49d86e6992f 0x1b9a5c0c61d1701 0x6b264cc0830122))) (q (q (w 0x2140574c9b8082 0x19de0528676993b 0x287e1018261143d 0x14cc29c85fd0cb5) (w 0x327e2dc82308a67 0x2eaa650c3d91879 0x328e22985fd07b2 0x422652c9630815)) (q (w 0x120c3434109852e 0x3052653c5350a72 0x100c1174c1584a2 0x14e430f884c8807) (w 0x13e452045358a6a 0x4d458489808a73 0xb7c492484d8c22 0x1f8448484670eea)))) (q (q (q (w 0x6d2520c3d90c4e 0xa843a741b58392 0x18b421c86469613 0x32ae15083129953) (w 0x327a656c1c90631 0x2ccc64f4caf88ce 0x327a658c135109a 0xb64308884d0806)) (q (w 0x1246224403826a 0x10320abc15902ae 0x1b443814cb38092 0x32d6024836a8e07) (w 0x234265bc62b0c91 0x84a468c61105b2 0x1a9c37c4cb983f6 0x2d063548b409977))) (q (q (w 0xd160838345097d 0x1712169c2d31669 0x4cc3514cbd8402 0x7641894cbf8d96) (w 0x329e30f8ca69983 0x330e31684210c8d 0x14d2299c4530a65 0x63c4944cc58d16)) (q (w 0x7560ea8312998f 0xc52360c6c70d81 0xe1c2cc4cc9859a 0x4f21c3c5410c8e) (w 0x1cc628413d8d82 0x287430b4647886e 0x36418446c18ace 0x218444186270456))))))) (q (q (q (q (q (q (w 0x98433381870306 0x22c434c8a0898a3 0x19de23b86769413 0x332e54c80e70e51) (w 0x320c66586951159 0x3643ba88bd0512 0x22c4628880f05b2 0x1dd2504ca091052)) (q (w 0x2a1a628c9f301b2 0x3643ba80df1612 0x28260748a091052 0x1ca4584c1dd130d) (w 0x20a406c80e70eea 0x1a542998c708e53 0x325a299c729115a 0x14cc45847298512))) (q (q (w 0xb406045339122 0x14cc62888288eeb 0x37c3a748b19122 0x220c520887318d2) (w 0x17b414d862b1162 0x20a44488a090fe6 0x2504407474f8a66 0x20a4299829b0e9e)) (q (w 0x14ce4488a090fe6 0x14ca3a7c62313cd 0x24ea299c89101d2 0xc2405e86e713de) (w 0x36406f805700b2 0xe040c38183015e 0x199c64281838406 0x32640c14187901e)))) (q (q (q (w 0x80c0c388830dca 0x199c4148251101e 0x60e0748c9b048e 0x1fcc12b80e91051) (w 0x60e44885330306 0x32642e680df13d1 0x9841018a0f11ba 0x187c2418cc5149a)) (q (w 0x61e29a8693194e 0x20a43478ccb1159 0x14d465382cd0d26 0x203c0c387f28703) (w 0x20a41c0825104ae 0x218444185350d26 0x60e4488183116a 0x27f40c3c5bb09bd))) (q (q (w 0x24c05743818ace 0x60e63a81828a67 0xc4c4cb815f0425 0x2d1c00286b48a6b) (w 0x1fce30788d68dcf 0x59608284ab02c9 0x265a407c5fb0995 0x3fc4824829825a)) (q (w 0x21ce3458ac890c3 0x14fa2a3c5470c91 0x18a4337453f8c1a 0x1a5416148838cc6) (w 0x22462cc88aa8587 0x22b608282990421 0xaae15581770dad 0x28c22a3c29f0a8d))))) (q (q (q (q (w 0x9844a346d784c2 0x2d7c27748b1811a 0x22d6130896a89df 0x2b4249dc2651875) (w 0x994534494783b2 0x28260a984f093df 0xbbc17980f90311 0x29060c1823f0482)) (q (w 0x204a00ec01d164d 0x80c45a4a6984c2 0x364073870c916b 0x2bc63198af095a3) (w 0x134a593c2e31725 0x134e08281f90202 0x14742bc84af1779 0x27be31089ee968f))) (q (q (w 0x912076c0ed0b89 0x11643a14b5f8c42 0xa4c65c4b9390b2 0x2b6e0e88ada9877) (w 0x2082628c0d90e61 0x225a638c6950d2e 0x1a2c4104c758d32 0x31d44174c838d1a)) (q (w 0xa8c1084c759906 0x15e464a4c858202 0x12bc2bc8c7c9933 0xbd43404c7d8c3a) (w 0x4d42714ca78c42 0x1fac34a87f489c7 0x19a42b380ec9973 0x19a62ec84c881db)))) (q (q (q (w 0x3316257851d0991 0x622178c18305e1 0x60c39a41898306 0xad60c182b48e6b) (w 0x263215fc183057d 0x60c4e2498d8306 0x23d60c188f4938b 0xbea4a1c1831285)) (q (w 0x60c53342fb8306 0x263e0c1898e94cf 0x288a356c1830d59 0x60c5084a238306) (w 0x29de0c18a769423 0x4a006c1830019 0x60c00b40138306 0xbf60c182fc802f))) (q (q (w 0x2d623e2c1830f89 0x60c5a54b598306 0x2d5e0c18b569697 0x296a5b1c18316c5) (w 0x60c5ec4a5b8306 0x2b9e0c18ae697b3 0x3022635c18318d5 0x60c4cf4c098306)) (q (w 0x267e07487488307 0x343d74ccb81ba 0x3400b8740999b 0x334600b8700999f) (w 0x3400b80130f19 0x5c0098ccc99a7 0x3400b86ea999b 0x245606b891499ab)))))) (q (q (q (q (q (w 0xc164c78305175d 0x335e2eb82051525 0x84a48dc5c71235 0x4c6684cd98b7e) (w 0x6341894cd1801a 0x1b3a66dc2130d7e 0x1cda66ec28b052e 0x33643254cdf8542)) (q (w 0x3ec07b822699b3 0x338e2b2868299c3 0x31464ac8c510e91 0x339606880d50e15) (w 0x339439880db0e19 0x1a241828b3c99cf 0x2cf616b8b1c860b 0x206040808b0f21))) (q (q (w 0x33a60f281eb0311 0x38e06980e30ec1 0x1cf2675c6b9021d 0x33be0748ced81be) (w 0x3156301811918a9 0xbe617f82f90311 0x60a17fc3af0cf9 0x4c00c418385f6)) (q (w 0x265a678c00d002e 0x67c3304cf3859a 0x3e44b5878699eb 0x82c620496b81f6) (w 0x33e6073870a99ef 0x4c66a4cfb81be 0x333e0098cce99ab 0xc62177c2ef0311)))) (q (q (q (w 0x214a67ec2d5039e 0x12f2429cc410bc2 0x33fe07f84bd8a76 0xbba680c2870311) (w 0x63418d42ef85e6 0x2f3c4b88b8e9a07 0x319c1894b8f8c4a 0x1a544164bcf8ce2)) (q (w 0x2bfc1894c678d36 0x341e2b7859a9a0b 0x19a2429c52110a5 0x1c4c291854d0bf6) (w 0x319663284f08cd3 0x2f62684c97109d9 0x29043564d0b8602 0x5ca520c203008e))) (q (q (w 0x4542ba4d0d98f2 0x34462be84ec9a1f 0x1c4a689c5830b55 0x159c50e4d158d2a) (w 0x153429184ca943b 0x34661cb83509a2f 0x8824eac9c313a9 0x129a15fc08d057e)) (q (w 0xdcc1bb8395183a 0x341a60ec55f0cb6 0xcc62c4d0795fe 0x89c68dc4cf0996) (w 0x324a68ec5d30bae 0x6cc3384c938a82 0x161430e892a9a3f 0x348e18386809a43))))) (q (q (q (q (w 0x349622584571999 0x233c1d78ce91a19 0x52462088530412 0x233e16e8d0490a7) (w 0xda21abc3570f01 0x283c19a4d058b0a 0x349e0dd815a9a1b 0x24a2694c17502e2)) (q (w 0x152221cc4410872 0x3e40b644419976 0x92460f4cbb81ee 0xb7c51d4c1f83f2) (w 0x3dc68b87b29a57 0x134e08184d28f67 0x1a04078c0f105e1 0x19fc1d88ac89a2f))) (q (q (w 0x159c3bb4ac98c6a 0x34be0e2823a9a5b 0x1ee2698cc8503f9 0x6b23dcc21112b6) (w 0x17ec5f9495b84b2 0x34ce54187c697e7 0x2282429ccbb10a5 0x161c5c049c19382)) (q (w 0x224c285888a9703 0x34d617787349977 0x13c20dfc1bf142d 0xbc45c04d099a12) (w 0x1bca5c0ca67057a 0x34de00b800d0026 0x34e62d3857d14cd 0x2eda69dc33f16c5)))) (q (q (q (w 0x9e6674827904ee 0x2ede2bc857b15dd 0x198469ec5550311 0x197c2ec8639168a) (w 0x2e363128b8c9a7f 0x16926a0c55315dd 0x2d140c44d438b06 0x2e626a2c5d90c72)) (q (w 0x16344e74b998a3a 0x33763548cdc939f 0x351e32d85d91791 0x273a37dc3890df5) (w 0x9dc16349cf9592 0x24ce31489329a93 0x15d62ad8cf50ae9 0x285a67ac6290cb5))) (q (q (w 0x4041094d4b8b0e 0x1bc21983e49a9b 0x8244ce828700df 0x13e02781668867) (w 0x297a0b3c36509e1 0x99c4d64a5f8406 0x21463458850935b 0x1af2636c69518d9)) (q (w 0x179c4d046bd84ce 0x251e28c89469343 0x1eca60fc615183d 0x18945a247b381fa) (w 0xbf624982fc968b 0x3222387c5f70e1d 0x18846354c898a0e 0x2d963118b6498d7)))))))) (q (q (q (q (q (q (q (w 0x138a652c6271949 0x17d41a244e38c32 0x17d62f78a20868b 0x34d21adc5f306b5) (w 0x17cc6344a21802a 0x2136127884c98d3 0x335a69ac615193d 0x171c68e4cd78406)) (q (w 0x324e2958c929a3b 0x1ab21c0c6110701 0x4dc0d546ad99c2 0x2e961278ba48357) (w 0x2852201c24f0805 0x19b40764d4f8492 0x19b630a8c8681db 0xe32269c24b09a5))) (q (q (w 0x186c026438d960a 0xb162f982c4809b 0x2ea23d9c5fb0f65 0x9945104ba984aa) (w 0x31a61538c689443 0x19b20d5c6190355 0x18e469e466d8496 0x16b269ec65f0cc2)) (q (w 0x11dc6954d518b06 0x65e0cb859a9aa7 0x2432182c4890609 0x1c0c1af439b8736) (w 0x1d0c03d87e486bf 0x273c13b83068e07 0x20fc3e3490d989e 0x1f3c27d87d09aab)))) (q (q (q (w 0x14443e747d18ffe 0x34ca3e7c83f1aaa 0xd423ebca830fae 0x178411f47ff8722) (w 0x67c5e44d338ba6 0x22a20cfc4af1732 0x60a5e4c8a109f6 0x2b640c4418384ce)) (q (w 0x217256cc5ff131e 0x22626aac51109f6 0x35566aa885b0a0a 0x21725c7c1c7171d) (w 0x1ee26abc8630a02 0xe409f47b9820a 0x15340cf8c348073 0x2e04476413f8a3a))) (q (q (w 0x2e0601880c0833f 0x17f431a893d11b5 0x85416689dc927b 0x72c5a149dd862a) (w 0x1a5434488969687 0x6540c6859e9ab3 0x35760de81889ab7 0x117c226845b19e1)) (q (w 0x12bc08d857699e3 0x2e3e5c78c729abf 0x25ca639c39907e1 0x35862ee85e3156a) (w 0x358e146829d0d9d 0x359614882a30d9d 0x8426b3c39106a5 0x2f7a681c2971a06))))) (q (q (q (q (w 0x13844cd4bdf8bee 0x145c2cc44e1983e 0x35a60eb81688b33 0xe0c00980170665) (w 0xfe26b5c34f0692 0x345ab8017066e 0x1326b6c3830026 0x1ff40fc81050202)) (q (w 0x116c6664d6f845a 0x9ec1634d71889a 0x7640e786c49ae7 0x307c60a899b014e) (w 0x1b2c36184e09aeb 0x1a7c358807e89c3 0x99c67b407f80ba 0x13d41da804a8d3f))) (q (q (w 0x24c3c843b586ca 0x27fc16346b1810a 0x3074331869901b2 0x278c61e8b8f067a) (w 0x8ec2ee82091756 0x114c2fe8c4112c6 0x27fc4e846998292 0x2e3e14c874893a3)) (q (w 0x1f8c10980231ae9 0x307c05081f90bda 0x29e0538aec8143 0x2bb639b8a8f0eb5) (w 0x99c69f827910a5 0x114c2fe85210292 0x1e2c13cc6250d2a 0x3a412b824d0ff6)))) (q (q (q (w 0x27d456048539936 0x2b0a60ec10513eb 0x17f43dc883b00e6 0x20ec4f682109587) (w 0x1b4459f49ed820a 0x1d403c86a8967f 0x34fe1a98c3c99ef 0x2e6267bccf71ac9)) (q (w 0x7e45604d758bf6 0x35e61d485aa9aef 0xc9a498c1f91261 0x13426bdc1f104da) (w 0xbc460443ef87de 0xf6c2f242bd857a 0x302607d80fd0706 0xea42aa819b0b55))) (q (q (w 0x5e40bd83069afb 0x35fe2ec8a36860f 0x1c4c33486371ad5 0x157c1cc80c08cd3) (w 0x157e31a85fd11b6 0x14ec1fc833b0f11 0x105c42c43f98bb6 0x170425e8b729b03)) (q (w 0x17f45618ac10bb6 0x197a25ec10508a6 0x12f41448ba107f2 0x114c2fe87b900e6) (w 0x12f62ed83f087f3 0x344a3dcc51307f1 0x360e1578a6716c6 0x18845738d7d1311)))))) (q (q (q (q (q (w 0x11fc5e04ae78afe 0x226c3dc8cd49afb 0x114c07a47b99936 0x1f6c64d83f89137) (w 0x1ee444d88a11382 0x1ee655985530e66 0x1f6c45089c107f1 0x2acc64d845311b6)) (q (w 0x17dc1fc47b98f72 0x270620b88669137 0x1e7a66ac4531872 0x1dfe3bf87db012a) (w 0x17f43cf80f51811 0xb5c188479f88a6 0x20bc397877b03ae 0x176c1cc82890f3e))) (q (q (w 0xfec07380d90baa 0x25447786e1141a 0x1dfc188cc9b08a6 0x361601a8c428eff) (w 0x1e7c40a8261143e 0x17542ed85e30732 0x25447786e107f6 0x3614370479f88a6)) (q (w 0x2541018261143e 0x154c56e8226943f 0x2f8c1fd86e10bc6 0x12fa56ec4530bfa) (w 0x41e28a81070682 0x21621a0ca671a79 0x1ada25fc88b0a22 0x62228ac44d08b6)))) (q (q (q (w 0x18e46878ce91856 0x30ae291854d0bb2 0x17f44888d411741 0x154c6b64ce988a6) (w 0x325c39985fd07f6 0x114c3998ce90512 0xf6c13d8c16992f 0x244449e8ccd058e)) (q (w 0x17f43fc80df16da 0x2db443342c788a6 0xb1a674c7331a6e 0x60c66742c7992e) (w 0x129a0c1cb6d127a 0x60c57784970796 0xb1c22980d90e66 0x224557418387fa))) (q (q (w 0xf6c60b80b90012 0xb1c04a8d6c858f 0x21042fe8b6d060a 0x114c4c58ad90302) (w 0x105c40d42c79382 0x114c07a89c0860b 0x178c54e8352892f 0x23bc04a826b0dc2)) (q (w 0x2eac69f484188a6 0x19a254ec4530bfa 0x1ac41fa4aaf9856 0x114c04a855e9857) (w 0x333e19b8c3c992f 0x305c47789e31ae5 0x17f4229891107b6 0x234c4778d48982f))))) (q (q (q (q (w 0x129c06f83ab1832 0xd9427a4c19890e 0x355a0a8c58902a2 0x7d40b54bd797ae) (w 0x313c095890d0296 0x175419b80e7015a 0x23c04980850156 0x244406c855f0f46)) (q (w 0x7d622985fd127a 0x1d643c588330f05 0x36464b822d03ea 0x24e44b581f4921b) (w 0x23c056890d1a92 0x244464b8d610abe 0x7d622985fd127a 0x273a486c383066d))) (q (q (w 0x24f40618d49189e 0x343e22985fd1222 0x2b62690c4871a41 0x4d40b2498b9316) (w 0x2b6620a8d8082cb 0xc625d2cd631749 0x2e965d282d50396 0x27d269ec0511ad1)) (q (w 0x197c46d82890a76 0x27d631a81050bfa 0x62269fc4170f8d 0xe40b041e983d2) (w 0x18a458f403982d2 0x17f425e865e82d3 0x350609a8380897b 0x5a64fe81691721)))) (q (q (q (w 0x2e4429d85291a8d 0x2c7a6a3c5fd09aa 0x17f45618c1d0bb6 0x4c429f838c9587) (w 0x2902098c5670956 0x23aa1c6c09504c2 0x22ca1acc56906b2 0x6dc1eb45698982)) (q (w 0x6de2de88c90cde 0x210c68181cb03f9 0x19d40d984e087af 0x16f6042870489c3) (w 0x4f2464c697180d 0x1ed411a82d5059e 0x14ac296889091d7 0x2c7e1288cfc9123))) (q (q (w 0x20024eec07313b9 0x208a603c8110a2e 0x206a60ec82509f6 0x1d4267ec8230a22) (w 0x206a681c7430a2e 0x13226abc8250a0a 0x35ac00680130672 0x1ccc19883ab002e)) (q (w 0x7c434b88c90b4e 0x219a198c54d0bfa 0x1f926b0c8a90a0a 0x208a6b1c7ef0a0a) (w 0x208a6b4c82b0a16 0x3a44a487c107f2 0x35b65598c9b18e2 0x2b646b9c0e90609))))))) (q (q (q (q (q (q (w 0x222c0b287ea9b03 0x223c44687cd100e 0x1fb464087e482cb 0x1fb63de87dd0fde) (w 0x1a543e383f910b5 0x2acc0b287ed082e 0x59627987d1082a 0x217440084030621)) (q (w 0x2b6434a84170f8e 0x1f446c0830b02ca 0x326c4a0877e82cb 0x1d7a188c30b0d2a) (w 0xa24188879f150e 0x326c04a80d9141a 0xa244a043118d2a 0xfe62a686951742))) (q (q (w 0xfe43bfc4171001 0x2b640b28c9b19aa 0x2b45bc41659b02 0xfec62785d10c72) (w 0x30d468a8c3912e6 0x35b406c83f98a9a 0x1a5422980e912aa 0x59456c84151092)) (q (w 0x2b7426383fa8f3f 0x98404a8c430dc2 0xfee101869508a6 0x1e7e56c81650f3e) (w 0x1a543de8aed0f71 0x1c923dcc0df01b2 0x1c5634a87151136 0x12f42a9809306a5)))) (q (q (q (w 0xc6c1448ba1141a 0x114c3dc871503ae 0xfe407386951936 0x1a5422980d901be) (w 0x212456c81650616 0x2b640b283fb0f3e 0x2a1c4998a5682cb 0xfee074881a87f3)) (q (w 0x156460c8c1715d1 0x17f461f8911127a 0x105c42e44bd88a6 0x1e7e2ed88ee8e2b) (w 0xd64145813110cd 0x143c0828ac313ea 0x105c43187e510b6 0x1834559845300ba))) (q (q (w 0x326c0b287d71a7e 0x26f2098cd8115b2 0x5940988359812a 0xa2418d413195b2) (w 0x1bea287c1d91222 0x167429f84730316 0x159c0b48d471722 0x218c0ec850f10ce)) (q (w 0x190402e84170f8e 0x326c22987d70bfa 0x360456c81650966 0xb243b341698262) (w 0x35ac60c886701b2 0x1b841ed82890582 0x114c04a88ef141a 0x1f1c43181d90616))))) (q (q (q (q (w 0x5940988169082e 0x2f7a098cd8115b2 0x3643b3416980e6 0x219c287cd530593) (w 0x4c4345841710c6 0x1c546c08ad902ca 0x325c2ea8d0e8263 0x114c34587a30abe)) (q (w 0x14fe35880ae82cb 0x1ddc3bd83570ecd 0x1a5424b818286af 0x1a5424b82c68307) (w 0x125c67441838306 0x1d9a163c695082e 0x94406c82c70cee 0xffc51d42c7882e))) (q (q (w 0xffe20b88630f02 0x594433885b05b2 0x2b646c0830b058e 0x188460442c7882e) (w 0x1e1c3dd863516da 0x1a542fe84970306 0x157e2a98840892f 0x18a412b8b730fca)) (q (w 0x114c2fe8a5707f2 0x36420b87670d2a 0x4c424b8d810262 0xb1c56c8d810616) (w 0xc2c0b289c0858f 0x5961638ad91b02 0xb7c33380d906ad 0x105c42d435787fe)))) (q (q (q (w 0x3604163816506ae 0x2abc68a416595b2 0xb1e2c987b308a6 0x20ba1abc0e90979) (w 0x2b641ab83f981d2 0x1b821abc41518ea 0x1a2c60c8c171ad6 0x156c22985fd1222)) (q (w 0xe0c66743ff987e 0x21404980131ad6 0x1a2c1ff8c19182e 0x156422985fd1222) (w 0x27041ffcc3f0ab6 0x2b640b283570616 0xb1e34a82c686af 0xd5c20b850f10c5))) (q (q (w 0x59456c82c71b02 0x9ac62641318262 0x1f942d9811911de 0x7d634581f482cb) (w 0x2a1a1abc1c91829 0x4c438a44978512 0x13b402483688263 0x315c3c444bd89d6)) (q (w 0x1b842ed833b1076 0x143e22985fd17c6 0x1cc04788ad0e85 0x1f1c42d87e50a1e) (w 0x2b646c084171936 0x60c39983828a1f 0x7d43458d2116da 0x60e56c81310cce)))))) (q (q (q (q (q (w 0x4242008b1709c1 0x7e460f899b05b2 0x216c42f87e510ce 0x4c426a8183082e) (w 0x143c128830b02ba 0x99c34c41f59b02 0x1e5440082790707 0x4c41fe8183082e)) (q (w 0x3604185850f15b2 0x12b418241f583ea 0x7d422988ef0bb6 0x287c188427995b2) (w 0xc4613c8ad903ea 0xc441ac868b1381 0x8a21accad903ea 0x25464d8035163a))) (q (q (w 0x12b616c88ef0bc6 0x1f1c43181d91829 0xcf43318289082e 0x1b842fe8359095a) (w 0x114c47785db012a 0xc4413c8ad903ea 0x2b640fa8a1f0efe 0x17f42af8b7284f3)) (q (w 0xc46229879f08a6 0x33841a58ad506e9 0x9ac42087930dc2 0x9e40fa8ad90bfa) (w 0xc520fac1f5012a 0x2a7c16f841712ba 0x36455083050306 0x2ae4074885301be)))) (q (q (q (w 0x227456c813107fa 0x2b6418881f50f9e 0x60e0fa87cf113a 0x8a203fc06500fd) (w 0x263a0fac663098e 0x206a0a8c33302a2 0x3a43e38863159e 0x326c22985fd027e)) (q (w 0x105c0c18ad90262 0x9e606f8742827f 0x3a440d813f0532 0x4fe20b8ad90fca) (w 0x35ac1a7815103e9 0x178c1ee83db0dc2 0x23bc04a85d50bb6 0x17f420b8795027e))) (q (q (w 0x114c0988183095e 0x52c0b3413f95b2 0xf741ed83371ad6 0x12bc5f186e10baa) (w 0x2820a8c51f1abe 0xe0c40040a184ae 0x23c3a182990142 0x206c1ff886702a2)) (q (w 0x1e540b2886301d2 0x104c1fe805d082e 0xb1c22984d50bfa 0x4fc098818315b2) (w 0x25467081508143 0x28456c85fd04d6 0x2860988183027e 0x2242098c3af0b19))))) (q (q (q (q (w 0x223a09fc8ab077a 0x54624f885f083a 0xf64438841b10bd 0x22cc440815102cb) (w 0x59e65a823a82a3 0x209a0c1c3d9080d 0x19d20fac7f106b6 0x8ec65282cd08ce)) (q (w 0x102c23384c0858f 0x14b450c43118c12 0x59418843598a5e 0x2dd20b2c80d0c4e) (w 0x15ec538431187c2 0xef62e684068707 0x596440816502a1 0xa1e193828716c5))) (q (q (w 0x9d21ffc12f197d 0x17cc50a40b18162 0x1034248836a84eb 0x185450544ad8816) (w 0x13ac02481548983 0x1a2c3d544e189da 0xdec39983d08a1f 0x3c1b543d186ee)) (q (w 0x2e613d80b90812 0x2e605c8bbb0cbd 0x259405c86231849 0xdec06f80d907be) (w 0x31ba05cc44b0c6e 0x112c25380e707a2 0x28440f40b98172 0x3f42f243d1903a)))) (q (q (q (w 0x124122452f81f6 0x163623e80b88abf 0x16ce3f384130fd1 0x1bd231bc47f194d) (w 0x1e7234cc0a10826 0x182444446e194c2 0x1e06313840c8df7 0x188c20385df09e9)) (q (w 0x1e7e30f892a8f0f 0x1eae24083610811 0x239a3d9c41b1a6d 0x106c37a47b98b8e) (w 0xef62e383bc8f8f 0x196a3e7c5d112c1 0x1f463e787b9126a 0x16c632685b10c9d))) (q (q (w 0x1024206842d0929 0x16141b08bbc8c9b 0x150c29e86be8faf 0xa7c147846c8a87) (w 0x206c20e88208fdb 0x203620e87e48fe3 0x20ee30f848310e5 0x21065a3804918f9)) (q (w 0x3532429c45107e1 0x2dc42054873854a 0x22462e885db0c52 0x226e2e785e317d1) (w 0x239e2c689691a6d 0x24462eb85e3080d 0x24ae19a8337080d 0xa2406a86f10e21)))))))))) (q (q (q (q (q (q (w 0xa2445e87650dee 0x1bae3a086f70dd6 0x152a388ca6b07a1 0x8922a5c6d10dfa) (w 0x83c14482a11232 0x1cd40e38b8c8dfb 0x2a2239ac179029e 0x28443549338536)) (q (w 0x3f427849358826 0x2842d9495d81f2 0xa6c18945b38fd2 0x25a62a68d7492c3) (w 0x27d61ec85fd0a5d 0x91c12889790e81 0x282e008800b002a 0x31924f3c48313cd))) (q (q (w 0x283607e80f90022 0x2c50ac4170de5 0x1e7450cc0150022 0x24643028228943f) (w 0xa2414d82a10f06 0x2c37a80f701f6 0x3122530c011002a 0xf6463d4a6b871e)) (q (w 0x4400a800b0dea 0x1edc44889f494e3 0x5400586f514e2 0x18d44fa4a718022) (w 0x1edc530831493eb 0x282c538870513ea 0x5400586f50dee 0x23dc38249f58022)))) (q (q (q (w 0x1d0416b82d90eb2 0x1bd44fa82cd048a 0x5437b80f901f6 0x11ea4fac0110016) (w 0x120c3cf4285850a 0x188c20d89f488f7 0x2c37987a9143e 0x10223cfc0150022)) (q (w 0x10dc2d847a98762 0x9ac62149f58182 0x103250fc0f701f6 0xf6431387e1170a) (w 0xcec25c89f494e3 0x1409c86cc8973 0x12d42118067065e 0x4e625587ad0f1e))) (q (q (w 0x2ff45f18c010031 0x29c43a083d90dee 0x44005879f09aa 0x1a3c691432f802a) (w 0x18a430f88f70906 0x1c1c470864b0e0a 0x12e4321896f0272 0x1cc4c981cd0216)) (q (w 0xcbc3db8a610fc6 0x1d040fc841d0f42 0x13540c2817f14e2 0x1bd437b8a0b0c16) (w 0x4400a800b0e12 0x1e7c27d84ab0bda 0x187c29741398f2a 0x238432587050c52))))) (q (q (q (q (w 0x1f8c03983f5086e 0x2c37a83d914c2 0x5fe2f68011002a 0x1d6447b89410f75) (w 0x2ff400c8299117a 0x29c43a0817f0f6e 0x5400586f51416 0x4e43d286010022)) (q (w 0x1c2437a879f09aa 0x4400580150dee 0x8a413086ea8273 0x3cc6218605143e) (w 0x3ec37a81390f06 0x1bdc3848a0b01ee 0x4e6008800b002a 0x34d20bfc5071099))) (q (q (w 0xb640bfc17f1666 0x106c3794185826a 0x4e4008800b002a 0x156426841399432) (w 0x18d43448a36839b 0x108e2b88284865f 0x3a43d0841d0f29 0xa2451344b58272)) (q (w 0x3f407b89ea8a5f 0x1b36132897881fb 0x2112171c2e31669 0xbac33646eb92b6) (w 0x3ec1348c428cdb 0x119c46340fb81ee 0xb644da8c148eb3 0x10323c7c5e70c56)))) (q (q (q (w 0x12d419b8795866a 0x1e9616f8a288f3f 0x257c35b841d1a6d 0x189c3a082eb0eca) (w 0xde419b8335081a 0x1eb625a837506fe 0x24aa3ddc60107ed 0x18141f8484588ce)) (q (w 0x1e345978a3a9257 0x1eb425a83350c46 0x187c3ca478d8f3e 0x12d419b878d0e0a) (w 0xaa468389288f1b 0xa56222843b052a 0xde43c684171691 0x1bcc25a837f06ea))) (q (q (w 0x1e7e240840a8f2b 0x19223d6c68b0171 0xaa63688c930552 0x26841d082951095) (w 0x215a14ac53d0c56 0x2bcc43d496f8836 0x1e4c02b870892f3 0x46410f80af18de)) (q (w 0x2545ca421f822e 0x91c10f8c6f136b 0x95c3f4820309e6 0x31ba10fc251100a) (w 0x80c123821f1886 0x94440282570fd2 0x15c02c8708843f 0x27664ec8ac089e7)))))) (q (q (q (q (q (w 0x2e021c1c3610705 0x153c26449eb806a 0x282e2468c2493eb 0x212a4b0c1d912c1) (w 0x2d9c613484b8b7e 0x214c57746078c0e 0xf64240847d1ad6 0x148c19848538c02)) (q (w 0x286620e88968663 0x205250fc7e110a6 0x1cc4918a1f120a 0x287e43380ff10f2) (w 0x2a6c530c0d90ef5 0x22ec22a87550542 0xfd43f0881517c6 0xf643008a1f10a6))) (q (q (w 0x219a429c3f910f2 0x2abe44b8a1f883a 0xeb46b5485390a6 0xf645b5840d084e) (w 0xec42034ab38c46 0x1ea2203c62309d6 0x113c00647a9875e 0xd845004ac188ba)) (q (w 0x11240064a018c46 0x22a2561c9eb08a2 0x248c5a7495392a6 0xf64094820f0c0a) (w 0x55a56ac87910a6 0x2ea412288b909ca 0x35c417826f0d3a 0x2bbc24a8393019e)))) (q (q (q (w 0x102c45d8427075a 0x171c2e785fd081a 0xf6405789eb07ee 0xc401a802b0fb6) (w 0x5e40cc81a10ff2 0x2b5401a8a49024a 0x21e442988a10932 0xfdc2408bba8057)) (q (w 0x4961ec80311586 0x2245778c110e09 0x24ac1fb84510892 0xf6409281290c0a) (w 0xd44908128824b 0x214c0158897024a 0x4a43028b4f10f2 0xac44b8125006a))) (q (q (w 0xae429887907b2 0xf6423e84491765 0x1c406f80bc824b 0xd9c4a941298e0a) (w 0x12140bd8a9f0252 0x1814206840b0256 0x17a407f85c70b9e 0xf6401a833b1142)) (q (w 0xd41ec8b4f024a 0x3fc4a94129955e 0x214c45085e90676 0x10341b385bc82af) (w 0x55a0ccc3d90c46 0x214c09481991792 0x2862094c03510f2 0x1b9438241579942))))) (q (w 0x1d54417808704c6 0xa9c14d881503ee 0x1cc1088905042e 0xac07f80311246) (w 0x214c45085e910f2 0x57 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,3837174991453258162181),(21,628938525807874115913147646008),(28,5963285945831437142467741565132836),(32,15099961385),(35,9002839869819446468756),(38,9683563503006389360226722564636575695824484450308),(39,31434764786843090300485639),(46,67),(47,5476443726140886604736308961148934),(49,292764765259030545),(52,102265185853589),(55,117661972979867),(63,3099179117818564100100),(64,1008892638194090080),(78,954862087519248519),(80,16980287575),(83,35666521664332205174104071),(88,36874525164759746403885085),(89,9683496604854182252543147880195918343189731262468),(92,1153060607929073883),(96,120960574849172),(102,4280113054993441464356),(113,123705594740766),(118,8194407951708271570803958917775410),(119,218259904036963),(120,9408979014204631015586),(121,99515802632276),(122,1148550411231920335),(125,117110941851811),(126,1099005867796832419),(131,4280099542543949438981),(132,3726535067654991265837),(134,10773132750418941878276),(135,10773348923201055662084),(145,810742502202318980),(146,1013430327111753876),(147,1026915284316102788),(148,9371914371677306208340),(149,1026919682631049348),(152,1080995317645107374),(156,1573027),(157,262460819745340580137078677510),(158,262474118076930293647676858374),(159,1080922741421121609),(168,8456593494),(170,819750800968704134),(171,76776124566421280654344265),(172,1035923583082487942),(173,1035927981531652230),(177,74357940935336641697374386),(178,7181353014),(179,8486430124843791220919),(180,5497584628317693558825),(187,1806001728584532012),(190,633898146676441616215547707565),(191,4361032532687325838798733808312358),(193,1108007568553976006),(194,64984448741187539872178217),(195,4538430527368699109414),(196,102266259734690),(203,4169459613796068098093),(207,77078356151939224357576866),(213,3837386668883222863919),(214,11274756136),(216,4353683833214512521231),(218,105015239254072),(219,906210496505607186337577459790),(223,8560329707621518287023),(230,76473561133181838802059428),(234,4169256928723025199149),(244,8892168410377017901201),(250,7084360440965059412075),(254,157908631861047200754963323571792169304070),(268,756686656652083240),(271,117653516066873),(272,846777897163456660),(277,1107989974287311029),(279,279253966913847318),(283,1098995421160382485),(285,104465954168998),(289,572025880072405054),(314,4611956265195047133204),(316,15100084252),(321,9076897086833086128283),(322,2150173131189928875084353894891550),(323,42540367064263657467487037007441707162),(330,2576175540341064609140986591330333),(340,4560672554556052876716265463093521489265541149),(341,307041168638452088749129302044),(346,1139514621251829917),(350,77078356160951919358484642),(351,6789217066326187851933),(353,9335137994716411764893),(354,1393962650317419330517230361919151664936402950),(355,7932928714642998419566),(356,15100084254),(357,1135011022027219100),(361,572022031244599355),(369,572022031244550199),(375,869299743725289634),(376,1148524020670759074),(380,860288145685758111),(381,1148522920622260386),(382,77078356138419626764943519),(383,77380661420849020725223623),(386,12885614656),(387,864796144030818462),(392,9076834035888882344073),(395,101167351193639),(400,1157531219455828134),(402,60480052568102),(404,9445872506202152755387),(405,9371954918370355814558),(406,12027736546106405347334),(407,1148557009375502524),(408,9335137994715606556841),(409,887298196832829572),(410,896305396087570564),(411,950348591616016516),(412,124804368744580),(414,130307430326404),(415,9445872508951535780027),(416,633901773675301922483341738146),(418,3837377684775725506565),(419,11953868503918762827780),(424,116561924366468),(425,125358017388676),(427,797206957395509303),(428,531483586814353446),(429,563017030878896181),(430,12027664488512367419398),(431,311994441502579288907440308268),(436,117661570228358),(437,126457663250566),(440,15053020595190753755202),(442,923326993851793540),(444,932334193106534532),(446,77078319244940828349309135),(447,986377388634980484),(448,4685981958661636603942),(449,74357830281905344760963279),(451,37783433390990833404936269),(454,76775866442608637042401442),(461,77380661434362020106969276),(463,12027736547755672788998),(464,38387896309805347112812623),(474,74357461319989074437668999),(478,134705074331846),(479,1134986279256858705),(481,131947905556497),(488,1139528366354497600),(491,157908631861059581364392708977159911407622),(498,981902380739747986),(501,414377900465750036),(503,40546241087151246373718810008516706468),(505,1130537661654278292),(508,139653077254208),(509,15100084288),(511,2150098843603716459575852614696964),(513,38387232159450402621153321),(515,70126220951342273326080198),(516,14899929286),(519,572025877857574941),(529,172881887584468717800025651669693069017118),(537,41543324348218522390642658449754120375),(540,2535563671855448907461402672087084),(544,277331515939669825596911108140),(564,572022030372397118),(566,2576128491667288936085707345477676),(567,122407650373614628820762655),(573,1148557009174143191),(587,851250152923922463),(591,140202833797330),(592,105565330546729),(598,9076834030390988759174),(600,15436906723),(602,163),(604,64380760693730304969900069),(606,74357719601440902302318798),(607,125359358812256),(608,38387453524891685272084527),(614,1062977070777794724),(617,21103644531929143198848045331077283846),(624,609138438975003871658447847592),(625,4058752127206894788649),(631,70126220825214540153864254),(633,963863238788849750),(638,463926292795432998),(639,3800484173536549052457),(646,4612194980715517452305),(647,631425893449107672498691563726),(650,9335061429123894853728),(659,128108541542441),(663,121508719485053),(665,117110337503365),(666,19608465858292478390265315173784240169),(667,292764765796040735),(668,4686036006804967432240),(671,8265100712906706698336),(673,1393954484703971648327985273939326161924538374),(675,4612235521360380043309),(676,13429734148748914294828),(677,307042076882518952194490089516),(687,9076694405056833142919),(688,1135039063399170220),(689,1135037413527748780),(692,139645896450142),(693,35667481111223211684913193),(698,77380587552798587014054061),(699,8560320698775009263749),(709,117661972824128),(710,1153060607929049303),(711,1144046262788145326),(712,1144045712428351662),(716,508967238280806473),(718,4169459613797343305769),(728,68726725247036),(729,139102583685172),(732,69825297104947),(762,4612194982366663966756),(771,1144032516946059383),(779,572024230469492798),(791,563013731270271035),(795,77380661420837475651690679),(798,9408947493956987871391),(799,74357940935341590908985522),(801,4612172464368527114300),(802,125906229469331),(803,1031441426749825045),(806,76775866352537745550262430),(816,1153060608667254972),(818,1148536116574019782),(820,633901773564567414846898421929),(822,4685936895723972141087),(826,69826371108926),(827,4685864843627693793311),(833,1153061708313116862),(834,1144045712428294318),(844,1139490979067232343),(847,127005875314835),(848,1148555905367113890),(849,1787965337157812228),(850,563017029805318204),(851,1751958533056086060),(852,1823994134176776196),(853,945855437886095507),(854,628947897897755379609068019860),(855,3318031),(856,1008923424519667808),(857,3252503),(859,1008926177124515936),(861,3219749),(862,1044935730676441223),(863,157907634940050362068058663730895401402374),(864,38387748713329811161399358),(865,3252519),(866,252559716987521837668862312452),(867,1769972931565568044),(868,14352044320389790793794),(869,1783483730447679532),(870,118210453495971),(871,1819512527466643500),(872,1842030525603495980),(875,127006345191605),(877,3318087),(879,14942340130748496445506),(880,14363033763),(881,14647120165776485146642),(882,7932928714643804070023),(883,160627567726430197933219007417690433306628),(885,50779496618795139982598185),(886,1026900988382969956),(888,292766964886347793),(889,80273342496840),(890,954843394345042004),(891,864771401797632064),(893,139652338999382),(894,604170356437490911234453151805),(896,1134987379439861884),(897,810733700538499093),(898,1143994578694602878),(899,1080944183911415920),(900,963850593599782998),(903,3726494533608875917317),(904,139102583783488),(905,9445872513900143747292),(906,15435874391),(909,9445872477612233072813),(916,103913848496181),(921,1153060609002791125),(922,1044962119492493487),(927,6604456828933901819924),(928,819735405523927094),(935,127008492937429),(939,572017632325591071),(940,1004372544281042975),(945,968375087236456583),(946,711649014467035166),(954,990909025943101573),(958,4685981958111746252841),(959,12214526006),(960,118211594469559),(962,3210026233591258038303),(963,8781690632659889864870),(964,3984965149812410720297),(966,968354193227153521),(967,38388006990269786484080695),(968,1008886589873487968),(969,125358621237395),(970,80273342496881),(971,968382783885336742),(973,572025878662783005),(975,1108009217821393103),(977,77078356133923176916361426),(978,572025878461554719),(979,571987942693019695),(980,16040779983),(981,127008694264015),(982,1148557008301703387),(983,810728206269186100),(984,1157533419083047045),(985,119860593524821),(986,292768064330965014),(988,1153060609405583580),(989,1031441426750668948),(993,797172872333721656),(994,633901773896662832675353378978),(995,954843394345041993),(999,16846086342),(1000,9445872506202152952006),(1001,572025879736934494),(1002,123706332938280),(1003,9408884439714182652111),(1008,122060220833975),(1009,32989040254996),(1014,21104029996757999467943174895263260718),(1016,15033958464),(1017,34088551882774),(1022,1491011),(1023,116562259910788),(1030,12080390196),(1031,9335115478367811158180),(1035,292763115588919313),(1036,1134992872366907445),(1044,6161743979463638966325),(1049,391848905400557599),(1051,463926291520200745),(1052,8449437548707872800916),(1053,1148557008301646014),(1055,15301681193),(1056,1148550411634647175),(1057,35737685065757),(1058,74356870735914802328141919),(1059,13221953669),(1060,15436415081),(1061,563012082606768179),(1062,38387232159441056772317225),(1063,8560329705973257527462),(1064,9408979023553701355727),(1065,9371977431967694045268),(1072,90713400713236),(1081,37783211759812981872238633),(1089,5132053815797784654234915712122974),(1096,138003138732094),(1101,117111747141780),(1102,16107995241),(1110,30527775274229687845625876),(1112,139100503318685),(1114,140200014946470),(1118,292766964886462495),(1119,1040432681274720391),(1120,1736801),(1121,123159665098806),(1122,15034138836),(1123,572025878461472799),(1124,76473450484245892672528553),(1125,292185285143004287182836121622),(1126,572025878662799391),(1127,38387896309778955612127279),(1128,4686036006804967137335),(1129,1153061708313116883),(1130,77380144857964065217847501),(1131,531458844581601302),(1132,3210012722792375951391),(1133,9445881522748330311893),(1134,140202632470738),(1135,4686036008453496381469),(1136,572025879938170940),(1137,9408979018054733832385),(1138,8744711522236567945300),(1139,633901773564549401548034785352),(1140,101709120962600),(1141,1315888263385856684806939672583268914857951238),(1142,9408979022452780179644),(1143,120960574963893),(1144,12952797214),(1145,9408979022454189686972),(1146,633902378027486230457500319903),(1147,140202162692255),(1148,508967237945262128),(1149,123151745286174),(1150,123707943551006),(1151,15100018718),(1152,6442975262),(1153,140200014946463),(1154,30240126828564),(1155,572025880072536158),(1156,1108009217821393055),(1157,572025880072536126),(1158,65894242622850078675615876),(1159,572025878461554743),(1160,122060220711091),(1161,69827377872958),(1162,12952256540),(1163,621503028255454755554388623508),(1164,81919253839900),(1165,1112492474403037332),(1166,819737051435286580),(1167,9445872508951536042172),(1169,1143996227424780340),(1170,69827176415294),(1171,1130473333377974334),(1172,262470492037476332793191841836),(1174,9002970478057333629075),(1175,1107986675685277759),(1176,35667111960142564081082390),(1177,572025876515299359),(1178,139103254085719),(1179,1139534415213011125),(1180,1148522370933645490),(1181,140200686051494),(1182,9445881522747256512685),(1183,121510263562405),(1184,571992890830946359),(1185,105015844151461),(1186,9445872508950931939516),(1187,62129588150313),(1188,98962489475124),(1189,123709285892160),(1190,116554675683392),(1191,123709420126272),(1192,117654187327552),(1194,10536878144),(1195,9335178535359395651772),(1196,10536878110),(1197,11274756149),(1198,1108013067185733795),(1199,123709488152735),(1200,37783101119885884466307113),(1201,116010826260646),(1202,1139534415481462938),(1203,9445872500154973159629),(1204,1139543212379906212),(1205,140200081907766),(1206,1148557008301629628),(1207,14362001493),(1208,1144046262788087982),(1209,1153060608667254963),(1210,292187098568775819360322641958),(1211,968375087236792486),(1212,15034138710),(1213,77078356151936474907336882),(1214,3726535069854014447636),(1215,995399429887311988),(1216,4685765759488022167590),(1217,13540387581146570522690),(1218,2271904730338006202848682145497134),(1219,571992890562445343),(1220,9445881522749001547998),(1221,77380587593326032837787810),(1222,623995533130310267332200071364),(1223,1139514621721690274),(1224,4612235521360111607837),(1225,4279914871868275204132),(1226,309520072839564499570345345060),(1227,4353710855362368151590),(1228,4353724365611360108575),(1229,571992890495377446),(1230,75566866777478066511241399),(1231,106113341849628),(1232,69827377856604),(1233,1026926273861558336),(1234,8855464076159572877366),(1235,314470321470415540720478142508),(1236,9445818464106941382829),(1237,508942496181977129),(1238,1044935730206638215),(1239,3210026233591257939999),(1240,4612235521361185349677),(1241,97311141625912),(1242,959370087072440498),(1243,1080989263283986504),(1244,74357940935341591244529842),(1245,4612235521359776161861),(1246,77380587588826834210037908),(1247,9002857885867559002276),(1248,17046683735),(1249,4538421519069932724292),(1250,869298644079460514),(1251,4685981960860727042096),(1252,79172421296209),(1253,117112082825397),(1254,9335088447423123341340),(1255,633902378470275652120437309614),(1256,76775644847480476873769104),(1257,8855148793948214386743),(1258,309520072839564499570345607236),(1259,135254360342623),(1260,309520072396770560015002411049),(1261,37783211921946417150992404),(1262,4989928379746621843788731813134389),(1263,959367336615452819),(1264,7084252354570109820981),(1265,139102516822173),(1266,35061984985563544215240733),(1267,1148553160010948821),(1268,5111771392894879038909064716451988),(1270,544757996422839463842226282537),(1271,140200686051506),(1272,1098996520874180756),(1273,572025877991792671),(1274,73753367372096930460573892),(1275,1026919682966593668),(1276,9445818464106941358256),(1277,76168156509489641294209054),(1278,572024230469492830),(1279,1144019871287582878),(1280,1040455223410835663),(1281,135254360244371),(1282,118210789040275),(1283,9408965501208202059959),(1284,74357498236005667501957255),(1285,135254628819103),(1286,1108013067185864867),(1287,9076694401758298259591),(1288,9408668240540769550498),(1289,391847256133115935),(1290,80273342496855),(1291,8781695141208258961583),(1292,139653010145353),(1293,572025877991710751),(1294,38387933203293494263472198),(1295,17046683745),(1296,1040437629076996243),(1297,633902378470018916152197423266),(1298,69827377725500),(1299,121504558719036),(1300,69827377741886),(1301,9408708773487305965734),(1302,135256373706967),(1303,16846143703),(1304,1040435979876753589),(1305,15435898921),(1306,16913170549),(1307,9445872513900143747260),(1308,8855473099851636269140),(1309,572019281996005438),(1310,959367887847760019),(1311,122604070346814),(1312,628947897897719350262158868628),(1313,117661972742198),(1314,1022420481855627428),(1315,1022418282630906004),(1316,118211795779765),(1317,463926291654434857),(1318,140202833797318),(1319,12214509622),(1320,11274985512),(1321,4612194982366663966780),(1322,138552827412565),(1323,572024228724351007),(1324,9371810785588952809630),(1325,9408924972108614082722),(1326,9298023808193663434908),(1327,125906363785349),(1328,139653077254174),(1329,1107986675685302447),(1330,1107989974488645815),(1331,1139516821281816738),(1332,1135008823070654518),(1333,2211045119104011747347490360803356),(1334,12080308276),(1335,9445881518900173586611),(1336,1035946126090887302),(1337,9002970490149545255045),(1338,4611978783192244264977),(1339,9408668240540568223906),(1340,9297978754048064987190),(1341,633902378211998707192077582498),(1342,9298194926832661831741),(1343,702630266178904125),(1344,1134992872836702269),(1345,16106987561),(1346,9261364533069014925476),(1347,571992890830946335),(1348,571992890830921759),(1349,572025878662840349),(1350,1736791),(1351,571992890360979485),(1352,100067638255673),(1353,5192928284428498061084938158391454),(1354,8855473082259450224692),(1355,1144014365272825887),(1356,508942496181977105),(1357,35738154885151),(1358,9335079445721427624140),(1359,139653278580841),(1360,125354929627166),(1361,15301746793),(1362,125356540239926),(1363,1080989269122424916),(1364,810733703222796349),(1365,16913301621),(1366,9445818456959444811983),(1367,17047486590),(1368,819741998432395327),(1369,571997517307447896134363922564),(1370,42540427933790804778730348264128422098),(1371,17047142519),(1372,125356406022196),(1373,138553766936681),(1374,4611978783193183805469),(1375,2398328961401501245469),(1376,995412629462950021),(1377,1013427027972497541),(1378,9002857885867424759941),(1379,1031424932129874068),(1380,9445881522749001294014),(1381,14362787959),(1382,463926292258414633),(1383,508942496047759401),(1384,15099740176),(1385,118209647952019),(1387,9002880406064719110308),(1388,1835095),(1389,292764765124894749),(1391,1004372544080232510),(1392,3837386691973973729321),(1393,35667149065325183895003177),(1394,138552827412577),(1395,633902378470253115977607078050),(1396,981897982156210240),(1397,14362091606),(1400,572022030170808351),(1401,1753185),(1402,1135032458007085123),(1403,138546250604604),(1404,572025879736918076),(1405,118211393142943),(1406,9408965508355497582782),(1407,572024230804594735),(1408,5192893616968061177324143782051902),(1409,9408979023553701462238),(1410,522476387627212836),(1411,9408979020803647135934),(1412,4685981937218005229585),(1413,35665377961693286708404262),(1414,1148541614467727558),(1415,4353900032388126400519),(1416,7047187691703095410726),(1417,77380661380308928101482672),(1418,4280131071041889673284),(1420,134702322122836),(1421,9003002018100078477460),(1422,103908211408952),(1423,62126769496111),(1424,572025876515348536),(1425,108312969494662),(1426,562985691509096479),(1427,572022030170808375),(1428,14757823148216879308818),(1429,4612235521359776063533),(1430,572025878662856735),(1432,135254830145715),(1433,14429184071),(1435,623995532539951397781544075412),(1436,562985691710423093),(1437,9372080983420290474079),(1438,851216067459473439),(1439,277332120402588641210264829996),(1440,2150098845719447346883892655210500),(1441,571992890562437161),(1442,8892375605650314944687),(1443,1148550411634647238),(1444,981902380337037398),(1445,77078097884006443927306402),(1446,14899929159),(1447,9003038045797384093828),(1448,122060220457095),(1449,122060220211335),(1450,35738289143861),(1451,1026940575633998021),(1452,73752887693691822062289044),(1453,633902378211985201893505482950),(1454,572024230267830327),(1455,1148522370866495654),(1456,8228216242957416915008),(1458,8560329703775375245478),(1459,1108012516356276359),(1460,633902378359595187678180262094),(1461,1040453574143000708),(1462,9445881522748665798861),(1463,35667111960142563879600135),(1465,76473782561672966145056988),(1467,8892375604549394137252),(1469,14362673192),(1470,9076626847213796098183),(1471,8744279165676485886020),(1473,9371954918371362455710),(1475,9076834030390989086854),(1476,628947897160025248592247275678),(1477,11275083816),(1478,8781695141205239062694),(1479,8264843959344669630517),(1480,572019282331623472),(1481,1139532208202645532),(1483,73753367372096930460377261),(1484,9003096605238333579428),(1485,572025878461734974),(1486,135254360367302),(1487,1098999269787607236),(1488,9445872506202488479932),(1489,6789194545579271716903),(1490,122105418783585938866249757),(1491,75566940623003906559590578),(1493,1098999269653364869),(1494,73751743860435318383739014),(1495,9445881516150320775343),(1496,122060220809399),(1498,62129655554115),(1499,8892407130847169839230),(1500,562985691240456221),(1501,134705074331858),(1503,1031427680908943508),(1504,9445881521099398504670),(1505,562985691240636447),(1506,4685765759487887794205),(1507,106115624263846),(1509,9445881514501254799550),(1510,9445881516150522241214),(1511,498194489141433155398324351000794326597688),(1512,35061247097784547854753812),(1513,3136239257296285614109),(1514,382841706145816605),(1515,16108011625),(1516,633901773896676362166604251298),(1517,127008023134406),(1518,122060220588179),(1519,3726494533608876089364),(1520,37783211759812981872107540),(1521,1139534415078768788),(1522,76473782561666368001384636),(1523,135254360342735),(1524,1098995421161300116),(1525,1148544913002610895),(1526,292768064397975569),(1527,1013427027905642644),(1528,122060220784775),(1529,9335137996365948010660),(1530,604184865318429938479590047876),(1531,1139543212782297220),(1532,4611978785392207241236),(1533,8892375584755768672391),(1534,139102651064477),(1535,1098998719897100436),(1537,1139534415213011092),(1538,572025879736934462),(1539,131953610006582),(1541,120960709206197),(1542,9445881507354093740240),(1543,77380144857966262831538351),(1544,123709488226439),(1545,1107986675685179539),(1546,571992890830938160),(1549,292764215905869853),(1550,1035953271506542656),(1551,571992890495377430),(1552,4169459613796873543697),(1553,1135039063399170237),(1554,135254830178519),(1555,17047535735),(1556,135252212621487),(1557,73752740128746431640027232),(1558,74357424408490929508958342),(1559,116011430297783),(1560,1107986125593821247),(1561,292768064398073885),(1562,9335137994716412084412),(1563,968378385771675814),(1565,4612208468423514431524),(1566,1139534415078768836),(1567,1148557009039925461),(1568,1040432681274720425),(1569,959367887847833764),(1570,118211795796151),(1571,562985691710423069),(1573,8191322755907495968900),(1574,9002961468658854166676),(1575,864795044384989340),(1576,6442696732),(1577,9335097462319832539309),(1578,1031427681043259561),(1580,130306356584580),(1581,1130538761300140230),(1582,8560329705974398263431),(1583,1013428127954018461),(1584,116561924366501),(1585,131406002446470),(1587,1157557610485874752),(1588,562996686424023069),(1589,77078245444448234050519202),(1590,9335137996365679403184),(1591,1753300),(1592,1157564208629153856),(1593,9003078582042522960077),(1595,64987621941490277596184638),(1596,117661570228361),(1598,1148550411634647206),(1599,9076870068535266394247),(1601,1157565308946088000),(1602,2066274051777483743252),(1603,35667111987164711735435305),(1604,463901001410486280),(1605,463904850171043881),(1606,9076834030390989144198),(1607,2576140873485828577022894038941727),(1608,67103315620048850452799526),(1609,309519165997544756919495245870),(1610,9445881521099197178046),(1612,9445881521099398504638),(1613,15100870713),(1614,117110337593480),(1615,38387748627738325342937126),(1616,1139534415213011140),(1617,1139534415213011077),(1618,999917327125766310),(1620,563013732344225877),(1621,4611978786491785936925),(1622,97311141642296),(1623,67402300447969143364706342),(1624,35725578544924562989415428529248985129),(1625,1108003719927357575),(1626,126457663250599),(1627,572025879938302012),(1628,9482765963555997745204),(1629,1080989269927731296),(1630,36876591452319023630835731),(1632,4169256928723025199145),(1633,563013732344258651),(1634,9003096605238333579460),(1635,2150158270771006118243477641109550),(1636,105007723020344),(1637,12952797212),(1638,981897982156111924),(1640,1135026966690889852),(1641,1035947774888738918),(1643,633902378470167539337812926622),(1644,37783211921946417150992420),(1645,1293579345428993992966951144645970544585490438),(1646,2150098845719558045365482201071620),(1647,6198808639032118452264),(1648,1098979476296196244),(1649,1153061707239112815),(1650,10670538768),(1651,2013495312),(1653,14315123785353289572356),(1654,123707943551004),(1655,15100018716),(1656,1139532216055480348),(1657,7047187691703095435302),(1658,9445872510601273245819),(1659,262463237855265752723526688774),(1660,123705527336976),(1661,15099723792),(1662,125357211328576),(1663,8744499848655498158178),(1664,619027450555899340452879679642),(1665,131951865176092),(1666,9408915964910768808070),(1667,38387896309805347112812591),(1668,628947897750361596845895303334),(1669,5192928284428645734132113135296674),(1670,609126650177158998776142250116),(1672,74357830281905344559308966),(1673,77380144848943670346776751),(1674,9335178533710396661980),(1675,5192928284428645743144262272819362),(1676,121510263562372),(1677,73753035317191154599231637),(1678,74659729681894428019957924),(1679,4686022498752112484391),(1680,1148557008704381135),(1682,9335065932723052249140),(1683,1035927981732978822),(1684,574473698252265855907775185030),(1685,4685981958111276572703),(1686,8855148793948147605534),(1687,1076464776895717551),(1688,157908631861047200754963323570142096556038),(1689,124807321944247),(1690,4685896367175817945126),(1691,119860593524808),(1692,42540427911505465924779328036943560866),(1693,633901773564567400001813487778),(1694,31434764827379884993314833),(1696,38387564205356127059632169),(1697,77380144848956864553672879),(1698,5132071149981424160061995609325730),(1700,7084410015749225414812),(1701,9408884439714383716527),(1703,4279937392065435312148),(1704,77380144830929271837294767),(1706,15436906601),(1707,126456722956352),(1708,1157564208629399648),(1709,508963937866588197),(1710,860289795288826018),(1711,8560329707623531487365),(1712,139653412798569),(1713,126455917649972),(1714,14905446626656480772125),(1715,125358352932996),(1716,1080989267780247616),(1717,1031444175731146949),(1719,144294180105450492389471091393669242175492),(1720,9335047913926496256052),(1721,15100207168),(1723,3726512549656988655657),(1724,77380144857966263838302384),(1725,9445818439365111021737),(1726,77380661420846272550281435),(1727,9445872508951536099516),(1728,712768),(1729,5192923329041194462796328870584482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743821,get4 s2743821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c3aa84551431 0x10dc30287f919b2 0x3fc01580c107ee 0x4a443385e907b2) (w 0xae43c88531142 0x219c01581571175 0x2aba015c8790252 0x95c043c82f01d2)) (q (w 0x4a40158a490ff2 0x12bc427402b90f2 0xac4e088888253 0x55e23e8c248057) (w 0xfd20ccc48d1ad5 0x278c45d4211889e 0x139614d82990eaa 0xc6018806b0669))) (q (q (w 0x16f616c82490629 0x333234ec68f1625 0x214e21383a90726 0x10dc21f891907e9) (w 0xd245f7492187ce 0x254e2f189089257 0x33324f5c56d0871 0x322250cc3c70796)) (q (w 0x106c3f24ad580a2 0x169a576c7e715bb 0xd9c6224aef96fe 0x2cbe0ff83fe962f) (w 0x79e0f38a671a75 0x2522533ca6d0fd1 0x1faa536c7e5083a 0x8340384b35901a)))) (q (q (q (w 0x102c21785e496c7 0x2acc1fb406b80d6 0x18041ec806b07ea 0xe0a035c4af0c46) (w 0x153c66243838c46 0x33345b8cd6b1567 0x357c3d7806b0706 0x12bc3de87f518ba)) (q (w 0x1f946b1851b0a2e 0x1e0e30084f70f06 0x2ae23dec8530811 0x2403547838f06) (w 0x188c5b387ae80d7 0x2d9e20e87ea9573 0x16ca5bac60106a5 0x1f9a3dec3a70f7a))) (q (q (w 0x34943f58d710832 0x21041b447bd8f7a 0x188c0c14b47968e 0x11245008ccc8307) (w 0x1fa43f587e707b2 0x1f9420b841d0836 0x1a445e04b798726 0x2aa65548a9a96ff)) (q (w 0x244a5c0c46b0935 0x1d743fc82eb152a 0xf644af86650fba 0x1f9420b87e90fc2) (w 0x11246668a19074e 0x1ef43fb839310a6 0x2bb440687eb16f2 0x1ef64698664874f))))) (q (q (q (q (w 0xfd23f4c2d916b9 0x261a429c0c116ea 0x16ac29181c91936 0x159468a83a70b4a) (w 0xb7c49286750c52 0x1fdc2a680e90fbe 0x2a565878b6e874f 0x2bb633185a10cbd)) (q (w 0x2b220f3c69703cd 0x345a078c61f01e2 0x3c2564c68d0c3e 0xd5426e40f18d1a) (w 0x143e241850e961f 0x2c0a195c3730655 0x2c0e2bf848f0c3e 0x32d21c1c51d0705))) (q (q (w 0x2a4412087d11882 0xa2454382471936 0x154c33087b912e6 0x16343ae87df199a) (w 0x32e406c80e91a4a 0x164c2d9880d0fd6 0x1eb450c84a68fa3 0x1a242d98d250906)) (q (w 0x1f943e887f916ce 0x16bc34885908b67 0x187c5a545918b52 0x25ce1b38bda8fa3) (w 0x29ca50cc6271825 0x24c3ba4a738126 0xf6424f8b348eeb 0x2c3e58784089697)))) (q (q (q (w 0x32841d3833d16e5 0x1fac65c8ca308a6 0x1fdc31485fd101a 0x164c30482430ce6) (w 0x1f745a587f905d6 0x2a465488a6c874f 0x2cd23efc0d70fbd 0x119c1d3875d090a)) (q (w 0x1ce60688738966b 0x2d9a5b7c2d9188e 0x16ca3f2c7e517c6 0x24c04287af17e2) (w 0x1f7c5b787f70fca 0x2d2c3fc8a910fba 0x197a3d7c3d9166a 0x1fdc1448cb908a6))) (q (q (w 0x252406f8aa91536 0x1d741d3846b0fd6 0x102c2e385d10f5e 0x1fe41ec87dd166a) (w 0x1e921d3c5931696 0x2a2a3d2c7f908ce 0x1e943ae87390542 0x2f9c2d987f714da)) (q (w 0xe9c3f083d90c4e 0x90a39ccb4b0ff2 0x1fac484875d05be 0x16cc3fb8a6d0e72) (w 0x189c3f08be708ce 0x1fe430483d9074e 0x31dc3ee43a79696 0xb7c30480df1552)))))) (q (q (q (q (q (w 0x1faa2d9cb4b0ff2 0x1fe416f85b3165a 0x3643f545b39696 0x16ce2d9875d101a) (w 0x1ce66a08b3309c5 0x34aa2d9c5b314d9 0x1fbc16f86c11666 0x21406c8ab90eba)) (q (w 0x20343f58ca317c6 0x1fd42d987f714da 0x2d2c3fc8609074e 0xc621d3c78307b2) (w 0xc5c1c045b3831e 0x179c65b43179476 0x1d7631d8b688703 0x1e0e300834f1635))) (q (q (w 0x26223d2c68916d9 0x18d43408bd9038e 0x1f7616c8bec8f5f 0x150a3efc1c70b1d) (w 0x192c32785bb152a 0x179c28087e300ea 0xa9c12681f90c1e 0x9dc0cd8d5c8a87)) (q (w 0x26c42df88728c9f 0x183437d47e58be6 0x7e00f83468df7 0x1a9a3f5c0a110c9) (w 0x18fa3f7c2db05a2 0x71c12243e387c6 0x71e312814f142e 0x3c2578c63109d)))) (q (q (q (w 0x8e4112463f87c2 0x132a11cc20304ee 0x28c410d84cf18b2 0x2430184af0866) (w 0x261f083dd0bb6 0x2411c863f09d9 0x180c257862500da 0x28c410e8d1a8013)) (q (w 0xa0c14086ab0112 0x12bc31280090bca 0x1d12004c6030406 0x346a10dc81d0542) (w 0x132c0d182290112 0x12bc0a78189023a 0x2400a86030406 0x132c2a887de8473))) (q (q (w 0x17940c4821d0cf6 0x1b40e382450482 0x2400a86030406 0x8e4276884f075e) (w 0x8a2036c625095e 0x180c08e84cb0346 0x8e652a8876843b 0x1b410e81c70311)) (q (w 0x80c25780150012 0x6241f281628013 0x346c2a8837b0452 0x1c09084cb06d2) (w 0x346426440158c06 0x263c2a68d4515da 0x13b41b281c70b1e 0x80c3128153109e))))) (q (q (q (q (w 0x1b62578c530c06 0x58e37a84130e11 0x21e2036c00900da 0xa0e44482778826) (w 0x285c2c48369109d 0x346c114898f029e 0x12bc03680070242 0x622036c6030406)) (q (w 0x87411485610566 0x133c2658d1b069a 0x54c19a8121002a 0x13b42758a1701f2) (w 0x180c10184af0c4a 0x263c68040158012 0x18d42c382fb00de 0x12bc629806d12f6))) (q (q (w 0x1b600a86030406 0x2634265812106a1 0x17941f283770ac2 0x80c25786250d42) (w 0x15e403680090c06 0x346c10e406f802a 0x180c10184af023a 0x16842d184a681f3)) (q (w 0x10a41bb83510992 0xa042f283e5085a 0x213c4b88245118a 0x80c257862502a6) (w 0x58c00a80090c06 0x3e403781890012 0x10b421484a680df 0x16842d185e5001a)))) (q (q (q (w 0x23142b0827d0af6 0x132c68d834d0452 0x6240378121099e 0x180c10184af0c4a) (w 0x71c07c806d002a 0x2e5a00ac6e10406 0x27d4009406d8c06 0xa042f283db1ad6)) (q (w 0x80c2748369048a 0x2d1403681890c06 0x189400a8a0d095e 0x15dc199406f8af6) (w 0x28543844163899e 0x13c40a981630242 0x12bc301800900de 0x1be3128015141a))) (q (q (w 0x54c19a812102c5 0x180c25784ed09d6 0x189400a8a0d0012 0xd963ca87068503) (w 0xda630181630242 0x47410e83ed099d 0x25c433d82fb0bca 0x54c42781c7048a)) (q (w 0x180c10184af06d2 0x189400a8a0d0012 0x56140806f0502 0x240b18b231491) (w 0x12d430184af002a 0x18941b38a0880df 0xacc2bd856082c7 0xd3411484cb001a))))))) (q (q (q (q (q (q (w 0x12bc19980331646 0x211433740338c06 0x17945db86290c12 0x1e341ba83370e0e) (w 0x26e401984cf0242 0x53c2b280f90312 0x189427884eb12ba 0x1bc00486030406)) (q (w 0xce257801502c6 0x53c68886510ac1 0x26e41ef81890bca 0x346c1a68229001a) (w 0xcd409084cf0996 0x180c101862501f2 0x12bc0b1806f0012 0x2600a803306c2))) (q (q (w 0x2c07b80fd17e9 0x540b1806f0012 0x218a004c603095e 0xd340e640158836) (w 0xce3018121001a 0x198a037c41710c5 0x47456b40f988b6 0x3f630182ef138a)) (q (w 0x53e1018261117d 0x14740a78a5f06c9 0x298c07e40098012 0x97425a86251462) (w 0x11c53b86ac829f 0x189413081c78406 0x53e0a784b50c06 0x260a780830011)))) (q (q (q (w 0x13220a7c41b1035 0x26120e6c6011ad6 0x6bc2cb83a50842 0x182418989250ce2) (w 0xd6c1c7864115ee 0x179c14d88e10c56 0x91614d8642843b 0xe32140c2091285)) (q (w 0x25a21b4c6051206 0xe362a68cc5127e 0x260a1f2c5bf1301 0x28943248bcf071e) (w 0x108431586090bce 0xe942f3862b0c96 0xbc21f6c9131452 0x18045d342f1896a))) (q (q (w 0x10b630f89e68853 0x1b943138c411919 0xc4c0c886488867 0xb646554191853e) (w 0x145622985148b0f 0x1f822c4c6051259 0x11fc3d6458f890a 0xc607b80308b2f)) (q (w 0x2c9a07bc63b0c6d 0xf643dd45a18c2a 0xb8e30a82e28b47 0x3f207cc5fd01f1) (w 0x17c465440fd85e6 0xd0634b83408c6f 0x2b9a053c61b014d 0x954456461b8d12))))) (q (q (q (q (w 0x152e295854a8c7f 0x101a328c5f310e5 0x181c37d440786c2 0x19be24787bc8c0f) (w 0x2cfa33dc2550fc9 0x338452046ab8a5a 0x1b8634b8d828d5b 0x1baa1acc60b06b1)) (q (w 0x92c6bb46e582ba 0xc8613283208dd7 0x1b02383c5f319b1 0x93c3ee46c18c22) (w 0x71e67081c68f1b 0x2e921f7c60307dd 0x16dc0db47ad849e 0x16de34a88e6836f))) (q (q (w 0x8723ddc5ef13b1 0x142c14a421d84ae 0x1e3e304878e852b 0x229a125c24b1add) (w 0x202a3dec8650a0a 0x7d23eec8010a0a 0x6ec27041f58a56 0x35f2270c5a909da)) (q (w 0x29ea3efc68f0c76 0xbea3f2c62105f6 0x13b23fac2f10272 0x18742ec86a10376) (w 0xede1e383b68377 0x1fde66985051a6d 0x1fe63a185050e99 0x1f62406c00d06c9)))) (q (q (q (w 0x264a422c8650a36 0x179c1528381032a 0xaa422389a0832b 0xdc431585e71926) (w 0x2972154c6c90dde 0x1e043a0444782f2 0x192a364c335066e 0x1eba210c62d0842)) (q (w 0xef6241868b077a 0x30b2316c41310d9 0x2172007c627001e 0x2c2c0b046ef8836) (w 0x213e20d88588f03 0x21ce22484511a6d 0x1382456c6951741 0x188c09081190ffe))) (q (q (w 0x14746628b99095e 0x28443744e18c06 0x2ff443747ff8826 0x22fe37787ff10fe) (w 0x6523ffc7ff10fd 0x95c6344195849a 0x116c22687f691cf 0x1a5c2d383ab0cd2)) (q (w 0x355427b854d1192 0xeae5eb884903e2 0x168a2d3c503138d 0x105c43245a3869e) (w 0x264c67b89048cd3 0x2c4a3fbc24d0bda 0x19a444348c98d22 0xf6c22488ee925b)))))) (q (q (q (q (q (w 0x24b6605892c927f 0x6f40f9494388a2 0x16b4261856283e7 0xc1c1fb81f30b56) (w 0x15fc073868311a6 0x7ce1e3868f090e 0x22ec183cb4d1099 0x280424088a7085a)) (q (w 0x2114334888707b2 0x9a4135882d0fb2 0x24fc4a18cd114d2 0x26ac45b45ad912a) (w 0x25411682d703e6 0x24fc4a18cd10c0a 0x3244168c9b0fb2 0x204c31081c683e7))) (q (q (w 0x225404a860503e6 0x36444a41f38b5a 0x225407481f2908b 0x2fb20f9c8450ef2) (w 0x39c416872d05be 0x326c0f988bb01d2 0x21143bc88950fb2 0x20b41288a8683e7)) (q (w 0x187c17f86649293 0x111c48b89491176 0x204c3db80e9094a 0x19a444384811762) (w 0x12045f88bad0512 0x19a44438a4907b2 0x16b4422877903e6 0x250c668892d08aa)))) (q (q (q (w 0x181404a8895127e 0xbfe20e886483e7 0x20c68641f383e6 0x31322d6c2030122) (w 0x106c43247b78b9a 0x7cc48bc877108b 0x24b6101897683e7 0x2fb24a1c3e1093d)) (q (w 0x13ec58a494985ae 0xe9c533495d8bd2 0x3021d3cadd0fce 0x7bc0f447e78696) (w 0x7be127853683d3 0x2e622a3c5ef0a8d 0x120420449718c02 0x3de34980f692ef))) (q (q (w 0x1a4e0c486a11339 0x104620884e90d0d 0x1a863608b331475 0x1a9a4bdc5cf0cc5) (w 0x141c183498385aa 0x2616021815a860f 0x2a621c8c3910181 0xdec3ae498d85ae)) (q (w 0x1e0609787808ebb 0x16aa370c6e10cb9 0x15fc1e386830c9e 0x112c22b8b49090e) (w 0x1e7468a854d146e 0xa9c3f1499d8c6a 0x27164e283a69373 0x271e22584571691))))) (q (q (q (q (w 0xc524ecc47f0171 0xaec1d349e7843e 0xe2e1c589ba8577 0x11fe23f84871691) (w 0xb6409a83e516b9 0x55c3cf801287cb 0x12bc28e806c8f3f 0x187431d868080db)) (q (w 0x18b6050862c9377 0x71a4b3c69512cd 0x17562e685d504c2 0x1af64d689f70d79) (w 0xd924d6c41d12a9 0x149469449f592e6 0xde45918059069e 0x2ba42408a0117e2))) (q (q (w 0x24fc4e58a3d08a2 0x1fec12683a71816 0x326c12383d90f16 0xd9c29286bc93ef) (w 0xfc45d583750692 0x11442e782030416 0x55c5f38ae90866 0x326c4fb8627081a)) (q (w 0x10ce1ec878b048e 0xd9235eca1d13f9 0xf645f18ca3010a 0x208c29e878893ef) (w 0x1f04060892b0676 0x1a7e228869f010a 0x1a7c1ba80930fcd 0x20944b989f7105a)))) (q (q (q (w 0x114447783a70d7a 0xd544178ae90c12 0x10b40ab8be708ce 0x1e2c31387e1081a) (w 0x105c40f83d90a2e 0x1074410841b103a 0x11443f3469f8b26 0x190c4d689e08f13)) (q (w 0x1e0c19d88230a7a 0x24fc22483a70182 0x328c416878915d2 0x11261ec8a010126) (w 0x33ba3c1c15715d1 0x14f432189ad854e 0x24ac06088230676 0x23bc1d38be3105a))) (q (q (w 0x25cc1ba49fd88a2 0x11243c189fd010a 0xf643c586231402 0x220c2338a2e8893) (w 0x30f42b383990cc6 0x127c416882f0bfa 0x1f8c39e8289054e 0x23bc039808f074e)) (q (w 0x183c1ec845113fa 0x1124412869f0ff6 0x106c40e8417103e 0x1e0e28b841d1042) (w 0x1a9c27186d303bd 0x16640d583c106da 0x159c331853b1722 0x20bc2e385d108a6)))))))) (q (q (q (q (q (q (q (w 0xa241518291105a 0x1f8c153849f0f3e 0x2141d3873d06ca 0x209c0398095011e) (w 0x1fec2c9843307b2 0x207c22488250d3e 0x208420d881d082e 0x77e3c18517083a)) (q (w 0x1f4c574846717e1 0x20b424f882f024a 0x23f2092c3d917c6 0x10ce602836d85d6) (w 0x4941b28943105e 0x1e0c0ef8be3105a 0x1a7c3fd859307b2 0x105c40f8449104a))) (q (q (w 0x1074410841b103a 0x10cc41241258a2e 0x77c216882e83bf 0x11240928ca3105a) (w 0x207c28b869f0ff6 0x208420d881d082e 0x8045974125883a 0x80c1308c4283bf)) (q (w 0x4dc0d581b88867 0x6ae17481b10ae6 0x15cc09b87a70371 0x1eea09bc2e90362) (w 0x122c61241b1886e 0x2eb44f841b98c3e 0x6e459b44498c0a 0x97612e83a68b33)))) (q (q (q (w 0xe0234fc4830fc9 0x182c43f46d3854e 0x10c11d460b8c1a 0x21fc209886e8f07) (w 0x1e7e53980ae8f17 0x2c6a3ddc7c5074d 0x24d443d47c58c02 0x18b6316887c9107)) (q (w 0x321f1c3e3002d 0x16fc1ad4935869a 0x16141b0866e9287 0x1b4614f86d08cdf) (w 0x27b24a1c9430429 0x54c4b141b18362 0x26520a9c9f50f2a 0x32523cac53d0bde))) (q (q (w 0x2eaa4b1c5790bb2 0x68c2b149959582 0x27f65008b588ac7 0x17be29e85ef13a9) (w 0x2d3a3d8c7b1074d 0x2b043f34995932a 0x4b45b247e7801a 0x77c11749d59336)) (q (w 0x77e11687fd0466 0x1da2500c5851795 0x14d2504c4130142 0x185429ac1f9049e) (w 0xe9a506c5f30536 0xf6c10844498892 0x190c25c87948423 0xb6450644b98a7a))))) (q (q (q (q (w 0x283607f89928f2b 0x243250ac5df169d 0x337c3ec490d801a 0xa843a34a178f82) (w 0x4c4064a1d903e 0x123c4c4480d802e 0xf0c39545858b0a 0x2436009890c8787)) (q (w 0x4f2518c56d1925 0x116c4064a3d8516 0x19bc0cf8a41889a 0x69c684419f896a) (w 0x295626a812d027a 0x2ce2106c20d07c5 0xfa42d843e385ae 0xfa62f98643042a))) (q (q (w 0xdcc25380df08c9 0x212c1f4446586f6 0xb3c4c143e98a7a 0xae615c83a68b63) (w 0x2622321cd6b07e1 0x187c2478665075e 0x212e1ec88dc8ccb 0x1f324c1cac5074d)) (q (w 0x1f224c4cb8b01d2 0x173c03847c994a2 0x297603989b894a3 0x1f02531c4671475) (w 0x1d6c07480df1552 0x23bc1fa85c71212 0x299e1ec8be30fb2 0x26243e08a171535)))) (q (q (q (w 0x1d6e06c875a9313 0x2f8c53384551312 0x2f8439b498987b2 0x86404785f303f2) (w 0xf9c0d6898900e6 0x262662f83a68433 0x259a04cc099074d 0x35ac66249678796)) (q (w 0x19fa50bc6010a9a 0x276a533c581181e 0x2341d349db8be6 0x81e10383a6811b) (w 0x2dc2534c5c91509 0x24c3c44a6d8c02 0x9a613483a68f13 0xe9a542c6770ed1))) (q (q (w 0x88c1d341118222 0x89e11383a68447 0xe9a115c22b074d 0xab41d34225844a) (w 0xade15b83a6855b 0xe9a04ac095074d 0x8841d342298452 0x20e04183a68443)) (q (w 0xe9a044c089074d 0x26c1d340918122 0x17fe2ff83a68137 0xe9a302c605074d) (w 0x9ac1d346038c06 0x45e08b83a684d7 0xe9a12fc25f074d 0x80c1d3426184c2)))))) (q (q (q (q (q (w 0x81610283a68407 0xe9a158c2b1074d 0x4641d342b38566 0x47608e83a68233) (w 0x9ba090c121074d 0x83c091426f841e 0x4ae107812a8247 0xe9a160c2c1074d)) (q (w 0x26fc1d348ef91de 0x240e48183a6937f 0xe9a4e5c9cb074d 0x1c6c1d34a499492) (w 0x11e02383a68e37 0xe9a4f4c9e9074d 0x288c1d3498f931e 0x284650883a69447))) (q (q (w 0xe9a522ca45074d 0x83c1654a47948e 0x2a2e58c83a68597 0xe9a17ec2fd074d) (w 0x2efc1d347938f26 0x2a565d683a69523 0xe9a554cad3074d 0x3cc1d34937926e)) (q (w 0x2ae656383a681e7 0xe9a41cc839074d 0x19141d34ac19816 0xb0e16183a68c8b) (w 0xe9a04ec20f0139 0x297c1d34ac59852 0x2b1e1078c4e94bf 0xe9a458c8b1074d)))) (q (q (q (w 0x1ab41d348b5916a 0x2b4e66b83a68d5b 0xe9a56bcc55074d 0xafc1d3491b9236) (w 0x2b7668e83a6857f 0xe9a381c20f0e05 0x83c6a443ef87de 0x262e4c583a695cf)) (q (w 0xe9a37ec6fd074d 0x3ec1d346d78dae 0x26d64da83a681f7 0xe9a2c4c589074d) (w 0x83c0fa40fd81fa 0x71e0e383a683eb 0xe9a107c369074d 0x241d340338066))) (q (q (w 0xda649f83a68013 0xe9a270c4e1074d 0x7cc1d3492d925a 0x1ede3db83a683e7) (w 0xe9a2d6c5ad074d 0x17541d344338866 0x1b603683a68bab 0x27921d3c21b0629)) (q (w 0xe94142493f83f2 0x279631586710486 0x2a417082e70d9d 0x1600286a90d6a) (w 0x330c1398aff198d 0x244c1c083a10b36 0x179c3048387120e 0xbb415442738c56))))) (q (q (q (q (w 0x11c423c828505ca 0xaa61858950850b 0x10e449483430bdd 0x8a21a1c53d0c6e) (w 0x2f2158c2050562 0x1804321459b8856 0x16d40c3463787b2 0x16d614786d0830f)) (q (w 0x13e1ff804f0d51 0x8aa321c2a10d49 0x17cc4a146a584c2 0x16f614d85bc8d6b) (w 0x1cc2368c1390d91 0x231c3f18907854e 0xd761ae8ae09287 0x244c514843b0845))) (q (q (w 0x10dc4704423944a 0x108c2228a248877 0x170457044238542 0x9643834aed8462) (w 0x122c33e4707854e 0x244a31dc61f0c76 0x328233eca29191e 0x22b64568ca317ee)) (q (w 0x89a57bc5d51761 0x2bb257fc5c70bae 0x138a576c1350c32 0x2c2e57682cd19c6) (w 0x8d609980a30469 0x192c1ad838f0a91 0x266a2a4c29b0be6 0x10744a84b13826a)))) (q (q (q (w 0x1daa58cc857162b 0xf745a74b1b85ae 0x16c62d88cea964f 0x2222597c51710ad) (w 0xb3416f822b0c42 0x87c45e8315100a 0x1c8428d8d3c8457 0x88407f80d510ae)) (q (w 0x2cd658c821f012a 0x87c06a86f10e41 0x1dac59a82891632 0x191427980ae966b) (w 0x13ce04a8b350f96 0x2ae45488b3d1009 0x13cc58c821f012a 0x13cc1158b188c8b))) (q (q (w 0x25e2548c2890457 0xc2c50e888717c6 0x36c4a4872092f3 0x25e458c4ab9843e) (w 0x20141158ab9012a 0x2a4411285e30406 0x2c6427986450f96 0x892115c603012a)) (q (w 0x8ac63744f3840e 0xf410080a88457 0x141c5768981045e 0x1b2c35586b3026a) (w 0x2bac15440a985b2 0x206422a88948403 0x17042b542a98536 0xa9c642821503fa))))))) (q (q (q (q (q (q (w 0x22344498749111e 0x7f64ad85ed0f9a 0x22522b5c43f13b5 0x114c44141fd83fa) (w 0xf741ed890c8c8b 0x195c6a1898e87b7 0x3f412e823a87bb 0x18d433c8d0a81fb)) (q (w 0x10b621687da84bb 0x19e651482df0fa9 0x24dc0748bc50f81 0x8643df41ad835a) (w 0x1f6433c84671762 0xf6439b842d035a 0x28b20d6c75b01be 0x1a3c5e642198b8e))) (q (q (w 0x6b60d68b7a885b 0x6b60d68b8b0f99 0x4ea33cc5ed17a1 0x110c321403f807e) (w 0x6b60d687c88277 0x32f20c6c18d1325 0x16cc18a43d587aa 0x11c423c83708887)) (q (w 0x132459184ca86e3 0x265c01d88d68b67 0x190e22b89448077 0xabe03882af0179) (w 0x2032359c26d0359 0x13c36747378ab2 0x23ba027c22d0ffa 0x1d6e13589b50bc6)))) (q (q (q (w 0x7e4001806511d5 0x1d1a001c24d0c1e 0xf4414c806581be 0x31bc229875b082e) (w 0x1c823adc28901d2 0x3643b547bf81ce 0x207c10f88bd0f83 0x105c074841b0eb6)) (q (w 0x1f260eb87be8eb7 0x1f2406c8b1b0631 0x1c4464d8c6f0142 0x1d6e074875b035a) (w 0x1f2604a85d511dd 0x197a3e5c5671841 0x197e31a89cf158e 0x265a3e6c2e111b1))) (q (q (w 0xba617486151a3e 0xe1c16982dd08d9 0x26c42b38c050fa6 0x61c30b47d58c56) (w 0xa44f846178ace 0x8de11b864a8053 0x872325cad70359 0x341427847d985b2)) (q (w 0x24d45bb44f189da 0x104c39047db801a 0xdec23048d78e3e 0x87c543446186e6) (w 0x1e9430d8b4891d7 0x114c3ce89d911e6 0x215a30dc6950bfa 0x23ce402879d8eb6))))) (q (q (q (q (w 0x3a440f828911d5 0x1f0434a899d1112 0x8ac130880491d7 0x2c040e48986921b) (w 0xf1c06c876b05be 0x30d451b89c70c52 0x153444486fb11d6 0x207c10f8695133a)) (q (w 0x2f143a346fb81d2 0x1f243b580df1112 0xc2c32280d90c36 0x1d6c4028499043e) (w 0x2d3a30dc85718de 0x181413488eb908e 0x80452483d9012a 0xab42cd8aa8928b))) (q (q (w 0x3ec54a83330572 0x35c5248ac10c0a 0x118a156c09504d2 0x2e74213891b0576) (w 0x374074804516a6 0xe5c04a8269015e 0x251215ccac11492 0x292415c82ad069e)) (q (w 0x5d40d643978402 0x246e427886a82eb 0x1d721cbc0e9072e 0x1d7630f87d11376) (w 0x2516282825315d9 0x230208cc1190359 0x178c11249798572 0x10743b3499d8b9a)))) (q (q (q (w 0x1dc24ddc8cd1363 0x1f1c37949c7919a 0x20c1038226939f 0x28b620e880093b3) (w 0x2a461cb80951181 0x109c3ae88e1143d 0xa2415b831d166e 0xab449087b101ba)) (q (w 0x29241ec82b90892 0x9a407d86051582 0x23042f386410932 0xab64e483c281f7) (w 0xe5c1008a9101f5 0xade20c839681f7 0xae61008979072d 0x2a54524841d10a9))) (q (q (w 0x80413482b901e6 0x7cc15d85ff072e 0x1bca07dc2b701f6 0x20c2794269883a) (w 0x1144ce840c856f 0x3a456c42b9815e 0x6b207dc0fb0577 0x2ad432d405780ae)) (q (w 0x17cc11b8274863b 0x201c375888a846f 0xe5e516880684eb 0x1b2430f8cb31276) (w 0x15442d543c3896a 0x1bae51482fe89e7 0x1bac0fe811502d5 0x2f6434284f317ae)))))) (q (q (q (q (q (w 0xb3417782f3063e 0x181c1cb83210476 0xdc25a80fb00ba 0x2bc03980e901ba) (w 0xf3c21783f106a6 0x119c19584951706 0x102c6598b9d17ce 0x3a407283c3155e)) (q (w 0x35c64e84b50d92 0x189c074839683fb 0x1b3436441fd83fa 0x34341cb42ef8e82) (w 0x3a42e385cf173a 0xbbc008897303fa 0x250c50f41fd993a 0x1d0a18fc2ff05e7))) (q (q (w 0x1f8c1538321883a 0x332a1e1c0fb05fe 0xf0c1e7c8951372 0x7f42fe80e901f6) (w 0x10be057807301ba 0xc8e32d83230cc5 0x219a279c1710359 0x126c21e841d134e)) (q (w 0xab43f182a309c6 0x604138831f0682 0x5c403481ad1092 0x130c263841f086a) (w 0x1741cc833d0026 0x1a607d80730022 0x13dc4248bfb17ad 0xc8c03483208303)))) (q (q (q (w 0x1a607d8073063e 0x32c2718d2d0ef5 0x6b409a8aed1196 0x130c263854d02e2) (w 0x32e3078323067a 0x287c153846b1229 0x1a40658b3b0fc6 0x60407d824d00e6)) (q (w 0x32e4dc889480d3 0x131c0b88c8b0359 0x32c191833d0986 0x23c4665889705d6) (w 0x3ec03980e900d2 0x5c620e885c80d3 0xd5403482a3911a 0x28bc5a88bf10812))) (q (q (w 0x3744b980d711ba 0x7f407480af01ca 0x126a034c42f07e2 0x10f41988323855a) (w 0x322c23489a7035a 0x3ec02e82eb0eae 0x6ac2d082ab0b42 0x287c07d81f90616)) (q (w 0x24142b481931362 0x3ec126860f0fc6 0xc7c179835302e2 0x119c07d89730656) (w 0xe6447183c282e3 0x5c40dc848f0026 0x25cc0fe80d70302 0x1cc07480e501ba))))) (q (q (q (q (w 0x1a421783f1015e 0x35843cd87f88303 0x187c0b883ab0f7a 0x35c07d81811966) (w 0x39406e897303fa 0xfc4057807301d2 0x32a0b8c069085e 0x332c07d80af00e6)) (q (w 0x31cc46d40cb81d2 0x123c64186b70a2a 0x20a402541818372 0x1ccc24a83630766) (w 0xbac51d88930d2e 0x23c40658181112e 0x25cc06b830b111a 0x3ec126860f01d2))) (q (q (w 0x33cc14340cb88ce 0x183c34b86e10cb2 0x12c0968323049a 0xecc1d485d10bae) (w 0x2e0c2318be706c6 0x3a407280110656 0x10dc065846701f6 0x37406b84270176)) (q (w 0xa9c3a1404b993a 0x1f8c24d841d077e 0x12c247801308b6 0x32c0b88437084e) (w 0x1cc07280dd08ce 0x3ec0fe842f015e 0x1f8c23589068097 0x2ee18f8b3b143e)))) (q (q (q (w 0x32e22d844d0025 0x1a406580bb079d 0x3ec02588dd17e2 0x3a406e81fd01ae) (w 0x225a025c0af00e6 0x1ada034c8f105d6 0x2ee1c1851d13f2 0x155c2d583930721)) (q (w 0x2d642e48c9505e2 0x1adc1ec89730d62 0x2ec20d866f10d6 0x1a443d08a5b0c76) (w 0x17645bf40bb8af2 0x21620b8c48f0fae 0x2b6443d40bb8176 0x1b1205dc0bb0327))) (q (q (w 0x94418a42878352 0x6d44fc42ab8536 0x98450841b58cfe 0x12ac566835c85e7) (w 0x124424686b6863f 0xd761d286aa8663 0x16fc2dc83638fd2 0xe261c4854a8723)) (q (w 0x257203fc02300fd 0xece2f385450716 0xe6a1dfc6950c85 0x284521439b8c6a) (w 0xde43d943c3900a 0x5a21bfc37506fe 0x17f436483f703f2 0x1c244ad837f0dea))))))))) (q (q (q (q (q (q (q (q (w 0x1bb419983370d32 0x12d41994169835a 0xcde3478c0c8667 0x30c21bfc4170e11) (w 0x2e8c4cb43cf8c4e 0xa246bd82cd0156 0x9b448280ff042a 0x1a5c25a816903e2)) (q (w 0x183c2f6870106ca 0x1cc07d81f9049a 0x153443084d082d3 0x27c4039816904db) (w 0x3ec05087090d92 0x12d4199833906ca 0xd920b4c7010bfa 0x9b6199833904da))) (q (q (w 0x9b437685f70429 0x7e412480730532 0x2ff436489f10032 0x1c042fe84b50666) (w 0x1c2200cc1690dee 0x1c0400c81698142 0x6452481688033 0x1bcc3e387010666)) (q (w 0x5a6241847e8033 0x7d2136c4850661 0x3ec2ea41f58a62 0x25e04b87e68663) (w 0x29b21fbc5f31875 0x18742c2441f86e6 0xe362fd838c885f 0x3a21ac6351591)))) (q (q (q (w 0x9842d6400f87c2 0x118e347869e887b 0x258223fc5f9127d 0x12d45b5425584aa) (w 0xd7e296835e891b 0xea261c2570cf1 0x14ac220403b8c1e 0x131e07d8af68883)) (q (w 0x1302268c29b0df9 0x187c1de44c18ae6 0x14ae128898c877b 0x28c203ec07d0e1d) (w 0xa6c35a454b8ade 0x16b607d87c88b0b 0xa52278c61d09e1 0xf6c4e542958c12))) (q (q (w 0x104630e84108bab 0x233a2f9c2511291 0x1a5c37045f78c56 0x181e30886bc8bf3) (w 0x30ca0cfc5fd033d 0x19641ee46438492 0xc762fe831c87bb 0x2fb2125c1030495)) (q (w 0x18440d5466f84b6 0x4de30c81368357 0x29da002c05d0009 0x80c33cc22d12d6) (w 0x7ae0f581ac8d0b 0x6b2089c1130359 0x7c40d641118222 0x148e29181ac83e3))))) (q (q (q (q (w 0x6b228fc51f0359 0x98c0d645218a42 0x7960f281ac84c7 0x6b20f1c1e30359) (w 0x1640d6405b80b6 0x15602a81ac80b3 0x6b208bc1170359 0x97c0d6426784ce)) (q (w 0x5060a081ac84bf 0x6b20a1c1430359 0x52c0d64145828a 0x5260a481ac8297) (w 0x6b208ac1150359 0x51c0d6411b8236 0x9ae13581ac828f 0x6b20b6c16d0359))) (q (q (w 0x5cc0d6416b82d6 0x5be0b781ac82e7 0x5620aac15d02a9 0x574093415982ba) (w 0x48e0ae8122824f 0x9ba0d6c15d0a51 0x18443ea415d82ba 0x14a63048b0084df)) (q (w 0x8c404f81ff1681 0x2a234cc2d7045e 0x684091469f83fe 0xaa35ac4cf0992) (w 0x2b40ba46bd8c42 0x29bc11e40ab8156 0x2f0c3b240ad8c42 0xcd400c86c912be)))) (q (q (q (w 0x1bcc20e879106fe 0x3a437b4019896a 0x1bcc20e87910032 0x7060e081548033) (w 0xdfe10182611369 0x4e41ba83790ba9 0x273c199801901f6 0x12d419a84ea8033)) (q (w 0x1c1419c83650af2 0x276a09cc3650a42 0x286400c4333886e 0x90219ac26700b2) (w 0x8a219cc62704ce 0x51c00c43658c0a 0x27bc2ee841086eb 0x10221bccc2f1276))) (q (q (w 0x13a6312868709d2 0x13ae0f581e50311 0x6f60a081bd0475 0x2b22eac29b17f1) (w 0x28aa056c267028e 0x8ca131c14904c6 0x1332364c2d90c2a 0x2212266c54f0692)) (q (w 0x177c264854f165e 0x13dc300834907e2 0x11441a48601173e 0x1a6c29185ae8d9b) (w 0x1a6e1e5854f03e2 0x1b8644383811111 0xfea375c4170ecd 0x219423b8a2905be)))))) (q (q (q (q (q (w 0x2b6420988550142 0x215223bc4170ece 0xffc36246ed8142 0x1234162801b0526) (w 0x1fcc4cb803b013e 0x119c23c81950ade 0x20c430488c71226 0x21740fc862b10be)) (q (w 0x219412682eb180a 0x854011810e87ff 0x1b1c14981fb07ee 0x82c2d9410f8d76) (w 0x25cc11f84e70b9e 0x30bc5e38265081a 0x189c16682df1036 0x7ec07643f7895e))) (q (q (w 0x102c2a586df07a6 0x28a42b6846708e2 0x14ec2a083f71216 0x20c457c838110b6) (w 0x18242f6862710be 0x206c06e874281db 0x2194076829b054e 0x324a076c3ff1002)) (q (w 0xb943e9847108f2 0x159c602827305da 0x164c0768bd710ba 0x215c432885f1062) (w 0x2bc049894c81db 0x28640a981fb80b2 0x201a0a9c5930292 0x964092815301d2)))) (q (q (q (w 0x10741238257049a 0x275c46341538836 0xbb6403889505cb 0x253431183d901d2) (w 0x3b420d841d024a 0x38439643d388ee 0x204c44a87530a56 0xf4c5e282df043a)) (q (w 0x54c26a805d083a 0x8721e9c47701da 0x24c3cf43f785be 0x8fc2e7820b05de) (w 0xb3416f812504ca 0x227a177c3d9045a 0x288421481250212 0x24a400c818b0416))) (q (q (w 0x55c40683850f12 0x18a4318856f0ada 0x19cc33a85b9112a 0x119c57882ef0486) (w 0xf6458b87e117ce 0x188c02e841d0b26 0x25320a9c60902a6 0x5940a9887707ee)) (q (w 0x107426a83d3045a 0x11dc076805d0836 0x1f4c1c3828482a7 0x21bc51c862b180a) (w 0xbbe2c9887710e2 0xe1c17581650509 0x18ac2b38c050fa6 0xfdc0748124850b))))) (q (q (q (q (w 0x106c20e8285111a 0xe162f6851700ba 0x19c423385bb161d 0x182417583d39476) (w 0xd5430343ff8ace 0x189c3f08b9d08ce 0xe1445383ff1026 0x145c20e85ed05de)) (q (w 0xbbe076805d0836 0x7ec1c2c0570095 0x8ea214c3d914e2 0x2f9c0b344e7828e) (w 0x59e31383d9173a 0x54e23b815305dd 0x2542177c25712a1 0x54c443828507ee))) (q (q (w 0x107428b841b00ba 0x3b623b85ed01da 0x3a40928bc500c9 0x215c579887b05de) (w 0x28ec3a6415388ee 0xfd404289f5178a 0x2f9c23385151756 0x17f41ec87e117fa)) (q (w 0xb7c12b86270b26 0x1d0c20d8744850b 0x75614b81d487ef 0x21aa2a0c0df10b1) (w 0x150420d854b81be 0xa145e285b387ee 0x49440d428584ae 0x200c5fe873a824b)))) (q (q (q (w 0x181e400841b178a 0x21aa142c257050a 0x27da318cbfd19f6 0x1d34338c3d912e6) (w 0x216235dc3f70e92 0x1aec318841b19f6 0x164c5e283ff0a56 0x1d0a318c12504ae)) (q (w 0x145c42c80df157e 0x49414282570c62 0x1ac2142c0ed02a6 0x2eac1fa81fd0ec6) (w 0x189c1328be70a2a 0xf642fe80e9100e 0xfd45f385148c63 0x223431189730d62))) (q (q (w 0x17f41ec863107fe 0x106c28b886b01d2 0x3b414280e910b2 0x21400c428582a6) (w 0x18c65208bab07ea 0x2174311897317ce 0xf642fe859307fe 0x2143b182688d77)) (q (w 0x29045d583f503fa 0x2004313826517ce 0x23041ec85fd083a 0x12bc203863084d3) (w 0x13dc1d5889d12e6 0x2a3c40d82690d76 0x17f41ec8bfd0e86 0x164c142841d1182))))))) (q (q (q (q (q (q (w 0x294a076c15301da 0x54e44588931976 0x6c2134c25712a9 0xa1628982590536) (w 0x1ada05bc0b716c5 0xeae1ec81b917ce 0x21ec30f83d917cd 0x6e435b440790d6)) (q (w 0x2552203c87b080e 0x18145fe8895050a 0xf645f486011116 0x52419c4631811e) (w 0x2dc27585a88d77 0x15e44b981390a42 0x201a05bc61f0cce 0xce44aa826907c6))) (q (q (w 0x2e7431880b7196a 0x1814060833d1ace 0x117444d80970c02 0x101c1b9837717d2) (w 0x23c30f83d90f42 0x2ff444a88f70eda 0x255205bc86b10f6 0x30419d81530536)) (q (w 0x2fa422e86010c0a 0x2ff444a808f07b2 0x106c4358ad910f6 0xeac435413990b2) (w 0x216420d80b70272 0x2de56c887b0c3e 0x30209cc24f0631 0x10d20a9c45d0692)))) (q (q (q (w 0xf6430087a10302 0x297459b41819042 0x1db454d8181112a 0x21ec1ec88f70372) (w 0x180405b874915b2 0x9a630f8192849f 0x93e116824f04e9 0x225461b82cd188d)) (q (w 0xfc435a845b0bc2 0xf6412c86011ad6 0x27b213ac6b7000e 0x222c14288950a2a) (w 0x32cc49d882104ea 0x93c4038a7117ce 0x14241ec82590e92 0x9a456c887b0372))) (q (q (w 0x1452127c4d5016e 0x17f464188ed0cca 0xa9c14c88951042 0x67a13ac3d90512) (w 0x18042cc419f9906 0x67c44a86e51116 0x9d441080bb1126 0xf644b986b10e92)) (q (w 0x1804142888a833f 0x22541b9c1b9166e 0x67c1ec89730d62 0x17f428a83f486ef) (w 0x2fac4b986b106ee 0xf6413a824f111a 0x2dc3a48ad910f6 0x12cc293424f90b2))))) (q (q (q (q (w 0x35ac19983f086ef 0x6e459b807317ce 0x93c1bb888b0c02 0x9d41ec861f04b2) (w 0xcce44a80b70e92 0x67c4b986b106e5 0xf6405b88950666 0x25cc28a8c2a833f)) (q (w 0xcce2fe83d917d6 0x149a0d6cb030359 0x14541f881b91ad6 0x67c2fe8333035a) (w 0x67e0c9824f07b2 0x8f20d6c3d90b31 0x2df44f4844702b2 0x1884130820306fe))) (q (q (w 0x93e302809501f6 0x1f840ec81ef100d 0x1454581848f1126 0x23dc560876d035a) (w 0x3ec4108605012a 0x246c05b819f0326 0x17045888afc833f 0x18642718ae10aca)) (q (w 0x25405741ad826a 0x23dc0c941ef84d6 0xdce3b6884f10d6 0x3aa1bbc50510b1) (w 0x14ca1d5c0af00b6 0x9d439f43e380b2 0x25468685ed04ae 0xf8c1d58073010a)))) (q (q (q (w 0x1d243d08267173a 0x9d454d44078616 0x190c3a444e3812a 0xeaa284c2d7016e) (w 0x101c40384e30616 0x9a456c887b0192 0x2dc3a48373033e 0xeac284826a8757)) (q (w 0x2b6443d8407100e 0xdcc064819f04d2 0x12e2134c91b016e 0x56a1b9c7e300e6) (w 0x28340b5415b9966 0xc9c15e82cb02b6 0x1a4430f85ed0f42 0xf643a4827503e2))) (q (q (w 0x21ac2148807049a 0x1acc05b88590836 0x3ec05d8193033e 0x1e42165c2691042) (w 0x56c0b581130096 0x327416582f105ee 0x10a41ec81f10c3e 0x1acc42c841b10d6)) (q (w 0x208405d8193033e 0x2e1c5ce411384d2 0xf64089805702b7 0x2ec42c841b10d6) (w 0x187c1348821033e 0xdcc44540bb8326 0x98c3008895100e 0xdac44d8be90666)))))) (q (q (q (q (q (w 0x2f9c13a86b10d6e 0x6e41f08a0310d6 0x216400c841b0a2e 0x2dc3a4805900ae) (w 0x9a441080fb033e 0x2ec44981930c3e 0x12bc08d85768227 0x14fc48d42638a3e)) (q (w 0x20840cf86b312e6 0xb2e089819304d2 0x64c16583d91235 0x60428a831c8597) (w 0xf6431a8c830cca 0x1acc0fd81fc8303 0x7ee1ec83e71042 0xdcc3f186471115))) (q (q (w 0x60444a81fb0a86 0x140448d827507b2 0x224c08982cb111a 0x208407d81930176) (w 0x1d2441e819f04d2 0x25fc11240b7816e 0x1db205dc60507ea 0x3ec05b889701da)) (q (w 0x224c41080d71042 0x119c0968c9081db 0x44e2b38317058e 0x99400387630095) (w 0x1dd45ba404b87b2 0xcac5c183f50182 0x12c35880af01ae 0x21ac1ec87e117ce)))) (q (q (q (w 0x189c13288590836 0x3020c0c821016e 0x2e0c429419f96ea 0x2dc3d08c4b0656) (w 0x2eea0fdc6b107b2 0x7ec3ba8a731706 0x106c43583d9016e 0x171c5f341fb90b2)) (q (w 0x106c43583d914e6 0x28dc13d859a83fb 0x2cdc5a7807118e2 0x171c2e885d707ea) (w 0x7f43c880dd17ce 0xf6407681fb06f6 0x106c43586b101ae 0x1ac4057882110b2))) (q (q (w 0x7ee42c841b10d6 0x322a0fec62317cd 0x1adc0fe888d00d2 0x17f4638873317d2) (w 0x201c07680fb016e 0x21ac35883d90302 0x7ec35988590836 0xbac47d40699042)) (q (w 0x2dc44b888d1916 0x1acc07d8181100e 0x23c2076c82103f6 0x1a4076862305da) (w 0xf640c080b7112e 0x208442c841b10d6 0x2fc406587b880d3 0x35e2065c3d90816))))) (q (q (q (q (w 0x79c06584950762 0x1acc1c240cb8a9a 0x321c076c00707b2 0x25cc446890105d6) (w 0x106c43583d900d2 0x2dc44b860910b2 0x3ec0c08807049a 0x13aa034c1931042)) (q (w 0x99c19c81730412 0xb7c5f687228303 0x7ee3a48c5101b6 0x225c05780730c7e) (w 0x225a134c069016e 0x7ee03480b703f6 0x14544f18b8f13d9 0x1a412b8285112a))) (q (q (w 0x1d240fb84c284eb 0xf8c039808f1a1a 0x9d413380af193a 0x21ac1ec8b9d17ce) (w 0x189c25f88590836 0x1a43d08ad910f6 0x51c19c42c79116 0x24404188c50f22)) (q (w 0x9840578203012a 0x2bc04a891a8597 0xb1c17bc26105db 0x2f140478748858f) (w 0x18045f38b8307ea 0xbdc48d83d90fc2 0x1a405b889704b6 0xbde3b68627058e)))) (q (q (q (w 0x23c18bcc330e91 0x2bc12b891b00d2 0xb7c17b82670596 0x2dc44b80690eda) (w 0x178c0a484ac85ef 0xb34273823f0476 0xb2c628829916aa 0x324313806904ce)) (q (w 0xdc358891a8597 0x96c447883d1a62 0x1a414c80730bda 0x1a405b889705ba) (w 0x1f8448d42cb8596 0xb2c26185b908ce 0x1a417b80b7112e 0x23c48d42cb80e6))) (q (q (w 0x9b45f482cb0e92 0xf643f08601041e 0xbdc42c841b10d6 0x64c31382c70f42) (w 0x10dc15488e0841f 0x23c4f183f5112a 0x1a42f68bc50e92 0x64c1ec80b7112e)) (q (w 0xfba154c76d0c02 0x174c2eb85a9098a 0x15345f387a90792 0x76444a88930a2a) (w 0x1c8c62382890392 0x2fb40fd83150632 0x2b0452483d900d2 0x254057826b0326)))))))) (q (q (q (q (q (q (q (w 0x201c16c82510552 0x1a405b8897041e 0xb2e3c68722858f 0x254057826b01aa) (w 0x201c05b889700d2 0x314216ec2c7041e 0x94416e82f79866 0x225c107880705b2)) (q (w 0xb1c0648069016e 0xd3c52442c79236 0xc9e16384be85bb 0x2b041a5842716ad) (w 0x102c5f382751492 0x106c43583d91116 0x6cc09e433390b2 0x168418a803b052e))) (q (q (w 0x119c1358d350cea 0xb64128840b07c6 0x106c435833307b2 0x223c26a862310b2) (w 0xb1c1078807064e 0xcce05b889700d2 0x45c1358b1d0441 0x27c66e434b8122)) (q (w 0x6ac17b831506f7 0x20f40fc8c1f0076 0x201c12882d9111e 0x2dc44b8069041e) (w 0xd2c09a817e870b 0x6c199888d070a 0x201c128832705b2 0x2dc44b8069041e)))) (q (q (q (w 0x6842cd866282ff 0x17fc114812702f6 0xa24391889501aa 0xc5405f8bed0542) (w 0x2aa4041820703f6 0x94416c817f1122 0x1a4163820f100e 0x1a6205fc0b7112e)) (q (w 0x12ac09a831f020e 0x4b41da864c820f 0x25cc1b389810bbe 0x41c44683910c46) (w 0x76439180d50eda 0x2fb456d828d0db6 0xc543d68b430632 0xb64447883d03f6))) (q (q (w 0x94419383fd0bd2 0x222c304820f100e 0x2dc44b8069058e 0x5fc05f8791006e) (w 0x2fc0ae8268817f 0x83c40382510616 0x2fe03482c71116 0x2ff41c2807d10d5)) (q (w 0x1e9c44a8749027a 0xc641558bc50516 0xec08482f7062a 0xb6444781f91336) (w 0x83c4038251064e 0x225c03482c71116 0xbb203ec0bf016e 0x1f605f807d04d6))))) (q (q (q (q (w 0x11b42a2838b0975 0x6442e081ff0366 0x244c20086c9045e 0x17a416c82511452) (w 0x12dc1ad40bf8c56 0x144c0f7829b1326 0x220c44a862b017e 0x17a403e887b118a)) (q (w 0x201c12882c71116 0x225c447883d041e 0x32d203ec069016e 0x45c11040bf875a) (w 0xf640ad41078122 0xa6016802882b7 0x1ab20aec1490669 0x9b20bfc60504c2))) (q (q (w 0x222c30082a917d2 0x96c28d817f04ea 0x29c43f08be702ba 0x1f403480b70c4e) (w 0x6ce42c86b107b2 0x17b429a829903f5 0x201c16c82510c12 0x1a405b88970366)) (q (w 0x188c658888c83df 0x2aa45ff8d6b17ce 0x29240148791169e 0x1f428d81ef0c0a) (w 0x2164358860907b2 0x6cc40382d904a2 0xa603480b7112e 0x1e4c1038119044d)))) (q (q (q (w 0xc5a0f7c60504d6 0x102c2eb8071016a 0x2fa45a782a904da 0x201c16c825107b2) (w 0x1a405b88970366 0x1f402c879103de 0x2252014c6b10052 0x171c2fe840b147e)) (q (w 0x6cc40382d90052 0xf6403480b7112e 0x15c02982ca8053 0x1f40228c45100e) (w 0x1a405b88970052 0x13ca014c1931236 0x5ca029c1751a4e 0x1a611d82410502))) (q (q (w 0x82411d81410311 0x20e203eca7705f6 0x1e3c1f640b58232 0x94482419385b2) (w 0xd7c1c34025804e 0x52428f8128804f 0x80c2688ace8367 0x1a427941ef84c2)) (q (w 0x7ee30f82bc80d3 0x14081801d1209 0x263c1c98a66800b 0x18d42a9839b0cb6) (w 0xcbc25841038bfe 0x83e07f816a840f 0x10c0c4811102e9 0x9344c940438286)))))) (q (q (q (q (q (w 0xe3448f42698bda 0x2f72136c54d1a72 0xcd400c8a05017e 0x9b205fc05700b2) (w 0x34420f3c1e70a3a 0x5b2136c521028a 0x1cdc46d427581fe 0x3c421a8a410916)) (q (w 0xa0609a897481e3 0x3400980170031 0xaa622b844b002f 0x13245f98c6d18c1) (w 0x1c4c13e85d909d6 0x17ec2a684b5123e 0x75c644427d8a46 0x1204556405180a2))) (q (q (w 0xaf621e84c68557 0x9b40f284a915dd 0x182163c5210afa 0x2fc44af87870386) (w 0x12041b083b701ce 0x2a4c1ca832880c3 0x2ec42c684a7001a 0x20ec074848d1212)) (q (w 0x10bc15487af0b9a 0x3624184b50c3e 0x13aa0e1c3cb15d1 0xb2e2d285ab0a4e) (w 0xbb61758b4d15d9 0x48a17bcd7f17e5 0x1382091c575006a 0x16ba17dc54d0012)))) (q (q (q (w 0xc5e291855103d6 0x6e419b80f50385 0x70e1e3846481eb 0x6ea18fc51d11a9) (w 0x6ee2bc869d1352 0x157408f834d14d1 0xc9e4698b0c823f 0x2c2c14083550aca)) (q (w 0x5b2194c0410906 0xf1c00b40438086 0x14840f888c913f2 0xc9a199c5790fbe) (w 0x16aa193c4830af2 0xd8400b83cb0aae 0x4400c4327864e 0x157c586400b8016))) (q (q (w 0x1644293811f0032 0x177400584630aae 0x281c5d7800f0bb6 0x5c1e586210906) (w 0x2e07b82f5085a 0x229c409866d0ef1 0xa9c23f400f9176 0x4542a889708023)) (q (w 0x47e08a84ca81ef 0x6219ac5fb0ab6 0xd2e02b833780b2 0xd2a1a6c8c1016d) (w 0x4444df435b8416 0x2b14342898f06bf 0xe1613585ff0c3e 0xdd21c3c083038d))))) (q (q (q (q (w 0xe1c0e388b50122 0xc521bac26b0c42 0x1540b54391925e 0x4fc42f4055828e) (w 0x97c0a3892c827f 0x97c160835e8727 0x66c0ba42c18bfe 0x2aa400c8059020e)) (q (w 0x180c15f8525017a 0xe4c1ba817b0222 0x12d448182f3158a 0x1a0205ec61f04d6) (w 0x81a0bdc61f145e 0x2b4c54985e50566 0x40c00b848b07be 0x17fc1c2868905fa))) (q (q (w 0x187c25a86351606 0x81e0fa88ae8337 0x794021833702e9 0x148c04682bf0562) (w 0x464135860313b2 0x143c3d4847a8087 0xb3440c83148563 0x99c2f1893901be)) (q (w 0x120c12b88131762 0x22fc3a642bf8562 0xef45ea8b9285e7 0x206c25a8499057e) (w 0x2194287847b075e 0x9e215fc41310ae 0x206c12b82bf18d2 0x7ca15fc34d0836)))) (q (q (q (w 0x9ac11542b18562 0x200454d82c885fb 0x215c40d81b9017a 0x106c1a68413057e) (w 0xac406f8a7e866f 0x106c42b83371036 0xafe1a68413057e 0x99c5d885e30721)) (q (w 0xb5c3b4433784ae 0xcdc40180d9062a 0xcde12b861f0906 0xb340708a990e3d) (w 0xa6443b87451076 0x21d412b83370536 0x2a6c06c876881c3 0x3840dc80bd1006))) (q (q (w 0x2f61a682bf103a 0x2f415880df0435 0xafc40e834d01c2 0x259c00b40bd98de) (w 0x1ebc42882a881c3 0x219442885b68563 0x2f4241861f0836 0x186c11c42bf869a)) (q (w 0xd3420980bd057e 0x15541548660857f 0x25921afc68f1606 0x160400b818904fe) (w 0x11ec58183bf06be 0x283c1b5435f9076 0x10240e1836b8bc6 0x8520e1c2671762))))))) (q (q (q (q (q (w 0x17ac0fc80df0e06 0x70c400437584ae 0x120c30f841b06ea 0x19041a680bd0d1e) (w 0x104c4b782bf0536 0x2f40cd81f2857f 0x106c540419b857e 0xb345278251062a)) (q (w 0x1a3c06f81c302f6 0x187c1a68483017a 0x66e637819b0c82 0x2ec42048b0306d5) (w 0x120c34782670386 0xaa43d741c38c3e 0x120c34782b0857f 0x9441d342b18c3e))) (q (q (w 0xb34401887701be 0x8640bd81c30562 0xd3405e868f0906 0x2f6637819b0f32) (w 0x2f40cdc14f1039 0x12d40fd835e817b 0x2f4074834c8387 0x7ee20c80b6817b)) (q (w 0x26ca10ccb030551 0xaf452642b18512 0xaf625a84830c3e 0x14a1afc1e502e9) (w 0x28f2024c4f30092 0x2a6c0d4803b0886 0xdae4cc82d70a6e 0x524133815d00d1)))) (q (q (q (w 0x58e28f84af02c6 0x6e42e68935099d 0x1a2c00641b9893e 0xdd601d86be801b) (w 0x147c08d87d70371 0x216a0dcc0bd095e 0xa6c0dc889d07d2 0x1234006886310ca)) (q (w 0x95c24180bd0836 0xdd20dcc14f069a 0x6e463743758b62 0x120c1338ca48373) (w 0x2e321c2c0bd0292 0x15e4290814904ce 0x1f5c1e58016872b 0x120c5e085d90376))) (q (q (w 0x31bc1cdc7df0d1e 0x6e429081fb096a 0x5c400b41b9817a 0x5c62bc86910c76) (w 0x6e60dc80e903f5 0x8821d5c2030d75 0x133c68d83991846 0x147c08c86030996)) (q (w 0x18ec00b43ad895e 0x40e58186890206 0x346c0c48205044d 0x1b408c860304da) (w 0xec629084b5095e 0x2d6a1dac2050445 0x27e40b843b78c3a 0x7c434885790a42))))) (w 0x2e3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150187977402165231815292388286483),(2,9683608103135158452723536746701078769231804383238),(4,127008962437172),(5,42540468476322859581064279361309769769),(6,1148557008704381143),(7,628949710769930917195077296169),(8,4612068855185731395613),(9,119860593524871),(10,16107044949),(11,14631420108),(12,9798992004),(14,3837174991453258162181),(15,11953868503918762827785),(18,37936842579973),(19,1405117108963969702188357307325834837925150764),(20,1835104),(21,139649050722388),(24,896314743211597958),(25,76473007717344430653481012),(28,5963285945831437142467741565132836),(29,279253966913970183),(31,262464748901864310168371920935),(32,15099961385),(33,8892362056913650090024),(35,9002839868169843277876),(36,574473698805677192465142054952),(37,968391030826524807),(38,9683563503006389360226722564636575695824484450308),(39,1182081065117144116862471870495795931863203844),(40,3800358077694784905233),(41,574473698252265853157117050920),(42,55617340003327623834951720),(43,9195020328),(44,9195003944),(45,9731907624),(46,67),(47,5476443726140886604736308961148934),(48,8892402627248012320975),(49,292764765259030545),(50,123709420126236),(52,74357498024312843367677992),(53,69823915677937124003561619),(54,1085494519158644788),(55,16107044951),(62,9408668240540165488680),(63,3099219652964123844614),(64,1008892638194090080),(65,10000425012),(67,17046683712),(68,117107988783156),(70,10537312308),(72,10000310324),(74,14295408692),(75,981901830580838533),(76,117108525670452),(77,117107988668468),(78,954848892909838389),(80,16980287575),(83,3209985700644520271879),(84,95042914215101600206511034206780497792681252734967838),(85,1044931881580273704),(86,77380661366775036253364264),(88,36874525164759746403885085),(89,9683496604854182252543147880195918343189731262468),(90,8449437548705657290792),(91,17114595424),(92,1153060607929073883),(93,4320673236011461069780877308756020),(94,140203169316904),(95,1035946124077244456),(96,120960574849172),(101,23386858736340463042987140243510090333941411332231),(102,4280113054993441464356),(112,9335137992517187485902),(113,123705594740766),(118,968391030826131496),(119,218259904036963),(120,5192928284428276731693897231114402),(121,81922609545268),(122,77077913344507014758793280),(123,8892371100950303449128),(124,9335178530960543686844),(125,1581108),(126,8449478081103512485940),(129,631425893670518148125462642740),(131,846777893941313576),(132,3726535067654991265837),(134,10773132750418941878276),(135,65300860881368578053231572153597788200),(136,95118829191208),(137,532369834232496144157802037351),(138,125905692565544),(139,90718635196456),(140,125905154768936),(141,125905155432488),(142,125905692565556),(143,73753182904656193364795432),(144,125905155432500),(145,42540427889220429376047691204699529257),(146,12885827648),(147,1026915284114505769),(148,8560329707622524969126),(149,1026915284114505781),(152,1080995317645107374),(155,4685936896273862246447),(156,292768064330924073),(157,563017029335392285),(158,262474118076930293647676858374),(159,131948576833633),(160,100617059360808),(161,96218475716648),(162,127005338427432),(163,100616522227752),(164,127005875298344),(165,127004801294376),(167,12885598272),(168,8456593494),(169,1031441426414805140),(170,819750800901324841),(171,135255031505111),(172,1035923583015108649),(173,1108011966600487046),(174,8523364136588206456872),(177,9076838541687533264936),(178,7181353014),(179,8486470664937018949815),(180,1148541615004549206),(181,6789194543930004275240),(182,8560118009300832780328),(183,8560081975006121230376),(184,9408924972110090608680),(185,8560118009300832550952),(186,8560118009300698333224),(187,1806001728584532012),(189,1153061707239317694),(190,633898146676441616215547707565),(191,9372053992063055855668),(192,596757224566015142690764685352),(193,1040453574143418566),(194,64984448741187539872178217),(195,554003234286264358),(196,102266259734690),(198,35061062630344910472355885),(200,37783433390964441904250925),(201,2576175536713881141762049133969463),(202,572025875844210733),(203,4169459613796068098093),(204,69219231389185426411004063),(205,14228652096),(207,9039895505147381579908),(213,38387232159433359519793199),(214,42374213517755467409314641812480516137),(216,527400239504812618151795007529),(217,1040457421293019176),(218,42540468498610616581878997418280230968),(219,110621398472192531379150926),(220,1148534458916708392),(221,5192928283823850728894325843427490),(222,828762948629815336),(223,8560329707621518287023),(224,860287595594170409),(225,9408979020803848462529),(227,74357940782199960312643636),(230,71335183677961896652873934),(234,4169256928722756739117),(239,2393586795259642097729233456644100),(241,97318524297256),(242,132503030849576),(243,633901773564576426993888272546),(244,1085469776657268881),(245,132503030833192),(247,4949361067128487238079669047033897),(248,132504104607784),(249,16912449588),(250,105561505751093),(253,17114595413),(254,127008023134415),(256,14362878038),(257,12282388532),(258,12550823988),(259,138551350878261),(262,74357940935334443680751763),(263,6789194543928124440613),(264,1098998719897116820),(268,9408979020803848511703),(269,7822284264151601283133),(270,38388006918186353922916405),(271,117653516066873),(272,846777896022474804),(273,9002857885867223318580),(274,9002857885867223187508),(275,9002839868169239298100),(276,9002857882567748780084),(277,1031441974760751156),(279,279253966913847318),(282,35665377961693286171402247),(283,4949435369220960920698839047266357),(284,138552828133500),(285,104465954168998),(289,572025880072405054),(290,37782916828106974120386613),(293,2150150837085366486082543937691666),(295,631425590848641303079366852649),(298,4612194960923569856553),(302,631425893596650097140116676770),(303,101717106917416),(304,12416639028),(305,1040457422299242536),(307,12416639016),(308,32989040255012),(309,12415565864),(310,9076883578784056729640),(311,21104030021522241120941442157502808129),(313,314474553079809162984198832194),(314,8560118009300831764517),(315,139652204838999),(316,15100084252),(318,633901773564567417596147302440),(320,292187098568775819360322641961),(321,139652339761278),(322,7858875980883390013481),(323,252559717098202302111119622148),(330,38388006967747942472499229),(337,15436873830),(340,139103322218702),(341,9445818456959310553295),(342,131951059804241),(343,42041257451984714689062427565229244563),(344,103915727626296),(345,139100906020916),(346,1139514621251829917),(347,1098981675520647220),(348,74356870853029284300251188),(349,1581143),(350,1148541614467506228),(351,5192928284428498160182274318516386),(352,1139511322648936488),(353,9335137994716411568180),(354,1393962650317419330517230361919151664936402950),(355,42540285934636727102365054825505783848),(356,15100084254),(357,5192893617573557348049497091424418),(361,572022031244599355),(366,1031442526463107124),(369,69826370822199),(370,74356870952077138476851231),(372,4686022464666782310447),(374,4503227284614795707067855928631327),(375,963823102587248693),(376,140200686117036),(377,139103656787996),(379,77380587593332633128894628),(380,860288145685758111),(381,626470506440724837014913581108),(382,1031441968183803944),(383,16912449633),(386,12885614656),(387,67103315660577396190797865),(392,9076834035888882344073),(395,9445818459157528158248),(398,633901773896658352168087757010),(399,77380144857963515462033613),(400,10469777436),(401,1080943081916448860),(402,60480052568102),(403,42540468476325277654109487246490337453),(404,42540468436704240904005374886506061865),(405,1144037465621373086),(406,12027736546106405347334),(407,1148557009375502524),(408,116010758864948),(409,77380661380308377942892584),(410,9335097462319832473640),(411,5172571586936438981341931528167464),(412,968374537145335848),(414,130307430326404),(415,9445872508951535780027),(416,76473561187221734990135458),(417,170159960956102633712153737105174216163372),(418,3837377684775725506565),(419,11953868503918762827780),(421,9799016488),(422,17114595540),(424,116561924366468),(425,125358017388676),(427,797206957395509303),(428,58830784634918),(429,100617327550504),(430,33854018585813373099032620),(431,72846340749790158718566440),(433,21103969164386584899639153138088656940),(434,7859159749997756579892),(436,123709756710964),(437,2393586807349232339778499722412063),(438,8301899594121037209655),(440,123315119551120690450546719),(441,527400239836867544817705869365),(442,711157258713754899434530265681200120941998526324092846084),(443,123152349585504),(444,77077544396111991430168759),(445,144290691023950803611259265665017258754052),(446,77078319244940828349309135),(447,117110606323764),(448,69827377856572),(449,1085494519158989007),(450,9408852905719758250024),(451,74357940782199960312635444),(452,37480722248666069948809260),(453,563017031415865413),(454,9335137995816192155860),(456,74355727132375412065665080),(457,968374534258720808),(458,1148550411634270248),(459,15033876534),(461,77077913376038260135616674),(463,12027736547755672788998),(464,38387896309805347112812623),(467,524944610852289885892266934328),(469,1040449723703918632),(470,623994323872435739228702670888),(472,609139345632466079587206856744),(473,563017030543646797),(474,9002857887516893413428),(475,77380661366798129219485894),(479,1139543211977056444),(481,139102583701558),(487,968374537145335871),(488,1139528366354497600),(489,532352604641426851316387078206),(490,36876591452319023832162323),(491,157908631861059581364392708977159911407622),(493,117112150016204),(494,5132046386948660105942762339450932),(497,117110337478696),(498,38387453520367191903887401),(501,414377900465750036),(502,21104030011616605038728964089338888248),(505,1130537661654278292),(507,14228357148),(508,139653077254208),(509,15100084288),(511,64984448786244979776741407),(513,38387232159450402621153321),(516,14899929286),(519,572025877857574941),(520,631424986422665533904655990951),(527,8892371100950639321293),(528,563013731471810620),(529,172884213733461341402471083840784918888477),(534,1148550411231813822),(537,117110270623796),(540,2535563671855448907461402672087084),(541,995365345026801724),(542,9076694401207132921908),(544,33853944789819433645621292),(547,1135012671898640540),(548,64987621964039613358063668),(560,1008927826794635420),(561,77077913344504263832076450),(564,572022030372397118),(566,2576128491667288936085707345477676),(567,122407650373614628820762655),(571,10604240983),(573,1148557009174143191),(575,3136216739298283003933),(582,127008492937348),(587,851250152923922463),(591,140202833797330),(592,105565330546729),(598,9076834030390988759174),(602,163),(604,64380760693736904388812860),(606,74357719601440902302318798),(607,125359358812256),(608,4685941425715099918383),(609,292763116192899092),(611,999917327058370612),(614,8892375604549931081892),(616,73751264200020963558432829),(617,21103644531929143198848045331077283846),(624,4888650045273899197649841059971124),(626,76774648804329548205760565),(627,855785096552177704),(628,631424986422665533903313756327),(629,1085469776657268776),(631,70126220825214540153864254),(632,77077581330138584218648710),(633,8560118003803140194344),(638,463926292795432998),(639,3800484173536549052457),(646,4612194980715517452305),(650,1139532216055480416),(655,128108608659496),(656,132506789404712),(657,132506789388328),(659,128108541542441),(660,633898146602546530435076145214),(661,508942495712010257),(663,121508719485053),(666,292188910518474554870438731817),(667,292764765796040735),(668,4686036006804967432240),(672,10536878152),(675,563017030409134125),(676,901258132033129809411611992108),(677,116558769422420),(687,9076694405056833142919),(688,1135039063399170220),(689,1135037413527748797),(692,139645896450142),(693,37782510801554228887396372),(706,4612172442925030350868),(707,38388006751547669480865821),(708,959370087072161844),(709,117661972824128),(710,1153060607929049303),(711,1013428127954034847),(715,140204712927451),(717,995397782834741403),(718,4169459613797343305769),(721,1031442526463230085),(723,4685981960860659482665),(726,120960574742580),(729,14227865628),(730,15089999660526313381934),(732,69825297104947),(734,572025876515315765),(746,562985691240636436),(759,4612194982366664163396),(761,292764215100563473),(762,4612194982366663966756),(763,38388006990243397869436975),(764,5132068673496882697495886960271522),(767,16980549684),(769,16443547700),(770,16443416628),(771,5131981998951575889001976602992671),(773,15436791927),(779,4685981958661636341798),(781,9335137992516649533505),(790,139103523487844),(791,563013731270271035),(795,8449599697538193727694),(798,9408947493956987871391),(802,1139532216122646624),(805,1031427681042202664),(806,76775866352537745550262430),(807,105016045478050),(808,4611938249146934599721),(815,2854842515468004562997050579441383273061908533),(820,16912449623),(822,4685936895723972141087),(823,35738288988177),(824,9335133492216296300757),(827,4685864843627693793311),(828,1148519072331612332),(829,4612194960922965811241),(830,2576175535806227546357594954498079),(833,1153061708313116862),(841,5172618633494152180603390147264674),(845,8892362091551488745512),(847,95042914215101600206511034206175997971371392219029534),(848,7932671970977170382910),(849,1787965337157812228),(850,135252682399796),(851,1751958533056086060),(852,1823994134176776196),(853,33854018585804027250196524),(854,76775866442592694123528244),(855,3318031),(857,12953526312),(858,604184865318429929678664278057),(862,1112489724348448852),(864,4685981958661636407358),(865,3252519),(867,1769972931565568044),(869,1783483730447679532),(870,8449622212786879537238),(871,1819512527466643500),(872,7932964723096904826934),(873,572025879400980509),(875,127006345191476),(880,9372081014205542219836),(881,14647120165776485146642),(883,160627567726430197933219007417690433306628),(885,10603913246),(886,139094060073032),(887,15435874389),(888,292766964886347793),(893,9335137994716412035158),(899,4612100378732915884061),(903,3726494533608875917317),(904,139102583783488),(906,15435874391),(909,9445872477611964604468),(916,103913848496181),(921,1153060609002791125),(922,1044962119492493487),(924,532352604456945896481807065129),(935,127008492937429),(939,572017632325591071),(940,1004372544281042975),(941,1139534415144755255),(945,968375087236456583),(954,120960574365829),(958,4685981958111746252841),(959,12214526006),(960,292185283408942786960655982628),(961,855785096552194183),(962,3210026233591258038303),(964,123709353992325),(965,126458200227942),(966,571992890495279121),(967,4686036006802416959543),(970,4686035980413466746921),(971,968382783885336742),(973,572025878662783005),(974,1139534415144861751),(977,77078356133923176916361426),(978,1148557009375371469),(979,571987942693019695),(980,16040779983),(981,127008694264015),(986,292768064330965014),(987,950360687451996212),(989,633901773896662832674883518516),(991,123709420126224),(992,123709420126238),(993,797172872333721656),(994,8449599695888791928980),(997,38387564205356125650427921),(998,3209999211993493839903),(999,16846086342),(1000,77077913330993465621053602),(1004,38388006918186353922859061),(1005,72846340952475784269037701),(1006,126456051867702),(1007,1148550411634614491),(1008,122060220833975),(1009,32989040254996),(1010,77380661380303427321823394),(1012,572024230267854903),(1013,117106310570056),(1014,21104029996757999467943174895263260718),(1015,14352044306644888551455),(1016,15033958464),(1017,34088551882774),(1018,140200551833772),(1019,262463237633904823839481896966),(1020,126454307037212),(1022,1491011),(1023,139103657705574),(1031,9335115478367811158180),(1035,292763115588919313),(1036,1134992872366907445),(1049,391848905400557599),(1051,463926291520200745),(1053,1148557008301646014),(1055,15301681193),(1056,1148550411634647175),(1057,35737685065757),(1058,16912449621),(1059,13221953669),(1061,140202632470741),(1062,38387232159441056772317225),(1064,9408979023553701355727),(1065,8117526774615244963972),(1081,1013431426489106504),(1089,139103255052384),(1096,138003138732094),(1101,117111747141780),(1102,16107995241),(1110,9335137992516717682876),(1112,139100503121972),(1118,292766964886462495),(1120,1736801),(1121,123159665098806),(1123,572025878461472799),(1126,572025878662799391),(1128,4686036006804967137335),(1131,117661972430864),(1132,3210012722792375951391),(1135,4686036008453496381469),(1136,572025879938170940),(1138,8744711522236567945300),(1139,562996687028002845),(1140,101709120962600),(1141,73752887671172173785399444),(1143,120960574963764),(1144,12952797214),(1145,1139534415145648214),(1146,633902378027486230457500319903),(1148,508967237945262128),(1150,123707943551006),(1151,15100018718),(1152,6442975262),(1156,1108009217821393055),(1157,572025880072536126),(1158,1031441968183820340),(1159,572025878461554743),(1160,122060220711091),(1161,69827377872958),(1162,12952256540),(1163,16913170556),(1164,81919253839900),(1166,819737051435286580),(1169,1143996227424780340),(1170,69827176415294),(1171,1130473333377974334),(1173,1031448024021835924),(1176,35667111960142564081082390),(1177,572025876515299359),(1178,1031444175261311109),(1179,1139534415213010996),(1180,1148522370933645490),(1182,9445881522747256512685),(1184,571992890830946359),(1186,3800358080444033851433),(1187,62129588150313),(1189,123709285892160),(1190,116554675683392),(1191,123709420126272),(1192,117654187327552),(1193,1108009217821139103),(1194,10536878144),(1195,9335178535359395651772),(1196,10536878110),(1198,59380540940356),(1199,123709488152735),(1201,9445881516150925058238),(1203,1139543211977195725),(1204,1139543212379906212),(1206,1148557008301629628),(1209,127008023134343),(1211,123709488226502),(1213,9335178530961013309619),(1214,3726535069854014447636),(1216,4685765759488022167590),(1217,9002857885867223064628),(1218,1035927981531652233),(1219,571992890562445343),(1220,1013428127953821748),(1221,77380587593326032367927348),(1223,1139514621251829812),(1224,4612235521360111607837),(1225,4279914871868275204132),(1226,73752887671172174389158036),(1227,4353710855362368151590),(1228,4353724365611360108575),(1229,571992890495377446),(1231,106113341849628),(1232,69827377856604),(1233,1026926273861558336),(1234,8855464076159572877366),(1235,314470321470415540720478142508),(1236,9445818464106941382829),(1237,508942496181977129),(1238,1013378639930564661),(1239,3210026233591257939999),(1240,10603995166),(1243,1080989263283986504),(1244,562980193548083220),(1245,711638568502304823),(1246,77380587588826834210037908),(1247,9002857885867558862900),(1248,17046683735),(1249,4538421519069932724292),(1250,869298643609600052),(1251,69519064370994348762603575),(1252,79172421296209),(1253,117112082825268),(1254,9335088447423123341340),(1256,76775644847480476873769104),(1257,8855148793948214386743),(1258,4706091023448653364388929567383605),(1260,1098979475155214388),(1262,4989928379746621843788731813134389),(1263,959367336615452819),(1264,7084252354570109820981),(1265,139102516822173),(1266,172884213976857684286674505240431135539230),(1267,963817603619864636),(1269,172884213875458018691234231915361341915180),(1270,544757996422839463842226282537),(1271,140200686051506),(1272,1098996520874180756),(1273,572025877991792671),(1277,76168156509489641294209054),(1278,4949479940506231163900095528321172),(1279,1144019871287582878),(1280,9445881510652964102334),(1281,135254360244371),(1283,9408965501208202059959),(1284,139098824826910),(1285,135254628819103),(1287,9076694401758298259591),(1289,391847256133115935),(1290,9003038053494166814852),(1291,76473450461726245939486926),(1292,968375087236694163),(1293,572025877991710751),(1294,7896071240446439505981),(1295,17046683745),(1297,633902378470018916152197267508),(1298,69827377725500),(1299,121504558719036),(1300,69827377741886),(1302,12214607926),(1305,15435898921),(1306,16913170549),(1307,9445872513900143747260),(1308,8855473099851636269140),(1311,122604070346814),(1313,117661972742198),(1314,1022420481855488052),(1315,1022418281489924148),(1316,118211795779636),(1317,463926291654434857),(1318,140202833797318),(1320,1103497367762665619),(1322,2832529517943985306995213925517512490407485446),(1323,572024228724351007),(1324,9371810785588952809630),(1325,9408924972108614082722),(1327,125906363392052),(1328,139653077254174),(1329,1004372543476129854),(1330,1107989974488645815),(1333,2211045119104011747347490360803356),(1336,1035946126090887302),(1338,4611978783192244264977),(1340,9297978754048064987190),(1341,633902378211998707192077582498),(1342,9298194926832661831741),(1344,1134992872836702269),(1345,16106987561),(1346,524934333912740868483287810103),(1347,571992890830946335),(1348,571992890830921759),(1349,134698496589876),(1350,1736791),(1351,571992890360979485),(1355,1144014365272825887),(1356,508942496181977105),(1357,35738154885151),(1358,9335079445721427624140),(1359,139653278580841),(1360,125354929627166),(1361,15301746793),(1362,125356540239926),(1363,1080989269122424916),(1364,118207835955252),(1365,16913301621),(1368,819741998432395327),(1369,9003096602489420095684),(1371,17047142519),(1373,138553766936681),(1374,4611978783193183805469),(1376,120960709206068),(1377,1013427027972497541),(1378,135252212572212),(1381,14362787959),(1383,508942496047759401),(1384,15099740176),(1386,3800358072196757004305),(1388,1835095),(1389,292764765124894749),(1390,74659729681894428019818548),(1391,1004372544080232510),(1393,35667149065325183895003177),(1394,138552827412577),(1395,7084410015748688412725),(1398,31435871654545605244936233),(1401,1753185),(1402,1135032458007085123),(1404,572025879736918076),(1405,118211393142943),(1406,9408965508355497582782),(1407,1112490274037334068),(1410,522476387627212836),(1411,9408979020803647135934),(1412,4685981937218005229585),(1413,5192928275054083547759193950183465),(1417,4685936901221664596009),(1418,117653516132416),(1419,1040449725718257799),(1420,14362001472),(1422,103908211408952),(1423,62126769496111),(1424,572025876515348536),(1425,108312969494662),(1426,562985691509096479),(1427,9003038045793223336068),(1428,14757823148216879308818),(1429,4612235521359776063533),(1430,572025878662856735),(1431,117655328333910),(1432,135254830145715),(1433,14429184071),(1435,623995532539951397781544075412),(1441,571992890562437161),(1443,9408924972111030304974),(1447,9003038045797384093828),(1452,73752887693691822062289044),(1455,1148522370866495654),(1456,8228216242957416915008),(1465,76473782561672966145056988),(1472,572010485164671007),(1473,9371954918371362455710),(1476,628947897160025248592247275678),(1485,572025878461734974),(1486,135254360367302),(1496,122060220809399),(1498,62129655554115),(1500,562985691240456221),(1504,9445881521099398504670),(1505,562985691240636447),(1506,4685765759487887794205),(1513,3136239257296285614109),(1514,382841706145816605),(1515,16108011625),(1518,122060220588179),(1519,3726494533608876089364),(1522,76473782561666368001384636),(1523,135254360342735),(1524,1098995421161300116),(1526,292768064397975569),(1528,122060220784775),(1529,9335137996365948010660),(1534,139102651064477),(1537,1139534415213011092),(1538,572025879736934462),(1539,131953610006582),(1544,123709488226439),(1546,571992890830938160),(1549,292764215905869853),(1550,1035953271506542656),(1551,571992890495377430),(1555,17047535735),(1561,292768064398073885),(1563,968378385771675814),(1567,1148557009039925461),(1571,562985691710423069),(1576,6442696732),(1581,1130538761300140230),(1587,1157557610485874752),(1588,562996686424023069),(1589,77078245444448234050519202),(1590,9335137996365679403184),(1591,1753300),(1596,117661570228361),(1598,1148550411634647206),(1599,9076870068535266394247),(1605,463904850171043881),(1612,9445881521099398504638),(1615,38387748627738325342937126),(1616,1139534415213011140),(1622,97311141642296),(1623,67402300447969143364706342),(1624,35725578544924562989415428529248985129),(1626,126457663250599),(1632,4169256928723025199145),(1634,9003096605238333579460),(1636,105007723020344),(1637,12952797212),(1645,1293579345428993992966951144645970544585490438),(1650,10670538768),(1651,2013495312),(1654,123707943551004),(1655,15100018716),(1656,1139532216055480348),(1658,9445872510601273245819),(1660,123705527336976),(1661,15099723792),(1662,125357211328576),(1663,8744499848655498158178),(1665,131951865176092),(1667,38387896309805347112812591),(1668,628947897750361596845895303334),(1670,609126650177158998776142250116),(1673,77380144848943670346776751),(1677,73753035317191154599231637),(1680,1148557008704381135),(1687,1076464776895717551),(1688,157908631861047200754963323570142096556038),(1689,124807321944247),(1701,9408884439714383716527),(1703,4279937392065435312148),(1704,77380144830929271837294767),(1706,15436906601),(1707,126456722956352),(1708,1157564208629399648),(1709,508963937866588197),(1712,139653412798569),(1714,14905446626656480772125),(1716,1080989267780247616),(1717,1031444175731146949),(1721,15100207168),(1728,712768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743821 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef6241868b057d 0x1a2c2ff8d21057d 0x211415fc4830c3a 0x12d405e81b903f6) (w 0x106c15e880087bf 0xfbe0fd81b907d3 0x4b411882cd0821 0x7dc2ee85e3048e)) (q (w 0xb4114822102de 0x15840ce81a306a2 0x132c2678d1b0732 0x12bc28f81190c06) (w 0x311a0b7c60f017a 0x3641fb82511562 0x8b420d80df1036 0x31bc0fd83df07de))) (q (q (w 0x21aa0cec1b901f6 0xd460ce81b99182 0x4a4278804500d1 0x52430e84af0a3e) (w 0x207414d8336808b 0x4a61a8819d01d2 0x21da19bc38518dd 0xd4405e800d0252)) (q (w 0x5f2094cc6f033a 0x18f447a83b709d6 0x14842bc861d0912 0xd420bec68f0fbe) (w 0x39c38f4337866e 0x5bc436850d070b 0x120c15f885510ee 0x21d409480bd096a)))) (q (q (q (w 0x67419b880306a2 0x3ec40e416f98de 0x4a6094819d02de 0x67425a839b0371) (w 0x31bc05e81290a42 0xc046978c6a817b 0x4c4488412982f2 0x4a6094893915fa)) (q (w 0xb341aa8c5b0d01 0xd540d641319616 0x187c20584090bb6 0x2d7c0e2815882df) (w 0xbca0acc55f0d0e 0x95466088a70532 0x281c0ac8825059a 0x29345d885db0bc6))) (q (q (w 0x1d320bcc4830c3e 0x202c4128bd501be 0x229412c817901d2 0xb344d5812482f3) (w 0x29342ed85e302b2 0x2f412c88011762 0x7ec20d84830c3e 0x5e20cec1fb01d2)) (q (w 0x96428c819d02de 0x218c0fd8483017a 0xde20bccc6f0836 0xdec29a419d85ea) (w 0x266416b812f0fe6 0x183c0fc8259046a 0x37c40c8ace835b 0x964241819d105a))))) (q (q (q (q (w 0x7140d68812838b 0x1742f588af105a 0x13a461b41c58036 0xa6c12c8ace8603) (w 0x33b219bc0bd038a 0x71412c833718d2 0x3643bc41c5817a 0xd4606c875e866f)) (q (w 0xc0c06f8c690e61 0x2ec42ed85e30602 0x13c55843038906 0x14d403b82cf05aa) (w 0x76414d867b0fc6 0x36430787610ee6 0x71419b830306a2 0x34246801b01d2))) (q (q (w 0x120c0bc82590bd6 0x13e05e851903f6 0x22dc06f8c690ea1 0x2f4027800d04b2) (w 0x36637817903f6 0x13e00683e903f5 0x76c4128ad51035 0x120c0b741798be6)) (q (w 0x2a0454d41c58082 0xc0e20d812503b7 0x159416682810e4d 0xafc23d883b02f2) (w 0x183c00680fb096a 0x2f40208519009e 0xc0a0bcc1fb01ce 0x3407d817901be)))) (q (q (q (w 0x20ea027c04f03f6 0x1d845f689fb059a 0x39c06c8ad101be 0x10400680fb009e) (w 0x346a027c0bd03f6 0x176c0ac4179948a 0x120c30f849f149a 0x3415e81fa82b3)) (q (w 0x229428381c48503 0xc0e06f81fa838b 0x1cac06a8a9b0eed 0xc0c3a882a114ea) (w 0x71425a82bf116e 0x13c1408811001a 0x20ac05e81fb0082 0x31bc00680fb009e))) (q (q (w 0x13e1d1859c801b 0x4a20e2c00d0371 0x177413282f5033a 0x1ea41de412993de) (w 0x5620cec61f08f6 0x21dc12a82cd0602 0x176c2e685e3033a 0xaf40948bb1103a)) (q (w 0x200c2418875096a 0x4a60e280bd001a 0x94c0fc87810fed 0x27c00241598c1e) (w 0x8d46458931026a 0x160fc860f04a6 0x6c06c81ad0ed1 0x21bc074848d103a)))))) (q (q (q (q (q (w 0x120c41a887102de 0x21d428c85ed069a 0x4a405e8253001a 0x1da42f9838482df) (w 0xd3407d881d01b2 0x2f4006812902de 0x5be14f8ace8253 0x13e1cf804f0659)) (q (w 0x101423a802708dd 0x16d436786dd009e 0x170c09781350266 0x2943c289af0b7e) (w 0x2a344344027851e 0x1fea006c00d0252 0x120c0bd404f81f6 0x340fd80a58d1e))) (q (q (w 0x2a094cc6f059a 0x204c416800b83da 0x4ce006868f017a 0x28ca052c0a51631) (w 0x3405e84b50736 0x2f428d885709ee 0x187c2418a7a833b 0xbd441641c58d1e)) (q (w 0x21040e041ed9026 0x7e432841c198fa 0x214405c80e084a7 0x2e6241861f0d1e) (w 0x2f4070c0410631 0x4ca12ac12903f6 0x2c1c0e286830af2 0x120c006868f096a)))) (q (q (q (w 0x70c10c80f48267 0x3d40f6813281eb 0xaf40274133801a 0x7166348cee8387) (w 0x70c09980bd0082 0x104c12a81339632 0x104c05241c383f6 0x4467740a5801a)) (q (w 0x10441280fb114e 0x4605e800d01ea 0xc9a07ac255029d 0x1f7c07a82f114b6) (w 0xca405280110af2 0x95458c81c30c1e 0x12d420981fb0d1e 0x46094800d017a))) (q (q (w 0x7ec00884130339 0x40c2c0898e8023 0x208a052c61f065e 0x1f7c19340f581f6) (w 0x1c72081c68f0af2 0x2f40eb841b01ce 0x4cc094c1fb0022 0x5ea099c1fb0826)) (q (w 0x120c3478329059a 0x106c099860f10ba 0x340948b19017a 0x1f42099c1fb0826) (w 0x53c081c4830206 0x2c6400881c9096a 0x7ec209800d0252 0x4451981328023))))) (q (q (q (q (w 0xa6c29a4011817a 0xd3405c8c6e8253 0x1bc41c24133801a 0x4cc43b834d0536) (w 0x4ce00880bd04b6 0x31bc09982bd0699 0x120c09883288267 0x3434780bd0c3e)) (q (w 0x96c098cc6f0c1e 0x4cc401834d017a 0x37c1d341338022 0x2e43418877059a) (w 0x2f412d830b0906 0x21bc2bc834d0d1e 0x31bc00680110266 0x1f7c18f80168173))) (q (q (w 0x2152099c5790d1e 0x4405e80b90a36 0x5ee12c80fa8173 0x2e348800b08c5) (w 0x5ec1a685070261 0x2f400880b9103a 0x200c0058c6e8263 0x2f425a886f0262)) (q (w 0x4405c881d001a 0x40c637400b869a 0x20741a6800b14b6 0x12d400680110172) (w 0x195c15c84488017 0x1fea006cac1012a 0x1d42008c257049a 0x3e205cc7771836)))) (q (q (q (w 0x1cc1cc87e30512 0x17f422d8be907e2 0x40e425800a817b 0x5a098c26702cd) (w 0x4944154167889a 0x676039858482f7 0x20b43bc88191535 0x154408f41c39026)) (q (w 0x3c6078831c823f 0x75e00586350179 0x1e9422d868d01e1 0x3c625a83d90c6a) (w 0x8ea0f6c0930031 0x7ee13381310292 0x2da10ccd6b0f89 0x9560818483083a))) (q (q (w 0x35ac26781150d25 0x22746a58601095e 0xa0625a800b09ee 0x18141ec809517d1) (w 0xaf60d888228573 0xa6444a8bfd0e91 0x95c40d42bf8536 0x2ff443242f184aa)) (q (w 0x200412e81fa85eb 0x21942fe845b03ae 0x122c00b800b07b2 0x12d412a8103091e) (w 0x26dc19d824483af 0x864060881b10b6 0x5c22e8255011e 0x2c081848f0916))))))) (q (q (q (q (q (q (w 0x1cc2b5874283f7 0x12e442d421984aa 0x180414d825510c6 0x123c245801717d2) (w 0x86400583d90206 0x95440d82f10536 0x353a0fdc1d703f6 0x18041cb8be900e6)) (q (w 0x22745eb82810536 0x17b400b800b1036 0x2c1ec81fb03ae 0x40c247848b0906) (w 0x4c455841d784aa 0x124c0058315059a 0xc520fdc2550206 0xa6c0fd83951562))) (q (q (w 0x95408184931036 0x75c3d2886505e2 0x123c24580170016 0x21920ebc2550206) (w 0x122c00b800b01e2 0x7ee12a8103091e 0x10fc23380e50645 0x95408180dd0e86)) (q (w 0x56a0fdc1d703f6 0x5c430f800b01da 0x216a0b8c1d703f6 0xfc4039897d0692) (w 0x17f422d829917d2 0xbd440d88650e86 0x123c245801707b2 0x75e00582550206)))) (q (q (q (w 0x54c0fdc28510b5 0x18040fd4153811e 0xf640a9821917d2 0x40c247848b002e) (w 0xa6c005825904aa 0x28cc20f883e82a7 0x9540a9881a83f7 0xa6c4f0415383ae)) (q (w 0x54e0a9817083af 0x54c078825510c9 0x40c247848b002e 0x41438340f18016) (w 0x8645f4860110b6 0x3743a182a7087e 0x123c245801707b2 0x2c12c82550206))) (q (q (w 0xae40a9817101e2 0x123c24580170016 0x40c24180b70206 0x60450c834a816f) (w 0x4aa078c5210292 0x1e6c39841038a46 0x1fa40b241058ef2 0x58a095c5310a5a)) (q (w 0x205454f81538c46 0x1dc20b8c0b71ac2 0x14143af8aa102a6 0xf3c2dc41538ece) (w 0x12d4078418183ee 0x8662ee897a81e3 0x132a0d7c1af0d55 0x29940c442458a3e))))) (q (q (q (q (w 0x1d2a12ac4b505f2 0x12440cc425d811e 0xa0616c86a08333 0x22b2142c559002d) (w 0x5a061cc030186 0x1a544b3858d0556 0x11f4240863685e3 0xc0e2b789ea8603)) (q (w 0xc7622e844f002d 0xa4e14982a50d95 0x622152c157002d 0x12d415a4189896a) (w 0xc7e25a89c4856b 0x288a191c4b5131d 0x12d43dd4327896a 0xbe625a82f88653))) (q (q (w 0x262a196c4b50681 0x12d4035432f896a 0xcde25a864e80d7 0x34321a0c4b50fc9) (w 0x12d40f44349896a 0xd3625a843c83d3 0x3f21bcc4b50bf1 0x12d41ee40fd896a)) (q (w 0x10e25a804286f7 0x6ea1c2c4b509d5 0x12d416541bb896a 0x79e25a81e68597) (w 0x1f2065c4b50195 0x12d40be407d896a 0x29625a80a482fb 0xe56229830105e1)))) (q (q (q (w 0x1164061869504f9 0x24e04985a28187 0x5aa089c6110225 0x27441b380af0062) (w 0x1e437340318696 0x133a03cc1f900ea 0x17342ef88470236 0x2fc45f38bdd0032)) (q (w 0x46e13386270902 0x182078c26701e1 0x27c35140618af6 0xb4c01f40a38146) (w 0xe662c7876e86cf 0x12041808451002d 0x25021cdc7e10603 0x26140ba439f8532))) (q (q (w 0xe6444543a382da 0xe9e2e483f28733 0x91625786010489 0x147c27643b78a76) (w 0x19221dec4af0292 0xf3e31588e114d6 0x1a2124c249073d 0x14840a4824106b6)) (q (w 0x7b21adc2670c4a 0xf6c1fa4085810a 0x15fc4d487f483db 0x2c9c00c43db885a) (w 0xede1db838087bb 0x4f21efc41d0051 0x63c0cb43e98076 0x65e31283bc831f)))))) (q (q (q (q (q (w 0x1d1a1dec7ff114d 0x209a1f7c7530142 0x59445987e901d2 0x137a1f9c5310a5a) (w 0x252a01fc4dd007e 0xc52200c94f1806 0xec58f813d0516 0x7e44c082d903aa)) (q (w 0x2c460889683ab 0x201405b8814880b 0x22a405b887e880f 0x1a541c6827c8817) (w 0x22ec05b88868823 0x2ca41b781b6883f 0x2dc3bd41b78dc6 0x2dc40f436f8ed6))) (q (q (w 0x2dc44b4429905e 0xb344b1442f90f6 0xbde29182f6886b 0x20b21e1c3c31025) (w 0x113419643d187a2 0x12bc2a6826d039a 0x17f431185210706 0x6da0e6c69703ce)) (q (w 0x5dc07785c500ce 0x3dc0c482710d96 0x18242c985ed07ce 0x17b40c68c1480cf) (w 0x2f2077c29704ae 0xb641ca8a9d1122 0xe0c50b40bd87b2 0x3314154812282ef)))) (q (q (q (w 0x14744b4854d0bf6 0x48e34a8383095e 0x7020b3c45b02cd 0x14741e38a0107b6) (w 0x229a0c6c68f168e 0x3a444b41b785e6 0x266a0e0c951016e 0x21f20f3c2d907d2)) (q (w 0x203a138c8a1016e 0x216214bc51f095e 0xcb640d82f381d2 0xf6e44280b71171) (w 0x2754096846709dd 0x21521f4c2d91336 0x10fe42b843d8826 0x252a1f9c3f3111d))) (q (q (w 0x220c4a884130142 0x7060e084288887 0x1d0c42d80c310c5 0x112e37688568187) (w 0x197a227c0b710cd 0x113c42b445195ce 0x1d5405b874688a7 0x116e005887888af)) (q (w 0x219c3b3817d10c5 0x2c13b445d90ba 0xaac1df801684ef 0x1a542c68459056a) (w 0x14f40ce84b8856b 0x144443e419d8536 0x2274078845990ae 0xd6c44244639aaa))))) (q (q (q (q (w 0x1dc2232c62502c6 0x1a6c6ab80d91266 0x46c3138157002e 0x2234205887f114a) (w 0x11be27b846308ca 0x1a541ca82a904f9 0x229c44688a50236 0x13dc2318465077a)) (q (w 0x58c42b411b88de 0x145c5518bd70c4a 0x254208dc11b0b26 0x58e01488870c36) (w 0x17407487d919f9 0x9f605b8a9f154a 0x18400b8cad18d9 0x1a5467e858d05b2))) (q (q (w 0x13dc13e8abb01d2 0x46c552824d113a 0x12fc22c80b7153e 0xe5602e87d884fb) (w 0xeda13ec27d1aa9 0x17b414d821301fe 0x6ec5e043b783f2 0x1b340b483c708b3)) (q (w 0xedc4448b470d1e 0x31bc27b80e9103e 0xbbc442880502c6 0x5a608d827d0052) (w 0x21400c892b0419 0x3dc1ec818912e6 0x9b41c1860104c6 0x1cea07bc623095e)))) (q (q (q (w 0xede473820d81be 0xedc231c0e90ff5 0x71440e43b79006 0x716074824d072a) (w 0x11be54b803b19b5 0x114c23ac41b10f1 0x3dc1db81c508f7 0x11f418043b7816e)) (q (w 0x340a131c263091a 0x21d4634848381be 0xedc408824d04c6 0x26e406e8748876f) (w 0x188c257826d00ce 0x1743ec882103f2 0x18ac174810f0dfe 0x10bc0ca84b30bda))) (q (q (w 0x332a033c24d111e 0x208403381b918d2 0x224c403824d0fb2 0x9f402e83b7085e) (w 0x1d4a033c11b02d2 0x7e45e9810f81be 0x44416881310ee 0x65607b80e90822)) (q (w 0x2954276856505c5 0x3bc4cd803b025a 0x3a441582e385b2 0x22ac1ed8811049a) (w 0x188c05b84af032a 0xafc1c68662832b 0x3fc31c89930512 0xcd44b481891042)))))))) (q (q (q (q (q (q (q (w 0x9342fd854d039a 0x224c403889504da 0x5a43118067032a 0x46c27b85ed095e) (w 0x3a4412406784fa 0x9b602e87d902d3 0x209406c8a8f0ee1 0x202c13681b701d2)) (q (w 0x46c033888d0816 0x120a136cb2f00cf 0x98c42a8c0717aa 0xfec28b859310b2) (w 0x46c551826d10b2 0x164c5eb80670a2e 0xd6c43f406780ce 0x172c50a411b910a))) (q (q (w 0xdf400b84bd0f12 0x2c3ef861d0af2 0x1f8c03987d91112 0x17414d811b100a) (w 0x2214320887f0a42 0xa44428163129e 0x87454b83508237 0x3c405b805d0fb2)) (q (w 0x300c06f81c284db 0xf644b98909010a 0x200a13ec30b0c46 0x3c4174c8010836) (w 0x2f1403c84c2866b 0xb6401d81f900ba 0xa241ab407984ae 0x5c48b83bf18da)))) (q (q (q (w 0xcd41f4836102ae 0x1484311826d04fa 0xa1c189427d81e2 0x1dec54b89990076) (w 0x264c001810b01b2 0x1742f6829b0baa 0x7e408480b7156e 0xac4636410984ae)) (q (w 0x16340308017077e 0x101c084841f1ab2 0x95c13e815104e2 0x1d82085c0f10a42) (w 0x207213ec90905ca 0x9f41ec82878836 0x188c07487fb1036 0x300c0e142b181e2))) (q (q (w 0x24244aa80e9010a 0xb9631183d912e6 0x1cf2189c0e91059 0xefc15a828908fe) (w 0x208c4d18017058e 0x252c18980e90b1a 0x184231824d05ca 0x3c431185ed18ce)) (q (w 0xad6074842881e3 0x19c08580f10562 0xb7c06c877681e3 0x1d42085c05d043a) (w 0x8ec1668c3301be 0xac612b82670292 0x1d445fe801510e9 0x22dc158881100f2))))) (q (q (q (q (w 0xac61ed86090216 0xac4163c0e91055 0x1dc2078c11b01e2 0xb3416f823f12a6) (w 0x30cc0db42b18c4e 0x17413382b1043a 0x1e40db42b184ae 0x102c158880b0b7a)) (q (w 0x5a40dbc0b7184e 0xa408d80f102d3 0x1945e287c081e3 0x46e01482ef12a2) (w 0x2b9c0a58b5f080d 0x1cc04780850fc6 0x26f42f182890346 0x30fc34587a312da))) (q (q (w 0x164c185819d110e 0x2224005887d05de 0x21fc4a880290236 0x1dba033c0f100ce) (w 0x2be416f811b81b2 0x52e02e829b043a 0xce43cb80310475 0x52406c8a1901ce)) (q (w 0xba2018c0b704ce 0x68e311890907b2 0x204c0d186070ebd 0xc2c01882570296) (w 0x19c0db80f10b26 0x95c09581d48347 0xc20d1c0f10346 0x3a4092403181d2)))) (q (q (q (w 0x68e07881a3036f 0x42420f867108e9 0xc4203845302a2 0xad405b85930816) (w 0x19c07881a304e2 0x121c22c40678052 0x2d1c34780f1878e 0x20144a787d91112)) (q (w 0x22140b1851f08ca 0x426033805d10fe 0x712085c26d0215 0x3a441587fb01ee) (w 0x147c23281950216 0x422085c10900ce 0x11bc3bd415182d2 0xa6c2ea807701b2))) (q (q (w 0x3dc0748879105e 0x6541ed81f9049a 0x147c232810b080e 0x17b408480b702a2) (w 0x1de03384b300ba 0x18940a487351a11 0x3de257851f04ce 0x2014177888103a9)) (q (w 0x164c43f866701ee 0x11207bc06700ee 0xc1ba404584ce 0x8c12285610316) (w 0x1cc495899301fe 0x17b4320829b0fc6 0xe0fc84b300ba 0x30fc69085970509)))))) (q (q (q (q (q (w 0x1144028003110e 0x254407b88890016 0x19c44082ef10fe 0xba207bc0770b26) (w 0x4ac17182630062 0x188c28f80b704ae 0x164c07b8125095e 0x5a4074806700ee)) (q (w 0x37c22b410981ee 0x164c018840717aa 0x102c13188790382 0x1dc07b80b70212) (w 0x1dfa018c02900ce 0x1dda033c03106b6 0x19c45b80d913e6 0x19e01880290142))) (q (q (w 0x19c43a835b1485 0x19e018841307fa 0xa403bc35b08c5 0x19e0338029058e) (w 0xc405083950cd1 0x3a4182803081ef 0x19e033802901ee 0xc207bc417087d)) (q (w 0xa2033c067151a 0x2c243bc41098296 0x42407380d90e5a 0x95c01880290142) (w 0x23fc06484768213 0x364014410b8052 0x54601884770297 0x19c01881090215)))) (q (q (q (w 0x6d2033c031151a 0xdf400b83cb0376 0x1f7c347861d0af2 0x95c290835b102a) (w 0x84c1a5820e8213 0xb3411e81f70416 0x52418d83150392 0x204430e829b04ce)) (q (w 0x17b408488b9116e 0x105c22e410984ae 0x95c08481f90f0a 0x104c033845b0142) (w 0xc6a084c0310052 0xa6c0ce872503ba 0x37c1f7410b84ae 0x42c39681dd1086))) (q (q (w 0x2841fe80e7113a 0x4242c9841308b6 0x426018802900ce 0x42403b81b7058d) (w 0x10d446c40778052 0x5f41be8761097a 0x1a3c199861d0af2 0x2841fe852107f2)) (q (w 0x42e126841308b6 0x208c41689ad06e5 0x42c44e806f01d2 0x116c050810900ee) (w 0xc4014841300ce 0x31e40df817280cf 0x65c0d98d09075e 0x147c13386250292))))) (q (q (q (q (w 0x3c40994077895e 0x1e1453040f18d1e 0xd6c078881503f2 0x1da084c2570a3e) (w 0x4243bf8045808a 0xff4033802902a2 0x81c00140778062 0x42412b830b0142)) (q (w 0xa4033815100ee 0xc405086690062 0x147c07883f88007 0x1dc022846280ef) (w 0x19c01481510006 0x132022c03107fa 0xb9c01180751ab6 0x284c13487e305c2))) (q (q (w 0x20ac15383c10a2e 0x1c64413882d1036 0x39c0748cef0ec2 0x9340fc805d01b2) (w 0x23c4dc873c8047 0x8c022404d80e6 0x2840a8800300ee 0x19c25980310052)) (q (w 0xc438a8031151a 0x99c0ae80ae8007 0x25cc04283970047 0x11624c8af307b2) (w 0x8a033c49907bd 0x114a03bcb17010a 0x114001406780ce 0x1054001404589aa)))) (q (q (q (w 0x95c1b540f189aa 0x3c403341098c1e 0x852085c4d50006 0x1fe2f6821300fe) (w 0xa2c0f381a90631 0x260401d812b00fe 0x13543da839f01de 0xb640fc825707ce)) (q (w 0xc20a810b008a 0x107440d404589aa 0x11426a80030267 0xc466891482a3) (w 0x1e6c0a8810b09aa 0x57608584d50006 0x5d20b4caf30005 0x27c41ee802d006a))) (q (q (w 0x107443285fd039a 0x7c40b480ed010a 0x57426a80030a42 0x5a2016c1510d66) (w 0x3944e4417389aa 0x17f41fa84371702 0x1074432876710c6 0xf6407680d7010a)) (q (w 0x1354001802d02e6 0xb60a8815d0216 0x1de40f80770ff5 0x3b404280231459) (w 0x1dc26a800302e6 0x8e02280f1005a 0xa016c8cd0ec1 0xe01184d51182))))))) (q (q (q (q (q (q (w 0x105c40d88330591 0xa2011caf30052 0x8c579804581d2 0x21ec3ad88868047) (w 0x1dc5e187c080ef 0x114c40f8af310f6 0xc2c58a40778046 0x8e011845300ee)) (q (w 0x19fc0568085074d 0x12ac2a440778c42 0xfe2b2803f0b76 0x10b437c887300ee) (w 0x74c43187ef0d1e 0xc5418d82cd03ba 0x1c743b38063164a 0x200443380e701b2))) (q (q (w 0x95c0508207082e 0x34cc08f40ad8536 0x396133860100fa 0x2ac25183c703d9) (w 0x4540f58317099a 0x180434780e50fea 0x35545eb87dd1ac2 0x2bcc01480ad09ee)) (q (w 0xc305830502d2 0xaec05086690046 0x1a0c24e80768157 0x1fbc34786f9007e) (w 0xb340ee81d307b6 0x18c59289e70636 0x39c06c87210ed6 0x222414d8af310f6)))) (q (q (q (w 0x141401188051102 0x95c055840b08a6 0x114201fc0030c16 0x1a2c4b680df127a) (w 0x2bcc43d81630c8a 0xc01f88870bfa 0x8c40288890c42 0x2ac10080ab103e)) (q (w 0xc144f986ea8047 0x8c20a802901b2 0xfe05086690576 0x21ec06c8a870ed5) (w 0x8c14d825715e6 0x18e01f8b19007e 0x39c44287cb0e41 0x8c579887b02c6))) (q (q (w 0x21fc42b850500c6 0x215c58a8003007e 0x1f644124023807e 0xa201fc05d1016) (w 0x8c63740638832 0x1de05b8a1e8047 0x2f0c055c0d906dd 0x1dc2178c03083e)) (q (w 0x10a427287e300e6 0xf6405b83fd080e 0x3443a940ad8046 0x309c1fe80790ef2) (w 0x2b40018023016e 0x8dc22a81d681cb 0x18ac02685c707ea 0x1d42026c3d904fa))))) (q (q (q (q (w 0xafc0878bfd017a 0x307c140803b00fe 0x309c0fc82d900f2 0xc41f38003016e) (w 0x200205ec02307fa 0x2b4099841d0b7a 0x3945fe874281e3 0xff403c80f1083a)) (q (w 0x2dc61380ad0266 0x1d2a072c0230006 0x2ff433180b90a9a 0xe3c4ae88650bfa) (w 0x7841dd849b086e 0x269c36380250daa 0x1d5c04f81370166 0x4241ff853708d6))) (q (q (w 0xa2414580e50192 0xec234807f1122 0xb6403c80ef183e 0x10741f3805d03f2) (w 0x309c00881330256 0xff40568003016e 0x107440080f10046 0x1cec5e28350804b)) (q (w 0x4405e881317fa 0x940148023015a 0x16f4499835080ff 0x9401480ad00fe) (w 0x300c39488ac80ff 0x1fec0bd804d105a 0x2b4012802900fe 0x2304012c0230022)))) (q (q (q (w 0x13401285b2809b 0x2dc61383fd00f2 0x83203fc0030046 0x201c1a88807178a) (w 0x66c026801100fe 0x106c2294011804a 0x2dc012847a809b 0x4601183fd0022)) (q (w 0xc46082f50ff1 0x9612485050046 0x1d3403fcbfd1181 0xc1248025114e) (w 0x2162012c0110046 0x141427d88650186 0xff401280310a02 0x2b654780110046))) (q (q (w 0x141405682c910b1 0x8c1fe80250062 0x4400187dd0022 0x9600880031aae) (w 0xfc16c84d71215 0x8c05b8c271336 0x1f7401280110006 0xc6ab80110006)) (q (w 0xc0088d610022 0xde2008c023016e 0xee41568a370ca6 0x126c13d8b371ad6) (w 0x1c421b859b0856 0x175c1fa8b4f13e2 0x56c00c805b0b8e 0x18a41f180af01ba)))))) (q (q (q (q (q (w 0x309c175846b0ce6 0xf6424c8003016e 0x3b404286b301ae 0x1d9a012c0231182) (w 0x4406b802507be 0x1dc01140258932 0x148c13a4025804a 0x224c5a787f703e2)) (q (w 0x56c07485c7111e 0xf6407683e3010a 0x1acc011800300ba 0x16e0748894807f) (w 0x1aa417b870f1115 0x223c4498d650d2e 0x85c07f805b01d2 0x253423f807b0512))) (q (q (w 0xec096809f007e 0xbac1ff89970466 0x7e40d5830b00ba 0x9342f683fd0062) (w 0x267c00180b7184e 0xfe478802301ba 0x1b8c1f380dd07ed 0x171416282a70526)) (q (w 0x11c429684db013e 0x265c119803b08f2 0x17417588c71226 0x17b40fc81ab07fa) (w 0x2dc613862b049a 0xfc47880030046 0xee01183fd0062 0xc401d850505e5)))) (q (q (q (w 0x940e0802307fa 0x44185802307fa 0xee24c8397004b 0xec40380e90021) (w 0x44c4154011804a 0x78c2628054804b 0x23c184835301d6 0x173c104832b07e2)) (q (w 0x33c5c180af00d2 0x2f9c05f8147141e 0x4c43f08b9d07c6 0x126446083d914e2) (w 0x189c13380b70006 0x40a01dc0230022 0xfe0b5806913fe 0x7240a384e71126))) (q (q (w 0x1c8c04580811532 0x2bc12b898705be 0x2fc4aa80df01b6 0x189c1338003016e) (w 0x32401d80230022 0x51c01f84e680ab 0x189c13380b7000e 0x1d2201fc0230022)) (q (w 0xfda02dc821151e 0xc541448819115a 0x8c12b82df151e 0xce4104838480d3) (w 0x440118147007e 0xfc5388286807f 0xec19680230006 0xc441a5403f8022))))) (q (q (q (q (w 0x8c00886270006 0x324034803e80e3 0xec02a805b00e2 0x1c2c0ee8750807f) (w 0x9412b8a8f130e 0x4413380e7007e 0x16c01183fd0062 0x2562012c03b00aa)) (q (w 0x2ba01fc0250076 0x189c13385ed13ba 0x15612b80230022 0x1d8c1a583e10959) (w 0x1d243b6829900aa 0x189c13380031042 0x9401d80230022 0xa6402a403f807e))) (q (q (w 0xfc038890118a2 0x10ba012c0250076 0x8c1fe803b01be 0x82c1a58054807f) (w 0xa641c882990022 0x10a412b803f08ae 0x189c13383fd004a 0x1502012c0230022)) (q (w 0xff401d80310a0a 0xc201fc0250046 0x8c1fe803b06ee 0x3640a94031804a) (w 0xc46ab87f9151e 0x8c008822d0006 0x940b8803f004a 0x960118011045a)))) (q (q (q (w 0xc46080ed14e1 0xa401280110046 0xc07480248007 0x2d0c14c8d308007) (w 0x96402e85ed0256 0x273445340118006 0xc58985bd00f2 0x2dc55b8a2d07fa)) (q (w 0x62011c1331182 0x6c21883f514a2 0x33940d684951706 0x1743c6807919ce) (w 0x4ac04283d9016e 0x28b41fe80030bda 0x25cc311874f17ce 0x4cc05b8ab707b2))) (q (q (w 0x1cba011c8c10046 0x2a6c378836f01aa 0x10a420283d909ca 0x2dc1fe8023080e) (w 0x8e014800304b2 0x96047819f0421 0x214c03980110641 0xcac24a8b83004a)) (q (w 0x1c1ec80b707fa 0x33c2af4011806e 0x56c5ce87e11136 0xf645f38a0b002e) (w 0x33c41f840258c4e 0x97440c86010332 0x1cc5ef82150986 0x60400880d1004a))))))))) (q (q (q (q (q (q (q (q (w 0x9642f6815b196a 0xf645f38b9d0006 0x463f084670c4e 0xa2454386f10e19) (w 0xc12c80db018e 0x20645438104804b 0xfd401785fd004a 0x2e0c21888530182)) (q (w 0xc12c832b092a 0x277c04b86d0804b 0x1e6c3964031845a 0x1bc406480d519ce) (w 0x2fa42fe80311032 0x2140128a0b002e 0x96405b8011162e 0xf645f387e10006))) (q (q (w 0x230409980230c4e 0x1dc44b40118052 0xf5a008c011016e 0x1742f68085006e) (w 0x8b40b2800304b2 0x8e14c807307fa 0x8fc31c814d0611 0x9610c86630482)) (q (w 0xc63b3841b0ed1 0x1d7a01bc0df0021 0xee0e185bd1266 0xfe54789330ea5) (w 0xe6402ac1570735 0x28943b4843713da 0xfc398877918d2 0x126440c803b0c4e)))) (q (q (q (w 0xc12c80370022 0xb7c5f68cfa8077 0xfe0018259151e 0x182439880790ebd) (w 0x300c1fb403f807e 0xe6c19e80f880b7 0x304404e80131942 0x4e3138157000e)) (q (w 0x2244009808507ed 0x4e54782df00b6 0xec00982891511 0xff40088037007e) (w 0xee40b80028027 0x44009873115a2 0x6c41384013806e 0x96463488790736))) (q (q (w 0xff422b80b70006 0x2a6c40a862702ae 0xff41b784570532 0x300c23d403f816e) (w 0x11ea02dc0b707fa 0xfc20f805b0046 0x115c14c8a9b102a 0x2dc1fe801306de)) (q (w 0x4406c80370022 0x4424c89548027 0xa4405840238026 0x56404f84d30c66) (w 0x7e417582350466 0xc12c860900ba 0x20741cd82bc806f 0xc12c81d718d2))))) (q (q (q (q (w 0x55c00980230e7a 0x100201fc0110c4e 0x1fec01f882d029e 0x2dc4178761006e) (w 0x1cf41fe8011104e 0x209202dc0130046 0x2c5c19d8823106e 0xc04e8ca10736)) (q (w 0x20b4008862702ae 0x1d8401b87fb007e 0x2dc41780230e7a 0x8e02d8013104e) (w 0x16c01180850335 0x4600880d90026 0xc1ec89731465 0x1d0c03f88648027))) (q (q (w 0x200412487950047 0x146c1fe885908a6 0x1e54432403f8006 0x20fc22988010246) (w 0xff401f8a831466 0xfe00880030a36 0x8a02dc8c110b1 0xff42298a8f1266)) (q (w 0x216454782788047 0x146c22987670046 0x8e008800307fa 0x12342e689351565) (w 0x230442c84851212 0x8c505801703f6 0x2a0c519883f0706 0x189c00180110a36)))) (q (q (q (w 0x4428d881b007e 0x19b43b640118006 0xc217888d100e 0xfe01b874c8047) (w 0x322c27f82eb0edd 0xa034c00304b2 0x28da038c5670e72 0x642e885d7055e)) (q (w 0x32c049808502b6 0x278c07480b700d2 0x4434b873307b2 0x1dc4451803e80d3) (w 0x23041ec89e300d2 0xff400780e90046 0x1a600180b70022 0x1a4039c0d70021))) (q (q (w 0xb9c08087f680d3 0x1cc1b78235000a 0x23046458bfd08ae 0x22cc0e088a9083e) (w 0xc2c1fe805d00d2 0x96405b8ab70022 0x8a034c1f90006 0x441fe89bb01d2)) (q (w 0xdba03bc07300d2 0x22cc454800500e6 0xff4034825300ee 0x160018259016e) (w 0xc645807113a5 0x1a401f877080d3 0x8c460813f17fa 0x441fe800f01d2)))))) (q (q (q (q (q (w 0x1cc0028003016e 0xdc4668cca801f 0x4403487711146 0x16039800f000a) (w 0xc2c1fe841d0381 0x1405b88670022 0xc2c23183de800b 0x14007c8010022)) (q (w 0x1de401b8752800b 0x3742b483f50bfa 0x2f9c3a784671706 0x188c05b8ab70022) (w 0x141ec8973010a 0xbfa01bc4990047 0x2f9c00b8be90bfa 0x21431180371416))) (q (q (w 0x287c00283d912e6 0x26ec50f4037816e 0x4406b80b7006e 0x7040748022806f) (w 0xdc1fe80110616 0x119c46388f08047 0xdc00280110e9e 0x3a400840058046)) (q (w 0xdc1fe8005085e 0x2bea002c01101ae 0x14460402386c2 0x140228010800b) (w 0x1dd40574005801e 0xcac5c1808510a6 0xf643f0804b17ce 0x1264460862704ca)))) (q (q (q (w 0xa40028011016e 0x4406b801101d2 0x1ad40358d6a800b 0x4c04986010032) (w 0x20fc1c184af09ee 0xc0028a331506 0x44074805a801f 0xc002851b001e)) (q (w 0x1dac0508778800b 0x141e8400f800a 0x4e0028af28023 0xfbc00980df1105) (w 0xb5c3c28c33110e 0x7e4002800304b2 0x3c009814a806f 0xf0c1f38011006e))) (q (q (w 0x14572400f800a 0x440508b188023 0x46007830b000a 0x444a884430cd1) (w 0x3e002800f0616 0x4600285bd103d 0x4409482d70155 0xc2f68005103e)) (q (w 0x92c03a8c508023 0x175416a82cf1326 0x17b409487850536 0xde0fc800304b2) (w 0x92a01fcced0051 0xfc4dc815900ea 0x17446c87cd05ce 0x4401b81f9014e))))) (q (q (q (q (w 0x9640fa80130052 0x14565800f0006 0x7d4008803711fa 0x4c014800f1596) (w 0x105c402400f800a 0x3e0078801000a 0x3e00780130089 0x31ba008c1631109)) (q (w 0x112a007c005001e 0x2bcc0144037882e 0x37c022c005007f 0x1403280448097) (w 0x16c01d87be80b7 0x2c6400280130052 0x1d0c20b803b800a 0x1fac01d404b8096))) (q (q (w 0x2b6c590844080b7 0x1b4c51285f7088a 0xc12c803b0c1a 0x61c42e4065854e) (w 0x326433f815f0aca 0x15242df86290426 0xb6c0e886a70df2 0x311c42182d1059a)) (q (w 0x81c34780d90ece 0x19443386210142 0x1140d880e91036 0xec025805b054e) (w 0x3c00182590bda 0x16c1538acf10c6 0xfec00182590096 0x3e01d8417008a)))) (q (q (q (w 0xea022c0050895 0xec20b800f087a 0x3c28d8044801f 0x206a01dc3e70006) (w 0xec43280e91266 0x28cc541818d10ce 0x146c00280130052 0xa41648003001e)) (q (w 0xc007851b0026 0x31bc001800f107e 0x291c5f94003800a 0xc08c852304d6) (w 0x3e2338306800b 0x2bec3b3846b193d 0xb6409a884d06aa 0x2b040b3880110ba))) (q (q (w 0x128405b8ab703e6 0x1074009c00301f6 0xee05b8a1f1466 0x2540bb80050266) (w 0x7cc560844d01f6 0x2bfc5f340058006 0xf6404a811904d6 0x61444640458006)) (q (w 0x144108807112e 0x2dc226893702ee 0x2b040b380450942 0x1600180fb03e6) (w 0x25cc1b08a030031 0xec0bd404b8c46 0xf9201dc00301f6 0x225c449888d0ace))))))) (q (q (q (q (q (q (w 0x1401d8821100e 0x11449b80fb0942 0x7cc56081670096 0xc05b83d905ba) (w 0x14313817e800b 0x160018095016e 0x8ac13088f307bd 0x7cc05083e70896)) (q (w 0xa02002c003000a 0xacc19f403b97ae 0xc17e40458006 0x6402b80ae80b7) (w 0x1edc4ec89cb069e 0x464301809504d6 0x11ac67340658006 0x179c4c88a290cde))) (q (q (w 0x19416c80050c56 0x262453e40698266 0x28942338307111a 0xc16c86411452) (w 0x1ac0258d6a80e3 0x29241ec89730032 0x1c4035c00305ba 0xc0028ac1086e)) (q (w 0x1ce02887be80e3 0x64c03ac0df1439 0x220443d885700e6 0x8b43fe800500e2) (w 0x23f2038c06900ca 0xda4180882505da 0x207c410851b00d6 0x19403480711036)))) (q (q (q (w 0x126456c40698006 0x7dc07f836480d7 0x1aac097898102c2 0x644144828f035e) (w 0x244c296840307da 0xb64315822d0ffa 0xb22038c0030bce 0x164c038851b13e6)) (q (w 0x24ac1b48017073a 0x1ce0018005012a 0x1cc54189ab00e1 0x24ac1b48017073a) (w 0x140358029012a 0x1a4182800305b2 0x1a600180fb00ca 0x8b407d84a100c9))) (q (q (w 0x2b42034c0690006 0x10a467d82a11536 0x2aa035c00301f6 0x19c217806b0be6) (w 0xc00280fb0852 0x1a4032841500e7 0x1d9c2f9871c80ef 0x3ec40d80d901ce)) (q (w 0x1dc01484170006 0x196032806900e6 0x2d0c5908363121d 0x189c0e340698c56) (w 0x25407d826110ae 0x1ce00186031002 0x101c4778a79144d 0x1de0018641009e))))) (q (q (q (q (w 0x262403b862700a9 0x1cc1ef800507b2 0xc48640558006 0x5fa02ac05500e7) (w 0x1e60018627012a 0x1dfa02ac06500a9 0x219a032c05500ca 0xa2421b8679144a)) (q (w 0xdfc13085ad023a 0xc10180050866 0x1602a8065082e 0x5b427983370f05) (w 0x156001814704be 0x14a032c00304d5 0x622029c01900b2 0x1c6c0a18323076a))) (q (q (w 0xc02b817509e6 0x13cc0a2832280f7 0x640298059020e 0x16600189d900f6) (w 0x3e16c800f1451 0x1ee16c85071961 0x8c203fc0051181 0x2062df81870cd6)) (q (w 0x291402b835f0645 0x148c4b48bf300a6 0xc08c860313b2 0x180c0bc8220810b) (w 0x21a2045c003000a 0x7cc2838403001e 0x207422d82c30086 0x23e001800501f6)))) (q (q (q (w 0x15c10d87c302e9 0x2144ec805303e6 0x180c08c852304d6 0x116c16c825109aa) (w 0x21ac04780fb103a 0x24e001800500fe 0x25e16c8251188d 0x7cc42a807b0eb5)) (q (w 0x23c3a28093012e 0x1fc435845b04a2 0x186400280fb103a 0x3dc30d408f8006) (w 0x1140c4857d05f6 0x1b400281f30d2a 0x1fc2a540938006 0x86c1f64097800a))) (q (q (w 0xb644378093012e 0x207422d8251011e 0x21c443a886b01f6 0xc03f87fd000a) (w 0xc1358084811f 0x25e0018222810b 0x89204ec003044d 0xc114409f8006)) (q (w 0x2ae0018220814f 0x20a04cc0030131 0xc04440838006 0x24600180908113) (w 0x43204dc0030135 0xc2ff40ad8006 0x2c60018604815f 0x80a059c0030c05)))))) (q (q (q (q (q (w 0xc10240b98006 0x2fe00182b2817b 0x482060c0030239 0xc48c40c38006) (w 0x32e001891c818f 0x26fa067c00311d1 0xc18f40d18006 0x36e0018a4881af)) (q (w 0xc8a023c003008d 0xc19340dd8006 0x3b60018a8a81cb 0x260a077c0030651) (w 0xc55440f18006 0x3e60018ac081ef 0x3ea080c00314bd 0xc45840fb8006))) (q (q (w 0x41600186ac8207 0x248a084c00315b9 0xc197410b8006 0x43e0018988821b) (w 0x1622089c0030dad 0xc0e341158006 0xce0018032823b 0x1382004c0030011)) (q (w 0xc0f9411f8006 0x48e001834c8243 0x1122094c0030865 0xc198412b8006) (w 0x1b6001806c8263 0xda2099c003126d 0xc07941378006 0x4fe001826081e7)))) (q (q (q (w 0x252046c0030119 0xc07e40958006 0x50e001837a81fb 0x4620a2c003098d) (w 0xc15b41198006 0x45e00181168297 0x4420a6c0030b59 0xc56241118006)) (q (w 0x54600189d8829f 0x192a021c0030085 0xc05a41538006 0x566001837e816b) (w 0x7ba083c003020d 0xc1c3415d8006 0x5a600182c082bf 0x93a05dc0030175))) (q (q (w 0xc1c9416d8006 0x5ce00183ac82e3 0x3d2052c0030149 0xc02740f58006) (w 0x5de00183b0809f 0xae2006c0030019 0xc1d541798006 0xe00186a482f7)) (q (w 0x23c09080850029 0x28dc1aa87ce82fb 0x58c250818482ff 0x3ec03f808f0826) (w 0x32bc176418182fa 0x141c06c876105d6 0x58c25081811042 0x104c30c807f01f6))))) (q (q (q (q (w 0x6060be8135011e 0x3a402081851055 0x5f40c08893110a 0x5f6047841300fe) (w 0x2a6c4a2828902fd 0x114c06c836f05ae 0x58c0528897105e 0x21403f8d590826)) (q (w 0x5f407d808f0242 0x23c209817d07b6 0x346c2ef840c82fb 0x15c02480050212) (w 0x194059815100a6 0x104c02d40498232 0x2f404e804902ff 0x14c02b8175070a))) (q (q (w 0x1354059806502a2 0x12604785230232 0x132029c07f0051 0x5d602083fd030a) (w 0x606283875905d9 0x3ec0ba842911fa 0xfaa0bac3fd0082 0x19f4351838b003a)) (q (w 0xf405484390d96 0x6441ea85c303fe 0x15c426c8981045e 0xb641f2884d0ae6) (w 0x104c141858b0c56 0x1864005850706b2 0x3ec02081350be2 0x14c0ba80050ffa)))) (q (q (q (w 0x76047817d0092 0x7600e8015011d 0x17cc01ec0e70e4d 0x12604980d90ee2) (w 0x1b408f857d0311 0x124412406d800a 0x1a5437d804500da 0x104c2a6808501d2)) (q (w 0x7242c340498242 0x111c3a688a90746 0x10c084808b02ee 0x1408c852300ca) (w 0xd72021c0fb0c82 0x28a4489828f053e 0x37c53e406d87da 0x94432088a307da))) (q (q (w 0x69c0aa408585b2 0x14b42768c7f00da 0x24e3fe89130aca 0x282c24680c30fb5) (w 0x188c1c1851d090a 0x147431180928153 0x1ff416c8085095e 0x1400582510086)) (q (w 0x23c00e80530092 0x311c2f98cfa810b 0x102c054836f05ae 0x1241288043010a) (w 0x104c002800b003a 0xa92021c053011e 0x244c2b2811f0a9e 0x188c054876105d6)))))))) (q (q (q (q (q (q (w 0x10c21488250706 0x3ec00e8049000a 0x10e029808f0826 0xa240b080ff014d) (w 0x1b41f681cb025e 0x2874046806d85b2 0x146c04983ed0bae 0x12bc28e82d910ae)) (q (w 0xa0c2c588810082 0x104c021805b10fe 0x1ff400280b30016 0x23c00e80530092) (w 0x1954045404381f6 0x19414b851f00b2 0x2f92024c0b30232 0x11f449280170c52))) (q (q (w 0x16615480b308ce 0x6c02dc0a303bd 0x72c3658059091a 0x261c144829d051a) (w 0x21616c8251117a 0x12140ab80330919 0x12bc45580850eee 0x20ac06f87510c46)) (q (w 0x1ff402487ab01f6 0x14c209888507b6 0x23c002800b156e 0xce021801d114a) (w 0x216002806502e5 0x2145418b3100d9 0x243c233848d0122 0x221431180330242)))) (q (q (q (w 0x20ac20983db04a2 0x10c45588a501f6 0x1ff4059808f003a 0x19cc5998aec803b) (w 0x1d82019c1350102 0x14174404381d2 0x21ba00ec01d00db 0x1400e85930076)) (q (w 0x144a580490077 0x206a040c12100a6 0x14c074841b0502 0x20400e859317ae) (w 0x48402480810dde 0x2062b383d28093 0x1d34144808d0155 0xec468813b0f1e))) (q (q (w 0x1943158119003a 0x20941b680808077 0x14c30a80fb0076 0x12400e859317ae) (w 0x164c0248641010a 0x384029403b803a 0xec00e81d905b2 0x1420d894c803b)) (q (w 0x7603f801d065a 0x1401dc0fb1039 0x1fe0028c6e8093 0x104c229801d803a) (w 0x206002801d08b6 0x116a042c2891535 0x7404080050836 0xd9c30b401d80da))))) (q (q (q (q (w 0x152036c5670d82 0x1443a80f30a46 0x99c05a81530232 0x54400c4055803a) (w 0x99c08c80b30202 0x740b88081803a 0x154047c17f0117 0x15c0de816a80ab)) (q (w 0x50413381190102 0x740a980dd003a 0x140451a826e80af 0x21a441a887108b6) (w 0x74004886f0116 0x1402a805710ee 0x50407e4055811e 0x54c002881d01ae))) (q (q (w 0x1560478055003a 0x95401284610c99 0xd2406e80d10182 0x40c0af814f0032) (w 0x2e40598101027e 0x1400e86270616 0x1f3c0774025814a 0x4fc0af814f0692)) (q (w 0x189c05c80b30202 0x11634a8045003a 0x12cc472830b004a 0x96002887710ea) (w 0x23e42d3818f0711 0x12cc5678b4305a6 0x24613850303b2 0x96c002800b003a)))) (q (q (q (w 0x9422d856700aa 0x74004800510de 0xc2688cc8800b 0x189c05c80b3027e) (w 0x7402a800504b6 0x18a4294400580c6 0xc2c02281208017 0x10246088058804b)) (q (w 0xd24166801901ba 0x4fc001815f029e 0xc2c05c80b30202 0x9445b801d0c4e) (w 0x11420f4025800a 0x141fe830b07b6 0xb340014005804a 0x74313825b0632))) (q (q (w 0x16002805503b2 0x40409f83490811 0x9600e86270172 0xc0af82cd147e) (w 0x7431380b3027e 0x115a02cc30b00af 0xb3404683150542 0x2cc09f8003023a)) (q (w 0x16412d86270616 0x1402a801d07fa 0x126024800580fe 0x20ac02280571059) (w 0x116029800501f6 0x20941668a630049 0x3ec09f800302be 0x189c00280090166)))))) (q (q (q (w 0x8b40398045003a 0x104c0244009803a 0x1407d8428803b 0x1600e8009003a) (w 0x3ac05383c90285 0x1c293815b0bae 0x59c5a780db006a 0x2c404a83d901f2)) (q (w 0xee45c04007800a 0x72409c8a2c8013 0x966a880ee803b 0x16a40d285830311) (w 0x740a180250ca6 0x50c05385dd017a 0x10dc3338a970012 0x2600284d50a4e))) (q (q (w 0xbc004807b0ebd 0x1940b38b4f006a 0x2c404a80f901b6 0x14123861107b2) (w 0x160c1e482ca8013 0x2fc32b865901d6 0x2c45a7810701ba 0x3e40b3809507b2)) (w 0x3c007000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16510337207),(2,229),(3,42041723996932570383387739237509218460),(4,344405802678608228776985526712403061645377),(5,633901169101689126130149220414),(6,9482765999846794633400),(7,64984448840287622999236649),(8,963838497495187542),(9,313095504890254000140464641095248252510249),(10,16107044949),(11,14631420108),(12,9798992004),(15,11953868503918762827785),(17,127008023109791),(19,51839671380778084125626657888182935539409382682179750446298898463),(20,1835104),(21,139649050722388),(22,58034269084655371267080247),(24,14228373534),(25,4361032537222236693042225882783785),(27,139102582923348),(28,5963285945831437142467741565132836),(29,14227767360),(30,126458937524240),(31,1835222),(32,15099961385),(33,123705661849630),(35,1098979476094951572),(37,1040449725517127812),(38,8456421461),(39,12214337590),(40,3800358077694784905233),(45,540388006933486952301643429975661566222340),(46,67),(47,5476443726140886604736308961148934),(48,1085494518890553551),(49,1835093),(50,1515560),(51,8456511574),(52,2576175538527269866675445130690601),(53,8301602355447595458576),(54,1416257952161376885844857014529248214628270120),(55,16107044951),(56,2375230831908758571759924336275527865758834729),(58,8301998709051061092413),(59,64383048346730864042491958),(60,139652406878391),(61,532352604641381790577880129577),(62,1148519072331563048),(65,1220755),(66,103908211351583),(67,17046683712),(68,14295408787),(74,1745045),(75,1098981675520901284),(76,14295474325),(77,14295408773),(78,1098979476094877844),(79,1098981675520901268),(80,16980287575),(83,1098981675118133396),(85,103366442385556),(86,1315075283132653572),(87,2072821),(88,2007253),(91,2089175),(92,1499315),(93,527425932130305306369735999604),(94,1532083),(95,16980091067),(99,9999908892),(101,100065558036534),(102,4280113054993441464356),(103,12415664168),(104,1098981675520942244),(109,14430150852),(110,16980091054),(113,123705594740766),(114,9445881522745175900343),(118,16442687572),(120,1098981675520901253),(122,15301640256),(123,14429667475),(124,14765711573),(125,193),(130,9372054009105553481876),(131,103366442131496),(133,139647976980564),(134,1153060609002799278),(135,123709488275613),(136,11611185192),(137,15503704247),(138,117110606332051),(139,11074052136),(141,125359425880094),(142,9076897068139643592852),(144,2064508),(145,135253286379669),(146,12885827648),(147,1026915284114505769),(148,14295687332),(149,7933059321782179364998),(152,14161469588),(153,139103322169557),(155,15101288661),(158,262474118076930293647676858374),(159,1515703),(160,100617059360808),(162,122060220588180),(163,100616522227752),(164,127005875298344),(165,134153036562579),(166,14765695159),(167,16510279855),(172,14295728311),(174,604170052139707914804647100457),(177,1085485166262747222),(178,7181353014),(179,139103053717710),(180,139100503253032),(182,77078319195390784067305513),(183,4612194960923167137833),(184,118209782013992),(188,14430150861),(189,127008022913064),(192,532352604899636202661944303647),(193,1040453574143418566),(196,12483674284),(205,14228652096),(220,15034122324),(237,9297861614278264938527),(242,132503030849576),(244,132503634845841),(254,127008023134415),(262,123707272380444),(271,117653516066873),(284,138552828133500),(285,104465954168998),(289,572025880072405054),(307,12416639016),(311,21104030021522241120941442157502808129),(313,314474553079809162984198832194),(315,14228111447),(320,64984448786244979776823351),(330,38388006967747942472499229),(337,15436873830),(340,139103322218702),(341,9445818456959310553295),(356,15100084254),(357,633898146676459637213073375418),(372,14228570166),(376,9335137992517187502295),(380,105015642783903),(385,21104030014093996422269803700605632556),(398,121510330744989),(402,60480052568102),(416,9445881516150320717996),(417,170159960956102633712153737105174216163372),(418,3837377684775725506565),(419,11953868503918762827780),(424,123707272380446),(425,125358017388676),(439,86869875015710),(440,123315119551120690450546719),(448,69827377856572),(453,563017031415865413),(464,38387896309805347112812623),(473,563017030543646797),(478,126458199507046),(479,1139543211977056444),(481,117659959001142),(487,172884213936292865079371155386436889837596),(493,131949851967574),(495,1835081),(502,21104030011616605038728964089338888248),(505,139645158162518),(507,14228357148),(509,15100084288),(515,100064014549046),(516,14899929286),(519,572025877857574941),(528,563013731471810620),(529,172884213733461341402471083840784918888477),(532,105561572687936),(535,123153758814294),(540,2535563671855448907461402672087084),(541,995365345026801724),(543,14363033672),(549,139102582898760),(551,14429438024),(553,8456421448),(555,85770363387932),(557,14228111444),(561,123707272462390),(566,2576128491667288936085707345477676),(582,127008492937348),(587,851250152923922463),(592,105565330546729),(604,64380760693736904388812860),(608,4685941425715099918383),(616,73751264200020963558432829),(638,463926292795432998),(650,1139532216055480416),(661,508942495712010257),(663,121508719485053),(667,292764765796040735),(668,4686036006804967432240),(675,563017030409134125),(689,1135037413527748797),(709,117661972824128),(710,1153060607929049303),(730,15089999660526313381934),(759,4612194982366664163396),(761,292764215100563473),(762,4612194982366663966756),(779,4685981958661636341798),(790,139103523487844),(791,563013731270271035),(802,1139532216122646624),(823,35738288988177),(827,4685864843627693793311),(830,2576175535806227546357594954498079),(847,95042914215101600206511034206175997971371392219029534),(851,1751958533056086060),(855,3318031),(862,1112489724348448852),(865,3252519),(869,1783483730447679532),(871,1819512527466643500),(880,9372081014205542219836),(904,139102583783488),(935,127008492937429),(939,572017632325591071),(941,1139534415144755255),(958,4685981958111746252841),(959,12214526006),(965,126458200227942),(974,1139534415144861751),(979,571987942693019695),(991,123709420126224),(999,16846086342),(1014,21104029996757999467943174895263260718),(1016,15033958464),(1018,140200551833772),(1022,1491011),(1096,138003138732094),(1102,16107995241),(1110,9335137992516717682876),(1118,292766964886462495),(1120,1736801),(1121,123159665098806),(1128,4686036006804967137335),(1131,117661972430864),(1135,4686036008453496381469),(1136,572025879938170940),(1141,73752887671172173785399444),(1145,1139534415145648214),(1159,572025878461554743),(1161,69827377872958),(1170,69827176415294),(1171,1130473333377974334),(1187,62129588150313),(1195,9335178535359395651772),(1199,123709488152735),(1206,1148557008301629628),(1209,127008023134343),(1211,123709488226502),(1216,4685765759488022167590),(1219,571992890562445343),(1224,4612235521360111607837),(1226,73752887671172174389158036),(1232,69827377856604),(1234,8855464076159572877366),(1237,508942496181977129),(1240,10603995166),(1248,17046683735),(1249,4538421519069932724292),(1251,69519064370994348762603575),(1265,139102516822173),(1266,172884213976857684286674505240431135539230),(1273,572025877991792671),(1278,4949479940506231163900095528321172),(1280,9445881510652964102334),(1281,135254360244371),(1284,139098824826910),(1293,572025877991710751),(1299,121504558719036),(1300,69827377741886),(1302,12214607926),(1308,8855473099851636269140),(1313,117661972742198),(1317,463926291654434857),(1323,572024228724351007),(1324,9371810785588952809630),(1340,9297978754048064987190),(1342,9298194926832661831741),(1344,1134992872836702269),(1346,524934333912740868483287810103),(1347,571992890830946335),(1350,1736791),(1355,1144014365272825887),(1356,508942496181977105),(1357,35738154885151),(1360,125354929627166),(1362,125356540239926),(1363,1080989269122424916),(1365,16913301621),(1368,819741998432395327),(1374,4611978783193183805469),(1377,1013427027972497541),(1383,508942496047759401),(1388,1835095),(1391,1004372544080232510),(1393,35667149065325183895003177),(1401,1753185),(1402,1135032458007085123),(1404,572025879736918076),(1410,522476387627212836),(1420,14362001472),(1422,103908211408952),(1425,108312969494662),(1429,4612235521359776063533),(1430,572025878662856735),(1435,623995532539951397781544075412),(1441,571992890562437161),(1447,9003038045797384093828),(1452,73752887693691822062289044),(1456,8228216242957416915008),(1465,76473782561672966145056988),(1476,628947897160025248592247275678),(1485,572025878461734974),(1498,62129655554115),(1500,562985691240456221),(1523,135254360342735),(1526,292768064397975569),(1534,139102651064477),(1537,1139534415213011092),(1538,572025879736934462),(1544,123709488226439),(1550,1035953271506542656),(1571,562985691710423069),(1576,6442696732),(1587,1157557610485874752),(1591,1753300),(1615,38387748627738325342937126),(1651,2013495312),(1658,9445872510601273245819),(1660,123705527336976),(1662,125357211328576),(1663,8744499848655498158178),(1667,38387896309805347112812591),(1673,77380144848943670346776751),(1716,1080989267780247616),(1721,15100207168),(1728,712768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743821 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4b41ef8c9f1001 0x119c2bd824709ea 0x59c1b081830c46 0x125c053401d81f2) (w 0x91c058801d0bc2 0x280c4b98b23012a 0xd841ec862301b6 0x199c54b80f902ce)) (q (w 0x199c54b8b2c803b 0x94007875e804b 0x30741758032804b 0x14304804f0ec2) (w 0x202a012c025005f 0x7f4012c025138e 0xf6422f831d0242 0x11607c8065048e))) (q (q (w 0x91c26a8009005d 0x182400e400980ca 0x243f882a31362 0x2a1c20e8a808013) (w 0xb6016804e803b 0x2cdc01284270e9d 0x19402280090242 0xf64058809501f2)) (q (w 0x3140834009848e 0x2541ec80b1169e 0x92017c00501f2 0x17a446f40258942) (w 0x10dc00e876f0e62 0x238200ec00501f2 0x141288aab14f2 0x7607c8437003a)))) (q (q (q (w 0x944b980c50255 0x3e404a83d9005e 0xbc00e802c805f 0x7a4075401d8242) (w 0x2fc32c83a90b56 0xd84006812b0306 0x1c31189730af6 0x3e400e89e302ce)) (q (w 0x1e00483d9012a 0x2bcc00383df10c5 0x22341b08182800f 0x15143a4867d063a) (w 0x2ee43178b2b08ce 0x17a431582431342 0x222c07c843705b2 0x6c0254009800a))) (q (q (w 0x223c03d805b111a 0x2d3a006c25105b2 0x1b2c0068065020e 0xa2414e828d0f4e) (w 0x14543a488bd0a6e 0x3e4004812117fa 0x223c12883d9012a 0x201c43d88210eda)) (q (w 0x18243fe80b1000e 0x2652003c1b9000a 0x2c442e87430046 0x26002809507b2) (w 0x2644032866f19cd 0x3240908aab0c56 0x29a006c00505b2 0x2f9c01a85d7163a))))) (q (q (q (q (w 0x36c0bc816706a6 0xf64058809501f2 0x76002825105b2 0x23ac06d400d801a) (w 0x141ec80b1012a 0x2304516800d005b 0x292c412400d95e6 0x1024032874f06aa)) (q (w 0x207c0bc802d16c2 0x34411804f103a 0x1e0148007000a 0x62006c66700f1) (w 0xbe058811501e2 0x27201ac00d1181 0x116058809b022e 0xba003c035000d))) (q (q (w 0x8ec0a0814701ba 0x99c05c816905f2 0x1e0038af2805f 0x11400c80890239) (w 0x2c405c826702e2 0x1c01440358c4e 0x126032802c800f 0x4e28c80250025)) (q (w 0xf643118b890e9d 0x124333801301f2 0x23440044013800e 0x484555862b1322) (w 0x4c4008005003a 0x2bcc460841d000e 0x16544e140098052 0x1d5c17586730936)))) (q (q (q (w 0x14411876108d6 0x1943be88248027 0x59c009802d0046 0x10dc41185ef0242) (w 0x1406d833b01f2 0x35a441087fb0c12 0x1441185e90b26 0x1c004881d103e)) (q (w 0x5ea006c00d0013 0x185c18c886f03b2 0xc1668593154e 0x2e409f8241025a) (w 0xc92009c0050c4e 0x96c0bd886f1472 0x4fc120812d0026 0x21b431380b90b26))) (q (q (w 0x3440e8013800a 0x1daa006c009000e 0x2be45438121005e 0x87c0ac8289159e) (w 0x21a400ec00510fa 0x1c004800d103e 0x4440c4400780c6 0x20c07b80ab04fe)) (q (w 0x1022004c1070032 0x189c09f811d0246 0x3ec003400d815e 0x53c06e8008800f) (w 0x1a011c1710006 0x11c0934007882a 0x14316889e804b 0x1e0038028805f)))))) (q (q (q (q (q (w 0x12e436841b10b5 0x21f400280070266 0x2c741df4053800a 0x199c03c804a80ab) (w 0x25dc154404b800a 0x53c082810d0246 0x1a540578667027e 0x202202bc627000e)) (q (w 0x14c44f404b8096 0xff40174053800a 0x106c436402f80a6 0x3c032885b005a) (w 0x1407a887d005e 0x25409b89fc801f 0x14e00280b107b2 0x21b420780df0e95))) (q (q (w 0x2264002800700a6 0x21f401780f5001e 0x1443e804b000a 0x3d44f9811a801f) (w 0xbc0078005000e 0x23cc58e88ac801f 0x12e0998884805f 0x16d41e7402f805e)) (q (w 0x1264623847106e2 0x244c2968a29000e 0x264032809e80b3 0x1243a340638162) (w 0xa242e281f700c6 0x108c4f28421084a 0x14b42b883b300b2 0x13ec26089131452)))) (q (q (q (w 0x17400384990956 0xb641f385e90c12 0x14c3a340498c56 0x22041f640638e9a) (w 0x18c1508065005a 0x48402e804901be 0x3c11682d9005e 0x16434f4049800e)) (q (w 0x4d426083b31302 0x244c1d2852d00ba 0x144c2a382d91452 0x1a4007862b0bd2) (w 0x48431580490a8e 0x1c11682d9005e 0x58a017c3e7001e 0x1264090804b0266))) (q (q (w 0x20141ec80768093 0x289a025c805021e 0x2e409f814d09a2 0x2c401780490096) (w 0x62017c00707ce 0x41c0a580171822 0x16341448019877e 0x2bc43a86951536)) (q (w 0x2bc00c404980ca 0x6634a858d00ca 0x3640184059963a 0x16400a4063800e) (w 0x18c00382d90092 0xefa00ac121005e 0xf40308017010a 0xf634a858d17da))))) (q (q (q (q (w 0x5a024c0d90ee1 0xf4024806100aa 0x2b7a01ec6950b1a 0x6c1a2848d0b76) (w 0x1b2a00dc5130c12 0xa7414681cb00b6 0x182416c8a9b130e 0x12406a87768093)) (q (w 0x21d45f6872b0036 0xf445280df0ea2 0x3c16c800700f6 0x199c00a83f30c12) (w 0x44090802f00ba 0x1d7a00ac0070932 0x36402b8019092e 0x189c011401b800e))) (q (q (w 0x6e032801b1022 0xb7c5f680e70e2d 0x15c1a8800700ae 0x3744ab4023800e) (w 0x414091800d0f9e 0x189c09f800d829e 0x1c33380231022 0x1972011c0af0616)) (q (w 0x1c34a80af0016 0x54011801a8017 0x1c24c81210022 0x37c62383f68023) (w 0x51200ac00705b2 0x1cec31384090246 0x311c514846701be 0x364018800705be)))) (q (q (q (w 0x440178015000e 0x344a008c02f18de 0x1a541548659078e 0x18a45b9401581ba) (w 0x119c00b86730aa6 0x79400a82f10556 0x2bc304801901ba 0x8e003801b8b1a)) (q (w 0x154c233892716e5 0x184154801705e2 0x8c2898033104a 0x1634231876105d6) (w 0x319c057805701b2 0x1c07d86090242 0x2d642eb8be68047 0xf6404a81370176))) (q (q (w 0x206c20d881d0162 0x1c07d85e9019e 0xbe00280230c56 0xce41280530335) (w 0xbc01180070302 0x4458c80fb1056 0x2b8c0194023801e 0x8c3b0895f06aa)) (q (w 0x3c304802f0a26 0x3ec41580071632 0x106c1fd40238022 0x8c3fd8079103a) (w 0x2c64003866701f6 0x154c67a40118022 0xaac2338017124a 0xb7c0f2801505e2))))))) (q (q (q (q (q (q (w 0x643af858d01ba 0x10434a80af04a2 0xb2a00ac057000e 0x158c05e84a5075e) (w 0x120408380450812 0x14c5ac8b4f078e 0x5e09b80f902f2 0x32c40180b107b2)) (q (w 0x91c12888010836 0x5400380050082 0x53c52c8008802b 0x260b886270006) (w 0x91c333830b002a 0x6a00ac0070082 0x484633804305d6 0x25400b4019800e))) (q (q (w 0x106c40e80b107b2 0x10412380fb1036 0x10400c80050c82 0x2200bc04f000e) (w 0x5400b800981f6 0x1c02082470cce 0x36400340158022 0x2c6200ac015002f)) (q (w 0x560088015043e 0x2441582511021 0x91c33380fb01b2 0x221400380110082) (w 0x37c0034011802a 0x1cc46238778802b 0x4416c86771412 0x1d7c4f983c28033)))) (q (q (q (w 0x14bc090401b87fa 0x8e050814d02b2 0x1a5432e8cff01a1 0x3b431485bb0512) (w 0x27cc52b8a870472 0x6400d80230ed2 0x17a4003841307fa 0xda00cc011001e)) (q (w 0x5c00c402387fa 0x2ea00ac065002a 0x286c02780b90262 0x25406c862b0ec2) (w 0x3ec388858b0242 0x17a400a83fd000e 0x560328011001e 0x4844f980051541))) (q (q (w 0x104c542802f8142 0x52405c82408067 0xbc3c58a430c4a 0x1c06c83fd0066) (w 0x5427d80fb19fa 0x14008800f00ca 0xff43ad843e802b 0xbe00381210142)) (q (w 0xf3409381a10015 0x72446b80f1012e 0xc5418c8bed0512 0x1405083fd000e) (w 0x44c27e83bc8017 0xb3411d812d087e 0xf0c05c813f0016 0xff409080a1005e))))) (q (q (q (q (w 0x4420980ed001e 0x243c23980708017 0x1dfc008800f0a26 0x2c09f8011012a) (w 0x37c00c400b802a 0x1c00580d9000e 0x31bc00780150a26 0x1cf2005c01107fa)) (q (w 0x3ec413401581f6 0x2c6c080108033 0x14012809c8017 0x44128801a804b) (w 0xbe005800701b2 0x2c404a8131169d 0x91c02080b9008a 0xbc003800b000a))) (q (q (w 0x2c54680108017 0x2e00380111ae6 0xbe0a684d10875 0x2e005806f0021) (w 0x1c54c82810f7d 0x4616f800b09f2 0x33e2019c0e70e49 0x1c00580df0a56)) (q (w 0xca01bc007041a 0x1c16f800b1532 0x255c2464033800a 0x41c07388910e4e) (w 0x2c54c8a870512 0x1c03282df015e 0x1e740198011007b 0x73c0364011800e)))) (q (q (q (w 0x2a1c01e8987053a 0x440b28805154a 0x1416f86090016 0x2c16f80371356) (w 0x4cc01840118242 0x4409080070ed6 0x1d43704011802e 0x29f200bc87d0a7a)) (q (w 0x19406f8107091a 0x119c4d58289000e 0x2c46883151452 0x1c00b82d90c82) (w 0xc2c00580110c82 0x200a00bc0050cce 0x15b4147829f0872 0x9cc1c0804b0ade))) (q (q (w 0x5944d28aa51342 0x1740058593000e 0x4600b80050022 0x1c33386270019) (w 0x31ba006c13f015e 0xc2c006800b003a 0xd0c3a5400d8022 0xa3c14f856f0ada)) (q (w 0x227418a89130542 0xc06f82cd0026 0x1c333862700f2 0xe002800b0b26) (w 0x9cc147829f0605 0x142c43486e11342 0x199c43e801d0a7a 0x8b40b2805d0016)))))) (q (q (q (q (q (w 0x1400681210022 0x59400681210006 0xe02e8011045a 0x4cc001825105d1) (w 0x2be2006c0070242 0x2c404801194f2 0x3412880050c82 0x36003800301be)) (q (w 0x199c00680d90011 0x87c0038041048e 0x301400540038006 0x2418785388013) (w 0x1ae405640098016 0x494005400d8d4e 0xe001801381f6 0xc09084130045))) (q (q (w 0x760a48240802f 0x1704000813d1301 0xe2c06684bb001a 0xa7c296856f08da) (w 0xe044898a29051e 0xc29e850b1342 0x2c46885e70c56 0x26ac00782d9002e)) (q (w 0x6a006c00b05b2 0x26941c08a7901a6 0xc00387fd001a 0x5c320800b0b26) (w 0x31c055400d800a 0x4010805e8037 0x105c1e28347003e 0x1abc5cd830d0b3e)))) (q (q (q (w 0x1b3c3f686d90dd2 0x17d458280cd0b6a 0x179c00384130932 0x341c4f9829f051e) (w 0x184c00b853d0c56 0x6005850b0006 0xa8400080ff0035 0x2ed41c083a10512)) (q (w 0x3c29e850b1342 0x104c309800b04ce 0x3400b862b0006 0x3fc09f801a8003) (w 0x9bc36586c30072 0xa3c5a18af5128e 0x5bc18d82890542 0x8b4000851903b2))) (q (q (w 0xc209800b001a 0x1400b85e70c82 0x3600280f50003 0xa5450d80e30029) (w 0xc0038019009e 0x3400580170ffa 0x56401d400f8002 0x2c0068af90512)) (q (w 0x104c000800f002e 0x37c00840018006 0x5c320800b1012 0x140008251000e) (w 0x21b4058802e801b 0x5c2f380030826 0x3405c8001048e 0x134457c400f800a))))) (q (q (q (q (w 0xc209800b0162 0x3c00680b9048e 0x72005c001002e 0x24005878b0c4a) (w 0xff400680b9001e 0x10412380170006 0x600980070002 0xe00080670051)) (q (w 0x25b4444810b1805 0xdbc54d82890006 0x28400083e7080e 0x36401f40038242) (w 0xe0018065005a 0xc22d84130099 0x403340038002 0xdbc55e8456800f))) (q (q (w 0x412880d901be 0xc2038007085e 0x37c56c40078002 0x22f41644009800e) (w 0xa432084171502 0x1c0018009082a 0xff406f88c28013 0x2ac2005c009000e)) (q (w 0xa406c8c47082e 0x24005873b082a 0x1dfa001c0070006 0xe003800304a2) (w 0x254023807d1111 0x99c05c80b1006a 0x13422d40078002 0x1e000830b000e)))) (q (q (q (w 0x25409486bd0239 0x413383e70162 0xc185800704ee 0xb422d40038002) (w 0x13400080651112 0x44e040078002 0xc40d4007800e 0x2dc58c841701f6)) (q (w 0x116a001c0070006 0x422940078002 0x219a004c029082a 0x76c3b3400b8002) (w 0x206c225880101b2 0x2dc00480df01f6 0x1294500400d8016 0x191456187f502da))) (q (q (w 0x4a40a68025008e 0x2dc00680b9027e 0x126406f80950162 0x1c00180090016) (w 0x1aa006c3df0017 0x14c09088a900a2 0xc40a88890266 0x2c43c84170002)) (q (w 0xdba007c001001a 0x39c06c87210be6 0x400180b7080e 0x34005800f082e) (w 0x21e40158128801f 0x12741a040118002 0x25409f8047029a 0x1c058868f0172)))))))) (q (q (q (w 0x36006800f0022 0x10a2009c001010d 0x3400080fb082e 0x105c1ed400d8016) (w 0x36000800b001a 0x314200ac5190005 0xa7c1508801004e 0x183409084b902ba)) (q (w 0x114c22585e9012a 0x54227885b10be 0x10424c805d001a 0x400180b10012) (w 0x161ef8007000a 0x1a2c4b6813f01c9 0x1040ae40078242 0x44003800d0162))) (q (w 0xc002845b001e 0x105c00540038002 0xc00980b71632 0x420984528007) (w 0x1841b0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h80 h100 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4053 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1251 57),(R u44 Z2177 44),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z486 76),Z4127,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1488 85),Z2413,Z3260⟩,⟨Z894,Z1597,(R u60 Z2652 60),Z3823⟩,⟨(R u85 Z1066 85),(R u101 Z1901 101),Z2841,Z3983⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1335,(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,Z1516,(R u80 Z2471 80),Z3318⟩,⟨Z929,(R u80 Z1642 80),Z2680,Z3908⟩,⟨(R u85 Z1109 85),(R u37 Z1960 37),Z2887,Z4000⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4087,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1391 u75 75),Z2346,Z3158⟩,⟨(R u80 Z698 80),Z1544,(R Z2567 u178 178),Z3500⟩,⟨Z967,Z1728,Z2767,Z3948⟩,⟨(R u85 Z1166 85),Z2030,(R u57 Z2927 57),Z4019⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4109 u100 100),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u76 Z1423 76),Z2377,Z3208⟩,⟨(R u80 Z818 80),Z1565,(R Z2618 u179 179),Z3663⟩,⟨(R Z1011 u148 148),Z1808,Z2803,Z3966⟩,⟨Z1205,(R u121 Z2106 121),(R u121 Z2943 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1274 121),(R (R Z2218 u75 75) u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z495,Z4132,Z495,Z495⟩,Z1500,Z2418,Z3292⟩,⟨Z901,Z1603,Z2657,Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),Z2851,Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1339,(R u101 Z2307 101),Z3105⟩,⟨⟨(R Z534 u12 12),Z4153,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1520,Z2488,Z3325⟩,⟨Z933,Z1659,(R (R Z2698 u100 100) u124 124),Z3913⟩,⟨(R u21 Z1130 21),(R u101 Z1986 101),Z2908,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1395,Z2356,(R (R Z3180 u64 64) u190 190)⟩,⟨Z724,Z1550,Z2588,Z3519⟩,⟨Z971,Z1755,Z2776,Z3952⟩,⟨Z1182,Z2047,(R u121 Z2931 121),Z4023⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u76 Z1432 76),Z2385,Z3225⟩,⟨(R u80 (R u76 Z822 76) 80),Z1571,Z2639,Z3696⟩,⟨(R Z1015 u148 148),(R Z1813 u100 100),Z2812,Z3970⟩,⟨Z1218,Z2135,(R u60 (R u57 Z2948 57) 60),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1309 u154 154),(R Z2222 u75 75),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z499 76),Z4136,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1506,Z2426,Z3299⟩,⟨Z920,(R (R Z1627 u16 16) u160 160),(R u60 Z2661 60),Z3899⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),Z2858,Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4079 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1363 u155 155),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z621,Z4159,Z621,Z621⟩,Z1532,Z2537,Z3412⟩,⟨Z943,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3940⟩,⟨(R u21 Z1141 21),(R u101 Z1998 101),(R u57 Z2915 57),Z4009⟩⟩,⟨⟨⟨Z160,Z4101,Z160,Z160⟩,(R u60 Z1401 60),Z2366,Z3193⟩,⟨(R u80 (R u76 Z804 76) 80),Z1556,Z2592,Z3525⟩,⟨Z981,(R Z1760 u100 100),Z2792,Z3957⟩,⟨Z1193,(R Z2060 u100 100),(R u121 Z2935 121),Z4027⟩⟩,⟨⟨⟨(R Z455 u75 75),Z4118,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1447,Z2398,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1583,Z2644,Z3752⟩,⟨Z1039,(R u37 (R Z1888 u5 5) 37),Z2823,Z3974⟩,⟨Z1226,(R Z2164 u108 108),(R u57 Z2952 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1314 u154 154),(R u60 (R u44 Z2235 44) 60),(R u57 Z3014 57)⟩,⟨⟨Z504,Z4141,Z504,Z504⟩,Z1512,Z2435,Z3306⟩,⟨Z924,(R (R (R Z1631 u16 16) u64 64) u160 160),(R u60 Z2665 60),Z3903⟩,⟨(R u85 Z1103 85),(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z3996⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1372,Z2335,(R u121 Z3138 121)⟩,⟨⟨(R Z665 u69 69),Z4164,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1538,Z2560,Z3488⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z3944⟩,⟨(R Z1154 u151 151),Z2011,(R u57 Z2922 57),Z4015⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4105 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u60 Z1409 60),Z2371,Z3204⟩,⟨(R u80 (R u76 Z810 76) 80),Z1560,Z2606,Z3641⟩,⟨Z985,Z1782,Z2796,Z3962⟩,⟨Z1200,(R u121 Z2093 121),(R u121 Z2939 121),Z4032⟩⟩,⟨⟨⟨Z476,Z4123,Z476,Z476⟩,(R u85 Z1478 85),Z2402,Z3247⟩,⟨(R u85 (R u65 Z868 65) 85),Z1591,Z2648,Z3810⟩,⟨(R u85 Z1060 85),(R u101 Z1894 101),Z2837,Z3979⟩,⟨(R u57 Z1239 57),Z2168,(R u57 Z2956 57),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 Z1265 121),Z2188,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z488 76),Z4128,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1490 85),Z2414,Z3261⟩,⟨Z897,Z1598,Z2654,Z3825⟩,⟨(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),Z2842,Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1336,(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨⟨Z529,Z4148,Z529,Z529⟩,Z1517,(R u80 Z2476 80),Z3321⟩,⟨Z930,(R u80 Z1648 80),Z2686,Z3909⟩,⟨(R u85 Z1111 85),(R u37 Z1970 37),Z2888,Z4001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4088,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1392 u75 75),Z2348,Z3166⟩,⟨(R u80 Z709 80),Z1545,Z2579,Z3501⟩,⟨Z968,Z1729,Z2768,(R Z3949 u100 100)⟩,⟨(R u85 Z1167 85),Z2031,(R u57 Z2928 57),Z4020⟩⟩,⟨⟨⟨(R (R Z374 u16 16) u136 136),(R Z4110 u100 100),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1425,Z2379,Z3209⟩,⟨(R u80 Z819 80),Z1566,(R Z2619 u179 179),Z3666⟩,⟨(R Z1012 u148 148),Z1809,Z2804,Z3967⟩,⟨Z1214,(R u121 Z2109 121),(R u121 Z2944 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1277 121),(R (R Z2219 u75 75) u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u76 Z496 76),Z4133,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1501,Z2420,Z3293⟩,⟨Z903,Z1606,(R u60 Z2658 60),Z3896⟩,⟨Z1076,(R u37 Z1910 37),Z2854,Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1340,(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4154,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1524,(R u57 Z2490 57),Z3327⟩,⟨Z934,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),Z2909,Z4006⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4096,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1396,Z2358,(R (R Z3181 u64 64) u190 190)⟩,⟨Z743,Z1551,Z2589,Z3521⟩,⟨Z972,Z1756,Z2778,Z3953⟩,⟨Z1187,Z2051,(R u121 Z2932 121),Z4024⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u76 Z1434 76),Z2392,Z3226⟩,⟨(R u80 Z827 80),Z1572,Z2641,Z3701⟩,⟨Z1036,(R Z1814 u100 100),Z2813,Z3971⟩,⟨Z1221,(R Z2142 u170 170),(R u60 (R u57 Z2949 57) 60),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1310 u154 154),(R u60 (R u44 Z2226 44) 60),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z500 76),Z4137,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1507,Z2427,Z3300⟩,⟨Z921,(R (R Z1628 u64 64) u160 160),(R u60 Z2662 60),Z3900⟩,⟨(R u21 Z1081 21),(R u101 Z1933 101),Z2859,(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1364 u155 155),(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1533,Z2541,Z3425⟩,⟨Z944,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3941⟩,⟨(R u21 Z1142 21),(R u101 Z1999 101),(R u57 Z2918 57),Z4010⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4102,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u60 Z1403 60),Z2367,Z3198⟩,⟨(R u80 Z807 80),Z1557,Z2593,Z3545⟩,⟨Z982,(R Z1761 u100 100),Z2793,Z3959⟩,⟨Z1196,Z2064,(R u121 Z2936 121),Z4028⟩⟩,⟨⟨⟨Z459,Z4119,Z459,Z459⟩,(R u21 Z1449 21),Z2399,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1584,Z2645,Z3756⟩,⟨Z1040,(R u101 Z1889 101),Z2824,Z3975⟩,⟨Z1229,(R Z2165 u108 108),(R u57 Z2953 57),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4067 u100 100),Z35,Z35⟩,Z1325,(R u60 (R u44 Z2237 44) 60),(R u57 Z3015 57)⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,Z1513,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3310⟩,⟨Z925,(R (R (R Z1632 u16 16) u64 64) u160 160),(R u60 Z2667 60),Z3905⟩,⟨(R u85 Z1104 85),(R u101 Z1939 101),(R (R Z2881 u64 64) u184 184),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1388 u75 75),Z2339,(R u121 Z3143 121)⟩,⟨⟨(R Z666 u69 69),Z4167,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1539,(R Z2562 u178 178),Z3489⟩,⟨Z957,Z1712,Z2753,Z3945⟩,⟨(R u85 Z1156 85),Z2026,(R u57 Z2923 57),Z4016⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4106 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u60 Z1412 60),Z2372,Z3205⟩,⟨(R u80 (R u76 Z814 76) 80),Z1561,Z2607,Z3649⟩,⟨Z988,Z1784,Z2797,Z3963⟩,⟨Z1201,(R u121 Z2096 121),(R u121 Z2940 121),Z4033⟩⟩,⟨⟨⟨Z478,Z4124,Z478,Z478⟩,(R u85 Z1481 85),Z2404,Z3252⟩,⟨(R u85 (R u65 Z873 65) 85),Z1592,(R u60 Z2649 60),Z3816⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),Z2838,Z3980⟩,⟨(R u57 Z1242 57),(R Z2169 u108 108),(R u121 Z2977 121),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1268 121),(R Z2196 u171 171),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z489 76),Z4129,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1493 85),Z2415,Z3262⟩,⟨Z898,Z1599,(R u60 Z2655 60),Z3854⟩,⟨(R u85 Z1069 85),Z1905,Z2849,Z3985⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1337,(R u37 Z2287 37),(R u121 Z3040 121)⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,Z1518,(R u80 Z2477 80),Z3322⟩,⟨Z931,(R u80 Z1651 80),(R (R Z2694 u100 100) u124 124),Z3910⟩,⟨Z1128,(R u37 Z1972 37),Z2906,Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1393 u75 75),Z2349,Z3175⟩,⟨(R u80 Z713 80),Z1546,Z2583,Z3505⟩,⟨Z969,Z1732,Z2770,Z3950⟩,⟨(R u85 Z1168 85),Z2033,(R (R u57 Z2929 57) u185 185),Z4021⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4112 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u76 Z1426 76),Z2380,Z3210⟩,⟨(R u80 (R u76 Z820 76) 80),Z1569,Z2627,Z3668⟩,⟨(R Z1013 u148 148),Z1810,Z2806,Z3968⟩,⟨Z1215,Z2112,(R u121 Z2945 121),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1280 121),(R (R Z2220 u75 75) u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z497 76),Z4134,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1503,Z2421,Z3294⟩,⟨Z904,Z1608,Z2659,Z3897⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),Z2855,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4155,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z1527,Z2511,Z3328⟩,⟨Z936,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3916⟩,⟨(R u21 Z1132 21),(R u101 Z1995 101),Z2910,Z4007⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u60 Z1398 60),Z2361,(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R Z748 u16 16) u143 143),Z1553,Z2590,Z3522⟩,⟨Z979,Z1757,Z2790,Z3954⟩,⟨Z1190,Z2057,(R u121 Z2933 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u76 Z1437 76),Z2394,Z3228⟩,⟨Z830,Z1573,Z2642,Z3703⟩,⟨Z1037,(R u44 Z1823 44),Z2814,Z3972⟩,⟨Z1223,Z2152,(R u60 (R u57 Z2950 57) 60),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1311 u154 154),(R u60 (R u44 Z2229 44) 60),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z501 76),Z4139,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1510,Z2432,Z3304⟩,⟨Z922,(R (R (R Z1629 u16 16) u64 64) u160 160),Z2663,Z3901⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),Z2862,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1365 u155 155),Z2325,(R u121 Z3132 121)⟩,⟨⟨Z645,Z4161,Z645,Z645⟩,Z1536,Z2548,Z3427⟩,⟨Z945,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3942⟩,⟨(R u21 Z1143 21),(R u101 Z2000 101),(R u57 Z2919 57),Z4013⟩⟩,⟨⟨⟨Z173,(R Z4103 u100 100),Z173,Z173⟩,Z1405,Z2368,Z3199⟩,⟨(R u80 (R u76 Z808 76) 80),Z1558,Z2594,Z3546⟩,⟨Z983,Z1765,Z2794,Z3960⟩,⟨Z1197,(R u57 Z2074 57),(R u121 Z2937 121),Z4029⟩⟩,⟨⟨⟨Z465,Z4120,Z465,Z465⟩,(R Z1470 u157 157),Z2400,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1586,Z2646,Z3769⟩,⟨Z1041,(R u101 Z1890 101),Z2829,Z3976⟩,⟨Z1232,(R Z2166 u108 108),(R u57 Z2954 57),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4068,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1328,(R u60 (R u44 Z2240 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z510,Z4144,Z510,Z510⟩,Z1514,(R u80 Z2465 80),(R Z3313 u124 124)⟩,⟨Z927,(R u80 Z1635 80),Z2674,(R Z3906 u100 100)⟩,⟨(R u85 Z1106 85),Z1958,(R (R Z2884 u64 64) u184 184),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4085,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1389,Z2344,(R u121 Z3144 121)⟩,⟨(R Z668 u69 69),Z1541,(R Z2563 u178 178),Z3491⟩,⟨Z959,Z1724,Z2764,Z3946⟩,⟨(R u85 Z1157 85),Z2028,(R u57 Z2924 57),Z4017⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4107 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1421,Z2373,Z3206⟩,⟨(R u80 (R u76 Z815 76) 80),Z1562,(R Z2615 u179 179),Z3651⟩,⟨Z989,Z1787,Z2798,Z3964⟩,⟨Z1202,(R u121 Z2100 121),(R u121 Z2941 121),Z4034⟩⟩,⟨⟨⟨Z479,Z4125,Z479,Z479⟩,(R u85 Z1482 85),Z2409,Z3258⟩,⟨(R u85 (R u65 Z875 65) 85),Z1595,Z2650,Z3817⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),Z2839,Z3981⟩,⟨(R u57 Z1245 57),Z2170,(R u121 Z2978 121),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1271 121),(R Z2217 u108 108),Z2999⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1496,Z2416,Z3263⟩,⟨Z899,Z1600,(R u60 Z2656 60),Z3866⟩,⟨(R u85 Z1073 85),(R u37 Z1907 37),Z2850,Z3986⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1338,(R u101 Z2304 101),(R u121 Z3041 121)⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,Z1519,(R Z2482 u108 108),Z3323⟩,⟨Z932,Z1654,(R (R Z2697 u100 100) u124 124),Z3911⟩,⟨Z1129,(R u101 Z1985 101),Z2907,Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1394,Z2351,(R (R Z3179 u64 64) u190 190)⟩,⟨Z722,Z1547,Z2586,Z3517⟩,⟨Z970,Z1734,Z2771,Z3951⟩,⟨(R u85 Z1170 85),Z2045,(R u121 Z2930 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4113 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u76 Z1428 76),Z2382,Z3211⟩,⟨(R u80 (R u76 Z821 76) 80),Z1570,Z2630,Z3670⟩,⟨(R Z1014 u148 148),Z1811,Z2811,(R Z3969 u100 100)⟩,⟨Z1217,Z2117,(R u60 (R u57 Z2947 57) 60),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1288,(R (R Z2221 u75 75) u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z498 76),Z4135,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1504,Z2425,Z3298⟩,⟨Z906,Z1611,Z2660,Z3898⟩,⟨(R u21 Z1078 21),(R u37 Z1913 37),Z2856,Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1362 u155 155),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4158,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,Z1530,(R u121 Z2516 121),Z3388⟩,⟨Z941,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3917⟩,⟨(R u21 Z1133 21),(R u101 Z1996 101),Z2911,Z4008⟩⟩,⟨⟨⟨Z151,Z4100,Z151,Z151⟩,Z1399,Z2362,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u80 Z760 80),Z1554,Z2591,Z3524⟩,⟨Z980,Z1758,Z2791,Z3956⟩,⟨Z1191,(R Z2059 u100 100),(R u121 Z2934 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4117,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1442 u124 124),Z2395,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1580,Z2643,Z3742⟩,⟨Z1038,(R u37 Z1879 37),Z2815,Z3973⟩,⟨Z1224,Z2161,(R u57 Z2951 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1312 u154 154),(R u60 (R u44 Z2231 44) 60),(R u57 Z3013 57)⟩,⟨⟨Z503,Z4140,Z503,Z503⟩,Z1511,Z2434,Z3305⟩,⟨Z923,(R (R (R Z1630 u16 16) u64 64) u160 160),(R u60 Z2664 60),Z3902⟩,⟨(R u21 Z1085 21),(R u101 Z1936 101),Z2863,Z3995⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R Z1366 u155 155),Z2329,(R u121 Z3137 121)⟩,⟨⟨Z650,Z4163,Z650,Z650⟩,Z1537,Z2554,Z3445⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z3943⟩,⟨(R u21 Z1144 21),Z2009,(R u57 Z2921 57),Z4014⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4104 u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u60 Z1407 60),Z2369,Z3200⟩,⟨(R u80 (R u76 Z809 76) 80),Z1559,Z2601,Z3602⟩,⟨Z984,Z1773,Z2795,Z3961⟩,⟨Z1199,Z2086,(R u121 Z2938 121),Z4030⟩⟩,⟨⟨⟨Z469,Z4122,Z469,Z469⟩,(R u85 Z1475 85),Z2401,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1588,Z2647,Z3773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),Z2832,Z3977⟩,⟨Z1235,(R Z2167 u108 108),(R u57 Z2955 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1331,Z2276,(R u121 Z3037 121)⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,Z1515,(R u80 Z2470 80),Z3317⟩,⟨Z928,(R u80 Z1640 80),Z2677,Z3907⟩,⟨(R u85 Z1107 85),(R u37 Z1959 37),(R (R Z2885 u64 64) u184 184),Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4086,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1390 u75 75),Z2345,(R u121 Z3150 121)⟩,⟨Z671,Z1543,(R Z2565 u178 178),Z3495⟩,⟨Z962,Z1726,Z2766,Z3947⟩,⟨(R u85 Z1159 85),Z2029,(R u57 Z2925 57),Z4018⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4108 u100 100),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1422,Z2374,Z3207⟩,⟨(R u80 (R u76 Z816 76) 80),Z1563,(R Z2616 u179 179),Z3661⟩,⟨Z990,Z1788,Z2802,Z3965⟩,⟨Z1203,(R u121 Z2102 121),(R u121 Z2942 121),Z4035⟩⟩,⟨⟨⟨(R Z481 u12 12),Z4126,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u85 Z1487 85),Z2411,Z3259⟩,⟨Z883,Z1596,Z2651,Z3820⟩,⟨(R u85 Z1065 85),(R u101 Z1898 101),Z2840,Z3982⟩,⟨(R u57 Z1248 57),(R u44 Z2175 44),(R u121 Z2979 121),Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
