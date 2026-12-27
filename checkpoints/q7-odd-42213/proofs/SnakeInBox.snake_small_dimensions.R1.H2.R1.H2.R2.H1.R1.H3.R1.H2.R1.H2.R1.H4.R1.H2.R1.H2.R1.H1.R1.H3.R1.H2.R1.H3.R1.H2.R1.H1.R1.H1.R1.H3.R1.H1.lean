import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1465315 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11275108392) (lf 155655) (lf 155655)) (lf 10920940892388331929636) (lf 100949364644900102929432590) (lf 140203706269886)) (node (node (lf 92919001391241) (lf 13422788680) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849705) (lf 48934106505241) (lf 3408193)) (node (lf 118208171548823) (lf 105565801365676) (lf 9445746397715736690848) (lf 3506545)) (node (lf 18144022470681) (lf 1630279) (lf 9372026984762365821102) (lf 12215091228))) (node (node (node (lf 9463472261) (lf 16107044916) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 62128917192777) (lf 3260675)) (node (node (lf 87420906365063) (lf 1925220) (lf 87420906365063) (lf 87420906365063)) (lf 8855234388183685070992) (lf 14967070875) (lf 3195211)) (node (lf 7896026205551422750854) (lf 106115691307167) (lf 16040648871) (lf 3383707)) (node (lf 88521357631633) (lf 44535120453641) (lf 8892402629997261095088) (lf 12215107614))) (node (node (node (lf 4764917767) (lf 13087801408) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 132505178546321) (lf 3424537)) (node (lf 1220629) (lf 104465954168982) (lf 53332690001999) (lf 3473751)) (node (lf 87421711769747) (lf 1441187619047702560) (lf 15638012073) (lf 109960827043856)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 2105561) (lf 1335348))) (node (node (node (lf 40133852274697) (lf 819267) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 103367511405016791359471638) (lf 3195179)) (node (lf 85771907383428) (lf 12819341499) (lf 140202833862863) (lf 3424613)) (node (lf 86441664369572614550798358) (lf 565315) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 55528894275589) (lf 14027432133) (lf 8389500989) (lf 1335403)))) (node (node (node (node (lf 1335429) (lf 11275305000) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 14966972615) (lf 141304358904033)) (node (node (lf 6198790635083801870468) (lf 14362173526) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766697) (lf 53332287234073) (lf 3522881)) (node (lf 100615985488019) (lf 35738356146207) (lf 59930430971973) (lf 3252619)) (node (lf 53328528793625) (lf 12027628456416746422278) (lf 62129856913489) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 1491011) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 101553310987325458780586000) (lf 3416479)) (node (node (lf 97317584773257) (lf 16107044971) (lf 97317584773257) (lf 97317584773257)) (lf 33538661834789) (lf 1024091) (lf 3342667)) (node (lf 10330573015638421454868) (lf 140200551866551) (lf 130857454583974) (lf 3539327)) (node (lf 106113677910169) (lf 99135754527523827993837576) (lf 974947) (lf 109961766567966))) (node (node (node (lf 13355786375) (lf 12885721152) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 712787) (lf 3326235)) (node (lf 3556941843) (lf 106115288719529) (lf 69825498701855) (lf 3211615)) (node (lf 120407060603027) (lf 106115691421873) (lf 15638012073) (lf 9664552976)) (node (lf 303139) (lf 1794253) (lf 1777849) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 16107044931) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 122609976533143) (lf 3326251)) (node (lf 17044108140551) (lf 35738222026805) (lf 140202699612319) (lf 3178861)) (node (lf 105014166282391) (lf 1614019) (lf 130307833036972) (lf 123155503644696)) (node (lf 25841275035655) (lf 13758931085) (lf 14093884496544902529086) (lf 1015843)))) (node (node (node (node (lf 1597575) (lf 548916) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 1712209) (lf 17248821441)) (node (node (lf 9887797112474236461060) (lf 139652339056726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607917) (lf 14564384969) (lf 3227975)) (node (lf 118208171532423) (lf 69823216607263) (lf 13134568226422340206660) (lf 3375485)) (node (lf 35736342732825) (lf 118210990497927) (lf 13577312605488242360368) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 15033876576) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 123709085573265) (lf 3383707)) (node (node (lf 7674638256168252850316) (lf 17046683755) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387137825643986964) (lf 8389402701) (lf 3391829)) (node (lf 101715631349911) (lf 140200551833759) (lf 62129454227497) (lf 9663963152)) (node (lf 123708011454623) (lf 119310502125705) (lf 1007699) (lf 10604077086))) (node (node (node (lf 13356032135) (lf 12885917760) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 729157) (lf 3227943)) (node (lf 1677893637) (lf 12416639145) (lf 69825364353055) (lf 3440993)) (node (lf 88521223397525) (lf 141300197744801) (lf 1007723) (lf 85772107743256)) (node (lf 1351843) (lf 1925327) (lf 140753059381432) (lf 13423108168))) (node (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (lf 35737416605737) (lf 999917878962077846) (lf 3391797)) (node (lf 47830836371463) (lf 35738221977629) (lf 9371950412022486253726) (lf 3285391)) (node (lf 122606218043535) (lf 6778593349) (lf 62129856700463) (lf 131951596797976)) (node (lf 100616656707719) (lf 5436465223) (lf 141304358887647) (lf 11274715176)))) (node (node (node (node (lf 1089541) (lf 15033172020) (lf 1089541) (lf 1089541)) (lf 483373) (lf 53331750412305) (lf 3187075)) (node (node (lf 95118293049477) (lf 131956428636256) (lf 95118293049477) (lf 95118293049477)) (lf 132503030800529) (lf 15101272217) (lf 3457353)) (node (lf 7895918115861830975622) (lf 140200686117051) (lf 13134568226422339960868) (lf 3473789)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 141303419363505) (lf 10603487262))) (node (node (node (lf 2617319431) (lf 16107618416) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 132506252353741) (lf 3211543)) (node (node (lf 1543675923) (lf 17046683772) (lf 1543675923) (lf 1543675923)) (lf 105015777091735) (lf 12839492374438240419868) (lf 3539285)) (node (lf 7969822186296669536392) (lf 1581121) (lf 16175145161) (lf 12214992912)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 679987) (lf 139648580960286))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 52232641372183) (lf 3424553)) (node (lf 3556941829) (lf 12953526425) (lf 123710025195679) (lf 3539297)) (node (lf 846764701413228692) (lf 9445602264933595545760) (lf 68727060930661) (lf 92369177608216)) (node (lf 55528357437477) (lf 1679437) (lf 8523833403) (lf 15033720928))) (node (node (node (lf 110510650499205) (lf 13422592072) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446953) (lf 5973401673) (lf 3522869)) (node (lf 100615582834835) (lf 68723570810925) (lf 1153045214564909264) (lf 3408241)) (node (lf 8191210140627843104918) (lf 112713432342661) (lf 16175194319) (lf 10469269532)) (node (lf 12282290311) (lf 7449731143) (lf 140754603065566) (lf 13087604776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275165736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 14027448519) (lf 17249067249)) (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 6510288969) (lf 3440961)) (node (lf 100615582834823) (lf 1564735) (lf 1153045214162190496) (lf 3539313)) (node (lf 35736342749213) (lf 47834058006599) (lf 1974385) (lf 105563585773596))) (node (node (node (lf 10000343173) (lf 1015860) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 53331750363153) (lf 3293443)) (node (node (lf 96217938927759) (lf 16107044964) (lf 96217938927759) (lf 96217938927759)) (lf 3959857203) (lf 14899962010) (lf 3244363)) (node (lf 1253401) (lf 140200686117039) (lf 15973810374) (lf 3408255)) (node (lf 106113677910173) (lf 44535120437257) (lf 9445818464106941382832) (lf 105563719991326))) (node (node (node (lf 4765048839) (lf 109964048269376) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 132506252353681) (lf 3473689)) (node (lf 29138736029715) (lf 101167352037526) (lf 69825498701911) (lf 3490135)) (node (lf 102815008792731) (lf 11806208975238779502624) (lf 16175145161) (lf 117657408552976)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 2105529) (lf 1490979))) (node (node (node (lf 40134926016521) (lf 1597540) (lf 40134926016521) (lf 40134926016521)) (lf 12819226767) (lf 103367511432038939215052822) (lf 3244331)) (node (lf 1237015) (lf 12685107355) (lf 123710025097375) (lf 3457381)) (node (lf 86441664369572614550798350) (lf 581699) (lf 110016824881924623630434348) (lf 13087473688)) (node (lf 95119098552453) (lf 15906513101) (lf 1711436586065690684) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 16040714439) (lf 141304358772929)) (node (node (lf 7379454313395251101828) (lf 15772336214) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390276241) (lf 123709622509769) (lf 3547567)) (node (lf 118208171532435) (lf 69823350956079) (lf 59930430971941) (lf 3449251)) (node (lf 35736342749201) (lf 118211393167559) (lf 13577312605488510992464) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 1597622) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 123709085573321) (lf 3449251)) (node (node (lf 6493974569610265067656) (lf 16108052592) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661720085) (lf 794701) (lf 3359055)) (node (lf 10330573011789929414664) (lf 140200551866527) (lf 15973531814) (lf 83572547584016)) (node (lf 123705863954585) (lf 99135754527527676485877768) (lf 974931) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 12885778496) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 5839151123) (lf 3359007)) (node (lf 29139004497941) (lf 106115288719513) (lf 69825364451415) (lf 3318163)) (node (lf 981886983952621714) (lf 106115691389105) (lf 893035) (lf 131951059927056)) (node (lf 319523) (lf 1925325) (lf 17248887001) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 16107724912) (lf 92918464454791) (lf 92918464454791)) (lf 35737416622121) (lf 122060287959238) (lf 3457325)) (node (lf 47830836387863) (lf 68723839311931) (lf 140202699579551) (lf 3309933)) (node (lf 122606352326807) (lf 1630403) (lf 1957999) (lf 10201366552)) (node (lf 1324083581831888902) (lf 15906480269) (lf 14093884496544902398014) (lf 1335420)))) (node (node (node (node (lf 1335443) (lf 1597492) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 53331750412361) (lf 141303419248833)) (node (node (lf 86321394720901) (lf 15033204832) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 14564384921) (lf 3375433)) (node (lf 118209782210711) (lf 11732696719070832476190) (lf 13134568226422340206628) (lf 3391869)) (node (lf 53328528777233) (lf 13490512007) (lf 13577312604388730732592) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 1491044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 123709085556937) (lf 3178761)) (node (node (lf 7674638256168252850312) (lf 17047576702) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363464594523139899412) (lf 8389402653) (lf 3424597)) (node (lf 119307817394327) (lf 140200551768223) (lf 57731139051561) (lf 10939924496)) (node (lf 88521223381137) (lf 119310502109321) (lf 1007667) (lf 15771877406))) (node (node (node (lf 7305658333200028598407) (lf 139650862661696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 565269) (lf 3309863)) (node (lf 3556974613) (lf 12416639129) (lf 105785658228184424664121374) (lf 3473761)) (node (lf 88521223397517) (lf 141300197728433) (lf 1941739) (lf 86871619387416)) (node (lf 1368227) (lf 1794243) (lf 8523849851) (lf 14362001443))) (node (node (node (lf 110512261111943) (lf 17047249022) (lf 110512261111943) (lf 110512261111943)) (lf 62125695672361) (lf 122060220711062) (lf 3424565)) (node (lf 10256524826167014998022) (lf 68723839311925) (lf 1843297) (lf 3309935)) (node (lf 122608365592719) (lf 4899512325) (lf 13503521126143666798638) (lf 10201563160)) (node (lf 12282306727) (lf 6376005711) (lf 141304358887615) (lf 12215189544)))) (node (node (node (node (lf 4630585349) (lf 819252) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 62127843434513) (lf 3195139)) (node (node (lf 112710479093893) (lf 15033401440) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607889) (lf 14564270233) (lf 3490121)) (node (lf 7896026205551489900690) (lf 106115691372719) (lf 16040927431) (lf 3506557)) (node (lf 53330676293657) (lf 1646665) (lf 141303419117745) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 1491068) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 123709085556881) (lf 3277079)) (node (lf 10134659219) (lf 101717107859607) (lf 1826911) (lf 3359063)) (node (lf 7969822190145161576584) (lf 35738356260897) (lf 16175145129) (lf 105562780467216)) (node (lf 123705863938193) (lf 8560226109437932765320) (lf 13651140118577370775602) (lf 11274616867))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 103367511432038939215151174) (lf 3457321)) (node (lf 86321931657363) (lf 12416524441) (lf 123710025162959) (lf 3228003)) (node (lf 846764701413228684) (lf 9445602264933327044768) (lf 62129722662989) (lf 10200973336)) (node (lf 55528894308389) (lf 663629) (lf 8389615725) (lf 819235))) (node (node (node (lf 92919001325701) (lf 13422649416) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 5973401625) (lf 3277119)) (node (lf 118207768879251) (lf 68723570810909) (lf 1013431976446263456) (lf 3441009)) (node (lf 8191210140627843104910) (lf 112163609419970) (lf 16175194287) (lf 10940022812)) (node (lf 6715398561535624495238) (lf 5302181903) (lf 140754603065534) (lf 109962437656616))))) (node (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 14966989007) (lf 17249067233)) (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607919) (lf 6510288921) (lf 3473729)) (node (lf 118207768879239) (lf 35738356244511) (lf 13060772240729089523746) (lf 3359091)) (node (lf 18144022437905) (lf 47833655336967) (lf 62129856946257) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 17046683700) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 62127843385361) (lf 3326211)) (node (node (lf 113810124972175) (lf 1015908) (lf 113810124972175) (lf 113810124972175)) (lf 3557187603) (lf 794715) (lf 3260747)) (node (lf 10330320810210796666888) (lf 140200686117023) (lf 15973810342) (lf 3441023)) (node (lf 123705863954589) (lf 99135754527527676485877828) (lf 9445818463007429755056) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 8855446076609906966728) (lf 3490073)) (node (lf 1677893651) (lf 855785096552431766) (lf 53332690001951) (lf 3539287)) (node (lf 120407194837147) (lf 1441187619047604256) (lf 16175145129) (lf 123154966773776)) (node (lf 123708011454609) (lf 1695949) (lf 1908953) (lf 1491107))) (node (node (node (lf 40134926082057) (lf 1597547) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 122610110881991) (lf 3260715)) (node (lf 17044108140563) (lf 12819325083) (lf 140202833862815) (lf 3506533)) (node (lf 86441664369572614550765582) (lf 680003) (lf 132507057627309) (lf 109961363914776)) (node (lf 94569074278532) (lf 14027432077) (lf 2089087) (lf 16107044899)))) (node (node (node (node (lf 1204359) (lf 1490996) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 16040845519) (lf 17248952545)) (node (node (lf 7379454317793767399558) (lf 131955757547606) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 132503030833321) (lf 15101272279) (lf 3178821)) (node (lf 118209782145171) (lf 69823350956063) (lf 57731139018789) (lf 3187075)) (node (lf 53328528793617) (lf 13893181639) (lf 13577312605488510992432) (lf 10469802012))) (node (node (node (lf 11074183301) (lf 13423263816) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 132505178595529) (lf 3514795)) (node (node (lf 7674566190327676371080) (lf 1015915) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387141674136125476) (lf 1024097) (lf 3178833)) (node (lf 10330573015638421454856) (lf 105015642808479) (lf 1908841) (lf 85771570872336)) (node (lf 106113677910161) (lf 99135754527527676485861384) (lf 974899) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 15772155968) (lf 11208417415) (lf 11208417415)) (lf 4228259887) (lf 729171) (lf 3522847)) (node (lf 1946361877) (lf 12953526455) (lf 69825364418639) (lf 3375457)) (node (lf 1286173) (lf 106115691323553) (lf 909419) (lf 9664692240)) (node (lf 417827) (lf 1695939) (lf 17248755897) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 1015875) (lf 110510650499207) (lf 110510650499207)) (lf 62125695688745) (lf 122060287959190) (lf 3309875)) (node (lf 47830433718279) (lf 68723570860085) (lf 9371954918371161129118) (lf 3211631)) (node (lf 105014032031895) (lf 1613893) (lf 69826572574799) (lf 10201423896)) (node (lf 100617059377319) (lf 1062963875027648652) (lf 14093884496544365527102) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 13422362676) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 62127843434569) (lf 1157564758318907584)) (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 15101272265) (lf 3408201)) (node (lf 118209782145159) (lf 106115691405495) (lf 13134550210374361710628) (lf 3416479)) (node (lf 53330676293661) (lf 14430101703) (lf 132507192107185) (lf 10469998620))) (node (node (node (lf 1105927) (lf 1491051) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 132505178579145) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 16107143280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 1024077) (lf 3473749)) (node (lf 6789122479188201341064) (lf 7084410014100092207262) (lf 62129453998121) (lf 92368640737296)) (node (lf 106113677893785) (lf 119311039013001) (lf 811091) (lf 131951999451166))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1531272257321074708) (lf 3375401)) (node (lf 29139004465157) (lf 106115288604825) (lf 123710025195735) (lf 3490145)) (node (lf 88521223348365) (lf 7121298999747529801888) (lf 1958123) (lf 10200834072)) (node (lf 1351717) (lf 1925339) (lf 8389615675) (lf 14362632278))) (node (node (node (lf 84122371432581) (lf 117661166649416) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605713) (lf 1777753) (lf 3473717)) (node (lf 10256777031044682629126) (lf 68723839311917) (lf 12986944728738332016672) (lf 3342703)) (node (lf 7010483411371519295630) (lf 6778560517) (lf 13503584176538449985582) (lf 139648178307096)) (node (lf 11342766215) (lf 7449747535) (lf 141304358756543) (lf 105564391079976)))) (node (node (node (node (lf 4630683653) (lf 876596) (lf 4630683653) (lf 4630683653)) (lf 876603) (lf 62127843418185) (lf 3227907)) (node (node (lf 112711552966797) (lf 139653010145376) (lf 112711552966797) (lf 112711552966797)) (lf 7084346957107568115856) (lf 1008925627905540248) (lf 3539273)) (node (lf 7896026202252887867526) (lf 106115691372703) (lf 16040927399) (lf 3539325)) (node (lf 53330676293649) (lf 57729259987013) (lf 9445818464107210014928) (lf 92369580261406))) (node (node (node (lf 1543626759) (lf 17047142526) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 132506252353737) (lf 3375385)) (node (lf 10403111059) (lf 105015642742935) (lf 53332690034775) (lf 3408215)) (node (lf 7969822190145161560200) (lf 11806208975238779502624) (lf 1908937) (lf 9664225296)) (node (lf 123708011454621) (lf 8560262138234951729288) (lf 8523800663) (lf 11275624488))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 103366625961301253300994070) (lf 3506473)) (node (lf 86321931657349) (lf 864792845495894168) (lf 140202833862871) (lf 3375461)) (node (lf 846764701413179532) (lf 9445602263833815416992) (lf 68727060930605) (lf 12215058456)) (node (lf 55528088969221) (lf 630853) (lf 68727732019261) (lf 1335396))) (node (node (node (lf 110511187370117) (lf 15772221512) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446929) (lf 53332287348809) (lf 3350935)) (node (lf 87421443301511) (lf 106115557187741) (lf 1153045214564909216) (lf 3457393)) (node (lf 8191210140627843072142) (lf 109964384813188) (lf 17114718415) (lf 92369446043676)) (node (lf 1384489) (lf 7449862223) (lf 140754602934462) (lf 117659019165736))))) (node (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 16040730831) (lf 17249067201)) (node (node (lf 110512261243017) (lf 14362116182) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849681) (lf 5973286937) (lf 3506497)) (node (lf 118209782161559) (lf 69823350956091) (lf 59930162520101) (lf 3391859)) (node (lf 35736342749209) (lf 47834057990151) (lf 62129856946225) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 12886392896) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 62128917192721) (lf 3350935)) (node (node (lf 927837191354310790) (lf 17046683748) (lf 927837191354310790) (lf 927837191354310790)) (lf 11289668610479358230546) (lf 8389402715) (lf 3293515)) (node (lf 84628054144109948558278664) (lf 105015911309471) (lf 15570878630) (lf 3506559)) (node (lf 88521357598865) (lf 99135754491495030974873608) (lf 1007735) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 123158187999296) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 8855446076609906966672) (lf 3522841)) (node (lf 29139004465171) (lf 104465886920854) (lf 69825498701903) (lf 3277149)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 132506789159081) (lf 9664495632)) (node (lf 1335331) (lf 1679555) (lf 1908921) (lf 12885426211))) (node (node (node (lf 79791760605864921497911300) (lf 1925315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452239) (lf 119311441649815) (lf 3309867)) (node (lf 47830433718291) (lf 1548349) (lf 140202699612375) (lf 3539301)) (node (lf 88521357615255) (lf 811075) (lf 131957302050988) (lf 117657945423896)) (node (lf 1368103) (lf 15906480325) (lf 14093884496544902529118) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 12885426228) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 16040714383) (lf 17248952513)) (node (node (lf 7379454317793767399556) (lf 14362312790) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 106114751766673) (lf 123709622509721) (lf 3227973)) (node (lf 100615985488007) (lf 69823216705567) (lf 59930162274341) (lf 3219847)) (node (lf 53330676293663) (lf 14430052551) (lf 111225344864161882050265136) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 14362787926) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 132506252353743) (lf 3547567)) (node (node (lf 7674638247921714299016) (lf 1925244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125460) (lf 794653) (lf 3375445)) (node (lf 10330573015638421438472) (lf 140200551833775) (lf 62129454227529) (lf 86871082516496)) (node (lf 123705863954577) (lf 119311039013063) (lf 1007715) (lf 10604019742))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 680005) (lf 3211559)) (node (lf 29138736029701) (lf 101717107875993) (lf 69825364418591) (lf 3408225)) (node (lf 1946378261) (lf 141300197744817) (lf 876643) (lf 139647641436176)) (node (lf 811043) (lf 1794255) (lf 15638143161) (lf 13422362659))) (node (node (node (lf 92919001325703) (lf 1597564) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 118761685827734) (lf 3375413)) (node (lf 47830836371475) (lf 35738221977645) (lf 9371954918370892693662) (lf 3244399)) (node (lf 122606218076311) (lf 5167980613) (lf 69826572574767) (lf 15771828248)) (node (lf 11745435815) (lf 1695823) (lf 14093884494345342271550) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 14362001460) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 62128917192783) (lf 3162371)) (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607913) (lf 123709622395033) (lf 3424585)) (node (lf 6715326495144419672198) (lf 106115691405471) (lf 13134568224772871192612) (lf 3441021)) (node (lf 35736342700049) (lf 14430036103) (lf 141303419363537) (lf 139648446742556))) (node (node (node (lf 1543577607) (lf 1925302) (lf 1543577607) (lf 1543577607)) (lf 90673421238059478307602444) (lf 114912724066449) (lf 3178765)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 105015777091751) (lf 1024029) (lf 3490133)) (node (lf 7969822190145161576596) (lf 9371810785588751483038) (lf 1974505) (lf 9664102416)) (node (lf 123705863938201) (lf 128107132035209) (lf 811059) (lf 10604216350))) (node (node (node (lf 22541666164743) (lf 13423370312) (lf 22541666164743) (lf 22541666164743)) (lf 7449468943) (lf 1761367) (lf 3408169)) (node (lf 3557007381) (lf 12953526441) (lf 140202833862875) (lf 3514795)) (node (lf 720662262378037388) (lf 9445602264933595545776) (lf 1941613) (lf 10939990040)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 8523833435) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 123158724870216) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 6510288983) (lf 3506485)) (node (lf 87421443301523) (lf 68723839311901) (lf 141302345490593) (lf 3375473)) (node (lf 8191075032088930599054) (lf 97926681079912863791333380) (lf 17114734831) (lf 86871887822876)) (node (lf 12282355879) (lf 6375989319) (lf 140203773386943) (lf 11274838056)))) (node (node (node (node (lf 4630814725) (lf 1925172) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 62128917192781) (lf 3252619)) (node (node (lf 25840603766799) (lf 876644) (lf 25840603766799) (lf 25840603766799)) (lf 8855301943827497320616) (lf 778331) (lf 3162443)) (node (lf 7896026205551489900678) (lf 140200686117047) (lf 15637995687) (lf 3359103)) (node (lf 88521357631641) (lf 40136939708425) (lf 9445818464107210014896) (lf 10603626526))) (node (node (node (lf 2617434119) (lf 12885450816) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 123709085524113) (lf 3408153)) (node (lf 84672462880915) (lf 104465954168998) (lf 69825498701915) (lf 3424599)) (node (lf 10404369013426366930962) (lf 1441187619047702576) (lf 1908905) (lf 13087408144)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 2105577) (lf 426019))) (node (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 103367511432038939215151126) (lf 3522857)) (node (lf 83572884127876) (lf 1531963) (lf 123710025162911) (lf 3391845)) (node (lf 1302559) (lf 1597507) (lf 68726792429613) (lf 105563317338136)) (node (lf 55528894341157) (lf 893005) (lf 8389615677) (lf 1925155))) (node (node (node (lf 110512261111941) (lf 131954818023496) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783081) (lf 53332287348761) (lf 3375425)) (node (lf 100615985504407) (lf 106115557073053) (lf 1153045214564843680) (lf 3482023)) (node (lf 1318945) (lf 112163408068740) (lf 17114718383) (lf 10469408796)) (node (lf 10920688686960707141640) (lf 7449731087) (lf 1153061708313116862) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190445dc70b0da1 0x22fe2e985ea917b 0x8c2460c44908bd 0x17aa18cc3190646) (w 0xeea461c5ab0b62 0x1f400b48c58a82 0x182c28148c780e2 0x232e38a86de9193)) (q (w 0x117623185ab08b9 0x118e31e86310d76 0x11fc22e45ab825a 0x34c15748cd898a) (w 0x234639086ba919f 0x1c5438948d38d26 0x574171814a91ab 0x234431e48d782ae))) (q (q (w 0x117a46dc45f11b3 0xf5a46ec5ad0b72 0x11b246fc4e109ae 0x1c8438f48e18202) (w 0x3dc07e801691c7 0x239e46a86f891cb 0x1fd2466c0eb1199 0x184442848e985b6)) (q (w 0x6ac09d48eb9136 0xc5c190823091db 0x126c24c88768643 0x1d9424a876891df) (w 0x1c5434048f191de 0x23a616c88e891e7 0x22e447ac60710a1 0x23e639086cc91ef)))) (q (q (q (w 0x1c142dd48fb8e3e 0xccc11847058c62 0x19ce38586728667 0xb0247ec5490ba1) (w 0x1c5435848ff8662 0x23e647c86ba9203 0x1b52481c1f30a4d 0x23cc33846d58dae)) (q (w 0x214c47f8826920b 0x24261c7846e920f 0x23a43ac82d70ebd 0x1ace38586b29217) (w 0x179a486c4df08d9 0x244622d890f8b62 0x244e44184971139 0x19fa029c1f500a5))) (q (q (w 0x18e407949158e42 0x1a0c33982b481e7 0x174248bc33d0c73 0xa2411849198a86) (w 0x24760cf81769237 0x1bda48fc43d0a05 0x1b3427a49218e42 0x199c36586a69247)) (q (w 0x2442492c21f0786 0x19a21fdc3fb07fe 0xb121ffc21f0c4e 0x1452334c31d03e2) (w 0x13ac47049118b6e 0xef41f083be89d7 0x238611c823087c3 0x19da493c7150ce1))))) (q (q (q (q (w 0xac4494c6b70dae 0x124c43a492b88aa 0x1bfc35a492d8936 0x145422a892f8dc6) (w 0x24ce19482309263 0xd1448ac9150e3d 0x24de4828346926b 0x85a49cc6d70d6d)) (q (w 0x6d4423493b852e 0x67c3d6493d836e 0x74c109493f836e 0x175c2f5494183a2) (w 0x25042a387e69287 0x251e2dc8454928b 0x1c7a333c667043d 0x24862f4871f9242))) (q (q (w 0x25262a081f50429 0x5a0a4c1490945 0x3ec3cdc79b0f4e 0x1eaa082c101020a) (w 0x4143ea885b11ca 0x74c16187c4820b 0x40c07c80168f4f 0x151c14b82148f57)) (q (w 0x21cc3d5883c91cb 0x19ce33987169297 0xd1a4a6c70b0e2d 0x4f24a7c26902fe) (w 0xf024a8c17f00aa 0x12b4447495380aa 0x1be42c94955871e 0x2566241888092af)))) (q (q (q (w 0x1d6c4adc2d31019 0x257e256895892bb 0x258606e80db002d 0x1fea4aac95512bd) (w 0x23cc389495f8906 0x258e38a86568e27 0x14c415682010ce2 0x4f24b2c1db04f2)) (q (w 0x1eac463896781ba 0x36c46347ab81f2 0x1eae3d5813b026e 0x1c2c34148c7836a) (w 0x11dc4aa49698cb2 0x25ae38586be92ab 0xc341a2496d8e4a 0x25c6385869692df))) (q (q (w 0x18c39549738da2 0x198c384861c92eb 0x1c2c32c49778006 0x25ee38486a292f3) (w 0x16f44bec4c308b5 0x260603b821692ff 0x17aa4c1c1db0a29 0xc3426484f511f6)) (q (w 0x1896313862491f7 0x1b0a313c5b50a21 0x76c10046c38dae 0x1dca4c3c531130b) (w 0x14cc28a4989895a 0xc541ac498b83b6 0x21241b88842931b 0x20cc2ac8838931f)))))) (q (q (q (q (q (w 0x264e48283409323 0xadc2fd4995855e 0x168c11f859c932f 0x174423285f8847f) (w 0x167411f856888cb 0x96410581fa9333 0x266e38985e28417 0x1a6a4cec55d0bc5)) (q (w 0x268632e899f8dae 0x14d421082070756 0x18bc32349a384f2 0xd6c17f83208c8f) (w 0x13d24d2c1a306ba 0x3343bf49a7884e 0x26ae1c7887a9353 0x187e30f861d0005))) (q (q (w 0x26b64418371114d 0x1ac24d7c1db110d 0xf8c2b4496392c6 0xea21f1c59f0b46) (w 0x50c0bc49b18a66 0x26d602f812c9367 0x26c24dbc4bb08d9 0xdc440d49b180ca)) (q (w 0x155c2d049b9902a 0x20cc1b8882c9377 0x22ee45d8658937b 0x8c232fc62f0cbd) (w 0xdc443f49bf83de 0x108429a83aa9383 0x56a4e1c0650757 0x18bc33c49c58286)))) (q (q (q (w 0x25de4bb821e8c5f 0x1442331c663043d 0x14cc45149c78b5e 0x272e35183c29393) (w 0x1b4c37ec6ff0df9 0xdc429783a48da7 0x273e30188b4939b 0x51425149d19172)) (q (w 0x2756069882293a7 0x18fa4ebc1f31075 0x276e33889d98e2a 0x261a4eec8cb0d29) (w 0x251c15849df84f2 0x195a4f0c6710d62 0x34c15849e39196 0x1a6637f869893cb))) (q (q (w 0x5724d4c0d31351 0x1a0c1a249e78126 0x111622280b493d3 0x27ae03280610e69) (w 0xa4f6c5b30bd5 0x22924f7c6190c2e 0x27824f8c88106e2 0xdc40ed812f13b2)) (q (w 0x19441188a501a6 0x20ec0f9880913b3 0xe3c44089550336 0x62418e87b693e7) (w 0x17444ec84670582 0x147c0f982cd1012 0x183c1c7888112aa 0x20ec45a89f310a2))))) (q (q (q (q (w 0x208c0ed88a493b3 0x18b432e820513e7 0x14d403283ab0d36 0x276441d81f31012) (w 0xe041c784ad1102 0xeae4c4895503ce 0x190c4ecc6ff0cb5 0x12ec30088b893eb)) (q (w 0x14841c0845b12fa 0x273c2fd497d92aa 0x1864346837713be 0x39c25580030c2e) (w 0x1154032805700ba 0x195c35b812f0252 0x19dc314862d0c7e 0x16f44f288b90ce2))) (q (q (w 0x112443687e90b5a 0x2712316c19b01a6 0x1674118856907d6 0x11041e085cd047e) (w 0x1a341bb89df116a 0x1edc0d086170c32 0x1e5400188810e9a 0x17c07380eb05ce)) (q (w 0x6c02a806500ae 0xad425784ab06da 0x19bc4f0812f0252 0x18c4314863d0caa) (w 0x18b44be86bb0d7a 0xadc40488510336 0x20ec0f981f7059a 0x148428f81e703a6)))) (q (q (q (w 0x21b43f488af12aa 0x25f215bc0d30892 0x25fc45c83310c5a 0x14840f388cd0f6e) (w 0x20ec0f988090892 0x22d22e6c38112aa 0xd543078269130e 0x21443db831d06b2)) (q (w 0x185e0bf819b0312 0xcc445c84c30bd5 0x3ac16087b70606 0xb9c30b812901c6) (w 0x279415a85ad0b66 0x18f432a866f0e4a 0x1aec35f86310c56 0xc7c2fd461781a6))) (q (q (w 0x22e447b88510c33 0xadc30b897f0b9a 0x20ec0f9880913e6 0x223c2248823114a) (w 0x255429081e70702 0x117215bc3ab1312 0x18bc4f243ab81c6 0x7240e689e48b9b)) (q (w 0xade25682b68c2f 0x1a0c314c70b0c81 0x82a316c1290c57 0x11244bf420b83a6) (w 0x190647986b08c63 0x1ac642282cd105d 0x4b235fc0eb0f41 0x170c16048cd8c56))))))) (q (q (q (q (q (q (w 0x76c299820491e7 0x26ee13489ba92fb 0x271622e88f909e9 0x25f24fbc06512f9) (w 0x27e603289b11342 0x1fd2195c32b0c01 0x22d24fdc82703e6 0x146421085570b3a)) (q (w 0x1c8434986dd074a 0xdc429986310d76 0x202445288b913e6 0x17042fc888f1102) (w 0x27fe257879493fb 0x25861a8813712c2 0x13d44be80c112a1 0x1c54368865d13c2))) (q (q (w 0x1a6c34a870b0dae 0x14cc1b883a50d2e 0x4dc0d987948d37 0x14624a8c0c101ae) (w 0x155c500c6d70dca 0x9a422a85a10d6e 0x195c39182011186 0x1d344a889e10e2a)) (q (w 0x185434d84110846 0xdc429988b912c2 0x229425d85f513e6 0xc0c23688811012) (w 0x79c249810711e6 0x1441b5838103a6 0x255427985210a3e 0xadc16981f31046)))) (q (q (q (w 0x18c421089d092a3 0x258634a86bd074a 0x1a6c4d184c311ed 0x158c001842100b6) (w 0x1c3438486e90c3a 0xab434f86a3046a 0x129425585b70786 0x262c28c80c901b2)) (q (w 0x1c5433886df13c2 0x27cc1b8853312c2 0x223c4408809114a 0x17043f4886d115a) (w 0x79c4a8839907de 0xb4c028836b0702 0x255415b882303e6 0x102420189fc846b))) (q (q (w 0x8d42e884930732 0x147c028836b0702 0xb4c0f989550a42 0x63c3db4235856e) (w 0xc0c1988683068a 0x185432c86010e16 0x13cc19c827913be 0x6cc3d543ef8b06)) (q (w 0x12bc13d87950e9a 0x1aec3908655130e 0x79c1f788f70c62 0xfbe24d82d303a6) (w 0x1d343db827712dd 0x1eac0bf81b3033e 0x1c8433f84af0f2a 0x183c31888510d76))))) (q (q (q (q (w 0x74c1f788b513a2 0x1e521f7c49b05a6 0xdac42884af118e 0x1e522b1c49b05a6) (w 0x179427784af033e 0x1b0422e44ef89e6 0xb0432d80e30dfe 0x22e44e885f513be)) (q (w 0x1eac4ff45f58976 0x158c1f785f509de 0x17444478809114a 0x79c1c7838d0936) (w 0x14841b5838103a6 0xb4c0f9882312aa 0x20ec11a851f056e 0xade0608136846b))) (q (q (w 0xab211ac4ad0469 0xbe42f143ef9326 0xb8c18044ef8aba 0xc06043813c85c7) (w 0xd1a2aec49b05b6 0x9f439c456384ee 0x180607f88fe8beb 0x196c2f186ff0e31)) (q (w 0xbcc4b289df0b66 0x41c236461d8ab2 0x196e4d787fc8cb3 0x9b42f3871f0b19) (w 0xb4c41e469b8ade 0x1a8e44e84990ba2 0x126c2fc84090731 0x1aee1b585d108ca)))) (q (q (q (w 0x1aec16982db03f5 0x74c35185fb04be 0x97c2fd46a380a2 0x1aee02881d303f6) (w 0x9f422a86410689 0xc0c41c87390892 0x205a320c827105e 0x1d7236fc75b08f6)) (q (w 0x304320882f08f6 0x5fc00b80af017e 0x140c1b6837907d2 0xf8c46f84330782) (w 0x29c111822f05ca 0x1254272811f066a 0x10241cc85fb03a6 0x7bc16b820d0bf2))) (q (q (w 0x148428f820b0d76 0x8d4418805106d6 0x17e426e8830817f 0x265c11a8521017e) (w 0x9e444c40bf8a42 0xbcc0c3823f122e 0x211c3d6823103b6 0xc7c19883290ffe)) (q (w 0x97c18181d303e6 0x224c0698831112e 0x125447888191136 0x10241cc839b075e) (w 0x174423285fb0bf2 0x147c028836b017e 0x20f405fc2350a42 0x147c29082350d46)))))) (q (q (q (q (q (w 0x220c1b889f8841b 0x174423a8495114e 0xf9c4a981fe847f 0x168c2ce899904d2) (w 0x27dc44142e5887a 0x195c4ef88b705ca 0x34c15a86710e2a 0x22e445382f303b6)) (q (w 0xb3442988b30b92 0x7cc4058825047e 0x2fc3ba889d041a 0x147c1c081e70d46) (w 0x229a05fc2350a42 0x22dc0f3880b0c3a 0x22e430888530c1a 0x83605f8235113a))) (q (q (w 0x209410681f31079 0x206430e8892841b 0x180c44c889b03ce 0x181411a8607108e) (w 0xd1a11fc0bf041a 0x6441a342e58c5a 0x12dc3c5433585ee 0xf8e0cf855c875f)) (q (w 0x8fc3ff81f31061 0x8d405f820d0c0a 0x133c18685ea817f 0xb4c07f82c0841b) (w 0xf9e2db8512847f 0x19e437083e98562 0x1c7438b868b0e16 0x18b6032820688cb)))) (q (q (q (w 0x1642320c9210b19 0x1406f46718e3e 0x1c00281188cf3 0x1aee15f880c8d47) (w 0xd6412e823b0541 0x253437046e986b6 0x231e28c85e30f57 0x11aa46fc4db08d5)) (q (w 0x434237492189aa 0x19402f8740929b 0x254e25b877e92a3 0xbfc11849559046) (w 0x13942fe496185fa 0xd7411e815c9317 0x263c22a423d837a 0x3ac48387a2932f))) (q (q (w 0x6f41ae490781c6 0x13c02882c29347 0x27862058580935f 0x1bea4fbc48d0ba1) (w 0x1bdc2c849f98e16 0x280e023813a93fb 0xd6c1ae831b12c1 0x8c44b0898c940b)) (q (w 0x26365028291050a 0x1642370c70b0dc1 0x24bc28843a18742 0xd7414883208e17) (w 0x11e422a4a0786b2 0x28261cd84491372 0x1e9a505c4df0a01 0x135427e4a0d820e))))) (q (q (q (q (w 0x1f603e8966941f 0x14aa508c5590bc5 0x79c509c56b0702 0x285e23c8816942b) (w 0xc7c2fd851d057d 0xdc42ac88c68a3b 0x22e426787b6918f 0x280435b4a19911e)) (q (w 0x147c16146b78ab2 0x2806083851f88de 0x117c0f380e30585 0x1c7e38f85929437) (w 0x1b8a50ec5af0bd5 0x8c09b46e38dfe 0x14dc2e84a1f8276 0x1a5a511c60d1443))) (q (q (w 0xeb42c9869793f2 0xd6a4fcc063084a 0xa3c1904a2584b2 0x8c2513c35906ba) (w 0xd7418a831b0522 0xe04293429186b2 0x28ae0fb82be9453 0x28b62ab836d07d9)) (q (w 0x2302517c3150461 0xc7c15f4a3192da 0x238612d88e09467 0xeb251ac0490a4d) (w 0x9742fd4a37884a 0xa51cc31906b6 0x18c1d646258c4a 0x28f618183589477)))) (q (q (q (w 0x28fe18d8a25057d 0x5f2520c1f90585 0x16f41064a438146 0xcbe1978932948b) (w 0x11b2499c261057d 0x140904a4789ba 0x9dc3a54a49800e 0x1a2c3444a4b84f2)) (q (w 0xd0e39483430d13 0x117a526c4250b25 0x25b6267820d12da 0x1dc2527c5bd0ba6) (w 0x22d2528c72b04f6 0x2aa529c74d04f6 0x1d1a025c0470096 0x46a055c8a304f6))) (q (q (w 0x28aa006c11f001a 0x1adc22a411b865a 0x1ade23c88c0823f 0x83252ac27b109d) (w 0x16f418685d30686 0x296629e85d094af 0x193252dc5d3118d 0x1264511464d8d16)) (q (w 0x297650085d08d17 0x146e235851b0bf1 0x83248cc4951231 0x25ec347420d8ba6) (w 0x24d2347c3770786 0x17f249ac20d061a 0xcae2bb832b0666 0xcce3c984b71169)))))))) (q (q (q (q (q (q (q (w 0xe624bdc4cf117d 0xda41bd439986d6 0xdfe1b4837e86f7 0x7ea1bec36906f9) (w 0x15542c041fb83a6 0x159e2a985668b03 0x7922b4c5530ad1 0x74447041e583a2)) (q (w 0x27862aa89e091c3 0x158248cc60d1231 0x72c0f545618a96 0xa9e0e682a683d7) (w 0xe221bbc36106ed 0x15342ba438986c6 0x15ce2a685728aeb 0x19a2282c54f0a09))) (q (q (w 0x1cc4a44669821e 0x252e3f7894a9293 0x270a318c4770c61 0x16f410649c38912) (w 0x25ee2de897a841b 0x296a0d6c1ad144d 0x13341fd4a278a5e 0x27e613d89f887f7)) (q (w 0x24d2463c52f118d 0x188c00149358b7a 0x186e30d80028c47 0x87a001c6210005) (w 0x199410f46218cc2 0x8de3358236843f 0xf0a153c66d054d 0x1a841e146618d3e)))) (q (q (q (w 0x19ae35283c28ccb 0xf0a336c6a70785 0x1aac20043c38d52 0x141636d85048803) (w 0x192a2ddc7070b75 0x1c84200464b8e42 0x16ee38a85ba8803 0x191211bc6ff046d)) (q (w 0x1c3433046458dae 0x186e387861a8cc3 0x1992310c70f0c41 0x1c2431a46658e1e) (w 0x194638486508c6b 0x1412348c7090d21 0x1bc400145058e12 0x87e378821e8007))) (q (q (w 0x188a335c6f10cd5 0x1b2c33646238d96 0x192633e86488cdb 0x5a33ec867002d) (w 0xda400b43cd879a 0x1a7e3e5801686d3 0x5a350c865002d 0xdac00b435f86be)) (q (w 0xf1e1e3801686d7 0x5a1e9c3d3002d 0x218c00b46a58ff2 0x1aa642b80168d4f) (w 0x5a355c841002d 0x21cc00b46cb90de 0x1b6e43580168daf 0x5a378c85b002d))))) (q (q (q (q (w 0x1d8c00b46ff9056 0x1c2642f80168e0f 0x5a386c813002d 0x1e1c00b470f8e7e) (w 0x5600a83d6802f 0xf5a005c00b07ad 0x1f8c33e40118022 0x19f60e3869e87af)) (q (w 0xd7a34fc7e10d41 0xb24334435f8f9a 0x14160e785048cd3 0x1a9a350c7bd0d49) (w 0x1f4435446a58fba 0x1aa63e486aa8d4f 0x1b5a355c7eb0d95 0x1f9c36d46cb8fde))) (q (q (w 0x1b6e3ea86f08daf 0x1c1a378c7c50dfd 0x1f6438446ff8eae 0x1c263e0870c8e0f) (w 0x5a386c7330e1d 0x16f41fd40178ef6 0x1c3e0c788fa87f7 0x8f238ac53513f1)) (q (w 0x76c1f4423d85fe 0x40c07c86a887d3 0x1cce0ed85188e43 0x1cfe0ed89110559) (w 0x1d8e17882f30f29 0x1e1e15282a312ed 0x1cfe49388cb0e7d 0x1f2608180f906d1)))) (q (q (q (w 0x27cc44080630411 0x1b841f382ac8f97 0x178c38e87170c5e 0xf9e0ed85310ab2) (w 0x1fe626b84e10021 0x84c409c23903c9 0x20ae0fa85411292 0x210613e85591499)) (q (w 0x117422583850c3d 0xc3441e485788be 0x1f241b583bc90b7 0x1dfa3e4c0f90206) (w 0x1a8242fc2f305ee 0x1c22431c10301f2 0x1492432c10301f2 0x1b8c289486783e6))) (q (q (w 0xf9c15685af0cea 0x21ae2ac81db0a62 0xd64141828f145d 0x16cc435486f86ba) (w 0x38c23743e787ce 0x23ee21083ac90e7 0x249c4808947055d 0x251e0f382009223)) (q (w 0x252614782830461 0xf0a25fc4bf1285 0xd1a20fc417083e 0x15342c6494384f2) (w 0x72410049778a96 0x191c38149f98396 0x3d4001863a945f 0x3d618e82c08007)))))) (q (q (q (q (q (w 0x18ee41e83250f41 0x18ec18e831f0f71 0x31407281288c77 0x296e2b58590949b) (w 0x163a52fc6970759 0x54354458f945e 0xeb2517c00b0022 0x2d2530c06506e2)) (q (w 0x17aa531c09300f2 0x3a4096430f861e 0x144c3ed4a6580ae 0x11aa533c1c9039e) (w 0x4543654a69871e 0x21b42ac851094d7 0x29b61b0836710c2 0x152c2a885e31159))) (q (q (w 0x29c62e98a1094df 0x17a2539c4ad0fd1 0x1462126c24d049e 0x434355401d803a) (w 0x724102424f822a 0x3440974a758396 0x77400e4a7780ba 0x15442a685e6803b)) (q (w 0x29ee1c7852294f3 0x179a53ec3310f6d 0x131e26384f507ea 0x29fe2ed85070e09) (w 0xda24e3c9c70bc5 0x4435240318062 0x822540c00b002a 0x822541c1dd00ba)))) (q (q (q (w 0x2a1e0978a8593ea 0x28ba018c1d10061 0x1bbc2b94a2f909a 0x152c2a785108ddf) (w 0x19b437585609513 0x9ac13886668ac3 0x15ec0fb85248dd7 0x2c00886da9517)) (q (w 0xeb2546c88b002a 0x17b24b9c4f512e6 0x19ec1894a8f8ae6 0x19ee4b482068627) (w 0xe461c8811508dd 0x1bb418385d9151d 0xd02376c665124a 0x4ba547c6290d06))) (q (q (w 0x169c2f6462b8c56 0xd1448a85ed8bde 0x2a463238a768bdf 0x2a4e32186990759) (w 0x17e23d5c7ab0a21 0x2a5e3018a958aee 0x187a54cc62b0689 0x29365328a4d14ee)) (q (w 0xcf24cdc99b0681 0x278c28a433d92d2 0x25a60e481cf14ea 0x2722439c38110e5) (w 0x27d409649c98a6a 0x22f427a49e3840e 0x4436b48bd825e 0xf024fac8ab002a))))) (q (q (q (q (w 0xd1a1bcc43706f2 0x1b41df4a658e26 0xf841bf83bc94eb 0x148c13081fa87c3) (w 0x18a44f44a9b8a4e 0x1e603c837893d3 0xde60368441077d 0x2a761df80270771)) (q (w 0x295254fc37f0771 0x238c2f44a5584ee 0x2a8e2e985e69543 0x4a2552c275068d) (w 0x139c2354aa78c7e 0x148c05f852489cf 0xbcc2f14aa98bca 0x102423483989557))) (q (q (w 0x2f40a54469809e 0x2ab62bb86188297 0x150c557c60f0ba1 0x17441db85029563) (w 0x15642e98640876f 0x109452f88408c83 0x123c080890c94bf 0x28d60238a349567)) (q (w 0xb0a55ac51d0ba1 0x41c2374ab7846a 0x2aee21385929573 0x28e617f8a3912c1) (w 0x2af609b80450279 0xdde4f7868d06ed 0xd52346c4bb0bf9 0x234435b4abf85fe)))) (q (q (q (w 0x148c11a85249583 0x2b161c086309587 0x117a2bfc57f0bf5 0x1d409a4ac791a2) (w 0x16f445f4ac981ba 0x24ce13289329597 0x2b36084810f0d41 0x1c3c36685b1158d)) (q (w 0x28ca387c5bd09ea 0x25244d24ac783ee 0x9a42c64acf85fa 0xfec2004ad18ad6) (w 0x238c468856d0706 0x12441c783b887f7 0x6b656781ac8803 0x1692567caa10e21))) (q (q (w 0x125452c4ad3887a 0x1c2e385845495ab 0x55a56bc62708a9 0xf9a0b7c16b02de) (w 0x184427e4ad985e6 0x2b76256886c95b7 0x259a56fc51b0ba1 0x34c22a496780f6)) (q (w 0x2b8e49482ae95c3 0x13e205ec0bd022d 0x235a572c43d0916 0xe3c1de4ae78136) (w 0x2a7e54e8a9e95d3 0x260e1b383611305 0x4da575c62f0dcd 0x2bb616c84990386))))))) (q (q (q (q (q (q (w 0x2bbe382866f055d 0x4da486c48d1219 0xd12578c2d9036a 0x6dc27e4af384ee) (w 0xb6430885d095eb 0x183427c4af78932 0x2bee0d7850095f3 0x11ba57ec39708d5)) (q (w 0x11ba57fc04d0922 0xe5c293804d091a 0x2c0e0d284fc9603 0xf82582c56b0a51) (w 0x1429e8393146a 0xd841b28ae0946b 0x128625084fc95c3 0xd6a583c1870681))) (q (q (w 0x1152584c20f04be 0xbd44ce4ae395c6 0x2c2e0db8502933b 0x21a257dc4e515f5) (w 0x14fc2e84b0d8a8a 0x2c4613c8590961f 0x2c4e29e82d90ba1 0x29b258ac2f30559)) (q (w 0x149a58bc8610a62 0x14f41c78a9b15fe 0x2c660f982c295ff 0xf0258dc829020e) (w 0x7cc1094b1d887a 0x40c038813a963f 0x2c8608382c080e3 0x21a430e8b1b0fed)))) (q (q (q (w 0x174457b860d107e 0x217424c886d10c2 0xb0c0f3881115ba 0x147c41482d3020e) (w 0x2b7442e849905a6 0x4ea58dc829020e 0x1e1442a81b7076e 0xd9422a84b708f2)) (q (w 0xb4c436849906c2 0x2c343fb43659052 0x14b4430898314da 0x4dc0db8784876f) (w 0xb4c1b280c101ae 0xea21b2c4991052 0x1f402a885508f2 0xd841b181b7027a))) (q (q (w 0xd7c25b878501ba 0x24e41b2810301f2 0x16fc1db86e5133e 0x217443684990a5a) (w 0x216441482d315ba 0x21521b2c8111636 0x1fdc07f88ed010e 0x29b458b87a50a5e)) (q (w 0x1c5c47186e1041a 0xbcc2e98a110e22 0x181441f886910e2 0xd942e88af70c1a) (w 0x21b458d88591022 0x218441482d30932 0xf021b2cadd10ba 0xbc09c43b7810e))))) (q (q (q (q (w 0x12455c4027804e 0xafc12d89e08f0b 0x7cc10a89030a4a 0x21c09d4859810e) (w 0x4ea536c4971307 0x1fc1094ab982fe 0x11e44474add8a82 0x2840294b0d9102)) (q (w 0x9742c04053872e 0x246e13f891a84bb 0x7be0f782810429 0xa061ef849f0785) (w 0x189258bc2d111f9 0x1bfa58dc0c901b2 0x1dbc0058011002a 0x10ac21980109647))) (q (q (w 0x2c9e1708230964b 0x27d6455800b13e9 0x13d23c3c787055d 0x842594c423031a) (w 0x1de03b81e30516 0x846083848f08e1 0x182c145ca3906b1 0x2c52238c2cb063e)) (q (w 0x1f0a51cc1c9039a 0x12cc3bc4b15820e 0x2cae53987d68967 0x264c51c4b2d8c22) (w 0x1f0a4c9c7bf05e6 0xbc43df4b2f85a6 0x1eea598c689068e 0x9f413c87310102)))) (q (q (q (w 0xbcc49b8a389667 0x28443ed49378f7e 0x1de417b8b310e3a 0x4dc599817f036e) (w 0x1fb42e98b2f0272 0x183430287e50fd2 0x1f1c53987d70932 0x1efa17bc0c1165a)) (q (w 0x1d43984a7385e6 0x1e6433e89350316 0x41c07f80f90fa6 0x11430287ed0f86) (w 0x19f607f87c2808b 0x63c49b4b318f32 0x19f43cc80450fae 0x29cc1a040458fd2))) (q (q (w 0xc3452287290d12 0x2c543e985d3031e 0x1fa43eb87ed1662 0x2ccc3f2860d0c06) (w 0x11659687c7008a 0x1fa449bca390f7d 0x2c5651c87e894e7 0x9f439881b30965)) (q (w 0x181430187d70fca 0x1a0410683470fda 0xbcc337892711c6 0x41c3e987e91472) (w 0x11409e817f0f86 0x1f1c33e8799165e 0x12645954045965a 0x30417b87bf008a)))))) (q (q (q (q (q (w 0xbde0f982be808b 0x2a62259ca8f0251 0x2ba33ec05f04ee 0x8fa057c0b302aa) (w 0xdc428a41558606 0xb0a547c1cf0392 0x27e254cc1f10206 0x60c1a04b2f84f6)) (q (w 0x243e487845e9663 0x4ea599c05f025d 0x6a41ac4b358f0a 0x14e0358052966f) (w 0x299a035c65713f1 0x1cc24fcc7db0ab2 0x102c1cc4b3980be 0x1bc09a4b3b8a4a))) (q (q (w 0x15643f24b3d8206 0x14b42a287db14ce 0x2d0625687d6967f 0x15dc5544b4395ee) (w 0x2d1e0e18b40968b 0x1f943ed8a270f9d 0x11c429b85490fda 0x71c25687d715ee)) (q (w 0x2d1c3e181c90fbe 0x2cfa238c4b70ef2 0x1f5c3828af70dba 0x73c0e684ad0bbe) (w 0xa2a238c44908e2 0x71c2e987ed063e 0x16ec035428b8fbe 0x184450282690516)))) (q (q (q (w 0x12dc3bc84ad0fae 0x1f7c0e381cd168e 0x1f0c1698449039e 0x2d0c29684710f76) (w 0x1eec4b287da80d7 0x174429b853f0fca 0x1efc17981cd0396 0xa2c24c8b408517)) (q (w 0x1ac3e387c305a6 0x1c143888a108517 0x18343f687e50ba6 0x11c60e781cd0c0a) (w 0x1efc17984491682 0x1f6c145806b0f8e 0x1f942968b4480d7 0x177c2ed886b14ce))) (q (q (w 0x1c1437185d30fda 0x73430b866f0cea 0xa2e3ed87bf039e 0x184423882f30f8d) (w 0x177428b44718f7e 0x18bc38286e30566 0x115435c86af0d6a 0x1efc0e781c9039a)) (q (w 0x16ee0f98a328567 0x2d0423884950ba1 0xb4415983710f9e 0x1f6c14587bb0a7e) (w 0x11ec3df80d30892 0x1ae3e1806b0eaa 0x1f6a145c4970601 0x1d52159c7cf151e))))) (q (q (q (q (w 0x73430b82b1008a 0x1fa2022c7bf0392 0xb5459b406b80d6 0x101620285028603) (w 0x131c1f885b112fd 0x80c59c87548bb7 0xd6413481330372 0x12dc3bc896106ae)) (q (w 0x14c44fc86e70cbe 0x1f6c0f985d10f76 0x72c16082bf0a3a 0x2b1c0e487df038e) (w 0x1f0c30382cd063e 0x1fa403585bd0fda 0x4cc55687e48267 0x16f43f687c30c0e))) (q (q (w 0x14dc5a2413380d6 0x1c743178936838f 0x1f6c3f482f31422 0x4cc3e385a70f7e) (w 0x16f43f681c70fca 0x13745a0406b80d6 0x1f4c4c983030bfa 0x1f0a099c7e900d6)) (q (w 0x291c2e885fd0572 0x1ac3e9848d09ba 0x1e6424984ea8407 0x4cc0cd818f0eaa) (w 0x1ac3e982030fae 0x2a3c57589368267 0x1f6c29685430f9e 0x180c09943578fd2)))) (q (q (q (w 0x14cc547413386ae 0x2b4c4a7850289d7 0x13ac3e7843d0bbb 0x12342e882d10f76) (w 0x1f0c25685570fae 0x1b8c340871d0bc6 0x28e433a89270c5e 0xbcc3ed806b0fa6)) (q (w 0x1fb42e983570f7e 0x2d02099c7e90266 0x4ce3f481330c1a 0xb5c2e8848d1655) (w 0x183c03587d30a8a 0x25a21abc1330f8e 0x1f3c1b8853300ca 0x124c24887db0eaa))) (q (q (w 0x183c03587d30ba2 0xd5c3dd81330f8e 0xd5c16687c286af 0x1efa099c1330f8e) (w 0x14dc09943578c2e 0x72c4ef87da8267 0x276409987e50f7e 0x11c410144eb8cea)) (q (w 0x169c2e987d70fda 0x145c2f184ad089e 0x1f6c3f4855905e6 0x4cc3f281cf0392) (w 0x1c7433a86e30f7e 0x152415941cf8c5e 0x14bc54742038a5a 0x73a159c1330fca))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c27587bb0406 0xacc3e741cf8cea 0x1f4c2e884910fb6 0xb5c1018b2d00d6) (w 0x73c3e386750dc6 0x1fa429889f880d7 0x1b8c09987e50fb6 0x1ae03587bb0cea)) (q (w 0x1ac1ab4045808a 0x80e0358a72839f 0x9a439881bf06b9 0xab41008b2f05ce) (w 0x1b9c32f853f0f76 0x72c16c87e913f2 0x4cc3f281c9039a 0x114296806b0f7e))) (q (q (w 0x1d52022c2030f8e 0x116035804506ae 0x73c3aa8af71655 0x2c543e34045808a) (w 0x1163df806b008a 0xf1a035c4431415 0xd943b041338f0a 0x72e1b385048393)) (q (w 0x14a0e6cae10391 0x14ec0f740538222 0x7be2a58280839f 0x2102100c2cf1679) (w 0x1441542038a5e 0xab62998a608503 0x19f2159c27f1611 0x14bc52f4357832e)))) (q (q (q (w 0xd9e26683fa86cb 0x1c3a1fdc5bd121d 0x1404744718986 0x1cc140408d811a) (w 0xa0624382ac811f 0xf82156c41506cd 0xf0a1b3c3bd005e 0x1d92275c4a50956)) (q (w 0x17e2282c95112ea 0xac228bc57d09c2 0x1141bb457d83c2 0x177e49482b486ef) (w 0x13aa2fcc43f0a05 0x185e02284551636 0x19f622580e708c1 0x1c3e1588aeb0a29))) (q (q (w 0x1cc609488d91181 0x84a3aac8a11501 0x134a0f8c06f03e2 0x15d2269c6650d92) (w 0x25243a0457584a6 0x1996210842710fa 0x13f2364c2cf1631 0x10e427f4405880a)) (q (w 0xc96192898a8ec3 0xfa22ddc2c90b75 0x65c55247799196 0x98c1218b268f33) (w 0x5e448e815702b2 0x98e33885ec8487 0x19c62eb84cb0bcd 0x11426584cd1249))))) (q (q (q (q (w 0x1c74344833e8f77 0x1f0e15188ce8f7f 0x1f1e21d84310015 0x27ba3e7c3db09e9) (w 0x11430d47d3808a 0x189602286248c37 0x188a30fc0450c3d 0x1143334623808a)) (q (w 0xffe02283fe8ccf 0x1882331c0450cc5 0x11410f4621808a 0x1f5e0228856843f) (w 0x1bb2001c0450005 0x11449246ed808a 0x1bae02286ea8fb7 0x1e1a3efc0451499))) (q (q (w 0x11458d4787808a 0x1f961868b06808b 0xabc3f4c5ad13d9 0x15ac29f8ac28fdb) (w 0x20ae18684c90bda 0x13243f4818f1329 0x41c09c4841861a 0xf43124857810e)) (q (w 0x53c063816102c6 0xf40b140c781aa 0x324022813f02c2 0xfd41e18649018e) (w 0x192c2a684f50f9e 0xf634386d50cfe 0x202441d82db10ad 0x223c45280c103b6)))) (q (q (q (w 0x11d43b9895908ee 0xc3426488bf01a6 0x63c3f483ef1082 0x732063c30d0992) (w 0xd04340803d1202 0x17ac2ec8841018e 0xc342f6818f097e 0x41c36440c78992)) (q (w 0x4fe069899481ab 0x16242c285111149 0xf410c821b0dda 0x1f3c256845307ea) (w 0x232c36a84a509ea 0xd044ca86810d0e 0x7242d485ed0a9a 0x13243f480c7027e))) (q (q (w 0x21e201ec30d031e 0x31e4af81db0906 0xfbc063853d1585 0x1fa42b5803d1056) (w 0x63c264830d0bda 0x15240438216807b 0x2204211874c818f 0x1ca43448340827f)) (q (w 0xf60c7830d007a 0x53e03387d30c65 0x16420b0c42104c5 0x4438341638842) (w 0x86644b80150016 0xe9210dc6250785 0x114e20983ef8706 0xac2241c9611345)))))) (q (q (q (q (q (w 0x9410744bf83b6 0x121c3fd4025842a 0x91c122815c8b0b 0x14a40e989be8b13) (w 0x192623d88c08c67 0x1cc2079c61b01e5 0xb0230dc18701d6 0x3ac22f464b85a2)) (q (w 0x22cc3d985bd099e 0x234441b831f063a 0xdc445046ed8d5e 0x2c8c06986ed08aa) (w 0xf2c24a849910fa 0x112423a83d507a2 0x15542e28ac28f67 0x12343d9888a8f9f))) (q (q (w 0x1ece40f87cf112e 0x37406d804f07ad 0x14ac3b7813d0276 0x1e440f3805500ca) (w 0x197c25b89870412 0xdc40ed87330dce 0x22ac43e88050ab2 0x14dc29e853f115e)) (q (w 0x1ecc2e887550a5a 0xf2c2aa8269103e 0xd341a583d507a2 0x1241cc434b869e) (w 0xd360ed82088093 0x155429280510a45 0x272c348838880a3 0x4ec05d813c869f)))) (q (q (q (w 0xf5e069812a8713 0x82a348c6070bf5 0x1494105c5d1059a 0x1ece2aa8a350a7a) (w 0x1f3e10381e7057d 0x225c30881c50a05 0x1c0c2c984110cca 0x8bc3f182690cbe)) (q (w 0x89429f82a10a5a 0x14dc45585590456 0xf441e583d50eaa 0x20dc16688af0f9e) (w 0x194296834b04d2 0x1f3e43e853f100a 0x19941ac81c5112d 0x1564508859305ce))) (q (q (w 0x8bc3f182690ba6 0x1c0c32b88d50696 0x76c40f422f8cbe 0x172c457822f0412) (w 0xa8403287cf0b9e 0x14fc4558755100a 0x894134852d0a6e 0xf541e883cb0456)) (q (w 0x15541a586911166 0x1234105422f90fa 0x2b0c1cc88970c22 0x8bc292852300a2) (w 0x1eca028c3d10aaa 0x2b0c44b8611092a 0x1462aa80510a7a 0x82e16383810755))))) (q (q (q (q (w 0xf441e580511645 0x2b0c10c405187aa 0xf9c40f422f95ee 0x18441ac88af05ce) (w 0x12b410c43ab85b2 0x6fc45783ab0b9f 0x22ac1508755100a 0x89411785370a7e)) (q (w 0x1441a5822b0aaa 0x1461e583d107aa 0xf441e58555045d 0x14f457b41bf87aa) (w 0xd2e0268a02845f 0x18341d5c4430b39 0x154c2aa8ac3112e 0x144112829f053a))) (q (q (w 0x89414f85370456 0x2b0a028c0510456 0x155443342258aaa 0x123424a83988457) (w 0x20dc29f822a853b 0x3fc476405180a2 0xcfa14fc087092e 0x20c1df43cb920a)) (q (w 0xf46198898a877f 0x79c457861d1141 0x2014166884d103e 0x1442cf88ab05a2) (w 0x155429285530aaa 0x1676561889687ab 0x20da30ec4ad115d 0x1bb41ad43d587aa)))) (q (q (q (w 0xdc43c88455037a 0x207c45084b701a6 0x123443e888b0892 0x22bc1128897092a) (w 0x11d402881bf0ede 0x20120dfc3d50ba2 0x213417983e70456 0x22ac450881f037e)) (q (w 0x154c2aa80510b3e 0x16720dfc837115e 0xf560df85550c22 0x2012115c22b106d) (w 0x1834455822b07ce 0x225c40f82f3037e 0xf5442688af044a 0x186441b41bf9142))) (q (q (w 0xd741738a271166 0x76c25b8791037a 0x14dc402887d1156 0x1442aa853f0a7a) (w 0x225c30888af037e 0x146450881f0c3a 0x89624380d31221 0x8ae28889dd0749)) (q (w 0xf560df853f1009 0x154e0df85371155 0x207a2aac62b068d 0x154c45088af15b2) (w 0x171c028884d07aa 0xdc44884051837e 0x9c410441bf81a6 0x13344e543d583b2))))))) (q (q (q (q (q (q (w 0x167603283ac8aa7 0x107e27a84a7083d 0x129e07380ed0c49 0x178a2cfc05d0c3d) (w 0x1f6c2e3c5d505da 0x19961ed85928c3b 0x1a4618583070ccd 0x4aa376c19d15e5)) (q (w 0x16423b7c05701da 0x2a8a1f9c3fd07e6 0x1e46266845b07f2 0x12e633586c70971) (w 0x139419886090bfd 0x12a41e145ff8aee 0x157c2f146098c4a 0x82412581ea8cd7))) (q (q (w 0x17c10446c7840a 0x1f3e02182048f67 0x1eb22eac5d50bc5 0xdda3f1c1a3037a) (w 0x1a3a402c01b073e 0x4ac1fb801b073e 0xf74324849f08c2 0xad21cfc44908aa)) (q (w 0xa9a1fbc1db05e2 0xe0c1e142a78c46 0x3b407384a706ee 0x77c15a481f86c6) (w 0xbd4335482b85de 0x14e421e83b88cd7 0x210617585d4906f 0x86e1b983830435)))) (q (q (q (w 0xdce165831f0581 0x8c2426c1f90a4d 0xb0c18a831b03a6 0x1c1242bc0510582) (w 0x162a435c5510a9e 0xad22c5c3f107f2 0xc3a43ec1d705de 0x175c1e1430f8bb2)) (q (w 0x222e1f884f48bb3 0x198a44bc2cb026d 0x272a136c27304da 0x198a450c4b50952) (w 0x86a182c3050612 0x1dda184c36f070a 0xec3e7436f8356 0xfc01b82048f9f))) (q (q (w 0x199201fc7cf08c2 0xfcc24f84b907be 0xaa6154870487e7 0x17f225cc1d3057d) (w 0x16c1d44665863e 0x40c3554705870a 0x22ae13b872a8f9f 0x8c218cc0510631)) (q (w 0x144190423180a2 0x22be02889a48643 0x2662459c05112c1 0x14450248cf80a2) (w 0x24160288a0691b3 0x2382195c0510655 0x14419748e180a2 0xa460288290865f))))) (q (q (q (q (w 0x21ba005c0510015 0x144008486f80a2 0x5602880148023 0x26323fcc0510ff1) (w 0x1440d6490f80a2 0x246e028891a835b 0x1f1a48ec0511649 0x14412147c780a2)) (q (w 0x120e02884828487 0x3ca028c0510c65 0x1aaa05cc1c90172 0x70c3c540f381ee) (w 0x2c3844633836a 0x24a613c8592924b 0x24de00580150de1 0x252624b808311d9))) (q (q (w 0x2c4a7c0150d55 0x10ae219842b123a 0x1f8c3c581b10eed 0x5400889248fc7) (w 0xd74144831892a3 0x246c1aa495986b2 0x246c1ad495f8642 0xc5448d43198632)) (q (w 0x1d724b0c35d06b2 0x1e7a4b2c80d01a6 0x253a4b4c75301a6 0x199a4a7c00b0022) (w 0x20624bac2e905de 0xa2a4c5c76901a6 0x1dde3bb87890356 0x26363b880d31041)))) (q (q (q (w 0x26a43a880d70eb5 0x206c069876a9327 0x24fc1b7878a9333 0x10441348a5a86df) (w 0x150446280250a52 0x151c10a48c583e6 0x156428c49a38532 0xbf417f8318934b)) (q (w 0x19a18cc60b12b2 0x6141b883750076 0x4a41cf84610256 0x2284269863501d6) (w 0x115425a84ad093e 0x37438340678892 0x11422a449f81b6 0x6940de87a28c6b))) (q (q (w 0x1e0418c882692b3 0x1e0a4dfc7c50fe6 0x271a4eec1c3036e 0xc9c11849ed94fe) (w 0x252c09d432d865a 0x244c4418967010e 0x27be1448abe9227 0x5a05cc0d90171)) (q (w 0x27e600580150022 0x20c441381bd137d 0x754289414d829a 0x90e0a08242937f) (w 0x20ea501c4110759 0x5343c047cf8f9e 0x241c31d82c0829b 0x1cb231dc0eb01c6)))))) (q (q (q (q (q (w 0x24da483c1b70382 0xc5411849378022 0x50e0a1895e940b 0x257e1aa828902b2) (w 0x281e03780fd0269 0xc82121c0f70485 0xc06180835d0512 0x1c218dc31b1409)) (q (w 0x43c3834321892e 0x34431244978212 0xdc41cf4a05818a 0x15bc2f4439f88aa) (w 0x20c4145882c9417 0x1a9c00982429467 0xde01b83a88487 0x3fc09a807b0485))) (q (q (w 0xb3c14587770f52 0x2540f242018402 0xa2e309890e8487 0x184e19689b30461) (w 0x16323bbc24d067d 0x1fc46249b38ade 0x207e40f845a918b 0x236413fc27f1165)) (q (w 0x126409b496192c2 0x3fc0d581369473 0x5b404c8156949b 0x42438482bf065a) (w 0x2cec2934099821e 0x149252fc53f14b7 0x259c4324a6193c2 0x149a533c1b70932)))) (q (q (q (w 0x14fc539ca5f135e 0x23f253fc4570736 0xaf453f4a81892a 0x181454088150bfa) (w 0x28e60db8a38857b 0xaf641282bd1631 0x1aaa2c8c6d30b21 0x208a369c10301f2)) (q (w 0x2a3e40c8a7f895a 0x240a552c1c71041 0x18444b04aad8702 0x2b1e5478abf837a) (w 0xd92570c0eb149d 0x2a02575c37100c2 0x5a404c4b078c0a 0x208c35d8a4f0f3e))) (q (q (w 0x26607187c10892 0x2b760f18add14bd 0xaf4584c4ad1031 0x1aec29f85250bee) (w 0x7cc04c88251046 0xcb456e80de8133 0x293c3cf80ff021e 0x1f0422b88230d76)) (q (w 0x26422480bb01c6 0xdac06e8118857b 0xcc429f8903135e 0x2ec3e084570d76) (w 0x7cc04c82bd104a 0x126c4c140998586 0x25540f98098857b 0x203c3e08ac68133))))) (q (q (q (q (w 0x4ea04cc09912aa 0x12dc3bf81b714ce 0x206440a80871046 0x11d423b84790dbe) (w 0x26616884570132 0x268a2fbc8e71421 0x15ec29246bb810a 0x51e0a3823091cf)) (q (w 0x29124c1c4430a05 0x3dc37849a39462 0x151430685d09463 0x1ec03786aa94cf) (w 0x1a9407b87ae958f 0x3de3d78a07026e 0xf14201837f0781 0x1bc52f4a0787c2))) (q (q (w 0x297c00281e495bb 0x2c5610982150472 0x114a04cc0991019 0x1cda58dc2ad0d26) (w 0x27a40964b25835a 0x2a4e549812c93d3 0x23f2593c49914cd 0x7cc5394b2b8936)) (q (w 0xd6c12f88e694e7 0x2aaa473c1bd1166 0x18bc46a82b50a1e 0x2cb617986c50d7a) (w 0x1184266803b069d 0x18fc35e812b0c92 0xc2c3bb4b2f8892 0x20ac0f087870eef)))) (q (q (q (w 0x1c8c35c862f056a 0x2cde22a89110d02 0x162c1c280c90c11 0x1acc37e846108aa) (w 0x1c4438b871911a2 0xdc44638a1103c2 0x231e2248559096a 0x11842c583850c11)) (q (w 0x1b7446588d10df2 0x1c2c28880c901b2 0xdc425a88c70b5e 0x19a304c5590892) (w 0x24e423088c10b16 0x19dc46886fd0c8a 0x19e157866f0cea 0x134a36ec4110b25))) (q (q (w 0x118446081870b16 0x191c46886fd0252 0x112438e87110e32 0x2aac2d9806689a7) (w 0xbcc0fe844909a6 0x26425484b501a6 0xf0c2b8858c80cf 0x77c3c384a704de)) (q (w 0x119431786fd03c2 0x77e076871d0e32 0x293a463cad10a49 0x1e4c3da8a3901c6) (w 0x112406080d7149a 0x1bc36b4ad18932 0x3fc526813b01b6 0x115259cc1b712ce)))))))) (q (q (q (q (q (q (q (w 0x38c4808a6d1382 0x1ed45228a4f0e46 0x12dc3c981b71672 0x20e424c844915a2) (w 0x6dc48949c1916e 0x80259cc79715a3 0x18244608a330976 0x2641b7813701c6)) (q (w 0x48c0e4849909e6 0x806508871111a2 0x157407186091105 0x29143cb81b71472) (w 0x12dc09181c90402 0xbcc508871111c6 0x9bc4d942018132 0x1f6c1c3845a86df))) (q (q (w 0xa8c1b787870f76 0xdc459c8387855e 0x115441584a903c2 0x80406084b508ca) (w 0x18bc46886b30dfa 0x1c7438887170e32 0x27042ac8a11096e 0x26417984f30892)) (q (w 0x1c2a100c1230392 0x252c1b881370182 0x1e5c0db89671226 0x174c45b8559096e) (w 0x112424c82010b5e 0x164095420189e6 0x2cdc31f805981da 0x244e2248371037e)))) (q (q (q (w 0x12a425a8911165d 0x191402a812a9367 0xad41c08677077a 0xdb4596850f08c2) (w 0x174c48984491366 0x2c6441c49c185e6 0x12542a489c101c6 0x22dc2e9891310fe)) (q (w 0x26417988690c0a 0x38c58c49c18c1a 0x235441c8b2f1467 0x12a448989c10bc6) (w 0x22dc3b885d3096a 0x1834302898d10d2 0xda434c09905e6 0xdc430480b9070a))) (q (q (w 0x1c5c35981cd12e2 0x1c44471820d01a6 0x1d7201bc2f31422 0x23442248461155a) (w 0x1d942a48a110e22 0x2c643ae40b981a6 0xdc05c80e301a6 0x26417980d30eea)) (q (w 0x1dd40ef84d2806f 0x20ac2548375070e 0x73401b84b508aa 0x18bc46886b30dfa) (w 0x1c7438887170e32 0x156417984491422 0x2c6441e40378132 0x21c43ba806701c6))))) (q (q (q (q (w 0x21a42ac80370ba6 0x183430284f30402 0x754463820e806f 0x1c6437086fd0a26) (w 0x284429f81f30e2e 0x16f445b883d0ab2 0x181401b85a70b52 0xde04c82f30c1a)) (q (w 0x20ac25481e1070d 0x1bf44b284b508ca 0x1c4438c862f11a2 0x16f42e98a110e3a) (w 0x20a404c82f30892 0x20e441e80b98ab2 0x181401b82d105b6 0x1b4c51c40378c1a))) (q (q (w 0x35c3ca81b712ce 0x2c520e6c4990182 0x14fc0f981df95ba 0x268a100c4570736) (w 0x220414f87b71432 0x22e42de84570402 0x80407186c88403 0x3fc36442019076)) (q (w 0xef41c0845a870f 0x152414f80871432 0x24e422a836d13e2 0xabc337867711a2) (w 0x16f42248457039a 0x16cc41d84991172 0x2b1a0e6c0990402 0x126409d8a3901b6)))) (q (q (q (w 0x3f40794201836e 0xa7e369883a81e7 0x1d8c0db89670402 0x73604c8499039a) (w 0x46c292838d0b01 0x186a08dc1f31206 0x16f422b87b71432 0x152408d42019172)) (q (w 0x21b448988810237 0x80445c85bd0c1a 0x134e302809901a6 0x24e422a811b13e1) (w 0x134c2d982af0cee 0x26406982010892 0xdc30681cd0ee6 0x7cc58244d38c0a))) (q (q (w 0x4a41c0833b0bd2 0x238c2de844908c2 0x1abc29f864711a2 0x11244f884550d72) (w 0xaa4357433b81a6 0x46a154c4551262 0x198a30dc6050c1a 0x15f4283861f06de)) (q (w 0x16dc31786fd0562 0x39c07686b90d6a 0x27c419d84550552 0x16f443684490c36) (w 0x1dcc06982011172 0xdc30688b5039a 0x134c17482ef0c0a 0x15bc1d042a98132)))))) (q (q (q (q (q (w 0x1f6c095846104de 0x191c46882ad0dfa 0x1ae435786b50ab6 0x22044f884550e16) (w 0x46c2de886d0892 0x1dcc04c80d30402 0x175c2d788b5039a 0x129c1e141cd9172)) (q (w 0xaa451981cc8677 0x183426982ef05d2 0x20ec04c80370c0a 0xb4441d41cd806e) (w 0x1a9201bc037039a 0x259c51c8abd01f2 0x26643c68499036e 0x1a920e6c0c101ae))) (q (q (w 0x3fc06d88ed00de 0x6dc4b387af01ee 0x116c10d887881ef 0x24044b58a6d08aa) (w 0x1c9407184b50952 0x133c07780f10e46 0x6dc07b8a45149e 0x174c2de88610932)) (q (w 0x3be22484b70f1a 0x46c22b853f14e5 0x1dac57087af0c1a 0x181445381cd01de) (w 0x3be41984490132 0x229407782d11065 0xe2436b4037806e 0x1e4c0db896700e2)))) (q (q (q (w 0x1dc443f8087096e 0x3de1c387a881df 0x3dc10dc54910b1 0x1d9408d875281ef) (w 0x1c44471820d01ee 0x11d42e980ef1422 0x2b42077c47908f6 0x12dc3cb40f789e6)) (q (w 0x3bc3ba80f70553 0x11e423d860d0c0a 0x9a42c940ef85e6 0xb41e080c70822) (w 0x15741c486f1005e 0x1d742a480870356 0x1bf410687a1011e 0x2844388871911c6))) (q (q (w 0x174c41688391322 0xbcc23c847b08ea 0x183430280ef107a 0x3be02786aa818f) (w 0x2c343b9821b1075 0x18343028457018e 0xe2435240c788f6 0x1e340db896700e2)) (q (w 0x21e40438833096e 0x11d406388a50ed6 0x1d72063c47908f6 0x31c07bc2d105b6) (w 0xde04c803708f6 0x192a063c1f314bd 0x259c355421b865a 0xe1e1688b1886df))))) (q (q (q (q (w 0x1eb207ec0fd1461 0x12b41d0c89d149e 0x12b441844d38892 0x180c26980ff0a0f) (w 0x17cc15f455b81c6 0x21dc2a481f31552 0x72416d82f30c12 0x26fa2bec0990246)) (q (w 0x1c5c29f8b1f0dc2 0x15f42d385a91422 0x1c1c44c807b0ab2 0xb6c04c82f31126) (w 0x38c08180f9095a 0x156c30a85070ab6 0x141a2adc0370672 0x156e2ad80370d92))) (q (q (w 0x4a22bec1b30ab9 0x65c15a85d793b6 0x110410b874503aa 0x11841c083bb0b36) (w 0x26cc03f836d165a 0x174c24b891310ee 0x185444e84d30a8a 0x217417983390892)) (q (w 0x38c1688099006e 0x22642ac806689a7 0x217426985e50c06 0x2262269c0e3006e) (w 0x18bc301871d1422 0x169c2de82af113a 0x134c1c3459b8b5a 0x26401b82f30b36)))) (q (q (q (w 0x262c44987691062 0x134e256855b006e 0x17b41fa82570fb5 0x12ac252847102ca) (w 0x193439382ef05d2 0x1b0c01e818f061a 0x3fc46087b70d8a 0x2c64261886d01c6)) (q (w 0xdc44d80991172 0x1d3212bc2db09a6 0x108421388810afa 0x234406e86cd09ea) (w 0x63c25788c10f2a 0x3e43db87cf098a 0x273c58c80e301fe 0x134c01b889b04ae))) (q (q (w 0x95e269883b05b6 0x1d341c084271389 0x5fc0d983e1098a 0xf8c2ae8a490f6e) (w 0x126c2a480e308ae 0x37407743e1810e 0x15241f080bb06ce 0x3be44080870936)) (q (w 0x78c197c32f057d 0x3e456387cf163e 0x20ec29f81f31632 0xb6c12b85bd1172) (w 0x1aaa12bc4d30fd6 0xdb44f88381118a 0x11542308109021e 0x234437e87b713a2))))))) (q (q (q (q (q (q (w 0x190c26284c31202 0x4a4398863f0c7a 0x26422480d301c6 0x226c12b87730336) (w 0xe1c168803709a6 0x1d321b3c4d31076 0x83c04282691576 0x75428789f1163e)) (q (w 0x240437e89e508aa 0x4a431f8643124e 0x7cc1688b1901c6 0x16f44e8883b0a7e) (w 0x34c0cd83670b5a 0x226c45282570ee6 0xdc04c844909a6 0x42408786aa84af))) (q (q (w 0x16642f9858086cf 0x9415f840b1266 0xf860f989030a4a 0xb6c1f1c7d90f92) (w 0x152423d8769010e 0x11dc23a847910ee 0x11dc23d87690d92 0xdc12b84771062)) (q (w 0x27744b38782806f 0x184424c8721096e 0x25ec18182f684af 0x133c46086c30e4e) (w 0x1eb4303889d0b7a 0x38c07f8257108e 0x95e0fe88e91632 0x5b64af816d02b1)))) (q (q (q (w 0x209a269c4b70f05 0xb9c0b6450f8c22 0x156e07180990c12 0xdc12b850f1061) (w 0x2ec33c811c84af 0xc442b687da8a1f 0x13bc4bd85e7061e 0x12d425488d50e4e)) (q (w 0x133c32486bd0d86 0x50c0ad430f8ba6 0x1c2a0a1c28906a6 0x27ec52f43118ab2) (w 0xe6c0fe8457021e 0x16f418787a3104e 0x1834427860510a6 0x264071883f0ebe))) (q (q (w 0x1f6a277c611006e 0x209a2bec4b50952 0x1e8c27788430236 0x1d7c42985bd061e) (w 0x1814306883f109e 0x95c01b80990c22 0xb44413411b81c6 0x46e01b811b0c22)) (q (w 0x43c1cd8457018d 0x143c2ad889289df 0x12dc3c587e309de 0x1eb416b87d908ae) (w 0x21743b485bd061e 0x92277c09901c6 0x7b61a988b303da 0x5b41aa80290285))))) (q (q (q (q (w 0x1e2c3f1814383da 0x125c18e87d9096e 0x21dc2a488310f5a 0x22642de830f09de) (w 0xb5c303860f113a 0x46c42e88470ed2 0x95c01b809901c6 0x5b6075830e8237)) (q (w 0xdc3088387104d 0xc744f7821a861f 0x1eb43f1883105ae 0x16f425b816d0f16) (w 0x181c307889d1132 0x21743ec88470ed2 0x26412b811b061e 0x46e01b88eb006e))) (q (q (w 0xdc10dc4ad10a1 0xb5c58c42578236 0xd56256811a861f 0x220459489e70e99) (w 0x3742e5849b03da 0x3fc3e787b712ce 0x130c3f582d701f2 0xec30b41ed836a)) (q (w 0x27c458d88fb074a 0x1a6435e89010892 0x13be210839b0d82 0x7b407788b50132) (w 0x234436684af0f2a 0x22d40e480e31182 0x130c3b982570c1e 0x46c01b835511ee)))) (q (q (q (w 0x7b61a888f281df 0x20ea1a8c1b513fd 0x95c1aa80ef061e 0x68c0a186aa81df) (w 0x1fac334831d0212 0x2d412182168287 0x10443a682950372 0x49c27a89a700aa)) (q (w 0x50c3db86a30312 0x1b3444087950a92 0x234427784af0c8e 0x115c07186490d8a) (w 0x21b4069812305ae 0x12b447b84c3116a 0x26412b860f01de 0xb5c58c811b006e))) (q (q (w 0x46c256883b04ae 0x16f425688f681df 0x3be01b811b01de 0x2c7c1f088130429) (w 0x209c043854903e6 0x7f4485875f1086 0x49e04383e28237 0x184409381ed0275)) (q (w 0x21dc41880870a92 0x242c08d86110ed2 0x11d423d847708f2 0xde0fe803701de) (w 0x65c030827d0aa9 0x7cc0878a5e81df 0x9d43dd411b9632 0xb9439883070616)))))) (q (q (q (q (w 0x115c08d41278966 0xdc08dc2d11502 0x7b616d8b268287 0x20a417989131065) (w 0x209c06985d30b7a 0x50c0f6875d0132 0x20b424a891e8487 0x20f40a180370486)) (q (w 0x28cc52742438286 0xb44224875f0ea6 0x1e9448987ae84af 0x16f422482f315c2) (w 0x1aba13ac0d30ba6 0x265c07584cf1582 0x16f422482750f46 0x2b843d4427581a6))) (q (q (w 0x112412b82751086 0x89455342578132 0x34c17980eb030e 0x214c3dc8883135a) (w 0xb4454082570eea 0x8960f680370132 0x209c2248ae10f41 0x896112883d0eba)) (q (w 0x90e0e381ed0486 0x1d4212bc1870251 0x12dc3c04275896e 0x90c0d28143061f) (w 0x50e0e381ed044a 0x20ea112c4bb11b9 0x34c01b82010236 0x46e04c81ed0ee6)))) (q (q (q (w 0x27c2121c3d11075 0x115441d82d11502 0x61c094863f1202 0x46c12187b701d6) (w 0x50c428877301a6 0xdc04c844903da 0x50e24c8b0e8237 0x28cc30442438ebe)) (q (w 0xb440e487710eca 0x7340a1809905e6 0xdc04c82d11502 0xf86168814286ab) (w 0x16dc371871b13d9 0x1c2c35786b51272 0x15641b88455023e 0xf843b887650ed6))) (w 0xb44540844906aa 0x47e01b809905e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25994340227052891329839108),(5,119860593524869),(6,963870386419859607),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,107598382910851807147368453),(18,8560118009301034123397),(19,7969880750134456926341),(24,108312969494662),(27,1157518020081156183),(30,4685909879624235917343),(31,56830500705233119050761780671291883527),(34,1842008535035191302),(36,963883583378350217),(37,6494006103054195196039),(40,8781695123063431332009),(41,968366839288701063),(44,84628054391834316544049159),(51,1036061281438265798899270678101395946395116582096725024790),(53,633898146196754211053176610961),(56,65289410679070554162667655),(59,8560068465856640852101),(60,8560262140434175893637),(62,65289410679057909577621637),(70,900812294652559497),(71,110513268007047),(76,11342110772),(85,1080943082117406761),(87,62870636581021727692275848),(92,2029597869204233355733282838289155736476508225),(94,6715326496793754263686),(95,13356032126),(99,963880283702370438),(106,118209782292633),(119,279801047940044865693445947409),(121,716156463525953660),(122,869295895434485910),(123,12416524312),(126,819742553624731780),(130,689133764974657566),(141,596755108097217506315044847703),(143,2676395708363422061925047999042592218945167384),(147,95043462222439236134473432297287134743030023418183697),(153,4381532850569854018338797873340548),(159,900799098633592913),(161,1153045212014387353),(163,6420241645857810899091),(164,122060488810643),(165,981886983952621719),(166,77075810221959648037371932),(167,178283314408939000453610389508),(170,100615985504319),(176,2576145827361938038853907807453232),(177,111225344864159682557190192),(182,21104030026474001278006381720186904601),(183,8227964015537009361036),(214,77378373727300121617735825),(223,126034243333484884202528793),(227,2089201),(228,548888),(229,26643038307),(230,68008866579393663444885525),(231,1085468677011480712),(239,70125593644933131707662489),(242,11544076420),(245,161631296610310),(246,132506252026009),(247,1837528577726857282),(248,70124486763719268796407943),(253,819750800968704134),(256,628921297102036852381451493396),(257,111225787599526599590420497),(261,846811137941312933839655075927),(262,14093884498192089227295),(264,8302034750497363517593),(268,1008926177124515936),(269,12885696576),(271,1806001728584532012),(274,12618577297518587437078),(277,2190757759251544668352068463411268),(279,123708548587673),(280,102266259734690),(282,13356032097),(283,128452353101016640017170444),(286,77379554359465331242803348),(287,104465886863513),(289,77379554354961731346235416),(294,14093884496544902029359),(295,968374535333118076),(299,84628054292732034997731348),(302,1144046262788145329),(305,314470926191642825358326612016),(310,14610330271413866733609),(314,85772108537880),(319,7121294490099581730973),(320,12101519019901194674201),(325,596755108134178590791965081757),(328,633898145016036472505312231584),(334,1013429226996031622),(335,84122774044796),(339,19949416080169151068422148),(340,139648446742653),(342,124826276857160326758129737),(345,633895424932924320242417828000),(347,7969822190145161576469),(350,7416419872882147139734),(369,105565801250971),(370,217897094172621145327458762772),(379,104465954169001),(384,5192774760216294470220711923540121),(386,14610298723676822274079),(388,262470492369504218070599090194),(391,12215091325),(392,2535581006341135292619928982028308),(393,14757962747159198941214),(396,631417429234169230792559165597),(397,869299743725289634),(400,68009493773203469805756551),(402,1153061707440464031),(405,77380661380303426583543967),(406,860288145685758111),(407,9408668240540165521570),(409,16107405424),(410,11806479192864883712025),(413,2150158273491163044391430960373764),(414,10957658747848140128288),(417,14130498728526183006240),(421,7969822193993922060423),(422,89464348029142593159110664),(423,262470492037476336092599304198),(424,869283249037213793),(427,26598766387497142648471569),(431,80273342496835),(434,2535581005433961199962053710848008),(435,824246153117728892),(436,887298196832829572),(437,896305396087570564),(439,4381456087406237375484702779031676),(441,1148524020133732502),(443,247610980104290664207699984388),(444,72846340893919642727358599),(445,13691846853),(446,13423386756),(447,13691822212),(451,12282306710),(452,7969822190145161552008),(456,972895730502393991),(460,963883583378350214),(463,31243389005767659297080052690675254556443264860180),(464,42207532517149131827085189131723612182),(469,77380144857966264442429585),(471,123155772317792),(475,70125667467947571225632921),(479,70125667467947571359719569),(481,15053020595190753755202),(483,923326993851793540),(485,1391648023146627120),(486,932334193106534532),(488,1153061707440382111),(489,986377388634980484),(490,89464348029149190027550728),(491,10330573027183293546504),(496,1153045211947278489),(499,4612194980714644938793),(500,881506399244266231986032812052),(503,812120101089538254818597478468),(505,61147003104703472210778589159433306140),(507,93091014645392451370721300),(509,945889557857576023181557948438),(511,1842030525603495980),(512,1044953325010231492),(514,1153045214162182304),(527,67797767502730360792979215978949263392),(533,1013429776953188476),(546,39881383643391652943156546327947608200),(553,812120101421584155593287475268),(558,12617996333166656798742),(561,10367493556174091501590),(562,115154169283443240294711316),(564,122608969900183),(568,2576106206630961632929005114220566),(577,633893309312739995191453434013),(587,8264965591174996852832),(591,8264848494286016135264),(592,9445746396066468855963),(595,15089828501747556081668),(601,217897094246462164817825415188),(604,104465954168995),(607,11363649242107862130708),(611,7748752016770491319457928652120096),(617,105563586273344),(627,1148538315999994054),(629,1837526928593633346),(642,900803498021822473),(643,15033876605),(651,140754602959055),(653,9445881511752274477271),(654,9445881511750328058039),(655,8597155634078012596374),(681,980486898419931577271290789954),(686,905316444572688532),(688,2271899778577775274351287710793772),(689,11806208974137992675345),(691,16108069036),(692,15906472108),(697,1648379043718479918),(698,1648386740299874343),(702,37782842924017846845816876),(703,140754602672303),(704,1144046262788145326),(706,900812290423848985),(708,1067448230181314708),(709,13577312604388730724423),(711,84931208287543697500405808),(712,13023910283276955811888),(718,812120101089506725772176728089),(719,119988322751631005075972102),(725,232759326963731751916120752136),(733,140200686051497),(739,1711436585125765173),(742,1950087779065298969),(743,1008926177124515965),(746,1711436585125773371),(747,11400484171913575448596),(748,123315119627687931564097602),(749,520009949623907065356184682592640187359264),(750,435603969843311442845647236373175870169148),(751,1535760461839237140),(758,1720444884026638398),(759,38387453479834795660148768),(762,819734304602464305),(763,13614260143428863828028),(764,9445746394416194781329),(767,1148550411231617183),(768,1148519072331456665),(777,4503148070659668846165739286274198),(780,1153061708312879287),(782,517249969098023311461261407400700556984364),(783,1787965337157812228),(784,1769972931565568044),(785,1823994134176776196),(786,1842008532686258180),(787,13134568226422340083780),(788,3449113),(789,11843206029682604670984),(790,89464347903039054343880729),(791,3547445),(792,1540300898059345990),(793,869283249036984348),(794,1012737714077104597877484068870),(796,1445688469291827220),(797,55617339778105305832038423),(800,2576175540341064627155385100779568),(802,3514649),(803,3547417),(804,12618104422856248205334),(806,3547423),(808,3252519),(812,999917878961954969),(813,963862685005815845),(815,3547433),(816,14352044320389790793794),(818,1153061707239137463),(819,1819512527466643500),(821,14020088513049668362285),(822,14942340130748496445506),(824,14093884494345342246999),(825,3121461),(829,11843278096073809510408),(830,103367511405016790553796627),(836,3547457),(837,132506252148889),(838,140754602672223),(839,2150183033198643116711202311913476),(840,14905541226988472623148),(843,3023177),(845,2576168112700828905866535981408297),(847,80273342496875),(848,756685010740740136),(849,963857191877664901),(850,80273342496868),(851,900800198816596040),(852,864771401797632064),(853,80273342496892),(856,117660160016448),(857,3449173),(859,12618104422856248598550),(861,8892235968219517862033),(863,819741999438700567),(865,3514711),(867,89471357805394803795492870),(868,100616656593046),(869,1143994578694602878),(873,824242854582845564),(874,3514721),(875,1080944183911415920),(877,963850593599782998),(878,13577744952702006001712),(879,117657945448500),(880,3449189),(881,3481957),(884,5192891141994123632034088530215056),(885,14905446628855839596585),(886,11806353092076256960529),(887,1783487032539594798),(888,100065357119620),(894,3481969),(895,684627416702812184),(898,812120101089538250969568321543),(899,1008886589873487968),(900,80273342496820),(901,267426484283635823773580034068),(902,657604719426961424),(903,257522057164172478927826354196),(905,3121473),(906,34156139297190099395354641),(911,14130714926600017281072),(912,7084373967159050666048),(920,292182262275129476396125175828),(921,107598382910851808959569961),(927,126034354072493372836585513),(938,119860593524836),(944,9445818456959444689056),(945,85766269542453),(951,84628054391816724358004743),(955,945882908765622199109221318703),(956,1032535084037082625523725967380),(962,7969961814377993674887),(963,51177427936563469212387987540404125700),(968,7748727257969816292311925057536079),(972,11806208974138261053457),(973,711649014467035166),(979,12349366422),(981,14056905430107817787460),(985,89464347790445215033270289),(989,2576128491667288936085707345477676),(991,1715907196317302832),(993,1387141674538803225),(995,1013429776952729733),(997,89467889907615574369050641),(999,689133765914558588),(1001,1751936540138848260),(1003,65969876167093161339265914265216925700),(1005,262470492037476332793191841836),(1007,983009019246889179402557710361),(1009,869283245211238428),(1010,11806488200064943775769),(1012,1720444882952634419),(1014,945879281988037223645469646868),(1020,1148541615004549255),(1026,247610980067397176060280905734),(1039,255925562459841364087305768251205956124212614190522372),(1045,11363649248705133256724),(1051,8892344072204908544196),(1056,1711436585125814331),(1062,127556637876359),(1067,869295895434592406),(1069,1144014365272825887),(1071,85770296107069),(1073,6752265019837868179496),(1074,824242854582845492),(1075,130857454461097),(1077,1860051524471373874),(1079,633883637721715641268445642897),(1081,118761684787223),(1086,11363487112520941248532),(1093,106389051217824415813787680),(1099,65289115526649130328965268),(1104,1783494179029631042),(1109,5608458752491461615640),(1111,77378373727307818400473245),(1113,869298643609600157),(1117,2892073),(1118,240188780625111979652970348552),(1119,14093884498194169839678),(1120,12618104422856315822102),(1121,1720444882952806462),(1124,9408852906269245710496),(1125,3416421),(1126,11843206029682604687368),(1127,9445818464106941382860),(1128,3383639),(1129,2810185),(1130,3416445),(1131,65892360838755939798630540),(1132,633883637574137181230851162269),(1133,84931392682915844300881942),(1134,12617996333166656643094),(1135,1013428677844263110),(1136,105015844151461),(1137,3383679),(1138,72845197092194933510815880),(1139,42540184500303975412558261609144008861),(1141,141295566454848),(1143,119307280056392),(1144,119303454654488),(1145,141299996352662),(1146,141304357945408),(1148,2892119),(1150,1153040265353035945),(1151,1148519072331456662),(1152,3416405),(1153,127556637876393),(1154,633898145016036472503902929055),(1155,1013398437112283152),(1156,118761685852310),(1158,123709487833238),(1159,633898145016018457555637633181),(1160,15384980911628396961812),(1162,3137857),(1163,160950945671151468505186172948),(1164,132506252288184),(1165,869296994543542434),(1166,1013429776953188487),(1167,9445818456959042003104),(1168,1013430327178879174),(1169,15200554017583478210592),(1170,8043708269820587851828),(1171,3416373),(1172,111225344855152482161532969),(1173,26599393603823845285068820),(1174,119307279974472),(1175,2924885),(1176,257522057164262566864500326420),(1178,38388006850631808615448607),(1179,119860593524918),(1180,3514709),(1181,72846340790327503502999688),(1182,725165861937872960),(1183,725165861937872926),(1184,1044936279962443912),(1185,11806425149670160670752),(1186,7416419872882348327024),(1187,10921224649951651635236),(1188,68009493773190275196436625),(1189,1143998428126150782),(1190,972895730301067411),(1191,119860593524860),(1192,119860593524788),(1193,10470006836),(1194,1278004),(1195,15348200035464847687728),(1196,1013398437381013534),(1197,12416393268),(1198,12415565848),(1200,633883637574137177382560465053),(1201,2793769),(1202,12215058453),(1203,65288783422205409042309253),(1204,86871619387413),(1205,3449175),(1206,2576168112699906474075161754853398),(1207,11806488200064138477599),(1208,3449161),(1209,2109610787560398836092709978243080),(1210,14905446628856040955950),(1211,1657386792460812336),(1212,3449129),(1213,14093884498192089202719),(1214,89464237222577360865640456),(1215,103367843486943064869191750),(1216,70124486732194071404748933),(1217,9445818456959041667217),(1218,89464348029142593159110694),(1219,89464680070535919931039782),(1220,10201341976),(1221,123155503644693),(1222,131951596797973),(1223,109964048244800),(1225,10470227989),(1226,19647332235247982129446932),(1229,37783433354935644885319712),(1230,14020088513050473668653),(1231,3514697),(1232,2695465),(1234,107599010140684363212816420),(1235,106389641527148872540094481),(1236,10469187605),(1237,118210855526472),(1239,109413756493959),(1240,812119194395110487953636663321),(1242,84628054184646193696653329),(1243,118761685434463),(1244,13422338100),(1245,8892402627796626415665),(1246,13423263813),(1249,99136086609449551411879961),(1250,240188780625143531241661005846),(1251,940942028867007175288410374204),(1252,131948442361897),(1253,14610298737421724516418),(1254,99136086627472196929921094),(1256,141295700902000),(1257,122060488827037),(1258,8321703957),(1259,11342766204),(1260,3481897),(1261,2531609),(1262,1013398437112578076),(1263,89464680070542517336350758),(1264,1144046262788087982),(1265,2109588490735310590562870363340808),(1266,1387137825643986969),(1267,6936696433976766767237),(1268,217897094246408121622296969224),(1269,756683907134595081),(1272,13422788677),(1273,8321835045),(1274,1080983771162443888),(1275,1153049063056924856),(1276,981897982155915292),(1278,15200626083974682902576),(1279,10469998689),(1280,8597155634078012596377),(1281,99139628415845147576139784),(1282,1842008533156143110),(1283,8560262141533687447684),(1284,1531271706961149972),(1285,115457101795695841719599151),(1286,968375087236669593),(1287,9445746396066469306528),(1288,14020088513050473963580),(1289,11140980807),(1290,7449665575),(1291,117653717458996),(1292,1144031963700494431),(1293,6937039701696038407288552338112551),(1294,14093884494344604074046),(1295,7969822190145161576581),(1296,140753663361208),(1297,132506252411064),(1298,77378373754333815083688096),(1299,38388006967745191814332452),(1300,15570616391),(1301,104465954169007),(1302,936861431831044165),(1303,981897982156210240),(1306,14497161351),(1307,812122821762932697843544236040),(1308,8301863581822666064020),(1309,812120101089506725772176728081),(1310,9445602263833815285823),(1311,9445602261634725044384),(1312,101167351906439),(1313,67102393539577835217404049),(1315,1148541614534877334),(1317,1080943079768596521),(1318,68010047175525681025196180),(1319,314474552157368362210888507414),(1320,8855121781692070961176),(1321,1080943083728019497),(1322,1080969466973855761),(1323,314474552120375782775898505247),(1324,140751985516728),(1325,1044952774717259910),(1326,9445705861468651970713),(1327,963880282762821766),(1328,9372026980911726051494),(1329,62871559003799854209179781),(1330,1715907196182986784),(1331,1085491219751436457),(1332,122060287959241),(1333,76774722469722402436710526),(1335,25502244924),(1336,14020097521898996146236),(1337,8560253130485001543849),(1338,70125667467947571359654023),(1339,10330573020586693566469),(1340,1720444884563615838),(1341,130857454723273),(1342,1148522920621867038),(1343,794676),(1344,1153045213155360937),(1345,89464348029139843910148101),(1346,10367538570177045364744),(1347,2109588490735310581555671108583432),(1348,1603340298196131908),(1349,132506721902767),(1350,981902380337037398),(1351,1835060),(1352,15975276707141816360965),(1353,2109588500407897874208609993408520),(1354,140754603090142),(1355,17114734814),(1356,828762948092764295),(1357,1044943977416294534),(1358,8560262142083443769477),(1359,8560262142083645120710),(1360,15237582629114894729278),(1361,14093884498194169970782),(1362,17113677876),(1365,14020088513050138124341),(1367,1085495068042207416),(1368,1085486270942552248),(1369,123709487833241),(1370,9445881502404479221943),(1371,896317493198635105),(1372,7969822186296669437985),(1374,7969822190145161560199),(1375,68009198625298291056984221),(1377,15973810273),(1378,1540340482491293783),(1380,55616491367525793297211525),(1381,14093884498192559169598),(1382,6752265023136403062824),(1383,14056991008397483425854),(1385,77380144848956865694474416),(1386,140752589496504),(1387,881516070650823149021779492884),(1388,4612194980714980483113),(1389,1013431976446140576),(1391,9445881505704557863096),(1392,314474552157368362210888507417),(1393,26599393603827693777207316),(1394,9445818456959444771017),(1395,539803820480350808250998997125),(1396,8560262145931734450312),(1397,309519165702387841792041230353),(1398,1013416029299327124),(1399,302093036513242585241462652948),(1400,7969862720892540469396),(1401,11806208975237504303121),(1402,9445746397715736273049),(1403,127558449897625),(1404,1085491220154351824),(1405,77380661308242536426627217),(1406,122060287959175),(1407,118210990358696),(1408,127558450077831),(1409,9445746397715736289437),(1411,1148541613527990441),(1412,15033409588),(1413,9445746394416664518809),(1414,117661166960729),(1415,140751985377449),(1416,111225344864159681416273961),(1417,1153040265353109657),(1419,1153040265353027753),(1420,101167352062102),(1422,72846340934460285912645768),(1423,8560118013149324804232),(1424,968378385838825625),(1425,981897982155882520),(1426,633883637574042596292491116560),(1429,1153032017874854041),(1432,11806208975238779363357),(1433,84628054184646193696636945),(1434,534855083523314630902685024391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1465315,get4 s1465315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1465315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15641b887ab1421 0x7341f087710eca 0x73617982d11502 0x1dc43b583710621) (w 0x14fc2e8849911e2 0x47c2d385a9039a 0xb4427980990892 0xdc1688243006e)) (q (w 0xb6c0a1411f8236 0x7363ae80370287 0x732121c4e51605 0x50c3b9411f823e) (w 0x2b8a08fc037023e 0x15641b8870b0b6e 0x14fc1688a728287 0x2a04188c457039b))) (q (q (w 0xdc1f0c2d106ab 0xb4454081cc87c7 0x11240a1883889df 0x1254121414381a6) (w 0x20f441687810f42 0x156425b806701d6 0xdc0a188390172 0xbcc414812309e6)) (q (w 0x20ca033c8330132 0x20e4317871d1422 0x19c2d685a7055e 0x209c04c80d305e6) (w 0x19e08f811b07c6 0xdc03383e11075 0x2e6198823e80cf 0x46e22b839b0399)))) (q (q (q (w 0xe8424b81e30659 0x1f641688b1901c6 0x47c19488e0823f 0xafc1d88b1f042a) (w 0x152447e81f31206 0xdc224811b10ee 0x211a08dc4ad05a2 0x46e033811b095a)) (q (w 0x1da208fc2db1655 0x12b44494143895a 0x46c03385068743 0x46e08f831080cf) (w 0x20ec03380370ee6 0x71c45c43e180ce 0xe6c0e6883a87c7 0x802287c06708ae))) (q (q (w 0x8544708329064e 0x240c15f83b1163e 0xdc1688b1703e6 0x26442883e101a6) (w 0x19c28788810a92 0x23c2033c0671076 0x14fc0e685d10736 0x22ba100c2d708ae)) (q (w 0x239c1ae427f84fe 0x6f418c4327837a 0x14fc57b875c8633 0x19c01b82011062) (w 0xca60e3883c8403 0xf860da88b306b9 0x83a100c4ad0401 0x1e020e8c1d103a6))))) (q (q (q (q (w 0xe6c22b84b7039a 0x174424e81d1064e 0xb5c22b8545052e 0x20e2107c39b0246) (w 0xd6418b87a102da 0xbf62de882905fa 0x97c159802503c9 0x246c241835b0442)) (q (w 0xb5c18781bd05fa 0x20f425b814c8567 0x74c52f414d83fa 0xc440a682b3001e) (w 0x83c29f85d1093a 0xce401b84570736 0x804091806705ae 0x12dc3c4414d8132))) (q (q (w 0x74443b8327041f 0xace16b8545052e 0x7cc48183b10429 0xa5c2e8883105fb) (w 0xacc16b8a810a8a 0xace0a68067006e 0x5360a683111059 0x5b43c587e312c1)) (q (w 0x21743ec85bd096e 0x16ec44e416d9132 0x2a0441882d702da 0xb5c01b82b3029a) (w 0x53604c820100ce 0x2c3a0b6c29705f9 0x12b40a64201893a 0x224c57b876a829b)))) (q (q (q (w 0x20c4540882c8567 0xc9e25b878c862f 0x20ea24ec2d7161d 0x53401b87730236) (w 0x20ec16b83548237 0xd560a68067006e 0x80622b839b0401 0x3ac4d388f90c91)) (q (w 0x5fc0dc87b70e9a 0x12bc3ca89610346 0x16f43f5816d116a 0xb5c47e85490986) (w 0x226c10088811076 0xdc08d812306aa 0x46e0a6806705ae 0x46c41d85bb1171))) (q (q (w 0x2c3a033c067029a 0xde0338475006e 0x19c01b847b01ed 0x19e4458630806f) (w 0x269a08dc04509d5 0xb9c0ae414d831a 0x80619682c682db 0x95a1aac4990a01)) (q (w 0x22ec104425781d6 0x102420184fe89d7 0x102649787328807 0x26d2280c5371041) (w 0x1944136450f8332 0x4aa2aac6c70412 0x604398455b950a 0x166e2de80eb099e)))))) (q (q (q (q (q (w 0x1ad431786e307d1 0xb3440643e98d72 0x172e31782b48b4f 0x182641884951059) (w 0x149a30bc4951029 0x246c10a461b809a 0x21c4a0464b9282 0x198e53085268ca3)) (q (w 0x5400580110d4d 0x19a64ed82b48023 0x244433cc50d0569 0x1a6636286bd0c5e) (w 0x25f2360c9150fd1 0x28140f7470b83ce 0x140a0f7c0ed099a 0xcb41604797834a))) (q (q (w 0xb4c07f813a8f4b 0x17c0cb8a868f57 0x195c35e803e8f93 0x1fa602b812c807f) (w 0x204e0cd80651179 0x27f242cc4991615 0xab620a82ad0ada 0xad2434c0dd13cd)) (q (w 0x1b044ca43cb8796 0x238c49387ec8d83 0x1fb619f867f0d02 0x7c207ec0ff01f9) (w 0x16f433841f1859e 0xc9630583248ce3 0xdda15ec2db0579 0x11f4229437786c2)))) (q (q (q (w 0x11f61b1880488a7 0xa2a402c2cd157d 0x13240a6428b837a 0x11c60c78470829b) (w 0xd3a1b0c3610d1d 0x121c0df434f86c6 0xc261b18308837f 0x2baa0d4c1a90601)) (q (w 0x150417e4301890e 0xd8e23d859a85fb 0xfca2cdc47b0e61 0xec23e43f392ee) (w 0x6a616a81a88077 0x18ea066c0cd06c5 0xdc422a42d58bca 0x11f624d85d086c7))) (q (q (w 0x4ba31dc52f006d 0x4da347c19700c2 0x24fc07f8071093e 0xc0c1e547318f5a) (w 0x1541b68b1c90e3 0x22ee34883449117 0x184e1968a430c25 0xd02462c14502f1)) (q (w 0x11dc3b446c18d82 0x65c4f448c788f6 0x1cfc32b48e180be 0x203406b878091cf) (w 0x238c50e851491d3 0x145632b86551196 0x2492476c0eb12d9 0x1fe626b87f9002a))))) (q (q (q (q (w 0x25fa33cc67908a9 0x1b2a47bc8d11452 0x15dc29248f9821e 0x14247dc1d30fde) (w 0x8a42bd81cf0092 0x1460f9832e8093 0x73e3f885331035 0xac2197c8db0251)) (q (w 0x175e15280e70bae 0x112e22580e7065d 0x1e1a231c4630251 0x78641582b503c2) (w 0x7aa3bcc9270ef1 0x944310864f0072 0x1f6a01cc2e905de 0x164427a41eb84d6))) (q (q (w 0x19421088bc85d3 0x16460e982c285df 0x13c48146218f4a 0xc4a063c53f018e) (w 0x96c118421f843e 0x238c2b583fa84b7 0xe04366852911a2 0xc4e26189c509ea)) (q (w 0x14a2327c9151415 0x179c181856b0416 0x130c47b85b11186 0x240a105c8e311a2) (w 0x78c58f452986d6 0x42429482b9065a 0x90411841e3821e 0x1e1e4ba81e08483)))) (q (q (q (w 0xfea3d2c30d0d81 0x2344471845d1426 0x22f64ac87829057 0x82a415c0e31055) (w 0x1bba105c5bd03e6 0x11741fd87d707f2 0x79c316445d8b7a 0x1f5e07687e88ddf)) (q (w 0xfec22f82551185 0x21e222ec5bd08ba 0x1fa64e4887f0a62 0x117646888e308b9) (w 0x230e13c827d0e69 0x236e16780f91631 0xb0247bc0a10159 0x163c287490b8636))) (q (q (w 0x18fa287c42704f6 0x19a4097458f8ef2 0xcba489c2f10196 0x244a0c0c4cf0302) (w 0x852197c19103b6 0x9ac1a249138532 0xa1c118426b8616 0x246e02e84a6850f)) (q (w 0x15ca492ca791161 0xd3a12ac5e704aa 0x10622d845f0082 0x2cc222fc10911f1) (w 0x10d400542f185e2 0x9ec3d9442d885a 0x18c27584f4886b 0x13ae0ce82770846))))))) (q (q (q (q (q (q (w 0x26141d28a1502c5 0x108432b86950df2 0xe3c2a0852682c7 0x1506179899a874b) (w 0x22522b9c49308dd 0xae42fe47b3895a 0x23e624684dd0ba2 0x24be08380d30ed9)) (q (w 0x227c56c83731095 0xdce0e388a9115a 0xe1c06988030eda 0x20d4444881d125e) (w 0x1ecc456492f9162 0x24c249fca471267 0x14cc1b8870f0b72 0x21ec44f894183b6))) (q (q (w 0xe1c401893f0922 0x24fe45888350a9e 0x123430284dd15bd 0x256645684ad112a) (w 0x194299858f0255 0x21ec4ac82d11006 0x2b64425458f8a96 0x256616882cd1006)) (q (w 0x174453d85f108d5 0x10b445688a912b2 0x14f42488a9d09ce 0x1a7c44f858f071e) (w 0x41c08681150eda 0x22c441a893f01c6 0x10b6444892f103a 0x1b2440183731039)))) (q (q (q (w 0x21ea1b9c889020e 0x1374235838f090e 0x121444a44e788ea 0x10b41b9876d09ce) (w 0xdce4588889106a 0x4ec06d87850d3d 0x1e3c4ee8897143e 0x152c55582fb1096)) (q (w 0x10b624781070aa2 0x1eca273c2d31641 0x10b62a88a11085a 0x212c216860f1151) (w 0x235444f881d1556 0x15442a585ed0e46 0x139c18182d30a9a 0x124c08389b7115a))) (q (q (w 0x20d424982d314ba 0x139e1b88a88885b 0x1c8c46a8aab1039 0xb4453388a88b1f) (w 0x26c427388030a5e 0xdc424389710dc2 0x1b260de8ada89cf 0x26aa3d9c2f31039)) (q (w 0x1ecc537871709ce 0x12dc3c786c91096 0x11ac456848d0702 0x10b43b6889f091a) (w 0x139e41a888906e6 0x200c43d84871281 0x34c2a7853f0a7a 0x153e16685d1103a))))) (q (q (q (q (w 0x15060c3830d0a81 0x1504425854f113d 0x22b42a8854b103a 0xc342c785ec8a9f) (w 0x15442a586111096 0x1db4456854f0a9a 0x12ec26f87b1091a 0x22241b9842d09ce)) (q (w 0xb3407a4373906a 0x4a2216c11301eb 0x24ca273c48501a6 0x14f4291437386e6) (w 0x153e1668aae8a9b 0x163e44d860d1169 0x16362ac85310b19 0x15e423389af0731))) (q (q (w 0x1e3e29285270586 0x191449c86c3073d 0x28921cfc4790892 0x2b5c40d47b184be) (w 0x3ac0c047b39372 0xe2c23541818b7a 0x1fea1c5c4db0916 0xda2444c9eb0a0a)) (q (w 0xf0a44bc115021a 0x8a415044b18962 0xdac23542238446 0x22a62a786f08453) (w 0x1e6c38681af00d5 0x1a0431f87e50d1e 0x1ae0698487037e 0x1ac37f82d30de1)))) (q (q (q (w 0x1a9c45486a905e6 0x1aac352838f0e12 0x183429b8a230a4e 0x15455c406b891a) (w 0x22c655b85729153 0x822497c60f121d 0xcf613b8063067a 0x24be16981b5125d)) (q (w 0x158a1e8c60507a1 0x14fc58f4563832e 0x1234533493385a2 0x7c403d8528927f) (w 0x236c16781f30426 0x7c62a2893a80f7 0x167249dca971171 0x26e440a87f1039e))) (q (q (w 0x25042da83628b3b 0x257e0e9852692b3 0x11f23eac7d5071e 0xa5c0e849618a86) (w 0x4c50686f083a3 0x1f724b6c00f0012 0x1fac4bbc7e715b2 0x1a8435481c712ff)) (q (w 0x3c4b6870905b6 0x198a4b6c0130012 0x1e6c01e87d900d6 0x25b43f7822703a6) (w 0x4c354870905e6 0x1e9a035c00f0012 0x2400986f105a6 0x1ac0808663801e)))))) (q (q (q (q (q (w 0x1bc4083866280d7 0x40600780090026 0x14dc29f89770d41 0x1f0400780090026) (w 0x2400986a900d6 0xcda035c7eb001e 0xb4c25c859101fa 0x3c00480130de2)) (q (w 0x3f60e3822d044e 0x194225cc2f3067d 0x3c52f82db0a7e 0x25fc350465183a6) (w 0x1ac38480fd0ca2 0x2400986a90eae 0x3c52d406b801e 0x30409e40fd83a6))) (q (q (w 0xb6430789608ca3 0xe02180028cc7 0x2562021c4ad0fd5 0x9e454347a781a6) (w 0xb5c54047ef8336 0x24378496d8c22 0x29641668013001e 0x10c3ec8611092a)) (q (w 0x25fe4fb80fc92ef 0x18723d3c4870f4d 0x92c139858b083a 0x25f410483a9075a) (w 0x2564060813d00aa 0x76c3f087cd0952 0x1be44cf86e70cbe 0x1d5c37187191196)))) (q (q (q (w 0x1ccc37289390f4e 0x92e1b8852f0ab2 0x92c23c81010db5 0x1dec0de87a70eae) (w 0x1ccc3728939096e 0xdc44bf85c50e12 0x25dc353852f0c22 0x10c3ec87eb0ab2)) (q (w 0x3c00480130d4a 0x74c22b8a5e8203 0x1234587424b801e 0x1f64308824b0db6) (w 0x3c00489770086 0x40608087bd0026 0x2408082cd0de1 0x13f2080c00f0026))) (q (q (w 0x11b415c811702d2 0x181426e85d10bfa 0x160c292852713c2 0x3c009822703a6) (w 0x1234080806b0246 0x1c220b4c0430fb2 0x40435487eb15b2 0x1a8400780090026)) (q (w 0x1a940b4853f0203 0x5a600780090026 0x18144f085bf12bd 0x10c3ec82270b06) (w 0x40608086a48497 0x9ce00780090026 0x9cc52f8b170de1 0x4c0e9824b02d2))))) (q (q (q (q (w 0x3f2125c00f0012 0x1f6412584950b8a 0x402021c1690086 0x74c02185250a7e) (w 0x3e00780090026 0x4e13e8197068d 0xe62021c1971665 0x123423541018806)) (q (w 0x92e007836b02d3 0x11bc139c1070de1 0x61c591848f0573 0xf4c12584df0f36) (w 0x3c1e383cd06d6 0x3c1b585728497 0x66c0c78b23020a 0xf341e9824b0432))) (q (q (w 0x41622b800f078e 0x5a2125c4931645 0xeb6007836b09ba 0x173a201c53d0021) (w 0xf4c1e686ab075a 0x1a821d6c00f078e 0x2b0c29f86a50502 0x238c4b885ed0ad6)) (q (w 0x108427a86cd0da2 0x8a423a84910d4e 0x13cc26484ed091f 0x41400783cd07a6) (w 0xeb4365879b061a 0x1a9c3f486ee8ae7 0x15ac4bc854d0a56 0x9e41a285ef0d06)))) (q (q (q (w 0x14ae007836b0b06 0x1a842c5c53f0a51 0x8640b484bb0a56 0xf4c3cd830d0ae6) (w 0x3c1e383cd06d6 0x5a61d686cb020a 0xa295c00f0b15 0x270c316812d018a)) (q (w 0x29dc03282ef0a6a 0x25c429586a104f2 0x1b6436886470cbe 0x864353842109ea) (w 0x243425d84750922 0x57c089847308de 0xdac1e9835f02d2 0x115c00783c7079a))) (q (q (w 0x92c001c6f1020a 0x3c1e983cd078e 0x57e1b582b8820b 0xf341e380031646) (w 0xe082800f07a6 0x9cc007836b08dd 0x9842c041058926 0x1bc20b4c5270a46)) (q (w 0x14fc0fd41f783ee 0xdac1e685e502d2 0x7de0fb8583001e 0xa8c13680570b3d) (w 0x12fc4c28205054a 0x258c3d341fb83b6 0x1c24125c06512fa 0x7cc350853d0d4e)))))))) (q (q (q (q (q (q (q (w 0x41437f81e703ee 0xf342f281690d4a 0x4162c1800f06d6 0xc51782cd057d) (w 0x41418183c707a6 0x416378800f079a 0x123a0fbc06507ad 0x1e6c27684c90312)) (q (w 0xf4c08381130dfe 0x4142f2800f079a 0x3d4276410589e6 0xdac279810508e6) (w 0xf340018a2f0bca 0x41600783c707a6 0xf4c1f487a70805 0x14b400783c7079a))) (q (q (w 0x5a130c0d30ab2 0x9843508805096e 0x1c2408386a50dfe 0x1234355846f0ba2) (w 0xb3408282190c22 0xf340018a2f06d6 0x1bc400783c707a6 0x86425686aa8007)) (q (w 0xc1d686ca802f 0xd8c0608aec8007 0x1b9428e89390242 0xc9457b852d0e66) (w 0x1d52082c37105b2 0xf4c11786a915b2 0x48600783c7079a 0x10d4281843f0e19)))) (q (q (q (w 0x184406987790cae 0x28bc4fc81bd092a 0xf9c0ed8ad905f6 0x1bfc35285590a62) (w 0xf4c1e383cd0242 0xf3400b86ab001e 0x4400783d3078e 0x3c1e383cd07a6)) (q (w 0xef40428446802f 0x12542e741218772 0xf1c1e986ab0022 0x18aa117c00f079a) (w 0x34c1798013032e 0x1bfc38686a908f6 0x154043808512da 0x8bc2a483bd0242))) (q (q (w 0x160c00b86a10d56 0xc546836b06d2 0xf1c1e683d30022 0x1d52008c709001e) (w 0xaac4e340178ab2 0x232c46a83630a32 0x2c8a090c3711202 0x8be06080d315da)) (q (w 0x2b64130c0370d41 0xc54686ab0d3e 0x3c1e983c7079a 0xd8a136c0110a5e) (w 0x864372822f1272 0xdc429784ad0e66 0x14bc1368a2f04c2 0x11e422487090d3e))))) (q (q (q (q (w 0x1aac00b80e30022 0xf341e38003151a 0xf343aa800f07a6 0x5e00783d3078e) (w 0xb6436481ad09e1 0x2c8c3088499020a 0x7dc10c89f90e1a 0x5c25684b70e2a)) (q (w 0x18fc1368a2f06e2 0x1a942ac852f0242 0x2a3422484790d56 0xf4c1e383cd0006) (w 0x5e0088709001e 0x982082c3030d19 0x1a7c352852f002e 0xf1c1e68003151a))) (q (q (w 0xe008800f07a6 0x2bf2008c2cf1531 0x62c49a401789aa 0x7de0c38934835b) (w 0xa10cc6050485 0x247400a89f50016 0x101428184d70866 0x5624a860509fa)) (q (w 0x2a7a117c06d11ed 0xd1a130c53d071a 0x175a136c2770316 0x22ca139c0c303b6) (w 0x103423542838506 0x43453542a58a46 0xae630d8a9a8557 0xeea167c39511bd)))) (q (q (q (w 0x572036c39300da 0x2cd2171c15705c6 0x135423642cb8596 0x1d8c06b87ec85df) (w 0x62c579435f8f2a 0x1234302851a8317 0x23e452343ad89ba 0x181424683ad078f)) (q (w 0xf142038260875b 0xba21e6c54d02d2 0x1c521e9c2790336 0x10c44a843d7942e) (w 0xf2457344038876 0x10142508950880f 0x8404d813d0b86 0x6dc24c815d02b2))) (q (q (w 0x208c173885f01ba 0x205c106879e881b 0x1c4408380ff11c6 0x156420685e3101a) (w 0x203c41185d31036 0x25742e8440d95ee 0x1034219c8250c0a 0x1a2a206c4990246)) (q (w 0x11ce410844792ba 0x111a206c123081a 0x9f452b44478246 0x1cdc3cf885f102e) (w 0x7040d581b708da 0x174450f817f09ee 0x2bdc407849912b6 0x111c410840d1046)))))) (q (q (q (q (q (w 0x9f624c81230866 0x1fc2133c267014d 0x14f413e440d8a7e 0xb9c2fb85928867) (w 0x1cdc0ae827b084a 0x3742ac80750042 0x257409e427b8ba6 0x206c24c812304f6)) (q (w 0x2054411827d0a5a 0x9ee06e81b70866 0x13f420284070ff1 0x9ec41286050486) (w 0x1c24c81b701ba 0x9f4206882312a6 0x62a13dc27d0a02 0x11e41b2427d8d12))) (q (q (w 0x103637485fa86cb 0x1fc2219c4790e29 0x1cdc40a89b907ae 0x1a4038806f0f0a) (w 0x28e409d80db0e12 0x48c4ae8499036e 0x254c13d880d10ca 0x17aa037c81b0ab2)) (q (w 0xd7418182690e3e 0x15b42be427b86b2 0x111e13b81ac87af 0x208c091806f08e5) (w 0x11ce06d8a3880df 0x8a2247c2650461 0x44623681110216 0x2542114c4211621)))) (q (q (q (w 0x100a250c42f0872 0x132627e850309aa 0x1cdc4a984ed8376 0x208c280c81b0602) (w 0x1466407806f0eb6 0x2a5228dc4df1605 0x21cc1d4452b89ba 0x18a424389b9025a)) (q (w 0xe6c1a2868312e2 0x13b439b8061032e 0x1e7c186806f0eb6 0xb4440640618a36) (w 0x18413b87f10753 0x14ac41284ed0e6e 0x18640785191042 0x13f428184d50941))) (q (q (w 0x18603089548a33 0x146e4aa81bd0a31 0x71456d452b80c2 0x135c20188c88a9b) (w 0x2a4a2a6c1c50a9a 0x1cda2b6c425030a 0x1e7c075856d0a9a 0x71c410852f064a)) (q (w 0x19440d8371090e 0x140a192c06f0eb6 0xc0439b89530376 0x167434b89288a9b) (w 0xc94407854d0822 0x14bc1cd88230ab2 0x181440d81c71042 0x7f4037875b090e))))) (q (q (q (q (w 0x205c1d6880c864b 0xb5c0304325864a 0x14fc04c85d1102e 0x206c29783250fe2) (w 0x18630281c71042 0xc9624584dd14d1 0x14f424a85830799 0xf32245c815071e)) (q (w 0x61c4b7454d871e 0x1cdc0e284c88adb 0xe6c4dc84870e2a 0x156424e87f10eb6) (w 0x1bc2f2848b1036 0x71624688230c22 0x18624680611029 0x1844b683ad15fd))) (q (q (w 0x1326592877e80c3 0x16942d18245091d 0xa544c0448f85c2 0xb5616a880c8ae7) (w 0xc8e30383230afd 0x6e440c850f0e6d 0x15ac2ac8531037a 0x186441083590fe2)) (q (w 0x20340e3831f0b76 0x22cc40d86071046 0xce416a87c10646 0xb5640b875b0dbe) (w 0xb54191c06f1611 0x14c440d42d59046 0xb562d382d48a1f 0x208c16a80611611)))) (q (q (q (w 0xb5624888fc80c3 0x2882030c06112a9 0xa14459457f8c1e 0xa0c4374285920a) (w 0x20ac388428391b2 0x22cc50882c104b2 0x9662e982e70692 0x104421286170a05)) (q (w 0xa0c39b825904f6 0x1fc4410850f0ab2 0x1f04402828b11b2 0x1d6c23d85bd0ba6) (w 0x12dc3bf81bd00de 0x184412881b1046 0x203453f88190c22 0x169c14542598b4e))) (q (q (w 0x29fc40c87c1101a 0x1844246851a84f7 0x20821a4ca7f1032 0x29fc40c8349038a) (w 0x13220e2c061104a 0x1f041b88715096e 0x1b7c12c84cf0f3e 0x15640e2881700de)) (q (w 0x184403088251036 0x1864118a7f1032 0x18404cc0990fe1 0x20643088ad5102a) (w 0x169c0e2881714fe 0x9ec3bf40619042 0x1860308823096e 0x99a0e2c343117d))))))) (q (q (q (q (q (q (w 0x8e40284259881e 0x8e62a383b680a3 0x17aa133c43f15f5 0x1a447b425584aa) (w 0x9ee08682c280d3 0xd0e26a84db12a1 0x7cc29d80770401 0xd26030880e80ef)) (q (w 0x101a132c2650b01 0xede0db800701ba 0x240440d85590f65 0x189c1b144079196) (w 0x232c48083710ab2 0x202416d8772881f 0x1a441ef866c8993 0x2a8c2f485e3099a))) (q (q (w 0x18bc471871d0ce2 0xf7e2e985bd0cde 0x238c46885bd0bb5 0x96a26ac4c309ea) (w 0x8ba11dc2e10476 0x2224095422f886e 0x20416d891284b7 0x126c24981de85b7)) (q (w 0x3a430f41df8a7e 0xf741bb40e581ca 0x16d438740e988aa 0x21321bbc4550b72) (w 0x99429243dd8726 0x143e00186d6886f 0x1f9a1cbc3971099 0x23344a1451b801e)))) (q (q (q (w 0x15b40c388cc8a77 0x2204114889a8a8f 0x2202114c8b51012 0x12dc3be420f841e) (w 0x143c29c83bc8adb 0x1f1a1b4c36b06d2 0x12643d543bd85de 0x177c22a45818356)) (q (w 0x16760e3851a8b17 0x25122cfc8fb0a35 0x74428d400f801e 0x169e0d9886883a3) (w 0x24220f8c2d703e1 0x151416d45bf8922 0xa961ca82a485b7 0xb2a247c23b091d))) (q (q (w 0x68430942cb8206 0x9861e282608b8b 0x1f2203bc00900ed 0x16f447645cf84ee) (w 0x176e13b88e08baf 0x96a024c2210091 0x122440942218246 0x58e298816284b7)) (q (w 0xbda244c9d50ee5 0x25a2164c31b0592 0x1022efc993034a 0xbd43cc45ef924a) (w 0xa9c43583c28bef 0x2aac07680e7094e 0xf0c2a58551043a 0x132c12a421d894e))))) (q (q (q (q (w 0x9562ec86f50786 0xa9e21c842f0ea9 0x132e10689150fc9 0x1d522a5c60d1305) (w 0x15941f645518876 0x25c117409d813a 0x1596169868a845f 0x21da2ecc2cd121d)) (q (w 0x137c27e45fb895a 0x3fc47f88b88c27 0x12341e3461785a6 0xeb441d43c78c0a) (w 0x186e07a87b68c33 0x12640db8967053d 0x34c24487950992 0xa7e404882301ae))) (q (q (w 0x4740f182d105ed 0x10da0f1c0070d46 0x7cc17b86050c1a 0x187624a8b1705a2) (w 0x14fc50386279076 0x140f1468d892a 0x48c29f87eb0d1a 0x4243028a188d1b)) (q (w 0xac441d88dd162e 0x240446884550a1a 0x1aac31f863d124e 0x154039807f0256) (w 0x112423d80370d1a 0x125445288ad111e 0xe2c31340739046 0x10da039c53f00e6)))) (q (q (q (w 0xb440f982f714ce 0x123430c82cf1076 0x31c41d407f8a7e 0xd8a039c07300fe) (w 0x187203fc44908f2 0x20ec48180c7071a 0x41c41d42b18a7e 0x1cc3b982b1071b)) (q (w 0x20ea039c809053e 0x1cc404829f870e 0x1cc071829e80e7 0x14cc1a640739012) (w 0xac6169883a853f 0xafa1a6c4990a05 0x20ec18189d9128e 0x1d8c1fb89170cea))) (q (q (w 0x1d3442880d704ee 0x6dc0e081c30f2a 0x26843e5443782fe 0x27c4529874d1476) (w 0x10e421d8881161a 0x10dc1a684110856 0x17444f988a50a5a 0x138426b894f0562)) (q (w 0x186424c882300e6 0x25042db892a869b 0x10dc24c84fc89c3 0x17444f988a50a5a) (w 0xac424c882300e6 0x71c45a434d869a 0x6ac24c86128c3b 0x189e07f80f48c27)))))) (q (q (q (q (q (w 0x27c43e589a1146d 0x294c3a6853500c6 0x1cc21c843b116a 0x184e3098881161a) (w 0x10ac3098405129d 0x13f2215c1ab0932 0x6ac24c842b09b2 0x10ae24c81ab0a06)) (q (w 0x27cc45289f109c1 0x1cc4478b0d0892 0x20ea270cad51102 0x184e24c85d11402) (w 0x13844528437056d 0x1cc309882313e6 0xade24c85d10a5a 0x27cc104868b14a5))) (q (q (w 0x1b14369865f00ea 0x28642de86b71076 0xd3445c8073111e 0x12642e8852d0856) (w 0x38c02a8ad51102 0xade15b838d056e 0x138445284370ca1 0xadc309882313e6)) (q (w 0x126403985d10a5a 0x287c35542b18562 0xade24c82d30642 0x20ec1af81071431) (w 0x6dc0d587b7061a 0x163c13c86051172 0x1cc27982b111d6 0x9f436243219046)))) (q (q (q (w 0x220403a86b70e9a 0xd7c06e807d027a 0x223c50c830d0b7a 0xb4c08386d30f6e) (w 0x181445c849901fe 0xac4475858f04f2 0x208c071807309e6 0xe041df427d8642)) (q (w 0x9f441d43218e9a 0xd3616982c284fb 0x1d8c0bf8473056d 0xb4c13c833f068a) (w 0x79c4ef89d90d0a 0x23ac4528073069a 0xade27982b10b1e 0xadc1a6c3030581))) (q (q (w 0x11c16142b785a6 0xcfa023c2d30276 0xb0c3b181e70cf6 0x15402386ab01b6) (w 0x9e409d8137143e 0x11e440853505a6 0x6ac1af846d1431 0xd3402384f7036e)) (q (w 0x126441d82d3056e 0x163c13c86051172 0x1cc27982b111d6 0x1732023c82304fa) (w 0x1e9c4a086b90b6e 0x9f624380d303b6 0x1dcc03988811046 0xa7a158c8a5008e))))) (q (q (q (q (w 0x222c22a42b78cbe 0x1af432389010256 0x16f41c084610d8a 0x223c54e844908f6) (w 0x1dcc071811306ce 0x22e40238489087a 0x125445a854307a2 0x140a1a6c83b0562)) (q (w 0x1e521afc43d035e 0x1cc02f832f0f2e 0x208c2a78851087a 0x2434447847b114a) (w 0x22d424a8543069a 0xac4279858f1076 0x152a1a6c0470ee6 0x22d41a6874d035e))) (q (q (w 0x95a1a6c2b1092a 0x2a74355436788f6 0x10f41c8838f129a 0x22d42a1883b092a) (w 0x89425f438d8562 0x18f449388d109f2 0x11ec07583670c7e 0xd343db838d111e)) (q (w 0x21444118489114a 0x163c2a1843d0a9e 0x1dcc03984f3116a 0xac424a883b008e) (w 0x24ac2db8930844b 0x16b41f9845a869b 0x249c4688703097e 0x82432b86550cbe)))) (q (q (q (w 0xee402a8381065e 0x11ec1a6836d0782 0x9e429881db0892 0x173c3a6843f0a7a) (w 0x89423d81db0a62 0x1cc0238773092a 0xcbe158886d09e6 0x186a133c60504cd)) (q (w 0x2b521c6c0e301d6 0xcbc42888eb059a 0x223c158883b09e6 0x99e24a8266865f) (w 0xcbe411832f1149 0x14f41c7838b02d1 0x186411285830562 0x11c2444169865e))) (q (q (w 0x8fc3db404782d2 0x1e3a0b4c303061a 0xc4a112c1f305fa 0x1dcc23b8199084e) (w 0x223c04280870e9a 0x94297824f1102 0xa2407188a50c96 0xbdc1648b19062a)) (q (w 0x22d42dd88b903e6 0x11c44d852d0fd6 0xa5c112408585a2 0x14b404281998a9e) (w 0x1b6426a408585a2 0x19a127c63d0c8e 0x19e26186c50db2 0x3a40a784bf1045))))))))) (q (q (q (q (q (q (q (q (w 0x131c2d984550036 0x1abc31886c30e4e 0x13541f884190826 0x16f4224886d09ea) (w 0x6e033862f0986 0xe1c41184bf1011 0x179c2d984550076 0x2344471863107f2)) (q (w 0x6c36786cd1202 0x16f422480670c5e 0x15dc561401b8986 0x2294298861c8077) (w 0x5a42f540679012 0x24ac35785b311c6 0x6c09740e988aa 0x38c23b844b049e))) (q (q (w 0x130c2de859b01da 0x1b1200dc0471136 0xf0c02084a71522 0x12942cd84ab0036) (w 0x112443688ad0336 0x226c26185bd08ee 0x25ac562401b808e 0x17b41b687250772)) (q (w 0x165c2b5816901d2 0x1744561882313e6 0x6c3b9849b05a6 0x130c2de84770892) (w 0x3a644080471136 0x25ac37683210c61 0x17b439487250d12 0x2b0c2cb856b02d2)))) (q (q (q (w 0x130c24d82d30ba2 0x1224076c0471136 0x22e4296880901d2 0x14cc45a888100ce) (w 0x20ec40488a50a62 0x229429888b4829f 0x14cc452424f8cc6 0x202429888a48513)) (q (w 0x5fc17382908563 0xe34460859b0d32 0xac445a860f114a 0x93c3b988230912) (w 0x214416682891102 0x11dc3f5883b029e 0x22e426185bd1012 0x19e023889b00ce))) (q (q (w 0x25620a7c3991535 0x130c49d411b8236 0x93e023889b0976 0xa2602383511135) (w 0x27fa148c31f0819 0xa24158c2910506 0xb34023889b0fd6 0x1fac15842c99076)) (q (w 0x20ec16680471136 0x226c0dc89fe8563 0x27cc5434313808e 0x294c02f882301a6) (w 0xac40bf83130e9a 0x11dc47a82c90ee6 0x19c40480471136 0x7ec45242b190a2))))) (q (q (q (q (w 0x21b445682bf03ce 0x197c18e88b5059a 0x19c46086c50c5e 0x130c23b80d30b7a) (w 0x6243db88091046 0xe3441d80471136 0xe342cd41899076 0x214441180d30312)) (q (w 0x22e426185bd1076 0x626023889b0562 0x12c35580db02b9 0x1e54564809505fe) (w 0x215c161828f095e 0x11c44d883b059a 0x4d424d808a8097 0x22e00380db15e2))) (q (q (w 0x8448582ff02b9 0xb343f580dd026a 0x22e04586aa8043 0x1edc4f8818d12e5) (w 0x18c0fc82c5063a 0x19c40484771102 0x109c261883b059a 0x1c2147c0471136)) (q (w 0x20ec166828f0936 0xb34010808a851f 0x1d3414789ff1076 0x226c45a88b90096) (w 0xf242224021808e 0x57446b8353079e 0x24c141813d0936 0x53406e874d00ea)))) (q (q (q (w 0x234425786cd0f2a 0x3e43e788c10f6e 0x1fac01080e301fe 0x16f441d82cd08ee) (w 0x226c45a88b90986 0x6243b98289008e 0x27fa010c8510562 0x11c44d87eb125e)) (q (w 0x12e428883b0042 0x183c3f585d913fd 0x1edc26288dc8117 0x249c46881a3097e) (w 0x12bc31f863d0f2a 0x2294069838d0252 0x12c045817f0ee6 0x202441d88510042))) (q (q (w 0x208c023889b08ee 0x249c25f88a48043 0x166c09485ad0c7e 0x12e023889b08ee) (w 0xea045c4e90bf9 0x3a445c403b8a86 0x11c44d84890076 0xe6c40480211076)) (q (w 0x3b44e8403b8a86 0x20ec01d82d312c2 0x150c40480210b06 0x66c127804a8077) (w 0x11c44d87730912 0x12e40480211046 0xb9c3b185a7027d 0x1edc1f1803d08e2)))))) (q (q (q (q (q (w 0x12c07f80f90f9e 0x11c44d847701c6 0xec41180211076 0xb0c28a870a8097) (w 0x6cc09a805502d2 0x1d3406080d70f2a 0x27c40ed84eb069a 0x16f41698881114a)) (q (w 0x20ec411803b0096 0x112423b880900ce 0x11c44d84c30042 0x9f4452404b87c6) (w 0x208c025877301d3 0xee01d88811012 0x1c1402d82b70d39 0xdc448081628097))) (q (q (w 0x25d4129822880b7 0x197c39f8701130e 0x114c34e8695133e 0x12c311805b0236) (w 0xdc41a680d90192 0x112443688ad0736 0x11c44d806708ee 0x8401d88b504f2)) (q (w 0x12e40488a503b6 0x16e025853d1101 0x226c26286170f6d 0x208a064c83b008e) (w 0x126c3d5405b80b6 0x1dcc244801a81b3 0x6e40480211076 0x220400d82d308f9)))) (q (q (q (w 0x179430a805b1076 0x11c01d80210672 0x5a42b581608037 0x122412d40ed9586) (w 0x6c21080ed0ee6 0x226c41d80670986 0xec45a8279008e 0x6e02d80211012)) (q (w 0x166a025c04b1045 0xcea076c0d301d6 0x188c3c3411b8956 0x118c31788a501ce) (w 0x13d41fc85710db2 0x22b4260841707a6 0x22d4033847710da 0x226c010819b0076))) (q (q (w 0x15c41180d3008e 0x18920a6c80900ba 0x12ac1b083c304e6 0x139a0b0c4a508ee) (w 0x115435c86470236 0x15c02e814d02c2 0x11dc224886d115a 0x34c25288090096)) (q (w 0x11c44d80210336 0x27cc3f740579046 0x226c23b80d300ae 0xec45a8067008e) (w 0x15e40480211046 0x63c54e841105d1 0x1edc07c87cf017e 0x17cc05c82c1057e))))) (q (q (q (q (w 0x3242e88ac30ad6 0x15c3b982d30936 0x6c45c804b1102 0xec45a827900b6) (w 0x2024033883b0042 0x6e023889b08ee 0x8600d88ad006d 0x2204025c52f1149)) (q (w 0x20ea02bc773023e 0x17600d805b810a 0x20ea033c38906dd 0x185456185f305ee) (w 0x1324023889b00ba 0x15c296858303fa 0x27fa02bc01b0042 0x176023889b0366))) (q (q (w 0xe241a5802f0d55 0x126c2ae84410472 0xb6c04081fd0992 0x36c4ff40858ee6) (w 0x20ea05cc0471136 0x1dcc05c813501f2 0x32600d81fd0992 0x38c208845d1245)) (q (w 0xb40158135016a 0x130c23b886d0032 0x85c023889b13a2 0x2040fe84c90532) (w 0x21444085450ee6 0x1aaa00cc01b116a 0xb6c064801903ea 0x22d43b9801b0102)))) (q (q (q (w 0x18d412a401980ae 0x12ac3188383073a 0x1b3448088d111c6 0x112421184f50d9e) (w 0xae26185bd08ee 0x259a042c3870035 0x11c43ca813f0936 0x1f3c07f87b7095e)) (q (w 0x20ec04280e301f2 0x183c4e888510032 0x1dcc023889b08ee 0x22d400d81fd0992) (w 0xc4400d401980ae 0x132400c89611076 0x15c45a801b03fa 0x15c30e40198ee6))) (q (q (w 0x11c4078802a810b 0x21443a6813f0f6e 0x1e540da81b3033e 0x21b44568881095e) (w 0xae023889b08ee 0x37441d80110d55 0x4e405c84af0f2a 0x1dcc023889b01c6)) (q (w 0x4600d81fd0992 0xf40b2809f12e9 0x10643db81690cda 0x1b343ca84f5033e) (w 0x12bc255883b0c9a 0x230436288d1094a 0x214402e874d0022 0xac04386630936))))))) (q (q (q (q (q (q (w 0x22e42de84c30042 0x15c45a8019010a 0x226c23b886d115a 0x463b9801b008e) (w 0x63442882950e99 0x1343db8215031e 0x5fc03e806701e6 0x15cc3a64019810e)) (q (w 0x6540c9802d10a2 0xe2400c879501c2 0x152424d855d057a 0x6a00cc17f010e) (w 0x12bc44d40218a7e 0x12c01b402b808e 0xf613f81a8805b 0x2204456802d1169))) (q (q (w 0x1dcc0fe84c90032 0x66023889b0036 0x1d3416d89d70035 0x226c00d8773033a) (w 0xb60088019008e 0x1ec40c682db0e99 0xa5c01e83e10f6e 0x6401688510c1e)) (q (w 0x1dcc023889b0fd6 0x5fc00d81fd0992 0x4601587950022 0x6c456805b006d) (w 0xbdc2628a7c8033 0x22e428689e511ba 0x2404468820b08aa 0x139c31f863d124e)))) (q (q (q (w 0x20ec168838701c6 0x6442880370336 0x11dc22488ad114a 0x8400d80471136) (w 0x46411801101a6 0x28da00cc0471135 0x246c097401b8d2a 0x12f425840218252)) (q (w 0xae23f841f0982 0xb612383eb0ad1 0x238c33587bb1545 0xc2c18388d5096a) (w 0x163432086f90dee 0xf62de85d30a62 0xbac18387bf0ba9 0x14f44a385248097))) (q (q (w 0x20541d183d4809b 0x16342c9856b009a 0x197c37086fd134a 0x76438e87170e32) (w 0x174c2ac8531133a 0x15e075853a809b 0x1d6a02dc39314e9 0x25c440c828100de)) (q (w 0x14c42c986fb095a 0x1c2202ec8230ab2 0x24c04a8249028e 0x5640ae83ff006a) (w 0xb9c17582f50c3e 0x7406288a10786 0x103c25489c70182 0x20743e088cb11aa))))) (q (q (q (q (w 0x208c2ac85311022 0x28542c6401d890e 0x1a5437c862d1362 0x121c13c85310cae) (w 0x26a40dd801c806b 0x1d6c2438035081e 0x109440c873700de 0x174210841d082a)) (q (w 0x208c29888151372 0xf5c01e401d84f2 0x122c25d88170d36 0x207400a84fb104a) (w 0x156429885831022 0x12541cd82791046 0x7a44f14035803a 0x272c2be8a0501ca))) (q (q (w 0x1cdc20d805f0786 0xd40bf81bb0bbe 0xbd40ee881908aa 0x16a42d785b505d6) (w 0x14444e389a5095a 0x104413c8811103a 0x156425489010eb6 0x232c41188d507b6)) (q (w 0x15d42c6403d8a62 0x190c2a389e30dfa 0x1e7c02f87df01ca 0x204427981a50852) (w 0xe6c13c88230a62 0x100202ec17f003a 0x181408240678a7a 0x3ac41285ab0bb6)))) (q (q (q (w 0x6ec3cf873703ee 0x205c3ad817f034a 0xd2042c0550702 0x13402580358b7a) (w 0x21400a88250ba6 0x206424a83b90782 0xdb40338817095a 0x14f413c8583007a)) (q (w 0x208c2ac8411003a 0x19e192848a807b 0xe6c36f84851032 0x22ec41240858eb6) (w 0x10a400a81970bee 0x198437986ad00ba 0x12d445088190cda 0x204440e84ad0952))) (q (q (w 0x2a0c340839b0b06 0x16341fa85310cae 0x12dc3bf803d0df2 0x208c00e80850eb6) (w 0xf6411832304f2 0xc1202ec3231045 0x16f43c8409f8fbe 0x205c2be84490173)) (q (w 0x864412848b04d6 0xbac17a809f0f3e 0x204440e8345068e 0xd440b409f84f2) (w 0x10fc2e9804d0096 0x5439b88250916 0x125404f817f032e 0x12dc3bf84ad1032)))))) (q (q (q (q (q (w 0x238c02e875b010a 0x1bdc344864711a2 0xe6c01e85930e06 0x14c42c18279003a) (w 0x761a488230ab2 0x1f41c4804f0a1d 0x125458440358276 0x74552403d902a)) (q (w 0x12342958a228097 0x12a40f5404d8c1a 0x1ca432f862d07aa 0xf5202ec0650a66) (w 0xc2c3ed839f0cba 0x17a43388459140a 0x79c02e8aa304aa 0x14cc29185270ad6))) (q (q (w 0xe141c085d300ca 0x17600e8811103a 0x282423080d10439 0x240446a88d10952) (w 0x1744d886950d26 0x12d41cd89b91022 0x1762de84870892 0x13344d888d308b5)) (q (w 0x11242de805d0706 0x26e4243804d102e 0x203c02588250a6e 0xe6c00e882100c2) (w 0x7440d404b8a66 0x1bc36f405d8132 0x174552408588ae 0x115c277880c8133)))) (q (q (q (w 0x27e02e88210c1a 0xd5c0e281ef1335 0x174c0cb82770bb6 0x31618382eb0b7a) (w 0x1752064c293050d 0x168c2ab856b159e 0x1cdc22180c90b4a 0xb7c1758307018a)) (q (w 0x1bc3ad88110f82 0x21402e88210c1a 0x203c2e9809f0fe2 0x31641185bd00c2) (w 0x2094062804b1035 0x1d6c4118537038e 0x1fc402e882100de 0x1e5c4aa404b813e))) (q (q (w 0x20942e985d70f3e 0xf421e84490132 0x1834042804b102a 0x203c411805d1042) (w 0xf6037875b00c2 0x205c40a81cf0099 0xea449f404b807a 0x12c026c03d102e)) (q (w 0x1cdc276885e80bb 0x1234411818b0682 0x203c0c3803d102e 0x216037875b00c2) (w 0x238c2f6856b14f5 0x1e7c18680850cfe 0xf440b84bb09be 0x209427c8061101e))))) (q (q (q (q (w 0x24642a182dd075a 0x18402687f100ba 0xf440b848d00de 0x59c05e404d8c1a) (w 0x5c49f82d10946 0x12c1a1851905de 0x13421e84390942 0x205c246806f0c1a)) (q (w 0x14044074017807a 0x1234037875b00c2 0x5c410803d102e 0x19c40a404b9046) (w 0x208401e88170096 0x304203404b802e 0x24c4e681570d2a 0x24840a281110702))) (q (q (w 0x6bc27d84110806 0x206c29787c109be 0x13442be404d902a 0x26744208a0b117e) (w 0x1a4c2d488d511c6 0xe044e6822b0d2a 0x207420884031242 0x15644dc85d31022)) (q (w 0x1343cf830d0a5e 0xc0439b84b70efe 0x1d6c40a84871036 0x123400b882100de) (w 0x203c411803d102e 0x12c302882500c2 0x2844060816c80bb 0x206c29788d5080e)))) (q (q (q (w 0x14fc4334067902a 0x17b4406856b010b 0xd0c04b80670e46 0xc3402e84fb0976) (w 0x1dfc02681bb0f3e 0xc043f88737096e 0x2054243881b003a 0x1bc3ad8061101e)) (q (w 0x174c00b8821091a 0x12c30288251046 0x122a00ec03d102e 0x12c302801d0736) (w 0xf440b80171042 0x29943354017951e 0x84200ec2f504e2 0xa4201ec39509b6))) (q (q (w 0x12e30583190506 0x6000834f0cf9 0x13626c84e30ea9 0x224c02ec4ad1149) (w 0x19e04b804d00c3 0x2843aa81490d49 0x19c0498097014a 0x1a94087883280df)) (q (w 0x1bc0bd817d0282 0x19e03380930342 0x254033832d1065 0x5cc4e940678fba) (w 0x9341fe857c80df 0x238c19f88bf0bd2 0x25e38e87110d12 0xff43ed8a0b0ac1)))))))) (q (q (q (q (q (q (w 0x158204cc8bf0bd2 0x192204fc7db04de 0x221c04f84cd103e 0x25ac19f801f121a) (w 0x1c8c39286891222 0x25c55580990e52 0x227c3e182af0b72 0x12d4256889310c2)) (q (w 0xff42c38560803f 0x22fc2f4833f1556 0x18bc47186810e3a 0xad204bc66f124e) (w 0x227c25a8097003e 0x1bc3aa401f90c2 0xecc1be406f814a 0x2d4118824507da))) (q (q (w 0x56c27d823b05c2 0x1f7403780610876 0x28c0a080670342 0x10ec026406182e6) (w 0x8ec058805d1126 0x1f74030817702b6 0x1760a080670342 0x174030c0bb02ad)) (q (w 0x1760a080670342 0x50403381a100c1 0x1a440eb858a80df 0x2b2c2f783090cda) (w 0x2344471845b0f22 0x115204bc4490b7a 0x1c443578aab145a 0xb041688801012e)))) (q (q (q (w 0x11242e984a91066 0x229c1ec843b08f6 0x137c272804d110e 0x36c3b584ad1126) (w 0x5c45281570182 0x227c03781790976 0x2dc03381a110c2 0x1be173805d0282)) (q (w 0x22cc051806102e9 0x6843ee806f1092 0x56c02e814100ce 0x17603381a10282) (w 0xfb406f85890acd 0x12b4449843b00d2 0x19c0d0822f06fa 0x1862c1805d0d4a))) (q (q (w 0x186030804d0741 0x27406f829b05c5 0x8bc03480b106fa 0x12b4449804d0886) (w 0x19c0d080611146 0x229402e86a50142 0x1063c8804080bb 0x18630382d91569)) (q (w 0x24b4033c4ad0021 0xa14457406991de 0xb642bf887e80df 0x12b444c409780d2) (w 0x198c58988b50c22 0x2b52034c09700d2 0x3d43da40978c22 0x223a04cc0e301d6))))) (q (q (q (q (w 0x11ec2ad409d8022 0x26402f81db01a6 0x1d2c451852d04d2 0xb3414185d111b2) (w 0x1a43b8851b002e 0x25b440384950c22 0x266199883910fe 0x2b541c782cd1535)) (q (w 0x18444b6853d146a 0x21fc04c888d092a 0x27e16b82d48133 0x2264050c4ad1169) (w 0x90204cc0990147 0xed447281f104be 0xd6c1ae82e1091e 0xb5c14b81d111fa))) (q (q (w 0x272052c5430c1e 0x2ac424880bb895a 0xb3457f80ba817b 0x29604c80a5017a) (w 0x29605284ad1101 0x226c3ec85d9075d 0x2f630782cd1232 0x183c4188609123d)) (q (w 0x29604c80a5017a 0x1f4441685d9041d 0x26604c860f014a 0x12dc3c481bd0bf5) (w 0x1ffa052c8810132 0x6f418740bd895a 0x26404e84ad1062 0x1f8a062c0a515fe)))) (q (q (q (w 0x199444e40c9896e 0x12fc46e84bb099e 0x18fc31e892711a2 0x224c06480eb0252) (w 0x326069817f095a 0x2f406484ad1109 0x246423a8491013a 0x183c06282cd0a9e)) (q (w 0x2f604c80a50a86 0xbf416b84ad062d 0x183c16b88fd052e 0x29405e809f013a) (w 0x6f413a409f8c1e 0x1a404c809f0286 0x5c034809f0ee6 0xcca04fc0a100d3))) (q (q (w 0x26404f8899037a 0x13644e9409980d2 0x454086850e813f 0x14e41c78a9c8143) (w 0x2f60ed85ca814b 0x43444b836b0771 0x14e43ea40c5822a 0xdc429784088193)) (q (w 0x224c3ff807f0ab2 0x2aaa068c877110a 0x2ba206dc4b90e26 0xaec23740dd8922) (w 0xad433985e281bf 0x220c17980d30ba6 0x16cc55540e19086 0x3c6205829c81cb)))))) (q (q (q (q (w 0x1caa079c6731555 0x3343c14105888e 0x43e3af87a3108a 0xec412e80511265) (w 0x240c29282fd0816 0x7cc168853f0a36 0x23f42f9826480a3 0x240c29280510816)) (q (w 0x7cc168853f057e 0x119c2f985d080a3 0x2c6420580c704ca 0x14fc15f89030a4a) (w 0x2b82088c1f305a2 0x221c45387af0892 0x1460288110822b 0x144088c5071075))) (q (q (w 0x12dc24187808237 0x182431d882e826b 0x20d408d84f3091a 0x4e602888391066) (w 0x127441d86110a0d 0x115209fc13900a2 0x20b44b289bd090e 0x120402c81e08283)) (q (w 0x10fc2e1850280b3 0x1a240098739035e 0x29c42a0871d0f42 0x20cc2ac81390ba6) (w 0x209c00b82f31072 0x14408d883b027e 0x6ec2fa82e48287 0x90c00a86bf02fe)))) (q (q (w 0x259423d84b70f02 0x20f43028325105e 0x4e400b82f30286 0x209c41c811b1076) (w 0x50e0918051027e 0x1c5c31786b30cf1 0x11ec01b84490e3a 0x174c179882f1556)) (q (w 0x20f400b8965071e 0x48c0a18b07079a 0x156409c88350a7e 0x20e408d883b1066) (w 0x50e028813f104e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,465525886210939919320748343821913041346579),(1,80273342496881),(5,119860593524869),(6,963870386419859607),(7,905324691513958536),(8,1015895),(9,11806425149670160539665),(10,1148549861475950752),(11,52),(12,1015904),(13,1030000268677159626225790099464),(14,37783433323410446352719904),(15,7985392999780479272766505191591587378396385944207698262433812),(16,8296198800915111078599154133573652),(18,8560118009301034123397),(19,7969880750134456926341),(21,67797767502730360792979212129181892633),(22,1941645),(24,108312969494662),(26,4868313155729237254552852064575624),(27,92915846938711),(28,32038932580277570557501449),(29,132502426452055),(30,1013428127551381657),(31,8437774580403684574902514461474823),(32,34897165191588469885527861671137484410467102851144),(33,84628054292737532555853841),(34,1842008535035191302),(35,1843324),(36,596757224529225256027949490345),(37,5172608728159231565936791244767389),(38,1013432525396369508),(40,16107626665),(41,968366839288701063),(43,18777130507928272145782441665244635144),(44,28137028767244182305335835814818226033820845678612),(45,8560262142083443335303),(46,8227964015536606576740),(48,1148536665188786329),(51,794711),(52,132504104075336),(53,12886237208),(54,8560226109437798129799),(55,633898145016018446010631315613),(56,65289410679070554162667655),(57,15100510248),(59,72844532901308143739478149),(60,8560262140434175893637),(61,8560113501852780478617),(62,65289410679057909577621637),(63,1531279404482240532),(66,15973408937),(69,1153061707037786271),(70,900812294652559497),(71,110513268007047),(75,123708548587704),(76,12952928328),(78,1753212),(79,123709756268701),(80,1080982120351064196),(81,16107962480),(82,8892303539258976182405),(85,1080943082117406761),(87,62870636581021727692275848),(92,945889557857643573877366472783),(93,1753185),(94,15975335264383742058516),(95,13356032126),(98,4706053883131596377779641322233988),(99,963880283702370455),(100,132504641364054),(102,572004983512473625),(104,4543789650007277967474148529053716),(106,118209782292633),(108,7416415364334650335368),(109,37783433354935644885262384),(110,1044953324540428424),(111,7969961822626478743719),(112,5152227273376289953741534981816345),(114,14020088505350670950451),(116,558486489525461017),(118,35666780058359724836642841),(119,279801047940044865693445947409),(120,1076484020563927174),(121,11400650854583381794869),(122,106115154305174),(123,12416524312),(126,127557711757475),(128,77379554454049721255460998),(130,3083282824874374944590961288929304),(135,64684615610761478547693632),(136,1835190),(138,628938223318056694536729010201),(141,16107962537),(143,140750978621593),(144,8458074322377402419128994250694709),(147,95043462222439236134473432297287134743030023418183697),(153,4381532850569854018338797873340548),(154,5192853989889966067631084612632701),(156,16107905193),(159,16107708585),(160,12544686790113728544793),(161,131954885599257),(165,981886983952621719),(167,70125593671963526437339270),(170,100615985504319),(175,65289927088808932613865604),(183,8227964015537009361036),(192,314463369556620892705504043028),(204,8892375584756775444649),(214,38388006850631808615440401),(223,15385039461172331847705),(227,2089201),(228,548888),(229,26643038307),(230,117661167444137),(239,977382285551911065),(241,4706048917467094989541549265698949),(242,11544076420),(246,132506252026009),(253,3434717673673645988339221014867557638708862996),(256,6752283041383941660822),(257,111225787599526599590420497),(262,14093884498192089227295),(268,1148541614534418589),(269,12885696576),(271,38085074311363110877102110),(272,693306874489548260895185092628),(273,1080966726785761424),(274,72846340898413895499514025),(280,102266259734690),(282,13356032097),(283,128452353101016640017170444),(284,72845750562080486868721817),(286,77379554359465331242803348),(287,104465886863513),(293,3726571094801937383449),(298,67798375979971741878909431214751973442),(299,84628054391829918900232212),(300,131402243891334),(304,118761216139465),(305,314470926191642825358326612016),(307,1148541613527785617),(310,11806208974137992667153),(314,85772108537880),(317,968375087236694163),(318,454903698095939609),(321,633883637574137173534135525521),(325,72846082535910472508784797),(334,1013429226996031622),(335,89464237222577361335427080),(338,127557846098127),(339,1085491219885858916),(340,139648446742653),(341,9371914363979785339006),(342,314470925970209835031416348720),(345,1044941223133708312),(348,1044943977416294551),(357,65289927228437014676447367),(359,123709555400911),(370,217897094172621145327458762772),(375,1013430327178879126),(376,11806208975238309601309),(384,37783101282021518969348113),(391,12215091325),(397,869299743725289634),(402,140202833797321),(403,10470006884),(404,16174727294),(405,77380661380303426583543967),(406,860288145685758111),(409,16107405424),(410,11806479192864883712025),(414,2109551357672841624852033526038545),(422,257522056795300656094957043732),(426,9445746397715199426713),(431,77380144799408472089419921),(433,12544240882068874666004),(434,2535581005433924306473906291744776),(435,10330568530181138620436),(436,65289410579971019784634500),(437,896305396087570564),(441,876630),(443,841830662512007224333437272084),(444,72846340893919642727358599),(445,13691846853),(447,13691822212),(451,12282306710),(452,7969822190145161552008),(459,127557778727047),(460,963883583378350214),(466,118210990252198),(469,77380144857966264442429585),(471,123155772317792),(475,8301958157964865118341),(478,68010047315151562520797317),(481,15053020595190753755202),(483,1148545463429554359),(485,19647332235247981995261972),(486,9372026980912867123398),(488,140202833535135),(491,2576175538829833547625511677968428),(494,127556839202951),(495,51344007512730298545539453113579569196),(499,4612194980714644938793),(500,103064911087296948547690516),(503,812120101089538254818597478468),(507,93091014645392451370721300),(509,945889557857576023181557948438),(514,1153045214162182304),(519,1032479775865302696978427748372),(534,118210453495967),(537,34156139292686499767984145),(538,89464680084040120937947153),(547,38388006850631808145678353),(559,9371770235597569949822),(562,115154169283443240294711316),(564,122608969900183),(569,8301863581822666064019),(587,8264965591174996852832),(591,8264848494286016135264),(601,217897094246462164817825415188),(604,11806479192865823432752),(613,38388006850631809420746777),(617,105563586273344),(642,900803498021822473),(643,15033876605),(647,131951194325124),(651,140754602959055),(653,1966243),(654,9445881511750328058039),(655,8597155634078012596374),(660,70124449807176877095305348),(677,1085491219751239825),(678,9372026980912867238089),(680,8302016732800855711844),(681,980486898419931577271290789954),(682,6003873049170144345216839091027974),(689,11806208974137992618001),(690,132506252140697),(694,92369446740008),(704,1013410532143865992),(706,900812290423848985),(709,26599393603827693777092628),(712,101167352012950),(718,2089123),(719,15570591870),(735,14430052502),(738,549700692145365843257385468049),(739,1711436585125765173),(750,435603969843311442845647236373175870169148),(751,1013398437045190677),(759,4259907881402679287115581411956339709248634952),(764,9445746394416194781329),(767,1148550411231617183),(768,1148519072331456665),(772,119309226213448),(783,1787965337157812228),(784,828762948294140054),(785,1823994134176776196),(786,1842008532686258180),(787,106115154305177),(788,3449113),(789,11843206029682604670984),(791,3547445),(793,869283249036984348),(796,1445688469291827220),(802,3514649),(803,3547417),(807,97020983046572746805329967),(812,999917878961954969),(813,963862685005815845),(815,3547433),(819,1819512527466643500),(820,1265544484197007380),(822,14942340130748496445506),(825,3121461),(830,103367511405016790553796627),(836,3547457),(837,132506252148889),(839,84628054328779523714351121),(840,14905541226988472623148),(848,756685010740740136),(850,80273342496868),(851,900800198816596040),(852,864771401797632064),(856,117660160016448),(857,3449173),(859,12618104422856248598550),(861,8892235968219517862033),(864,314465182133603519358027694100),(867,89471357805394803795492870),(874,3514721),(878,13577744952702006001712),(880,3449189),(881,3481957),(885,14905446628855839596585),(888,100065357119620),(894,3481969),(895,684627416702812184),(898,812120101089538250969568321543),(899,1008886589873487968),(906,34156139297190099395354641),(912,7084373967159050666048),(920,4543794602070257120942235593736222),(921,107598382910851808959569961),(927,126034354072493372836585513),(938,119860593524836),(944,9445818456959444689056),(951,84628054391816724358004743),(955,945882908765622199109221318703),(956,126034501659974902867107860),(962,7969961814377993674887),(967,72846340898422691659702438),(968,7748727257969816292311925057536079),(971,9445746394416664535197),(978,314465182133594508309072961556),(1001,1751936540138848260),(1003,84628054391816724827807751),(1005,262470492037476332793191841836),(1010,11806488200064943775769),(1012,131954817966121),(1014,314465182133603519358027825172),(1051,8892344072204908544196),(1068,1153045213624901785),(1069,1144014365272825887),(1071,85770296107069),(1073,6752265019837868179496),(1079,633883637721715641268445642897),(1080,57728606233573243255816212),(1086,11363487112520941248532),(1104,1783494179029631042),(1108,7969822186296668594185),(1109,5608458752491461615640),(1112,7932928714642126192737),(1113,869298643609600157),(1118,8301899612812734611484),(1121,756683909819277361),(1122,67103463518288104782012566),(1123,123155503587415),(1127,9445818464106941382860),(1128,3383639),(1132,633883637574137181230851162269),(1133,100616656593043),(1137,3383679),(1139,89766579484054497595400233),(1140,12215091221),(1143,119307280056392),(1144,119303454654488),(1145,141299996352662),(1152,3416405),(1153,127556637876393),(1155,1013398437112283152),(1156,118761685852310),(1158,123709487833238),(1164,132506252288184),(1167,9445818456959042003104),(1171,3416373),(1175,8892199938872273248409),(1177,100616656683144),(1178,38388006850631808615448607),(1179,119860593524918),(1180,3514709),(1182,725165861937872960),(1183,1085491219684327593),(1185,11806425149670160670752),(1188,68009493773190275196436625),(1189,1143998428126150782),(1190,972895730301067411),(1195,15348200035464847687728),(1198,12415565848),(1200,1153054009248383129),(1202,12215058453),(1203,65288783422205409042309253),(1205,3449175),(1213,14093884498192089202719),(1220,10201341976),(1221,123155503644693),(1222,131951596797973),(1223,109964048244800),(1225,10470227989),(1229,37783433354935644885319712),(1230,14020088513050473668653),(1231,3514697),(1234,107599010140684363212816420),(1245,8892402627796626415665),(1246,13423263813),(1251,940942028867007175288410374204),(1260,3481897),(1262,1013398437112578076),(1263,89464680070542517336350758),(1266,1387137825643986969),(1269,756683907134595081),(1274,1080983771162443888),(1280,8597155634078012596377),(1281,99139628415845147576139784),(1285,115457101795695841719599151),(1287,9445746396066469306528),(1293,6937039701696038407288552338112551),(1295,7969822190145161576581),(1297,132506252411064),(1299,38388006967745191814332452),(1301,104465954169007),(1308,8301863581822666064020),(1310,9445602263833815285823),(1311,9445602261634725044384),(1312,101167351906439),(1315,1148541614534877334),(1317,1080943079768596521),(1318,68010047175525681025196180),(1319,314474552157368362210888507414),(1320,8855121781692070961176),(1322,1080969466973855761),(1323,314474552120375782775898505247),(1329,62871559003799854209179781),(1336,14020097521898996146236),(1347,2109588490735310581555671108583432),(1349,132506721902767),(1357,1044943977416294534),(1358,8560262142083443769477),(1360,15237582629114894729278),(1365,14020088513050138124341),(1369,123709487833241),(1374,7969822190145161560199),(1377,15973810273),(1380,55616491367525793297211525),(1381,14093884498192559169598),(1382,6752265023136403062824),(1385,77380144848956865694474416),(1386,140752589496504),(1388,4612194980714980483113),(1394,9445818456959444771017),(1399,302093036513242585241462652948),(1400,7969862720892540469396),(1402,9445746397715736273049),(1403,127558449897625),(1404,1085491220154351824),(1407,118210990358696),(1408,127558450077831),(1409,9445746397715736289437),(1411,1148541613527990441),(1420,101167352062102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1465315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e840d58035061d 0x29c438888e3041a 0x20f41c782f3105e 0x21c58383cd002e) (w 0x20ec0a1875d01ee 0x4e441c88330a7e 0x46c028813f104e 0x12dc4b38780810f)) (q (w 0x84c1c481f50006 0x1d72040c0810382 0x16d439c80810282 0x1b8437e85110406) (w 0x75438b87190d66 0xbcc51389bd14e2 0x181400b8559107a 0x14fc0fe85d100e6))) (q (q (w 0x206419882d0a5e 0x140c507843b126d 0x1e0441781bb059e 0xc0439c84b7006e) (w 0x20d40fe85c300e6 0x3de07b88330a5e 0x2020a1c2cf126d 0x46c043882d01ee)) (q (w 0x20e409c813f104e 0x2b6441d405180a2 0x48c16c895d104e 0x20cc41c80510fe6) (w 0x21e13e80168103 0x20cc02887f3105a 0x20bc57f80810eba 0x2b64413408180a2)))) (q (q (q (w 0x3de09182d912ba 0x6f421a85f90e71 0x18243c086570c22 0x12dc3bc82dd105a) (w 0x14c40ed827d01a6 0x1fcc07b875d0ab2 0x4403380171062 0x14441c88330102)) (q (w 0x20cc56c80168103 0x3de3f988271076 0x46e41980870fe5 0x46c41680970a0d) (w 0x20e402880f71076 0x267c50140f78102 0x11e439986e510b2 0x25c02a882d137a))) (q (q (w 0x24f4413813d0c22 0x14c400b88e915b2 0x126441980110ab2 0x20406080671062) (w 0x1d7441c80510fe6 0x25c416411b81ee 0x2b641f4882700fe 0x19c418811b002e)) (q (w 0x1fcc29880110ab2 0x204419883900a2 0x9a436e885880cf 0xad43c082e706ba) (w 0x70c308862f096e 0x1ccc41386f90dce 0x14c40ed8ad90ef2 0x20ec3f980170ab2))))) (q (q (q (q (w 0xedc0a1411b9066 0x3ec308815f141e 0x24f451c8827157a 0x30400b88e915b2) (w 0x13cc559883b0236 0x1fcc41c88330a36 0x26f407b875d0926 0x204033882f15fe)) (q (w 0x1d7a033c11100a2 0x271a040c2d3059a 0x1ad449c86e30e36 0x266c0c1877c81ef) (w 0x202c18184730ba6 0x291c50f82c102be 0x41c500879d1602 0xb4c028851b1566))) (q (q (w 0x3fc4a4411180ce 0x83403f879d0ff6 0x1c4438b88e30d66 0x3dc03f411b94e2) (w 0x1fec296813986e2 0x181409fcad50ba2 0x4443fe811b1016 0xb4c2ac80510382)) (q (w 0x5543ce411b80ce 0x202c2e981ad01b6 0xb4c2ac813f0c0a 0x174206dcad905e6) (w 0x280432c811109ee 0x1cd446180db0ffa 0x2b642ac80510236 0x36e03382d305e6)))) (q (q (q (w 0x1fec39a837106c9 0x1543fe807d00ea 0x28e409e810710c6 0x30406b877d036e) (w 0x2b643ac82d301b6 0x36e00b806700a2 0x210c29883e900fd 0x28f44bd41118fea)) (q (w 0x3dc405879d05ce 0x48403f872307d2 0x46e224837108f2 0xb9c3918a3d1595) (w 0x220c1f38779099e 0x189c08d87fb0f52 0x2bdc0e186110a5a 0x4462ac811100c2))) (q (q (w 0x146c46c823d0541 0x1cb41b884328237 0x28aa090c7890efa 0x184411e811b0636) (w 0x10cc39d411b8a36 0x46c3fa8843131e 0x3e400180750242 0x277409e8abd026e)) (q (w 0x5c08880c101ae 0x19c06d80510ab2 0x1aa439084728223 0xbec4ee878300fa) (w 0x1fd400b83e707ba 0x19c088853d012e 0x1caa088c0db00a2 0x264c0de82830e2a)))))) (q (q (q (q (q (w 0xdc423c81db069a 0x184404b8765002e 0x4443ac875f0a62 0x36c2ac80510a36) (w 0x57a088c0670892 0x287c09d84730f0a 0x12dc08389dd0f06 0x44428d875f108a)) (q (w 0x48603380db0102 0x1d0c1348063053d 0x1b9c437835d0cbe 0x289c1b889a505ce) (w 0x1ff444888750cb6 0x4de29681c31402 0xa0c2828a510411 0x1b9c3a8865f037a))) (q (q (w 0x76c1b889a5096e 0x147409b87590eca 0x25c2e880170a5a 0x20408881210c22) (w 0x144033851b01b6 0x25ac50d820681b7 0x25ec39487250cbe 0x1d1c1ac80630606)) (q (w 0x1e3414188b30156 0x11e425b85bd099e 0x280451f88870892 0x14b443c88a70f5e) (w 0x25c03081c30c4e 0x13cc28d82b30c22 0x1863b582d31002 0x290450f84730005)))) (q (q (q (w 0x1eba031c1b705a6 0x18c07180ff149e 0x12dc3c684790892 0x2c26b8af48223) (w 0x40c07c8003076e 0x1814300851700c6 0x12dc3c68111114e 0x1e14352410385a6)) (q (w 0x6dc23983b70276 0xbbc3aa84b70f1a 0xb4c01e8ab3020e 0x221c08188788223) (w 0x3e403141038222 0x6dc03e80710006 0x2124081832705a6 0x19c06d876b00c2))) (q (q (w 0x294414f406180a2 0x6f4141865f0a0a 0x1ccc3af86e70c22 0x14c428d801715b2) (w 0x18e1b885590eb2 0x18c4ae8ad90101 0x1d643b584b70ea2 0x18424a88f10932)) (q (w 0x186279806700a2 0x1fec3fe852f0271 0x18e2ac8495091a 0x16e42d880f3055d) (w 0x3dc1b1407185e6 0x15642978371090e 0x1c6c07282ae81b7 0xbcc35c89390c5e))))) (q (q (q (q (w 0x1ff4322836681cb 0xf4419286770f3a 0x29c42d9880b055e 0x1c406d87fb1556) (w 0x2b6417980d30ab2 0x12ec3c885ee81e7 0x12a410c84fb1016 0x34c23d83670f3a)) (q (w 0xe3c19283cc81ef 0x12d407b87fd0207 0x1cd42d681bb087e 0x23444718013055e) (w 0x1c4434486470c5e 0x1fec29e80f30e3a 0x34c031807101b6 0x1c656c855905e6))) (q (q (w 0x12e202bc18700ad 0x174c3ed86910c9e 0x19cc43e40db8cda 0x2bbc15180db133a) (w 0x16f415688a10396 0x86445380db8ba6 0x19429a80570f5e 0x9e444f886105e6)) (q (w 0x12a425a844901a6 0x1e402640f388f6 0x5427d811500ba 0x3cc43c853d087e) (w 0x560dd845708f6 0x16c54e894d0005 0x16e29e843f071e 0x1ebc453830d0fd9)))) (q (q (q (w 0x11b425d805d09ba 0xef427d405d8142 0x250a03cc4df0226 0x1e43d781870c56) (w 0x21e4032848700ba 0x6ec00a888700b6 0x56069827905e6 0x11ec43c8909110d)) (q (w 0x49409780e3090e 0x17c00986830c52 0x543a34013832e 0x4e06982f30026) (w 0x12d413c82f301b5 0x154200ac4490952 0x139427f808b0862 0x5445386050662))) (q (q (w 0x15c3a387af0376 0x1fa4443806501de 0x11d424a848d10f2 0x227c40080d30026) (w 0x4e179807110c2 0x1ebc2b784cf04c5 0x8cc181831d0cce 0x28fc459823106b2)) (q (w 0x19b40e58aef0546 0x11242de82ad1142 0x1d1c212889f10c2 0x12a425a85d30506) (w 0x22cc0a5815a802b 0x10b428f875507ca 0x17442028503147e 0x54443848d141e))))))) (q (q (q (q (q (q (w 0x184404b8879037a 0x17842c94015859a 0x61409786430dfa 0xb9c1ac831d0f5e) (w 0x121c21280d3002a 0x1d1c2828223114e 0x12c43c87e90156 0x25c0de828311b2)) (q (w 0x200442482cd0c22 0x5600981230a36 0xb3430881bd0505 0x25a025c8430e82) (w 0x1dbc2aa4057859a 0xddc1b683c100aa 0x11ec0ed853101a6 0x1cec21f805b108a))) (q (q (w 0x14f424a80571096 0x18fc32b84350096 0x76c13e83e90ef2 0x34c033851b0a62) (w 0x109420789568097 0x1fec2c287350a5e 0x236402b886f04d2 0x1fd41668611037a)) (q (w 0x146c17382ed0096 0x19c00a85590026 0x12e03080d300a2 0x6fc1b889eb0035) (w 0x1fec2c2852d0e6a 0x6f402b85d10506 0x1fd403182cd0c22 0x4c28d804b07ce)))) (q (q (q (w 0x34c0288067002a 0x1e0a009c01700c2 0x1e2200ac78d15b2 0x1df400a827d00ae) (w 0x4c00b84b70f1a 0x4e033805100c2 0x56424827d1085 0x4ca009c013008d)) (q (w 0x1e4c564813b08e6 0x9b41788a4b120e 0xc3439f8681067e 0x1264169851b05e6) (w 0x280200dc8b7020e 0x213a025c49905a6 0x12c57b83c70036 0x41c3da82ef13ea))) (q (q (w 0x1264403803d1566 0xbcc473829e8037 0x46c3a5884f14aa 0x3e402a850f00ea) (w 0x6dc51c8abd027a 0x12dc1a687930182 0x6c446844908f2 0xdc43b882d30932)) (q (w 0x76c43f87e904fa 0x201c02388a3002e 0x241c04180348037 0x12dc22387930e96) (w 0xc0c52583ca806b 0x293411f80830182 0x22dc01a87b50b02 0xb4c56a8605079a))))) (q (q (q (q (w 0x125429e88a303b6 0x5c02b884f05e6 0x16f422d4035808e 0xee445b84bb0702) (w 0x6ec21f826709f6 0xd9c199874b0f6a 0xdb446886450086 0xad42c5866f0cee)) (q (w 0xd43b8898d08f6 0x14f445181db0892 0x15c42782f3092a 0x223201ac047002e) (w 0x14f424a80350206 0x14400988070036 0x6e051801380ce 0x1dac0408ad90ee5))) (q (q (w 0xf62568808806b 0x2b6404e404b80a2 0x18940154057802e 0x1a1c31486d50fae) (w 0x229417989430d06 0x15c44f888708fe 0x5c06180cf0336 0x218456c886c80af)) (q (w 0x84015405b802e 0x1a0c34386290daa 0x2b64179889f1286 0x66c00b847f013a) (w 0x2b64447402180b6 0x16c02b8021110e 0x8602580170036 0x8403382cd0435)))) (q (q (q (w 0xb4c00d804b006a 0x822010c067002e 0x250c1a289df0072 0x14c40ed86810cae) (w 0x12442a6402b84f2 0xd43ac40398a7a 0x5c169801b00a2 0x9f43c6403580ce)) (q (w 0x2b6444040578f12 0x12b4074405b90f2 0x37202dc01500b6 0x240402a837706da) (w 0x76c298802b150e 0x121425680d3114a 0x14f410d819b04f2 0x6c028803d00b6))) (q (q (w 0x8422b8373002e 0x8603382cd006a 0x11ac2e885f10071 0x14f4248838f1586) (w 0x8445880668057 0x41c4c440359312 0x220201ac067006a 0xac25688a504fa)) (q (w 0x8400b804b006a 0xae13e87a88043 0x2bc2010c0210175 0x124c08382cb093e) (w 0xfba01ac6330f16 0x11425a83c3082a 0x34423c87050952 0x1b944cf8035110a)))))) (q (q (q (q (q (w 0xe6c1b884b7134a 0x76c298889510ba 0x224c3ff8ad9108e 0xc07c8af0806b) (w 0x1e2c319807d093e 0x23bc29e83dd096e 0x2b64423803510ee 0xe44980170ffe)) (q (w 0x1e4445080010c3d 0x16a401c88850ede 0x144c2288375089e 0x21dc44a885d134a) (w 0x1c8c35e863f04fa 0x227425a84a90ef2 0x224c2ac853103b6 0x17a450583d68003))) (q (q (w 0x16b40f382bf0606 0x1b9c31789e503f6 0x227417c85d30002 0xa0c30383e70b8e) (w 0x1d1425b878b0372 0x119432b8723086a 0xc3b4898b0ef2 0x146c56c8559108e)) (q (w 0x76c298889510ba 0x226c3ff8893002e 0x4c010801b00ce 0x2b6444d400180a2) (w 0x41668017108e 0x6c01088930ffe 0x602880670026 0xde42208a9d0e0d)))) (q (q (q (w 0x249c34085630e8a 0x644a682f3056a 0x34c43b838f0922 0xe0ed853704fa) (w 0x195c1a088a90409 0xdc40f3873f0d02 0xc0c16182f30a66 0x16fc479801910ee)) (q (w 0xb4c24981070ba2 0x76c29b80030ed2 0xe44988310002 0x4e06986390ac5) (w 0x1e2c47980d710e1 0x111c3d6873101fe 0xb4c13b8603113a 0xec17980130ed2))) (q (q (w 0xb4c4b0801b83fa 0xbcc009876911e2 0x7f422087450076 0x5fc49a402190ee) (w 0xbc07f813d0f5a 0x295c3d64027804e 0xda41c4817f034e 0x9e04187d9004e)) (q (w 0xd604181a701b1 0x12dc05981b30f15 0x9c1348035014e 0x2a2c3a280830782) (w 0x98400d889d07ba 0x23c41698961038e 0x8443b85370ed2 0xbcc418889303b6))))) (q (q (q (q (w 0x22140fe80010076 0x1484100401b8006 0x125c01680950b42 0x6843ec8a63016a) (w 0x2fc05c88a0804f 0x125c05b82010c3e 0x225442e87d906d6 0x16f402040358892)) (q (w 0x8042e280bf0976 0x2274301832a8073 0x38c0b884610b7a 0xd404980ad0072) (w 0xeec1c080270526 0x112444a88310fb2 0x1b401d84b50952 0x68443b80010a6e))) (q (q (w 0x8dc128821e804f 0x1bac2e983cb03fe 0x24428485c71556 0x1f4c32986370d8e) (w 0x15409580e70c46 0xd9c3b787ad004e 0x238c4ec86450e3a 0x12d41b6837511a2)) (q (w 0x19d433b862f0f16 0x12dc2c587450cde 0x34c23d8013056a 0xec22482f30036) (w 0x840fe889510ba 0x224c0ed8003110a 0x26ea00dc0011062 0xf7c19a8aab0ad6)))) (q (q (q (w 0x18bc00e86810e3a 0x32c1fb8191124e 0x95200ec5d305e6 0x1142de8791096a) (w 0x1c8c0e38705113a 0x162c39f86950d7a 0x112423c837105e6 0x225442e85830076)) (q (w 0x6c29981fd03b6 0x224c0008003110a 0x1da449783ae8007 0x211c034801904fa) (w 0x1f6400085830006 0x14a2001c8931062 0x1d14029811300ee 0x18fc3f2868f0f5a))) (q (q (w 0x262c0df84870d02 0x21da00dc7d90ed2 0x9ec06a801b074a 0x227417981f30a6e) (w 0x6e00c82d1038e 0x262c0cb84b5024d 0x225442e8769118e 0x8e2010c5bd05e6)) (q (w 0x23bc01880850b2e 0x8403d88db023e 0x21dc35d808f0e8a 0x227400c81f30a6e) (w 0x38c44282d1038e 0x4449801b070e 0xc3ff87d91062 0x641cd80c68033)))))))) (q (q (q (q (q (q (q (w 0x1ffc449801b070e 0x6600088310006 0xb4400c8199108d 0x429b80030ffe) (w 0x233a001c0171062 0x6614e83c5085e 0x288c30685370a46 0x15c3a8401b8002)) (q (w 0x543af4021896e 0x1d8404d816e802b 0x9e04f81a50016 0x2464018c021002d) (w 0x4ac1fd8766806b 0x1c4432388d111c6 0x2bc55585050e3a 0x12ec0b885570b2a))) (q (q (w 0x8c21c876107da 0x2c0608029005e 0x27c0d28027002a 0x15ac2bc80350516) (w 0x11d424681190036 0x38c3458a231232 0x174c0028009000e 0x26000860d002e)) (q (w 0x221c43a827d0ecd 0x183407880188047 0x69408085268033 0xaec00280070232) (w 0x14dc306800905a6 0x1d8400540278002 0x4b44554029941e 0xbe3448647068e)))) (q (q (q (w 0x1d942998371074d 0xc3439740358ed6 0xd406984b30026 0x754282802f0d3a) (w 0x128c0a981510066 0x104421c837b0016 0x5fc0dd808d09f2 0xa941c084690052)) (q (w 0x9c24681130a4e 0x7f4071801505e6 0x429b860d002e 0x2415d82cd05a6) (w 0x2943cb8118804f 0x1c306843d092a 0xc3419e402f800a 0x1dac39587530a66))) (q (q (w 0x4c3a04035890e 0xcc0ea80350eca 0x2c251815302a2 0x23427c843906f6) (w 0xa4089817f0376 0x149c2bc84690732 0x9c17984750a4a 0x7f4002802f002a)) (q (w 0x429b860d002e 0x2415d82cd05a6 0xb9423d865a8017 0x7f413b81970026) (w 0x1cf43a4801c804f 0x9c3a387430e5a 0x264c26982f304ea 0xd7c16682d3002e))))) (q (q (q (q (w 0x10f424a80a50232 0x24169800b0062 0x38c00085370c1a 0x1a2004c005000e) (w 0x160c3ae82dd04fa 0x13f2005c01703fa 0x2c098891f08d2 0x20cc54d80190ba2)) (q (w 0x429b860d0012 0x2602381fd000a 0x141cc802f0ad9 0x61c259401d808e) (w 0xe3c3ce8585061a 0x149c2bc801d0226 0x1fd406982f30a4a 0xb3416882bb0eb2))) (q (q (w 0x14dc00b80e305a6 0x760008009008e 0x5fc22184bb09fd 0x234409482210d6e) (w 0x16f435c86af0c8e 0x1fec3fe80d300fe 0x12340e688010eb2 0x1a2c511891908ea)) (q (w 0x38c3068017003a 0x1e0200ec0010012 0x123426f84b71606 0x1fcc0f6811d022e) (w 0x18340048047003a 0x1600280070002 0x1e00283290001 0x7cc51189190f1d)))) (q (q (q (w 0x14dc0e3880b05a2 0x1c00280010013 0x220c13e8774803b 0xaa2014c8a7004f) (w 0x1dd413e8883005e 0xbe00b81c705a6 0xbc3458919004d 0x740e38047114e)) (q (w 0x40028007002e 0xbcc3348256800b 0x34c13e809910a6 0x22443ba87b908f6) (w 0xaac4a5845f03b6 0x240e38047114e 0x400b80050b06 0x76014880a800f))) (q (q (w 0x1e00080070651 0x1fca00cc04f0031 0x162a005c2d70016 0xbcc07280370a16) (w 0x25940a082dd004f 0x11244198835002e 0x209c4de875d08f6 0xbe3cb87808053)) (q (w 0x172401484b7087a 0xc602380010c1a 0xae400b8965004d 0x246400c89bd0282) (w 0x20d441380311446 0x14dc23d84491066 0x9e023875d0002 0x6c4005806f061d)))))) (q (q (q (q (q (w 0x20bc0068047004e 0xc000860d0f8a 0x2b940a0400d9066 0x1b04480844d0976) (w 0x1f940c386810966 0x42c17987a110b6 0x11c00586f1104e 0x1744580801712ca)) (q (w 0x38c3ae800d091a 0x183400385e5000a 0x20cc00180010a6e 0x11a42178354801b) (w 0xdac48f80fb029e 0x1a2c09882b9009e 0x1f1400681ed0932 0x14000860d0a6e))) (q (q (w 0x10f457c400d8006 0x140a013c04f0732 0x1d4a018c11902d6 0x1c741868647024a) (w 0x155c555899b1326 0x6ec569810f10be 0xf0402a80890152 0xf24281837f02fe)) (q (w 0x9c018810909e2 0x17940718399087a 0xb34169860d002e 0x9e2e9804f05a2) (w 0x1a8437f827d0d4d 0x9c086838f0d4a 0x1494023804f0af2 0x1c00285c90a4e)))) (q (q (q (w 0xb4c0008537002e 0x1d7a013c2bb05a2 0x1d443a9828b149e 0x38c37f84b70212) (w 0x1fd2018c44908ea 0x92c3d44015802a 0x179408a8a4f0f3a 0x6043d740338892)) (q (w 0x34c224824b00ae 0x1e74066877c806b 0x54034828b006a 0xce48c85830066) (w 0x2b34353824b0d49 0x38c01880330212 0xc6246891908ea 0x7e401880230ff9))) (q (q (w 0x31c07e852703ce 0x24640238019091a 0x5c013868b1446 0x14dc0028007001a) (w 0x7a002c0030002 0x17a42548729017a 0x188400a823305e6 0x174c160830301ea)) (q (w 0xac3d7400781a6 0x11c003803301d6 0x15ac3c781e708ea 0x8c2de8a410036) (w 0x71c2c88387003a 0x142b28a23091a 0x14dc00180171232 0x1cfc39140078002))))) (q (q (q (q (w 0xa2c3af82f30bd2 0x12dc29983710ea2 0x16f4003876b11e2 0x174c16083030046) (w 0x71c2c88387003a 0x24642b28a23091a 0x6c2b58047002e 0xc00080051482)) (q (w 0x1fc55086ae800f 0x20043fd85bd01a6 0x15ac00387fd0eb2 0x7400d83030ba6) (w 0x12341c38a410582 0x288c0e38919008e 0xc00b80050aca 0x17fc00e40078002))) (q (q (w 0x1e742d685b30eee 0x18bc12b8059055e 0x1ae4340863f0e46 0x1fec2c2807f037e) (w 0x1ff440187f71002 0x72006c2f301a6 0x660008017038e 0xc0c1968233003d)) (q (w 0x12a42e982f301a6 0x231200dc5e5022a 0x69421c82a7009a 0x7c2e48502803f) (w 0x179408a81a50036 0x11ec00c80210b7a 0xb3400a800d0046 0x1c1688047002e)))) (q (q (q (w 0x430680050aca 0x15ac1d5401b8006 0x155c2af83df0e82 0x215407082b50026) (w 0x6c13e81db10f6 0x3401180190bca 0x54069804705e6 0xc30680170aca)) (q (w 0xb4416680010a6e 0x155c2ee400d800e 0x18bc340871d1556 0xbcc2e9843d124e) (w 0x6606980168027 0x12dc3ce87970ef9 0xad40ed865b0996 0x5c17980130032))) (q (q (w 0x12a42a94019887a 0x1dbc22d867d0c3e 0x20dc46886450702 0xdb41ba866f0cee) (w 0x34c25a858b056a 0x76c2de847b0892 0x22f425d80ec8037 0xbec28184f902fe)) (q (w 0x20fc42585bd0036 0x5c00c86b10fea 0x12540238537087a 0x1e3200cc0010c1a) (w 0x11ec25b81150f2e 0x10f400c88871092 0x183424a81c7008e 0x5fc2a540198002))))))) (q (q (q (q (q (w 0x154021812f0e9e 0xdb433b83c10c8a 0x11ec179858b056a 0x214c0ed80d30892) (w 0x6400488a71122 0x10f424a8047038e 0x14dc0018017001a 0x1c16882cd0002)) (q (w 0x36015879c8013 0x1eba00dc1870f49 0x34c00e801b001a 0x243400a84bb05e6) (w 0xf1c023890908da 0x142b28009091a 0x429b8003002e 0x2600382d1059a))) (q (q (w 0x2c0412c802d0161 0x1d9c22185a30b4a 0x8340bf872b04d2 0x1c8c1a0826d067e) (w 0x5c179873f0d02 0x1d643b5853306e2 0x15943a9830d05a2 0x429b80030c1a)) (q (w 0x952006c0070102 0x162c00ac791008a 0x16f423c8705096a 0x3448687670892) (w 0x76c3b681c90b06 0x1cfc39186bd0d2a 0x14cc040804705e6 0x1d643b5801706e2)))) (q (q (q (w 0x400180050aca 0x412006c00705a2 0x1d9c28185df0376 0x4c15a89091326) (w 0x344788765087a 0x11c17981c70eea 0x1d643b5808103b6 0x5c00285650012)) (q (w 0x429b80030c1a 0x62004c00705a2 0x9f419b87d1121a 0x1f742cf859d058e) (w 0x89c116806b0f7a 0xb34168800903a6 0x429b8017000e 0x1e82003c0050006))) (q (q (w 0xbcc26584b7005e 0x20f44848017105e 0x26402381c7104e 0x160c1cd843d092a) (w 0x43068007000a 0xa402340098006 0x12ec00d400d905e 0x1cc3d0846d05e6)) (q (w 0x2594006848d121a 0x209c416801704fa 0xca441981230016 0x240018001000a) (w 0x1ddc02c400b800e 0x20d4414882705e6 0x362de85d3002e 0x1f1421780490269))))) (q (q (q (q (w 0x15ec09a4013852e 0xa5c00987c50b46 0x191c31788e3001a 0x1fc35c86af0d12) (w 0xca449f8047105e 0x259413e87f30016 0x20b40918833002e 0x14dc30680070012)) (q (w 0x52004c0030002 0x12d435e8723007e 0x14cc23c834d0e7e 0x16f422481db06e2) (w 0x10f442c830e8017 0x243ae80470c1a 0x360018001000e 0xbbc49b843910b1))) (q (q (w 0x2c3c0882f059e 0xbcc006882d096e 0x5c413883d008e 0x126457b87f3038e) (w 0x20cc004875d03da 0x140038829106a 0x14dc2c180030c1a 0x1625680038002)) (q (w 0x78c0f240079076 0xec4146800f1266 0x1e3c58c804f071e 0x17440ef8527044a) (w 0x14dc00382d103e6 0x1404e40098002 0xc11a80de8017 0xe3c2e88527000e)))) (q (q (q (w 0x2c00085370922 0xb4c24985d0801b 0x34440827d0ee6 0x2c00288a51012) (w 0x429b8007002e 0x941b540098012 0x2b0c48183970b32 0x2400180010a6e)) (q (w 0x2e00382d104f6 0xb4c00181071161 0x21c452400d800e 0x2204447800d0ee6) (w 0x20240f9800a801b 0x143f5888f001a 0xc2568011000e 0x29406480c4800b))) (q (w 0x165c05d84571212 0x14dc00285c11586 0x400480070006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h42 h46 h64 h115 h122 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1465315 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1011 u28 28),Z1983,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z184,(R Z4112 u126 126),Z184,Z184⟩,Z1215,Z2232,Z3615⟩,⟨Z545,(R (R Z1548 u90 90) u126 126),Z2486,Z3831⟩,⟨Z778,Z1765,Z2856,(R Z3945 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),Z2028,Z3323⟩,⟨⟨Z331,(R Z4143 u114 114),Z331,Z331⟩,Z1231,(R u101 Z2317 101),Z3663⟩,⟨Z564,Z1587,(R u115 Z2639 115),Z3881⟩,⟨Z805,Z1825,Z2908,(R Z3965 u27 27)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),Z2056,Z3434⟩,⟨Z459,(R (R Z1390 u89 89) u123 123),Z2387,Z3721⟩,⟨Z645,(R (R Z1629 u28 28) u64 64),(R u115 Z2683 115),Z3906⟩,⟨Z821,Z1870,(R u124 (R u122 Z3090 122) 124),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z159,(R Z4087 u114 114),Z159,Z159⟩,(R u85 Z1168 85),Z2194,Z3519⟩,⟨(R (R Z510 u90 90) u106 106),(R u85 Z1475 85),Z2416,Z3778⟩,⟨Z747,(R u37 (R u1 Z1666 1) 37),Z2776,Z3926⟩,⟨Z903,(R u101 Z1932 101),(R u46 Z3178 46),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1015 u28 28),(R u101 Z1995 101),Z3298⟩,⟨⟨Z188,Z4127,Z188,Z188⟩,Z1219,Z2241,Z3619⟩,⟨Z550,Z1561,Z2553,Z3854⟩,⟨Z784,(R Z1788 u51 51),Z2865,Z3949⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4051 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z2033,Z3331⟩,⟨⟨Z396,Z4154,Z396,Z396⟩,Z1293,(R u46 (R u42 Z2335 42) 46),Z3670⟩,⟨(R Z588 u28 28),Z1592,(R (R u115 Z2645 115) u123 123),Z3886⟩,⟨Z809,Z1842,(R u57 Z2920 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4071 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R u57 (R u42 Z2067 42) 57),Z3449⟩,⟨(R u42 Z469 42),Z1425,Z2392,Z3752⟩,⟨Z651,Z1634,(R u124 Z2693 124),Z3912⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u124 (R u122 Z3094 122) 124),Z3988⟩⟩,⟨⟨⟨Z172,Z4095,Z172,Z172⟩,Z1182,Z2214,Z3525⟩,⟨Z517,Z1501,Z2424,Z3810⟩,⟨Z756,(R u101 (R u65 Z1692 65) 101),(R (R Z2804 u114 114) u126 126),Z3931⟩,⟨Z942,(R u101 Z1938 101),(R Z3233 u64 64),(R Z4013 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4036 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,Z2011,(R u124 Z3309 124)⟩,⟨⟨(R Z269 u5 5),Z4132,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1223,(R u124 Z2257 124),Z3645⟩,⟨Z556,Z1573,(R Z2562 u58 58),Z3873⟩,⟨Z789,Z1800,(R Z2884 u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4056 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3341⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2343 46),Z3708⟩,⟨Z597,Z1598,Z2660,Z3898⟩,⟨Z813,Z1853,(R u57 Z2924 57),Z3975⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4077 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u46 (R u42 Z2128 42) 46),Z3501⟩,⟨(R u42 Z474 42),(R u124 Z1429 124),Z2402,Z3760⟩,⟨Z698,Z1642,(R u37 (R u21 Z2720 21) 37),Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),(R u124 (R Z3103 u123 123) 124),Z3994⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,Z1193,(R Z2221 u123 123),Z3564⟩,⟨Z530,Z1512,Z2434,Z3823⟩,⟨Z768,(R u42 Z1726 42),Z2816,Z3936⟩,⟨Z970,(R u37 Z1959 37),Z3245,(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4041 u90 90),Z35,Z35⟩,(R u21 Z1046 21),Z2020,Z3318⟩,⟨⟨Z290,Z4137,Z290,Z290⟩,Z1227,(R u124 Z2268 124),Z3656⟩,⟨Z560,Z1583,(R Z2567 u58 58),Z3877⟩,⟨Z795,Z1813,Z2894,Z3961⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4061 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),Z2051,Z3424⟩,⟨⟨(R u1 Z408 1),(R Z4167 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1373,(R u46 Z2353 46),Z3715⟩,⟨Z615,Z1606,(R u115 Z2679 115),(R Z3902 u27 27)⟩,⟨Z817,Z1865,(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨Z150,Z4083,Z150,Z150⟩,(R u85 Z1156 85),Z2188,Z3510⟩,⟨(R u42 Z479 42),(R u124 Z1439 124),Z2412,Z3764⟩,⟨(R Z720 u110 110),Z1655,Z2764,Z3922⟩,⟨Z896,Z1905,(R u57 Z3118 57),Z4000⟩⟩,⟨⟨⟨Z180,(R Z4106 u114 114),Z180,Z180⟩,Z1200,(R u42 Z2225 42),Z3570⟩,⟨Z541,Z1518,(R Z2482 u110 110),Z3827⟩,⟨Z773,Z1751,(R u115 Z2838 115),Z3941⟩,⟨(R u115 Z982 115),(R u37 Z1970 37),(R (R Z3258 u123 123) u125 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1012,(R u101 Z1985 101),(R u124 Z3295 124)⟩,⟨⟨Z185,Z4113,Z185,Z185⟩,Z1216,(R u42 Z2234 42),Z3616⟩,⟨Z546,Z1553,(R Z2487 u110 110),Z3832⟩,⟨Z780,Z1770,Z2859,Z3946⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4048 u90 90) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2029,Z3325⟩,⟨⟨Z334,(R Z4144 u114 114),Z334,Z334⟩,(R u57 Z1242 57),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3665⟩,⟨Z565,Z1588,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3882⟩,⟨Z806,Z1831,Z2910,Z3966⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4067,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),Z2057,Z3436⟩,⟨Z462,(R (R Z1391 u89 89) u123 123),Z2388,Z3722⟩,⟨Z647,(R Z1630 u64 64),(R u124 Z2690 124),Z3908⟩,⟨Z822,(R u37 (R Z1888 u5 5) 37),(R u124 (R u122 Z3091 122) 124),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z160,(R Z4088 u114 114),Z160,Z160⟩,(R u85 Z1169 85),Z2195,Z3521⟩,⟨Z512,(R u85 Z1481 85),Z2417,Z3780⟩,⟨Z748,(R u37 (R u1 Z1672 1) 37),Z2777,Z3927⟩,⟨Z921,(R u101 Z1934 101),(R (R Z3180 u58 58) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,(R u101 Z1996 101),Z3300⟩,⟨⟨Z190,Z4128,Z190,Z190⟩,Z1220,Z2254,Z3620⟩,⟨Z551,Z1562,Z2554,Z3861⟩,⟨Z785,Z1796,(R Z2880 u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4052 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z2042,Z3333⟩,⟨⟨Z400,Z4155,Z400,Z400⟩,Z1305,(R u46 (R u42 Z2340 42) 46),Z3680⟩,⟨(R Z589 u28 28),Z1595,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3895⟩,⟨Z810,Z1843,(R u57 Z2921 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4073,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z3460⟩,⟨Z471,Z1426,Z2394,Z3756⟩,⟨(R Z670 u69 69),Z1637,(R u37 (R u21 Z2710 21) 37),Z3914⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u124 Z3095 124),Z3990⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,Z1187,(R (R Z2217 u105 105) u123 123),Z3531⟩,⟨Z519,Z1504,Z2427,Z3816⟩,⟨Z757,(R u101 (R u65 Z1698 65) 101),Z2806,(R Z3932 u114 114)⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1941 101),(R Z3234 u64 64),(R Z4014 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4037 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z2016,Z3310⟩,⟨⟨Z284,(R Z4133 u114 114),Z284,Z284⟩,Z1224,(R u124 Z2259 124),Z3652⟩,⟨Z557,(R Z1579 u27 27),(R Z2563 u58 58),Z3874⟩,⟨Z792,(R u115 Z1801 115),(R Z2885 u64 64),Z3957⟩⟩,⟨⟨⟨Z87,(R (R Z4057 u27 27) u114 114),Z87,Z87⟩,Z1076,Z2048,Z3351⟩,⟨⟨Z404,Z4161,Z404,Z404⟩,(R Z1313 u58 58),(R u46 Z2345 46),Z3710⟩,⟨Z598,Z1599,Z2663,Z3899⟩,⟨Z814,Z1859,(R u57 Z2925 57),Z3976⟩⟩,⟨⟨⟨Z139,Z4078,Z139,Z139⟩,(R u21 Z1142 21),(R u46 (R u42 Z2135 42) 46),Z3505⟩,⟨(R u42 Z475 42),(R u124 Z1430 124),Z2406,Z3761⟩,⟨Z699,Z1647,(R u101 (R u85 Z2736 85) 101),Z3919⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),(R u57 Z3106 57),Z3997⟩⟩,⟨⟨⟨Z177,Z4102,Z177,Z177⟩,Z1195,(R (R Z2222 u105 105) u123 123),Z3566⟩,⟨(R Z533 u27 27),Z1513,Z2435,Z3824⟩,⟨Z770,(R u42 Z1727 42),(R Z2829 u51 51),(R Z3938 u126 126)⟩,⟨(R u115 Z971 115),(R u37 Z1960 37),Z3246,(R Z4018 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u90 90) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z2021,Z3319⟩,⟨⟨Z291,(R Z4139 u126 126),Z291,Z291⟩,Z1228,(R u124 Z2269 124),Z3658⟩,⟨Z561,Z1584,(R u115 Z2626 115),Z3878⟩,⟨Z796,Z1818,Z2905,Z3962⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4063 u27 27) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),Z2052,Z3427⟩,⟨(R u65 Z434 65),Z1375,Z2382,Z3716⟩,⟨Z616,Z1609,(R u115 Z2680 115),Z3903⟩,⟨Z818,Z1867,(R (R u57 Z2929 57) u58 58),Z3981⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,(R u85 Z1157 85),Z2191,Z3512⟩,⟨Z486,(R u124 Z1440 124),Z2413,Z3769⟩,⟨(R Z721 u110 110),Z1657,Z2765,(R Z3923 u90 90)⟩,⟨Z898,(R u46 (R u37 Z1907 37) 46),(R u46 Z3166 46),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z181,Z4108,Z181,Z181⟩,Z1201,(R u42 Z2227 42),Z3610⟩,⟨Z542,Z1519,(R Z2483 u110 110),Z3828⟩,⟨Z774,(R (R Z1759 u106 106) u114 114),(R u115 Z2839 115),Z3942⟩,⟨Z983,(R u37 Z1971 37),(R (R Z3259 u123 123) u125 125),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),(R u101 Z1986 101),(R u124 Z3296 124)⟩,⟨⟨Z186,Z4124,Z186,Z186⟩,Z1217,(R u42 Z2236 42),Z3617⟩,⟨Z547,Z1556,(R Z2511 u51 51),Z3833⟩,⟨Z782,Z1774,Z2862,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4049 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),Z2030,Z3327⟩,⟨⟨Z335,(R (R Z4146 u114 114) u126 126),Z335,Z335⟩,(R u57 Z1245 57),(R u46 (R u42 Z2330 42) 46),Z3666⟩,⟨(R Z586 u28 28),Z1589,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3883⟩,⟨Z807,Z1839,Z2911,Z3967⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4069,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),Z2058,Z3437⟩,⟨(R u42 Z463 42),(R Z1392 u123 123),Z2389,Z3724⟩,⟨Z648,(R (R Z1631 u28 28) u64 64),(R u124 Z2691 124),Z3909⟩,⟨Z823,(R u101 Z1889 101),(R u124 (R u122 Z3092 122) 124),(R Z3986 u27 27)⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R u85 Z1170 85),Z2201,Z3522⟩,⟨Z513,(R u85 Z1487 85),Z2418,Z3782⟩,⟨Z749,(R u37 (R u1 Z1677 1) 37),Z2795,Z3928⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1935 101),Z3211,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4034 u27 27) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u101 Z1998 101),(R u124 Z3307 124)⟩,⟨⟨Z192,Z4129,Z192,Z192⟩,Z1221,(R u124 Z2255 124),Z3632⟩,⟨Z554,Z1563,Z2557,Z3866⟩,⟨Z786,(R u115 Z1797 115),(R Z2881 u64 64),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4053 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),Z2043,Z3337⟩,⟨⟨Z401,(R Z4158 u126 126),Z401,Z401⟩,(R (R Z1310 u28 28) u58 58),(R u46 (R u42 Z2341 42) 46),Z3689⟩,⟨(R Z590 u28 28),Z1596,Z2647,Z3896⟩,⟨Z811,Z1844,(R u57 Z2922 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1131 21),(R u46 (R u42 Z2118 42) 46),Z3467⟩,⟨(R u42 Z472 42),(R u124 Z1427 124),Z2399,Z3758⟩,⟨Z671,Z1640,(R u37 (R u21 Z2716 21) 37),(R Z3916 u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u124 Z3097 124),Z3991⟩⟩,⟨⟨⟨Z174,(R Z4099 u126 126),Z174,Z174⟩,Z1189,(R (R Z2219 u105 105) u123 123),Z3560⟩,⟨Z521,Z1507,Z2432,Z3820⟩,⟨Z762,Z1712,Z2814,Z3934⟩,⟨Z967,(R Z1957 u110 110),(R Z3235 u64 64),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4038 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1040,Z2017,(R Z3314 u126 126)⟩,⟨⟨Z287,Z4135,Z287,Z287⟩,Z1225,(R u124 Z2266 124),Z3653⟩,⟨Z558,Z1580,(R Z2565 u58 58),Z3875⟩,⟨Z793,(R u115 Z1808 115),Z2889,(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z88,(R Z4059 u27 27),Z88,Z88⟩,(R u21 Z1085 21),Z2049,Z3353⟩,⟨⟨Z405,(R Z4163 u126 126),Z405,Z405⟩,(R (R Z1314 u28 28) u58 58),(R u46 (R u42 Z2346 42) 46),Z3712⟩,⟨Z612,Z1600,Z2666,Z3900⟩,⟨Z815,Z1862,(R u57 Z2926 57),Z3977⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u21 Z1144 21),(R (R u42 Z2141 42) u58 58),Z3508⟩,⟨Z476,Z1437,Z2409,Z3762⟩,⟨Z708,Z1653,(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨Z883,(R u101 Z1901 101),(R u57 Z3112 57),Z3998⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,Z1196,Z2223,Z3568⟩,⟨(R Z538 u27 27),Z1515,(R Z2460 u64 64),Z3825⟩,⟨Z771,(R u42 Z1732 42),(R Z2832 u51 51),Z3939⟩,⟨(R u115 Z972 115),(R u37 Z1961 37),Z3247,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4044 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1057 21),Z2023,Z3321⟩,⟨⟨Z293,Z4140,Z293,Z293⟩,Z1229,(R Z2271 u106 106),Z3660⟩,⟨Z562,Z1585,(R u115 Z2627 115),Z3879⟩,⟨Z797,Z1821,Z2906,Z3963⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4064 u27 27),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1105 85),Z2054,Z3432⟩,⟨(R u65 Z443 65),Z1384,Z2383,Z3718⟩,⟨Z617,(R Z1627 u28 28),(R u124 (R u115 Z2681 115) 124),Z3904⟩,⟨Z819,Z1868,(R u57 Z3011 57),Z3982⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,(R u85 Z1159 85),Z2192,Z3514⟩,⟨Z496,(R Z1441 u90 90),Z2414,Z3775⟩,⟨(R Z723 u110 110),Z1658,Z2768,(R Z3924 u27 27)⟩,⟨Z899,(R u46 (R u37 Z1910 37) 46),Z3167,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z182,Z4109,Z182,Z182⟩,Z1202,Z2228,Z3613⟩,⟨Z543,Z1529,(R Z2484 u110 110),Z3829⟩,⟨Z775,(R (R Z1762 u106 106) u114 114),(R u115 Z2849 115),Z3943⟩,⟨Z989,(R u37 Z1972 37),(R (R Z3260 u123 123) u125 125),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R u101 Z1987 101),(R u124 Z3297 124)⟩,⟨⟨Z187,(R Z4125 u114 114),Z187,Z187⟩,Z1218,(R u42 Z2238 42),Z3618⟩,⟨Z548,Z1557,Z2548,Z3835⟩,⟨Z783,Z1783,Z2863,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),Z2031,Z3328⟩,⟨⟨(R Z352 u69 69),(R Z4147 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1256 u27 27),(R u46 Z2332 46),Z3668⟩,⟨Z587,Z1591,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3885⟩,⟨Z808,Z1841,(R u57 Z2919 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4070,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z2061,Z3439⟩,⟨Z465,(R (R Z1393 u89 89) u123 123),Z2390,Z3746⟩,⟨Z650,(R (R Z1632 u28 28) u64 64),Z2692,(R Z3910 u114 114)⟩,⟨Z830,(R u101 Z1890 101),(R u124 (R u122 Z3093 122) 124),Z3987⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,(R u85 Z1171 85),Z2205,Z3524⟩,⟨Z516,Z1500,Z2420,Z3783⟩,⟨Z751,(R u37 (R u1 Z1678 1) 37),(R (R Z2801 u114 114) u126 126),Z3930⟩,⟨Z936,(R u101 Z1937 101),(R Z3232 u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u101 Z2000 101),(R u124 Z3308 124)⟩,⟨⟨Z193,(R Z4131 u126 126),Z193,Z193⟩,Z1222,Z2256,Z3635⟩,⟨Z555,Z1569,Z2560,Z3868⟩,⟨Z787,(R u115 Z1799 115),Z2882,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4055 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z2045,Z3339⟩,⟨⟨Z402,(R Z4159 u126 126),Z402,Z402⟩,(R (R Z1311 u28 28) u58 58),(R u46 (R u42 Z2342 42) 46),Z3707⟩,⟨(R Z591 u28 28),Z1597,Z2659,Z3897⟩,⟨Z812,Z1849,(R u57 Z2923 57),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u46 (R u42 Z2122 42) 46),Z3500⟩,⟨Z473,Z1428,Z2401,Z3759⟩,⟨(R u46 Z678 46),Z1641,(R u37 (R u21 Z2719 21) 37),Z3917⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u124 Z3098 124),Z3993⟩⟩,⟨⟨⟨Z175,(R Z4100 u126 126),Z175,Z175⟩,Z1191,(R (R Z2220 u105 105) u123 123),Z3563⟩,⟨Z525,Z1511,Z2433,Z3821⟩,⟨Z763,(R u42 Z1723 42),Z2815,Z3935⟩,⟨(R u115 Z969 115),Z1958,(R Z3236 u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4040 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z2019,Z3317⟩,⟨⟨Z288,Z4136,Z288,Z288⟩,Z1226,Z2267,Z3654⟩,⟨Z559,Z1582,(R Z2566 u58 58),Z3876⟩,⟨Z794,(R u115 Z1811 115),Z2893,Z3960⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4060 u27 27),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1102,Z2050,Z3372⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,Z1372,(R u46 (R u42 Z2348 42) 46),Z3713⟩,⟨Z614,Z1603,(R u124 (R u115 Z2678 115) 124),(R Z3901 u90 90)⟩,⟨Z816,Z1863,(R u57 Z2927 57),(R Z3979 u126 126)⟩⟩,⟨⟨⟨Z149,Z4080,Z149,Z149⟩,(R u21 Z1145 21),Z2170,Z3509⟩,⟨(R u42 Z478 42),(R u124 Z1438 124),Z2411,Z3763⟩,⟨(R Z719 u110 110),Z1654,Z2753,Z3921⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z3999⟩⟩,⟨⟨⟨Z179,Z4105,Z179,Z179⟩,Z1199,(R u42 Z2224 42),Z3569⟩,⟨Z539,Z1516,Z2471,Z3826⟩,⟨Z772,Z1735,(R u115 Z2837 115),Z3940⟩,⟨(R u115 Z980 115),(R u37 Z1969 37),Z3257,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4045 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,Z3322⟩,⟨⟨Z308,(R Z4142 u114 114),Z308,Z308⟩,Z1230,(R u46 (R u37 Z2278 37) 46),Z3661⟩,⟨Z563,Z1586,(R u115 Z2630 115),Z3880⟩,⟨Z804,Z1822,Z2907,(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4065,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),Z2055,Z3433⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1389 u89 89) u123 123),Z2385,Z3719⟩,⟨(R Z643 u5 5),(R (R Z1628 u28 28) u64 64),(R u124 (R u115 Z2682 115) 124),Z3905⟩,⟨Z820,Z1869,(R u124 (R u122 Z3089 122) 124),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z158,Z4086,Z158,Z158⟩,(R u85 Z1166 85),Z2193,Z3515⟩,⟨(R (R Z509 u90 90) u106 106),Z1447,Z2415,Z3776⟩,⟨Z724,Z1659,Z2771,Z3925⟩,⟨Z901,(R u46 (R u37 Z1913 37) 46),(R u46 Z3168 46),Z4006⟩⟩,⟨⟨⟨Z183,Z4110,Z183,Z183⟩,Z1213,Z2230,Z3614⟩,⟨Z544,Z1540,(R Z2485 u110 110),Z3830⟩,⟨Z777,(R (R Z1763 u106 106) u114 114),(R u115 Z2850 115),(R Z3944 u90 90)⟩,⟨(R Z1010 u28 28),(R u37 Z1974 37),(R Z3262 u123 123),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
