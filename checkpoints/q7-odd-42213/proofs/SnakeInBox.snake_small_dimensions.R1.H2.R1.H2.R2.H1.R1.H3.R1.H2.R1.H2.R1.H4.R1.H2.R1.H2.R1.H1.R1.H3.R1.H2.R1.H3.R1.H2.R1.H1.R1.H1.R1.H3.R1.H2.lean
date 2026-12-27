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
private def s1562890 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12886237248) (lf 155655) (lf 155655)) (lf 11342766215) (lf 14027448519) (lf 2089087)) (node (node (lf 92919001325701) (lf 876611) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 6510288983) (lf 3375401)) (node (lf 118207768879251) (lf 95509714830349899919622172) (lf 9371950412022486253726) (lf 3473751)) (node (lf 18144022437905) (lf 109964384813188) (lf 131957302050988) (lf 9664225296))) (node (node (node (lf 2483200005) (lf 1015843) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 62128917192781) (lf 17249067233)) (node (node (lf 927837190414786694) (lf 13422788680) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751733905) (lf 123709622395033) (lf 3424565)) (node (lf 10330573011789929414664) (lf 69823216705567) (lf 59930162520101) (lf 3391845)) (node (lf 87046200935750735069642768) (lf 57729259986953) (lf 1974385) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 139649252048936) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 8265082710607389065360) (lf 3293443)) (node (node (lf 29138736029715) (lf 16107044964) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 1024029) (lf 3408193)) (node (lf 102814874558611) (lf 11806208975238779502624) (lf 15973531814) (lf 3457393)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 974947) (lf 105563585773596))) (node (node (node (lf 40133852209157) (lf 117660629778496) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 65427317907527) (lf 3424537)) (node (lf 1677910035) (lf 94905178124558541550665754) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 88521357615255) (lf 1597507) (lf 893035) (lf 3473789)) (node (lf 29139809902597) (lf 14027432133) (lf 1908953) (lf 105563719991326)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 16040714439) (lf 14093884496544365527102)) (node (node (lf 110511187435657) (lf 16107044931) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446953) (lf 48934106505241) (lf 3506473)) (node (lf 118208171532435) (lf 1564735) (lf 141302345490641) (lf 3342685)) (node (lf 53328528793617) (lf 47833655336967) (lf 69826572574799) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 11274715176) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 62128917192721) (lf 141304358772929)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 778331) (lf 3359031)) (node (lf 6789122479188201341064) (lf 96114251527134608856825886) (lf 13134568226422340206660) (lf 3539301)) (node (lf 106113677910173) (lf 99135754527527676485877828) (lf 13577312605488510992432) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 13422362676) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 745555) (lf 3449251)) (node (node (lf 1946361877) (lf 16108052592) (lf 1946361877) (lf 1946361877)) (lf 1396180759832051750) (lf 69825498701915) (lf 3547567)) (node (lf 981871590655615122) (lf 1441187619047604256) (lf 57731139051561) (lf 3359091)) (node (lf 123708011454617) (lf 1794253) (lf 1007699) (lf 117658213859356))) (node (node (node (lf 40134926082057) (lf 15772155968) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 103367511432038939215151126) (lf 3293467)) (node (lf 47830836387863) (lf 104466222637210) (lf 123710025162959) (lf 3342667)) (node (lf 87421577519247) (lf 811075) (lf 1941739) (lf 3383707)) (node (lf 55528894275589) (lf 15906480269) (lf 17248755897) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 1712209) (lf 141304358887615)) (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 53332287234073) (lf 3244331)) (node (lf 963857191877664902) (lf 4362592303) (lf 1013431976446263456) (lf 3408225)) (node (lf 35736342732817) (lf 14430052551) (lf 13503521126143666798638) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 109962437656616) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 123709085573265) (lf 141303419248833)) (node (node (lf 1204243) (lf 15033204832) (lf 1204243) (lf 1204243)) (lf 434227) (lf 794715) (lf 3506487)) (node (lf 7969822190145161576584) (lf 140200686117039) (lf 13134568226422339960868) (lf 3211631)) (node (lf 123705863954585) (lf 99135754527527676485877768) (lf 141303419363537) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 876596) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 680005) (lf 3383707)) (node (node (lf 3557007381) (lf 17047576702) (lf 3557007381) (lf 3557007381)) (lf 11437512784544167936022) (lf 69825498701903) (lf 3342663)) (node (lf 846764701413228692) (lf 106115691323553) (lf 16175145129) (lf 3252619)) (node (lf 319523) (lf 1925327) (lf 679987) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 13422362691) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 122610110881991) (lf 3244321)) (node (lf 2080563219) (lf 68723570860085) (lf 123710025097375) (lf 3391829)) (node (lf 7010483411371519295630) (lf 5167980613) (lf 62129722662989) (lf 3506559)) (node (lf 94569074278532) (lf 6376005711) (lf 8389615707) (lf 131951999451166)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 62128917192783) (lf 140754602934462)) (node (node (lf 918828891648401540) (lf 13422592072) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 14564384969) (lf 3178801)) (node (lf 18143619751945) (lf 69823350956079) (lf 1153045214162190496) (lf 3228003)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 16175194287) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 132506252353737) (lf 3195139)) (node (node (lf 10403094675) (lf 15033401440) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 1024097) (lf 3277117)) (node (lf 10404369013426366930962) (lf 1144019871287689390) (lf 15973810374) (lf 3342703)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 8892402629997261095088) (lf 10469269532))) (node (node (node (lf 40133852209159) (lf 17046683700) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 565269) (lf 3358995)) (node (lf 83572884127876) (lf 12416524441) (lf 69825364418639) (lf 3457353)) (node (lf 1302559) (lf 9445602264933595545760) (lf 16175145161) (lf 3375485)) (node (lf 1368227) (lf 1679437) (lf 974935) (lf 10603487262))) (node (node (node (lf 110512261111943) (lf 15033172035) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688745) (lf 118761685827734) (lf 3309861)) (node (lf 5838725143) (lf 68723839311917) (lf 140202699612319) (lf 3539285)) (node (lf 1318945) (lf 6778626117) (lf 68726792429613) (lf 10939924496)) (node (lf 2751782919) (lf 5302181903) (lf 68727732019261) (lf 11275624488))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 14966989007) (lf 14093884496544902529118)) (node (node (lf 110511187370117) (lf 1925187) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605713) (lf 5973401673) (lf 3408169)) (node (lf 87421443301511) (lf 106115557187741) (lf 1843297) (lf 3490135)) (node (lf 35736342749209) (lf 112163408068740) (lf 1080994218401956012) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 1335420) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 62128917192777) (lf 17249067201)) (node (node (lf 927837191354310790) (lf 139651399532616) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607913) (lf 15101272217) (lf 3473717)) (node (lf 10330573015638421454856) (lf 8523341871) (lf 55531981545509) (lf 3424613)) (node (lf 87046201075363972919820304) (lf 57729796874309) (lf 62129856946225) (lf 13087473688))) (node (node (node (lf 79187223900077411688054791) (lf 12885426228) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 8855378520966094717072) (lf 3326211)) (node (node (lf 1677893651) (lf 1015908) (lf 1677893651) (lf 1677893651)) (lf 1387141674136010772) (lf 12839492374438240419868) (lf 3440961)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 1908841) (lf 3482023)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 974931) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 123158187999296) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 52232641372183) (lf 3473689)) (node (lf 47830433718291) (lf 12819341499) (lf 123710025195735) (lf 3244363)) (node (lf 105014166282395) (lf 565315) (lf 909419) (lf 3506557)) (node (lf 55528894308389) (lf 15906513101) (lf 1908921) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 13893165199) (lf 14093884494345342271550)) (node (node (lf 110512261177481) (lf 16107724912) (lf 110512261177481) (lf 110512261177481)) (lf 62125695639569) (lf 6510288969) (lf 3522857)) (node (lf 118208171532423) (lf 4362592315) (lf 141302345490593) (lf 3211615)) (node (lf 53330676293663) (lf 47834057990151) (lf 69826572574767) (lf 9664495632))) (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 101553310987325458780586000) (lf 17248952545)) (node (node (lf 7674638247921714299016) (lf 131955757547606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320616) (lf 6376087579) (lf 3408183)) (node (lf 7969714099905612644488) (lf 106115691405471) (lf 13134568226422340206628) (lf 3309929)) (node (lf 123705863954589) (lf 99135164195684672269221896) (lf 111225344864161882050265136) (lf 10201366552))) (node (node (node (lf 11208351879) (lf 14362001460) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 679955) (lf 3482023)) (node (node (lf 29138736029701) (lf 1015915) (lf 29138736029701) (lf 29138736029701)) (lf 1396180759832051734) (lf 53332690001999) (lf 3178821)) (node (lf 981886983952629915) (lf 1441187618913386528) (lf 62129453998121) (lf 3391859)) (node (lf 123708011454609) (lf 1925325) (lf 1007667) (lf 123155772080156))) (node (node (node (lf 79790579942186610048679940) (lf 131954281152576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226791) (lf 103367511405016791359471638) (lf 3440927)) (node (lf 1677910023) (lf 1548349) (lf 140202833862871) (lf 3359055)) (node (lf 105014032031895) (lf 1614019) (lf 1958123) (lf 3408255)) (node (lf 88253503491431971867082756) (lf 1062963875027648652) (lf 15638143161) (lf 123155906297886)))) (node (node (node (node (lf 1335443) (lf 819235) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 53331750412361) (lf 140203773386943)) (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 123709622509769) (lf 3260715)) (node (lf 963857191810515078) (lf 4362592287) (lf 1153045214564909216) (lf 3440993)) (node (lf 53328528777233) (lf 13490512007) (lf 13503584176538449985582) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 123709085556937) (lf 1157564758318907584)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1024091) (lf 3522871)) (node (lf 7969822190145161560200) (lf 140200686117023) (lf 16040927431) (lf 3244399)) (node (lf 106113677910161) (lf 99135754527527676485861384) (lf 141303419363505) (lf 10201563160))) (node (node (node (lf 13356032135) (lf 1925172) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 679957) (lf 3457287)) (node (node (lf 3556941829) (lf 16107143280) (lf 3556941829) (lf 3556941829)) (lf 106115288604825) (lf 69825498701855) (lf 3375433)) (node (lf 846764701413228684) (lf 141300197744817) (lf 1908937) (lf 3449251)) (node (lf 417827) (lf 1794243) (lf 13651140118577370775602) (lf 131951865233436))) (node (node (node (lf 110510650499207) (lf 13423370312) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 122609976533143) (lf 3326241)) (node (lf 5838659603) (lf 35738221977645) (lf 140202833862815) (lf 3424597)) (node (lf 8191075032088930599054) (lf 55530505183301) (lf 62129722662957) (lf 3539327)) (node (lf 1368103) (lf 7449747535) (lf 8389615675) (lf 10604216350)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 62127843434513) (lf 1153061708313116862)) (node (node (lf 1171471) (lf 13422649416) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 119311441666201) (lf 3244337)) (node (lf 10330320810210796666888) (lf 69823350956063) (lf 13060772240729089523746) (lf 3309923)) (node (lf 53330676293657) (lf 1646665) (lf 17114718415) (lf 92369177608216))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 123709085524113) (lf 3227907)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 794653) (lf 3277119)) (node (lf 87421711769747) (lf 1581121) (lf 15973810342) (lf 3375473)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 9445818464106941382832) (lf 10940022812))) (node (node (node (lf 40134925950983) (lf 12885450816) (lf 40134925950983) (lf 40134925950983)) (lf 4228259887) (lf 1531272257321074708) (lf 3277079)) (node (lf 85771907383428) (lf 105565532782744) (lf 52232641437727) (lf 3490121)) (node (lf 52231030448159) (lf 9445602264933595480224) (lf 16175145129) (lf 3391869)) (node (lf 1351717) (lf 663629) (lf 2105577) (lf 10940039198))) (node (node (node (lf 84122371432581) (lf 15033983072) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622097) (lf 999917878962077846) (lf 3211559)) (node (lf 5838659591) (lf 68723839311901) (lf 140202699579551) (lf 3359063)) (node (lf 18144022470681) (lf 6778560517) (lf 110016382146554406048989228) (lf 92368640737296)) (node (lf 3154436103) (lf 7449862223) (lf 8389615677) (lf 426019))))) (node (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 16040730831) (lf 14093884496544902529086)) (node (node (lf 110512261111941) (lf 1597547) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446957) (lf 5973401625) (lf 3424553)) (node (lf 118208171548823) (lf 106115557073053) (lf 6510338081) (lf 3539287)) (node (lf 53328528793625) (lf 1630279) (lf 130307833036972) (lf 109960827043856))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 53331750363153) (lf 141304358904033)) (node (node (lf 44533509398537) (lf 123159664394326) (lf 44533509398537) (lf 44533509398537)) (lf 132503030800529) (lf 14564270233) (lf 3506485)) (node (lf 10330573015638421438472) (lf 8523341855) (lf 57731139018789) (lf 3457381)) (node (lf 88521357631641) (lf 44535120437257) (lf 62129856913457) (lf 109961363914776))) (node (node (node (lf 10134560903) (lf 548916) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 8855446076609906966672) (lf 3350935)) (node (node (lf 3556941843) (lf 17046683748) (lf 3556941843) (lf 3556941843)) (lf 4228177943) (lf 1826911) (lf 3506497)) (node (lf 120407194820755) (lf 1441187619047702560) (lf 62129454227529) (lf 3506545)) (node (lf 106113677861009) (lf 1695949) (lf 974899) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 12885721152) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 103367511432038939215151174) (lf 3490073)) (node (lf 17044108140551) (lf 12685107355) (lf 140202833862875) (lf 3260747)) (node (lf 105014166282391) (lf 581699) (lf 876643) (lf 3539325)) (node (lf 55528088969221) (lf 14027432077) (lf 1777849) (lf 13087522846)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 16040845519) (lf 115457101795695841518534718)) (node (node (lf 110512261243017) (lf 1015875) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446929) (lf 6510288921) (lf 3162411)) (node (lf 711652314142883974) (lf 35738356244511) (lf 141302345375905) (lf 3318163)) (node (lf 35736342732825) (lf 12027628456416746422278) (lf 62129856700463) (lf 131951059927056))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 876591) (lf 123709085573321) (lf 17248952513)) (node (node (lf 7674638256168252850312) (lf 14362312790) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 14967070875) (lf 3424567)) (node (lf 7969822190145161576596) (lf 140200686117051) (lf 13134550210374361710628) (lf 3309933)) (node (lf 88521357598865) (lf 99135754491495030974873608) (lf 13577312605488242360368) (lf 10201423896))) (node (node (node (lf 13355835527) (lf 15033172020) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 6107619411) (lf 3514795)) (node (node (lf 1677893637) (lf 1925244) (lf 1677893637) (lf 1677893637)) (lf 1396180759026647062) (lf 69825498701911) (lf 3227973)) (node (lf 981886983952621714) (lf 106115691421881) (lf 1621357445551554600) (lf 3506547)) (node (lf 1335331) (lf 1695939) (lf 811091) (lf 10469802012))) (node (node (node (lf 79791760605864921497911300) (lf 12885917760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745419407) (lf 103367511432038939215052822) (lf 3522847)) (node (lf 47830433718279) (lf 35738222026805) (lf 123710025162911) (lf 3178833)) (node (lf 122606218076311) (lf 1630403) (lf 1941613) (lf 3441023)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 140753059381432) (lf 10604019742)))) (node (node (node (node (lf 1597587) (lf 1335396) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 62127843434569) (lf 140754603065566)) (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 15101272279) (lf 3309867)) (node (lf 1253401) (lf 8523358271) (lf 1153045214564843680) (lf 3490145)) (node (lf 53330676293661) (lf 14430101703) (lf 17114734831) (lf 86871619387416))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 132506252353741) (lf 3162371)) (node (node (lf 82814444134824463330082835) (lf 15772418144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 745501) (lf 3359035)) (node (lf 1269787) (lf 140200551866527) (lf 15637995687) (lf 3285391)) (node (lf 123705863954577) (lf 119311039013001) (lf 9445818464107210014928) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 16107044916) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 729157) (lf 3211529)) (node (node (lf 86321931657363) (lf 139654083887216) (lf 86321931657363) (lf 86321931657363)) (lf 12953526441) (lf 69825364451415) (lf 3408201)) (node (lf 846763051944411276) (lf 106115557171377) (lf 1908905) (lf 3187075)) (node (lf 811043) (lf 1925339) (lf 8523800663) (lf 10469998620))) (node (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 122060287959238) (lf 3178789)) (node (lf 2080563207) (lf 35738221977629) (lf 140202699612375) (lf 3473749)) (node (lf 8191210140627843104918) (lf 6778593349) (lf 68727060930637) (lf 83572547584016)) (node (lf 3154452519) (lf 6375989319) (lf 8523833435) (lf 139648580960286)))) (node (node (node (node (lf 2483101701) (lf 16107044899) (lf 2483101701) (lf 2483101701)) (lf 128104984289447) (lf 62127843418185) (lf 140203706269886)) (node (node (lf 87420906365063) (lf 15772221512) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607917) (lf 14564384921) (lf 3375413)) (node (lf 84628054144109948558278664) (lf 4228341791) (lf 59930430972003) (lf 3342691)) (node (lf 53330676293649) (lf 57729259987013) (lf 17114718383) (lf 10200973336))) (node (node (node (lf 2617434119) (lf 131952670539816) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 132505178546321) (lf 3252619)) (node (node (lf 84672462880915) (lf 876644) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674136125476) (lf 8389402653) (lf 3350935)) (node (lf 102815008792731) (lf 35738356260897) (lf 15570878630) (lf 3408241)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 9445818463007429755056) (lf 92369446043676))) (node (node (node (lf 40133315338245) (lf 13087801408) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 1761367) (lf 3375385)) (node (lf 1237015) (lf 1531963) (lf 69825364418591) (lf 3539273)) (node (lf 52231030431771) (lf 9445602264933327044768) (lf 132506789159081) (lf 3416479)) (node (lf 29140078370853) (lf 630853) (lf 2105561) (lf 92369580261406))) (node (node (node (lf 92918464454789) (lf 819267) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446959) (lf 122060220711062) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 68723570810925) (lf 9371954918371161194702) (lf 3408215)) (node (lf 35736342749213) (lf 97926681079912863791333380) (lf 110016824881924623630434348) (lf 9664102416)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 8389500989) (lf 1335348))))) (node (node (node (node (node (lf 1204357) (lf 13422362659) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 14966972615) (lf 14093884496544902398014)) (node (node (lf 92919001391241) (lf 1925315) (lf 92919001391241) (lf 92919001391241)) (lf 35737416572945) (lf 53332287348761) (lf 3457321)) (node (lf 118207768879239) (lf 105565801365676) (lf 12986944728738332016672) (lf 3277149)) (node (lf 35736342749201) (lf 47834058006599) (lf 1957999) (lf 117657408552976))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 62127843385361) (lf 141304358904001)) (node (node (lf 6493974569610265067656) (lf 14362116182) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 1008925627905540248) (lf 3522869)) (node (lf 101715631349911) (lf 69823216607263) (lf 59930162274341) (lf 3506533)) (node (lf 88521357631633) (lf 57729796874249) (lf 13577312605488510992464) (lf 117657945423896))) (node (node (node (lf 11208302727) (lf 1597492) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 712787) (lf 3416479)) (node (node (lf 29139004497941) (lf 16107044971) (lf 29139004497941) (lf 29139004497941)) (lf 1396149972701069334) (lf 53332690034775) (lf 3522881)) (node (lf 837756402579759250) (lf 11806208975238779502624) (lf 62129454227497) (lf 3539313)) (node (lf 123705863905425) (lf 1679555) (lf 1007715) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 12885778496) (lf 40134926016521) (lf 40134926016521)) (lf 12819243183) (lf 103366625961301253300994070) (lf 3522841)) (node (lf 2080579607) (lf 12819325083) (lf 123710025195679) (lf 3293515)) (node (lf 122606352326807) (lf 680003) (lf 1007723) (lf 3359103)) (node (lf 55528894341157) (lf 13758931085) (lf 17248886969) (lf 109961766567966)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 10920940892388331929636) (lf 14966972559) (lf 141304358887647)) (node (node (lf 7379454313395251101828) (lf 1597564) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494582086001678942224) (lf 5973286937) (lf 3195179)) (node (lf 963853893275631750) (lf 69823350956091) (lf 1153045214564909264) (lf 3375457)) (node (lf 53328528777241) (lf 13893181639) (lf 69826438094895) (lf 9664692240))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 132506252353743) (lf 17248821441)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320592) (lf 14899962010) (lf 3473719)) (node (lf 7969822186296669536392) (lf 106115691307167) (lf 13134568224772871192612) (lf 3342701)) (node (lf 106113677910169) (lf 99135754527523827993837576) (lf 13577312604388730732592) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 819252) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 5839151123) (lf 3547567)) (node (node (lf 3556974613) (lf 17046683755) (lf 3556974613) (lf 3556974613)) (lf 1396180759831953430) (lf 53332690001951) (lf 3227975)) (node (lf 720662262378037388) (lf 106115691389105) (lf 1974505) (lf 3539315)) (node (lf 303139) (lf 1794255) (lf 811059) (lf 10469859356))) (node (node (node (lf 84122371432583) (lf 139650862661696) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 103367511432038389123694614) (lf 3211553)) (node (lf 5838675991) (lf 68723839311931) (lf 140202833862863) (lf 3375445)) (node (lf 105014032031887) (lf 1613893) (lf 68727060930661) (lf 3473791)) (node (lf 95119098552453) (lf 5436465223) (lf 8523849851) (lf 10604077086)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 44535523123217) (lf 140754603065534)) (node (node (lf 112710479093893) (lf 123158724870216) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849681) (lf 123709622509721) (lf 3326251)) (node (lf 18143619768329) (lf 35738356146207) (lf 9445746397715736690848) (lf 3514795)) (node (lf 35736342700049) (lf 14430036103) (lf 16175194319) (lf 10200834072))) (node (node (node (lf 1543577607) (lf 11275108392) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 123709085556881) (lf 3187075)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 794701) (lf 3178813)) (node (lf 10404369013426501156891) (lf 864796144299262110) (lf 16040648871) (lf 3309935)) (node (lf 123708011454623) (lf 128107132035209) (lf 9445818464107210014896) (lf 86871887822876))) (node (node (node (lf 22541666164743) (lf 1015860) (lf 22541666164743) (lf 22541666164743)) (lf 1433647) (lf 729109) (lf 3227913)) (node (node (lf 86321931657349) (lf 17046683772) (lf 86321931657349) (lf 86321931657349)) (lf 12953526425) (lf 52232909938719) (lf 3424585)) (node (lf 846764701413179532) (lf 7121298999747529801888) (lf 15638012073) (lf 3219847)) (node (lf 1351843) (lf 1053962173398220994) (lf 1040503) (lf 139648446742556))) (node (node (node (lf 110511187370119) (lf 14362894422) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622121) (lf 122060287959190) (lf 3227941)) (node (lf 47830836371463) (lf 68723839311925) (lf 122610245099679) (lf 3490133)) (node (lf 8191210140627843072142) (lf 4899512325) (lf 68727060930605) (lf 9663963152)) (node (lf 25841275035655) (lf 7449731143) (lf 8523833403) (lf 11274616867)))) (node (node (node (node (lf 4630585349) (lf 16107462768) (lf 4630585349) (lf 4630585349)) (lf 101716168335497) (lf 44535388905489) (lf 17249067249)) (node (node (lf 96217938911367) (lf 131954818023496) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 15101272265) (lf 3391797)) (node (lf 10330573015638421454868) (lf 8523341883) (lf 57731139264549) (lf 3375461)) (node (lf 87045020344130017658339344) (lf 40136939708425) (lf 9372026984762365821102) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 11275305000) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 132506252353681) (lf 3260675)) (node (node (lf 1220629) (lf 1925220) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 1024077) (lf 3375425)) (node (lf 120407194837147) (lf 35738221944865) (lf 130857454583974) (lf 3441009)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 1007735) (lf 10469408796))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 4228243495) (lf 52232775720983) (lf 3408153)) (node (lf 17044108140563) (lf 4228358203) (lf 69825364353055) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 9445602263833815416992) (lf 15638012073) (lf 3441021)) (node (lf 55528357437477) (lf 893005) (lf 2105529) (lf 10603626526))) (node (node (node (lf 110510650499205) (lf 1597540) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 1777753) (lf 3309863)) (node (lf 87421443301523) (lf 68723570810909) (lf 9371954918371161129118) (lf 3424599)) (node (lf 53328528793629) (lf 112713432342661) (lf 132507057627309) (lf 105562780467216)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 1711436586065690684) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23660be83130689 0x236e07980fb0005 0x2376037807b002d 0xc9446fc5ef0c0d) (w 0x111c23448e18bae 0xcb4198824091c7 0x170c2e4860691cb 0x23a6314851891cf)) (q (w 0x119a390c75d0e41 0x1bec233c46d0b86 0x11b6091865d0ca2 0xac4475c0cf057d) (w 0x23be3b486fa91db 0x1da435448f18da6 0xb2c47ac65d11e7 0x33c47bc2b1023e))) (q (q (w 0x23ee26988e091f3 0xb2247ec75d0eb5 0x7b4117832303ea 0x18dc31e86750d22) (w 0x175c00186350c76 0x3bc242811e91ff 0x55c172814c9203 0x23bc32e4903829e)) (q (w 0x181c2e582ca920b 0x1924326876d0d62 0xf5a483c6ff0e06 0x11a2484c4f109ce) (w 0xf5a485c5c50ba2 0xb2a486c4ef09ca 0x244607c890f8562 0x1d9a489c10508ed)))) (q (q (q (w 0x40c00b49158ed2 0x3e4235491781fe 0x111c2ec84831233 0x137448384689237) (w 0x175c223848301f2 0x247e47e873c923b 0x20aa490c0c7057d 0x18bc436492385b2)) (q (w 0x6c409849259172 0xcac1978240924f 0x24a60d781308657 0x24ae25284a3112d) (w 0x24ac3d2849f0f51 0x1bec3b486ee925b 0x24c63ae86c0925f 0x21b2491c2d71245))) (q (q (w 0x24d646b89338c46 0x1b8249bc9230bd9 0x6bc3f549398eae 0xb4c098893b8392) (w 0x24fe3b4870e927b 0x250e28389418ece 0x174a497c92f08b5 0x144a3a4c6510e92)) (q (w 0x1d4c35049458c52 0x20d449e8862928f 0x7240d887e0927b 0x186249ec131127a) (w 0x23cc34e49498666 0x25362af85ec9297 0x1bea4a7c75d0de1 0x194434e493f927e))))) (q (q (q (q (w 0x1c5638b871492a3 0x11e24a9c9310d3d 0xb543cf49558722 0x1bca4abc9230f36) (w 0x13b423b46f38ea6 0x256e2e4860292b3 0x1d5435b495d88ca 0x228c25088ba8d6f)) (q (w 0x258616c882892bf 0x1afa4b1c3150c0d 0x23cc35f49658ed2 0x25a62ac85ec92cf) (w 0x9024b5c2d90f79 0x1294424496d8532 0x25c60d2817292df 0x1cea4b9c4390a31))) (q (q (w 0x1c3c28349758ed2 0x1a5438686e692ef 0x25724bcc22f0786 0x1a5a1fcc3f907fa) (w 0x11921fec22f0c8a 0x173c296469791ce 0x244e27d891292bb 0xf861de83e1077d)) (q (w 0x1a924bdc75d0d3d 0xb044bec6f70e2e 0x2606158897f88b6 0x260e252849d1129) (w 0x261639287430de9 0x1d9a4c3c52d08b6 0x26261a4896592ca 0x1bda4c5c9530695)))) (q (q (q (w 0x724421498d8e2e 0xa8c114498f909a 0x6f40dd88629323 0x6f40d287ea9327) (w 0x75c0ec8224932b 0x2666276847a932f 0x8ba4cdc5d108b5 0x13cc28b46958d2a)) (q (w 0x25d43b3499d8362 0x89a4cfc60512eb 0x268e2ab89a18402 0x11a24d2c143095d) (w 0x40400b49a791ce 0x191c35549a9820e 0x5a4d5c69f0596 0x4043f2c7db0fca))) (q (q (w 0x1fa24d6c105020e 0x26b44068877122e 0x15741518226922f 0x26be4b38344935b) (w 0x1d7a4a3c9470ebd 0x22409549b18ea6 0x9d40bc834a9367 0x5e402a8132936b)) (q (w 0x26e625c88ac936f 0x122c45049bb8722 0x237609d88dc937b 0xc4c46c8967058d) (w 0x270624587a4937f 0xd124e1c3150591 0x12e44de49c58d7e 0x35c06a8016938f)))))) (q (q (q (q (q (w 0x271a4e5c12d1393 0x26bc16449bb9376 0x1d6a4e3c5d7062a 0x1d7434149319262) (w 0x83c4e7c69f139b 0x78c1448547057a 0x274e06b813293a3 0x13f24ddc4811375)) (q (w 0x5dc0b88407095a 0x11bc327870489fb 0x193c3b249d58d66 0xbd40ca89c693af) (w 0xf0c49c873093b3 0x1c0c34b49398b22 0x1ac4324864d0eda 0xc5426682c90d5a))) (q (q (w 0x1d4c37f46978bb2 0x11944edc76d0dff 0x172c2e8896313bb 0x1a5e2eb84cd0d2e) (w 0x1b5a4efc31b0691 0xec438989e18ea6 0x275c2ff49e38a0e 0x1d4c35649d78d66)) (q (w 0xb244f3c76d13cb 0x1d4431d49e98c0e 0x27b6001869113d7 0x1b8a342c7530d09) (w 0x27ae1e1800313d6 0x1b8a4f7c2b10579 0x133423249f18ea2 0x1f411449f38baa)))) (q (q (q (w 0x27d615882c880fb 0x78c29649f78bae 0x141c4a0860693f3 0xce24a0c31b09a6) (w 0x5de0bb817305ce 0x190a4fdc8f30da5 0x173429446438c8a 0x27f638b87028c8b)) (q (w 0x280623289ff8d62 0x151c501c1e3041d 0x27de18a89f6940b 0x141a503c4b90f65) (w 0x15242964a098846 0x1ac44fa4a0b83c6 0x176423287030c9a 0xdd442f4a0d8612))) (q (q (w 0xccc3f44a0f90ca 0x176417b80e710c2 0xac416488ed058e 0x1bbc32886a90612) (w 0x193637b864d0d4a 0x284622385d908c9 0xafc509c9530689 0x10042bf83d6942b)) (q (w 0x285e1b685bb0b6e 0x11c62f684710c29 0x80a488c5d91221 0x17fa50cc2650432) (w 0xbdc1a58a1b9262 0x287e4ff82cc943b 0x288607782b108ce 0x1b6a511c5770bfd))))) (q (q (q (q (w 0x289e3448a258e2e 0x199a514c5a30bfd 0xc1419546678c9e 0x28ae0d4835f06ba) (w 0x904195830306b1 0x6a45158a2d8532 0x28b60d48a2c945f 0xa518c0c90f7d)) (q (w 0x231231ec63d0c76 0xdd44624a3383c6 0x28cc1604a359146 0x28de0f188a69467) (w 0xd6a4e6c9cd0de1 0x161251cc26b04ca 0x16162db85bb07c6 0x227a51dc549075d))) (q (q (w 0x11da51ec8990ade 0x1a451d4a3f898a 0x21241ba884e9477 0x1a2e327868a9483) (w 0xb02359c64f0d65 0x1a9a521c0cf0562 0x13444f44a458c9e 0x1b7c11783c30646)) (q (w 0x8ba523c5d70d1a 0x108c1d449ed93da 0x1a46348822e9493 0x2302525c5c70a51) (w 0x1b8c1e14a4d8a92 0x1d063a18740949f 0x29461ba85450751 0x235c529c61f11a5)))) (q (q (q (w 0xb242e1845a94ab 0x194432386a90de2 0x12ba52bc6d30daa 0xcdc27c8a59827e) (w 0x13e62c28233142e 0x13e4469842314a1 0x215c06782b114ae 0x80c1ba82d50432)) (q (w 0x9ac46688c30faa 0x235c23886170612 0x7cc0ec83851142 0x26ec29b853500a6) (w 0x215a27cc4bb0722 0x296e08f8a17819e 0x2fc05380550249 0x24c0a9815702de))) (q (q (w 0xa34175878f034e 0xd241a2824104ea 0x764184826b066a 0x198c36b86490d86) (w 0x187446686d90c96 0x141c26280e70fe6 0x294436b86490e26 0x1f5452d84230336)) (q (w 0x192c331853711ae 0x108c0cd8a510db2 0xe144dd893514aa 0x12ec27c88c31142) (w 0x1d7432f40a78722 0x1b520d3c69f02df 0xa2450243358e42 0x192e4cd82c089f3))))))) (q (q (q (q (q (q (w 0x1a0a52dc69f0de2 0x193c3a34a5d8e42 0xb02327c6c70b5e 0xc9447c4a5f819e) (w 0x11da530c5d701ce 0x1d0c36c45e98bd2 0x28c2531c6630db3 0x172c4b14a31819e)) (q (w 0x194435487671386 0x175c0cd85070e1e 0x299e048815694cb 0x1dea534c6c30691) (w 0x492535c06900ca 0x29b606789f511ea 0x270c537c5cb0c0d 0x29ce4a7865e94e3))) (q (q (w 0x29d635489f510ad 0x29de18a85d703e6 0x18d631b86350005 0x230a31bc2b110ad) (w 0x8a253cc8a106ea 0x239c41f84c50bd2 0x15403480dd03b6 0x29b447c8a5f08b6)) (q (w 0x1db453c8857019e 0x7cc4e186ad0c92 0xc542eb819b1142 0x1bbc1a482750c6e) (w 0x29dc328869d0d7e 0x66c1c889bb0a6a 0x1f522f4c0a7062a 0x134c25d87f314b2)))) (q (q (q (w 0xf8c53283d7098a 0x9d42db85bb0822 0x23341b686bf0692 0x29d21f1c3150336) (w 0xc542f483e30ca2 0x14dc29a81f30bae 0x29c46983951376 0x4940b78a5a87c7)) (q (w 0x230c067837503c6 0x80a0b7c06910ae 0x1614515823105aa 0x1f543f9878f054e) (w 0x7640c781850332 0x11022f4c62d119a 0x94c2bf835f0366 0xa8c2db85bb0b0a))) (q (q (w 0x298441f87f305aa 0x140c42b85e902de 0x14c31688cd1142 0xe444dd85370a6a) (w 0xf8c43680a7072a 0x1adc523416f91a6 0x112425d84b70602 0x23b422d81e70b92)) (q (w 0xc7c34f86f114b6 0x1b5452b8647062a 0x33c158837514a2 0x7cc1c288571186) (w 0x223441088cb1376 0x22840b78423014e 0x78c46140a78722 0x29a1f1c85702df))))) (q (q (q (q (w 0x1a72053ca070972 0x15fe235844191de 0x111c2ec80ef1486 0x18de3a186868bd3) (w 0x241423546478cc6 0x111c2ec80ef1202 0x1ade50f846a8c93 0x1bc62ec80ef0562)) (q (w 0xe14456844710ae 0x29c50389bb03e6 0x73c0e98a5e814f 0x29e25c80a6948f) (w 0x1982532c1b306ad 0x29b636186618ea6 0x29d62ec8313059d 0x27ca50cc1d91431))) (q (q (w 0x171416349f3888e 0x69c16042c7859e 0x29de4828122859f 0x11aa510c5d91441) (w 0x29b40914a7b8ba2 0x29fe065812494fb 0x2a060f185490421 0x194632886a90599)) (q (w 0x141a541c13b02a1 0x2a16233893f927e 0x2a12543ca630245 0x289c5404a89899e) (w 0x2f2545c0691476 0x18b44694a8d8276 0x2a4625d87d4951f 0x2fc4db4a939392)))) (q (q (q (w 0x1a2452d85071502 0x1d4c38b875d0e26 0xea436b86db0daa 0x14c252dc54906ea) (w 0x27da54ac7170e4e 0x13e434387430d5e 0x1aa43b48680952f 0x2a6e04380ac9533)) (q (w 0x4aa48ec3251239 0x2376082817111ba 0x62c0ce87f30f1e 0x141c1f98590953b) (w 0x23743f984d30c16 0x8bc34787570e62 0xa1c13f82ed0f1e 0x272454e8349138e))) (q (q (w 0x2084029836d03b2 0xc542eb82b11196 0x1afc1c28697115a 0x1db435487690e1e) (w 0x7cc4fb86ad0ea6 0x1ab615889d88d2f 0x1fca35bc5d90d6d 0x1adc06e80f909fa)) (q (w 0x80c136826b0c2e 0x14c1c281d903e6 0x1fca27ec8ad0562 0xc24192835d145a) (w 0x1d4431d88db05a2 0x34c43683c30dc6 0x27dc3ea84b1096e 0x1bbc35884bb08b6)))))) (q (q (q (q (q (w 0x1bec38187690e2e 0x101c30a88d713e6 0x22841cc837507da 0xb640ff85ed094a) (w 0xe140ec81f309fa 0x14dc29a805306da 0x208405389bb0a06 0x230c46688cb111a)) (q (w 0x111c2ec88570562 0x6ec43642d1915a 0x1ac425d89f70faa 0xfb64f987030e2e) (w 0x80c25282d90bd9 0x185c203826b0732 0xb441f688d70c2a 0xe140ec81f3115a))) (q (q (w 0x14dc29a805306da 0xb4642b80a71376 0x185c4698a9711ad 0x21b4118826b0b0a) (w 0xb5c50c8203107e 0xb4424e85ed05b2 0x14d402981d903e6 0x233442b80a70a6e)) (q (w 0x2943c742d19186 0x6e41a48a810752 0x1afc34086d302f2 0x1aa43ea87690d2e) (w 0x2a5c18a89f70d5a 0x95c1ba838503e6 0x764101826b04da 0x228441f854900a6)))) (q (q (q (w 0x11dc08287f2814b 0x21b227ec4c509a6 0x296c0528423151e 0xe140f9820507c6) (w 0x22842ee85df1186 0x1f540dc80ae814b 0x1ab412881f1005e 0x16e4043886d0452)) (q (w 0x234c3c7862d054a 0x7cc2088423084a 0x26dc283425183b2 0x2724369870f0756) (w 0x1ab435487d50ed2 0xe140ec81f313ee 0x1f521d5c05306da 0x5e425d80dd1396))) (q (q (w 0x1c4c3588507059a 0x1b5c36d87530e2e 0x21b431688d314a2 0x29441f82510756) (w 0xdb41c281d903e6 0x17742ef82b100a6 0x175c46188a106ea 0x14b2052c5dd09fa)) (q (w 0xd144fa82bb0b82 0x295c36186b10e4e 0xc4c0c587530e2e 0x29443f986d70db6) (w 0x295448985450846 0xdd405288d7126a 0xe140f983911142 0x29c4dd85370a6a))))) (q (q (q (q (w 0x177442b82b11186 0x1ac416440a585a2 0x187436d83090e2e 0x151421184070752) (w 0xe14450839906ea 0x94645685d906da 0x5e404689c90265 0x12ec283883f0faa)) (q (w 0x1da4340870f09f2 0x7640f98a110df6 0xeae029836d070a 0x80c0468a93025d) (w 0x14c1b681d904d6 0x2240d6813089fb 0x13141d584290f1e 0x1fcc12884fd0c3a))) (q (q (w 0x294c35b80dd01f2 0x14c1c281f31266 0x94645684470562 0x272409680dd0599) (w 0x1c5c35884bb0faa 0x235c4f983ed0e06 0x29445685d904a2 0xac416885df0bba)) (q (w 0x7640f988571186 0x14dc029836d070a 0x4b2052c0a71376 0x69409640a7817e) (w 0x1fd43eb82519392 0x29625c80a485a3 0xaf21d5c31313e9 0xbf42ff43ed9426)))) (q (q (q (w 0xb9418344fd8aee 0x4ec0408016860f 0x23409945778252 0x18ee25282d90b73) (w 0xdb40ec89c90406 0x27fc235469780a6 0x15de4e485768d5b 0x1a1c2ff87430ec1)) (q (w 0xbdc4e884f90b96 0x5e44e246878ade 0x25c40d285768db7 0x1b8e1528a9a8aef) (w 0x16a237dca371065 0x162c13c860312ea 0x27442c288d48e07 0x231417b82b10462))) (q (q (w 0x80c420886f11ae 0xb6416b8a1910b2 0x22ec46884a30bda 0xe62389c1d903e6) (w 0x11c42528615080e 0x80a398c36d0bda 0x185c135873105b2 0x1c4e02981d90e26)) (q (w 0x764101826b0c2d 0x111c378473180a6 0x1eac453884f11b7 0x218446d884291bb) (w 0x288445649b78f3e 0x28324ddc7b310ae 0x172450e49c9888e 0x19342b7828d08b6)))))))) (q (q (q (q (q (q (q (w 0x27243d388ab0f0e 0x1e74324884a8c9b 0x26dc46e89bb0c9a 0x1e74242884a8c9b) (w 0x26de4a582be91bb 0xac417b80f914ea 0x26ee24289570f2a 0x27261a48967058d)) (q (w 0x1fa43c380e7051a 0x26ec3d388ab10c2 0x1ecc24288ac9377 0x2fc32688dd1376) (w 0x5e400b80ab017a 0x14641b7837f07ce 0x161448684330782 0x28c119823f05ce))) (q (q (w 0x127c2798111066e 0x8141c281d903e6 0xe6426286170612 0xb5410f8615080e) (w 0x14d450c873103fe 0x2ae029836d0a6e 0x229442684851441 0x185426280ab0f52)) (q (w 0x14dc052838503e6 0x1ea424788968157 0x47a088c61509d6 0x60c06782c711ea) (w 0x1fac426886301ce 0x7cc30a84fb09d6 0x18521bfc6170612 0x4441bf87a909d6)))) (q (q (q (w 0x1cc416a80ab0722 0x2132055c0a50a6e 0x127c49688a51442 0x131420383990736) (w 0x17b4238847f0c2a 0xdb41c281f30156 0x29429b853500a6 0x121437888588157)) (q (w 0xe141c888af088e 0x3744ac87f48223 0x111c16683ab115e 0x1aac37b845b0b86) (w 0x1a7c352875d0e2e 0xb5443782f711da 0x123c0678a8b1082 0x17b446b88c506ea))) (q (q (w 0xac408888a3070a 0x125446d88ae8223 0x21641c2811108fe 0x2ac0f987b51176) (w 0x14d429b80a50e26 0x1da434e88ec8157 0x176407782cd0d52 0xbdc0f98391115e)) (q (w 0x22ec46b862f10de 0x44615880ab014a 0x1bdc2ff85c908b5 0x1a943a987170ebe) (w 0x123c47683750d42 0x228c462856f019e 0xbdc31588d50222 0x22ec46b862f10de))))) (q (q (q (q (w 0xb42088c0ab014a 0x130416683ab01ba 0x1aac3af85ff0b7e 0x1a7c350875d0ea6) (w 0x14c1b681d903e6 0x1ada168c2b105ee 0x26a44578483088e 0x4b4451808101ba)) (q (w 0x1f5c0de86970266 0xb4415f80bf01a2 0x15bc42081ff0562 0x128c2ef88c50d0e) (w 0x7cc17b81110f6a 0x21bc1b6838503b2 0x18ac46a88d70c5e 0x216405580a51176))) (q (q (w 0x213434388b08223 0x187c45b88b903e6 0x1884052862310c6 0x83a168c0ab0222) (w 0x13043e5437f8d16 0x3e43f5857707cf 0x7cc15886b701ba 0x14a2238c44703b2)) (q (w 0x1aac39183ab0b82 0x1d6c3af875d0ea6 0x1aa43b4871e8a6b 0x16fc2e389f50a52) (w 0xdd418985350bfe 0x244c44b87eb0a8a 0x14d617b856f0722 0x1da444b86db0d2d)))) (q (q (q (w 0x26fc35484830f96 0xc4c07c83ab0d6e 0x1764158838503e6 0x69431d4577888e) (w 0x130405f87cb0c9b 0xf9a343c69d057e 0x1aa416680dd04a2 0x7640f986870ed2)) (q (w 0x102c23842518562 0x225c1cc8483080e 0x17642bb87eb04a2 0xe140f98535114a) (w 0x20d40ff805306da 0x22c42ee85df05a2 0x213417b861f116e 0x188445c862310c6))) (q (q (w 0x94605280ab0222 0x3bc30e84fb1149 0x27d416687eb0612 0x1d7c2ff85bf0756) (w 0x1a843ae87530d56 0x9443d488ed0d3e 0x21342b782f70562 0x22dc45c88631162)) (q (w 0x44430f86210c46 0x29429b81f30156 0x137418d86068157 0x9462e7852a8223) (w 0x1a9c39182d18582 0x1d943af86c90ea6 0x173c22c82c08817 0x1a7438f852b0a62)))))) (q (q (q (q (q (w 0x11c62b7854703c6 0x1922051c26d0145 0x1a4109426d890a 0x15de4cf85a88a6b) (w 0xd641af829b11c9 0x180c4ba85ac8c93 0x476539811c8d0f 0xab206cc00501b1)) (q (w 0xd741ac8269049a 0x32408e845a8d2f 0x26c4391411d82f6 0x11d234fc5310bfe) (w 0x138c23a46a189d2 0x1aa626087be8d4f 0xc1412046db90ae 0x13cc30c46f18606))) (q (q (w 0x1cc6507845a8e27 0x167a3adc1c306bd 0x23c41d748db8812 0x267e3a9873e921b) (w 0x4c24d4c73b0b59 0x137447049b1808e 0x1c8e3a987229377 0x1d9a3a9c9850a51)) (q (w 0x17bc343476792a2 0x214c48487de8d0f 0xa741954909908e 0x116a4a8c35906be) (w 0xe6c2238a410906 0x26fe2768516930b 0x272e21784e90a2d 0x274a4e8c4e30a25)))) (q (q (q (w 0x15bc2ff49d98106 0x161c1c2854093ff 0x15bc34f4a0d83e6 0xe94298469f86ea) (w 0x235c26e87f2943b 0x2a5437b4a21915a 0x25d42d746f78ade 0x1c963a1872492eb)) (q (w 0xa609880290259 0x18ac516c54f0bd9 0x1b5e4cf86d6946f 0x19c21383b30b5e) (w 0x996132835c933f 0xd641af829b0655 0x296e1c2853c94af 0x4f41744a8b83e6))) (q (q (w 0x26ec4ed88e285d3 0x2a3e2ec80f909ba 0xeca549c0490a79 0x190c0014a95884e) (w 0x2a5e2418a8e8c87 0xd6254dc0670765 0x1fc254ec2eb0612 0x2740564a9f81f2)) (q (w 0x2a862ea8110813b 0x44a551c4eb08ed 0x1b1a552c007000a 0x1dcc1a386c78d92) (w 0x2aa621385ae954f 0x137408889db08d1 0x2ab62ea85ef1557 0x2abe3c7828b11a5))))) (q (q (q (q (w 0x2ac6460828b0f15 0x2ace0db832b06b9 0x238a37bc6f708b5 0xe7c22d4ab58906) (w 0x2ae62138774956f 0x1a7a55dc5530bd9 0x1b243364abd8bde 0x1b262518a368cdb)) (q (w 0x13ac23a85330c29 0x25a624f89688a67 0x1862088c5ef0221 0x27c43664abf8612) (w 0x2622366c37d0786 0x1fca4c4c1110636 0x130446949f181f2 0x137446f4ac18fa6))) (q (q (w 0x12e02580a29587 0xe0a051c36d0731 0xdac1c0438386d6 0x80e0ec82028703) (w 0x160a1ccc56b0b3d 0x15a42c045838ad2 0x7c60eb81f08b03 0x25a22cfc56b11b5)) (q (w 0x15842be48db8c56 0x15ee2b0857a8afb 0xdf20fec1d103f9 0xd941c6437d86c6) (w 0x7ae0e781ea871b 0x16422c9c5630b25 0x159428d45918ac6 0x7b60e781ec8a37)))) (q (q (q (w 0x27ca4b4c0791345 0x175c4b149a38902 0x270e2eb89c292c7 0x4424f9c0f914e9) (w 0x175456141118baa 0x241e2eb890694eb 0x2af20d9c1b314ad 0x13641fc4a578a8a)) (q (w 0x27a62eb89e887f3 0x1a7a4cfc28b133d 0x17544c4469f8a8a 0x23fe0e788fe9313) (w 0xa320c6410005 0x18fc00146398c72 0x10e32980428007 0x8ba05ac6590169))) (q (q (w 0x1a3c117463f8d1a 0x8be349822e8ca7 0xf0a170c6b505c1 0x1b841e146598dbe) (w 0x1a3e37283c28d1b 0xf0a349c6e70785 0x1bac1ff43c38dd2 0x1ad638c851a87ff)) (q (w 0x146a36fc71d0a35 0x1d2c2e9451b8e36 0x1b963a785d28dc3 0x2d22e9c74d0ba5) (w 0x1da417040b58ed2 0xffe3b483fe85c3 0x10a370c75d0dc1 0x1c5c33240438e86))))))) (q (q (q (q (q (q (w 0x18fe3aa863e8ccb 0x18e232cc7550cb1 0x1d5c32946398eae 0x1a363ab868c8ca7) (w 0x19da32bc7510cad 0x1d4433e46778ea2 0x1b3e3a886ce8cfb 0xa35ac7510d69)) (q (w 0x1cd411740038e6a 0x1a3e39a868e845f 0x1902334c70d0cd1 0x1c3434946418e1a) (w 0x19ce35e86728d27 0x5a35ec887002d 0xdac00b43cd879a 0x1b9e442801686d7))) (q (q (w 0x5a1b0c361002d 0xf1c00b436d86da 0xf4e1e98016878f 0x5a374c82f002d) (w 0x21cc00b46eb90fe 0x1c5e42e80168e1b 0x5a38cc88f002d 0x222c00b471b9126)) (q (w 0x1cd643b80168e3b 0x5a3a1c7a3002d 0x211c00b474b90f6 0x1d3e3c180168e9b) (w 0xf5a00bc7c5002d 0x2c1eb4015802a 0x4600883d68017 0x1b9a1ebc81b0d79)))) (q (q (q (w 0x20141b046bd9032 0x1b7e0ea86de86c3 0x1ad228dc1d50a35 0x1fe437446b583aa) (w 0x1ba640a86ea8dcf 0x1c5a375c8090e19 0x208c38c470d9002 0x1c66413871a8e2f)) (q (w 0x1cd238dc81f0e39 0x1e643a1471d901a 0x1d0e408874a8e6b 0x1d3a3a5c7fd0e99) (w 0x1eec00b474d8ef2 0xfe62ea83f8802f 0x267a3a7c18b1281 0x78c16847518a96))) (q (q (w 0x24444b3834085a3 0x78c29847558626 0x78c4ae82bc8eaf 0xbd417b87d48ebb) (w 0xad415989ec8ed3 0x25ec390875c8ef3 0x1e0e390852a8ebb 0xf8c45080670429)) (q (w 0x1c8c12882bc8f47 0x17fc3b2875f148a 0x1f160f185470ade 0x200618980f90595) (w 0x1dcc40dc6b30595 0x13942778010905f 0x89412581f0908f 0x2176100855712d2))))) (q (q (q (q (w 0x21ce146856f1551 0x119c22783890c79 0x135c349487788d2 0xbec3df487b89b6) (w 0xc4c3f3487f85ee 0x1d5617a8754910b 0xc4c15889b71221 0x222e48388e2910f)) (q (w 0x171c35187250a55 0x78c2a387c5057a 0xcc41ae488f8ade 0x25064c582bc9127) (w 0x1f163e285cb111d 0x27aa4aec0dd08f1 0xeca224c44b0892 0x266c15f49698846))) (q (q (w 0x83a4c5c97b129e 0xa4c120499b83e6 0x38431e499f8536 0x106421083c293d7) (w 0x7440e7820e8833 0x27b615c82ca8843 0x148c3704aa981c2 0x30c06f811e957b)) (q (w 0x2b1636b83b29587 0x2c00880150e19 0x2b262e582c8958f 0x2b2e03483750765) (w 0x1c62566c1f90599 0x2b3e468800b0022 0x1fe048807f015d 0x181a039c0730139)))) (q (q (q (w 0x394091409d8642 0x14ac409432180ae 0x27aa568c1cf03aa 0xe4423a49eb81d6) (w 0x2b5607382ca95a7 0x14a256bc66d02bd 0xda443e888d0ade 0x17fc4654ad986c6)) (q (w 0x27fa56dc5610ace 0x12e44104add8bde 0xca411786ba95bf 0x97430242df85be) (w 0x964564832984b6 0x18fc34c46bb84b6 0x2b2601185308d33 0xb1a570c5650a55))) (q (q (w 0xb22571c25b04b2 0x73c108425b84b6 0x3340924ae583a2 0x18f434d4ae780be) (w 0x235c27d87f28d37 0x2ba62ca85ba89f7 0x14c2564c1e51591 0x18f2575c3dd07be)) (q (w 0x180a576ca4f0186 0x14e2577c5670ac6 0x15845704af18722 0x2bce187834495c3) (w 0x1ba2525ca4b0bfd 0x2bd600580150022 0x2bde0f2805f0429 0x2be609286470429)))))) (q (q (q (q (q (w 0x2b1a57dc5950a7d 0x13ec4a44ac790d2 0x164227dc8d70fe6 0x189c4a447338e66) (w 0x2bfe39c859095fb 0x1a52579c2ef15e5 0x1c72580c27704fe 0x22a400a800b0022)) (q (w 0x198436183449607 0x29b65368124960b 0x182630585bf0c11 0x258a305c34912ca) (w 0x23cc48a82cb0b96 0x189c4728618960f 0x198c36c83b28c4f 0x2c2e2ca86149613))) (q (q (w 0x29b41a44b0d8c3e 0x2b0c573863c961f 0x286c1a243218642 0x48c47a82c69437) (w 0x13442648a4e9587 0x2b9452e852c8993 0x2b3a572c1cf03aa 0x1812567c8d1002a)) (q (w 0x24545384ae78bae 0x2572538c5d711e6 0x199408d495d870a 0x29362a58a4c9623) (w 0x84c323c6470245 0xa7414a82408427 0x2c4e0df835e853b 0x14a258ac39708f1)))) (q (q (q (w 0x4438d4b178e42 0xb2a58cc8c9002a 0x2c1a58dc6bf11e6 0xe0c1de4b078bae) (w 0xc545834b1d87c2 0x14e41378202960f 0x19845344b1f8a7a 0xefc01683b894d3)) (q (w 0x2c861c183b8805b 0x1812591c8f3058d 0x17bc3014b25922a 0x2ca607387e8964f) (w 0x104c1d483f50a0d 0x1a6634c828e9657 0x1540f98275044d 0xd8c1d48870965b))) (q (q (w 0xa0c1a54b2f86ca 0x22c0f982269663 0x13d627a84749667 0x2cd60738313058d) (w 0x180429c80ab0a75 0x2ce617b85fe966f 0x145a59dc0bb0299 0x28259ec4f1085a)) (q (w 0x139c0ba817304e2 0x1b843b54173879e 0x2cfe47e89fe84e3 0x17bc2bb4b418ed6) (w 0x131423245778ade 0x1c043a085a69687 0x109c5628872968b 0x2d1e2b78a4a958b))))) (q (q (q (q (w 0x2d2624b810512b1 0x10d4008800b011d 0x11c5494b4b887e 0x2a4e17b8b46808f) (w 0x25225a3c61f0bd9 0x40c09849498c46 0x4b40228132969b 0x18d4365837c969f)) (q (w 0x18d62fb860686fb 0x1862365c4c50c31 0x3e455a4b518c46 0x2d56199835896a7) (w 0x14ea5abc8ef1569 0x185a5acc539014a 0x23bc2344b5b8b3a 0x141c3a7870f0b92))) (q (q (w 0x267c515474f8baa 0xfe41ff4b5d8606 0x24544778589070e 0x6fc4cf835e87f3) (w 0x12641c883b8837f 0x267e5ae81b287ff 0xd6430d82690de1 0x2d7651581a90666)) (q (w 0x1d625afc0651529 0x10e42de4b25964a 0x2aee24f8aba96c3 0x16b23a9c75308b5) (w 0x191422d4b63851a 0x59c0b6814e96cb 0x2d9e21c851682cf 0x2da60e881d30591)))) (q (q (q (w 0x1e025b5c0ef08d5 0x5e40e0812300ca 0xebc105834896db 0x1b1c3598a25058e) (w 0x282c2a487290e4e 0xd9416c882d10fa 0xc4c0c5836906c6 0x82e438848b10e2)) (q (w 0x2b4a505c3151121 0x123c08f4b6f895a 0x21c415f86a50cca 0xbd4063818d16de) (w 0x1e84086813f0f86 0x12b423b80dd0562 0x2dc617b87c496df 0x21f4315888d1112))) (q (q (w 0x37410588790a26 0x11dc08287e3024e 0x2dbc1c882d9105a 0x11dc05d84ad08ea) (w 0x21e2105c4ad0bca 0x1f0c23b84950976 0x269625689a50176 0xbfc43c89250a25)) (q (w 0x291408f88ed031e 0xd9c22d86f90cce 0x144a5b7c0c706c6 0x12345b74b738c5e) (w 0x1f0c42d8b7310f2 0x3740868161027e 0x1e844d285e508ee 0x12b4105885b05ae))))))))) (q (q (q (q (q (q (q (q (w 0x28ec43e420b908a 0x61409186630db2 0xd9409f87e301ce 0x125443c847f06c6) (w 0x1e8424c887100d2 0x12ec3e149a5893a 0x125443c89a516df 0x1f0c260888c934b)) (q (w 0x2ec08a810d027e 0x2dca5bac4ad08ee 0x18ac2214b778392 0x2764289851100f6) (w 0x1f0c06b81bd0266 0xf241e7888d0982 0x12e444643cf895a 0x19b4192815e96f3))) (q (q (w 0x23ee47d84d30ee6 0xf3c5bdcb7910f1 0x2ec1b08b750f42 0x82c25689a508ee) (w 0x274e04089d2934b 0x5640bf810d0f86 0x1e820bfc17906c2 0x4fc08287c3031e)) (q (w 0x5fe05d817f0fc6 0x2ec086813f16dd 0x89c1508780831f 0x19aa5b7c05500ca) (w 0x6140af81230cc2 0x1f8c073832509a6 0x2dbc25d87c3027e 0x63c23e8555014a)))) (q (q (q (w 0x127443888790f42 0x4d423f8499092a 0x2694416820b095a 0x1f8c0bf88fa831f) (w 0x22345bb810510f2 0x11dc5ba80dd0f42 0x82c2568135031e 0x22320c7c9a5105a)) (q (w 0x5fc08287e311f6 0x4d424e847701ba 0x2694416820b095a 0x1f8c530884482ff) (w 0x11fc25d87c3027e 0x5fc3d0819b16ea 0x2dd20bfc18f10b6 0x63e0bf8879092a))) (q (q (w 0xd840c783cf0f41 0x21e424a84770176 0x5fe10584ad02fe 0x15542f6862116f5) (w 0x2694416820b093a 0x1e820c7c17f1122 0x2942105c18f16ea 0x116c43e86f50db2)) (q (w 0xd9c1b28845019e 0x2c34444842306c6 0x1e840bf8891095a 0x1264438847f031e) (w 0x5fe105849510f2 0x47a0c7c0c7023d 0x282c42d420b8336 0xf3e2898b730c42))))) (q (q (q (q (w 0x2114269c0cf08b5 0x12245b586fd129e 0xd8c1b3836510e2 0x1e02335c8750bb2) (w 0x2dcc21d885b032e 0x23ee24f81790a22 0x1afc477848508d5 0x22243c0828d0692)) (q (w 0x2dcc315843b10b6 0xd941e785130a22 0x127c07785d906ce 0x21121e7c4ad11f6) (w 0x4fc3f1831311f2 0x121413680c90f86 0x23ec07785d906ca 0x32413649a5895a))) (q (q (w 0x269442d81c30f86 0x12b41b288fb079e 0xf3e43a866b16f6 0x19ae1a18a290c09) (w 0x1d24360876b0eb2 0xd9c15882f70dc2 0x23ee18a85ef06d2 0x222444689a5908a)) (q (w 0x1884315885b1122 0x2dea505c5d916ee 0xf3c3d08a298946 0x13043e14b6f82fe) (w 0x6f4505851296eb 0x2de443c888d16ea 0x12b41e787a116de 0x144a0bfc17f10ea)))) (q (q (q (w 0x12145b543cf8362 0x282e2ec836706ca 0xafa5b7c4a316ed 0x2ec0864b7792fa) (w 0x2dfe5b5887496fb 0x27125c0c43f0a29 0x22442f783150e92 0x144428781790c4a)) (q (w 0xbdc158836906ce 0xd9c1b28918938b 0x2b5e56b87049233 0x2c481c0971205) (w 0x2e0e44183610292 0xd9c1b28ad708dd 0x2e16277861a95af 0x2e1e00a800b06c1))) (q (q (w 0x34415f4b89885e 0xb4c0d7812c9717 0x2e2621a8b88971b 0x1c12590c02d1641) (w 0xd8c4fc481b9036 0xdfc39449f986d2 0x2e3e218851686ff 0xb045c8ca450e51)) (q (w 0x11dc20384789727 0x128c0e4812c880f 0x6b44d94b9585ae 0x1d2434e82be9367) (w 0x256624a8958972f 0x4a25ccc2b115a9 0xaf20d6c1ad010e 0xac43a44b9b9722)))))) (q (q (q (q (q (w 0x2e7e58d8344973b 0x2e8616b81bb0259 0xd225d1cad91111 0x154c1f04ba5850e) (w 0x220c5c44ba78722 0x2ea617386189713 0x145c4ce81bd0296 0x6f4289499d9712)) (q (w 0x1884251814b1757 0x18842518ba9079e 0x542198b2e8297 0x2fc28c8b830822) (w 0x1b645ba81bd08b6 0x246437e8701129e 0x13ac3f188750bb2 0x18840a584f309de))) (q (q (w 0x22341b183671106 0xac4138414b8946 0xda41b3884511c2 0x24663f185ef0bae) (w 0xd82597c5ef12c5 0x2e5416b80b90052 0x27f43b88b2f10b6 0x6c40b6887508ca)) (q (w 0xd94262891909da 0x24662eb84a306ce 0x23ec4448b891389 0x2dd642289c58bae) (w 0x216a5c1c9190946 0x224448c8b8316de 0x22320a5c88d0296 0x17b25c1c4a316ea)))) (q (q (q (w 0x2eb625182d70c5e 0xbdc43e888f1059 0x211444482d90562 0x2244310899d0bda) (w 0x216c251888d1706 0x2802447c543175a 0x211418989110bb2 0x13cc27587e310ea)) (q (w 0x223c26289191122 0x52c2a18bad10b6 0x52e446836706ca 0x3e448885d913a9) (w 0x13ac3f188750626 0x13141b3836509e6 0x17bc1388b2e911f 0x131444788910bae))) (q (q (w 0x223e158836906ce 0x186413983cf066d 0x128c3108ba90c2a 0x22421e7cb7b0676) (w 0x2dec25183cf16ea 0x22221e7c17f111a 0x223c4224919946e 0xf3e5bd888d079e)) (q (w 0x1bf446d87211745 0x1764241846f10e2 0x13ac3f1887501f2 0xd9c1b284c509e6) (w 0x53405c8b94933b 0x2d445d483331676 0x150c31782d7133a 0x2e7438f40b9975a))))) (q (q (q (q (w 0xda41b38ad9108a 0x175c2f78919133b 0x2eb42a180b91122 0x52c1e7885b05ae) (w 0x2dec446817f0946 0xac44fe85d28173 0x125443a88451422 0xd9c1b28a3708fe)) (q (w 0x27e4416414b86d2 0x1d2442d871f05aa 0x211443e82b1111e 0xda41b384c50296) (w 0x14520a5c5ef0bae 0x199c26087c316da 0x21d40778b6b0e0a 0xd9c1b2847f092a))) (q (q (w 0x2466315850e879f 0x246424f83cf10e1 0x175c3158b890296 0x2806077846e879f) (w 0x2cee23f849516fd 0x22225b6c72115b1 0x5fc1e7899d933a 0x175c05c87a116f6)) (q (w 0x21f21e7c88d0bde 0x2dfe4168b758a8e 0x2cee1b383651675 0x28061b383651401) (w 0x1f8c5c1c3251731 0x1acc500887509da 0xac42e986e513fa 0x17bc2eb836906ce)))) (q (q (q (w 0x2e764228b99898a 0xda41b382b10ba5 0x24625d7c5ef0bae 0x2ebc42249199712) (w 0x2dd44444bb193fa 0x17b416a8919105a 0x21144e2885b0c5e 0x150c5ce8bb11676)) (q (w 0x22340bf85d7079e 0x5fe05c87a116f6 0x2ec30c816b0219 0x24ba1e7caa309d6) (w 0xf3c43a8a0b090a 0x1e841b18367019e 0x5fc44886210172 0x33c497417f96f6))) (q (q (w 0x11fc24a88751416 0x2e4a1e7c36306ce 0x20b248cc9f903c6 0xf3c0bf492f8aaa) (w 0x2dec05c87a1108a 0x5fe0da85168173 0x12541e7c39708e9 0x2e44fcc4eb138b)) (q (w 0x27140a5899c9417 0x224444685ef0a86 0x2e8a0a5c0b91416 0xebc36a87210a9e) (w 0x154c438849100d2 0xd8c1b2814b10f2 0xf3a0a5c92f0a86 0x23843f1492f893a))))))) (q (q (q (q (q (q (w 0x245427584ed1122 0x2b6425c871f10f2 0x13142a1854f1112 0x52c3d0888d125e) (w 0x33c48c414b8172 0x12743d088450562 0x122c524491990fa 0x1e82497c36306ca)) (q (w 0xe5c29e499d891e 0x27141008b7e938b 0x126423c4a0b9112 0x152443e4a49809e) (w 0x8044168a4910e2 0x2b661cb853d072e 0x14f4027849508f1 0x246423c4b3b872e))) (q (q (w 0x14f40278201105a 0x2e40a5839715b2 0x14f402784788297 0x282c48c4ad9872e) (w 0x2b641cb85390b2a 0xe5c29e8201105a 0x282e5b686d49233 0x154c4448871125e)) (q (w 0x224448c85430a9e 0x24644fc88789233 0x2e40a585d71122 0x24660d585128297) (w 0x188430c81630a25 0x16740e1833682c7 0x51c30a86190a26 0x2e40068ba902c6)))) (q (q (q (w 0xc4c42d41478c42 0x17640bc81c315ae 0x61c0af416381f2 0xb54156492f8626) (w 0x24bc42d835906b6 0x58c28c84370f02 0x185c38285950cda 0x8e417282e708de)) (q (w 0x5340a480f90466 0x12b427988470fc6 0xd9c4418365098a 0x18842ec800d026a) (w 0x52c43a80b9028e 0x269442d413596f6 0x18ac317888d1112 0x22442ec8b7910f2))) (q (q (w 0xe4c0238b1c828f 0x1f8a0a4c0050aa6 0x246c3e184c51232 0x21e44fe84c11422) (w 0x223425c8483175e 0x51c0a48871108a 0x2e41b281351122 0x134a05cc14b10ea)) (q (w 0x253c09ac36306ce 0x28a43d08b6b0dfa 0x17641b38365108a 0xea20a3c47f10ea) (w 0xd9443e85451416 0x51c05c414d86c6 0x2d0c28940b98296 0x52e15886e0828f))))) (q (q (q (q (w 0xd120b1c4ad0a25 0xb9618982398306 0x2e2209ac1351089 0x445c342e78022) (w 0x88c135835c895b 0x10bc44182e689a7 0x12b644184ac85cf 0x116a2c1c2550b05)) (q (w 0x13a425647c396ee 0x2341df488389c6 0x22242eb89a49237 0x18ac42d8891111a) (w 0x24be2878b6f0c42 0x222442d85d711f5 0x18ac3178891111a 0x223c44648fb8c42))) (q (q (w 0x23ec28c81c910b6 0x4d2447c92f108a 0x280437e894f090a 0x224427588750bb2) (w 0x143c44684c51732 0x223e44787a111f6 0x1442497c2f91445 0x223c42249a58356)) (q (w 0x27e60de8518911f 0x5fa500c3150595 0x2754488417f89e6 0x22443f1832501f2) (w 0xd9c1b284e509ce 0x23ec42247e3898a 0x27560f9854091f7 0x282e0338a0b0759)))) (q (q (q (w 0x222443887810a96 0x12b4173842d0862 0x12bc208836306ca 0x2112511c88f0172) (w 0x12b43f1c5d90fc6 0x288c441840310ea 0x1f8c43a4a23911e 0x2e425747e39106)) (q (w 0x15542f640b98fc6 0xb644ce814c8fc7 0x23ec0a6c5550bda 0xb9c216888910e2) (w 0x223c20880b9095a 0x1b0a05cca23105a 0x12b61d682e793c2 0x220e1b183651415))) (q (q (w 0x220a0a6c14d1111 0x10440a6882d0a96 0x10d4444843310e2 0x223c05c84370f02) (w 0x253c09a40b991f6 0x1e842ec8b6b0dfa 0x11fc24a84a310ea 0x2e61b383650172)) (q (w 0x17b209ac2890b59 0x2dea0a6c55305ae 0xbdc15e40b98172 0x76c4bd82bc8f03) (w 0x2c7c524853c8f43 0x1822416c5530722 0xc5448348759286 0xb5c5164883899a)))))) (q (q (q (q (q (w 0x254057488f8c5a 0x250e539812091f7 0x1a6644088030d31 0x892401c0770255) (w 0x188c2cf48818402 0x282e04683c0933b 0x2f2511c08d0261 0x120c45641438286)) (q (w 0x33c4804a299142 0x2b5e48582cc9493 0x27a256cc095029d 0xc542f789c70a0a) (w 0x2db613483989687 0xf0a4b6c29112d9 0x2dde1ef8b758952 0x2de618f832312f1))) (q (q (w 0x2dee06280d30c85 0x2c00880150e69 0x10cc0084b7f8f5e 0x242c1654b87885a) (w 0x23bc47980ef0bb2 0x23240058b189713 0x63e0bd818e9633 0x17fc010864316ed)) (q (w 0xafa5c9c2bd057e 0x2b340f647798ef2 0x1a44320867701f6 0x74c3c04b998d2a) (w 0x27f455a4781839e 0x176448880f90d62 0xd6418484cf173b 0x2da454c820c9747)))) (q (q (q (w 0x20943fb85d500ce 0x267c1998a2f0eee 0x99c1848ba30fb2 0xbac1af835904ea) (w 0x73c40b81cd03a2 0x203a0e6c0d10f72 0x28be317881795be 0x1fec17b8a130f01)) (q (w 0x1540bc812a9427 0x18dc35f820d0692 0x270c18a86af11e6 0x74416c87f70512) (w 0x1fea106c1cf03a6 0x2da6363834b05ea 0xa243bb80870fed 0x27fc4094ba3851a))) (q (q (w 0x1ee417d8b690eca 0x4b45d18179037a 0x20942f7820d025e 0x18ac310881d1042) (w 0x1ffc56f880f0946 0x1fea106c0bf145e 0x25ec56fc8210f02 0x202c2ec82cd0d56)) (q (w 0x1ffc0e981d1020a 0x20825b4c0dd145e 0x1aac4bd8ba38f02 0x1f640e88313058e) (w 0x28bc3ff80dd16d2 0x47a106c20d0ff6 0xa1c5874b05960a 0x29745684b0f80c6))))) (q (q (q (q (w 0x204c144856f0842 0x20742a185550fee 0x2ea61ba852c96d3 0x10825d7c1d5039e) (w 0x5f41a244218516 0x256e4ad84689763 0x37407c89270fb1 0x2ed607782cc9767)) (q (w 0x2da25dbc1af06b1 0x111c3704b698a9e 0x1a0a5dcc1d503a6 0x15bc56847838f06) (w 0x10240514bbb9026 0x2ed25dec53b0813 0x203a5dac1d303a2 0x2f065d68bbf8972))) (q (q (w 0x203c5e1c6210e25 0x1f6441283090972 0x7441d589f713ea 0x2f043ff43ab8ff6) (w 0x165459b43ab8756 0x150c3908bba9783 0x2eca5e2c54f103a 0x84416b82cd00aa)) (q (w 0x15545b487f70ffe 0x74c0e88bc50d06 0x128c1d58543039e 0x17e456843ab977e) (w 0x1fec0e781d3057a 0x2ee4355872112f6 0x201a2fcc3ab0d56 0x17b440784a5039a)))) (q (q (q (w 0x1ee416b8bad0376 0x1e04068820d0ffe 0x73c0e982c1057a 0xeac355897b0ff6) (w 0x17b20e6c5f90a86 0x1d644ff43ab8946 0x209440e85ef0e92 0x7540e986210c56)) (q (w 0x290c4a58bb48bf3 0x7343cb87fb039e 0x17e417b87fe839b 0xd622fcc7fb0c5e) (w 0x12844b947b98376 0x16e625085b895a3 0x2da64038baf1025 0x291c160820d0f2d))) (q (q (w 0x8363fd81cf03a6 0x2eda0e6c1cd1041 0x100c28c4bb385a6 0x7362ec81cc8807) (w 0x2efa5dac54f1781 0x284c184861909d6 0x284e41081cd1016 0x186406e8309058d)) (q (w 0x74424a84eb1546 0x244a5dbc1cd1016 0x62c3cb87d9093a 0x2edc4078a130336) (w 0x1fec3c0869d11e6 0x187c41081cd1016 0x284e2a48bae8fb3 0x26d65b089b50a31)))))))) (q (q (q (q (q (q (q (w 0x1e0434e88f313ed 0x1f6441287fb03a2 0x125440b47819042 0x202c2ad82d50bda) (w 0x1e043ff862d039a 0x15240348ae48fb3 0x204c3cb880706ea 0x202c2f6849d0932)) (q (w 0x1e043ff862d039a 0x201a572c7d90fee 0x1c944098a13105a 0xb5c3cb8a430d46) (w 0x73440581cf15ca 0x1f643fb87810ffe 0x291c3fd47818ff6 0x1e062a787808fb3))) (q (q (w 0x203c41285f9176d 0x12e422885bf0bde 0x15bc17b852f0bfe 0x7540e788131042) (w 0x23cc3fd8781103a 0x1d9435187250d3a 0x157c5b441d5948a 0x15145d744518a86)) (q (w 0x204c4038781103a 0x73440585ed0932 0x1c9416a8451145e 0x7360ea87ff0d46) (w 0x204c41085471775 0x1a8c3928781103a 0x8340e6c1cd0fee 0x8360e687d883ab)))) (q (q (q (w 0xd7a228c1cd15bd 0xbac13a8777038a 0x1fdc15e820f0842 0x2eec394868b0aaa) (w 0x74c0e882d71042 0x1fec3c0881d039e 0x1ffc0ea8543039a 0x1f643cb41cf88a2)) (q (w 0x205a0e7c1cd039e 0x73c1068797175a 0x73c5d187fe839f 0x4ca0e6c7fb039a) (w 0x10fc4df41cf8102 0x74e24d895483a3 0x7560e3843f0a2d 0x1ad2106c3690a35))) (q (q (w 0xda436f442186d2 0xfa61f4858286d3 0x2b62228c499174d 0x15845bb449b8382) (w 0x160e2ec88008a37 0x21ca2fcc17d0ea9 0x17645b546b58a8a 0x1d56002885c8dbf)) (q (w 0x29c23bbc5491595 0x175c35d4781862a 0x1e5e2178b4a8d77 0x2c3a269c29109a5) (w 0x151456247d9832e 0xfe626c83f88fef 0x256a3fdc5d915ad 0x13343a747ff8baa))))) (q (q (q (q (w 0x1d5603c87548e9f 0x1e5a3bbc48f0eed 0x10541fc47978872 0xef40198b1c87f3) (w 0x12c425b83c29003 0x166c2778614900f 0x203e0f482c09017 0x2e021bec1cd06f9)) (q (w 0x23bc3fd48138c4a 0x2dec40347fb91e6 0x14b240bc1cd08b6 0x238a296c2c11722) (w 0x1a6a40ec11f120a 0xa3e0e6828f0d32 0x2bd234cc0ef0241 0x1406d469b917e))) (q (q (w 0x1c2c2704821801a 0x224446784e18d1a 0x209647886de8e17 0x17341b985710a51) (w 0x3cc15c82cc90bb 0x164e13085928573 0xe1c50883f10761 0xac417b8b4290e7)) (q (w 0x100e2018512920b 0x16b24adc4350a29 0x1c4a4dfc25904c2 0x1c841684a138666) (w 0x28be0cb8b3085a3 0x175c1588b1b0685 0xf407e4a47862a 0x11da07ec2cb0592)))) (q (q (q (w 0x1a9a538c4ed0212 0x13543014ac58722 0x1b441c64acb8bea 0x135426c89788da3) (w 0x1b1c1a14ad7839a 0x23aa56fc76515b3 0x10c400548eb8566 0x60c0914ae5886e)) (q (w 0x7340014af581d2 0x18e60e686388007 0x190a224c1cd0891 0x73431e4643839a) (w 0x19060e686408c7b 0xff234ac1cd0d29 0x73434843fd839a 0x18fe0e6863e8d23))) (q (q (w 0x8ba329c1cd0ca5 0x73443b422f839a 0x25e60e6897890ef 0xc82580c1cd1601) (w 0x7345764321839a 0xb7e0e682de95db 0x2de24f5c1cd13d5 0x7343bc4b0f839a)) (q (w 0x2c6e0e68b928ef3 0x2e62598c1cd16f5 0x10442de41cd839a 0x8e618d82389687) (w 0xafc537c5c514dd 0x2d8653c845a9697 0x7f25b4c55516b1 0x1a525bbc6410cfe)))))) (q (q (q (q (q (w 0x33c50a4b798c82 0x886043822096f7 0x2e4e45084250f1d 0x2e6622d8b310785) (w 0x2e8e0f686410cf1 0x2e9e0dc80870261 0x20725d7c4230b59 0x1d0a5dbc5d901de)) (q (w 0x22d400a800b0022 0x2eee32183c29773 0xea25dfc30b1601 0x1d6a5e0c413070e) (w 0x78c160475b8de2 0x89c0158222978b 0x1ec455c87a48057 0x72424b85189573))) (q (q (w 0x9541298156978f 0x2f2624288e284ab 0xaf415f80211745 0x10042ca84429747) (w 0x271610089c49797 0x2f3626584c7149d 0x23625e7c25d0b21 0x236618982cb12ce)) (q (w 0x2eea5c5c2f51715 0x3bc1654bd186e2 0x1acc5e9c2b10bb2 0x2f5e18486f917ab) (w 0x2f5c22d8375117d 0x128c44e8b7f019e 0xf541e883cb093e 0x2d625ecc44708fe)))) (q (q (q (w 0x22a25edc56b0bc2 0x2f6c45a849517b2 0x1441eb4bd990a6 0x4cc09880d701aa) (w 0x15403485410f5e 0x281410a87d103e6 0x1d5c394868b0982 0x20ec2b7837503c6)) (q (w 0x155446688c9113a 0x1a6c2a1854f0aa6 0x9d44298bd90bda 0xf541e883cb0ad6) (w 0xd461a98351069e 0x14e21a9c1e30429 0xf5e2b5853b00a6 0x281652786cf0719))) (q (q (w 0x2f6609880b70265 0x2f6e165894b0581 0x4825eec1810245 0x185c4684bdf819e) (w 0x2f8e311861697c3 0x25e21bfc37f0a55 0x28642f64be58952 0x5242a9853b17cf)) (q (w 0x25ec5214be98ad6 0x214c0f182150d06 0xf5434d854304ea 0x20ec03483d10796) (w 0xaf25f5c89d0aaa 0x78c1588215139e 0x18bc24a8be6939f 0xf5c5ac80a3116a))))) (q (q (q (q (w 0x15ac5f5853b0a72 0x127c5f44be787a2 0x154c5ac88b50c5e 0x1fea5f3c56b17ce) (w 0x190c3684be981de 0xb342e886de8da3 0xf2c5f38b7e97d7 0x2ee25f3c3d507a2)) (q (w 0x214a5f6cbad16b2 0xd6446682eb0f8a 0x2ee25f7c2d70c5e 0x23345f78bf18972) (w 0xab434d883b038a 0x2fb42a785551192 0xd4411d856b046a 0xf2c1e883d517ce))) (q (q (w 0xf2c2b58bec838b 0x23421a8c3d507a2 0x35c09443cb8c3a 0x1876079846887ab) (w 0x26c25f3c5531759 0x2cfc35549b1809e 0x17bc42989f505ee 0x18ac21f85b4967f)) (q (w 0x15a42b58b59116a 0x14402681768b6b 0xaac2da82a8809b 0x153c11d81c5046a) (w 0x71411d82350556 0x8d62b58b5882ef 0x14ea154c1770aaa 0xaa445a42ab8aaa)))) (q (q (q (w 0x16d62aa81768553 0x15ac18483150795 0x125424f80a28797 0x233459f88be97db) (w 0x175c5f68a371192 0x14e446881f30432 0x155459b853b07ae 0x21a41e8856b0796)) (q (w 0x8661548177038a 0x214c2f782b113d1 0x7cc0558315119a 0x21a42b585b50a76) (w 0x71610c84c5038a 0x8662b585b50a7d 0x15ac10c821d0a71 0x25e20bbc1c502ee))) (q (q (w 0x13cc19b41c58622 0x15ac31086170c2a 0xd0a10cc23f0476 0x2241df421d92a6) (w 0x35407f81ac847f 0xf2e15d834a8553 0xb5429d83d70405 0x22d211dc56b0476)) (q (w 0xc545f043d196b2 0x23321ebc56b0612 0x17bc2ff45b58972 0x86452288d10eca) (w 0x16d43d788b511da 0x15bc3e2883b05b2 0x21a442988bf05ee 0x16dc46488cd0476))))))) (q (q (q (q (q (q (w 0x8662b4856b02ee 0x116c0e18bd706b9 0x130406783750fa2 0x22a42238853117e) (w 0x22d424f8495113a 0xd443d788cd046a 0x8642f6847f02ee 0x15ac25183d08477)) (q (w 0x1aaa1a8c2190bda 0x33c5e983751316 0x233442988bf05ee 0x127c24a889d1152) (w 0xd443d78235116a 0xf5c10c85ed08fe 0xf4210cc23b10d2 0x8ee10c856b0c5e))) (q (q (w 0x15ac29d81f313ed 0x17bc4ff87650d66 0x214c17b862111a2 0x18ac464823b10d2) (w 0x8644668235116a 0xbac4f74219917e 0x13043e881c306be 0x15bc2988729148a)) (q (w 0x227446481e306ea 0x15542a9854f1076 0x233410c854302ee 0x214c2da88b50c5e) (w 0xcd41d44177917e 0x155441d42358a52 0x153c464423b8432 0x15c44bc43358432)))) (q (q (q (w 0x242c41743518ae6 0xc540778b2f120e 0x2dc442943d18baa 0x8ec19a88bf119a) (w 0xaf20bbc17710d2 0x2b7c4ff423b83c6 0x8642f18176866b 0x8661848bd282ef)) (q (w 0xaf21ebc0e1023d 0xdd44c545698566 0x2cc5bc456b819e 0x9fc10a45718042) (w 0x9841fe427f83be 0x16de03483b28b6b 0x1ebe34881f90c79 0x1f4607180ed0c85))) (q (q (w 0x20ee2f982f10bfd 0xa141a1485392f2 0xe2431e486985f2 0x2c3c4f582ca913b) (w 0xec01c8bea9153 0x10432148b581de 0x23260f58530917f 0x16ba466c6530cf5)) (q (w 0x23340fe48d187b6 0xc641878694919b 0x242e06a8a82920f 0x18f21eac08107a9) (w 0x81c4fa4a8381f6 0xc32d4b3f8686 0x7e4320400381fa 0x196e0ce8ba481fb))))) (q (q (q (q (w 0x4825ebc0d30c79 0x16b202bc05701da 0x190a5f0c3fb07e2 0xfdc5934beb81f6) (w 0x1b25f6c4d908ca 0x1c1c2614bef832e 0x12cc1e1468f8d1e 0x15e42ff47078c86)) (q (w 0x2fce03182148af3 0x14f25fac0410421 0x17cc2ff4bf783e6 0x6a40e187ea97f3) (w 0x7c1cf86cc97f7 0x12a4235812107ea 0x111c22d83dd1792 0xc0411786b8803f))) (q (q (w 0x136425f83c2845f 0x79c161430189aa 0xec5f746b985e6 0x15e617c85788d9b) (w 0x2eea5f7c2ef17f1 0x8525ddc377070e 0x1d225fec01b0042 0x169a5ffc5670aca)) (q (w 0x2721f7c3ef07ee 0x17d41e1409d8bee 0x182430383f70beb 0xac40ee88fe9803) (w 0x1a4c10648ff83c6 0xa0413c8690841b 0x12fc2598a4e84f3 0x15a617885688503)))) (q (q (q (w 0xc3618683170d21 0x2eea18bc2c50685 0x1eda601c3710712 0xec5fa4c058362) (w 0xf401b821097eb 0x234201bcbf508d6 0x2f84254868f07be 0x2fd6079846a91a3)) (q (w 0x130a603c28b033d 0x3cc4f644c38952 0x23960bb88e493db 0xcaa120c1770481) (w 0x5dc515432b82ee 0x16160bb85849457 0x2542378c1770de1 0x5dc0d9495182ee))) (q (q (w 0x2ace0bb8ab28367 0x1922005c1770015 0x5dc008464982ee 0x560bb80148023) (w 0x189a423c177108d 0x5dc3cb462782ee 0xa760bb829c8f2f 0x2d724cfc177133d)) (q (w 0x5dc0df4b5d82ee 0x25b60bb896c837f 0x2b925c3c177170d 0x5dc3ad4ae582ee) (w 0x1d6e15b874882ef 0x4b4604c0ff0e2d 0x1d6e2f9875a9817 0x1e52606c275041d)))))) (q (q (q (q (q (w 0x303e49d87a9036e 0x30460dd81c90f95 0x16ba609c00b0e95 0xc4434a4c158512) (w 0x25e418e84e0982f 0xc8c56b431d961e 0x306e00a87169833 0x10cc2168b870016)) (q (w 0x10cc2168ace983b 0x15462a88afa983f 0x30861fa83f10751 0x2fec3e581b70f6d) (w 0x540088c128f6f 0xd7c14c88e497f7 0x25b41ab4c2386b2 0x543734c258656))) (q (q (w 0x25b41ae4c278016 0x33c3ef4c2991ca 0x172c15e4c2b8f2a 0x27b445f846a985b) (w 0xf0c18980f913e6 0x4460d48bf89c2 0x9141a14c1b8016 0x1a52122c2bd1746)) (q (w 0x2132617c2ed05e6 0x11aa618c7a9019e 0x135c45f4c338712 0x10ec28b4c3589b6) (w 0x1ec40678854986f 0x1e4c068879c9873 0x33c3d54c3b9462 0x3ec6194c3d909e)))) (q (q (q (w 0x265460287ca9867 0x30160438132932b 0x89a61fc6df0f25 0x14c2620c2a50aba) (w 0xc146144c438ade 0x30a63148c230606 0xdd41bd803b00d9 0x7c23581210302)) (q (w 0x138432b80e9023e 0x12fc25c84a90502 0x1d0a036c44708b6 0x116a622c0d501ae) (w 0x70c3f04c479662 0x6f43e04c498356 0x4400b4c4b8392 0x249a00bc00b002a))) (q (q (w 0x79c15e4c4d8942 0x109c5b14c4f85e6 0x309e0088c2696c7 0x257e4af8a231145) (w 0x3092628c25f03f9 0xa640a8813d827a 0x40c0944c2586ae 0xa641954c5380ea)) (q (w 0x2ece5d9835f18ab 0x2f42401c4a11005 0x3343214bd186ee 0xdd400f4c578186) (w 0x162c3024c5988b6 0x31360468c4c98b7 0x2f3e3028bcf0685 0x28aa194c3290685))))) (q (q (q (q (w 0x16a2318c6310546 0x18f4140458b8b16 0x116c06280d318bb 0x3140698b7898bf) (w 0x318e1f786d098c3 0x319601581f10445 0x4b2633c2910de1 0x2ef429e4c698946)) (q (w 0x2532635c555177b 0x6f46344c6d893e 0x31be25c885698d3 0x2ed442a4c71909a) (w 0xdd403287f698e7 0x31de3108c6c98eb 0x288a63cc4b91099 0x247c4ff4c7b894a))) (q (q (w 0x116c6198c56923f 0x1ac44a7830113fa 0x3102180c4470d56 0x166429d4c418116) (w 0x238c61084e098fb 0x12fc25988ef144a 0xdd4621871f0e4e 0x32060a0824098ff)) (q (w 0x111c22d8a731201 0xfec5a286de9907 0xfc627083f507e2 0x23bc5c484bf1869) (w 0x2c1435f80cd11e6 0xc4c077844705ca 0x2cb44f94b458306 0x1974359834915ea)))) (q (q (q (w 0x238c5c487050d7e 0x27ce0c1831301de 0x5ca57ac43f0a31 0x220c4714145828a) (w 0x13744454b2d899a 0x27f400f4c3581f2 0x1aac358894f0cca 0x321e1c2846e990b)) (q (w 0x249e03a8103124d 0x32262ad862b0bd9 0x302e0d88c531815 0x322e2aa859d166d) (w 0x1c5a646c4b907cd 0x1fb2647c08100ea 0x2f32648c6e901fe 0x1d46354c938c7a))) (q (w 0x325e3638746992b 0xb1c02a81f30449 0x1ec418a80ef0242 0x326633386b310d6) (w 0x1b7c368c0410da1 0x1c7c35988ef058e 0x64dc0ef0e52 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421969742839352174943134184580589344047108),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(15,3813890259493122472791719183842040341759967252),(20,7969822190145161576581),(21,8560118009301034123397),(22,8560262142083443769477),(27,56830500705233119050761780671291883527),(33,128450951049373550557331463),(35,15570378887),(37,113260906135695),(38,628940642682630719701058314375),(43,84628054391816724358004743),(54,2096708343687246292213319851997415971456664883025464729620),(57,62871559003799854343397511),(62,70124486732194071404748933),(63,62871559003799854209179781),(78,14093884494344268242975),(81,963883583378350214),(82,13356032097),(83,7969822190145161576469),(85,13356032126),(90,124824616366432827151122451),(92,67),(108,83572884127879),(126,14942159959822749024260),(136,14093884498192089227295),(142,217902232402425849837871349768),(154,111225344864159681416273961),(158,32071438946930506450836585654959448219),(161,986374640124461203),(162,557139212270719283052967755910),(163,56829689673801993970436172730790985798),(164,14497161351),(165,15385134061506068627509),(166,1153040265353109657),(177,9445746396066468855963),(179,8227964015537009361036),(183,68173278027813),(185,557139212270719285252192338054),(187,633893309312739995191453434013),(191,77380661308242536426627217),(199,84628054238688839737745430),(211,2531609),(214,55616823417926319323906193),(217,77378373745326614956466321),(223,633883637721724649017456173201),(226,2150158270771006118245676999983148),(230,28317910111549298036120025332288463987451904540676),(231,65288783422205408773832837),(232,633898146196754211053176610961),(233,118210990121110),(234,77380144799411771630887057),(245,10773132750418941878276),(246,10773348923201055662084),(248,11544076420),(254,1324083581899038726),(257,95668787273862),(261,84628386437726844896854036),(262,32040224014508261408079938),(265,2109588490735310590562870363340808),(268,1396220893684211737),(270,1391648023146627120),(272,55617081717386495296479377),(279,307041168638452088749129302044),(282,2190757759251544668352068463411268),(284,11806488200064943775769),(285,11363649245956354228265),(287,70125667467947571359719569),(288,102266259734690),(290,3568538476257635046128936893837132156448686086),(296,13134568226422339821604),(298,1067448230181314708),(301,11437512777947031134246),(306,77378373754333815083688096),(310,391851652635893780),(312,14130755464493819117618),(316,14610330271413866733609),(319,89464348029149190027550728),(320,1783494179029631042),(327,18610368442077862137924355328336510980),(334,1085473625552068770),(340,55616823417928518548480145),(341,15973294246),(348,1396180761509675027),(355,170428463366166),(359,1265540635704983572),(360,1032535084037082625523725967380),(367,311992928795602618697247981598),(368,124826092160020613624643610),(370,1441187618913247257),(371,2695489),(372,855787295844065437),(384,3467938762585488756192788560664682643677790233),(387,105565801250971),(390,14610298723676822274079),(395,11806208974138462494743),(398,17614218290707897049534109230584676396),(400,983009019246889179402557710361),(404,7748672788607977055102741177139247),(405,869299742987010207),(410,309521886228262374873621823536),(424,2292182188181463838263381710028846),(425,89464348029142593159110664),(432,80273342496835),(436,27381235811),(437,887298196832829572),(438,896305396087570564),(446,247610980104290664207699984388),(447,267426484283635801780595769380),(448,13423386756),(449,13691822212),(454,1468216364308684806),(460,1144046262788145326),(469,1153049063056670873),(481,15053020595190753755202),(483,923326993851793540),(485,96716463884617087231197205),(486,932334193106534532),(487,122060287959175),(488,38388006882169653008277529),(489,986377388634980484),(490,55616823422432118175875205),(491,10330573015638421438483),(496,8560262140434176327816),(497,8321835045),(499,123155772317792),(500,16108069005),(502,19647332235247982129479712),(503,13577312604388730724423),(504,772462319101455534384376617086399420514465905483379359769),(508,124826276857160326758129737),(510,1842030525603495980),(511,1044953325010231492),(513,1153045214162182304),(515,118761685901462),(516,1076477972109123718),(517,115154169283443240294711316),(524,123314603042287727034376258),(528,26643038307),(544,2810165),(548,32039596730626465721270276),(552,118211258949768),(563,12617996333166656798742),(566,232759326963731751916120752136),(568,15200680128819277242409),(589,8301958157414907936913),(598,97020134307169429919137800),(609,12839492374438575964188),(612,119688342092277903713206338),(617,633895424932924320242417828000),(624,2555846082366163931527589801771038),(634,1148538315999994054),(636,89464680070542517336350758),(637,9445701345770503897118),(638,14020088513050473570349),(653,1837528577726857282),(662,257522057164172478927826354196),(665,9445881511752475803863),(666,89464347903039054343880729),(680,1148550409419563174),(692,1387177408666705956),(693,126034243333484884202528793),(696,2150098843603384418180325745795078),(699,2576175540341064627155385100779568),(700,14020088513049668362285),(701,13429734148748914294828),(702,13429788193594314162220),(703,93393873393196100668145686),(704,16108069036),(705,1396163717603147807),(706,9445818464106941120684),(709,111225861386506744799559727),(712,1648379043718479918),(713,1648386740299874343),(719,1144046262788087982),(730,15089936610131060293671),(731,812120101089506725772176728089),(732,68009493773195773224362132),(745,15790962431127678763058),(756,3247018808626926354457),(762,123315119627687931564097602),(764,3210026231941520678941),(772,1720444884026638398),(773,38387453479834795660148768),(782,103367511432038939215151123),(787,9408924967160811716770),(792,596755108134178583095383679133),(794,14093884494344268267579),(795,3481897),(796,1769950938648330244),(797,905316444572688532),(798,1787965337157812228),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,13134568226422340083780),(803,10957762314144546209800),(804,633902376256405123706014400657),(805,102770058257947039094833172),(806,7416352313389977116820),(807,11843318661460032880688),(808,1860051520645808150),(809,1769972931565568044),(811,3252489),(812,14352044320389790793794),(813,11806353092076256960529),(816,3449113),(818,3514649),(819,3547417),(820,3318043),(821,520014601475679303397945753242079571984444),(822,3547423),(825,3350817),(827,3252517),(830,3252519),(834,3449129),(835,2576175540341064627155384631164976),(837,3547433),(838,14499618272979467206722),(839,307041169819174324852864073756),(840,1783483730447679532),(841,14942340130748496445506),(842,1819512527466643500),(843,5192891141994123632034088530215056),(844,10330573045874991202312),(845,119860593524836),(847,37783433377473434969669668),(848,1013428677844263110),(851,1013430327178879174),(852,10470006836),(854,93998336303003415255498774),(857,3547447),(858,111225787599526599590420497),(859,26599578134324323012624406),(860,11363649248705133256724),(861,1720545490481061935),(862,80273342496875),(867,3547457),(868,132506252148889),(869,140754602672223),(870,5354734420190529641733038620614660),(871,3252551),(872,23576710133423743126618116),(875,3023177),(876,3481929),(877,1278004),(879,12617969311018801217561),(880,15385134061506068627506),(881,72845455238512379174199438),(882,15938536383717355175986),(883,756685010740740136),(884,80273342496868),(885,900800198816596040),(888,869298643609600157),(889,3449173),(891,2535581006341135247580633233653780),(893,963862685005815845),(895,3449175),(897,2576168112700828905866535981408297),(899,309517049233599241753372704772),(901,628911624662493794067850821662),(902,864771401797632064),(905,1153061707440439455),(906,3514721),(907,80273342496892),(908,1143994578694602878),(909,1080944183911415920),(910,963850593599782998),(912,3416421),(913,3449189),(914,3481957),(920,102766074229612476140879892),(921,1783487032539594798),(922,684627416702812184),(928,3481969),(929,1008886589873487968),(932,15237560108916392214578),(933,80273342496820),(934,657604719426961424),(935,2576106206630961632929005114220566),(936,34156139297190099395354641),(937,267426484283635823773580034068),(938,110513268007047),(939,107598382910851808959569961),(941,15237573619715274326075),(942,126034354072493372836585513),(947,3137845),(948,85766269542453),(955,12101519019901194674201),(956,51177427936563469212387987540404125700),(960,1860056471401144358),(961,10957852425724613115940),(971,8892344073304956797065),(976,1878091758349754418),(977,89467889907615574369050641),(983,2150098843603384418182525842767876),(987,869283245211238428),(988,77378373754336014710841497),(993,26599393603827693777207316),(994,4612194980714644938793),(1000,15089828501747556081668),(1004,26598766387497142648471569),(1009,140751985377449),(1010,711649014467035166),(1019,2535581005433961199962053710848008),(1021,15237433991633412866070),(1023,945889557857576023181557948438),(1024,8560262138234951344264),(1025,68009493665100585403318407),(1027,1837526928593633346),(1029,140754602959055),(1031,11363649242107861958661),(1033,9408924968812025217169),(1035,56494339996463878690489379889950924806),(1037,1544799547535278102),(1038,292182262275129476396125175828),(1040,10470203527),(1042,12138353965102352875545),(1046,14430052520),(1047,1724943532630097942),(1053,1711436585125765173),(1059,1148541615004549255),(1065,517249969098023311461261407400700556984364),(1070,107598567378292547061915721),(1076,11806479219254303899693),(1081,846850122625727639556180221960),(1082,314470019017617729175188652064),(1083,65969876167093161339265914265216925700),(1085,122407650373614628820762655),(1087,85770296107069),(1088,8560118005452407636103),(1089,12655038445049581412374),(1090,900806791725064255),(1091,3210026235790146920468),(1093,38387748627752621074530326),(1095,132505648242841),(1097,77380661164109754017374368),(1102,119989097659022580941733892),(1108,36266966164661851563448705667630782888153027125252),(1114,846844682976048207785137086471),(1119,17176050736783805656175788417816461386989586275256853032607748),(1124,59156568543459506915483902770850103300),(1126,32038674249289998237229062),(1128,61147003104703472210778589159433306140),(1132,35665710025604610409078806),(1133,132506252288184),(1134,117657945448500),(1135,14093884498194169839678),(1136,1720444885033271327),(1137,12618104422856315822102),(1138,1148524020670759074),(1139,1720444882952806462),(1140,9408852906269245710496),(1141,1387141674538803225),(1142,169328817643545),(1143,3383639),(1144,2810185),(1145,3383607),(1146,2547993),(1147,292180447927016240232135835668),(1148,35666558584840849637711894),(1149,62871706577752443885592712),(1150,3416445),(1151,421971238626495623837709520239032994414596),(1152,1261055726567235604),(1153,539803820480350808250998997125),(1154,4686035998006323879974),(1155,14905541226988472623148),(1156,1013432525395492894),(1157,6936696435076882440339),(1158,103669226351078687398985736),(1159,1396180759832076310),(1160,1396163717401845791),(1161,1148536666664984729),(1162,3383679),(1163,689133764974657566),(1164,9445746397715736289437),(1165,70125667467947571359850649),(1166,69824827432991),(1167,13614260143428863828028),(1168,11363464594523139842073),(1169,101715093749800),(1170,141295566454848),(1171,68010047175517984443801735),(1172,65289115531152180200521864),(1173,119307280056392),(1174,119303454654488),(1175,14020088513050473668653),(1176,3121473),(1177,141304357945408),(1178,141295700901952),(1179,9445777919610364362792),(1180,277332120402534598015944507438),(1181,869283249036984350),(1182,4381456082570165067537778129305630),(1183,12654903335411560087584),(1184,19647258416744840498020384),(1185,12581075788782494711816),(1186,9408852909568317464736),(1187,3121461),(1188,140202632290463),(1189,2548021),(1190,1153040265353035945),(1191,3416405),(1192,633898145016036472503902929055),(1193,2629941),(1194,118761685852310),(1195,101709120864280),(1196,123709487833238),(1197,9445818456959444689056),(1198,118761684787223),(1199,5152187652345000833578649208488008),(1200,101715093651496),(1201,1720444884831944769),(1202,3137857),(1203,2629943),(1204,812122821762973238486863740936),(1205,833251703238492188),(1206,869296994543542434),(1207,119307279859764),(1208,67101249760377172994998414),(1209,9445818456959042003104),(1210,14130714926600017281072),(1211,15200554017583478210592),(1212,262470492037476332793191841836),(1213,3416373),(1214,2793781),(1215,26599393603823845285068820),(1216,3246996289529277874196),(1217,119307279974472),(1218,1531271706961149972),(1219,257522057164262566864500326420),(1220,38388006850631808615448607),(1221,15384980911628396961812),(1222,3514709),(1223,725163659089150004),(1224,72846340790327503502999688),(1225,725165861937872960),(1226,725163659088871452),(1227,1044936279962443912),(1228,8302007728899599098006),(1229,10921224649951651635236),(1230,9482707449202274214062),(1231,77378373727300121617735825),(1232,8560118009301033877639),(1233,1540300898059345990),(1234,8302034751047790223517),(1235,7748727257969557929808502066757654),(1236,15200626083974682902576),(1237,1391677160204681238),(1238,72845197092194933510815880),(1239,1400655222401368096),(1240,7969822193993922060423),(1241,65289410566464070132859025),(1242,435603969843311442845647236373175870169148),(1243,1400652473018236948),(1244,14362091606),(1245,1720444885033213983),(1246,109959485071449),(1247,13577312602188096593959),(1248,900803494868099096),(1249,1396185707835703334),(1250,127557778612359),(1251,4685765761686709780512),(1252,2398355979149968146454),(1253,77380144799408473029337248),(1254,2793769),(1255,31435797822528365793714184),(1256,9445746396066469306528),(1257,65288783422205409042309253),(1258,15973531687),(1259,1400688211777126460),(1260,65289410679057909577621637),(1261,3137879),(1262,115759001083088888255889478),(1263,11806488200064138477599),(1264,3449161),(1265,2109610787560398836092710112460808),(1266,3449143),(1267,3137847),(1268,4686022485557972975654),(1269,1787965337627713540),(1270,1396180761509871635),(1271,169328817643556),(1272,86869740806167),(1273,38551344259589032280089825976646885401),(1274,1396180759832076326),(1275,1396185707835727910),(1276,9445746394416664518809),(1277,2695479),(1278,3514711),(1279,14020088513050473963580),(1280,11437553347728146579478),(1281,89464348029142593159110694),(1282,262470492037476336092599304198),(1283,10201341976),(1284,106389641527148872540430368),(1285,70125667467947571225632921),(1286,7449665575),(1287,109964048244800),(1288,1540282755513507910),(1289,1153061707440464031),(1290,19647332235247982129446932),(1291,8321703957),(1292,101716705206406),(1293,37783433354935644885319712),(1294,881445952805698026144964837385),(1295,1544799546729873430),(1296,1144031963700494431),(1297,65289410679062857581273238),(1298,3514697),(1299,2695465),(1300,117661166960729),(1301,77378373727307818400473245),(1302,140753663361208),(1303,11806208974138261053457),(1304,10469187605),(1305,93096659623798584367194132),(1306,139651399532613),(1307,132506252411064),(1308,9445602263833211363488),(1309,812119194395110487953636663321),(1310,1080973870121197640),(1311,118761685434463),(1312,13422338100),(1313,169328347742233),(1314,3547445),(1315,4685765761686911189014),(1316,1261055727976579097),(1317,940942028867007175288410374204),(1318,131948442361897),(1319,14610298737421724516418),(1320,99136086627472196929921094),(1321,141304357945456),(1322,141295700902000),(1323,38388006967745191814332452),(1324,122060488827037),(1325,15570616391),(1326,2924841),(1327,1387137825643986969),(1328,4685869340628640587801),(1329,2695449),(1330,58337681405931764137058449),(1331,6936696433976766767237),(1332,1265547233580154912),(1333,756683907134595081),(1334,11843206029682604670984),(1335,1720444882952634419),(1336,1013428677843869843),(1337,2793753),(1338,14093884498192089202719),(1339,12654862768925824958472),(1340,13422788677),(1341,103367511405016790554009622),(1342,11843206029682604687368),(1343,84628054238689389224984581),(1344,89464237222577360865640456),(1345,14647106643978392584196),(1346,240188780625143531241661005846),(1347,12138353934861957513224),(1348,240186967199489090452979965974),(1349,15569838119),(1350,716158662482231443),(1351,572025878059081759),(1352,10469998689),(1353,7708197100478707247403394881036341),(1354,812122821762932697843544236040),(1355,572025877991858207),(1356,2548009),(1357,812120101089506725772176728081),(1358,9445602261633180622909),(1359,1080950779504418839),(1360,14093884496542821785631),(1361,1148541614534877334),(1362,117658348609669),(1363,14130498728526183006240),(1364,1396180759831846931),(1365,2576168112699906474075161754853398),(1366,314474552157368362210888507414),(1367,1080943083728019497),(1368,1080943082117406761),(1369,633893309312739995191319216287),(1370,12618104422856248598550),(1371,102761941663535759114797065),(1372,8855337958878606925848),(1373,140752589496504),(1374,1032478869355391905498124402725),(1375,140754602934335),(1376,16107405424),(1377,26598655598941361531961352),(1378,1013430327178879177),(1379,981897982156210240),(1380,107598382910851807147368453),(1381,14093884494345342246999),(1382,11437512777946494058503),(1383,1144034165945630846),(1384,9445818456958035034265),(1385,122060287959241),(1386,11437512784544167878681),(1387,2576128491667288936085707345477676),(1388,1950094376940568624),(1389,25502244924),(1390,14020097521898996146236),(1391,1715907196317302832),(1392,1603340298196131876),(1393,170427591024662),(1394,1013429776952729733),(1395,1720444884832075838),(1396,9445881516150992011440),(1397,1603338648727167012),(1398,2150158270771006118223683948429316),(1399,1720444884563615838),(1400,130857454723273),(1401,11806488233050628382752),(1402,9445818456959041667217),(1403,89464348029139843910148101),(1404,2109588490735310581555671108583432),(1405,1148550411701502118),(1406,1148550411030372511),(1407,1837530228068040750),(1408,14905446628855839596585),(1409,981902380337037398),(1410,217897094246462164817825415188),(1411,1860056471401144342),(1412,84930876147055783683063816),(1413,140754603090142),(1414,17114734814),(1415,314468809833471633322033012780),(1416,15827450544176243048456),(1417,77378373745326615895974033),(1418,118761685434503),(1419,15385071003414905503812),(1420,1080983771162443888),(1421,34714098371530974360876913147404806476809793323014),(1422,8560262138234951237764),(1423,127556637753478),(1424,8560262142083645120710),(1425,227053312196630),(1426,14056991008397483425854),(1427,14093884498194169970782),(1428,963857187447447575),(1429,7140220300586809573380627290947616),(1430,38387748641263419956666390),(1431,1720444885033271361),(1432,1842008535035191302),(1433,70125113957525223174709287),(1434,1396151621163147289),(1435,17114710248),(1436,14020088513050138124341),(1437,127558450077831),(1438,77379554463060768935116959),(1439,6491138631658601506050866566996005),(1440,14130768977492731273276),(1441,9445818463007429492817),(1442,1405117108299152838105065261731931968252403737),(1443,1148550411701649592),(1444,123709487833241),(1445,945879281988037223645469646868),(1446,65288783381672462371586183),(1447,7969822190145161560199),(1448,140202632290494),(1449,12618104422856248598559),(1450,77380661164111953577377951),(1451,15237542081323004928022),(1452,15973810273),(1453,140754602672303),(1454,633902377326338797979305238685),(1455,812122821762932697843544301585),(1456,12544686758223596371988),(1457,111225344864159680946511889),(1458,881516070650823149021779492884),(1459,77380144799411771631280288),(1460,15973294177),(1461,103367511405016791359471641),(1462,1144046262788145329),(1463,123709957873817),(1464,4612194980714980483113),(1465,1013431976446140576),(1466,15053020597939532824642),(1467,19948973304261589440970756),(1468,262463237744553761983627837444),(1469,19647332235247982129446937),(1470,711653963477475462),(1471,981897982155882520),(1472,9445818456959444320401),(1473,11437553347727341117465),(1474,9445881514501254799550),(1475,1013429776953188487),(1476,15237433991633413062681),(1477,1387144422915194909),(1478,65289115463598185789964436),(1479,77379554490087314904318097),(1480,2924853),(1481,900799098633592913),(1482,1013416029299327124),(1483,302093036513242585241462652948),(1484,462801633109055227006927343120744620400646),(1485,1607818055877279780),(1486,3468379739161312534559),(1487,35665710034617308497051670),(1488,7969862720892540469396),(1489,51177306242105847302383458256748167174),(1490,11806208975237504303121),(1491,65288783422203759506407569),(1492,13134550210374361751588),(1493,9445746397715736273049),(1494,127558449897625),(1495,111225344864159682557190192),(1496,11806208975238779363357),(1497,5192774760216294470220711923540121),(1498,2089201),(1499,3468384250455507804180),(1500,1008926177124515936),(1501,17614096576439003086086872860815671302),(1502,1044952774717259910),(1503,14905446628856175140905),(1504,812120101421584155593287475268),(1505,140202833592479),(1506,11363649242107862130708),(1507,9445746393866908999833),(1508,12618104422856248205334),(1509,77077839485464328783061136),(1510,119687567288493311217205314),(1511,520012275326686678888326205875323306229820),(1512,262470492037462823644113813510),(1513,1396163717401845785),(1514,1950106471568416793),(1515,14647012061239258005510),(1516,7969822190145161552008),(1517,35665599313614971095662612),(1518,84628054139606348930883592),(1519,10330573027183293546504),(1520,13577312602189103489072),(1521,140203706032318),(1522,262472003194750851079660224556),(1523,123708548587673),(1524,15237433991633412866073),(1525,15089828501747421822980),(1526,7748727257969816292311925057536079),(1527,1711436585125814331),(1528,1008926177124515965),(1529,89464347790445215033270289),(1530,103367511405016791359471635),(1531,15570878503),(1532,1711436585125773371),(1533,119860593524788),(1534,10920940892388331790341),(1535,1860051524471373874),(1536,67798375979971741657494453086925111358),(1537,262470492369504218070599090194),(1538,65288783422205408773832849),(1539,5841613759645180657457954581348376),(1540,5866753749204746666108),(1541,4564077006535420547593207150575740),(1542,10921269685947455553572),(1543,869283245211238424),(1544,869283249036984348),(1545,8043708269820587851828),(1546,111225344855152482161532969),(1547,14905446628856175214636),(1548,2576128491667288936085707681120300),(1549,119860593524860),(1550,1013429776953188476),(1551,9371959419221405409406),(1552,99135754559057272326660164),(1553,633902376256405123706484179104),(1554,32071479521656860845919319636179132564),(1555,981897982156013608),(1556,631417429234169230792559165597),(1557,86871619387413),(1558,1387176309222187044),(1559,14905446628856040955950),(1560,123155503644693),(1561,103367511405016791359496199),(1562,4686004467862606430239),(1563,77379554490087314501664913),(1564,131951596797973),(1565,10470227989),(1566,10201366549),(1567,846798140586371641577986113564),(1568,8892235968219517862033),(1569,107599010140684363212816420),(1570,8264848494286016135264),(1571,1012737714077104597877484068870),(1572,1013398437381013534),(1573,1013398437112578076),(1574,68009493773195773157253270),(1575,11363649248705133297709),(1576,1324092927747874822),(1577,55616823422433217687486599),(1578,7121303497298836471967),(1579,1842008533156143110),(1580,31243389005767659297080052690675254556443264860180),(1581,115457101795695841719599151),(1582,37782842924017844161134596),(1583,56494725384529268779364279835909595142),(1584,262463237744585288282276012038),(1585,61146779985817826005936089021854826500),(1586,8560118009301235474598),(1587,7121294490099581730973),(1588,8301863581822666064020),(1589,963880282762821766),(1590,1153045213155360937),(1591,794676),(1592,1835060),(1593,17113677876),(1594,309519165702387841792041230353),(1595,1148541613527990441),(1596,15033409588),(1597,7416419872882147139734),(1598,132506721837222),(1599,772471299481031874115503526656915550780277063683657678870),(1600,6420241645857810899091),(1601,3247018807526005350420),(1602,51676131922945350177255315678056071188),(1603,103370499912668569754288150),(1604,1085491219751436457),(1605,17114194089),(1606,15033663613),(1607,761192459464155260),(1608,5645383803774993989662),(1609,2150175607069896720337864199553028),(1610,7896107276393036062857),(1611,3023169),(1612,39554564465505325605575777523291257045092261355540),(1613,485937843235826441161149121442267434991620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33464d84591885 0x1b7a64ec4470186 0x27f408f81210d9a 0x320a366c0ef0cca) (w 0x1b7a064c0c9031a 0x3fc3a54c9f91de 0x274c6348c531943 0x1d44404ca38946)) (q (w 0x35437b874b03b6 0x26544e98ca3017e 0x2a5c26087df0f7e 0x15542f6862110b2) (w 0x21342518c8910aa 0x29044278849088e 0xb1a440c79d0972 0x176418a83d10602))) (q (q (w 0xc0c354430181de 0xa644b6832b06b2 0xc04421862f036e 0x1ff4112822903e6) (w 0x132651ca8f0fbe 0x14f429d822704d2 0x7cc26281ab18d6 0x32418083d10f7e)) (q (w 0x212405c845d0676 0x13642c8a8f0fbe 0x6dc559824f06bd 0x31ac00281f09567) (w 0x2acc10b824b8496 0x328c02688430c5e 0x21243fe80b908ba 0x216454787df1482)))) (q (q (q (w 0x7cc0238c6a809b 0x155405c845d0602 0x86c51542179092 0x18bc36d804718d6) (w 0x1f7c02682171086 0x1ff422e8859151e 0x13652088810aaa 0x1fec59a84b307e1)) (q (w 0x1d1c39d86b3097e 0x85e2b780ef088e 0x76c025815918fd 0x9d42088229015a) (w 0x7cc10b85a90b4e 0x12e2b780ef0bb2 0x2b6112824b044d 0x1efc3be81c10095))) (q (q (w 0x155405c80c918ea 0x278454a404b909a 0x16a43be873f00ca 0x1bda125c2750542) (w 0x8a40bb81db1462 0x2b402588430496 0x202c42a85870ade 0x11745da8c8b166e)) (q (w 0x290444085550ffa 0x18042238849109e 0x12e426804d0c42 0x131427989f30fbd) (w 0x169c0e084110a2a 0x31d410b87bf0efa 0x15542ec80b90192 0x15bc42686210c02))))) (q (q (q (q (w 0x1f7c08e87be842f 0x85c4218a1302ee 0x161c63581f30436 0x322c59b804710aa) (w 0x18840258055176a 0x15543fe845d009a 0x213c520888101de 0x215c42684471092)) (q (w 0x1efa025c8570972 0x40c3a584c101ae 0x6c4626863b17b2 0x31dc42c8a8f0fbe) (w 0x215c4b78c79011a 0xd22026c04b0736 0x65c14685af192e 0x476208843b0efa))) (q (q (w 0x85e06489a50f7d 0x1df436f819714ed 0xee402a808b070a 0x47410b836f0782) (w 0x3bc2af84470ade 0x1314427811d893e 0x2a3c18a83d10fbe 0x18bc42c88551086)) (q (w 0x215c63b88db18da 0x12e026879d0096 0x31e2026c9490fbd 0x201a025c8570096) (w 0x1b4c5e042179782 0x267c3be421b87f2 0x27645ec874a8497 0x1d543548301837a)))) (q (q (q (w 0x21344248857011a 0x11fc240848311ba 0x250a025c45d0096 0x232200ec45b003a) (w 0x2c8a37bc2f90bfa 0x2f3c2c886bf03f6 0x1b7a0fdc3150c0a 0x1acc37f82c70082)) (q (w 0x1bdc0fd87730eda 0x30c0668c571936 0xc5444584d9088e 0x7ee2f7848501de) (w 0x48436f88b50719 0x1bbc359866711de 0x111c0fd845b0df2 0x3bc18a888b09b2))) (q (q (w 0x9842c841fb890a 0x1ac43b882c70c0a 0x7ec1bd84590d9a 0x195c33b86cf0e6e) (w 0x12fc14083c30d26 0x135426c84470bde 0x121407783151116 0x19e40f58c9c83f7)) (q (w 0x334242887b09b6 0xfc625483f084c3 0xfc45a282f904c1 0x9862b78485088e) (w 0xfc61c388251841 0x234232bca690245 0xe244864677867e 0x1b7a366c5d91866)))))) (q (q (q (q (q (w 0xf0c1c387fb921a 0x209622386cd18ae 0x1afc38f86f70689 0xf0c33c83f11712) (w 0x46402c8c570c82 0x12cc25f8447104a 0x46622c80cd0186 0x131427983d110b1)) (q (w 0x1df43ef843b0a22 0x1bde0bc81970306 0x1f7c42a8a8f04c1 0x144c28781ab0872) (w 0x13043df84bf0bb2 0x213408c8849093e 0x4743ef4261898a 0x18ac42c8855155a))) (q (q (w 0x111c26282610c42 0x464424884d01de 0x117446e82d51086 0x2e402589610f3a) (w 0xe45bb411d840a 0xd2409182c715c6 0x1c1435f865d0d66 0x1bdc08e8bc91712)) (q (w 0x33408c8849093e 0x117446e80b90186 0x25843ce80ef0bb2 0x12c16a8843040a) (w 0x18462e4119909a 0x2aa40908c3307e2 0x1acc33388ef1712 0xdd44c286f90dde)))) (q (q (q (w 0x213c07785d9088e 0xd2413e81fa823b 0x23bc36288bf12f2 0xbbc17c837b11e6) (w 0x320c32e866507ea 0x47c1368bb7160a 0x474424849f0dee 0x111c25f84b30232)) (q (w 0x176422e88dd0172 0x8144b0879d01de 0x213402582d51086 0x2c240914119909e) (w 0x46608c8856823b 0xc4c42c8bc30fbd 0x46418481fb862a 0x213402582d51086))) (q (q (w 0x46636c83b08097 0x3222025cc6f0095 0x12944a642618946 0xd741358c7c87e3) (w 0x2eb237bc1c30de2 0x133c02648258aaa 0x30cc62f404d898a 0x1ac426c894f13fa)) (q (w 0xc54165888b0d56 0x7a44c0487b8562 0xa041e1863d1662 0x2842440c4b3097e) (w 0x13641c38b2f13b6 0xb0c2938b38917f 0x1c1437e8a4511fa 0xec50248c985ee))))) (q (q (q (q (w 0x4845e4846b09b2 0x2346223865f0dfa 0x21ee241844710f5 0x13641c389dd165d) (w 0x111c07980fb1102 0xca2486c3750906 0x7a43bc83298632 0x1be452282c30d72)) (q (w 0x116c4c586c10ed6 0x252622b82be9287 0x117c597496f92f6 0x25bc355876b0596) (w 0x1c1a22fc2b1062a 0x116c1f78389018a 0x23bc379874108d6 0x7a43ac875f0ec2))) (q (q (w 0x12fc1ba869f13fe 0x1c1a34fc4470ade 0x1cf423583ef0712 0x34c38f872111de) (w 0x171c3a98529018a 0x111c1ba84bf0d3e 0xfbc036469f8ade 0x19944c6846b11c6)) (q (w 0x1a8c35288ef0e82 0x318a383c2bf0d3a 0x11ac02080c501a6 0x23bc3a082cd057e) (w 0x1d643b086b3148a 0x15bc22389ff0eca 0xfbc18e47538562 0x313c23588e30622)))) (q (q (q (w 0x2914477873d0596 0x1ca438f87210d66 0x15bc2238529097e 0x1d4c2f885c70562) (w 0x138238fc2f70d3e 0x11ac471896f87de 0x1a7435188ef0e82 0xde422c8887057e)) (q (w 0x1a7c3a985f10e3e 0xac42b782f7088e 0xe1c5128a508e3f 0x14a44408727082a) (w 0x26962b7844706ea 0x11ac471818312dd 0x199c4778741023e 0x111c3b287590ec2))) (q (q (w 0x2ce42e5870692df 0xbdc102844712de 0x12c25984bf019e 0xf0c2c685a88e0f) (w 0x79c3bc87d104fa 0x102c522874103d2 0x163607687650ec2 0x1c6a3e8c4551525)) (q (w 0x128c6348b4f01fe 0x1c6c03a8b4c93bb 0x1f4c4e989dd01aa 0x2a3c26087f1132a) (w 0x2776251850311aa 0x4b406e869f0ea5 0x128c281804b132a 0x1a7c45149f38172))))))) (q (q (q (q (q (q (w 0x6f4634863b01ba 0x2e44f98aa10fae 0x27fc3ac89150982 0x162a4f9c04b05ee) (w 0xe2c232458b84fa 0x162c3bc8ad712f2 0xafa159c2bf0566 0x27cc05f838b8562)) (q (w 0x27744ff8765148a 0x257a3bcc04b05ee 0x37407980fb134a 0x13043eb81bd0e3e) (w 0x1de42e385ef11aa 0x1de6281804b0172 0x3b44afc0590241 0xdd42b589430cbe))) (q (q (w 0x262c4684943888e 0x4824eec4b3097e 0x1a941de866500aa 0x149c23582c3070a) (w 0x111c4ee836f1192 0x3bc17b85ef1286 0x250c44f849f0abe 0x222431088d50bde)) (q (w 0x149e315804b05ee 0x102c3b281db1931 0x227c2af85270bfe 0x23543d885ef1286) (w 0x188419d8c391112 0x149e02582f70c56 0xbdc05c890d0d3d 0x232605c87529113)))) (q (q (q (w 0xac44e180fb16ed 0x162c444c8891192 0x33c06280d30f6a 0x1d94359856f040a) (w 0x27fc05c87610e82 0x25ba464c04b05ee 0xdec15987b50b1a 0x12fc22d86b90966)) (q (w 0x1bcc3a080b91192 0x1d7c3b08a4511de 0x111c4ff87650eb2 0x1636025856f05ee) (w 0x1ed4379c0ef0e0d 0x15bc2c685ef1122 0x188428187790a4e 0x2f4a293c5d90c56))) (q (q (w 0xc542c6c8ed1296 0x2222383c8d50f62 0x2e410280c501a6 0x162c3b286b30baa) (w 0x17bc4ff87610e82 0x1de62b7804b05ee 0x1ae425981e90565 0x1d043bc84bf0816)) (q (w 0x1d643b08a4511de 0x17542f789ff0eca 0x2e402582f7088e 0x3bc38f42b38ade) (w 0x1c1c15987b50bb2 0xbdc29382d90172 0x18ac31085030096 0x2b664a80ac8817))))) (q (q (q (q (w 0x73e0d881cf1815 0xf412c837b16ed 0xb2c4f6845b0686 0x23cc4c686c11386) (w 0xafc34e86a512f6 0x30d43f981cf017e 0x81422382b1062a 0x128c46b85d5111a)) (q (w 0x35464745278096 0x6f4251813118d2 0x22260818c088ef3 0x1de418a8c350fe6) (w 0x149c3b481bd13a6 0x235c2ea804b0946 0x1d0433b88ec8a4f 0x1aac357818d12f6))) (q (q (w 0x3bc5e988f91116 0x149c33bc7b3062a 0x234c44685030096 0x102c46b85d50c56) (w 0xb6433b45278c42 0x235c46985d50a4e 0x140c025840b111a 0x3242205c62b0c42)) (q (w 0x31a462984a313a6 0x1fb40d580bf187a 0xd0c2d18b388a4f 0x245436087650c0a) (w 0xafc34e897b148a 0x13043e685270cef 0x23041588315151e 0x175402582f70c56)))) (q (q (q (w 0x149e31088c50bde 0xc540778c8517a5 0x149c16c8c3d0f56 0x230c43e88c50baa) (w 0x102e310804b0816 0xe3c29d8b6d044d 0x18ec0de87d68a4f 0x117a448c0bf01a2)) (q (w 0x292a22fc5d505ee 0x2914392876508aa 0xac444882bf0d46 0x23543da88a30ade) (w 0x18ac31082f708be 0xafa448c483090a 0x313405f80dd1356 0x18ea0e7c2b1039e))) (q (q (w 0x236405f87d5037a 0x73c3f989f1110e 0x14438b41cf8562 0x274c5ec8b1d1193) (w 0x73c3b48779037a 0x17542af808d062a 0x224446b8a290f66 0x121423f862108ba)) (q (w 0x230c22f88c4839f 0x1ed20e7c621039e 0x73c16c87b308be 0x12c310840b090a) (w 0x102e10686e0839f 0x1aac1b884d909aa 0x111c165887b1116 0x1de618a85ef0562)))))) (q (q (q (q (q (w 0x11ac471838709c1 0x12fc259869d11de 0x1aa270c447057e 0x21cc1fd865516c6) (w 0x2eec5e886391422 0x1d044c6845b06ee 0x912035c8ef0db2 0x2f42122c6c7148a)) (q (w 0x91437c8c5f0966 0x1de407d80f3117e 0xac417b8447062a 0x28441428be08cab) (w 0x291447787451746 0xea436e86d3144a 0x11641e18415070e 0x12c15882051662))) (q (q (w 0x1a8c03586a48ef3 0x12cc3bc82bf0d3a 0xbdc1028447097e 0x832035c04b0562) (w 0x136426a86e1097e 0xc54165888b0d56 0x83615884470bde 0x23bc332898d003d)) (q (w 0x23b400fc69d0d4a 0x2cc41b486e48ef3 0xac418a80fb048a 0x2e417b8447018a) (w 0x19aa439c5ef0baa 0x25ec3b287730d82 0x3ec07982bf048a 0x175417b82b1062a)))) (q (q (q (w 0x3bc3bc42458bde 0x1de64e987168cd7 0x21ee08180ff0e31 0x238c16683f50da1) (w 0x1faa368c44708d6 0x111c25c88bb155a 0x1aac3d082289123 0x20452382cb04ea)) (q (w 0x1d0c2ec82b1062a 0x40c07f84b91176 0xbdc2ad861f1122 0x1e8606e82d90096) (w 0x22c445b85d90e3d 0x18cc30084b91123 0x73c19d80dd0f42 0x17fa3d0c0b90096))) (q (q (w 0x23f437082bd0a42 0x243444b452192f6 0x9d40f98227011a 0x1aac1a189c30596) (w 0x17bc18a85210d82 0x22c445d85d90562 0x22fe05c82f7088e 0x12c319855b0972)) (q (w 0x236616c81cf0676 0x10541c386d514a1 0xdd42e388810a42 0x176417b8447134a) (w 0x24b451148818562 0x13044ca8881112e 0x224407980fb01f2 0x2e402588b1116e))))) (q (q (q (q (w 0x187c25c8891822a 0xb643d088d90c02 0x69c08f47a1839e 0x1d944ff88b691b3) (w 0xafc45d8a450c3e 0x17162e285bf0baa 0xc54036c3f500d9 0x26345e98bc90dbe)) (q (w 0x1a9447988ef0cca 0x171407788ed0d3a 0x30c443c88b10f52 0xbdc0e78205088e) (w 0x171625c87a10096 0x278a3d0cc7b1141 0x1e3c02a8387033a 0x6b409488071726))) (q (q (w 0x223402580bf1662 0x30044d141ad8736 0x7a43b888ef0c86 0x116c4c0898d0dde) (w 0x223422384b7035a 0x3cc06e8315099a 0x1f540d28b2d01f6 0x1e841ba804b0976)) (q (w 0x3744f887d5034a 0x22e446b8b2d0976 0x171416c88c3039e 0x1b3401c86b68f43) (w 0x23c447146cd8712 0x18f44038bcd1782 0x12dc06280d31662 0x2f0418581c49297)))) (q (q (q (w 0x79c35986d90596 0x116c4c086f90dea 0x1b3425b84b11296 0x71622382b106ea) (w 0x1b3606e804b111a 0x1e3c1c284291509 0x5e40dc8b1d099e 0x193431d8aa50fe6)) (q (w 0x12942af80dd08ba 0x35c464494b811a 0x157c4a580b71002 0x252e450808d094a) (w 0x12ec3ea88c30d9a 0x34c64981ac92df 0x6b625b888d0096 0x7a436c8643042d))) (q (q (w 0x6b422d89810dea 0x27c407980fb034a 0x12ec3ea888d038a 0x6b61ba84470096) (w 0x10a43f989f11511 0x1e3c0bc81a5070a 0x4bc5d381311002 0x22842af84a5011a)) (q (w 0x12ec3ea896f035a 0x73c45c87a114a6 0x176416c85c51186 0x25ec35c8978825f) (w 0xfd40e2c30b0622 0x2edc47c865f07ba 0x3bc5248c8304da 0x33c25888c3111a)))))))) (q (q (q (q (q (q (q (w 0x4bc3d9819b0096 0x17640e785c51172 0x85e0d283d4825f 0x274a035c0f300d5) (w 0x160a2e2c7cb132a 0x1fac0bc8313135e 0x23416c864d0266 0x1444ca81308d73)) (q (w 0x2fc4008c45110e 0xac426087cb0d72 0xb6417b855f011a 0x120c3d488b9112e) (w 0x4bc23f84850902 0x1f02097c04b039e 0x73e260870d01aa 0x5ae612816b02a1))) (q (q (w 0x274c35cc4c10f81 0x6c408180ff0e1a 0x18844378a8f0fc2 0x5aa3d0c62f0946) (w 0x374025869f05d6 0x13042ee85c492df 0x1fac08180ff0e86 0x218c31188bb151e)) (q (w 0x4bc10289230f42 0x171626085c48f43 0x20403a81cf0259 0x2a3c3f0893d0362) (w 0x18bc251862110de 0x1d462241cf840a 0x1f2c2ee8929171a 0x22ec54787eb0982)))) (q (q (q (w 0x1e840e788630c46 0x1d609782051246 0x36605b80d9021d 0x274193858912f1) (w 0x1dc427e8a750c06 0x27f425f84b311fa 0x17bc26e8bc90dfa 0x23b43a9801e813b)) (q (w 0x2c3c5e941cf819e 0x12fc25986b307f2 0xc9e17e86f90dde 0x216c223869f0e62) (w 0x17761cd85d5019e 0x21ac310886f10ca 0x3743cf87538c56 0x1e86317812f0096))) (q (q (w 0x12fc491c4b312f1 0x14445c3810e9253 0x5440b680bb027e 0x130417587c11892) (w 0x217c24f80d9039e 0x17bc04e87e10f42 0x21ac3cf886f0baa 0x18bc310862b10b6)) (q (w 0x1d4097804b08ba 0xc9c22d416d81ba 0x33c22383750d3e 0x3644b788b0864f) (w 0x117426087cb0f6e 0x2743f582d51022 0x37443c87a90baa 0x1edc0b547a18096))))) (q (q (q (q (w 0x73c26082eb0f96 0x2743f587a101b2 0x22ec45b85d50bde 0x1ea416a86230c5a) (w 0x5b443c881110c6 0x4bc025845d01ba 0x3a404e40d980ea 0x290c291845a813b)) (q (w 0x23444bd894f0dc2 0x33c22384bf0966 0x5ae2f780ef0562 0x19d40f680250039) (w 0x18bc3a9401d8c7e 0x96077804b025e 0x216c012816b10c9 0x4bc310886f0baa))) (q (q (w 0x18bc3cf804b0c5e 0xc9c4584025825e 0x1ea407785d510f2 0x5c420780a082db) (w 0xa8403c813d02ea 0xd5c11282990522 0x290c18481f303b6 0x7c1758bd3059a)) (q (w 0x5ac0e7855f190a 0xac4077816d112e 0x2743e587eb0f6e 0x22dc2ea85ef0982) (w 0xb54311862d1176 0x20444318c310f52 0x1d406c802510f2 0x4bc492812f0096)))) (q (q (q (w 0x1d625c886c804b 0x9204ec025025e 0xec40b40a18972 0x29e410d89690752) (w 0x1b6437e894f088e 0x366211839b0e02 0x1f544a588d30096 0x2e406e88e30976)) (q (w 0x1ecc04e862d11a6 0x4bc0508935099a 0x1740cf413d804a 0x1b6438889690a0e) (w 0x190c22d86f5129e 0x201c5dd86731662 0x111c25d84b70962 0x3e41c384230172))) (q (q (w 0x238c2328c3301e6 0x133405c844701b2 0x5b60dd8a9080bb 0x4f402e88a118f6) (w 0x28449a88d30f66 0xb54012812f0096 0x2cca050c09d0c5a 0x1e3c166855f0542)) (q (w 0x3640cc86b31142 0x3bc5e48bb70e0a 0x24d446984cd0562 0x28406784b9111a) (w 0x12c04e82d50c5a 0x24d204ec025025e 0x9404e85d50972 0x35c35c4025825e)))))) (q (q (q (q (q (w 0x40c07f863b0e1a 0xe14400409d8362 0x312c050c46f0c76 0x13743b684c10dfe) (w 0x37404e87e11376 0x1754046855f088e 0x4c42608c4a813b 0x1884046886f013a)) (q (w 0x255c431879f10be 0x1d0a04ec925040a 0x1fac08180ff0b8a 0x1bfc60880a081b3) (w 0x26ec26e876d0982 0x157c22380dd01b2 0x3042050c5d5011a 0x23405081310982))) (q (q (w 0x188c3d488971176 0x255c492809d0c5e 0x11fc24284810906 0x96102812f004a) (w 0x83416585210d55 0x17bc2ea82f7088e 0x195204ec3150562 0x1e7c04e85d5121a)) (q (w 0x28605c804b040a 0x25ca06cc2d904c1 0x140c05087a5125a 0xbdc4a186548143) (w 0x17bc2ea80b9040a 0x30645e4412f819e 0x23bc17882fd17a6 0x1be437787c30d66)))) (q (q (q (w 0x17542238731141e 0xe6c07782b1019e 0x2e409784bf0096 0x9406c80a10096) (w 0x4f6077809c825f 0x4f20b8c49f12e5 0x5c442f419f8172 0x12c050812f033e)) (q (w 0x1c2a050c0d9004a 0x1b7c5e483f50952 0x1a7400f837911de 0xac407788ed0f86) (w 0x21bc06782f70bb2 0x56405c80a10f6a 0x364281804b088e 0x1e5407c809c8143))) (q (q (w 0x2f22097c0b90f3e 0x244426e86b113fa 0x67c3f080ef064a 0x221a097c5d5025e) (w 0x1fd4067817185ee 0x28409787b510de 0x7a050c0d90096 0x67e47687c306ea)) (q (w 0x2f220e7c49f16cd 0x19944c686df00da 0x1b634e86a511de 0x17640678447033d) (w 0x2820cfc0ef0562 0x13043c940a1976a 0x7b40d5812e83db 0x28406c804b0f6a))))) (q (q (q (q (w 0x130409e87d6841b 0x6ac025820d0172 0x2840d586b90142 0x21bc0b887f48143) (w 0x83406780a1025e 0x2865da80d90096 0x29e402a83850775 0x48436f843f06de)) (q (w 0x19944fe878f08b6 0x1aac3588197129e 0x3bc18a8bd311f2 0x156c22388d70baa) (w 0x12c06c87b3019e 0x65c409878e825f 0xdc41c38be482e3 0x320c1368bb70622))) (q (q (w 0xbcc176817111f2 0x22340e788a1033e 0x5c607785d9019e 0x1f5432f897b1715) (w 0x5c40bc81ab023e 0x33c27982b101de 0x160a0b8c0d90f66 0x1974479820d8562)) (q (w 0x1fcc0748183023e 0x1ecc067812f02e2 0x12c06c80a110da 0x128c3f140a1804a) (w 0x4ba0b8c79f025f 0x986012812f85b2 0x1ed404e82b310e5 0x2e402582050f62)))) (q (q (q (w 0x2741598244864f 0x9843d887b5064e 0x27605c804b040a 0x24b4122c4f31231) (w 0x3ec07c88810f2a 0x180405c85030e3e 0x1eac26087930bb2 0x12c3d88025018a)) (q (w 0x1384619806a864f 0x23bc289892d06ea 0x1e5434e84f30356 0xc9c44387c3057e) (w 0x176415884c10f26 0x27430082610f62 0x94025844705ee 0x5c2035c0b90a06))) (q (q (w 0x94102806b12ae 0x4bc3d9406b8142 0x1c4a035c02500d6 0x1fc404ec8f30432) (w 0x1c1c47688870d3a 0x1bca097c0cf022a 0x9409782b30ade 0x12c17b80b90a06)) (q (w 0x5c6067866a825f 0x12c17b80b9025e 0x17740b5412f8bb2 0x1b7a130c0ef0bb2) (w 0xace47782cd1516 0x1be437785550d66 0x33c223839b0e62 0xc9e07782b10bb2))))))) (q (q (q (q (q (q (w 0x3bc2ec844700d9 0xd5e2198ac680db 0xdc6289851909ca 0x29246418abd0cbd) (w 0x202c2fd837102f2 0x127c03688ed1486 0x984437832710be 0x33c0128205088e)) (q (w 0xac42ec886b0172 0x12c050806b025e 0xb3412f801c8143 0xbc417e8a4317a6) (w 0x2840b8801f190a 0x2e42ec82b101de 0x1ac0678205088e 0xcf45ea401d8096))) (q (q (w 0x67c22d8c830df2 0x7e067844706ea 0x65c2628c370f1d 0xc5447c888b02f2) (w 0x1fca050c0ef0bb2 0x23b4443869d013a 0xc4c47c409d819e 0x9143b4412f8306)) (q (w 0x127c05088d7013a 0x1764077812f0fe6 0x1c241ee84c2813b 0xcf41fe8c83176e) (w 0xbb46428bd30622 0x67c00f82f505e6 0x1764077809d1142 0x33c00e888d10da)))) (q (q (q (w 0x94025850300d6 0x7e25c8862803b 0x2242035c2d907e1 0x2ed445b869f01ba) (w 0xb642ec88bf0c02 0xbdc05c87a9112e 0x27625c85550096 0x1ac050c4b90f51)) (q (w 0x22c204ec025013a 0x27604e81718972 0x9863d5806b1131 0x33c09e806d11d9) (w 0x12c10282f7013a 0x7400f80b9003a 0x22e436681ac803f 0x228416c886d003a))) (q (q (w 0x176401287b300d6 0x2ed446b409d803e 0x7c04e88c2827b 0xfd426381c4813b) (w 0x2edc47c865f06f2 0x3bc5248c8304da 0x12c067888d0bb2 0x22e4436809d0336)) (q (w 0x7c461801d003e 0x7e6338a2a803b 0x1bdc1af409d9766 0xc0c17441ad8386) (w 0x28ac14c896d0656 0x1e640f68a970f2a 0xa660e18c28838b 0x1e640e287b503da))))) (q (q (q (q (w 0x71616a8555175a 0x32343f5893b0139 0x27640882d5152e 0x264c193c6f11845) (w 0x22ec64583e70676 0x71440887a9013a 0x24b43f1409d85aa 0x7401282d5013a)) (q (w 0x6ec378835e813b 0xcae2b68b42838b 0x272193c1bb064d 0xa441ae409d8972) (w 0xb32193c3270662 0x3bc1c2837197ee 0x1acc08a8c3f0562 0xeee37788ef0df2))) (q (q (w 0xfc60eb81d90445 0xd621ddc4c10775 0x7c210cc3030432 0x9ac26981f18056) (w 0x25b40bb835d0462 0x17541dd81c30432 0x1be435982d5088e 0x56c17e82de8433)) (q (w 0x23b45e482cd04be 0xac40778bd31492 0x291433386b30bb2 0x116c37788ef0df2) (w 0x56e02580cf088e 0x86400781d918d5 0x15542f684a702b6 0x11741cd837508b6)))) (q (q (q (w 0xb5419d8025088e 0x2740678115003a 0x13043e342198096 0xeee438816a8607) (w 0x228c207c2990605 0x225c40485d90776 0x27400e82d50096 0x21e40b543bb8432)) (q (w 0x1974524416b8bb2 0x17ec611874902f2 0x23b452182eb0a46 0x5ac03688bb02b6) (w 0x204443c85d90562 0x111c10c83bb18da 0xb5419d8025040a 0x12c04e80cf003a))) (q (q (w 0x2eb43d5406d8972 0x1edc1ac415b9162 0xbac17f8309064a 0x3bc642819f0596) (w 0x33c16a887d0562 0x1b400e80250baa 0x226204ec04b013a 0x9404e88b118da)) (q (w 0x276036801d05aa 0xa640b5c4c10f99 0xb544588815118a 0xc240bc8358833f) (w 0x2740cf421985d6 0x1f8a036c06d003a 0x12e4036409d85aa 0x16640e28a9080db)))))) (q (q (q (q (q (w 0xb542ad82a316b2 0x67e41288b91046 0x234a02ec5d500b9 0x209445c805d033e) (w 0x12c3d9806b1142 0x1b400e833b004a 0x292410c88ec80bb 0x1acc3338a4517a6)) (q (w 0x31b45b082d50df2 0x7416a8025088e 0x12c02e80cf00da 0x1e3c4cf87f2833f) (w 0x12ec0cc81850faa 0x33c41180ef103a 0x67c45c84cd0433 0x9402585d500ba))) (q (q (w 0x176036801d05aa 0x2a440cfc1bb064d 0x209445c82d51046 0x97c12482de864f) (w 0x23b4521818f059a 0x176415880ef17a6 0x1be43598667148a 0xa6453c87d508b6)) (q (w 0x208c19d844718da 0xb5419387b3019e 0x9400e805d11ae 0x1fca16fc04b00da) (w 0x13142678b510666 0x22e42ec82190777 0x235c19387b305be 0x7416a806d00ba)))) (q (q (q (w 0x1f8a00ec0250096 0x17600e847f004a 0x1d945da87d10f61 0xafc3518a450e4a) (w 0x1ed415882f708ae 0x255c130848508be 0x120c242820505b2 0x74012804b00ba)) (q (w 0x28a403587b280bb 0x9400e848500ba 0x193c1a1401d88ba 0x17640d88e2804b) (w 0x2802036c19d0695 0x2cc440342198562 0xb7e1858c1684c3 0x2922193c2eb02ad))) (q (q (w 0xac40c68b8b034e 0xff417988ec831b 0x201c185831112f6 0x117e26588f90cbe) (w 0x169a117c249045d 0x128c28b42498e76 0x134e06887d68987 0x28ac270cc5506b1)) (q (w 0x13841af45218352 0x78447f44e1836e 0x160e50f84688a47 0x17160fc83890d6d) (w 0x14e40f983850d6d 0x19c54a45dd8a76 0x18fe2128a9a8bf7 0x30d2327c54f10a9))))) (q (q (q (q (w 0x2c7a32ac5d5064a 0x267c3e644098812 0x19ae40a878b0fda 0x19ce26e832500b9) (w 0x212233ac1a70241 0x1a7e426885511b6 0xba61ad82e90539 0x160a339c0f90ce5)) (q (w 0x19ca35cc0fb03f2 0x2344cb46cd8562 0x1baa37bc8090de7 0x1c1e00a800b0022) (w 0xb0a384c14b10a1 0x1bf4522898b0a4a 0x259453742c38e0a 0x1c7e48a89628e17))) (q (q (w 0x3b426c8c570a35 0x146e0d5851881db 0x27d2398c641185d 0xc440fa84f91532) (w 0x1a0c37e80368e93 0x1dc5468718806f 0x1d4e0d2812b0106 0x26604c82330671)) (q (w 0x1f7a119c5230579 0xce618483130e26 0x4da3d0c4a313f1 0x16244d441378956) (w 0x30ba3e1c41507f2 0x289c4b447d184fa 0x206e0ee82bc9027 0x285240ec0d714cd)))) (q (q (q (w 0x25ec5a5470b8e16 0xd0c35f86c1122a 0xc5410e82be90b7 0x3ec2e248738562) (w 0x21e62498ac48b8b 0x217243ec5d51595 0x18a4509485d8a8a 0xae62ec82b88c53)) (q (w 0x862440c5d913d9 0xb6463d42198bae 0x73e31581ce9123 0xdf2224c3670891) (w 0x1764619436386c6 0x516006814486fb 0x17ea0cfc2d3033d 0x62c3a745fb8a96))) (q (q (w 0x22fe2428bb68e9f 0x15aa468c3651409 0xd94601456b891e 0x6be0d78bb291ff) (w 0xd42486c48f18e9 0x39c09743518ac2 0x19ce2ec8672825f 0x22d2366c5d50d99)) (q (w 0x120459648b58bb2 0x160e2ec85829277 0x172180c4a10601 0x176435c405d8bb2) (w 0x250e1b28c008d73 0x7324a5c5d51115 0x2e436841cd8bb2 0x6be16981ae8da3))))))))) (q (q (q (q (q (q (q (q (w 0x250a169c5d51275 0x1764368493b95de 0x1a6603486988da3 0x1a3a4a1c37508b5) (w 0x12942f6468f8952 0x25b60d88b3c92d3 0x724b7c94f1285 0x19409249818a8a)) (q (w 0xb641d54993832e 0x22440818c448757 0x172326c1a50c9a 0x176158831301f2) (w 0x2a4cac9070691 0x5d24cbc433085a 0x1c2c1a24175827e 0xb4e07782d28e17))) (q (q (w 0x195e03181970cad 0x1d2427c80fd185d 0x1204241889681fb 0x204e4098214934b) (w 0x2aaa269c4d310b1 0x5460949a981d2 0x1812423c4e5108e 0x159c2b1856504e2)) (q (w 0x26ae267805c84e3 0x26be38286b30431 0x3282398c0d30e61 0x139458c49c38206) (w 0x1ec4046889e93bb 0x20a42a4884e93c7 0x38c46c82c093db 0x25ec16840e3856a)))) (q (q (q (w 0xb4613b8978856b 0xd2246cc2ed1601 0x1f4648383450fa2 0x4fc0b48ae50151) (w 0x5a613382408153 0x19421381190cc5 0xa1448341199326 0x93e127824084cf)) (q (w 0x2a604881ab0151 0x99e1a282670695 0x21dc226885d149d 0x8ac617444d88d2) (w 0x1f02133c7d104ce 0xfdc39947d19892 0x175423387ff10ee 0x11a413188e687ef))) (q (q (w 0xfde2ea83f70ffe 0x7360f181dd0399 0x22621e5c3cb0429 0x1cce526889f0a8e) (w 0x220c4f385d5134d 0x1ffe26683150432 0xfde477891507ed 0x73605c82b10399)) (q (w 0xf2e363868b0795 0x27d230ec44f0c39 0x2b32441c32303ea 0xff457f48e781f6) (w 0x87610e823a920f 0x21ba4d3c2b10475 0x210a4f9c7b505ae 0x2a1c1d849f985ae))))) (q (q (q (q (w 0x281615b8b789403 0x1a6248dc5571235 0x1b041a042cf859e 0xa941134a13850e) (w 0x288e13b8348943f 0x222e19280f91115 0x8ca511c3191445 0xac4473861d063e)) (q (w 0x239c31a85228467 0xac430e8233057a 0xa5c120423395de 0xd941b38464852f) (w 0xd1414282de86cb 0x18745f543678696 0x98c2c8452386ca 0xfc46842638c06))) (q (q (w 0x113201fc46508d2 0x8843a6444d870e 0x2400781d703b2 0x3cc54141d78026) (w 0xe1423183708443 0x1a4c617836686e3 0x1646077821886cf 0x2c1a31ac2f51761)) (q (w 0x2dfa512c4dd01f2 0x13bc4ee4a53886a 0x299e1458bf293bb 0x119a532c2a114c9) (w 0x254c11d444d889a 0x254e0ca82f50696 0x29a62fb831f0c0d 0x7a432982ed0579)))) (q (q (q (w 0x313c0fe8b770cf6 0x27d444082cb01f6 0x7f615886b3148a 0x155e1c885570a79) (w 0x261a329c49d08f1 0x15241ba852d0ba2 0x112c22d4a6f83c6 0x29de0e18b7294eb)) (q (w 0x47a541c72115c1 0x14e2542c48d019e 0x7d43d74a878aa6 0x22e431588d28f5f) (w 0x17bc15886769513 0xf45bb46778bae 0x254e1448952951b 0x1a7448a8505165d))) (q (q (w 0x2a662ad8b469527 0x2a862b785470b51 0x32c3d789eb0599 0x80a555c2b10182) (w 0x80e29d853900a6 0x2d4a559c5d71705 0x316255ec5d709ba 0x111c332898d13fa)) (q (w 0x13cc5ae4ac58906 0x7841bb897e9597 0x996135826486ef 0x213a566c5470a61) (w 0x2f72570ca4116ca 0x13a45c74ae580c6 0x13442c4860895df 0x166c1ca853889a3)))))) (q (q (q (q (q (w 0x48c00d811e95ff 0xbe41778ad69603 0x2aa45808642960b 0x1afc36188f30cc2) (w 0x10f414f80ae9613 0x1df40448848961f 0x206e17e881a9647 0x1c62596c36d08e9)) (q (w 0x2cce2c385950c0a 0x78c5218a450db9 0x1cd4373848f1476 0x2cd61ba82d705aa) (w 0x1f943a681b503a1 0x1b0432f82391326 0x746067848f0ad6 0xaf411cc7670c09))) (q (q (w 0x175c158831503c6 0x74439a82d90dce 0x1bac59a870d05ee 0xe442c385ef0e96) (w 0x14ec38b86e9070a 0x18ac2a78a370a7a 0x17bc19a41d1892a 0x10442874335862a)) (q (w 0x13ac3108abf004a 0x12542b783350e32 0x1d9e24a8c88804b 0x235a4c8c55b1321) (w 0x27b42db4b0d961a 0x16de52088491052 0x2cd653785cd1285 0xe4459ec1d90a79)))) (q (q (q (w 0x2a4c1f64b43901a 0xac40f182f70476 0x156c1f84a93862a 0x25a62ac8968968b) (w 0xcda1f8c2a307e1 0x8dc30f86171226 0x20b211ec49d047a 0x155c3fc491385b2)) (q (w 0x207c3a58b4796e2 0x76411e86e91046 0x3c00480130e1a 0x1fe42aa8b42847b) (w 0x2a4c3734b4b96e2 0x156446d86f71022 0x4c3748b4b0e36 0xe6c22e800f0012))) (q (q (w 0x209c48988230e96 0x4c3868587047a 0x1c6a11ec00f0012 0x27fc13a87f9168a) (w 0x291447e83430476 0x18143b9876b0d8e 0x175c18a82b105ee 0x17bc11e86e90e96)) (q (w 0x3c00480130e1a 0x8f641388231226 0x207a30fc61f12d1 0x1ba43a5861f168e) (w 0x76411e88231226 0x3c00480130e1a 0x2044363806c847b 0xa345b180250e8e))))) (q (q (q (q (w 0xbdc00780090026 0x245c09840258a8a 0xd0c1a5831302f2 0x9d42d487470d8e) (w 0x943a681d7010e 0x127422e85450ade 0xbdc009800f0012 0x2dc440a4025902a)) (q (w 0x2401286e700db 0x964118013001e 0x240128bb50e35 0x1fe2012c013001e) (w 0x2ed440f806d0556 0x208c3a580250b0e 0x8f4375870d03b2 0x96009800f0012))) (q (q (w 0x208c036c06d103d 0x1b9c3868bb503af 0x3c012874b05b2 0x2dda012c0130012) (w 0x8601e80b30042 0x27bc15f820704b2 0x1acc52283430432 0x241459987730d8e)) (q (w 0x4c2eb83150562 0x17bc402800f0012 0x167c0e8881105ee 0x24009853d0a76) (w 0x209c11b81d9001e 0x24009870d0e96 0x1b9a012c025001e 0x4c2a7855500da)))) (q (q (q (w 0x943fe800f0012 0x3c00480130e1a 0x2a4c41140259046 0x236c37b88110dce) (w 0x156400780090026 0x8e44f7406d9012 0x78c41182f70bde 0xe6c03682d90dce)) (q (w 0xc542c385970146 0x209c29e853b0baa 0x1c340ec8bb50a9e 0x3c3a58025101a) (w 0x1b640a80130012 0x1bca0e8c2f70685 0x3c63582d90aaa 0x75c373423983b2))) (q (q (w 0x943a5806d0472 0x24009870d0f32 0x3c5de4025801e 0x34c001406d83b2) (w 0x2f5a001c2b1018a 0x18b44b441d7818a 0x12e4411423985ae 0xaae0678b34847b)) (q (w 0x14f429d899d0bd9 0x1e6401282d70aa6 0x1e64252823703b2 0x18bc16a8c6c8c3f) (w 0x1bde22086de8de7 0x2c7c1c284850bd1 0x168430f800f1686 0x1bcc373874b03c6))))))) (q (q (q (q (q (q (w 0x3c004823d1022 0xaaa2f4c5530026 0x1ebc60642ab891e 0xbc406980c506be) (w 0x27bc160881b05d6 0x13043dd81c30562 0x1d5c394868b148a 0x20141ba874b03c6)) (q (w 0x1bac2a2862f1032 0x2044411856f0bd2 0x2400986e9047a 0x1174635461f801e) (w 0x1f8a402c00f03b2 0x18bc402871d092a 0x242f4823d1022 0x187c3fc8013001e))) (q (q (w 0x3c00480130dd2 0xaac4be8a428c3f 0xb5437382ab83c6 0x187c3a582d70e6a) (w 0x2437485e90dd6 0x144a2f4c00f0026 0x186423b810d02ca 0x14f42cf862109d6)) (q (w 0x8dc0ec85a10a76 0x9408a800f0026 0x8f440884950bd2 0x208c5b8874a82cb) (w 0x2400985e90e1a 0x155430fc6e7001e 0x2400986e902ca 0x176c59e4165801e)))) (q (q (q (w 0x8dc2d086210b3e 0x1ba22edc23d1022 0x24009861f8c3e 0x9143ed471d801e) (w 0xbdc0c688870f76 0x14f43a5859f019e 0x94386871d0aaa 0x176c0b2880d0bd2)) (q (w 0x76411b823d1022 0x3c00480130b42 0x178403642379046 0x8f44088237093e) (w 0x155430f406d82ca 0x4c0ec806d0a76 0xd2a004c00f0012 0x1baa007c28d032e))) (q (q (w 0x125423a401380d2 0x125c082899880db 0x241b6806c82cb 0x1acc10c874a846f) (w 0x11e406e8b2f0ee6 0x1f940c18b7f092e 0x131427584ed0e32 0xdb41e98717046e)) (q (w 0x8de00483c7079a 0x245c004836d0ca5 0x2ee40cd818b16fe 0xf1c1e683d3046e) (w 0x2dfa11bc45d0012 0x13ac036423d893a 0x1786004836d0bb7 0x2e7a2f4c08b0779))))) (q (q (q (q (w 0x2fc230fc2b105ee 0xf4c1e687170bc2 0x27522f0c009078e 0xdb430587810b0e) (w 0xc541a486bf0012 0x126400981228c17 0x11f459680dd08fe 0x1b0c330860b098a)) (q (w 0x241b682890692 0x178438c8315046e 0xb2c02c8a048027 0x27940918b011552) (w 0x23e43a546538cc2 0x11f459680dd08fe 0x8dc004836d098a 0x178438c83150bae))) (q (q (w 0x161c2aa853888fb 0x1c76004836d0c12 0x124423a84ed1771 0x374086865308fe) (w 0x28245dc4781822a 0x1e0423c847f092a 0x12642af85e88f03 0x1dc438a87810e0e)) (q (w 0x9f43a6871d0eda 0x11f4305828d050a 0x175c18a80130dce 0xdac1e983610d7a) (w 0x241e383cd06da 0x4e2f08719046e 0xf4c1e683c7047a 0xbdc3a5423d8012)))) (q (q (q (w 0x2c1c35f83450e2e 0x8dc1b6847901ba 0x8f400485e10e32 0x8f423a4237898a) (w 0x8de11b800906da 0xc6c48b823d08f1 0x1c640098b7f046e 0xf341b683d30bc2)) (q (w 0x4e22e8009078e 0x8de22e8325122d 0x8dc004836d08f1 0x3343204237893a) (w 0x9bc1cc423d8186 0x1baa142c53d0a72 0x1554373882d0556 0xa1437482370e6a))) (q (q (w 0x241e6860106da 0x2f7a11bc74b0b42 0xac4417436180d2 0x37438b874b11be) (w 0x1b424a84c508f2 0x175c11b800906da 0x2ee425c8716846f 0xf1c1e6823708fb)) (q (w 0x1c622f4c00907a6 0x2c7a2f0c5e90bc2 0x2fc5ca45e98aa6 0x1c9c4c681131286) (w 0x18a45d685430eae 0x2dc434d460b86ea 0xf341e98be70e1a 0x1d32375c009078e)))))) (q (q (q (q (q (w 0x1a0c53385190876 0x127c31780cf056a 0xbfc56380170386 0x151c3e281e316e2) (w 0x1bac39a86e90ade 0x241e983c7079a 0xf1c1e6847d0e2e 0xf4c383800907a6)) (q (w 0x11f600483c7079a 0x13f417e81e71859 0xef404584448dd7 0x127c5f8471d8772) (w 0xf1c1e987170e0e 0x29b23c0c009079a 0x33c17b800f032e 0x1cd43a6870d090a))) (q (q (w 0x154046808b0de6 0x1e042af83bd0e3a 0x168423e86e70e2e 0x1784581836d06d6) (w 0xf1c1e683d30e0e 0x1a6a1b5c74b0012 0x29cc4a1447d8ade 0x1c1e24184470d32)) (q (w 0xb3416581f50639 0x111c140822108d2 0x12cc25f84b90bb2 0xe1c6108a108e3b) (w 0x77c2e7871d0e6b 0x1c94621852903ca 0x1bd435988ef0db2 0xdd424186f90dde)))) (q (q (q (w 0x14c415d8a4a8e3b 0x253c39088fd1286 0x2e545bf453186ea 0x1b9a3c0c0bf019e) (w 0x1af45b886e7803a 0xf342f08b030e2e 0x151400483d3078e 0x26344a147bb86d6)) (q (w 0x1d5c5dc87270f02 0x1b9c1ba85450972 0x1af42a287bb158e 0xdac24184470e96) (w 0x2c0c38b847d01ba 0xf4c1e683c70bc2 0xf1c1e6869b0012 0x140223ec00907a6))) (q (q (w 0x182c16b8a77133e 0x1d345bf862f0946 0x1d441b08bb9002e 0xdd423e84b90982) (w 0x14c432f87bb158e 0x1c5c374856f0a8a 0x178458184470906 0x241e983c7079a)) (q (w 0x1b2a00bc36b0e96 0x5c373447d8612 0x2c0c35e86e90a8a 0xf4c1e383cd0bc2) (w 0xf3a00bc36b0012 0x7244a2436b89c6 0xf4e0c38988879b 0x2c2a280c1831311))))) (q (q (q (q (w 0x172423545e18c4a 0x17dc301460b8b7e 0x201c34a84c90b12 0x12dc32186410c7a) (w 0x1af606086388bef 0x5a365c6210489 0x54373cb190016 0x14642728433170e)) (q (w 0x127c31085130806 0x111c37b88ec8dd3 0x2dc446a4727890a 0xe3c590474d918a) (w 0x130446b47818aa6 0x3040f180e28f77 0x1f6e25c88d681c7 0x852038c0711341))) (q (q (w 0xac416747e38c8e 0x1f9614986f0859f 0xd7a3fcc28903a1 0x103423a480584ea) (w 0xf4091440d8a72 0x191c540481580b2 0xe54350464780d2 0x20661fa88d08d43)) (q (w 0xc1e0a7830702ad 0x2f2413c4e308ed 0x34442d40bd81aa 0x2e92417c7d50ed2) (w 0x1894574485b830e 0x241608084788c4b 0xa141e284050f01 0x2a2c2334913950e)))) (q (q (q (w 0x245e07788ef17d2 0x144c28c84351211 0x24260d881590946 0x251621b843117f5) (w 0x143c093840108f5 0x240a4bec4e90806 0x58c5fd49038792 0x25c09985df0806)) (q (w 0x128c0ab8151004e 0xbac43f80d7037a 0xa2419a88571313 0x1df24ccc857109e) (w 0xf041a3843b0322 0x16e43df8033062a 0x1f7c42481b113b2 0x214402581110a8a))) (q (q (w 0x274c3df41118102 0xc4c1a3817902fa 0x4444258b490fbe 0xc40e381328223) (w 0x9d414682290efa 0x245408841918102 0x17fc3b287590d8e 0x4460c885ef0ade)) (q (w 0x44443f81bd13a5 0x128c4cc882912c2 0x215c5d68843109e 0x1b1c4c483428223) (w 0xa2419c8aa10e8e 0x2cdc2f6858712c2 0x128c08888590c42 0x215c5d68843109e)))))))) (q (q (q (q (q (w 0x216c03384ac8323 0x130c4f6877d0822 0x11cc4248a4103aa 0x2c7c0898385105a) (w 0x20a43ef81270626 0x36431589090d92 0x1c251819110aa 0x6465d68843000a)) (q (w 0x28945978a3f1095 0x71c28c41d5922a 0x216c3be8347887e 0x216418981d50d7e) (w 0x24245da88290fbe 0x210c25180d90c56 0x7560c88857175a 0x4460ea811110a9))) (q (q (w 0x21fc239c0d70255 0x1b1c1a4834302f2 0x28c55080830e8e 0x258458f82890672) (w 0x2a8c2f683ab0b0e 0x2164310880b166e 0x6440ea88550222 0x1442784a310ae)) (q (w 0x20a2051cbad1086 0x6f435441118aaa 0x7562a980a28323 0x109c175891f0b5d) (w 0x9c3be81570516 0x17bc06b856f00f6 0x55c04b84428673 0x146420182eb103a)))) (q (q (q (w 0x27e42f38289066a 0x213c25183390266 0x212442b80a30a86 0x35c0de85a103aa) (w 0x100c481884683ab 0x216431082450a26 0x128c0de80d703aa 0x44442b86a9000e)) (q (w 0x28e051864f0146 0x251424187510ef9 0x1ba428c88491482 0x215c4b0856f0322) (w 0x188442784a30bda 0x120c3fb411190aa 0x1ba44248a4100ce 0x215442788570322))) (q (q (w 0x64642c884b176a 0x7560e389450a31 0x1b4a122c8510095 0xecc2ec80f916ae) (w 0x290420880670906 0x263c37485191092 0x91441484a30a06 0x20a40c886210a86)) (q (w 0x150c0ea877d048a 0x18842518bb50222 0x185a088c84b10b2 0x4443ef41918d2e) (w 0x216427984e509d6 0x21fc5a04111898a 0x24a20eac5ef165e 0xcd42c482ef05f2))))) (q (q (q (q (w 0x1c0c18a82458aee 0x25844fc85470512 0xce62eb856f0bde 0x175c18a82890489) (w 0x25d430342458a8e 0xd641af830904ea 0x12b62c489288887 0x77c48a8a69164e)) (q (w 0xbac4ff8a570eb2 0x146442484110886 0x210c5d6862f0aa6 0x128c2a38703048a) (w 0x6f42eb856f0bde 0x131408883390d52 0x9164228851109e 0x10543be8b2311f5))) (q (q (w 0x169c13a828d0822 0xbbc49485890b52 0x1d044ff892f0b16 0x23843b5876f11fa) (w 0x13b427187df17f6 0x2114025884b09d2 0x15bc2f784c510a2 0x1d541804443837a)) (q (w 0x110c2a28849011a 0x91441488251086 0x214442286a90672 0x91608884c5109e) (w 0x1b22180c28707a5 0x138c425830113f2 0x1464201843517f6 0x1f7c06c88290222)))) (q (q (q (w 0x18ac1a3877d1212 0xc06251824510aa 0x263c597896510b5 0x131428183250602) (w 0x1f7c06c88290222 0x18ac1a3877d1212 0x215c251824510aa 0x144c0de86da8223)) (q (w 0x1d2a122c1110946 0xc0623b81070202 0x10b41428447190d 0xce642c85d50aa6) (w 0x144419c8abd1091 0x1db40ea86ff037a 0x270c3ef89bb09ba 0x215c180884b01ba))) (q (q (w 0x188442c862f1086 0x444122862b10aa 0x756251884f0146 0x215c1808a971095) (w 0x444122862110b2 0x20a219cc4a30146 0x2fc4c2804b0e3a 0xce43ef81b1025a)) (w 0x15bc42888450a8a 0x215442b83011096 0x28c08882450c56 0x4460ea84a3109e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509978373944357292876570440067358726),(4,1335409),(5,119860593524869),(7,11806425149670160539665),(8,119860593524871),(9,7932757550916841644097),(10,119860593524883),(11,80273342496881),(14,92915846938711),(15,633883637758609121719283343517),(16,19948973304261590716178453),(18,12886237208),(20,7969822190145161576581),(21,8560118009301034123397),(22,8560262142083443769477),(27,8437774580403684574902514461474823),(31,465525886210949823445562470695269825085512),(33,128450951049373550557331463),(35,15570378887),(37,761166618121920564),(38,9408708725652643831860),(43,84628054391816724358004743),(46,3468384250457722626079),(53,140750978621593),(54,123709958054086),(56,8560118009301033951367),(57,62871559003799854343397511),(58,12885696576),(62,70124486732194071404748933),(63,62871559003799854209179781),(76,628935202258183533237137154180),(78,140751985451177),(80,123155503882264),(81,123705326870580),(82,13356032097),(83,7969822190145161576469),(84,557121078272726585324201902213),(85,13356032126),(86,70125593644933131707662489),(90,124824616366432827151122451),(92,67),(94,707149814161391763),(100,3247018807528219975705),(108,132506252026009),(113,250090487513650519519315304467),(118,314469716712344311927345963029),(126,3300670921437214533865802409019813642903896068),(136,1013411081496371252),(140,2292169803339871688447531572953105),(142,2109588500407897874208609993408520),(151,4353827953900347711513),(154,111225344864159681416273961),(155,10404391531424638009371),(158,16174268540),(161,986374640124461203),(162,68010157747890537482051728),(163,56829689673801993970436172730790985798),(164,14497161351),(165,15385134061506068627509),(166,1153040265353109657),(173,1044941223133708312),(177,9445746396066468855963),(178,1013428126947205273),(179,8227964015537009361036),(180,860289795288826018),(181,10470006884),(182,869283249037213793),(183,68173278027813),(184,15033409636),(185,557139212270719285252192338054),(186,67103463518288104782012566),(187,633893309312739995191453434013),(191,77380661308242536426627217),(198,391848905266143257),(199,84628054238688839737745430),(200,5192928280497533648345992797618320),(207,77380661164101506740494489),(211,2531609),(214,5192893615759762623600554103029917),(215,77378373745318368619258009),(217,77378373745326614956466321),(223,633883637721724649017456173201),(226,633883637574105654933947916441),(230,51509734987502575367690101888523583492),(231,1085491220154228896),(232,11806479192865823432752),(233,118210990121110),(234,123705327018036),(235,1787965339506745350),(245,10773132750418941878276),(246,85772108537880),(248,70124486732195721007906981),(253,1013414374125592628),(254,589388667770188754399274702583878344097832),(257,130857454387368),(261,84628386437726844896854036),(262,1396163717603172383),(265,2109588490735310590562870363340808),(267,55616823417928518548504709),(268,1396185707835727894),(269,2576145825548291014478687577382980),(270,250083535267882063511752671273),(272,1787976885251268612),(279,307041168638452088749129244700),(281,34897165440705568744629793870654463087707372822569),(282,2190757759251544668352068463411268),(283,68010010110873807918981233),(284,132504641609881),(285,11363649245956354228265),(286,1823994134646661126),(287,70125667467947571359719569),(288,102266259734690),(290,140752589103156),(292,15200626083974951534672),(293,633883637574042596292491116560),(295,851282595832701090),(296,13134568226422339821604),(298,1067448230181314708),(301,11437512777947031134246),(304,32040113239455031158284294),(305,7748786679091591310113872567451711),(306,9445602261634188107936),(307,1000352270494138392211066626080),(310,391851652635893780),(312,4686004478307631349810),(316,14610330271413866733609),(319,89464348029149190027550728),(320,1783494179029631042),(322,1144046262318383302),(327,18610368442077862137924355328336510980),(331,8892168410377017901201),(332,77077322904561673680732317),(334,1085473625552068770),(340,55616823417928518548480145),(341,454903698095939609),(345,68627683403813258743604357472513630230),(346,126034501659974902867107860),(348,170430141087763),(353,103669263303121875639902228),(355,170428463366166),(359,217903743744266894651045388308),(360,17614096554156082120668583234478899241),(361,572010484829003801),(367,1819512527936544812),(368,124826092160020613624643610),(370,1441187618913247257),(371,2695489),(372,5192893603971444587742666142507165),(385,109961632784456),(387,7084324431411843072140),(390,14610298723676822274079),(395,11806208974138462494743),(398,17614218290707897049534109230584676396),(400,983009019246889179402557710361),(403,720662261975318589),(404,945882908765622199109221318703),(405,9445818460804647592017),(410,38388006967745191277461552),(424,279807395833728110513388732462),(425,89464348029142593159110664),(427,68010121075104613750276160),(432,84628054328772927718367254),(433,30225949719762040749342724),(434,12618104422856315822147),(435,435580207154399965940830382033066099327008),(436,27381235811),(437,1013430327178879111),(438,896305396087570564),(440,93700310840860950942769202),(443,217902232586992381312714833925),(446,12617969311018801242119),(447,267426484283635801780595769380),(448,13423386756),(449,13691822212),(453,169328817643540),(454,1468216364308684806),(460,1144046262788145326),(469,1153049063056547993),(477,9408708740496185090135),(481,15053020595190753755202),(483,923326993851793540),(485,8782540869556344792471200375939080),(486,9408852909568317464729),(487,122060287959175),(488,38388006882169653008277529),(490,55616823422432118175875205),(491,10330573015638421438483),(496,8560262140434176327816),(497,8321835045),(499,123155772317792),(500,16108069005),(502,19647332235247982129479712),(503,13577312604388730724423),(504,8892375584756775329955),(507,68623971425742927504507816427961630724),(508,124826276857160326758129737),(510,1842030525603495980),(511,1044953325010231492),(513,1153045214162182304),(515,118761685901462),(516,8818588620007882948742),(517,567611261144647883769662512534965503672370),(518,1044953875235856582),(519,5172571582402266631929415347445832),(524,123314603042287727034376258),(528,26643038307),(544,2810165),(548,3911083585281550499844),(550,32522225018673593348898117115195992547684008509444),(552,118211258949768),(559,25668938393886538198691182185782355800112102580246),(563,12617996333166656798742),(566,232759326963731751916120752136),(568,15200680128819277242409),(569,65287897924442826694787205),(574,140754601893951),(589,8301958157414907936913),(598,2576175538829833547625511677968428),(612,119688342092277903713206338),(616,14093884491595690663998),(617,139648446742549),(624,633893309312758013987673882783),(634,1148538315999994054),(636,89464680070542517336350758),(637,9445701345770503897118),(638,14020088513050473570349),(640,38388006850631808615440409),(653,9445746394416664535197),(656,633883637721715633571864240285),(657,1012738319646873103806698283012),(659,5152326320671495295298169038225544),(662,257522057164172478927826354196),(664,8458074322377402419128994250694709),(665,9445881511752475803863),(666,89464347903039054343880729),(680,1148550409419563174),(683,118210990252198),(692,1387177408666705956),(693,15385039461172331847705),(696,2150098843603384418180325745795078),(699,2576175540341064627155385100779568),(700,14020088513049668362285),(701,13429734148748914294828),(702,13429788193594314162220),(703,93393873393196100668145686),(704,16108069036),(705,28413003779759009400406038),(706,9445818464106941120684),(710,391847256468660249),(712,11437553330685716373529),(713,1648386740299874343),(719,1144046262788087982),(730,15089936610131060293671),(731,99139296662682197425553433),(732,68009493773195773224362132),(738,26599578134325972280090631),(745,15790962431127678763058),(749,140202833797318),(750,71939645952685238594715670),(752,140203907621086),(756,110514207522950),(762,123315119627687931564097602),(763,4259615215970149969358090563269153103508717572),(764,3210026231941520678941),(765,99136086568917154631327761),(772,1720444884026638398),(773,12618126937555850543126),(782,12618104422856315822099),(783,37783285587326621360324630),(786,9408924972660517634224),(787,9408924967160811716770),(788,140202833617055),(792,596755108134178583095383679133),(794,11806208975238309601309),(795,3481897),(796,1769950938648330244),(797,905316444572688532),(798,1787965337157812228),(799,812120101421584147895967621137),(800,1823994134176776196),(801,1842008532686258180),(802,13134568226422340083780),(803,2048741269480584687254327867416598),(804,633902376256405123706014400657),(805,102770058257947039094833172),(806,67707262250732623760662624),(808,1860051520645808150),(809,4694467495181938831202475371472555229334151190),(810,69824894656543),(811,217897094246408126570099294225),(812,14352044320389790793794),(813,11806353092076256960529),(816,3449113),(818,3514649),(819,3547417),(820,3318043),(821,77378373727266028099174416),(822,3547423),(825,572005537026555935),(826,11400484168065083408392),(827,314474553079606475709112295444),(830,3252519),(834,3449129),(835,2576175540341064627155384631164976),(837,3547433),(838,14499618272979467206722),(839,307041169819196842851000926236),(840,1783483730447679532),(841,14942340130748496445506),(842,1819512527466643500),(844,84628054391834317617831956),(845,119860593524836),(847,828723910530367540),(848,123709555400911),(851,1013430327178879174),(852,10470006836),(854,93998336303003415255498774),(857,3547447),(858,111225787599526599590420497),(859,26599578134324323012624406),(860,28413003779759009400430599),(861,1720545490481061935),(862,118779396986059571631013892),(867,3547457),(868,132506252148889),(869,1148541614534418589),(870,572005537026580511),(871,3252551),(872,6937351633872806310037727140265988),(875,3023177),(876,3481929),(877,1278004),(879,12617969311018801217561),(880,15385134061506068627506),(881,72845455238512379174199438),(882,15938536383717355175986),(883,8855419053362740609158),(884,1148549861475950752),(885,114859316620751259287593005),(888,869298643609600157),(889,123708548587689),(891,11400484202153970810905),(893,963862685005815845),(895,3449175),(897,2576168112700828905866535981408297),(899,3726634156191836741652),(900,15385134061506672738386),(901,314465182133603519358027694100),(902,864771401797632064),(905,1153061707440439455),(906,3514721),(907,80273342496892),(908,1143994578694602878),(909,1080944183911415920),(911,1860056473280430145),(912,3416421),(913,3449189),(914,3481957),(915,391851654515171353),(920,2150098845719558045365482402496518),(921,131954817966121),(922,846850122625727639556180222020),(928,3481969),(929,1008886589873487968),(932,35667481097691519061975081),(933,80273342496820),(934,76775644550206610066546729),(935,314466089676631058707153936406),(936,34156139297190099395354641),(937,5152266890178884779361178118946942),(938,110513268007047),(939,107598382910851808959569961),(941,15237573619715274326075),(942,126034354072493372836585513),(947,1085491219684327593),(948,85766269542453),(955,12101519019901194674201),(956,4381456087406237375484702779031676),(960,972891882614522057),(961,10957852425724613115940),(971,8892344073304956797065),(976,1153045213624901785),(977,89467889907615574369050641),(983,262463237744544753136515039236),(987,869283245211238428),(988,77378373754336014710841497),(989,17046683677),(993,314470925970209835031416348720),(994,4612194980714644938793),(1000,8301899612812734611484),(1004,26598766387497142648471569),(1005,17046683745),(1009,2109588490735310581555671108599816),(1010,7121294490099111927953),(1020,96718677764131257546350633),(1021,2109588502523850122466429564559368),(1023,38386973837479376276856854),(1024,8560262138234951344264),(1025,68009493665100585403318407),(1026,9445602263833815285809),(1027,1837526928593633346),(1031,11363649242107861958661),(1033,18777455051247683161416566340153802760),(1034,84628054328765230532993031),(1035,56494339996463878690489379889950924806),(1036,32040039506527430682140678),(1037,11363757328498919055401),(1038,6936696433977102311557),(1040,10470203527),(1043,1013430327178879126),(1046,14430052520),(1047,386275680227027314628054392880),(1053,1711436585125765173),(1065,517249969098023311461261407400700556984364),(1069,11806208975237504294929),(1070,13134590742770001485897),(1076,11806479219254303899693),(1081,4685765761686911189012),(1082,314470019017617729175188652064),(1083,65969876167093161339265914265216925700),(1084,123709756727497),(1085,9371662145907978174590),(1086,1720444884026613847),(1088,170430141284371),(1089,11437553347727341248553),(1090,900806791725064255),(1091,3210026235790146920468),(1092,716156463525953660),(1093,4686004471161208627231),(1095,132505648242841),(1096,905316444572688534),(1097,77380661164109754017374368),(1102,119989097659022580941733892),(1108,36266966164661851563448705667630782888153027125252),(1114,103374594954741092001587207),(1119,423386195876323348),(1124,896299348773601404),(1126,32038674249289998237229062),(1128,32039854985043498058178566),(1132,122105418783588687511167017),(1133,132506252288184),(1134,117657945448500),(1135,14093884498194169839678),(1136,1720444885033271327),(1137,12618104422856315822102),(1138,1148524020670759074),(1139,11437512798288063307783),(1140,9408852906269245710496),(1141,1387141674538803225),(1142,169328817643545),(1143,3383639),(1144,2810185),(1145,3383607),(1146,2547993),(1147,292180447927016240232135835668),(1148,35666558584840849637711894),(1150,3416445),(1151,32039855025574245369946130),(1152,1261055726567235604),(1153,61963351925008394980835461),(1154,972895730300821651),(1155,33854018603818425759678508),(1157,6936696435076882440339),(1158,37783101282021518969348113),(1159,1396180759832076310),(1160,1396163717401845791),(1161,9372026980912867123398),(1162,3383679),(1163,15238055491680592388121),(1164,9445746397715736289437),(1165,7969930299079226892441),(1166,69824827432991),(1168,11363464594523139842073),(1169,309517049233599241756057387052),(1170,141295566454848),(1171,68010047175517984443801735),(1172,37782842924017846845816876),(1173,119307280056392),(1174,119303454654488),(1175,14020088513050473668653),(1176,3121473),(1177,141304357945408),(1178,141295700901952),(1179,9445777919610364362792),(1180,277332120402534598015944507438),(1181,1010274529158647972564272996414),(1182,4381456082570165067537778129305630),(1183,12654903335411560087584),(1184,19647258416744840498020384),(1185,12544240882068874666004),(1186,1013429776952729652),(1187,3121461),(1188,1387157617524514866),(1189,4685896381471549538326),(1190,1153040265353035945),(1191,3416405),(1192,633898145016036472503902929055),(1193,279804977834402324929709416477),(1194,118761685852310),(1195,101709120864280),(1196,123709487833238),(1197,9445818456959444689056),(1198,118761684787223),(1199,84628054328757533280468999),(1201,1720444884831944769),(1203,2629943),(1204,1153054009248383129),(1205,833251703238492188),(1206,77379554463060768935108761),(1207,15385039469420145614868),(1208,67101249760377172994998414),(1209,9445818456959042003104),(1211,15200554017583478210592),(1212,262470492037476332793191841836),(1213,3416373),(1214,77379554463065167384486041),(1215,26599393603823845285068820),(1216,6235508461952616292425),(1217,119307279974472),(1218,1531271706961149972),(1219,257522057164262566864500326420),(1221,15384980911628396961812),(1222,3514709),(1224,8892199939422498881672),(1225,84628054328779523714351121),(1226,1000352270494106844472545738784),(1227,1013429776953188485),(1229,10921224649951651635236),(1231,77378373727300121617735825),(1233,1540300898059345990),(1234,123158724812887),(1235,1387164214594281513),(1236,2576168112699906474075161754853401),(1237,3579064714899979935775),(1238,72845197092194933510815880),(1239,1544804495538954262),(1240,7969822193993922060423),(1241,65289410566464070132859025),(1242,435603969843311442845647236373175870169148),(1243,1400652473018236948),(1244,14362091606),(1245,1720444885033213983),(1246,109959485071449),(1247,13577312602188096593959),(1248,900803494868099096),(1250,127557778612359),(1251,4685765761686709780512),(1252,2398355979149968146454),(1253,77380144799408473029337248),(1254,2793769),(1255,31435797822528365793714184),(1256,9445746396066469306528),(1257,65288783422205409042309253),(1259,1400688211777126460),(1260,65289410679057909577621637),(1261,3137879),(1262,9408920465212465315952),(1263,11806488200064138477599),(1264,3449161),(1265,8855198339041673674776),(1267,3137847),(1268,4686022485557972975654),(1269,1787965337627713540),(1271,169328817643556),(1272,86869740806167),(1273,1144016018633916440),(1274,1396180759832076326),(1275,1396185707835727910),(1277,2695479),(1278,3514711),(1279,14020088513050473963580),(1280,2109588500407897883215809248149512),(1281,89464348029142593159110694),(1283,10201341976),(1285,70125667467947571225632921),(1286,7449665575),(1287,109964048244800),(1288,1540282755513507910),(1289,125730683595907181408682001),(1290,19647332235247982129446932),(1291,8321703957),(1292,101716705206406),(1293,37783433354935644885319712),(1294,881445952805698026144964837385),(1295,72846340749786860317974664),(1296,1144031963700494431),(1297,11806488200064071442464),(1298,1860056470931382303),(1299,2695465),(1300,117661166960729),(1301,77378373727307818400473245),(1302,140753663361208),(1303,11806208974138261053457),(1304,10469187605),(1305,93096659623798584367194132),(1306,139651399532613),(1307,132506252411064),(1308,9445602263833211363488),(1309,812119194395110487953636663321),(1310,1080973870121197640),(1312,13422338100),(1313,169328347742233),(1314,3547445),(1315,4685765761686911189014),(1316,1261055727976579097),(1317,940942028867007175288410374204),(1318,131948442361897),(1319,14610298737421724516418),(1320,99136086627472196929921094),(1321,72846082648514208631816216),(1322,141295700902000),(1324,122060488827037),(1325,15570616391),(1326,2924841),(1327,1387137825643986969),(1328,4685869340628640587801),(1329,2695449),(1330,58337681405931763667296401),(1331,89464680084040120937947153),(1332,1720444884563509307),(1333,756683907134595081),(1335,30528992903464736673570836),(1336,1013428677843869843),(1338,1531272256381157395),(1339,1013431976446140573),(1340,13422788677),(1341,103367511405016790554009622),(1342,11843206029682604687368),(1343,84628054238689389224984581),(1344,89464237222577360865640456),(1345,1878059875465732132),(1346,10330613559580409667606),(1347,15973556422),(1348,141295566585952),(1350,19948973304261589776613380),(1351,572025878059081759),(1352,10469998689),(1354,812122821762932697843544236040),(1355,572025877991858207),(1356,1148550410627645609),(1357,812120101089506725772176728081),(1358,9445602261633180622909),(1359,1080950779504418839),(1360,111225787599531549271654441),(1361,1148541614534877334),(1362,117658348609669),(1363,14130498728526183006240),(1364,1396180759831846931),(1365,540419908648873741938555594438191997984789),(1366,314474552157368362210888507414),(1367,1080943083728019497),(1368,1080943082117406761),(1369,1396185707030241305),(1370,12618104422856248598550),(1371,102761941663535759114797065),(1372,8855337958878606925848),(1373,140752589496504),(1375,140754602934335),(1376,16107405424),(1377,26598655598941361531961352),(1378,8701445905855582243673803946377236),(1379,981897982156210240),(1380,107598382910851807147368453),(1381,633902377437019262421562548381),(1382,107598567396306944564469796),(1383,1144034165945630846),(1384,9445818456958035034265),(1385,122060287959241),(1386,11437512784544167878681),(1387,2576128491667288936085707345477676),(1388,1950094376940568624),(1389,25502244924),(1390,14020097521898996146236),(1391,1715907196317302832),(1392,881516074045042074632113782804),(1393,170427591024662),(1394,84628054184645643940839441),(1395,1720444884832075838),(1397,1603338648727167012),(1398,2150158270771006118223683948429316),(1399,77379554463065167384281233),(1400,130857454723273),(1401,11806488233050628382752),(1402,9445818456959041667217),(1403,89464348029139843910148101),(1404,2109588490735310581555671108583432),(1405,1148550411701502118),(1406,1148550411030372511),(1407,140203303559375),(1408,10330573015638421454853),(1410,21104029996757999467943174895263260718),(1411,1860056471401144342),(1412,67963292230167044263043948242954010630),(1413,140754603090142),(1414,132506050347132),(1415,72845197002109745213046920),(1416,15827450544176243048456),(1417,77378373745326615895974033),(1418,118761685434503),(1419,15385071003414905503812),(1420,1080983771162443888),(1421,34714098371530974360876913147404806476809793323014),(1422,8560262138234951237764),(1423,127556637753478),(1424,8560262142083645120710),(1426,14056991008397483425854),(1427,14093884498194169970782),(1428,963857187447447575),(1429,7140220300586809573380627290947616),(1430,67103352950414751847989380),(1431,1720444885033271361),(1432,1842008535035191302),(1434,102762421305903272119574548),(1435,17114710248),(1436,14020088513050138124341),(1437,127558450077831),(1439,6491138631658601506050866566996005),(1444,123709487833241),(1446,65288783381672462371586183),(1447,7969822190145161560199),(1450,77380661164111953577377951),(1452,15973810273),(1453,140754602672303),(1454,633902377326338797979305238685),(1455,812122821762932697843544301585),(1460,15973294177),(1461,103367511405016791359471641),(1462,1144046262788145329),(1463,123709957873817),(1464,4612194980714980483113),(1465,1013431976446140576),(1466,15053020597939532824642),(1467,19948973304261589440970756),(1469,19647332235247982129446937),(1470,711653963477475462),(1471,981897982155882520),(1472,9445818456959444320401),(1474,9445881514501254799550),(1476,15237433991633413062681),(1477,1387144422915194909),(1480,2924853),(1481,900799098633592913),(1482,1013416029299327124),(1483,302093036513242585241462652948),(1484,462801633109055227006927343120744620400646),(1485,1607818055877279780),(1486,3468379739161312534559),(1487,35665710034617308497051670),(1488,7969862720892540469396),(1492,13134550210374361751588),(1493,9445746397715736273049),(1494,127558449897625),(1495,111225344864159682557190192),(1498,2089201),(1503,14905446628856175140905),(1505,140202833592479),(1506,11363649242107862130708),(1507,9445746393866908999833),(1508,12618104422856248205334),(1509,77077839485464328783061136),(1513,1396163717401845785),(1516,7969822190145161552008),(1517,35665599313614971095662612),(1521,140203706032318),(1526,7748727257969816292311925057536079),(1527,1711436585125814331),(1530,103367511405016791359471635),(1532,1711436585125773371),(1533,119860593524788),(1534,10920940892388331790341),(1535,1860051524471373874),(1538,65288783422205408773832849),(1539,5841613759645180657457954581348376),(1543,869283245211238424),(1544,869283249036984348),(1546,111225344855152482161532969),(1549,119860593524860),(1550,1013429776953188476),(1551,9371959419221405409406),(1553,633902376256405123706484179104),(1555,981897982156013608),(1557,86871619387413),(1559,14905446628856040955950),(1565,10470227989),(1568,8892235968219517862033),(1569,107599010140684363212816420),(1570,8264848494286016135264),(1571,1012737714077104597877484068870),(1573,1013398437112578076),(1574,68009493773195773157253270),(1575,11363649248705133297709),(1576,1324092927747874822),(1579,1842008533156143110),(1581,115457101795695841719599151),(1582,37782842924017844161134596),(1584,262463237744585288282276012038),(1586,8560118009301235474598),(1588,8301863581822666064020),(1591,794676),(1592,1835060),(1593,17113677876),(1595,1148541613527990441),(1596,15033409588),(1600,6420241645857810899091),(1602,51676131922945350177255315678056071188),(1603,103370499912668569754288150),(1604,1085491219751436457),(1605,17114194089),(1607,761192459464155260),(1608,5645383803774993989662),(1615,15237406969485557547033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa4180c0d518d1 0x154c48983930e96 0x215c0ea81111092 0x28c122862b0c42) (w 0x28e12285df0946 0x2cb2088c2730481 0x42e23b810b0212 0x2fea0eac4110b6d)) (q (w 0x2be2120c42f086a 0x2512122c1e5019a 0xce6289851909c6 0x1df435483478382) (w 0x10be42783d3921a 0x210c051879d10ae 0x130e27689188887 0xeba2c5c4eb1615))) (q (q (w 0x123c520812312ba 0xd2436189e10cc2 0x1df403281970736 0xc6c051879d068e) (w 0x248a2d4c4c30fbe 0x1b0c20f841715e6 0x123c5208653023a 0xa0c13d85d701ce)) (q (w 0xe6c42b8851108a 0x28c3ce8065032e 0x130c3ef85a90636 0x162c42c83470efa) (w 0x9ee421844310aa 0x144c28c84e30481 0x9ee13d86da8507 0xa0a20bc48f0245)))) (q (q (q (w 0x9ec20fc6db0386 0x1dcc33384168887 0x1f7c470818101ce 0x131427584ed10b2) (w 0x1b6c1a38a770efa 0x28c3ce806910ae 0x105e0e58b72868f 0x105c272894511d1)) (q (w 0x60408e44178396 0x105c3be44c3884e 0x18a43ef80e90986 0x123c5da88550a8a) (w 0x1e74034884f06ea 0x70428c44178146 0x162e486877d0d52 0x10442db86d71829))) (q (q (w 0x15bc20b88430b16 0x21542a2839b10ae 0x123c310884f176a 0x105e10280a30f3a) (w 0x212c1e983471085 0x2ed442a8857082e 0x188442780a30f3a 0x212c16a827a868f)) (q (w 0x20a42aa804b0bda 0x213c4288545068e 0x9ee3108bb510aa 0x124c1a3c4eb15a5) (w 0x127c2d0891287a7 0x105e42483910aa6 0x277a249c3911225 0x72c19c458b8306))))) (q (q (q (q (w 0x290424787510efa 0x274414879d0736 0x180420b884f0ade 0x125442b862f0146) (w 0x125413d88488673 0x16a6379882c84f7 0x92c3df427b84f6 0x16ec12981108497)) (q (w 0x213a088c2e30b7a 0x18bc04e42538a8a 0x1f6150807c8b6f 0xcc6311833116b5) (w 0x19243ef8ae50ef9 0xa640e18acb1052 0x2f24382866718e2 0x1ff419886f10c46))) (q (q (w 0x212c3ce80ef11ba 0xf0c44086428bcf 0x91425f88f303f2 0x18c2a3865d1586) (w 0x1df442a818115ca 0x136c26b882904ea 0xa640bb81bf053a 0x2134184832d0fbe)) (q (w 0x1314026861916ba 0x237407785d90bce 0x215c42888450f3a 0xcc4378884f0c46) (w 0x31e2026c7fd1096 0x215c02681bf8146 0x9162a3884e809b 0x1ba40ab80330701)))) (q (q (q (w 0x2fec4a2809507d6 0xab42c0861909ca 0x2d7c36b85aa853b 0x1ba44248a41084e) (w 0x166c14e829b0efa 0x168416b879d0b0e 0x15bc16a8829048a 0xd6c13a8857109e)) (q (w 0x188c30b86230386 0xa6e0268c6f109a 0xe143ef818108d9 0x150403184c509e6) (w 0x167451c877d0c36 0x188c1ad829b0526 0x1e7407782d51052 0x70c026884b05ae))) (q (q (w 0x1bc2149cc6f109a 0x188c3fe829316b6 0xa6e15b87ae8527 0x7944798ad51102) (w 0x2b943f18ac30cba 0x176414580630302 0xa6c56a429d81de 0x1e0c57b429b858e)) (q (w 0x220414d85cf03ca 0xa6e07785d915aa 0x1a4057843b1091 0x81c12842ad80aa) (w 0x23cc1638ad50536 0x48432f865d0e42 0x24c1568157017e 0x1f7c121829d0efa)))))) (q (q (q (q (q (w 0xd341a7833311ca 0x1ff442888450612 0xb5c3ce80ef0bb2 0x20a412281c31096) (w 0x213c2b7804d05aa 0xa4c42b8c6f109a 0x31cc02682d711ba 0x6ec44981c4809b)) (q (w 0x13413d8c78840f 0x12644a6404d90ae 0x2ed412988548487 0x1b6a128c8510096) (w 0x18b4516404d809a 0xa4e1188c6484a7 0x1bc418285990b09 0x254414a86f08537))) (q (q (w 0x27fc14a8854853b 0x23f41ac82eb0de2 0x1f7c37e83091456 0x3bc44588e31296) (w 0x18bc2f787fd109e 0x121402688590baa 0x1efc0e180a30f3a 0x31bc42688570982)) (q (w 0x21542a7829a852b 0x215c2f787fd13fe 0x2164637884d0c5e 0xd5442782eb009a) (w 0x14ec0298a18855b 0x75428c40538a72 0xd6c02985eb0aa6 0x1dc45938587055a)))) (q (q (q (w 0x27f418488fd0db2 0x238c4a586fd0e02 0x70c14a82d501de 0x215c24284c10f7e) (w 0x2134051879d0c5e 0x13442c85d518de 0x18bc24a841e83ab 0x215214acc6f109a)) (q (w 0x31bc42682950672 0x92a14ac04d10b2 0x1ff41ba87510982 0x23740ea84dd0fbe) (w 0x15bc14a884b0146 0x18bc0268859109e 0x92e42b8c6f109a 0x1514125804b1051))) (q (q (w 0x21444278abb1092 0x212c637884d0c5e 0x22743fd424b852a 0xdd414080c3019a) (w 0x111c03484890e0e 0x1e744288845109e 0x212c0ea84d90146 0x20a41228857052a)) (q (w 0x213442a824b05aa 0x916026885918de 0x914424849f16e5 0x13743ef81b7098a) (w 0x216414a884b03aa 0x916637884d009a 0x1fec125c38918ad 0x1a425f83c30e0e))))) (q (q (q (q (w 0x215c42888450a92 0x237426c84d50f3a 0x213c22388490146 0x1f7c0db81cf1482) (w 0x212c0ea84c509ba 0x13442c8245052a 0x1aa20e7cc6f109a 0x73c41482d50c62)) (q (w 0x13743ef88570ffa 0x91414a884b03aa 0x31bc426804d10b2 0x73e55388de809b) (w 0x75603080590c79 0x282a122c31515cd 0x10ec0bf42958aba 0x98e131860682ff))) (q (q (w 0xab627184e917f5 0x196a196c04d1085 0x7045e54331862a 0x184c308850f0a26) (w 0x1c8447e8a4a8673 0x15142d3873d069b 0x9cc1cc434f8ade 0x1c06b890284e7)) (q (w 0x15bc570441f837a 0x135e390894f109e 0xdd42b786451285 0x1eca26dc721129e) (w 0x1af226ec83f05b2 0x9340b4455d8196 0xb6450f416985c6 0x1274056424d810e)))) (q (q (q (w 0x18f2056c555094a 0xd8a06fc0df01ca 0x14b2072c45b07ba 0x5c38d43638b9a) (w 0x26004881e802f 0x14b62c5818314f9 0x22822c0c4c10f91 0x13043de458b8606)) (q (w 0x28444ed89628b33 0xd0c62d8b048b57 0x27f436384bf0ee2 0x12a2f3c5ef0e0a) (w 0x245410c82450b4a 0x27fc3b287590d66 0xb322d2c5ef066a 0x17fa303c2cb18a2))) (q (q (w 0x91e17c8343048e 0x3bc24286ad058d 0xc944f44611888e 0x2ed400446138562) (w 0xfc61f880088c2f 0x25b230dc1b91039 0x176430e44a18942 0x18c616a89908c3b)) (q (w 0x932322c5d714d1 0x1764473424d8ab6 0xe561ca840c8c9f 0xd82206c49712f9) (w 0x5a40884361891e 0x5a62b189068223 0x148a064c4850191 0xf143c044978bb2))))))) (q (q (q (q (q (q (w 0x158e1b288768a47 0x195a329c5d51351 0x12243fd4657850e 0xdde06983768cb7) (w 0xdc2261c0650985 0x1214642437188c2 0xd961b2844c88c3 0x7f2001c0b90005)) (q (w 0x175c11941fd8bb2 0x159c2b287088467 0x198650b87b2889b 0x9561f48255060d) (w 0xc1e61d81ab1855 0x1b9a1f4c2f9145d 0x102a34bc13f0276 0x1354131440b97fe))) (q (q (w 0x98e2fa87390786 0x1a6a2fac62b15e9 0x1a6e28c8403086e 0x49409180eb18ad) (w 0x27ac576820a824b 0xf0c092806100b2 0x12dc258819b149e 0x190c62b83d68417)) (q (w 0x496092806100b2 0x22e212dc25b041d 0x45460781c9151e 0x1aa617f892087af) (w 0x1ab608081070e85 0xc7235ec4a3111d 0xb3423483f504be 0x23cc47786df17a6)))) (q (q (q (w 0xc7607785d90562 0x11a425f84b31031 0x23cc477864f0dbe 0x176424284470cba) (w 0xa02384c2b101de 0x11a41fa838d0d9e 0x111c43888ef0dbe 0x228438480570bb2)) (q (w 0x121406780ef1136 0x82423082b8871b 0x1bbc5218bc501ca 0x48402f838d0d3a) (w 0xac4067870900ae 0x121422388711136 0x39645080ef0bb2 0x176436f881908d1))) (q (q (w 0x394424438d81de 0x11a625c889681cb 0x202420746cf9142 0x2f0c451440f9142) (w 0x1c6e1848315110a 0xd7414886f10605 0x19cc3f384e1036e 0x18bc16a840f1146)) (q (w 0x20c4367871b10be 0x2024165830901ca 0x3bc24288a10bb2 0xc0c15888488607) (w 0x1b3e25f88d08607 0x17e02f80cd0241 0x228a38dc0e51061 0x1884289471d976a))))) (q (q (q (q (w 0x1e0627685128e73 0xafa0bac1a502e9 0x1e0e15882cb153a 0x22b418485d90595) (w 0x1c4e06e81050e26 0x1fcc10685331159 0x235c31085ed0e26 0x128c15880dd0432)) (q (w 0x1c4e27985128a67 0x5ca3f1c1b10946 0x58e60e843b02c6 0x116c25a88ff028d) (w 0x117446588a11452 0x13b43f94147888e 0x5ce2c88ab3115a 0x13142eb80ef1791))) (q (q (w 0x215c0b986b113fa 0x114445044b58f66 0x4bc08d848f00aa 0x60c0738665019e) (w 0x5cc3f98c1b0d62 0x175c27684e309d2 0x5cc24a8ad282e7 0x13a41a388d689d3)) (q (w 0x170c4a14347892a 0x1aac352890f131a 0x33c2b5848f11da 0x2a8c461830901ba) (w 0x125427586210c32 0x70428944e99142 0x230c2a281190f1e 0x33c2478bb511a6)))) (q (q (q (w 0x125427487690c42 0x13ac450806d070a 0x1254275873880db 0x20fc06c88d28233) (w 0x1b041a08287051a 0x1da41898b8b12f6 0x1f5443687f30f1e 0x6f40e481b1038e)) (q (w 0xac43d9811902f2 0x1b61a3806c8233 0x2f140318b110d49 0xd0637988c3107e) (w 0x29e4469854316bd 0x20fc16a8a990bda 0x25ec36c8a4302de 0x123c0c7865f0cc6))) (q (q (w 0x12543c783411142 0x21b415880e70c42 0x5be0bd80cf00da 0x1f540b781cb0a25) (w 0x21b42758621092a 0x125453b416f80da 0x1b4436816f09d6 0x46608c885682df)) (q (w 0x9ea036c06d10ad 0x188430084fb02de 0x1b4436416f8232 0x2852036c11902de) (w 0x48208cc0d10ed2 0x5be0328b5f14c6 0x6f443681190fa9 0x46615881790392)))))) (q (q (q (q (q (w 0xc940be87690e15 0x1fcc510805c82fb 0x40407f88ad1452 0x21b43108133191e) (w 0x2eb41d581bd0b72 0x19843ea84dd0946 0x215c05f80d1019e 0x43a0c7c83f0aaa)) (q (w 0x1acc487410f800e 0x9b43938705067a 0x2c741c285d90dbe 0x1bcc436849f0aaa) (w 0x72e242844710ae 0x4540e58005021d 0x1494521410f915a 0x197c4bd894f08b6))) (q (q (w 0x7408780550242 0x232c4568447090a 0x21b41a388571186 0x54a087c8570de6) (w 0x1e3c02a80910152 0x42c17587690242 0x15ac3328179032e 0x1aac35888f90fe6)) (q (w 0x86418a8173025e 0x125424788c31046 0x1b446b85d710ae 0x21b4492809c8153) (w 0x140c24a80a90397 0x1b7a054c10f1142 0x1acc477891706e2 0x250c15886f90dde)))) (q (q (q (w 0x123c05488ad088e 0x230c42b810f1142 0x120c4a140a98aaa 0x2f6438b410f888e) (w 0x43c450808d0eaa 0x253c15f876913a6 0xc54355811912f6 0x230c42b82b10a66)) (q (w 0x235c28184a30396 0x22b42aa83ab0c42 0x25ec3b482be84db 0x14cc08c86ab13a6) (w 0x1fcc38b831b0562 0x9b45a481070202 0xeac0e5862111ae 0x2a43d984dd0946))) (q (q (w 0x155442b8503031e 0x18d43ea40a9907e 0x2c1c11b86bf0602 0xeac469850b0052) (w 0x215c3d984dd01b2 0x2c5423b84c50aaa 0x20fc24a81cb0636 0x1fcc03688d70a06)) (q (w 0x72c0b980a912b2 0x11dc42b883f0a06 0x1b446b84950152 0x121462687b282e7) (w 0x27f4237846b1442 0x244c10c83850d62 0x31dc46d81cb11ae 0x155442b8503093e))))) (q (q (q (q (w 0x63e45685d9088e 0x230c46589811511 0x1ac415986ee84db 0x1ecc3308ac5021e) (w 0x2284514826d0756 0x230c281888d1196 0x215c15884470aaa 0x146213dc8ad0bb2)) (q (w 0x4bc3f981ab02c6 0x6340a484850faa 0x63c0e585df09ba 0x22b42ec827b093e) (w 0x20fc28180a902e6 0x25643f940a990ae 0x137407780e7115a 0x1f52097c0a901ba))) (q (q (w 0x2fc11b830102fa 0x39c3d9812d0052 0x1fcc46989251676 0x17b446b84c50a16) (w 0x1b423b89590ece 0x58e06e8503092a 0x5ce456826d1141 0xeac0b98c4d13e1)) (q (w 0x58c45680dd0a06 0x1eca0b9c8570aaa 0x58c456817301de 0x215c2aa80a9025e) (w 0x71c60240a9907e 0xc4c5ce8856825f 0x131427981638fe6 0x58e262816282e7)))) (q (q (q (w 0x30bc4618549139d 0x176446588f31106 0xd4a0bec28700ce 0x63e461818d8a92) (w 0x19c143817d0d02 0x215c0b988d70152 0x99c2fa88d282fb 0x1afc34e8b8b0342)) (q (w 0x6863c785031196 0x23bc48a893b08c9 0xc542ec817d0342 0x128c08a817311ae) (w 0x306c1ec81b102b2 0x19040b184e709e2 0x131435c80f30c86 0xddc44682210ce2))) (q (q (w 0x120c22388570562 0x26bc55a41638152 0x13142ec885702c6 0x235c25a817311ae) (w 0x324347416382e6 0xe6c44688cb14f2 0x2f4c06784608193 0x232c07788570556)) (q (w 0xc542ec80a9111a 0x3f4575857c82e7 0x1d7431b8c4f0eae 0x1aac357897b0e42) (w 0x1524158888d1196 0xeba0bec37503c6 0x1b5402a853d070a 0x1d74096812b0bc6)))))))) (q (q (q (q (q (q (q (w 0x27dc61780dd03e6 0x1cbc0be88830432 0x2fc0628b310c82 0x15240f1837512fe) (w 0x1fcc1bb81b11186 0x215c15886cd0b8a 0x111c24181730f66 0x1764054888d1196)) (q (w 0x1a0c3908ba882e7 0xadc3d7827f03be 0x152416582c70b9e 0x3261ed80c882fb) (w 0x1b644fe877711c6 0xe1c0be86af0d62 0x1c1c32d80cd0186 0x111c4618a790a92))) (q (q (w 0x128c3d980ef00d2 0x232c18a817308fe 0x17640548503111a 0xe1c06441738736) (w 0x1a432d877711c6 0x120c22385d901de 0x1abc36c83750a92 0x1da2064c6b113fa)) (q (w 0x215c289875d037a 0x1aac06487b30946 0x235c31081630a06 0xdd4054854902e6) (w 0x6863f187f28193 0x235c3108857041a 0x5f20e5c0c902e6 0x1c1c06680c3157e)))) (q (q (q (w 0x72c3d980ef00d2 0x2a444688cb0192 0x235c31081630bb2 0x1462064c8c302e6) (w 0x21b406488a1183a 0x22b425182d7024e 0x1462064c4e500da 0xa1c2fc41278946)) (q (w 0x7243ea878f10da 0x1e8a0b1c1bd038e 0x2abc3c78a9b144e 0x10dc4508a2914f2) (w 0x49c2088c1d086a 0x3242f6854302c6 0x2a427784e51836 0x1b445684a310ae))) (q (q (w 0x29bc2e7897e8193 0x5f62518512824f 0x5f40d881630fe5 0x1b445688570152) (w 0x13cc06487f28397 0xbd444340c98396 0x1f543f9886d01a2 0x22b40de81b10392)) (q (w 0x221a11bc85700da 0x128c09680bf0ed2 0x236c044819084cf 0x263448881470612) (w 0x1a7435288f311de 0x21b42ec82b10582 0x1f5406d80b104ce 0x215c03688ad040a))))) (q (q (q (q (w 0x2a41f180290262 0x128c11b812d017e 0x27340c641478192 0x10dc4508aaf021e) (w 0x51c3d083b70f2e 0x15427784e51836 0x4c40e588c3017e 0x2a410285ed025a)) (q (w 0x1b445684a310ae 0x234a064c2370192 0x34c07e8147976a 0x230c5e2823b018a) (w 0x1aac357897b0c6e 0x21b42ec82b1041a 0x223446580c905ae 0x1b445688570152))) (q (q (w 0x128c3c0406d8342 0x5cc43640c98362 0x289c54a419185ae 0x152c0338a790f46) (w 0x10dc4698aaf0f1e 0x228451480a9086a 0x100c60d40c98192 0x6c42518c1d0192)) (q (w 0x32427385128193 0x6c428c81b10946 0x29e409340c98946 0x28a422383e31186) (w 0x2aec45080a9115a 0x68621b8518824f 0x49c57788271836 0x71c09680bf10ae)))) (q (q (q (w 0x814003800d011e 0x3655d84a30152 0x1c5c19281190051 0x235c42b8479072e) (w 0x128c06487f300da 0x1b3442b400d801a 0x58c05341cb8fe6 0x344568857024e)) (q (w 0x128c06487f30152 0x29e51481ca801b 0x32403688d7115a 0x2abc10a41279576) (w 0x1abc2a7863702c7 0x175c19282b10596 0x215c1f1871700f6 0x37402281270202))) (q (q (w 0x235c0548055001a 0x150c06487f300da 0x2f6a006c4a30bda 0x4c409980dd017e) (w 0x175c19282b10232 0x235c054885707c6 0x128c06487f300da 0x5242f4400d801a)) (q (w 0x111c2378385040a 0x27c451085d70946 0x1ac44fe81911142 0x2a442b88ad1222) (w 0x1fcc03688d7064a 0x284a022c00d0192 0x71c5c5878f12f6 0x14643ea876902f2)))))) (q (q (q (q (q (w 0x21b425180a90f42 0x1b446b832505ae 0x215c15880c90fe6 0x1a140c74127801a) (w 0x61c03383490d86 0x10dc55781878f1e 0x307460d88a1086a 0x103408c851309c6)) (q (w 0xb5c43684a30152 0x235c006832510ae 0x11406487f300da 0x259c10c400d824e) (w 0x11ec3f980dd10b6 0x10c4200878f02ca 0x1afc42d878e808b 0x23cc17587690c36))) (q (q (w 0x40410c8a470e2e 0x61a036c0dd020e 0x307460d88a1086e 0x2a24144806d104e) (w 0x188446b8509008a 0x128c0068503124a 0x1165a487f30152 0x3431080a711ad)) (q (w 0x289435f40a7915a 0x29c21d878f10b6 0x56428189250152 0x22b4006862111ae) (w 0x1a5c0a840a7808a 0x1da4216843301ae 0x5cc52388a105d6 0x37408180ff0e2e)))) (q (q (q (w 0xa2431088d70c56 0x2a428189251512 0x262064c00d0a1a 0xbac4b88153013e) (w 0x2084439813f02ea 0x235c38b8803017e 0x177c0144099828a 0x10cc21d80990053)) (q (w 0x18bc31084a3183a 0x140c4928a890512 0x3428685090152 0x2640b988a08133) (w 0x140c492862111ae 0x1fcc45680c9001a 0x2492022c045014e 0x188446b8503062a))) (q (q (w 0x11442b4099801a 0xe1411f40458132 0x288442d846f0f1e 0x1d5a04cc8ad0fe6) (w 0x230c3a4854706a2 0x11bc1b784d509b2 0xb404183850782 0x26408180ff0e2e)) (q (w 0x111c0b988a10aa6 0x114251888d115a 0x291c17683150bae 0x1c840548a890512) (w 0x1afc35889fd0d56 0x235c42b821911e6 0x3449280dd0c42 0x1b43f940998a06))))) (q (q (q (q (w 0x215c18a8099020a 0x2a24144862111ae 0x2a4281800d124a 0x2541c083ea80db) (w 0x3540e98255011e 0x11dc60d84c5105e 0x18ac1028717080e 0x11405482890c5e)) (q (w 0x235c49283150232 0x140c0068a890c42 0x266251806d104e 0x262024c04908f1) (w 0xc5408c80490052 0x3431088d7124a 0xa6251806d0a06 0x1b425185df0261))) (q (q (w 0x235c49283150232 0xa4281800d0c42 0x12604184728053 0xefc06a83930e2d) (w 0x1fca041c0490256 0x1c5c3408a251216 0x20c02a8077042a 0x87417587690092)) (q (w 0x128c46181e30a8e 0x1b402280a90512 0x154c18a81190562 0xa445681731142) (w 0x2a24492862111ae 0x3642b8503001a 0x1a742238485193d 0x20b45218385115a)))) (q (q (q (w 0x52442b83e30bd2 0x1ecc0548205093e 0x12241674029801a 0x215c15588c2808b) (w 0x1ecc05480291142 0x173c4c3400d801a 0x18840bf402992fe 0x1b1c59f4049893e)) (q (w 0x24c587406d8d66 0x2662ca8b588107 0x20fc4618547028d 0x29e2a488c2813f) (w 0x2f12064c5471185 0x3bc15888e30882 0x8e43d988570cc2 0x235c26685d50902))) (q (q (w 0x228400688b9013e 0x268a06bc83f0a92 0x23bc48a86431276 0x25fc34e837b06f2) (w 0x17542408447178a 0x220a081c1e3099a 0xfb435f8c2f11e6 0x19043c7819d0662)) (q (w 0x40c05f80d31366 0x3cc42b82b103c6 0x1fcc25280dd01f6 0xc5432a87b31296) (w 0x228406b886d05a6 0x120444688cb0a92 0x235c26685d5107e 0x230c00688b9013e))))))) (q (q (q (q (q (q (w 0x27e41f80c911a6 0x25fc598821b100d 0x223446588a114f2 0x3445c8481088e) (w 0x4d460385ac8193 0x35e387873b0a0e 0xb142e3857306fd 0x134430185f704f2)) (q (w 0x245444186d10c8a 0x19c406b88f311de 0x176406980c50c7a 0x120426686b90d9a) (w 0x12ec0f182b1088e 0x201c2c484b10832 0x16b4110827881af 0x24543a088e30c8a))) (q (q (w 0x1a74351837b11de 0x162406b8bc512fe 0x12042238419100e 0x78c26682b10bb2) (w 0x125c47140d78962 0x25fc34e837b11de 0x1ae42ec8b31178a 0x35c0f182b1088e)) (q (w 0x230c0f180c90736 0x27c44688cb022a 0x22e424084cd0d72 0xac441f8447001a) (w 0x4841048a428193 0x160c3828667148a 0x198407780d791c6 0x111c26680c90f66)))) (q (q (q (w 0x20fc00688b90902 0x32642b82b10bb2 0x111c07780cf01ad 0x20fa06bc2b10bb2) (w 0x24443f9410387c6 0x6ec1ac83090666 0x3f4436893505ae 0x34c06287d51186)) (q (w 0xaf416084bb05d6 0x1c14359868b148a 0xac42ec888d1196 0x120441f80d70f66) (w 0x235c081800d1172 0x24d416b8b548233 0xbac07e812790da 0x3f646b888d1196))) (q (q (w 0x4a413a8055139d 0x4d631182d7040e 0x21b4144831709f1 0x27bc4bd86c1026a) (w 0x37446b882301fa 0x1d246174135834a 0x25ec15e82eb024e 0x19040d281350d06)) (q (w 0x2fc06880d30faa 0x235c158888d1196 0x1540448162824f 0x154c25283bd0c6e) (w 0xb041b78a790d46 0x1684158812712fe 0x18741c289f11186 0x40c08c8a1111c6))))) (q (q (q (q (w 0x111c35c80d70f66 0x20fc00688b90902 0x22615885d9013e 0x1a04479864f04c1) (w 0x3143ea81a501fa 0x2f143d980d101a6 0x22344658a430476 0x1fcc26582b10bb2)) (q (w 0x78c00688b9099e 0x3f641f80891186 0x2fd2081c2611669 0xdec1bc864311a2) (w 0x17642238b3112fe 0xdc08188070562 0x1a944bd88ef131a 0x230c0f180fd0d3a))) (q (q (w 0x32404484cb098e 0x1204223888d1196 0x27c41f800d1172 0x21b201bc8570bb2) (w 0xb5c4a8408991b2 0xbcc16f40c98c5a 0x232c17580c910da 0x2efc43640fd9046)) (q (w 0x83c02a812905ae 0x27bc35186370422 0x1f5432081a501fa 0x232c05f80d101a6) (w 0x2bec46b40fd911a 0x11ac0f984cd070a 0x23cc47782b90c3a 0x3cc06282c10d3a)))) (q (q (q (w 0x3445c8481088e 0x3ce2a782b10bb2 0x22e426284cd1619 0x296c5084103801a) (w 0xb0434e811991de 0xac400688b90902 0x462093c1030a9e 0x153c00688b90902)) (q (w 0x32443641198206 0x1a7415e82eb185e 0x232c4f881a50232 0x4660f982b11046) (w 0x21b431682d70f71 0xaf418482eb185e 0x1c143598a450596 0x1f54320811911c6))) (q (q (w 0x49c33080d101a6 0x232c0f981f903ea 0x3445c8481111a 0x3cc08182b10bb2) (w 0x324044411990ae 0x18dc15e820f05d6 0x69435586af12f6 0x3f43ea86410592)) (q (w 0x223446580d101a6 0xef2044c2b11046 0x1541cf88a1094a 0x23bc31b8a110422) (w 0xdbc34e86a3014a 0x2244bf82c1024e 0x4642c180dd13e2 0x153c2ec809f01e6)))))) (q (q (q (q (q (w 0x1ecc15884470d72 0xdc469810301ae 0x22e4240883f10ae 0xde41f83e3001a) (w 0x226006816d1171 0x27e01b88cb0039 0x2284052c5451185 0x1ae3d9806b0193)) (q (w 0x22841fc839d102d 0x238c06e80fb1122 0x1c3c4a788ef1422 0x24d426685070e22) (w 0x232c19d80890bb2 0x22e42408447111a 0x27a044c037001a 0x2f643bc40c98192))) (q (q (w 0x6944d587f281e7 0x234252875501e6 0x1f54044886d0192 0x3445c84810976) (w 0x1ac10284dd0f66 0x2a42035c037013e 0x22600688b90372 0x22445ec80331191)) (q (w 0xefc1e080890c76 0x1e3c4508087094a 0x1ac20884290846 0x3445c809f0a86) (w 0xdc10284dd0f66 0x26c4019871680d7 0x18ec21e829517b2 0x21c10284dd094a)))) (q (q (q (w 0x2a42019c7b3049a 0x22600688b901aa 0x4a407f86cd0fe5 0x3445c84810112) (w 0xdc10284dd0f66 0x10441fb89768113 0xbc09480af01ba 0x120444680190062)) (q (w 0x3445c8a55099a 0x81426e82a50452 0x22842ad87b3010e 0xbe01b88d30066) (w 0x22401782010e2d 0x1ecc01b8087049a 0xbe0358a5511a6 0xe1c1ce8c4704c5))) (q (q (w 0x23bc48a84b71346 0x141c388870f129e 0x17542408447084a 0x22444508033899a) (w 0x232c3ff80dd01f6 0x3445c8481111a 0x21b4017878f006e 0x232c3168a55003a)) (q (w 0x1ac46980370f66 0x7cc07d8042805f 0x116c126809b1662 0xe8c5c986e30786) (w 0x24fc2088413074e 0x1204223888d1196 0x133404f84b70962 0x137401789691142))))) (q (q (q (q (w 0x1ac4698037040a 0x1c0400688b90f66 0x2e62021c6fd129e 0x10c1c48387073a) (w 0x223446586fd129e 0x12dc2588481088e 0xbc4b488a1013e 0x234c01b820509ba)) (q (w 0x3445c87b300d6 0x1c5c09d80bc8087 0x27c41ea80ad0402 0x1f5402188e301ba) (w 0x12042ea84cd0976 0x156c2f6800d1172 0xdc10284dd005e 0x4f43d9806b11a6))) (q (q (w 0x51a017c06b11a6 0x3dc019404380d6 0x1e3c5c987f30e9e 0x6ec0dc81a510da) (w 0x232c45084bb0faa 0x3445c8481111a 0x1f540d289f08067 0x1ecc00688b90976)) (q (w 0xcc11c886d0ffe 0xbc02188d7013e 0x22e4240806b11a6 0x1e3a017c7b3001a) (w 0x62c0c4886d0542 0x222402787f3044e 0x2340bc89d901e6 0x21b403e878e8067)))) (q (q (q (w 0x36c0ca81930062 0x22445ec80330faa 0x2342af84a50c76 0x155401b403382f2) (w 0x3425d88b88087 0x1ae052801c809f 0x234a03ec01f035d 0xcc45088cb00d6)) (q (w 0xdc3d9820509ba 0x1ffa019c00d1172 0x80438b821701ba 0x62c3f982a90902) (w 0x1ecc01b820509ba 0x3445c819d0f1e 0x4f402787d5005e 0x1ecc0ce878f049a))) (q (q (w 0xcc00688b9006e 0x9343c7406b805e 0x7143f982650312 0x21b431682a300fa) (w 0x22e4411803300d6 0x81426e87b3001a 0x1f540178179006e 0x1b141b3402f809e)) (q (w 0x19942658311096e 0x3bc48088bf11f2 0x66c25884810bb2 0xbac5324033819e) (w 0xc243f982c30f1e 0x252c3398bc90332 0x7415880ef117e 0x120446585d5099a))))))))) (q (q (q (q (q (q (q (q (w 0xbc067800d1172 0x13e01b82d51186 0x1c1434e86b30f05 0x22fc5e4891702f2) (w 0x1ae07785d9019e 0x1f600683bb1171 0x13c46b893500d6 0x22e4240833b05aa)) (q (w 0xbc0218037001a 0x13c019886c809f 0x22e444688cb11a6 0x22fa019c02f001a) (w 0x1764077890108be 0x232c0cd80cf0902 0xbc00688b9111a 0x133403e88d6809f))) (q (q (w 0x13c436800d1172 0x7cc620878e80d7 0x1ac45f85830332 0x17b425382b101de) (w 0x13c43682d50c5a 0x45406780430066 0x1204223845d005e 0x215c01b800d1172)) (q (w 0x1ec0378716805f 0x10e00688b88067 0x2c9a027c2ab1095 0x12fc48a857915ae) (w 0x1cec18c830f11fa 0x151c55085770e7a 0x2fe2035c5d50bde 0x1be177830f15be)))) (q (q (q (w 0x1f62a9899b0a75 0x1f442483a504fd 0x310c55085af0b0e 0x1d8434587230e82) (w 0x24bc0ef87650ebe 0x1f62f7856f0a8e 0x21343bb80a30f39 0x16bc39f84b913c2)) (q (w 0x22642b856f0a8e 0x24c12b8c810e95 0x55c1fe80350122 0xbbc17c863d02a2) (w 0x30c14083c305d6 0x12cc52580bf1592 0x1ff439088fd09b6 0x15bc2a3884510a2))) (q (q (w 0x2a8201ac48f10ae 0x1cf429a8a3b141a 0xa242a386830daa 0x70401a4093891e) (w 0x123c04984db1462 0x21343be80a30f3a 0x108c20e8415084e 0x151c4248a410112)) (q (w 0x1aa01ac28910ae 0x13144258703095a 0x1ba42888859082e 0x151c2d0884510a2) (w 0xe6c14488570ade 0x84a035c035093e 0x24a462b80df03ee 0x106c03183c3149e))))) (q (q (q (q (w 0x5e40e083070efa 0x794426845b00d6 0x171c2e682ef05f2 0x292c62184b90b82) (w 0xa2442288510a52 0x12cc4a7879d0822 0x215c47e83db0ade 0x2a82044c5470e42)) (q (w 0x14b410987410b26 0x18c19080df0cc6 0x140c0d5842b0fbe 0xa2442b8547108a) (w 0x24e0bc80350736 0x11f204dc55307fd 0x216423686570c42 0x1f7c3be850101d2))) (q (q (w 0x1e740bc81ab0382 0x27e02a83851096 0x1bc035c5d500d5 0x1ba442c85ef00fa) (w 0x127c1dc83c1013e 0x26c42584b9109a 0xa242d0808906de 0x15bc20880350aa6)) (q (w 0xf4c20b408990ae 0x2374246884d0137 0x216204fc79d0736 0x1ba40cb83e9132a) (w 0x1cdc37680930856 0xa0442686930cb2 0x214425c84b3097e 0x1b041cd85a1108a)))) (q (q (q (w 0xfcc2a3868315ee 0x1efc044873d1542 0xd404f879d0982 0x215c0df828910ae) (w 0x24e0df88568113 0x2fb2052c3210619 0x212c49484470baa 0x1b2c42c84171446)) (q (w 0xbbc17c80a50fbe 0x211442883490696 0x1ac42540a58512 0x10ec2f7807d00de) (w 0x1ba43be8859082e 0x127c0528179032e 0x13043df84b9109a 0x2454049879d013e))) (q (q (w 0x1cec363866711de 0xe6c04485af0e8e 0x151c2d08289006a 0xd619688570ade) (w 0x27645ec8051002d 0x127c63c40518262 0xd4639406b9092 0x18ac24a844280df)) (q (w 0x9fc25982d080fb 0x15243b9868b0a6a 0x1a2413f408980d2 0x315c18c8979158a) (w 0x98c302887d08c6 0x161c0f98089164e 0x1a42a485390a7a 0x21441c483850bde)))))) (q (q (q (q (q (w 0x2daa044c035108a 0x22451d86d311de 0x111c25f839b1482 0x1192044c5d5091e) (w 0xe1c26c8a3b11e2 0x212c22385d50112 0x153c520848f00fa 0x134421806f10b2)) (q (w 0x15241cd803510aa 0x17542f0885880df 0x1f6233846b098a 0x21642c385ef0489) (w 0xe142a8853f0113 0x215c37e876b08d6 0x2b62049c04d1086 0x11ac29787050bfa))) (q (q (w 0x181c1c381eb0b9e 0xf0c115831115c6 0x12fc5bb86790cfe 0x30c066823d18ae) (w 0x214452089850966 0x210c244839b108a 0x215c42780ef009a 0x1c1435985d9013f)) (q (w 0x16ec3128088814b 0x213421f82a50c56 0x20540cb819b0efa 0x27f43338771014a) (w 0x13442188570e0a 0x7cc0498721129e 0x22624485d901de 0x9143b986b3013d)))) (q (q (q (w 0x14fc42c85870bde 0x11ac1be83850aa2 0x13442188570112 0x7cc0498721129e) (w 0x22624485d901de 0x215401ac035109d 0x2e0204fcbb50127 0x1df40da80930c56)) (q (w 0x195c3ef84c5109a 0xc5432a83d1099a 0x215c244809f10b2 0x24e02680ef1086) (w 0x24c25c80350d3d 0x215c08a820505b6 0xadc5cf4035809a 0xec308409385de))) (q (q (w 0x176407781230072 0xb2c0208a7a813f 0x197447988ef058e 0x27e07785d9013e) (w 0xd24052c27d1199 0x1b141638869015b 0x214432e866511e6 0x13442185d90126)) (q (w 0xfd462e40af90ae 0x1afc4798b891102 0x24c42280a50692 0x27c0578b010bb2) (w 0xbe4077803510a2 0x29642b804d1086 0x23cc4778a7b0595 0x1afc05640bd8bb2))))) (q (q (q (q (w 0x176404980a5017a 0x3bc01a8851013e 0x215c026884305f2 0x9f411e8694814b) (w 0x211417c80a51392 0x2bc08f85d90126 0x215c01a8851013e 0x296026884301de)) (q (w 0x2f42ba83f516e9 0x1afc5848a1b1712 0x2945cf83450b96 0x215c4228851013e) (w 0x1764077804d1086 0xb1c62d88cc813f 0x2962f788f3122a 0x45422e88dd013d))) (q (q (w 0xf442f3846a813f 0x17640778447090a 0x10ec1df8385015b 0x21442af849f0116) (w 0x215c01a8829108a 0x65c3be8c6f109a 0x2be0268843013e 0xe841e1824b0241)) (q (w 0x135402580ad097e 0x212424483d109b2 0x3bc4228851015e 0xcfc42b80351052) (w 0x197404f804d1086 0x1241288848815b 0x2374223837c8187 0x2b442488ef014a)))) (q (q (q (w 0xcfc0618859015e 0x117442882ef05f2 0x20a42ec80ef022a 0x31bc4268857006a) (w 0x60c3ef81970efa 0x2960268843013e 0x3bc05285a5109d 0x215c01a882910a2)) (q (w 0x2162052c04d1086 0xd441480a50186 0x65c3be8c6f109a 0x210c04f81830fbe) (w 0xd6051879d009a 0xc2402681fb1085 0x28c46e4035806a 0x315c562409f88ba))) (q (q (w 0x1a4c395854d0712 0x1acc25f877304c6 0x22436740a58d62 0x211405282c70082) (w 0x111c42a855b040a 0x136418a85d901de 0x12c42b83d109aa 0x12e026884310a2)) (q (w 0x98c12282b70b69 0x12fc3b882470596 0x27f435f87590d66 0x1f405e86110e0a) (w 0xf4418a84d90096 0x215404f88450bde 0x21442238857006a 0x1e74077804d1086))))))) (q (q (q (q (q (q (w 0x31ca025c5d90146 0x12c42c807d806a 0x73c0768a1a8097 0x65c14386570fb2) (w 0xc3c17785d50bde 0x29614f82968113 0x15b42c38b2517f1 0x10fc05285bd0b76)) (q (w 0xbbc18780890efa 0x1e7442287fd05ba 0xd442a862b0146 0x17bc0258829013e) (w 0x215c2ea804d1086 0x224037884e8113 0x215c2a78bb510b2 0xd442a80a30f3a))) (q (q (w 0x1b6a025c04b1052 0x17bc32987df0a36 0x10e4223807d10b2 0x27c025884900d6) (w 0x215c01a88550c56 0x28c3ce804d1086 0x19a42598138806b 0x15e457182fb0d2a)) (q (w 0xd241a28aa902be 0x1b1c359866d11fa 0x39c04987730ed6 0x17bc18d85d7165e) (w 0x13ac27688590fbe 0xa0c2878179098a 0x134421885710a2 0x18ac24a80a30f3a)))) (q (q (q (w 0x12e01a884b109e 0xdac257816116f9 0x9041568283104e 0x28c315804b086a) (w 0x12e01a884b092a 0x1e74026842f1085 0xd442584950146 0x1ae42b804b10aa)) (q (w 0x212c035809b1091 0x1ae0258855006a 0x53c36a80bf09ad 0x42c1c2809114a2) (w 0x10444a286a7027e 0x1ff427681b50a22 0x1be424884f0a8a 0x316c46f84df1251))) (q (q (w 0x23f448a892f17de 0x8d436a86d30b82 0x2514353838514a2 0x17bc42288510822) (w 0xc6c2a2856f1482 0x13043df806f0fbe 0x123c427890d0efa 0x2154051879d1092)) (q (w 0xd442584950096 0x2164026884310ae 0xc9a03ec06b0c42 0x23f426b89ff017e) (w 0x226424884f0a8a 0x254044876b11c1 0x1f428884c5055a 0x1efc03781c10fbe))))) (q (q (q (q (w 0x213c486877d0982 0x1344218849091e 0x215424a80a30f3a 0x216442b85ef0096) (w 0xd4425806b0c42 0x1341cd8416809b 0x12c42a806b0c42 0xd663880351096)) (q (w 0x12e153843d00e5 0x96a026cb2b0415 0x1ae0fa86b30d16 0x1b6522806d13dd) (w 0x260c037c4b9005d 0xa7451540739256 0xb5c129889e80fb 0x12e445b408980e6))) (q (q (w 0x8e40a688d30c5e 0x2d32039c08900e6 0x3fc00b407780ee 0x18bc55d408980ee) (w 0x24e01788ac8123 0x121406b84c50a25 0x18bc03987b1006a 0x227c379883d093e)) (q (w 0x2542d488aa812b 0xb541214095913e 0x27e25c88d28137 0x28e2ec80ef0f05) (w 0x25604a809f116d 0x93a052c2a10451 0xed44d6863104d6 0xd741af82e30222)))) (q (q (q (w 0xb5415183f1129a 0x24a056c5590c5a 0x2b441680af8972 0x12e445040bd812a) (w 0x3261aa829a8187 0x25ca05ec0bd0185 0x1e9449680c38c5a 0x2ed445d40cd8f52)) (q (w 0x1e2206ac62d12e6 0x1fac0c080550106 0x2bf43138a490242 0x130426287090f96) (w 0x33c07780d71172 0x22cc45d8835114a 0x11fc24f84991022 0x3222041c0ad01aa))) (q (q (w 0x20c38e40d585aa 0xd404a80bd019a 0x127c061408380e6 0xe1437b8bc48187) (w 0x2c7c0678447090a 0x20b445281491162 0x36e41a82b10ab2 0x19bc3a180b10c71)) (q (w 0xa9c21e804b00fe 0x48403187890346 0x1f2c02f8a4900ae 0x1fac45c84c10e12) (w 0x229407786cd019e 0x20d406d847f0932 0x2b405c80c31166 0x25405e80cd0676)))))) (q (q (q (q (q (w 0x12e0418073006a 0xb543f3807d0f8d 0x1c6c36688a10982 0x18b423f8495112a) (w 0x35438d40579012 0x12c041889700ae 0x25403980bd019a 0x1e043f3405f806a)) (q (w 0x2f1434e88f31566 0x17c44a80cf1132 0xac402b80d51062 0xd404a80cd0c5a) (w 0x12c44b808300e6 0x70c234404b817a 0x228402584c10f8e 0x17e25c883480af))) (q (q (w 0x47c32f844d0e11 0x5e40678447090a 0x12f4452407f81de 0x1fa40d481b70f92) (w 0x2ed445740839566 0x297c34e88f30106 0x1c22041c6fb0562 0xac42238a4917fe)) (q (w 0x256524865d0bb2 0x12c049808302f2 0x1ef2041c057105a 0x17e02f84c10386) (w 0x20e0258083107e 0x1eda056c4b91149 0x13040bc84b914c2 0x18b416a894d08fe)))) (q (q (q (w 0x20c04d804b0126 0x22ea058c62d00ae 0x26c04986f30972 0x20c0588bb50c5a) (w 0x70c0f6405780ae 0x1cc02580570142 0xd403980570f66 0x2b02039c09f00af)) (q (w 0x12c03988b70386 0x139c52c404b80ae 0x2acc4f388e080af 0x18b4311839880e7) (w 0x7444988b388107 0x27e02985ba8137 0x1cf4522894f0c95 0x139430c40a18e8e))) (q (q (w 0x2f64a38b388163 0x217c430898110c9 0x1b72061c86710d6 0x19c0ce863f0796) (w 0x3565b88034819b 0x263439287631495 0x2f415f40db8dea 0x37e17b85d10b92)) (q (w 0xdd424780db1285 0x309a06dc56f0a8a 0x126424940e9886e 0xaac3e640ed8aa6) (w 0x183c07640f38f8e 0xe445ac84750bda 0x1f9a076c5530932 0x6e43c740f78556))))) (q (q (q (q (w 0x3ee02a80670266 0xa653785cd0051 0x3f62a9859f1225 0x2c4ad809702cd) (w 0x1ed204bc0570356 0x210446288a30556 0x2ce42b689b48207 0x25ec52286c10eca)) (q (w 0x44617b85ef0872 0x1e8207bc0f70fb9 0xbdc01a4119886a 0x15240f18028824f) (w 0x9d4195402986ea 0x2ff456480230766 0x22ea00dc5490036 0x28a011c49f00de))) (q (q (w 0x21bc31782d50386 0x1ac435288ed05ee 0x33c3dd8ac50fae 0x2e425187b501de) (w 0x28e01785d9119e 0x28c094c7db1175 0x22bc01188a3006a 0x197c1d081208047)) (q (w 0x15ac07780cf0e4e 0x15541d588c50f6a 0x233c4518483003a 0x22ec2db886f05ee) (w 0x2312051c02f00de 0x28c31588d50a8a 0x228c03788bb003a 0x22d409040a3919e)))) (q (q (q (w 0x23cc4778665071a 0x1a7435284bf0966 0x111c07780cf11da 0x2002098c02f05ee) (w 0xb6404685b900a2 0x1f5c09887b5037a 0x155401788cf0982 0x16dc43780a30736)) (q (w 0x2ac29341358c56 0x1ed416c808d1226 0x15543158135090a 0x121409841358146) (w 0x4d41d587b50273 0x155446785b710de 0xd409480a30736 0xc72011c023115e))) (q (q (w 0x19740ee84bf0966 0x111c05c8361008a 0x33c0778485005e 0x18bc098886e8147) (w 0x18c3c8843b0a2e 0x25424f812102f2 0x131405188a30e12 0x33c03780d71176)) (q (w 0x233c3da848501de 0x210401a88af005e 0xac451940638046 0x6c43158ad0812b) (w 0x21bc10687f50e9a 0x23cc03788bb175a 0xbc2a980950d3a 0x8c4208035115e)))))))) (q (q (q (w 0xa4462409580c6 0x22bc04a88a30906 0x25601a80231082 0xac4420823b1189) (w 0x23542ef80968263 0x21ec5b8852313b2 0x15c3a988c5183e 0x2eb443781bd0946)) (q (w 0x23cc10687f50aa6 0x21bc17b81310d3a 0xd44578553175a 0x310c46a40979082) (w 0x27cc03582530e52 0x15a417b869110de 0xac4467823b1036 0x1cd4527413183c6))) (q (q (w 0x23bc36c84bf0966 0x1524098869d0d46 0x17144628a3503ae 0x128c04b88a30906) (w 0x2fc26987db1176 0xac40318115012a 0x111c0118841006a 0x2e445785d9005e)) (w 0x23919e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6287839156975481937855465868402694),(4,1966243),(5,119860593524869),(6,1843324),(7,11806425149670160539665),(8,119860593524871),(9,7932757550916841644097),(10,119860593524883),(11,131951194325124),(13,3969979144990479928115064284815351339634827269),(14,92915846938711),(15,633883637758609121719283343517),(16,19948973304261590716178453),(17,17047404670),(18,12886237208),(20,3726638659792269549588),(21,8560118009301034123397),(22,8560262142083443769477),(23,1015895),(25,689131017068421244),(26,52),(27,11275305047),(31,465525886210949823445562470695269825085512),(33,1015904),(34,26296830039966268799524884),(35,15570378887),(36,1148541613527785617),(37,12952928328),(38,32156693724626288554682293138307126832357517295641),(39,7895661374393951789081),(40,4868313155729237254552852064575624),(41,130857454477489),(43,123709756268701),(46,3468384250457722626079),(47,869287097864790056),(53,130870573873286855807803428),(54,130870573697653068282634281),(55,794711),(56,8560118009301033951367),(57,4686035996356250951705),(58,12885696576),(59,65289410679057909711839367),(62,633898145016018446010631315613),(63,398654475935578859828238688281),(65,1157556509699743918),(68,4868313155728683744143699696869508),(72,123708548587704),(73,1753212),(76,140203907678305),(77,37783433354935644885262384),(78,140751985451177),(79,9445818464106941382841),(80,13614093480551810105364),(81,32040076386503128676376601),(82,70124818809616195195641992),(83,68176767950889),(84,15100510248),(85,13356032126),(86,123159664631894),(87,1753185),(88,1153061707440677054),(90,124824616366432827151122451),(92,67),(94,11400650854583381794869),(97,8855401035664891125824),(100,633898146454905031001707397277),(102,141573583313592097826942707075164353503249),(106,563012082606809129),(107,3468384250456917221401),(108,132506252026009),(109,309519165702360820193941463060),(111,4612172452821238980628),(113,250090487513650519519315304467),(114,900767759062081561),(116,68010121075104611535298600),(118,1080982121559294049),(121,7379400220165500272665),(123,60452489798364495163408409),(125,4381456083779201621675438856544265),(126,9372026984761157820590),(129,9371846801739104632885),(133,8191327264454925869188),(135,1531279404482240532),(136,420631545698780244816992177286521316450357),(140,9445818456958303445145),(142,2109588500407897874208609993408520),(146,123622995628634014275076121),(147,8389140541),(148,17047486590),(151,68010047175517984041107601),(155,10404391531424638009371),(156,3911101596380787286041),(161,986374640124461203),(164,14497161351),(165,15385134061506068627509),(173,1044941223133708312),(180,4132570614954423861292),(181,10470006884),(183,2292169803339871679418341884330001),(184,15033409636),(187,633893309312739995191453434013),(190,1153045214564450457),(198,89464237222577361335427080),(207,77380661164101506740494489),(208,9445746394416463216785),(211,2531609),(214,5192893615759762623600554103029917),(217,77378373745326614956466321),(230,51509734987502575367690101888523583492),(232,11806479192865823432752),(234,14647043593583743614985),(235,1787965339506745350),(246,85772108537880),(248,70124486732195721007906981),(254,71946615457366743205469915054340423720),(257,130857454387368),(259,633902376256387104909458383001),(262,1396163717603172383),(268,1396185707835727894),(270,250083535267882063511752671273),(272,1787976885251268612),(279,307041168638452088749129244700),(281,4259907890711128997139937858318243084171124777),(285,11363649245956354228265),(290,1720444884832075841),(292,15200626083974951534672),(297,132505648242872),(306,9445602261634188107936),(312,4686004478307631349810),(313,1144046262788145343),(316,14610330271413866733609),(320,1783494179029631042),(322,1144046262318383302),(327,18610368442077862137924355328336510980),(329,8560118009301436801190),(332,77077322904561673680732317),(333,633898146454905031001103417501),(341,454903698095939609),(346,126034501659974902867107860),(368,124826092160020613624643610),(370,1441187618913247257),(371,2695489),(372,5192893603971444587742666142507165),(384,8301863581822666064019),(385,1396225841486692377),(398,4605248179172709740822697495731162210969681945),(403,720662261975318589),(404,945882908765622199109221318703),(410,38388006967745191277461552),(412,5172606252280001635484972965421213),(422,126035128867289459990233148),(423,309519166034487785762796896316),(427,68010121075104613750276160),(432,10330505473189956755478),(433,257522056610770156716539805716),(434,3969998171224803875597914686913573309043097604),(436,27381235811),(438,896305396087570564),(440,11438026213046113329202),(446,12617969311018801242119),(449,13691822212),(453,169328817643540),(454,56826646978078947293205467340487204870),(458,127557846098127),(469,1153049063056547993),(481,15053020595190753755202),(483,923326993851793540),(486,9408852909568317464729),(487,122060287959175),(489,140202833797321),(491,58336611337118160574414935),(496,8560262140434176327816),(499,123155772317792),(503,13577312604388730724423),(504,1044941228771451043),(513,1153045214162182304),(516,8818588620007882948742),(517,567659611894153909060088919339169785331762),(519,77077322936091819881341000),(527,8301958157964865118341),(528,26643038307),(548,3911083585281550499844),(550,229256094113874),(552,118211258949768),(564,123158725107784),(568,15200680128819277242409),(574,140754601893951),(587,123625283051928999770120196),(589,8301958157414907936913),(592,9445746389468392448153),(609,2292169803339871679421640620556305),(612,119688342092277903713206338),(616,14093884491595690663998),(621,1032479775865302696978427748372),(624,633893309312758013987673882783),(634,1148538315999994054),(637,9445701345770503897118),(638,14020088513050473570349),(656,633883637721715633571864240285),(664,8458074322377402419128994250694709),(683,118210990252198),(686,14499438108649850052614),(689,8052963399303364421297108674592772),(692,1387177408666705956),(693,15385039461172331847705),(696,2150098843603384418180325745795078),(700,14020088513049668362285),(701,13429734148748914294828),(703,93393873393196100668145686),(704,117658214178902),(705,28413003779759009400406038),(706,9445818464106941120684),(709,13423050824),(710,391847256468660249),(712,11437553330685716373529),(716,92369446740008),(719,1144046262788087982),(724,123709488177345),(725,38387896201705210751008833),(731,123709555220649),(745,15790962431127678763058),(749,140202833797318),(750,71939645952685238594715670),(752,140203907621086),(762,1085491219751239825),(765,99136086568917154631327761),(771,93702598237101348761026566),(772,1720444884026638398),(773,12618126937555850543126),(777,4686022485557368897567),(779,2089123),(783,37783285587326621360324630),(786,9408924972660517634224),(788,140202833617055),(797,905316444572688532),(798,1787965337157812228),(800,1823994134176776196),(801,1842008532686258180),(803,2048741269480584687254327867416598),(804,633902376256405123706014400657),(806,67707262250732623760662624),(807,1396163716596441095),(808,1860051520645808150),(810,69824894656543),(818,3514649),(819,3547417),(820,3318043),(821,77378373727266028099174416),(826,11400484168065083408392),(827,314474553079606475709112295444),(830,3252519),(835,2576175540341064627155384631164976),(837,3547433),(838,14499618272979467206722),(840,1783483730447679532),(841,14942340130748496445506),(842,1819512527466643500),(844,84628054391834317617831956),(845,77379554472072913240596580),(848,123709555400911),(852,11363757328498918924313),(854,8265109703064537825376),(857,3547447),(858,111225787599526599590420497),(859,26599578134324323012624406),(861,1720545490481061935),(862,132506252222617),(867,3547457),(868,132506252148889),(869,1148541614534418589),(870,572005537026580511),(875,3023177),(876,3481929),(880,15385134061506068627506),(882,15938536383717355175986),(883,8855419053362740609158),(884,1148549861475950752),(885,114859316620751259287593005),(888,869298643609600157),(889,123708548587689),(893,963862685005815845),(895,3449175),(902,864771401797632064),(905,9445881507353824854175),(906,3514721),(908,1143994578694602878),(911,1860056473280430145),(912,3416421),(914,3481957),(915,391851654515171353),(920,2150098845719558045365482402496518),(921,131954817966121),(928,3481969),(929,1008886589873487968),(936,34156139297190099395354641),(938,110513268007047),(939,107598382910851808959569961),(941,15237573619715274326075),(947,1085491219684327593),(948,85766269542453),(960,9445746394417134305439),(961,51513832452707052363546665885527883796),(976,1153045213624901785),(983,262463237744544753136515039236),(993,314470925970209835031416348720),(994,4612194980714644938793),(1000,8301899612812734611484),(1005,17046683745),(1010,7121294490099111927953),(1020,96718677764131257546350633),(1026,9445602263833815285809),(1031,11363649242107861958661),(1033,18777455051247683161416566340153802760),(1034,84628054328765230532993031),(1037,11363757328498919055401),(1046,14430052520),(1053,1711436585125765173),(1065,517249969098023311461261407400700556984364),(1070,13134590742770001485897),(1076,11806479219254303899693),(1081,4685765761686911189012),(1082,314470019017617729175188652064),(1084,123709756727497),(1089,11437553347727341248553),(1108,36266966164661851563448705667630782888153027125252),(1119,423386195876323348),(1126,32038674249289998237229062),(1135,14093884498194169839678),(1136,1720444885033271327),(1138,1148524020670759074),(1141,1387141674538803225),(1142,169328817643545),(1143,3383639),(1145,3383607),(1146,2547993),(1147,292180447927016240232135835668),(1148,35666558584840849637711894),(1150,3416445),(1152,1261055726567235604),(1154,972895730300821651),(1159,1396180759832076310),(1161,9372026980912867123398),(1162,3383679),(1163,15238055491680592388121),(1165,7969930299079226892441),(1166,69824827432991),(1171,68010047175517984443801735),(1174,119303454654488),(1177,141304357945408),(1179,9445777919610364362792),(1180,277332120402534598015944507438),(1182,4381456082570165067537778129305630),(1184,19647258416744840498020384),(1185,12544240882068874666004),(1187,3121461),(1188,1387157617524514866),(1189,4685896381471549538326),(1191,3416405),(1193,279804977834402324929709416477),(1194,118761685852310),(1195,101709120864280),(1199,84628054328757533280468999),(1201,1720444884831944769),(1205,833251703238492188),(1207,15385039469420145614868),(1213,3416373),(1215,26599393603823845285068820),(1216,6235508461952616292425),(1221,15384980911628396961812),(1222,3514709),(1225,84628054328779523714351121),(1227,1013429776953188485),(1231,77378373727300121617735825),(1234,123158724812887),(1235,1387164214594281513),(1243,1400652473018236948),(1244,14362091606),(1245,1720444885033213983),(1246,109959485071449),(1247,13577312602188096593959),(1248,900803494868099096),(1250,127557778612359),(1251,4685765761686709780512),(1252,2398355979149968146454),(1253,77380144799408473029337248),(1255,31435797822528365793714184),(1256,9445746396066469306528),(1257,65288783422205409042309253),(1259,1400688211777126460),(1260,65289410679057909577621637),(1262,9408920465212465315952),(1264,3449161),(1265,8855198339041673674776),(1267,3137847),(1268,4686022485557972975654),(1269,1787965337627713540),(1271,169328817643556),(1273,1144016018633916440),(1274,1396180759832076326),(1275,1396185707835727910),(1277,2695479),(1278,3514711),(1279,14020088513050473963580),(1280,2109588500407897883215809248149512),(1281,89464348029142593159110694),(1283,10201341976),(1287,109964048244800),(1290,19647332235247982129446932),(1293,37783433354935644885319712),(1294,881445952805698026144964837385),(1301,77378373727307818400473245),(1304,10469187605),(1306,139651399532613),(1307,132506252411064),(1310,1080973870121197640),(1313,169328347742233),(1314,3547445),(1315,4685765761686911189014),(1318,131948442361897),(1319,14610298737421724516418),(1321,72846082648514208631816216),(1325,15570616391),(1326,2924841),(1328,4685869340628640587801),(1331,89464680084040120937947153),(1333,756683907134595081),(1336,1013428677843869843),(1338,1531272256381157395),(1339,1013431976446140573),(1340,13422788677),(1343,84628054238689389224984581),(1344,89464237222577360865640456),(1345,1878059875465732132),(1346,10330613559580409667606),(1347,15973556422),(1350,19948973304261589776613380),(1351,572025878059081759),(1354,812122821762932697843544236040),(1355,572025877991858207),(1357,812120101089506725772176728081),(1359,1080950779504418839),(1362,117658348609669),(1364,1396180759831846931),(1365,540419908648873741938555594438191997984789),(1366,314474552157368362210888507414),(1367,1080943083728019497),(1368,1080943082117406761),(1369,1396185707030241305),(1370,12618104422856248598550),(1371,102761941663535759114797065),(1372,8855337958878606925848),(1376,16107405424),(1377,26598655598941361531961352),(1378,8701445905855582243673803946377236),(1379,981897982156210240),(1381,633902377437019262421562548381),(1382,107598567396306944564469796),(1383,1144034165945630846),(1387,2576128491667288936085707345477676),(1389,25502244924),(1390,14020097521898996146236),(1399,77379554463065167384281233),(1400,130857454723273),(1407,140203303559375),(1417,77378373745326615895974033),(1419,15385071003414905503812),(1420,1080983771162443888),(1421,34714098371530974360876913147404806476809793323014),(1422,8560262138234951237764),(1423,127556637753478),(1424,8560262142083645120710),(1427,14093884498194169970782),(1428,963857187447447575),(1431,1720444885033271361),(1435,17114710248),(1436,14020088513050138124341),(1444,123709487833241),(1447,7969822190145161560199),(1452,15973810273),(1455,812122821762932697843544301585),(1460,15973294177),(1462,1144046262788145329),(1463,123709957873817),(1464,4612194980714980483113),(1467,19948973304261589440970756),(1469,19647332235247982129446937),(1471,981897982155882520),(1474,9445881514501254799550),(1477,1387144422915194909),(1480,2924853),(1482,1013416029299327124),(1483,302093036513242585241462652948),(1485,1607818055877279780),(1486,3468379739161312534559),(1487,35665710034617308497051670),(1488,7969862720892540469396),(1492,13134550210374361751588),(1493,9445746397715736273049),(1494,127558449897625),(1495,111225344864159682557190192),(1498,2089201),(1505,140202833592479),(1506,11363649242107862130708),(1507,9445746393866908999833),(1508,12618104422856248205334),(1513,1396163717401845785),(1516,7969822190145161552008),(1521,140203706032318),(1544,869283249036984348),(1551,9371959419221405409406),(1553,633902376256405123706484179104),(1555,981897982156013608),(1559,14905446628856040955950),(1565,10470227989),(1569,107599010140684363212816420),(1570,8264848494286016135264),(1573,1013398437112578076),(1581,115457101795695841719599151),(1584,262463237744585288282276012038),(1588,8301863581822666064020),(1603,103370499912668569754288150),(1605,17114194089),(1608,5645383803774993989662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a844e88119159d 0x310c0de88d50c56 0x1a8c25c87251176 0x18e011849d06ea) (w 0x1546218a5d1501 0x94c0dd813311aa 0xbdc3d7886f13e6 0x15a405f80c501a6)) (q (w 0x18c5e2823b1036 0x40c260849d0fae 0x15241ba81e30556 0x228c01188cf0172) (w 0x235c46282050562 0x171c58b86c080c7 0x1514189809b03a2 0x231451a87f50ade))) (q (q (w 0x21bc4518b490152 0x210401184950b6e 0x37c06d409580c6 0x25e067856f05ee) (w 0x1ed400680db918a 0x12542db886f012a 0x18c42088a30046 0x1c5402640958252)) (q (w 0x1cfc3a2866713c2 0x66c24580b90e8e 0xdd42a285a7009b 0xc400940df8846) (w 0x4bc038822917b2 0x155416c8087038e 0x36c3da4013892a 0x1f6c45d800d0026)))) (q (q (q (w 0x228c011828d0f22 0x25413a80631082 0x1c624a85b68027 0x8c009886f0252) (w 0x1f5a009c0631082 0x1e4426085f50382 0xbdc2b5865f1326 0x2a443780cf091e)) (q (w 0x125403888c50f6a 0x23543ed88bb01b2 0x8c03188410026 0x39c26140139146) (w 0x4e009803480c7 0x19943fa80e70235 0x1e443528a71032e 0x22c47680cf0e32))) (q (q (w 0xbdc3da805500f2 0x235c48d802d077e 0x21e40388c1f10de 0x154c01a87db1176) (w 0x8c00983910932 0x4e0118013105a 0x8e0ff82910445 0x78c5e28b911885)) (q (w 0x21e244869880f3 0x92201dc03b0719 0x121c5ac89170b0e 0x36e27e8852812b) (w 0x40e3d38bad1149 0xa8c1af829b07cd 0x2eb41eb88b70c5a 0x120c2aa82d507e2))))) (q (q (q (q (w 0x6b40f641198096 0x1ea43d8862f0546 0x155416a83f10232 0x138400f81ec8233) (w 0x18bc3d28a970f2a 0xb541f887a90de6 0x22cc4c0401f8aaa 0x1f2c60880508237)) (q (w 0x24b404689130982 0xb540ad811b112e 0x7c5d681190b42 0x40c04985550026) (w 0x1f2a00fc555015e 0x1e4a081c7a9033e 0xfc40818bad0532 0x7c260862305aa))) (q (q (w 0x7e2aa8093015e 0x3663d380d91155 0x249c00b80ff0601 0x2a3c0de87f113a6) (w 0x1b2431088d50fa6 0x155416c83ab0946 0x1dac19481fc8207 0x2e40a586e50d82)) (q (w 0xbdc22385d90562 0x27ba08cc3150bde 0x46428f851d017a 0x1e5205ec2f70bde) (w 0x178426284f300ba 0x4c05e87aa80bb 0x1e7c3d8801d00ba 0x81426081030f5a)))) (q (q (q (w 0x4444a4405d806a 0xbdc3158bb50026 0x15543cf87b10f4a 0x40e23f80350562) (w 0x13043e981bd00a1 0x18844f1889f1226 0x40c16c83ab0d92 0x36402e847f0906)) (q (w 0x22c202ec01f0aaa 0x22cc102801d017a 0xd445b8bb50026 0x7c02e88a510c6) (w 0xc4c0bc8b9e80bb 0x1fac31d80d981f2 0x13043e5864d188a 0xd43aa82b105ee))) (q (q (w 0x1ea416c8545112e 0x22c4459801d0bb2 0x17400f88a510c6 0x1ba406c87948207) (w 0x24b43d285d90d96 0xeac3d6801d0a8a 0x3662d085550c42 0x9c405ec0bd0039)) (q (w 0x111c06c8013062a 0xbdc15882050bb2 0x4bc3c340d9806a 0xcd433b828d017e) (w 0x128c3108013062a 0x15543d382d90756 0x2f4009411985ee 0x1e4c3e783ab0c42)))))) (q (q (q (q (q (w 0x814260811901b2 0xd402e81030aaa 0x324422b8aac817b 0x31a44e98b4f01ba) (w 0x111c05f82d9037a 0x3443e680130f56 0x128c3d540d1806a 0x19da068c0d101b3)) (q (w 0xbdc00980d1062a 0x1eaa068c8a7006a 0x2f406886210756 0x2f602e81030aaa) (w 0x155404680511225 0x13043e08c4b0186 0x1e7c1d584a30c42 0x168408180bd12ae))) (q (q (w 0x7c2aa820500ba 0xa00fc0af0086 0x8644fb82c1007a 0xc542eb86b3148a) (w 0x279c10c40038562 0x11e426280dd0c12 0x2a32028c31508ea 0x27dc06280d304b2)) (q (w 0x1acc4c583430432 0xdd43b9876b0d8e 0x155c2c387a5048a 0xc5410280b90a76) (w 0x2b7431587b080bb 0x5e426288fd0a26 0x27dc4e389e90d56 0xc543d5805d03e6)))) (q (q (q (w 0x125402182f70bde 0x281c3d48555003e 0x55202ec0350562 0x50405b83e505c6) (w 0xf4c6458339066e 0x18641e78477021a 0x1b2c23a86150a1e 0x174009862109d6)) (q (w 0x125402184c10f26 0xcec00f8a070f52 0xb0407a873080bb 0x29140018219057a) (w 0x23615880b90d66 0x5e40dc87691281 0x7bc01882af0266 0xac112827503b6))) (q (q (w 0x2ac08080170102 0x322c307847508ee 0xcec0098bb5166e 0x127416c85ed0562) (w 0xa4a018c555138a 0x2062cf8b6d0a6e 0x9142d183fb1271 0x2b6c59c83430652)) (q (w 0x1acc47e86bf0ee6 0x27dc4f486ab11e6 0x12cc040853b03e6 0x2a417b85ef097e) (w 0x81405c82850c66 0x17b401a82b10676 0xc542eb86010aaa 0x274c35684768153))))) (q (q (q (q (w 0x27a43e58179098a 0xbdc26085ef138e 0x2d6429d804303e6 0x12742aa82d90562) (w 0x13fa055c031062a 0x5643b480bf0286 0x291400182bd0582 0x11dc26286090ee6)) (q (w 0xac0ed836d0202 0x16cc02885370446 0x2a431580ab0b0e 0xe540188601062a) (w 0xb6424e85ed138a 0x155401a82b100ba 0xcec012801f08ba 0xbdc4de88b88007))) (q (q (w 0x18243b98a45057a 0xdb40808477098a 0x14dc111802b03b6 0x161c2d980510722) (w 0xae18a82b108fe 0xbdc4fb8457136d 0x2d6429d804303e6 0xe54054862b0056)) (q (w 0x155416c85ed138a 0xae23f80350562 0x15543b38b590f51 0x5e44e8405d803e) (w 0x10d422b8b7f142a 0x1ea4315809f072a 0xac42aa805d16d2 0x1ecc01a82f7062a)))) (q (q (q (w 0x94001802b08fe 0x252202ec01f0676 0x161c1228773148a 0x1ecc17b85ef00ba) (w 0xc01580350562 0x17600f833b004a 0x1ecc17b84570ced 0xc54015805d0f62)) (q (w 0xd419d8025003e 0x87c07640258006 0x155c27a8b7f07c2 0xd401889c10722) (w 0x2bfc001847f176a 0x155400f80250026 0x1e4c0e085168057 0xd3c26084111572))) (q (q (w 0x13ac3d287ab06ea 0xac3d483d30c42 0x1ec417b8b370b0e 0x4c0188bb50f66) (w 0xc23f8035004a 0x1ea2001c01f0aaa 0xc3cf8071140e 0x94c03a4025803e)) (q (w 0x255c00f8025093a 0xa12015c2050006 0x12e449940318102 0x24dc5ac802b0062) (w 0xe54102800312ae 0x7c2aa8025093a 0x136c22985308057 0x11da02ec5450ade))))))) (q (q (q (q (q (q (w 0x274c262870d0202 0x130462587c113d2 0xc942f7853b03e6 0x18843f080130062) (w 0x255c4318b490d92 0x27140018205126e 0xd4158849d072a 0x9401580430aaa)) (q (w 0x1ab40964075803e 0x1f2c6088c4513a6 0x10c03a80710982 0x9424e89c50056) (w 0x155400f800312ae 0x20140c64003840a 0x4cc11d805505d6 0x1ca405f868b148a))) (q (q (w 0x7e0f18c4300f2 0x15a407880d30f5d 0x27d41658bc51036 0xac405c86b3148a) (w 0x41c00b402583c6 0xeb41c2890508f2 0xc9403380250dba 0x10dc009878d0bae)) (q (w 0x2dbc5e384eb0822 0x1fc44e88b19083e 0x130400f88c70fa6 0x94c5a4862f06ea) (w 0x1a8401a82b10392 0x162406d401785ae 0x23f43a089bf0b4e 0x15bc3b5876f0c26)))) (q (q (q (w 0x20e441b883d11c2 0x962f780b90fba 0x1f9c238891511c1 0xd45a480170096) (w 0x190a00bcbad0a86 0xb2c0f083c301e2 0x1acc34582150b12 0x1dcc033868703f2)) (q (w 0x23843c58ab10c26 0x22643f6869b064a 0x9400b88c1117a 0xac400985d70bde) (w 0x131427584e30822 0x2dbc5e380350a86 0x2e43178bad1692 0x5e16b8253105a))) (q (q (w 0x1d44356807b0f11 0x2fc22b8ba10266 0xdd42b782b100f2 0x22dc3e5884d0a92) (w 0x5c4588835112e 0x130425f84b31822 0xc16b882d04a6 0x16c0eb8278802f)) (q (w 0x15a43d78a811406 0x1ca43458a451036 0x1e456680c501a6 0xdd415880b90ade) (w 0x1462012c54903c6 0x943d889cb14a6 0x13043c981c313a2 0x16a401a87a50f56))))) (q (q (q (q (w 0x1eb43cd87a90c5e 0x1ea200bc003002e 0x5e00b849d092a 0x1b343e5807d0fd5) (w 0xd400984c107ae 0xb5c408862d176a 0x1d601280348057 0x22dc03dc8b3106a)) (q (w 0x229400187a90056 0x22c4496847f002e 0x1ee03d88b08057 0x276462280891741) (w 0x225c03b84c10f96 0xf5c54787eb00f6 0x22dc00b88a50006 0x1ea416b802b04a6))) (q (q (w 0x1faa03bc6230026 0x26ec3a18ba101fe 0x1f2c48a89d9188a 0x130423883931822) (w 0x26942a980351226 0x20d4311801300ee 0x22dc00b88a50006 0xb5c01588b104a6)) (q (w 0x9444b40778f52 0x1dc2f68553006a 0xac12988b1116e 0x1ea4459883505ae) (w 0xdd400f402b8006 0x206c2b48c60803f 0x1acc522806b0c9e 0x2e43ab80790e52)))) (q (q (q (w 0x17640f182b10ade 0x225444d845900ef 0xd415881c9003e 0x24431785ed0a86) (w 0x11941f7803e80f3 0x226c2598b6f098a 0x1cf422a84470bb2 0xde403c82b50dfa)) (q (w 0x7c44a889b00ee 0x17b42a180910ade 0x72431780350562 0x15454a877a803f) (w 0xbac49e87dd0366 0x1e0c15f80dd01f2 0x1be435586d5148a 0x2419d810f09b6))) (q (q (w 0x17641ba82b10b42 0x17436a403f8906 0x18bc4cf877b152a 0x20c41ba85a10012) (w 0x1f9432440798122 0x2a5c0478013040e 0x15403c87dd154a 0x2fc5ca8b4f0266)) (q (w 0x120c26087bd007e 0x72400f88311066 0x150c04885a10012 0x7e31780350bda) (w 0x1eb43cd80250f49 0x5c0488035003e 0x4a00fc0030056 0x15c3ca86e9151e)))))) (q (q (q (q (q (w 0x70c28c843316fe 0xe3c2d084c10f26 0x18bc2a98149163e 0x1dc3d284550006) (w 0x1e9c01a8547004a 0x7c16b89570f5a 0x7e01580170676 0x165c00884350a31)) (q (w 0xba419782030812 0x324366879500ae 0x2ed43c980130386 0x1ec426084830a9e) (w 0x18bc16b87990f4e 0xfe025839b0006 0x23c4e78027064d 0xe6c515899f04ea))) (q (q (w 0x9e02a8029017e 0x126c00989dd1755 0x1fc404780bb0d9a 0x4cc0138aa50226) (w 0x2b0405f8b95169e 0x293424181c90052 0x2445587b1107a 0xc317803f146e)) (q (w 0x7c01a804b0736 0x1f200fc02b002e 0x4c36687950bca 0xa461d81c3176a) (w 0x1e6c23f862f006a 0x128c3d387990006 0x9c03a87b0804f 0x128c49687ad0f36)))) (q (q (q (w 0xc0158017003e 0x16744728be2803f 0x102c26a8232804f 0x291425f88ef122a) (w 0x1b7436a86d30d66 0x1f0c2a083850762 0xa2c033842704d2 0x2a5c3f6866b1456)) (q (w 0x99401380130bde 0x2e417583050de2 0x1f342ec85a10012 0x111c24182b10982) (w 0x52c2108280804f 0x118c46f403f8172 0x1b543b582cb0762 0x19c213803f0d56))) (q (q (w 0x17bc54b87c30cd6 0xac426085d9117a 0xf3202bc4470906 0x2b2c3f68b9d098a) (w 0xc2413a80570026 0x1f34013835906be 0x154c44c80350982 0x20dc16b81c90a86)) (q (w 0x3643d588a702b6 0x18bc00b85a10012 0x5e00f80030056 0x5c3d586bd1181) (w 0x5e021802b003e 0x1ecc00b81270f3d 0x2a6c1738342803f 0x104421f8775050e))))) (q (q (q (q (w 0x125c00d810e804f 0x253c39086ff13c2 0x1dac3b683c30d16 0x2cbc4a583870ee6) (w 0x9c28a84c50b56 0x130425987930356 0xdd448e8795097e 0x125449687a70a92)) (q (w 0x18ac3d680b908fe 0x6e2f783150f52 0x18ac2a782db0bd9 0xae5da8012804f) (w 0x153c00f80270036 0x1ea43cf80030f36 0x6e3d587b3002e 0x1eac00d80d50f61))) (q (q (w 0xc3cd879f0f66 0x15bc3a8401b802e 0x10d421b886b0efe 0x146420184e7158e) (w 0x217c50784830a26 0x7e25188650362 0x144c28c84e706ad 0x128c0d8801f0942)) (q (w 0x321c489401f9056 0xde4348822115ae 0x1dc17e88ef06f6 0x2e42a387c508e2) (w 0x154c22380130bae 0x20ac433803510ca 0x9e43588610946 0x9c42f807510c9)))) (q (q (q (w 0x218400f862b10d6 0x10c5a4882b10ce 0xc8c19288630fc2 0x7e0098315063e) (w 0x17ea02bc1b10e25 0x283c24187010db2 0x10dc3bf885f156a 0x1764262882b0866)) (q (w 0x3e428c84eb10c2 0x2b1c0be84eb10c2 0x128c5da886b0c42 0x1d62cd8b8480cf) (w 0x312c03bc4c10085 0x2c402b87e100ce 0x15e31080750946 0x1fc403acb710085))) (q (q (w 0x186427987ed0fba 0x2ed402b8313006a 0xd202bc3090c42 0x2ed445b88b100ea) (w 0x15c03ac863106a 0xc00b801b003e 0x15e5da88b6803f 0x1d6001801700e9)) (q (w 0x1e600b812710c5 0xa2403c83351161 0x5c4318003106a 0x15ea03cc0750026) (w 0x1cb41158277043a 0xf7c1fd86931272 0x17fc59786050952 0x1b43b2877300f7)))))))) (q (q (q (q (q (q (q (w 0x7c05c80350562 0x175c00188351166 0x4c00b88630bde 0x218c093807900ea) (w 0x7e46304075802e 0x1d603a804280f3 0x1ea040cb8b0f99 0x1b43b2877315b6)) (q (w 0xac405c85d70bde 0x12ac170407b85ee 0x2261fd81691272 0xf4c3998ba9113d) (w 0x23042e085d91156 0x2465d58ac0811f 0x13ac2798a9f1155 0x1c9404782cb0122))) (q (q (w 0x269c34e86a311e6 0xbdc15888c103c6 0x1ec0098bb50c42 0x1d4251801f0086) (w 0x1acc106408f8036 0x139c3b988330fba 0x13146138b2f09c6 0x1e842018513086a)) (q (w 0x4c260896b037a 0x20f4364862b176a 0x1d402184a3011e 0x23e01a80030036) (w 0x27dc2c481f91635 0x23cc4bd8b2f048a 0x1d943b980b30ac2 0x291c04d86bf0d82)))) (q (q (q (w 0x2e414487f900da 0x19dc15885ef0bae 0x2b7441b406d85ee 0x246021803505ee) (w 0x27dc15e8c5b0041 0x1acc52289150432 0x1b404887650eb2 0xd415882f70cee)) (q (w 0x23c05c85d70bde 0x86001801f0086 0x7f441984eb0a25 0x286c3b2827d02f2) (w 0xbdc05c89ff0136 0x15c2036c56f1072 0xaf415f827d007a 0xd0c43489f50596))) (q (q (w 0x2e436386b3148a 0x3a201ec2f70562 0x144c28c840309ca 0x6f42cc4091838e) (w 0x1dec35a88310dd2 0x17cc01e87470122 0x20e441b806d0b7e 0x128c31080350b42)) (q (w 0xda4229875a807b 0x7e405986430f5e 0x78405c89f50596 0x206c17b82bf057a) (w 0x1b647982b112f6 0x13ac28981bd0101 0x25ec03685d9114e 0x1f1435f86c1117a))))) (q (q (q (q (w 0xac417b803d0ff2 0x840098621006a 0xc00f8043011e 0x8600d80750946) (w 0xbfc01ecc4b02f9 0x14ac3948a450476 0x21942b7854703c6 0x18845da84eb10d6)) (q (w 0x175c2ec801310c2 0x1f82036c2b10b82 0x13bc27284f300ce 0xf63108c4b007a) (w 0x8400d80750982 0x11c2033c003002e 0x2bc40134081922a 0x219c012885f0aa6))) (q (q (w 0x20ac3e282f10b42 0x2043028c5b0b0e 0x1b400f80670026 0x1d400180211056) (w 0x1612012c0170036 0x9e02982030462 0x2f1440d856900f1 0x1acc522888313ea)) (q (w 0x14e0f182b10172 0x13142608c4b0a25 0x161c02987730c1a 0x18ac5da8013004e) (w 0x94435854f0d92 0x1b443384a3003e 0x1d400180211056 0x8443280170036)))) (q (q (q (w 0xbfc5cd401f802e 0x151c01e81e30a56 0x2ed443588650ade 0x7c2e385ef0026) (w 0x20ac00d80750562 0xd400180170042 0x5e00b802110da 0x7e436801b8972)) (q (w 0x2aba010c0990025 0x40440981330066 0x1f545d080fb0376 0xa453c84bb017e) (w 0x234c45080a7137a 0x127446181e304a6 0x6c41f803505ae 0x24c00b8003105a))) (q (q (w 0x1eca00fc01b003e 0x8200fc01f0036 0x153c00f8017062a 0x9600d88c28043) (w 0x314013c06b0119 0x26f45d480290e52 0xac445085491196 0x1dca019c5d703c6)) (q (w 0x171c0628605004e 0x232c4de80330052 0x78c15888a10a92 0x153c5ac85870bae) (w 0x8400f8bb50026 0x5c001883f004a 0xa2010c45d0036 0x9e45080bf137a)))))) (q (q (q (q (q (w 0x6c04980210069 0xce00d80928043 0x8744e481f5185d 0x4143f983130316) (w 0x1e3c0dc812b01ba 0x33402a805b0c82 0xa440980c501a6 0x9c01989bd06ea)) (q (w 0x234c14489530faa 0x152415881e30042 0x20fc46588a1006a 0xc00f80170172) (w 0x24a00bc0250036 0x1ecc00d8017093a 0x20b404940178036 0x5c00d8003003f))) (q (q (w 0x5e4cb802c8007 0xef200dc0ef1651 0x1b9a010c393008e 0x12e401b40118022) (w 0x13c4534025906a 0x4600a8010804f 0x4200ac1c10341 0x70400a89d115de)) (q (w 0x10541f783a88053 0x20da016c73d0daa 0xce399883d0a8a 0x1324527858910e9) (w 0xf64f38244806f 0x2282015c3150055 0x2982023c0930932 0xaac41a404f830a)))) (q (q (q (w 0x29fc0d3880e80a7 0x3ac31e81d500b7 0x2e447c803701c2 0x12dc21185d70562) (w 0x16a01bc0cf0962 0x2842d3405b80c2 0x1a442c4857303ce 0x1ac43034061949e)) (q (w 0x2a1408e866500b2 0x16c030867d13d6 0x12c401b831f0646 0x175c15880b9096e) (w 0xde2a28423019e 0x181c225896f0d55 0x2e433e89eb0c7a 0x19e1b1897e80c3))) (q (q (w 0x27ac030865f12bd 0xc8c11786910ad6 0x175c15880b9063e 0xeca035c1e7019e) (w 0x3ac02c890f13f6 0x134442e844880db 0x253c39087731286 0x26fa03ac6ab0d66)) (q (w 0x45c5bb83b30dae 0x1d455482cb13ea 0x175c05c806b00da 0x19c01b84230976) (w 0x7a415880cf0a8a 0x163c43a403780ce 0x132452786910826 0x1ac4332812080d7))))) (q (q (q (q (w 0x27ac030821900b2 0x33c2eb82b10172 0x3ac5bb40618556 0x170c22582cb13ea) (w 0x1aac352898d1286 0xbb4185856b11da 0xaac06782b10172 0x16e065805a80db)) (q (w 0x1a7426285c90e3d 0x7a4407810b12fe 0x225a00cc2b10032 0x218a029c8b100a6) (w 0x1d645288b30272 0x1e601a8003015e 0x154c54385b11641 0x2740a48b1e8103))) (q (q (w 0x154c29e826f0106 0xe0c0104083950e 0x2042224005800a 0x14f410f808b0bda) (w 0x2c7c5438b21080a 0x432010c553000a 0x1e44aa847509ee 0x8458e80070016)) (q (w 0x2a1c59084050106 0x141cd8003022a 0xe6c03c40058aa6 0x97c01c88cc800f) (w 0x29144878121178a 0xbc438286b30cce 0x1c9c23586b705fa 0x3bc0678447090a)))) (q (q (q (w 0x229445988b10bb2 0x24c005c4b90562 0xd4010c3850722 0x8400240398006) (w 0x4a002c003006a 0x17b418a80218c1e 0x123402a821f1586 0x11d422881f301ba)) (q (w 0x1c2ab89550722 0x66c002855316b2 0x7c001804310da 0x2d64311803080f3) (w 0x7c16a809d0063 0x10c03c804b0b42 0x141e285530736 0x2742d08030803f))) (q (q (w 0x154c1cd804b05aa 0xf1a018c005078a 0x2145da84ff0212 0x1144076847503b2) (w 0x1c2ab89550722 0x141e483c50eaa 0x87c22840798062 0x1400380818aae)) (q (w 0x862003c0790062 0xd2018c5ef007a 0xc003839b00ea 0xe601c8082807b) (w 0xf600283c5007a 0x218c23a80510041 0x2bc404185ed0b0e 0xd401e83910102))))))) (q (q (q (q (q (q (w 0x1c00283c50aa6 0xc4168074800f 0x1e003839b006a 0x1c00283c50071) (w 0x2c9a002c01f0972 0xbc44fe8ad70ee2 0x95c393846b05fa 0x244c07e8587070a)) (q (w 0xd415880b90bba 0x111c002800d0aa6 0xc24280ef0bb2 0x168443384bf0026) (w 0x23da003c005001a 0x1ba40bc88bf08fa 0x33c2d080070c42 0x121400280ef0bb2))) (q (q (w 0x1462003c0350006 0x10e40098a8f0fa2 0x1c4358bb50c56 0xc43084850982) (w 0xa003c005001a 0x3418a82f70b1a 0x18ac088401f806a 0xc00f88ab11da)) (q (w 0x3401a82f70aa6 0x4e4455401f800a 0x7c0098bb5118e 0x7e1cd80350006) (w 0x111c2b38565172d 0x176415880cf0272 0xc545e180128043 0x8400140398612)))) (q (q (q (w 0x3401a82f70736 0x19dc0094021800a 0x1fa43c380390092 0x25ec36082e5001e) (w 0x7c01080cf11da 0xc01a800705ee 0x245a003c005001a 0x23b434e88f306e2)) (q (w 0x3e24282b10e4e 0x176c10f87670509 0x2c74416853d072a 0x1c1c88879002e) (w 0x1602003c0050aa6 0x5e0e1805f00fe 0x299c28c843b0f0d 0x151c2b782b50d06))) (q (q (w 0x229c41986fb019e 0x2db4139835a803f 0x121439385dd05d6 0x7c07782b1088e) (w 0xd400985d7002e 0x16842d4800d0006 0xe3c1c2839b0096 0x18bc2db8149163e)) (q (w 0x5e2a98005000e 0x12c2d081c30dd1 0x1304006401f8736 0x15fc5e2400d800a) (w 0x1f3422384850bb2 0x28c400687c90f7a 0x5c314801b003e 0x16a40a48b1f070a))))) (q (q (q (q (w 0xac400280070b6e 0x162a98003006a 0x22cc4bf83dd0719 0x12e4223864f0952) (w 0x23cc06782b101ae 0x2b4521869d11de 0x126424f847f0006 0x78c1cd8005008e)) (q (w 0x296c2354007806a 0x7cc002847f0aa6 0x3600180ef0bb2 0xe2c0f382f11199) (w 0x97c33d855d0582 0x1acc5228bd30c0e 0xac405c800d0e0a 0xd41cd8005008e))) (q (q (w 0xc07785d9000e 0x127c0058002800f 0xe6c00280470932 0x113437e400b806a) (w 0x2c020800d000e 0x127c05640078bb2 0xe6c00280470932 0x48425f803a801b)) (q (w 0x176406784a9089a 0x1ac433289fd01de 0x1c16685830d56 0x342ec80ef0016) (w 0x11fc00180350562 0x1e1cd8005008e 0x1e00384470019 0x14023849f02e1)))) (q (q (q (w 0x292002c0070736 0x20fc3c7855505aa 0xc02a806900ca 0x1da003c0051142) (w 0xbcc035400b8976 0x2dec25884b705da 0x16c05c831500c2 0x3615884910336)) (q (w 0x230c1558b69107d 0xc01a80051142 0x7544a78a74802f 0x27ac08f811d0cbe) (w 0x2ebc13e806d0d22 0x151406f804d0ae6 0x161c2ca88d30846 0x3402d8013002e))) (q (q (w 0xac405c886d0336 0x33c45084911196 0x29e446180350006 0x76c003400d800a) (w 0x39c0c28067023a 0x234c27d84230a8a 0xac43008623176a 0x1445080cf0922)) (q (w 0x1f2003c003006a 0xda00bc1a90c5a 0x1fcc00b88d30a8a 0xb540038013009e) (w 0xaac41f800d0676 0x208c15888c314f2 0x1445084911196 0x1f5401a8003019e)))))) (q (q (q (q (q (w 0x8a003c00b0972 0x8c40ff829103e2 0x188c16a8c22801b 0x299c0148784802f) (w 0x22640f182b50d06 0x16844188733147a 0x12c24a862f0b6e 0xc01a88970f8e)) (q (w 0x1fb200fc043000a 0x4a010c0e70f02 0x29dc3f684eb1566 0xd8432e88f30f02) (w 0xc01a82ab0042 0x860e184950c5e 0x39c0c080330239 0x29ac3bd8411086a))) (q (q (w 0x1e0400a851901ee 0x8e41b8375091e 0x8401186a1184d 0xd400281c313a2) (w 0x8631784950006 0x14c01080f30f79 0xc067801f000a 0x22a45274021806a)) (q (w 0x1aac01681e703d2 0x17403384bf0966 0x22dc2eb85450ade 0x2e4311862d0026) (w 0xd406780430562 0xdd44598003091e 0xce1508b128047 0x4c5da805d116d)))) (q (q (q (w 0x6040908a610cbe 0x39c019878900ca 0x1bc401185210fd6 0xfc400687cb1162) (w 0x842aa807105aa 0x33c00f848f0086 0x91200fc003006a 0x12fc19485790112)) (q (w 0x175c2f78021965e 0x2ed43b2802b0026 0x1a7452286c10ed6 0x25c476856b0fa6) (w 0x1f043e787cd05ee 0xc15880b90f8e 0x144a011c035000a 0x175c18a861f02f2))) (q (q (w 0x5e453087d08067 0xcc42f848f0a26 0x1daa019c47701ba 0x1f9c17b89630ad6) (w 0x13b403987e10fda 0x18ac2f78033098a 0x125400280350006 0x19bc0d181248067)) (q (w 0x1a341e18ab316be 0x197c36a84bf0966 0x15bc02e802d0d56 0x21ac507848f0a8a) (w 0x2e442f886710ca 0x3ac036828e805b 0x2aa435d85790032 0x1fc424783750432))))) (q (q (q (q (w 0x1ec47989150eca 0x65c0c1889f1182 0x21cc33b869d148a 0xac406788ed16f6) (w 0xbdc00485ef0bae 0xc019802d062a 0x7c01a8043000a 0xbdc5bd4019892a)) (q (w 0xdd42a28062805b 0x21ac3f0877f091e 0x5e4016885f10ca 0x1b2c28980290612) (w 0x18842758bb50c32 0xd415880190026 0x8c24a80050006 0x22da00cc043003e))) (q (q (w 0x10c0018035012e 0x8e4318005112e 0x1b043b587650041 0x23b42b5869d148a) (w 0x17bc18a80230b42 0xac405c80130bae 0x22cc00288970006 0xd443182f71162)) (q (w 0x25c02b40218086 0x22c400288970006 0x218c0108043006a 0x2c003801f0032) (w 0x6c2a2816e800f 0xa8c29087871156 0x340bb86f10542 0xdd4419855505aa)))) (q (q (q (w 0x1f2440688a7004e 0xd4067862f0016 0x1c44a8003091e 0x1814009400b800a) (w 0xac2dd86250b0e 0x155431582a5087e 0x20cc45585c30b92 0x229c01380971286)) (q (w 0x19944c689930f0e 0x23b434e86a5122a 0x225400180cf091e 0x2c43082f7000a) (w 0x2e00388ad006a 0x1c00589b91149 0x17fc4a3838a800f 0x197402086508017))) (q (q (w 0x3ac02c81231402 0x16bc12e86948033 0x1d04375883b0b4e 0x1aac357897b11fa) (w 0x2a0c32f401b8ade 0x48c17e82f10f5e 0x78c3e2864701c6 0x151407780b900d2)) (q (w 0x7e158848900b6 0x138400986550fdd 0x70c31782d5002e 0xbdc17f88670f9e) (w 0x86003803505d6 0x199c166881516ed 0x2c3b280c10d66 0x22cc41c802115b6))))))))) (q (q (q (q (q (q (w 0xac405c8567045a 0x122401a80ef0bb2 0xd32011c003000e 0x181c355801b074a) (w 0x1642ae86410cf6 0x15bc05c8123023e 0x9e158805b0a8a 0xdcc2e485f10639)) (q (w 0x23f41a686eb13fe 0x2e432f865d12f6 0xa62a284890ade 0xa408f80c1004d) (w 0x7c24480ef0bb2 0xb3412f88cc804f 0x23dc08f865d11e6 0x615880010182))) (q (q (w 0x182c42e841501b5 0x2ddc1c4837d0032 0xb341b2825f0952 0x23f447988ef17a6) (w 0x2e432f865d0e42 0x15142b780ef0bb2 0x7c158848900b6 0x6c3908a1c8033)) (q (w 0x190433d86070d56 0x47c02c82bb0aba 0xbc400080190246 0x7c011802705fa) (w 0x12242a2805b0972 0x3bc2ec82b10172 0x16840048003000e 0xc0a000c56f006a)))) (q (q (q (w 0xd4067890111ea 0x6600380050006 0x6200dc00508d1 0x1444c40018002) (w 0x1bc00340198002 0x47c0d3838a803f 0x1c0778035019e 0x19543f640238006)) (q (w 0x18bc14c84e10026 0xbfc43287cd05aa 0x22c401182eb05ee 0x1684004801f106e) (w 0x642448001006a 0x4da011c003000e 0x158c22780b502ba 0x19a402281e1039a))) (q (q (w 0x2e434886951556 0x7d45e988ef0912 0x3bc2ec88f3059a 0xbc447540278562) (w 0x206c45e8027804e 0x197c32e897b0d52 0x122401180690246 0x3bc15880010032)) (q (w 0x601a8003000e 0x19744bd881b004d 0x1aa200cc2b10cbe 0xd82011c0c70cea) (w 0x122403480230032 0xc45e82b101de 0x138200cc035000e 0xb54006862f0de2))))) (q (q (q (q (w 0x168c4eb400d8aaa 0xbdc52385910062 0x5aa011c5ef01de 0x1fb40118865001a) (w 0x1c00180350caa 0x2192011c5a10012 0x23b417582f7002e 0x4c0678ac50d4a)) (q (w 0x2e441b88b10046 0xd400480ef0bb2 0x122400c88bd02f2 0x16840008003000e) (w 0x22cc00e4017803e 0x6600b8545000e 0x2b1435586a50f05 0x2e406784470a62))) (q (q (w 0x7624480ef0bb2 0x12fc25982fd0639 0x111c4a1800f0dde 0x8e24480b9019e) (w 0x5c01a80070006 0x9c010800e804f 0x12242d08009006a 0x7c00c8003000e)) (q (w 0xc2818022801f 0x20e400b8007006a 0x141404a4019801e 0x3c00c88350846) (w 0x15bc00080070006 0xd2007c0170a8a 0x6600b8003012e 0x2456585eb0d95)))) (q (q (q (w 0x17ac00e40218c5e 0x20e400380350006 0x4200ec62f0aaa 0x54289840309ca) (w 0x843ee81810ef6 0x7431780030b42 0x3c2aa80191056 0x5e400b856f0a8a)) (q (w 0x18a43ee40118002 0xc00887bd02f6 0x155400c882b0002 0x33c0054001801e) (w 0x1bba005c56f0bde 0x250c25f84b3063a 0x2c17e80cf088e 0x2e428180010026))) (q (q (w 0xc0038489006a 0x3c2aa8839002e 0x1c0078555004a 0xd400180170556) (w 0x1407280028003 0xa005c001000e 0x226c00380350272 0x1f9a007c0050002)) (q (w 0x103c00680130caa 0xb542db847f0b16 0x24003800f10be 0x1400588310b42) (w 0x24c000801b0002 0x1a000c00708ba 0x2adc2354009805e 0x199c37e898d0242)))))) (q (q (q (w 0x111c37286e10ba6 0x17641588565019e 0x1c244803501de 0xbf4466400b8006) (w 0xb34476831f0646 0x2b1435886a517a6 0x2e4043812100b2 0xd407785d90562)) (q (w 0x2c00180070912 0xd406780090bde 0xfa006c0130006 0x111c4a18bc909b2) (w 0x19744a788ef019e 0x176401a800d0cbe 0x2c001848901de 0x1c00480130bde))) (q (q (w 0x12c09c885e8017 0xd4001800b1136 0x2e0008007000a 0xb5414c400d976a) (w 0x1a9447682f710d6 0x33c0518ac5107a 0x3446388b71582 0x3bc2ec80b9003e)) (q (w 0x240008003000e 0xe0058617006a 0x2c0018bb5113d 0x50002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z972 115),(R u101 Z1985 101),Z3211⟩,⟨⟨Z181,Z4091,Z181,Z181⟩,Z1195,(R u42 Z2224 42),Z3508⟩,⟨Z542,Z1524,Z2434,Z3721⟩,⟨Z782,(R (R Z1762 u106 106) u114 114),(R (R Z2801 u114 114) u126 126),Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4013 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,Z2025,(R u124 Z3296 124)⟩,⟨⟨(R Z349 u69 69),(R Z4112 u126 126),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1225,Z2267,Z3566⟩,⟨(R Z589 u28 28),Z1569,Z2548,Z3776⟩,⟨Z799,Z1828,Z2859,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4033,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2059,Z3325⟩,⟨⟨Z462,(R Z4144 u114 114),Z462,Z462⟩,(R (R Z1312 u28 28) u58 58),(R u46 (R u42 Z2348 42) 46),Z3615⟩,⟨Z650,(R Z1627 u28 28),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3829⟩,⟨Z818,Z1870,(R u57 Z2920 57),Z3946⟩⟩,⟨⟨⟨Z156,Z4069,Z156,Z156⟩,(R u21 Z1142 21),Z2187,Z3434⟩,⟨(R u27 Z515 27),Z1470,Z2406,Z3663⟩,⟨Z751,Z1659,(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨Z897,(R u101 Z1932 101),(R u124 (R u122 Z3092 122) 124),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,(R u101 Z1996 101),(R Z3235 u64 64)⟩,⟨⟨Z185,Z4095,Z185,Z185⟩,Z1200,Z2232,Z3514⟩,⟨Z551,Z1553,Z2469,Z3749⟩,⟨Z786,Z1774,Z2814,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4017 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,Z2031,Z3300⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,Z1229,(R u46 (R u37 Z2278 37) 46),Z3572⟩,⟨Z612,Z1577,(R Z2562 u58 58),Z3783⟩,⟨Z806,Z1839,(R Z2881 u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4038 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u57 (R u42 Z2070 42) 57),Z3333⟩,⟨⟨(R u42 Z472 42),Z4155,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R u27 Z1363 27) u28 28),Z2385,Z3620⟩,⟨(R Z666 u69 69),(R (R Z1631 u28 28) u64 64),Z2663,Z3833⟩,⟨Z822,(R u101 Z1891 101),(R u57 Z2924 57),Z3951⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,(R u85 Z1159 85),Z2193,Z3447⟩,⟨Z519,(R (R Z1496 u89 89) u125 125),Z2413,Z3670⟩,⟨Z761,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨Z903,(R u101 Z1941 101),(R u124 Z3097 124),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),Z2011,Z3246⟩,⟨⟨Z284,Z4101,Z284,Z284⟩,Z1213,Z2241,Z3521⟩,⟨(R Z563 u91 91),(R u27 Z1558 27),(R Z2483 u110 110),Z3759⟩,⟨Z791,(R u115 Z1799 115),(R Z2829 u51 51),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z2046,Z3310⟩,⟨⟨Z406,(R Z4133 u114 114),Z406,Z406⟩,(R u57 (R u27 Z1239 27) 57),(R u46 (R u42 Z2330 42) 46),Z3578⟩,⟨Z616,Z1588,(R Z2567 u58 58),Z3820⟩,⟨Z810,Z1843,Z2893,Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4044 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u46 (R u42 Z2122 42) 46),Z3341⟩,⟨⟨(R u42 Z478 42),Z4161,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u27 Z1367 27),Z2390,Z3651⟩,⟨(R Z720 u110 110),Z1640,(R u115 Z2680 115),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R u57 Z2928 57),Z3956⟩⟩,⟨⟨⟨Z173,Z4079,Z173,Z173⟩,(R u85 Z1169 85),Z2201,Z3471⟩,⟨(R u27 Z524 27),Z1507,Z2417,Z3708⟩,⟨Z771,(R u42 Z1723 42),Z2765,Z3885⟩,⟨(R (R Z934 u90 90) u114 114),(R u37 Z1960 37),(R u57 Z3111 57),Z3977⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z1020,Z2019,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z296 u69 69),(R Z4106 u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,(R u124 Z2257 124),Z3545⟩,⟨Z576,Z1562,(R Z2487 u110 110),Z3769⟩,⟨Z795,Z1813,(R u115 Z2839 115),Z3921⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),Z2054,Z3319⟩,⟨⟨(R u65 Z437 65),(R Z4139 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 (R u27 Z1251 27) 57),(R u46 (R u42 Z2341 42) 46),Z3602⟩,⟨(R Z643 u5 5),(R Z1601 u91 91),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3825⟩,⟨Z814,Z1865,Z2908,Z3941⟩⟩,⟨⟨⟨Z150,(R Z4049 u90 90),Z150,Z150⟩,(R u21 Z1130 21),(R u46 (R u42 Z2135 42) 46),Z3401⟩,⟨(R (R Z509 u90 90) u106 106),(R u124 Z1440 124),Z2399,Z3656⟩,⟨Z724,Z1655,(R u124 Z2690 124),Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,(R u57 (R u27 Z3015 27) 57),Z3961⟩⟩,⟨⟨⟨Z177,Z4085,Z177,Z177⟩,Z1189,(R (R Z2220 u105 105) u123 123),Z3495⟩,⟨(R u27 Z531 27),Z1515,Z2424,Z3715⟩,⟨Z777,(R u42 Z1729 42),Z2771,Z3899⟩,⟨(R u27 Z944 27),(R u37 Z1971 37),Z3167,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z983 u91 91),(R u101 Z1986 101),(R Z3232 u64 64)⟩,⟨⟨Z182,Z4092,Z182,Z182⟩,Z1196,(R u42 Z2225 42),Z3509⟩,⟨Z543,Z1529,Z2435,Z3722⟩,⟨Z783,(R (R Z1763 u106 106) u114 114),(R Z2803 u126 126),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1037,Z2028,(R u124 Z3297 124)⟩,⟨⟨(R Z352 u69 69),Z4113,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1226,(R u124 Z2268 124),Z3568⟩,⟨(R Z590 u28 28),(R u27 Z1571 27),Z2551,Z3778⟩,⟨Z801,Z1830,Z2863,Z3927⟩⟩,⟨⟨⟨Z113,(R Z4035 u90 90),Z113,Z113⟩,Z1076,Z2060,Z3327⟩,⟨⟨(R u42 Z463 42),(R (R Z4146 u114 114) u126 126),(R u42 Z463 42),(R u42 Z463 42)⟩,(R (R Z1314 u28 28) u58 58),(R u46 Z2353 46),Z3616⟩,⟨Z651,(R (R Z1628 u28 28) u64 64),Z2647,Z3830⟩,⟨Z819,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z3947⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,(R u21 Z1144 21),Z2188,Z3436⟩,⟨Z516,(R u85 Z1475 85),Z2409,Z3665⟩,⟨Z753,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨Z898,(R u101 Z1934 101),(R u124 (R u122 Z3093 122) 124),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,(R u101 Z1997 101),(R Z3236 u64 64)⟩,⟨⟨Z186,Z4096,Z186,Z186⟩,Z1201,(R u42 Z2234 42),Z3515⟩,⟨Z556,(R u27 Z1554 27),Z2471,Z3752⟩,⟨Z787,Z1783,Z2815,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4019,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z2033,(R u124 Z3307 124)⟩,⟨⟨Z402,Z4129,Z402,Z402⟩,Z1230,(R u37 Z2291 37),Z3574⟩,⟨Z613,Z1582,(R Z2563 u58 58),Z3799⟩,⟨Z807,Z1840,Z2882,(R Z3932 u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4040 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),(R u57 (R u42 Z2074 42) 57),Z3335⟩,⟨⟨Z473,(R Z4158 u126 126),Z473,Z473⟩,(R (R u27 Z1364 27) u28 28),Z2387,Z3632⟩,⟨(R Z668 u69 69),(R (R Z1632 u28 28) u64 64),Z2666,Z3835⟩,⟨Z823,(R u101 Z1892 101),(R u57 Z2925 57),Z3952⟩⟩,⟨⟨⟨Z162,Z4075,Z162,Z162⟩,(R u85 Z1166 85),Z2194,Z3463⟩,⟨(R u27 Z520 27),Z1500,Z2414,Z3680⟩,⟨Z762,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨Z904,(R Z1957 u110 110),(R u124 Z3098 124),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4001 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1014 u28 28),Z2016,Z3257⟩,⟨⟨Z287,Z4102,Z287,Z287⟩,Z1216,Z2254,Z3522⟩,⟨(R Z564 u91 91),(R u27 Z1559 27),(R Z2484 u110 110),Z3760⟩,⟨Z792,(R u115 Z1801 115),(R Z2832 u51 51),Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2048,(R Z3314 u126 126)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u46 (R u42 Z2335 42) 46),Z3579⟩,⟨Z617,Z1589,(R u115 Z2626 115),Z3821⟩,⟨Z811,Z1844,Z2894,(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u46 (R u42 Z2124 42) 46),Z3345⟩,⟨⟨(R u42 Z479 42),(R Z4163 u126 126),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1437,Z2392,Z3652⟩,⟨(R Z721 u110 110),Z1641,(R u124 (R u115 Z2681 115) 124),Z3861⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R (R u57 Z2929 57) u58 58),Z3957⟩⟩,⟨⟨⟨Z174,Z4080,Z174,Z174⟩,(R u85 Z1170 85),Z2214,Z3475⟩,⟨(R u27 Z528 27),Z1511,Z2418,Z3710⟩,⟨Z772,Z1724,Z2766,Z3886⟩,⟨Z936,(R u37 Z1961 37),(R u57 Z3112 57),(R Z3979 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1021,Z2021,(R Z3262 u123 123)⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,Z1222,Z2258,Z3547⟩,⟨(R Z586 u28 28),Z1563,(R Z2511 u51 51),Z3773⟩,⟨Z796,Z1818,(R u115 Z2849 115),Z3922⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),Z2055,Z3321⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,(R u46 (R u42 Z2342 42) 46),Z3610⟩,⟨Z645,Z1606,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3826⟩,⟨Z815,Z1867,Z2910,Z3942⟩⟩,⟨⟨⟨Z151,Z4065,Z151,Z151⟩,(R u21 Z1131 21),(R (R u42 Z2141 42) u58 58),Z3427⟩,⟨(R (R Z510 u90 90) u106 106),(R (R Z1441 u90 90) u91 91),Z2400,Z3658⟩,⟨Z734,Z1656,(R u124 Z2691 124),Z3874⟩,⟨Z883,(R u46 (R u37 Z1907 37) 46),(R u124 (R u122 Z3089 122) 124),Z3962⟩⟩,⟨⟨⟨Z178,Z4086,Z178,Z178⟩,Z1190,(R Z2221 u123 123),Z3500⟩,⟨(R u27 Z532 27),Z1516,Z2427,Z3716⟩,⟨Z778,(R u42 Z1732 42),Z2776,Z3900⟩,⟨(R u27 Z953 27),(R u37 Z1972 37),(R u46 Z3168 46),(R Z3983 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u101 Z1987 101),(R Z3233 u64 64)⟩,⟨⟨Z183,Z4093,Z183,Z183⟩,Z1197,(R u42 Z2227 42),Z3510⟩,⟨Z545,Z1540,(R u46 Z2439 46),Z3724⟩,⟨Z784,Z1765,(R (R Z2804 u114 114) u126 126),Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,Z2029,Z3298⟩,⟨⟨Z372,Z4124,Z372,Z372⟩,Z1227,(R u124 Z2269 124),Z3569⟩,⟨(R Z591 u28 28),(R u27 Z1572 27),Z2557,Z3780⟩,⟨Z804,Z1831,Z2866,Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4036 u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),Z2061,Z3328⟩,⟨⟨(R u42 Z469 42),(R Z4147 u114 114),(R u42 Z469 42),(R u42 Z469 42)⟩,(R u27 Z1358 27),Z2382,Z3618⟩,⟨Z657,(R (R Z1629 u28 28) u64 64),Z2659,Z3831⟩,⟨Z820,(R u101 Z1889 101),(R u57 Z2922 57),Z3948⟩⟩,⟨⟨⟨Z159,(R Z4071 u114 114),Z159,Z159⟩,(R u85 Z1156 85),Z2191,Z3437⟩,⟨Z517,(R u85 Z1481 85),Z2411,Z3666⟩,⟨Z756,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨Z899,(R u101 Z1935 101),(R u124 (R u122 Z3094 122) 124),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1010 u28 28),(R u101 Z1998 101),Z3237⟩,⟨⟨Z187,(R Z4099 u126 126),Z187,Z187⟩,Z1202,(R u42 Z2236 42),Z3517⟩,⟨(R Z559 u91 91),Z1556,Z2481,Z3756⟩,⟨Z789,(R Z1788 u51 51),Z2816,Z3914⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1052 21),Z2042,(R u124 Z3308 124)⟩,⟨⟨Z404,(R Z4131 u126 126),Z404,Z404⟩,Z1231,(R u101 Z2317 101),Z3575⟩,⟨Z614,Z1583,(R Z2565 u58 58),Z3816⟩,⟨Z808,Z1841,(R Z2884 u64 64),Z3934⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4041 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),(R u57 Z2076 57),Z3337⟩,⟨⟨(R u42 Z474 42),(R Z4159 u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R u27 Z1365 27) u28 28),Z2388,Z3635⟩,⟨(R Z670 u69 69),Z1633,(R (R Z2672 u51 51) u60 60),Z3840⟩,⟨Z830,(R u101 Z1894 101),(R u57 Z2926 57),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z164,(R Z4077 u126 126),Z164,Z164⟩,(R u85 Z1167 85),Z2195,Z3467⟩,⟨Z521,Z1501,Z2415,Z3689⟩,⟨Z763,(R u101 (R u65 Z1698 65) 101),Z2753,Z3883⟩,⟨Z906,Z1958,(R u124 (R Z3103 u123 123) 124),(R Z3973 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4002 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1015 u28 28),Z2017,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,Z1217,(R u124 Z2255 124),Z3524⟩,⟨Z565,(R u27 Z1560 27),(R Z2485 u110 110),Z3762⟩,⟨Z793,(R u115 Z1808 115),(R u115 Z2837 115),Z3919⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u85 Z1064 85),Z2051,Z3317⟩,⟨⟨Z429,Z4136,Z429,Z429⟩,(R u57 Z1245 57),(R u46 (R u42 Z2336 42) 46),Z3589⟩,⟨Z618,Z1595,(R u115 Z2630 115),Z3823⟩,⟨Z812,Z1862,Z2906,Z3939⟩⟩,⟨⟨⟨Z141,(R Z4046 u90 90),Z141,Z141⟩,(R u85 Z1112 85),(R u46 (R u42 Z2128 42) 46),Z3352⟩,⟨⟨Z486,Z4164,Z486,Z486⟩,(R u124 Z1438 124),Z2394,Z3653⟩,⟨(R Z722 u110 110),Z1643,(R u124 (R u115 Z2682 115) 124),Z3866⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R u57 Z3011 57),(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,Z1182,(R (R Z2217 u105 105) u123 123),Z3488⟩,⟨(R u27 Z529 27),Z1512,Z2420,Z3712⟩,⟨Z773,(R u42 Z1726 42),Z2767,Z3895⟩,⟨(R u27 Z941 27),(R u37 Z1969 37),(R u57 Z3117 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4009,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,Z2023,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z331,Z4109,Z331,Z331⟩,Z1223,(R u124 Z2259 124),Z3563⟩,⟨Z587,(R u27 Z1565 27),Z2542,Z3774⟩,⟨Z797,Z1821,(R u115 Z2850 115),(R Z3923 u90 90)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),Z2056,Z3322⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4142 u114 114),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1310 u28 28) u58 58),(R u46 Z2345 46),Z3613⟩,⟨Z647,Z1609,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3827⟩,⟨Z816,Z1868,Z2911,Z3943⟩⟩,⟨⟨⟨Z154,Z4066,Z154,Z154⟩,(R u21 Z1133 21),Z2170,Z3432⟩,⟨Z512,Z1447,Z2401,Z3660⟩,⟨Z740,Z1657,Z2692,Z3875⟩,⟨Z894,(R u46 (R u37 Z1910 37) 46),(R u124 (R u122 Z3090 122) 124),Z3963⟩⟩,⟨⟨⟨Z179,(R Z4087 u114 114),Z179,Z179⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3501⟩,⟨Z534,Z1518,Z2429,Z3718⟩,⟨Z780,Z1735,Z2777,(R Z3901 u90 90)⟩,⟨(R Z959 u51 51),(R u37 Z1974 37),(R u46 Z3178 46),(R Z3984 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,(R u101 Z1995 101),(R Z3234 u64 64)⟩,⟨⟨Z184,Z4094,Z184,Z184⟩,Z1199,Z2230,Z3512⟩,⟨Z547,(R (R Z1548 u90 90) u126 126),(R Z2460 u64 64),Z3746⟩,⟨Z785,Z1770,Z2806,Z3908⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,Z2030,Z3299⟩,⟨⟨Z400,(R Z4125 u114 114),Z400,Z400⟩,Z1228,(R Z2271 u106 106),Z3570⟩,⟨Z597,Z1573,Z2560,Z3782⟩,⟨Z805,Z1837,(R Z2880 u64 64),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4037 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u57 (R u42 Z2067 42) 57),Z3331⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R (R u27 Z1362 27) u28 28),Z2383,Z3619⟩,⟨(R Z665 u69 69),(R Z1630 u64 64),Z2660,Z3832⟩,⟨Z821,(R u101 Z1890 101),(R u57 Z2923 57),Z3949⟩⟩,⟨⟨⟨Z160,Z4073,Z160,Z160⟩,(R u85 Z1157 85),Z2192,Z3439⟩,⟨(R u27 Z518 27),(R u85 Z1487 85),Z2412,Z3668⟩,⟨Z757,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨Z901,(R u101 Z1938 101),(R u124 Z3096 124),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1011 u28 28),(R u101 Z1999 101),Z3245⟩,⟨⟨Z190,(R Z4100 u126 126),Z190,Z190⟩,Z1205,(R u42 Z2238 42),Z3519⟩,⟨(R Z562 u91 91),Z1557,(R Z2482 u110 110),Z3758⟩,⟨Z790,(R u115 Z1797 115),Z2826,(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2045,(R u124 Z3309 124)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,Z1232,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3577⟩,⟨Z615,Z1587,(R Z2566 u58 58),Z3817⟩,⟨Z809,Z1842,(R Z2885 u64 64),Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4042 u90 90) u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u57 Z2080 57),Z3339⟩,⟨⟨(R u42 Z475 42),Z4160,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R u27 Z1366 27) u28 28),Z2389,Z3645⟩,⟨(R Z719 u110 110),Z1637,(R u124 (R u115 Z2678 115) 124),Z3841⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨Z172,Z4078,Z172,Z172⟩,(R u85 Z1168 85),Z2196,Z3470⟩,⟨(R u27 Z522 27),Z1504,Z2416,Z3707⟩,⟨Z764,Z1712,Z2764,Z3884⟩,⟨Z921,(R u37 Z1959 37),(R u57 Z3106 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,Z2018,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z291,Z4105,Z291,Z291⟩,Z1218,Z2256,Z3525⟩,⟨Z570,Z1561,Z2486,Z3763⟩,⟨Z794,(R u115 Z1811 115),(R u115 Z2838 115),Z3920⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4026 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),Z2052,Z3318⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u46 (R u42 Z2340 42) 46),Z3598⟩,⟨(R Z642 u5 5),(R Z1600 u91 91),(R u115 Z2639 115),Z3824⟩,⟨Z813,Z1863,Z2907,Z3940⟩⟩,⟨⟨⟨Z149,(R (R Z4048 u90 90) u126 126),Z149,Z149⟩,Z1129,(R u46 (R u42 Z2130 42) 46),Z3353⟩,⟨⟨Z496,(R Z4167 u126 126),Z496,Z496⟩,(R u124 Z1439 124),Z2395,Z3654⟩,⟨(R Z723 u110 110),Z1653,(R u115 Z2683 115),Z3868⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 (R u27 Z3012 27) 57),Z3960⟩⟩,⟨⟨⟨Z176,Z4084,Z176,Z176⟩,Z1187,(R (R Z2219 u105 105) u123 123),Z3491⟩,⟨Z530,Z1513,Z2421,Z3713⟩,⟨Z775,(R u42 Z1727 42),Z2768,Z3898⟩,⟨Z942,(R u37 Z1970 37),(R u57 Z3118 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2024,(R u124 Z3295 124)⟩,⟨⟨Z343,Z4110,Z343,Z343⟩,Z1224,(R u124 Z2266 124),Z3564⟩,⟨(R Z588 u28 28),(R u27 Z1566 27),Z2545,Z3775⟩,⟨Z798,Z1822,Z2856,Z3925⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4032 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),Z2057,Z3323⟩,⟨⟨Z459,(R Z4143 u114 114),Z459,Z459⟩,(R (R Z1311 u28 28) u58 58),(R u46 (R u42 Z2346 42) 46),Z3614⟩,⟨Z648,Z1620,(R (R u115 Z2645 115) u123 123),Z3828⟩,⟨Z817,Z1869,(R u57 Z2919 57),(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,(R u21 Z1140 21),Z2177,Z3433⟩,⟨Z513,(R u21 Z1449 21),Z2402,Z3661⟩,⟨Z747,Z1658,(R u124 Z2693 124),Z3876⟩,⟨Z896,(R u46 (R u37 Z1913 37) 46),(R u124 (R u122 Z3091 122) 124),(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z180,(R Z4088 u114 114),Z180,Z180⟩,Z1193,Z2223,Z3505⟩,⟨Z539,Z1519,Z2432,Z3719⟩,⟨Z781,Z1751,Z2795,Z3903⟩,⟨(R u115 Z969 115),Z1983,(R (R Z3180 u58 58) u64 64),Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
