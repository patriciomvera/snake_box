import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2544160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 1417261) (lf 7047094345) (lf 132506789159081)) (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 3691421747) (lf 114912858284177) (lf 974931)) (node (lf 32437673631771) (lf 12685107355) (lf 53332555702301) (lf 1153060608667254972)) (node (lf 123708011454621) (lf 140200686117039) (lf 123710025212065) (lf 3244315))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 1794255) (lf 139104127393965)) (node (node (lf 7674566190327676371080) (lf 131952670539816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103915996995749) (lf 8855446076609906966672) (lf 8389599349)) (node (lf 51131384569877) (lf 68723839311901) (lf 16980353229) (lf 1153061709118423230)) (node (lf 1368103) (lf 1441187619047604256) (lf 129757540286628) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 1695823) (lf 140203907735759)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 1761367) (lf 140754200363192)) (node (lf 52231030448159) (lf 103915996946589) (lf 69825364418639) (lf 141304224686305)) (node (lf 127004935774343) (lf 9445602263833815416992) (lf 1071983720075411622) (lf 3473719))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783081) (lf 16040714383) (lf 13577312605488510992464)) (node (lf 30238650327047) (lf 136901614297257) (lf 8120967241) (lf 1144052860663316666)) (node (lf 35736342749213) (lf 35738356146207) (lf 122610245099679) (lf 3326211)) (node (lf 10920940892388331929608) (lf 118211393167559) (lf 15638257865) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 114912455614601) (lf 68727060930637)) (node (node (lf 43432789811215) (lf 2080894) (lf 43432789811215) (lf 43432789811215)) (lf 12282405043) (lf 123709085556937) (lf 1007667)) (node (lf 102815008792731) (lf 12550824091) (lf 15101305051) (lf 14093884496544902398014)) (node (lf 29139809902597) (lf 140200551866527) (lf 1153045214564941984) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (lf 4228243471) (lf 6241787981) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 126456051843126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 846777897163571364) (lf 1794259) (lf 8121147495)) (node (lf 88521223397525) (lf 68723570745373) (lf 9298167940976811278492) (lf 141304359002353)) (node (lf 56628540153895) (lf 106115691389105) (lf 61029808136231) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 7449731143) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 101717107859607) (lf 52232641470487) (lf 2056315)) (node (lf 86441664369572614550765582) (lf 9298023808194401697964) (lf 105784551419033653416149022) (lf 141303956250817)) (node (lf 127005875298439) (lf 1646789) (lf 62129454243881) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 62128917192783) (lf 141303419363565)) (node (lf 10256777031044682629126) (lf 136902151184553) (lf 14832853203) (lf 14020088513050675347516)) (node (lf 53330676293663) (lf 69823216705591) (lf 140202699579551) (lf 3449251)) (node (lf 101716168319113) (lf 118210990497927) (lf 132506789404841) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 1044945627757707400) (lf 1639378441399271468)) (node (node (lf 113810124972175) (lf 105563585773596) (lf 113810124972175) (lf 113810124972175)) (lf 12282388627) (lf 123709085556881) (lf 111830139851395718072385586)) (node (lf 837756402579759250) (lf 68723839311931) (lf 14832853149) (lf 141304358985967)) (node (lf 99517145063557) (lf 140200551768223) (lf 1859683) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 100344827939109294114897932) (lf 69826438291535)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 14698569875) (lf 8523800663)) (node (lf 121506840682637) (lf 103916399665309) (lf 53332690001999) (lf 141304358969569)) (node (lf 10846928735012546469894) (lf 141300197744801) (lf 108203214782563847118569510) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 14027448519) (lf 1080995317645164718)) (node (lf 10537312389) (lf 828762948696850582) (lf 122060220809414) (lf 8523833435)) (node (lf 7010483411371519295630) (lf 9298023808193998979228) (lf 123710025195679) (lf 9482770506746634698944)) (node (lf 1035927981531652230) (lf 13758931077) (lf 66528037642313) (lf 3408193))) (node (node (node (lf 900799099506311300) (lf 1294366) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751766673) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 100615985488007) (lf 1116998273120764072) (lf 14967070875) (lf 141304224768237)) (node (lf 53330676293649) (lf 69823216607263) (lf 9371954918371161129118) (lf 3178761)) (node (lf 8560118005452542083208) (lf 127007486173319) (lf 16712081641) (lf 3490135)))) (node (node (node (node (lf 4630683653) (lf 3260777) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 745551) (lf 132507057627309)) (node (node (lf 44533509398541) (lf 131951999451166) (lf 44533509398541) (lf 44533509398541)) (lf 11363716799950764785684) (lf 132505178546321) (lf 1859795)) (node (lf 18143888236565) (lf 35738221977645) (lf 15101304989) (lf 140204578824383)) (node (lf 12148121765) (lf 35738221944865) (lf 15906414757) (lf 3424553))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (lf 12819226791) (lf 14832738501) (lf 13503584176538181550126)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 14765670548) (lf 7986667575)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 69825498701855) (lf 141304358772929)) (node (lf 96218610196615) (lf 7121298999747529801888) (lf 1071984270166999238) (lf 3522869))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 14966972615) (lf 62129856946257)) (node (lf 1237015) (lf 101717107974313) (lf 999917328870719638) (lf 16980598971)) (node (lf 8191210140627843072142) (lf 69823350956091) (lf 140202833862863) (lf 3195139)) (node (lf 57727649128485) (lf 56630687899719) (lf 13282196226605860044872) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 1572928) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607913) (lf 62127843385361) (lf 1007733)) (node (lf 819742003734659206) (lf 8254906427) (lf 1810525) (lf 1153060609606910172)) (node (lf 123705863954577) (lf 140200686117051) (lf 53332690051105) (lf 3178773)) (node (lf 1433773) (lf 1035945575462789254) (lf 16712016041) (lf 3277145))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 3288703013) (lf 5436416009) (lf 136904835670185)) (node (node (lf 112710479093893) (lf 1966192) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 132506252353743) (lf 974899)) (node (lf 50029859676187) (lf 16845873339) (lf 68725987057693) (lf 2089087)) (node (lf 123708011454609) (lf 140200686117023) (lf 141302345474209) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 14631420108) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447573) (lf 1728595) (lf 8121131061)) (node (lf 85837127663781805736280084) (lf 33538661785629) (lf 14832738461) (lf 1153061708313116862)) (node (lf 30239724216359) (lf 1441187618913386528) (lf 129757942939812) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 5436465223) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 139653010145376) (lf 29139004465171) (lf 29139004465171)) (lf 101717107957911) (lf 6376054855) (lf 17181909176)) (node (lf 52231030431771) (lf 139100905971885) (lf 52232641437727) (lf 141304224686273)) (node (lf 100617059360903) (lf 1613893) (lf 1908841) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 8781650092566125265038) (lf 13577312605488510992432)) (node (lf 47830836371463) (lf 106115288703145) (lf 189124053745736) (lf 2072701)) (node (lf 53328528793629) (lf 69823350956079) (lf 140202699612319) (lf 3350935)) (node (lf 10920940892388331913224) (lf 127007486189767) (lf 15638257833) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1044949476249747652) (lf 68727060930605)) (node (node (lf 9961593105863934074886) (lf 86871887822876) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550840499) (lf 132505178579145) (lf 811091)) (node (lf 120407194837147) (lf 16845856923) (lf 139103322218715) (lf 14093884496544365527102)) (node (lf 1315075283132653572) (lf 105015642808479) (lf 9445746397716005126304) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3375473) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 7315529805) (lf 62129856897071)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 1728659) (lf 8121147479)) (node (lf 121508719730843) (lf 106115557187765) (lf 1826911) (lf 141304359002337)) (node (lf 56627600613383) (lf 106115691389089) (lf 108203214782563847118798918) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 7449862223) (lf 131407143362735)) (node (node (lf 10537312403) (lf 139654083887216) (lf 10537312403) (lf 10537312403)) (lf 105015642742935) (lf 103367511432038389123694614) (lf 8523849851)) (node (lf 122606352326807) (lf 9298023808194401697948) (lf 105785658228184424664121374) (lf 141303956119745)) (node (lf 819750800968704134) (lf 13490495621) (lf 66527500755017) (lf 3211583))) (node (node (node (lf 110512261111941) (lf 3539327) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 62127843434513) (lf 141303419347153)) (node (lf 100615985488019) (lf 864792845495992488) (lf 16846135515) (lf 14020088513050675216444)) (node (lf 35736342732817) (lf 69823216705567) (lf 140202699514015) (lf 3514795)) (node (lf 6789194545579406164104) (lf 127007083520135) (lf 136904835915977) (lf 3391821)))) (node (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 1044949476249747592) (lf 16980517101)) (node (node (lf 113811198713999) (lf 138548935098396) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 132505178579089) (lf 2056419)) (node (lf 981886983952629915) (lf 33539064504349) (lf 139103053766813) (lf 141304358985951)) (node (lf 12148088997) (lf 9371810785588751548590) (lf 23757373539) (lf 3309863))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 14027432133) (lf 69826438291503)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 14161584277) (lf 8523800631)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 69825498701911) (lf 141304358969537)) (node (lf 10847144907794660253702) (lf 106115557171361) (lf 128108608413863) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 14966989007) (lf 1144046262788145326)) (node (lf 12147990677) (lf 855785096552431766) (lf 122060220809366) (lf 8523833403)) (node (lf 8191075032088930599054) (lf 1564735) (lf 123710025162959) (lf 9482761497348356702400)) (node (lf 1384489) (lf 13758931077) (lf 66528037642281) (lf 3440961))) (node (node (node (lf 900812293645844612) (lf 1376296) (lf 900812293645844612) (lf 900812293645844612)) (lf 132504104607917) (lf 53331750395921) (lf 9445818464107209818288)) (node (lf 118208171532423) (lf 1531963) (lf 14698569883) (lf 141304224768221)) (node (lf 88521357631633) (lf 96111964126363120197550110) (lf 9371954918370892693662) (lf 3178765)) (node (lf 8560118009301034107016) (lf 127008023044231) (lf 16175145161) (lf 3178841)))) (node (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (lf 8707709976289488437388) (lf 181425459019852) (lf 16980484301)) (node (node (lf 97316511015049) (lf 105564391079976) (lf 97316511015049) (lf 97316511015049)) (lf 11363716796102272647188) (lf 132506252353681) (lf 1859763)) (node (lf 51129237069845) (lf 35738221977629) (lf 139103322218701) (lf 140203773386943)) (node (lf 11611185285) (lf 1441187619047702576) (lf 129757943185604) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (lf 11745419407) (lf 15906480325) (lf 140203907735783)) (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (lf 11437512780695877238806) (lf 14094467220) (lf 2039929)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 69825364451415) (lf 141304224751857)) (node (lf 127005338443943) (lf 9445602264933595545776) (lf 1071984270166999206) (lf 3359031))) (node (node (node (lf 40134925950983) (lf 3506557) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446929) (lf 16040714439) (lf 62129856946225)) (node (lf 30238650327059) (lf 136901614297269) (lf 6510272585) (lf 17114816731)) (node (lf 8191210140077751713934) (lf 35738356211759) (lf 123710025097375) (lf 3227907)) (node (lf 10920688686960707141640) (lf 56629748359175) (lf 13282196226605859799080) (lf 3547567))) (node (node (node (lf 9887797121270329483268) (lf 1638472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320616) (lf 62128917192721) (lf 958563)) (node (lf 963857191810515078) (lf 94905178124558541550665754) (lf 68725987057755) (lf 1153060609606910140)) (node (lf 123708011454623) (lf 106115691372719) (lf 6510321697) (lf 3293461)) (node (lf 1532077) (lf 1035945575865442438) (lf 15638012073) (lf 3342681))))) (node (node (node (node (node (lf 141838207991812) (lf 3408225) (lf 141838207991812) (lf 141838207991812)) (lf 4094042157) (lf 99135754491495030974873608) (lf 9150666052579047833768)) (node (node (lf 112711552835717) (lf 2031736) (lf 112711552835717) (lf 112711552835717)) (lf 3557187603) (lf 123709085573265) (lf 1007715)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 68725718491165) (lf 14093884496544902529118)) (node (lf 1351717) (lf 105015911309471) (lf 1153045214564942032) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 1679437) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 109963377180726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973625493) (lf 5839151123) (lf 8389566517)) (node (lf 85837127663781805736280076) (lf 68723570810925) (lf 16980353181) (lf 1148555359906676926)) (node (lf 56628003282983) (lf 106115691421873) (lf 1892455) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 6376005711) (lf 132507191861423)) (node (node (lf 29139004465157) (lf 131956831289446) (lf 29139004465157) (lf 29139004465157)) (lf 105015777091751) (lf 6376054807) (lf 16712007864)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 69825364418591) (lf 141304224555201)) (node (lf 127005875364007) (lf 13758963909) (lf 66528037642343) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 1712209) (lf 13577312605488242360368)) (node (lf 47832447049751) (lf 136902151184565) (lf 6376104027) (lf 68726792364093)) (node (lf 35736342749201) (lf 69823350956063) (lf 140202699579599) (lf 3391749)) (node (lf 101716168335525) (lf 113812943986823) (lf 136905372803303) (lf 3244363)))) (node (node (node (node (lf 9798992004) (lf 3359079) (lf 9798992004) (lf 9798992004)) (lf 11879686309) (lf 936859236700815496) (lf 68726792233005)) (node (node (lf 87420906365063) (lf 98966515908636) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 114912724066449) (lf 811059)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 123709890977949) (lf 14093884494345342271550)) (node (lf 99517413531813) (lf 140200551833775) (lf 1153045214564843680) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (lf 7449468943) (lf 5436448781) (lf 69826572574799)) (node (node (lf 1812111379) (lf 109964048269376) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 14698602707) (lf 8121147447)) (node (lf 88521223348365) (lf 106115557187741) (lf 69825498701915) (lf 141304359002305)) (node (lf 56628540203047) (lf 141300197744825) (lf 108203214782563847118798886) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (lf 35737416605737) (lf 7449731087) (lf 140203773255855)) (node (lf 12147925139) (lf 855785096552530086) (lf 118211661586583) (lf 8389615707)) (node (lf 87421577519247) (lf 9298023808194401632412) (lf 123710025195735) (lf 141303419248833)) (node (lf 1035923583082487942) (lf 13490495621) (lf 66527500754985) (lf 3277119))) (node (node (node (lf 110512261177481) (lf 1179664) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 53331750395977) (lf 9445818464107210014928)) (node (lf 118208171532435) (lf 1116998273120780468) (lf 14832853147) (lf 14020088513050138345532)) (node (lf 53328528777233) (lf 69823216672815) (lf 9371954918371161194702) (lf 3547567)) (node (lf 8560118009301034123428) (lf 127008023109831) (lf 136904835915945) (lf 3457359)))) (node (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (lf 11611185293) (lf 1044949476249731208) (lf 16175177933)) (node (node (lf 96217938911367) (lf 139648446742556) (lf 96217938911367) (lf 96217938911367)) (lf 11363464594523139899412) (lf 132506252353737) (lf 2056403)) (node (lf 981886983952621714) (lf 68723570860085) (lf 15101305037) (lf 141304358756543)) (node (lf 11342749829) (lf 9371810785588751483038) (lf 1892579) (lf 3375401))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 14832771277) (lf 69826438094895)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 14832672917) (lf 7986798679)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 69825498701903) (lf 141304358904033)) (node (lf 10847144912193109417990) (lf 106115557105825) (lf 127008828350631) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 16040730831) (lf 1144045712428351662)) (node (lf 12147925125) (lf 855784546461073558) (lf 118211594469526) (lf 17114833147)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 140202833862871) (lf 3162371)) (node (lf 26940786663461) (lf 1613957) (lf 62129453998121) (lf 3473729))) (node (node (node (lf 15944059559941) (lf 1474612) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833297) (lf 62128917192777) (lf 9445818464106941382832)) (node (lf 118209782210711) (lf 4228358203) (lf 16846119067) (lf 139105067180253)) (node (lf 123705863954589) (lf 96114251522628260181950494) (lf 9371950412022486253726) (lf 3244303)) (node (lf 385069) (lf 963883583378350214) (lf 16175145129) (lf 3211609)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3309933) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 1695949) (lf 16980484269)) (node (node (lf 114910844559501) (lf 109962437656616) (lf 114910844559501) (lf 114910844559501)) (lf 11363716799950764670996) (lf 8855446076609906966728) (lf 1728691)) (node (lf 51129505521685) (lf 68723839311925) (lf 123709890863261) (lf 1153061709118554334)) (node (lf 12148056197) (lf 1441187619047702560) (lf 129757943185572) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 13758931085) (lf 132507192058063)) (node (node (lf 14161207443) (lf 131954818023496) (lf 14161207443) (lf 14161207443)) (lf 11437512784544503480342) (lf 120960373522580) (lf 1693419988264583272)) (node (lf 1302559) (lf 139101174472877) (lf 52232909938719) (lf 141304224751841)) (node (lf 100616656707719) (lf 9445602264933595545760) (lf 1044962122311188646) (lf 3408183))) (node (node (node (lf 40134925950981) (lf 3539325) (lf 40134925950981) (lf 40134925950981)) (lf 91880723694654925561987088) (lf 13893165199) (lf 62129856913457)) (node (lf 47830836371475) (lf 106115288719529) (lf 8120967255) (lf 17114816699)) (node (lf 1318945) (lf 35738356211743) (lf 140202833862815) (lf 3252619)) (node (lf 10920940892388331929636) (lf 56630687948871) (lf 16175145191) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 1753174) (lf 86321394720901) (lf 86321394720901)) (lf 8855234388183685070992) (lf 123709085573321) (lf 958515)) (node (lf 1269787) (lf 12819341499) (lf 68725718605853) (lf 1153060609606779068)) (node (lf 106113677893777) (lf 106115691372703) (lf 12986944728738600452128) (lf 3211543)) (node (lf 1532079) (lf 1646665) (lf 136905372803273) (lf 3178845))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (lf 3288702989) (lf 114912455614661) (lf 1941613)) (node (node (lf 918828891648401540) (lf 2064508) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691405331) (lf 132505178595473) (lf 1007699)) (node (lf 87421711769747) (lf 16845889723) (lf 12839366271999406604316) (lf 14093884496544902529086)) (node (lf 29140078370853) (lf 140200551866551) (lf 1013431976714698912) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 5436448837) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103915996881045) (lf 1761491) (lf 8523817079)) (node (lf 85837127663781805736230924) (lf 68723570810909) (lf 139103053652125) (lf 141304359002361)) (node (lf 30239321546759) (lf 106115691421857) (lf 56631493189671) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 26941189333009) (lf 7449747535) (lf 140203773452495)) (node (node (lf 1243008891726479364) (lf 138553901154406) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 105015777091735) (lf 5839052823) (lf 140754200363192)) (node (lf 86441664369572614550798350) (lf 139100905906333) (lf 69825364353055) (lf 141303956250849)) (node (lf 127005338427527) (lf 13758963909) (lf 62129454243913) (lf 3440955))) (node (node (node (lf 110512261111943) (lf 3473791) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607919) (lf 62127843434569) (lf 13577312604388730732592)) (node (lf 47832446984199) (lf 136901614280873) (lf 14967087323) (lf 14020088513050675347548)) (node (lf 53328528793617) (lf 34638576148511) (lf 122609976598687) (lf 3416479)) (node (lf 101716168335497) (lf 127008023060679) (lf 132506789404873) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 8560226109437932765320) (lf 1639371844329504812)) (node (node (lf 96217938927759) (lf 100066027552796) (lf 96217938927759) (lf 96217938927759)) (lf 12550856883) (lf 132506252353741) (lf 679987)) (node (lf 120409073885339) (lf 1548349) (lf 16980353243) (lf 115457101795695841518534718)) (node (lf 11611218085) (lf 140200551833759) (lf 1153045214430625952) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3441009) (lf 13221798021) (lf 13221798021)) (lf 91277957943850287122137102) (lf 7315628109) (lf 69826572574767)) (node (node (lf 82814444134824463330082835) (lf 123158187999296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 14430134419) (lf 8523800679)) (node (lf 103914654638229) (lf 139101174472891) (lf 53332690034719) (lf 141304358969585)) (node (lf 56628540137479) (lf 106115691323553) (lf 108203214755541699262988326) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (lf 26941055115281) (lf 100949364644900102929432590) (lf 1144046262788341966)) (node (lf 99516339626117) (lf 855785096552530070) (lf 122609976533143) (lf 8389615675)) (node (lf 122606218076311) (lf 9298010295745849426076) (lf 140202833862875) (lf 9482770506747171700960)) (node (lf 1035927981128999046) (lf 1679557) (lf 57731273269289) (lf 3375425))) (node (node (node (lf 756683911430455428) (lf 1277980) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833321) (lf 62127843418185) (lf 9445818464107210014896)) (node (lf 118209782145171) (lf 1116998273120780456) (lf 16846151899) (lf 14020088509751603462204)) (node (lf 53330676293661) (lf 69823216672799) (lf 9371954918371161194654) (lf 3383707)) (node (lf 8560081976655523119240) (lf 118211393151111) (lf 128108608430249) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 647245) (lf 16175177901)) (node (node (lf 927837191354310790) (lf 105563719991326) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363716799950764785700) (lf 123709085524113) (lf 2056371)) (node (lf 1286173) (lf 68723570860061) (lf 16980386013) (lf 140204578824415)) (node (lf 99517413499013) (lf 1581121) (lf 15906709701) (lf 3408169))) (node (node (node (lf 1543626759) (lf 3359091) (lf 1543626759) (lf 1543626759)) (lf 16040468655) (lf 15906513101) (lf 13503521126143398363182)) (node (node (lf 14161191059) (lf 138551351017536) (lf 14161191059) (lf 14161191059)) (lf 11437512784544503578662) (lf 14765670596) (lf 7986798647)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 53332689936415) (lf 141304358904001)) (node (lf 100617059377319) (lf 106115288670369) (lf 131407143297191) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 14027448463) (lf 1974385)) (node (lf 810733704834072708) (lf 106115288719541) (lf 122060220711062) (lf 16980599003)) (node (lf 8191210140627843104910) (lf 35738356244511) (lf 123710025162911) (lf 3187075)) (node (lf 26940786663433) (lf 1630279) (lf 66527500509225) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 1490998) (lf 24740957921293) (lf 24740957921293)) (lf 106114751733905) (lf 53331750363153) (lf 9445818463007429755056)) (node (lf 118209782145159) (lf 4228341787) (lf 9224371956933029675162) (lf 141304224653533)) (node (lf 106113677910161) (lf 106115691405495) (lf 1843297) (lf 3490067)) (node (lf 163831125229612) (lf 1035941177416278150) (lf 16712016073) (lf 3227993)))) (node (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 1794253) (lf 15906480301)) (node (node (lf 6493974569610265067656) (lf 126455112319016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101716973740181) (lf 8855378520966094717072) (lf 137454121795762)) (node (lf 51131384602653) (lf 68723839311917) (lf 139103322218653) (lf 1153061709118554302)) (node (lf 810742502202318980) (lf 11806208975238779502624) (lf 127558517031076) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 15906611405) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730988573316399126) (lf 14765555860) (lf 17181909224)) (node (lf 34636831121431) (lf 139101174472861) (lf 69825364451359) (lf 141304224751809)) (node (lf 127005875314855) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (lf 91882494582086001678942224) (lf 16040845519) (lf 62129722695729)) (node (lf 47832446984211) (lf 136902151184567) (lf 8120885321) (lf 16846119099)) (node (lf 18144022470673) (lf 69823350956087) (lf 140202699612375) (lf 3293443)) (node (lf 10920940888539839889416) (lf 12027736546106405347334) (lf 16712016103) (lf 3424585))) (node (node (node (lf 95118293082253) (lf 1835104) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 132505178595529) (lf 1007735)) (node (lf 17044376608787) (lf 12685107379) (lf 68725987057741) (lf 1139548160517701820)) (node (lf 123705863938193) (lf 140200686117047) (lf 141302345490653) (lf 3162395)) (node (lf 12483674284) (lf 5436416071) (lf 136905372803241) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23360b0835d0739 0xac2467c289059d 0x1c22468c0cf0322 0x1acc1b788d38d96) (w 0xde41c081fe91ab 0x1a04343870886f3 0x21e21e80868d03 0x1fba21ec56509a1)) (q (w 0x1a3415d468790c2 0x21843dd47ef8b5e 0x236629c88d491af 0x1c1a46dc85510a5) (w 0x1a5438e48dd8c4e 0x238630986f891bf 0x2cc08848e38dae 0xc0408a41118252))) (q (q (w 0x32094c1350276 0x12e401688e58196 0x1a5425c48e7896e 0xae2475c6f911d3) (w 0x23be07288ed8502 0x217a478c6d50df1 0x23d642888f390c2 0x23de2a983e109ad)) (q (w 0x35447cc3cb0975 0x1b9c46d882c91f7 0x1c9c47848fd8cc2 0x217c430883e91ff) (w 0x1b5439686fc9203 0x241633d85aa9207 0x1f8a483c8550fa1 0x1b5437e4909909e)))) (q (q (q (w 0x1dbc41b86909217 0x243639386c6906f 0x1eca487c7270d7d 0x235c3d74911908a) (w 0x24561c782ce9227 0x226e44d85f91169 0x22d643d85f71109 0x21dc43982dd10f1)) (q (w 0x24661f385bc922f 0x1f5c403c809100d 0x247648387b09237 0x21a448fc8070af9) (w 0x24861f384d490d3 0x21cc43c82e91109 0x24961e284b69247 0x135a493c6d50df5))) (q (q (w 0xd7c384492987d2 0x24b643087ce9257 0x1f3a485c72b1215 0x1df4074492f91ae) (w 0x1df613581fe81d3 0x8961148225056d 0x163a114c3c5097d 0xa0414d4931892a)) (q (w 0xa7433e82949267 0xa76430882a852b 0x180c3624935901a 0x24e63098700926f) (w 0x1f9a49dc76b0f05 0x7dc20d87a71006 0x24fe0de82d0927b 0x2506066828d0555))))) (q (q (q (q (w 0x324a1c0cd0019 0x634158494587d2 0x252619c86fc928f 0x1ea60fb87630f51) (w 0x252e3d888551081 0x5624a6c4a70971 0xa44167494f8706 0x254e1a286fc92a3)) (q (w 0x108a4aac5250971 0x256628889578a46 0x256e20884330825 0x12fa4aec8550f61) (w 0x257e1e285230196 0xaaa4b0c1bf0b7d 0x6dc1694963868a 0x259e1c381fe92cb))) (q (q (w 0xe84496c92d10bd 0x25ae422884292d3 0x25be35e896d8fa6 0x1c224b8c8611019) (w 0x1a7416849738da2 0x25de28d858492eb 0x217a3d3c7a703ed 0x147c4a9429d853a)) (q (w 0x25e622d865492a7 0x25ee27384390845 0x436258810d09ed 0x12c60bd855d129d) (w 0x253e357892d11b9 0x258a4bec503024d 0x24bc1ce49638512 0x2446488885692ff)))) (q (q (q (w 0x215a473c95911cd 0x24443754981908a 0x250a4c2c2951307 0x140c375494381aa) (w 0x105401182ae930f 0x12fc2908435069a 0x12ac211800d078a 0x1a7a4c4c69d0952)) (q (w 0x34211828d09d6 0x12ec25c83cb078a 0x12fa4c4c9431312 0x148c1e2898b81a2) (w 0x12a42558423001a 0x148c114498d91ce 0x26462548423131f 0xa624c9c3c90975))) (q (q (w 0x181c2ce4995923a 0x26661f3887c932f 0x12ea4cdc4f90dd5 0x13ac294499d87aa) (w 0x12ec25c88e707a2 0x12ec4bd84b8933f 0x13bc38986e092f7 0x3544ce49a183fa)) (q (w 0x268e25380ed001a 0x26844bd829f0d3d 0x233449782b4853f 0x3644d1887106ba) (w 0x21bc190829f09a6 0xbac44384a711ce 0xa7e159839703a6 0x1baa4d1c8d710a1)))))) (q (q (q (q (q (w 0x1f3c428839d0af6 0x1acc15b87bb10c2 0xada4d2c6cb06be 0xd7c35986eb1346) (w 0x10dc2cd49a38d96 0x22243978882934f 0xaf41d1835f04ae 0x1dbc3b387bb0fa2)) (q (w 0x140c375885110a6 0x221c437816f0642 0x1a7c4d084d301b2 0x1a0c34484a711ce) (w 0x72c14f827f0cfa 0x74c02a81a10566 0x21d416d8876853f 0x119430a86708cfb))) (q (q (w 0x20141d1857d0486 0x108c42987670fa2 0x13bc36486eb0ea2 0x5bc281852b0e26) (w 0xb0443784d30d3e 0x239c352831d0592 0x15dc253888710ee 0x15414f867d072e)) (q (w 0x134c295892a853f 0xaf415b80d90d12 0x1f3c3b787bb10be 0x1c4e1af86b30742) (w 0x217e21183cf096d 0x134c34f84ef0de6 0x1c4c43b82c90582 0x129c473886f02de)))) (q (q (q (w 0x1cec444888304ae 0x1540d0829f0e4e 0x1bce1af82b6853f 0x134a14fc29f0d89) (w 0xa6406c80c112f6 0x1da43dd87b30576 0x1bac42888570ede 0x1acc4378503064e)) (q (w 0x239c35286cb0502 0x221c43a88771112 0xb9416f87330e7e 0xa7c25386c510f2) (w 0x21f41f680550342 0xa7e2d985b70b6a 0x1acc1af897f056d 0x3b44cf800c8e27))) (q (q (w 0x14ac06084d30e4a 0x15f414c835310e2 0x20143d9839d119a 0x215c3b387690fa2) (w 0x11d44cb86ef10a6 0x221c44186a50a06 0x1c4c44487270e5e 0x21d40b7831b0502)) (q (w 0xb9c0f2886f10ee 0x21ec43988e7037e 0x248c25381a10aee 0xfb402a86bb0d8a) (w 0x16dc2da899910fa 0x214a14fc29f0b66 0x25ee1ce8907920e 0xa7e2d9829f0d7d))))) (q (q (q (q (w 0x26663cc88450fa5 0x54422c84f10ad9 0x1a944d2415182b2 0x21343cf456d863a) (w 0x31c0fb8779133f 0xa5c0b78253002e 0xa04389839b0532 0x1a7418649a186be)) (q (w 0xc6c43788e70212 0x39443889a1061e 0x19e4265862f01be 0x1fc438486810e1a) (w 0x1dac3d787cf10ca 0x1efc3e1876f0ed2 0x14cc36c82b70f76 0xf5c444875106be))) (q (q (w 0xe5c02a81a10aee 0x195c17982810d72 0xe742bd86ee9343 0x1eec3b787cf10a2) (w 0x26541d1476f856e 0x12fc12d81710182 0x1054246843510da 0x21c42b18423078a)) (q (w 0x1a944cb876f06ba 0x1b744438725063a 0x1afc0d089a10e4e 0xa0435c84db10f6) (w 0x22242b688868edf 0x1dbc441872f0e76 0x79c0dd81e503fe 0x68443b82eb0502)))) (q (q (q (w 0x1afc36285b50b6e 0x136c43d83e30b66 0x79e1498397053e 0x108a3b7c3c90b3d) (w 0x12a4338886d091a 0xe8c473824304aa 0x181c281857b10de 0x1f4442b86e90dd6)) (q (w 0x1ec43d987670ed2 0x1ece0c2876e8ed3 0x222444386cb0ed1 0x108a3b4c72f0e76) (w 0x239c24687bb8952 0xf24436886f082a 0xe8c02c817102de 0x1da4441825703b6))) (q (q (w 0x1ec43b387970fa2 0x186c3dd4995852e 0x1b641e4859b0d3e 0x262a3ddc6a5110e) (w 0x1bfc211800d0876 0x239c29284a90956 0xc6c443886f0db2 0x1dba4cbc30f063a)) (q (w 0x148425f89a18056 0x267c3b949a5878a 0x954126807b03ee 0x1e0c1d18125048a) (w 0x3f43b3876b0fa2 0x1bac186885310b6 0x45c281816f06a2 0x262a03dc2f3072e))))))) (q (q (q (q (q (q (w 0x221c03d886f0a46 0x12ac006800f134a 0xf1421282930d2a 0x1ee3b48294801f) (w 0x1b7436c80c10ea2 0xf14007869f0976 0x1ecc1cb86bf0aee 0x1a7a007c9970f76)) (q (w 0x108c25480fd8dbe 0x265c4ca8689001e 0x21cc0ff87b30f76 0x79c17081c50582) (w 0x16d42db80550342 0xf8c2d986c50d7e 0x3e14f84db10f6 0x1d4435280c100f5))) (q (q (w 0x13ac36d88870972 0x15dc254869f0dae 0x1ee3d983970d7e 0x148414a8983110d) (w 0x12ec25b80c109f2 0x1e5c12181da824b 0x16401187670436 0x1bac1a5841510a6)) (q (w 0x13e4291843f086a 0x21444389a1097e 0x494255800d134a 0xa4c1cb89950d12) (w 0x2161e287b303f6 0x1a94443861d0b35 0x1ec21183c5010a 0x6840e981cb0582)))) (q (q (q (w 0x1ee0fc86c50d7e 0x21cc042c1e50edd 0x108a03dc6c500f6 0x1a5425486ff0c42) (w 0x221c43788e70a4a 0x1ec187831d0636 0x16dc2d98055001e 0x136c43d83e30b6a)) (q (w 0x214175400f853e 0x16d4149800f058a 0x136c43d85b30d8a 0x2642007c397053e) (w 0x7f44c488e701a6 0xacc17381cb03f2 0xe5c007867d10ea 0x16cc36285b500aa))) (q (q (w 0xa7c26d887b07c6 0x140c4c18296801f 0x21ba03dc6a5064e 0xa04365807b131a) (w 0x21dc44488870f66 0xb7c399873f10ea 0xf8c007887905ca 0x136c36286bf10f6)) (q (w 0x16d42d98055053e 0x2160ad8870801f 0x208a092c16910e1 0x18dc0adc41b1212) (w 0x79e0c281dc83b7 0x1c72122c8450fbd 0x21143df429f8daa 0x17c43642c590ca))))) (q (q (q (q (w 0x1e8c41e875a85e7 0x85c311434b800a 0x7fa1a8c59b0b3e 0x21143cc43438686) (w 0xcce19983428b6b 0xd0e3b388530dd5 0xa5a310c3d506a1 0xa2415647698502)) (q (w 0x1dce108859c8ed7 0x166a379c6b30de5 0xa0415b47838c36 0x1e6604080a08f2f) (w 0x7fa3d9c6b30f2d 0xe4a19ac335068e 0xc160ac8153060a 0x2fa1a3c7630ec1))) (q (q (w 0x84c0ff4393851a 0x233c15682ab070a 0xa3c34f47618512 0x1eee40487f08ec7) (w 0x1eca3dfc6cb0dcd 0x19f446747b386be 0x1a7a3efc87710ea 0x1b2c37547f18dae)) (q (w 0x260e1bb83bc91cf 0xe724c4c97b0dd5 0x263614c898b923a 0x84633a82110cd9) (w 0x7fa477c6b911dd 0x241c37449918dba 0xc7435283a3132b 0x267e30586e8932f)))) (q (q (q (w 0x124d0c65b0dd1 0xeea3adc75d0eb6 0x5523aec2390462 0x12b407e49a58212) (w 0x1d5c40d860e81fb 0xaa24d4c41b0fc2 0x1db43ce49ab8512 0x26b63b687c48f3b)) (q (w 0x1db43dc49af856e 0xd2e1a581f68edb 0x26aa3dcc6070dcd 0xb6c3b549b18332) (w 0x1e8e3d181f69367 0x106a4dac68d056d 0xcac0ff47e58fca 0xd0419881fe8657))) (q (q (w 0x26de48386ee8663 0x13da418c8331061 0x26e636d85630216 0x86a4ddc2130555) (w 0xb6c4d549bd80fe 0x270616d88ce937f 0x1c224e1c61d0b39 0x1d5400249c58d12)) (q (w 0x20cc3cd47558eae 0x1ae41ae82bc8eaf 0x271e36a871e8f37 0xad615e86830569) (w 0x12e215ec2810575 0x167a4e4c0c109f2 0x25fc3cb49cb87aa 0x273603f80a492ff)))))) (q (q (q (q (q (w 0x273e14c86890dd5 0x1d9e3b387b110a6 0x12fa3bfc84d0efd 0xf2420a47b187aa) (w 0x27461e484b690a7 0x274e25582910d3d 0x27560658107017d 0x1a9442d87b7139d)) (q (w 0x216e05981528f6f 0x134a4c5c98b052d 0xc2434f49cf894e 0xc9437443098616) (w 0x2424400430b8c16 0xc041a449098836 0xcae19b832a8693 0xab219bc2130699))) (q (q (w 0xa7433149d7833a 0x18bc12489d98e0a 0x244e489829893b7 0x27761d0892f0569) (w 0x10524efc5b30d7d 0x129c25d49e18046 0x1cc4007887e93c7 0x1c224efc9df1112)) (q (w 0x19ba4f2c54506ca 0x1b1a4f3c675086e 0x17dc36249e98bee 0x27b6313870493d7) (w 0x40e08081031279 0x1c144f7c29d0cc9 0x27ce422886493e3 0xe524fac74b0d85)))) (q (q (q (w 0x16f24fbc1f903f6 0x27ee2ef89f98b2a 0x27f6004800701f5 0x9f24ffc07f0275) (w 0xefc1de8237041e 0x280e2a984d09403 0x2816256854d09a1 0x3bc503c4af09a9)) (q (w 0x282e077800c9413 0x28361bf85550e41 0x283e196833b03fd 0x2846029805505a1) (w 0x24f2509c45b0ca5 0x16aa50ac6310c66 0x16ea49ac663126a 0x17ac3624a178b2a))) (q (q (w 0xdb429d893c9433 0x1114215860b06d2 0x199433187070e0a 0x2184422882b10ca) (w 0x6a42d8880d1022 0x203631386af0d96 0x132a50dc54511a9 0x1a2415f4a1d8d1e)) (q (w 0x20cc43287c10e1e 0x1c3e4088813108a 0xefc1e0837b141d 0x7fc5078982943f) (w 0x260e50f827304ce 0xafa510c6850b55 0x16b43ed868d0f8a 0x151450d870f10d6))))) (q (q (q (q (w 0x163a15fc36f01ca 0x1f1628d870f8912 0x27c24f9c9f31021 0xa9c2d049f18d96) (w 0x204e4198812854f 0x163250dc5570b19 0x12fa511c4830aa6 0x177c3624a2589f2)) (q (w 0xaac17e8336944f 0x8c41df4337855a 0x210e4c088429453 0x17cc33a49818dd6) (w 0x1c1426185b09457 0x28ae24a8a2a945b 0xc32517c37703fd 0xdfc16641098212))) (q (q (w 0x283639c8a0c9463 0x28ce2eb85cd1175 0x72a51ac6070b41 0xb2e11c82cb00a2) (w 0x27c251bc0490b79 0x1a4c38f4a398c4e 0x28f634d82ac9477 0x40a1a3c3470009)) (q (w 0x57c091812700ee 0xdec51482cc80ef 0x28fe0e482d09453 0x16c215fc627057d) (w 0x23c0ac4a4187b2 0x291617e83949487 0xd324b3c38d12cd 0x8f41664a4783fa)))) (q (q (q (w 0x233c11c82d09493 0x24b43864a4b8512 0x29121cfc627073e 0x104a522c8cf1496) (w 0x26ec1564a4d87d6 0x293e2aa84d29377 0x29460d0835305a5 0x1bfa529c6270cc5)) (q (w 0x1f6c3ec42a7854e 0x292c3b08a448fb3 0x220a522c2890556 0x233a52ac86d04b2) (w 0x264438f4a5786fe 0x11c026809e94b3 0xafe35c82be94b7 0x204252ec0510599))) (q (q (w 0x11e44364811908a 0x297e28b84b8908b 0x298630a83c70b35 0x7fa531c2371321) (w 0xd3a532c33d065e 0x16e2533c1f903fa 0x165c37c4a698b2a 0x29b6365870694d7)) (q (w 0x26424f2c6cb13c9 0x190e39187210c86 0x25a64f2836512d1 0x29be2eb85d31179) (w 0x295a014c029010d 0x1a8c499408785ae 0x295e35788dc9267 0x24aa538c6a70e11)))))))) (q (q (q (q (q (q (q (w 0xb8449b492b8d66 0x1e6e072879a926f 0xe7a4f2c6b113c9 0x1ac44b4439f8d5e) (w 0x1d86525876092d3 0x2032516c6b51459 0x1d7c002480d8b92 0x163ac80048ebf)) (q (w 0x2ba00ec7650039 0x1e7c0fb40af8eee 0x1d963d081f68eb3 0x8ba0fbc7a503ed) (w 0x1f1c17d422f8f56 0xbee3e482fa8eef 0x106a3cfc7e10835 0x1f9c20d47a18fc6))) (q (q (w 0x106e3f4841a8f4b 0x113a218c7eb0861 0x202c2c9444f8fda 0x1eae41c86908b27) (w 0x1e12348c83b0d21 0x215400e478590c2 0x10c642a8430803b 0x8ba3d5c8550f55)) (q (w 0x20cc227422f9066 0x2be40480ae889f 0x208217dc7db05f5 0x21343ac47c7909a) (w 0x1e7e426879e8eb3 0x123c4c84f0f11 0x213c3b24005909e 0x1e8642787a08ecb)))) (q (q (q (w 0x1e423c5c83d0f15 0x20f43fb4791907a 0x164e41e85928f93 0x7da3edc8271031) (w 0x200c3bd41f7904e 0x1d7e401875e8ef7 0x1bba3d2c8030f49 0x12ec27c8699146a)) (q (w 0x25bc1d147e1897e 0xc6c18e88928fc7 0xa14141834a8fcf 0xa5414c81890fd3) (w 0x12542f988528fd7 0x12541e684148fdb 0x39415c47f78be6 0x6fc2de480386ba))) (q (q (w 0x153c2ac84229013 0x206610c86fc9017 0xaaa410c36f11dd 0x1a5c36e89bb069a) (w 0x1af44a58298869b 0x25b41ce48278502 0x20e618d87e29067 0xd94419c8330d79)) (q (w 0x150c29e87a49077 0x20f64b788cc8a7b 0x2232426c1910559 0x1612427c31d0642) (w 0x244c47748538906 0x21861ae88558502 0x165431d81bf0b75 0x83c53148938bea))))) (q (q (q (q (w 0x9941388a2e9227 0xefa4a5c3c1077a 0x296c168496d86f6 0xaa601582a892df) (w 0x28be0d281ab0695 0x7fa51ac6d50e41 0x25ca531c27104ca 0x11c420d49738a5a)) (q (w 0x1a5426a4a7388d2 0x426145810894eb 0xe8a53bc6c90df9 0x3b405f4a7984ae) (w 0x324083828d095e 0x1e9440e8610817f 0xa3614382b8820f 0x134240ec2d71355))) (q (q (w 0x6a42d74a7b8ad2 0xdbc29c870c94fb 0x2a061f2840c94ff 0x1494541c0d30971) (w 0x2a1e21f86fc950b 0x2492544c3e10879 0x69c15d4a8b8a42 0x2a3e3038660951b)) (q (w 0x1c22548c2d7059d 0x3cc4944a9386d6 0xee41bf874e9253 0x30425c43b98782) (w 0x2a5e36786ea952b 0x3dc5054317862e 0x87c11087069533 0xabc14482ee9537)))) (q (q (q (w 0xf9c26842b18562 0x2a7e1c78a34953b 0x16ba550c68d0b5d 0xada01fc03d007e) (w 0x18ec33a4aa386a6 0xd643698a70954b 0x2aa61f385b8954f 0x1be2555c4a70979)) (q (w 0xd641ce4aad8c0e 0x2ac62538a82955f 0x32548c2891521 0x129c4904ab3805e) (w 0x2ad631d85be9243 0xb5255bc0d909ad 0x14ac26b4ab981ea 0x2af606c8abb87ae))) (q (q (w 0x1c1a55fc3610741 0x10e42944ac18da6 0x121c0524ac38976 0x20a431b44878122) (w 0x1c9416584d8958b 0x2abe1888aae958f 0x2b2631f81c50b75 0x1c2438586af0c6d)) (q (w 0xdd63e683749597 0x18ec26c86990b71 0x782566c5e707ce 0x2b3e1d089999332) (w 0x16e416586930e49 0xf9c31d8ab5159a 0x2b3654c84d2956b 0x2b461f480f709a9)))))) (q (q (q (q (q (w 0x2b2a569c7d90739 0x24f441183590da6 0x19fc3854acb8f42 0x1c36496870b8e1a) (w 0x1b6437f4ad58742 0x2b664f9870a95af 0x23cc15c86891255 0xde43214adb91ae)) (q (w 0xde452c46438e6e 0x296639b827304ce 0x279a55ac5e71569 0x18ec52c85e70c76) (w 0x129c54e49e78e6e 0x2a761eb84d694b3 0xf9c2094add81b2 0x25ee4bd88e695bf))) (q (q (w 0x26b440a4ae186be 0x140c190898895c7 0x26564ca839c9313 0x14b629a852d0f49) (w 0x1afa572c6b30e0d 0x18943854ae78e5e 0x249e393892695d3 0x7fa24ec4510939)) (q (w 0xf02575c27304ce 0x1a642de4aed82fa 0xf842114aef89b2 0x29f635b8a7c95e3) (w 0xae2579c2690149 0x2b6a57ac7cf11ae 0xd7429c8adb8d66 0x2be625388fa95ef)))) (q (q (q (w 0xc7c30589b70745 0x2b6e1af8ada936f 0x16f42dc823d0395 0x104c012840a95f7) (w 0x2bfe3e783a095fb 0x2772580c35f15b6 0x33425d49dd8352 0xaa615482aa9607)) (q (w 0x249a582c23f0ca1 0x36415a4927950e 0x253c1d04a8789ae 0x13ac370494f8d96) (w 0xfa407b84d6960f 0x2c2e257800c9613 0xaaa586c6cb0e09 0x2b52587c0d30662))) (q (q (w 0x2afa56ac53906ca 0x6b415b4abf8496 0xaea588c6b706b6 0x110c2d54b13835e) (w 0x7c0524b15888e 0x6dc166401f814e 0x2c662af84d0962f 0x277e2dc89df0b75)) (q (w 0xc743744b1b8e06 0x2c7e22d83f6963b 0x1454590c5090845 0x6ca592c4b71647) (w 0x11f42c64b2781ce 0x1b2c47e4b298ab6 0x1b2c4ec4b2b8c4e 0x1b0a4ecc6af0c4e))))) (q (q (q (q (w 0x1cc43614b2d8e7a 0x2cc622c83fa965f 0x184c599c7410df1 0x2cde28b84be966b) (w 0x19da51bc047146d 0x1ccc3614b398c2a 0x1b2c1a188629677 0x140c19388d3167b)) (q (w 0x2d0639689c6967f 0x199a5a1c73f0d85 0x11641fb4b4588f6 0x1c2a5a3c4d509a6) (w 0x6642ce4b498c4e 0x3c2dd4b4b8c2e 0x16542ce400f8b72 0x177c2ca859a969b))) (q (q (w 0x23c118809e969f 0x292611f8a4896a3 0x2d4e07580f10019 0x13525aac0d513ad) (w 0xf2425f4b57894e 0x2d6e0e489fa96b3 0x29761448a5d1381 0x3a5aec0510399)) (q (w 0x227c5afc5df0b2a 0x27b25b1c62716c3 0x18945b149ed8d5e 0x27b414e866096c7) (w 0x129c25b429d8c4e 0x2d9e06789d696cb 0x7325b4c7330e41 0x2db61698b6b8462)))) (q (q (q (w 0x19da5b7c5170e01 0xd044d84b71892a 0x2dce07b8b569363 0x52e0a5814f0269) (w 0x16220a7c5950d3d 0xb425c4b758e96 0x17dc35f4b77896e 0x26864d0870696f3)) (q (w 0x12fa5bdc4950b09 0x12e25bec0d10796 0x126c2c54b7f81a2 0x191c1f185b89703) (w 0x2e1631d871c9707 0x4a25c3c4a71325 0x156439140838106 0x5625c5c6411713))) (q (q (w 0x85c0cf4b8d88ae 0x2e4619f8700971f 0x1bfa5c9c33f0df9 0xcf437d4b958a4a) (w 0x254a19ec61d0daa 0xf242d149538daa 0x2e663ec83a2972f 0x13525cdc4850b19)) (q (w 0x2b9a5cec4d308b2 0x14944a64b9f8bfa 0x2e8e2f586be9743 0x2e9625c84390975) (w 0x10f2561cac30971 0x15942694ba787da 0x2bd657a839c9753 0x16aa5d5c2550741))))))) (q (q (q (q (q (q (w 0x1b2c4954bad8c4a 0x2ec639886be975f 0x1afa5d9c7470d85 0x1d1c35f4bb58bbe) (w 0x2ee628a84be976f 0x134a5ddc1790b19 0x135a5dec4d100a6 0x2ef21f7c0f307de)) (q (w 0x117c3294bbf894e 0x2f062de85b9038e 0x135c22984ad0845 0x144209895b09aa) (w 0x3cc26c4bc3808e 0x2f1e02884d4978b 0x16125e4c1750b11 0x1afa5e5c4650a56))) (q (q (w 0x23ae4758b370b2e 0x2f3638e8b050e41 0xa625e7c533175d 0x1f825e8c2810d4a) (w 0xa5c14c81850182 0x2f5618d829897a7 0x10525ebc4a71515 0x13b425c4bd988fe)) (q (w 0x1a545de44f389e6 0x2f76060899297b7 0xa625efc51916b1 0x129c4e84be18502) (w 0x2f9625584b897c7 0x264a5f3c83f0d79 0x156c2c34be98956 0x2fb63a2894897d7)))) (q (q (q (w 0x1c8a5f7c35f0735 0x325f8c45308aa 0xf242054bf3977a 0x2fde2538a0297eb) (w 0x12dc5fcc6950df1 0x16fa21bc433086e 0xc7c4cf4bfb87ce 0x14740ba8586933f)) (q (w 0xa041af82b897fb 0x2eee2ae8bba97ff 0x300612d84790cc9 0x188a601c5f10d7d) (w 0x12b45de4c058432 0x30262f686c4980f 0x2bea605c2570cc9 0x17ac1f389fb1786))) (q (q (w 0x19d2606c5951787 0x17cc5fa4c0f88fe 0x19ba608c3e108fe 0x5bc1ce46458c8a) (w 0x30561fb84d09827 0x134a0f8c1c103e1 0x1a642cd4c17895a 0x167c5c7859a9833)) (q (w 0x125420a4b8f8d32 0x2e6612b8b989837 0x12da49cc7411271 0x1cac4784c1d8a2e) (w 0x6fc1684c1f8a2e 0x308e20f85709843 0x1daa612c3210fc5 0x1032613c2d90326))))) (q (q (q (q (w 0xe240844c2980d2 0x4260ff89910662 0x2c2a1c4c27504d2 0x2c2e26b84d307e6) (w 0x30ae28e80810269 0xfea3bec2610ef9 0x102c20a845b0092 0xda41b6893c985b)) (q (w 0x30c6017819e985f 0x6c21a2c3451121 0x30ce2d585af044e 0x2b5a404c5951011) (w 0xe4a56bc1ff066a 0x216a61ac4ab019a 0x1224211485b8162 0x1a541534c3788fa))) (q (q (w 0x174446242a78d32 0x259c4e34c398b96 0x86417e81fe9877 0xa6261ec6fd0df2) (w 0x12b458c47e98fd2 0x1b2c19389869633 0x30fe19286ea930f 0x173446283e713f1)) (q (w 0x2022620c5c314de 0x145449248098bc6 0x39c546818a9887 0x1e9c3d1875f0f16) (w 0x9042308650988b 0x28a634b8a28988f 0xe6a221c44307bd 0x4b40514c498f9e)))) (q (q (q (w 0xb6c361412d814e 0x213606a884c9897 0x20ca49fc0f7127d 0xe72626c32102c2) (w 0x71450b4c4f82c2 0x31462aa89ce942f 0x2aa2629c1991385 0x2b642d64c558b2a)) (q (w 0x315e2fc86c495b3 0x1c1a604c2e71811 0xb943624c59858a 0x1b2c299870498b7) (w 0x317e35686bc98bb 0x303a630c3c90979 0x6540f94c0f8c82 0x31962e986bc98c7))) (q (q (w 0x2c6a633c3c91859 0xb843624c698c76 0x31b639e86be98d7 0x2cda637c2df1685) (w 0x114c2c74c718792 0x31d62f28ae698e7 0x1afa634c5e518d1 0xc6c6094c778e92)) (q (w 0x31ee2538a5e98f3 0x27b263ec5c50d79 0xb6c52e4c7f93e6 0xcf6396833c94bb) (w 0x10da5d4c4a71751 0x5fc6154437886a 0x238e28788e29857 0x200a53fc6b314fd)))))) (q (q (q (q (q (w 0x1b541a648038d72 0x249e36a8926869b 0x310255fc165157d 0x1a944c34c418ba6) (w 0x209e3568826930f 0x2b524c4c16f1311 0x1a8c41c4ad582d2 0x20ee353883a9073)) (q (w 0x26da41ec6ad1079 0x10842b949b784a6 0x1c9c493456f8ade 0x249e3588c5c8ae7) (w 0x2cfa413c6a3104d 0x2c45034b3f8d4a 0x2b663578ad8940f 0xa7a179c2f310f5))) (q (q (w 0x1cd45c04c5d8e56 0x320617086c09703 0x163a641c43b0e01 0x26d42d64c85892e) (w 0x321e110821f136b 0x125428c81810b1d 0x20042a54c898e9a 0x250c25c454b8f42)) (q (w 0x322e25684d89003 0xa1e06f82870575 0x15b2646c7110d3d 0x31cc2c4456d8502) (w 0x11402484d698e7 0x240648086bc991f 0x28124f7c9ef0e15 0xf2c6144a0587ce)))) (q (q (q (w 0x1b4429d87049853 0x54e0bc81528da3 0x324629d85411279 0x1244649c4850845) (w 0x2a7e3958a9e992b 0x179464bc73b0d7d 0x271634189c49933 0x232464dc5f918d5)) (q (w 0x14042be48ab9156 0x27140b4898c9193 0xd9429c87090cf2 0x1d7c3c981b2993b) (w 0x21f45c3887a993f 0x221426e8ca189c2 0xd1a651cc9d0182 0x30c0a28147006e))) (q (q (w 0x15c2652c0c50236 0x178462a457189ce 0x138c23b88c898ab 0x1f943fd808b020a) (w 0x1d6c1a387750f02 0x176c3ed87f888ef 0x1f243f2478189c6 0x1fee23a847109c6)) (q (w 0x23262fc8c6b10ed 0x14e41b2870b16c6 0x23264648b6096c7 0x1cec2ff8c8110ed) (w 0x1aec5b188731156 0x2ac05681449157 0x4143bf8778815b 0x61c4554105818e))))) (q (q (q (q (w 0x8b438486d30eb2 0xd9438581690292 0x61c464477f8a72 0xffc01c81030b5e) (w 0x138c23b840108da 0x113411686bb0c4a 0x1f94239808a8073 0x132c01d875b0eea)) (q (w 0x15f43bf87f30072 0x8b422681050236 0x1a0457b81450292 0x25c434380170d0a) (w 0x1e144438169015a 0x1c24369870b12e6 0xe61b2853911a6 0x18dc0c385db1865))) (q (q (w 0x78201dc8250f46 0x1e1c045c18b0bb2 0x18cc1108227102e 0x11cc030803b03ea) (w 0x1dc42238a730fca 0x11340a3403b902e 0x140408d87e5028b 0xd1c3c9803b0afa)) (q (w 0x131c071875b0ebe 0x1c2c4e2880309b6 0x1c24369868512e6 0x5a40568779018e) (w 0xee00b83650a72 0x46c65281450835 0x2b3c46441458a02 0xfc01e86370442)))) (q (q (q (w 0x1e843ad882301c2 0x100423684030fca 0x5142be84470ff6 0x1fcc063803b09c6) (w 0x1aec34286250ef2 0x1c2c4b98709002e 0xd9429c8169015a 0x18cc110808a8077)) (q (w 0x1e0401f408b83ea 0x22c3d18637030e 0x1fe43e487890fb6 0x1e7c23684e30fea) (w 0x46c2be84470ff6 0xd401b8147020a 0x1f1c3aa80e3007a 0x1aec34280390076))) (q (q (w 0x5a40568971002e 0x1c2c4b9878511ae 0xd9429c87090da6 0x1f4c3eb85b5100e) (w 0xd940b4839d0f9e 0x5a44c58ca3193a 0x14e43848679138a 0xf6c2d7403586ca)) (q (w 0xe62f68c6a806f 0x16540df85e30b75 0x22e5af88808077 0xd435786a7110a) (w 0x14e41b2870b0c4a 0x2b6569886a806b 0xd60b48365006a 0x38e10b820d0ce1))))))))) (q (q (q (q (q (q (q (q (w 0x1e32082c7550ee1 0x6c208dc18b0ebe 0x19920a2c7a30f22 0x14cc385414788ea) (w 0xdb462c87968293 0x134a0d8c1ad0c66 0x320a116c4af01de 0x211443d43ff8872)) (q (w 0x1ff428344019106 0x5c08d44038f3e 0x198208dc2970532 0x23cc3168705088a) (w 0x111e4238831107e 0x18da226c2d91355 0x259c392446d8442 0xae449788cc88e7))) (q (q (w 0x84206447786ba 0x16be1e584bf09c7 0xfd22ecc2d91099 0x17742dd45db8092) (w 0x18de1f98bc48c5b 0x2372340c1a90f2d 0x25ac35e47758d96 0x234c29f8a148eff)) (q (w 0x260435e47818e0e 0x129c60a47858d96 0x2a742d84789977e 0x1f1e305893c8f43) (w 0x7823e4c7330e3d 0x2d7416747db8352 0x30c42cd47f3859a 0x12943d547f58b3a)))) (q (q (q (w 0x3940b48b008f57 0x129c60e47f98a66 0x145c2538b768ff7 0x208e4ba84d2902f) (w 0x1bca412c91d0735 0x26b435781a91542 0x1bce41f89711096 0x182002c00501d1)) (q (w 0xf542d040e9820a 0x211602a8bc6820b 0xfda414c7a91051 0x18ac49e484d80aa) (w 0x235c12b8c489157 0x233636586e89193 0xa6415c80ab0235 0x267c0d782810d02))) (q (q (w 0x1b2c352831d0f66 0x236c435876d135a 0x23761af877510c6 0x16b248ec4fb1429) (w 0x2b8c2d8492f83aa 0x237635788dc92e7 0x1abc3ba892d0735 0x13e02783f692eb)) (q (w 0xa5a4c0c02b033d 0x18c438249ab8506 0x1d6440d45358a6a 0xa4407589d48e0b) (w 0x15043f2481b8956 0xd6456049d58a76 0x29ce24b8586942b 0xe6a54ec22303c1))))) (q (q (q (q (w 0x13943734aa184ae 0xc543744ac18d9a 0x11a449e4ad38d9e 0xb644674ae389f6) (w 0x816102893c95ef 0x234a580c6cb13d9 0x2d7635086a71202 0xc7c5b0c2530735)) (q (w 0x1e3e3b2878e96c7 0x182437384290cc1 0x211c418884111b6 0x18bc3c781b28853) (w 0xd8c1ac87a68367 0x2f165108a568f1f 0x1ec20d9c1b30e15 0x1a142d647b181a2))) (q (q (w 0x30c631389ed178f 0x16b2619c3550f45 0xa5a624c2230456 0x1db41cd879703aa) (w 0x2a7a62cc7d9135a 0x1cac51a4a9f8aba 0x13411d81cc9903 0xce41a24c8382b2)) (q (w 0x221c3958952868b 0x21d443f888910de 0x179c24a840a92a7 0x328e2a78422993b) (w 0x16f2574cae90b7d 0xdec0ff4ca58392 0x32a61678ca786ee 0x46008801703c5)))) (q (q (q (w 0xa52123c2470f45 0x2a4a655c1870632 0x8240f14a938da6 0x12542f9840a995b) (w 0x32c6317870a995f 0x77a123c24f048d 0x1e8c123821d01d2 0xc544d541df8eb6)) (q (w 0xd5c1b087a2848f 0x28bc0ef81dc849f 0x221c532890283bf 0x1d043a188ae9357) (w 0x32d651785ac9967 0x22ba65bc7451185 0x22e2396c72d0e56 0xa52396c72d196e))) (q (q (w 0x18b245cc1870646 0x1c82316c5950c76 0x6a42d84cb786fe 0x3fc06e80ae9973) (w 0x376349859a815f 0x166a07fc64918b9 0x37c1464cbb8bba 0xa3630e819e81bf)) (q (w 0x486090811d0739 0x21da65dc5951975 0x5ec4384cbd85ae 0xd9c2a54cbf90fe) (w 0xde21b3cc2f127a 0x152e1de83c104d6 0x17d40c786170b39 0x63c30b85a2985f)))))) (q (q (q (q (q (w 0x1df41df4cc18bea 0xddc3be4cc386f2 0x25b21e0c3c1077a 0xf041978a650efa) (w 0x1df618e86ee865f 0xe6a4b6c689052d 0x331614b811b0406 0x108a4b6c96d0dd5)) (q (w 0x19243238c3d0a36 0x1cac36a8c5d146a 0x33261c88722998f 0x1132665c6250e45) (w 0xcc44a34ccd8326 0x330a4a3c38d12ce 0x1ce42a5832d0676 0x98c13781fe865b))) (q (q (w 0xe2c1c281fe8677 0x6e404a8056870b 0x152e1098700812b 0x32661c3330df9) (w 0x32643780c9019e 0x333e24a86010ce9 0x3082668c62b0cc9 0x30b46674c218512)) (q (w 0x1c1a669c2790c02 0x284c01d4cd58c5e 0x82c14b4cd79012 0x1c1c236839a99b3) (w 0x162e241858a88db 0x7fa4c1c74d1305 0xe6a4d2c385134a 0x184c06e4cdb9536)))) (q (q (q (w 0x108a06ec8e10bea 0x9845074cdd8aa2 0x321e0c3c1143e 0x284c2dd4cdf81d6) (w 0x26ec6548a4499c3 0x27cc2d84a458512 0x1b02671c6270eea 0x63c4e14ce58bda)) (q (w 0x33a631f85ba99cf 0x7fa675c6271441 0x17bc0f84ced8c3a 0x167421d862283e3) (w 0x33c63ec883499df 0x7c264fc62f193d 0x18243e341f180ce 0x143428e84228f8f))) (q (q (w 0x33c667883a08a1b 0xcfe446833f1145 0xf02446c51f1791 0xf1c2d143c18302) (w 0xd8c66d48a38c2a 0x105422883fa99b7 0x130c4f64cf38822 0x63c3b981ee8987)) (q (w 0x1f643b68cc483df 0x2846508800c8ee7 0x2f3a382c7050c1d 0xb52662c8e711ea) (w 0x123c2c74cf58716 0x19de245867699ef 0x22a21e0c2dd0781 0x2f2267cc6b50d72))))) (q (q (q (q (w 0x6041964bc98aba 0x33ee23d8664865b 0x33f60b8825b0741 0xd2e1aa835b0695) (w 0xea67fc3651691 0xe643334d018c8e 0x3fc2858c3c8733 0x331e36a8a35198e)) (q (w 0x2186438830f10c1 0x192c22f84610609 0x9040a889fa860b 0x546329823d047e) (w 0x2ec219ec33d06f1 0x117c51a4d038bee 0x542682c6d50e3e 0x1d743f94151860a))) (q (q (w 0x22e43f54d07859a 0x2d0e1728b429173 0x167a684c63d0ce9 0x167a146c59b051a) (w 0x16f2685c3cd033a 0x19245a04d0d80a2 0x220a19ec33d14ca 0x30c25a0c8730ba6)) (q (w 0x1da687c97111e6 0x16f203bc12700f2 0xf8c2df412799c2 0x344602c840c99c3) (w 0x34223c1c3c70f05 0x24344444d0988fe 0x24b44e24d1385d6 0x1b5c28986fe925b)))) (q (q (q (w 0x27162ee8b4c8a27 0x9ea4e3c651138d 0x8d605480a1046a 0x1be2044c089089d) (w 0x22a227c61b0a4e 0x2d22045c6250c4e 0x2d7a293c681058a 0x10ac083415182a2)) (q (w 0x10ae0bf80a6820f 0x328a4e3cd05138d 0x41c6054b4d9a0a 0x18742a589c2820f) (w 0x270e10985a08a97 0x22aa682c649142d 0x61c14b48ab8c52 0x24b6496898c9a2b))) (q (q (w 0xa041af88250531 0x322e2af8c8a904b 0x30822ecc2890bb1 0x17cc4514c2185b2) (w 0x1b4635886d09147 0x2c32143c6b9050d 0x1a843df4d178d4e 0x37e35c80de8f7f)) (q (w 0x2f825ffc6b317fd 0x1a9461f4be18d46 0x31963508c64987f 0x1f6a68cc5c514a5) (w 0x1abc3ba47db8b9a 0x1a0635b86808eeb 0xc2a68dc6b71971 0x1abc29a430b8d4a))))))) (q (q (q (q (q (q (w 0x2be25280ae8a6b 0x2c724c1c1811305 0x1a943be4b1d8d4a 0xcbe16e832e8efb) (w 0x251a0d8c6b30361 0x191c182494785b2 0x343e3578d0e860b 0x30c2643c1ad190d)) (q (w 0x1acc2934c318d5e 0x311635c8c448a4f 0x331a643c6b7190d 0x3fc61e4cc78e56) (w 0x1a344d740ff946a 0x189c5a48ad910d6 0x17542e788c4935f 0x2b663938b78946b))) (q (q (w 0x347644488b51761 0x337268fc54519fd 0x5d44468c730f8a 0xb1468f488d8a3e) (w 0x194a477c35f11de 0x25420985bf08ae 0x15e1f581c100ae 0x2561c28a431349)) (q (w 0x18e222bc5c903b9 0x42c0aa46399052 0x24b6496839c9053 0x27ea521c16f10dd) (w 0x2c6a0e3c3eb038e 0x33762ca85df0c8e 0x34861ec86271a35 0x1f02691c3d71a21)))) (q (q (q (w 0x17344404d259062 0x17344504d2790e6 0x15442c44d298b8a 0x11f45f54d2b8a16) (w 0x21bc064896297d7 0x34b611f8cd692c7 0x22ea697c0d917fd 0x2d62698c8bd0b8a)) (q (w 0x166c14686f70056 0x34ce1e4876f0d7e 0x1dbc146802b166d 0xa362ca85e10792) (w 0x34d628785210845 0x21ec69bc4db10fd 0x22142ef8d3318da 0x12ac4aa4d338b2a))) (q (q (w 0x14945c84d398196 0xcf619e89029723 0x272c481c02b097d 0x20644784d3b87aa) (w 0x137469948198daa 0x1d0439488c291e3 0x230e04881588e53 0x17843b74d3d8ab6)) (q (w 0x35060c28d3f8b2a 0xa346a1c4df10f5 0x23c669988f110fe 0x7fa1bac1f706e9) (w 0x11bc3304d338466 0x16540ca89ca9a8b 0x34b6696803a9a8f 0x352618983230f4d))))) (q (q (q (q (w 0x1b54395855d01fd 0x352e255800c81ff 0x35362f78d4713a2 0x137c43d880907d6) (w 0x353e478851710ee 0x21fa6a8c2830531 0x353e6a78d5389ba 0x21dc6a780391109)) (q (w 0x2e4c06b403991e2 0x274425f86950956 0x23c61e487450a2e 0x1c225c9c2e919c9) (w 0x2154435830f14ee 0x1cfc5da4709935a 0x29de69f887a90ab 0x5740b58c8510d9))) (q (q (w 0x2234437831b125a 0x200c5ff8871098a 0x137c43d86a30502 0xd7c26e887f0a2e) (w 0x34e45bb800c911b 0x1bf443781f10d2a 0x24cc187831b030a 0x22343de895d17c2)) (q (w 0x21fc28b84df10f6 0x218448541f189ba 0x209207fc51701fe 0x6ca430c31904a6) (w 0x350449941b3954e 0x24b6435876d111b 0x1ecc07384c50365 0x22320d9c35f17fe)))) (q (q (q (w 0x24b40d987bd12ba 0x7c43a0888310c2 0x137c43d85a503a6 0x137443f80ff1112) (w 0x21ec43f828d0d46 0x21e417684df09ba 0x21d401c88850566 0x34ac3e2842281ff)) (q (w 0x15dc4388cbf1652 0xdbc38441b38e8a 0x21ec0d988210a8a 0x145c19e888909be) (w 0x1a8c01c86b90e8a 0x354c07f8875110a 0x10dc21140ff910a 0x34ac0d9cc730b1e))) (q (q (w 0x145c2bb8871197e 0xa3639e8bb483e3 0x2e8c176c4db10f5 0x10de07f828d10fe) (w 0x1eca045c08b0e15 0x16fa262cbff164e 0x2ddc00681c107d6 0xc6c43785251a72)) (q (w 0x13143de895d0532 0x1e8c00787910d32 0x1b4c312862f10c2 0x1694495870b0cf2) (w 0x74c1af85330502 0x31e443744c58bda 0x1b402b8d4d0a4a 0x2ffc436887101b2)))))) (q (q (q (q (q (w 0x1f644d68cfd1006 0x136c43d84c510d6 0x1c0c43f82810bda 0x15e441887906be) (w 0x542045c35f0115 0xe845ff815d01b2 0x22c43587d9135a 0x21cc12b87f910e2)) (q (w 0x10dc39d888300ae 0xacc260887906be 0x21fc299870310ea 0x215401c80ff051a) (w 0x17b4487405781fe 0x22c2ef8d128117 0xe402b88890566 0x3374211403981fe))) (q (q (w 0xe419e850f0a42 0xe607f80571112 0x108a02bc25503c5 0x61c622408b879e) (w 0xfac1e58d4a81ff 0x17ac20984150972 0x78e51b800c82a3 0x12fc01286990956)) (q (w 0x5462f581510972 0x12ac2038ca50019 0x12e40a883cb0d32 0x3fa19ec5eb097e) (w 0x1de406340ff8502 0x31c443f44378eaa 0x221426f84dd10f6 0x1e5a262c0390182)))) (q (q (q (w 0x2fd2384c36d0346 0x1f5c403857d08ca 0xc6c0b783e30746 0x21cc437842304ae) (w 0x13e4292850f0a42 0xa3443f833d18d6 0x21e42f58c991106 0x108a19ecba30e7e)) (q (w 0x101c2dc875588aa 0x12fc34c84a90866 0x17ac292895502a2 0x1c2c0738c9e82a3) (w 0xe743e788f315b6 0x30c18d816f0e26 0x74c0a8886f018a 0x21dc175828106be))) (q (q (w 0x1b1439f8879067a 0x21ec44185eb1746 0x21fc29984db1932 0x169444484c5051a) (w 0x54643a80390182 0x2cdc2ac854f0115 0x17ac487433d998e 0x137426d888510f6)) (q (w 0x3040a8833d10fe 0x23405040398072 0xcf6219875482a3 0x2b12203c0e71519) (w 0x3143af44338f52 0x2b9a262cd490186 0x30644c945eb8be2 0x1d5630983c90be6))))) (q (q (q (q (w 0x1f1628784a9096d 0x21c200ac0150315 0x186c21147d781ca 0x37436b808a8ff3) (w 0x143c21140dd91c2 0x218634a84b69043 0x22362d089810979 0x7fa496c54f1709)) (q (w 0x1b64673833b0c8a 0xcee2fa86130d26 0x3721c0c3811711 0xcee28b88e10676) (w 0x12a4322c9d11a85 0x1b6660f85170ff2 0x26ac1c0c64d0701 0x34c2470c5170dc6))) (q (q (w 0x11f42c249559872 0x2a3605880d69357 0x1b0a244c4890b09 0x1a5460e4aa785be) (w 0x2b6e2f88c6c958b 0x1f12475c51711d5 0x2b12535c6d714d6 0x145c5b786fd0b2e)) (q (w 0x1fe45fc8c1c958b 0x31b23fcc5170116 0x172445d4ac5958a 0x227a45dca35117a) (w 0x22ec450889d0b8e 0x227e2ac858c913b 0x21ba02bc05f00ad 0x3422450c87501a6)))) (q (q (q (w 0x9a40ff48bd8bce 0x21bc0b6886c84d3 0xcfe1a2833e82db 0x2d244f682f906e5) (w 0xd163648aac85f3 0x343a430c8610df9 0x19346644aad8352 0x7de0fb87cc964f)) (q (w 0x23cc4f683451a31 0xd164238831107e 0x47e08f811d0529 0x343c5a4822305f1) (w 0x165430242f991e6 0x1b423e6c5a10b46 0xf242074b298c4e 0x17ec3b74b378bf6))) (q (q (w 0x306601c888097f3 0x30e644085c51105 0x145c59986950c89 0x2232322c6131aa6) (w 0x238436c488d9386 0x1b4c12881f68db3 0x27b41a282f9034a 0x7de41f88f31a1e)) (q (w 0x25c447984c30b55 0xbe633d86790c4e 0x1992261c4a91371 0x211c41883451796) (w 0x12420543458c4e 0x1b6443c48e1882a 0x1a3449783448db3 0x1db44b882950532)))))))) (q (q (q (q (q (q (q (w 0x1a8c35e884b107e 0xbe4415492f8c4e 0x1aac1a28d190d7a 0x10b4213801c868b) (w 0x2bc58a893d03be 0x75c34486850da6 0x27b40fb81ab03aa 0x16142958aad1862)) (q (w 0x20c4368866108ca 0x211c3ce897111e6 0x212c420883f1092 0x92412886270d56) (w 0x2fb4478401d868a 0x16ac1eb85af10f2 0x14ac4f688651022 0x20ac33084650b0a))) (q (q (w 0x1af433c867b05f2 0x189c497833f003a 0xc3c30386d91112 0xff435588610df2) (w 0x274434a83c91a52 0x220c28b8b590182 0x743a28878803b 0x108c2ac89aa803b)) (q (w 0x1be430d83c90f8a 0x222428b89d10d2a 0x34a44418257068a 0x181c3228873003a) (w 0x350c4e886950df2 0x2602057cd530a2e 0x181c2d086ff0426 0x211c41888891a32)))) (q (q (q (w 0x34a414986a30d7a 0x1dfa0eac2570792 0x3464415882f05f2 0x222443a82a70c0e) (w 0x1aac441825703aa 0x1a541e48b591a52 0x7428b89d10d32 0x21cc6a980af0e56)) (q (w 0x764408d430c8a 0x1a7453283a7162d 0xcbc0168b7710c2 0x2be18d8c4e805b) (w 0x75623f848b0845 0x21fa0ebc17f14e5 0x22220efc7290676 0x13743968d530db2))) (q (q (w 0x186c5a6872083ef 0x222436a8c1f0e56 0x350a109cd5306a6 0xe6c12d886d190a) (w 0xc3c1ce815d1106 0x1af442587d91216 0x1cac28b86a30d56 0x7dc6a982131112)) (q (w 0x30e426e801d03be 0x77e00e84dd03be 0x7c20fbccb30675 0x77c1b788790e8a) (w 0xb45ac42139aa6 0x21dc3a28d4311e2 0x74c109891710f2 0x746a985170526))))) (q (q (q (q (w 0x2d242a281f0805b 0x220c5f3874511e6 0x354c0fb802d10f2 0x1a8c00e84dd0d56) (w 0x1d0419d402d83be 0x108c0ba8bea83e3 0x12ac3c18d3b01ae 0x27445ac87c50d32)) (q (w 0x350c28b83c90bf6 0x7c44418d1f10e2 0x1af441f88f31aa6 0xa4c00e86ab005a) (w 0x21fa016c1df0d46 0x2fe20efcc3903e2 0x7c66a189d10d32 0x354c28b88750326))) (q (q (w 0x7426e81df005a 0xb60f48414803b 0x10da00ec01d1101 0x67408241df8156) (w 0x7a601c801c820b 0x3461b83eb0815 0x145c5ac87c5019a 0x17840f4819d1aa6)) (q (w 0x746a18d3f0792 0xc6c0b7898a803b 0x7de253899c83d3 0xb4a109c2df1675) (w 0x210c35e42a7909a 0xcbe25384d085f3 0x208c1a9852b0e15 0x17c464b433b85a6)))) (q (q (q (w 0xd162f98afc867f 0x29a21d3c73d16f1 0xb7c4fa44278c7a 0x191607a89ce885b) (w 0x217a33dc18116e9 0x114c27146d3894e 0x122c32a80e289c7 0x15f2071c1f9083a)) (q (w 0x181c58e45378a6e 0x1f9427e84368db3 0x196c58e46f98eb6 0x1db4479885d0e0e) (w 0xa0414c88250f5e 0x1ca635986cb0d4a 0x1cae2a885090b0d 0x156e2ad8b8d0b0d))) (q (q (w 0x51a396c8ab1969 0x159c1fb477f8baa 0x72a3f2c4d309aa 0x208e2dd85b900aa) (w 0x107c21088e3093d 0x5e4254850b13a2 0x209628585850b12 0x20ea417c2c90b75)) (q (w 0xc04088483b8636 0x1b5c2548a5f09ee 0x162436b86fd0a16 0x2592088c8250a16) (w 0x15416a430185ba 0x210e2a68110904b 0x153c65b484d8e8a 0x2136426887c90c3)))))) (q (q (q (q (q (w 0x743a28aa71109 0x1fe2426c84d11c7 0x129c40b8acd0aa6 0x238c3a2884d10fa) (w 0x167410a87f4909b 0x238e57e800c842b 0x11f41f08b09045a 0x1144211447d8aa6)) (q (w 0x242e2a98b9a91e3 0x1bba497c00701f1 0x130a376c6ed0cf2 0x17ec2d149658a22) (w 0xfb42dc499d8792 0x182c08d49ab8c8e 0xc7c1888c908237 0x1c6e38d86529373))) (q (q (w 0x34524e1c5551901 0x1a745d24a69864a 0x67451e89ca94e7 0x2b363a38bb4947b) (w 0x18463d4881f0c21 0x167a584c31b0069 0xc7401a4b158bbe 0x2cce1478aea962f)) (q (w 0x1f1a5a6c7f3077e 0xc5c3758b758d9a 0x1b3c5ba4b8d8a06 0x2dd618e839a8d9f) (w 0x25d25cdc8ab0cc1 0x1d245534bcb84ae 0x2f9e2958b0c954f 0x61434486d90b45)))) (q (q (q (w 0x1b6618e82950532 0x2ff25f6c6131389 0x24043834bfd8922 0x307e35086cb0d4e) (w 0x1522622c42f0805 0x242631885499212 0x1c3a627c45107ed 0x33c40a3470f8a2a)) (q (w 0x31ae296878e828f 0x286a638c62715a9 0x134407c8c4f02f6 0xdbc2934c7989a6) (w 0x321621a85889903 0x153464fc5090b11 0x235629588d49967 0x2fba558c5191561))) (q (q (w 0x1a84365835f1342 0x116c1bf87229343 0x1ce42aa83f718f2 0x25607a809498f3) (w 0x171465ac627183d 0xa0418e8af4996f 0x33262fb8350998f 0x16f42dc823d0ca5)) (q (w 0x27d617289f499cb 0x30c2556c5c91559 0x1f044d6881310d6 0xefc48983bc99cf) (w 0x30451249138e46 0x33c62a98bbc944b 0x108a684c54d1779 0x16541f6869f09ea))))) (q (q (q (q (w 0x30d425583089a27 0xb640de81ea9a2b 0x269e4d383509a33 0xca43744d1f8816) (w 0x28c2194c7a90f8e 0xa2416b808700a2 0x2f263988bc89463 0x29e20a8c06502a1)) (q (w 0x25b2483c6ed120e 0xe8a4b6c95d11b6 0x1622694c25502ca 0x1a143754d2b8a32) (w 0x35261f684269a63 0x300a15ec1a90579 0xbc4814c038e92 0x352e1e48b8e9207))) (q (q (w 0x283a6a6c6150b35 0x352c4c94d4f84ca 0x115e12b84569a97 0x262a6a9c561182d) (w 0x51a4c5c6a5063a 0x2dd20a3c2570baa 0xac25d4d5584ae 0x7fa6abc4a7005e)) (q (w 0x23c2654cca9051e 0x16242c685090a2a 0x139c22c808a91e3 0x35662538b0b09aa) (w 0x356e2dc845f09a1 0x357622d845f09ad 0x280a686cd0d15f5 0x2c8c4814a0387da)))) (q (q (q (w 0x33de28a8cf69abf 0x358605880b90265 0x2c0a276c4ed0229 0xd2409d4b038956) (w 0x5ac1d14349826a 0x13e46984d638642 0x35962a68c169a63 0x1b663b688db0db1)) (q (w 0x210258ac5951629 0x22a36cc84b0db2 0x144425c4d678ac2 0x264c34c859e9ad3) (w 0x161a6b5c3c90bee 0x33425c4d6d8a32 0x16544ef4d6f8956 0x2ebc225870693bf))) (q (q (w 0x30c01e88f30df2 0x2bd428287cf002e 0x2b841ce898b131a 0x1acc36582810e26) (w 0x2b8619086a506be 0x2a925d5c1651755 0x213c4834aa58e6a 0x19de30c86769ae3)) (q (w 0x35ce20e84210a51 0x12825fac5f717e9 0x1f1457844a188a6 0x35d65eb83c909a2) (w 0x2ee26bbc0b1170d 0x2cf45d74bb9879e 0x1474041484f909e 0x90404b4083883e))))))) (q (q (q (q (q (q (w 0x25ee1b2897a8a3b 0x2de2500ca010e3d 0x2bc426a4b3d8e7e 0x129c5eb89cf0ac2) (w 0x6a44d74d7981ea 0x26be2e486af06be 0x3cc6bdc0ed0019 0x1c06b4b0b9616)) (q (w 0x35fe12b89ee9afb 0x36064d688111369 0x165e35f85971721 0x3a6c1c3f316e5) (w 0x2ccc1dd4a3b9476 0x2cce2b38d668777 0x1c1c4358d8110c9 0x3644e74d678d66))) (q (q (w 0x361608581569b03 0x199e2ea82510ccd 0x252e50f8d4f1295 0x2ce250fc74b1769) (w 0xd0a59cc5f30916 0x13bc34f43438cfe 0x2d605880b509a6 0x13ac6ac80bb0d3d)) (q (w 0x129c05a84b90976 0x185465d40bb8b2a 0x2405d44ef8116 0x2c6460383f68177) (w 0x1476230851c980f 0x115422888df0879 0x2b961af8ae49a9f 0x264c1e486991991)))) (q (q (q (w 0x10d424e832e9993 0x10842a687889ab3 0x25c44798bc49b0f 0x1a9c3c24bc58c4e) (w 0xfc58947858d42 0xf24578840a807f 0xf5c2d54b1397ae 0x178411e85bc9b13)) (q (w 0x193c32983e70b2a 0x308e20e8c228c9f 0x2526a4c5dd1a91 0xfcc26a409582e6) (w 0xa4407782d09b17 0x12ac0658c609b1b 0x19c1f28b369b1f 0x273c058800c966f))) (q (q (w 0x2c6be4d91977e 0x2d245288c309afb 0x233635088cc94a3 0x2aaa618c6db1799) (w 0x1c541694aab87aa 0x30f411f829e9b27 0x253261ec6d50e42 0x36562538b771b22)) (q (w 0x194a6cbc17f0b0d 0x2a644904d99847e 0x10bc3d24d9b8796 0x1ba437585410f1e) (w 0x21743688b0d0e0e 0x1ac43d7876d11e6 0xfc08d46b18d96 0x25c437586ef0d0a))))) (q (q (q (q (w 0x30c4d6876d11b6 0x209c4258841107e 0x1ab435085c50d7a 0x34ca01fc3270502) (w 0x7ac08dc2fd041e 0x54624681508da3 0xd5e1b083570eb1 0xe4a377c3eb1949)) (q (w 0xe4e14482ab0592 0x71450b823f05a9 0x108c53083f48f1f 0xb5422d8a1301de) (w 0x1b7c00585bd0b76 0x12ac34f8991060e 0x7ec0fe85950512 0x1e9406683928f4b))) (q (q (w 0x12ac34f83090606 0xaba1c9c2890b2a 0x6642ce8219019a 0xa242ca81c503fe) (w 0x185c6cc41c58726 0x7fc15287190b3a 0x1e3c16a82d10d3e 0xe4c14480b1016e)) (q (w 0x7142dd85bd08b6 0x86415747a58b2a 0x108a50bc1990b3a 0x20023c1c7830dae) (w 0xfd434f8783160e 0x34143c780ef017a 0x116c3d28a1703fe 0xe4c0e285bd0b76)))) (q (q (q (w 0x2f614485950016 0x12a40458d4d0845 0x14c16a83070d3e 0x7fc14485b707ea) (w 0x18f42ca8ac91696 0xe4e4e5800c838b 0xe4e1c9819d0019 0x7142de85b78392)) (q (w 0x16ea0e2c595017a 0x16de05e85950b6e 0x66450b84b30b3d 0x284c38c89670d3e) (w 0x16f4029878f05aa 0xa242ca83930392 0x32259c5b7017a 0x12cc0e286ef1a16))) (q (q (w 0x71605e85950b6e 0x2f62ca80bd0725 0x2f4259c3f31949 0x1b8205ec595038a) (w 0xc1c30f861b12ce 0x12b43f841c5883e 0x10ae248842a860f 0x134a018c0cf0061)) (q (w 0x15440a945b7858e 0x14c66f41538216 0x6740cc838505aa 0x350c44245bd8512) (w 0x21f405e85df0bc2 0x13ac21f84228c3f 0x44a275caab020a 0x12f42d085230b7a)))))) (q (q (q (q (q (w 0x344c27a83cf038a 0x3bc61a8d1505aa 0x250c34f84eb001a 0x187c1f983ed094e) (w 0x2f414485950b66 0x30120e2ca090227 0x41415786f5087e 0x3662082caab033a)) (q (w 0x170416a845f0e2e 0x12f607b81c909b2 0x32082c0d50209 0x1a7c25e8105038a) (w 0x17741448595094e 0x21f2082c113017a 0x177c08288851a86 0x194a05ec0bd0bc2))) (q (q (w 0x2072082c6e10842 0x44e653832b0332 0x266a0e2c0f7147d 0x22c2cd432b91b6) (w 0x12dc2918d7c897b 0x35f2275c69d14e6 0x12a425d84b70a22 0x284c0fe86e08b67)) (q (w 0x16f63988c4a83fb 0x88432e842f03b5 0x239c58e844b09ca 0x29c4383839b0d7a) (w 0x23cc3e8884110ba 0x1a9c3d7895d0eda 0x170618e86cb0d42 0x196c22584e503b5)))) (q (q (q (w 0xe6c53887070442 0x23cc42587d90d4e 0x1b2c58e842f107e 0x236c350831d11ce) (w 0x1454211461f9082 0x197612a8d628cb7 0x56a34fc1831215 0x1e14374846d085e)) (q (w 0x139436586a70d42 0x212c3ec86cb0dd6 0x20fc479884111b6 0x112c35086a70d7a) (w 0x277a0adcc1f16ba 0x5fc5c0446d8bbe 0x1a145d687248deb 0x82437447178d92))) (q (q (w 0x351a38cc31f0736 0x1ce41c047838bc6 0x1c6e11f871a8703 0xc02322c5570c89) (w 0x5e469e430186f6 0x122628a848882f3 0x2b123c7c73d11d5 0x35451e47a58e7a)) (q (w 0x207636d88608fe3 0x109a430c6a515a5 0x12b468444278bba 0x23ae2b28d4e895b) (w 0x101a089c37b0225 0x143c53544078d72 0x277e3528a689217 0x356a041c0090105))))) (q (q (q (q (w 0x1a944b64a0987da 0x28f63578bc492db 0x2682530cd1d1109 0x57c03b49a18d4e) (w 0x57e63c83f880ef 0xfe639a86db1259 0x24b64448c0f0845 0x1a4c4c882310b75)) (q (w 0x29ae085842294d3 0xc94466820b0ed1 0x236c425876d0d42 0x141c3df4a739082) (w 0x1b2c35087c70652 0xca63cf87fd0836 0x1baa3cfc1f9148d 0x24623dfc6cd09ca))) (q (q (w 0x109a3fec5950bc2 0x34211835107e2 0x12ec581843f0952 0x542213c595097e) (w 0x14645e441518102 0x291e2aa8bbc9233 0x2f92562c74116dd 0x17c45db4ac98196)) (q (w 0x155c6428a1a95a7 0x2bce24d8af29437 0x1a6c1478c2f03fd 0xcd619a8b948d37) (w 0x88e111822b0b61 0x2eda115c551193d 0x23ac2c645fd8bfa 0x162421a858c960f)))) (q (q (q (w 0x2e06140898c96df 0x2b925d6c43f169d 0x3602572c5bb0c4a 0x17245294bc58a56) (w 0x2f2628c8b7c94a7 0x20fc4d689710fdd 0x14244e847ef9096 0x299c3ae4be58952)) (q (w 0x95612a8ace8ebb 0x83c5008a2904f9 0x83e1bf83bf077a 0x9f6397863b1475) (w 0x1b121dec189068d 0x20044c0472f85b6 0xa24168480198c2 0x28060608b869303))) (q (q (w 0x29405480430a39 0x358a514c07f0ce6 0x6942d64a3b84b6 0xf4425f4c0f8c56) (w 0x292652487f287a3 0x278a134c27504d1 0x8c3b74c358042 0x304a625c699171e)) (q (w 0x26443924c6186be 0x5ec4984c798ca2 0x1ce440e49318e9a 0x7fc4c88762903b) (w 0x3216312877e8ec7 0x29234dc69b059d 0xc0434d4c9f8102 0x1a6e0358c628603)))))))))) (q (q (q (q (q (q (w 0x1ce4196894b041d 0xcb63058666841f 0x17343798add0569 0x212c4d6835f0352) (w 0x1bce02381d08ccf 0x35b24a5c5191b2d 0x1ba256ec55d02ea 0xe6623786090732)) (q (w 0x13a237c4211861 0x15642c5404f88ba 0x30c61938be08b17 0x21d2631c49519a5) (w 0x33c421143398672 0x17745a544ad895a 0x1b6c3904ca58b2a 0x2f0468684d899a7))) (q (q (w 0x1654253839307e6 0x25de3a0897689b3 0x5c06d80e1086d 0x262c4c680db95ea) (w 0x30ca21bc35d0502 0x1dec06380df06b6 0x5c0c5878d0f16 0xc0e18181fe81bf)) (q (w 0x27b23bdc0bd10e9 0xd3443a478d99d6 0x30ce3a58b78869b 0x23e2675c0d111c9) (w 0x18ec23648f981a2 0x33c6601888288db 0x273a684c2df13d5 0x23e40064d1381da)))) (q (q (q (w 0x24a625389291a26 0x18cc0d68c87045d 0x25120d6c36d044a 0x43636d855f021a) (w 0x305a112c1811a55 0x1454114422f8abe 0x305e1f2840a8453 0x21d2643c5951a3d)) (q (w 0xa143d54d1585ae 0x154023840c8f57 0x3476029840c80ab 0xb7413c86010d35) (w 0xb4c3ae8ca89a3f 0x1fca3aecca71522 0xbfe533834f05fe 0x23321a7c3bb1a0d))) (q (q (w 0xa2417f42f985f2 0x2dc433985e71492 0x12543a6884d076a 0x179c1f38afc8777) (w 0x11f432a867494cf 0x25e45fb4a91892a 0x86433989798caa 0x1d34653837b074a)) (q (w 0xed45a643a5892a 0x7e44bc426784ce 0xefc24a86730776 0x1d341d282670e9a) (w 0x1a5c52442679306 0xdfc2aa8a0d0e46 0x1fdc010876a874b 0x99c10c82ff033a))))) (q (q (q (q (w 0xe944c1884d069e 0x1d3468f849514ce 0x2bac2f98a90833b 0xe940ce837706f6) (w 0x12545338d1f0e9a 0x866193886e833b 0x99e351832705f1 0xbfe3a68b391641)) (q (w 0x2dec2a68b390845 0x2fda17fc74d05fe 0x153432d434f87c2 0xbfc1db858d0b1e) (w 0x1d3424a834f033a 0xbfe1398676833b 0x16bc2ba89e707f5 0x107c24485151262))) (q (q (w 0x1c24a874d083a 0x179c60d434f833a 0x16bc25f83fb0042 0x1c24a84230a12) (w 0xf8c64e43b58796 0xebc1db8b6c8777 0x16340bd89fd1456 0x12543a68b3108b6)) (q (w 0xed41dd8d1f000e 0xd3c24a83450796 0x32ba0cec883033a 0x1d342c684590792) (w 0x1141694345892a 0xf94037434f808e 0x12541e487ed0816 0x319a1dac1830be6)))) (q (q (q (w 0xed413c8ccf117a 0x108c24a874d0be6 0xd165f28423068a 0x220a1dac625183d) (w 0x108a1a2c19d068a 0x17cc23e8a991aca 0xd160ce8883068a 0xf0417f8a990eb9)) (q (w 0x1d3442682dd0c02 0x19cc1d28654876f 0x9cc33b86190bce 0x21344c1875d03f2) (w 0x9ce20e84950e9a 0x17cc17f819f1145 0xedc13982d70e9a 0x28c407d42739532))) (q (q (w 0x24c40588a8d0aea 0x322424485150452 0x3ee20f841d0e9a 0x21c06b84ab1885) (w 0x145411489310aea 0x9cc07d8c890912 0x6741a2841d083e 0x108a043c8830e9a)) (q (w 0x3ee5118cf71966 0xa52043c08710f5 0x67619288cd0416 0x9ce1b583711279) (w 0xb5e6b789030019 0x22fa17fc0210019 0x13fc48e4345803a 0x1d943e58372874b)))))) (q (q (q (q (w 0x16546778b1486e7 0x109c5a743b78bbe 0x34fc1e48d0b054a 0xf0651385df0b2a) (w 0xf861f98d0d1b15 0x2f9a1f1c7c50845 0x21f414b8b0b0d06 0x218c42e89270eda)) (q (w 0xc74352896d11ce 0xa52213cb1710e2 0x12cc060887d0d62 0x206c2548ab30972) (w 0x13e4281886f097a 0x222458b8871084e 0x2f443a831d0d4a 0x16542ce802f030a))) (q (q (w 0x19a42cd87f50402 0x18f44438c9b176a 0x3c31280bd18d2 0x2eb2213c5df0b2a) (w 0x165469d862107aa 0x274c006847d8bbe 0x3c38884898b2a 0x15dc5da87510b2a)) (q (w 0x109e2ef8427072e 0x15d643d84db10f9 0x165421386ef0966 0x188c3fa44278bbe) (w 0x274c69d800c8b5f 0x7e43fa86f10dee 0x12cc2538a090ca6 0x177c05e8c9b0d7e)))) (q (q (q (w 0xe443e46018b2a 0x180230cc0bd084e 0x16540078619121e 0x326443b84270bbe) (w 0x53a007c877084e 0x12cc5598291095e 0x21e2213c5df0b2a 0x158c414400f801e)) (q (w 0x158e16f8a268967 0x67a007c877001e 0x2f45a782171aae 0x7e42d74601962a) (w 0x108c64683071426 0xb244fd83ed099a 0x16545da8a270586 0x289c41780bd0bbe))) (q (w 0x177c2ca8a9907a6 0x35943a842c38c02 0x289c160808b060e 0xb0c3008563176a) (w 0x16e41f68b1b0b76 0x160c5950bbe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3172975101312455720964),(7,136904700600374),(8,10920940892388331790341),(10,1315075283132653581),(14,16979533911),(15,7674638256168252850309),(20,108313439240333),(22,70125372288514444963946661),(24,59244043621148172366184581),(26,4685909879624235917343),(27,886400735277397600362601693191),(28,139103724535895),(29,130857387352233),(31,2535600816101920712773796196843549),(39,126457260597391),(42,936859236566360199),(43,89464347903048400192700433),(59,5760432131980570209328342092644369),(61,37783433305389451108974621),(65,68009641239055924328562821),(66,8191210137328704143390),(67,1013416031312281672),(68,1052282282320960853229552525329),(69,14631420101),(74,67103315912816914783772817),(86,1724914395572043808),(87,11806208975238309601309),(90,8338914727846705537171),(93,127008291610771),(94,15503646901),(95,968373436358566035),(100,99515802632220),(109,160624078421806672051872830817179434975253),(110,9445872508950931947689),(111,6287762398345927396357688806047765),(113,628946386297930151885490462885),(116,2656412220204165152772),(125,1153054010859249824),(126,1017933926738911410),(127,51509349549918677013035279974718914564),(129,23576857594774246954082331),(130,76776087835077566113726638),(131,500916249433740749382464885348342731997225),(132,9408654724793481027741),(134,631415919036265033522105000068),(136,1153060607929073883),(137,106115691372725),(141,12819341489),(143,11363613213309903577117),(144,11806335077677747380245),(146,86867928686625),(147,76775645027646455489609894),(148,544759509646406076895413289100),(150,62870636581021727692275848),(162,17531416839961858464342022),(163,279807697917532493240246542368),(164,14093884489946423287870),(165,67405731727066671241920652),(167,137454457340082),(168,61964864567030738534408327),(169,68010157743385838343037070),(173,2576175541247722071355509870936124),(175,5172583969359073119696191598248070),(182,85771571437601),(188,8301967182756440096913),(206,940927521831035346569444827156),(214,70622499146272975151635090492348579887),(216,4686022490505305563183),(217,9445872500154839023776),(226,8523364137141049639047),(227,1121523314298577031),(234,132505782591689),(235,8302034753246343700625),(237,33854018585810625662386222),(239,126113435359428612),(241,8560329705969767489668),(243,10921215642752396894246),(244,287231407963689860433635999773),(247,8560307158836116242568),(248,990884837760901207),(251,14429618309),(254,76776087835077566113988807),(258,27203708975711765798461486),(263,631421963886624947013768446109),(264,9445818464106941382829),(265,140204444229815),(266,8707908162161353228429),(268,85770296074293),(273,108203214755541697383882799),(274,1153045214564720797),(276,123708817088660),(277,1153045214363123871),(278,122060220588179),(279,140202431144086),(282,4868293345967529398097962876371080),(290,3449161),(291,11363757363134139375652),(295,1783461190794838047),(298,257511175503508768520681955336),(307,314474553374993096960435986461),(308,132503634845841),(313,38386715538020300621185055),(318,77078208564476386293039201),(323,1396163716931960851),(326,139104932913377),(330,1387141674136010772),(334,314473646385435442613838397520),(335,1153061709319880926),(339,569514685130579030131716055190),(340,846777897163571333),(344,74960485212607560323203220),(346,1396149973036613654),(350,93696104915636158239940630),(351,2576175538829575279709225532833823),(352,75264487780149766047326376),(353,75264487748615770415104151),(354,3137847),(357,105014636109975),(363,120958427111558),(374,13422567511),(377,109960826789897),(380,314474553374993101358751350844),(381,130870721258093759498174490),(383,81923415285894),(384,72844901930778956215427222),(385,138001394286764),(386,591805161882311353947127013526),(388,124258908332187),(389,14020088513050473570349),(395,14020088509750529450013),(404,517250301749860366105474200595580567633966),(405,15385579921719079895100),(406,111225787599515054718165033),(407,14899929286),(408,103915996954781),(409,139100905971886),(410,1139548160517324957),(411,623979815286658158755778363540),(412,139101174472756),(413,945851176566060885467527635054),(414,131406270963909),(415,16980582641),(417,15385147572855914594364),(418,1139533865389334624),(419,224851335888900),(420,5111711971772587458231506138464396),(421,19647369106213181461676036),(422,77078282130749906077515828),(423,855785096552194183),(424,9298240004618700030148),(427,1751935993403244575),(435,1947346557761733558664032065798188),(441,19345137664825822487609374),(442,38083487868852574695555102),(444,140200686117036),(448,1148541613930717359),(450,105015642783903),(452,77077913146324987896111249),(457,1044959370511794310),(460,517290344743235863483545615603144143151137),(463,2576145825245948775514051426254880),(466,314474553005990655443782287404),(467,139104932864201),(474,8818115693113439486014),(475,9298280541413728157860),(476,41875712499085481434906002851697655968),(477,8892371098750877769924),(478,15089675365617135403014),(480,1135044010798817461),(488,120960037585029),(496,574474002033395903085571014791),(497,139102047011012),(503,999917328669073543),(508,1148550411634614491),(511,1153060606586691772),(512,131954818285649),(513,3542193746400837730332),(515,11437373169107428777991),(525,224306412503116),(531,75567051244912755420356773),(532,933444573054567718107344601165),(533,68009641311112967805321352),(534,136904298733751),(536,126034501605920164077404172),(537,33854018585804027250196524),(539,20771581045694277783865988557075374108),(542,1148536116574019782),(545,12027736547755672788998),(547,933445177517486532621052477519),(550,846777347407683748),(551,1153060609606656157),(555,89464680079549715785760804),(566,1148554810352263294),(567,9445881515601102094555),(569,9408965508355497320620),(571,292173496529775496914805170198),(574,1135044011403042949),(579,72845418376549429549342860),(580,76171551129286756896530566),(590,8855446076609772716231),(592,8855446084306689687696),(598,1013428127752880263),(600,9408852893621573304462),(601,77077101530108795473338518),(606,1062977070576648398),(609,1148538865956675741),(610,2250741493063529701382),(620,5152326320672602171999086942945426),(625,67405252300894482151415941),(629,923345687831535751),(630,995397782834733202),(631,1085494518420717773),(633,14698111124),(646,123709890871453),(649,1139540462795194525),(654,131402243891334),(659,314470925933343354736255344681),(662,1824027674583752780),(666,14093884496543895789647),(667,106389051208812818512216095),(670,1824010081726464031),(676,29017724957496355706208286),(677,9445872504003532390573),(685,68010194853064910488985750),(689,136904701386935),(694,38388006895667805359087654),(695,1144037465621446814),(696,9371954918371362455710),(697,1148557009912176828),(698,14362935393),(709,77380661380305079072579744),(713,26643054691),(715,9445872513347434848413),(727,623994323909315712178925699240),(729,120409678053511),(730,3449129),(731,8191322758108465799351),(734,1148554809278128309),(736,765085332285368784425711026229),(748,100617462030469),(749,963883583378350217),(757,17114800369),(766,136905372737737),(768,9187518998431934111912),(776,4575283464424686731308),(783,933445177628180501811991920693),(790,140203907670182),(795,8523395679382683246727),(796,38085258954455229361668140),(801,1148550411030372524),(802,123709488029855),(807,9372026984761090752713),(813,123709890969806),(814,11806479192864413949969),(819,7647018130938571280943393435738153),(829,9187491980684071280797),(830,136901613240372),(832,11437445230550093045801),(835,3383639),(840,130568490055422470280331314),(845,8560194574893215719557),(847,9445746393866841890961),(856,6267579042081556650615579479605292),(871,4612240023311276949550),(872,57733181584613656612864136),(873,120960910549198),(876,933476914550401066389675089940),(886,1711436585126035516),(887,8560329705973458854023),(889,1035927981531652233),(890,77077913344508114605678737),(892,309513120224685469469543284740),(898,4132561606655657492524),(900,93696437024583479422476329),(901,1720444884026638398),(902,1445725306757038142),(903,1153045213423935648),(905,38385793119740276106379296),(907,7261734054629726861080875672330310),(908,940931148534693700615275003949),(909,1080995317175402687),(916,2576175538828136249009048058765332),(917,1013430326641557663),(918,32702415033070578003113040758655086730851008004100),(919,136904768413877),(938,139104395796628),(939,3481897),(940,213858904293420),(941,218254266122244),(943,222652312633348),(944,6789226077373397647508),(945,9408857406568660320428),(946,216057927548972),(947,126035128903311657187844116),(948,11363716799950899028004),(949,828762948898160788),(950,3547445),(951,127558517072036),(953,71946818192323540885839204623788949510),(954,14093884498193834369086),(955,126941712344346214680379418),(957,15503646772),(958,14020088505352482988085),(959,111225344864155832655675433),(960,519972560685230351204675234091710829395999),(961,15503532165),(962,4686036011203080978492),(964,1035949974515990728),(965,3252517),(966,7748766872050815147554488925798470),(967,139104932864148),(968,3252519),(971,11437512784544503603238),(972,62871706505693199774892168),(973,11437373174605322436639),(974,3547433),(975,1135012671898640540),(976,7261652348470038079608838326902822),(977,217707194990636),(978,139104932864188),(979,222105241501740),(980,224854020571180),(981,1032478869355459468289835966483),(984,14765236357),(985,11437553318590417379366),(987,15790975927630359339028),(988,14020592917858611003484),(989,3514711),(991,14020088509750731038780),(994,16980336836),(995,37783101318059662709833774),(996,9408965514403885097150),(998,74962256316221865793487012),(1003,86867257516055),(1004,3547457),(1005,89464975227449398050234376),(1007,1121500770886664244),(1008,114855184725738376880095292),(1009,299617157098853693286259228704),(1010,69521167673658756234920070),(1011,1134992872366907445),(1012,6247269378149671555080554283057156),(1013,6247269378149671555080555692457990),(1014,132506252288136),(1015,933442456770242035414397665302),(1016,127555698335877),(1017,69520245219352135872135336),(1018,8707908162161353261224),(1020,1153060607929041102),(1021,139103322169540),(1022,127008023060646),(1024,66498668616633656997617798),(1025,11437373174605322534943),(1027,3514721),(1028,127006882062505),(1029,140202833862860),(1030,2576175538829538314154138227048489),(1032,3449191),(1033,3481959),(1035,139103322169477),(1036,1153061709319733421),(1038,1148541614736023735),(1040,139103053660364),(1041,71939646596776408078729384),(1042,7342659925882862485639),(1043,4464580473187998277652),(1048,3481969),(1049,299617157098853693286393544736),(1051,124826092412252981700476978),(1052,299617156655956188533887336477),(1053,2576165636215955190222519139557405),(1054,299616552193046385068060434461),(1057,1153060607929049303),(1058,118211594215559),(1062,139103321989303),(1063,3651220004337564696208417439096887),(1065,9445818456959444811983),(1066,139104932913345),(1069,8191075032088595030158),(1071,120960910508238),(1072,1711436585125765173),(1076,14130642861308592652320),(1094,584376010969020972419532619944),(1097,1148550411634270377),(1101,1049444274347180072),(1102,1080990367829262441),(1103,9445881507353288368288),(1104,9999646748),(1105,132504910110884),(1109,34156250045217882449068076),(1114,15637348424),(1116,6247269378149671555078905619709958),(1117,1080990367828746281),(1121,67103020796430335752716433),(1124,11474383756343523115049),(1126,14020097521899533074492),(1127,855785096552554646),(1128,6936804533563372576901),(1129,14093884498194169839678),(1130,14094316844858378477599),(1131,3383607),(1132,14093884498192760234015),(1133,3416445),(1134,38388006967746290789048373),(1135,1153061708313116883),(1136,1044949476249731207),(1137,8560226109437932355718),(1138,86321663099012),(1139,14020097521899197399100),(1140,16846127252),(1141,1153061706769506511),(1142,11437512784544503603222),(1143,314470925933311831188131192863),(1144,1153045214564769952),(1145,3383679),(1146,3137917),(1147,1013428127551529110),(1148,115462211084421),(1149,115462211281029),(1150,2535603292889062664220725840937040),(1151,1148557009912430812),(1152,1724945185656176744),(1154,108203214814092343112425542),(1155,309519165960660268824102510624),(1156,2576140873485865556092630396928030),(1157,140754468806875),(1158,1148557009912398008),(1159,140204713124072),(1160,3121461),(1161,633902378396380563593334554784),(1162,9408668240540568117398),(1163,101709120978984),(1164,1148554809277931677),(1165,2892097),(1167,15827743316089871400992),(1168,127008023060630),(1169,101712879157288),(1170,120960373596361),(1172,999917328266420381),(1173,14093884496543291547703),(1174,633898146455017629239802724478),(1175,819742003734659205),(1177,11363739315200122454036),(1178,2393604140929220610521119093997616),(1179,136902688039081),(1180,1139543211977179324),(1181,3514653),(1182,3320765255823988736044),(1183,7932928714643804070023),(1184,103366442524819),(1185,12147925126),(1186,968384434159108228),(1187,77076068480927015890034836),(1188,9445872513898734166197),(1189,1013431975908974737),(1190,14765711508),(1191,314474553079777614144353992736),(1192,855785096552300691),(1193,567521729212481564),(1194,1080990367828877417),(1195,121510666289309),(1196,14832746653),(1197,1044947826982305928),(1198,3416373),(1199,112713432014995),(1200,8781695141206178586793),(1201,9334881264245931032604),(1202,140202430685341),(1203,140200551833772),(1204,38388006850631808615448607),(1205,3449209),(1206,15385147558008749203492),(1207,3732416506929978754610264835981447),(1208,3383655),(1209,93998336402091954315771942),(1210,314474553079777614144354091056),(1211,9335137992517187403981),(1213,314474553190408538990575878175),(1214,703187724824897537175839735820),(1215,292173496603584993958035767328),(1216,828762948898177174),(1218,309521886338902304169849552916),(1219,14020097521897922011165),(1220,37783433390982034291671069),(1221,37781330218939061262123040),(1222,287221736446443471758726266900),(1223,112713432014996),(1224,140204578291884),(1225,14094508180),(1226,309521886338974364513270726688),(1227,37783433354935644281241632),(1228,11843278096073809510408),(1229,14020520860264573075516),(1230,129755862343844),(1231,114852565098911132782436397),(1232,63478344906699133715565043604680835127),(1233,2576175539735826751410799137669158),(1234,549700692219197856098387468438),(1235,9298240004618700071108),(1236,4132561614353581309996),(1237,9408884439714182652111),(1238,3547447),(1239,38387564200847577683779625),(1240,828762948898234525),(1241,1121496924677243028),(1242,7261870196599025378302320429162534),(1243,37783212016539602115731488),(1244,314474552415622775944287592494),(1245,828761849185280148),(1246,71333560125763489279221905),(1247,1121499673590669476),(1248,1121500773102297238),(1249,1148557008301646014),(1250,132506990731428),(1251,77380661434356521609183406),(1252,14093623317),(1253,127558516768901),(1254,62870636653085369849487502),(1255,14899929238),(1256,14765670601),(1257,137454121574547),(1258,1783495277803135052),(1259,828761849185075333),(1260,314474553079800153585719427120),(1261,2576168112700828905866535981408297),(1262,255035295425001063863829135382),(1263,11363757328498919055401),(1264,8560226109437798293637),(1265,14430011540),(1266,14093884498192089227295),(1267,9408924972109419585729),(1268,140754200109240),(1269,16711753912),(1270,14093884496544566927454),(1271,314470926191642825358326612016),(1272,2576175540341064627155384631164976),(1273,3137895),(1274,136904298733749),(1275,1144019871287582878),(1276,127558852591782),(1278,117658348609669),(1279,66497856833787026402869393),(1280,14430052373),(1281,1040455223410835663),(1282,1040455223679312073),(1283,118210788761747),(1284,8560329705974398599375),(1285,968374535333134468),(1287,106115557081245),(1288,7342632904285098229892),(1289,1144046262788087982),(1290,14093884494345342033979),(1291,8560307163234766790804),(1292,136904701452472),(1293,9445746393866707402911),(1294,103367511432038388318232598),(1295,136904701649089),(1296,108203399286036679835312198),(1297,9445818456958974943392),(1298,13154099221),(1299,16711999672),(1300,42540184510202357164846572338834284689),(1302,7748766872050962707996279720042534),(1303,31131979875570177766735876),(1305,1035937873579024425),(1306,1080990361453142057),(1307,1044962122310688903),(1308,2576175540341064600133237111128112),(1309,11806479219254303629329),(1310,124826276857169123924820030),(1311,8523224525002509566087),(1312,886400735498763035596462563366),(1313,85768417058849),(1314,9371774752393350267028),(1315,1148541614467727495),(1317,828762948898250902),(1318,8560329696077853819015),(1319,1148541614467727510),(1320,63477898356985088577031112086896042078),(1321,111225861386506744732450857),(1322,131951059410985),(1323,14093884496544566927422),(1324,127008492937417),(1325,6494006103054195196039),(1326,1121500773102297223),(1327,139103322128532),(1328,123703514824776),(1329,106115355779217),(1330,139101174472878),(1332,77078282337941882249027756),(1333,927853684095951003),(1334,14093884498194169970750),(1335,1080973869852729385),(1336,14093884496545103724606),(1337,113945944534689999508381741),(1338,138003139313814),(1339,15503491144),(1340,11806425149670160670752),(1341,1148536116573946015),(1342,108202698242201285109932073),(1343,14093884489946423025695),(1344,7674777890300112208007),(1345,120960373399709),(1346,139102315258013),(1347,93699942342885263777652774),(1348,1148536116574019785),(1349,139102315454665),(1350,810733704968315012),(1351,13577871053491706593360),(1353,14093884494344268242975),(1354,14765670421),(1355,14020088509750529458235),(1356,118209782145156),(1357,14093884496544902029359),(1358,89464347858003058472853512),(1359,1148557008301383839),(1360,11806425149670295044137),(1361,11437841578103627202598),(1362,77077913376038260135559344),(1363,136905372475575),(1364,8781695141208057897161),(1365,120960708673669),(1366,124826276857168573564903465),(1367,11806488233050628382752),(1368,123709488013469),(1370,77077913371529712034717864),(1371,122060220710935),(1372,7932955736241568268447),(1373,118207567093831),(1374,118203875909655),(1375,1441187618040832017),(1376,14020088509751603486811),(1377,9298167939327006572692),(1378,1139543212715417788),(1379,5172633490890096238072543470485671),(1380,14765236371),(1381,63473212942076378570752009616767696940),(1382,136905372786913),(1383,257511175503540295367743766536),(1384,968389382095954055),(1385,16712081633),(1386,4685968444011913281567),(1387,9335115471767049961629),(1388,140204713124041),(1389,139104932995297),(1390,1148541613997547677),(1391,8560329699926614810760),(1392,38388006751547119590703133),(1393,2535581004225219883821356227608620),(1394,7748454942596971277128920061190199),(1395,140204444623080),(1396,945856316234855744563084771390),(1397,132504104681649),(1398,77378373745326615895974033),(1399,70126220933327874010955926),(1400,981902929958609095),(1401,72846082454832482526281868),(1402,292173496603584993957834391574),(1403,855784546662424726),(1404,118210990350469),(1405,70126220951332925597876358),(1406,1044949476249747589),(1407,1855518784765689888),(1408,14093884498193834369118),(1409,13154820243),(1410,1080995317645164735),(1411,77380661308245835431665824),(1412,4685909879623765975069),(1413,1040453574142976132),(1414,14093884498194169970782),(1415,828761849185288349),(1416,11437445232199360462895),(1417,9335097456271780610249),(1418,136904701411492),(1419,4686035998006323879967),(1420,140202431144134),(1421,9408961004756541432034),(1422,14020088513050138124341),(1423,1076486768202145926),(1424,123709890871500),(1425,15101305038),(1426,123709152673988),(1427,9445881505703953555615),(1428,14093884491596093415511),(1429,2576175539736601708340871393149008),(1430,139104932864184),(1431,140204444491960),(1432,1035950524204638342),(1433,122609976516767),(1434,1139548160853287132),(1435,936862535436804231),(1436,1153054009516957872),(1437,140204444229816),(1438,139104932667585),(1439,314474553264218049226603929629),(1440,131952670613609),(1441,139104932602037),(1442,111225344855152483302244369),(1443,8486470663288422318214),(1444,14093884491596093440062),(1445,1085495068713197741),(1447,136905037242564),(1448,52896666541324006669254792),(1449,100615985488004),(1450,101167217918085),(1451,14430027926),(1452,14765596820),(1453,1121523314097315975),(1454,4686036011203080994878),(1455,136905171460193),(1456,11806425149670295044141),(1457,11806479219254303899693),(1458,14765711556),(1459,828761849185149061),(1460,9408965514402811355326),(1461,1035925232349929606),(1463,1153045214564819104),(1465,118210789040263),(1466,11806479192865823432752),(1467,14765670533),(1468,17181909193),(1470,120959769223301),(1471,120960373203077),(1472,287221736446443472858439221268),(1473,9408884439714182586569),(1474,9445881521099398504670),(1475,14430052500),(1476,9445881514501254799550),(1477,9445881516150522241214),(1478,63140865388220205712173265938026971165),(1479,8560239617486827618436),(1480,1153060608667033757),(1481,1153058409308233897),(1482,1139548160517439645),(1483,129757942980772),(1484,15975389310328519335968),(1485,61146779985817827149719797685241200684),(1486,118211594543254),(1487,140204444623049),(1488,139102650605716),(1489,140754200355017),(1490,14094540948),(1491,1148544913002610895),(1492,140202162643094),(1493,11806208975237504294929),(1495,14093884498192558989367),(1496,140204444549345),(1497,136905372737720),(1498,17181909223),(1499,136905372795105),(1500,15101173908),(1501,9445881507353287975057),(1502,122060220809351),(1503,14899929223),(1504,628946084066479763374172848263),(1505,75264155684704446714396840),(1506,14429184023),(1507,108203399286036679835312166),(1508,123708548292741),(1509,314474553079777614144354091049),(1510,77380661420845722727334094),(1511,115457101809195093984813111),(1512,11363757332347545362452),(1513,940927524376686025993053708338),(1514,93091568047714663261249556),(1515,139102650998985),(1516,8892375592454497796232),(1517,138003609215111),(1518,14094508053),(1519,123708548292756),(1520,11363739317949035880468),(1521,14765711561),(1522,15101288649),(1524,13490094227),(1525,8302025738900263403679),(1526,139104396042404),(1527,11806488200064943972400),(1528,1153061706366836926),(1529,999917328870293636),(1530,136903157948614),(1532,124258304204964),(1533,8781695141207319584934),(1534,8302034744997187920017),(1535,11437553318590417379350),(1536,111225344864159680946511889),(1537,16712081601),(1538,1135039063399170237),(1539,77077507502626044510847176),(1540,136904701288617),(1541,111225344864159681416273961),(1542,9187518998432269648040),(1543,886400735609443500039457857577),(1544,132505581248713),(1545,11806353092076257116189),(1546,69521425950599287018160262),(1547,8560226112736668975239),(1548,139100301344855),(1550,139103322128580),(1551,4686036011203483729982),(1552,1040432131384615062),(1553,1144037465621373086),(1554,2535600817613557656686691864543261),(1555,100617462030484),(1556,936859236700397701),(1557,8301958157414907936913),(1558,72241878047169870420320452),(1559,132506319167657),(1560,93091900341310668878880788),(1561,136904298799297),(1562,118210654445701),(1563,123709689569481),(1564,131956831363177),(1565,9445881522748464226476),(1566,1153061709319749852),(1567,14020088513049064284205),(1568,8855405520568055570473),(1570,4021822604766240948252),(1571,131957436235919),(1572,108203214755541699262930991),(1573,70125482968978886885703817),(1574,2535600817613557656686692804059165),(1575,1035942826683719814),(1576,140202833797270),(1577,1139538264241643693),(1578,130857387614409),(1579,16711614633),(1580,71946858883413538964472055771764768809),(1581,136904768495797),(1582,1148557009174143198),(1583,1693419988130267191),(1584,96718751479049958212427805),(1585,5192893615155299808378178881724585),(1586,13872514559911377379369),(1589,38386973868998526354579500),(1590,139104932921569),(1591,139104932602039),(1592,38387564200849226951163935),(1593,1153045214430617760),(1594,140204444623079),(1595,136905372795073),(1596,631421964071223004235155488940),(1597,139103322169492),(1598,13872496543863466238055),(1599,13245334269153927553118),(1600,314470925933343350887830331423),(1601,569519520464782982939780833430),(1602,111229993457173206344794153),(1603,76171182117839139224731844),(1605,1148538315932745878),(1607,122060220211335),(1608,38386900045993434027507756),(1609,1013429776953213073),(1610,123709689569425),(1611,139104932995304),(1612,139104932995303),(1613,16711606441),(1615,62871706577752443885592718),(1616,81371981422678),(1617,1148541615004565708),(1618,132506654777517),(1619,106115691372716),(1621,11363487112520941248532),(1622,89464532510089730620424200),(1624,14093884491595489198127),(1626,38388007003780587983790142),(1627,4686036011203685048382),(1628,886400735498763035595321565225),(1629,132506990731460),(1630,106115288703030),(1631,106113677393950),(1632,132504305901737),(1633,9445872513898734067886),(1634,2576175539736011340463570250334263),(1635,309520675531379683284700364822),(1636,9298280541411916456084),(1637,1153061707239112815),(1638,103366375415977),(1640,111225344837137533896097839),(1641,1153061707239350462),(1642,115457101795695841719599151),(1643,9372026980360896495785),(1644,93091568245876895357747245),(1645,945882908765622199109221318703),(1646,140204444541135),(1647,824246153117745284),(1648,8781695141206782714022),(1649,2576175540341064600133235500367910),(1650,76775645027646455489872070),(1651,93998668456996079970009126),(1652,8892375605650314879142),(1653,10537312390),(1654,139104127238318),(1656,16711688304),(1657,70126184003803232857030790),(1658,6752310067929776644246),(1660,126456051982423),(1661,111225344864159682556985361),(1662,11806425167262682431505),(1663,115457101755155197461012511),(1664,1148544912465518761),(1665,140204444491977),(1666,1148545463831945391),(1668,136902688121015),(1669,1044959371854258309),(1670,70126220951332925597876375),(1671,124826276857169123925016614),(1672,936859236700815369),(1673,122060220391571),(1674,106115288719412),(1675,14093884498194371297374),(1676,55315034761450421757214855),(1677,108202919607636518030991401),(1678,7674750865950549016711),(1680,7261417109033268289162141384499241),(1681,936859236565573641),(1682,3023159),(1683,126455112474729),(1684,11806208974137992667153),(1686,9372026980361433440425),(1687,11437661439067005837365),(1688,14020520860264170283068),(1690,16980353230),(1691,15033098313),(1692,16979828883),(1693,127558517227653),(1695,15503794340),(1696,15503794213),(1697,13422764119),(1698,111225344864161882050240585),(1700,132506655056079),(1701,8560194572693655421060),(1704,11363716799951167463444),(1705,120410952949910),(1706,96718677764131257546350633),(1708,72543814318143400102731976),(1710,131406069620886),(1711,123708883902597),(1712,6936696433976968110220),(1713,11806479192864883712017),(1714,123709756727446),(1715,314473646274736963220564008998),(1716,120410617389204),(1717,136902687883412),(1719,14765432979),(1720,3651220003732659028513435479777312),(1721,1135030266232430748),(1722,1139532765945544905),(1723,118210990104723),(1724,1139528916715102367),(1725,968361341193601156),(1726,98966516703367),(1727,2576145827361938025335411807076393),(1729,127008022913159),(1730,67103463518288104782012558),(1731,1035951624051941576),(1732,108206203191135883687157858),(1733,1040449725516660871),(1734,968375087236694163),(1735,120959769223315),(1736,122060220309636),(1737,77682892754121400601854102),(1738,14899970263),(1740,1144046262788145343),(1741,1040449724913066167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544160,get4 s2544160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e453a87111425 0x16542ce87f5084e 0xb265da80bd0bbe 0x16bc67281f91425) (w 0x10ec43f873d1762 0xb045da8d5d0592 0x177c2ca86010586 0xb0643b800f017a)) (q (w 0x284c0828b5b0911 0x16bc082c1f903f6 0x2f42ef85950e7a 0xe43a842c3976a) (w 0x10ec16142c9917e 0xb0c08287f48587 0x2ed42ca82c90e7a 0x41605e85630bbe))) (q (q (w 0x2ed4082873110fd 0x85c23e819e820b 0x2c5405e82c3969e 0xe439e88be8593) (w 0x7ec3708488860f 0xfd420e84210b5e 0xf242ef80bd0b2a 0x16e458d81c90592)) (q (w 0xc1c16481050b76 0x2f42ef8595176a 0x4162a78cd2817b 0x21dc00782c10179) (w 0x1b7c274814e817b 0x2f4566887e8393 0x3e43b8c9b001e 0x3205ec7331725)))) (q (q (q (w 0x163a160cb7d1592 0x3cc6c542c98922 0xf4e16f8878860f 0x83a1fac31f0f51) (w 0x13b4099420f8302 0x1226198813a884f 0x16fa266c95916ed 0x289a274c63d07da)) (q (w 0x158e15984ed85d6 0x27122a6c54d0115 0x25641e8458f8c0e 0xc745e843d18846) (w 0x16e663a88828b5f 0x37e4d6825301bd 0xa5c0c284db14ed 0xc7414086a50eda))) (q (q (w 0x222400780bd10f2 0x2d3c1e482ec8c03 0x1a9421b46198c0e 0x21c40928c0910ea) (w 0x104a310c00f0d72 0xcf620885bf067a 0xb041f580670382 0x140c43784db10f6)) (q (w 0x18820e0c5ed09f2 0x140c0e0886f0986 0x217430c877d09f2 0x302443a831d0c02) (w 0x2f638180bd10f2 0x236c1ce857b11cd 0x2f3c43588630fb2 0x3c2dc888906be))))) (q (q (q (q (w 0xb9c43a831d0d4a 0x7060e986bb1246 0x342b089571591 0xc1c27484cd1616) (w 0x262443881a110de 0x1b2c1af80350ada 0x21f42538c751112 0x3c352831d0382)) (q (w 0x74c35d89230bda 0x70632b82e710ea 0x7060e08c99110d 0x2e8469c80d10019) (w 0x5c06180048827 0x24aa002c1e9131a 0x273c002852b0cf2 0x1f3c06c803d11e6))) (q (q (w 0x290c609871315ea 0x21c4183841310de 0x21f42538281006a 0x16007835f0d66) (w 0xae431282c514fd 0xc1c06c85bf10e2 0x104c6c5884507e6 0xd7c002831b10de)) (q (w 0x129c48788890d66 0x21d4140803910fa 0x266c4a64005801e 0x19fc3e880c111b6) (w 0x5a421b839d131a 0xe618e86a50502 0xe20f4c5691615 0x13340f4887106ba)))) (q (q (q (w 0x129c5d3800f10de 0x2b0c06c822e8073 0x263433f80c108ee 0x15dc140835d1312) (w 0x45c253831d0d4a 0x1e0c0f4422f82de 0x1d4401c822f10e2 0x15dc007887d0d7e)) (q (w 0x7041748005110e 0x248c17388750bda 0x1afa01cc1d30d76 0x221c01c80bd0ea2) (w 0x17b42bb81c1000a 0x74c35d892305d2 0x23cc572403985ce 0x239c4d188510342))) (q (q (w 0x37c14b40bd8d96 0x1f643b6839b0242 0x18244ea40df8502 0x1a443748baf0b26) (w 0x2f406f885d10d6 0xa042d284a30d32 0x1ca436586b30d4a 0x2ffa06fc31d06be)) (q (w 0x16444d688370992 0x2f4427885d10a2 0x12e427c851911ce 0x1acc352828101be) (w 0xd7c39480c10d96 0x2c8205ec875063a 0x280c4a680df974a 0x30405e887d094e)))))) (q (q (q (q (q (w 0x222418e835f0e52 0x1cf43988883110e 0xe443f8acd0d7e 0x1aec49182e710ea) (w 0x289c2f681d3001e 0x1c2c1628bfe8073 0x134426a852b01b2 0x68457740bd86be)) (q (w 0x4865ff87b301b2 0x21fa0e0c44b03b5 0xd74438422f943e 0x6840f383b6860f) (w 0x189441185bb03f2 0x1f4c47985b50e0e 0x177c2ca82b30f9e 0x252a1dbc00f0d66))) (q (q (w 0xfc40148bc1090a 0x13cc34e808b142e 0x12e409d84bf0726 0x14640698ac9026e) (w 0xc3c190815d10de 0x17541db839b0742 0xf041af86cb10f6 0x289c5d882eb1112)) (q (w 0xa3444385950bbe 0xacc566888304ae 0xe44398879001e 0x26a2014c22f10fe) (w 0x2e220edc1db03ea 0xa0462c422f8c8e 0x10bc22581da851b 0x2c745d7870709ca)))) (q (q (q (w 0xa3442e886b11ce 0x1a9418e86b30d96 0xede26d802883b7 0x194a1f8c85510f1) (w 0x1fd40fc84a71412 0x222436588fd0c0e 0x21f443c86bf0e66 0x21cc2ea8475076e)) (q (w 0x18942ef85950072 0xa444184f916be 0xfc444388750d4a 0xfce2ef887918b6) (w 0x282404580b50019 0x2d944a68d3b07c2 0xe400782b3094e 0x21f41f985df0b2a))) (q (q (w 0x31dc43c40b5876e 0x34fa05ac0b50bca 0x286417283c90586 0x21ec678865707e2) (w 0x2d601c8879016a 0xacc1cb829309d9 0xb0e01c80b5001e 0x21d41e085750051)) (q (w 0x35a2161c6e30586 0x28dc52643b78952 0xa34203834a8783 0xa3614086b9135a) (w 0xd4c1af827d1111 0x179405a8029001e 0xe41cb856284fb 0x7a21a5c0b5001e))))) (q (q (q (q (w 0xacc2ef84d908fa 0xb0c3718039001e 0x1a6453d875083d3 0xacc5e183e71746) (w 0xa42bb8039001e 0xb0c37180b5072e 0x290c05f81e887c3 0xd2c16180b50052)) (q (w 0xc845cc434b90e2 0x2fc605886f106a 0x2d45af81e90c4a 0xa423a834b0586) (w 0x21c41f0887b0baa 0x7a601c88731106 0x1f545af88311909 0x7a443a831d14f2))) (q (q (w 0x21c412b83e110f6 0xe41a588731106 0x21ea0f4c0b50052 0x3034312834b828e) (w 0xe4159887316be 0x5a4007835d0586 0x220c0f48029016a 0x3f4277842283d3)) (q (w 0x2d2c31f81ff0516 0x16545af8d4910ea 0xe42d2887303b6 0xb0c05a8029001e) (w 0x7a413e85e50cae 0x76c236888883b7 0x72421141db83d2 0x330c0ff85730516)))) (q (q (q (w 0x19241758c530666 0x337436a8727121a 0x221c2ca85df16be 0xa401c800f0566) (w 0x7260ed80b5072e 0x107420f861b0979 0x76c44385df0b2a 0x53c15086fe83d3)) (q (w 0x53e36b850f0952 0x290c325852515ad 0x314c0a781470846 0x16641e4800510f6) (w 0x21cc05a800f06be 0x16540ed88870072 0xa45af86250bbe 0x5740a38a76800b))) (q (q (w 0xacc22d8d0d060a 0x21cc00780b5072e 0x18942ef85950072 0x36120a7c02916be) (w 0x27bc0ae8a430a56 0x95c23a85d5028e 0x9f43b7887a84fb 0x108c3298d990482)) (q (w 0x16541af8005029e 0x95c56a88710bbe 0x221c5da873b1106 0x2d4444887303b6) (w 0x2d7c312800f0072 0x2002002c1e90052 0x9f443d81c70952 0x10843298d990482))))))) (q (q (q (q (q (q (w 0x95c56a887106be 0x2224439873b1106 0x18940078039016a 0x1bdc58a802916be) (w 0x145a7861d176a 0xd2a0a7c1db110e 0x11c182840f02ba 0x11540938d0d15f6)) (q (w 0x53c211864b08b6 0x2b5443881e9000a 0x2ed439d888304ae 0x16542ef8b5f0c4a) (w 0xa41598873110e 0xd7c0ed8039072e 0x2d400781c91112 0x3e3938c3c800b))) (q (q (w 0xa6047839102ad 0xa4099807f0211 0xfac51b84108073 0x114028833c816b) (w 0x49e0bf82c880a3 0x29ac09a807d093d 0x53e0bd8a1a8267 0x331a0abc27715d9)) (q (w 0x31cc65141c786ba 0x1ba2093c1270b12 0x726352832519b2 0xa620edc2e710e9) (w 0xa0457088e7023a 0x21da0f4c3210d4a 0x442120c87b126e 0x146456441118e7a)))) (q (q (q (w 0x2f9461b841484ef 0xb4451427d8792 0x115a016c48b078e 0x14945be42a18352) (w 0xe5c35d89228587 0xb9617288748593 0x11ba173c2c913d1 0x1b0a182c0050a9e)) (q (w 0x1aec1cb83339246 0x1ccc5bc433d8e96 0xe462918b648697 0xa7a1f0cd350da5) (w 0xa7e2b2843d08b6 0x1c7433986c90f71 0xaa6154887487d7 0x12ea1f8c56b1185))) (q (q (w 0x179c5fd43f38d2a 0x2f9461b8586881f 0x115e07684d6886f 0x273404f8049189d) (w 0x2aaa236c04f00fe 0xedc649446f92b2 0x11de5588874876f 0x25da23ec0d310e9)) (q (w 0x1a943b3449f891e 0x148c1e784be8947 0x13264e088748987 0x1086210855f180d) (w 0x136658088f5130d 0x5e40aa8bfd14d5 0x34e069848882f3 0x26240b786891319))))) (q (q (q (q (w 0x293a244c6a50636 0x21d205bc0b70162 0x65c43a43418682 0x6360c68874832f) (w 0x21d2156c2ad10e9 0xaac43a44e9919e 0xb6e16d88748557 0x21d2157c2af10e9)) (q (w 0xa4c06b44ed91a2 0x33e067887481af 0x21d2066c0cd10e9 0x35443a42a38546) (w 0xa96152887481ab 0x21d2171c2e310e9 0xb6443a41918322 0xa26144887485b3))) (q (q (w 0x21d2145c28b10e9 0x66443a41938326 0xbc614982f08333 0x67a175c29305d5) (w 0x26fc43a419f8526 0x13ce3b0887489df 0x21d2198c33110e9 0x26ec43a45639366)) (q (w 0xcde19b88748ae7 0x21d22c3ca4b10e9 0x2a1443a459393ae 0x2fe05f88748b33) (w 0x21d2158c2b110e9 0x250c43a45b991f6 0x177e58788748b77 0x21d22f2ca5d10e9)))) (q (q (q (w 0x252443a45ed9362 0x18665b388748c03 0x21d230dc293171d 0x309c43a462195f2) (w 0x18fe3b588748c7b 0x21d21c4c38910e9 0x113443a45d98bb2 0x192657b8874889b)) (q (w 0x21d2329ca4510e9 0x32443a4655997a 0x19a661088748193 0x21d2084c10910e9) (w 0x251c43a4677999a 0x1a765a188748d23 0x21d2369cd0b10e9 0xa4c60c46e192c6))) (q (q (w 0x1bde149888c8de3 0x85237fc7f110e9 0xa4c54642158526 0x1c466b788748e17) (w 0x21d21a4c2930691 0x346443a471393ea 0x1d7658188748e53 0x35c23b0c94110e9)) (q (w 0x16f443a47678526 0x44e08988748b7b 0x21d2275c29309d5 0xe4c43a40318062) (w 0x16ce14985b28727 0x21d23b5c2931af9 0x260443a476f96aa 0x1f2e1498c4a8f73)))))) (q (q (q (q (q (w 0x21d2397c72f10e9 0xa4c6a542d785ae 0x1fc665288748527 0x21d201cc03910e9) (w 0x34c43a47f59506 0x71e07281c681a7 0x9ce2a3853f04e5 0x165a3fbc1870529)) (q (w 0x11e44f745978e7e 0x2a6c102480184b6 0x111c3318ac105ea 0x20c442088db05f2) (w 0x23cc5868c1f108e 0x1a9c35e8429107e 0xca2102c6cb0d42 0x151c2a4836b06e2))) (q (q (w 0x1a8c41d42f58a7e 0x1a6456385be8653 0x26ac32389610d26 0x241a1b8c3ed0aca) (w 0x128c3e843ed8642 0x27fc084444794f2 0x8ec05345498662 0x16fe198817f0462)) (q (w 0x16ec1c986991325 0x1d7420584150092 0xa3c67683348727 0x19fc5e3428f8d2e) (w 0x297c0588bf2866b 0x31442aa84a7102e 0xfd618883f49037 0xa601c80290661)))) (q (q (q (w 0x103401cc04516ad 0x20a62538a889047 0x2d64255876b05fd 0x239213ec9d104fa) (w 0x128c420482f96fa 0x1b2c3c048358d7a 0x108c6bb88f68f03 0x20de5f185150a12)) (q (w 0x264c2068c8f05fd 0x2d2217fc4a70792 0x154c17f483b9202 0x14242118c3715e2) (w 0xbfe41b8be30a2a 0x307c5ae84fd1211 0x14143c248378f0a 0x29f241bc321106e))) (q (q (w 0x26b44b882b70d1a 0x1c92427c84b107e 0x233242ac71d0762 0x61c19281dd0412) (w 0x22363098ac490eb 0x22a45ec01d110d 0x129c3fd8b9d1aca 0x230e3278c54917f)) (q (w 0x233e1f385ef12c1 0x23461eb85a9150d 0x213a47ac555160d 0x346a427c1a90d6e) (w 0x213c4b883531996 0x109c09d48f7907e 0x23ee0c38cac884f 0xf1c30a85f30b35))))) (q (q (q (q (w 0x18560c28d6a878f 0x183a47ec0c1088d 0x1a943758b1d085e 0x75420a4901863a) (w 0x6143f041d58be6 0x359c40983349207 0x1ecc31389098f82 0xd7c6b3490d86be)) (q (w 0x9644f7491d8352 0x249e2e4862708f6 0x1a02498c31d12fd 0x14a2340c1a91212) (w 0x303c3f44909886a 0xa640c381890d1a 0x92466847e9852a 0xc9c28184a2926f))) (q (q (w 0x250e2408a809283 0x251e43f84dd10f9 0x90443c8cc51111 0x1a941938c03173e) (w 0xff4443888510de 0x251c24a887d10fe 0x84037870b09ae 0x12a4273850f1326)) (q (w 0x125424c847f0846 0xf24208840b086a 0xc02120c4f90be6 0xb74653869b0e16) (w 0x9e41e48cc10be6 0x2ce4273892c8603 0x261c44487370c86 0x21dc5e8876d10ba)))) (q (q (q (w 0x3042f982790602 0xc061e48cc1064e 0xdd437689111265 0x14b4307818b0286) (w 0x26403c80750afa 0x207c3c587ad04be 0x1e9c3d487a30eca 0x48c10f820705ee)) (q (w 0x290c1d1848912fa 0x1734693830110f2 0x2014420893b0d7a 0x1aa44a087b70fa2) (w 0x13e432b83271102 0xf8a03ac0c10d46 0x1e660883c917ae 0xf9c4378075110e))) (q (q (w 0x90426e887d170e 0x26628b834480eb 0x318a0a1c07510fd 0x8403742078e9a) (w 0x16343e581831326 0x17cc1e48b31040e 0x1be3a687ed092a 0x1ac01087cb1325)) (q (w 0xd4c04242078792 0x5ac125839d00ee 0x349c036886d1ac6 0x128c35e893b0fa2) (w 0x1bc43c86d90f6e 0x116422e86ab064e 0x21bc06084410776 0x2c4211887d110e)))))))) (q (q (q (q (q (q (q (w 0x81c0068be90166 0x50c3f68be50a2a 0x13e42f983c90132 0x1be03a86a30482) (w 0x1d403782ff10fd 0x19ac35f888480df 0x8401584150b46 0x1d65c385f30792)) (q (w 0x2e1c03a870b09a5 0xb40cf4075894e 0x17cc5cf86c501c6 0x105401188851146) (w 0x139c29489091146 0xbfc1f3807900ea 0x1bc12085f30792 0x1be0378884805b))) (q (q (w 0x35cc309873b0cd9 0xfec204845b0bfa 0xb4037800519e6 0xb62f983c90482) (w 0x19c1e387ed0a51 0x264c3aa82930d32 0xb4003876b0b66 0x35a016c5f30792)) (q (w 0x12fc34c84ab1a76 0x17cc1e4802d096e 0x19c5ec8422805b 0x12a430d800d078e) (w 0x12dc3d88ac90d32 0x1be01685f30792 0x186c006847f166d 0x17cc1e484ab0846)))) (q (q (q (w 0x108c23f8c1680eb 0x1d4472899280ef 0x1bc291851100ee 0x1d61e485f3005a) (w 0x144403a820703a9 0x17cc1e4802d00de 0xb43ae800c805b 0x122c470406f8792)) (q (w 0x1a642dc407580ee 0x1d403740778da6 0x17cc01680770792 0x2f944a3888480df) (w 0x17cc03b800d177a 0xb425b84e70eba 0x1d603784a90792 0x1b1433582a50b45))) (q (q (w 0x3447080750d7e 0x12a44c9875d00ee 0xf242f9802d00de 0x1be0298824805b) (w 0x250a03ac0cb17d1 0xc74223406580ca 0x44c68a82d280ef 0x216066800c80f3)) (q (w 0x22e204ccb870c42 0x16c43b681ab034a 0x128c375880f10ba 0xc9c35286270d96) (w 0x1bac32c8a208163 0xbc423e40b38dda 0x1a5434b8ba5122a 0x50e39a8b8a81c7))))) (q (q (q (q (w 0x121a0eac197055d 0x22a103c38900fa 0x1a8c5ea421f8aca 0x92e69a885e8483) (w 0xf8212fc86919fd 0x21741854293853e 0x1a94365876d0d62 0x27941b280ac853f)) (q (w 0xbc63578c7c815b 0x94c14b820b0cc5 0x1040a2420b8632 0x94e1b18cb0828b) (w 0x106a101c2030ed1 0xcd217bc53f0a8e 0x8763578a9b043a 0x23b2180c0051b0d))) (q (q (w 0x24ba01ec797007a 0x1c2c26b43458012 0x31cc1d987a48713 0xeee28b8745165a) (w 0x161425c84510711 0x154c40b84a7044a 0xeec442801d10fa 0x1fe2112c7450a2e)) (q (w 0xeee3a283899086 0x1a5436b808b0ded 0x184c49c8b350d26 0x3721e3c2250a2e) (w 0x89428b83c70e8a 0x21f411283ba81bb 0x1d143fc43bb803a 0x22121e3c225083e)))) (q (q (q (w 0x320437843bb8776 0x21cc44188711112 0xba41d9822b0a56 0xeec5968111060a) (w 0xf1c21186d70dfa 0x374112874510fa 0x8943a283890a2e 0x743d2888481bb)) (q (w 0x44606e833910fa 0xffc38884ad0019 0x1a5408887fb102e 0xce43a285170c02) (w 0xf6465c411181ba 0xba63138800844b 0x259c3268647138d 0x34423743399876))) (q (q (w 0x221c18e8a788713 0x18f21d9c8791106 0xa2416681bd0b76 0xf1e49f8a0a8777) (w 0xf8e14486910599 0xb321fdc77b1871 0x1140c6844d0da2 0xa241dd82d112ce)) (q (w 0xd8c64843bb837a 0x1dd45808429142a 0x267c41f88f30c4e 0xffe365884111b6) (w 0xffc204c77b1101 0x1a9c32b83fb0d7a 0x113635088791112 0x2fac114872b0845)))))) (q (q (q (q (q (w 0x11460168d428453 0x74443844d1106 0x1166016887a889b 0x11fe440846f8b96) (w 0xb6433485d9078d 0x121e3bd847e878f 0x2a621e3c289078d 0x108c5ce849987aa)) (q (w 0x278c25c8ba50a1e 0x113443e85bb094e 0x3dc0e18cf48953 0x2e945ce88208957) (w 0x12a407b84a70972 0x21fa273c44d10fa 0xa8c446852989c2 0x2dcc5688a1110f6))) (q (q (w 0x1c00584a70512 0x21f444184a909ce 0x20444824007889a 0x2d2441f886505e2) (w 0x14ac1a98627147a 0x2ef41eb806f1102 0x1a9c2dd8b731b06 0x195c1fd84a70512)) (q (w 0xbc6270887a80df 0x34d45ce8a990c42 0x1bc63d887f0972 0x21f444484a7000e) (w 0xcd452b4007889a 0x1be313897111e6 0x22121fdc01d1941 0x213443f83fb18de)))) (q (q (q (w 0x12a6178888487f7 0x4e45f186050429 0x1a4c43e893f038a 0xa3c00e800d022a) (w 0x34429280cb172a 0xec43a188850a26 0x29941bb83ad0e7e 0x1874089837d06f6)) (q (w 0x18745c883fb194e 0x2e7443e40cb994e 0xac442870b003a 0x12d421185a118de) (w 0x1a4c34a86d70a42 0xae30e86fb0e02 0x2e7426884e30e15 0x2f8c3e28d3515e2))) (q (q (w 0x21ec2538bd70792 0x221400e84e110fa 0xfec065802b0e7e 0xdec5328ca70226) (w 0xbc2015c84d10fe 0x45644280cb805a 0x319443941c5800a 0x25ac0e2888319ae)) (q (w 0x1a9c29c88d310ca 0x7164448005110a 0x280c4e784991649 0x14ac2a2887d094e) (w 0x222466b8b4116ba 0xed210ac005110a 0x21c439866f0bae 0x2bac30b8c2f0bba))))) (q (q (q (q (w 0x21fc10a86570e9a 0x142ca8885038a 0x120c3c441c59112 0x14ac2a2867310fa) (w 0x172c60f8b5d0c4a 0x2bac30b802d010e 0x220444486570e9a 0x32d2043c42d110a)) (q (w 0x221404388831872 0x221c0e28881085a 0x329c1be88710056 0x22241a9837b06ee) (w 0x11ec547408786fe 0x55c43d886d133a 0x1aec61c874f09c2 0x14e446988671062))) (q (q (w 0x189c357888710fe 0x55e44088891106 0x63c0ab8c9b1109 0x11c4571415785ba) (w 0xa74373886113b6 0x172435786a50d96 0xa3e4f5887a842b 0x11b443e8a9916ad)) (q (w 0xee414783fd09b6 0x22120bec17d10fe 0x66c0be82df18ca 0x1fc10a86070436) (w 0x21cc493886d14c6 0x21bc100888302ae 0x25ac43188db167e 0x21fc29c88d310ca)))) (q (q (q (w 0x222444086af110e 0x55c553811482af 0x14e459f886f141e 0x2204357808710fe) (w 0xdec1a98113038a 0xdfc4448ca706ee 0xac443837d10e2 0x21e13489bc8057)) (q (w 0xaac253852b0b6d 0x11fc23e887d16ba 0xc744378289089a 0xd4c375830f0642) (w 0x1c0c01588790d42 0x21fa089c8830d96 0x11341d2887d08ee 0xc8418e831110de))) (q (q (w 0x26a208ac70310f2 0x45417c8157885e 0x1c64318811309ca 0x21043ec88db183e) (w 0x11bc5ae86bd1096 0x21e435083530b4a 0x220c35386cb0056 0xac40f388728227)) (q (w 0x11f454d8227078e 0x1134437843310fa 0xc4418f879d11e6 0x20fc30f830f0642) (w 0x1af40ad844b1096 0x1a8435d8b5d183e 0x1a9c365870310f2 0x1efc0ab41159102))))))) (q (q (q (q (q (q (w 0x236c5388b1d11ce 0xe6c3e787d111e6 0x1a840fa82210c6a 0x163a0abc31d0d96) (w 0x46417d417d830a 0x5f458e899510ba 0x1a8414182470482 0x236c4804119863a)) (q (w 0x112c40f8a7110c6 0x1b2c08c84330f52 0x4662e088811106 0x7640cdc03b10e5) (w 0x2c7442e87d90736 0x71618e86cb02fa 0x25b41ce857b0a0d 0x29c443588630fb2))) (q (q (w 0x105c20c844b0ffe 0x71412384330f52 0x220c36586a10232 0x55c312831d1102) (w 0x9340cd41198b82 0x112c20141d98736 0x29c458e87bf085e 0x1f4447988db12da)) (q (w 0x1b2c35081d90f9e 0x29c20ecc625063a 0x23cc27e85050382 0x2bc0b087cf12f6) (w 0x70618e86cb0d42 0x2c5c0e081c503b1 0x464100838510e2 0x121c440862502ae)))) (q (q (q (w 0xac43c8883022a 0x4da08cc11306a6 0x108c1ca84f105fa 0x252c338845f047e) (w 0x21b41a4849b0102 0x21e409e816513ee 0x1254114413782ba 0x21c4322887d1a86)) (q (w 0x21fc060886f026e 0x13e42bd8295023e 0x90c0ae860702fa 0xe6c1ce8b1d11ce) (w 0x21ac43187d911b6 0xc742e081190e0e 0x220408a85c3090e 0x1b8c1a988830226))) (q (q (w 0x1c0c01588790d42 0x2d02089c6a70d96 0x102208acc391a5a 0x307c35e86270c3e) (w 0x1a9c0898657022a 0x21e435083530e06 0x2a644e741138056 0x34043c1871b022b)) (q (w 0xd4c6aa88730076 0x1dec32b81131112 0x1baa01dc02b10f2 0x19fc14c81199392) (w 0x236c4b586bd0d06 0xec3e887d312ba 0x1dec18e86a1094e 0x7ba01dc02b10f2))))) (q (q (q (q (w 0x63c5fc8d010bb6 0x21cc0df85e31012 0x1af442587d91aaa 0x165401d887d0d56) (w 0x21e435083530ef6 0x44c44489670056 0x21fc28c81f08077 0x21bc43984dd031e)) (q (w 0x259c1a980af1aaa 0x44c444838f10e2 0x1aa435e884b0fb2 0x21e4350803b1102) (w 0xeec2dd40af8056 0xac208fc63d05b2 0x2a8418783211142 0x2bc0cc811f10e6))) (q (q (w 0x22244b386bb06a6 0x1af442587d90226 0x1a8401d88810d52 0x21ca057c02b10f2) (w 0xcc415841378cee 0x47e0cc811f08fa 0x13340abcb730019 0x2f8c236843d04ee)) (q (w 0x494436887f0a32 0x20cc121825b02ba 0x129c08f831d16ea 0xe341c786bb06a6) (w 0x1f64089888912ce 0x220435486bd1096 0xac43c86a10076 0x21ba057c0af10fa)))) (q (q (q (w 0x220435480af189a 0x21e435083530076 0x22241c788710056 0x63c53b403b8226) (w 0xec61c8b410ba2 0x44c44489670cae 0x21ec2eb88728077 0x222423f802d1126)) (q (w 0x2be01d88830226 0x21b208fc6a11899 0x19dc4398bab010e 0x21e30b81990662) (w 0x21b424d87351451 0x4940b2824310fe 0xc74419839b02ba 0x212c3ec8617010e))) (q (q (w 0x47c43786a10d7a 0x13e41f5408790e2 0x25c28e858b0ab2 0x1fc4e680a90086) (w 0x21fc436849b0e6a 0x57409281650486 0x212c3ec88330736 0x1a8435e884111b6)) (q (w 0x10e438811f10de 0x22043548387010d 0x259c01d8883015e 0x44c444838f071a) (w 0x21e015887906a6 0x122c10840978ef6 0xb2c64587150846 0x103c1f38ab506e2)))))) (q (q (q (q (q (w 0x18ec4b385e7119e 0x21cc02f82548153 0x59431681a1037e 0x126c2ee8aa482fb) (w 0x21fc0be886d04d2 0x21f4054887b09c2 0x25c18e80430d56 0xec44180af010e)) (q (w 0xe341c3896710e2 0xd4c0898889071e 0xda021c02b10f2 0xa140c487e9145e) (w 0xa54341868d0506 0x134a01bc5cf0532 0x2cbc2aa82c711be 0x357458240878e62))) (q (q (w 0x145978087058e 0x21b452a8cfa810f 0x193c55440979106 0xd7c30f40a99412) (w 0x44e0c98872815f 0x81c2a48753164d 0x64e1b78b5c82fb 0x22920ccc1f310e5)) (q (w 0xa2c18641c189c2 0x308c250840c838b 0x1a5c15541d9899e 0x7be0d482be83cf) (w 0x7ba0f8cc5710e5 0x244c5b441ef8b92 0x27cc68d41f38e66 0x85631385c91602)))) (q (q (q (w 0xda113c54106cd 0x4645e842298182 0x466352895d11b6 0x1bb211fc5f910e5) (w 0x229a120c3270a06 0x13fc59541c18382 0x5c0ef424d8c12 0xb340db8330802f)) (q (w 0x2d420efc2d90512 0x34084807d0046 0x32407585630ae6 0xb6c2f284c9059a) (w 0x32084c38f0512 0x245407880eb0c32 0x2340e642558512 0x15a404a815903f2))) (q (q (w 0x124c3a9425b871e 0x8f411880a50e3e 0x148c07180d3011e 0x20412d887d003a) (w 0xb5425983f10846 0x296442838f0512 0x38e2b589590295 0x2fc415780230141)) (q (w 0x81c0be87530256 0x38c014814d07a2 0x3403e801d12ca 0x3c4075887d0192) (w 0x95416c80a501ea 0x290c1c78109110a 0x5bc0b8812510da 0xe5c0ae82890aee))))) (q (q (q (q (w 0x22145e48d428053 0x3ac078800d1232 0x1fca052c0f510fa 0x38e14482a90f3e) (w 0x8ac084cc951775 0x236c1ea87e08257 0x9c24282348297 0x1cd46af81970046)) (q (w 0x1af4420812b0296 0x16f444286a11a4e 0x5ac43680d50bb2 0x1ad4052886f0642) (w 0x3c4075887d001a 0x22040ae839701ea 0xa443f8a9f110e 0x192464182d4804f))) (q (q (w 0xa242ae838f004e 0x9e014887f02ba 0xac42158c930b7d 0x7740f0818500b2) (w 0x1b6c39a888304ae 0x21cc1cb84730e46 0x124464f40a58342 0x2942a785590846)) (q (w 0x349c35e884b0f3a 0x8f411d86a90d42 0x2dac0e6888503f2 0xa2415982d50fbe) (w 0xb6c16840a59102 0xe3402181cd110a 0x21bc14480c9014a 0xb6c106896e814b)))) (q (q (q (w 0xd0403f888509de 0x4ae14489670086 0x202c09c84f50e49 0x124428686510846) (w 0x296c0508275090a 0x4e6026804700fe 0x50c24d87990845 0x10ac64980a68287)) (q (w 0x714087814304f6 0xcc409c899103fe 0xb54023804d0386 0xe5c14480a50256) (w 0xedc053404790de 0x13d423940a58856 0x4a440581f9046e 0x27424880d3026a))) (q (q (w 0x27623e85190016 0x118c23986db0845 0x202c37a827b046e 0x274050807f0102) (w 0x11428c847d014a 0x21bc1cb804b00a6 0x254c0b2886d008e 0x9c43881610e06)) (q (w 0x14e0ae802910fe 0xd0403f8d61084d 0x153c239409d83f6 0x121424884230db6) (w 0x29604f80a1046e 0x284052849b04f5 0x9dc006409f813e 0x27e04f807d0143))))))))) (q (q (q (q (q (q (q (q (w 0x1f32050c0a110fd 0xabc1988af30c46 0x8c01285630dc6 0x28403e808300d2) (w 0x27443f8289013e 0x2644049842280d3 0x155423980938db6 0x11ca041c9fd0106)) (q (w 0x2e461580931016 0x1a428e8083001a 0x11c02980c9013a 0x254c43f839702ba) (w 0x58443780290e06 0x9c438816510da 0x3405c81c48053 0x27427681e703fe))) (q (q (w 0xf8c27481df036e 0xb6443780c90d22 0x9b40c68728808f 0x6f403182cd12ce) (w 0x21b401482d9008e 0x9c438816102ca 0x21c2013c15d0512 0x11e437802982c2)) (q (w 0x222a029c12510fd 0x21fa031c16f02d2 0x1dec01340699486 0x20e2c9800c804f) (w 0x14c226847710f9 0x21c40138397027a 0x276226887c8127 0xb5a04fc5ed0709)))) (q (q (q (w 0x11f415684f301e2 0x28604982890a32 0x29607a809f09d1 0x14a05cc17110fd) (w 0x272050c0a1014a 0x28601380a1072e 0x284442809f0991 0x2d44166409f80a6)) (q (w 0x1f41c283310046 0x342b982ab055a 0x3ac08b82890192 0x2e4436809f01e2) (w 0x4ca04fc15d00a6 0x121424884970a1a 0x33c03e801f15e6 0xb341188b53011e))) (q (q (w 0x177a00fc2890716 0x7e00f807d8512 0xc3c5e58bb31105 0x32437082ab110e) (w 0x1444081170512 0x35fa047c87306ca 0x125c441889d0c4e 0x220444484650936)) (q (w 0x8cc05340a590e6 0x1f443e8545014a 0x3dc02580450bca 0xd944428005011e) (w 0x27c00f88711112 0x326c0ae80270142 0x20a00fc0a1110a 0x21c407880eb0192))))) (q (q (q (q (w 0x45c144886d02ca 0x1e540ee401f803e 0x220c2e4825700de 0x13bc43981851766) (w 0x3240d08331037a 0x2204168858706a6 0x222400284c90ca6 0x45c0138289110a)) (q (w 0x7e00f809f0142 0x9c1cb86450139 0x7c023804b80d2 0x220c1908bca80fb) (w 0x221c444886f1102 0x1b0c59688730e8e 0x1f444282d1037a 0x28fc034802706a6))) (q (q (w 0x7c02380f10512 0x7c02380f109d2 0x23e2dd86528107 0x16ec596833701c5) (w 0x342ec80050512 0x9c1cb808f01d6 0x22140418069008e 0x221200fc01f00fa)) (q (w 0x12e00f82db0096 0x3419881d51349 0x564026823b0192 0xb5405f81170aae) (w 0xc203ec0f50512 0x10fc21c821b0136 0x34211813b032e 0x42c1a0807f0192)))) (q (q (q (w 0x55404a804d0122 0xb5405f811702b2 0x32018c0f50512 0x148c06983890956) (w 0x15842b384230102 0x1f405c886d0062 0x2fc0ae82890086 0x7c16d8885013a)) (q (w 0xc60258397004e 0x22140188007110d 0x7c16d8027072e 0x11c0498884800f) (w 0x1e00f82db000e 0x7e2af85650845 0xfba013c7310609 0x2e443640318ace))) (q (q (w 0x13600287888097 0x23b203ec6b30e11 0x5cc0a8407f8d5a 0x20e06883d08103) (w 0x3322047c6a5048d 0x17246074091805a 0xf6356803c8127 0x1fba04ac5c9126d)) (q (w 0x1a9c133409b8d6e 0x27e35382f8813b 0xca2050c17f024d 0x88410e40a582c2) (w 0x32633f87168173 0x1e32067c6cb19b5 0x1ae40e340d38d5e 0x3ae353883a81c7)))))) (q (q (q (q (q (w 0x3fa085c3351459 0x1a9436c40ff8312 0x49e35781ac821f 0x1a5c2b9830303cd) (w 0x4ae2ff88728253 0x21ca099c26b10e5 0x984439413584de 0x4ee13c88728273)) (q (w 0x21ca0a1c60310e5 0x178c439414b8bea 0x5462fd8872829b 0x21ca0aac5e910e5) (w 0xb84439416b8bde 0x5ce16e887282e3 0x21ca0bec2e310e5 0x1b4439418984c6))) (q (q (w 0x19e033887280db 0x21ca0c6c19110e5 0x6dc439419185b2 0x6b60dc8872832f) (w 0x21ca0dbc1bb10e5 0x63c43941b9837e 0x6560ca8872831f 0x21ca035c06b10e5)) (q (w 0x6f443941bb83ca 0x6fe0ed8872837b 0x21ca0e1c1ed10e5 0x74c0e741c583d6) (w 0x72e0e981ca838f 0x67a0e6c1d30399 0x74c177419f83a6 0x1ce0e98072839f)))) (q (q (q (w 0x1e020e9c1d305d5 0x7642b741d58d5e 0x76e35783fe83b3 0x2332058c5c90161) (w 0x167a0eec32511f6 0x85c0cf41df8226 0x77a0f2c59b0b3e 0x57c19741e78296)) (q (w 0x7ae17f84a70aaa 0x7120f6c5f10e5d 0x1b7c27b41c5831e 0x7ee002888083f3) (w 0x4d609a818903fd 0xae20c4c4690a6d 0x21f2103c35f0d66 0x83628a83cf16ca))) (q (q (w 0x32dc580842905e9 0x23cc42088db0c4e 0x1b2c35386bd107e 0x1a146c484d6842f) (w 0x3ac38380d90a56 0x212c4d6836f00fe 0x1af441f88f312e2 0x86e31386a70d46)) (q (w 0x8760de80f705a5 0x129c5ab8b9d054d 0x8c65918b768443 0x22fa119c31916c1) (w 0x213443b423581b2 0x11541e088e2846f 0x31542f085950c9e 0x239425f423b87ce))))) (q (q (q (q (w 0x2df211ec4a715a2 0x1444086424792b2 0x43641482471632 0x364212ac35d1701) (w 0xf54006425b81a2 0x6fc0f8426181da 0x99e1728b3a84c7 0x240a134c35501fd)) (q (w 0x16d420280570786 0x1e6a02bc05f048a 0x9160d4835d1192 0xa82135c6a31069) (w 0xadc1438b1104d2 0x1ebc3da88d70eae 0x9a60d482810d6e 0x1c92136c4a70525))) (q (q (w 0x29f4312868d1546 0x1adc46b89711a36 0x40c091426f8352 0x21140e8410382c2) (w 0x16540ca89ca8247 0xfa401c41d1829a 0x2e943b583f68073 0x5c40f84275883a)) (q (w 0x9ee5bb870a84f3 0x14ac26a83d70429 0xa4e2538bbf01e6 0x8ea06ac0d503ed) (w 0x1b1214ac92101de 0x25ca14ec1430592 0x6843d042a787ae 0x23cc528833b0a56)))) (q (q (q (w 0x562154c62712e2 0x28f2155c4d7009e 0xabe4798b491576 0x55a158c79503c1) (w 0xd4c57f41579422 0x1abc07a84c90552 0x1cbc2e182db000e 0xae612b89dc8553)) (q (w 0x26215fc1430d89 0x5c415f42c795a2 0xb2e34c81e4857f 0x28c09681311299) (w 0x129c5a340a3814e 0x1260248b56814f 0x122012c0251869 0x8e40e64049808a))) (q (q (w 0xa440778d8d059e 0x172468782b0825b 0x73611f86c08263 0xa7a11cc5c719c5) (w 0x44c31f42918c4e 0x6c00c8932853f 0x6e18a8d508033 0x106a158c6390851)) (q (w 0x1f1c304808f077a 0x6e40a689f8811f 0xb3408d81c285a3 0xd8c3198a6c8237) (w 0x17240d4890c859b 0xf2416584b685a7 0x5cc10e42cb8bee 0x23ac33a42d786fe))))))) (q (q (q (q (q (q (w 0x6dc67442d98c82 0x6a44da41b782aa 0x20fc4b8884b135a 0x146c285842285bb) (w 0xb8e2a9885285c3 0xdbc42788d105b9 0x67a16ec84b135a 0x3052017c54b005e)) (q (w 0x29a20cfc555148e 0x84631d8aa50422 0x21520e2c0710389 0x16ec47883810252) (w 0xcbc0cf8a4708b6 0x67a094c555094e 0x129c197872308b6 0x37c25c42eb8aaa))) (q (q (w 0x6b403840df8b76 0x2204112887a80e3 0x8ac5118422835b 0x2712112c17b1436) (w 0x30da177c18f0c2e 0x202c2c685890a12 0x63415642f58e1e 0x6f407b87b8831b)) (q (w 0x2c7c26840f78322 0x1c84391869517b6 0x3840d7809a855b 0x15a415640e187b6) (w 0x8dc44342f98706 0x83e0b9820e846f 0x13ec27f86e51735 0x1aa435688a885f7)))) (q (q (q (w 0x26ac247842285fb 0x15545c286930422 0x21ea108c3f90e6a 0x9ba181c8830ba2) (w 0x134c26b869507ae 0xc360b08838860b 0xc1615e80d90609 0xc3e5b788f50845)) (q (w 0x1aa400382571849 0x21dc443887910de 0x3f218fc5d31102 0x112460540fd8516) (w 0x1eac36786628517 0x132c2d383dd0b52 0xe00184a5036a 0x1d6c14c80411439))) (q (q (w 0x443f54041818e 0xc02040018002 0xa2c1ef40038f22 0xac429e40118886) (w 0x1f7400884cb0a86 0x6a40d383f50f4e 0x1e6c344868f0346 0x212c4d680e51006)) (q (w 0x211c418883f0d0e 0xa044ef40118622 0x31e18a8a968083 0x129c5eb801f1ae9) (w 0x69e4a0886e8347 0xd4c39286c90231 0x129c18e887700fe 0xcbc22d8c5101b2))))) (q (q (q (q (w 0xcbc22d8c5d110e 0xa240c8818c8517 0x6c17d418d9532 0x212c3b686a317c2) (w 0x31e2158c8471062 0x4e6099813906f2 0x108a094c7390251 0x20a408680f912be)) (q (w 0x21bc281803e8653 0x26b414543319102 0x1a8c35e884b1082 0x13445de83f712aa) (w 0x712145c2fd094e 0x48c4c883af0756 0x1c7447a869f0012 0x1ce40f58381055a))) (q (q (w 0xfdc22d828b10f2 0x21fc25384d1177a 0xcac5bb400985e2 0x1c9435e86c91082) (w 0x2204021831d0d52 0x21e435184a7110e 0x8b454c81eb0247 0xbc443f8c5d0012)) (q (w 0xfdc22d895509a6 0x2625384d1177a 0x21c20e2c2f110fd 0x1a84190883d04c2) (w 0x21e4443887710de 0x5f409441eb88ee 0x12ec0e28c5d03d6 0x116c00485bb031a)))) (q (q (q (w 0x2ef4269895507ee 0xca2004c4a709a2 0x129c5de84d31252 0xcc443b41298012) (w 0x68c4418129110e 0x4a600482ff10fe 0x2f3413580c107e5 0x6620c6c6bb0ea6)) (q (w 0x4e40358151032a 0xc9c281818d02e6 0x91c1e586a910de 0x2a6461c88871102) (w 0x20a425384d30252 0x2417f887f0346 0x129c5de80090132 0x2452c81c48013))) (q (q (w 0x108c05d800c8253 0x291c501820d03a2 0x2425384c10252 0x25144af8af08013) (w 0x2ee4148247021a 0x24086c02d0389 0x4e652c82f08253 0x1b7409a814b05b1)) (q (w 0x129c0cf86410e3a 0x84209ac73505fe 0x24094813502aa 0x26b418288808013) (w 0x1af443b884b107e 0xbf45de81c71882 0x4e400486a3094e 0x68c443412990fe)))))) (q (q (q (q (q (w 0x3040fb4135838a 0x1aa4193850304d6 0x2ec61c888110de 0x29644e784d11532) (w 0x4d409484a705e2 0x32e43f80cb10fe 0xbc42538bbd0131 0x221a065c87f0196)) (q (w 0x21dc03f83531386 0x26b40658c5101b2 0x2dc07c41299096 0x2de211814f174a) (w 0x1a8c43b812918bd 0x16bc5918a948253 0x129c44088791406 0x8bc05b41358196))) (q (q (w 0x4d439c82eb020a 0x1db4182807f06a6 0x1af4425883f135a 0xbfc09488770d5a) (w 0x314406c84a7148e 0x1a8c00485d70196 0x22041a6826e80ff 0x20fc23b86bb039e)) (q (w 0x280c17e86bd10ee 0xf5c63d88870d42 0x12e42848ba50846 0x129c1978a470b76) (w 0x2406585d700fe 0x1ce447b8880816f 0x1a8435e8877016e 0x108c50182fd110e)))) (q (q (q (w 0x12e45d28c7b0a12 0x242eb807f0b76 0xcbc1eb84a7148e 0x844519407f8196) (w 0xbfc00485c314de 0x1fc43d40098196 0x8c203fc0cb05fe 0x3bc00688811406)) (q (w 0x2de2538a4718a2 0x67c0af845b0245 0xcbc17f80b70b4a 0x3bc00680091036) (w 0x32c2538a4718a2 0x16ec0fb400980fe 0x1fc077800d0012 0x32c2538a4718a2))) (q (q (w 0x242aa85288013 0x167c0c7876280ff 0x170c68285950116 0x2a644a8800c816f) (w 0xcb417d80368197 0x21ea082c01b08ea 0x108c091c88717ae 0x1fc00485650abe)) (q (w 0x30441388768253 0x263c4178ad1063a 0x129c291887b10f2 0x242b2855f0846) (w 0x624081413580fe 0x1edc1b088051276 0x140c18e84890946 0x21bc28189b717ba))))) (q (q (q (q (w 0x4d4441887b10f2 0x108c21284a70252 0x1fc00485650abe 0x6e44fc41038d46) (w 0x2e9406082548273 0x255405b831d0382 0x2de3518423115a 0x53e61c83e7190d)) (q (w 0x4a437180b7078a 0x155425381030b86 0x242b2855f0846 0x242b4887100fe) (w 0x105205bc07f08b2 0x1ac5f181511212 0xac448f41038196 0x5ac23288491102))) (q (q (w 0x256c20686bd064a 0x21dc03386ad104e 0x2ec11e80c119d6 0x14ac2918083131e) (w 0x21ec1e288830d46 0x157c211807f0252 0x209a0aac0090aca 0xdfc081415f97ba)) (q (w 0x57c48b887705ae 0x129c0aa886f064e 0xf1437183970aaa 0x1fc05b812910f6) (w 0x242b2855f0846 0x2dc2e1814e816f 0x157c211887b078a 0x1b8c03f80090aca)))) (q (q (q (w 0x2de03f84590252 0x1f4428183430fc5 0x220c1d9886f04ae 0x21ec5eb86a3026a) (w 0x2dc0918879063a 0x15942af842300fe 0x1fc22c41038012 0x220c2e981028253)) (q (w 0x69a081c0b70252 0x2f8c5c385230182 0x48c35186bd1082 0x242b2855f0846) (w 0x21ba094c07f10f6 0x350454c807b048e 0x1ab444088771242 0x4a4341867f0d52))) (q (q (w 0x15942af84230246 0x1ee03f887b0012 0x174c44089e71105 0x40c43d807b0b9a) (w 0x15942af8423016e 0x225a03dc07f0012 0x18e031889102c6 0x2d5c20680450019)) (q (w 0x123405d895f0106 0x58c1e2886d10de 0x1ec438887b02ce 0x15942af84230ad2) (w 0x208a022c07f0012 0x11f42dd89451212 0xf145d2875d096e 0x11443d862117ae)))))))) (q (q (q (q (q (q (w 0x157c2118555094e 0x11603f80090aca 0x10d425c882f0e15 0x1044205805100d6) (w 0xf1425383e71242 0x1554022887e80a3 0x3d443840098012 0x18bc124877e808b)) (q (w 0x1fe0b8888480f7 0x1c9c36a844f003d 0x4ac64b400f801e 0x1b6036886c8107) (w 0x222205bc0831109 0x2222081c43b11fe 0x36545b28103003e 0x21b412180a28207))) (q (q (w 0xba44f7804f093a 0x5c443b835f017a 0x11d41e7823f0d8a 0x15dc440887b0c4e) (w 0x12429584a7000a 0x104c441810317c6 0x221405b8d9516ca 0x171c43d404989f2)) (q (w 0x220c5f180bd9102 0x221400280b70092 0x2f8c053404989f2 0x2ddc05bc70b0ed6) (w 0x40e00284a7129a 0x12627c8049110a 0xd7435b80db1315 0x1a9418e828104aa)))) (q (q (q (w 0x4a60a6859c81b7 0x5c454c8d930d85 0x36544448877026b 0x2534675884516ee) (w 0x954438414f894e 0x15dc02986a5063a 0x53c58b887082ab 0x2ccc4a680c102aa)) (q (w 0x29a0a7cb651b2a 0x223c54c8135037a 0x222c01a8255112a 0x2ccc002839700c6) (w 0x129c5bb8b65029e 0xc744a680c11b2a 0x7c3a840358d4a 0x18e0a186bf078a))) (q (q (w 0x2d9403185030069 0xe5c2bb84f91b2a 0xd60248885110e 0xd40958ae71111) (w 0x4644314135910a 0x14ac0b888771256 0x4ac2538d950d8a 0x13e409a86cb063a)) (q (w 0x1244438035110a 0x1260d5808e806b 0x21ec12b84751471 0x21c2047c6af1106) (w 0x222458b812b9666 0x36545b283cf003e 0x7ec442413589f2 0x3e0078888829f))))) (q (q (q (q (w 0x220c12b8c710255 0x221c0078d9516ca 0x13e4081400f89f2 0x221409a8035001e) (w 0xcfc443400f829e 0x3e09a8885001e 0xd611f8c6d10fd 0x1532095c23f18d9)) (q (w 0x365443f81358aa6 0x3e00784f916ca 0xd7c46b8d2f055d 0x14005812c82ab) (w 0x27c423387c68017 0x4b631386af13b2 0x220c43883651795 0x4d609a8b6482bf))) (q (q (w 0x4bc07d418d9b2a 0x63e63d888d0e82 0x108a0cfc3cf0959 0x1d0424f884305c6) (w 0x69e13d84b88347 0x3c0d5cc0310f1 0x40c2cb88788383 0x71600784f916ca)) (q (w 0x226c5f181051159 0x219c3b688111062 0x170c4f6886b10ca 0x253435f852b0182) (w 0x1d4435286cb1b2a 0x22bc45b88b31162 0x1c0c002800f09f2 0x71e67382bc801f)))) (q (q (q (w 0x2044418810510f5 0x21944338be30eda 0x17243528b0110d6 0x1444088871106) (w 0x365429581c1038a 0x21fc27c894d0182 0x73e16481f0820b 0x7040e2800f020a)) (q (w 0x41619287f6801f 0x36545b2855f043d 0x71662387228383 0x22220f5c1430d8d) (w 0x3e00784f90382 0x12dc5bb8d9b016d 0x3c44241c1929a 0x70625381c0801f))) (q (q (w 0x24d2106c18101f5 0x168c2cf86070b22 0x2bf420a83d70046 0x6340074023879a) (w 0x14e4640400f89f2 0x6540128198831b 0x4d40d140258296 0x354c12541958a2e)) (q (w 0x1ea0d1c4a7173a 0x318203dc07d1a4a 0x1f618d81550f9e 0x5a60b4853904bd) (w 0x2542be852f0f8d 0x96423d8b450312 0x7820b3c5c902ce 0x13205cc1a50172)))))) (q (q (q (q (q (w 0x40e0818d730ae2 0x68a0c4c1cf1109 0x1afa0d2c41301e6 0x8463a881cf847e) (w 0x21dc03e81a510dd 0x21c405e81f100fe 0x11d40c4887902d2 0x1444088831112)) (q (w 0x624108800f110a 0x73a03ec577110a 0x62603e88850e4e 0x320d2c0d103ed) (w 0x2efc12d81cf83ee 0x1a409285691a26 0xf5c06440698aee 0x21742b486eb065e))) (q (q (w 0x203c3b6887106a6 0x128c2d78255131a 0xc7435280051102 0x3b443840c98502) (w 0x2e745df80db001a 0x2b0c045801f022e 0x3040fb84bb174a 0x15dc25380690192)) (q (w 0x36e44380051102 0x7c403f892310ee 0x171c03e8421001e 0x62444280051102) (w 0x1c9c136407d9106 0xa9c15e407f8842 0x68c2b380d9065e 0x634485887107c2)))) (q (q (q (w 0x1cfc43b86bf0352 0x1abc441862718de 0x68a092c0051102 0x5a443b8871008a) (w 0x2204092887905a6 0x2222092c883000a 0x1445d812500fe 0x71a092c88308ea)) (q (w 0x1e9c053852d01b2 0x1a0443883690526 0x189c0d4818d00f6 0x14440824d0d5e) (w 0x40a03dc4750d4a 0x2a6407a81f701a2 0x1401582df0442 0x23c6358974814f))) (q (q (w 0x29c43c8257063a 0x2cac305807b10ee 0x22ec2bb8889049a 0x220c23a80051102) (w 0x1ee09288870d4a 0x108c5b2852304e9 0x2d5c5d4808b011f 0x29e0028421094e)) (q (w 0x1cc6b983a90145 0x1346ac82ad009e 0x146ca832f177e 0x1c2a026cb3b0e66) (w 0x7c5d283cf0722 0xd140b3886d009a 0x201c17c80c710e2 0x1f0c39988db1062))))) (q (q (w 0xaf443c87bd0f82 0x15dc43b86b701b6 0x220c25388811176 0x1421088870d4a) (w 0x23f2026c0a701b2 0x21e40fb8053063a 0x220c1098a9901ea 0x15dc03d80a7009a)) (w 0x3c03e8125110e 0x1632026c87b110a 0x4f992a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,419277059835457252561782950781553643692037),(1,6329586595039975187723057745753082000037175279782270092071045982025952343286909943812),(2,2040039),(3,100609676443681),(4,17114521721),(5,9187446923794593243177),(7,118205553811509),(8,2311097571438685333137634534632163898104338908301580640287),(10,1315075283132653581),(11,166648580919173126),(12,11363739322896838205445),(13,11363757363134139375636),(14,16979533911),(15,140202699579596),(17,38551831116652216791824211339371143216),(18,8892299018614770540584),(19,1148554810285105371),(20,86865780940829),(21,12953575607),(22,1974473),(23,5192923326320742487819635126607913),(24,118211392823431),(26,139104931807272),(27,487335527061660918545664849490701720035348),(28,118210989990023),(29,860288142531305585),(30,11437526295343385714695),(31,2535600816101920712773796196843549),(32,11363757329598632009769),(33,105015642398841),(34,118209782145054),(35,86871888109601),(36,3434484920534732911179818839794505888987144210),(37,123154966519841),(38,8855405539259686068277),(39,9445746397715870515345),(40,574474001738247995158713245736),(42,936859236566360199),(43,38459999175325036611278088361125950218423849263121),(49,41875732781495086193502677758249533480),(50,932355636938809479),(51,110510113611816),(52,1148536108989554721),(53,110510113595432),(54,110510112833552),(55,124826276857169123924754470),(56,60452748093337568881442856),(58,13490167955),(59,309519165370242854677112946708),(60,869295344537747508),(63,9408979025202230517960),(64,7564070381167729320071),(65,139104932995112),(66,81922609938484),(67,77078208559968937301237943),(68,1052282282320960853229552525329),(69,14631420101),(71,4665494015684523987956487723450421),(72,1135044008986878100),(73,108203214796074095909134377),(74,13577312601638340780073),(75,111230030490280091118739497),(76,118210989965364),(77,113945095885355379520225302),(78,38388007003777839204311069),(79,38388007003782237519675452),(80,9445881507354093265041),(82,38387859353240412939870237),(84,628946084066479763373636075721),(86,38388006850631809420754975),(87,933445177628180501811991863349),(88,172884213976875017562918399795935517581332),(89,4237628892841830226480252541472067797706653756),(90,8560329705973458960519),(91,69521352163593301540241461),(92,7748766923128263027132948168384520),(93,1148536115969974429),(94,126457259892841),(95,968361341596360756),(99,14020088509750529450037),(100,347129390841753619469582520446675614695444),(101,7932955736791659364484),(102,10000425012),(103,945882908765635709908103430191),(105,945894393560867997995703713862),(106,14429495348),(107,702643465285042229),(110,1139534413735321653),(111,1013425378704801844),(112,113945095885357028787609607),(113,37782141889190203077427231),(116,2656412220204165152772),(117,314473344264683521396938883134),(123,968374534258720808),(125,1153054010859249824),(126,1017933926738911284),(127,6287762396230307252567783200038930),(130,11363757328498583478292),(131,500916249433740749382464885348342731997225),(132,9445881507353959063697),(133,945894393560854487196821544998),(134,16175071353),(135,113949818670703251751870484),(136,139103321989175),(137,11073388584),(138,122060220588164),(140,126038264890353077132386357),(141,574461306762619314506298589224),(143,309521584181288422752305537053),(144,51512290927688938728386912515430735925),(145,118211258318920),(147,8620910540316525224013882622099503),(148,1062976520820391976),(149,139104932864040),(150,172884213875440686624026787890534719815726),(152,314470925933343347038734303240),(153,106114751766568),(154,123710025203927),(155,103366374359080),(156,1044962120432017448),(157,132504104607784),(161,136904835670056),(162,21460573363691889757585447),(163,279807697917532493240246542368),(164,14093884489946423287870),(165,16175145000),(166,15638257704),(167,983142),(168,15638011944),(169,68010157743385838343037070),(170,8377167518912596803964546518016053),(171,7932928714643803881604),(173,2576175541247722071355509870936124),(175,594258976112893311108839342121),(181,128108608430120),(182,85771571437601),(184,136901614297128),(185,106115288719400),(188,557140120071893146995522715793),(190,106115287646248),(198,314470925933356861686712442911),(199,1139543211977138333),(200,101717106917416),(201,38388007003775639509983263),(202,139104395993303),(203,100617059360808),(204,8560118009300698333224),(205,130857387352104),(206,940927521831035346569444827156),(207,1013428127752822919),(210,14429692037),(211,990907377212645429),(213,16712081472),(214,7261672150976014194485563201347625),(216,4686022490505305563183),(217,9445872500154839023776),(219,1085494518957334568),(220,127005875298344),(221,101716034101288),(222,100616522227752),(223,136901613223976),(224,8117535776865288159285),(225,8560118009300832780328),(226,77380661375804228358357135),(228,114859316620756203868667949),(229,819750800901324841),(230,140754199969832),(231,118207433293958),(232,15503237160),(233,864792845494951977),(234,7748194943147648823081680679305247),(235,8302034753246343700625),(236,42207857199140497996365410265264685192),(237,7646782895129870252964139848360001),(238,63144333707500738232306340074820542472),(239,1044959371517657128),(241,8560329705969767489668),(242,8560307171478016008233),(243,1085491768163991592),(244,940927521831035315783253532701),(245,1153058407294894120),(246,136905372393524),(247,314474553079777626238512078879),(249,77078208478886550144745632),(251,14429618309),(252,8191345281055680061594),(253,2039910),(254,76776087835077566113988807),(257,93091568025197764837515309),(258,38388007003780588386484328),(259,11437553318590417354774),(261,61150735075500300195430143892107182125),(262,9445818456958974828701),(263,77077876451004021784944680),(266,314474553079777630087809523753),(267,21104030033902548466414372910912946207),(268,85770296074293),(269,4361032538129263103672664084357151),(270,7932955736791659372584),(272,69521167628617264081068182),(273,108203214755541697383882799),(274,9445818456958974828703),(275,21103441779643301547947994440788197420),(276,487335527730987866129827097994249967599657),(277,1153045214363123871),(281,11806425149670294986797),(282,139103322169367),(283,123708011151414),(284,2576175540341064595613143198580774),(285,9372026980363044200594),(287,16712015912),(288,14020088505352818434077),(290,279805581928377254618731978783),(295,1783461190794838047),(297,14093884491595489222703),(305,16710533160),(307,140204444229684),(308,765081100233190251251412410409),(313,4685900878472496381983),(315,15100780691),(316,16711606312),(318,8560302681077159526453),(323,1396163716931960851),(324,12282388532),(326,589388335077734885857441026375862284599300),(327,16711614536),(328,6267579042081445938625939830702133),(329,4361111770523534340076616561385513),(330,9372026980363044200631),(334,136902688120872),(335,828762946682650664),(336,89464680079549716725309476),(337,103916265185332),(338,101715899752500),(340,41376582540004405519032963642356564016),(341,569519521387264314457717989526),(342,77380661330763833568460990),(343,1022603457747123634779745738814),(346,1396149973036613654),(348,279805581116707001826910928918),(350,93696104915636158239940630),(351,136902688038952),(352,120959769223302),(353,139101711081605),(354,3137847),(355,968389382095953972),(356,136902151184424),(357,9187469451135155609641),(358,115457101809206639930646575),(360,127006882062376),(365,136901614297140),(366,62644372528648775822812339073657937951),(368,139103322218702),(370,136902151184436),(371,1153058407294967848),(374,13422567511),(375,132506654711848),(376,13422764129),(377,109960826789897),(378,1153061707440529568),(379,1837538473331490847),(383,15101255881),(384,1121520016971981000),(385,131954818097257),(387,86865781186615),(388,124258908332187),(389,14020088513050473570349),(390,299617156655956188533887328285),(391,77380661308245835633057952),(395,14020088509750529450013),(399,41875347296849817537852971886221623337),(406,111225787599515054718165033),(407,14899929286),(409,1153058401858093096),(412,77380661434356520065622188),(414,136904298733608),(415,16980582641),(418,100066162565253),(419,224851335888900),(421,140204444295361),(423,855785096552194183),(424,9298240004618700030148),(427,1751935993403244575),(435,1947346557761733558664032065798188),(441,19345137664825822487609374),(442,38083487868852574695555102),(457,1044949476249731124),(460,517290344743235863483545615603144143151137),(463,2576145825245948775514051426254880),(467,139104932864201),(473,96723363809152950832799776),(489,136901614297152),(502,309519165960660268822827368477),(512,131954818285649),(515,11437373169107428777991),(528,1148544363515273416),(532,933444573054567718107344601165),(534,136904298733751),(536,126034501605920164077404172),(539,1013431976714641568),(547,2535581002713029497046704324870164),(552,16174227543),(555,999917328065093779),(556,1974344),(567,132499272179815),(571,123709487816756),(574,10537312308),(580,37782510824075525559132180),(593,15385147558008749203476),(596,16644636769),(600,9408852893621573304462),(606,1062977070576648398),(609,13758603412),(610,2250741493063529701382),(612,1121500773102043188),(620,314474553079777631738687561757),(629,923345687764066357),(646,123709890871453),(659,314470925933343354736255344681),(660,15033376841),(662,1824027674583752780),(666,14093884496543895789647),(670,1824010081726464031),(685,68010194853064910488985750),(694,38388006895667805359087654),(698,14362935393),(716,139102315061300),(727,11363757335096324431892),(733,10000318516),(734,1148554809278128180),(754,1121500773101920308),(757,17114800369),(776,4575283464424686731308),(778,136902687752229),(795,8523395679382683246727),(802,123709488029855),(810,106115287662644),(813,123709890969806),(814,11806479192864413949969),(819,7647018130938571280943393435738153),(829,9187491980684071280797),(830,136901613240372),(835,3383639),(846,139104932601908),(871,4612240023311276949550),(887,8560329705973458854023),(888,139095066730549),(889,1035927981531652233),(892,309513120224685469469543284740),(895,127555697942580),(898,4132561606655657492524),(901,702644564997996597),(902,1445725306757038142),(904,14765154356),(905,136904298733620),(908,940931148534693700615275003949),(918,32702415033070578003113040758655086730851008004100),(919,136904768413748),(940,213858904293420),(942,13154541620),(943,222652312633348),(944,103366442246196),(946,216057927548972),(947,3164365417335621246404594833367072),(948,11363716799950899028004),(950,3547445),(951,101167016222772),(953,71946818192323540885839204623788949510),(954,14093884498193834369086),(955,126941712344346214680379418),(957,15503646772),(958,14020088505352482988085),(962,4686036011203080978492),(967,139104932864148),(971,11437512784544503603238),(972,62871706505693199774892168),(974,3547433),(978,139104932864188),(979,222105241501740),(984,14765236357),(985,11437553318590417379366),(989,3514711),(991,14020088509750731038780),(994,16980336836),(995,37783101318059662709833774),(996,9408965514403885097150),(1003,86867257516055),(1004,3547457),(1005,89464975227449398050234376),(1010,69521167673658756234920070),(1011,1134992872366907445),(1016,132506654711860),(1018,120960373202996),(1020,1153060607929041102),(1022,127008023060646),(1030,2576175538829538314154138227048489),(1032,3449191),(1033,3481959),(1035,139103322169477),(1036,1153061709319733421),(1038,1148541614736023735),(1043,4464580473187998277652),(1044,140202162643145),(1048,3481969),(1051,172884214037699963453313920239611280605213),(1066,9408965508355497402529),(1069,8191075032088595030158),(1072,1711436585125765173),(1082,63144333707500738232306340074820542502),(1103,9445881507353288368288),(1109,34156250045217882449068076),(1114,15637348424),(1117,1080990367828746281),(1118,8322490455),(1121,9372026980363044241609),(1129,14093884498194169839678),(1130,14094316844858378477599),(1131,3383607),(1132,14093884498192760234015),(1133,3416445),(1134,38388006967746290789048373),(1136,1044949476249731207),(1139,14020097521899197399100),(1140,16846127252),(1143,314470925933311831188131192863),(1145,3383679),(1148,115462211084421),(1150,3022388550109469136026666650640416),(1155,309519165960660268824102510624),(1157,140754468806875),(1159,140204713124072),(1163,101709120978984),(1164,1148554809277931677),(1165,2892097),(1166,314473646274736963220765335593),(1168,127008023060630),(1169,101712879157288),(1170,120960373596361),(1172,999917328266420381),(1176,309520675531379683284700413984),(1177,11363739315200122454036),(1182,3320765255823988736044),(1184,15385147560757058314260),(1187,15034138745),(1190,14765711508),(1191,314474553079777614144353992736),(1196,14832746653),(1198,3416373),(1202,140202430685341),(1204,38388006850631808615448607),(1205,3449209),(1206,15385147558008749203492),(1208,3383655),(1218,309521886338902304169849552916),(1219,14020097521897922011165),(1224,140204578291884),(1225,14094508180),(1227,37783433354935644281241632),(1228,11843278096073809510408),(1232,63478344906699133715565043604680835127),(1234,549700692219197856098387468438),(1235,9298240004618700071108),(1238,3547447),(1239,38387564200847577683779625),(1243,37783212016539602115731488),(1244,314474552415622775944287592494),(1255,14899929238),(1257,137454121574547),(1263,11363757328498919055401),(1264,8560226109437798293637),(1269,16711753912),(1270,14093884496544566927454),(1271,314470926191642825358326612016),(1272,2576175540341064627155384631164976),(1280,14430052373),(1281,1040455223410835663),(1282,1040455223679312073),(1283,118210788761747),(1290,14093884494345342033979),(1298,13154099221),(1306,1080990361453142057),(1309,11806479219254303629329),(1310,124826276857169123924820030),(1312,886400735498763035596462563366),(1313,85768417058849),(1321,111225861386506744732450857),(1322,131951059410985),(1324,127008492937417),(1328,123703514824776),(1335,1080973869852729385),(1337,113945944534689999508381741),(1340,11806425149670160670752),(1342,108202698242201285109932073),(1343,14093884489946423025695),(1349,139102315454665),(1353,14093884494344268242975),(1354,14765670421),(1356,118209782145156),(1358,89464347858003058472853512),(1360,11806425149670295044137),(1366,124826276857168573564903465),(1367,11806488233050628382752),(1371,122060220710935),(1372,7932955736241568268447),(1374,118203875909655),(1375,1441187618040832017),(1377,9298167939327006572692),(1381,63473212942076378570752009616767696940),(1383,257511175503540295367743766536),(1384,968389382095954055),(1385,16712081633),(1388,140204713124041),(1389,139104932995297),(1390,1148541613997547677),(1391,8560329699926614810760),(1396,945856316234855744563084771390),(1400,981902929958609095),(1408,14093884498193834369118),(1412,4685909879623765975069),(1413,1040453574142976132),(1417,9335097456271780610249),(1419,4686035998006323879967),(1422,14020088513050138124341),(1425,15101305038),(1428,14093884491596093415511),(1430,139104932864184),(1433,122609976516767),(1438,139104932667585),(1451,14430027926),(1454,4686036011203080994878),(1457,11806479219254303899693),(1458,14765711556),(1467,14765670533),(1468,17181909193),(1470,120959769223301),(1471,120960373203077),(1473,9408884439714182586569),(1475,14430052500),(1478,63140865388220205712173265938026971165),(1483,129757942980772),(1486,118211594543254),(1492,140202162643094),(1496,140204444549345),(1499,136905372795105),(1500,15101173908),(1501,9445881507353287975057),(1502,122060220809351),(1503,14899929223),(1506,14429184023),(1509,314474553079777614144354091049),(1512,11363757332347545362452),(1513,940927524376686025993053708338),(1515,139102650998985),(1519,123708548292756),(1521,14765711561),(1522,15101288649),(1524,13490094227),(1526,139104396042404),(1527,11806488200064943972400),(1530,136903157948614),(1535,11437553318590417379350),(1536,111225344864159680946511889),(1538,1135039063399170237),(1541,111225344864159681416273961),(1550,139103322128580),(1551,4686036011203483729982),(1556,936859236700397701),(1558,72241878047169870420320452),(1560,93091900341310668878880788),(1561,136904298799297),(1563,123709689569481),(1564,131956831363177),(1567,14020088513049064284205),(1570,4021822604766240948252),(1572,108203214755541699262930991),(1578,130857387614409),(1584,96718751479049958212427805),(1586,13872514559911377379369),(1590,139104932921569),(1591,139104932602039),(1592,38387564200849226951163935),(1593,1153045214430617760),(1597,139103322169492),(1599,13245334269153927553118),(1608,38386900045993434027507756),(1610,123709689569425),(1611,139104932995304),(1621,11363487112520941248532),(1627,4686036011203685048382),(1629,132506990731460),(1631,106113677393950),(1642,115457101795695841719599151),(1647,824246153117745284),(1648,8781695141206782714022),(1651,93998668456996079970009126),(1653,10537312390),(1657,70126184003803232857030790),(1660,126456051982423),(1662,11806425167262682431505),(1663,115457101755155197461012511),(1665,140204444491977),(1668,136902688121015),(1672,936859236700815369),(1673,122060220391571),(1675,14093884498194371297374),(1677,108202919607636518030991401),(1678,7674750865950549016711),(1680,7261417109033268289162141384499241),(1681,936859236565573641),(1684,11806208974137992667153),(1688,14020520860264170283068),(1690,16980353230),(1691,15033098313),(1692,16979828883),(1695,15503794340),(1697,13422764119),(1698,111225344864161882050240585),(1700,132506655056079),(1705,120410952949910),(1706,96718677764131257546350633),(1714,123709756727446),(1715,314473646274736963220564008998),(1721,1135030266232430748),(1724,1139528916715102367),(1725,968361341193601156),(1735,120959769223315),(1736,122060220309636),(1738,14899970263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6442804d0069 0x23cc43883650ee9 0x239c43b88510c8a 0xcf443c831d11ba) (w 0x14440887f1112 0x14e44188870d4a 0x21fc039c23f1761 0x3c026803500a6)) (q (w 0x4d46c84035910a 0x4d2029c8170a2e 0xda03dc5530cb6 0x203c42e81870eda) (w 0x1b2c25186eb130a 0xaf443b407d8d4a 0x7dc42e8a99135a 0x1a9436580c10dd6))) (q (q (w 0x21bc44383270162 0x146428b80d907ae 0x1ec6ca89cf065e 0x2204357887f1106) (w 0x21fc4448301000a 0x221401a804d001e 0x136026887e8147 0x21c0e983ab061d)) (q (w 0x155439882ad0d86 0x28c02680050842 0x1fa01ac885006a 0xa743a8404d800a) (w 0xcba03fc1430d7e 0x34d45898af108a6 0x2a2c1e48be30f8a 0xd40a18087894e)))) (q (q (q (w 0x221401a807f110a 0x12da03fc03505fe 0x2ec4ac832f00c6 0x50c49186c480c7) (w 0x7aa051c885006a 0x18a053c2c90e66 0x29c0a1890f1762 0x1df2031c4a71052)) (q (w 0x1f4442e83a30cbe 0x3242d784a30eda 0x1f9c52188871402 0x21fc0a1890f00c6) (w 0x32031c1431762 0x18c05140a79a26 0x221401a807f001e 0x18c15f887680c7))) (q (q (w 0x18e4418885006a 0x235c5568bc50579 0x2cf4443407f8d66 0x28e01a888510f2) (w 0x2144675898710dd 0x21c45c3807f0526 0x22240028881031a 0x18c01a8883110a)) (q (w 0x1d2c0e9407f8146 0xacc43f89eb16f2 0xd4031888500fe 0x21e4684887680ff) (w 0x1fe01a888500fe 0x2de42fb80870ea1 0x221401a83970aee 0x1cf443f408780fe))))) (q (q (q (q (w 0xbfc3a840a396f2 0xd41cb8b790146 0x1fe03f8087110a 0x23f2043c34b10f1) (w 0x221c18e8b8700d2 0x21c4418b790e4e 0x28c681887e8147 0xd4007806300fe)) (q (w 0x1bcc0cc4035910a 0x17c401a40638386 0xd43a486bf110a 0x16ba03fc879110a) (w 0x1db43b98bff0156 0x6bc08c885d0f7a 0x1b2c140835f11ce 0x21dc352831d0ada))) (q (q (w 0x1b140418171110e 0x1444085f1094e 0x20e4448ad310fe 0x354c5ce8b33011d) (w 0x21c402289cf16ae 0x325c0e98887162e 0xe5c00284a70d8a 0x2224569887f0be2)) (q (w 0xd4442800f0106 0x221401a85eb00fe 0x3c0168034801f 0xd62ca8128801f) (w 0x1ba203fcc3715b9 0x20e36588e7188a 0x3382047c73905e9 0x175469040a38c8e)))) (q (q (q (w 0x2b60b080ac8157 0x6642ce81330c45 0xa5c262829a8163 0x3260b881cc8177) (w 0x21fc068c00f0ae9 0x3d6007887c81b7 0x231a081c5331111 0x49644280050de2)) (q (w 0x248c363873f10f1 0x4a606d88850286 0x189c1af870d18c1 0x4a6094831b1112) (w 0x2ec68d867918fd 0x101c14380ff098e 0x1ebc1b683690576 0x2ee556852719ce))) (q (q (w 0x1467c88890c4e 0x3fe0d485c90502 0x49407f8129110d 0x21dc07a88850206) (w 0x6a405d40ff9106 0x2ee2e486270502 0x40e0a1890f110d 0x3fc4428ad9110d)) (q (w 0xf4c4f540ff81b6 0x82c49e4125910a 0x1a2433c83dd08e2 0x27b4069866506b2) (w 0x17241cf86271652 0x222429982531102 0x25c4479895d1062 0x29e43e787d10faa)))))) (q (q (q (q (q (w 0xafc18d800504ae 0x4a644281251106 0x221c099c8b5121d 0x4a6442812907fa) (w 0x5bc4438c6f10f1 0x36c44280ff0252 0x14cc26c40ff81ea 0x21c0fd88890253)) (q (w 0x25b20b0c8851106 0x29e406087d10c2a 0x10520b3c327088e 0x1b6232847b00da) (w 0x21742988b8d0481 0x20141ad876d0afa 0x1a944a084890b5e 0x12f20b4c503064e))) (q (q (w 0x107420f843f0d32 0x3040488993097e 0x1b8c1e4806d02d2 0x220c44288770286) (w 0x59c441406d82c2 0x140c06d816100da 0x1b644280f501fe 0x4a444480871109)) (q (w 0x1b40b781fb1106 0x3fc07a80db110a 0x1a14366872c80db 0x25c446d86eb062e) (w 0x1f3c3e886b50b92 0x30c06286091102 0x111c3b38a79136e 0xc9c3528005057e)))) (q (q (q (w 0x221409288830a06 0x1b407f80f501b6 0x19444c887c8824b 0xefc2b5827104ca) (w 0xdfc0f9816d10e2 0x4a444488790e66 0x58c44181fb07a6 0x1b4092815d02de)) (q (w 0x221400280f501fe 0x2212036c87f10de 0x37411b40ff84f2 0x221206ec879110e) (w 0x8ac02741258666 0x21c465f852b14aa 0x15dc0f780bb101a 0xe0c0e2404f8d6a))) (q (q (w 0x3643eb84b10aba 0x23a442a8c728177 0x132c21184f90a56 0x1a143458bb90dd6) (w 0x6b453e80c10c4a 0x236c40987bb17a2 0x1ef43e087c312ba 0x222401380bb057a)) (q (w 0x1a9435a8125009e 0x1405e874b064e 0x3c43e887b07b2 0x37443b888503f6) (w 0x21e2027c87900da 0x2214441804f085a 0x1cf4064404f80da 0x2ca40838a528193))))) (q (q (q (q (w 0xce206ec2570c4e 0x74c59641079032 0x2214443812b072e 0x7ec46e8876824b) (w 0x4a403988888253 0x23cc64880d280e7 0x1f3c305860912e2 0x1b2c12b8a79132e)) (q (w 0x4a65e5836306b2 0x4743e383551261 0x18ac3758b1d09fa 0x29f468d86850c52) (w 0x314146881510ba 0x9a44ef82990186 0x1a9418d82810352 0x15c19682288257))) (q (q (w 0x25c43e986a508f2 0x1f4446d895d0f9e 0x197402bc7d51062 0xf64095887682c3) (w 0x22ec0028cf903f6 0x2214002812500e6 0x3c43e804f00da 0x41c444407390f6)) (q (w 0x25744188cab01ba 0x1f3c3e887d511e6 0x1104639815d14f2 0x1afc060890b0ff2) (w 0x32405e85170f1e 0x14443873d029e 0x2214007887d0636 0x1414648812c817b)))) (q (q (q (w 0x1f603e810509fa 0x294c60584450091 0x20c40698a411652 0x214442c897111e6) (w 0x1f4061811d11ce 0xa44094835906c6 0x1a9418d86271796 0x1261ec86b504ae)) (q (w 0xda03ec31b02c1 0x1f3c4b886a5020a 0x1b3a01bc7d112ba 0x1bac48380b3012a) (w 0x11042ac858509f2 0xdc0608bb90846 0x1f544b888db1062 0xa453c87cf0fa2))) (q (q (w 0x1f44368c951776 0xc6c4448731004e 0x1ad402483d90d4a 0x7ec007887d110a) (w 0x3fc44280051176 0x1b4039887b017a 0x221a014c883009e 0xa40368885074e)) (q (w 0x22146198878806f 0x2982024c06d0052 0x14440887711ba 0xa4442806d07fa) (w 0x3fc4418049006e 0x1ce27c827c809f 0x1174048885b0019 0x2c8c28a88e10046))))))) (q (q (q (q (q (q (w 0x30dc205857f0b06 0xf245bc815f04fa 0x95c37185f717ca 0xc9c44486270b92) (w 0x3d468181fb0d6a 0x12403688850052 0x35a011c04f006e 0x108c22e802110b6)) (q (w 0x14545fa84150122 0x9f461b857f0b06 0x17dc5f283c916f2 0x1b8c46580ad1132) (w 0x8c4608d03064e 0x3c01480370092 0x86437806d110a 0x8e173873f110d))) (q (q (w 0xa63e280650845 0x8c43c40378792 0xb2a011c88501b6 0x22d435f40498586) (w 0x36c1fe88870e7e 0x124442404f910a 0x22dc292802301b6 0xda011c04f0042)) (q (w 0x120421140378102 0x12dc34c89a68093 0x21b2027c3c9082a 0x21ac3ec8cfd006e) (w 0x23bc1af88710292 0xb0443b88890c4e 0x136c43d8103057e 0x8443e81fb0a4a)))) (q (q (q (w 0x8c007887f110a 0x2df41654023910e 0x84292887b006f 0x21f426d8023110a) (w 0x220c443800f10fe 0x242c09781b28047 0x31b439e851f0f4a 0x8401188870f1e)) (q (w 0x19c0064023910a 0xf944ac406d80d6 0x1b4027841119e6 0x50c00283c900ea) (w 0x84442800f01a2 0x13e43f80230dc6 0x1d629980871111 0x21dc1e988b50d89))) (q (q (w 0x131c15e407d87fa 0x21c444821519ce 0x7ec2e486b50352 0x21f4442807500fa) (w 0x13c007887f0046 0x194025407581b6 0x2440608ceb00ee 0xdc27c89590a46)) (q (w 0x15f2025c6e30792 0x12c03a40659236 0x84442804f01b6 0x21e2025c8830046) (w 0x13e442804b067a 0x21c4436816501c5 0x222439889190142 0x14440851911ba))))) (q (q (q (q (w 0x1d413c887680eb 0x2214007804f10fa 0x13e02580230042 0x22c0d084eb05a9) (w 0x14ac2a881310846 0x108c02c879880ef 0x5e40a98077192a 0x1464078855b011a)) (q (w 0x20ac6a2407782ea 0x9441b483670f8e 0x8e429d854112e2 0x8540d880ab101a) (w 0x6a435a86cb0c4e 0x19ec43c407d87b2 0x29f434584cb0a56 0x1f043e188130f76))) (q (q (w 0x246443880e5057a 0x15dc1ec807d1112 0x1f60fd86b50a32 0x20643c842d10ed) (w 0x1d403ec87b00fa 0x20a03ac0051176 0x20b429d854111b6 0x21b42008c0113e2)) (q (w 0x2f2c0af835300ee 0x15dc35281170c4e 0x1de35a8257063a 0x21c443680571a51) (w 0x222439889190142 0x21dc3d8800d00ee 0x1d418e82770a32 0xf6400288bb00fa)))) (q (q (q (w 0x13c43e81fb10f6 0x12c4428023001e 0xdc02740238042 0x12c28c88850046) (w 0x1432010c8830042 0x5fc0508c95113e 0xde1ac87048047 0x12e4428ad30041)) (q (w 0x21f401084db08b1 0x12c43f400f801e 0x2a7466a400f801e 0x289406340218492) (w 0x1db400786a30036 0x6e42088db1096 0x16b2025c529001d 0x32027c5ab028a))) (q (q (w 0x77400740578c6e 0x8dc088888680eb 0x129c5bf8b0a80ef 0x21ba03ec5570a32) (w 0x3b4193800d034a 0x129c155811901e6 0x3c00488890d96 0x21c446a8bbc8107)) (q (w 0x21bc25c807d19d6 0x3c00488891862 0x1db42538a031646 0x1dc41f88f31096) (w 0x129c5018b23152a 0x1a9c18186a30d7a 0x1f600780091112 0x2bc1038235110d)))))) (q (q (q (q (q (w 0x2204140807d10f2 0x1a8c35e884b135a 0x2444486a70606 0xd4c041407d801e) (w 0x155c0bd80770eea 0x86c0aa887110f2 0x20fc47988410b4a 0x222435386a30d7a)) (q (w 0xaba041c00f0012 0x21e440b83651532 0x21c410b8077110e 0x20fc04188770c8a) (w 0x1a9c2bb86a30d7a 0x3c43e80091112 0x4d45bb81148107 0x21dc2538a031646))) (q (q (w 0x21f4041807d1102 0x12c181888309be 0xda025c3fd001e 0x31140634037885e) (w 0x1f600786a310c2 0x63c40b8517016d 0x1efc2a3807c8107 0x3c35183151526)) (q (w 0x21e3a6820c80fb 0x7fc045830903f1 0x2c8c1778b65026a 0x16540db8529094e) (w 0x21f4025800f1a92 0x31ec294408d9102 0x33c01b87848123 0x80c5f74037963a)))) (q (q (q (w 0x25618c800f0d46 0x23600784df0119 0x21e400780770a51 0x64c1a382f68143) (w 0x21c4375842f01c2 0x30c4062809d0186 0x1d344378225064e 0x1db446d8529010e)) (q (w 0x1a8c35e884b1082 0x23435485cb0096 0x222405086cb10f2 0x286007887d0012) (w 0x88407780250019 0x21dc48b802b043a 0xff443c813b0142 0x21f404685a50096))) (q (q (w 0x12c0ca8528804b 0x31ea050c00f10fa 0x221a041c5290106 0xf400b40a18142) (w 0x2ffc0f485af0ed2 0xc7400786a306be 0x24f42bc8aae802f 0x1b2c29a84fb1596)) (q (w 0x29403e81d4807b 0x23cc322887106ca 0xc743c2842f107e 0x2444486cb163a) (w 0x1a8c35e884111b6 0x1f643f800f0d52 0x10bc00b8877007a 0x1b2c18e8785163a))))) (q (q (q (q (w 0x236c47980a1059a 0x20fc3ec89ad0eda 0x9435e884b1082 0x172c02586570d46) (w 0x24444808d0d52 0x12a01ec00f10fa 0x3c04685a50106 0x2ccc2d140a590fa)) (q (w 0x21bc0cb81bb134a 0x57408e8ab9059e 0xe8c0a58871008a 0x181c104827f06ca) (w 0x6740e480430e32 0x221c3658785013e 0x236c04a8877014a 0x212c42087d90eda))) (q (q (w 0x80401283190d7a 0x21f40048889007a 0x1aa42e5804b0d46 0x3c26f800f011a) (w 0x32ec170802e804b 0x16542ee8bed0c26 0x9402587411a92 0xbe00788870a52)) (q (w 0x273a01ec4e1001d 0x21c59181a7026a 0x56a022c04b094e 0x11443c831d006e) (w 0xf443f84a71406 0x195c440802f0d96 0x236c42587d90096 0x1af441f88f31082)))) (q (q (q (w 0x1a8c00488890d4e 0xbe00780250bae 0x3c0258083110d 0xde43e802f0b4a) (w 0xa0c1b581010eed 0x1bac21780b90e0a 0x60c193809d05e6 0x21c07d886f197e)) (q (w 0x12c32b83fd0e9a 0x236c425879d12d6 0x20fc47989711082 0x175c35186a70d7a) (w 0x2224365802f004a 0x21da01ec00f0012 0xf443c801700fa 0xbc01b84e10a52))) (q (q (w 0x236c425876d135a 0x222435386bd1082 0x175c351887d0012 0x345a00bc00f004a) (w 0xbdc37c81b50c62 0x2ae4306879310e2 0x1ba4021875f068e 0x9fc14281a1187e)) (q (w 0xc9402d805d10ee 0x1044ef88750d96 0x7d4050810500ea 0x1db446d88f3002e) (w 0x212c420883f0f3a 0x2444486a70d7a 0x942eb86a310fa 0x5e00784df001e)))))))) (q (q (q (q (q (q (q (w 0x198c3d6847b04b9 0x9630887650cc2 0xbe0e88d8f0019 0x159c2b080510845) (w 0x14ac574403794b2 0xd7c3d981210342 0x20fc479884b135a 0x1654377802e807b)) (q (w 0x1164e9800c8083 0x16540208b8312b1 0x259403f404182d6 0x12624680488097) (w 0x230c230856702b1 0x34e4006405198aa 0x16e25388f915a2 0x2e5a02ec16b006d))) (q (q (w 0x9cc4f6407582a2 0x10a446d88f30616 0x32dc35e8841107e 0x1a9c35186270b8a) (w 0x79203ec6cb001e 0x34fc2ca85e113c2 0x277c344830a80ff 0x5c17f887a8107)) (q (w 0x5c22c8882810f 0x25600b8458811b 0x1af401bc0371871 0x261c42b896b02a2) (w 0x1a9c00b887b0d46 0x3c43e80091112 0x3204ec08d0cae 0x2bc42b3803108ae)))) (q (q (q (w 0x12ec2878d350796 0xda04fc4a7129a 0x30441380378b86 0x48c6bc8877013e) (w 0x21c43f809d110e 0x3c43e801710f6 0x276437808d0cae 0x5c43d8037001d)) (q (w 0xde046865710fa 0x17600b805d10f5 0x140400c86070861 0x62c00a807508e2) (w 0x49c3ac8787004a 0x61402e88810c4e 0x1db44b888311266 0x210441f8847135a))) (q (q (w 0xa0401b86bd1096 0x35e404f88770182 0x5c43d86a30246 0x21f400488890d4e) (w 0x21fc443808d001e 0xc6c191887900ee 0x21bc04e83270626 0x21ec17f887c802b)) (q (w 0x16540544019802e 0x195c03e888102a2 0x129c00b887b011a 0x24444801510e2) (w 0x762012c87d001e 0x2e7420684d10092 0x34d403583cb15e2 0x70456880cb0a1e))))) (q (q (q (q (w 0x23432b802b02e6 0x129c43d8b0910f2 0x21fc0128123110e 0x222400a88710032) (w 0x21f4437800f0012 0x1c2c5c34019802e 0x9600b887b068a 0x24844408c390435)) (q (w 0x21ec00c8877004a 0x21c40468657002e 0x21f40048889002a 0x24942114015801e) (w 0x24a42b3856112b2 0x21f400a8019894e 0x230a012c01710f6 0x2b7c03684af1406))) (q (q (w 0x240b58a05186e 0x21ec0468657001e 0x21b2015c87d002e 0x14ac0a281d7157e) (w 0x8cc67f8a3d00de 0x1f644798365142a 0x212c41f851f10f2 0x86c35e888700ee)) (q (w 0x220461c862700fa 0x5c43d86a30056 0x21f400488890d4e 0x540468657001e) (w 0x21da015c02510e2 0x21f41f3816b0272 0x1e5a01bc01710f6 0x18940d08a7f058a)))) (q (q (q (w 0x3c3538c550ffa 0x21ec01b805d86de 0x21c4015887f002e 0x21f40048889004a) (w 0x16c43b4037801e 0x1f4075888706de 0x14e401b88811872 0x21ec351802b10fe)) (q (w 0x21f40048889002e 0x540468657001e 0x11200ac02510e2 0x7445f286ef03fa) (w 0x5ac2ca819b05a2 0x3c00a801d0e06 0x9600b887b012a 0x28c591804104f9))) (q (q (w 0x5c43d81b902d6 0x13a012c0251112 0x166c00d85911892 0x81430381510792) (w 0x32dc36586270616 0x22f400b887b1106 0x210446d88810566 0x30e435e883f12e2)) (q (w 0x1aac3518095004a 0x1b2015c00f002a 0x30dc060841517d2 0x21ec1e48be5021e) (w 0x1a8c35e88bd002e 0xde00780150d56 0x9f461685810e45 0x23c1078c370792)))))) (q (q (q (q (q (w 0xdc43c8739103a 0xec00b887b0982 0x9461c8883117a 0x22240078015012a) (w 0x5c43d81510056 0x2384017827c804b 0x2f941a88c370a2a 0x5400e85950792)) (q (w 0x5c43d816b001e 0x10a4113402b812a 0x2c045948a73024e 0x22f465b86cb0c4e) (w 0x212c4d688470502 0x1af441f88f312e2 0xbe00786ab0d46 0x6044378073007d))) (q (q (w 0x21ec01b8879011e 0xbc44488bd002e 0xac440800f1872 0x220c43f802510ee) (w 0x21ec0a88015012a 0x3c00a84dd002e 0x96043887e802b 0x2ab415e8abd1a35)) (q (w 0x1fa015c8810c4e 0x545f28c370792 0xde43f801710f6 0xdcc0108d230445) (w 0x1b2c03e8cb703b6 0x25c43ce85d30d46 0x236c041883f11e6 0x30dc425876d1082)))) (q (q (q (w 0x31941e4801b17ca 0x22f435580951106 0x3c012801510fa 0x220443f801710f6) (w 0x34c421b4021806e 0x21c41ba855d0126 0x20c41f89710d46 0x6c3b6884111b6)) (q (w 0x222401b88810792 0x21e418e8d550042 0x212c3ec83b302ba 0x22f4355888318ca) (w 0x21ec43f801d002a 0x3c012887d002e 0xcc030403b812a 0xc28c81e10582))) (q (q (w 0x11c00087710ef2 0x5941b08357049e 0x4f4186813f0282 0x95c6aa831d0076) (w 0x7435188790766 0x1a1c3ce87d90ba6 0x21fc4238831107e 0x236c041801710f6)) (q (w 0x3194425876d1082 0x22f404a88830d56 0x3c00a802510fa 0x11ac1ee80888003) (w 0x13f429e87c71156 0x1a8c37586e9085e 0x32fc01b8881108e 0x21bc193818310da))))) (q (q (q (q (w 0x84444808f0302 0xf2400d87a70002 0x20c43f801710f6 0x212c3b6884111b6) (w 0x25444186ab18ca 0x54012887d117a 0x1a8c5e94003801e 0x24c001401b801e)) (q (w 0xc9c00d86890d1a 0x4047818110de 0x212c3b680211112 0x20fc4b8884111b6) (w 0x25444183c918ca 0x21f435588bd002a 0x21ec43f800f004a 0x601b8881002e))) (q (q (w 0x222400d804b0431 0xaf401782810fae 0xf2401b88810002 0x21044d6876d11b6) (w 0x220c2e98c651096 0x21f435588bd012a 0x5c43d887f004a 0x21ea000c00f002a)) (q (w 0x2432b8017052a 0x21c2001c00f011a 0x27b403e852b1252 0x5c43d80031102) (w 0x21bc41f88f30d96 0x1af442088db130e 0x2342e986a30d4e 0x244448001002a)))) (q (q (q (w 0x64438401b801e 0x21bc00d887711b2 0x400b887b130e 0x20fc479884111b6) (w 0x2444486a70d7a 0x3c04685d30d46 0x30a40064019802a 0xa45788a070092)) (q (w 0x2f5c5c383c90f8a 0xc4408627012e 0x1af442388310cae 0x1a8c00488890d4e) (w 0x221c00a808d0ba6 0x5c43d887d0032 0x142001c00f0002 0x1e5c0bb80f306a6))) (q (q (w 0x68443c80970396 0xf443886250c96 0x17462a87fd1186 0x5c43d83e70bc2) (w 0x212c4d686570002 0x1a9c35e88471062 0x1a8c43e80091112 0x54007808d0ba6)) (q (w 0x21dc015800310ee 0x20fc4d689710006 0x222435386bd1096 0x174c351887d0012) (w 0x137400a800f011a 0x1ea000c00f0002 0x407e40039aca 0x6dc0f3808b03fe))))))) (q (q (q (q (q (q (w 0x42ca87f11a92 0x17844d38392801f 0x5600085950792 0x3014058876103c5) (w 0xd40e881df0876 0x5f40898595029a 0x11f46b940178002 0xbfc5c38be31186)) (q (w 0x19c20840198002 0xf2404c815107d2 0x67c2dd401b8002 0x129c2948091183a) (w 0x86000801d10fa 0x7443e801b10f6 0x1dbc0424025910e 0xa240c880f7053e))) (q (q (w 0x54408d402b8002 0x4dc0c882890226 0x14e44f7402f8002 0x21c423d862706de) (w 0xc452a886d1102 0x34d401485d30476 0x264441887f019a 0xbfc5c38be30792)) (q (w 0x222443d84590246 0xa60008009110e 0xf2404c85950169 0x174c2e68a6f118a) (w 0x15a018c0010b86 0xce25383d51666 0x21da012c0290049 0x4253887b058e)))) (q (q (q (w 0x221a012c0250053 0x7443e80250042 0x4131401d910e 0x17dc01c84108043) (w 0x41e4809907d2 0x2e0058156804b 0xd600e80211109 0xde1af8627028d)) (q (w 0x21da01cc0250099 0x31c401b88710552 0x95c00288811486 0x14c63d40378002) (w 0xe4444803710fe 0x166443d833f1106 0x744428879004a 0x401a8887094e))) (q (q (w 0xde00e8884806b 0x444380350d3a 0x21fc26d828e806b 0xe600081bf165a) (w 0xee22c8adb1a6d 0x26bc45a872f10ed 0x14440853309b6 0xa8c3d2403d8002)) (q (w 0xfe000878f165a 0x220c01e869d10f1 0x21f401c801d0076 0x221c01b803f10fe) (w 0x4ca01cc001006a 0x21fc01c888909b6 0xfc01a887d003a 0x12a200ec887006e))))) (q (q (q (q (w 0x47c41b40358036 0x2204237847710de 0x74007888510fe 0x268201bc00110fa) (w 0xc843ec88db11e6 0x21bc4258841107e 0x220c18184770d7a 0xd7c01a803710fe)) (q (w 0x1a8400d86b310f2 0x400e887d110a 0x6640c18070806b 0x3ec37f81c300c6) (w 0x3c0a5813b0e9a 0x40be801b0226 0x3b42dd81ce801f 0x32fc2ab82ab01e6))) (q (q (w 0x32dc10b835310e2 0x220c18180171102 0xd4178887f001e 0x21f400d88850d42) (w 0x4159801d0dc6 0x2f9461b8392801f 0x41e48151002f 0x137443f801b9a86)) (q (w 0x2472007c00f110a 0xc840ad40358c4e 0x21fc23b886f0cce 0x1af45ae852b09c2) (w 0x1acc32b84590bae 0x21f41af801d0d42 0x14b443f40378002 0xe6443787a708ee)))) (q (q (q (w 0xe8443d83210622 0x20c400c87191542 0x220431787d911b6 0x307c4258841108e) (w 0x319412b803516ba 0x21f401b88830062 0x1acc36587030dc6 0x41af801d0d42)) (q (w 0x21ea01cc451006f 0x2a841d089b90732 0x236c418862f002a 0x2d7460f88810fb2) (w 0xd44258841108e 0x220c63285d304ae 0x1a841af80370072 0x1b2c371888510f2))) (q (q (w 0xde00786b3003a 0x22046a48bbd01bd 0x21c40c9852b05ba 0x1af4086874d044a) (w 0x1a8435984590bae 0x443e84a7003a 0x1a3455b82ba8073 0x346c2d6852b07ae)) (q (w 0x26b40d48627155a 0x319441f89711096 0xcc07c403b8d66 0x4d438889cf177a) (w 0x21fc5018b2316ca 0xec440801905e2 0x129c01c88830062 0xacc00e86e310fa)))))) (q (q (q (q (q (w 0x114400cc0010e06 0x6a4313810a8063 0x20fc47989710ba6 0x350a019c6b318ca) (w 0x220c0198881002a 0xdc44280190062 0x3e00e86e3001e 0xd745b180111541)) (q (w 0x2662008c84b0fb2 0x95c2ea8a3b00be 0x222400489468033 0x6c018c885001e) (w 0x3c444800910fa 0x39c074401b910a 0x21bc1eb865d0136 0x164009804b081a))) (q (q (w 0x4415087db10e2 0x1f6443d86a104ae 0x212c4d682870f3a 0x21f40d486ad18ca) (w 0x1f6a008c8890012 0x26c52a83d71a22 0x1ce404780bb0306 0x212c3ce801110f2)) (q (w 0x30e461b8c650352 0x545f288831102 0x1b8c43d84590792 0x2443e86ad003a) (w 0x6c01884df1112 0x2214444800910fa 0x406a4009801e 0xe00189ce801f)))) (q (q (q (w 0xba008c02b10ed 0xa7c43d85bb037a 0x137c00088770322 0x21f2008c01110fa) (w 0x2a6400140138052 0x4c294800f10ee 0x21da009c00910fa 0x11f45ef40158012)) (q (w 0x347403c401b8002 0x1dbc0068055069e 0x30dc00d831f0caa 0xf245f288830eba) (w 0x21fc43d84590086 0x1a8437184df09ba 0xa243bd8011003a 0x4c00480150002))) (q (q (w 0x2efc0534009910a 0x234c46c852b10e2 0xf5c53e40118d66 0xadc06c868d16ae) (w 0x21944d68811056a 0x6a42e7801110d6 0x19f4440835f0d66 0x4600080050d8a)) (q (w 0x4e004802510f5 0x3415c80bf060d 0x7c5d48bbf01b2 0x11f43fa84c312b2) (w 0x3c4418021094e 0x29e200ac0010012 0xc84281852b00ca 0x1b8c561886f1b22))))) (q (q (q (q (w 0x35ec3f2401b894e 0x359c1b788710526 0x129c00286cb0c4e 0x7ec0d4887b0b9e) (w 0x41338878803f 0xa400f88888053 0x7443b81ab1106 0x240108025001e)) (q (w 0x17c4008887e803f 0x84007801d15a6 0x220a008c0130012 0xa643b8881006a) (w 0x743658011146a 0x4c0048021000a 0x17ac4444011803e 0x11d400a801a8057))) (q (q (w 0x220443f888300d2 0x74444842110ee 0x84012800f000a 0x44015801f0026) (w 0xd7415c40138012 0x22044418871008e 0x2efc0068d1310ee 0x11dc001807b01b2)) (q (w 0x4401580130602 0x3c0128021003e 0x4004800510fa 0x3601080088007) (w 0x3e2d1860707d9 0x17c41768bb710fd 0x460018009005a 0x4e29989af1105)))) (q (q (q (w 0x241e485f7002d 0x22ec01440158002 0x14009887f002a 0x1b2c00680030012) (w 0x144408011003a 0xac00440118012 0x21bc521800e8027 0x12dc23e82a509f2)) (q (w 0x220c4d386991326 0xf242fb89eb0726 0x4004801d0dc6 0x4c006800305da) (w 0x1aec530400f8022 0xd740ae8ace802f 0x108c4388c7305e6 0x130c48c85190046))) (q (q (w 0x1400a88bb08fa 0x9c398888304ae 0x21c200ac0010012 0x64122886d0212) (w 0x9c00a886f0642 0x5c44188890e62 0x740d4800f10fe 0x4c00680030012)) (q (w 0x2400288810022 0xb9443c400d90ee 0x4004887b13d6 0xe006800309b6) (w 0x21e2007c9eb0011 0x4004887f0e26 0x7b4001c00d0006 0x9e2006c0010012))))))))) (q (q (w 0xa243b7887d0016 0x2e000800905b6 0xa008c2790011 0x3c176800b8016) (w 0x4001800905b6 0x179466f84c8801f 0x253c4b4835310e2 0x1c00288811112)) (q (w 0x2c44182570002 0x3416d82890ede 0xc008801d0012 0x16f443f40058002) (w 0x24001800f000a 0x20443f40018002 0xc159800f0002 0x12))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h106 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2544160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u44 Z1835 44),Z2692⟩,⟨⟨Z288,(R (R Z3933 u12 12) u76 76),Z288,Z288⟩,(R u57 Z1239 57),Z2044,(R u57 Z2921 57)⟩,⟨Z621,(R u85 Z1481 85),Z2344,(R Z3210 u122 122)⟩,⟨Z819,Z1588,Z2465,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u101 Z1895 101),Z2799⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,Z1319,Z2061,(R u57 Z2947 57)⟩,⟨Z690,Z1516,(R u106 Z2372 106),(R Z3260 u123 123)⟩,⟨Z936,(R (R Z1631 u28 28) u64 64),(R (R u114 Z2592 114) u122 122),Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),Z1958,Z2840⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1369,Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨Z734,Z1543,Z2399,Z3304⟩,⟨Z972,Z1658,(R Z2646 u123 123),Z3577⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3881,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1213,(R u101 Z2000 101),(R Z2880 u64 64)⟩,⟨Z529,Z1429,(R u44 Z2240 44),(R Z3155 u117 117)⟩,⟨Z780,Z1561,Z2421,Z3327⟩,⟨(R Z1014 u28 28),Z1796,(R u114 Z2676 114),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z1851,Z2767⟩,⟨⟨Z309,(R (R Z3939 u12 12) u76 76),Z309,Z309⟩,(R u121 Z1265 121),Z2048,(R u57 Z2925 57)⟩,⟨Z647,(R u85 Z1490 85),(R u106 Z2356 106),(R Z3234 u64 64)⟩,⟨Z897,Z1595,(R Z2484 u108 108),Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1143 21),(R u37 Z1907 37),Z2812⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,(R Z1336 u122 122),(R u121 (R u106 Z2096 106) 121),(R u57 Z3001 57)⟩,⟨Z698,Z1520,Z2379,Z3292⟩,⟨Z945,Z1637,Z2613,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R u37 Z1970 37),Z2850⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1375,Z2183,Z3105⟩,⟨Z749,Z1548,Z2404,Z3308⟩,⟨Z982,(R u114 (R u106 Z1752 106) 114),Z2654,Z3596⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,Z1218,Z2019,Z2887⟩,⟨(R Z534 u12 12),Z1438,(R u101 Z2307 101),(R Z3180 u64 64)⟩,⟨Z787,Z1566,Z2427,Z3333⟩,⟨Z1029,Z1800,Z2680,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R Z1868 u108 108),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z335,Z3946,Z335,Z335⟩,(R u121 Z1277 121),Z2052,(R u57 Z2929 57)⟩,⟨(R Z665 u69 69),Z1504,(R u106 Z2362 106),Z3239⟩,⟨Z923,Z1599,Z2488,Z3501⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,(R u85 Z1156 85),Z1931,Z2823⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1340 u122 122),(R u121 Z2109 121),(R u57 Z3011 57)⟩,⟨Z712,Z1532,Z2387,Z3296⟩,⟨(R Z957 u17 17),Z1642,Z2619,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u101 Z1985 101),(R Z2855 u117 117)⟩,⟨(R u106 Z503 106),(R Z1391 u123 123),(R (R Z2217 u108 108) u123 123),(R u57 Z3117 57)⟩,⟨Z771,Z1552,Z2412,Z3314⟩,⟨(R Z988 u81 81),(R u106 Z1756 106),Z2664,Z3615⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3919 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1222,Z2025,Z2908⟩,⟨Z555,(R Z1446 u76 76),(R u101 Z2317 101),Z3186⟩,⟨Z797,Z1573,Z2432,Z3351⟩,⟨Z1039,Z1810,(R u114 Z2684 114),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3797,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u37 Z1879 37),Z2795⟩,⟨⟨Z369,Z3977,Z369,Z369⟩,(R Z1311 u28 28),Z2056,(R u121 Z2942 121)⟩,⟨Z672,Z1511,(R u106 Z2368 106),Z3252⟩,⟨(R u114 Z927 114),Z1620,(R u114 Z2586 114),Z3510⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1166 85),(R u101 Z1936 101),(R Z2832 u53 53)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1364 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3015 57)⟩,⟨Z721,Z1539,Z2392,Z3300⟩,⟨Z968,Z1653,(R Z2641 u123 123),Z3570⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,Z1201,(R u101 Z1995 101),Z2862⟩,⟨Z512,Z1422,(R Z2222 u123 123),(R u121 Z3138 121)⟩,⟨Z775,Z1557,Z2416,Z3319⟩,⟨Z1002,Z1773,(R Z2668 u50 50),Z3619⟩⟩,⟨⟨⟨Z262,(R (R Z3925 u12 12) u76 76),Z262,Z262⟩,Z1226,Z2030,(R u57 Z2915 57)⟩,⟨(R Z559 u76 76),(R u21 Z1462 21),Z2329,(R Z3205 u122 122)⟩,⟨Z812,Z1583,Z2439,Z3412⟩,⟨(R u85 Z1060 85),(R Z1815 u97 97),(R u114 Z2688 114),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),(R u44 Z1836 44),Z2693⟩,⟨⟨Z291,(R (R Z3936 u12 12) u76 76),Z291,Z291⟩,(R u57 Z1242 57),Z2045,(R u57 Z2922 57)⟩,⟨Z622,(R u85 Z1482 85),Z2345,Z3211⟩,⟨Z823,Z1589,Z2477,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2803 u117 117)⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,Z1326,Z2064,(R u57 Z2950 57)⟩,⟨Z694,Z1517,(R u106 Z2373 106),(R Z3262 u123 123)⟩,⟨Z941,(R (R Z1632 u28 28) u64 64),(R (R u114 Z2593 114) u122 122),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u37 Z1959 37),Z2841⟩,⟨⟨Z465,Z4140,Z465,Z465⟩,Z1370,(R u44 Z2175 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z740,Z1544,Z2400,Z3305⟩,⟨Z979,Z1712,Z2647,Z3578⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,Z1215,Z2009,(R Z2881 u64 64)⟩,⟨Z530,Z1431,(R u44 (R (R Z2247 u12 12) u42 42) 44),Z3158⟩,⟨Z781,Z1562,Z2424,Z3328⟩,⟨(R Z1015 u28 28),Z1797,(R u114 Z2677 114),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R Z1865 u108 108),Z2768⟩,⟨⟨(R Z323 u5 5),Z3940,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1268 121),Z2049,(R u57 Z2926 57)⟩,⟨Z648,(R u85 Z1493 85),Z2358,(R Z3235 u64 64)⟩,⟨(R (R Z906 u17 17) u50 50),Z1596,Z2485,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2813⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1337 u122 122),(R u121 (R u106 Z2100 106) 121),(R u57 Z3002 57)⟩,⟨Z707,Z1527,Z2382,Z3293⟩,⟨Z946,Z1638,Z2615,Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,(R u37 Z1972 37),Z2851⟩,⟨⟨(R u106 Z492 106),Z4164,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1384,Z2196,(R u57 Z3106 57)⟩,⟨Z757,Z1549,Z2406,Z3309⟩,⟨(R Z983 u81 81),(R u106 Z1753 106),Z2655,Z3608⟩⟩,⟨⟨⟨Z183,Z3886,Z183,Z183⟩,Z1219,Z2021,Z2899⟩,⟨Z550,(R Z1441 u76 76),(R u101 Z2310 101),(R Z3181 u64 64)⟩,⟨Z791,Z1569,Z2428,Z3337⟩,⟨Z1036,Z1801,Z2681,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R Z1869 u108 108),(R u114 Z2790 114)⟩,⟨⟨Z336,Z3959,Z336,Z336⟩,Z1288,Z2053,(R u121 Z2939 121)⟩,⟨(R Z668 u69 69),Z1506,Z2365,Z3240⟩,⟨(R u114 Z924 114),Z1601,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3505⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R u85 Z1157 85),(R u101 Z1932 101),Z2824⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R u106 Z2152 106),(R u57 Z3012 57)⟩,⟨Z718,Z1533,Z2388,Z3297⟩,⟨(R Z959 u17 17),Z1644,Z2630,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R u101 Z1986 101),(R Z2856 u117 117)⟩,⟨(R u106 Z504 106),(R Z1392 u123 123),(R (R Z2219 u108 108) u123 123),(R u57 Z3118 57)⟩,⟨Z772,Z1553,Z2413,Z3316⟩,⟨Z989,(R u114 Z1757 114),Z2665,Z3616⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z3922 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1223,Z2026,Z2909⟩,⟨Z556,Z1447,(R u101 Z2320 101),Z3187⟩,⟨Z805,Z1574,Z2433,Z3372⟩,⟨Z1041,Z1811,(R u114 Z2685 114),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1128,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2796 114)⟩,⟨⟨Z385,Z4019,Z385,Z385⟩,(R Z1312 u28 28),Z2057,(R u121 Z2943 121)⟩,⟨Z678,Z1512,Z2369,Z3257⟩,⟨(R u114 Z928 114),(R (R Z1628 u28 28) u64 64),(R (R u114 Z2588 114) u122 122),Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1167 85),(R u101 Z1937 101),Z2837⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1365 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3052⟩,⟨Z723,Z1540,Z2394,Z3301⟩,⟨Z969,Z1654,(R Z2642 u123 123),Z3572⟩⟩,⟨⟨⟨Z151,Z3878,Z151,Z151⟩,Z1202,(R u101 Z1996 101),Z2863⟩,⟨Z524,Z1424,(R u44 Z2228 44),(R u121 Z3143 121)⟩,⟨Z776,Z1558,Z2417,Z3321⟩,⟨(R Z1010 u28 28),Z1775,(R Z2673 u50 50),Z3620⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3928 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,Z2031,(R u57 Z2916 57)⟩,⟨(R Z560 u76 76),Z1470,Z2332,(R Z3206 u122 122)⟩,⟨Z813,Z1584,(R u44 Z2448 44),Z3418⟩,⟨(R u85 Z1062 85),(R Z1817 u97 97),(R u114 Z2689 114),Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3759,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1078 21),Z1841,Z2698⟩,⟨⟨Z292,(R (R Z3937 u12 12) u76 76),Z292,Z292⟩,(R u57 Z1245 57),Z2046,(R u57 Z2923 57)⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),Z2349,(R Z3232 u64 64)⟩,⟨Z883,Z1591,(R Z2482 u108 108),Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),Z1905,Z2806⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,Z1328,(R u57 Z2080 57),(R u57 Z2953 57)⟩,⟨Z695,Z1518,(R u106 Z2374 106),(R Z3263 u123 123)⟩,⟨Z943,Z1634,Z2594,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u37 Z1960 37),Z2842⟩,⟨⟨Z476,Z4150,Z476,Z476⟩,Z1372,(R u44 Z2177 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z747,Z1545,Z2401,Z3306⟩,⟨Z980,(R u106 Z1749 106),Z2652,Z3579⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,Z1216,Z2011,(R Z2884 u64 64)⟩,⟨Z531,Z1433,(R u37 Z2278 37),Z3178⟩,⟨Z785,Z1563,Z2425,Z3330⟩,⟨Z1017,Z1798,Z2678,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3784,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1103 85),(R Z1866 u108 108),Z2773⟩,⟨⟨Z331,Z3944,Z331,Z331⟩,(R u121 Z1271 121),Z2050,(R u57 Z2927 57)⟩,⟨Z651,Z1496,Z2359,(R Z3236 u64 64)⟩,⟨Z920,Z1597,(R Z2486 u108 108),Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1145 21),(R u37 Z1909 37),Z2814⟩,⟨⟨(R u1 Z411 1),Z4067,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1338 u122 122),(R u121 Z2102 121),(R u57 Z3003 57)⟩,⟨Z708,Z1529,Z2385,Z3294⟩,⟨Z954,Z1639,Z2616,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R u37 Z1974 37),Z2852⟩,⟨(R u106 Z495 106),(R Z1389 u123 123),Z2211,(R u57 Z3111 57)⟩,⟨Z761,Z1550,Z2409,Z3310⟩,⟨(R Z985 u81 81),(R u114 Z1754 114),Z2656,Z3610⟩⟩,⟨⟨⟨Z186,(R (R Z3895 u12 12) u76 76),Z186,Z186⟩,Z1220,Z2022,Z2906⟩,⟨Z551,(R Z1443 u76 76),(R u101 Z2311 101),(R Z3182 u64 64)⟩,⟨Z792,Z1571,Z2429,Z3339⟩,⟨Z1037,Z1808,Z2682,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1108 85),(R Z1870 u108 108),(R u114 Z2791 114)⟩,⟨⟨Z343,Z3960,Z343,Z343⟩,(R Z1309 u28 28),Z2054,(R u121 Z2940 121)⟩,⟨(R Z670 u69 69),Z1507,(R u106 Z2366 106),Z3247⟩,⟨(R u114 Z925 114),Z1603,(R u121 (R u114 Z2516 114) 121),Z3508⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),(R u101 Z1933 101),Z2826⟩,⟨⟨(R u65 Z440 65),Z4076,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1362 u28 28),(R u106 Z2161 106),(R u57 Z3013 57)⟩,⟨Z719,Z1536,Z2390,Z3298⟩,⟨(R Z962 u17 17),Z1646,Z2636,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R u101 Z1987 101),(R Z2858 u117 117)⟩,⟨(R u106 Z505 106),(R Z1393 u123 123),(R (R Z2220 u108 108) u123 123),(R u121 Z3132 121)⟩,⟨Z773,Z1554,Z2414,Z3317⟩,⟨Z990,(R u114 (R u106 Z1758 106) 114),Z2666,Z3617⟩⟩,⟨⟨⟨Z258,(R (R Z3923 u12 12) u76 76),Z258,Z258⟩,Z1224,Z2028,Z2910⟩,⟨Z557,(R u21 Z1449 21),(R u101 Z2322 101),Z3192⟩,⟨Z807,Z1579,Z2434,Z3385⟩,⟨(R u21 Z1044 21),(R Z1813 u97 97),(R u114 Z2686 114),Z3726⟩⟩⟩,⟨⟨⟨⟨Z61,Z3816,Z61,Z61⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R u114 Z2797 114)⟩,⟨⟨Z395,Z4022,Z395,Z395⟩,(R Z1314 u28 28),Z2058,(R u121 Z2944 121)⟩,⟨Z684,Z1513,Z2370,(R Z3258 u123 123)⟩,⟨(R u114 Z929 114),(R (R Z1629 u28 28) u64 64),(R (R u114 Z2589 114) u122 122),Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u101 Z1938 101),Z2838⟩,⟨⟨(R u65 Z447 65),Z4110,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1366 u28 28),(R (R u106 Z2168 106) u122 122),(R (R Z3074 u28 28) u64 64)⟩,⟨Z724,Z1541,Z2395,Z3302⟩,⟨Z970,Z1655,(R Z2644 u123 123),Z3574⟩⟩,⟨⟨⟨Z157,Z3879,Z157,Z157⟩,Z1203,(R u101 Z1997 101),Z2866⟩,⟨Z525,Z1425,(R u44 Z2229 44),(R u121 Z3144 121)⟩,⟨Z777,Z1559,Z2418,Z3322⟩,⟨(R Z1011 u28 28),Z1782,(R u114 Z2674 114),Z3651⟩⟩,⟨⟨⟨Z284,(R (R Z3930 u12 12) u76 76),Z284,Z284⟩,Z1231,Z2042,(R u57 Z2918 57)⟩,⟨Z618,(R u85 Z1475 85),Z2339,(R Z3207 u122 122)⟩,⟨Z817,Z1585,(R Z2459 u64 64),Z3424⟩,⟨(R u85 Z1066 85),Z1818,Z2690,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1079 21),Z1845,Z2753⟩,⟨⟨(R Z296 u69 69),(R (R Z3938 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1251 57),Z2047,(R u57 Z2924 57)⟩,⟨Z645,(R u85 Z1488 85),(R Z2351 u42 42),(R Z3233 u64 64)⟩,⟨Z894,Z1592,(R Z2483 u108 108),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u37 Z1906 37),Z2811⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,Z1331,(R u121 (R u106 Z2093 106) 121),(R u57 Z3000 57)⟩,⟨Z697,Z1519,Z2375,Z3291⟩,⟨Z944,Z1635,Z2610,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1188,(R u37 Z1961 37),Z2849⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4152,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1373,(R u44 Z2179 44),(R (R Z3104 u108 108) u122 122)⟩,⟨Z748,Z1546,Z2402,Z3307⟩,⟨Z981,(R u114 Z1750 114),Z2653,Z3593⟩⟩,⟨⟨⟨Z177,Z3884,Z177,Z177⟩,Z1217,Z2017,(R Z2885 u64 64)⟩,⟨Z532,Z1435,(R u101 Z2304 101),(R Z3179 u64 64)⟩,⟨Z786,Z1565,Z2426,Z3331⟩,⟨Z1023,Z1799,Z2679,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,(R u85 Z1104 85),Z1867,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,(R u121 Z1274 121),Z2051,(R u57 Z2928 57)⟩,⟨Z654,Z1500,(R u106 Z2361 106),Z3237⟩,⟨(R u114 Z922 114),Z1598,(R Z2487 u108 108),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1154,(R u37 Z1913 37),Z2815⟩,⟨⟨Z429,Z4070,Z429,Z429⟩,(R Z1339 u122 122),(R u121 Z2106 121),(R u57 Z3010 57)⟩,⟨Z709,Z1530,Z2386,Z3295⟩,⟨Z956,Z1640,Z2618,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1194,Z1983,(R Z2853 u117 117)⟩,⟨Z502,(R Z1390 u123 123),Z2214,(R u57 Z3112 57)⟩,⟨Z763,Z1551,Z2411,Z3311⟩,⟨(R Z986 u81 81),(R u114 (R u106 Z1755 106) 114),Z2657,Z3614⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3918 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1221,Z2023,Z2907⟩,⟨Z554,(R Z1445 u76 76),(R u101 Z2316 101),(R Z3184 u64 64)⟩,⟨Z793,Z1572,Z2431,Z3341⟩,⟨Z1038,Z1809,Z2683,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R u114 Z2792 114)⟩,⟨⟨(R Z352 u69 69),Z3966,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1310 u28 28),Z2055,(R u121 Z2941 121)⟩,⟨Z671,Z1510,(R u106 Z2367 106),Z3251⟩,⟨Z926,Z1606,(R u114 Z2579 114),Z3509⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3833,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1159 85),(R u101 Z1934 101),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z441 65),Z4077,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1363 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3014 57)⟩,⟨Z720,Z1537,Z2391,Z3299⟩,⟨Z967,Z1649,Z2639,Z3569⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,Z1200,(R u101 Z1988 101),Z2859⟩,⟨(R Z506 u76 76),Z1421,(R (R Z2221 u108 108) u123 123),(R u121 Z3137 121)⟩,⟨Z774,Z1556,Z2415,Z3318⟩,⟨Z995,Z1765,Z2667,Z3618⟩⟩,⟨⟨⟨Z261,(R (R Z3924 u12 12) u76 76),Z261,Z261⟩,Z1225,Z2029,Z2911⟩,⟨Z558,(R u21 Z1461 21),Z2325,Z3198⟩,⟨Z811,Z1580,Z2435,Z3408⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1814 u97 97),(R u114 Z2687 114),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u101 Z1891 101),(R u114 Z2798 114)⟩,⟨⟨Z400,Z4027,Z400,Z400⟩,Z1317,Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z687,Z1515,Z2371,(R Z3259 u123 123)⟩,⟨(R Z930 u81 81),(R Z1630 u64 64),(R (R u114 Z2591 114) u122 122),Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u101 Z1939 101),Z2839⟩,⟨⟨Z455,Z4124,Z455,Z455⟩,Z1367,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z730,Z1542,Z2398,Z3303⟩,⟨Z971,Z1657,(R Z2645 u123 123),Z3575⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,Z1205,(R u101 Z1998 101),Z2872⟩,⟨Z528,Z1427,(R u44 Z2231 44),(R u121 Z3150 121)⟩,⟨Z779,Z1560,Z2420,Z3325⟩,⟨(R Z1013 u28 28),(R Z1788 u33 33),(R u114 Z2675 114),Z3654⟩⟩,⟨⟨⟨Z287,(R (R Z3931 u12 12) u76 76),Z287,Z287⟩,Z1235,Z2043,(R u57 Z2919 57)⟩,⟨Z619,(R u85 Z1478 85),Z2343,(R Z3209 u122 122)⟩,⟨Z818,Z1586,Z2464,Z3441⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 Z1823 44),Z2691,Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
