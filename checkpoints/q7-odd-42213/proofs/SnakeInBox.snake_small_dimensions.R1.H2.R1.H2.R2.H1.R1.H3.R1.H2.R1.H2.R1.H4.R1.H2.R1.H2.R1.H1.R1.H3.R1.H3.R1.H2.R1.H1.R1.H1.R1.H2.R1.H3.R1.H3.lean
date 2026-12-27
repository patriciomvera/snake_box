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
private def s2543417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683672) (lf 57349) (lf 57349)) (lf 8560118009301034107016) (lf 7315628109) (lf 811059)) (node (node (lf 86321394720901) (lf 17046986878) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 1677910037) (lf 1925315) (lf 1677910037) (lf 1677910037)) (lf 68723570810925) (lf 140202833862863) (lf 3408183)) (node (lf 123705863954589) (lf 7121298999747529801888) (lf 15638012073) (lf 3391859))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 7449862223) (lf 2039929)) (node (node (lf 7674638256168252850312) (lf 105565196386356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764670996) (lf 122060556427418) (lf 3449251)) (node (node (lf 981886983952621714) (lf 138551887888456) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 141302345474257) (lf 3293511)) (node (lf 29140078370853) (lf 112713432342661) (lf 13429734148749316948012) (lf 3441021))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 91277957943850287122137102) (lf 62128917192781) (lf 114852565098911132447113276)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 12819292327) (lf 15101305037) (lf 3440925)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 1892455) (lf 3490135)) (node (lf 30239321546759) (lf 127008023060679) (lf 110620845065368920025317422) (lf 98965710602256))) (node (node (node (lf 40133852274697) (lf 14362001443) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 123709085524113) (lf 1720444884026638398)) (node (node (lf 47832446984211) (lf 12885778496) (lf 47832446984211) (lf 47832446984211)) (lf 4228358203) (lf 69825498701855) (lf 3162411)) (node (node (lf 35736342749209) (lf 139654083887216) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751548590) (lf 66528037642313) (lf 3457383)) (node (lf 57727649128485) (lf 1044949476249731208) (lf 141303419347153) (lf 1335320)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 15906513101) (lf 8121131061)) (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 8855301943827497320592) (lf 8120885321) (lf 9482770506747171700928)) (node (node (lf 2214797333) (lf 16644595832) (lf 2214797333) (lf 2214797333)) (lf 106115557187765) (lf 122610245099679) (lf 3522871)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 4630814725) (lf 92369580261406) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 16040730831) (lf 16712016057)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 53332555702301) (lf 3383707)) (node (node (lf 85837127663781805736280084) (lf 14362173526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 1153045214564941984) (lf 3195211)) (node (lf 99517413531813) (lf 1679557) (lf 16175177901) (lf 3383707))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 101553310987325458780586000) (lf 139104127525053)) (node (node (lf 10537312389) (lf 12214689846) (lf 10537312389) (lf 10537312389)) (lf 136901614297269) (lf 123709890863261) (lf 3522847)) (node (node (lf 122606218076311) (lf 138553901154406) (lf 122606218076311) (lf 122606218076311)) (lf 96111964126363120197550110) (lf 13208364209916567371846) (lf 3211615)) (node (lf 56628540137479) (lf 8486430125394151096454) (lf 140203907735759) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 15435874339) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783081) (lf 5839151123) (lf 141304358969569)) (node (node (lf 84023517546408279781031942) (lf 138551351017536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548349) (lf 69825364418639) (lf 3309867)) (node (lf 18143888220177) (lf 1441187619047702576) (lf 13282160193960348811304) (lf 3260777)) (node (lf 10920940892388331913224) (lf 1695949) (lf 9445818464107210014928) (lf 12885426200)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 14832738445) (lf 2040023)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 3959873587) (lf 6510157849) (lf 3187075)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 140202699579551) (lf 3375425)) (node (lf 1335331) (lf 581699) (lf 909419) (lf 3449251))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 13893165199) (lf 8389615675)) (node (node (lf 15944596496403) (lf 15772057652) (lf 15944596496403) (lf 15944596496403)) (lf 103366241058964) (lf 12839492374438441861148) (lf 3178773)) (node (node (lf 121506840682651) (lf 138552827412566) (lf 121506840682651) (lf 121506840682651)) (lf 35738356211759) (lf 15906709701) (lf 3391821)) (node (lf 11342749829) (lf 56630687899719) (lf 1957999) (lf 3506559))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 132506252353743) (lf 139104060407996)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 106115288703145) (lf 16980353181) (lf 3162407)) (node (node (lf 8191210140627843104910) (lf 16643981419) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115691372719) (lf 13208364209366475784230) (lf 3408225)) (node (lf 100617059377319) (lf 114912455614601) (lf 1974385) (lf 15771762704))) (node (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 132503030849681) (lf 1802388) (lf 141304358772929)) (node (node (lf 118208171532423) (lf 14362001475) (lf 118208171532423) (lf 118208171532423)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 53328528777233) (lf 106115691421873) (lf 132506789404873) (lf 3285391)) (node (lf 101716168319113) (lf 1695939) (lf 9445818464106941382832) (lf 14362001432)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 6376005711) (lf 2089143)) (node (node (lf 97317584773257) (lf 136350717116456) (lf 97317584773257) (lf 97317584773257)) (lf 11363464594523139899412) (lf 6376087635) (lf 3318163)) (node (node (lf 120407194837147) (lf 13422649416) (lf 120407194837147) (lf 120407194837147)) (lf 106115557073053) (lf 6510338081) (lf 3522881)) (node (lf 811043) (lf 1630403) (lf 1958123) (lf 3219847))) (node (node (node (lf 13221666949) (lf 123155906297886) (lf 13221666949) (lf 13221666949)) (lf 3154436111) (lf 1712209) (lf 14020088513050675347548)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711958) (lf 123709890977949) (lf 3424537)) (node (node (lf 121506840682645) (lf 15772418144) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956079) (lf 15839592612) (lf 3277139)) (node (lf 6641602578041397330052) (lf 98531217785703672605851654) (lf 69826572574799) (lf 86871082516496))) (node (node (node (lf 22541666164743) (lf 1335363) (lf 22541666164743) (lf 22541666164743)) (lf 62125695672361) (lf 114912724066449) (lf 69826438225983)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 864792845495992488) (lf 69825498701915) (lf 3424553)) (node (node (lf 18144022470681) (lf 17046683755) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117023) (lf 62129454243881) (lf 3342691)) (node (lf 8486285992611741450374) (lf 936859236700815496) (lf 13577312605488510992464) (lf 139647641436176))) (node (node (node (lf 900799099506311300) (lf 16644333688) (lf 900799099506311300) (lf 900799099506311300)) (lf 132503030833297) (lf 6376054855) (lf 141304224686305)) (node (node (lf 963870386419851410) (lf 15435874371) (lf 963870386419851410) (lf 963870386419851410)) (lf 68723839311925) (lf 123710025195679) (lf 3473717)) (node (lf 53330676293657) (lf 106115557171361) (lf 16175145161) (lf 3457393)) (node (lf 8560118009301034123428) (lf 1925339) (lf 958515) (lf 1925144))))) (node (node (node (node (node (lf 155653) (lf 86871887822876) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 679987)) (node (node (lf 95118293082253) (lf 98967321215016) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 6510272585) (lf 141303956119745)) (node (node (lf 18143619768329) (lf 16107044931) (lf 18143619768329) (lf 18143619768329)) (lf 68723570810909) (lf 123710025097375) (lf 3424567)) (node (lf 106113677910161) (lf 9445602264933595545776) (lf 136905372803273) (lf 3473779))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (lf 11879686309) (lf 100949364644900102929432590) (lf 206716307144808)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447589) (lf 1810525) (lf 3457285)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 141302345375905) (lf 3342663)) (node (lf 29139809902597) (lf 1646789) (lf 13429788191944845393964) (lf 3506557))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 62128917192777) (lf 14020088509751603462204)) (node (node (lf 10537312403) (lf 117659958689846) (lf 10537312403) (lf 10537312403)) (lf 855785096552431766) (lf 16980386013) (lf 3490077)) (node (node (lf 34636831121431) (lf 15772467302) (lf 34636831121431) (lf 34636831121431)) (lf 69823216672815) (lf 61029942616103) (lf 3539287)) (node (lf 56628540153895) (lf 118210990497927) (lf 110621361574202983892762670) (lf 100065222246416))) (node (node (node (lf 40134926016521) (lf 14362632278) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 132505178546321) (lf 14093884496544365527102)) (node (node (lf 30238650327047) (lf 15772155968) (lf 30238650327047) (lf 30238650327047)) (lf 12819341499) (lf 69825364451415) (lf 3195179)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 1581121) (lf 66528037642281) (lf 3539303)) (node (lf 10920940892388331929636) (lf 745549) (lf 141303419347121) (lf 11274616856)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 14832738501) (lf 8389566517)) (node (node (lf 43432789811215) (lf 13087604776) (lf 43432789811215) (lf 43432789811215)) (lf 3691421747) (lf 5839069209) (lf 9482770506746634698944)) (node (node (lf 2214797321) (lf 16912449603) (lf 2214797321) (lf 2214797321)) (lf 106115557187741) (lf 140202699612319) (lf 3178813)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 9150666052579047833768) (lf 3375481))) (node (node (node (lf 78582687194285503361908741) (lf 98966650126366) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12684992677) (lf 14027448463) (lf 140754200363192)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 103366442524836) (lf 68725987057693) (lf 3490055)) (node (node (lf 85837127663781805736230924) (lf 15772336214) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356244535) (lf 1153045214564843680) (lf 3244363)) (node (lf 11611218085) (lf 1613957) (lf 16980484301) (lf 3408255))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 123709085573321) (lf 140754468831452)) (node (node (lf 12147990677) (lf 15772074038) (lf 12147990677) (lf 12147990677)) (lf 106115288719529) (lf 139103322218653) (lf 3178789)) (node (node (lf 7010483411371519295630) (lf 139653412798566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 96114251522628260181950494) (lf 13208364209916567371814) (lf 3244383)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 9372026984762366017710) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 15436374118) (lf 110510650499207) (lf 110510650499207)) (lf 97318524493969) (lf 12470404365078690807826) (lf 141304358969537)) (node (node (lf 100615985488019) (lf 139650862661696) (lf 100615985488019) (lf 100615985488019)) (lf 35738222026805) (lf 52232641437727) (lf 3326251)) (node (lf 35736342732825) (lf 1441187619047702560) (lf 16712016103) (lf 3178861)) (node (lf 101716705222821) (lf 1679555) (lf 9445818464107210014896) (lf 548888)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 2039991)) (node (node (lf 113810124955783) (lf 126455112319016) (lf 113810124955783) (lf 113810124955783)) (lf 3691405331) (lf 8120967193) (lf 3227907)) (node (node (lf 50029859676187) (lf 117661166649416) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 9371950412022486253726) (lf 3408193)) (node (lf 303139) (lf 680003) (lf 876643) (lf 3473785))) (node (node (node (lf 13221568645) (lf 13087522846) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 16040845519) (lf 8523833435)) (node (node (lf 29138736029715) (lf 131953475846196) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 12839492374438441746460) (lf 3293463)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (lf 35738356211743) (lf 15906709669) (lf 3457359)) (node (lf 99517413499013) (lf 56629748359175) (lf 69826572574823) (lf 3539327))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 123709085573265) (lf 1153060608667254972)) (node (node (lf 17044108140563) (lf 139650191573046) (lf 17044108140563) (lf 17044108140563)) (lf 136902151184565) (lf 139103053652125) (lf 3211559)) (node (node (lf 8191210140627843072142) (lf 16644923512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691372703) (lf 1908841) (lf 3490145)) (node (lf 96218610196615) (lf 128106595147913) (lf 62129856946281) (lf 131951059927056))) (node (node (node (lf 110512261111941) (lf 16107044899) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 1605780) (lf 141304224751857)) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860061) (lf 105785658228184424664121374) (lf 3375413)) (node (lf 53330676293661) (lf 106115691389105) (lf 136904835915977) (lf 3342703)) (node (lf 128105521160357) (lf 1794255) (lf 9445818463007429755056) (lf 15033171992)))) (node (node (node (node (lf 873787397950718084) (lf 15771861020) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 7449747535) (lf 1892567)) (node (node (lf 6493974569610265067656) (lf 138549740404776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716799950764785700) (lf 14967087323) (lf 3326211)) (node (node (lf 837756402579759250) (lf 15772221512) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 12986944728738600452128) (lf 3547567)) (node (lf 1351843) (lf 1613893) (lf 1941613) (lf 3375485))) (node (node (node (lf 13221798021) (lf 126454441230366) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 62128917192783) (lf 14020088513050675347516)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 1396146124410372118) (lf 16980353243) (lf 3473689)) (node (node (lf 121506572181645) (lf 131956428636256) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956063) (lf 15570862244) (lf 3359063)) (node (lf 1368103) (lf 118211393167559) (lf 69826572574767) (lf 9663963152))) (node (node (node (lf 13745036271621) (lf 1597603) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446957) (lf 132506252353741) (lf 1720444884832075870)) (node (node (lf 47830836387863) (lf 117660629778496) (lf 47830836387863) (lf 47830836387863)) (lf 1116994424628740264) (lf 53332690001999) (lf 3457321)) (node (node (lf 18144022470673) (lf 17047576702) (lf 18144022470673) (lf 18144022470673)) (lf 105015911309471) (lf 66527500755017) (lf 3359079)) (node (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 13577312605488510992432) (lf 10469212184))) (node (node (node (lf 15944059559941) (lf 16912449571) (lf 15944059559941) (lf 15944059559941)) (lf 106114751733905) (lf 6376054807) (lf 141304224686273)) (node (node (lf 963870386419851398) (lf 15436636262) (lf 963870386419851398) (lf 963870386419851398)) (lf 68723839311917) (lf 123710025162959) (lf 3506485)) (node (lf 53330676293649) (lf 141300197728433) (lf 16175145129) (lf 3482023)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 1007715) (lf 16107044888))))) (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 1433773) (lf 14027432133) (lf 13651140117477859147826)) (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 8120967255) (lf 141303419248833)) (node (node (lf 2214797335) (lf 16107724912) (lf 2214797335) (lf 2214797335)) (lf 68723570745373) (lf 140202833862815) (lf 3473719)) (node (lf 123705863954577) (lf 9445602264933595545760) (lf 136905372803241) (lf 3506547))) (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 14027448519) (lf 17249018089)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 68725718605853) (lf 3514795)) (node (node (lf 33537319477275) (lf 123159664394326) (lf 33537319477275) (lf 33537319477275)) (lf 139100905906333) (lf 1153045214564942032) (lf 3375433)) (node (lf 10773096719422698307588) (lf 13490495621) (lf 16980517101) (lf 3539325))) (node (node (node (lf 79187223900077411688054791) (lf 139648580960286) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12819243183) (lf 62127843385361) (lf 141304224653501)) (node (node (lf 12147925139) (lf 123157516910646) (lf 12147925139) (lf 12147925139)) (lf 106115288719541) (lf 15101304989) (lf 3522845)) (node (node (lf 52231030448159) (lf 131956831289446) (lf 52231030448159) (lf 52231030448159)) (lf 69823216672799) (lf 56631493189671) (lf 3178845)) (node (lf 56627600613383) (lf 127007083520135) (lf 140203907735783) (lf 105562780467216))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (lf 91880723694654925561987088) (lf 132506252353681) (lf 1153061708313116862)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (lf 12685107355) (lf 52232909938719) (lf 3244331)) (node (node (lf 35736342749201) (lf 139654620758136) (lf 35736342749201) (lf 35736342749201)) (lf 35738356260897) (lf 62129453998121) (lf 3178857)) (node (lf 10920940888539839889416) (lf 745551) (lf 141303419314353) (lf 12080021528)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 15906480325) (lf 2089209)) (node (node (lf 87420906365063) (lf 109962437656616) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 8120885273) (lf 9482770504547611443392)) (node (node (lf 10330320810210796666888) (lf 16913031292) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472891) (lf 140202699579599) (lf 3211583)) (node (lf 123708011454621) (lf 1597507) (lf 1925227) (lf 3408249))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 14966972615) (lf 8523849851)) (node (node (lf 84672462880915) (lf 126455917625396) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524820) (lf 68725718491165) (lf 3178761)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244511) (lf 1153045214430625952) (lf 3293515)) (node (lf 99517145063557) (lf 1630279) (lf 16980484269) (lf 3441023))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 132505178595529) (lf 140754468831420)) (node (node (lf 12147925125) (lf 131953610063926) (lf 12147925125) (lf 12147925125)) (lf 136902151184567) (lf 16980353229) (lf 3227941)) (node (node (lf 8191075032088930599054) (lf 16107044971) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115691405495) (lf 13208337187768711561254) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 8855513644349823500462) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 1925155) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783057) (lf 14832672917) (lf 141304358904033)) (node (node (lf 118208171532435) (lf 13422362691) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311931) (lf 69825364418591) (lf 3457327)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 15638257865) (lf 3342701)) (node (lf 97318121808009) (lf 1794253) (lf 8892402629997261095088) (lf 1597464)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 1695823) (lf 2089191)) (node (node (lf 927837191354310790) (lf 15771959336) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 8120770585) (lf 3252619)) (node (node (lf 87421711769747) (lf 123158724870216) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138605) (lf 1843297) (lf 3440961)) (node (lf 319523) (lf 811075) (lf 1007723) (lf 3539321))) (node (node (node (lf 10000375941) (lf 109961766567966) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 16040714383) (lf 8523833403)) (node (node (lf 29139004465171) (lf 136351522422836) (lf 29139004465171) (lf 29139004465171)) (lf 1499191) (lf 15101305051) (lf 3375385)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956087) (lf 15906414757) (lf 3293521)) (node (lf 12148121765) (lf 56630687948871) (lf 62129856897103) (lf 9663873040))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 123709085556937) (lf 2089087)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280873) (lf 9298167940976811278492) (lf 3227943)) (node (node (lf 8191210140077751713934) (lf 16912449643) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200686117047) (lf 66528037642343) (lf 3514795)) (node (lf 100616656707719) (lf 128107132035209) (lf 62129856946225) (lf 136349106503696))) (node (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 106114751766673) (lf 14765555860) (lf 141304224751841)) (node (node (lf 819742003734659206) (lf 15033172035) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738221977645) (lf 123710025195735) (lf 3391797)) (node (lf 35736342700049) (lf 106115691323553) (lf 128108608430249) (lf 3375473)) (node (lf 128105521225897) (lf 1925327) (lf 1007733) (lf 15435874328)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 6375989319) (lf 1892535)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363716799950764785684) (lf 14832853147) (lf 3350935)) (node (node (lf 981871590655615122) (lf 131954818023496) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 141302345490653) (lf 3211591)) (node (lf 1368227) (lf 13758963909) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 1105927) (lf 15771877406) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 62127843434513) (lf 14020088513050675216444)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036613654) (lf 14832853149) (lf 3490073)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638576148511) (lf 15839297700) (lf 3424599)) (node (lf 30239724216359) (lf 127007486189767) (lf 69826438291535) (lf 10939924496))) (node (node (node (lf 22541666164741) (lf 13422362659) (lf 22541666164741) (lf 22541666164741)) (lf 35737416572945) (lf 123709085556881) (lf 1720444884832075838)) (node (node (lf 30238247673863) (lf 123158187999296) (lf 30238247673863) (lf 30238247673863)) (lf 1116998273120780456) (lf 69825498701911) (lf 3506473)) (node (node (lf 35736342749213) (lf 136355548954736) (lf 35736342749213) (lf 35736342749213)) (lf 105015642808479) (lf 66527500754985) (lf 3408231)) (node (lf 1384489) (lf 1044945627757707400) (lf 13577312605488242360368) (lf 10603446296))) (node (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 5839052823) (lf 141304224555201)) (node (node (lf 18143619768341) (lf 1925187) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311901) (lf 140202833862871) (lf 3522869)) (node (lf 88521357631633) (lf 106115288670369) (lf 16712016073) (lf 3539313)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 1007667) (lf 16643981336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 14832771277) (lf 8389599349)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 6510272537) (lf 9482770506747171700960)) (node (node (lf 1677910025) (lf 16643981379) (lf 1677910025) (lf 1677910025)) (lf 95507501207548606221221916) (lf 140202699612375) (lf 3506487)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 132506789159081) (lf 3539315))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 14966989007) (lf 17249018041)) (node (node (lf 82814444134824463330082835) (lf 109963242962996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973625493) (lf 68725987057741) (lf 3547567)) (node (node (lf 51129505521685) (lf 126458199326806) (lf 51129505521685) (lf 51129505521685)) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3162443)) (node (lf 10773132750418740527108) (lf 13490495621) (lf 16175177933) (lf 3359103))) (node (node (node (lf 10134560903) (lf 11274616867) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 62128917192721) (lf 141304224522429)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (lf 101717107974313) (lf 139103322218701) (lf 3490079)) (node (node (lf 86441664369572614550798358) (lf 136354877866086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216607263) (lf 61029808136231) (lf 3293533)) (node (lf 56628540203047) (lf 118211393151111) (lf 132507192058063) (lf 9664225296))) (node (node (node (lf 79791760533807327459983364) (lf 15033720928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 141304359002337)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 69825364451359) (lf 3260715)) (node (node (lf 53330676293663) (lf 139654889193596) (lf 53330676293663) (lf 53330676293663)) (lf 35738221944865) (lf 66527500509225) (lf 3211625)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 132506789224625) (lf 12214255640)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 15906611405) (lf 2040039)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 8120967241) (lf 3162371)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 122609976598687) (lf 3277119)) (node (lf 123708011454609) (lf 565315) (lf 893035) (lf 3424633))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 16040714439) (lf 8389615707)) (node (node (lf 1220629) (lf 12080472116) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 12839366271999406604316) (lf 3391763)) (node (node (lf 103914654638235) (lf 136353804124246) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956091) (lf 13060772241828601151522) (lf 3342667)) (node (lf 12148088997) (lf 56630151028807) (lf 9298240007368015970476) (lf 3473791))) (node (node (node (lf 11208417415) (lf 12214255651) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 114912858284177) (lf 140754468700348)) (node (node (lf 810733704834072708) (lf 136351656640566) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297257) (lf 14832738461) (lf 3309861)) (node (node (lf 8191210140627843104918) (lf 16108052592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 13208364209916567142438) (lf 3375457)) (node (lf 88859811120685952352403462) (lf 99135754491495030974873608) (lf 9372022478413690945710) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 1802436) (lf 141304358904001)) (node (node (lf 100615985488007) (lf 13423370312) (lf 100615985488007) (lf 100615985488007)) (lf 33539064504349) (lf 69825364353055) (lf 3178801)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 15638257833) (lf 3211631)) (node (lf 128104984289445) (lf 1925325) (lf 9445818464107209818288) (lf 13422362648)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 5436465223) (lf 2089175)) (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 6376104027) (lf 3293443)) (node (node (lf 102815008792731) (lf 126457259802696) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 6510338129) (lf 3473729)) (node (lf 417827) (lf 1614019) (lf 1941739) (lf 3187075))) (node (node (node (lf 11074183301) (lf 117658348077086) (lf 11074183301) (lf 11074183301)) (lf 4228243495) (lf 8781650092566125265038) (lf 2072701)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 1396149973036711974) (lf 139103322218715) (lf 3408153)) (node (node (lf 103914654638229) (lf 15033262176) (lf 103914654638229) (lf 103914654638229)) (lf 35738356146207) (lf 15839592644) (lf 3227987)) (node (lf 12148056197) (lf 98530627489893313900199942) (lf 62129856897071) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 1597475) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446959) (lf 132505178579145) (lf 69827243532351)) (node (node (lf 17044108140551) (lf 13087801408) (lf 17044108140551) (lf 17044108140551)) (lf 136902151184553) (lf 1826911) (lf 3375401)) (node (node (lf 1318945) (lf 16913358972) (lf 1318945) (lf 1318945)) (lf 106115691307167) (lf 62129454243913) (lf 3195235)) (node (lf 8486322024707362447522) (lf 1044949476249747652) (lf 62129722695729) (lf 138548129792016))) (node (node (node (lf 756683911430455428) (lf 16643981347) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607917) (lf 1761367) (lf 141304224751809)) (node (node (lf 963857191810515078) (lf 15033983072) (lf 963857191810515078) (lf 963857191810515078)) (lf 35738221977629) (lf 140202833862875) (lf 3424565)) (node (lf 53328528744465) (lf 141300197744817) (lf 16712081641) (lf 3441009)) (node (lf 6789194545579406164104) (lf 1794243) (lf 958563) (lf 876568)))) (node (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 7449731143) (lf 1761463)) (node (node (lf 7674638256168252850316) (lf 100067638165556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363716796102272647188) (lf 14967070875) (lf 3416479)) (node (node (lf 981886983818403986) (lf 136352864600136) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 141302345490641) (lf 3227975)) (node (lf 1351717) (lf 13758963909) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 62127843418185) (lf 14020088513050138345532)) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11437260579116744491030) (lf 139103053766813) (lf 3522841)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216705591) (lf 129757942939812) (lf 3473751)) (node (lf 56628003282983) (lf 113812943986823) (lf 69826438291503) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 13423108168) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 132506252353737) (lf 1720444884831944766)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 1116998273120764072) (lf 69825498701903) (lf 3522857)) (node (node (lf 18144022437905) (lf 138554572243056) (lf 18144022437905) (lf 18144022437905)) (lf 140200551833759) (lf 57731273269289) (lf 3424615)) (node (lf 26940786663461) (lf 1044949476249747592) (lf 13577312604388730732592) (lf 286744))) (node (node (node (lf 42333143965709) (lf 17046683683) (lf 42333143965709) (lf 42333143965709)) (lf 132503030800529) (lf 12617996332616565440534) (lf 141303956250849)) (node (node (lf 13745439023113) (lf 1597547) (lf 13745439023113) (lf 13745439023113)) (lf 33538661785629) (lf 123710025162911) (lf 3359031)) (node (lf 106113677910173) (lf 141300197695665) (lf 16712016041) (lf 3359091)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 811091) (lf 16912449560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25a60ae833306d5 0xbdc32884d1103d 0xc7c159496b85d2 0x197a0d9c0c70366) (w 0x25be1a2896d8c5a 0x1cea4b8c6710a59 0x180415d473b8f52 0x1ea437f49738a9a)) (q (w 0x25de3cf879c92eb 0x80c1a181bd056d 0x1a5436586e5034a 0x1c34786930d22) (w 0x25ee2d9865c92f3 0x46a4bec5a50c95 0xae24bfc12d0156 0x1c1c32f89818bfa))) (q (q (w 0x1d0435086a50f5a 0x13e41fd46a18e7a 0xa2c15c473d8a06 0x1e9a4c2c0e51307) (w 0x26263cd89878f52 0x262e27d83bb0901 0x3344c6c3a508e5 0x264605c829c931f)) (q (w 0x264e33b867511b9 0x264c49f868311d1 0xd3c1ab8212932b 0x1e9c3d4878a869f) (w 0x21040c388e6932f 0x1e443604999927a 0x1e7c38946c18dee 0x267616b862a9337)))) (q (q (q (w 0x18124cfc7990e51 0x1bda354c6a90efe 0x15542ee46f78f22 0x26864ba86f28eff) (w 0x23044d1c5890c55 0x14da4d2c885119e 0x1d543a949a78b02 0x26a64cd86f48ea7)) (q (w 0x1f8c3f482d70ff9 0x26b61ce846e9357 0x197a4d7c3c30901 0xb544d149b1866a) (w 0x26d627e89ae9367 0xf7a4dbc7a90e21 0x25d438849b988be 0x26f62c1862a9377))) (q (q (w 0xada4dfc2730425 0x11d211cc23d0472 0x117c296423d873a 0x270e145829e9383) (w 0x17f4146865b0695 0xa842fc8298938b 0xa8630889328533 0x1ea43ba49c78c1a)) (q (w 0x272e2d286529393 0x1b0a34cc6990d65 0x1d3439646a58d4a 0x1ace10183e70dd2) (w 0x193a361c0c50559 0x1a7437549cd862e 0x1e7c3c646eb8406 0xd640a949cf8dea))))) (q (q (q (q (w 0x274e268847093a3 0x6a4eac79f0de9 0xb0a484c8791212 0x26dc3d341d183a2) (w 0x7f24ebc36d136f 0x1e3a4ecc19b033a 0x277638a89db8f22 0x27861b689df8c46)) (q (w 0x1d6a4f1c4f5135d 0x131c29249e58f52 0x1ba6374820293cf 0x17c23d3c9c90f4d) (w 0x14144e849c98d0a 0x26dc4bd49d1830e 0xae434f870093d3 0x18244e1828b0dea))) (q (q (w 0x209c419801a93d7 0x27b64dd836a9067 0xa7437bc6f70f41 0x2e425583030c7a) (w 0x1e443d049ef8c16 0x27ce37b863c93e3 0x12ac31e49f58532 0x27e61d1847293ef)) (q (w 0x27ee127815706dd 0x11c20b8c1710a35 0x128c31e49fd8946 0x28061d5847293ff) (w 0x18f415b89750f35 0x14da501c62d066a 0xea42374a058812 0x282619a82b6940f)))) (q (q (q (w 0xada505c71106d5 0x1e72506c33513da 0x283e1b5899b9336 0x284636c87910e29) (w 0x1d0a509c40d0b5d 0x2856384847f0d4e 0xa6a50bc3a30a75 0x182c18184ab13e6)) (q (w 0x286e0aa87dc9433 0x1dba50ec1670fb9 0xdb23b7c3e7133e 0x1c0a0b3c1670676) (w 0xadc381c7ad0f22 0x18c3da4a1f8cbe 0x1b943c486929443 0x8b42d74a23800e))) (q (q (w 0x802512c5370a76 0x289e2d78229045a 0x1b62190c3210425 0x28a63bb86d98f22) (w 0x18f2188c3110641 0xa6a190c69f0f3a 0x1e7431d4a2b8516 0x46425f84a0945b)) (q (w 0x28be14582b6897f 0x84a518c1b50555 0x14e2189c313064a 0xb9c1b04325835e) (w 0x1a6a173c153029a 0x178c509469b8d3a 0x14e4100853b0452 0x1d0234ec2d5035e)))))) (q (q (q (q (q (w 0x30415647418eaa 0x28ce31686389427 0x287a51ac335145d 0x18b431e4a37866a) (w 0x28ee3cd863c9473 0xdaa51eca0f0c79 0x290614e8a3f9352 0x290e2f882290bd1)) (q (w 0x18ea522c99b0c75 0x1a7c5164a478b3e 0x29262ea863a945b 0xd3a35fc6a70d7d) (w 0x5fc1c583890632 0x25604a80a09497 0x1a526c17f0709 0x53a349c6950d26))) (q (q (w 0x1dac2d0414f822e 0x1a561f387270d22 0x1c2236fc6a70dbd 0x294615b8a4f8d4e) (w 0x80a353c6a70df9 0x1b9410146fd9446 0x288e30082b68dcb 0x84a395c72b07cd)) (q (w 0xc3c1094a538612 0x1dec3bc430f863e 0x295608c84a08ef3 0x36415e450b8a16) (w 0x29662fe865e94af 0x1a3e348868f000d 0x1b6a348c34514ad 0x17c3e646db8ef6)))) (q (q (q (w 0x1ae63c886b894b7 0x230a52ec3330579 0xaea52fc8db059a 0x2bc4fe4a618516) (w 0x298e1d5853a93fb 0x283419a85f91479 0x27b45174a658c5a 0x29a608a813e94cf)) (q (w 0x29ae14e85fd0c79 0x1a7e34f86f50f3a 0xf8213cc279013d 0xe8c23746f58746) (w 0x29b608a80ac8f3b 0x1bec5354a6f8186 0x1b5a3d1c60b0f46 0x1bfe37f8a6b8f52))) (q (q (w 0xa6a538c0ab0299 0xc0431d4a3f947e 0x267c3a44a738b3e 0x9741b7499f87ce) (w 0x294e18a8a5294eb 0xa7253bc1b7055d 0x26ec15e4a799342 0x13fc2934a7b86da)) (q (w 0x14ec206853894fb 0x2a06212852694ff 0xdba541c03107c1 0x1fca542c2fd02d6) (w 0x197a543c9150916 0x79a544c4ed0676 0x18aa545c56500ca 0x2a3e3418a8d8afa))))) (q (q (q (q (w 0xe241c2826d14a5 0x193429982aa9523 0x16cc32d45338c56 0x44408986b29527) (w 0x44e3d385dc8223 0x1e443d64a958cb6 0x2c00480f6952f 0x19402f87ca81ef)) (q (w 0xc5c4ab8a529533 0xc2c18c82129537 0x176c3c887768617 0x138c35943198ebe) (w 0xffc2cf833f0686 0x176c32e865b0832 0x1e443ba87ad0bba 0x153c3ad875f0f52))) (q (q (w 0x1dde2d9862d0386 0x152a3d4c5ff08fd 0x13b44b743198632 0x2a7e301847e953b) (w 0x2a86382873f057e 0x1c1433185fd057d 0x1d843c8877b0f5a 0x17ec2a44aa38ebe)) (q (w 0x3942768aa0954b 0x1c2415f4aa1868a 0x1ecc2a5871b0c02 0x3942768a9d1546) (w 0x115429642bf868a 0x14ca54ec4c70e13 0x15f44914aa3862e 0x2a5e54b875e954f)))) (q (q (q (w 0x2a52554c4d70a55 0x1cf44154a958c5a 0xd3a39ec8a51162 0x2aae1c2838b04ee) (w 0x14aa3b0c77b0ec1 0x13fc2954aad88a2 0x114427d852a955f 0x13d425c85289563)) (q (w 0x1d6e535875a9567 0x11d2535c4390a59 0x90c1c44ab58946 0x2ade18a8a53069e) (w 0xe141c58275069d 0x9b4047824c9573 0xc545298ab7069e 0x9dc109424d9572))) (q (q (w 0xe141c5834d06a2 0x1e3e4f8878e84ef 0x15e42f849f18c7a 0x196c23c854e956f) (w 0x2ade22f8ab688f3 0x245a55dc4c30c9d 0x193255ec5670aba 0x10242964abf8b4a)) (q (w 0x1a6e34d80069583 0x4a4095807d0221 0x9bc529411182b6 0xe241a88a529587) (w 0x16cc15f4ac58716 0x2b1e2bb862a857f 0x282564c08f02a5 0x8341934acb811a))))))) (q (q (q (q (q (q (w 0xc9e4db8660841b 0x2b363d8874108fd 0x2b3e0dd83290585 0x1c62568c5b30bb5) (w 0x9843fd47198e36 0x122c48f4ad38f6a 0x247413087ca95ab 0x3ec00880f895af)) (q (w 0x61c1a7838881f3 0x1d7e3c8875e81f7 0x14a23c8c4c308e1 0xc341094ad989ae) (w 0x1c6c364430d8636 0x1b26316865c8637 0x204a544c62d1511 0x275a56dc92105fa))) (q (q (w 0x289256eca890676 0x247256fc4750982 0x9da570c5670ac6 0x75a13bcac51586) (w 0x16642e741d7833a 0xf2e1cc83ca8b9f 0x172a2e6c5990b99 0xe641e445cb8b32)) (q (w 0x76e0ce81da8793 0x16ba0cec19d03b1 0x66c0dc41d98b2e 0x16be33f89bc8373) (w 0x16822d1c58f0b45 0x6540e545a18b1e 0x73e0ca81ce8397 0x11aa0e6c1950399)))) (q (q (q (w 0xe441db446b8726 0xee61c883b8876f 0x17022e1c5910b85 0x164c29745c18b22) (w 0x6960c981a48a5f 0x270a0d3c193034d 0x39452e45938c12 0x289e2cb8a269387)) (q (w 0x93252ec1831571 0xa2c4e2424d8306 0x1dde2ac8776938b 0x1a4bcc19312f1) (w 0x1a8c01540078d2e 0x11635580448057 0x80a053c6af014d 0x1b8c10146978dc2))) (q (q (w 0x80e37382028d47 0xf9a120c6ed0481 0x1ca41f346ab8e4e 0x1b8639683e68d5f) (w 0x100a1f3c72f07cd 0x1ccc21144038e62 0x1b8e39b846a8847 0x14ba235c73908d5)) (q (w 0x1d5c29746e78eb2 0x1bb63c086048a5f 0x1812393c7870c09 0x1e0c30247298f0a) (w 0x29e3cf80a68c0b 0x1bb2201c79f0805 0x1dec01546ed8f3e 0x9063bd82408057))))) (q (q (q (q (w 0x1af2211c77b0845 0x1d5436346bd8eaa 0x1163aa80448d8f 0x1b42362c71b0d89) (w 0x1e5c34b46d18f2e 0x1aae3cb86aa8d2f 0x1aba351c7990d45 0x1e6429746af8f32)) (q (w 0x1b363c486cc8a5f 0x1c7a36ac7890da9 0x1e24371471b8f12 0x1c7e3b887688dc7) (w 0x1c82101c7710405 0x1d3439a47218e9a 0x1cbe3a687468e5b 0x1b82003c74d000d))) (q (q (w 0x240400d46e18e9a 0xfc61f8801a8e63 0x6a1cbc3970035 0x23fc00d473390ae) (w 0xe361c6801a8e6b 0x6a1ccc3990035 0xfdc00d43eb87d6 0x1cde445801a87ef)) (q (w 0x6a39cc8ef0035 0x243400d474791ae 0x1d56488801a8e9b 0x6a3abc9050035) (w 0x22fc00d475991e6 0x1dc647d801a8ed3 0x6a3bdc7ed0035 0x229400d478191ee)))) (q (q (q (w 0x1e163e4801a8f07 0xfea00dc8110035 0x216c1fd40198032 0x3e00783fa8f0f) (w 0x1e1a00ac01507f5 0x21c439843fb90e2 0x1cce0c887328e63 0xe3239ac86f0e69)) (q (w 0x664373438d90b2 0x14be0cc852e8dcf 0x1ce239bc8490e6d 0x21543a3473990be) (w 0x1d3643e874c8e8f 0x1d5a3aac8810ea9 0x218c3ac475790ea 0x1da642887688eb3))) (q (q (w 0x1dea3b8c86b0ee1 0x219c3c0477b8fc2 0x1e0e42687828f03 0x6a3c2c7bd0f09) (w 0x15fc34e401b900a 0x1e1e4ef836e8d3b 0x20823c4c33b13c1 0x1bf23cbc2f705f2)) (q (w 0xa740d1828f051a 0x15e437a46fd8532 0x6448446f588be 0x1e664a9800f002a) (w 0x1e7e19980e50571 0x523deca4f0571 0x26123e4c4f70a02 0x273c14e47ed868a)))))) (q (q (q (q (q (w 0xdaa408c28b0c46 0xbdc3c3485193ba 0x2146428862290ab 0x161c1ef48578676) (w 0x1394370485b88be 0x16cc45644e589d6 0x98c4f046e19166 0x6b60d682ae9117)) (q (w 0x229617c82fd1011 0x261245fc4510a49 0xaaa46bc28b14f2 0x9b410948ef806e) (w 0x354349426d84ea 0x23de12f836e91e7 0x23ee0ca819303c5 0x1df225fc509097d))) (q (q (w 0x3b405648ff8d7e 0xae2480c115015b 0xaaa482c0d50526 0x141c3cc490d858a) (w 0x244630182b88a0f 0x273e0cf805503d1 0x19824eec1c30a99 0xe324efc34509c2)) (q (w 0xf624f0c0c5019a 0x32c2384ab9877e 0x26b2562c4d11587 0x14243cc4ae3899a) (w 0x643a34ae58a1e 0xaea573c00f002a 0x543aa4ae98382 0x28a575c95b001e)))) (q (q (q (w 0x2b2a576c08100e2 0x166c2ec4acb80d6 0x2bc62d9854895df 0xae2479c0dd11e5) (w 0x3c44d74af381b2 0xc6e18d814695eb 0x1a1a183c70b060d 0x1c2e1c5838106aa)) (q (w 0xbcc57bc6310c79 0x2bb4565890885e7 0x3b407889089597 0x8cc11a865c95db) (w 0x2bee300854c95f3 0x2bf60ca819303c9 0x10601f80410a99 0x2bfe19786350cbd))) (q (q (w 0x79a580c32f06d5 0x2a6a35dc6bb0db6 0x120254dc31710fa 0x135c2404b0381a2) (w 0x2b9e4718ae6960b 0x344582c3ad1609 0x2c2619b836c960f 0xaea31ac6350cb9)) (q (w 0x1d843c94b0b81b2 0x2c3e00c8398961b 0x1caa588c7730b81 0xbb45804b138e36) (w 0x3c00a87589603 0x2b2a58ac92b0032 0x1c3c1a54acb82fa 0xdb450881e68697))))) (q (q (q (q (w 0x284606289f88e1f 0xdb258bc71906d5 0x2a5c3304b19864e 0x2bb457284809637) (w 0xae42fe89b0963b 0x197a58fc975130e 0x70c0f2465f930e 0x2c8e19f82b89643)) (q (w 0x2c9606883ad0901 0x2c9e22684570f31 0xcd4507ca0f1471 0x2cae52787629653) (w 0x28f625582fd1479 0x1caa522ca4506d5 0x2baa26fc4df09b2 0x25b2575c95b0032))) (q (q (w 0x1af40864b2d930e 0x294a598c707165f 0x29741268a910492 0x66c15541838306) (w 0xe2e0c4838a849b 0x1f2a548c4df0cb5 0x217c48d88350306 0xeec1e18b0e9667)) (q (w 0x2cd6138809e961f 0x253c00c80150ead 0x1c444ba82b8966f 0x2cee06283989673) (w 0x2cf622c83a107c1 0x2cf258fc335163d 0xcc1eb4b3d80e2 0x1c441b6403387be)))) (q (q (q (w 0x29ea1efc335163e 0x3142394b1f8386 0x2d060e1870e967f 0xf62477c8ef0559) (w 0x34415e4b43808e 0xccc53d4b458902 0xe8422c83d894f7 0x27a41b643a180e2)) (q (w 0x18b432d49e98c5a 0x9c4047809e968f 0x2d2623682b084e3 0x2c225a5c0d9106d) (w 0x124448f4b0984aa 0xae25a7c493169b 0xeda5a8c0d90666 0x71c15b4b538086))) (q (q (w 0x72415d4b558662 0x1b9400388f316af 0x105c2a44b598dd2 0xb404f4b5b8836) (w 0xbe431d402d8142 0x2d76340862a813f 0x112c2954b5f8b06 0x1eaa5b1c50316c3)) (q (w 0x4ec0434b658dda 0x28411380350822 0x10b41e54035813a 0x169433c864a8823) (w 0x2da6261847496cf 0x17ca4ffc2e913fd 0xc843d54b6b8b4e 0x12ac181896d0c5a)))))))) (q (q (q (q (q (q (q (w 0x16d41d7854896db 0x2dbe2d98660875f 0x29da5b8c4d715e9 0xe8c23a4b73819a) (w 0x2dde12785da96eb 0x2de62d9860f1125 0x29da3d3c7a70bb1 0xc545184a77818e)) (q (w 0x2dee121819c862b 0x130c3294b7d8586 0x2e0622f85f296ff 0x262a18fc31f1461) (w 0x130400a844b1686 0x28c61e184b508da 0x1e2a5a1c45f0a55 0xe942374b8392ea))) (q (q (w 0x2e1e19a890e970b 0x11c25c4c6830a51 0x11c25c5c46f0072 0x2e1c46a4b8d93c2) (w 0x2e1e2948b890cd2 0x11fa5c7c33306d9 0x2ac1c64b918d42 0x2e4e24e8b8b08e2)) (q (w 0x19725cac48711e9 0x1e6c1b48a499492 0x1bb435487130f56 0xe541c9828b05f2) (w 0x2b325cbc3350c5a 0xe440728a8909da 0x122c3f54acd8726 0x2e6e22f85249733)))) (q (q (q (w 0x11bc0558039019d 0x3241d28474973b 0x2e860648470973f 0x1faa5d1c49311e9) (w 0x12745b34ba58926 0x2ea63ce88ec974f 0x18b419a86a91415 0x14940ab866d121e)) (q (w 0xa2c1ca83930a4e 0xc6c3a14a0b85f2 0xbe43548a3a8637 0x28ee1ca83930516) (w 0x149a540c4fb1501 0x11fa5d5c4fb0896 0xc6e1c983910636 0x2eb62e485010cc9))) (q (q (w 0x2ebe00c800f0719 0x27e44764bb188a2 0x1bb43c686229767 0x8b40dc4bb58c5a) (w 0xe541c889dc976f 0x2eee18e864e9773 0x2eca5d8c45b1761 0x263c4764bb3892a)) (q (w 0x2ecc3f54bbd892a 0x2ac5de838c977f 0x19425dec7eb177e 0x2ac5d94bbf89a2) (w 0x2f0632782e5023e 0x2f065e084c31745 0x2f065e0867d1745 0x2ecc05580c90719))))) (q (q (q (q (w 0x243a5e0cbc11787 0x1aa43168bc58c2e 0x2e4181829d0de6 0x2f044858bc3101e) (w 0xa2c304848d11e2 0xe541c98bbd1146 0x2ef645e87eb1726 0x4a42518b9d1765)) (q (w 0x2e414e86fb0d4a 0x181c08782950516 0x203c17e87eb02d6 0x228c4f08bb2973b) (w 0x23545e187eb173a 0x242c45e8bbd0fd6 0x188c2fa865c973b 0x27943b0878b0f5e))) (q (q (w 0x23e42aa85b30a92 0xe4424688f10c36 0x1ef43a14bbd872a 0x2f0624688f08f7b) (w 0x23d25e1c3a30a7d 0x1fac05584930f22 0x130c5c24bc7973a 0x2e743f5849511da)) (q (w 0x1fac5d18bc7071a 0x2e7630888f0970b 0x130c5c54bc7890e 0x1faa5e5c38d1793) (w 0x2f2c47a8bc7978e 0x14aa5e5cb85120e 0x15fc3154bcd88a6 0x4a25e8c2d7179f)))) (q (q (q (w 0xab2094c29d0d82 0xa2c57946c185a6 0x23c43c88b9497a7 0x2f2c3f580ab0c22) (w 0x4a25e5cb85120e 0xa2c30583030172 0x11c420584728253 0x2f56306890e8817)) (q (w 0x241a5ebc60f11f1 0x2f6647a8b85178e 0xdaa5edc55f1771 0x23f45d84bdd9672) (w 0x2f7e31689b09763 0x240c2518bb11415 0x18b43058b971476 0x2f8e341862a97c3))) (q (q (w 0xccc0728a151309 0x141427e883111e2 0x261626b83930722 0x243c3168b6517bd) (w 0xe541c984d7130a 0x15225b2c60b0516 0xe442d9897b152e 0x2f9e5eb8be5872a)) (q (w 0x228c145860b0dd9 0x1ebc5ef88d505a6 0xe541c9875d0ec2 0x2d9446a4be98c5a) (w 0x222416a82d71146 0x18ac26b8be91772 0x2fa65eb867f0aee 0x2fae308848b11e1)))))) (q (q (q (q (q (w 0x2f5a5f6c5af11da 0xbf45328bef8386 0xb54169888911aa 0x128c40781291146) (w 0x14ac29281570262 0x2fb4094c67f021e 0xc6a5f4cbb117d2 0x235218dc34509da)) (q (w 0x1ebc32e8335151e 0x23e42d985490ec2 0xe445f588ed0c1e 0x2a3e485862d072a) (w 0x1bb43ae8bb917ad 0x2224451828b0c16 0xe541c982d705a6 0x298a5dcc90b0c5a))) (q (q (w 0x4541c68bed836e 0xbf40b0880f1062 0xcd438c836906da 0x235419a8be697e3) (w 0x2fa44818a8f1772 0x18b45c98bd90fd6 0x2e144838bcb1216 0x37c23f4a8f917a)) (q (w 0x2f9e2a9862a9773 0x23545b28b8d1145 0x14765f386830a3a 0xb54444825f17e1) (w 0x2d945ef88a30f66 0x2e3628e84d70aa6 0x22245f3c55917ad 0x14745c688d505ae)))) (q (q (q (w 0xe4c1c88bb88a3b 0x2ee61a28bd2971b 0x2e3447884ff1062 0x1ca43938741149e) (w 0xe541c9828b0c16 0x2e725f4c4d70c5a 0xb4c3154bf1971a 0x1ec45ef88d517e7)) (q (w 0x2fa44518bf10e82 0x135c28e89030cfe 0x182c394451d8aa6 0x18b41ca83930516) (w 0x2fc65d881288e53 0x23b44f083a315bd 0x2fc444489030aca 0x14742a988fd05aa))) (q (q (w 0x2e4c5e5890b151e 0x241c45e8bd90fd6 0x27844fc4adf970a 0x240c47c855711da) (w 0x2b7c315867f0c1e 0x241c5ec8a8f0aa6 0x2f9c4814adf970a 0x18ac16b8bf11112)) (q (w 0x228c5f088d50d06 0x2a3c2a9851d15be 0x2e144838b93117a 0x1fac5ec8bcb1216) (w 0x2a3e2b588f88a3b 0x2f5256fc4c508e1 0x14765c289070a3a 0x2e1607883c70901))))) (q (q (q (q (w 0x132c263811d002a 0x15645f24b938022 0x51c36387069797 0x2d4606c8b510666) (w 0x14a25cbc60b172d 0xa943c84bd98302 0x2f86261862b0c9e 0x2f9e15d80df0fd5)) (q (w 0x127c213860d0a25 0x23c25f8c5290a5a 0xc6c4874b999732 0x43c5f881570c1a) (w 0x23c441880e511ea 0x235436088a28637 0x243c3a08acd0e52 0x14ac26b87c908fe))) (q (q (w 0x4c448580150896 0xb9426581350992 0xc6c24e8121023a 0x441c988fd0722) (w 0x3945cc88ed11ea 0x2352090c8f11062 0x1a0c487890b159a 0x20c409086690cea)) (q (w 0x1a72090c8f511e2 0x228c5e5888900da 0x23543168b97066a 0x1a0c487890b1206) (w 0x23f433486750cfe 0x4a426b8b908263 0x117c2d787eb01be 0x26cc4448bcb1206)))) (q (q (q (w 0xcd431683930722 0x128c22f8a0a8253 0x2d945cb8a3b1206 0x18b409488a30c16) (w 0x14ac5f487ea8253 0x2674444431b88be 0x15442a481c30aa6 0x1d8418d89030b66)) (q (w 0xe44145860b0c0a 0xc6e31683950726 0xc6c45182d31519 0x4a609488d5030e) (w 0x282218dc2d31545 0x15442fe8763149e 0xe541c885b31796 0x1492302c3350386))) (q (q (w 0x130c3ce469d8986 0x484094890b0d83 0x23d45cc88ed0262 0x1844478860f11f2) (w 0x4865ea88bd0a3a 0x482094c3a30a6d 0x182c14e4121978e 0x2bc23941318516)) (q (w 0xbdc14e4729853a 0x2a8e24e84709417 0x2d960908ba5120d 0xf725c8c48d0fd5) (w 0x61c2944b99878a 0x4845c88906974b 0x19f42658bba978f 0x127c27f811c9777))))))) (q (q (q (q (q (q (w 0x2e9633e8ba4893f 0x2e9408d82e50c9d 0x46e008849f0cfa 0x46c5c9c49d1725) (w 0x4447e8bbb093e 0x4424f8b928237 0xf1c2d580149727 0x3c417284810ca2)) (q (w 0x4424f811d023e 0x240a1e3c8fd1726 0x243c5d38335177a 0x46c46a83c70c2e) (w 0x2c342a443c78fd6 0x23e42aa85b30c46 0x2b14451861b0c12 0x199c33c890f1206))) (q (q (w 0x23c447a83950722 0x14a4097864e961b 0x23c41e38b0d0996 0x241c5b288f5178e) (w 0x4be45e851d0242 0x1b1c2fe87b11361 0x584199814716a2 0x13f4418890f01b2)) (q (w 0x235409784d709fe 0x147408787eb0236 0x23c45b288f5117a 0x2b04329410f978e) (w 0x4be2fa86228237 0x27e20a3c33512f6 0x5ac1b543c7815e 0x1fac24a8ba88ca7)))) (q (q (q (w 0x1ec6483849d0d8f 0x228c17c89ed17a5 0xccc0b084c51586 0x2bd2560c831023a) (w 0x23b45608b0d89fe 0x12344788011092a 0x2d462628b749583 0x241c4858ac10fd5)) (q (w 0x2d9447a810f0f62 0x1ec645e851d0242 0x1f22560c28b0539 0x19c44b8852908aa) (w 0x127624e879c8f93 0x25c628e8011023a 0x25c40a48af51781 0x147409089070fd6))) (q (q (w 0x25c64f18bc08293 0x1234478849f15e9 0x440a48971023a 0x241c5b288f50fd6) (w 0x2f0208ec51d0242 0x2b0c4514149961a 0x243c00a8be90992 0xf0c4da898b0902)) (q (w 0x23f44b8848d11e2 0x1154293449f8fd6 0x228c00a890f17d2 0x13145618bab0f92) (w 0x1274485818d11fa 0x47424f87eb01f2 0x43c48587b111aa 0x4844838b6511ea))))) (q (q (q (q (w 0x1fac0a4851d117a 0x4844838b6511ea 0x125447640f98a3a 0x241c3f580f9021f) (w 0x5841b540f98242 0x2ec2090c333023b 0x545d74149802a 0x114447e8148893b)) (q (w 0x127224fc4070293 0x1e2c311449d91fa 0x1ec6518846e8a3b 0x2ecc47e89e11782) (w 0x149a3e4c7eb0746 0x1f2408749718a06 0x13ec24e410f8fd6 0xcd41b447c989ea))) (q (q (w 0x140c27c849c936b 0x204405c87ea93c3 0x131440783030c12 0x23c24f1c4c31216) (w 0x2d961dd8a319722 0x2d945c8c3a307ad 0x154c26084b5093a 0x23e430d88f096cb)) (q (w 0x23b42ad84891727 0xe4c5da4b6596ca 0x185c5184ba5872a 0x242c5b28ba5121e) (w 0x28c6304828b0986 0x278a51dc62d1475 0x112c48188ed0ac2 0x101c25a849d093e)))) (q (q (q (w 0x127e45186c71462 0x1b1e0728a150fd9 0x43e45e810f093d 0x2352202c40508dd) (w 0x243c4858903172e 0x19a433a867f0d06 0x2e3406f87bc893f 0x243c19a8b9d0516)) (q (w 0x43c48387eb130a 0x23b23dec4d7117a 0x1fac260848b135a 0xbec52347ed973a) (w 0x43c3f68906930b 0x278e0c682d88fdb 0xa2c50ac3350571 0x2354523c0df1463))) (q (q (w 0xb5416b87eb1146 0x16cc2a881c31112 0x183c48788f111f2 0xe541c8860d0c22) (w 0x43c30789068aa3 0x293c3ae855096cb 0x182c31687270dda 0x154614583950726)) (q (w 0xb5c46a87bd0d39 0xe442a485591112 0x2d9447c862b072a 0x285234ec10f120e) (w 0xb5c3f588d501be 0x22240e18be68f7b 0x1a743b18a4f0f7a 0x18ac14585511216)))))) (q (q (q (q (q (w 0x241c30888f1117a 0x2d9447c85b3021e 0x222430288d48d3b 0x1ef645182d505a6) (w 0x43c483862b0d3a 0x2f5445e8b6511f2 0x241a34ec10f120e 0x2d96487810f0c1a)) (q (w 0x1a74087857f120d 0x61c55788f0974b 0xd143f5883101be 0x70c46a8a2f0576) (w 0xa2c5d288890c0a 0x16cc2a48763149e 0xe4434e855316ca 0x241c3de8395117a))) (q (q (w 0x1ef65b288bd021e 0x20c40c389e10a55 0x18140e188d51542 0x2fac3f546058722) (w 0x2a864d188ed13c3 0x184447886051112 0x16cc2a487610f7a 0x22f41ca839116ca)) (q (w 0x154c3f6810f120e 0x241c34e8a8f0d3a 0x1b1c4184605821e 0x13dc27c869d921e) (w 0x1b1e26b83930722 0x127428185010d39 0x135c1c983910d8e 0x2f5234ec7c911e2)))) (q (q (q (w 0x1d0c52782bd066a 0x23540e180df171a 0xb5416988890fd6 0x1f24478869d1146) (w 0x604407469d89ae 0x2b34532883105fa 0x243c4788be11216 0x70c2bb860d0c22)) (q (w 0xb54169888911aa 0x36459847bd82ae 0x20c405c805f1616 0x63c0c3880f0f8e) (w 0x222416c89e30386 0x22f4451828b02ae 0x182c51d480f8fd6 0x130c306890b121e))) (q (q (w 0x203c16b88d50946 0x22f4451810f120e 0x149429584a30f7a 0x240c30788f90d3a) (w 0x43c48387ed0c0a 0x18144818ac7117a 0x762302c10f120e 0x14e4155822f845e)) (q (w 0x154c44482d5035e 0x18b44818be51796 0x12d4250469d9216 0xcd434e8bd68f7b) (w 0x127c48788d51146 0x19a433a867f0d06 0x241c45e87ed0c0a 0x2f6c5eb4605821e))))) (q (q (q (q (w 0x18c1e7872513ca 0x240c47687c70aca 0x12740a4844b08a6 0x18e21c838f0722) (w 0x22f403180f90f79 0x18e302810f120e 0x1d0c5278bef0579 0x20c4072834508fe)) (q (w 0x127427b84f9121e 0x135c3e4842711e2 0x22f41c9839100c6 0x18e302810f120e) (w 0xe3e16a86c71145 0x154425084b71215 0x112c4d188a3093a 0x22f44f088ed1366))) (q (q (w 0x18c444860501f2 0x43c483860d121e 0x240c3de81488727 0x3e630280f90726) (w 0x127c5c3869d1145 0x19d433f85210a46 0x243c30288bd01f2 0x241c30788f90c1a)) (q (w 0xe3c55040f9821e 0x3e4213851f093a 0x18c444861111e2 0x18140878907117a) (w 0x43c4f0890680c7 0x1814031845511da 0x3e63f58b9500c7 0x2e72087c25f0bb9)))) (q (q (q (w 0x21405140f981f2 0x241c0318ba28293 0x1344237406381f2 0x11342bc8b9081f3) (w 0x5cc1b5438f8776 0x18e03187ea8727 0x14da1e7c0d10575 0xf8224ec53b176e)) (q (w 0x19e44e5449f88be 0x1486261846e8a3f 0x2bc2291c2fd0f0d 0xdaa1c8c3950722) (w 0x1c41ec455185f2 0x22ec06f89aa8c0b 0x1b1e0d782aa8d3b 0xf2a392c269137d))) (q (q (w 0xf5c1f0842f0096 0x100424b83e68f7b 0xcfc1a186b28f8f 0xee01d81b88f93) (w 0x8ae29c85370456 0x72a3f6c67312f9 0x203e2a4854d0476 0x28721d7c557075d)) (q (w 0x17e415c483182f2 0x5400c877a9113 0x29c245ec7f9001e 0x115400a48d58152) (w 0x15844a248f98896 0x3c59b490f8ab6 0xc0c4fb49bf929e 0x13044d649cb8c5a))))))))) (q (q (q (q (q (q (q (q (w 0x39c57481a493c3 0x1ba437280070d9a 0x92c21a85cc93c7 0x10d620b83b88497) (w 0x1cca2e6c57f108d 0x1d6c2a549f7819a 0x28762b588688eb7 0x6640ca83b10a99)) (q (w 0x152a50eca1d1477 0x21cc4348a718b66 0x6640ca85790ada 0x12343ef4a8f8aa6) (w 0x2b3624688609543 0x2bc617e815d10a1 0x188a59bc26111f5 0x2b325b2c6db0f26))) (q (q (w 0x184c43b87df0c3e 0x2e1e2468876959b 0x21725c6c15d06d5 0x28225cac49513f2) (w 0x97c47d4b9d8dfe 0x14725d2c5631747 0x1d842a5451d92ea 0x160c4394ba78e0a)) (q (w 0x28ec2d98ba990ba 0x154c0cc81950a96 0x21fc5ce8ba4975f 0x65433c866710e6) (w 0x643994b9d832e 0x2182399c00f002a 0x51c24688690c36 0x293c3d989750f16)))) (q (q (q (w 0x2e960ca81971412 0x2ec642e81af142d 0x211c5d285530ac2 0x21cc429887f173a) (w 0x19e433e866710ee 0x1f7c566884f0cea 0x12543ce885c973b 0x21ca5d2c7df0986)) (q (w 0x2afc4348bb38ab2 0x18ac16a88470c1e 0x2e9443b8b9d0aa6 0x21a42d28bb2976b) (w 0xb54423860f0a72 0x154c3158bb50546 0xa8e5ce8ba510ee 0x2f825d9c60d10fd))) (q (q (w 0x2e765d28877173a 0x2e745d2857d10ed 0x2ede5048bb2976b 0x21845ddc0df0575) (w 0x79436b89750c22 0x6545da885d00ca 0x2b344278193032e 0xa8c5d288770fbe)) (q (w 0x2e9443b8b9d0b9a 0x219424387de8547 0x21825cec2a30b9b 0x2e765ce8ba58c22) (w 0x21945dac4930fbd 0xa8e5ce88770546 0x21da5cec5810a71 0x2c6c2a54bb5976a))))) (q (q (q (q (w 0x28a651485dc9637 0x23ec032825f1751 0x2ea6381865c91f7 0x3943dd81831049) (w 0x293c36f82bb166e 0x21a442e8a3b0ec6 0x15fc2b5857d108e 0x21b40c88197032a)) (q (w 0x21845f185530d06 0x646566884f0c22 0x1b7c57e80650fbd 0x161451d88470ec6) (w 0x21744348be30aa6 0x64443985af0c1e 0x2eda0c8c61110c2 0x2b344278197032a))) (q (q (w 0x2eca3ddc19110a6 0x15ae2b58869175e 0x16cc412c60f10d1 0x1974315867f10e6) (w 0x183443f862d066a 0x293c3b087b30ad6 0x64442987bb0e0a 0xa8c43d8acd109e)) (q (w 0x27e20c8c61110c2 0x217450b856b854e 0x26e442e47bb8abe 0x2bf451d83ad00aa) (w 0x25ec43987bb0a9a 0x18b419a860f10d2 0x211c151887b0332 0x1b6c169885305aa)))) (q (q (q (w 0x293c3d987050ec2 0x21843ef80df0576 0x2b3442781910c22 0x15365d98197032a) (w 0x15342a988fb15f9 0x37c15d87050db6 0xb4c42388530fbe 0x65c0ca819105aa)) (q (w 0x18444308acd109e 0x1c143b08a1c8323 0x37c3ef454d8aa6 0x1eee0cb81950576) (w 0x18444308acd109e 0x217430888610a9a 0x1374549454d8afa 0x183c43f88690c5a))) (q (q (w 0x1d7c51d48fb8c1a 0x285c43487ad10ba 0x21ec0d7860f11f6 0x219430888610546) (w 0x29c24dcc54d0322 0x21fc4128199032a 0x214c169862b0cd6 0x1eb436f875f1746)) (q (w 0x26e4423854d0f66 0x18b426e865a8333 0x1eee4ba87ba904b 0x644432819911f5) (w 0xa8c43d861110c2 0x155c5d888468333 0x153430788690ab2 0x137451b41998332)))))) (q (q (q (q (q (w 0x654306887f0c5a 0x2184566884f032e 0x21ec0c888650c22 0xb4c5ae41918546) (w 0x21cc2a6819110a6 0x2a8443b41918332 0xa8e0c88b868333 0x153616883090d8d)) (q (w 0x1ec2423c0c513ed 0x1254432885d0746 0x2184423886d0926 0x2e540c888770546) (w 0x6463ef819110ee 0x2bc4fc848b10b9 0x64c0cb87df053e 0x27540c8884b0c16))) (q (q (w 0x1ec60d882008547 0x211e246861310ed 0x6544238bbb109d 0x6561518701032e) (w 0x1f7a151c5630c45 0xe8c3de4195832a 0xa643dd86f2908f 0x11c442782e9015e)) (q (w 0x19d426186130c9e 0x21ec0c8884b0326 0x2da20cac5cd032a 0x109c29645cd8746) (w 0x6560ca81988f77 0x6665c089fb0a59 0x1cca427c1951749 0x10a42e7473390da)))) (q (q (q (w 0x46a2e7c5eb0be6 0x213c5da411b898e 0x21a6251879c90a7 0x1cce26084b50e65) (w 0x2a3a436c5550c45 0x1bcc1eb887f13ca 0xa7c22583bb0c2e 0xe8c3ce80af0e66)) (q (w 0x1f7c24a885d13f2 0x21dc3048193032e 0x21940c8884b109e 0x6460ca886110a6) (w 0x1b9a0c9ca971525 0xe542974195872a 0xe562038404832f 0x25f2202c58f0f8d))) (q (q (w 0x594584452f8976 0x1cce30589ca8dcf 0x28f213bc2c504ed 0x15540a347c782e6) (w 0x1f7e3048854828f 0x2db2408c6091021 0x1d43ea484b8c16 0x1b4484484f9132)) (q (w 0x134432748539132 0x2a6451087ee90ab 0x1aa60ca86a890bb 0x21860e2805903c9) (w 0x152a432c4610a59 0x8d411988739446 0x13140c6852c90ef 0x13ca43dc68508be))))) (q (q (q (q (w 0x2cea279c6af0e92 0xa4c15d46af819a 0x8540d340e181c2 0x246c13687ca834f) (w 0x14a2149c443088e 0x2ce41b444438f76 0x12023a4c3350516 0x1202027c04f00a6)) (q (w 0x188a3ddc0470096 0x44c330487f932e 0x18161d286048227 0x23ee31984e30cb5) (w 0x1aca4cbc1850299 0x26e60c884e309d2 0x272e22e8453001d 0x1dda088c1910221))) (q (q (w 0x64437e47778322 0x1a3e0c8868e8dfb 0x1a4a34dc1910d35 0x64400346938322) (w 0x1ba60c886e8800f 0x1b92375c1910dd5 0x64434b46e58322 0x1a8e0c886a28d2f)) (q (w 0x1aca101c1910405 0x64447946b38322 0x27de0c88b5891e7 0x278a3e4c1910f91) (w 0xcec08e41918322 0x278e3088898823b 0x27ee243888f0926 0x244a50eca171225)))) (q (q (q (w 0x18444984a218746 0x28de30988c29447 0x1eca51dc6130fcd 0x88c2f64a3d962e) (w 0x1a3c3564223845a 0x69400386ce951f 0x1b9436a81ca8d9f 0x1834307894a8397)) (q (w 0x3c00a87809533 0x152a550c9390032 0x293c4f282bb0c02 0xd0c5d48a2e959b) (w 0x12ba57ec1c70b7e 0x1202584c6ab0e8a 0x1b3a58bc61b0792 0x1b3e14d829d004a))) (q (q (w 0x16e432d84190bb1 0x1e4c3bc878b130e 0x170611a85c0966f 0xccc15c89bb12d1) (w 0x2ce601783d892d3 0x1eb259dc3a508ea 0x70c32e81e30db2 0x2d6631685b30ab2)) (q (w 0x2db614580df0571 0x255c5c3c5970c99 0x165c2b68128972b 0x246c24a87f89747) (w 0x2ebe246892a974b 0x2ec630789530c36 0xfbc1fa83f9117a 0x2ed637f81e69767))))))) (q (q (q (q (q (q (w 0x246a5dbc6131195 0x70c5174bbb8912 0x295e0e18a56977b 0xaaa5e0c62d12f5) (w 0x295c458889503de 0xdc41b9832917a6 0xd544658bb31286 0xfe445e8359107a)) (q (w 0x154c28e83ef07ea 0x124c550451d8c0e 0x253c26b85e70a56 0xdd41948bc112da) (w 0xfd41fc88bd06ee 0x256c5d9894307de 0x154c303887f0a3a 0x14761b88377172a))) (q (q (w 0x246c5cac5970251 0x22f428e8495178f 0x14761f783f507f2 0x18b42d98ba916d9) (w 0x1844458895b1256 0x14e446581af0c1a 0x9f42bf8613129e 0xfe445e83290b2e)) (q (w 0x2ecc4a183ef07ea 0xddc1b88b8712ae 0x14e21b8c51d12a6 0x2a2c0cf891b0afa) (w 0x2c525e5c59703c6 0xaf406f8bd58c22 0x70c5e586d712ea 0xca41fc83f507de)))) (q (q (q (w 0x253a5ebcbb70ab2 0xdc444a8bd7158e 0x250c45e851d12a6 0x93c1b983771766) (w 0xdc61fc83f507de 0x14dc29c8bf30075 0x165c10486810aee 0x254c5ca8ba486ef)) (q (w 0x123c550451d86ee 0x2f5e1fc83f507de 0x255c45883170c99 0x2f6e2cb86070c12) (w 0x27c631689f10c45 0x254c28e85791749 0x124c3fc437786ee 0xe8c2c5451d9542))) (q (q (w 0x2f962a0862117c3 0x2f944a98bcb0ff1 0x78c0cf85390a7a 0x22544a785590b2e) (w 0x246c03287f897cb 0x2fa61d1889517cf 0xfbc45e861f175d 0x70c46583f907ea)) (q (w 0x123445e4baf912a 0x15f45d7895297d7 0x165c5f4853717ce 0x3cc58a4baf912a) (w 0x2a5427084dd107a 0x2a844ad82930b66 0x19dc341866b12ae 0x844438824f0b16))))) (q (q (q (q (w 0x15041fc83f507de 0xe8c44a894f0ab2 0x7a40cf85390a7a 0x70c46582c3175e) (w 0x165c1278be50376 0xddc4a7855906e2 0x1472149c37f112a 0x188c30389570cfa)) (q (w 0xdc61fc83f507de 0x256c2d9882517a9 0x1a0c33589571542 0x1e4c1b889530cee) (w 0xa4c36b86db130e 0x15641fc83f507de 0xa4e44a8377129e 0x177432d84391551))) (q (q (w 0x14e45f0853c86e3 0x2d940f1437f8b2e 0x156430c88cb0386 0x1a4c548451d92a6) (w 0x71405a85fd0882 0x78c14c829b0bba 0x1b7c35389870ef2 0x188c3ca878b0f26)) (q (w 0x6e4261801d1542 0x192c174881b1162 0x8245c3831d062e 0x16341fc83f507de) (w 0x22542ac88fd0b2e 0x762d9819f17b6 0x1de432d85170bb9 0x15643c58793130e)))) (q (q (q (w 0xdc228bc62d0b66 0x1e2c3c989870ef2 0x253c5ed818f0c46 0xdc64ab862d12a6) (w 0xdc455085170c45 0x256c2d9801d12ae 0x2f6c1bf819f0a3a 0xfd41f7824f12a6)) (q (w 0x824143854107f2 0xddc4a78559041e 0x2e5200ec293112a 0x167c35942878afa) (w 0xaec37f8bca86e3 0x22c406f81c30516 0xb3416988bd1196 0x15641fc83f507de))) (q (q (w 0xec43bb8bb68a2f 0x24ac28b8a8d1236 0x23f42c6824f0c22 0x253c00e8293112a) (w 0x130c325437786ee 0xa1c48d45178b2e 0xfd41f78aa10906 0x255c5ea851707f2)) (q (w 0xfe41fa83ef06ee 0x256a143c01d0526 0x7414382938c1a 0xa1e0e181e6803b) (w 0x70c1bbc61f1195 0x255c54d8b868a2f 0x7ac29c451d841e 0x7ae00e859703ea)))))) (q (q (q (q (q (w 0x2e5237fc5811775 0x2a4648d88258b02 0x2a6e55084931179 0x72554c4c31271) (w 0x2f3c4a98ba5104a 0x2a420f5c01d03d6 0x121c5ea4825892a 0x20944a986831542)) (q (w 0xfbc00e81eb117a 0x250a00ec3f907ea 0x14b200ec01d1762 0x17c0f341eb831e) (w 0x130c51989569523 0x2efc40d4b658946 0x7445e4baf92ae 0x761fc83f507de))) (q (q (w 0x82429c803b0a6d 0x11a4376403b8b2e 0x14402682e687df 0x5540be811e85cf) (w 0x44028804d05ce 0x83c108836107f2 0xe40558398823f 0x5e406f83de8423)) (q (w 0x5843c442e789ba 0xc962cb832486c3 0x293c4c38a59056d 0x1f421efc7950f16) (w 0x1aca1fcc94f04fe 0xffc10f8b5b16aa 0x18d42fe85fb0c66 0x16cc4bd8ad10bba)))) (q (q (q (w 0x93c47e858d0aaa 0x27944ba8bb31286 0x744718335130e 0x1f440ba87f88b1b) (w 0xdb42c6894f04fe 0x238c1278335136a 0x1de43ca8719003a 0xbe45d747898f26)) (q (w 0x2d562cb82e905ee 0x93c4da861712b5 0x2f1a5adc01d11c6 0x2f1a5d7c92b0912) (w 0x2d6c1bb4bbf8ab6 0x2efc31187950e32 0x18245d9894316aa 0x7447183251162))) (q (q (w 0x18344a94b5b975e 0xb0a5dfcb5b175f 0x26a41b44bcb81e6 0x37c5aa87489353) (w 0x1fe400e88e3049e 0x184c46586111256 0x2efc4ad83251162 0x1fe25aacb5b12a6)) (q (w 0x184449c892b05ce 0xa14127862b0cfe 0x74471820f0412 0x121c232893885cf) (w 0x1844313892b0bd2 0xb9c3fc85970b32 0x83c10482850506 0xb9e5aa8bb7003a))))) (q (q (q (q (w 0x293c0e18afb1411 0x2d6e3c589e50f2a 0x2e541738ba512a5 0x119433685e885cf) (w 0x256c5eb85970b32 0x2d54141828505ce 0x2d5600e820f0412 0x2f1a547ca8f00cd)) (q (w 0xb9c4ad8baf16aa 0x185c49586ff05cf 0x2bee57d82b696ab 0xa145d2c5791775) (w 0x74107820916aa 0x2d5630b892b05ce 0x15fc5d7c5770509 0x83c1048b5512a6))) (q (q (w 0x2eba5aac2e7003a 0xb9c00e820f0412 0x20f45e588ca975f 0x2ede194833b066a) (w 0x2ebe173857f175d 0x253a5ddc1790ff1 0x123c2d9891b0b0e 0x2ecc4a1824f1632)) (q (w 0x2d544ad833505ce 0x744718baf12a6 0x135c27f89391776 0x1e2a5ddc01d11c6) (w 0x256c5d789530f12 0x47c144478996aa 0x22c4157857b0d5e 0x1e2431186090902)))) (q (q (q (w 0x21c410481ef1776 0x2d541738553041e 0x745d78953056a 0x47c2bc83c883df) (w 0x2d545d982e707ea 0x8241428283056a 0x7bc240820f003a 0x17e42fa8a1e823f)) (q (w 0x47c26b83df0c46 0x154c0f788950386 0xcd45d9894305ce 0x2ebc4a98b5512b6) (w 0xdb208fc01d11c6 0x1b6c38882870216 0x70c15e870512ea 0x24e45e4895683df))) (q (q (w 0xa0e31184930c0e 0xdb42c6817507f1 0x1e4c38c8779136a 0x225414187950f16) (w 0x3c43fc873103de 0x93c08f80d101da 0x2ecc4a182e70aa6 0x254c5aa895b066a)) (q (w 0x47e00e88e3175e 0x225426b81c307bd 0x17942f3827f0a56 0x59449c894f0fa2) (w 0xdb40b3858d02ae 0x1e4c38c8779136a 0xb9c12787950f16 0x256c19a8bb31286)))))))) (q (q (q (q (q (q (q (w 0x238c5d7895316aa 0x15ec44a4167803a 0x28240a381c3129e 0xdb43888975130e) (w 0x22c4562881b02ba 0x17e4303860912ae 0x154c12781670c46 0xcd45d9894305ce)) (q (w 0x2ebc4a98b5512b6 0xb720b3c01d11c6 0x59c41e811f03ea 0x745d782e7056a) (w 0x59e03281e8823f 0xa1208fc11f06ed 0xb9c10782090dfe 0x47c4958baf12a6))) (q (q (w 0x254c1738ba5003a 0x7608f892b175e 0x1dca08fc61f03ad 0x16dc35941d78dd6) (w 0x7d62cb853883df 0x147401dc2d70075 0xa16308892a8507 0x250c2d9866109ba)) (q (w 0x742f5894f0c1e 0x261c55485970b32 0x2e1c174836b0e22 0x238c19a85970c96) (w 0x256c30988cb0506 0x206a144c9570c1a 0x5e40b589390996 0xa0c47182890ff2)))) (q (q (q (w 0xa0e2cb89570c96 0x2db201dc2d30075 0xcd4149428993da 0xb9e14482848527) (w 0x1fe4465829302f2 0x238c16a88b105f2 0xdde30982830076 0x232c3fc829305cd)) (q (w 0x238c16a88b105f2 0xb9e30982830076 0xa741efc0af15bd 0xbe430588cb0516) (w 0xddc49c82d51162 0x238c173816b1036 0x1fe430982830076 0x25d45b6828485cf))) (q (q (w 0x1fe445882e70de6 0xec471829305aa 0x7d2173c6131196 0x18344ad8b59033e) (w 0x2254307825f1286 0xec471829305ce 0x742f5894f0506 0x184c46585970b32)) (q (w 0x7d6316863a8077 0x24e201dc03b0c55 0x1fe401d8683090e 0x124448d4283850a) (w 0xec33a8939172a 0x29436742938ff2 0xa2c5de829d0572 0xbe451a89850392))))) (q (q (q (q (w 0x1a9c527862d0c16 0x2f043d589770f66 0xc9444a42e7866a 0xaf417381c31162) (w 0x253c4bd87b3149e 0x37c24389390cfe 0x250c465892b066a 0x18b430786130c22)) (q (w 0xec47e860d12b6 0xa4c4ab828311c6 0x122c142403b8ff2 0x1fe401d857d1236) (w 0xa0e19a8b408077 0xf22142c7031781 0x124c4a9404d809a 0x67c29e42938076))) (q (q (w 0xdde47986e4864b 0x11cc1fac0370371 0x8262cb82090a7a 0x254a1fcc28d0535) (w 0x14763fc803b092a 0x1daa2c6c4c514f9 0x15e42f645e58d2e 0x1bfe0758a6e8bcf)) (q (w 0xa4c49c845f0bcd 0x165c2cc851d1236 0xa4e3fc894f003a 0x149a28ec32f0c69) (w 0xa9c5db459788c2 0xdfc08f82091782 0x2e8c1d189f91286 0x261c01d85d1041e)))) (q (q (q (w 0x225430382a30f16 0x78a08fc03b12a6 0x250c1bf819f0a2e 0x1b7c2b185d11746) (w 0x225430382a30f2a 0x1b044ab803b12a6 0x125448d848d1256 0x254c3fc82931272)) (q (w 0xaa41c0420f8076 0xca41bf8209054e 0x19745d183a313f2 0xec2e8801d0baa) (w 0x9843e8818f0c5a 0x2a4c4a1401d912a 0x2d9429384d71762 0x1f440c78461003a))) (q (q (w 0x47c471820f04c2 0x1e343c58977130e 0x255c30382a30c5a 0x123448d892b0d82) (w 0x1fe444a8939092a 0x7601d89530526 0x1a4a08fc23703cd 0x72104c6e50382)) (q (w 0xec4a987f90926 0x83e12f8368803b 0x254c24686171255 0x744ad87f90076) (w 0x18bc24b8638803b 0x18c4178863a8527 0x145e10b86b286ff 0x25b22ccc62d1525)))))) (q (q (q (q (q (w 0x16622f3c60710fe 0x96c1b4473190fe 0x15423b9c2fb0ed7 0x1a8c369455182f2) (w 0x18e41fe85d88f13 0x1de43c689770b3a 0x20943fc43fd8f26 0x7601d8953003a)) (q (w 0x16ec01dc7890399 0xce419786e88f13 0x1fe6552897a8fa3 0x152a3c4c7890cc1) (w 0x16cc549881b8bf6 0x8dc11f854a904b 0x28bc0ef829a907b 0x1c6452786a706d2))) (q (q (w 0x108420c85dc83bf 0x21c60ba888a8833 0x22560bf818d1071 0x79a458c25f03cd) (w 0xf5a0d3c1e5034e 0x7a2465c57108be 0x176200fc01f004a 0xa620f4c417083e)) (q (w 0xf5a20bc1a105ea 0x25e2471c45f0af2 0x22ea47ec28b0342 0x1b9248dc80b063a) (w 0xfe2495c25904a6 0xcdc37243f985e2 0xbfc14c4939865a 0x8a41c049438342)))) (q (q (q (w 0x70c32b86a8929f 0x153a354c2bb0572 0x10bc2f449538386 0x256e2d681b892af) (w 0xd3a109c01d0425 0x74525434f803a 0xc4e00e831292f3 0x2892187c01d061d)) (q (w 0x7452949ed803a 0xc2e00e830a9413 0x9da512c01d1555 0x7452e4277803a) (w 0x3ee00e80fa9497 0xc42186c01d0619 0x740074311803a 0x9b600e826c801f))) (q (q (w 0x6200ac01d0029 0x740c14019803a 0x294e00e8b0e8307 0x23e2392c01d0e49) (w 0x744e548f9803a 0x272e16287e6803b 0x1f7252ec56d13d9 0xe02537c7f3030e)) (q (w 0x3c3c14381849e 0x2aa607782c2954b 0x13ca183c697060d 0xcf63e486b3067a) (w 0x13ce00780190ed1 0x2baa555c0190e99 0x1dc2562c4550896 0x2c3e0078019002a))))) (q (q (q (q (w 0x225440b81871005 0x6400a8aa4912b 0x3c00c8736954b 0x2d6617c864296ab) (w 0x2aaa5b2c5fd0535 0x1ba2555c00f002a 0x201a5c3c2eb05ea 0x2d9431e4b9585fa)) (q (w 0x1ede0ba87b696cb 0x20ba5c0c5871701 0x84a5d1c181031a 0x6a1adc35d06b6) (w 0x2e960078019002a 0x2ebe22f85870be1 0x13ca5aac01516a9 0xd3410944f3802a))) (q (q (w 0x73611b81cc9763 0x9f42c387bd175d 0x2ede0ea8aa89767 0x15342c087250401) (w 0x9cc1a7454d835e 0x1c961a88bb084e7 0x7425d8c5bb0cb9 0x17041b441d186ba)) (q (w 0x53c10945c18cba 0x13e445e414f86b6 0x2efe134830a9777 0x2f1e07780eb1211) (w 0x16cc5e08a970a9d 0x114c22e87989797 0x2f5e232852c97ab 0x1b1a5edc5030f31)))) (q (q (q (w 0x7f410082430622 0x161433f862a83fb 0x1b1e38c877c8623 0x7f60d789d903f9) (w 0xae23bec1750f95 0x17f432e49d98e02 0xdc62ce837097c3 0x2f9625c84c90031)) (q (w 0x176a11dc23b0cb9 0x2f6220dc5df0836 0x14043cc4be78996 0x10941e54be989ee) (w 0x16825f7c3dd07c2 0x1a4c49c45a18bca 0x2fc622d852c8bcb 0x6925ecc50517b1))) (q (q (w 0x2fce14e829f05ea 0x2dba5fac2551631 0xd9c2ef4bf78676 0x25e4139838486cf) (w 0x68c47e427382fe 0x23f64a186fc870b 0xc5c16986770a65 0x2fee0c3882897f3)) (q (w 0x22ac45985af114d 0x171e2e385f097fb 0x256e29b895b0a75 0x2ffe1d381b70a75) (w 0x300644985631289 0x300e4f289871049 0x446095807f0221 0x17e42fb8ba70575))))))) (q (q (q (q (q (q (w 0x301602a83d8974f 0x6400780150e71 0x171e22685c6980f 0xdac52cc9b714b1) (w 0x2afa604c335141a 0x15dc33985a50456 0x302e0b588168457 0x108a4d8c9871361)) (q (w 0x1c5c3408b8116 0x16ac269864a8847 0x303e30787f4981b 0x2ef4608c70316dd) (w 0xc4e189864e9827 0xc4a5c3c257170d 0x16d40f74c158996 0x1164042841283df))) (q (q (w 0x104e2d5839f09a6 0x2902269c1a10535 0x26a414e45ab94b2 0x28ca4d4c28b066a) (w 0x6042c64a338c0e 0x296633f8b428b1b 0xa8a560c6091581 0x155456842a38c0e)) (q (w 0xa1e2ae82869687 0x29ca547c7eb151d 0xb442a64a738c16 0x27e305809e8a9b) (w 0xdc25acc60b16b1 0x16440f743718b1e 0x21de0e3887683df 0xc8c60bc0cb0559)))) (q (q (q (w 0x11bc298862a9833 0x306e33a84c30c96 0x294256cc15715b1 0x2dbc58d87b30c02) (w 0x157c4a24a518b66 0x114c5aa4b1b8aca 0x307e16787e6983b 0x2eea610c60d1001)) (q (w 0x6045f38443153a 0x13e45ed4bbb8996 0x87e10f85da97b7 0x53e1ad8ac9029d) (w 0x170a564c55903c5 0x68c14f41d783ae 0x16ae2d5836a8b87 0x2f9e0b981790fb5))) (q (q (w 0x308e1d885b312a5 0x2bea612c3ad1809 0x1d0c39f8a4f0ec2 0x1f8c2ae87f48e7f) (w 0x15542ae88968e87 0x22442b1893a95f7 0x12dc27c8528984f 0x30ae22589709853)) (q (w 0x22b2419c0191065 0x28c2616c8b30aaa 0x155448b4c2f81a2 0xdc5b44c31923a) (w 0x15b41d18a1712b6 0x2da6229852692b7 0x30ce25d84cd16a9 0x1ff24e9c0c313a5))))) (q (q (q (q (w 0x2e1c1b64c35890e 0x2440a94b8786d6 0x15b450b4c378a06 0x1fba61dc19f1873) (w 0x80c1a54c3d8912 0x12ec26687988407 0x91612282128697 0x176261fc6131279)) (q (w 0x183c4674c41887e 0x121c49e4c438c3a 0xbbc17f86e8988b 0x310e2468c42988f) (w 0x310e621861d0fcd 0xa72624c33b0b55 0x12143f94c4b851a 0x313e30987fc989b))) (q (q (w 0x1f041d1846107c1 0x314e061878298a3 0xdba534c0c314d1 0x315617a8299042a) (w 0xa2619981610511 0x235c62bc2e90c9d 0x24f4360891e91af 0x1234243848b0c1e)) (q (w 0x316e24588a698b3 0x55c0b788650f69 0x2eec3ed82f70b56 0x1e7c51887dd08f6) (w 0x12243f786090516 0xcd424287f30986 0x275462b8ac08b57 0x1fcc26185ab0e02)))) (q (q (q (w 0x96c4d445ab890a 0x2bfc3c4425b85ea 0x26a661d85928f13 0x1e2257fc7b30d4e) (w 0x28c451a80e708f6 0x27544d44789866a 0x96c57f87890e02 0x7742d586790ff6)) (q (w 0x12243f787f70a82 0x12143f986151002 0x1fbc3f9895b0c12 0x1ff43f48489090a) (w 0x96e62c87e51886 0x2d8c6148a9d1179 0x19f428a87dd14de 0x16ac1a288d68b57))) (q (q (w 0x185440084890fde 0x1824621867d0986 0x96c62c87e50ffa 0x96e62c87fd189a) (w 0x96a2d5c4830fdd 0x123456a425b8c1e 0x5400c83968f13 0xeae1d583a907f6)) (q (w 0x2b3a46bc31d10a9 0x123445a495b81a2 0x13445ba87889353 0x2e4057848d103e) (w 0x6424d4c25b1352 0x183c4d441918342 0x18c14581909353 0x1ac405f4191856a)))))) (q (q (q (q (q (w 0x1fca54ec7eb0d1e 0x122424287ef0b9a 0x26a412d80af0ffa 0xd0c0de8a2e84b7) (w 0x96e307825a8b9b 0x2b3e12f82630f7d 0xeaa57fc08d0139 0x39c5744bbb8886)) (q (w 0x30a61cb852095d3 0x1a588c6eb1621 0x30ee62380b5017a 0x692621c4bb08dd) (w 0x1d40ff40238046 0x2d265a4853c83ff 0x1863ea8061123d 0x311e07280df0fb9))) (q (q (w 0x30f262bc0b91581 0x130c4be4c3d891a 0x317624687f298b3 0x317e261879d1879) (w 0x1492487c90f1861 0x2a40674c318896 0x318e22a852498c3 0x148253cca7916d9)) (q (w 0x55c5354b6d8756 0x24742ac891694d7 0x140c2954b1b9636 0x9441b64c6588a2) (w 0x171e2b885c684a3 0x2a82128c33904a1 0x121462e4c67873a 0x31ae0e18c0298d3)))) (q (q (q (w 0x7f247dc5b311f5 0x1cc3ab41fd8b02 0x160450b4c6d80da 0x31c612d87f498df) (w 0x31ce3fa85550ff5 0x31d6456855b114d 0x310a5fdcbfb110d 0x12343f14c778746)) (q (w 0x31ee300883c98f3 0x31f61f0804b07ad 0x2e3262fcc5f18d1 0x3343bd4b8d85ee) (w 0x113422b800e98ff 0x165e0c585969903 0x3162641c3911205 0x29454e4c858cf2))) (q (q (w 0x99c34b86ee814b 0x1bbe24387ee84cf 0xcd44424c878906 0xbe45224c89913a) (w 0x1e3e3c786229917 0x3236464861f1251 0x2386457809f11c1 0x2e22019c5790065)) (q (w 0xeac2374b89831a 0x58419d8c8a991f 0x323e2608c8e9917 0x27a104c1bd0411) (w 0x129454e4c918b36 0x1cae3f586930e56 0x149a54ec4b508e1 0x2da2649c4f9096a))))) (q (q (q (q (w 0x67c29c4b698a06 0x248264ac6db03c6 0xaea64bc93f0dea 0x2cc05d820911e6) (w 0x14bc23342098516 0x12dc3ce83ed07e6 0x12dc2928529030a 0x326617b88568a5f)) (q (w 0x1e4425082e512fd 0x12dc294864f096e 0x5843dc42e58a5e 0x57c3e2452f82ea) (w 0xb92297c52f105e 0x184c3c447b989ea 0x20be36089128f8b 0x2b543fe497f892a))) (q (q (w 0x1ff436087c495ab 0x30c23e2cc5f0c26 0x187c4974c9b89f6 0x327e24a8912993b) (w 0x1fc4309897f1939 0x19723e2c7c50c3e 0xd1c5d8497f9036 0x2d8627d8b609943)) (q (w 0x2c3c1cb8a531195 0x5400c800f137e 0x109400a83c8961f 0x641fd8c288793) (w 0x7622e801d002a 0x326a5e6c4fb1799 0x1ee461480150986 0x61c07a4ca38cfa)))) (q (q (q (w 0x4c1fd8b611316 0x19f43dc87c51946 0xb5c4d24ca395c6 0x190a4d2c885119e) (w 0x142a31fc63f0bea 0xc0c62b450b897a 0x1b3e2cf86ce98af 0x283c1b589bb1111)) (q (w 0xbb44dc4ca5866a 0x323c6034ca785f6 0x134e18084d29953 0xc1c25284ad0f91) (w 0x96410d81e2860f 0x185c3aa421b860e 0x168a3e4c335060f 0x1c422d1c6eb0eda))) (q (q (w 0xdac2fa865f8cbe 0x32ae31783708edb 0xbce25582f30c7a 0xda2318c6311955) (w 0x324429f4cab85f2 0xa6414e819f0bfa 0xa2c53c4c9185f2 0x12762bb849c94f3)) (q (w 0x181c316887f0cb9 0x32be2008b08995b 0x16f44cfc99f09e1 0x7241d9854e9963) (w 0x66c2bc8a169967 0x1c262608708996b 0x32de0cd857d142d 0x152c20e85fb0cb5)))))))))) (q (q (q (q (w 0x196e2de81c312a6 0x14e40ec819b14fd 0x18d2103c19b040e 0x18443ac4a7f867e) (w 0x5c3f084871973 0x1f8265dc013001a 0x5c65d89090926 0xeda65dc013001a)) (q (w 0x2d4c2a44b139626 0xb5c4d14b538a96 0x32e265fc683197b 0x32dc39c87e10916) (w 0x32de00b8013001a 0x304a65cc187155d 0x101c2944cc1868a 0x331630b87589987))) (q (q (w 0x1e74663c4950e71 0x4c00b800d0986 0x242465d88670fc2 0x4c00b800d196e) (w 0x332e6518cc69993 0x1dea103c553040d 0x18f4251879d198e 0x3465b89090c0e)) (q (w 0x14a2666c013002e 0x334627a8ccf896a 0x185c440862d1999 0x188c3c6897705d2) (w 0x3324103887d0c0e 0x3465b89090ba2 0x1dea669c013002e 0x3465b8909091a)))) (q (q (q (w 0x28ca66ac013002e 0x86c3ce8b490b36 0x196c66682e10686 0x21640cd862d1782) (w 0x1b7c1b1829510de 0x27943c689770f2a 0x181c311878b130e 0x70c664820710fa)) (q (w 0x125442f861b0ee2 0xb143b482d10e6e 0x32dc48487e1049a 0x33543ac8cd30ba2) (w 0x66e00b8013001a 0x1d640cd86171101 0x4c00b800d19aa 0x34465287688337))) (q (w 0x185c4c5861f1102 0x1e7425184b507f6 0x4c006801713c2 0xbf46638cbb10ce) (w 0x24240b58cc910fa 0x66c3f08747196e 0x4c00d8cd50eb2 0xdc00d002e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,99516742336625),(14,9335065931073986347153),(15,10920940892388331790341),(17,1315075283132653581),(21,128450877253388956818538501),(22,7674638256168252850309),(25,1085481872896082053),(26,66800826099900788803485832),(29,262474118076930293647676858374),(32,13208337187768711176199),(34,129659876868988179732037639),(38,1035941177416278159),(39,122060220457095),(48,9150485859658302169097),(49,1491011),(69,1052282282320960853229552525329),(74,4219251282054889275498432847478918),(79,14020088513050138124341),(82,1033125767164584837124),(83,126033542186047456325828627),(86,968361341395042451),(112,1396163716931960851),(123,117658348609669),(124,16980148381),(125,633893309312739995191319216287),(135,111225344864159681416273961),(136,3166850113202627106908418604445470220431294481),(137,314470926191642825358326612016),(141,9445872500153832145056),(142,11806488200064943775769),(143,89464347858003058472853512),(144,11806208974138932191257),(148,15839592649),(151,206716441403496),(152,11363757332347545362452),(163,945899833727092297571810943031),(164,62871706577752443885592712),(167,4503148070054836992469201363058833),(179,89464347903039054343864345),(184,106389051217826614903808017),(193,77378373727310567179542673),(200,421967749017621098016838501415330152333316),(201,13245334269153927553118),(202,27381252195),(203,26374619235),(204,435603969843311442845647254387574379651132),(206,1035923583082487942),(210,1315075283132653572),(211,732948758678933967724783665156),(214,828761848581095557),(217,828761848849604741),(220,810742502202318980),(229,262460819745340580137078677510),(230,10847144917140509089798),(231,10847144912193109417990),(232,6789226074075533926550),(235,311994441502579288907440308268),(236,1135039063399170220),(237,1035927981531652230),(239,8782570580117619737042018246213673),(244,13577312604388730724423),(245,9445746396615688069265),(247,279808000370424893023302664236),(250,14020097521899197530172),(254,9334957825989352431752),(255,70125113957525223174881425),(257,311992928758686608703401328670),(260,540419908405385789073630399235132445892629),(262,9298023808193663434908),(263,11806425149670295044137),(264,7342691439533838475398),(265,102266259734690),(271,111225344864159680141066285),(273,8892402627796626940069),(277,1139547611097104552),(279,1135039063399170237),(284,1396146124410445839),(285,14093884496541143916583),(286,120960038019220),(288,128452426897000134244352014),(290,860289795288826018),(293,131957436235919),(296,11806488200064071442464),(301,139103724535895),(307,277330607474187983474303238160),(310,869296994543485073),(312,72845455265533977341075596),(313,633883637721715633571864240285),(315,77380144655275140729553056),(316,72845455256526777146785932),(321,2576123542324171682469133957726216),(322,11474446839727078039614),(323,89464975227449398050234376),(324,26296534923593984560586777),(329,14020088509751603486811),(332,1387141674136010772),(336,139654687866966),(337,1693422187489140777),(351,2576175538829575279709225532833823),(370,1153060607929073883),(371,314474553079777614694311190581),(377,517249969260299925194123394567616422330397),(387,968354193227153534),(389,869298643609600157),(390,1139516821281816738),(391,851279847053607069),(392,1121528813467402409),(393,9445872497402972487837),(394,106115221594285),(396,279807698323500495343442067494),(397,1153060609539449013),(399,101167217877149),(400,15385147574505182036028),(402,15839297573),(403,1445725306757038142),(414,144295676237479092629783422816950273032236),(421,1139547059999326328),(423,869299742987010207),(429,860288145685758111),(432,314473344264642967556124303385),(435,911158025053409133867278245921),(440,309519165997544756919495245870),(443,2150098843603716468584700197396484),(447,14020088509751603191861),(448,7121298999747529670705),(450,421971238626495623837783361260723659489286),(453,77378373745326615895974033),(454,80273342496835),(455,132505581248713),(456,13208440776058102145091),(457,11806353092076257116189),(458,1712333),(459,887298196832829572),(460,896305396087570564),(464,923348437818286213),(469,14631420101),(471,13208377720165357969481),(475,12027664488512367419398),(476,12027736546106405347334),(483,1646613),(484,8486484173537817460935),(485,1035945575865442438),(487,1396198901304148006),(495,15100780565),(499,15053020595190753755202),(501,923326993851793540),(503,126035018222850515277332499),(504,932334193106534532),(506,810742502202318997),(507,986377388634980484),(508,11363757363134139375652),(509,119860593524899),(510,933444573054567718107344601165),(513,126034501605920164077404172),(514,15053034108739421585474),(517,1679508),(520,1035950524204638342),(521,1139523419156750481),(523,11363487112520941248532),(524,13577312602189103489072),(525,13577312604388730724400),(529,2150098845719558045365482201071620),(538,12027736547755672788998),(545,1153045214430617760),(565,1801489334743490578),(572,7748766872050962707996279720042534),(590,9187564023981773488260),(591,8892375602350102446216),(607,1139531116677685405),(617,93091900318791571029205033),(623,119688342092277903713206338),(626,122407650373614628820762655),(633,981897982156128310),(643,77078171589914098054824056),(645,140202430685341),(651,2150158270771006118243477641109550),(654,1720444884026400827),(655,1139543211977179324),(656,16980385988),(657,309521584107501446456527814685),(663,864777999537676313),(665,9445872513346830794933),(678,7416460411876467294344),(680,96718677692073663508422681),(693,110513335214245),(710,1013428127618293917),(713,11363739315200122454036),(715,8302034753246343700625),(716,14093884498193834369118),(720,33853944816841031409844268),(721,37480722275684918933962796),(725,109957673050136),(727,1121528813467541688),(736,520012275326686678888104799910442517905468),(737,93091567993669817861308421),(739,9445818460256972906672),(741,1144046262788341934),(742,11437553313092724973609),(743,633902075796053850299794063534),(754,2150098845719631791801134055735300),(755,4686036011203080994878),(770,936859236700397701),(792,37783470270965980770877486),(794,1720444884026376251),(799,1711436585126035516),(809,11806208975238779346969),(815,1445725307562344510),(839,1751936540138848260),(840,11437553313091718209561),(841,1787965337157812228),(842,277331515939624790701357154348),(843,1751958533056086060),(844,3318039),(845,1842008532686258180),(846,475424894619898524779206213655),(847,126035128903311657187844116),(848,12655038443398636167190),(849,1769972931565568044),(850,3514653),(851,3547445),(852,562214267069036821315363283174487910326294),(853,14352044320389790793794),(855,896315842521899142),(857,262470492037476332793191841836),(860,3449113),(861,10367538570177045381128),(862,3514649),(863,3547417),(864,16980385993),(865,103366442524819),(866,3547421),(867,3023169),(868,1720444885033402430),(870,3252517),(871,3434484921033274554085603151239220394750787590),(872,3186983),(874,3252519),(876,3449129),(877,3481897),(879,3547433),(880,8855473082259450224692),(881,1787978535861379090),(882,1783483730447679532),(883,1441187618040832017),(884,1819512527466643500),(885,1842030525603495980),(886,15385134060406556999730),(887,109957673050184),(890,132506252288136),(891,3121461),(894,419247152002633912475140212974033521770502),(895,100615985537171),(897,3137847),(900,1153045213423935648),(901,41875712499085481434906002851697655968),(903,257511175503540295367743766536),(908,3547457),(909,3252551),(911,3285353),(912,3318087),(914,869299743725289634),(915,15938536382617843548210),(916,11364077118707749789746),(917,20771337599837721755763337266649415684),(918,3318097),(919,3318109),(920,314474553374984092509960724574),(921,14020097521897922011165),(922,80273342496875),(923,756685010740740136),(924,900800198816596040),(925,3383639),(926,8302039248048467902494),(927,103669226418631032005124134),(928,3514711),(929,1035920281392979992),(931,864771401797632064),(932,38385793119740276307787798),(934,1134987379439861884),(937,3514721),(938,1143994578694602878),(939,1080944183911415920),(940,963850593599782998),(941,10957861432924002074662),(943,3449191),(944,3481959),(948,819735405523927094),(949,11806425149670295044141),(950,38387711734251827593969696),(951,13540387581146570522690),(952,1035908187637710950),(953,11806479219254303899693),(955,172884213875445638383925584918761343156265),(956,3481969),(957,80273342496792),(958,7379346187416942944281),(959,111225640025578959729721392),(960,1008886589873487968),(961,810728206269186100),(962,657604719426961424),(963,36574286156377732552196128),(964,136352864329753),(967,209465086214248),(968,16980385940),(971,1134992872366907445),(972,1117012568181407864),(974,1802441),(975,11437373174605322534943),(977,15790975927630359339028),(979,14130714927699797540944),(980,12618018854463328534550),(984,8560118009301033877637),(987,5756032705080064180249),(988,1153060607929049303),(989,122060220211335),(990,72241878047169870420320452),(994,16980385975),(995,37783433390982034291671069),(996,64985149857110763527200823),(1000,14905541226988472623148),(1007,36573843258872980180303901),(1014,139104932995292),(1020,7748766872050630666602952947974206),(1031,7261830578286269596025549368918022),(1032,4464580473187998277652),(1037,13208422760010325221414),(1042,945894393560867997995703713830),(1047,1139534415144861768),(1048,86867928686625),(1049,65894058146376852752597022),(1054,13208337187768711503919),(1059,8818588628804915822793),(1061,38388006895683748747452445),(1063,9150490359409638965264),(1064,36574286156377732686512160),(1065,74960817064825511073480744),(1066,140754468438173),(1067,314473344264642967556929617951),(1069,8892344063958369771656),(1070,109960826789897),(1072,89464348038143194538647559),(1074,9445746396615218036881),(1076,1646685),(1078,1693419988130340967),(1080,299616552525263421529548595217),(1081,886458763938104537795170590758),(1083,108210298305266000844955695),(1085,1085491218744877213),(1087,210564597842024),(1092,1396180210076278806),(1093,299616552525263421529548652561),(1098,869283245211238428),(1106,810733703222796349),(1112,89464680084053315413131272),(1118,119860593524760),(1119,9445818456959444811983),(1125,8892371098750475092164),(1130,8191075032088595030158),(1131,140754468479133),(1136,114855037223830736656498795),(1137,1085491218744918212),(1143,103366442524805),(1145,14647012062339038109700),(1147,11806425149670160670752),(1148,1013429776953188487),(1149,14093884491596093415511),(1150,419247152002633912475140212972383449022470),(1151,3023129),(1152,968361341596369043),(1154,1396149973036507155),(1156,1116972980930379896),(1158,869298094457921700),(1159,1080990367828877417),(1160,1396161518378606614),(1165,9334903781686459678748),(1173,14610330271413866733609),(1180,14610298723676822274079),(1185,11363433064927097757716),(1191,71635976111166526131118240),(1193,108202919607636518030991401),(1195,77380144848956864553672903),(1197,828762940978290711),(1204,19647258425752038611853334),(1205,76473708738601342357446709),(1206,1720444885033271358),(1207,14093884498192558907423),(1208,8302025739450421870751),(1209,886458763716739087168616841238),(1210,3383607),(1211,3416445),(1212,77378373727307818400473245),(1213,14093884496544566927422),(1214,140754468872412),(1215,945894393560854487196821340198),(1216,1396183508611162134),(1217,1396149973036736534),(1218,114852565098911132782436397),(1219,3383679),(1220,3137917),(1221,1013428127551529110),(1222,13490094213),(1223,13490364549),(1224,93091568025196665124397081),(1225,1157564209166024768),(1226,1157562001754161216),(1227,68010268423848631332905102),(1228,9150310206077084893214),(1229,3121473),(1230,1153058409375342761),(1231,2150173131189928875084353894891550),(1232,2548021),(1233,1153058407294894249),(1234,77378373718269826779496488),(1235,129755862565033),(1236,1139537711398051865),(1237,833231906056503320),(1238,14765629641),(1239,999917328266346631),(1240,15237582629113283747895),(1241,1153058407294869673),(1242,11806488200064943972400),(1243,3137857),(1244,2576128491667288936085707345477676),(1245,2629943),(1246,1153058409979388088),(1247,1080983771162443888),(1248,9445818456959310438560),(1249,11437373174605322436639),(1250,7748667831708851914846762539794462),(1251,16711139414),(1252,72846562326919316090921136),(1253,869296445055221784),(1254,1153060607593291957),(1255,10921215660898096906281),(1256,9408852893621573304462),(1257,16979828883),(1258,3416373),(1259,1724914395571945504),(1260,1873531533537984534),(1261,3449209),(1262,108202698242201285109932073),(1263,14093884489946423025695),(1264,15101173961),(1265,118208775258152),(1266,3383655),(1267,9445872500154973159629),(1268,314474553079777614144353992736),(1269,36572293687334791498874900),(1270,1135039063063625924),(1271,37783433305389451108917273),(1272,38388007003782237251141692),(1273,11400650854583918886972),(1274,309521886338902304169849552916),(1275,3456759802610970293228846808983953707041439748),(1276,1646740),(1277,92365486620697),(1278,761877),(1279,14020520895449146540148),(1280,1212549),(1281,2576175539735826751410799137669158),(1282,127557376254148),(1283,1802445),(1284,869298644079460514),(1285,93091568047714663261249556),(1286,38385793119740276106379296),(1287,314474553190408538990710325280),(1288,13490364563),(1289,846777897163399315),(1290,11437553318590417354774),(1291,15570903204),(1292,37783433305389451108974621),(1293,67102393444996744342650904),(1294,1044952772300685384),(1295,38387896201690914952200230),(1296,117660965322824),(1297,138555176222806),(1298,633898145016036472503902929055),(1299,623994324093810174514053849224),(1300,10957874947021486030896),(1301,11363716799950899028004),(1302,15385147574505182167100),(1303,1396149973036736550),(1304,11437553318590417379350),(1305,14020097521899533074524),(1306,11437553318590417379366),(1307,136903559659574),(1308,14020097521899197399100),(1309,16710549528),(1310,1724914395572043808),(1311,287221736446443471758726299680),(1312,287221736446443471758726266900),(1313,9445818464106941382829),(1314,309521886338974364513270726688),(1315,93696436884977388666396697),(1316,63478344428853673977795467738436042801),(1317,77378373745326614956466321),(1318,77378373754336014710857885),(1319,3547447),(1320,314470925970277392872976605222),(1321,65894390187793823386845316),(1322,999920078253449373),(1323,93695551328666361425813529),(1324,9187564039927510933664),(1325,7895855029175781105673),(1326,9298240004067467796676),(1327,9187442420738211446838),(1328,1396146124611698710),(1329,15570600069),(1330,314474552304843223513463832608),(1331,19647332235249081842450464),(1332,8117414157133750182035),(1333,1153045214429585441),(1334,716158662482231443),(1335,869283245211238424),(1336,108203546837467972772839462),(1337,14020088513050473570349),(1338,11806208974137992675345),(1339,101167217746053),(1340,287228385538451353318900047892),(1341,19647073926779507122102294),(1342,8302025743298779676831),(1343,1720444884026351671),(1344,8302025743298712887456),(1345,8560226109437798293637),(1346,11806479192864883712025),(1347,123158724870231),(1348,14093884498192089227295),(1349,89464679944432381115809817),(1350,140754200109240),(1351,21761550277852453192908804),(1352,89464347790445215167488017),(1353,14093884496544566927454),(1354,314474553079809160784370073648),(1355,3137895),(1356,16711139430),(1357,1008926177124515961),(1358,15101288596),(1359,12617996332615759978518),(1360,1008926177124515936),(1361,14698111124),(1362,981897982156111924),(1363,1144051210187161672),(1364,7010591510957521100935),(1365,1135026966690889852),(1366,9445818456959444705440),(1367,9445746393866908729503),(1368,9445818456958974943392),(1369,9445746396066401747101),(1370,13154549853),(1371,9445818464106471563440),(1372,7674777890300112208007),(1373,140754468741308),(1374,1035937873579024425),(1375,140754468872380),(1376,11363739317949035880468),(1377,14765432989),(1378,9371959419221405409406),(1379,140754200436920),(1380,89464680079540369936924708),(1381,5030552625516973389041000359534712),(1382,1072180899670766655730818007062),(1383,756683909819277361),(1384,111225861386506744800010288),(1385,1080943078694789144),(1386,136352864600151),(1387,8855337954475728314409),(1388,1153045214429700129),(1389,9298059818841827450941),(1390,38388006850631808615448607),(1391,15100780692),(1392,1080973869852729385),(1393,16980222153),(1394,9150589481488032718968),(1395,981897982156210240),(1396,11437373169107428777991),(1397,1144034165945630846),(1398,9150553421901131186296),(1399,13577871053491706593360),(1400,309521584107501446457467330589),(1401,11437260579116744433689),(1402,999917328266420359),(1403,14020088509750529458235),(1404,1720444884831576111),(1405,1080956277666685031),(1406,4686022490505305563183),(1407,62870046294216368882516103),(1408,11806488233050628382752),(1409,122060220710935),(1410,118207567093831),(1411,118203875909655),(1412,262472305979671133941301526556),(1413,11437229051169768464409),(1414,1013428127148531847),(1415,4564081967666118052877509807964262),(1416,277332120402588641210264829996),(1417,2150158273188931589491075288940550),(1418,981902380337037398),(1419,8191322755910046236806),(1420,38387453479834795660148768),(1421,1080990367828746281),(1422,74961333834901890245099640),(1423,255035295425001063863829135382),(1424,89464348038150891455676424),(1425,11437553315291882471446),(1426,122060219670551),(1427,9150670547930928717944),(1428,314474553190408538990576066592),(1429,2941239),(1430,1860056473481756734),(1431,15827450544176243048456),(1432,11474018942780788867080),(1433,633885753526367406501044404240),(1434,72845455265533976401526924),(1435,113945944521174806136946767),(1436,7674750867053080649861),(1437,990906280721301637),(1438,1044947826981871749),(1439,13154820243),(1440,2109625634075198725154377962881032),(1441,111225861422538290866479152),(1442,93699942342885263777652774),(1443,1720444885033402462),(1445,7895918079571503816727),(1446,1117002666804518937),(1447,136352864411673),(1448,123708548292756),(1449,7261909808262209505806627541467208),(1450,981897982156013608),(1451,11437445226701466550279),(1452,14020088505352482988085),(1453,933445176853336168330711982121),(1454,1121528813937238200),(1455,1121528811856863416),(1456,9445746393866841956512),(1457,9445746389468392456351),(1458,940927521757207821935511511076),(1459,139104395993308),(1460,8302025738897511932049),(1461,9445818460806795862192),(1462,139103322194126),(1463,14093884491596093440062),(1464,968384431474663519),(1465,12349513861),(1466,14765596820),(1467,13577600837514064396392),(1468,9187235223271327522856),(1469,1035925232349929606),(1470,569509848836932696514374058118),(1471,1153060608667295932),(1472,77380144848953015792959657),(1473,3088695),(1474,999917328669073543),(1475,1000352269977598010409617891360),(1476,9187491980684071280797),(1477,1802373),(1478,11806208975238309601309),(1479,11806208971389683367967),(1480,127557309112518),(1481,6845808707),(1482,6198808639032118452264),(1483,38388006967726499579748405),(1484,8560329692229227577479),(1485,9445818456959444811977),(1486,129755862343844),(1487,120959769223301),(1488,14765236357),(1489,1013398437381013534),(1490,981897982155915292),(1491,35365138975855109248172054),(1492,1400689311288770622),(1493,8302025743298712903840),(1494,9445881516150522241214),(1495,77380144857960215047700649),(1496,14093884496544566591535),(1497,42540184495352216030265569345459986601),(1498,11474343214599618478088),(1499,7010591510957722427527),(1500,11437553313092724842521),(1501,9445746396616359190688),(1502,11437445230550093045801),(1503,7121294490099581730973),(1504,14093884498193834369086),(1505,129757942980772),(1506,14429438019),(1507,9150409306713055330424),(1508,16980385925),(1509,314474553079782138635239276582),(1510,9445746393866841620625),(1511,140754199969961),(1512,140754200043689),(1513,11437260579116945760281),(1514,9150598490336890331256),(1515,9445818456959310102673),(1516,9445881507354093281437),(1517,9150598493085333971064),(1518,19647332235249081641074710),(1519,14093884498192558989367),(1520,1720444884026376243),(1521,1121523865665151160),(1522,1013431426018943123),(1523,85768417058849),(1524,9408956494009484279928),(1525,981897982155628631),(1526,15570739333),(1527,70126184003803232857030790),(1528,9445818456959310471328),(1529,6247705149968904236928393518678020),(1530,314470018906806646047871598609),(1531,115457101755155197461012511),(1532,139104932602037),(1533,8301791526421677801502),(1534,75262421483539303261339700),(1535,127556839186565),(1536,8855473075661977755750),(1537,124826276857169123925016614),(1538,936859236700815369),(1539,981897982156275784),(1540,38386863053417298511839264),(1541,8264843959344669401113),(1542,140754468577437),(1543,16710942744),(1544,11474446833129337110590),(1545,314470925933343354736255344681),(1546,9445872500151751557277),(1547,103366442524829),(1548,139100570427549),(1549,139104932864184),(1550,68010121075103512023670824),(1551,1121498023382663192),(1552,16711139352),(1553,7261417109033268289162141384499241),(1554,936859236565573641),(1555,8855446054064213532768),(1556,9335065900283432321156),(1557,8302025738900263403679),(1558,8855473082259047522356),(1559,11437661439067005837365),(1560,9445746397716005118153),(1561,1139532215585407016),(1562,136347495702615),(1563,68009715161141307633746065),(1564,15503794340),(1565,262463237855265752723526688774),(1566,13422764119),(1567,123157584216160),(1568,111225344864161882050240585),(1569,16980336836),(1570,1117015860943970329),(1571,86867257516055),(1572,2576153250165031459983562205552660),(1573,11363716799951167463444),(1574,123153423196184),(1575,12281905176),(1576,70125999477804151706386448),(1577,6641535013599545688116),(1578,96725429056282854917668884),(1579,93091900341310668878880793),(1580,140754468872417),(1581,900818887359496217),(1582,123153423269975),(1583,16979533911),(1584,810733704968315012),(1585,9445746397716005101769),(1586,9445818456958437687455),(1587,8265123243003834048608),(1588,15033376855),(1589,1022576860013929463193736241193),(1590,8855342471824217809008),(1591,13490266276),(1592,1139509668617052184),(1593,1080990362527146008),(1594,8486403092796035375156),(1595,16980336841),(1596,92367097618472),(1597,13208337187766362595375),(1598,1044949476249731207),(1599,815233455969320984),(1600,1085487370991116421),(1601,13208949690512576405571),(1602,16980517089),(1603,13422567511),(1604,9371765736939972976680),(1605,2576175541550101118205813579833369),(1606,7181353014),(1607,123709689544909),(1608,7708078290576763779688409084633108),(1609,1013430326641557663),(1610,128457076242149432097054758),(1611,9298244455434923278408),(1612,2576165636215955190222519139557405),(1613,9445746396616157946057),(1614,136351723749462),(1615,963880279540940825),(1616,14093884496544566468639),(1617,76472860093842898354847876),(1618,314474552304843223513463783446),(1619,21104029996757999467943174895263260718),(1620,1013429776751853640),(1621,11806479192865823432752),(1622,4686036011203483729982),(1623,269902968640626434001976442908),(1624,172881887584468717800025651669693069017118),(1625,108202919607636518232317959),(1626,16174882979),(1627,2039971),(1628,9445746393866908999839),(1629,1335393),(1630,1153058407294967977),(1631,1121520015763841193),(1632,314470925933343350887830331423),(1633,9445746397715266904224),(1634,1148498178321973334),(1635,7379355228705555161113),(1637,5132006767728434943480350943158297),(1639,1153045214564933792),(1640,1153045214363574432),(1642,1335383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543417,get4 s2543417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e131817506dd 0x24242aa861b10d5 0x4c00b800d196e 0x86e2628ac2840f) (w 0x6e00d8cbb10ce 0x18b419a8a491369 0x12d41fd424d8c0e 0x3354662465b8982)) (q (w 0x21660098017001a 0x131424a879d10bd 0x1e543538c57100a 0x1e0c30487e10c46) (w 0x32dc48482070036 0x33543ac8cbb10ce 0x21ae0098017001a 0x219c4358ccb10f9))) (q (q (w 0x33543ac87e11976 0x5c0068cb71212 0x187c3b4486b8026 0x33543ac886b10df) (w 0x21ae00680170026 0x1c6417c824d10dd 0x261c3c689770f2a 0x81c3a386230f16)) (q (w 0x21644408cd50eb2 0x21ac00d87830c12 0x5c0068cb71212 0x331c3f04a498026) (w 0x5c0068cb71212 0x2eac04a4ac38026 0x132c23080750316 0x97c40287851092)))) (q (q (q (w 0xcec5c6888b049e 0x82c0a0816106c2 0x1e5438c8cbb10ce 0x1d6410387470c46) (w 0x182442c888119aa 0x21ac3f0801b0f06 0x5c0068cb71212 0x2b0c524887d0026)) (q (w 0x20142658a7c812b 0xbdc23081850417 0x219c438836b0f0a 0x188c3ca87191976) (w 0x33543ac82070e8e 0x1f8400d87830c12 0x3465b890910d6 0x292443e8013002e))) (q (q (w 0x201604a88271586 0x3400b87c910dd 0x118410547c98026 0x20143c2815702d6) (w 0x25441387c910e2 0x1f84524887d1586 0x1d64103886b0e8e 0x6c3c1860919aa)) (q (w 0x32ec4338cb71212 0x6e00b800d0026 0x16cc65640959852 0x27b2105c555040f) (w 0xbe45ee47478aa6 0x15f44f647858516 0x1d342908aa08f93 0x16cc6568493100b))))) (q (q (q (q (w 0xfdc30d87710aaa 0x6c1f583f1072e 0x1d5419a86111212 0xfdc45e886f0c2e) (w 0x209e00d83eb07e2 0x15544c3812f1525 0x216624a877a825f 0x1cda435c6111212)) (q (w 0x166c4a985370b02 0x27944cf8639083a 0x1e343c583fd12ee 0x1d3425186070c46) (w 0x124c550852108de 0x11dc1cb838d0e6a 0x15541f583f707e2 0x1aa2437c01b0b66))) (q (q (w 0x16045a987370c02 0x1ba437585370e42 0x279431c859b0b3e 0x1e343c58a4f12ee) (w 0x1d3430386230f2a 0x136424b8aa10a42 0x301c43783e50932 0x195c24080d110d6)) (q (w 0xe641cb873509ae 0xfac1fb83f108ee 0xd0c1a2833f0036 0x15543bd861f0ed2) (w 0x1dc42d986111212 0x166c4d343e58c36 0x126639b801b072e 0x17640f484411625)))) (q (q (q (w 0x328c2a48aa10932 0x1d342fd86330ef2 0x166454987930392 0x261c0978c0318d6) (w 0x2b9c23b838d0e6a 0x155430f8769104e 0x1dc42d986111212 0xfdc60383e50c36)) (q (w 0x4be00d83eb07e2 0x188c24986071009 0x1e2c4f2812e83d3 0xfdc1f8839703d2) (w 0x15543bd801b07d6 0x1844484861b0ee2 0x1dec3088909092a 0x7a62498908825f))) (q (q (w 0x20921c6c55918d5 0x1c1452787610f66 0x12662e8874687cb 0x126430d82070ee1) (w 0x4bc00d83eb072e 0x2543a686111212 0xfac30889091536 0xc1c00d83f707e2)) (q (w 0x4be0578ab4812b 0x11ba183c7c90f31 0x2fac58a4499898a 0xfdc1f883eb012a) (w 0xe5c2e883070036 0xfac1f883f7180e 0x2a82183c6370036 0x1d34290877b090e)))))) (q (q (q (q (q (w 0x25458a8397060e 0x6c1f583f107ee 0x2c54245877a860f 0xfdc1f583f1012a) (w 0xb9204ac3070036 0x28144f643078cce 0xf6a31cc3d709b3 0x8b420481b90062)) (q (w 0x2d1a018c9ed0a6e 0x18ea1edc4190b72 0xc163758371060a 0x7ae342846503d5) (w 0x252204c66917b1 0x6432bc9bf001e 0x2bfa354c45511f2 0x15cc208473580d6))) (q (q (w 0x2a9a1d0c3a1167a 0x273c29f4573879a 0x18fc2cd83a307c2 0x1c4c38a89770db2) (w 0x258412f855911ee 0x27e236cc89d0cfe 0x184c16c87378d5e 0xd8c44086d90c56)) (q (w 0xef41df894b154e 0x2b1457582fd02d6 0x131425a84c11046 0x1b6640084a3079a) (w 0x1d1e31f899b11ed 0x29d23a6c2fd02d6 0x25dc5b2476982f6 0x1314294477193aa)))) (q (q (q (w 0x20962fd863c900b 0x209e229845d15d5 0x271a435c1af1171 0x21c6491886f8916) (w 0xaa440084730746 0x122c49142a992ca 0x23e62458aa69117 0xa824cdc9f91245)) (q (w 0x25944e7c801090e 0x184447c8932940b 0xeac413897091f3 0x32c23a813f0232) (w 0x208c42287d9098a 0x55c0b5816102ea 0x23ac1698be2827f 0x18aa09fc8f9027e))) (q (q (w 0x209e169868311f2 0x1b6c17e871711ed 0x32c12f81e31046 0x258446981c30ab2) (w 0x259c3098a99055a 0x67c2b58c1b0b5e 0x209c475813f113a 0x28144a088711002)) (q (w 0x22e4400886b0552 0x184c469413f92ca 0x15cc36c8b908553 0x130c4b384b5158a) (w 0x200443789230f3a 0x21140c38b628ad7 0x252c14581c31616 0x184c307897511a6))))) (q (q (q (q (w 0x23ac14c86830de6 0x259c05c856b0606 0x13142618aeb1046 0x248c3ce84c1096a) (w 0x200444e819f10de 0xa8606f82a08ad7 0x25022b9c3a313d9 0x15ae2b586d9939e)) (q (w 0x37c413c1c314c1 0x15ae2b5896490d7 0x624051842b0135 0x15dc2d385368137) (w 0x10ae12f8ac88147 0x169e30582f9147d 0x266a437c25f1955 0x12f457548718916))) (q (q (w 0x441df8407019e 0x11bc5f783dd07c2 0xdc24589230746 0x2f3c0f981f110e2) (w 0xa54308860f138e 0x2efc13941f39002 0x1a0c36c427392f2 0x25942b581f311d6)) (q (w 0x24cc3ce888a8db3 0x250441184c50c22 0x7ca438c17902d6 0x7fc3ec48f98c4e) (w 0x66c0dd8923049e 0x1c4c15d848b06de 0x37c37989d512ea 0x234c499828b1456)))) (q (q (q (w 0x182c2bf86130c22 0x25844b388f905f2 0x67c4a0867f0cea 0x7ce40081f310e2) (w 0x7fe07680f10ea9 0x7ca438c4871001 0x4fc2b586d9139e 0x1a0c5e7413f92ca)) (q (w 0x125440041f385ae 0x187c02380f48ad7 0x262c1ec81ff0152 0x12d45298aeb158a) (w 0x250207ac88113c2 0xdc40080f50926 0x3d64fc83a30f3a 0x4fc07a856b1245))) (q (q (w 0x7fe0328b2081eb 0xa622b5c4c117e1 0x59a36cc0b90606 0x123449941678ace) (w 0x3d6400813f01ea 0x4fe17e816f06dd 0x2b1a1b7c4a31049 0x25dc64848258cfe)) (q (w 0x22063ca878d0d4e 0x149a47cc4bd08e1 0x3142384971898a 0x13d405584a09337) (w 0x85414c49cf953a 0x2e45204a05842e 0x197251fc28b02d6 0x261c3958bdf0842))))))) (q (q (q (q (q (q (w 0x1c4401280b5007e 0x169c5208bdd095a 0xa2c5068b2906d6 0x182c19a8a3f0c5a) (w 0x183c4a445a785fa 0x2e2c4e780ce8e57 0x1f924e7c4b508e2 0x29d645a8a498926)) (q (w 0xfce1f483f309a9 0x3a54cc57d1721 0x30b2529ca530776 0x2a44fc4a9b8c36) (w 0x2a9e25a8aa4953b 0x278455ac3a30f91 0x1b1e36385da9587 0x156419a81c314a1))) (q (q (w 0x2c4e309889e9593 0x1f92590c6111151 0x1b0445b4b3d890e 0x2cf44554b49914e) (w 0x2d2630888a91692 0x227a5b2c009019d 0x1d7c4394b8d866a 0x122c4544bab949e)) (q (w 0x18443f28b49177f 0x1f942be8c5a9693 0x26725e7c6111152 0xfd24cecbcf0d06) (w 0x16c450b89f91486 0x1a4452787b30cc6 0x28a1fac34509da 0x61c52c873d073e)))) (q (q (q (w 0x18b422f83f51056 0x1a0c58987e51692 0x70c5a486371586 0x2f3c589848b114e) (w 0x22a445687e51106 0x1f92051c99d0c22 0x2b343cd439f891a 0x98454843f58f4a)) (q (w 0x267630688b48cc7 0x19743d98bab0f59 0x22d459e8b209487 0x2b1e3408ac69523) (w 0x22d2566c6111169 0x16143154b138c26 0x2894137830a967b 0x22ac30780a2944b))) (q (q (w 0x267445c88b51522 0x15e422b8b6a8147 0x9bc1868abe9523 0xe3c4f08aa684df) (w 0x323c5524aa78f3a 0x2a9c30d8c7496d7 0x2a6e52488ab1536 0x1f92553ca491155)) (q (w 0x1e3c5194bab892a 0x2eae5d588a6979f 0x101c25a8aa50896 0x316a524ca491156) (w 0x1f942038aa50896 0x2b365248acc97b3 0x2b3445484b517b1 0xcd432e4acd9156))))) (q (q (q (q (w 0x1f942438acc97b3 0x292652488b51642 0x2b36524879d1755 0x22d43f28611177d) (w 0x29243ce88a7159a 0x27944c387f8959b 0x181c4f847f98b66 0x5c6223817093e3)) (q (w 0x2a925abc04116ad 0x9ba5d5c5090a1e 0xeb42a4426f8cf6 0x22d43608aa6977f) (w 0x2f625f1c6371692 0x292429449819302 0x30c5ba4a498a56 0x29d63088a7497e3))) (q (q (w 0x102c23784cf019d 0xd144158bab073a 0x22e445a8a9b0bce 0x120430b861109ae) (w 0x240088be3116e 0x102e30f889f0786 0x216c5278a571105 0x32b445587950dc2)) (q (w 0x181c54d8a750c46 0x22e445a88ad068a 0x22dc30b86110c36 0x187c44f83c317c6) (w 0x3c441580470fca 0x229a205c8a70816 0x3246294a9b93f2 0x184455388b49757)))) (q (q (q (w 0x1f9424a8a9a954f 0x15aa54dc611116a 0x2dac5534be38d0a 0x2952553c3ed07d2) (w 0x445b24a55897a 0x11bc10884a096cb 0x318401c8b388423 0x229c529898b0896)) (q (w 0x1f944268aa5092a 0x22ac54d8611116a 0x273c0918aa714ea 0xe653a88ab0246) (w 0x20245d584950815 0x184445a8a9b0072 0x181c0fa40398fca 0x102e0c5852683eb))) (q (q (w 0x16cc52185fb0631 0xcd41b64319866a 0x17ec5ab86ce909b 0x25dc4f2863d0c86) (w 0x1e2c05a8a4f0d4e 0x188c40887950f1a 0xc0c14586070aaa 0xb8c11282448c87)) (q (w 0x91622c8734844b 0xb8e3f880b91029 0x1792367cc9712bd 0x1a5a069c0d301ae) (w 0x219206bc337065a 0x1cda2f2c18b098a 0x12c239aca99077e 0x242a1f1c4b307c6)))))) (q (q (q (q (q (w 0x298c1cb44b198be 0x2543ab44b38a76 0x6de25981b70e6f 0x24f2259c01b10e9) (w 0x265a3abc91f0922 0x24ba432c11909f2 0x30f464f490b993e 0x242e3c4890a932f)) (q (w 0x22c644788b11259 0x1c9450481b51219 0x24362768b18836b 0x1cda401c1611005) (w 0x24ea060c0c1018e 0x14da4e7c891021e 0x12f45b24a758756 0x2d5254dc47308de))) (q (q (w 0x31fa552c4b50982 0x97409f4aa7818a 0xe7422b83e09633 0x2ce61d189a6873b) (w 0xaf25abc18f1799 0x181c1a286231706 0x1704200876e96d7 0x18b430389f10c76)) (q (w 0x1c64316863d092e 0x261c3c689770f2a 0x108430386230f16 0x21d22e0ccad0bce) (w 0xdaa00dc01b196a 0x73415d476f81fa 0x13043cc41cd8572 0x45c0a84875896a)))) (q (q (q (w 0x54657d8c00822f 0x30da183c4f7060d 0x13046314afb830a 0x2aee33a8aba9707) (w 0x6d21bfc60b06fd 0x2e5c17341b586a2 0x2e5e33d8abe85cf 0x168a00ec4530039)) (q (w 0x182c26945a38b1e 0x2c462c88b1089a7 0x25f20a7c17d029d 0xfec587417d8cf6) (w 0x19ee305877087f7 0x322a0ffc55f03fd 0x56c08847718c16 0x56e2c788e08223))) (q (q (w 0x45608c81150cad 0xc040fa821d1455 0x25dc3ca86a70c0e 0x12bc51948e18f1a) (w 0x18b43038371060a 0xc16355874507ce 0x18f2102c2050419 0x2f5a106c62f092e)) (q (w 0xc0c4c844af8cfe 0x214122462f8c16 0x1aae2628408848b 0x1d16229845d180d) (w 0x2f624c8c67916fd 0x28ce0b58335147a 0x2aba587c0c308e1 0x2cd2557c4ff1986))))) (q (q (q (q (w 0x107c5a34b3588ca 0xcec4864b7f883a 0x8dc11f854e921b 0x8fe27c8cce846f) (w 0x2ee449884ff1085 0x2dbc3954843948e 0x1cae26b8a4f0f66 0x1bd25d5c45f1531)) (q (w 0x11dc5d584110096 0x122c4904bd78c1e 0x1cac4af8bd71803 0x210c2468963066a) (w 0x281a395c7ff116e 0x2cbc37d48438982 0x2cbe24587fe940f 0x1d8452787af1301))) (q (q (w 0x2482601c3350ec6 0x24c444d89a3165e 0x30b624589309853 0x19fc56187ff1242) (w 0xa2c5204c299852 0x30a63088c28986f 0x98e0ba82631099 0x300629384611801)) (q (w 0x2f743cb84c50316 0x22dc14582d711d2 0x24c43ff80df05aa 0x30a416788d10c22) (w 0x131460047979136 0x1e5c0b5882102ae 0x25d438882630fae 0xb5439588b7148e)))) (q (q (q (w 0x234419a86111262 0xb5c47487ff059e 0x259a395c89b1852 0x1cae39587978c1a) (w 0x248436781f118dd 0x1ffc30889310916 0x226c39585151852 0xc642cd8c948e57)) (q (w 0xc662ac81c304be 0x70c15e87050afa 0x37c490860f1292 0xcd43ff872b165e) (w 0x184461647d79446 0x16bc56148218ffe 0x1e5e3eb8796916f 0x1cd43ce84b51555))) (q (q (w 0x1e5c4af845f13c2 0x248445b82d910fa 0x77415a83631042 0x16cc52147358e56) (w 0x1cd44ca8a8c8f2f 0x1f5e41089210a2a 0x208449085d11585 0xe8c017849c90fb)) (q (w 0x257c49086cf13f2 0x14543eb82d310fa 0x1cd4474872b03ba 0x184c46846cf9042) (w 0x156456846cf8d9e 0x1cd62628b9e8e57 0x25ca0d6c2c70359 0x1e543c58a4f13ca)))))))) (q (q (q (q (q (q (q (w 0x46425c84a08faf 0x128625a879c8233 0x1532410c25d0e1d 0xe8c018487d80aa) (w 0xe445440319872 0x19b45cd48b7890e 0x23a60578b748cdb 0x17e414883711489)) (q (w 0x2f742dd85b9094a 0xcd406f8a33194a 0x259e0b582fd0c5a 0x16de2db81bf0a95) (w 0x1b842ac81c31485 0x2ff42d7860f115a 0x18b419a84871156 0x77416c88a1113e))) (q (q (w 0x122c45386210146 0x183445c46e19692 0xa445ee46e18dc2 0x166c59c48ad85da) (w 0x22845ee85f9148a 0x2d2431686210146 0x2ec45e0803a92e7 0x18b44ba8987057a)) (q (w 0x1c441318c509447 0x1b44b982fb1446 0x2c3c5cf8737007a 0x22e44b38809098a) (w 0x122c45385890c1a 0x174445188af115a 0x37c31080a31142 0x2d243708883113e)))) (q (q (q (w 0x149a370c4871156 0x131423082450e7a 0x916415848b114e 0x20ae2628acd0a4d) (w 0x91445383a10f05 0x2c3c415873d0916 0x5ac3e08809098a 0x1b840ab817502c2)) (q (w 0x28c45084871156 0x1f9430984770c42 0x18345c688b8848b 0x188405188a11626) (w 0x22946524245848a 0x2e6c0ab84a3098a 0x227c06f8bd71492 0x267430988a71172))) (q (q (w 0x28c4508b490916 0x22cc33f87e50c42 0x16c428e40a3848a 0x1c442cd89870bd2) (w 0xbb4316836b148a 0x28c5904245865e 0xe9c03983e08147 0x22ac45b87e4865f)) (q (w 0xcd41c940a38146 0x1a140c389c08727 0x20e04182788743 0x22d401c839f1151) (w 0x1cc3d840398146 0xc62b680308147 0x15745ad8b250579 0x1e5452783350386))))) (q (q (q (q (w 0x76e02481da84f3 0x25c21cfc4c50815 0x18ea1d3c5050302 0xd9e21f859d06ce) (w 0x2862026c4310099 0x172458a440b8c5a 0x199411285ee887f 0x2c5428085c908a2)) (q (w 0x169455f84b7098e 0x2b02112c86316ce 0x295c41b44b78606 0x20da263c32906b2) (w 0x296c14345c982be 0xe2140c24f0502 0x10742a445ef9412 0x199425a843e8dc3))) (q (q (w 0x2eca21fc66d1706 0x894492466d88be 0xc5c01c473d9262 0x13dc2808b148f07) (w 0x12d42288b148f63 0x1f062b585290a56 0x24c23f2c4951241 0x124c3ff4809891a)) (q (w 0x220e33c89e69057 0x1c044ea81090261 0xa2c19a8a3117ba 0x95c34a489f85f2) (w 0xd3c08b48a18d66 0x244a08bc26d04ea 0x1434283427598be 0x143651289788a0f)))) (q (q (q (w 0x228e54686831275 0x2b1a453c6111259 0x121c49648a985a6 0x1fec45188ab8c22) (w 0x228e16988a9123a 0x1b0436748ad8072 0x1c044ea862f115f 0x37c14581c30576)) (q (w 0x22cc30789449167 0x2332459c81d0ff6 0x22b445988b58c26 0x22de48e8cbf112e) (w 0x110c22a84a1137d 0x1a0c45b84c50a5a 0x1fea45bc8a7123a 0x1cda45cc93b1156))) (q (q (w 0x22e24b3c0c90186 0x3244c648b7916e 0x25ce26789ec9173 0x285a4c6c6811979) (w 0xdc24e499d81ea 0x160c1d189f9142e 0xd5c2d485ce893b 0x301a1abc373069e)) (q (w 0x13342f585f30852 0x5f413785a50976 0x5f642f86810aee 0x244a137c8f309bd) (w 0x184444743738c22 0xdcc4c6849c8853 0x22dc4568295090e 0x127614a849c89bf)))))) (q (q (q (q (q (w 0x1fbc45685cf931a 0x127226fc8b709be 0x17ae3f987ef197e 0x248a2f9c2d70621) (w 0x18344ce485f8c1a 0x2a624c6c85f0b06 0x173c45b499d885a 0x57c41a49e7915a)) (q (w 0x32a4057810d09f2 0x110c23887cb10ba 0x204c2628b8903d6 0x1c1c4ea86bd0c5e) (w 0x24840e182bb0e02 0x37c307817d122e 0x17cc446828b0d02 0x137c2f589e7122a))) (q (q (w 0x279c1b988ad116e 0x7ae30988c082bf 0x2cf20afc9e702be 0x281a26fc68105ae) (w 0x217405c862f01b2 0x61c0c78813106a 0x17ae1458157031a 0x17ac48a848706e5)) (q (w 0x223456382cd1182 0x24821b9c15f09be 0x12740bec37302fa 0x5f6340817d197a) (w 0x5f60be85cf0fdd 0x5f60be88a90071 0xdce65f88ab1275 0x22ca24ec4871275)))) (q (q (q (w 0x1fec1b98897031a 0xe430988cd093a 0x57c48e87fb1146 0x57e0be88a702fa) (w 0x20fc5348b0d0e6d 0x2ee40c68735098a 0xba41818a4f103a 0x182431188110f2a)) (q (w 0x124c49d848d125a 0x2b8c64d89be86e7 0x127633e87b90986 0x23845278b2313ed) (w 0x2cc05d81010f2a 0x240c4a683730c46 0x18b457e828b0c12 0x124c49d849d12be))) (q (q (w 0x27b21b9c48d125a 0x154c26fc3a313c2 0x24b449d849d06e6 0x25844a2848d0926) (w 0x46627c811886e7 0x1cda2e7c0c31201 0x173e57a85cf1172 0x16fc0e388770481)) (q (w 0x26fa11cc3430472 0x46e3dc8b610236 0x57c48e837312b9 0x123430b892c8483) (w 0x57c4ae824106e7 0x17ae249895c8483 0x24b22f9c18d1009 0x21de30d8805891a))))) (q (q (q (q (w 0x1c0e5dc870312dd 0x57c4ae88770481 0x130411e42418ff6 0x21de5278910847b) (w 0x46e18b867d0235 0xe4508898f0e6d 0x228e48e8241062f 0x295c086887d112d)) (q (w 0x12cc3ca8a4f0d7e 0x21f61a2815901b2 0x188c0a88c6d0a99 0x12cc4a283c710fa) (w 0x186c30380110072 0x207430b896102a3 0x2c344af883f0436 0x20143fd80390236))) (q (q (w 0x247412087fb1146 0xf5a08dc15f12ba 0x54439b4805877e 0x12744af89f9018a) (w 0xdcc4b0848d125a 0x63440e8039131e 0x46c3fd8187107e 0x57c4ae891d0482)) (q (w 0x24ec2f587fa8237 0xe208dc15f0236 0xa3c1f74151858a 0x14c02483d88483) (w 0xb1602883d880a7 0x24b21b9c48d12b9 0x1fec46683730c3e 0x28a08dc15f0236)))) (q (q (q (w 0x28e165827d0b0e 0x1f6a1b9c78f03e9 0xc0c1b943ef8606 0x18541e5449d8c12) (w 0x13041d08b3b0a26 0x1a141f483ed1706 0xe8630f800908be 0xf2c0178571093d)) (q (w 0x3c25a8b3b08ea 0x11d61d2800908be 0x2df224fc3bd1195 0x3dc55b837506fa) (w 0x1044217852b030e 0x28c004845f0d0a 0xcc1d28475093e 0x46c30f83a108be))) (q (q (w 0x10b41d188e28067 0x28e22f86850a56 0x3de02480470585 0x1bd41eb83bf00ed) (w 0x15e41bac45f0746 0x171c423437d831e 0xdf41d0c27d175e 0x2fac22f86850af2)) (q (w 0x2e42051cbeb0146 0x1284051437d8aa6 0x276c1be86228147 0xe4181863d0f42) (w 0x1f0413b84a3085a 0x218c22f86851382 0x18b4303887b102a 0x9de3e289311266))))))) (q (q (q (q (q (q (w 0xe8622f86850741 0xdf42ae83bd124d 0xdf622f83a1111e 0x166c5cd84a3179d) (w 0x9f45d78b810866 0x181c342837d06ea 0x63c49987c51262 0x2eb213bc57904ee)) (q (w 0x128458a827706aa 0xcc08d86850146 0x244a019c9e10c3e 0xce30f8033187a) (w 0x7d4051c21d0531 0xd1c35941f58602 0x187c3f842778682 0xdf6246892486eb))) (q (q (w 0x249a1d0c02f07e1 0x317c492447598be 0x15c624987f08a27 0xd26351870d0691) (w 0x244a2e3c48b1181 0x1ace1d185eb8922 0x27a3c7c5eb0fe1 0x1b3c49f47c18bfa)) (q (w 0x1dc63168770908f 0x18bc0578adf1015 0x2c3c04a487d853a 0x11742964095973e) (w 0x229e17d86ea9147 0x2aa23e0c7c10539 0x166c0cc48a986a6 0x1e9451c809f0946)))) (q (q (q (w 0x117c4ea86a70e26 0x312204fc2f90c5a 0x13d41d5419982c2 0x13d617c81308757) (w 0x77a455c33317b9 0x134440a41df8516 0x22ce06f8b4a915b 0x22de42384871261)) (q (w 0x2362465cb951135 0x240646d88e38916 0x21a465c8cb110d 0x21e050809d044e) (w 0x12e404ec0150cad 0x272113c4c917ca 0x62c451409d8032 0x2acc5e6809c8973))) (q (q (w 0x2132264c18b0972 0x20423346578d8e 0x260048115027a 0x28fa08ac5b906e1) (w 0x293c5dc413d85ee 0xf7c53c45b98f66 0x1b1e0af88d887bf 0x14360bf86810a19)) (q (w 0x1e1213dc27b0715 0x1bdc098438b8666 0x245237bc60b0c76 0xc0c37b48a3890e) (w 0x110c27b809c8def 0x1bda25cc4b90a52 0x5fc1c346f78172 0x4c410486e49207))))) (q (q (q (q (w 0xa2c15a806309a6 0x2446245891c8413 0xb9c0f9c1f311b1 0x1834491860f122e) (w 0x23641748a32929b 0x1fbc31586830556 0x253401c82d5035e 0x16cc30988c10afe)) (q (w 0x247430689230c5a 0xe24a6c60f122e 0x2534409495f85aa 0xa724a6c6cf1586) (w 0xa2c2d38a39024e 0x522093c2fd0c16 0x1f4c4df846100ea 0x55c0ba850309f2))) (q (q (w 0xda41b5883f049e 0xb5460b41218242 0x48417482f90072 0xcd45ef87b30e32) (w 0x25843fd88b509ae 0x18340af891d11ca 0x7aa090c94d0d9e 0x86c01c41499586)) (q (w 0x5244a682e706d3 0x2b0c491860f122e 0x7cc09086cf0c1a 0x13fc48941219586) (w 0x293c5dc8a47106a 0x236419a86610f66 0xb5c46087ef0072 0x16cc60d82cf05aa)))) (q (q (q (w 0x183c48b891d1246 0x52609084d70c1a 0x13e619a8c11148d 0x48609086c10291) (w 0x2eac208806d0de9 0x526090860f0c22 0x2f7c3e9cc85108d 0xe45188a4f0f66)) (q (w 0x244c46082d501be 0x145430886130622 0x1fbc306892309ae 0x17440af814911b2) (w 0xf7c48941218242 0x182c09e86111026 0xcd416a803905f2 0xb3c46082d711b2))) (q (q (w 0x98a09ec60d1246 0x11444ba891d0e22 0x244c60387cb148e 0x149430883950e8a) (w 0x211c33a84c305ca 0x230401c88d9027a 0x145416782d505ae 0x4f630689230242)) (q (w 0x86c4098adb0ca5 0x2f6419a87b30e32 0x245c188891d0b66 0x306c367862d0c1e) (w 0x7ac3068923027a 0xe417381ea8293 0x247430789170292 0x4f460d86cf0622)))))) (q (q (q (q (q (w 0x1fbc0f9860d1246 0x4f431b8ac2827b 0x22f20f9c5d10293 0x130c1728b831862) (w 0x14540f988470cea 0x1f6a0f9c13d0242 0x130c26286cf0b4e 0x55c60f85250072)) (q (w 0x2964188845f1366 0x1fa43fb87fb0cfe 0x4f465f812103e6 0x11ba0f9c60d1002) (w 0x16241f08ac5096a 0xb9210dc60d027a 0xe8c10d42e58cea 0x314157421b827a))) (q (q (w 0x131458742d585aa 0x4c43608846872b 0xa8408686b713aa 0xe5441182f70172) (w 0x5d407a82d50072 0x1d403687d90eaa 0x145410d805500e6 0x4f465f88eb03e6)) (q (w 0x86e30682a90c1a 0xcec08e89b71781 0x2ee41a282848543 0xaa619a8784850b) (w 0xb56652816b0f6d 0xf7e14583351481 0x1c344dc85b11389 0x93c351807f175e)))) (q (q (q (w 0x2a1410a812b0f86 0x261c36c80b9030a 0x202c41687190d8a 0x1e943cd88c91186) (w 0x2ca419c833b10fa 0x283c122809f0c7a 0x117c3168063114a 0x1fe01c860b02ae)) (q (w 0x1542cd895710b5 0x1af43d2810d0c82 0x2e431786fb0d4e 0x1a74573828b0606) (w 0x1fc46d88bb101a 0x131425a80390c16 0x26cc5c181570946 0x2964188845f1736))) (q (q (w 0x188431681490cfe 0x86c0f98cbf03ba 0x4f42c486110c26 0x2e6c04e407f8242) (w 0x130c1728b831862 0x145403f88470cea 0x10aa03fc13d0242 0x183444e409f8386)) (q (w 0x4f62688b9e8243 0x269444982850071 0xb34169815f1356 0x5261b186210c1e) (w 0x7ce25d821108e1 0x10a2108c2d30071 0x22442e8817d0906 0x86c3408c588437))))) (q (q (q (q (w 0x2f8c6328b54848b 0xd8c4148bfb047e 0x2ac45f18b548623 0x201c447818d1566) (w 0x1c044ea862f0916 0x91444d83111772 0xb4c44280390516 0x18841b182cd1356)) (q (w 0x22742e8817d0d02 0x86c412821b0c1a 0x86e24587e282fb 0x10a2122c48b1355) (w 0x1c245aa42d38436 0xb4c4468b63047e 0x2d52169c683030e 0x112c4ce431193c2))) (q (q (w 0x1a0c0a48a8c8857 0x4841e682d31052 0x10ac29284c31136 0xc420a4c44b0d06) (w 0x11fa0a4c1490942 0x2f0435087b310ee 0x226c1228c1a8623 0xec407284ed0622)) (q (w 0xd1430788930c42 0x225c1b1889d0852 0x2214169882902fa 0x18340a4888d0c26) (w 0x224424384288293 0x277a0a4c7e30292 0x124c3f1417d8b72 0xb4e4778038848b)))) (q (q (q (w 0x17ca214c6710a55 0x12543f1442b8ce2 0x1a7663c888e8b73 0x315a122c2451121) (w 0x1202350cbd31342 0x23e460e46b781da 0x1c360b087e28d8b 0x1e2c52789871301)) (q (w 0x22323a2c3350f2a 0x32c01c45b98b72 0x18dc46582f90197 0x2de43444755910e) (w 0x220a3c2c89d112e 0x182c34f479b88b6 0x1ede24387e28d3f 0x1f0e06f86131109))) (q (q (w 0x1ede30887b7111d 0x54a3e5cb2d0e21 0x1cca096c155025a 0x29023ecc5991312) (w 0xbdc3e381730bfa 0x2be42ee47c78c16 0x317c4aa483f8b76 0x21de10e8b4290b7)) (q (w 0x21f60b580b918a9 0x2e9455582fd15cd 0x6a60d480389107 0xe2155c2ab0071) (w 0x6cc01c42af855e 0xab615680388367 0xe2164c2c90071 0xac401c43098612))))))))) (q (q (q (q (q (q (q (q (w 0xace15980388563 0xe2067c295019d 0x31401c40c7818e 0xa961528038818b) (w 0xe2066c0cd0071 0xb4401c42a7854e 0xb1e163803885a3 0xb7a0d7c1af0071)) (q (w 0xa5416d42df852a 0xb6614a82d885b7 0xe20dcc2950371 0xc3c01c43238646) (w 0x14ce2998038861f 0xe20c1c1830071 0xc7c01c48a59666 0x22d64e68038863f))) (q (q (w 0xe2464ca770071 0x1abc01c48ef931e 0x23e64e580388d5f 0xe22a6c54d0071) (w 0x306401c494d9426 0x255e5fc803892ab 0xe2115c2950455 0xc6c01c496f97fe)) (q (w 0x260614a89a88637 0x31c20fec1fd0071 0x2fb401c4989852a 0x96e14a825a931f) (w 0xe24cec29518c1 0x2cfc01c499b9336 0x1b0e3618038934b 0x56a0dac1b50071)))) (q (q (q (w 0x6dc01c415b852a 0x26a614a8a9a836f 0xe24d9caa70071 0xa545b240c18182) (w 0x26fe5b98038936f 0xe2018c2950061 0xc5401c41ad835a 0xa56072838a8073)) (q (w 0x9da18ac615124d 0x267a13bc4ef09ce 0x18b432e896d0842 0x1e2c4c383da8717) (w 0x1d621edc7930ef2 0x1fc2075c0ef01d6 0x1fc2077c033092a 0x18bc40a49c1932e))) (q (q (w 0x12f4267809c938b 0x133c4e289309397 0x15f42f549c5899a 0xa640cf86490a7e) (w 0x1acc17484c3124a 0x84417184c3124a 0x124426189248c93 0xaec2e683768d67)) (q (w 0x1acc51043778516 0x43409280a68d67 0x32cc49588f30d26 0x15f448980651516) (w 0x16cc2a585ff0a76 0x68c5cb892d0ab2 0xa2c4788929033e 0x223c1b18a5f0386))))) (q (q (q (q (w 0xbbc307892705ae 0x1d8436d87010422 0x29e38386bd0e0a 0x57c2fb855914e1) (w 0x70c05381ff053e 0x297c145860f124e 0xb5c447821106c6 0x29e38287610db6)) (q (w 0x15642d9875b03c9 0x4945cb892c824b 0x68c02e829f0bee 0x271c30789270386) (w 0x8441b18a5f0516 0xdda3adc2d7111e 0x23c449482ef014e 0x250c30789270386))) (q (q (w 0x8441b18a5f138e 0x29e3ad82d7111e 0x293c3d78a7f06ed 0x17dc2a587630ec2) (w 0x15642d980a7053a 0x271c3ad8abf125a 0xb8c4a186490d66 0xa2c4788929102a)) (q (w 0xd8c52f81c30422 0x183c49382d7111e 0x19dc42a40a78cee 0x235c1714649863a) (w 0x193a359c6770422 0x275432480a70cee 0x16cc4e3475b8e02 0xba414e85f70a96)))) (q (q (q (w 0x1fb449685590eb6 0x19244ea8761014e 0x1acc0e187010e0a 0xd8c52f82110516) (w 0x183c49382d7111e 0x96402e83768c93 0x1be436d81e303ca 0x271c19f83850532)) (q (w 0x28bc478892905d2 0x192415d80dd01aa 0x1fb449685590386 0x297c108828b0d66) (w 0x223c307892706c6 0x1ace33b864f05ae 0x792053c4d1014d 0x7fc0af8559020e))) (q (q (w 0x29c083c6f90db6 0x84414586490576 0x223c1b18a5f0386 0x1acc307892705ae) (w 0xe1619f8384814f 0x37405386b3938e 0x192451782bb01aa 0x84414588f11252)) (q (w 0x223c1b18a5f0386 0x29e307892705ae 0x1bcc4ba81070575 0x223c0e182110516) (w 0x297c307892705ae 0x35406e86b306c6 0x1bcc4ba8a2f0576 0x84414588f11252)))))) (q (q (q (q (q (w 0x223c1b18a5f0386 0x41e307892705ae 0xcfc14f80bb13ed 0xa2c51785cd070a) (w 0xe1606e80d50386 0x173614e89fd0c81 0x14e41c3859b05d2 0x7fc0f3819f049e)) (q (w 0x1c0438289770db6 0x271c1ab862d070a 0x218c49485770c1a 0x134c30581c311e2) (w 0x249c2af892d0d02 0x223c0af80650c1e 0x2054459817f05ae 0x29c49881070c5e))) (q (q (w 0xd8c52f82110516 0x173630585cc86af 0x12bc1a785c90f99 0x55c4928387098a) (w 0xba414b810d0922 0x18b42cd85a90b9a 0x205443189c70a72 0x24b42bb86810c5e)) (q (w 0x7fc0cf870112ee 0x1c1436d81e7049e 0x1c1c35e855f00ca 0xd5c0e1828b0576) (w 0x297c0538931020e 0x844307892706c6 0xa5e16b888f02be 0x12e426b85991265)))) (q (q (q (w 0x249434184c51712 0x9843e681890922 0x41c31788151516 0xa5c2e880a71262) (w 0x293c3d987050db6 0x70c108828b0576 0xb5c447836314be 0x1f221a7c60f124e)) (q (w 0x244c1d1846f138a 0x297c108828b069e 0x174408380a706c6 0x2ec2e1434f852e) (w 0x25d41c289c686af 0x24a407f81e50dae 0x156426981c311e2 0x223c3078927052e))) (q (q (w 0x24c4305829f05ae 0x8441458107014e 0x3fe1a7836314be 0x20dc11483291205) (w 0x103411781d91486 0x14e431682850b66 0x189c31489c70a76 0x17442ac80ff033e)) (q (w 0x41c3178815052e 0x223c0e180a71262 0x84416b8a5f0516 0x29e307892706c6) (w 0x1034117894f03b1 0x2a2a07fc53b0a72 0x15f44bc8913049e 0x1c1436d80ff0c4a))))) (q (q (q (q (w 0xca419f817f06ee 0xa1440a8a43106e 0x24a431b862f0c5a 0xa2c05388f110c6) (w 0x68c0d0819f0386 0x271c2d985590ba2 0xdda07fc60f124e 0x68c0d08a2f067e)) (q (w 0xc74171829c820f 0xca4521417f85d2 0x249c2d985590386 0x2ddc1c141a18c1e) (w 0x5fc326859b0342 0x1de42a585f70bf6 0x19dc08387050ec2 0x271c2d980ff1262))) (q (q (w 0xa2c05388f11252 0x183c49385590386 0x3fc563892c81ff 0x8ac49840ff814e) (w 0x20dc28688150c5e 0x7fc36b89751616 0x29c431892d02be 0x249c0e181dd0516)) (q (w 0x4920bfc0ff0c1e 0xba42fb8a4b14b6 0x5f414c829f106e 0x271c46b85b305c6) (w 0x249c0e1828b10c6 0x249433b817f0c1e 0x49607f80a71836 0x1b9436d88610d25)))) (q (q (q (w 0x18b41bb8afd0e0a 0x23c4494866b1266 0x68630789270386 0x290c41b83291499) (w 0x271c2d9862d050a 0x205417480b30342 0xfe41ab829b053e 0x24c4305862f09a6)) (q (w 0x3fc0bf8559024a 0x29c30789270386 0x41c0ff40ff8516 0x1bcc37c89750db6) (w 0x24a40e180ff024b 0x5fe307892711e2 0x223c2c280a716b9 0x24b40af89c702fe))) (q (q (w 0x17442678ab48343 0x1244489879d0c6e 0x19dc3418931124a 0x684053886304e6) (w 0x7fe31689ee83b3 0x19dc3418931124a 0x5fc5e8888e8453 0x271c0538a8d1226)) (q (w 0x96402e89f682ff 0x29fc0f181e501aa 0x1b6c11c81070576 0x1be44ba89e5130e) (w 0x70c07f85590de6 0x16cc14588f11252 0x271c30789270342 0x20541148bd080bb))))))) (q (q (q (q (q (q (w 0x20dc02e888f03b2 0x6842d9828b02fa 0x1764e3860f124e 0x174492868302fd) (w 0x41e53f89f680bb 0x135c21c87a716dd 0x5f62d985290a5a 0xf7c40a85f51465)) (q (w 0x166c0be8157026e 0x2aec05782e90c96 0x130c19a85b30f22 0x242c46d82e71262) (w 0x5f64928557079a 0x5f20bfc3cd1215 0x24c4492817f0cea 0x15ca0bec8db05ce))) (q (q (w 0x145a0bfc5d10aa6 0x176c14982e115f2 0x1e344bb8373166e 0x2d1c65687930ef2) (w 0x188c1fe878b130e 0xc120d0c62d0c0e 0x13bc4cf8341068e 0x182464c41d989ce)) (q (w 0x54007883283c7 0x8a617e874683cb 0x8ae03586051211 0x9ce47b869f0e25) (w 0x282149c44b0d51 0xc3c0c58243048e 0xf5c1e281b68143 0x6da121c9a50ada)))) (q (q (q (w 0x26941eb83e10096 0x14f42cd874c8097 0x32c15384a3103e 0x544239879d11ce) (w 0x12c2c088990586 0xe8c2e884a10526 0xaea0dbc8790c16 0x17e406f81c3176a)) (q (w 0x210406d810c848f 0x27e41af86b9015e 0x27a41b689650e2a 0xca40da88e702ea) (w 0x24bc12388cf036e 0x1ff42a98243128e 0x12c2c0889904c2 0xe8c2e884a10526))) (q (q (w 0x11ca06dc8790c16 0x6de4d28909019a 0x146a123c2ed114d 0x16d42a4841d0216) (w 0x18fc2fd86310876 0x182c48388690c7a 0x14444b2410b923e 0x210440f85990b9e)) (q (w 0x4340b1816d0a32 0x1e9415d81c70216 0x27944c386bd0ea6 0x1bcc37d86a712ea) (w 0x174448f828b0262 0x42e48f892f078e 0x7fa14bc9f9123d 0x161c44c42e18516))))) (q (q (q (q (w 0x42c585895d0386 0xf642a983c1128e 0x364086805507c2 0x1ccc4b285111082) (w 0x1a9c4ba86bd0f4a 0xc0c31786f30df6 0x5b4497891f0516 0x5c41c6874e8217)) (q (w 0x251c30b895d12ca 0x8ac3ea861b0af2 0xf0c1ec83d710a6 0x42c06288ef1212) (w 0x247c571840712c6 0x2bc25184d7125e 0x25d452b410b88da 0x186c08689470d6a))) (q (q (w 0x5c602a80d910a6 0x5c40628b311771 0xd1406c8055005e 0x2594420842707b2) (w 0x141c572879914a6 0x21e4057846d0216 0x5b424d892f123e 0x5c640f82970217)) (q (w 0x1f0214bc1c314c9 0xc1630589d512ee 0x259218ec79d132d 0x1ff417c895d0542) (w 0x258c4738841128e 0xfec2e8809c8683 0x188c34f878c869f 0xd7e05c830306af)))) (q (q (q (w 0xa2c5dc89a10c5d 0x6454e898a86e7 0xdde3ce84c1096a 0x27e41ec87bb0741) (w 0x46c47243838746 0xe1643f8b6e8237 0xa4c52984fb0705 0x130425a84b3013a)) (q (w 0xe3c1c1c3770f3a 0x70c34881e4870f 0x1a142798cb9117a 0x25dc31e88830c3e) (w 0x188c3ca878d149e 0x154c2c3862d154a 0x181c30b83d715d6 0x3c5558399072e))) (q (q (w 0x21d41a780150cb6 0xe0c22f8611070e 0x12d426084c506ee 0x7963ce84a30986) (w 0xd3e2568497133d 0x32c2141c25d0505 0x27c465685e7094a 0xddc25689f086ef)) (q (w 0x18044ee437785fa 0x1e2c52789e5056e 0x70c5b542b78f2a 0xe1e2d289908707) (w 0x23421d0cc5f0ffd 0x2eea1e0c9310c3e 0x130c0c3867d0f72 0x230c41688bb0a42)))))) (q (q (q (q (q (w 0x187c46243c58f8a 0xf041e2892507f3 0xf1424683a0878b 0xd1e19c83470686) (w 0x239c0f2849511b1 0x3540e643c58c1e 0xeb42a38b4481ab 0xade0e182b6839b)) (q (w 0xfee14582f717b9 0xcd45ee85fd1465 0x17d41e383de881b 0x261c307892712f6) (w 0x10ee19a836b0e22 0x11cc01b822d0371 0x24c2225c53b0a6e 0x12be17c82f7115a))) (q (q (w 0x14fa053c0a70fe1 0xf82259c581035e 0x290a279c5791902 0x44a283c1c3066a) (w 0x15642d9844704c2 0x144617c8a668a1b 0xc5228bc60d1265 0x249218ac88f0aba)) (q (w 0x265c24983a30cda 0x236c33785c50fe2 0x2ebc4924519925a 0x14643f889970926) (w 0x24b446d866f04fa 0x124c22f89248a33 0x1cf229ec7f1132e 0x1e4c31186070926)))) (q (q (q (w 0xc5449382810db6 0x223c461866f0c2a 0x181c11289308503 0x2a443d842258c46) (w 0x1e5452784c7087e 0x18544938315044a 0x19bc4cb8493124a 0x1fc4140888f1186)) (q (w 0x89649688db0a32 0x3bc3f884931249 0x24ba077c22511b6 0x236a077c0ef0c1a) (w 0x17f431d4225895e 0x1da433d87128503 0xc0c255869e862b 0x12be2278ab8887f))) (q (q (w 0x29d2263c56d1731 0x15c226ac4d50b4a 0x31744924519890a 0x24ba28cc5190a7f) (w 0x1ff449e8573890e 0x7c44d185190b53 0x15e44d38a170bc2 0x267424083a308be)) (q (w 0x126c4fc802f00ee 0x117c231844d09aa 0xe8c1ee83d7080e 0xa2c3f344078af2) (w 0x1f6a205c4930816 0x3d4415840b0926 0x16942b886170c3e 0xe8c29d8537033e))))) (q (q (q (q (w 0x310c26a440b8af2 0xe3c2bc83a315c6 0x102e242840a871f 0x14fa28cc4c30a25) (w 0x55441b453f8816 0x24a41b5832901a6 0x1a1433640d391e2 0x1ec06988db02ab)) (q (w 0x5a4086812b00fa 0x1f344fc80ab0152 0x223c19780750732 0x1c4c3c686230aba) (w 0x1a7c49386bd0d4a 0x127c21684310f46 0x20544988b150606 0x15e41d1801b05c6))) (q (q (w 0x154250845f0c12 0xbc03b407b8dea 0x554295818f13f2 0x1bd422f83a30822) (w 0x2642f8407d8d0a 0x123403d40998a56 0x130420585190946 0x27e203dc4070a7e)) (q (w 0xca450d40d3805e 0x5bc12a836b0222 0x1d0c03a87b5027e 0x1a7c31186a50e26) (w 0x1f43f488810f46 0x127c21684310606 0x1fdc3ed80af082a 0x2a400c87eb0ffe)))) (q (q (q (w 0xe6403d89f90156 0x1bd425084c101a6 0xe8c00d85190a7e 0x182420384a30af2) (w 0x166c37b407b8816 0x23144a085370c5a 0x1fcc1d1861f0c2e 0x7b40dc40ab83ca)) (q (w 0x24fc2bc80aa8223 0x1ec0f28817071e 0xb844b2407b8816 0x258c49e881f119e) (w 0x184430f86170ffa 0x1ec0f2838f03ca 0x1e942cd8b588157 0x1b640f686a70bda))) (q (q (w 0x1f411188e70372 0xf4406983f3085e 0x15e41d18bef0796 0x1ff405584070946) (w 0x1ec4b1819f103e 0xef443a8c4480fb 0x24bc3fe840700fa 0x17b203ec0ab00f6)) (q (w 0x10bc5f782230222 0xd2c4c08b27006e 0x1f462189f90b4a 0x1ff420385790746) (w 0x14ec055807b125e 0x112a03dc5790746 0x15e41d183cd00fe 0x169433985e880fb)))))))) (q (q (q (q (q (q (w 0xf44217807d07e6 0x1ec3078bef0796 0x15e41d184070156 0x1ec4db89f880f7) (w 0x201203dc3a308de 0x7a203ec015089a 0x178403b81f1137a 0xf5c50b853708c6)) (q (w 0xe643bd878107ba 0x131400d89f90186 0x1e7426784bd00fa 0x2ae1d1857900f6) (w 0x12f405580d309e5 0x1ee1d1807b0f3a 0x1ec055c0cb13f1 0x11bc22f84d481a7))) (q (q (w 0xe641f583f107ae 0x1ec4d285790036 0x31f2069c0d30746 0xe8c069807d08ae) (w 0x1f62bc807b12de 0x1ff2069cc4d0fe1 0x31a429e4111988a 0xf0c3dd83dc8257)) (q (w 0x4fc09585a8827f 0x14dc15385e1137a 0x11bc24d8c7d142e 0x1f425083f713f2) (w 0x6c03d89a512de 0x1a2203dc5790746 0x2da41d3809d0826 0x128426282930bca)))) (q (q (q (w 0x24f440f87d51082 0x5e40b5817502c2 0x55c3fe807b11ce 0x4ae1d1849880fb) (w 0xd44fc413f927a 0x1284149815700e2 0x1e7443a809100f6 0x21040b487d5127a)) (q (w 0x1ff409f881f02b2 0x1cdc46a89f8806b 0x24401a808700d6 0x1e74260887517b6) (w 0x5640b488410faa 0x1284149813f103e 0x55c3fe807b127a 0x1c606189f8806b))) (q (q (w 0xf62043c06b095d 0x2b2c08b842d0456 0x11ba048c44f0122 0x6c03880911396) (w 0x1f40ab807b0746 0x58c42081770faa 0x1ff401a816d103e 0x233c1428964806b)) (q (w 0x251c497861f0c2e 0x7741df8031090e 0x32c06488531212 0x24f44b1807113f2) (w 0x1ec4ae84c509a2 0x1f6420879d0ffa 0x109c0a6813508dd 0xd642e540918746))))) (q (q (q (q (w 0x45e21b812d0492 0x24bc08b85031889 0xe8c1eb8b1d0ada 0x24c1f487fd00f6) (w 0x30c0648909077e 0x242404980470122 0x27e403e80c30192 0x1f44e5879c80fb)) (q (w 0xc9418a407d80f6 0x8ac3a387d50b36 0xf542c083d31132 0x24f44b189ed05f2) (w 0x128c26284cf09a2 0xd403d895d0746 0xe8c237807111ce 0x4e43ce40918156))) (q (q (w 0x1f6048807d13f2 0x25941a581ff12c5 0x42c24086170776 0x24649783cd0516) (w 0x244049c61f119d 0x1ff41d189a50152 0x27e43ce807d103e 0x233a048cc35125e)) (q (w 0x1cdc30f87bb02e2 0x27e43ce802f0122 0x1ec1e68c35125e 0x432048c07d0ffa) (w 0x2a606f81c30d76 0x11ec2cc861912c9 0x1b744c386bd021a 0x54416140ab8dae)))) (q (q (q (w 0x18c41904117836a 0x2c6417e82290e26 0x36c05581e7037e 0x130c43a8963082a) (w 0x1f440f89070946 0x2a4467811711ce 0x12c2a9895d04c2 0xa4c1d18243128e)) (q (w 0x1ff401a80550942 0x794497807b0036 0x1f543ce8091127a 0x1cdc03580470092) (w 0x2bc01780cf10a6 0x11e4fc807b00fa 0x1eac086847b0b31 0x2ae3d1869f0d7a))) (q (q (w 0x25c03b858113d9 0x2784008800b00f6 0x24f41d180470a42 0x2fa4214400b8122) (w 0x4405589648023 0x213c13988e7031e 0xd44ae800b0faa 0x1ec250829300aa)) (q (w 0x2e44f081e5125e 0xc0c23784a30ffa 0x1f440f852112c6 0x24f41d18047134a) (w 0x29744a3400b8122 0x24f44f085210016 0x2e03d83a30122 0x12841498053036d)))))) (q (q (q (q (q (w 0xe8c08b8487127a 0x1ec3fe861f125e 0xb140db40118036 0x1ec1d184a10526) (w 0x24bc0088c450016 0x2942008c7fd0c3e 0x11e4b2834509c2 0x21042a981c30c2e)) (q (w 0x186c07883dd128e 0xe8c0288c35125e 0x44467807b12ba 0x2c00d854d1132) (w 0x1f603d831680a3 0x5c44d7405180a2 0x27e43ce807d0196 0xf340288c35125e))) (q (q (w 0x4600888cf0ffa 0xf6443a83bf036d 0xe8c03d84a10526 0x2463ce80518016) (w 0x3112008c011127a 0x210204bc7fd0122 0x120457a80d114f6 0x251c467810b0386)) (q (w 0xf0c263861f103e 0x24bc4fc807d0196 0xe8c1e6825f012e 0x24f400580350ffa) (w 0x239c03d895d0122 0x289a008c79d0022 0x160425981fd081e 0xe8c3ce80111132)))) (q (q (q (w 0x31ba008c00b00f6 0xa9c4fc4091835e 0x442008c011142e 0x11c420409780a2) (w 0x5c40e18af50c2e 0x1f430f80cb119e 0x251c04b892f13f2 0x226400885530ada)) (q (w 0xf34028893d0122 0x1e743fe807b12ba 0x7140df88fc8023 0x1d743d2854f0d4e) (w 0x16cc316869f0c7a 0x233a023c3030c16 0x1994194835514f2 0x239c02389650ce2))) (q (q (w 0x2e4305830304e6 0x207c4b1842d085e 0x128c26284c310ea 0xeb44a388990f3a) (w 0x24bc2a9856d0b02 0x79414983e107b2 0x25741d1893d0942 0x25443fe890700f6)) (q (w 0x11e008800b006a 0x1ff42438617125d 0x26c3ea4051808e 0xc2048c24f04c2) (w 0x2a52018c07b077a 0x2c7421c884109c2 0x4ec06483d90122 0x121c49789f90776))))) (q (q (w 0xc44a385590b66 0x1ff44ae83a31132 0x258c02380110016 0x1ec4e5805112ca) (w 0xeec1ee4031899e 0x1ff41d18487125e 0x1ec4e580470016 0x24bc57285ce8123)) (w 0x160401884870682 0x1ec26780910ada 0x14402380110ffa 0x63))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1823994134176776196),(4,326707630253518710233325391745822972084357),(5,136352931848312),(7,119860593524869),(8,136352931708980),(10,119860593524871),(12,119860593524883),(13,1646755),(14,1139534415414304913),(15,10920940892388331790341),(17,1315075283132653581),(21,128450877253388956818538501),(22,7674638256168252850309),(24,9298276027366726934648),(25,8301904128510815764552),(26,136352931708961),(28,106115221528628),(29,262474118076930293647676858374),(32,13208337187768711176199),(34,129659876868988179732037639),(35,136352931709024),(37,72544109402987188280639540),(38,126457260597391),(39,122060220457095),(40,140204377186424),(41,936859236566360199),(46,75263528346716224587472921),(48,9150485859658302169097),(49,1491011),(56,13490167955),(61,1974473),(62,13489979444),(63,136904298537032),(65,72845455256526777952116878),(67,932355636938809479),(69,1052282282320960853229552525329),(73,136353871233078),(74,990902429477290097),(76,5192893617573409751575610742939785),(78,131956026753228),(79,89464680079549716725309476),(80,4564057201005875482563798098837556),(81,11363685274753373151252),(82,1033125767164584837124),(83,1121513967912951894),(84,17282053248811273806551123588829839368),(86,968361341395042451),(96,1080950232232017972),(98,10000425012),(99,86321663090740),(101,10537312308),(102,10000310324),(103,702643465285042229),(105,123159664599064),(106,6288274916704755402248413868351494),(107,14352044306644888551455),(112,1396163716931960851),(117,7896030709700805820502),(119,1148535560240545856),(122,17047003262),(123,855785096552194183),(124,16980148381),(125,633893309312739995191319216287),(127,6247598716748930789887573974392857),(131,285874654246197664560489668891078569840937376002752516),(135,111225344864159681416273961),(137,314470926191642825358326612016),(138,2576175538829833561149505236582446),(139,7121267462454033694772),(140,123709756268701),(141,131948912115776),(142,11806488200064943775769),(143,89464347858003058472853512),(144,136900472979496),(146,420610109158903482080714641909616730226713),(147,7708078258839841491549495354630173),(148,15839592649),(149,15101141149),(151,13154099221),(152,11363757332347545362452),(158,139101711081605),(163,945899833727092297571810943031),(164,136902151045160),(167,549700692145365843257385468049),(168,106115288719412),(173,14020390255875379257397),(175,136902150586440),(179,89464975092337560468619289),(190,291313610132367987951621012403025734967321),(191,1135019269773205609),(193,77378373727300121617637428),(200,421967749017621098016838501415330152333316),(201,13245334269153927553118),(202,27381252195),(203,26374619235),(204,2576153250165031459983562138394644),(205,11806425149670160539665),(206,1035923583082487942),(208,2576175541247758991868556340953154),(210,1315075283132653572),(211,732948758678933967724783665156),(212,95119098552372),(214,824251650474549300),(215,11342749748),(217,828757449729155124),(218,869299743725207604),(220,774711505958502453),(229,262460819745340580137078677510),(230,767589927672524290240012599351),(231,10847144912193109417990),(232,6789226074075533926550),(235,311994441502579288907440308268),(236,34712080154090341327987238398079206686231716421663),(237,1035927981531652233),(239,1072091135268264128056886992937),(241,314473343821745462803484106781),(242,15101255881),(245,136902620020790),(247,279808000370424893023302664236),(249,9335052420824188600454),(250,940927521831035346569444827156),(255,38388006895661207953580057),(257,311992928758686608703401328670),(258,1135012671898640540),(259,38388007003780587983790142),(260,422001312795365075836505977658005979996185),(261,4686036011203685048382),(262,14020088509750731038780),(263,11806425149670295044137),(264,136902151184436),(265,102266259734690),(269,92364815802408),(271,111225344864159680141066285),(274,8154424756458767228981),(275,1080987620459790493),(279,1135039063399170237),(283,13208337187766832455727),(284,8620910540316525224013882622099503),(285,14093884496541143916583),(286,123708817088660),(287,1153045214363123871),(288,126035018222850515277357075),(290,123156577591336),(291,15089999660526313381934),(293,131957436235919),(294,63478344906699133715565043604680835127),(296,11806488200064071442464),(301,139103723774005),(305,96718751551107551914565649),(307,277330607474187983474303238160),(310,869296994543485073),(311,21103644608692608973194863281422131204),(312,72845455265533977341075596),(313,2535581002713029497046704324870164),(314,1139528366891671624),(315,314468810017930061362114166815),(316,7647018130938571280943393435738153),(317,77378373745326615426211985),(320,14020088509751603200051),(321,2576123542324171682465285062926344),(322,314474553079777608646191734809),(323,89464975227449398050234376),(324,26296534923593984560586777),(329,1080987620258488521),(330,37782141889190203077427231),(331,2576175535806817837663254319800352),(332,1387141674136010772),(336,314474553079777614144219635737),(337,1693422187489140777),(338,103916265185332),(340,38388006751547119590703126),(341,103366442385460),(342,103366442254388),(343,101166076821556),(344,103365100077108),(345,846777896022474804),(347,113945095885355379990126633),(351,2576175538829575279709225532833823),(354,7674750865950549016711),(355,101717107875892),(356,136901614297140),(360,106115288604724),(361,103366442131508),(362,25922866899263337667008509593115631638),(364,864792845495894069),(365,1116994424628641845),(367,1116998273120665653),(369,963856087936049173),(370,1139547610023706843),(371,38388006967746290789048373),(377,517249969260299925194123394567616422330397),(386,126035128867268016761905172),(387,140204712927451),(388,106115557187636),(389,869298643609600157),(390,1139516821281816738),(391,851275997957562420),(392,21104030014091578127881686828857090070),(393,9445872497402972487837),(396,1052319155776092840265718882345),(397,1153060609539448884),(398,120960641343513),(399,101166680875060),(401,139100905775156),(403,1445725306757038142),(414,144295676237479092629783422816950273032236),(419,4686031507602916499503),(420,262462633466165444101101944862),(421,1139547059999326328),(423,20771337607270500553677534112361201693),(427,309521584107501461300740268052),(429,860288145685758111),(431,309521584107501461300270309401),(432,314473344264642967556124303385),(435,517290344743235863483545615603144143151137),(436,15100780596),(439,14020520860264170283068),(440,309519165997544756919495245870),(441,38388006706510022328950809),(442,12281626648),(443,11602063207603230047492104238926142863872901759005),(446,1008923972396122137),(447,1711436585125765173),(448,7121298999747529670705),(449,2576175541247426918920890756620310),(450,314473344264683521396938883134),(451,139104395993276),(453,519972560685190730473846523740230540312606),(454,124826276857168573564903465),(456,13208440776058102145091),(457,96718751479049958212427805),(458,15100780691),(459,887298196832829572),(462,1085495067304075400),(463,1013431975908974737),(464,68177841807384),(467,1148541613997547677),(469,1013432526134952133),(471,13208377720165357969481),(475,12027664488512367419398),(476,12027736546106405347334),(480,138546787303478),(482,8523409190180356620313),(483,1646613),(484,8486484173537817460935),(487,1396198901304148006),(493,113945944534685604750417968),(495,314471831225602389870454767636),(497,1567320846489067548),(498,93998668456996079970009126),(499,15053020595190753755202),(503,702630265440608280),(506,115154243070420634778779670),(508,123159731503158),(509,19647332212729982784610326),(510,933444573054567718107344601165),(513,126034501605920164077404172),(514,15053034108739421585474),(516,9408960997608909955229),(518,2576138386119663353243921593606166),(520,1035950524204638342),(523,11363487112520941248532),(524,13577312602189103489072),(525,13577312604388730724400),(529,2150098845719558045365482201071620),(533,1148541614937350301),(538,12027736547755672788998),(541,338956798379220757368413064505042571534368),(543,15385147560757058314260),(545,1153045214430617760),(565,1801489334743490578),(570,1139537163924217958),(572,7748766872050962707996279720042534),(588,15101100189),(590,38388007003777839204311069),(592,15101288649),(600,68177841807427),(603,93091900341310668878880788),(604,633902377990565719612000018577),(607,1139531116677685405),(612,77380107905922524633079953),(617,11363757328498919055401),(620,1135039063063666884),(623,1135039063063797961),(626,122407650373614628820762655),(634,11363757335096324431892),(636,2576145825245948874594892160344089),(643,314473646274736963220765335593),(645,140202430685341),(646,314470925933356883127793164305),(648,37781330218940160975093792),(649,1139533865389334624),(651,136903559987286),(652,1139532216121892960),(654,1720444884026400827),(655,1139543211977179324),(656,16980385988),(657,309521584107501446456527814685),(663,864777999537676313),(665,9445872513346830794804),(680,96718677692073663508422681),(693,1153054010859167904),(696,117655865139286),(697,1117010363385913369),(710,1013428127618293917),(713,11363739315200122454036),(715,8302034753246343700625),(716,14093884498193834369118),(720,33853944816841031409844268),(721,4575283464424686731308),(723,314474552821352054828417941533),(725,109957673050136),(727,1121528813467541688),(731,108203030288100962167283753),(732,109962438058024),(736,172884214037719771400932070998304895778876),(739,900819986871140377),(743,8855437072708851196061),(755,4686036011203080994878),(757,963880277930328089),(759,869298643609600052),(761,1153045214564720797),(792,37783470270965980770877486),(794,1720444884026376251),(796,9298240004617022259396),(799,1711436585126035516),(801,20771641885506934479092479140827562013),(809,11806208975238779346969),(811,2576145827362085644315750748782624),(815,1445725307562344510),(817,89464680084040121072164881),(839,1751936540138848260),(840,11437553313091718209561),(841,1787965337157812228),(842,277331515939624790701357154348),(843,1751958533056086060),(844,3318039),(845,1842008532686258180),(846,117659019452456),(848,309521582115032403515944443929),(849,1769972931565568044),(851,3547445),(853,1148554809277931677),(855,896305396288897076),(859,999917328065093779),(862,3514649),(863,3547417),(864,16980385993),(865,103366442246196),(866,557136191579524261211475681320),(867,1121506265894813760),(868,1720444885033402430),(870,3252517),(871,138555177050236),(872,3186983),(874,3252519),(877,3481897),(879,3547433),(880,108202919607636519910367311),(881,1787978535861379090),(882,1783483730447679532),(883,1441187618040832017),(884,1819512527466643500),(885,1842030525603495980),(886,15385134060406556999730),(887,109957673050184),(891,37783433354930146722947097),(894,419247152002633912475140212974033521770502),(895,100615985537171),(897,38388006882151508784439321),(900,1153045213423935648),(901,41875712499085481434906002851697655968),(902,756640474210770975),(903,257511175503540295367743766536),(908,3547457),(909,3252551),(911,3285353),(912,3318087),(914,869299743725289634),(915,15938536382617843548210),(916,11364077118707749789746),(917,111225861386506744732450857),(918,3318097),(919,3318109),(920,314474553374984092509960724574),(921,14020097521897922011165),(922,123708548292741),(923,131951194325124),(924,900800198816596040),(925,3383639),(927,103669226418631032005124134),(928,3514711),(930,13909417049207180025878),(932,38385793119740276307787798),(938,7084306410963871440936),(939,1117015866312949785),(940,963850593599782998),(943,3449191),(944,3481959),(949,11806425149670295044141),(950,38387711734251827593969696),(951,96716463925156080141918229),(952,38388006945207401125765145),(953,11806479219254303899693),(955,172884213875445638383925584918761343156265),(956,3481969),(957,80273342496792),(958,7379346187416942944281),(959,111225640025578959729721392),(960,1008886589873487968),(961,139101174472756),(962,636377956280470972875318091816),(963,36574286156377732552196128),(964,136352864329753),(967,117661166739542),(968,16980385940),(971,314473646385417427662821318694),(972,1117012568181407864),(973,1139543211977195725),(974,1802441),(975,11437373174605322534943),(980,12618018854463328534550),(984,9408852910117939150934),(987,136900472741928),(988,1153060607929049303),(989,122060220211335),(990,72241878047169870420320452),(993,9187235201276195315735),(994,16980385975),(995,37782510824075525559132180),(997,1445725307763671102),(1000,14905541226988472623148),(1001,1121528813466910816),(1003,113945095885355379520225302),(1004,314474553079777631738687561757),(1007,36573843258872980180303901),(1010,1135017065582632985),(1020,124826276857169123924820030),(1025,5829873724570430832665),(1028,1135024762164027417),(1031,7261830578286269596025549368918022),(1032,4464580473187998277652),(1037,13208422760010325221414),(1040,257511175503508768520681955336),(1042,136905372737720),(1043,11437445226701668032534),(1045,138546787590241),(1047,1139534415144861768),(1048,86867928686625),(1054,13208337187768711503919),(1055,945897415875457571913156132911),(1057,1843405),(1059,138555176222816),(1061,38388006895683748747452445),(1062,11806488200064608370720),(1064,36574286156377732686512160),(1067,314473344264642967556929617951),(1068,657599221734514761),(1069,68177841971287),(1070,109960826789897),(1071,136902620463176),(1074,68010157743385838343037070),(1076,1646685),(1077,93695551441256352915464217),(1078,1693419988130340967),(1079,96718677764131257546350633),(1080,139646433239127),(1081,886458763938104537795170590758),(1082,1117016417478754424),(1083,911162256773433676025727131685),(1085,1085491218744877213),(1086,96725429056282854917644313),(1088,933476914550401066389675089940),(1092,1396180210076278806),(1093,1144024264971313177),(1098,869283245211238428),(1103,38388006751547119590645782),(1104,18112881600840249774432616872984059948),(1105,1008916273532829721),(1106,633885753526367346576318513168),(1108,7121271975399778410631),(1109,19647258425752038678978582),(1111,136904298799228),(1112,6004187518583481351833409825325064),(1113,963857185367072791),(1114,1153060607593291828),(1115,1135044009657335833),(1116,13490167941),(1119,9445818456959444811983),(1124,101165606936628),(1125,9298023796647515365416),(1136,113945944534689999508381741),(1137,900825484429361177),(1140,14765596693),(1143,13489971252),(1145,14647012062339038109700),(1147,11806425149670160670752),(1148,869296436532379672),(1149,14093884491596093415511),(1150,419247152002633912475140212972383449022470),(1151,3023129),(1152,963880284305489945),(1154,1396149973036507155),(1156,1116972980930379896),(1157,136353804779545),(1158,38387453448309597328900127),(1159,1080990367828877417),(1160,1080973869248602137),(1165,9334903781686459678748),(1180,14610298723676822274079),(1190,846777895552704564),(1193,108202919607636518030991401),(1194,139100570230836),(1195,139104932601908),(1197,828762940978290711),(1199,136901614182452),(1203,131951932645510),(1204,19647258425752038611853334),(1205,76473708738601342357446709),(1206,1720444885033271358),(1208,1013431975908999325),(1209,9298240004618364420253),(1210,3383607),(1211,3416445),(1213,14093884496544566927422),(1214,140754468872412),(1215,945894393560854487196821340198),(1217,1396149973036736534),(1218,114852565098911132782436397),(1219,3383679),(1220,1139466786656657432),(1222,136905371926600),(1223,15570346036),(1225,1157564209166024768),(1226,1157562001754161216),(1227,117661166936089),(1228,9150310206077084893214),(1229,14765154356),(1230,702644564997996597),(1231,2150173131189928875084353894891550),(1233,1153058407294894249),(1234,13154541620),(1236,120409677684789),(1237,833231906056503320),(1238,14765629641),(1240,15237582629113283747895),(1241,81922609283096),(1242,11806488200064943972400),(1243,85771907293237),(1244,2576128491667288936085707345477676),(1245,2629943),(1246,1153058409979388088),(1247,12349120564),(1248,117661166936150),(1249,11437373174605322436639),(1251,16711139414),(1252,72846562326919316090921136),(1253,131956228079773),(1255,7464521013068716198425680304275521),(1256,9408852893621573304462),(1257,16979828883),(1258,3416373),(1259,1724914395571945504),(1260,1873531533537984534),(1261,3449209),(1262,108202698242201285109932073),(1264,15101173961),(1265,118208775258152),(1266,3383655),(1269,36572293687334791498874900),(1270,1135039063063625924),(1273,11400650854583918886972),(1274,309521886338902304169849552916),(1276,1646740),(1277,92365486620697),(1278,761877),(1279,14020520895449146540148),(1280,1212549),(1281,2576175539735826751410799137669158),(1282,1387137825576951828),(1285,93091568047714663261249556),(1286,38385793119740276106379296),(1290,11437553318590417354774),(1291,15570903204),(1294,1044952772300685384),(1295,38387896201690914952200230),(1300,10957874947021486030896),(1301,11363716799950899028004),(1302,15385147574505182167100),(1303,1396149973036736550),(1304,11437553318590417379350),(1305,314473646274561299195126587417),(1306,11437553318590417379366),(1307,136903559659574),(1308,14020097521899197399100),(1309,16710549528),(1310,1724914395572043808),(1313,314473646274736963220564008998),(1314,309521886338974364513270726688),(1315,93696436884977388666396697),(1319,3547447),(1321,8043748802220925706402),(1322,122060488827037),(1323,93695551328666361425813529),(1328,1396146124611698710),(1329,15570600069),(1332,8117414157133750182035),(1333,1153045214429585441),(1334,716158662482231443),(1335,869283245211238424),(1337,14020088513050473570349),(1340,287228385538451353318900047892),(1342,8302025743298779676831),(1343,1720444884026351671),(1344,8302025743298712887456),(1345,8560226109437798293637),(1346,11806479192864883712025),(1347,123158724870231),(1348,14093884498192089227295),(1351,21761550277852453192908804),(1353,14093884496544566927454),(1355,3137895),(1356,136903157948614),(1359,12617996332615759978518),(1360,1008926177124515936),(1361,14698111124),(1362,1013431426019033128),(1366,9445818456959444705440),(1367,9445746393866707402911),(1368,9445818456958974943392),(1373,139104932864188),(1374,1035937873579024425),(1376,11363739317949035880468),(1377,1135044011402993865),(1380,38387564200847577683779625),(1383,756683909819277361),(1385,1080943078694789144),(1386,136352864600151),(1387,8855337954475728314409),(1388,1153045214429700129),(1389,9298059818841827450941),(1390,38388006850631808615448607),(1391,15100780692),(1392,1080973869852729385),(1393,16980222153),(1396,11437373169107428777991),(1398,9150553421901131186296),(1399,13577871053491706593360),(1400,309521584107501446457467330589),(1401,11437260579116744433689),(1402,999917328266420359),(1403,14020088509750529458235),(1404,1720444884831576111),(1405,8301967182756440096913),(1406,4686022490505305563183),(1407,62870046294216368882516103),(1408,11806488233050628382752),(1409,122060220710935),(1410,118207567093831),(1411,118203875909655),(1412,262472305979671133941301526556),(1416,33854018585804027250196524),(1419,8191322755910046236806),(1420,11806479192864413949969),(1421,1080990367828746281),(1422,74961333834901890245099640),(1423,255035295425001063863829135382),(1426,122060219670551),(1428,314474553190408538990576066592),(1429,2941239),(1434,72846082454832482526281868),(1440,2109625634075198725154377962881032),(1441,111225861422538290866479152),(1443,1720444885033402462),(1446,1117002666804518937),(1447,136352864411673),(1448,123708548292756),(1449,7261909808262209505806627541467208),(1451,9445746393866841890961),(1454,1121528813937238200),(1455,1121528811856863416),(1462,139103322194126),(1463,14093884491596093440062),(1464,968384431474663519),(1469,1035925232349929606),(1471,1720444885033148487),(1474,999917328669073543),(1475,1000352269977598010409617891360),(1476,9187491980684071280797),(1477,1802373),(1479,11806208971389683367967),(1481,6845808707),(1485,9445818456959444811977),(1486,129755862343844),(1488,14765236357),(1489,1013398437381013534),(1491,35365138975855109248172054),(1492,1400689311288770622),(1496,14093884496544566591535),(1499,7010591510957722427527),(1500,11437553313092724842521),(1502,11437445230550093045801),(1503,13208765033582005379170),(1504,14093884498193834369086),(1505,129757942980772),(1506,14429438019),(1507,9150409306713055330424),(1508,16980385925),(1509,314474553079782138635239276582),(1514,9150598490336890331256),(1516,14093884496544365289527),(1517,9150598493085333971064),(1518,19647332235249081641074710),(1519,14093884498192558989367),(1520,1720444884026376243),(1523,85768417058849),(1527,70126184003803232857030790),(1528,120959769223315),(1529,6247705149968904236928393518678020),(1530,314470018906806646047871598609),(1531,115457101755155197461012511),(1537,13245334262553636167702),(1538,936859236700815369),(1540,38386863053417298511839264),(1541,8264843959344669401113),(1542,140754468577437),(1543,16710942744),(1545,314470925933343354736255344681),(1546,9445872500151751557277),(1549,139104932864184),(1552,16711139352),(1553,7261417109033268289162141384499241),(1554,936859236565573641),(1555,8855446054064213532768),(1557,8302025738900263403679),(1559,11437661439067005837365),(1561,1139532215585407016),(1563,287221736446443472858439221268),(1564,15503794340),(1565,262463237855265752723526688774),(1566,13422764119),(1567,123157584216160),(1568,111225344864161882050240585),(1569,16980336836),(1571,86867257516055),(1573,11363716799951167463444),(1575,12281905176),(1579,93091900341310668878880793),(1580,140754468872417),(1583,16979533911),(1587,8265123243003834048608),(1593,1080990362527146008),(1595,16980336841),(1597,13208337187766362595375),(1598,1044949476249731207),(1601,13208949690512576405571),(1602,16980517089),(1603,13422567511),(1604,9371765736939972976680),(1606,7181353014),(1609,1013430326641557663),(1614,136351723749462),(1616,14093884496544566468639),(1618,314474552304843223513463783446),(1619,21104029996757999467943174895263260718),(1621,11806479192865823432752),(1622,4686036011203483729982),(1623,269902968640626434001976442908),(1632,314470925933343350887830331423),(1635,7379355228705555161113),(1640,1153045214363574432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c446784871939 0xc0c39987a50d4e 0x2594018881f0172 0x11c00887fd00a2) (w 0x432018c79d12c6 0x98406885dd11fe 0x1f5424085b300be 0x113c21389471132)) (q (w 0x154c2b685810872 0xeec4b283dd07b2 0x1e74057834b0c2e 0x1ec4ae83a313f2) (w 0xc400580350ffa 0x2e3fe80470ae6 0xc627384ef1611 0x91434e81e50b71))) (q (q (w 0x11e3048a0a806b 0x201a028c03513c5 0x221451982e706d2 0x52444387e30c26) (w 0x183c44985b30c5a 0x2262048c0351132 0x223204bc0350c26 0x223c5cd809b8436)) (q (w 0xd444c867f00a2 0x184c16a88848157 0x14ac0c287e30f86 0x128c55284c508a2) (w 0x24444b867f0156 0x1444478149110e 0x2232048c0351132 0xbe41b440db8916)))) (q (q (q (w 0x52444380911196 0x24631b80351132 0x482085c2930135 0x24601a88990122) (w 0xb94055810b0a49 0x24436786750986 0xd444c8051111e 0x149414980da8123)) (q (w 0xd444c867505ca 0x223a055c051111e 0x2272085c05101b6 0x232c29282a10cd2) (w 0x183c449859708c2 0x44644d8149110e 0x4445678add0241 0x225c055889b0216))) (q (q (w 0x1444478149110e 0x24441480351132 0x2e6c06d40ab82ae 0x14444780ab0cfe) (w 0x2ae3f180351132 0x1d54465845d0d89 0xcec486836b159e 0x223c54487b30e32)) (q (w 0x524443889b00a2 0x225c38680351132 0x19a433f8785113a 0x2ac29385290cea) (w 0xd444c8149110e 0x28f2055c0911052 0x484085ca890676 0x574028888f1196))))) (q (q (q (q (w 0x52444384c5100e 0x130c44d80351132 0x24604888290156 0x24444889fb0fc5) (w 0x2244149804a8123 0x25c442848709f2 0x183462187e3113a 0x224c424857d0746)) (q (w 0x223c0a488870c1e 0x174404884d700a2 0x223c04d80351132 0x10cc2f4409780a2) (w 0x16944be8c33084e 0x225c33980910aee 0x25e01a8899012e 0x36a04dc10914f1))) (q (q (w 0x2ae028888f00f6 0xeb444684611531 0x98c188848b0f7e 0x221c4428c8901be) (w 0x2244028888f0292 0x16643d987190f6e 0x22643078893113a 0x226c04884d7006a)) (q (w 0x2ac44b8613012e 0x18343f180351132 0x72a01ac0351132 0xbac62540518086) (w 0x25e10a8a2a8123 0x1a542d084210a39 0x139c27783e68157 0x17ec38e8b5281b7)))) (q (q (q (w 0x44631a865d0d46 0x48657c82311035 0xfe517803f1305 0x4b6261867d1169) (w 0x1b041bc8c1b1215 0x4d455d890a826b 0x110c36084fb026b 0x4d209cc67d0986)) (q (w 0x267424041358d82 0x109409a8bc90277 0x110c0c681390a4a 0x130c238867d0986) (w 0x110c1bc8aba826b 0x4e6261867d1836 0x149423884250275 0x1fc427d8bc90be6))) (q (q (w 0x4d409c87fd18be 0x2db209ac67d0986 0x4d433e81398f72 0x4ee3608c5f1382) (w 0x4fe49780a71835 0x52609a83ed16d9 0x4ec09f86c115a9 0x20046608988829b)) (q (w 0x20d20aac7fb0fba 0x57c48b89231982 0x135c01a81550916 0x183416b8379047e) (w 0x193c0a68c1b05ca 0x4fc12d8149013a 0x321409a86c10cfa 0x19f409c813b0986)))))) (q (q (q (q (q (w 0x265c09f409d826a 0x4b209ac6c10fe2 0x17d44d8412d813a 0x8ec51741398e22) (w 0x4ee1a18975130e 0xc3c4a682d31211 0xb1c5db887903a2 0x2f1c06381ac827f)) (q (w 0xbe447b413f827e 0x5263f487fb0ffe 0x26e20a6c61d18e5 0x16641fe851d0672) (w 0x1e2c4c385b31782 0x18b43c68977130a 0x55430e87f482ab 0x1fac2e8814d0c46))) (q (q (w 0x181c3f488010fee 0x56603d8c3c829b 0x317c3ff814d0ff6 0x58e03d87ee829b) (w 0x123c3f7416f8ab6 0x5de0a6837482e3 0x27944c3881b12f5 0x5c43fe41ad8b66)) (q (w 0x7162d6864c836f 0x19dc3fe8c5f06e9 0x1f841868725038a 0x1ec0b841c586a2) (w 0x13b41ba41d18ffa 0x1744019855b0bce 0x184c3fe87f51002 0x1fec639820683d3)))) (q (q (q (w 0x1fd430987fd03d2 0x1f740e287ff0c3a 0xd54400832906a6 0x2e742238aee83d3) (w 0x123c13d87ef0f6a 0x1de43108c730d0e 0x1fcc270896d0f5e 0x20043fd85b30ffe)) (q (w 0xb2c0d58c4f0fea 0x624309870a8357 0xb3415187fc8313 0x14343da826d0312) (w 0x1f843fd81ab006a 0x1eb44ed884b0fb6 0x1ffc3f984e112da 0x7420c4c8010fea))) (q (q (w 0x1f6c18581890c26 0x7a43f984e11096 0xd4419481b50c3a 0x20043f08725069a) (w 0x1ffc1a987dd06aa 0x62632a8177038a 0x6240d5c6191001 0x6d64fe863c8313)) (q (w 0x11a0e2c60715e1 0x1b5a0e8c28b0172 0x40c60141e9835a 0x1b5c40d884d1162) (w 0x16cc0d685070e22 0x249c496855904be 0x77419a87f10c1e 0x7b603d85ea8207))))) (q (q (q (q (w 0x7c664289250fe2 0x1fc20fec1af0069 0x28dc33b831b00ba 0x40e08189c680bb) (w 0x7c430789270386 0x230c02e88db006a 0x268c2f542078c26 0x81c4af8c1b124a)) (q (w 0x6bc15542158fe2 0x14e210dc20712be 0x86c32281af0afe 0x1fc20d7c207042a) (w 0x89423742158922 0x24940bc843b0746 0x17446d891300fe 0x81c3068933035e))) (q (q (w 0x28dc0f8892d0fe2 0x28da103c21500ff 0x17403f820702fa 0x24b43068933035e) (w 0x183c49387f103e2 0x1fe1a285e680bb 0x27720bec2010069 0x17f451641af9656)) (q (w 0xdac5ee87130bf2 0x15640e182be8403 0x85603d8914840f 0x15642cc8a9712a5) (w 0x13a419e421b8b66 0x25dc0da81308447 0xd20dac60b13aa 0x12ac31f42258afe)))) (q (q (q (w 0x125410a42298606 0x143c2848aa08457 0x2b8c03e8af50463 0x294a11dc5130c12) (w 0x7ce1e18ae303e6 0x90e5ec84211621 0x2ec20f8c1f11259 0x940524245868e)) (q (w 0x155c2b08946804b 0x5ac0ae87dc814b 0x92440187da8493 0x20e40b087f28493) (w 0x302c3f942559062 0x5343f8425b97ce 0x4cc22e8afe829b 0x12457d814b002a))) (q (q (w 0x4ce04681190582 0x1f3a0a5c31f06b5 0x1fca136c7b502f2 0xdf20bdc17502f6) (w 0x187c1b1814d02f2 0x313a13dc61906d2 0xa8613d8c3f02f2 0x117423082270011)) (q (w 0x2040168b3508a6 0x2f1a004c08f018e 0x1ff2016c6131192 0x184c040c84102c2) (w 0x1f52016c27b005a 0x313c13d81750c26 0x9ec627408f84f6 0x2f6c0428afe818f))))))) (q (q (q (q (q (q (w 0x20c1ad814f01ee 0x20e2328879011a 0x46413880850f31 0xb0c57d813f033a) (w 0x21604184650c3a 0xc3c0d9894d1211 0x2140a7c35d06b6 0x53a041c8790106)) (q (w 0x24484408590f2 0x4fc0ce8b7b14da 0x304042861d0586 0x28415640098106) (w 0x52c16180f70266 0x24046886517aa 0x584309884110f2 0xa84016808f018e))) (q (q (w 0x1ff2004c15704f6 0x2052016c81f02d6 0x5340b58083891a 0xd8c309861f005a) (w 0x2052004c0090c32 0x187c041408598be 0x24164802d02d6 0xd8c30c81768107)) (q (w 0x24164802d0106 0xb240bb87fc8107 0x2361b186190012 0x24d2047c3690105) (w 0x24ec2d980a18c3a 0x245411d893e8183 0x31e24a82a30c46 0x267a099c3230c99)))) (q (q (q (w 0xce41b2820d1372 0x167c6568b4707b6 0xffc099893f0c0e 0x166c060851d139e) (w 0x24dc47a80830282 0x25dc12f83630d1a 0x1de43c589870f1a 0x24ec61380c70f26)) (q (w 0xb2449e86191282 0xd40468179011e 0x282041c009058e 0x1e4c3bc80831686) (w 0x24ec613825f018e 0x18644a082c7006a 0x24164808f127a 0x24f2041c08d02f2))) (q (q (w 0x2404782c90456 0x26041808d02f2 0x2412a83690491 0x25040f289228013) (w 0x23624984950107 0x230a047c4930455 0x122c39c40a198be 0x24240f28cc68183)) (q (w 0x31e1cb87e10c22 0x1f8406380c10eb1 0x1e02063c3970036 0x1ce43f080c70922) (w 0x1e0200dc3970036 0x161c01a40c7890e 0x4fe22f82928267 0x2e120a5c4fd0f61))))) (q (q (q (q (w 0x3cc075414d8a1e 0x3ce27f823081d7 0x56a0a7c17b04d9 0x1ec561415b8b2a) (w 0x5ee2ac85b682ef 0x2e3a0cec59103ad 0x62c25c41b382c2 0x75e0ae81e28317)) (q (w 0x452090c2350241 0xbe418241158b76 0x266232809883c7 0x642113c81b08f1) (w 0x182c44041918346 0x86610c88a08347 0xd2115c5850069 0x9a401a41a98352))) (q (q (w 0x8d613e80348463 0xd211dc5890069 0x15bc01a42698af6 0x9c62c0803484db) (w 0xd213dc5750069 0xb5c01a427d859e 0xa8616580348527 0xd2153c2d10069)) (q (w 0x9ac01a427f84fe 0x1d603a803484d7 0xd2037c06f0069 0x1b401a406980d2) (w 0x74e0e9803480db 0xd20d8c1b10069 0x75401a407380e6 0xafe4af803483ab)))) (q (q (q (w 0xd20fcc1f90069 0x7ec01a41f783ee 0x6e60ee81b8806b 0x162a0fdc1dd05b9) (w 0x77403b42c183ba 0xb0e0ee82de80ef 0xb62163c1dd05b5 0x126406741dd83ba)) (q (w 0x1ec39c40cf88e6 0x14ec11681b88593 0x216416441b98a6e 0x1844484422d8e6e) (w 0x33a165c22d0593 0x124c16440cf8036 0xb263bd80cf0f02 0x31a166c1f50691))) (q (q (w 0xb243ac877b019e 0x1dc2088098818f 0xafc1f087bd07ae 0x6c2c185af08be) (w 0x1cdc33f860f018e 0x1de243877a8037 0x1dc3c0801b0181 0x6e48484770ef6)) (q (w 0x6e00d82cb0eb1 0x6a03bcaf904cd 0x104086401b845a 0x30625283708133) (w 0xff41a28c8d03b1 0x25dc2d9820b0b32 0x188c3c589870f1a 0x2efc24040c78c5a)))))) (q (q (q (q (q (w 0x34426b85fb019f 0xd144c183850cba 0x261c4f28795149e 0x16cc30486230f16) (w 0x8b617a876a83b3 0x237a133c7c50fcd 0xa3c14f42c9878a 0x76449a42cb8166)) (q (w 0x250430d88c51072 0x6c30b861f029a 0x17443ce80711396 0x249424a89151172) (w 0x18e2038c493091a 0x174403885530746 0x18dc2498495122a 0x23bc4d2878080e3))) (q (q (w 0x123430b8924859f 0xace17482b285a3 0x30da168c2d10fe5 0x183449e42d38666) (w 0x184449e42d185a2 0x19412f8b4085ab 0x18241ab42d78aae 0x9b40d88a6285b3)) (q (w 0x9b630d89348363 0x1ec49d42db8aaa 0x24f424a891505bb 0xb86434835e85bf) (w 0xb962388b8b1339 0xe8c2be84d90095 0x122c308892485d7 0x18dc1758915060b)))) (q (q (q (w 0x2802185c8670ba2 0x1e0c29940cd819a 0x844185893f132a 0xc140af430b91ba) (w 0x20e2185c8dd0616 0x27fc156430d80fe 0x3cc186430f88e2 0x3b43c0430d89ae)) (q (w 0xb7a188caf50902 0x2f8457942df8616 0x1e543c58a4f130e 0x2ea44444315868a) (w 0x36418a86230bea 0x2a8c6334315868a 0xb3c1dd86af015a 0x219c57a83110f02))) (q (q (w 0x181c39840ad91de 0x135c0798ae3127e 0x249418a8839015a 0x16cc24a8915091a) (w 0x2b62aa82d11282 0x123449282df07f2 0x2492167c30b127a 0x24f424682df8c36)) (q (w 0xb3e16789350c1e 0x173c3538c57102d 0x188c18688390f2a 0x11dc47a8555018e) (w 0xfe4136893b0c12 0xc2e1f682d11282 0xb541858c77127d 0x272a185c07b059e))))) (q (q (q (q (w 0xd7a038c0710776 0x128c038881705b6 0x1c63ce893b0c16 0x9c41ee42db85aa) (w 0x11cc15d802f0386 0x293c24083a501a2 0x20e43ca80f30622 0x155414581d90c46)) (q (w 0x186c30f8935118a 0x294c308893d0c12 0xc2c16d893f15c6 0x2504433807b1276) (w 0x18aa017c2cf05a2 0x6e44f682931326 0x11bc29b8037081e 0xe8c2be89f90a76))) (q (q (w 0x24f40af85d1059e 0xf340178925091a 0xc1449e402f91ba 0xbc01bc915092a) (w 0x12040268152805f 0x54e0d78bbc809b 0x1fe2017c02f0fe5 0x6be4c38b6f160a)) (q (w 0x1fca167c1b50e01 0x97c58f42db806e 0xba40fe82aa860b 0x1a2c4aa8817081a) (w 0xc1415f823b0c56 0x24ec2d9833506c6 0xb444a0860f126a 0x184c46280df005e)))) (q (q (q (w 0x18aa182c7f305b6 0xafc11d89550d16 0x70c40d85068617 0xc1412d830b0ab2) (w 0x250449d85b31806 0x183c49a836305a2 0x184c46280df005e 0x249403d87f305b6)) (q (w 0xb72182c61105b6 0xc1449e82db015a 0x187c462826d0fe6 0xc1449e848d124a) (w 0x3cc18840ad8fe6 0x12fc571813d14a6 0x95412d889f127e 0xb444a08867020a))) (q (q (w 0x4f63f980ad005e 0x205c12ac4d10f39 0x1204068825b87f6 0x250419a886703e6) (w 0x4f4056802f05a2 0x20e406c825a83e7 0xcd457181f301e6 0x2b401782d11282)) (q (w 0x1c2079c13d0fe6 0xb54079893f011e 0x1972038c7f3015a 0x1c41fc408f93ae) (w 0x3ce2468c3e80e3 0x1fcc038813d924a 0x1f3c22c8aa083e7 0xf844d48263077e)))))))) (q (q (q (q (q (q (q (w 0xe8c49d8bef07ba 0x24f4307807b0afa 0x291c4ba8711091a 0xb444a081f3118a) (w 0x1fcc0388925005e 0xde3f98037015a 0xcd41ef810117b9 0x3e440b40718516)) (q (w 0xbc17c82f7127e 0x20440f08074815b 0x4240a789eb0e92 0xe8c0568071020a) (w 0xdc3f9807d0c12 0x250419a8611127a 0x1c61fc802f05a2 0x1c448a84950fe5))) (q (q (w 0x2082038c611127a 0x70c2ae87cf029e 0x125448a806d00d6 0x187c46283350fe6) (w 0x24f4038861b126a 0xbc16889410c22 0x79a035c03700aa 0x1c612f855903d2)) (q (w 0xb72056c06b0279 0x231419a81c300e2 0x1541688941015a 0x122c48a802f006e) (w 0x123449e860f126a 0x1c63f9806b124a 0x249401b8075150d 0xbaa056c07100d6)))) (q (q (q (w 0x24f448a82a900f6 0x53c246848b01be 0x249401788670fe6 0x2b4168894100d6) (w 0x191c31540f98c6e 0xfec15f86c31336 0x8ec3c089d3102e 0x37c48a806d00e6)) (q (w 0x24f43f9814f0916 0xcd407c893f18be 0x1ac4928037005e 0x2b403882d11282) (w 0x249407987f2805f 0xbe01788c500d6 0x164a01bc5571795 0x312a013c029004e))) (q (q (w 0x6741fe402985e2 0x84c0d4817c80e3 0x21ca024c1d30092 0x27943ca8a4f0386) (w 0x13ec45f40ad8f16 0x4b43e288c081e7 0xadc0e680ac81f3 0x2b63ca8a4f068a)) (q (w 0x7e203cc1d300f1 0x3c00d40498092 0x15ac007c019002a 0x8fc558800e802b) (w 0x5200cc187155e 0x3a00acab119a2 0x4fa080c23f0a06 0x4162958529096a))))) (q (q (q (q (w 0x41428084f7001d 0x7243eb41098e12 0x1ffa071c3b301c6 0x31ec101413d84ce) (w 0x1fba0a7c029053a 0x1f7a0cec7fb0ac2 0x106c22441a982ba 0x78624a88c0839b)) (q (w 0x1f6c004825f0a45 0x158c3f387ff0fd2 0x43e20f810e8013 0x176a0d9c25f0365) (w 0xed42a382410c62 0x11a40e7847f0a8a 0x10c54f41cf800a 0x10e05f8693053a))) (q (q (w 0x7e000801f0df9 0x10e36a81cf0085 0x2fe21a810f0771 0x11fc275807109c9) (w 0x91c3748723017e 0x180c0de81c30382 0x3943cf89c30bfa 0x1e2c39d8795149e)) (q (w 0x1c617687930ef2 0x82205fc2f115ed 0xcac3538a4f05f2 0xbe40ef410f8662) (w 0x1a40378736837b 0x1be25d800e80d3 0x7060fe82690069 0x6a0e7c0ed0035)))) (q (q (q (w 0x3600b800d0026 0x5c2009cba10e6d 0x124c03540178926 0x5c64798a6080d7) (w 0x1fba087c10f0379 0xb2a0dec7ff15c6 0x2f6464641df834a 0x17720f4c5950b22)) (q (w 0x7ce19486590702 0x1ed2020c04101d1 0x2c5a7407580ea 0x84e30887fd0413) (w 0xbdc14580d912d1 0x28cc2fa83de8483 0x4e41ef424785ee 0x22aa09cc2f70726))) (q (q (w 0x1f2c2a8425b81b2 0x99c05d826e84cf 0xbe419a83df0552 0x96a133c1790c16) (w 0x6d43d5425b8516 0x9be30b892284db 0xeaa15bc1c31469 0x30bc0d742cb89f6)) (q (w 0xdaa168c33512ea 0x117400742d58cbe 0xb2c23742db88a6 0x19e409b80148597) (w 0xc216ec791070e 0xcec3b882d50802 0x241c4a888410102 0xc631682f90ffa)))))) (q (q (q (q (q (w 0x2592176c61b128d 0x12fc00e42f18c2e 0x760ab808114fa 0x1c4413187d5170e) (w 0x187c46782d1066a 0x1cbc30d80a5128e 0xb741f1896512ba 0x254425186370c2e)) (q (w 0x79448f87fd0246 0x2063088213127a 0x116c2288a550f31 0x48c01884ff0b1a) (w 0x2044b18213127a 0x6d404940318c22 0x13243ea819b0e26 0x18b4018895d0d12))) (q (q (w 0x1ff41b184a30caa 0x258c17c8213127a 0x184417886110102 0xcec3b681988063) (w 0x13f427f89651082 0x2e401682f709ae 0x24a040c81f0ffa 0x3a0cdc9510b4e)) (q (w 0x19e43cd87b901e6 0x207c016819a860b 0xbc430880310337 0xc4040830512c6) (w 0x128c3088213127a 0x251c2d982468103 0xb430f861b119e 0x84e40f87fd0172)))) (q (q (q (w 0x1844040895d0062 0x18aa018c61105e2 0x206340822b0526 0x1992092c1c30249) (w 0x82449e42478496 0x92e30882098ffa 0xc2e09687c5119d 0x251c54082851331)) (q (w 0x186c24088cf162e 0x11c4172861f136e 0x7943fe85150946 0xc4473830b12c6) (w 0x128c165430d8496 0xc364ae824b061a 0x210458e81190791 0x233c30d8947050a))) (q (q (w 0x2e84237861f0752 0xa1629381e512ba 0x63418589630946 0x128c165803111ce) (w 0x1ff44b2830d12ca 0x2c5a186c6170496 0xb9623882e5136e 0xb92188c18d0029)) (q (w 0x1a1425180f30596 0xc4473830d03ca 0xc3434283110496 0x1844125803111ce) (w 0x182c4f981308063 0xbe43058b2881e7 0x18b407980928497 0x1ff405c803112ca))))) (q (q (q (q (w 0x82418589630606 0x14b2172c81f0c2e 0x2d5c668887517aa 0xb2c142430d831e) (w 0x63418589630ffa 0xa161728209098a 0xa144b284fd0855 0xa1647382e50412)) (q (w 0x3ea172c00d0bdd 0x3452940fb801a 0xc6e00686ae862f 0xc4a18fc00d1829) (w 0x340c14313801a 0x12e006804a8307 0xbaa08bc00d022d 0x3402442eb801a))) (q (q (w 0x3cc31682f0801b 0x207c05c83030093 0x239c18589630062 0x1a1418887fd0412) (w 0x24c47382850412 0x257417882130127 0x10e4577896a8427 0x1f5400e839f06d6)) (q (w 0xb44388877504c6 0xcd44a380a50b66 0x259430f88cf0c36 0x1ff404986170596) (w 0x84c10484cb12ba 0x124467401d923e 0xc4238861f015e 0x824262809305f2)))) (q (q (q (w 0x84c00e803192c6 0x130c1658304803b 0x84e00e82090093 0x258c178819b0125) (w 0xb7401840938426 0x794049801d0412 0x280200ec6110412 0x28043bd40318192)) (q (w 0x32630f87e68127 0x27620cdc2db0a55 0xcd407981b501fa 0xbe4145862d0496) (w 0x37606e83b681fb 0x76e0fc81db02f9 0x287a104c61f118d 0x242a109c1530bf6))) (q (q (w 0x2e00587fd003a 0x18ea131c13f074d 0xa163168a39195e 0x1b943e885bf17e9) (w 0x15c02d8693000e 0x157c0e18212800f 0x42202bc28b0762 0x1594611405b8ce2)) (q (w 0x42e0ae810a8213 0x57614d8c3b053d 0x74109cc870f1d 0x271a16dc02f0537) (w 0x1fc4461828b03fe 0x2c00e805d1262 0x21c20ffc00b0c26 0x26244a4430589ba))))))) (q (q (q (q (q (q (w 0x1fa2190c00b0c1e 0x8ec4d5862b0cee 0xc9616d800b0647 0x16cc19a83270725) (w 0xc9619282f71002 0x5744a985f50325 0x2ba4070819108fa 0x1bcc1a1833f0576)) (q (w 0x5761c68c1307ca 0x18c3fb88010b66 0x6460e185590516 0xc840c883250ffd) (w 0x1f9c0ff8305090e 0x4e20c8c1ff090e 0x46c4b088cd078e 0xb6c1e683050322))) (q (q (w 0x70c0ae413983fe 0x5762ac85b30516 0x13743ff83230fce 0x303c08d87f71002) (w 0xf3409c816d02e6 0x2c0ff806305b6 0x646306800a8273 0x184c00541398272)) (q (w 0x1f6209cc1390327 0x303c400830589ba 0x2c08d860d090e 0xf1c1394321879a) (w 0x1d41f042738606 0x8a203ac439088e 0x146c3d284db05e6 0x13d43a883310d4e)))) (q (q (q (w 0xc0c305843f0f8e 0xe8c03a83c70956 0x2c03187e70476 0x1d619084870ff6) (w 0x121c03a82730ff5 0x4e425582db0642 0x644400407583fe 0x5cc607811b060a)) (q (w 0xf34005807502da 0x64c09c81ff05b6 0x205424387da80eb 0x1d60178075003a) (w 0x2c09cc2250c55 0x2c341801d014e 0x93c0c3838882db 0x209c0f383291166))) (q (q (w 0x5b403281c3177a 0x1bcc37c89750db6 0x249c2ab80b90262 0x17449883030c1e) (w 0x2c341801d014e 0x24b448988db146e 0x238a0b6c00b003a 0x211c0b68c1b0526)) (q (w 0x5ce00580750a2a 0x5cc0ee809d0b8d 0x1454423816d1836 0x4e20b9c00b00ea) (w 0x238c0c8c6830526 0x8a6245891683ff 0x4c43798975104e 0x5b405c85c701be))))) (q (q (q (q (w 0x7fc181800b0c1e 0x1d40b6800b02e6 0x14543e288468263 0x4c60c9813082db) (w 0x1454423809d0279 0x7fe00587e902e7 0x4e600589ab0271 0x135c569823f0335)) (q (w 0x5743bb87dd14de 0x5763f58515040e 0x27442828359048d 0x30820cdc0d1188e) (w 0x1a0c3fb813902ba 0x743f887ef0762 0x7fc3f3800b181e 0x1fa209cc0750262))) (q (q (w 0x1fec30981390262 0x145a098c00b0262 0x249c461884705ce 0x2c307801d00ba) (w 0xcd442f41398a2a 0x122c46080df07f6 0x1d4098813902d6 0x244449641398016)) (q (w 0x4e60c9801d0272 0x1dd41b58a6b0bb1 0x16cc19a87f90e22 0x183432588010b36) (w 0x155c33a84c30fce 0x211c60783b1181e 0x1fc417b85150016 0xb9c3f3415d803a)))) (q (q (q (w 0x2c0ae8c21181e 0x1fbc09c813100ea 0x4e43fd81930272 0x1d4457800a8263) (w 0x18dc0bb41398262 0x4e403a81310016 0x2743e2880a8263 0x122c0bb8812813b)) (q (w 0x7440a809d0fb6 0x122c40a409d8016 0x4e43ce88128273 0x145442384c30fb6) (w 0x4c403a800b003a 0xb9c30688228273 0x184c405860f1032 0x4e4005809d101a))) (q (q (w 0x1d6098881d00ea 0xba02ec05d1261 0x4c602e809d8906 0x17409886ef1229) (w 0x3a098c01d0016 0x1d2043cc43010e 0x121c423413984aa 0x2c02e81310272)) (q (w 0x9543ff4139803a 0x4c609880750272 0xba09cc48b0ff5 0x9ac01a415d890e) (w 0x238a0bbc2250626 0x306c26582930f3a 0xad409681dc8327 0x5b448d8aba83ff)))))) (q (q (q (q (q (w 0x48c0c981ff0d9e 0x306c03a801d00ba 0x5b600581310d9e 0x119c29a806902ed) (w 0x110c2968c0d0932 0xc7c09b81d30c96 0x19d4265879d1576 0x1a63c8896713a6)) (q (w 0xd8c09bc61303b9 0x1b3c0348c1b02da 0x5b600580750262 0x306c0348173026d) (w 0x2c098816d0d9e 0x25cc237406980ea 0x75445441318c6e 0x6a09bc6ff0036))) (q (q (w 0x4c2039c07300da 0x1a403a83a30afa 0x4c6017829b0016 0x2c00e8b891201) (w 0x5b603a8131098a 0x236400e848b11b5 0x1fa400581310322 0x5ce00581310322)) (q (w 0x62c41b852f04b5 0xb9c49986690d56 0x2c307801d124e 0xbe403a8131098a) (w 0x1024491417780d2 0x122c48b883505ce 0x131430781770512 0x2c03a81310322)))) (q (q (q (w 0x646034817305f2 0x64e005801d146d 0x64e0c9848b03d5 0xa520c8c00b0322) (w 0x62c3ee87b502ca 0xb9c40086690d56 0x74e30787f5098a 0x5cc0c887f11476)) (q (w 0x1a403a800b003a 0x49428b41738262 0x249c48988db01fe 0x2c307801d1252) (w 0x8a407fc2b500c6 0x496005860f02e6 0x62c42e8ad703cd 0x1ecc34185991246))) (q (q (w 0x1c1452788d90db6 0x4940e1886b0916 0x1a40b684d701fe 0x2c6c0988075098a) (w 0x496005860f02e6 0x37c30687491115 0xd8c17c825f02ee 0x5cc0058069024a)) (q (w 0x4940c9800a824b 0xdc43ba8c40824b 0x279412c833f067a 0x1ddc01b84e309d2) (w 0x16cc10d8afd0212 0xde1d881c30c5a 0x11fc26b8b890fd1 0x1d843a089dd0bfe))))) (q (q (q (q (w 0x39441387050e0e 0xdc40086ab0fba 0x1fac26285150762 0x1fbc51d8c0f0fee) (w 0x28ec3078b1b03a6 0x740b981250fe2 0x1d4098800b00d2 0x1d409884c50f3a)) (q (w 0x24b409c891c806f 0xaa203ac037003a 0x258406f83350136 0x184c30688cd0ff6) (w 0xf3408d82f90c16 0x426649800e8137 0xdc496809b00e9 0xde034800b003a))) (q (q (w 0xdc00e808111b5 0x129c12540698016 0x23c451b817904ce 0x1a4005805d1252) (w 0x2b645ef4075803a 0x128c38987ab06d6 0x230c19a80fd036a 0x1d4492867f0c26)) (q (w 0x17417c80370c5a 0x145c00e80690016 0x28da034c00b003a 0x236c0538b5f01fe) (w 0x1a4005801d006e 0x26e03d891280eb 0x29e00e81ed006d 0xdc15a81dd1049)))) (q (q (q (w 0x1d41b18a370016 0x7400580a7124a 0x1d6245806980d2 0x1d40af807b11b1) (w 0x29e00580370ba2 0x230207ec48700d1 0x57403440ff80f6 0x291c31682ce824b)) (q (w 0x285c491413185f2 0x3d6306813101ea 0x2c01b8c590d9d 0x8ac07a4125824a) (w 0x122c00580a7006e 0x3fa053c12500d2 0xdc03480f58916 0x29e0058613014e))) (q (q (w 0x2c053867f02b9 0x3a053c069006e 0x15ac11f8101155a 0x7742d788dc81ff) (w 0x3f403a815f11b2 0x29c01b85d10016 0x306c4de8914824b 0x230209cc8470ce6)) (q (w 0x4e410a85af0262 0xd8c0ee807501fa 0xdc03480a7024a 0xdc03a898d0016) (w 0x1a600586130016 0x2f7c17c862d04d9 0x2c3e9803680eb 0x2b6428840a7805e))))))))) (q (q (q (q (q (q (q (q (w 0xcd450180570946 0x70c17c828b0c16 0x2c0348a3a80af 0x1fbc0ee85ae81fb) (w 0xdc2e8815f00d2 0x29bc07f41258016 0x1ea2098c6810fba 0x13b41a281530e7e)) (q (w 0x4c461080e50386 0xec42af802f1476 0x1fa40af80810906 0x743f880370ba2) (w 0x206034800b181e 0xbc072c48302c5 0x7403487f1006e 0x1c0423d8a308263))) (q (q (w 0x18b417c81b500ea 0x743f88c85108e 0x1f9c28a88010102 0x4c433f862b04fa) (w 0x1a400580370456 0x1fc407280368263 0x3f209cc069003a 0x4c404080a700ae)) (q (w 0x1fc430787f51002 0x1a409c802f0cfe 0x7601b800b003a 0x7409282b51475) (w 0x1a40058139005e 0x2e005860d0262 0x5c200ec48f005d 0xad403186e50076)))) (q (q (q (w 0x18243b7829c806f 0x85c10f403b8016 0x94c08f8bb080af 0x20623a894880d3) (w 0x1824014812f017d 0x25dc3ca86a70016 0x7400540a78f1a 0x47e09a88da81fb)) (q (w 0x267a092c61f1015 0xd245a38af90832 0x1674252838b022a 0x2e424e835f0052) (w 0x456316800b0c12 0x2c50288770531 0x1524028854a825f 0x47e08f89308263))) (q (q (w 0x15e2d98057025d 0x32ac12b85d50261 0xd22097c601029e 0xa410581f5046e) (w 0xa7209ac00b0c12 0x4e600586090502 0x1ffa0a7c4950015 0x4c209ec13d025a)) (q (w 0x16cc2fe8601048a 0x6c01887da82a7 0x6d407880ed0606 0x185c400862d009a) (w 0x57e30d87f48063 0x4f45e083290061 0x1f743f484ff030e 0x1e342a081d905a2))))) (q (q (q (q (w 0x1824311878b130e 0x32400586171002 0x12243f8815f0fe2 0x3f40a7819d0ff6) (w 0x24ca018c3cd0016 0x185c46940ef81de 0x185c49340fd9186 0x225400a416d9296)) (q (w 0x5c628a82c90d0a 0x18241bf8caf017d 0x185c42240bf8016 0x185c46d4173906e) (w 0x185c4a0417791d6 0x1824087418b924a 0x1a14188410f8016 0x49416e83c08323))) (q (q (w 0xfc211803a824b 0xa2c11c8335142a 0x256201dc0b30176 0x23c20c9c9290c2e) (w 0x28446841d3978a 0xc0405181388143 0x2c30480908147 0x4e630d87f08123)) (q (w 0x26d20eac14f0fea 0xbd40058609012e 0x2c24481d4812f 0x2c09e801c83ab) (w 0x36a0eec14f0fd2 0x1004071807f0d36 0x127405a87dd0c7a 0x6418184b7017a)))) (q (q (q (w 0x740c886850fb6 0x1e543c686a712ee 0x1fac01886090c46 0x1fa40ea855b0fee) (w 0x185c40081dd0c5a 0x3240a7800b0fe2 0x7205ac14f0fe2 0x1fc401880bd8092)) (q (w 0x53c3ff800b029e 0x28ac01f80248063 0xcd4518812709ea 0x32417c800b0c12) (w 0x293c35389770062 0x2d431187950f1a 0x7542ad87f70c12 0x2c3f886171002))) (q (q (w 0x960058489029e 0x177a018c4cd00dd 0xa7201fc5a3039a 0x2c304828d05de) (w 0x2d608f892480df 0x176c378844704c9 0x36e2d186a30bb2 0x38e0d88bf10035)) (q (w 0x20648b81e50101 0x24ca08fc61d1185 0x187c4604127811a 0x24b430b8960829f) (w 0x7360f2891c8363 0x124c017861b0101 0x2a0eac0250016 0x14643ce41dd8926)))))) (q (q (q (q (q (w 0x94489800b03ba 0x2a0eac1d51262 0x12340ea41eb891a 0x142c13141d58016) (w 0x124c040802e83db 0x7d60f2802e8103 0x216c64641ff8926 0x236407c8914842f)) (q (w 0x2d20fac1f501f3 0x2d600581f518be 0x16fc0df834712fd 0x10408641bf8aba) (w 0x4c434c8659000e 0x54c09087d100ee 0xdac2fe8601051e 0x11c0eb806f0fbe))) (q (q (w 0xbdc0b581d110fa 0x1a9c35f87190172 0x261c0f489e50f2a 0x2c30486230f16) (w 0x19842fd86e0800f 0xcd40f48bd90222 0x1be28f81cc8083 0x1042d9802f0986)) (q (w 0xec560823905d2 0x1c643c9828b012e 0x27943ca86a7149e 0x1e2c4c3847703d2) (w 0x2c05a86090c46 0x203c2de83b68077 0x6b403740418262 0xba408680e90676)))) (q (q (q (w 0x1afc14f829d0042 0x188c3c587950d4e 0xc23b800b0c12 0x1c84020406f8002) (w 0x10635186d30dd2 0x6b403bc1250399 0x180414e806f06ca 0x279400081cb0082)) (q (w 0x24437486990986 0x11dc0f487950d4e 0x1824311878b130e 0xe1a000c00b016a) (w 0x54c14c81cd05d2 0x1b2c0008bf3034a 0x11dc0f489e50d2e 0x2d4048878b130e))) (q (q (w 0x182431187950d4e 0x15c03b40018016 0x1e54353802f0002 0x182431187930ef2) (w 0x11dc003803b0016 0xf1c48a4001816a 0x40578791000f 0x601281d503ba)) (q (w 0x2d4c278871b0e95 0x17ec3198549083a 0xce432e866106c2 0x261c4f285bf0242) (w 0x2c30486230f16 0x77405a84770002 0x144a000c1d5004a 0x2c246800b105e))))) (q (q (q (q (w 0x601281dd0002 0x77401780490399 0x2c0008555004a 0x12340f8403b83aa) (w 0x42aa803b0083 0x23c2000c1d50016 0x23b447a803b83ca 0x26202bc00b0962)) (q (w 0x11c47e860100b2 0x1afc05c82f702d6 0x1e2c4f287950d4e 0x2c304855d0c46) (w 0xbc0f2814e808f 0x188c3ca8a4f056e 0x2d400586090aba 0x1dfc1ff803e80b3))) (q (q (w 0x157412f85b30e56 0x256c1b6403f8082 0x5d412e810d03ce 0x1ba4396803f00be) (w 0x1afc38c84170122 0x1e4c3bc86a70dbe 0x27944c381bf042e 0xadc02c80a10f16)) (q (w 0x15743118795149e 0x23a400580b50c12 0x85c02380850996 0x6fc3ca8a4f056e) (w 0x188c3c589e5130e 0x2d402b86090aba 0x2c02c82750a26 0xd8c31080010586)))) (q (q (q (w 0x7540ee8057016a 0x20a000c0250016 0x27840a5403f8c2e 0xc1c333813f0a4a) (w 0x9d462f85191266 0x4005803f0a26 0x4da000c02503ba 0x1c2408040418542)) (q (w 0x7944044047820a 0x24fc01289210016 0x2052000c00103ba 0x16640c80578c36) (w 0xb32037c14f1225 0xa600586090052 0x205203bc26f1225 0x2f0a041c8230c2e))) (q (q (w 0x1a9c051408584e2 0x25e3c689770f2a 0x2660058c570229 0x24cc3388187008d) (w 0x5cc03b803f124a 0x21ec46d40a182ee 0xc00280368147 0x1b940ca87270dc6)) (q (w 0x261c09d8a7f0dd6 0x167c2e984a512ea 0x204407986f30d4e 0x18241818c570dee) (w 0xde145862d0016 0x20ec49384ff0b9d 0x244a05ac9171032 0x79450e40e98c36))))))) (q (q (q (q (q (q (w 0x67c074827b0203 0x174401b80b50b26 0x115463e41058016 0x13140bf83a301c6) (w 0x18dc074855300b2 0xbc2e880b50002 0x412071c02503ba 0x38c31187950d4e)) (q (w 0x40128609006e 0xde0ee802f0016 0x47a071c209124d 0xdc07180e903fe) (w 0x77400580250142 0x11ac00280d4806f 0x1c7c0cb86d10e4e 0x25d42b487670eca))) (q (q (w 0x3cc37986a7094a 0x18241818c571022 0x16145862d0016 0x16206ac1711225) (w 0x9406a81710146 0x230a02cc1dd005e 0x1bc0ff88db0066 0xdc08d8059000a)) (q (w 0x7740508001005e 0x24d2002c00b004a 0x464007403785be 0x166262823d1856) (w 0x79440a88371746 0x3a448b40a3806e 0x1405780b90146 0x132002c1dd004a)))) (q (q (q (w 0x1314534801301e2 0x23644098835112a 0xba40cf80851226 0x150456085930027) (w 0xca43ca86a70ba2 0x18b454984d70416 0x16cc0d0859b130e 0x188c3c589e50722)) (q (w 0x28e00585550c12 0x18041068013053d 0xa45bf883d133e 0x166c01780a3026a) (w 0x6841fe832909ae 0x82c54983910132 0x17442a0862d0b66 0x25dc3ca86a7012e))) (q (q (w 0x1e2c4c389e50f1a 0x155431187930ef2 0x4e050800b0c12 0xa646c81911025) (w 0x236441a86850031 0x26c06ac1e50147 0x4c04dc11b005e 0xa2c57e81068027)) (q (w 0x1e2c4c38795149e 0x3ce0f2800681d3 0x230c17187350081 0x3cc49288db106e) (w 0xe4453980e900de 0x2cc05d862d0b66 0x9400081dd0026 0x1e2c4f2878d12ee))))) (q (q (q (q (w 0x1430485550c46 0x94050809b0016 0x1874460400583ba 0xcc4604013922e) (w 0x1234002404191b2 0x79449440058016 0x24dc24689190137 0x774012800b000a)) (q (w 0x1b8c00181de800b 0x1b940ca86cd0dda 0x29cc65080bf0dd6 0x13bc4ea89770f66) (w 0x1a843808a4f09ce 0xa2c1a28bb90e06 0xe316800b0c12 0x4c0f2811f124d))) (q (q (w 0x7740008003006e 0xe0128b93000a 0x2722009c0291225 0xf1446d40b3846a) (w 0x117c05980bb91be 0xbc2a985b10026 0x1e2c3d986230d92 0x2ee43508975149e)) (q (w 0x2fe0058609068a 0x230a074c1e51185 0xdc05d803303fe 0xc08d80bf00de) (w 0x774000800b004a 0x9dc5494003800a 0x27944c38a731906 0x1e343c583fd12ee)))) (q (q (q (w 0x16cc2aa820b0c46 0x18b400586090ba2 0xd143508028806f 0x46c00589130082) (w 0x1060f288da8053 0x1ecc36485b10166 0x4cc1a28bb9149e 0xcc02040b388be)) (q (w 0xa4059803381d2 0xc01b811b005e 0x774000800b004a 0x210c0bf4003800a) (w 0x205417183031022 0xfc499805b031a 0x62c01280770c6e 0x160ee80010016))) (q (q (w 0x9401f86191265 0x1600280fd03ba 0x140778617024d 0xe005800302ee) (w 0xc48c809b126d 0x2c24681dd004a 0x25c097829c8007 0xbe430481e30122)) (q (w 0x27943ca86a70e32 0x1e344bb815b0f16 0x16005855506c6 0x23a020c18100b1) (w 0xcec42b85d30bae 0xbe430481610ee2 0xb8a02cc62d0016 0x2bc0f288370082)))))) (q (q (q (q (q (w 0x1dc5a88082811f 0x139c27782848123 0x1c4c2c782d512ee 0x58408e87710676) (w 0x2c05c82f90c12 0xec476409b8c5a 0xec04d808e8077 0x774001802503d6)) (q (w 0x2b7c409409b8002 0x9405c80af0136 0x2bc0f580250122 0x77401280070172) (w 0x25dc01d8284800f 0x1c4c2c784e709de 0x182408e87710332 0x422048c2f90016))) (q (q (w 0x1a24099845f073a 0x30c0238c2b00e6 0x20dc26280410302 0x18dc31081e5102a) (w 0x1df2039c65506c6 0x230434483df08ca 0x13fc30f84c50a52 0x20d4409858d0302)) (q (w 0x188404880731226 0xd8c31b800b0c12 0x27d2039c65505f2 0x4040cf879d0946) (w 0xbe400580250c12 0x1c0f580010006 0xf7c31680e304f6 0xbe4005860902d6)))) (q (q (q (w 0x940f581dd00e6 0x2460008003000e 0xe8c49681a310d9 0x794048827100f6) (w 0xc003800b0c12 0xf7c03781eb0002 0x2c304807302d6 0x1c17c81dd004a)) (q (w 0xbc000800303d6 0x9ec26f406f83ba 0x7740c580010c6e 0x7ac012806f00ee) (w 0x188c408800480e7 0x24b4039816d0aaa 0xc17c860900f6 0x62c0f280070002))) (q (q (w 0x2c012807703ba 0x4c2002c1eb00de 0x7bc14e80918c02 0x8cc19686a713ca) (w 0x1e2c04b84a5095a 0xb640e287870f2a 0x1cc0b685550c46 0x14120807b125a)) (q (w 0x417c860903ca 0x1dc0e98193000e 0x7ac037818b004a 0xc0b5800b03ba) (w 0xb4c30e80fc800b 0x18240f6883702c2 0x794499800b05f2 0xa742ea809080e7))))) (q (q (q (q (w 0xcb435381e313ca 0x1e343c5809704ae 0x188c3c388510f2a 0x24b4039816d0aaa) (w 0x20dc0b082d300f6 0x18240f2893303da 0x20c005819305f2 0x1bc03b818b000a)) (q (w 0x77400181eb000e 0x11a001c001004a 0x1643c3883702ae 0x24b4344856304be) (w 0x18841b182f900f6 0x2c32a86370c12 0x15b4493400583ca 0x25426b8c7d1526))) (q (q (w 0x26440a84c512e2 0x1a9c4c38779027e 0x1e4c04b83a30942 0x158c15187950f16) (w 0x61c02386850236 0x18b4005808f106e 0x24a4012803b0a2a 0x4001800511b6)) (q (w 0x158c170400783ca 0x9430483730066 0x400180050016 0x15b40dc4033800e) (w 0x46c01b89270746 0xcc40a887b0e6a 0x24a400288db000e 0xc000802503ca)))) (q (q (q (w 0x10843298284800b 0x1ecc3648713041a 0xcd40da80750f4a 0x18b40058609021e) (w 0xec28a814f05f2 0x2302003c9131232 0x28c570861f1022 0x186c48b40338016)) (q (w 0xc0c0198029006e 0x1c48989190172 0x940008003000a 0x82c0f985988053) (w 0x1bf448b82c705d2 0xf441f861b0c3e 0x29cc00d80af0872 0x1de41ca84710a4e))) (q (q (w 0xb2c3538977130e 0x1e343c587931742 0x46c57082a30f2a 0x204c009818d098a) (w 0x246400388d90052 0x188401d80051226 0x2c00180250c12 0xba002c0010c5a)) (q (w 0x2c00280078926 0x15b454181b8800b 0x123400240139872 0x1ec03b40058016) (w 0xa600281b1004a 0x97c40a816b0fbd 0x49c050803f03da 0x5cc2b1851500ee)))))))) (q (q (q (q (q (q (w 0xa401280050016 0x97c3c340338006 0x158c30482f902c2 0x21a416c40478016) (w 0xb8c40a83030ac6 0x5dc093805b031a 0x1dc0148033008e 0x1401f80010006)) (q (w 0x600580250a2a 0xe26985fd14e5 0x60058001000d 0x2002c18f00b5) (w 0x1fba000c00b091a 0xa6012800103ca 0x401281630ff5 0x9400081628067))) (q (q (w 0x11e30d8c72807f 0x1ccc3d089db0c46 0x1fc430b88010c12 0xcc2e8800b0002) (w 0x53435b801a80b3 0xc41d283170a1e 0x1be23884730976 0x1bc05780471021)) (q (w 0x1ffc0de861f0fce 0x1fbc01487f300b2 0x174400587f1004a 0x16600087db0066) (w 0x43f880470015 0x100a023c0330ba2 0x110425480270b36 0x36c0d28023010a)))) (q (q (q (w 0x16cc11c86970d96 0x164c0cf861b0fea 0x293c35389e50ef2 0x1e543c6878b0f26) (w 0x2bc14580470c46 0x6f430f806f0fce 0x943f787f70c12 0x2c3f886171002)) (q (w 0x4f43f987ff0066 0xbdc17f80010fd2 0x1f6c02c830305de 0x41ba40238002) (w 0x1fd463981d8804f 0x174401387e70c36 0x200401187dd0066 0x400587f10c2e))) (q (q (w 0x272c4d6800e8047 0x8c2e7850f0a12 0x1fbc3f880330ba2 0x4e2007c001004a) (w 0x1b9c3da40478002 0x6b426b80510b2e 0x14741168bf70ff2 0x1fa438c89870676)) (q (w 0x4f43ca878b0996 0xdc0ec86230ffe 0x11c3fa8c730b66 0x943f787f70c12) (w 0x2c3f886171002 0x1f7401180330ba2 0x322011c001001e 0x1fd46398385068a))))) (q (q (q (q (w 0x8c3f984e1008e 0x1fc430b88010c12 0x1f7401985d10016 0x4a2007c001001e) (w 0x16cc0d0859b04e2 0x1fbc3fd87f70fd6 0x31cc3fa83a1004a 0x3c000803f0c3a)) (q (w 0xf1c0d140238016 0xe8401287ef0746 0x3c30486230002 0x8c0d540518016) (w 0x317c26f40238002 0x1fbc13d800b001e 0x16601f80250002 0x238411c83fd0445))) (q (q (w 0x18b42d9859911f6 0xe843fb87eb0416 0x293c3c9828b0002 0x1e2c4c389e50f2a) (w 0x1be00586090c46 0x6343ed88690c85 0x1fac02887e900b6 0x20041d080250fde)) (q (w 0x1fd40058c7300de 0x1fcc01187e700b2 0x4007803f0ff6 0x401287ef04e2) (w 0x3e005800f090a 0x8e00080290fe5 0xe344138b0712a5 0x4a014c7f50b66)))) (q (q (q (w 0x3c250813f0746 0x43f980250fde 0x1a461282368027 0xdc10581550692) (w 0x1fdc3f586090c5a 0x261c4f286df0ac6 0x1e344bb80030f16 0x128409f87950d4e)) (q (w 0x1fec15183a3014e 0x3c3f883a1007e 0x943f7800b0046 0x400987f50fe6) (w 0x5ec1b7879c806f 0x27943fb86090406 0x1e344bb80030f16 0x1fd41d180a70d4e))) (q (q (w 0xbe443780370026 0xa8c3ca87190fd2 0x1fbc00783a10ff6 0x401187f1004a) (w 0x19a028c03f0016 0x13140f38095007a 0x7c35686b10086 0xcdc06b89390492)) (q (w 0x6a40a1814502ca 0x21bc17c80510282 0x18243f4814904be 0x158c62f87f70fd6) (w 0x1e2c39d86df0e32 0x1fbc3f987930ef2 0x1e344bb8003004a 0x1fec15187950d4e)))))) (q (q (w 0x8c3f883a1007e 0x7e005800f0002 0x7bc21e83b50115 0x100425284e506e2) (w 0x1fac304863d0c76 0x29bc00987f50f26 0x1f6c181818f0f6a 0xdc400805b031a)) (q (w 0x29c3fb86e9003e 0x1fcc01287ef0746 0x1a9c3c689770006 0xfc3fd82a30f2a) (w 0x401187f10742 0x1c00b001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434201),(1,549491934721646638),(2,1148541613528064145),(3,15033376793),(4,41874576476142617660426870120952176664),(5,983093),(6,574460400068223070638363279400),(7,434216),(8,136352931708980),(9,15502934069),(10,1153054010859249824),(11,13422764129),(12,9445818456958974828703),(13,9798992004),(14,15033376841),(15,105559559159861),(17,14429192245),(18,598069),(19,12281626677),(20,4605591219358254785833739791878608339375300632),(21,128450877253388956818538501),(22,1116978477548445729),(23,1835104),(24,16980353230),(25,917557),(26,8560081975006121230376),(27,69825431257141),(28,106115221528628),(29,123700830076995),(31,1974325),(32,1013420427748548756),(34,129659876868988179732037639),(35,15502852149),(36,139104395993303),(37,8855482104856834506804),(38,569519521387264314457717989526),(39,122060220457095),(41,936859236566360199),(43,127004062695452),(45,1148541613528064160),(46,136903559970902),(48,9150485859658302169097),(49,1491011),(53,123159731707929),(54,110510113611816),(55,314470925970277393974165954613),(56,18932511305225527527898190040772190203688481959332352094445599),(59,109959619199048),(60,60452748093337568881442856),(61,1974473),(62,13489979444),(63,38388007003775639509983263),(64,8486060786787486859289),(65,85770363387932),(67,9334971346135089815687),(70,1144032511308800025),(73,81373659447320),(78,15033098313),(79,89464680079549716725309476),(82,1117019159009239113),(84,17282053248811273806551123588829839368),(85,4259615214973147842880385474578630329367904300),(86,7647018130938571204382199099236383),(90,594280740393104620744247328796),(94,1139543211305279561),(96,2535581007851997329148947311476765),(98,10000425012),(99,172884214037729677036866542886198855614495),(100,14428848152),(101,10537312308),(102,1089588),(103,886432171444096440866301599842),(105,123159664599064),(106,8892344071646494588958),(110,807162900397206027469699883031),(112,1396163716931960851),(114,132497661419544),(116,1013420429291470902),(117,824246153117728854),(122,1085467571593330713),(123,855785096552194183),(124,1139520663330553920),(125,77379554359465331444252831),(127,1153054010858799263),(129,616566683008890063503707414566),(133,38388006850631809420746781),(137,314470926191642825358326612016),(139,869295344537747508),(141,131948912115776),(147,1143983582705532953),(149,15101141149),(150,139103321989175),(159,123709689569481),(163,945899833727092297571810943031),(166,118211392823431),(167,118210922348598),(168,106115288719412),(172,16174227543),(174,15033098265),(175,14429241368),(177,16173826072),(179,89464975092337560468619289),(182,126452293746774),(183,1085434037697044504),(185,86869875015710),(187,105561572687936),(189,13208377720165357707305),(190,8560118009300698333224),(193,9445602261633114185780),(196,105015642365976),(197,123153758814294),(205,5192928280498898865038376628051991),(206,1080973869852729368),(208,2576175541247758991868556340953154),(211,732948758678933967724783665156),(215,1022603457747123634779745738814),(216,131949851967574),(217,96718234826095207435722777),(219,136352864411672),(222,112708263936024),(224,8892123368331013423144),(226,37783396443433098956496925),(230,1080987620056367176),(231,968361341193601156),(237,574473698252265859756737200168),(240,900819989152841753),(242,15101255881),(246,1148541613527785629),(251,6789194543930004275240),(252,8560118009300832780328),(253,1116998273120780329),(254,11073388584),(255,118210989858841),(256,309517653216830649460676886550),(258,1135012671898640540),(259,314474553079777626238512078879),(261,4686036011203685048382),(263,11806425149670295044137),(264,136902151184436),(265,14362935393),(266,132506184319048),(268,2211045117290069552543044051877937),(274,16712015912),(275,945894393560854487196821544998),(276,1035937872303808537),(279,1135039063399170237),(280,106114751782952),(282,132504104607784),(289,519972560624358358756936039308879915761708),(294,63478344906699133715565043604680835127),(296,11806488200064071442464),(308,16175145000),(312,15638011944),(314,1139528366891671624),(316,7647018130938571280943393435738153),(319,132503030603816),(321,2576123542324171682465285062926344),(323,89464975227449398050234376),(331,2576175535806817837663254319800352),(337,1693422187489140777),(338,103916265185332),(339,106115287646248),(341,103366442385460),(342,103366442254388),(343,101166076821556),(344,103365100077108),(345,828752501322260532),(351,136901613223976),(352,9150666052579047833641),(354,7674750865950549016711),(357,123710025203927),(362,38387896201692564689485856),(363,2292167322926026110192649513467929),(370,106115557081140),(373,1135044011402797108),(374,136353871233126),(376,136353871282296),(388,106115557187636),(389,1139547060267655288),(390,77380403053824953730343032),(391,114854741931810369227882548),(394,38387859380283451315052569),(396,1052319155776092840265718882345),(397,109411407282228),(398,120960641343513),(423,20771337607270500553677534112361201693),(435,517290344743235863483545615603144143151137),(436,15100780596),(443,11602063207603230047492104238926142863872901759005),(449,2576175541247426918920890756620310),(454,124826276857168573564903465),(464,68177841807384),(471,13208377720165357969481),(487,1396198901304148006),(503,702630265440608280),(506,115154243070420634778779670),(514,15053034108739421585474),(518,2576138386119663353243921593606166),(592,15101288649),(620,1135039063063666884),(643,314473646274736963220765335593),(652,1139532216121892960),(656,16980385988),(696,117655865139286),(716,14093884498193834369118),(725,109957673050136),(736,172884214037719771400932070998304895778876),(739,900819986871140377),(755,4686036011203080994878),(799,1711436585126035516),(809,11806208975238779346969),(811,2576145827362085644315750748782624),(817,89464680084040121072164881),(839,1751936540138848260),(840,11437553313091718209561),(845,1842008532686258180),(849,1769972931565568044),(851,3547445),(862,3514649),(867,1121506265894813760),(877,3481897),(879,3547433),(903,257511175503540295367743766536),(908,3547457),(916,11364077118707749789746),(930,13909417049207180025878),(939,1117015866312949785),(943,3449191),(953,11806479219254303899693),(955,172884213875445638383925584918761343156265),(956,3481969),(957,80273342496792),(963,36574286156377732552196128),(964,136352864329753),(968,16980385940),(971,314473646385417427662821318694),(974,1802441),(989,122060220211335),(1003,113945095885355379520225302),(1010,1135017065582632985),(1042,136905372737720),(1043,11437445226701668032534),(1045,138546787590241),(1062,11806488200064608370720),(1064,36574286156377732686512160),(1070,109960826789897),(1092,1396180210076278806),(1093,1144024264971313177),(1105,1008916273532829721),(1106,633885753526367346576318513168),(1115,1135044009657335833),(1148,869296436532379672),(1154,1396149973036507155),(1156,1116972980930379896),(1157,136353804779545),(1159,1080990367828877417),(1193,108202919607636518030991401),(1195,139104932601908),(1210,3383607),(1211,3416445),(1219,3383679),(1223,15570346036),(1227,117661166936089),(1228,9150310206077084893214),(1231,2150173131189928875084353894891550),(1234,13154541620),(1241,81922609283096),(1242,11806488200064943972400),(1245,2629943),(1247,12349120564),(1266,3383655),(1276,1646740),(1286,38385793119740276106379296),(1291,15570903204),(1300,10957874947021486030896),(1305,314473646274561299195126587417),(1309,16710549528),(1313,314473646274736963220564008998),(1314,309521886338974364513270726688),(1319,3547447),(1323,93695551328666361425813529),(1335,869283245211238424),(1346,11806479192864883712025),(1351,21761550277852453192908804),(1373,139104932864188),(1374,1035937873579024425),(1380,38387564200847577683779625),(1385,1080943078694789144),(1389,9298059818841827450941),(1398,9150553421901131186296),(1408,11806488233050628382752),(1409,122060220710935),(1420,11806479192864413949969),(1421,1080990367828746281),(1426,122060219670551),(1428,314474553190408538990576066592),(1446,1117002666804518937),(1447,136352864411673),(1454,1121528813937238200),(1464,968384431474663519),(1471,1720444885033148487),(1491,35365138975855109248172054),(1504,14093884498193834369086),(1508,16980385925),(1519,14093884498192558989367),(1538,936859236700815369),(1540,38386863053417298511839264),(1543,16710942744),(1549,139104932864184),(1552,16711139352),(1566,13422764119),(1571,86867257516055),(1583,16979533911),(1593,1080990362527146008),(1602,16980517089),(1614,136351723749462),(1618,314474552304843223513463783446),(1619,21104029996757999467943174895263260718),(1622,4686036011203483729982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf600586090e51 0x17f4300817b0005 0x6343ed8303007a 0xdc400801f00b6) (w 0x1e2c4f287950d4e 0xfc3fd83a30546 0x8c3f883a1001e 0x943f787f30016)) (q (w 0xe00080130fea 0x200401e81ed07dd 0x209c037828b188e 0xe8c00987f50006) (w 0xa8c3ca8a4f0d4e 0xe8401f87fb0ac6 0x1fbc3f980230fe2 0x2c00780250002))) (q (q (w 0x1f9c02380288007 0x1e2c52789e5004e 0x185c40086230f2a 0x158c00086090fe2) (w 0x1214007800b0066 0x1f92000c00b0006 0x24fc3ff893103ca 0x136402540039056)) (q (w 0x2e00083a30ada 0xe3ff848d0005 0x9c41e1806d07b9 0x3e00083a300fa) (w 0x1fc400780bd0fdd 0x3440d7401398be 0xcd43c58745003f 0x2c942a440238b66)))) (q (q (q (w 0x1eb4527875f1112 0x188c0a385f70f66 0x186c3fa85b30046 0x130c3f482cb066a) (w 0x185c400801d025a 0x963fd8c5f0fe2 0x3c3f78013033a 0x3240018c5f0fe2)) (q (w 0x4e0018c5f0fe2 0x1a013c46d0561 0xa600180130092 0x1eb4078875f019d) (w 0x188c0a388350bee 0x243c2d98023062a 0xb2c00d861b0102 0x3e45e484c3018a))) (q (q (w 0x1dc249806b0f22 0x448e800318be 0x3c00980290047 0x401386508053) (w 0x4c24a8028804f 0xa430f81e08053 0x285a014c013001e 0x7f413a803384e2)) (q (w 0x125400080030052 0x7f401940138026 0xce4cb80298002 0x16cc1a284e10225) (w 0x1ed43fa87dd088e 0x158c30d814d15a6 0x1fec3f98031010e 0x7943ce83a300fa))))) (q (q (q (q (w 0x20043f78163037a 0xc600086170006 0xde02484930429 0x158c2ae861b1289) (w 0xdc0ff8022807b 0x8e00980030062 0x8c06481ff029d 0x1f9a018c48f0047)) (q (w 0x1fcc30f8049004a 0x8c2b380030062 0x4e01184950026 0x8e0018c5f0ae2) (w 0x1fc401185190639 0xe0018c5f0026 0x4e001861112c5 0x8e00186110ff9))) (q (q (w 0x1844011800f169d 0xd41278656804b 0x40fe859b0a62 0x103400f87108063) (w 0xc401382e906d6 0x186c4a380a50b66 0x239c4b2816b066a 0x207c3dd804f12ba)) (q (w 0x185c06289090596 0xda42908049025a 0x24f43c88bc90986 0x184448f88cf004a) (w 0x7f4007861f0046 0x7e00080130006 0xc012c0111699 0x251a013c0010046)))) (q (q (q (w 0x259419a861b05ae 0x185c01688cf12ba 0x24f41b4861f0092 0x4448f88e7004e) (w 0x8c00f80130006 0x1d5a00fc6110002 0x7c3fe80110616 0x184400080030026)) (q (w 0x1ff4008890a8027 0xe00080130006 0xc3ff8013116d 0x120c50b87ee803f) (w 0xafc1128c1b005e 0x272011c00103fa 0x28ea013c163190a 0x183c3fa84dd1592))) (q (q (w 0x306c1528aba8063 0x1fa201ac0010f22 0x9c3fd803112ae 0xd4017805d0046) (w 0x4009801f0006 0x1740ae80031842 0x7c00180350026 0x4e00781b68007)) (q (w 0xda43ed81c506ed 0x1ff43f987f502de 0x1fc4001861b0fee 0x261c126401f8002) (w 0x1e2c17e871912ee 0x188c3ed87950f1a 0x1fcc3fd819d06d2 0x1fa419a8013003e)))))) (q (q (q (q (q (w 0x181c00782b500c6 0x400187f10ffa 0x5f40c780788027 0x544c781f903b6) (w 0x186c13482350d0a 0x4153800f03fa 0x3b44d98092803f 0x29bc27f804d01e2)) (q (w 0x82c06383290fba 0x1fec0ce861b0fea 0x4c00b87f3003e 0x1fc400787fd0c0e) (w 0x415a80630006 0x128409f804a801f 0x41d182710027 0xbc0ac8c3d002f))) (q (q (w 0x3e00787fd090a 0x1702011c5b30a0d 0xda43ed827905fa 0x179c26b848f0fe6) (w 0x17440b185670c46 0x181c3fb82b500c6 0x43f883350006 0xf4011815e804f)) (q (w 0x18b43f880270ff6 0xc60ac80278006 0xdb465383670fdd 0x1de42dd800b041e) (w 0x32b43fa871912ee 0x1e543c687930bce 0xa8c2b1825f0046 0xcd401380310ff6)))) (q (q (q (w 0x1fdc3fe87e90c0e 0x18b415a80630c6e 0x58a013c00f0006 0x2b40af401d803a) (w 0x643ee807f09ae 0x159c311801d0d0a 0x1fc4001860702c6 0x180458182ba803b)) (q (w 0x254c2a584d7075a 0x293c0e185b3071a 0xa8c3c589e50f2a 0x743fd803d02be) (w 0x56400ec0030fe2 0x70c2d982268063 0x1e2c4c389e50ac6 0x2c61e40358546))) (q (q (w 0xc43fd80350fea 0x3c01387fd003a 0xb92007c0030c6e 0x13c15581f70462) (w 0x83a00ec0010f76 0x18c199877300e2 0x9e3ca8719056a 0x3c400861701a5)) (q (w 0x58c00b40318ffa 0x1fc401884890fde 0x1ff400788010c2e 0x1f5c0738a8e806b) (w 0xf643ed83ad1632 0x1f7402a802103da 0x97c013809f050e 0x1c643f786070fee))))) (q (q (q (q (w 0x1e5452780e10dbe 0x185c3f881c30546 0x301414340219002 0x63c3eb8ad3075a) (w 0x1fa4338805b0336 0x70c3ca86df0042 0x1fd4639813f0546 0xe8c00584a10ff6)) (q (w 0xc31b87ef02c6 0x122440086170fe2 0x185c3f880350062 0x3e00787fd1002) (w 0x3a010c0c5055d 0x25d43484027800e 0x12b42a18711133e 0x194c16a85bd094a))) (q (q (w 0x5ac5198b2910a2 0xcd448b881315b6 0x246430d83690c5a 0x18dc03d891300ee) (w 0xc30382b500c6 0x24b2018c0010a2a 0x7c46c4035839a 0xd403d80311226)) (q (w 0xc6c1574031856a 0x33201bc0010902 0x1254018403f8002 0x3c2468027001e) (w 0x28cc2e988508063 0xcd456d816b148a 0x204c31686070c6e 0x13400e81ce8087)))) (q (q (q (w 0x20d4194818709fe 0x243c48b80c70416 0x10c46c82a70c36 0x244c03b8369007e) (w 0x181c0fe82b500c6 0x174400b85150006 0xc424684950002 0x70200bc00f004e)) (q (w 0x402a806104fe 0x443ab800e804f 0x18fa018c001002e 0x36429c859b069e) (w 0x145415a80630006 0x874110802a8087 0x1a6c013839b015e 0x72423784710156))) (q (q (w 0x129425684050376 0x329410082bd0946 0x261c4bb89050086 0x1c44389871712ea) (w 0xdac16a85bd0b7e 0x18c31683351466 0x7f4134801112a2 0x239c17e800f005a)) (q (w 0x207c00182b5003e 0x186c4a3803106d2 0x400b892f12ba 0x7e00b892f05e2) (w 0x18b451985b305d9 0x207c00182fd001e 0xc4178800106d2 0x9e00f8017125e))))))) (q (q (q (q (q (q (w 0x210427f801d006d 0x415380d101b2 0x13fc576804c803b 0xca41a288411332) (w 0x30431d402b8a2a 0xaac1d782e90c7a 0xae444486010522 0x71c52789770ebe)) (q (w 0x290c3d987ab0f5a 0x16cc00e802b1782 0x251c30b89650c5a 0x239c153861b014a) (w 0xfc40f801f004e 0xc497803106d2 0x7f400782b500c6 0x400b8011123e))) (q (q (w 0x7e0008020803b 0x5c00887890039 0x204a00bc001001e 0xda419a8a5706ee) (w 0x1c48c8077122e 0xad403184950926 0x2af43118795149e 0x265a00ec0010c0e)) (q (w 0x2f7a010c07b0c36 0x18b41288b010486 0x1ec010801c804f 0x150400e40218006) (w 0x261c065802713f2 0x1e543c5881d0e32 0x214431182fb05fa 0x6c44968335007a)))) (q (q (q (w 0x400186070042 0x24d41b48818803b 0x1c1b488128043 0x1ec013c001092a) (w 0xda440e402d82d6 0x5e40b5802d1276 0xab200ec001003a 0x1e1c04182e90196)) (q (w 0x2a142b18607109a 0x97c15187950e32 0xb60008003003a 0x20c0c580cb0081) (w 0x24d2018c00102e6 0xc43168023016a 0xc62b185d1079a 0xde03b8319122d))) (q (q (w 0xdc03282870041 0x3c00180310582 0x86000825f0ba2 0xc600186370015) (w 0x440983691229 0x26d406582b2806f 0xf6000818b102e 0x15c020c00106d1)) (q (w 0xdc0b3819f007a 0xb40bc80210062 0x1c6436f81b3150a 0xa8c12f87950f26) (w 0x7ec001801d0ba2 0x3c00b82b506c6 0x245a00ec00f091a 0x186c010cabd0706))))) (q (q (q (q (w 0xc00380d501b2 0x1ec489807700f6 0x2362016c4950236 0x32c40b403183fe) (w 0x401b89f903ca 0x840f28934806f 0xad403180d9018e 0x1662010c5630c0e)) (q (w 0x24d441c807d16e2 0xf60008003122a 0x152c0268601079d 0x16cc27f81870652) (w 0x245c41a81c30416 0x124c010803d03ca 0x1e5452785630062 0xa8c3c5898713ca))) (q (q (w 0x372010c003005a 0x180435182bb0e3a 0x153c2a5859f16fe 0x16cc19f83430342) (w 0x24a449381c30416 0x293c2b182b500c6 0x1e2c4c389e50f2a 0xc01680210546)) (q (w 0xc630b808c8043 0x1f3424980050315 0x198c03b80311266 0xa8c3ca86df0386) (w 0x5dc0b685630006 0x186c002c02d0042 0x18dc00589128043 0x14001802d0ba2)))) (q (q (q (w 0x840078017003a 0x12540078017003a 0x16007848d001e 0x4440f83690ead) (w 0x2e000800f000a 0x40028025001d 0x125c10c8a44803b 0x17e41488421095a)) (q (w 0x141c14b8c090e1e 0xbf40b58335141a 0x18b40e182b500c6 0x2241d980448043) (w 0x2dc0d386cb0d1e 0x1b6c35e810d0162 0x36434887050e0e 0x5442087d502ae))) (q (q (w 0x18c3428019061a 0x157c0e18065056a 0x1e5c4ae40158002 0x84473802b002a) (w 0x150403289510c5a 0xbc448f855f0386 0x4400b800f0006 0x7449e803f0016)) (q (w 0xbb40008005125e 0x443c48005125e 0x16000800f000a 0x1fc424480290fdd) (w 0x3243f8400b8192 0x143f3400f800a 0x3dc1628116802b 0x23e44df877b00a6)))))) (q (q (q (q (q (w 0x269409f812b0012 0x6241d184a10ff6 0x121401787ef02c6 0xc30386370912) (w 0x1400a80010016 0x2e0038009801e 0x2400580e903c1 0x2e004848d000a)) (q (w 0xca007c25f1509 0x4ac01340158c3e 0x5e0048123000e 0x6603d861f1225) (w 0x45a00ec0371029 0x4fc075801b00a6 0x128441b89bf134a 0x244c06381510746))) (q (q (w 0x3c30f892711b6 0x181c31187950e32 0xd401d861d0006 0x1864093400f8002) (w 0x1c00c801d001e 0x5c24a80150926 0x2424680090016 0x2af403d8944800f)) (q (w 0x5400385630aba 0x1e004800b0c3a 0x327446740098ffa 0x443c48007000a) (w 0x160008009000e 0x1f9c3fa80230ff5 0x1430887f0800f 0x2e30880048013)))) (q (q (q (w 0x81411785e303b5 0x14ec29c80cb0752 0x894155862b055e 0xc31b81fd057e) (w 0x3e00080050c1e 0x205410983691249 0x24cc032855f0042 0xc03d860d1226)) (q (w 0x1430789271252 0x18dc17540118002 0x5600080050006 0x3c0e180110205) (w 0x2c49388c306c6 0x46002860f0012 0x2c46d821116b9 0x400880050aee))) (q (q (w 0xdec184800c802f 0x415f862b0556 0x236c4c7801b001b 0x184415f8225003e) (w 0x66000800503fa 0x93c2228a290cc5 0x61c0c183890f9a 0x20dc10989250d06)) (q (w 0x16cc5218329068a 0xbac49989130c5a 0x70c00186370c1a 0x249c49685590422) (w 0x236c00080050c1e 0x5c00c800b1186 0x3a004c0090022 0x2174141400b86c6))))) (q (q (q (q (w 0x3fc0ab81850f6a 0x1f6c17e810b0fba 0x1fd43f7855f0082 0x183c2d5802f0cfe) (w 0x1ec02088a28023 0x2c03d80110916 0x5e0048003000a 0x2b6c15e89bb0ca5)) (q (w 0x37c24581c31026 0x18dc00880170452 0xc005860f0012 0x46002807b066a) (w 0x5e26e8ac90ff5 0x141d1857d0025 0x2c6c00340138002 0x183c00b802f0026))) (q (q (w 0x18b40058009000a 0x183c3fa80110006 0x4c49d4007800a 0x293c3d98bc1123a) (w 0x37c24581c3057a 0x8a200bc003090e 0x5c00cc9350026 0xcd424380050c1e)) (q (w 0x2c0048011000e 0x2e6108004800f 0x2a008c0150b55 0x1834445400b800e) (w 0x1c002807b002f 0x57200ec0090016 0x1c00280170026 0x1e004800b003a)))) (q (q (q (w 0x3d4004400b8fce 0x2200bc00b000e 0x171a00ec00b090e 0x7446280218026) (w 0x24003800b002e 0x2e0728008800f 0x1fba00bc2110fd1 0x14001863705d6)) (q (w 0x2c008401d8002 0x2e00484870012 0x7c00d800d001d 0x89415f898f03fa) (w 0x2092006c001000a 0x4002802f002e 0x174403d86c70916 0x93c07d400f800a))) (q (q (w 0x81c3bb80390fba 0x844341860d1002 0x741d8800d0fd2 0x1fdc607802f0ff6) (w 0x3c03180050006 0x4c46e40118002 0x5a4054401391b2 0x17c1308813015e)) (q (w 0xfd44528041061e 0x18b42d98207174e 0x245430686831246 0x15640098211002a) (w 0xc24581c30236 0x4406f800f000a 0x1c005800d0012 0x3c00880190002)))))))) (q (w 0x24002860f0016 0x20940104003800e 0x22ec108800b118a 0x2400380030fce) (w 0x143098001000a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h76 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3939 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1041,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z284,Z4016,Z284,Z284⟩,Z1228,(R (R Z2218 u105 105) u108 108),Z3308⟩,⟨⟨(R u44 Z569 44),Z4094,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1518,Z2416,Z3574⟩,⟨Z807,Z1653,(R u114 Z2689 114),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),(R u37 Z1972 37),Z3052⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,(R Z1314 u28 28),(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1544,Z2475,Z3649⟩,⟨Z894,Z1751,(R Z2776 u50 50),Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1154,Z2025,Z3183⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,(R u123 Z1385 123),(R u106 Z2366 106),Z3454⟩,⟨⟨Z724,Z4140,Z724,Z724⟩,Z1569,Z2594,Z3722⟩,⟨Z944,Z1799,Z2829,Z3901⟩⟩,⟨⟨⟨Z159,Z3997,Z159,Z159⟩,Z1201,Z2055,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,(R u21 Z1449 21),Z2392,Z3517⟩,⟨⟨Z783,Z4164,Z783,Z783⟩,Z1601,Z2664,Z3789⟩,⟨Z1002,(R Z1870 u108 108),Z2899,(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u57 Z2950 57)⟩,⟨⟨Z305,Z4020,Z305,Z305⟩,Z1232,(R u44 Z2231 44),Z3312⟩,⟨⟨(R u44 Z578 44),Z4098,(R u44 Z578 44),(R u44 Z578 44)⟩,Z1527,Z2421,Z3579⟩,⟨Z817,Z1657,Z2693,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3963,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u123 Z3087 123)⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2344,Z3341⟩,⟨⟨Z694,Z4127,Z694,Z694⟩,Z1553,(R Z2484 u108 108),Z3663⟩,⟨Z920,(R u114 (R u106 Z1755 106) 114),(R u114 Z2792 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),Z2033,Z3204⟩,⟨⟨(R u106 Z503 106),Z4059,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1424,Z2370,Z3467⟩,⟨⟨Z763,Z4152,Z763,Z763⟩,Z1574,(R Z2615 u59 59),Z3752⟩,⟨Z956,Z1814,Z2840,Z3905⟩⟩,⟨⟨⟨Z173,Z4003,Z173,Z173⟩,Z1213,(R u57 Z2080 57),Z3296⟩,⟨⟨Z538,Z4077,Z538,Z538⟩,Z1500,Z2399,Z3524⟩,⟨Z788,(R (R Z1628 u28 28) u64 64),(R Z2670 u50 50),Z3797⟩,⟨(R Z1015 u28 28),(R u101 Z1889 101),Z2906,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1940 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,(R u57 Z1248 57),(R u44 Z2241 44),Z3318⟩,⟨⟨Z621,Z4102,Z621,Z621⟩,Z1533,Z2427,Z3614⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,(R (R Z1339 u89 89) u122 122),(R Z2352 u42 42),Z3412⟩,⟨⟨Z701,Z4131,Z701,Z701⟩,Z1558,(R u114 Z2579 114),Z3672⟩,⟨(R u114 Z925 114),Z1773,Z2806,Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,Z2045,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,Z1431,(R u106 Z2374 106),Z3498⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1584,(R Z2620 u59 59),Z3759⟩,⟨Z967,Z1851,Z2859,Z3913⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,Z1218,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3300⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,Z1507,Z2404,Z3546⟩,⟨Z792,Z1634,Z2679,Z3823⟩,⟨Z1029,(R u101 Z1894 101),Z2910,(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z396,Z4031,Z396,Z396⟩,(R Z1309 u28 28),(R u37 Z2287 37),Z3326⟩,⟨⟨Z648,Z4108,Z648,Z648⟩,Z1540,(R u44 Z2442 44),Z3619⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3972,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1141 21),Z2011,(R Z3179 u64 64)⟩,⟨⟨Z471,Z4049,Z471,Z471⟩,(R (R Z1364 u28 28) u59 59),Z2359,Z3434⟩,⟨⟨Z710,Z4136,Z710,Z710⟩,Z1562,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3703⟩,⟨Z930,Z1788,Z2814,Z3897⟩⟩,⟨⟨⟨Z149,Z3991,Z149,Z149⟩,Z1195,Z2050,Z3231⟩,⟨⟨Z518,Z4067,Z518,Z518⟩,(R Z1441 u76 76),Z2385,Z3510⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1589,Z2654,Z3774⟩,⟨Z985,(R Z1866 u108 108),(R Z2880 u64 64),Z3917⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4012,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1224,(R u44 Z2175 44),Z3304⟩,⟨⟨(R Z561 u76 76),Z4089,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1513,Z2412,Z3568⟩,⟨Z796,Z1644,(R u114 Z2685 114),Z3829⟩,⟨Z1037,(R u101 Z1901 101),(R u57 Z2918 57),(R Z3935 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3940,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1931,(R u57 Z2928 57)⟩,⟨⟨Z287,Z4017,Z287,Z287⟩,Z1229,(R u44 Z2228 44),Z3309⟩,⟨⟨Z570,Z4095,Z570,Z570⟩,Z1519,Z2417,Z3575⟩,⟨Z811,Z1654,Z2690,Z3839⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3960,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1103 85),Z1983,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,Z1325,Z2329,Z3334⟩,⟨⟨Z671,Z4113,Z671,Z671⟩,Z1545,Z2481,Z3651⟩,⟨Z897,(R u114 (R u106 Z1752 106) 114),(R Z2778 u50 50),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2028,(R Z3184 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4055,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1388 u89 89),(R u106 Z2367 106),Z3456⟩,⟨⟨Z730,Z4149,Z730,Z730⟩,Z1571,Z2601,Z3724⟩,⟨Z945,Z1800,Z2832,Z3902⟩⟩,⟨⟨⟨Z160,Z3998,Z160,Z160⟩,Z1202,Z2056,(R Z3237 u59 59)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u85 Z1475 85),Z2394,Z3519⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1606,Z2665,Z3792⟩,⟨(R Z1011 u28 28),(R u37 Z1875 37),Z2900,(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),(R u101 Z1936 101),(R u57 Z2953 57)⟩,⟨⟨Z309,Z4021,Z309,Z309⟩,(R u57 Z1239 57),(R u44 Z2232 44),Z3314⟩,⟨⟨(R u44 Z583 44),Z4099,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1529,Z2424,Z3598⟩,⟨Z818,Z1658,Z2698,Z3858⟩⟩,⟨⟨⟨Z61,Z3964,Z61,Z61⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u89 89) u122 122),Z2345,Z3347⟩,⟨⟨Z697,Z4128,Z697,Z697⟩,Z1554,(R Z2486 u108 108),Z3665⟩,⟨(R u114 Z922 114),(R u114 (R u106 Z1758 106) 114),(R u114 Z2796 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),Z2042,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u106 Z504 106),Z4060,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1425,Z2371,Z3488⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1579,(R Z2616 u59 59),Z3753⟩,⟨Z957,Z1817,Z2854,Z3906⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,Z1214,(R Z2086 u42 42),Z3297⟩,⟨⟨Z550,Z4078,Z550,Z550⟩,Z1501,Z2400,Z3525⟩,⟨Z789,(R (R Z1629 u28 28) u64 64),(R u114 Z2675 114),Z3810⟩,⟨Z1026,(R u101 Z1890 101),Z2907,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1957,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z344,Z4027,Z344,Z344⟩,(R u57 Z1251 57),(R u44 Z2242 44),Z3321⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,Z1536,Z2434,Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3968,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨⟨Z462,Z4046,Z462,Z462⟩,(R Z1340 u122 122),(R Z2355 u42 42),Z3428⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,Z1559,(R u114 Z2580 114),Z3684⟩,⟨Z926,Z1775,Z2811,Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,Z2046,(R Z3210 u122 122)⟩,⟨⟨Z513,Z4064,Z513,Z513⟩,Z1433,Z2375,Z3500⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1585,Z2647,Z3762⟩,⟨Z968,Z1854,Z2860,Z3914⟩⟩,⟨⟨⟨Z183,Z4009,Z183,Z183⟩,Z1219,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3301⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,Z1510,Z2406,Z3563⟩,⟨Z793,Z1637,Z2681,Z3825⟩,⟨Z1030,(R u101 Z1895 101),Z2911,(R Z3931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z400,Z4032,Z400,Z400⟩,(R Z1310 u28 28),(R u101 Z2304 101),Z3327⟩,⟨⟨(R Z665 u69 69),Z4109,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1541,(R Z2459 u64 64),Z3620⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1142 21),Z2019,(R Z3180 u64 64)⟩,⟨⟨Z473,Z4050,Z473,Z473⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2361 106),Z3436⟩,⟨⟨Z715,Z4137,Z715,Z715⟩,Z1563,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3716⟩,⟨Z936,Z1796,Z2815,Z3898⟩⟩,⟨⟨⟨Z152,Z3992,Z152,Z152⟩,Z1197,Z2051,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R Z1444 u76 76),Z2387,Z3512⟩,⟨⟨Z779,Z4161,Z779,Z779⟩,Z1591,Z2655,Z3784⟩,⟨Z988,Z1867,(R Z2881 u64 64),(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z258,Z4013,Z258,Z258⟩,Z1225,(R u44 Z2177 44),Z3305⟩,⟨⟨(R Z563 u76 76),Z4090,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1515,Z2413,Z3569⟩,⟨Z797,Z1647,(R u114 Z2686 114),Z3830⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),(R Z3936 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z288,Z4018,Z288,Z288⟩,Z1230,(R u44 Z2229 44),Z3310⟩,⟨⟨(R u44 Z572 44),Z4096,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1520,Z2418,Z3577⟩,⟨Z812,Z1655,Z2691,Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u123 Z3083 123)⟩,⟨⟨(R u1 Z408 1),Z4037,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1326,Z2339,Z3337⟩,⟨⟨Z674,Z4124,Z674,Z674⟩,Z1546,(R Z2482 u108 108),Z3652⟩,⟨(R Z906 u50 50),(R u106 Z1753 106),(R u114 Z2790 114),Z3879⟩⟩,⟨⟨⟨Z113,Z3980,Z113,Z113⟩,(R u85 Z1157 85),Z2030,Z3199⟩,⟨⟨(R u106 Z495 106),Z4056,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1421,(R u106 Z2368 106),Z3458⟩,⟨⟨Z734,Z4150,Z734,Z734⟩,Z1572,Z2610,Z3742⟩,⟨Z946,Z1801,Z2837,Z3903⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,Z1203,Z2057,(R Z3261 u125 125)⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,(R u85 Z1481 85),Z2395,Z3521⟩,⟨⟨Z785,Z4166,Z785,Z785⟩,Z1609,Z2666,Z3793⟩,⟨(R Z1013 u28 28),(R u37 Z1879 37),Z2903,(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z331,Z4022,Z331,Z331⟩,(R u57 Z1242 57),(R u44 Z2233 44),Z3315⟩,⟨⟨(R Z586 u28 28),Z4100,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1530,Z2425,Z3608⟩,⟨Z819,Z1659,Z2700,Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4043,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1337 u89 89) u122 122),Z2349,Z3351⟩,⟨⟨Z698,Z4129,Z698,Z698⟩,Z1556,(R Z2487 u108 108),Z3668⟩,⟨Z923,Z1765,(R u114 Z2797 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,Z2043,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u106 Z505 106),Z4061,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1427,(R u106 Z2372 106),Z3491⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,Z1580,(R Z2618 u59 59),Z3756⟩,⟨Z959,Z1818,Z2855,Z3908⟩⟩,⟨⟨⟨Z177,Z4006,Z177,Z177⟩,Z1216,(R u106 Z2161 106),Z3298⟩,⟨⟨Z551,Z4079,Z551,Z551⟩,Z1504,Z2401,Z3540⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),(R u114 Z2676 114),Z3817⟩,⟨Z1027,(R u101 Z1891 101),Z2908,(R Z3927 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z1958,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z352 u69 69),Z4029,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,(R u44 Z2243 44),Z3322⟩,⟨⟨Z645,Z4105,Z645,Z645⟩,Z1537,Z2435,Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3969,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨⟨Z465,Z4047,Z465,Z465⟩,Z1341,(R u106 Z2356 106),Z3432⟩,⟨⟨Z704,Z4134,Z704,Z704⟩,Z1560,(R u114 Z2586 114),Z3694⟩,⟨(R u114 Z927 114),Z1782,Z2812,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,Z1190,Z2048,Z3211⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,Z1435,Z2379,Z3501⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1586,Z2652,Z3763⟩,⟨Z970,Z1863,Z2863,Z3915⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,Z1222,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3302⟩,⟨⟨(R Z559 u76 76),Z4085,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1511,Z2409,Z3564⟩,⟨Z794,Z1640,Z2683,Z3826⟩,⟨Z1033,(R u101 Z1896 101),(R u57 Z2915 57),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R Z1311 u28 28),(R u101 Z2311 101),Z3328⟩,⟨⟨(R Z666 u69 69),Z4110,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1542,Z2464,Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1749 106),Z2767,Z3874⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,(R u21 Z1143 21),Z2021,(R Z3181 u64 64)⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2362 106),Z3437⟩,⟨⟨Z719,Z4138,Z719,Z719⟩,Z1565,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3719⟩,⟨Z941,Z1797,Z2823,Z3899⟩⟩,⟨⟨⟨Z155,Z3993,Z155,Z155⟩,Z1199,Z2052,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z520,Z4070,Z520,Z520⟩,(R Z1445 u76 76),Z2388,Z3514⟩,⟨⟨Z780,Z4162,Z780,Z780⟩,Z1596,Z2656,Z3786⟩,⟨Z989,(R Z1868 u108 108),(R Z2884 u64 64),(R Z3919 u76 76)⟩⟩,⟨⟨⟨Z261,Z4014,Z261,Z261⟩,Z1226,(R u44 Z2179 44),Z3306⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,Z1516,Z2414,Z3570⟩,⟨Z805,Z1649,(R u114 Z2687 114),Z3832⟩,⟨Z1039,(R u37 Z1907 37),(R u57 Z2925 57),(R Z3937 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u101 Z1933 101),(R u57 Z2947 57)⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,(R u44 Z2230 44),Z3311⟩,⟨⟨(R u44 Z574 44),Z4097,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1521,Z2420,Z3578⟩,⟨Z813,Z1656,Z2692,Z3841⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3962,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R u123 Z3085 123)⟩,⟨⟨Z429,Z4038,Z429,Z429⟩,Z1328,Z2343,Z3339⟩,⟨⟨Z684,Z4126,Z684,Z684⟩,Z1550,(R Z2483 u108 108),Z3661⟩,⟨(R Z908 u50 50),(R u114 Z1754 114),(R u114 Z2791 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3981,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),Z2031,Z3200⟩,⟨⟨Z502,Z4058,Z502,Z502⟩,Z1422,Z2369,Z3465⟩,⟨⟨Z747,Z4151,Z747,Z747⟩,Z1573,Z2613,Z3747⟩,⟨Z954,Z1809,Z2838,Z3904⟩⟩,⟨⟨⟨Z163,Z4000,Z163,Z163⟩,Z1205,Z2060,Z3293⟩,⟨⟨Z532,Z4076,Z532,Z532⟩,(R u85 Z1487 85),Z2398,Z3522⟩,⟨⟨Z787,Z4167,Z787,Z787⟩,Z1620,Z2667,Z3794⟩,⟨(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),Z2904,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,(R u57 Z1245 57),(R u44 Z2240 44),Z3317⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,Z1532,Z2426,Z3610⟩,⟨Z823,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3966,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,(R (R Z1338 u89 89) u122 122),(R Z2351 u42 42),Z3403⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,Z1557,(R Z2511 u50 50),Z3670⟩,⟨(R u114 Z924 114),Z1771,Z2803,Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3985,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2044,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z506 u76 76),Z4062,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1429,(R u106 Z2373 106),Z3495⟩,⟨⟨Z773,Z4155,Z773,Z773⟩,Z1582,(R Z2619 u59 59),Z3758⟩,⟨Z962,Z1841,Z2858,Z3909⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z1217,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3299⟩,⟨⟨Z555,Z4080,Z555,Z555⟩,Z1506,Z2402,Z3545⟩,⟨Z791,(R (R Z1632 u28 28) u64 64),(R u114 Z2677 114),Z3820⟩,⟨Z1028,(R u101 Z1892 101),Z2909,(R Z3928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z353,Z4030,Z353,Z353⟩,Z1305,(R u37 Z2278 37),Z3325⟩,⟨⟨Z647,Z4107,Z647,Z647⟩,Z1539,(R u44 Z2440 44),Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3971,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1140 21),Z2009,Z3158⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,(R (R Z1363 u28 28) u59 59),Z2358,Z3433⟩,⟨⟨Z709,Z4135,Z709,Z709⟩,Z1561,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3701⟩,⟨(R u114 Z929 114),Z1787,Z2813,Z3896⟩⟩,⟨⟨⟨Z146,Z3990,Z146,Z146⟩,Z1191,Z2049,Z3227⟩,⟨⟨Z517,Z4066,Z517,Z517⟩,Z1438,Z2382,Z3508⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1587,Z2653,Z3767⟩,⟨Z984,(R Z1865 u108 108),Z2872,Z3916⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4011,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1223,Z2170,Z3303⟩,⟨⟨(R Z560 u76 76),Z4086,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1512,Z2411,Z3566⟩,⟨Z795,Z1641,(R u114 Z2684 114),Z3828⟩,⟨Z1036,(R u101 Z1898 101),(R u57 Z2916 57),(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z403,Z4034,Z403,Z403⟩,(R Z1312 u28 28),(R u101 Z2317 101),Z3331⟩,⟨⟨(R Z669 u69 69),Z4111,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,Z2469,Z3645⟩,⟨Z883,(R u114 Z1750 114),Z2768,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),Z2023,(R Z3182 u64 64)⟩,⟨⟨(R Z481 u42 42),Z4052,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1367 u59 59),Z2365,Z3439⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,Z1566,(R (R u114 Z2593 114) u122 122),Z3721⟩,⟨Z943,Z1798,Z2824,Z3900⟩⟩,⟨⟨⟨Z158,Z3994,Z158,Z158⟩,Z1200,Z2054,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,(R Z1446 u76 76),Z2390,Z3515⟩,⟨⟨Z782,Z4163,Z782,Z782⟩,Z1598,Z2657,Z3787⟩,⟨Z990,(R Z1869 u108 108),(R Z2885 u64 64),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z262,Z4015,Z262,Z262⟩,Z1227,(R Z2196 u59 59),Z3307⟩,⟨⟨Z567,Z4093,Z567,Z567⟩,Z1517,Z2415,Z3572⟩,⟨Z806,Z1650,(R u114 Z2688 114),Z3833⟩,⟨Z1040,(R u37 Z1908 37),(R u57 Z2926 57),(R Z3938 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
