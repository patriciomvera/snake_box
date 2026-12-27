import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 57349) (lf 57349)) (node (lf 1433773) (lf 139653412798566) (lf 1433773) (lf 1433773)) (lf 13758931085) (lf 139104396091597)) (node (node (lf 95118293082253) (lf 9664225296) (lf 95118293082253) (lf 95118293082253)) (lf 434227) (lf 14832803989) (lf 2023651)) (node (node (lf 118208171532435) (lf 11274616867) (lf 118208171532435) (lf 118208171532435)) (lf 68723570745373) (lf 139103322218701) (lf 1153060609606910172)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 13758963909) (lf 61029942616103) (lf 3227925))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 16040730831) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 12885426200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173652) (lf 14430036119) (lf 8523817079)) (node (node (lf 10404224882845128286226) (lf 15033720928) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971869) (lf 69825498701903) (lf 9445881521099734106334)) (node (node (lf 1008894837821505680) (lf 15436636262) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 127007486189767) (lf 9076870068535266164902) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3391859) (lf 2617368583) (lf 2617368583)) (lf 11745419407) (lf 62127843385361) (lf 13577312605488510992464)) (node (node (lf 46732801122323) (lf 10940022812) (lf 46732801122323) (lf 46732801122323)) (lf 532505) (lf 1794139) (lf 2039929)) (node (node (lf 85837127663781805736280076) (lf 13087604776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1144019321196232862) (lf 122610245099679) (lf 141304224751857)) (node (node (lf 99517145063557) (lf 13422649416) (lf 99517145063557) (lf 99517145063557)) (lf 13490512069) (lf 15638257833) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 40133852274697) (lf 40133852274697)) (lf 97318524493969) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 954848892909928580) (lf 10603487262) (lf 954848892909928580) (lf 954848892909928580)) (lf 12819341499) (lf 53332555816989) (lf 16846119099)) (node (node (lf 105014032031895) (lf 116560312827956) (lf 105014032031895) (lf 105014032031895)) (lf 1153027620231053472) (lf 15101304993) (lf 3252619)) (node (node (lf 783718705347707014) (lf 15772336214) (lf 783718705347707014) (lf 783718705347707014)) (lf 1794243) (lf 893035) (lf 3260747)))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1532079) (lf 16644923512) (lf 1532079) (lf 1532079)) (lf 8707854109071898083468) (lf 15906480301)) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 47834326425623) (lf 2056403)) (node (node (lf 18143619768341) (lf 12885426211) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472891) (lf 139103053652125) (lf 1153060608667254972)) (node (node (lf 35736342700049) (lf 136352327729216) (lf 35736342700049) (lf 35736342700049)) (lf 13758931077) (lf 108203214782563847118798886) (lf 3408153))) (node (node (node (lf 78582687194285503361908741) (lf 3178861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8707709976289488437388) (lf 16040845519) (lf 140203907735727)) (node (node (lf 1812111379) (lf 14227767320) (lf 1812111379) (lf 1812111379)) (lf 417815) (lf 16711868629) (lf 8523800679)) (node (node (lf 120407194837147) (lf 1925283) (lf 120407194837147) (lf 120407194837147)) (lf 8523358271) (lf 52232909938719) (lf 9445881518900173848766)) (node (node (lf 811043) (lf 16107044931) (lf 811043) (lf 811043)) (lf 118211393151111) (lf 62129454243913) (lf 3457325))) (node (node (node (lf 11208302727) (lf 3408249) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 46732801155093) (lf 10469531676) (lf 46732801155093) (lf 46732801155093)) (lf 991257) (lf 6107586587) (lf 140754200477928)) (node (node (lf 121506572230805) (lf 123156577386536) (lf 121506572230805) (lf 121506572230805)) (lf 11806208975238779502624) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 12148121765) (lf 139651399532616) (lf 12148121765) (lf 12148121765)) (lf 14027399305) (lf 136904835915945) (lf 3227973))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 14698602707) (lf 958547)) (node (node (lf 1677910035) (lf 105563719991326) (lf 1677910035) (lf 1677910035)) (lf 12819325083) (lf 53332555767885) (lf 68726792364093)) (node (node (lf 8191210140627843104910) (lf 12080472116) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 581699) (lf 1859683) (lf 3391749)) (node (node (lf 3288670217) (lf 139652339056726) (lf 3288670217) (lf 3288670217)) (lf 5436448837) (lf 1941739) (lf 3375445)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 7449747535) (lf 69826572574823)) (node (node (lf 113810124972175) (lf 138548129792016) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 12618104419007622332438) (lf 1728691)) (node (node (lf 2214797333) (lf 1597603) (lf 2214797333) (lf 2214797333)) (lf 106115557138605) (lf 9298167940976408625308) (lf 69826438225983)) (node (node (lf 87045020344130017658339344) (lf 13423370312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 47834058006599) (lf 131407277777095) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 53331750412361) (lf 131407143362735)) (node (node (lf 14161191059) (lf 876568) (lf 14161191059) (lf 14161191059)) (lf 4228276247) (lf 15101239497) (lf 974951)) (node (node (lf 120409073901723) (lf 16644333688) (lf 120409073901723) (lf 120409073901723)) (lf 8523341855) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 1859747) (lf 16912449603) (lf 1859747) (lf 1859747)) (lf 8486430125394151096454) (lf 57731273269289) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (lf 62125695688721) (lf 132506252353681) (lf 141303419363505)) (node (node (lf 83417800140907063963435012) (lf 117658213859356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120606761) (lf 16846151899) (lf 8389615675)) (node (node (lf 8117414157133615939732) (lf 131952670539816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557105825) (lf 53332689952801) (lf 141303956119745)) (node (node (lf 1368103) (lf 15772319828) (lf 1368103) (lf 1368103)) (lf 12175328519692063703106) (lf 16175145129) (lf 3408201))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607917) (lf 51132995625029) (lf 1007715)) (node (node (lf 47830836387863) (lf 116558836432926) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029082) (lf 53332555702301) (lf 14020088513050138345532)) (node (node (lf 18144022470681) (lf 138550545711156) (lf 18144022470681) (lf 18144022470681)) (lf 1630403) (lf 15906414757) (lf 3547567)) (node (node (lf 792726454291169416) (lf 131956428636256) (lf 792726454291169416) (lf 792726454291169416)) (lf 7315497029) (lf 1941613) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 139654620758136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 7449862223) (lf 69826572574767)) (node (node (lf 44531361882121) (lf 286744) (lf 44531361882121) (lf 44531361882121)) (lf 103915996995733) (lf 14430134471) (lf 8389566549)) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 53332690034719) (lf 14093884496544365527102)) (node (node (lf 123708011454623) (lf 14362894422) (lf 123708011454623) (lf 123708011454623)) (lf 56629748359175) (lf 9076870068535266394310) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 62128917192781) (lf 9372022478413690945710)) (node (node (lf 7748434236364146507923) (lf 16912449560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 434217) (lf 123159665344712) (lf 16712130775)) (node (node (lf 33537319477275) (lf 17046986878) (lf 33537319477275) (lf 33537319477275)) (lf 140200686117039) (lf 123710025162911) (lf 141304358969537)) (node (node (lf 10773096719422698307588) (lf 116561655005256) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12101424440460528091144) (lf 66527500509225) (lf 3506487))) (node (node (node (lf 40134925950983) (lf 3391869) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446953) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 117110136283283) (lf 131951865233436) (lf 117110136283283) (lf 117110136283283)) (lf 8120508441) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (lf 869299194305052832) (lf 1585320401323032608) (lf 3162371)) (node (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925325) (lf 136905372803273) (lf 3539273))) (node (node (node (lf 24740152582149) (lf 10939924496) (lf 24740152582149) (lf 24740152582149)) (lf 8855234388183685070992) (lf 12544308434414017740820) (lf 811059)) (node (node (lf 5838659603) (lf 10604077086) (lf 5838659603) (lf 5838659603)) (lf 68723839311925) (lf 139103322218715) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 109964048269376) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 129757540286628) (lf 3522833)) (node (node (lf 1044931881915957384) (lf 15435915366) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15906513101) (lf 13429788191944845393964) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 1417379) (lf 16107044971) (lf 1417379) (lf 1417379)) (lf 15906611405) (lf 139104396091565)) (node (node (lf 112710479126669) (lf 13087408144) (lf 112710479126669) (lf 112710479126669)) (lf 3557187603) (lf 14295802005) (lf 2023635)) (node (node (lf 118208171532423) (lf 11275624488) (lf 118208171532423) (lf 118208171532423)) (lf 95507501207548606221221916) (lf 139103322218653) (lf 1153060609606910140)) (node (node (lf 53328528777241) (lf 12885778496) (lf 53328528777241) (lf 53328528777241)) (lf 14295834821) (lf 61029808365639) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (lf 15906218149) (lf 14966972615) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 548888) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 99517749035156) (lf 9076798001593970114710) (lf 8121147495)) (node (node (lf 10404369013426501148690) (lf 15435874339) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905906333) (lf 53332689936415) (lf 9445881521099734106302)) (node (node (lf 303139) (lf 876611) (lf 303139) (lf 303139)) (lf 127008023060679) (lf 9076870067985174806694) (lf 3244331))) (node (node (node (lf 4764917767) (lf 3506547) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 62128917192721) (lf 13577312605488510992432)) (node (node (lf 29139004497941) (lf 92369446043676) (lf 29139004497941) (lf 29139004497941)) (lf 991297) (lf 6376104027) (lf 1693419988264583272)) (node (node (lf 85837127663780156267462668) (lf 109962437656616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1581121) (lf 140202699612319) (lf 141304224751841)) (node (node (lf 12148088997) (lf 131954818023496) (lf 12148088997) (lf 12148088997)) (lf 13490512009) (lf 136905372803303) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849705) (lf 5839151123) (lf 974965)) (node (node (lf 954862087049461892) (lf 10940039198) (lf 954862087049461892) (lf 954862087049461892)) (lf 12685107355) (lf 68725718605909) (lf 9372081034554964132026)) (node (node (lf 105014032031887) (lf 117659824472116) (lf 105014032031887) (lf 105014032031887)) (lf 1153027620096835744) (lf 15101206689) (lf 3293443)) (node (node (lf 1035923583015338118) (lf 131955757547606) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1925339) (lf 909419) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1925295) (lf 16912449643) (lf 1925295) (lf 1925295)) (lf 1695823) (lf 139104127393965)) (node (node (lf 43432789811215) (lf 123154966773776) (lf 43432789811215) (lf 43432789811215)) (lf 12148170899) (lf 12618104422856248672326) (lf 2056371)) (node (node (lf 2214797335) (lf 12886237248) (lf 2214797335) (lf 2214797335)) (lf 103916399665309) (lf 8265136760400524181660) (lf 2089087)) (node (node (lf 53328528744465) (lf 138551351017536) (lf 53328528744465) (lf 53328528744465)) (lf 14295801989) (lf 108203214755541699262988326) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 16040714383) (lf 132507191861423)) (node (node (lf 82814444134824463330082835) (lf 14362001432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 516135) (lf 15101255881) (lf 8523800663)) (node (node (lf 102814874558611) (lf 16107044899) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 69825364418639) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 16107724912) (lf 1351843) (lf 1351843)) (lf 127007486173319) (lf 62129454243881) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3424633) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 46731190509573) (lf 13087506460) (lf 46731190509573) (lf 46731190509573)) (lf 4362510377) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 121506840682645) (lf 126455112319016) (lf 121506840682645) (lf 121506840682645)) (lf 141300197744829) (lf 140202699514015) (lf 141304224555201)) (node (node (lf 11611185285) (lf 117661971955796) (lf 11611185285) (lf 11611185285)) (lf 15638012041) (lf 128108608430249) (lf 3227975))) (node (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 14430134419) (lf 1007735)) (node (node (lf 47830433718291) (lf 10603749406) (lf 47830433718291) (lf 47830433718291)) (lf 16845889723) (lf 68725987057749) (lf 14020088513050675347548)) (node (node (lf 8191210140627843072142) (lf 15772057652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 680003) (lf 13060772241828601151522) (lf 3416479)) (node (node (lf 7046832169) (lf 126458870415456) (lf 7046832169) (lf 7046832169)) (lf 6241787981) (lf 1958123) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 138554572243056) (lf 7315267629) (lf 7315267629)) (lf 6375989319) (lf 62129856897103)) (node (node (lf 96217938911367) (lf 139647641436176) (lf 96217938911367) (lf 96217938911367)) (lf 33538661834773) (lf 12618104422856248573974) (lf 1126035161941164210)) (node (node (lf 1677893641) (lf 13422362659) (lf 1677893641) (lf 1677893641)) (lf 106115557138589) (lf 1826911) (lf 14093884496544902529118)) (node (node (lf 88521357631633) (lf 14227767363) (lf 88521357631633) (lf 88521357631633)) (lf 56630151028807) (lf 128108608413863) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 62127843434569) (lf 140203773255855)) (node (node (lf 10403111059) (lf 1925144) (lf 10403111059) (lf 10403111059)) (lf 4228177943) (lf 16711950549) (lf 974935)) (node (node (lf 981886983818403986) (lf 16912449571) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115691405471) (lf 105785658223678075989245982) (lf 141304359002305)) (node (node (lf 1351717) (lf 16913031292) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 66528037642313) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 8855446076609906966728) (lf 141303419347153)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8120606745) (lf 14967070875) (lf 8523833435)) (node (node (lf 8117414157133615939724) (lf 136350717116456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 141300197728433) (lf 1585320401457348688) (lf 141303419248833)) (node (node (lf 6912548903) (lf 131955623329876) (lf 6912548903) (lf 6912548903)) (lf 1695949) (lf 16712016073) (lf 3424585))) (node (node (node (lf 900799099506311300) (lf 9663873040) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751733905) (lf 12544308438262509879364) (lf 1007699)) (node (node (lf 1677910023) (lf 117658348077086) (lf 1677910023) (lf 1677910023)) (lf 1548349) (lf 68725987057693) (lf 114852565098911132447113276)) (node (node (lf 53328528793629) (lf 139650057355316) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 129757943185604) (lf 3383707)) (node (node (lf 1044931881915957412) (lf 136354475212896) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5167947789) (lf 68727060930637) (lf 3539285)))) (node (node (node (node (lf 873787397950718084) (lf 3309923) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686309) (lf 139654889193596) (lf 11879686309) (lf 11879686309)) (lf 7449731087) (lf 69826438291535)) (node (node (lf 82209907429036952849055752) (lf 1335320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 99517816152213) (lf 14430134423) (lf 8389566517)) (node (node (lf 17044376608787) (lf 14362001443) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472861) (lf 53332690001999) (lf 14093884494345342271550)) (node (node (lf 106113677893777) (lf 15033172035) (lf 106113677893777) (lf 106113677893777)) (lf 56630687948871) (lf 9076870068535266394278) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 53331750395921) (lf 1974385)) (node (node (lf 1220629) (lf 17046683672) (lf 1220629) (lf 1220629)) (lf 434201) (lf 136354475983060) (lf 17114783975)) (node (node (lf 33537051025429) (lf 98967321215016) (lf 33537051025429) (lf 33537051025429)) (lf 140200686117023) (lf 140202833862863) (lf 141304358904033)) (node (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 12101532526851584983048) (lf 16175145191) (lf 3522871))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (lf 62125695639569) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (lf 4228358203) (lf 1810525) (lf 16980598971)) (node (node (lf 86441664369572614550798358) (lf 12080144436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620231151792) (lf 17248821471) (lf 3187075)) (node (node (lf 96218610196615) (lf 123159664394326) (lf 96218610196615) (lf 96218610196615)) (lf 1695939) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 9887797121270329483268) (lf 92368640737296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320592) (lf 12544308438262509764628) (lf 679987)) (node (node (lf 5838725143) (lf 131951999451166) (lf 5838725143) (lf 5838725143)) (lf 68723839311901) (lf 139103053766869) (lf 141304224653501)) (node (node (lf 53328528793617) (lf 116561118134336) (lf 53328528793617) (lf 53328528793617)) (lf 46734143692805) (lf 129757942939812) (lf 3490067)) (node (node (lf 1044931881915941000) (lf 131956831289446) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14027432077) (lf 16980517101) (lf 3473751))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 548871) (lf 548871)) (node (lf 1532077) (lf 16108052592) (lf 1532077) (lf 1532077)) (lf 14832738445) (lf 16980484301)) (node (node (lf 918828891648401540) (lf 109960827043856) (lf 918828891648401540) (lf 918828891648401540)) (lf 483379) (lf 990909030104334484) (lf 2023603)) (node (node (lf 86871553228934) (lf 12080021539) (lf 86871553228934) (lf 86871553228934)) (lf 106115557187765) (lf 139103053717709) (lf 1153060609606779068)) (node (node (lf 53328528777233) (lf 15772155968) (lf 53328528777233) (lf 53328528777233)) (lf 13490495621) (lf 61029808365607) (lf 3227927))) (node (node (node (lf 2483134469) (lf 3457383) (lf 2483134469) (lf 2483134469)) (lf 15906349229) (lf 16040714439) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 1597464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 15101255893) (lf 8121147479)) (node (node (lf 87421711769747) (lf 15436374118) (lf 87421711769747) (lf 87421711769747)) (lf 9298023808194401632412) (lf 69825498701855) (lf 9445881521099733975230)) (node (node (lf 319523) (lf 1925187) (lf 319523) (lf 319523)) (lf 127007083520135) (lf 1908841) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 132505178595529) (lf 13577312605488510795824)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 335897) (lf 6241869907) (lf 16712130793)) (node (node (lf 85837127663781805736230924) (lf 116559507521576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356260897) (lf 140202699579599) (lf 141304224751809)) (node (node (lf 11342749829) (lf 136352864600136) (lf 11342749829) (lf 11342749829)) (lf 14027399365) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783057) (lf 14430150867) (lf 1007733)) (node (node (lf 1237015) (lf 92369580261406) (lf 1237015) (lf 1237015)) (lf 16845873339) (lf 51133398294557) (lf 2072701)) (node (node (lf 7010483411371519295630) (lf 123157382692916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1597507) (lf 17248821409) (lf 3326211)) (node (node (lf 1384489) (lf 136353804124246) (lf 1384489) (lf 1384489)) (lf 1053962173398220994) (lf 876643) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1053944579064430754) (lf 16913358972) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 12550824083) (lf 12617996332616565440534) (lf 1859795)) (node (node (lf 1677910025) (lf 548899) (lf 1677910025) (lf 1677910025)) (lf 139100906021045) (lf 9298167940976811344028) (lf 69827243663455)) (node (node (lf 53330676293657) (lf 139650862661696) (lf 53330676293657) (lf 53330676293657)) (lf 7822338331541218279556) (lf 108203214782563847118569510) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (lf 516119) (lf 16711950551) (lf 1040503)) (node (node (lf 120407060603027) (lf 16107462768) (lf 120407060603027) (lf 120407060603027)) (lf 8523341883) (lf 52232641437727) (lf 141304359002361)) (node (node (lf 1368227) (lf 16643981379) (lf 1368227) (lf 1368227)) (lf 127008023044231) (lf 66527500755017) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 132506252353737) (lf 132507192107185)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (lf 4362510361) (lf 14967087323) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 11275165736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691323553) (lf 9371954918371161194702) (lf 141303956250849)) (node (node (lf 12148056197) (lf 123159530176596) (lf 12148056197) (lf 12148056197)) (lf 8560226109437932765320) (lf 16712081641) (lf 3342663))) (node (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 14698569875) (lf 974931)) (node (node (lf 17044108140551) (lf 13087522846) (lf 17044108140551) (lf 17044108140551)) (lf 12550824091) (lf 53332555767837) (lf 14020088513050675347516)) (node (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 811075) (lf 1892579) (lf 3449251)) (node (node (lf 97318121824421) (lf 15033262176) (lf 97318121824421) (lf 97318121824421)) (lf 7315529805) (lf 1925347) (lf 3424597)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 3020201997) (lf 139654083887216) (lf 3020201997) (lf 3020201997)) (lf 7449731143) (lf 62129856897071)) (node (node (lf 927837190414786694) (lf 10469212184) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094074901) (lf 103367511432038389123694614) (lf 8389599349)) (node (node (lf 2214797321) (lf 13423108168) (lf 2214797321) (lf 2214797321)) (lf 139101174472885) (lf 53332690034775) (lf 14093884496544902529086)) (node (node (lf 106113677910173) (lf 14228676692) (lf 106113677910173) (lf 106113677910173)) (lf 56630687899719) (lf 127008828350631) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 12013756563) (lf 16107044888) (lf 12013756563) (lf 12013756563)) (lf 11437512784544167936022) (lf 16711852233) (lf 17114800375)) (node (node (lf 981886983952621714) (lf 16912769148) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117051) (lf 140202833862875) (lf 141304358969585)) (node (node (lf 29140078338053) (lf 17046683715) (lf 29140078338053) (lf 29140078338053)) (lf 40136939708425) (lf 66528037642281) (lf 3408183))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 8855446076609906933904) (lf 141303419347121)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 4362412057) (lf 14698569883) (lf 8523833403)) (node (node (lf 8117414155484147122316) (lf 138549740404776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197728417) (lf 1585320401457348640) (lf 9482770506747171700960)) (node (node (lf 6912598055) (lf 136353669906516) (lf 6912598055) (lf 6912598055)) (lf 1679555) (lf 16712016041) (lf 3457353))) (node (node (node (lf 900812293645844612) (lf 85771570872336) (lf 900812293645844612) (lf 900812293645844612)) (lf 132504104607913) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 47830433718279) (lf 123155906297886) (lf 47830433718279) (lf 47830433718279)) (lf 68723570860085) (lf 68725718556749) (lf 14020088509751603462204)) (node (node (lf 18144022437905) (lf 12885450816) (lf 18144022437905) (lf 18144022437905)) (lf 1859779) (lf 129757943185572) (lf 3178765)) (node (node (lf 8560081976655523119240) (lf 138553498501216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027432133) (lf 68727060930605) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 100949364644900102929432590) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 11274616856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 14967038151) (lf 7852433461)) (node (node (lf 50029859676187) (lf 14362632278) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 69825498701911) (lf 115457101795695841518534718)) (node (node (lf 123708011454621) (lf 15033983072) (lf 123708011454621) (lf 123708011454621)) (lf 56630687883271) (lf 8781695141208057757862) (lf 3227943))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 46730922074131) (lf 86871887822876) (lf 46730922074131) (lf 46730922074131)) (lf 991285) (lf 136354475983048) (lf 17114783959)) (node (node (lf 33537319477269) (lf 105564391079976) (lf 33537319477269) (lf 33537319477269)) (lf 140200551866527) (lf 140202833862815) (lf 141304358904001)) (node (node (lf 95119098552453) (lf 123158724870216) (lf 95119098552453) (lf 95119098552453)) (lf 12101532530700077023240) (lf 16712016103) (lf 3178813))) (node (node (node (lf 40134925950981) (lf 3441021) (lf 40134925950981) (lf 40134925950981)) (lf 91880723694654925561987088) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 117110136348821) (lf 138548935098396) (lf 117110136348821) (lf 117110136348821)) (lf 4094124083) (lf 53332555817045) (lf 17114816731)) (node (node (lf 86441664369572614550765582) (lf 13087703092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1153027620231151776) (lf 15101321377) (lf 3219847)) (node (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 1794255) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 9887797121271134814221) (lf 98965710602256) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 8855301943827497287824) (lf 14295916741) (lf 111830139851395718072385586)) (node (node (lf 5838659591) (lf 136350046027806) (lf 5838659591) (lf 5838659591)) (lf 68723570810925) (lf 139103053766813) (lf 141304224522429)) (node (node (lf 53330676293663) (lf 117660629778496) (lf 53330676293663) (lf 53330676293663)) (lf 11953832472922519257092) (lf 1892455) (lf 3522835)) (node (node (lf 483373) (lf 136354877866086) (lf 483373) (lf 483373)) (lf 14832738501) (lf 16175177933) (lf 3490135))))) (node (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 1433763) (lf 16643981419) (lf 1433763) (lf 1433763)) (lf 15906480269) (lf 16980484269)) (node (node (lf 918828892453707908) (lf 116557896908816) (lf 918828892453707908) (lf 918828892453707908)) (lf 417811) (lf 1761367) (lf 2056419)) (node (node (lf 117657878806662) (lf 12080930868) (lf 117657878806662) (lf 117657878806662)) (lf 106115557187741) (lf 139103053717661) (lf 1139548160517701820)) (node (node (lf 53330676293661) (lf 131954281152576) (lf 53330676293661) (lf 53330676293661)) (lf 14295867589) (lf 108203214782563847118798918) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3506535) (lf 4630683653) (lf 4630683653)) (lf 15906218125) (lf 13893165199) (lf 140203907735759)) (node (node (lf 7674638256168252833928) (lf 13422362648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366241058964) (lf 14430150857) (lf 991351)) (node (node (lf 102815008792731) (lf 1335403) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 69825364451415) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 1597547) (lf 417827) (lf 417827)) (lf 127008023109831) (lf 66528037642343) (lf 3326251))) (node (node (node (lf 10134560903) (lf 3375481) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 46730922074117) (lf 105563585773596) (lf 46730922074117) (lf 46730922074117)) (lf 991273) (lf 6376087635) (lf 17249018089)) (node (node (lf 121506840682651) (lf 117659019165736) (lf 121506840682651) (lf 121506840682651)) (lf 4362575905) (lf 122609976598687) (lf 141304224686305)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (lf 13490495625) (lf 136904835915977) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 14295916691) (lf 958563)) (node (node (lf 17044108140563) (lf 98966650126366) (lf 17044108140563) (lf 17044108140563)) (lf 12819325107) (lf 68725718605853) (lf 68727329366077)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 565315) (lf 9445746397716005126304) (lf 3350935)) (node (node (lf 3288670247) (lf 138552827412566) (lf 3288670247) (lf 3288670247)) (lf 1679437) (lf 1007723) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 17046683755) (lf 1417261) (lf 1417261)) (lf 6376005711) (lf 1957999)) (node (node (lf 96217938927759) (lf 136349106503696) (lf 96217938927759) (lf 96217938927759)) (lf 837768498751226002) (lf 12618104422856248672278) (lf 1859763)) (node (node (lf 18143619751945) (lf 1335363) (lf 18143619751945) (lf 18143619751945)) (lf 139100906021021) (lf 9298167940976811278492) (lf 69826975227999)) (node (node (lf 53330676293649) (lf 13422362691) (lf 53330676293649) (lf 53330676293649)) (lf 1630279) (lf 108203214782563297027211302) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1712209) (lf 140203773452463)) (node (node (lf 10403094675) (lf 15435874328) (lf 10403094675) (lf 10403094675)) (lf 319511) (lf 16711868617) (lf 7986798679)) (node (node (lf 102815008776339) (lf 16643981347) (lf 102815008776339) (lf 102815008776339)) (lf 8523341871) (lf 69825364418591) (lf 141304359002353)) (node (node (lf 1466531) (lf 16644595832) (lf 1466531) (lf 1466531)) (lf 7896134315035445444742) (lf 66527500754985) (lf 3506485))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 132505178546321) (lf 132507192074417)) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (lf 3557105689) (lf 14832853147) (lf 8389615707)) (node (node (lf 8117288054694580748428) (lf 15771959336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197744817) (lf 1843297) (lf 141303956250817)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 647245) (lf 16175145161) (lf 3375433))) (node (node (node (lf 110512261111941) (lf 3506559) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 1744981) (lf 974899)) (node (node (lf 2080579607) (lf 109961766567966) (lf 2080579607) (lf 2080579607)) (lf 16845856923) (lf 68725987057741) (lf 14020088513050675216444)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 15235326117) (lf 3514795)) (node (node (lf 92919941079177) (lf 15772418144) (lf 92919941079177) (lf 92919941079177)) (lf 6241755205) (lf 2056427) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 7315365933) (lf 138555109113976) (lf 7315365933) (lf 7315365933)) (lf 5302181903) (lf 69826572574799)) (node (node (lf 927837191354310790) (lf 10603446296) (lf 927837191354310790) (lf 927837191354310790)) (lf 93091568025196665124454420) (lf 14967038163) (lf 8121131093)) (node (node (lf 10330320810210796666888) (lf 14227767331) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115557073053) (lf 69825498701915) (lf 14093884496544902398014)) (node (node (lf 106113677910161) (lf 14362001475) (lf 106113677910161) (lf 106113677910161)) (lf 47833655336967) (lf 131407143297191) (lf 3326241))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 14161240211) (lf 16643981336) (lf 14161240211) (lf 14161240211)) (lf 532533) (lf 16711950537) (lf 16712130791)) (node (node (lf 1286173) (lf 17046683683) (lf 1286173) (lf 1286173)) (lf 106115691307167) (lf 140202833862871) (lf 141304358969569)) (node (node (lf 10773132750418941878306) (lf 17047249022) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12101532530700077023300) (lf 62129453998121) (lf 3473719))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 40133852209159) (lf 40133852209159)) (lf 62125695672337) (lf 8855446076609772716176) (lf 9445818464107210014928)) (node (node (lf 117108525670547) (lf 10469859356) (lf 117108525670547) (lf 117108525670547)) (lf 8120705049) (lf 16846119067) (lf 17114833147)) (node (node (lf 8117414157133615890572) (lf 139649252048936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197630113) (lf 1585320401457250336) (lf 9482770506746634698944)) (node (node (lf 6912532487) (lf 138552693194836) (lf 6912532487) (lf 6912532487)) (lf 1794253) (lf 15638012073) (lf 3490121))) (node (node (node (lf 1155085) (lf 9663963152) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 12544308438262509879316) (lf 811091)) (node (node (lf 5838675991) (lf 126454441230366) (lf 5838675991) (lf 5838675991)) (lf 68723570860061) (lf 68725718556701) (lf 141304224768189)) (node (node (lf 35736342749209) (lf 13087801408) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 127558517031076) (lf 3326221)) (node (node (lf 1044928033423917192) (lf 139653010145376) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 14832771277) (lf 13429734148749316948012) (lf 3408215)))) (node (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 7674566190327676371080) (lf 12080021528) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241173668) (lf 14967038103) (lf 2023543)) (node (node (lf 32437673615379) (lf 15033172003) (lf 32437673615379) (lf 32437673615379)) (lf 139100905971885) (lf 53332690001951) (lf 141304358985951)) (node (node (lf 123708011454609) (lf 15435874371) (lf 123708011454609) (lf 123708011454609)) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3359091) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 53331750363153) (lf 62129856913489)) (node (node (lf 46731190509587) (lf 10469269532) (lf 46731190509587) (lf 46731190509587)) (lf 532521) (lf 136354475966664) (lf 16577781975)) (node (node (lf 85837127663781805736280084) (lf 11274838056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551768223) (lf 140202699612375) (lf 141304358772929)) (node (node (lf 11611218085) (lf 126457259802696) (lf 11611218085) (lf 11611218085)) (lf 12101532530700077006856) (lf 15638257865) (lf 3309885))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783081) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 117110136283269) (lf 139648446742556) (lf 117110136283269) (lf 117110136283269)) (lf 8254890043) (lf 68725987057755) (lf 17114816699)) (node (node (lf 88521357615255) (lf 109963242962996) (lf 88521357615255) (lf 88521357615255)) (lf 9445602264933595480224) (lf 15101305041) (lf 3227907)) (node (node (lf 127004935774343) (lf 14362173526) (lf 127004935774343) (lf 127004935774343)) (lf 1925327) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 105562780467216) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 14832804037) (lf 2056439)) (node (node (lf 84023517438318590189256710) (lf 139648580960286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570810909) (lf 139103322218709) (lf 139104127525053)) (node (node (lf 18143888220177) (lf 123158187999296) (lf 18143888220177) (lf 18143888220177)) (lf 11953868503918561476612) (lf 57731273482279) (lf 3178773)) (node (node (lf 10994736881380318609442) (lf 138553901154406) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15906480325) (lf 16175177901) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a50ec3950915 0x2250fc39b0a36 0xa9a510c0f901fa 0x288e06d81c7063a) (w 0x289606d81c1054d 0xcc4513c6cd0e2d 0x116c2474a298d5a 0x1bac33984729457)) (q (w 0xcd419c820c945b 0x19b43398716945f 0x124c336848c9463 0x124e2008084891b) (w 0x1fd2519c3130541 0x28de3e78a3590ce 0x216251cc5251451 0x28f64068a3b90b6))) (q (q (w 0x29062aa8a3f8dd6 0x1c5204ac2470129 0x1a243904a438c22 0x17ec38046838d06) (w 0x19bc33d848e948b 0x291e36b87008cdf 0x2192524c45b08ed 0x293642b8a4b90ce)) (q (w 0x116c35980fb0921 0x1bac51d8834949f 0x1cb45234a518c82 0x25b42fd897094a7) (w 0x1d143a1897e94ab 0x27d43a8898a94af 0x19fc3804a5994ae 0xccc19b820c94b7)))) (q (q (q (w 0x297e0e181f694bb 0x29864af84b512c1 0x12d44bd4a6392de 0x22a2532c98912f2) (w 0x29a64538a67896a 0x12dc4564a6b916e 0x29be45b8a6d914e 0x29c64328867108d)) (q (w 0x29ce36b87330e09 0x29d63fa88670fd1 0x27cc47e81991311 0x1ce4396898a94ef) (w 0x286c3a2898c94f3 0x21543ee4a7b94f2 0x29fe36b870494fb 0x202a540c31514e5))) (q (q (w 0x2a164328a8390ce 0x20fc33e4a878aae 0xcfc106483f8ee6 0x2a2e2d386469513) (w 0x285c50c87331311 0x20ec3fd4a8d94f6 0x216c3f54a8f904a 0x22da549c80d1523)) (q (w 0x1fd254ac8a70ba6 0x2a5e2458a839506 0x1fb2409c8151025 0x19cc3894a99909a) (w 0x15da54ec48b1537 0x21843774a9f8386 0x2a8e15687169543 0x1c0a552c45b08e9))))) (q (q (q (q (w 0xca438b4aa78dae 0x29fe3988a7e9553 0xa82555c1bb0419 0x9a41064aad8d0a) (w 0x2ac613a8362955f 0x1c22559c8671065 0x70c14f4ab58bf6 0x1e9440487e2956f)) (q (w 0xa8255cc1ff07a2 0x2af606c8abb8516 0x2a7255fc0d90035 0xd6a20bc4170836) (w 0x6ec153441b84ea 0x2b0618a8704953b 0x11d623a866908f5 0x1e9e0ff87670f4d))) (q (q (w 0x5aa561c80d0ab1 0x28bc1ad4ac58676 0x1c12563c3150376 0x1b6c1064ac98642) (w 0x1e1642287849597 0x6a566c21b0419 0x15624d7c931135e 0x11ee23d8acf9526)) (q (w 0x1b22568c8150fe1 0x13ac45c4ad38e5a 0x2b5e13a81fa95ab 0x2b660d581ad03ed) (w 0x212256dc84d1095 0x87c1064add9522 0x207a56fc3370666 0x17ec32b4ae190ce)))) (q (q (q (w 0x2b962fd865895c7 0x7fa573c4fd07c9 0x2acc43247a58f4a 0x7e2574c7151567) (w 0x2bb62e58aeb83be 0x197a577c5031591 0x4b426c4af18ea6 0x2b743614af388da)) (q (w 0x9a40dd81fa95eb 0x66429e8ac495ef 0x2be6518848e958b 0x23b647188ed0035) (w 0x2bee2ee827503f1 0x2afa57ec84d10b9 0x13cc3774abf81be 0x2c062f8857495ff))) (q (q (w 0x824268871f0dc5 0x2934376420b8416 0xfd41fc857289a3 0xd62581c4530e3f) (w 0x1832582c23f046e 0x134c2a64b0787fe 0x15360b581650846 0x1a4a584c3830aed)) (q (w 0x5f444b46e18dc2 0x2c361bb83b69617 0x2c3e0b780a510e5 0x21ac588c84d0ff1) (w 0x1f4a58ac48b1627 0x2c664078b17909a 0x2c762ab8b1b877a 0x1c8258fc18f00c6)))))) (q (q (q (q (q (w 0x18c5874b218dae 0x202c1de855700aa 0x1f4c1de4b0f8f9e 0x21cc40780630eda) (w 0x5bc0cb85571647 0x28e4072889702d6 0x1dcc3fa8865091a 0x77444e85b7161e)) (q (w 0x10f428e823f046e 0x2c960318872961f 0x1e8c593c8450ebd 0xddc2b94b298012) (w 0x6b40f281e09657 0x1f1c1bf4b2d80a6 0x2cbe1e887db0eb6 0x15cc2bb82230c19))) (q (q (w 0x87c11181fa9663 0x4ac0aa4b338c1a 0x2941068493060e 0x2ccc2ba81ed037e) (w 0x13cc44a83b900aa 0x155c2a9816f09b6 0x10f40d687cf1016 0x18ec59883771172)) (q (w 0x1b8c349412b9166 0x225c0b680b5025e 0x1c5c51c80e5064e 0x1dcc3fa8865091a) (w 0x11f41c5801b0256 0x2cb444e8b310906 0x1d1445c86cd161e 0xf4c45981ad1142)))) (q (q (q (w 0x107c21186c907ba 0x229c1b883af084e 0xe3c0298595096a 0x1aac38585930d6e) (w 0x18ec25488ab0a3a 0x1bec24182a68257 0x4be0e185750aee 0x227a23ec31f0419)) (q (w 0x16542c982b7025e 0xc36186847c825f 0x4bc23ec2bf1139 0x18ec09583430eae) (w 0x164c35b86c90a9e 0x2c9c3ef412b8e16 0x1bb2097c3d10012 0xbbc37144938be2))) (q (q (w 0x2c3e14586930172 0x1bbc3ef84ef07a1 0xa9c3af82f30ec2 0x6c00e81c11442) (w 0x19a423080e5161e 0x1fe4245848d08b2 0x2afc3b9876d10ae 0x2aa444f886510d6)) (q (w 0x22e4366847d056e 0x22d43a787411142 0x1c2c355851d0256 0x22c444c88b3035a) (w 0x1b2420583dd1146 0x12a44558371075e 0xe3c0298595096a 0x154a095c5930d6e))))) (q (q (q (q (w 0x21643774a3f947e 0xadc44f4b0f8ed6 0x2cb651e86ee964f 0x2aac1514b358ab2) (w 0x2cde0e18b269557 0x183411282a7164d 0x11f44598b370aea 0x16542c98b310906)) (q (w 0x21143ef4b379166 0x1cd459b88a09673 0x4ac45d872d0e72 0x12a41d783d30d92) (w 0x14c35b8371096a 0x1474245412b8b26 0x15ca59dc6ab166f 0x216c3e84b3d8be2))) (q (q (w 0x121c25c4b3f8fd6 0x2d061d9812b0a9e 0x9ec0f6821f0ae9 0x2c9a13dc23704fa) (w 0x6b4135820d0512 0x1a4c3a288a11166 0x165423486b70db2 0x9ec0f0826b846e)) (q (w 0x164c02981ad046e 0x2d0445587410e8a 0x1b40fd427d8b2a 0x6c10681bd164f) (w 0xadc44f828b0512 0xdc415f889d03ba 0x22cc2c98053035a 0x7ec01582a69687)))) (q (q (q (w 0x6c10681bd063e 0xadc44f828b0512 0x6b40ee81bd9166 0x13640948894968b) (w 0x203c2ac84db09da 0x14943e988970eda 0x22740318b1f077a 0x2d0c439818f168a)) (q (w 0x164c029838f04fa 0x1d14450812b1152 0x22d421e872d1176 0x1adc36c86930e82) (w 0x22cc1d383e508d2 0x16545a088ab06e2 0x6f4135827a84fb 0x9f42db889d03ba))) (q (q (w 0xf9423486d90d26 0x14c0d686b706e2 0xe9c45985950b26 0x1d144508b411156) (w 0x8320dec741116a 0x18142ba426b8512 0xa3436d869284f7 0x6fc00d820d04fb)) (q (w 0x18142b985750712 0x2d0e17982a0963f 0x1adc1b881dd163d 0x16544598053035a) (w 0x72414f4b1f8b26 0x126458f847c968b 0x22845a088ab037a 0xc8c10641bd8e8a))))))) (q (q (q (q (q (q (w 0x1424573430f861e 0x182c01c84088647 0x2bc1f2820d0036 0x55c0a98129024e) (w 0x2bca0a9c323061e 0x1fc1f2801b0db2 0x20e19181530106 0x1c5a0a9c1c30ae9)) (q (w 0x1d9c3b24323950a 0x182e1bb8a9e88fb 0x15dc10f8655160d 0x19560e1857503f6) (w 0x1d3c3b2c2b71141 0x2ec0b7847a8ecf 0xb943ab80b906b2 0x1a4c36f82eb05de))) (q (q (w 0x6c24c84a1051a 0x15dc0f681c5153f 0x2ccc30483ff041a 0x14c0d6854f06e2) (w 0x71454f820c95cf 0x2b9c2ba81ed037e 0xdc432a889f0ece 0x22cc02981ad0a9e)) (q (w 0x22a445c84eb0d32 0x2bce58086ea953f 0x1fac42c84730ce6 0x7bc1dc87d10ed6) (w 0x1a641c78a9f00aa 0x7be45488b909d6 0xd643b5816f1585 0xb94375875710b2)))) (q (q (q (w 0x1a4c36586df05d6 0x83400d8499051a 0x7b40df81c50be2 0x227c2bb85730ece) (w 0xdc40f783770c16 0x22cc02981ad0a9e 0x22a445c84eb0d32 0x34417d834883df)) (q (w 0x3fc30f80010462 0x1d743bf8783105a 0xad43ed87dd0eb6 0x154433d845f07a2) (w 0x1c5423984750a2e 0x1f0c3f68a39144e 0x1dac3b687b310ca 0x215c42c885d0ee6))) (q (q (w 0x1ab430585f10dd6 0x227c32d83290d9a 0x1d9c13b88a11176 0x22d4439874f0e6a) (w 0x10dc218843d087e 0x15f40ee81ef085e 0x165c2c981d10d6e 0x22ac45188b10b2a)) (q (w 0x22a445c84eb0d32 0x35400d40018256 0xd260d681e083df 0xafc450460b80a6) (w 0x444e874f0ebb 0x5aa3c1cb41037a 0x204c2a947b38942 0x28e429287c390de))))) (q (q (q (q (w 0x65c5918558953f 0x2a7c44b87b302de 0xafc45087391176 0x22ac1c78241047e) (w 0x4ac45488b909d6 0x1e0c45a85b7087a 0x2d040de8001113a 0x2b0e59584728f07)) (q (w 0x14c0d6878303c1 0x6f65a081bd0002 0x154c375863d0e25 0x1db4405885710d6) (w 0x122c3fa87f90ee6 0x1474366869909d6 0x1d1445d88b90d56 0x1ff23c1c45b0e72))) (q (q (w 0x1ee63dc8b01902a 0xddc59e83470de9 0x202c42b84730aaa 0x13ac34c845b0fd2) (w 0x2c7e359848a960f 0x2c1e58387730fea 0xe3c3c188a108b6 0x1d6c3e3837c9647)) (q (w 0x2cae1e887db0f8f 0x1f7c1e883e71661 0x1244510875f0ec2 0x11dc1bb80270d66) (w 0x1db43fa87ed08e6 0xe3c42b885d0ee6 0x226445985950b26 0x1a6422d88a31162)))) (q (q (q (w 0x4ac45488b909d6 0xe8c45585150a36 0x7bc15343e7914e 0x78410681bb1446) (w 0x227c44a823f067a 0xbcc17c82fb0e56 0x6b437586f50d96 0xf0459e41ef9166)) (q (w 0x225c1f381ef0783 0x1a642758b230a3e 0x153c1b888b90eae 0x165c2ca859300a6) (w 0x22d43c188a10d6e 0x6f445383a31156 0x7be1c7812b1152 0x15340b480b3020d))) (q (q (w 0x225c0418241047e 0x61c0be8873112a 0x1554217844302de 0x6b42a783710aa6) (w 0x22ec28e88b300a6 0x35455d40839156 0x1536512801b07cf 0xadc44e889f0642)) (q (w 0x2254510c371057e 0x202c04184ed1447 0x147424587f50ee6 0x7bc39688bb0d56) (w 0x6b445a87831142 0x22ac22d83a100a6 0x22a40de88a70746 0x289a041c38f0256)))))) (q (q (q (q (q (w 0x21ac2aa86ef068a 0x1dcc3b6880b10ae 0x7be24587f50ff2 0x1474366869909d6) (w 0x228445d88b90d56 0x20c3a787350e82 0x229c1d188ab08b6 0x4ac454838f037a)) (q (w 0x116c35581ee8107 0x6f627586990d9a 0x17c432d823703c1 0x215c2a986eb085e) (w 0x2aa20f7c1ad1016 0x219435686cd0a26 0x229c00081ef0ee6 0x13ac0de88ab0746))) (q (q (w 0x22ec45c86cd0d32 0x1d3c39a87411142 0x165c2c98053071e 0x20c289812b1152) (w 0x7be36686ea8003 0xdc41d9849d075d 0xd16041842300a6 0x202c2aa81871445)) (q (w 0x1aac24587f50ee6 0x14c0d6872d1176 0x228422d80830a26 0x229c1d188ab0f06) (w 0x22a400088b5068a 0x22e2511c38f0256 0x16542c98a23160e 0x228422d80830a26)))) (q (q (q (w 0x229c1d188ab0f06 0x22a400088b5068a 0x2282000c38f0256 0x225445c87451442) (w 0x6b400084ed09d6 0x609588a900a6 0x11da041c6d90d25 0x4ae34e84ed019a)) (q (w 0x164c1a2c6b70d91 0x1bba000c0010f07 0x6543d94a218d9a 0x2aee51e85589447) (w 0x2a5c2aa4b078dd6 0x1db442e86ea952f 0x2c7a3f6c4770fda 0x10f42ac4b1f88b6))) (q (q (w 0x2cf659685549647 0x25ea5a0ca830aa9 0xaec4b04b47856e 0x2d2e36f820c9693) (w 0x1e325a6c8150fad 0xc5c52e478d8ee2 0x2d3e0ca836306c2 0x23125a8c4430aad)) (q (w 0x2a6442e4b53818a 0xddc375847516ab 0x1a642ba85770be2 0x1bbc339847696af) (w 0x1dbc42e87f116b3 0x1dbe3d687af0eda 0x1d7e3b0875f0011 0xee23b0c6990edd))))) (q (q (q (q (w 0x5aa3b7c475167e 0x29d459b47ad832a 0x1ebe22d86ab08ee 0x1fc611f823706b5) (w 0x1bba59bc18b0ab1 0x11a43704b5b85e6 0x2d7e1f886ea96bb 0xee23ddc7710f75)) (q (w 0x6a5b0c5591632 0xa845128b638516 0x2d9e0ee820c96cb 0xef25b4c2c10001) (w 0x1945b5c43d0b6e 0x904093820c96db 0x60c0b58167118a 0x297459181ad02de))) (q (q (w 0x6b42a7875712da 0x2dbc3a7895896df 0x28e415d88e712be 0x1dcc3b58865101a) (w 0x88c375885710b2 0x15cc2bb85e90be2 0x1a64366870b0dca 0x1b41c64b7189d6)) (q (w 0x6fc2ba81fb07fe 0x62c0f0887d04d2 0x6b45b785590402 0x257c4b6843d12d6) (w 0x11d408983b896df 0x1dac3b687eb0fa6 0x239c5b7880d101e 0x1d3c4b6843d153e)))) (q (q (q (w 0xe3c1b8895f12b2 0x11bc38586e500a6 0x2dbe5b8837709d6 0x2dba3b8c7710f61) (w 0x1ec624e84a10576 0x1ec2594cb2903fd 0x41d185950b26 0x1baa3d8cb690f06)) (q (w 0xddc42c85730be2 0x184406876f0ed6 0x230c43d8559018a 0x1ecc511819702de) (w 0x254421e8a9f11ca 0x1a64366838f058a 0x90424e874f09d6 0x14c0d681e1047e))) (q (q (w 0xbc1ff838c8f67 0x70c32a85750aee 0x1b8c10481e09447 0x11ac14583d70d26) (w 0x15d401d801b071a 0x14c0d683710ae6 0x90411b80a096df 0xd43d981e110fe)) (q (w 0xe34217843f005e 0xdc41bb83ff0772 0x11bc02981ad071e 0x1dac3e8806503ca) (w 0x13ac2f886eb10b2 0x5b23d9c6cd0d32 0x1d3c51c88e90202 0x1b8c1eb84d71662)))))))) (q (q (q (q (q (q (q (w 0x824120823f0416 0x1c2c37281ad03c2 0x6c235828b0d26 0x6b435b8577039a) (w 0x25e43d9893c8417 0x784100860d0e9e 0x1dcc432820b07fe 0x17c451186eb10ae)) (q (w 0x14c0d683710bd2 0x11bc00085950b26 0x13ac34c86e50746 0x1ec45b486cd0f06) (w 0xe341ec8b6e8417 0x15cc2ba803b0386 0xdc438587b10416 0x11bc2ca85930d6e))) (q (q (w 0x1562105c6e50746 0x62c5b047b19632 0x261c43f8065087a 0x2d823d9c979127a) (w 0x254443d843d00c2 0x1ecc0c682d51286 0x83412082370142 0x2dbc36f87390e6a)) (q (w 0xf641fa84010d26 0xe3403a846b0516 0xec0e181c90036 0xdc42b9857506ee) (w 0x1ece02981ad071e 0x15644a1843d12a1 0x2cda432c18d05aa 0x25e44c3887f087a)))) (q (q (q (w 0x90411b80a110ca 0x1834106840707f2 0x6b439c87350dbe 0xb544c648658bd2) (w 0x1945b58a150e9e 0x203443289c912ae 0x1bac42c876b0fa2 0x11ac14586930d96)) (q (w 0x7240e6801b00ea 0x14c0d6838f06e2 0x2d82432c5f10dca 0x6340328893087e) (w 0x26344e489570142 0x18343a787350ca6 0x7841008241046e 0xffc1c6802f006a))) (q (q (w 0x288c432857706ee 0xe3c1b887b30bd2 0x194e3728053035a 0x1ece4ab82cf12e5) (w 0xb5616782d512b1 0xb5449e82cd1275 0x25e216ac7b30e72 0x15457347b3859a)) (q (w 0x15d42bb83770ede 0xa34349476f871e 0x6c106846b0dbe 0x10f43b781c5037e) (w 0x153c1b88757130e 0x1dbe4c28053035a 0xb343b787351319 0x1a6437280c90f66))))) (q (q (q (q (w 0xb044ac476f89d6 0x1dbe16a876f0f67 0x1dbc39c82bb12e5 0x82c32982d503ba) (w 0x42ca85930d6e 0x13ac34c83a308de 0x10f41db420b8f06 0x194e3d181fe85ab)) (q (w 0x215c23b86730dd5 0xeea3b7c6990fd2 0x1f7c1e847a380ca 0x2196189854c8fbf) (w 0x832573c3050419 0x2d9458cc31d0616 0xa840e08b62966f 0x2c644634b61854e))) (q (q (w 0xb945554b63930a 0x1bba172c5ef0d16 0x21642398aab8ce6 0x20e23f5c76b0fd6) (w 0x2d9640888399076 0x9f25b4c5590c92 0x6fc00d820d08d6 0x314466427d838a)) (q (w 0x2dc6016807496df 0xb145b9c2c11279 0x1d145bbc00116eb 0xaec4ac4b798f06) (w 0xe342b94b7b8582 0xdc413e83d90bd2 0x164c02981ad0d6e 0x7741d1846f0b2a)))) (q (q (q (w 0x1b2213ecb79038a 0x1d143644b7d8e82 0xa7c37b869296ff 0x2d8401c85768def) (w 0xdc44c2820d063e 0x6c02981ad0582 0xdc437b828b0512 0x1f5237bc053035a)) (q (w 0x2e063c587d59076 0xa3a5a9c0c916a5 0x1bdc5bd428f816a 0x2dfc0ee85950932) (w 0x221237bc6b70b26 0x1bda5c1c43d0886 0x11d213ec00104fa 0x9f436446f7959e))) (q (q (w 0x1c1a13ec5930d6e 0x9f45bb4b858c0e 0x2dde030887a84fb 0x164c35b8b7f04f9) (w 0x2e1e303857484fb 0x2e260c68183118d 0x223c4ca910f11 0x1b223adc75b0eb2)) (q (w 0xb144b889551446 0x164c35b83710576 0x28341d1846f0b2a 0x82e000820b04fa) (w 0x78213ec4ed08ed 0x23741898865160a 0x5bc0c681831316 0x1f1c3ac4a0d835a)))))) (q (q (q (q (q (w 0x13b42aa47598012 0x219428e88dd0f8f 0x2834160898b14f6 0x283615d8971035a) (w 0x2c1627681830aa9 0x28345c5c2c512a9 0x2e361608a7a941b 0x202c3b987f51676)) (q (w 0xe3c1b886c9141a 0x42c980530d6e 0x283610589e708b6 0x2d2a0dec51d0379) (w 0x1e2423b4b4b8bde 0x6b459b81e0971f 0x2e461628946966f 0x65c1ac4b9383ba))) (q (q (w 0x110c14f888903da 0x29742ac83050512 0x23cc57b8183041a 0x28e425c83c311a2) (w 0x1d3c4f489e310ca 0xaec4be89630e72 0x153c1b881e10582 0x20344f08053035a)) (q (w 0x13ac237859310d2 0x82c5c98a0d0f06 0xf0437541ed8002 0x1ce44f486cd0972) (w 0x1dac42c82c112fa 0x16542c9854f03da 0x1a64105846f0002 0x7b6506878309d6)))) (q (q (q (w 0x1ebc59d81111681 0x237a1e0c45b0a3a 0x25cc23b80c510ca 0x1fd443382bb0fd2) (w 0x1ce435980f70922 0x1dae22d838f06e2 0x2ec0628b37118d 0x1fd43b987e908ee)) (q (w 0x261435980f70922 0x116c029838f06e2 0x7743b58b7b0582 0x1dae34c8053035a) (w 0x1ce43d7c2c512ad 0x7b41e0876b16ea 0x28343c1869909d6 0x15320f6c001071e))) (q (q (w 0x202c58288c716c6 0x147459d87f50ee6 0x774160897d08b6 0x1d145c68b7b16ea) (w 0x1adc1c783710d92 0x1b942c98053035a 0x14745a08b3a8783 0x1dae36b87228a9b)) (q (w 0x7b242cc45b1675 0x7b6000820b0782 0x82e1d184b51395 0x1d141d1c2c112f5) (w 0xf0600081ed0f06 0x1e0c3a28b7b0001 0x7741868b6090cb 0x7945bc4a0d835a))))) (q (q (q (q (w 0x2834160898495ef 0x219455f8af716e6 0xdc43c187450782 0xf060008053035a) (w 0xa2c242802f0035 0x87415181fb0d22 0x219655f8b610376 0x1a4c0e084670035)) (q (w 0x21941358abf0546 0xf741ef8b370a1e 0x12a425a83af07a6 0x1adc0ee8b6105ca) (w 0x14c55f85950b26 0x6a135c371035a 0xdc43498467039a 0x1b8c39c8b7485cb))) (q (q (w 0xdc455f82a305ca 0xd540b542e5929e 0x28e455488e5127a 0x12343fc876d10d6) (w 0x41c4ab86cd0a3a 0xb94345828b0e56 0x109c1ee8955071e 0x1acc1b883af0846)) (q (w 0x1552083c94701ee 0x1fd40c587731016 0x28424684db10f6 0xec019851d090a) (w 0x2dc4395801b12ae 0xa9c34586910516 0x8dc07b81070542 0x108c3058209047e)))) (q (q (q (w 0x251c1d78427083e 0x165c35b838f0952 0x14c55f80010b2a 0x1e0c25a8371035a) (w 0x2861e0854f04d6 0x2083c38b0aed 0x2512050c0a1058a 0x40ee826b858a)) (q (w 0x288a172c0a103da 0xdc410581e113a2 0x164c2ca8053035a 0x7b405083c10f06) (w 0xf0c32a420b85ca 0x82c24384b903c2 0x2844e8878305ca 0x164c02981ad0a9e))) (q (q (w 0x2861e081ed0b2a 0x78600081ed1692 0x155a0f6c12502a1 0xb96246820b9506) (w 0x14744ab43c38a3a 0xddc5984423928e 0x45443387cf0772 0xf7c24683c30fea)) (q (w 0x25b421e851d07a6 0x1ce43a7897301ee 0x258c4af82c112b2 0x42ca8593071e) (w 0xe841d380a10782 0x1adc36480010576 0x12a41d740018b26 0x14c0f0800106e2))))))) (q (q (q (q (q (q (w 0xb92000c1e1096a 0x2b3c09540a1887a 0x11da0f0c45b09da 0xbb434943c18176) (w 0xbf437643c385de 0x2a0c2a945938bea 0xf4453e88068b2b 0x12423b9c5330edb)) (q (w 0x1ee635982b50f72 0xa8a3fcc31115cd 0xffc2ba4865839a 0x22ea511c577141b) (w 0x1d4453ec98d0582 0x2afe3c1800113ee 0x25fc567c2c11159 0x2afc39b80010e72))) (q (q (w 0x2d5437747838f06 0x33427b8a49157f 0x1ee2573c69b05fe 0x196257bc33101f6) (w 0x12e2582c65f07f2 0x1c7259bc3a70742 0x12325a4c5870ce2 0x161a5b0c3950a5e)) (q (w 0x2dc62488b638cee 0xd841ae82650ff1 0x31427b8a4896e7 0x2e363038a2e96f3) (w 0xd741b1826f145d 0x2e5610d829e9727 0x2e5e10f87030d16 0xa7c1ae81c914b9)))) (q (q (q (w 0x2e6e22083bc9733 0x13dc55fcabf08ed 0x2925cec6990d9a 0x18443894b9f811e) (w 0x2e8e27b84769743 0x2ace3898ab30c8d 0x21aa3c4c789022d 0x2c4c38e4ba5909a)) (q (w 0x1d343644ba79456 0x2eae35b85c31753 0x1adc2de856d0b3d 0x2ebe59f83be975b) (w 0x2ec61b1821b054d 0x2ece5158a7508ed 0x17e032805f1109 0x209a442c69916f1))) (q (q (w 0x16f43644b79902a 0xc1c18b820c976b 0x2ee629e8724976f 0x12425c7cb8f022d) (w 0x2ef62c68bbb951e 0x2e723ebcb790fad 0x1adc5da4b79818a 0x2f060ce8362977f)) (q (w 0x2e061de8b81022d 0x2ae25e1c4250c6d 0xd6230ec61b0c3a 0x19dc2c54bc58626) (w 0x28de51b83ba978f 0x2ae241bc84d106d 0x17d4196832f0a4e 0x1c54389840f07da))))) (q (q (q (q (w 0x20cc43586470c86 0x207c4118867109a 0x1aa436681d30b1a 0x2ba4323481f8c22) (w 0x2f260e8858895d3 0xe545248a750921 0x28a25e5c45b0d5e 0x19ec24a4a298a5e)) (q (w 0x12563db87fb056a 0x22e23dbc2c51141 0x2e6418a8bcd903e 0x2ef407d88970332) (w 0x22c4451889b0c22 0x22ec35788991166 0x99c1b04bcf83a6 0xc443fc8a5d17a3))) (q (q (w 0x162a5e9c1991732 0x1ff433c8815104e 0x225c5278af70cf3 0x227c5e788b517a6) (w 0x1ad445d81d30572 0x22cc44d87510d0a 0x1b0453783950b62 0x22a422d86af0a9e)) (q (w 0x1b2425688ab0966 0x8ec0b54bcf8ea2 0xd841ae85130ff2 0x225c3fd8199163e) (w 0x209407280fb1076 0x22cc44d858d177a 0x22ea58fc45b0d5e 0x8ec45a8ac5103e)))) (q (q (q (w 0xc543fc88b904ce 0x225c0cc836106ba 0x228c44d80e501f6 0x207e44c88b31162) (w 0xc4c44a84f70ddd 0x22e42ae835d05e6 0x184445d876b0e52 0x199c33885cd116a)) (q (w 0x205442b88270b16 0x12443fa87fd10ce 0x1d4458f860f103e 0x1b0453783950b4a) (w 0x22a422d86af0a9e 0x1ee23fac1d30966 0x19e635784910cf2 0x87c45a87031799))) (q (q (w 0x2e641b1868b04e2 0xcec52e88bb0622 0x19e407d88970332 0xae444f87f5064e) (w 0x22a41ca845b03a6 0x12b42598a6f1156 0x16943a886c10a9e 0x22c4451889b179e)) (q (w 0x2e623fac8991166 0x1ff60cc8a5d0622 0x163430885cd1169 0x14bc24a481f8b4a) (w 0x22d224ac33101f6 0x2e645e98315179a 0x20ec24a88970332 0x16943a8881f104a)))))) (q (q (q (q (q (w 0x22cc45888a31136 0x12560e988bb1132 0x227c24a83951529 0x1ad435c88ab0572) (w 0x1b043fa86850d3e 0x2d543794495979e 0x1fd65d288228de7 0x297240fc6cd1565)) (q (w 0x2ace1ae836304e2 0x1252412c83b1049 0xb1445787b7058a 0x1f4e41b87d2892b) (w 0x297441bc23706c1 0x297258fc3110ff2 0x2d561ae836304de 0x2974132808f0491))) (q (q (w 0x2d5418887f9163e 0x1fe41378362963f 0x67c5b98339145e 0x2e963a88bbe9733) (w 0x125616284951142 0x1b0c3778afd1095 0x211a425c6950d9a 0x1b0c2468afd946a)) (q (w 0x173c32f4bcd872a 0x1a8427b884a979f 0x2f3e2268bce97a7 0x123a538ca710d85) (w 0x2f5622d86c315fa 0x1c1427f850301c1 0x2f5e00580110e96 0x28aa178c12705e1)))) (q (q (q (w 0x29c45134bd99626 0xb41534bdb8d42 0xb1c45b4bdd8056 0x11da24ac495058a) (w 0x26fa56ec6c315ba 0x275a2d7c5b90b5e 0x15e25efc6950d2e 0x17ec3814be18be2)) (q (w 0x273a5f2c2eb17c7 0x27725f3c9d30c22 0x270a4eec9cf08b6 0xa9a5f4c9e3072a) (w 0x1d2c5774beb8176 0x2b3611c8acc97db 0x3ec2978bd91451 0x12c2cf4a298d66))) (q (q (w 0x2ec61888bb097b3 0xa8415382891599 0x2bd45d14bef86c6 0x2f563528bd495eb) (w 0xd4c5cf4bf18d2e 0x2f562978bd4973f 0x15d45f9c68f053d 0x71e0e38a5c97eb)) (q (w 0xa8a5fbc441077d 0x8f43914bf98d1e 0x11f623e800897f7 0x19e25fec6bb0b35) (w 0x16325ffc45b072a 0x8241924c01872a 0x301630787229807 0x184432387d30779))))) (q (q (q (q (w 0x116c57a47d38882 0x123a57ac6a50d2e 0x2f4c44a4c079626 0x22d25e9c2f30626) (w 0x2ef212dc87304b6 0x2ef63558611072a 0x2212604cb4b0e45 0x116c5ce47898f12)) (q (w 0x2dd44504c0b818a 0x303e16288b6981b 0x30460cc8a5d06c1 0x96c5cc8a291175) (w 0x1b2425988a90b9a 0x304444b83151172 0x22ac12588b30622 0x22a2609c751095a))) (q (q (w 0x2ffe2598a6f17fe 0x1adc45d88af0662 0x225c07d8c130d6a 0x92c2a783111822) (w 0x1d4425688ab1166 0x30562e686c89827 0x3ec5d58bff115d 0x6640cf889704b6)) (q (w 0x304c1ad8363064e 0x12b4125854f1156 0x303460782c50ea2 0x12540f581e7058e) (w 0x2c07041e783ca 0x213441141eb8022 0x208e2208872892b 0x226a0f3c2bf03cd)))) (q (q (q (w 0x79e0f3884d858a 0x8325ffc23d1695 0x2f6a609c3190612 0x3345d14bdb8d2a) (w 0x15b42cc4c178d3a 0x2ece22d8bb29833 0x289a3cac7c50f29 0x1b3438a44d189a2)) (q (w 0x227c16c896e9837 0xb4416788b6983b 0xb1444f42d1983a 0x79e15c81e7183b) (w 0x1ca439286291695 0xf4459c87c8983f 0x2a265448c1e9673 0x3086188827106c5))) (q (q (w 0x1c92611c6870af1 0x30965a5820d067a 0x2fbc34585e90e05 0x2fbe18a835d0542) (w 0x1c9e393867f0e51 0x1ca65cb8acb0e09 0x1b8a04ac42b0129 0x17ac31c46e38bde)) (q (w 0x18d62f586348c73 0xeba1d8c3710761 0xdbc1c643af86e2 0x78e0d681e2871b) (w 0x183231bc5eb0c6d 0x6ac0e7460d8bd2 0xa3e176828e839f 0x2f0a566c1ab1599))))))))) (q (q (q (q (q (q (q (q (w 0x17842fc45eb8bd6 0x17de2f085f68bf3 0xdfa0ecc1a503b1 0xd9c1be437f86ce) (w 0xe7e1b4839e86fb 0x15aa30fc5e30c3d 0x68c0dc456b8bca 0x68e0d181b68373)) (q (w 0x28720dbc06b15d9 0x1aa45214a1d8d5e 0x287e3578a1e95db 0x2d82554c6ad1551) (w 0x1a645d14b6181e2 0x2e5e18f8b969747 0x2cca425c6a11095 0x1cfc5cc4b338bd2))) (q (q (w 0x2d560cb8b549733 0x105a5e1c69717a9 0x1a643f644178a56 0x2f363578bcc8fdb) (w 0x2ef25a4c6a91691 0x178c30e4bbd8b52 0x2c7e0cb8b1e8c3b 0x1f4a563c1ab158d)) (q (w 0x1d8c00447d38b52 0xa63b480288013 0x2aa3b1c77b0155 0x1e7c0ff40ab8efa) (w 0x7fe3d081fe8ed3 0xf4210cc7a90431 0x1f741e8477b8fb6 0x1e7e3f083d08efb)))) (q (q (q (w 0xf423d0c7e307a1 0x1f9c20e43d18fca 0x1ea640084ca883b 0x132a3edc8050995) (w 0x20642b544cb9006 0x1f8640e856a8fbb 0x19f22b5c81b0ad5 0x210c33e47e39082)) (q (w 0x1076433841c8cfb 0x1ea2014c85b0051 0x216c3f147a990b6 0x86641d82188fc7) (w 0x1f6a3b1c8150ec5 0x1f143c947db902a 0x1de63e287788f27 0x1da2055c7c50155))) (q (q (w 0x214c3bd476990a6 0x7fe42a81fe8ef7 0x1e023bec8550ef9 0x21143cc4781908a) (w 0x1e76422879c8f33 0x1f2a3e2c8450f91 0x21143ee47c9908a 0x1e7e417879e8f97)) (q (w 0x223c8c8090f21 0x20243d040099012 0x1dde3e087768f43 0x6a3cbc7c10f2d) (w 0xdcc00d43db87b6 0xdbe1b7801a86e7 0x6a3e0c9a70035 0xdc400d436586ca))))) (q (q (q (q (w 0xdd61ba801a86e3 0x6a1eac3d50035 0x250400d43e187c2 0x1f964c8801a8fbb) (w 0x6a3f3c9950035 0x26cc00d480192ee 0x20164db801a9007 0x6a404c9ab0035)) (q (w 0x268400d48159332 0x206e452801a9033 0x6a40ec99d0035 0x220c00d482f92ba) (w 0x6e465801a9077 0xf9200cc01907c9 0x3c1f248419222 0x5600a83e4801f))) (q (q (w 0xa3a1f2c9291081 0x249c3e0428f835e 0xd9648783648f83 0x1f821bac1b106e9) (w 0x6a42b547e18352 0x1f2e0d487ca8ad7 0x1f923eec9030fb9 0x24643f347e5922a)) (q (w 0x200648588008fcf 0x2012401c9351005 0x24b440448059272 0x205648e88149013) (w 0x206a40cc9251031 0x248440e481b9136 0x20be483882e903b 0x6a41dc8791075)))) (q (q (q (w 0x1aac20b401b9182 0x21062d68bcc882f 0x26ba32ac5d50ca9 0x282400780150032) (w 0xa242ff83249087 0x2fe415382a30aea 0x1c12422c5d10386 0xa2c1514853844a)) (q (w 0xe544b348558386 0x188432c485b92be 0xe5c3af48678b8a 0x21e6247848d08c6) (w 0x220e4b6861112cd 0x166c2ff81dd1695 0x1aec31088670e46 0x2ffa452c5d10ada))) (q (q (w 0x1c9439388cb843a 0x152419d836106ba 0x63459149118d7a 0x250601b829e9253) (w 0x4be22f845d025d 0x11ea4aec43d077d 0xefa4bbc4ed018a 0x87c56547b18f62)) (q (w 0x1c924c8c7090e0a 0x99410649958dae 0x3a43af499984de 0x10d421c83d081d3) (w 0x26863458706933b 0xbc24d3c03901c1 0x144c39042f18512 0x178c32149ab8c1e)))))) (q (q (q (q (q (w 0x40405c49b38bc2 0x354092828b08d6 0x1e8441585f88173 0x20ae1f884748bf3) (w 0x11ca4dbca850aa9 0x145c2aa4acb89ba 0x26525eac4dd179b 0x14fc4214bff8d7a)) (q (w 0x152419d8bfe984f 0x13845e64c298e66 0x30ae2008086979b 0x1c6a616c1d30b15) (w 0xd92617c3310a4a 0x210a618c0d901be 0x20022a0c5470a82 0x30ce00780150032))) (q (q (w 0x161a61ac7331329 0x20404e4c378c22 0x10e42ac4c39811a 0x3a607980e89877) (w 0x30f6399833b1329 0x17842f386ed1415 0x1ef63de8302987f 0x1d7a16fc2df0ed2)) (q (w 0x179c16f4c41817a 0x1baa16fc6f50dd6 0xb6c38a4c438bce 0x31163d087730f4a) (w 0x311e17b86d10ddd 0x2da2624c6bd0e55 0x40c4d74c4b887a 0x8c438a4c4d8202)))) (q (q (q (w 0xd9c239422f845e 0x1ccc553423186d6 0x31463018a2e989f 0x310a629c72f1641) (w 0xc4c46e4c438bc2 0x188432f4c55862a 0x179c2f1871298af 0x260c5408a0e98b3)) (q (w 0x11942424c5b9416 0xf3622783cc98bb 0x14842ab84110e25 0x318601d836e98bf) (w 0x200a631c43f077d 0x65409a4c6581be 0x31860d58c6098cf 0x1c52619c9851865))) (q (q (w 0x180c55346d58daa 0x20c430f431f863e 0x3c00a88149063 0x28824f0c9e10032) (w 0x11942514c6985e6 0x2c6e58d855898d7 0x1c62636c45d08e5 0x1fd438cc71b0cd6)) (q (w 0x1cf45178c1e8e37 0x99c5178c08983f 0x1e92604c73d04e2 0x1b6c3814c6f865e) (w 0x26de4db8a2698e3 0x1494639c6cd1679 0x31de00a8c6098eb 0x1c8463cc6870b35))))) (q (q (q (q (w 0x31ee2e187350c42 0x439086870b31 0x1cd42e18c7b0c42 0x148428b87a098f7) (w 0x148428b87de98fb 0x2b2e22e8aca98ff 0x23aa640c6ad0e29 0x2a9a641c9b50a92)) (q (w 0x1cb45ff4c858e5a 0x2dcc12287f897ff 0x2c7e0cb8b55163e 0x9c613882670419) (w 0x321e0d781ab053d 0xa8a18fc31f145d 0x18bc3934c898d16 0x322e18887f9145e))) (q (q (w 0x18bc3458b950419 0x322c393872506b6 0x323607082a29917 0x323e06e80df0035) (w 0x321a648c313054d 0x2232649c8c10626 0x323a502ca05163e 0x20c1f24c8f81b2)) (q (w 0x20e1ba8371035e 0x167c2cc82430691 0x325654984768693 0x25041504c978aaa) (w 0x326652587149283 0x1c4a64dc2450c69 0x1c4a64ec555150a 0x23c0514c9f8d9a)))) (q (q (q (w 0x18a419f87228147 0x318e0308c629943 0x264a651c0c51745 0x1e740ec4ca58462) (w 0xedc4c74ca78ca6 0x7e2654c36906ce 0x2b6c3614cab83a2 0x16643c1859a995b)) (q (w 0xec23c1c6b50e16 0x4d22c8c591084a 0x8f41af4caf8166 0x17bc517820d0e4e) (w 0x10f42a945ef8dbe 0x14441eb850c9963 0x32ce28f88e48a23 0x250a65ac81310a1))) (q (q (w 0x12341ca8cb7896a 0x62c21f85569973 0x1f1e0c387c69977 0x294265ec5cd12a1) (w 0x2b7265fc6110d9a 0x2f941064add88b6 0xd8c11c8b9704f2 0x2f96481894f062a)) (q (w 0x330639f8bb1145d 0x1b0a661c74b17dd 0x20e43204cc58b5a 0x33261ca894a998f) (w 0x3022665c8390c8d 0x1f4a604c6bb0c42 0x110465e47d3872a 0x12443fd87d5077a))))))) (q (q (q (q (q (q (w 0x1245ec4cbd872a 0x33361bb8be097b3 0x333e2aa8a83091d 0x155a668cc130e05) (w 0x1c0a669c6c3196a 0x19346274cd58c0e 0x1dac3148c1306b6 0x1b34587886899af)) (q (w 0x336627982ff144e 0x1daa659ccb3128d 0x16cc3614cdb8e66 0x16cc21e8cd299bb) (w 0x292c551848e99a7 0x11da551c6b3146a 0x215c3f486ef052a 0x1a7427586cd1546))) (q (q (w 0x2b7c3814cdf88b6 0x2b7e5a7831b06ba 0x2da2670c77700f5 0x116c6674ce38886) (w 0x1ae435a89470846 0x339e1c9858699cb 0x184438c4ce98c26 0x191c5b2855899d7)) (q (w 0xc542fd8c4e99db 0x3084517835c99df 0x250c2d6894a99e3 0xc54510895499e7) (w 0x1a7c6724cf585e6 0x33de3398cce99cb 0x1bd267ccbf90aed 0x1a042bb4abb9576)))) (q (q (q (w 0x1b0c332871699f7 0x2f1e5e38a1c99fb 0x33fe2ff81c90ae9 0x2392680c0fb1455) (w 0x2e4c19d887b02f6 0x5bc481894f06ba 0x2f965f2835c9a07 0x1212682ca351455)) (q (w 0x1a2c34887070ae2 0x202c2a945718542 0x34262de894a9a0f 0x2874685cbbf1295) (w 0x1b22686c80b146a 0x344635b8d0f8b86 0x62cc80010b35 0x2a8e40586651545))) (q (q (w 0x3052689c56d0ae9 0x15b42b94d158e6a 0xddc2f88d178b7a 0x346e3558a269a33) (w 0x28aa68ec1cd0fb9 0x3643ee4d1f8d5e 0x29443d4d2181be 0x34963a08c149a47)) (q (w 0x348e21784431a45 0x349e44e834316e9 0x8f410f899904f1 0x240c4a78cdb06b6) (w 0x240c4a78289171a 0xc7c66b4279862a 0x34a62548946863f 0x2512695c2c91139))))) (q (q (q (q (w 0xaec44e4d299a52 0x3bc2a488e49a5b 0x2c7408b8395128e 0x266405d887b00c2) (w 0x1c9c34586df0542 0x92c323860f0e46 0x2274481894f06b6 0x1e3421e8d27127a)) (q (w 0x34be4088839102e 0x1c8c55c860f19cd 0x19ac33886cf0da2 0x8ac2fa85f30d96) (w 0xbcc3fc86f50dde 0x24fc480894f1a5e 0x252c2d28903129a 0x2b844068a3b0b7a))) (q (q (w 0x250c21e85531016 0x24f439c86c90ba6 0x1ad468a89511a4e 0x2ca2673cd2d1276) (w 0x66c4618c470236 0x16c030887b1726 0xad408b804103aa 0x56c0ae827f0176)) (q (w 0x1ac4077829f054e 0x1fe4472820f0392 0xc9c19c833b145e 0x24fc480894f19ce) (w 0x252c44e8903129a 0x1e543c687bb0b7a 0x154c4068a3b102e 0x1b242e98943087a)))) (q (q (q (w 0x2544693893d0e72 0x34b449d86b51a2a 0x1a6450e8d288083 0x26645a74b298cd2) (w 0x21ec4618ce7860e 0x62c0c18d0311ca 0x2274481894f02f2 0xb940868b1c9a07)) (q (w 0x25142548947072a 0x28d4594804109d6 0x10f468185571016 0x174c4a8894b1286) (w 0x1b2468a85a50b7a 0x24f444e87390d6a 0xb244a940419a4e 0x10644e8041163b))) (q (q (w 0x34a618d850714e5 0xc54696c2bb1275 0x190a698c89d1a5f 0x336c1ad860f0496) (w 0x9e414f4d338e66 0x28bc11182bb1276 0x240c4a789511a66 0x17c42d28733113a)) (q (w 0x9e46288cd684f3 0x136c2aa88111072 0x1b246988c8514e6 0x340c481894f0d6a) (w 0x24f402089550e66 0x10644e8b1d1a4e 0x227213cc3230aa9 0x32e44a24323963a)))))) (q (q (q (q (q (w 0x339430f894718a3 0x17dc36483cf0d72 0x28d431d874f0b9a 0x21e7c5551016) (w 0x187e35b85bd0ada 0x2544642c6111296 0x20a4156860f079e 0x8d40ff8769105a)) (q (w 0x25344808c9d144e 0x202c5258d27127a 0x2cf452082170aaa 0xc8c02089570d9a) (w 0x292c3568a2705b6 0x1b3459e85551016 0x250a0ffc04112ae 0x187c4a584b51652))) (q (q (w 0x1a6464e89450c1e 0x255c36681ff0cc6 0x202c51a83230082 0x99c66841ff8aaa) (w 0x173469286590cfe 0x183c30889510bf6 0xf3e3a28903129e 0x1ae44a380f7091d)) (q (w 0x16941558588905b 0x19c4339882d0d92 0x1aa41e787190e26 0x1d146858745113a) (w 0x3dc22d8c509653 0x1adc41689471296 0x28d444e869f0d72 0x7fc5948954905b)))) (q (q (q (w 0x202c51a8ae11496 0x255c693893d0aaa 0x11f20ffc3230082 0xf4443c80eb01ea) (w 0x105c20e48798fbe 0x292c51a86170722 0x2a3e5478586882f 0x1c2440885f1198d)) (q (w 0xf3c21e831b0aae 0x252c4a889551186 0x16f42e684eb09da 0x12a436489450b4a) (w 0x2e821e7c6b909b6 0x12a44a24b298d52 0x1d144aa84eb1743 0x183c64243cf879e))) (q (q (w 0x202c525871318a3 0x2544366843d0aae 0x32163a2874f12aa 0x1c4c36486111a11) (w 0x155c4058a4b105a 0x251c3558c85087a 0x255c19181ff079e 0x20b6693893d0082)) (q (w 0xaec49d80dd1465 0x25442e686c90d0a 0x13cc4a288c3105a 0x321444e86cd09d6) (w 0x7fc1e789470d56 0x24f402089570646 0x296c6924cb99a4e 0x19cc6864a5b8bf6))))) (q (q (q (q (w 0x254421e882d0aae 0x321465c895514b6 0x24f41e789470d56 0xc8c02089571a4e) (w 0x1c121e7c1ff09b6 0x20b644e867f1a5e 0x32160cd899906c5 0x20b465cc5d30d91)) (q (w 0x136c1918d27127a 0x20b61e7894303fe 0x255427584b51289 0x7fc191882d198f) (w 0x331a416c3cf1286 0xf3c4a1882d0e8a 0xc8c693893d03fe 0xef4086848c83ff))) (q (q (w 0x251a086cb4d1602 0x292c25487130d56 0x20b63208833079f 0xbcc1ac83270569) (w 0x92c5d686ed03a2 0x123c322838f0cd2 0x2c4441c848d0cde 0x21c4435886d0f76)) (q (w 0x16a4355894b0e26 0x12d42548943128e 0x32da337c6cd105a 0xe541de482d8b52) (w 0x12d42548943128e 0x2ca44358b17105a 0xa603e8028905b 0x13143bd88790eea)))) (q (q (q (w 0x123424785530722 0x21ac4378b111026 0x6cc355871310d2 0x15d44a1894706ee) (w 0x15b425a84a90ae6 0x17cc416894b0b7a 0x240433785f10bea 0x62c0b7894d127e)) (q (w 0x42c08a81110306 0x2554366889d03fe 0x1d3c4a88c510e8a 0x255c1918d27127a) (w 0x10f465b407d8082 0xc8c3a7895100fa 0x2eca03ecd27127a 0x19b438944c58d56))) (q (q (w 0x202c5488a4b08ee 0x12bc4a1466f901a 0x251c3378553087a 0x1b342758699098a) (w 0xf3c42b466f98a2 0x3144337894500fa 0x1d3c4aa89510d9a 0x255c693893d0e8a)) (q (w 0x42c08883230082 0x2d52020c89d03fe 0x230c020807d99ce 0x23940c5887b0306) (w 0x240c44e81ff02f2 0x106693893d129e 0xd74393823d176d 0x42e5a781950676)))))))) (q (q (q (q (q (q (q (w 0x2d120ffcb751139 0xf3e0ff83238622 0x12bc04a861f0761 0x5b42518197084e) (w 0x2b405780b102ce 0x7f403d40b18d72 0x1e3c08b81230132 0x1dec3cf80f30eea)) (q (w 0x15641f9845f025e 0x51409f847508ee 0x1e343c98a991026 0x1bbc431885d10c2) (w 0x60c27686cd0d32 0xbcc18a88c312aa 0x1f7400e894101b6 0x253c1e78a5d0162))) (q (q (w 0x240c4a6893f1202 0x239429085170a26 0x10421189570a4a 0x34844a280bb03fe) (w 0x1841be407b913a 0x31fc3e280e9022e 0x250c2e985768133 0x26641ac40b186f2)) (q (w 0x2f8458340e9832e 0x254436686990886 0x3ce3a2874f12aa 0xfc41bec78d0131) (w 0x18462588170f62 0x250c4a88b23087e 0x12bc2d2824b04ce 0x21ec07986c906b6)))) (q (q (q (w 0x253c52e820d01d2 0x240c4a6893f1202 0x149447286b903fe 0xdf21e7c89d0082) (w 0x15643d888170162 0x16944a1843f00c2 0x240407986c9095e 0x7fc020894d127e)) (q (w 0x3a058c89d0d72 0x2441fc851109b2 0x29c3a2822902c6 0x2c7c13780e9013a) (w 0xf3c058887b032e 0xc4461818309da 0x2f7400e80db0072 0xa2c14c829b0fba))) (q (q (w 0x1a2c34786910512 0x2ec690894500f6 0x153c44e8903129e 0x255c29288e50a26) (w 0xc60ff80410846 0x5a43c98119027d 0x230c0478863018a 0xc4c3fc834b19ea)) (q (w 0x65c481894f05e6 0xa9c0e380e880f7 0x251434c807a8123 0x230c0c184f30952) (w 0xa2c3ee80910626 0x108c289889d0512 0x2c7c3a289550062 0x1494472894f1206))))) (q (q (q (q (w 0x1ee0ff804112ae 0x1f7401680330139 0xd4c047816b0202 0xa8415187f90696) (w 0x253c0cb8b1f00f6 0x108c0ff85131206 0x1044ab852511ca 0xcb438a40338062)) (q (w 0x17d42f98c511572 0x202c51d8a4b0de2 0x8ac2798559101a 0xbcc18987f91186) (w 0x253449f8901129e 0x1ab429085171206 0x1ee36681ff0082 0xa84153828b1a39))) (q (q (w 0x25544a8844300f6 0x255c0ff87450e9e 0xcc43d818b0062 0x6545f24031913a) (w 0x13b44aa88c318aa 0xe643af407b89d6 0x16f405e894b0123 0xde43c68c7f0132)) (q (w 0x2c6c3d8881706f6 0x10fc030807b0ab2 0x12bc2d289451286 0x62c01886c90952) (w 0x1ae4472803310f6 0x24044ab84230a4a 0x10444e894d127e 0x328c4aa403183fe)))) (q (q (q (w 0xcec0858bff1186 0x144c44e8903129e 0xce0ff87390082 0x1d7c05e80e7022d) (w 0xcc47285190fbe 0xde42098399025e 0x1846318b1b06f6 0x22744a6893f1202)) (q (w 0x7fc39c8d030082 0x25543078b208067 0x11dc33386990b0e 0x16c02b83b5025e) (w 0x24fc480811708ea 0x24458d40a7929a 0x29c08980c7017a 0x24043ef80ef0d62))) (q (q (w 0x144c44e894d127e 0x148c28c81ff1a06 0x44c3d840918082 0x2394048837908ea) (w 0x12e4019887b163e 0x153c481894f08de 0x10f42de894b0b4a 0x203454888170f1a)) (q (w 0x203c58b880b15c2 0x340c68a89511646 0x1b242e98943113a 0xce35a81ff0e72) (w 0x239458d8b1f16ed 0x12a44a3851f072a 0x250c21e8033128a 0x16f42e989511296)))))) (q (q (q (q (q (w 0x2274481894f1a2a 0x1b242d28d030082 0xce35a81ff0e72 0x42c65940918062) (w 0x13cc4a288c30952 0x136c540895509d6 0x253c01887390122 0x7fc02085131206)) (q (w 0x13cc6648b1a8063 0x255421f80611916 0x2654461887b0dbe 0xcec0858b1f0e4a) (w 0x251c4a1851f11ca 0x240c4a784a9096a 0x340c0208513113a 0x7fc39c86c90b4a))) (q (q (w 0x2a044aa40918d6a 0x251401984db09d6 0x1ea019c1ff0122 0x255462a874516aa) (w 0x240c4a784eb09da 0x31fc620809880f7 0x205c1bd83790f1a 0x10fc03085590f62)) (q (w 0x169443d89430316 0x2463648b1f095e 0x24fc480894f0e8a 0xc401e8903129a) (w 0x1ec44e84230d72 0xcc4ab852511ca 0x24204cc1ff0082 0x253449f8901129e)))) (q (q (q (w 0x1ae4018803d1206 0x239403d889d0846 0x10401989570a4a 0xcbc622409183fe) (w 0x292c62886ef0e2a 0x202c2fa85f31476 0x110c2ac8b07101a 0x253449f89010316)) (q (w 0x1ab428e85210a2e 0x1494472807b113a 0xcc4ab86cd0082 0x254404c89550d32) (w 0x29e0ff80910e9e 0x202c5258c510e29 0x1b3403d86ad0ab2 0x1d3c4a8809912aa))) (q (q (w 0x65c0b583270122 0x234211810303fe 0x149447280a710f6 0x144c018803312ae) (w 0x1a445a2407b8082 0x20404e804b0946 0x227435c81831186 0x2974048834f0696)) (q (w 0x108c081819702d6 0xc4053887b011a 0x23944a781ff0a26 0x10401989570a4a) (w 0x1a44a140819206 0x20403d843d1a46 0x2340cb816b069e 0x1d3c4a880a710f6))))) (q (q (q (q (w 0x40c0ff85130122 0xc44ab852511ca 0x2e8402080330846 0xc602080330846) (w 0x34b2019c7390e49 0x227458e889d0062 0x10603087d28063 0x2dc2034c06117ed)) (q (w 0x1c5203dca3515c2 0x12cc4a940818556 0x24601889491a56 0x12b44a38c0b1139) (w 0x45a04cc0311292 0x250c0bf806101ee 0x255c5cc84b710f6 0x11dc3f9878d0132))) (q (q (w 0x13dc062869908b6 0x12b44a38091128a 0x230c4aa8d2b12a6 0x253c1798313062a) (w 0xc44a4889d1206 0x157411e87268123 0x1cfc19c835d06b6 0x1a2c5ca8b4a8133)) (q (w 0x45c665878a814f 0x3dc0ba80bb0882 0x193c4728bb112a2 0xcec517834d0c1e) (w 0x227403087250e42 0x16944a78b9910f6 0x92c39f86b50d92 0xc44a48099014e)))) (q (q (q (w 0x1e1a04cc9030122 0x5d408b86b31a0a 0x330447280bb01e2 0x144c2ae853d06ba) (w 0x2274030873f0122 0x240c4a78b9910f6 0x1e22053c0311292 0x67446180f7018a)) (q (w 0x252439f836302de 0x262058c89d0062 0x21ec03080b1014e 0x254c481894f1732) (w 0x252444e80910592 0x2e3438140998062 0x29c4aa86d7132a 0x1ad4481894f0132))) (q (q (w 0x12b44a384b71286 0x227404882c912a6 0x26601889490e7e 0x254c04c84b31289) (w 0xc44a4889d0592 0xd040cc83628133 0x29e1008205172e 0x230c03080c5022d)) (q (w 0x5bc0cf819d10f6 0x2c60188949113a 0x27c0b8808902b9 0x250404388c300ea) (w 0x14042af850317ae 0x266439482eb05ce 0x330c1b18be50472 0x1ffc3c687950162))))))) (q (q (q (w 0x2974472852f1456 0x240c4a78327014e 0x1aac25b89430122 0x251c07b809912ae) (w 0xc44a48751095a 0x14bc6824089913a 0x66405888e50f0e 0x29e35580311292)) (q (w 0x2c604c8a2912ad 0x1b242d28cbd1a11 0x1ff443d868500c2 0x255405888e5163e) (w 0x3dc053835d0112 0x24444e8903129e 0x1aac22d84b71286 0x25243a884ad128e))) (q (q (w 0x2c7404c89570062 0x2522044c945113a 0x254c04480310966 0xef2018c89d0592) (w 0xc469640898f9e 0xc644e8b75113a 0x333a048c45b1779 0x137c28a809988c2)) (q (w 0x130c2638476814f 0x39e07b84908163 0x11441dc80611101 0x3ce1b38369085e) (w 0xd8c1ae82e91599 0x58e2b6869282bb 0x21c43ca833102b5 0xadca390a4a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,75264709141079201391853665),(4,14942159955973048942596),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,567635518703615654761033194116099912826885),(24,1376296),(25,77078245494001026708545726),(32,314470925933311835585707712529),(47,900799093062967305),(52,99136086640974748669124625),(61,1022574139820154865835366203414),(62,77379886400846562447302801),(64,14093884496544902529063),(65,5132058759699407531524040141357188),(68,15200585535083281694728),(72,314470925933311842184455307286),(74,131401304367238),(76,292183169190877666690411528214),(80,279803768798001336046537932822),(81,62870636662092569238446220),(83,37783285731457754636484630),(85,130869245464505973024653331),(88,12544308439912179998740),(92,968373436358566035),(115,12618104419007622332441),(116,579414276066963901515499298961),(121,99140809552467940352745497),(131,1044959372659425413),(133,633902377769191265085330546845),(134,1062183989246545999232332513305),(149,12544222866021097578525),(151,2150145892881844370974053398265860),(169,1062977070576345257),(173,38388006895649661806395414),(174,77379886400860856501141659),(177,1126035162276708530),(209,1315079681447624741),(219,1040442026653720711),(220,1315075283132653572),(222,38388006895679902000398401),(231,810742502202318980),(236,10847144907794660253702),(240,29319661241973535297241117),(241,126455515504774),(243,1843241),(245,116558702747783),(246,66497856775239681491239059),(247,14020097521899197530204),(261,1544788004810915872),(268,128452353101016640017170444),(279,14093884496544902029359),(280,1531287651155091523),(301,1080943078694789144),(309,116559507521561),(312,8892384591956164354210),(316,314473646569853338256736239648),(317,1139538264241840292),(318,102762974748764479068282900),(327,12081062043),(360,16644472873),(362,99136086640987943144570948),(367,517249969260287540654578205189242106429468),(370,29319919505397767626555414),(376,75564874335441879479607453),(390,9335106447525834768546),(391,9335106447525364908189),(399,5192928284428498146676421292368034),(401,106115020243117),(418,140754200363239),(420,74357498236005667501834374),(434,80273342496835),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(447,1459212463857246212),(454,954875284611965060),(463,12027736546106405347334),(465,116561118134297),(471,963883583378350214),(472,1035941177416278150),(480,12544457070244822425682),(481,1108009767241474203),(486,72846340826363998915141768),(488,15053020595190753755202),(490,923326993851793540),(493,932334193106534532),(496,986377388634980484),(498,119860593524899),(499,103366241001619),(523,1022576860013884418400430186569),(525,9445818439365111021737),(526,124825649582289029129879566),(570,1531274456545656852),(573,287231408959917638049996210196),(574,15089733908562725355524),(582,1540282755446259734),(585,14020592917858611003452),(586,3449191),(610,314471832295657678928018063380),(613,126941712488478997090025498),(616,2576175541550174941234547688718396),(648,1135030266232471708),(672,9150589481488032718968),(678,38386973855493775927328800),(693,222108194725954),(696,76472675617387814373859476),(712,1076488417469587590),(713,114852565098911132782338093),(714,1544788004811014224),(727,1035937873579024425),(757,1144046262788087982),(759,5192928283823149576955496355872928),(763,1639371844329504812),(764,307042076882473917298936135724),(773,109413085282471),(774,1135039063399170220),(782,2576140873485644109582156943425570),(783,136905171460193),(794,1080995317645164718),(795,1144046262788145326),(796,1144045712428351662),(809,14610298719827390726178),(810,636377351706853698213279768712),(828,257522661221316976362240917526),(830,129359564235807841105625138),(833,1153061708313116883),(874,14093884494345342009403),(880,9076816018191502762162),(881,1144052860663316666),(889,103065538357668497993728060),(891,29319845709414273399390228),(908,1720444884026638398),(909,1616862092597116990),(911,127558517137613),(915,1153061708313116862),(940,188188649182078803550041849860),(941,14351864145614343290884),(942,12885237784),(943,14647012050793696116740),(944,11400650838089163833364),(945,129660319644891343849947155),(946,12885336088),(947,1157562009605546008),(948,14352044302795457003554),(949,9445881522749001547966),(950,12950091770787864870978),(951,15200680126069894455316),(952,3547445),(953,2555846082063747991168796903096350),(955,3350797),(956,3547409),(958,14499618272979467206722),(960,3252501),(961,9408961004756541432034),(962,3252503),(966,3547417),(968,3318043),(969,3547421),(971,3350817),(972,3252517),(974,3252519),(975,14794766178158820032578),(976,14942340130748496445506),(977,99135754459968184181399577),(978,14905446625006743552034),(979,15089914065743839068194),(980,126035018123768025208995866),(982,67102504287595721995239566),(983,139649252048921),(984,257520848017045989605989679112),(985,105565196288025),(987,12885426217),(988,26297162157932335048474646),(989,3547447),(990,117268165960611931365933084),(992,80273342496875),(993,1724931989905834064),(995,12986944728738130567197),(996,3252551),(997,218259904028738),(1002,3481929),(1003,2941257),(1005,129661795582611912733114394),(1006,756685010740740136),(1007,14610298737421724516418),(1008,224307217981506),(1009,126035018231867610875183154),(1010,900800198816596040),(1011,954843394345042004),(1013,126035128903311658865688636),(1014,37783433354950489835978772),(1016,1153027620096827559),(1018,3137895),(1020,8633945525140149616802),(1024,864771401797632064),(1025,1134987379439861884),(1026,1143994578694602878),(1028,1080944183911415920),(1033,3514721),(1034,963850593599782998),(1036,1035908187637710950),(1037,80273342496792),(1038,1008886589873487968),(1039,2576175540341064627155384631164976),(1041,648580474184736792),(1042,3481959),(1045,12544276913065118244884),(1047,810728206269186100),(1048,15053047628335000698926),(1051,9445602264932722991264),(1052,3481969),(1053,657604719426961424),(1055,124826092412252981700476978),(1056,36574286151890077655572502),(1057,1117012568181407864),(1058,76171218831155811610493076),(1061,4686036011203080978492),(1062,1335337),(1065,9445872513899875238061),(1066,99517144924307),(1068,12618144956902162473030),(1069,8486403092793753395252),(1074,99517748904069),(1075,77380661380311127124476073),(1089,8855473082259450224692),(1090,12544348967910376710169),(1106,633902378027486212865582768290),(1125,9408970012502665863330),(1142,711649014467035166),(1160,77380661263193892682203295),(1172,106389641527147772022104089),(1184,103366241173637),(1198,99136086640987943144554504),(1211,287231408701640696420439924761),(1224,633901773306272447823716139170),(1226,9445881522749001416894),(1228,8633945523490613641361),(1230,123314603042287727034376258),(1232,1139540462862303411),(1235,954871433368084626),(1237,9445881521099733065823),(1239,1116972980930379896),(1241,1657386792460812336),(1243,314474553264218049228617269280),(1262,1035945576267300947),(1264,981902380337037398),(1282,633897842784550031554388033552),(1286,1044959372122824868),(1294,12618036868861838114889),(1295,12618036870511105556559),(1296,14020097521899197399100),(1297,127558517104804),(1298,846776247090651269),(1299,14093884498194169839678),(1300,572025877991956511),(1301,12618104422856248696854),(1302,940937193163764747767149928516),(1303,9408893426020367302818),(1304,1720444882952806462),(1305,869294245831483540),(1306,3383639),(1307,12654934849062871531528),(1308,1720444885033295903),(1309,3416445),(1310,3121505),(1311,309521886338974382107604516944),(1312,309521886338974382107604516896),(1313,115457101795695841719935038),(1314,1153060609606951132),(1315,1153061709319864540),(1316,12544308438262644121620),(1317,3383679),(1318,3137917),(1319,1540278907021344799),(1320,2535603292889062664220725840937040),(1321,1148557009912430812),(1322,1067452076055724084),(1323,1157564209166024768),(1324,1157562001754161216),(1325,1153060609539842268),(1326,8633945526239057166495),(1327,1044934630695026824),(1328,1121495268899487796),(1329,810713909262090292),(1330,864757104790536256),(1331,136902687227928),(1332,136894835392536),(1333,65976335400984),(1334,136895640698904),(1335,65977140707352),(1336,1724945185656176744),(1337,1148557007965921468),(1338,2810197),(1339,9150310206077084893214),(1340,1157565308677881920),(1341,1157562001888608320),(1342,17047224446),(1343,1148557008301686972),(1344,1148557007965921461),(1345,2892119),(1346,3137889),(1347,1724931989905735712),(1348,42540468488705584851994937015665967263),(1349,111225640025578959729721392),(1350,1157494381789249600),(1351,103669742959008987713650758),(1352,3416405),(1353,2892117),(1354,128101158289432),(1355,292183169190877664491053039648),(1356,3449173),(1357,14093884494345342271571),(1358,846776247359185044),(1359,4686035998008136040479),(1360,15790975944126792171580),(1361,13023973337519358664786),(1362,12544200349122673803284),(1363,1153061709319864508),(1364,1720444884831944769),(1365,14020088509750529646652),(1366,135802303979668),(1367,70729281728435107755532450),(1368,9445818439364976648352),(1369,633898146528692006745246269599),(1370,1153060609002799292),(1371,103366241173673),(1372,2150158270771006118241827568320546),(1373,309520072655047512638869700640),(1374,117110606307475),(1375,309521886338902317915691253780),(1376,9445872513898734166197),(1377,841870561897722977547578941522),(1378,9408852893621573304462),(1379,5192928284428055208616731950260389),(1380,9445872513898734067869),(1381,12544308441011691626564),(1383,15033172033),(1384,3514709),(1385,1148557009912512744),(1386,1134960438653132824),(1387,8892375584755768656008),(1388,127554691555464),(1389,3449209),(1390,299617157098853708131478446100),(1391,5192923331761203702374214038446237),(1392,3383655),(1393,9445872508952140120272),(1394,9445872508952140120240),(1395,4612235505416387600413),(1396,2576168112700828914873734296748080),(1397,8560329678483520290951),(1398,14093884496544566927422),(1399,9445872513899069612189),(1400,72846562326919316090921136),(1401,940904555893093637798738427996),(1402,37783396443445195127889940),(1403,38386604875566957466009631),(1404,945889557857612051978509598742),(1405,8892235973167320187016),(1406,3088727),(1407,114852565098911131708653597),(1408,3514711),(1409,72544109484064626829803720),(1410,9445818464106941358256),(1412,1044959372659728548),(1413,711622071800832024),(1414,12101951378660031799366),(1415,15385147574505182036028),(1416,3449175),(1417,3137879),(1418,14130737436900431904838),(1419,3449161),(1420,8633927506343123763357),(1421,257520848017045989606123896840),(1423,77379886400857008009109649),(1424,9445881522749001547998),(1425,12987016787981905764384),(1426,648558481267425289),(1427,8560081976655388745861),(1428,14093884496544566927454),(1429,262470492037476336092465086468),(1430,13023964333070359429180),(1431,262470492258846274375257702404),(1432,76171182126846889913057476),(1433,76171182140357687318487176),(1434,309521886338924839761984585760),(1435,1040454673453670599),(1436,11990861078954968186946),(1437,12618144956902162448454),(1438,309521886338924840862301519904),(1439,2793801),(1440,1544788004811014176),(1441,99517748903997),(1443,116561118134325),(1444,7748766872050519959116362566647870),(1445,1148555905367113890),(1446,3514697),(1447,77379886400854259230040221),(1448,12987016787982039646225),(1449,810733700538114069),(1450,77379886400860856299806865),(1451,574472488588319747308102787092),(1452,940937193163764738970586939412),(1453,14020376745076497219676),(1454,9076816018191838306482),(1455,114852565098911131373248581),(1456,103367843513964111937658905),(1457,108203214782563847118676038),(1458,3023201),(1459,70730683680981960566825122),(1460,279807093712985204193264795680),(1461,99136086609449551411879944),(1462,99136086609449551411879961),(1463,7379400237759766667285),(1465,633896029395861152452834492561),(1466,12886278169),(1468,38388006841633956014825497),(1469,12886376473),(1470,1139547611433148648),(1471,1139547611433074881),(1472,2109568691251538281200733216997384),(1473,900799097895395409),(1474,1139548159443697837),(1475,1139538264241578148),(1476,864776896871931929),(1477,138549740404761),(1479,2352987320683521356116354364768264),(1480,117659019165721),(1481,633902377769060657947357741201),(1483,1153060604975915181),(1485,99136086640974748803276808),(1486,38388006841633956014825492),(1487,5213094309532466471032427897823368),(1489,12544348966810663755796),(1490,136904701649089),(1491,2576168112700718162342352488218646),(1492,1121531563320606945),(1493,136905372786913),(1494,136904701427878),(1495,12581147876616525348872),(1497,292188911588520833979833827348),(1498,140754200477927),(1499,8633945525139679756445),(1500,77380661420849020926410911),(1501,13245293717513747087382),(1502,314470925933311840535187865622),(1503,17181909223),(1504,9445746381770938777757),(1505,38387859353252509715259414),(1506,7121298995898702102685),(1507,59489889687644719326842746525016703014),(1508,108205022599515166275854434),(1509,287233222348656069942127542292),(1510,12987079838376621506589),(1511,9445818464106471563440),(1512,9445818439365110915232),(1513,3914973049548201639138904603533336),(1514,12987079838376621940768),(1516,9076843046387410083975),(1517,4686036011203080994878),(1518,103366240837765),(1519,138552693170293),(1520,124257968619629),(1521,1153060609606951100),(1523,8855473099851636269140),(1524,8855401035659521876039),(1525,103366241058837),(1526,9335178524911887360157),(1527,77380587377131808972079252),(1528,4464580491881843695638),(1529,124807187701924),(1530,1062977068026208420),(1532,124806717800596),(1533,77380661420849018577494191),(1534,9408911461862038323366),(1536,886400735498763035596462563366),(1537,9298023808193663434908),(1538,9445881521099733713007),(1539,14130737436900431904790),(1540,77077913385045457242562722),(1541,38388006850642804537008153),(1542,12886278208),(1543,16643981353),(1544,633896030576466281221019943071),(1545,9335106449725394895010),(1546,140754200477937),(1547,12544348966810663952413),(1548,1108016365787996358),(1549,14093884498194169970750),(1550,12080021545),(1551,631423777865834847792350462114),(1552,9445818439364506919072),(1553,138004548583588),(1554,5192928282312435154891671529078943),(1555,77078171589914098054824056),(1556,1148557007630377119),(1557,887303695062114436),(1558,108203214755541699262988329),(1559,14093884494345342296095),(1560,959366236432547907),(1561,981897982156210240),(1562,9408979023552426025150),(1563,886403455877045606638934573126),(1564,435807185773826451725500874887),(1565,12987016787981905797152),(1566,9408979023552426025119),(1567,1711506404651393084),(1569,1711436585663029340),(1571,14020088509750529450013),(1572,9408965508355497582782),(1574,9150553421901131186296),(1575,1148557009039663292),(1577,9408979023553701462238),(1578,869298644079050780),(1579,77380661380308928101482672),(1580,1720444884563615838),(1581,8117382613242311696448),(1582,990910129817288852),(1583,945892580172179116144766607392),(1584,108312969494662),(1586,76170185763930494244798588),(1587,65893578449967793822720146),(1588,14020376746176210174044),(1589,9076798001594171441302),(1590,12544308438262912557124),(1591,122106193731488467881656354),(1592,1153060608666992827),(1593,314474553190431072933779046432),(1594,314474553190431071832119705631),(1595,70730204155725630730969234),(1596,9261373541367982907558),(1597,77078208586999332232478817),(1598,122408425186410819356295234),(1599,119688342092277903713206338),(1600,1720444884832075838),(1601,1004420922859872286),(1602,633896029395852148002358796433),(1603,12617949347),(1604,138000857333908),(1606,64079746962660933212717188),(1607,959366236432547868),(1608,869294244891959444),(1609,106115020120092),(1610,13023923784178958221332),(1611,287231409033736142291944603668),(1612,15237582629114894729278),(1613,1080995317645164735),(1614,314473646569911886701293961248),(1615,14093884498194169970782),(1616,77380661420849022000029855),(1618,1531340429323894851),(1619,2150187975286212965561768824029190),(1620,1477290635920277571),(1621,1044931881915711527),(1622,1896081971496255592),(1623,981886983952621719),(1624,12987016787982040137801),(1626,3088737),(1628,140754200477897),(1629,12986944728737324933137),(1631,2576175539736601708340871393149008),(1634,13872496543863466156105),(1638,124255820685381),(1639,292183169190877664491052728342),(1641,299617157098894243277373513760),(1642,1153060609606516909),(1644,2576175540341175249067532026814493),(1645,9408979023553499766974),(1646,13872496543863466238025),(1647,38388006895683750425436213),(1648,15089778950056423038980),(1649,279807093712985204191117180945),(1652,886400735609443500039458119753),(1653,14093884491596093440062),(1654,279807698175895011507852148768),(1655,1148557009375207605),(1656,5192928280801277749776693052326048),(1657,8486403086198965608488),(1659,304568916554973918433837842454),(1660,1044942877837525140),(1661,135805256892580),(1662,945899833727092300320657358910),(1663,1085495068713197741),(1664,12618104422856248696863),(1667,1855536379099578448),(1671,1153058410315260135),(1672,140754200436967),(1673,129757943226532),(1674,140204444664049),(1675,136905037242564),(1676,136904700698693),(1677,14093884498192559169598),(1679,12618036868861838139414),(1682,139104933036273),(1684,1148557007496159389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22020e3c2c51145 0x4fc03082f301d2 0x1fcc3c68793022e 0x3140c184ed08ea) (w 0x4a409881611192 0x243c07280b3020a 0x228c08c8367134a 0x4c60c1855881d3)) (q (w 0x2a44094880d1192 0x1a6454f823111d6 0x26a44d8843d09d6 0x1724364874f0e8a) (w 0x264c07484a30762 0x12a44c7899b1146 0x13541ee84af095a 0x71c49f86b909a6))) (q (q (w 0x8a616088a283ff 0x7fe0ff829992ea 0xec214dc2c112e9 0x256a173c5df0b92) (w 0x1ce436442eb8576 0x24a454982308683 0x26c41a5c4eb0d32 0xd044ba86c90e5a)) (q (w 0xb9c1d88c7b1352 0x24fc35c84d307ba 0x228c0ff89b5038e 0x12b44cd84af131e) (w 0xa6a0ffc4a91326 0x264c0ff84a301d2 0x12b4254898f1336 0x135435c88a3095e)))) (q (q (q (w 0x1a6411840e989a6 0x11bc25c41ff89d6 0x31821a6c54f05cf 0xdf615382a10516) (w 0xed6464812911d5 0x1c141e7c31505d5 0x135c16089750e8a 0x60c1da43f1899e)) (q (w 0xdf424243b582f2 0xfe606e831307e7 0x7ec08985a50775 0x3184279802f027e) (w 0x2154464825f06ca 0x25d449f83f90ff2 0xfcc17982c1058a 0x256c1da8c31090a))) (q (q (w 0x264c1f889b10576 0xd9c4d2890f069a 0x1e4c26784d50232 0x39c3fd87d50ffe) (w 0x1acc1b4836b131e 0x18fc38a434d932e 0x26a44d886cd0652 0x1d343a18975136a)) (q (w 0x10bc2b387510e6e 0xd9c1b483b90776 0x26c40cf8bee876b 0x25d423c87510d32) (w 0x18444082c10226 0x264c1b3836b121e 0x159436443f18966 0xda41dd83b50b4a))))) (q (q (q (q (w 0x296456043b586ce 0xb0434c89751362 0xed41f880bb08f2 0x135c1b384b31326) (w 0x1fdc54884cf09a6 0x2c0443787fb0faa 0x1acc1b4836b01ce 0x263c1a682eb1336)) (q (w 0x13b423a434d932e 0x2bc1b243b5818a 0xfc63a2829a8777 0x23241f88ac905d5) (w 0x264c0ff83b51362 0x39c3fb8a91096a 0xda41a684b71336 0x133c26b836706d6))) (q (q (w 0x24fa1a6c9970d66 0x170c2ed899f185a 0x16941db843d1352 0x1f541b6836706d2) (w 0x183c30f43f3904a 0x228a263c7190847 0x256a1a6c0e9069a 0xda407344d3856e)) (q (w 0x228c26cc6b306d6 0x157e28e87c68abb 0x1214151885518c1 0xaec49f895b1862) (w 0x13544518685058a 0xc544ad44d5899e 0x296434e85658e0a 0xed45d184791362)))) (q (q (q (w 0x25d41b3836b018a 0x256c06d8a328acf 0x232409683650576 0x13643fb8a910ace) (w 0x4b64ba84cf09ae 0x8c634c84f70461 0x228a267c7451581 0x8a426a8993025a)) (q (w 0x3a44cb834d0d0a 0x4b6314872681d3 0xa9c14581cd06c9 0x5cc667434d8542) (w 0x26b226ac0fb0a3e 0x228c07484d78592 0x1136226898e81d3 0x16622b3c1cd0549))) (q (q (w 0xe8635d862d0742 0x1c8231fc1c3054d 0x4ca327c6bb0c42 0x1c12337c2e30626) (w 0xda461647298636 0x574153477586da 0x19be42a866e82bb 0xa9c14581c106c9)) (q (w 0xc64381477b8542 0x11323c3c6070dae 0xb2445140f381e6 0x1e264a0895a889b) (w 0x25d409982e3056e 0xc8406d85668f17 0x159e3c5897509a6 0x263c654843d1351)))))) (q (q (q (q (q (w 0x1fbc3ea85d30b9a 0x1a741b3836b08e6 0x159c1b2478b8b4a 0x1d0c577456781d2) (w 0xc8406d834c8f2b 0x159c14782ed0266 0x5721a6c36501d2 0xa3c56080db028e)) (q (w 0x57618d87450d16 0x2b7c33f878b0d91 0x264c1ae82e9026a 0x140c28381471336) (w 0x1d144d2890f09b6 0x8e44c841478636 0x4d40ca8b4f06ba 0x243c0a387050db6))) (q (q (w 0x256c18d8745134a 0x269418d815d1282 0x26b41a6836501d2 0xaec4514147889a) (w 0xbb4171894112b6 0x3a41b281470266 0x228c15082ea828f 0x24fa05ac0b5015e)) (q (w 0x2a441da415d8baa 0xb041e7897485db 0x2d60a380b51146 0x256c618866f0ef5) (w 0xb1415d8975127e 0x51e07488a30582 0x26a21a6c6b50681 0x159e39a83cf9646)))) (q (q (q (w 0x19be35885b10ee9 0x1ce42b3818d12e9 0xfcc3bdc6c90acf 0x1fbc54886b1101a) (w 0x7fc451898f133e 0x151425184af074e 0xeea3c5c6b909d6 0x256c17982a11282)) (q (w 0xeee13f82810dde 0x1fa4568883f10c2 0x13ac1b6836b03fe 0x26d436686ad0d32) (w 0x12bc4c7478b8f16 0x113425789ac8f8b 0x1e2617987888f8f 0x20fc377827f0502))) (q (q (w 0xdb41b586ad0d9a 0x16a435885868fa7 0x189c31689a9133e 0x26d42b387270c1e) (w 0x228c08281610fa6 0x13ac1b68369093e 0x2b8405983650d32 0x2184548880d0fd2)) (q (w 0x1f1c4c781ff15a2 0x266c22689ad0f16 0x51c4c980b51362 0xa043c486ee893f) (w 0x1fa4568883f10c2 0xcec4ba478983fe 0xba44d481351252 0x159c34187250c4e))))) (q (q (q (q (w 0x228c4c78a91101a 0x13ac2a284af03fe 0x1a0e23586890d72 0x26d435686cd0f11) (w 0x1a4423583730d06 0xdb41b5890f093e 0x13ac22689ad01d2 0x51c4c986991336)) (q (w 0x127e4cb80b51362 0x1ab436683bb107d 0x1fa44d8836d06d6 0xf3a1ddcad110c2) (w 0x228c4c78c7b0306 0x128c46484af0762 0x1a0e35c80b7024a 0x1dc21783890811))) (q (q (w 0x1bd40a085590be2 0xcc4ba82fb030e 0x143409982ef05d2 0x1a6427581191192) (w 0x2a4440687f30f26 0x266c0ff8ad110c2 0x1f1203bc9931362 0x1dec4c74141887a)) (q (w 0x203435c84af1146 0x174c65444099522 0x13ac0a084090b4a 0x26c40ff87ef0faa) (w 0x72c650820c8813 0x17342b9857b0d0e 0x269448783890bfa 0x243c54441cb8e6a)))) (q (q (q (w 0x72c4d44389934a 0x1ae403b81270812 0xd9400789931336 0x203427589a50d06) (w 0x26c44cd81ff1522 0x26641af44099326 0x25d44408739062e 0x5042ac818d0316)) (q (w 0x269448781cb1352 0x2d6c2f741cb8d72 0x25d439c80330d96 0x243c0a08559031a) (w 0xe22286c6b91362 0x72c28689a90e6a 0x1da099c6b90266 0x228c0078133024e))) (q (q (w 0x2cc0af816106ca 0x26941dd89b50812 0x265c35c869909d6 0x2b444308a91101a) (w 0x264c4d8899b03fe 0x5f40a0855880ef 0xcc39a89751352 0x1ae417782e90e4a)) (q (w 0x5e463d83ce8167 0x12bc451898f0762 0x4d465780b70946 0x23ac51c89b50166) (w 0x265c35c84eb00ee 0x2a4440687e91496 0x264c4d8899b03fe 0x228c0bc855480ef))))))) (q (q (q (q (q (q (w 0x2a4440684eb11d6 0x144c4d8899b03fe 0x5641dd8c828167 0x13ac0ff80770166) (w 0x26c44c986991336 0x26b4074849f132e 0x1de05a8147089a 0x1ad42d48d151351)) (q (w 0x1fa451a855c8167 0x264c03b80b783fe 0x2d44d8899b028e 0x3a63668aa880ef) (w 0x184457687f50b0d 0xd92099c36d06d2 0x23244ad812510ca 0x8c413f82810176))) (q (q (w 0x1fdc54887e308f2 0x28a4073869911d6 0x12b425989971326 0xdb41b3836b06d2) (w 0x4d64d886cd0d5a 0x228a0a0c7a3127d 0x26b405a8077026a 0xd144cf40b5889a)) (q (w 0x1a6c33e41358b52 0x1ab41b6836b0502 0x16f44cf41478d9a 0x1cdc35a86c882bf) (w 0x209c58080e682c3 0x16f449f899f0eea 0x1acc0b085a50baa 0x265a0e5c36b06d2)))) (q (q (q (w 0x2d44da81cb095a 0x11344d680771146 0x228c162815c80ef 0x8c6162893e816b) (w 0xbbe1b3836905a9 0x1f121b2c6b90d91 0x1d044cd89a905de 0xd944138b4d0e86)) (q (w 0x12bc4c785a90b0e 0xd943a089a90c22 0x26d2177c36d06d2 0xbbe35c82ef15a6) (w 0x256c13f82f3156d 0x1b340a3883f0dde 0xdac3648567136a 0x2034275869906da))) (q (q (w 0x24fc56888611522 0x7fc3f48ae10cde 0x266c451898f0713 0x26c435c84ad095e) (w 0xbbe254899305de 0xbba099c3290265 0x17ec2ba42ef816a 0x77c0e3893e8777)) (q (w 0xeb41e7c56d0b3e 0x1dc05a82ef133e 0x1ae41e740b58d72 0x1ac44cf85bd075a) (w 0x7fa05ac077016a 0xca426342ef94ea 0x3a44ba43cf92ea 0x1a7406484788813))))) (q (q (q (q (w 0xa6224fc36706d6 0xf3a263cbbf0e72 0x21bc0a389b10e8a 0x26d428e8b3b1602) (w 0x265c1b58369098e 0x26c20a3c0b5177e 0xf3e3a0874f0812 0x15449f81df14bd)) (q (w 0x10261db83b90b6e 0x21bc1e789a9087a 0x2cec3fd8b010faa 0xd9c1b583690a3a) (w 0xd9c1b48408879f 0x28d407388a28813 0x26a421e84090f9e 0x256c1e789b50e6a))) (q (q (w 0x1acc1b58369028e 0x2d45df86c7132e 0xbbc4d8414780ee 0x228c4c983f101ce) (w 0xda40a3898f096a 0x2efc4cb86b306d6 0x1d4414c4147816a 0x51e5df81471336)) (q (w 0x25d436685a90265 0x1d444da89b11352 0x4ce39b87430e9a 0x161c0e586111369) (w 0x1acc1b683690b52 0x1fec41284b7131e 0xa8a0e5c8a309b2 0x1b24177c6850386)))) (q (q (q (w 0x2ec0e589a90bb6 0xd9c1b5869908f2 0x1fec412866f127e 0x1fdc548849f12b6) (w 0x228c259899309b2 0x1acc25b898f0266 0x1a143ca8c8c8397 0x17540e186c90cfe)) (q (w 0x24fc09981cb1362 0x209424f866f12b6 0x13643fb87fb1522 0x12dc4c988a3131e) (w 0x1acc00580110966 0x326c39241339336 0xf3e35a81cb8e42 0x265c0a38133133d))) (q (q (w 0xa82099c077016a 0x19fc3428ac90292 0x8c419085df0d92 0xed44d8895b1192) (w 0x1fdc54881ff093e 0x12d4451899301ce 0x1acc1b3836b06d2 0x52609980b5132e)) (q (w 0x19bc4138b010ab9 0x102613b865e8463 0x10f430788811352 0xedc2c3842f087e) (w 0x131e1b6836706d2 0x197c3078cab0b1d 0x10fc440827700ce 0x26a41b68369085e)))))) (q (q (q (q (q (w 0x20941f984c70b52 0x1acc2ae87fb0faa 0x26d428e85568a1b 0x22044ba818f0166) (w 0x16a44d4827704ea 0xadc1ad89748167 0x8344ad82e305d2 0x7ec0ed81c3037e)) (q (w 0x2cc4d2890f03f2 0x131c28683b900aa 0x1f5441283f31016 0x24fc2ae87fb146a) (w 0xda40a4898f0462 0x265c359807706ce 0x4cc0a3899f016a 0x2ce28e80e880ef))) (q (q (w 0x1cd43a789b512ea 0x26a42d482d48293 0x26c43ea886f0292 0x39c1f887fb1602) (w 0x1acc1b3836b06d2 0x2cec58981488463 0x1cd43a089b51362 0x228a0a4c36b06d2)) (q (w 0x1d144ba42318462 0x1c6436683291362 0xb5628e86111652 0x2de25a80b71325) (w 0xb52171c72d1362 0xb8c4da8b3b1626 0x5244d48231131e 0x4cc03b836b06d2)))) (q (q (q (w 0x2d44cb8147133e 0x2d60c58b5080ef 0x26b2099c3a90945 0x18fa03bc077089a) (w 0xa043f14147862a 0xb8e18981508463 0x256c46482e9833a 0x127c26d80bb018a)) (q (w 0xd9c1b58ca508f2 0x9d433043f19326 0x7cc11f8360898f 0x15762fd8c708a1b) (w 0x15da2b3c2390cb9 0x1d2c560458f8ada 0x95412c8ca68bdf 0x96600289a3121a))) (q (q (w 0x58a32ec2250c19 0xfc414d46838d6e 0x2a4403b89b10d32 0xda41b580e70fee) (w 0x228c25689970d66 0x11344d684b31326 0x1a1c10d8b8680ef 0xc342ae8703041a)) (q (w 0x173432b8661047a 0x269448780f30bf6 0x16a461b40f38e86 0x1ad435b89b5133e) (w 0x50210dc36d06d2 0x86c36485a50baa 0x1dc3a180f31352 0x1f54412849f12b6))))) (q (q (q (q (w 0x39c3fb87fb1522 0x264c451898f0d66 0x12b425984b7132e 0xdac1b4844d135a) (w 0x19bc0af407786ce 0x2d3465440f3927e 0x16f44cf866f104e 0x174c4c7843d0b4a)) (q (w 0x5060ae80771336 0x504570821b0d91 0x4d4654415d8d66 0x263c21e815d0f9e) (w 0x4d60a080771336 0x264c26d849f0ac9 0x12d44ba8ca51362 0x1c4c19486650d9a))) (q (q (w 0x2c04548886f0e32 0x19fc35984d90fee 0x184403b899b0a3a 0x1adc4cf86b5136a) (w 0x228c0a081350d92 0x19bc5df899e826b 0x4d41b2899682bb 0x108c4cf41358282)) (q (w 0x2c0443782d50e26 0x1acc1b583690916 0x1b3403b899b0a3a 0x1d144d88739136a) (w 0x2dc4cd4141826a 0x175407940b780ee 0x169465487cf15c2 0x50414c40f3931e)))) (q (q (q (w 0x264c1a588a28283 0x265c03b899b0952 0x24fa0afc98f0282 0x2db42b680550caa) (w 0x1f544cf895b0772 0x228c3f783890576 0x1ab4254899303fe 0x57c4ba8739136a)) (q (w 0x26941b4898f01e6 0x4d403b899b06ce 0x1b940a089970d72 0x504257899681e7) (w 0x263a079c0f302bf 0x266c079843d02be 0x1f5c2c340f380ee 0xda430885a91952))) (q (q (w 0x3fa0ffc98f06da 0x194c16082b50f0a 0x19d412a824f04b2 0x1c5436a8c2f0c8e) (w 0x1c00289a3121a 0xca435680771336 0x1eec525883d0846 0x32a43ec87cf169a)) (q (w 0x267c3a289750282 0x266c4c7843d03fe 0x26d4356815f00ee 0x4d407989b10e5a) (w 0x1bec01c82a6800b 0x15dc2ba827b071a 0x1c62003c1c30952 0x1c26940ff950e)))))))) (q (q (q (q (q (q (q (w 0x16942db893f0ada 0x10f40ff899f000a 0x26d4356815f131e 0x26c43a2872d12ea) (w 0x4d403b899b01e6 0x265a002c141132e 0x1b2205bc4af016e 0x8a44ba874f0bb2)) (q (w 0x2a92079c0051352 0xc4c15084db0176 0xed44ad88c9099e 0x19fc3428993093e) (w 0x2dc4d880f3096a 0xd9c26c87f71522 0x12bc4cb80771336 0x2de451822912ea))) (q (q (w 0x3ce2bb84830545 0x1a0434281358386 0xb9c4c982eb0d92 0x144d48149090e) (w 0x1acc26c87fb07e6 0x266c05b898f1146 0x57449f414180ee 0x13643fd88250282)) (q (w 0x228c00289a90292 0x1dc4cd80b7131e 0x1b243a7829a80ef 0x1ae40e3893f0bb6) (w 0x26a44518077132e 0x111432f4005800a 0x1984210865880ef 0x1600284d6816f)))) (q (q (q (w 0x15520a0c62b0cb1 0x70c68941498a3e 0x57e0ef81f682bb 0x1b0a002c0051145) (w 0x170c5be41c78d2e 0x8a624185768437 0x5400780190fcd 0xcf4178424f93a2)) (q (w 0x96611e863684ab 0x9ee0e18289053d 0x166214cc25f155d 0xcbc55c429b8d76) (w 0x1b3452042d5865a 0x73a173c69909d6 0xc8446342eb8076 0x2ec0628aad05e3))) (q (q (w 0x7ec11b81f68697 0x45a14ec30d053a 0xc8414e8b8900aa 0x1ffc3c682ef156e) (w 0x26341a5851d1a3e 0x1ad44c08b7b181a 0x242c34286b70d8a 0x25f425b897f130a)) (q (w 0x116c4be429d895e 0x26241d984af14ca 0x13ac3668c9c85df 0xd962d48ce88697) (w 0x24421c4c18d1615 0x11f21f8c73f0332 0x1faa1f9c0c1019e 0x6440d444d89d6))))) (q (q (q (q (w 0x127e459800f002a 0x134e2d685b313f5 0x1c0411282e10419 0xac0f844d78e0a) (w 0xbfc57f4037806e 0x18242bc44d98d9a 0x91c21586348acb 0x19f45808a2a8c13)) (q (w 0x69c22d86ab0a3a 0x1754480466f8352 0x13cc17d8b3c8d13 0x1c665dd858a8d8b) (w 0x162a3bac43d1635 0x6a40d286af072a 0x1e160f389008ef7 0x24023c4ca9b091d))) (q (q (w 0xb24497478b857e 0x2c223cac8990e86 0xb2444c47a38386 0xc9c1ca87b88f8b) (w 0x245c1ae891308b6 0x12cc2b084b701ee 0x1adc560891b1246 0xc54364867f0d72)) (q (w 0x1e5444c81a7034a 0x24223cac7c5125e 0x1e5644c87950582 0x1a243e3c2c51131) (w 0x1f1449787950d13 0x1a1407984b88f2b 0x17540e186c90d02 0x3ce3ca83b3090e)))) (q (q (q (w 0x1ae43e9c5d50d91 0x24aa3ebc0f31236 0xc9c30883150836 0xad41608589053a) (w 0x1ffc3fd87bb104a 0x248c22d851d091e 0x1adc48b80f7126e 0x1b2425a891b0d6a)) (q (w 0x1f5c48985df095e 0x247c0d481a7034a 0xc5455b47958f2a 0x245c160829d0faf) (w 0x3dc0798913096a 0x1b2434286b91236 0x248a079c7950b4a 0x1a7c35886c90b92))) (q (q (w 0xa740798898853b 0xa76162890081e7 0x2402079c89901e6 0x1f1449747958f8e) (w 0x2262079c0f30f8b 0x1fae48487d98582 0x3ce3e280f30e8a 0x5bc0cb8b5110ed)) (q (w 0x245c3d189128ffb 0x1c6e38d85888f47 0x15b40e18a3b15e5 0x22642758929101a) (w 0x12bc2548913122e 0x198c07989330b92 0x248c359891b0cd6 0x24ac39b891f0d62)))))) (q (q (q (q (q (w 0x24dc39c89090e6a 0x1ce4484878b0d5a 0x2ed2331c6ad126e 0x198c35889230d3e) (w 0x183c28987268cc7 0x1e2e39a86c88e6f 0xbc416c3ff0719 0xa762ea829c907b)) (q (w 0x1ae439c86890d91 0x1622432c7d91212 0x17c45fa487995c2 0x21ee37786eb05e6) (w 0x2fcc440c0bb16ad 0x60c45f83130c7e 0x21ec43088131646 0x24ac16289010386))) (q (q (w 0x13ac14e86c90e9e 0x226448989170d32 0x242435c84af0952 0x219449b86cd0fb2) (w 0x247a14ec0f31266 0x244a14ec29d095a 0x24dc49189170122 0x1adc25984b701ee)) (q (w 0x69436488990d6a 0x17543c248658ea2 0x219614e891b10ca 0x116c3f187f701cd) (w 0x24dc48b86cd0d32 0x1b2444c86b50966 0x3cc49981a9034e 0x244c1ca87510cc6)))) (q (q (q (w 0x24ac5d58923096e 0x228e14e891b10ca 0x24ac45185db0f09 0x1f8a3c2c7eb10ca) (w 0x6a40d3869908b6 0x1b3428e8b2890cb 0x1adc49b89231147 0xddc67c48c38d6a)) (q (w 0x232623b84730176 0x1b2449b87390fd5 0x292c41f88c30d9a 0x13ac22d88c90fd2) (w 0x198c0d481a70d32 0x24cc344829d1236 0x70c3c2891f01e6 0x2ca421189228353))) (q (q (w 0x77c1fc48c98e26 0x60c26d8bad117e 0x154c1c784591246 0x434247877b0aae) (w 0x21bc58884951026 0x1b3428e88c910d6 0x1ce44898937087a 0x24cc33186c9096a)) (q (w 0x3dc3c2891f01e6 0xb04484829d1236 0x1a240d489171132 0x244c24a877a821b) (w 0x230c584892310d6 0x245c08686810d6e 0x3cc49981c30352 0x1e1448f829d1236))))) (q (q (q (q (w 0x1c4a086c7950d12 0x22fa0d4c6cd0a3a 0x21dc2798273178a 0x70c3fe8cbb10f6) (w 0x19a448088e11226 0xb141938331096a 0x204c15a8917091e 0x1eec51d88651622)) (q (w 0x21c4434886b10de 0x69444c80f71192 0x1b343448663034e 0x246c28e80f31266) (w 0x6963c2891f053a 0x1a240d287570d91 0x1e14079870b0c76 0x21943d18900834b))) (q (q (w 0x248c43485ab0b52 0x69434086b71186 0x198c07989330d9a 0x1e1448f829d1236) (w 0x1faa086c10d0d12 0x43449b86b50682 0x3dc337410d8d12 0x24dc44c86990d9a)) (q (w 0x1b2425a86b5122e 0x24cc3ec89090e9e 0x247c14e891b01e6 0x43449586890f0a) (w 0x3cc09a84b881e7 0x1b243428681053a 0x24ac3a787c71202 0x1fac3448785021a)))) (q (q (q (w 0x436279855881e7 0x156209ac4eb1491 0xc1413d41a5887e 0x3ce07987c4834f) (w 0x30843fc8a2f17a1 0x10941d7429d99e2 0x5e40a443f98b36 0x1de31380768293)) (q (w 0x226407982bb1209 0x1096310878281e7 0x1b221a0c5d50681 0x17540b046638e9e) (w 0x1a262748c3a8cdf 0x1c123bdc72f17c5 0x1cd468747858a06 0x10962e184248e6b))) (q (q (w 0x2f8a3cac03b0719 0x1b2c39247a38636 0x4a437186928f8b 0x15aa094c3c3051e) (w 0xdb43e5428f86da 0x1f1e1b687e08ad7 0x1cd23c3c7330f0d 0x1adc00047358d76)) (q (w 0xce35a80328003 0x30ba3e5c74114b5 0x1acc07347d98d5a 0x7fe35481fe81cf) (w 0x2b1a26cc69b09b1 0x17842fc47e18e66 0x1fae3528adc8bf3 0xa723fec92d1409))))))) (q (q (q (q (q (q (w 0x147466f429d8e7a 0x143612f850c90cb 0x25da03dc6af00f5 0x14ac20b48778306) (w 0x1e263558788882f 0xc7a003c5d5000d 0xf4c22a431f8e7a 0x1a042d0445588ae)) (q (w 0x1ad468a44578b3a 0x6a635581a88b3b 0x33622d0c6970fd5 0x10cc20b47eb8d36) (w 0x254c03589ae882f 0x1c6e354871a90f7 0x33ca44cc01918ed 0x2c9445345af8b5e))) (q (q (w 0x18742b5405f80be 0x85c11a82db0ca6 0x310c3758d1b0e26 0x28ec3f187a910de) (w 0x2a451587f71602 0x1ab4002828701f2 0x2a6079845b0d32 0x85c11a82db0ca5)) (q (w 0x310c3758d1b0e26 0x1fdc5808a3b10de 0x1d6c1cb80fd0922 0x1ab4002877f0f02) (w 0xb6c637478181e6 0x310c3758d1b042e 0x1fdc5808a3b10de 0x85c32948bf81e6)))) (q (q (q (w 0x21a442b8c590dd6 0xb6c19787e3107e 0x194e07986ad0562 0xf44068813b0fb5) (w 0x28ec3f18c430526 0x194c38b886910de 0x122c1c883950f8e 0x1d7c004847d117e)) (q (w 0x1ab400280fd01ee 0x482149c0f30f02 0x185c3d084cb0276 0xcbc3b488290bee) (w 0x346c389821705b6 0x21bc3c88c430dd6 0x2c0458888bf1476 0x2a41498a2b0fee))) (q (q (w 0x116c34c86ad000a 0x3cc1bc837b1452 0x11f43e3883e8153 0xe5c1ca80f90562) (w 0x292c245848f1a36 0x3cc3568005146a 0x1bbc05484768243 0xdec09088570fd2)) (q (w 0x1f1a054c45b0d32 0xcbc10b867d0f4e 0x1bbc1ca82b105b6 0x123c68d8c590dd6) (w 0x28d452588610916 0x2a423987e915a2 0x3cc22d86990d5a 0x48607987588153))))) (q (q (q (q (w 0x2df209dc7311641 0xffc38442938bb6 0x1a042fd81528bef 0x30343a085cd0d92) (w 0x15d41fe879482a7 0x194e2fd87cb0ae6 0xe5423180eb0921 0x3dc5e5467d8d5e)) (q (w 0x1e061ca85868eb3 0x1e463618cb50ab1 0x1e5635783950921 0x4841e884e308e5) (w 0x11ca3e3c0f308fa 0x28ec54884f516be 0x1d6c3bf80d08fb7 0x10fc3c840d181e6))) (q (q (w 0x149428f89e89053 0x23cc28e88fe917f 0x18bc39548bf917e 0x1a9c35989e49187) (w 0x14bc1988af89193 0xb1c01848e181f6 0x110c21f89c291cb 0x3e407e80d091d7)) (q (w 0x14dc251490181ee 0x8cc32349058d7a 0xcec5dc4233845a 0x191c10985f89213) (w 0x2a1c59445f98c82 0x1b4c2938712921b 0x1f363e6839e9223 0x244e2ab83eb0aa9)))) (q (q (q (w 0x1d6a30ec0f30c39 0x3cc097475b81e6 0x11f6079847c825f 0x223afc0f30ebd) (w 0x3cc3d2400981e6 0x1e9e07987a68f4b 0xb7a3b4c0f30ed1 0x3cc55c42df81e6)) (q (w 0xb5607982d4922f 0x22aa079c0f307e5 0x246e45b83f38952 0x27f248fc5d50061) (w 0x243d249238b82 0x196e31c865a9253 0x325a495c43d0c8d 0x207226ec51509ba))) (q (q (w 0x27bc00c800f002a 0x24ce23e83d0925f 0x2b2428484fd093d 0x2f74145881a8a13) (w 0x2edc5e04937853e 0x1334214849e927f 0x18b4266849e9283 0x1ccc35d8cdb132a)) (q (w 0xc546278a810806 0x336c4a0899492eb 0x313c54084030e66 0x10f45954941862a) (w 0x1e442398a1f0872 0x32c0b78a91146a 0x16841af8849108e 0x18d42d3823d0d86)))))) (q (q (q (q (q (w 0x22bc4588005116a 0x116c34b849f0982 0x13ec44a88ad1152 0xc5424f850909f2) (w 0x2272065c40309b6 0x87c10681a7058e 0x18cc1ad889b1166 0x313c36b87330196)) (q (w 0x1af4455869f062a 0x1ad445b8cef1502 0x32b2065c9751282 0x333c40785098cd2) (w 0x34a444a81730aaa 0x225c07d8bf11152 0x127c29d854b115a 0x32c3938513099a))) (q (q (w 0x1af445b88ab0b4e 0x2504457869f0d6a 0x100c26d873312ea 0x22d418a8c4f1502) (w 0x1e1c51740cb99de 0x32e44d88b30196 0x2f82266c3fd0bed 0xb40f9454b8d1e)) (q (w 0x208c453402d83f2 0xaec4af45f7916a 0xb4616880309047 0x30e06480c3119d) (w 0x22ce113822502ad 0x167a4a0c1ad16cd 0x1afc0ef8975875a 0x146c28a87de92ef)))) (q (q (q (w 0x263e1bc8932930b 0x15ca4c9c04b075d 0x16ec2cd43c5878a 0x268e164849e9337) (w 0xe7e3ef87c9073d 0x2a23e4c56b0fbd 0x1e42054c6cd0a3a 0x1b3452149a58886)) (q (w 0xf7c1f189a29353 0xaec4b549a387b2 0x17a42ea85750386 0xf7c1f1849f0bda) (w 0x17a64d18a0907b2 0x127c2f482c5129d 0xf661f183df07b2 0x11ca1efc5f305a9))) (q (q (w 0xb1424f43e39522 0x17b62fa89168bd3 0x12324a7c395076d 0x11f43e6496b81ee) (w 0x268e01c838c8f9b 0x26b62ba82eb0ae5 0x336a4d8c0f9091d 0x79c01849b58d76)) (q (w 0xe4057837093a3 0x2816145829e93df 0x2f1a504c6b515a5 0x138c3754a41872a) (w 0x17544e84a438d9e 0x296e342829e9493 0x290651a8ae11481 0x155252fc0530761))))) (q (q (q (q (w 0x14742a94a7589d6 0x2c545944a87887a 0x12543c04a898d52 0x2ca4544886b0cee) (w 0x2a6e1ca86110d52 0x2742027c04f0761 0x14744b54aa58ba2 0x148430d871292d7)) (q (w 0x2abe2718c6c9553 0x2ade36784c30dd5 0x3ae07580f508f9 0x190207ac6cd1651) (w 0x1c9a55cc6470426 0x116c3ed4ac78e7e 0x2b3633885889593 0x1d7a569c6111652))) (q (q (w 0xbc1c64add81fa 0x2bb602584a295bf 0xbc2577c0cf0ebd 0x1b2c38942f1862a) (w 0x6540ce88f495e7 0x596093816495ff 0xf42583c2d90061 0x149c29586cd1592)) (q (w 0xdec1c889329617 0xc543a583629267 0x22e406588ba9627 0x15b414d4b15913e) (w 0x1f2258dc5bb0c42 0x20fa3e4c391072a 0x138c3ef428f851e 0x173c2bd4b1d89ea)))) (q (q (q (w 0x18cc09d4b258bf6 0x2d1662d89688c67 0x1e8e46287a312d9 0x24ce1bc83971265) (w 0x1aec2b686211335 0x2d6e0e9858c9337 0xa3e3868611051d 0x15ca386c6870ae5)) (q (w 0x181c0e74b678b76 0x2d9e2b68b66839f 0x832517c3d9145d 0xf6452e420d87b2) (w 0x1f861ec87e094bb 0x19525a7c3d9169d 0xf64187465587b2 0x2c661ec8b18861f))) (q (q (w 0x1fe2598c3d91661 0xf645db47f987b2 0x2ace1ec8ab296db 0x30425aac3d916a9) (w 0xf646094b7187b2 0xc361ec830c96ef 0x2dca5bec3d91849 0xf640074b7387b2)) (q (w 0x2e361ec8b92801f 0x26624c8c3d91321 0xf6400a499987b2 0x661ec8018802b) (w 0xc7a5c9c3d9183d 0xf6458f431f87b2 0x9c61ec8270963f 0x302214ec3d90539))))))))) (q (q (q (q (q (q (q (q (w 0xf6403e4b9587b2 0x42e1ec810a80fb 0x135a5ccc3d91909 0xf6414c44d787b2) (w 0x22661ec88988533 0x250249fc3d9127d 0xa1441f43d987b2 0x25060c28558850b)) (q (w 0x225a142c6d10509 0xd625d0c8ad0332 0x3c4174bb18496 0x1ef63b487bc976b) (w 0x20625dbc0191005 0x2ee60078019002a 0x2aa5ddc6290ff1 0x67455840ab8236))) (q (q (w 0xb4c450411b8626 0x103c1db4bc192b2 0x30845b8440f8826 0xd6a5e2c75304ea) (w 0xc445174bbb9776 0x2f461b08363178f 0x9a43fc8a2f06b9 0x25b25e8cbd104be)) (q (w 0x152c37a4bd7857a 0x18fc0e182f30546 0x70c2e88cf88a97 0x18fc0628c5497cb) (w 0x66445e4bf59172 0x152a45ecaff11a6 0x2a4451d847306ee 0x1a5c22d86c31092)))) (q (q (q (w 0x2fd405d88e50d4a 0x2e3a5fac8e50176 0x2fd42d04bf780aa 0x2ffe15e889e97eb) (w 0x545da4bf597ea 0x9a45174bb58032 0x2fd2604c35d06c6 0x6ac1514bf58592)) (q (w 0x14343fc4c0d835e 0xb244504c118386 0xddc2a58bc09827 0x28ec22d8a9108e6) (w 0x2ec35286c31092 0x1a5c163893d1316 0xd622a5c5a117ea 0x2c525faca5d0532))) (q (q (w 0x152c16486e5057a 0x309616488ba983f 0xa843f082890531 0x1f8618a8c87054e) (w 0x30b658981a70531 0x2ec06282f10c7d 0x2f0445082c7127a 0x152e2a58c1f0b42)) (q (w 0x152a5e0c33f0419 0x175c67c454b8586 0x30be2e0858e983f 0x2ede0078015176d) (w 0x7da618c3970921 0x33444f4c3783b6 0x230a61dcb53112a 0x30c2461c6bb067e))))) (q (q (q (q (w 0xb2445c4c3181fa 0x310e1618c129883 0x136c6208c459502 0x2f42625c54b09d6) (w 0x2282628c73f033a 0x316e0ce8c598586 0x2284189873f1811 0x22b462d889b0586)) (q (w 0x2252604c8e50592 0x3102604cc090592 0x31142a58c0909ee 0x152e625854b09b6) (w 0x2f42604c1c3185d 0xb2444f4bd18e7e 0x309415e854b185f 0x311658a88a08a97))) (q (q (w 0x307a625c2210e11 0x36c40d4c1f8386 0x1ea262dc89501aa 0xa0c05547a98d9e) (w 0xa0e30a86468157 0x244c075840d07a1 0x424063855717aa 0x2b4a075c3690a3a)) (q (w 0x12ea5eacceb0566 0x1b04243846f0a9e 0x2f4c05d863e8977 0x152c4728bd38592) (w 0x1340b34c639826 0x264c0f8416982d2 0x77c2d183ab036e 0x49c5fa43ab8c1e)))) (q (q (q (w 0xba415381bb17eb 0x29740b442e98626 0xeac457416997ea 0x2fcc52d89a90e2a) (w 0x83c0dd826905aa 0xba406a881b02d2 0x2f1418988b5144a 0x22b444d8897112a)) (q (w 0x239424388bd0592 0x149c29785130976 0x292c3668ac90a56 0x11e41b38af5108e) (w 0x116c631847709b6 0x152c36188491522 0x5a660986a50d2e 0x30ba0a8cbf502a1))) (q (q (w 0xbcc249416982d2 0x9cc042420f8aea 0x5440a68359080a 0x2e82042cbf514ba) (w 0x30b445c414d8592 0xb240a8c8ad1136 0x12ec2978169029a 0x30bc609854b11ca)) (q (w 0x5a65e9854a829b 0x5a416481471171 0xe7a0a3c8e50176 0xac4499883f0b06) (w 0xd9c021841501f2 0x292c23c848b0e26 0x13d42718a91146a 0x16845f88849108e)))))) (q (q (q (q (q (w 0x116c3668bdb0d86 0x5a62a586a50d2e 0x5445d080fb1785 0x152c0a381690592) (w 0x304c0a684bb11ca 0x1d4c08d4147985e 0x5360e882b48237 0x69c2eb829903f5)) (q (w 0x9a452e41518386 0xac614c8b7082d3 0x2ad2174c3190612 0x321c61643ab89b6) (w 0x10562e881f8880b 0x11f2249c37b131d 0x83a05ec0bd018e 0x2caa107c2a717f2))) (q (q (w 0x186438a44bb86ce 0x163e0e1858e8a97 0x2d3a0a3c2c3028d 0x1c322d0c75304ea) (w 0x22d452285d10bf6 0x111431c470d9172 0xfae1f583b6917b 0x26ca0a3c2bd028d)) (q (w 0x30fc50182f31762 0x260c0cc8c2d178a 0x1474193832913da 0x2384389871511f2) (w 0x28ec51a8a4b1072 0x1b0c4248847109e 0x178c2f389270d4a 0xb1c0a3894d0d2e)))) (q (q (q (w 0x27b2499c14712d2 0x13dc27588d718a2 0x179c49385e10dd6 0x136c1e087e091af) (w 0x260c46b8b451416 0x21245488a3b0586 0x1a9434b845b0d86 0x283c4b482c7129a)) (q (w 0x21221e0c1471266 0x179c35286c30462 0xf042f2869708b6 0xbfc3794147828e) (w 0x167a1e0cc1709ee 0x22da1fcc5c907f2 0x22ea379c8db018a 0x22b23f0c8df018a))) (q (q (w 0x122a46bc8d3018a 0x2c044098a2b01d6 0x1ef2075c6ab08b6 0xb6c10bc235042e) (w 0x289c64f86ef0dd6 0x32523dec6cd09d6 0x24ce22d855f09da 0x18444d487f50b19)) (q (w 0x263e24984788feb 0x1e124d9cc931215 0x2a444c747858e86 0x19c42b48b56931f) (w 0x2bd62e483449407 0x18443fd88250f01 0x184438d4b2b8f2a 0x1c4c21189668e37))))) (q (q (q (q (w 0x6fc5c344239652 0x3a409e87bc968b 0x2c0451d886f0dde 0x2ecc5158ccf0fee) (w 0x1b3422d851d09d6 0x289454e808481d3 0x18942cd40858626 0x8345a582548f7b)) (q (w 0x230c3178c7884ab 0x230e0ee86bb0b96 0x333a0d2c18f0349 0x95254ec51f02fa) (w 0x6541ac826904be 0x2a725e1c3130676 0xb0445b4a9d81f6 0x9d45dd8726978b))) (q (q (w 0x21447e4bbb8e7a 0x2ec379816f02f2 0x24c422d8bb3199e 0x1244d74bd3916e) (w 0x1f8c3da82b497e3 0x12443ca87c903b2 0x26a42b541d99862 0x1fdc58087e310de)) (q (w 0x766366879d03b2 0x22da3cec1471789 0x94457447b581ee 0x1b340ec84410c32) (w 0x79443d815083b3 0xa9c06a8a251262 0x30e2574c1c30626 0xe440444bf580ce)))) (q (q (q (w 0x76458e4c2d882e 0x76622d84f509c6 0x7645ab87591245 0x223c2208061185a) (w 0x297457489c517ea 0x9fc4d7832711fa 0x1b3451480bb01aa 0x2fcc14f8a2506b2)) (q (w 0xc4c5088a19054e 0x7940ce811b18a2 0x24c40d382990386 0xa2c4d3411b828e) (w 0xa9c5f9829f0af2 0x1fb437785f105e6 0x5444e241d988de 0x2e3c447805500c2))) (q (q (w 0x28645e8816f033e 0x2b4443081d90d9a 0x236c37984f71746 0x70c498845b0236) (w 0x271208dc147116e 0x15440681511646 0x2e8c5088b8f1522 0x236c3798bbb0306)) (q (w 0x147c47e8bc30676 0x3a45e98a190a26 0x22dc08d89f309d6 0x2324498800508b6) (w 0x51c3ce8989090e 0x262208dc1470f6a 0x22dc2f789238582 0x140c190829f0d16))))))) (q (q (q (q (q (q (w 0x17ec2e885748a07 0xdc11f820c8bdf 0xa2c38180e10c0e 0xa9c14f835b0d16) (w 0xc540d3874b0532 0x11bc2818bc51312 0x51c50b81c31262 0x140e303820c806f)) (q (w 0x32ec0f88067111d 0x8344e289af03b6 0x236c3038ae9144a 0x136c276880b0e0e) (w 0x22dc5158bd3146a 0x1a2c0d389310532 0x70c18a829f0516 0x286461e88fc934f))) (q (q (w 0x269c289851d0a3e 0x1e744c4831514b6 0x121c464803713e6 0xde0a38a170386) (w 0xda3cecb870419 0xde0a3811b0f6a 0x1e7208dc5cb02bd 0x8dc186827b17e6)) (q (w 0x248a0afc1f703f6 0x1ed645b879d862a 0xa2c0708bed1245 0x1ed4153829f0d16) (w 0x70c34c8a1708de 0x2cac4fe49a7916e 0x17bc2bb8a110b82 0x1ed41538bf30072)))) (q (q (q (w 0x22dc07b81c308b6 0x199c4d38ae9828e 0x51c4e28699142e 0x83429d8632934f) (w 0x13e428086071086 0x9ec52d8a7f154e 0x269c50c87310f3a 0x285c24388c91262)) (q (w 0x51c45b81c30d32 0x83443d8c368c67 0x2e1c145803906de 0xa9c5f9829f0aee) (w 0x70c49881e504f6 0x29fe3ce89a78bae 0x22dc34c8a170c66 0x66c1ac4633828e))) (q (q (w 0x223c19382991657 0xb0465d87171312 0xa2c405886f01c2 0xa9c14f8a351602) (w 0x1ed45748a2b04f6 0x70c498846f0a3a 0x9ee0a388b701ee 0x11bc0708bc31245)) (q (w 0x1e5238bc8b71262 0x13b44fe8b231506 0x15dc46d85c10306 0xa9c22d8039144a) (w 0x28aa3dac1c317e6 0x23f428f81790416 0x284421e87b50e2e 0x2fcc14f85ef0516))))) (q (q (q (q (w 0x9ec50c879d054e 0x51c45b80f70386 0x82c53f89c48417 0x232445b863313e6) (w 0x285c3338665090e 0xde01b81470d32 0x1e0a054c4eb0151 0x1832105c5c90c5e)) (q (w 0x15d213dc57507fe 0x1acc26a4633905a 0x70c56c815e89ab 0x77413081f282bf) (w 0x1e762ed8ba88e2f 0x2bd432a883d0ae9 0x70c2ea856d0b1e 0xffc3ce860c8f6b))) (q (q (w 0x15dc2ba8685044a 0x17545fc82a3054e 0xe4416483d8386 0x26a201cc5770aea) (w 0x1e04194882510da 0x22bc45a86111142 0x20b645c88bb0d66 0x261a464c2c11301)) (q (w 0xaac4c6898b1352 0x2094437858b0582 0xe5407387fb1602 0x116c41688c90d5e) (w 0x25e416088a68b17 0x1e7436487510b16 0x20f401c86810ad2 0x1ed40e185d50cde)))) (q (q (q (w 0xe4151458b88de 0x162a3cec6810d0a 0x1e7436484b90e86 0x121c23785d50386) (w 0x75c33c458b806e 0x1ac08d4679873a 0xa240dd820c8237 0x2c643dac2a1054e)) (q (w 0x1aac34c80e8905b 0x260439c8a0081d3 0x23260bc8cce907b 0x1d14267867f0d91) (w 0x11dc05d820e899f 0x346c4348a911476 0x116c19486cd0a3a 0x1952107c4eb0d32))) (q (q (w 0x307c5fc8a7f878e 0x2a0e2ef86c90386 0x177c2b68a7f0b1d 0x18540ea858895b3) (w 0x17b62f985ec8c2b 0x2fcc62d806b0ca9 0x22e40e182f305f6 0x1bbc36785ec95d3)) (q (w 0x18545748a1f0dea 0xa144308ad9115e 0x1fa45688a3515c2 0x2a0c05d8a0308ee) (w 0x1ad42ce86c9116a 0x22b4275820f1176 0x116c45c86b30d32 0x12dc0e185df000a)))))) (q (q (q (q (q (w 0xa8c3428a82841f 0x1c44484a838386 0x83e160820e95d3 0x1b3443080d503b1) (w 0x1bc45d8ad11036 0x5441a6847700d6 0x22b4450869909d6 0x70c2ef889b1172)) (q (w 0x76654180bb096e 0x234c27b817f171d 0x1c440e888b01aa 0x54402a806b00de) (w 0x24844bf869901ee 0x2ea605d845b13ea 0x28941f3806b1005 0x262c62a88dd02a2))) (q (q (w 0x289627584ed126a 0x333c0a8818b15d1 0x3a428e89351316 0x2ba607b86b308b6) (w 0x1c45c7818b1125 0x263434c815100aa 0x15da5ddca1b1272 0x1bd41798bf314fe)) (q (w 0xa1443086150bda 0x2b4428d851515c2 0x260423b8bb30fd2 0x262c56c86991406) (w 0x16741a686c9130e 0x3dc5748bbb0d6a 0x7645d48a250d66 0x12dc54180bb041e)))) (q (q (q (w 0x162c2ef800508b6 0x24ca0ecc1c3006e 0x22b428e855f1546 0xc5405d8c5b1142) (w 0x22ec40d893710aa 0x25fa107c1c308b6 0xa7c18a855f8582 0x18560e1881d0516)) (q (w 0xbc446383e71001 0x24ce26d84ed099e 0x20ea501c3151409 0x62c178887507ce) (w 0x280c40242f18306 0xbc4667851d131a 0xb0449986b301ee 0x1c425b820f0c2a))) (q (q (w 0x57c504806b00de 0x162c2ef81c303b2 0xd8a01bc03708b6 0x7660cc8b710442) (w 0x259c42d8a370f29 0xdc44f458b92be 0x10243ac2c10c2b 0x2d3c4b6887d0496)) (q (w 0x221446285a100fa 0x259c3ca87f71522 0x21d44ac875115ea 0x19bc4b98a2911ce) (w 0x257c4b8890708b6 0x185407b814712de 0x121c23784b9006e 0x51c25b896e8083))))) (q (q (q (q (w 0x232243ac0370082 0xd345bd48c98a3e 0x21d44b280e912e6 0x1042ef889f01ee) (w 0xdc0a3896f12e2 0x162c08984788083 0x39c3fb8a9101ee 0x3a622d885b113e)) (q (w 0x18443c086710101 0xddc2b98a550122 0x220a040c0f70d66 0x199c3c0860f15c6) (w 0x2041db80e9085e 0x19bc36489730d02 0x1f54412886f0baa 0x227c07387fb1602))) (q (q (w 0x257c57a896710b6 0x1acc22d84b70e86 0xdc4b780410dca 0xc6c4ac4081828e) (w 0x13b438282c1118a 0x60c66740e989b6 0x18ec3e587a309b6 0x2f44ce41138e8a)) (q (w 0x75c07485531766 0x108c56989110cca 0x19fc089896d1106 0x2094405886f12ce) (w 0x28d45808af50d92 0x2dec51587450ff6 0x175450489730a3a 0x2044b2861501ee)))) (q (q (q (w 0x25bc002845b0082 0xde01b86b3028e 0xef2020c38d1661 0x21bc5a440818faa) (w 0x122c3fd8b01104a 0x3a61cd852b0c36 0x44e078852f0989 0x17540e1879d0d91)) (q (w 0x18b435d813a8b17 0x17f41c0857a8277 0x1e8e2b685ee8c2b 0x21d631f8bf30071) (w 0x244645f80bb1765 0x29721e2c3c50cc1 0x24ce381835d0c0e 0x22d2174c19905d2))) (q (q (w 0xadc01b4a038576 0x7141c28cfa940b 0x28de11b81e2944b 0x1c521f1c3e310d1) (w 0x2b24437859305aa 0x2c04295852710ae 0x2a6c1ca807b0fee 0x1a7422d86110f2a)) (q (w 0xacc38a45938d9a 0x1fa45708a4b0b1a 0x149c07c849308f2 0x2a6c1ca85930a56) (w 0x1b3434e845b0c22 0x2a0e15d88b694ab 0x2dea551c147006e 0x2b664508ac98522)))))))) (q (q (q (q (q (q (w 0x2b8e27a84e3122d 0x2a8c3a88b7b1141 0x2ba650280370522 0x2ba45d4c2bb1159) (w 0x219401b4ae9806e 0x10f42ca8a1c9777 0x2b2450288a08b2b 0x18f43f64bc3806e)) (q (w 0x13ac22d86cd0352 0x1ce443288ba97a3 0xdc5748aa31786 0x20345e8855295d3) (w 0x11dc3f48a911496 0x19025e8c4eb08b6 0x19c45474bd39a32 0x287654d8395143a))) (q (q (w 0x2f42547cae91171 0x110c2ac4ae98a3a 0xaec5474bd18316 0x29340594a8f806e) (w 0x13dc44a40b39442 0x6ac0d681f2949b 0xfe635b83f897db 0x1fec02a842f0101)) (q (w 0x91452781f90cbe 0x24fc1b08897047e 0x9d45f6819d0b42 0x2fd60d982968103) (w 0x1fcc2f887710aea 0x225460b82ff0782 0xa041ca80811876 0x1a74148845b115e)))) (q (q (q (w 0x176c364868115ea 0x2060a38a6f115a 0x167404086cd1175 0x121c1d984b88103) (w 0x22ea1e0c54f08de 0x2044328c178b3a 0x2a8c5e18a8f006e 0x2c2c41a86468103)) (q (w 0x2954079824b0bee 0x225407e8b4f00fa 0x225c54d8ae70b26 0x22bc45a8a290c22) (w 0x1a741d98af51136 0x2a8c5e18081000a 0x1b343558037151e 0x1b2435a88ba80fb))) (q (q (w 0x29bc03e80818baa 0x2eec5518a8f028e 0x1f65518a8f0102 0x1f2040c2bb006d) (w 0xaec45c80370576 0x110c323407d806e 0x2a8c3a2876481e7 0x187a03ec03700fa)) (q (w 0xaec03e45938bd6 0x184450e407d806e 0x2d942ab48358d56 0x301c3ec48658c82) (w 0x287628e86b301f6 0x65452aca5d06b9 0x22d43088a1d112e 0x2a3e44d831b17c6))))) (q (q (q (q (w 0x2f8c2f782f317e9 0x22d2573c6810cfe 0x2b845258ae717aa 0x2ecc3f987e90ee2) (w 0x225461d84ed0256 0xa4422d8b45151e 0x19fc14086b30d3a 0x1b2445d851d0d02)) (q (w 0x228445385df1412 0x2bd401b83c1115e 0x2ac4c743c180fa 0x3a43ff87f709ca) (w 0xcc45278bcb0cf2 0x19fc174889701f6 0x116c44a8c3b0fa6 0x1401b869d0522))) (q (q (w 0x22bc1ca889b0d66 0xa62055c07d15ea 0x6743c283630db6 0x19bc45d40e98636) (w 0x228445680e90156 0x1f41e08a6d1136 0x2ae0b4835c80fb 0xd8a074c195169e)) (q (w 0x1f2055c1990156 0x2a3a03ec0370576 0x2a54364867f19aa 0x26420b4c31b0d82) (w 0xae401842e98472 0x27aa272c07d0783 0x171c1a2466f977e 0x19e645388af0b8f)))) (q (q (q (w 0x28ba3c2c1e71159 0x18c5b547878f0e 0x1fec4128b5a931f 0x10a44ca4a4f8916) (w 0x32e2214c6d70e46 0x227c4538315155a 0x1b0454a86c8932b 0x96c0b78ce294db)) (q (w 0x225c58f893310e6 0x29bc45a8611143a 0x1c0c5f184db0be2 0x19e4536867f1582) (w 0x2c5444e889f062a 0x1b04372845b1136 0x297233cc4e500fa 0x2e84589835d172e))) (q (q (w 0x153c18a889b112e 0x24cc2978a4e9267 0x22d44578611072a 0x1b2425c8d250b7a) (w 0x1aac44e83b3090e 0x2ef407d8932949f 0x2f8c0e988b50972 0x293c33f86b7115e)) (q (w 0x2c5444e889f062a 0x19e41d986e5090e 0x139403e845b08de 0x1d1445044e59142) (w 0x2bcc38244e589ca 0x131458084db10de 0xc233cc6ab1456 0x174c25c4933859e)))))) (q (q (q (q (q (w 0x124e1b38492949f 0x1f401882c509c9 0x1d1452786c880fb 0x260c243846f0a9e) (w 0x1f4c4e844e580fa 0x260c3a284e513da 0xacc38e44e580fa 0x2084434848f0b12)) (q (w 0x1a7411842b38fee 0xb140e1894c8463 0x25a418a8a5b1162 0x116c28e82b30462) (w 0x1a7c2f285e30bce 0x1adc4fc86b5141e 0x1e0425b89c08567 0x179c22d82311042))) (q (q (w 0x29523c0c5e50bc6 0xcc45d348218332 0x3dc41088f90a5e 0x296c38182231162) (w 0x27b43c08969062a 0x1adc50789f90566 0x139433f869f0d6a 0x179c2f189830e8a)) (q (w 0x2dfa03ec07d124e 0x2284159c07d0b4a 0xa441598b7a89cb 0xf1c0af45e789ca) (w 0x1f42d28b750b1e 0x121c23784b91302 0x179c4ac84e50a9e 0x1bec5f944e58566)))) (q (q (q (w 0x57c1e385770af6 0x24f44bc86c90386 0x261c27285ab0b52 0x16942f3895902a6) (w 0x1b22159c2b300fa 0x1f42d282b314ae 0xd6c3018a5c8567 0x1adc45744e58e06)) (q (w 0xc6418a82ea8b1f 0x17ec5f185730aea 0x1d14340867f116a 0x7962d281e50b56) (w 0x1d142fd82750789 0xd841398872878b 0x26522f3c16f030a 0x2a4464b812b0176))) (q (q (w 0x155464e880d0cca 0x135444b8a5d0bce 0x13b41e288b50c22 0xecc5a28169112a) (w 0x226c45d84b90a3a 0x1a0422d848708de 0x1d142a786b50d3e 0x16942c781e5113a)) (q (w 0x22d2095c2b300fa 0x29bc1d985a90ca6 0x1b04237812b115e 0x1adc340807d0b4a) (w 0xb144a5412b8566 0x259c18a829f0386 0x5a635b86850576 0x4aa0f2c3c50ca5))))) (q (q (q (w 0x3a45a943c58576 0x30ec13e40e98cf2 0x1994074831b118a 0x239c548886f1652) (w 0x28ac50e87f71602 0x257c25b89650a3a 0x241c4b988830b52 0x1ad434f845b12da)) (q (w 0x1f5c07b87450d6e 0x1694237803103ca 0xf14342868100fa 0xacc0958169058a) (w 0x194c2d4898681d3 0x2282095c5a512f2 0x54c4ac416981d2 0x796162816882a7))) (q (q (w 0x1ac05d82f1022d 0x57c151805500e2 0x1e3415d89590386 0x25fc28e8a2b0ffe) (w 0x24f409584b7144a 0x26040b480f703ca 0x1ad435b80e9131a 0xacc34086850d3e)) (w 0x1f603e85a508de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9187550532977523703905),(2,67),(3,636377653938272567027515695273),(4,1823994134176776196),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,567635518703615654761033194116099912826885),(22,1044931881915957381),(24,1376296),(25,9408965514402811355326),(27,6235476935654773530676),(28,8560307180278673342613),(32,623994323909315716578583052420),(39,1035941177416278159),(47,109960826789897),(52,99136086640974748669124625),(59,77380661380308926490812592),(61,124825649627337670324174870),(62,1139547600761561152),(64,6235476935654773530649),(65,5132058759699407531524040141357188),(66,477899565293223516106281689236),(68,15200585535083281694728),(72,314470925933311842184455307286),(74,131401304367238),(76,292183169190877666690411528214),(80,279803768798001336046537932822),(81,62870636662092569238446220),(83,37783285731457754636484630),(84,4686035998007800537161),(85,77379554359467529997664415),(88,12544308439912179998740),(89,314474553190431071833931915324),(90,12987016787982039588881),(91,9445818463007429746864),(92,968373436358566035),(94,15089819494548301324294),(97,954848886466486293),(101,1148557006153883672),(104,163423802254450952530827460612),(115,1540278906820018201),(117,8701468188776658409987367395074069),(121,111225344864159682556985361),(122,14093884498193834369118),(127,38387453493361538668937248),(131,1044959372659425413),(133,77380661294719090073788573),(134,12987070831176628568093),(137,314471832221848183531907522580),(141,1040442026183917703),(144,22972247214609227875139588),(148,5152356035464600899817050412916891),(150,9445881516150320775343),(151,262468981064678267941168398340),(152,12986944727638283100185),(153,74357129229057803783684231),(154,102763306875732796166021140),(157,9408979015306290381007),(160,77380144848956864486310063),(163,66527433515093),(164,12986944727638752878617),(166,11437733491713040072726),(168,7416460411876467294344),(169,9335174030108284944436),(173,38388006895649661806395414),(174,1062977070911889577),(175,1139538261221646472),(176,140204444549345),(177,1126035162276708530),(178,57430876234641815261855886),(209,1315079681447624741),(210,12986944727637813633041),(211,106115422920873),(212,14093884498193632993367),(219,1040442026653720711),(220,1315075283132653572),(222,38388006895679902000398401),(227,1693419988264484949),(229,633902378359595187678180262094),(231,9335119953376042066052),(236,77379554359460932659462303),(240,29319661241973535297241117),(241,126455515504774),(243,1843241),(245,116558702747783),(246,66497856775239681491239059),(247,14020097521899197530204),(255,7379269648765816537155),(261,9408961000907847622825),(262,102266259734690),(263,345768926170748113437635556821858362499096),(267,2251617368972795316747496375877660),(268,128452353101016640017170444),(269,1139547611433148647),(276,1044959372659425429),(279,14093884496544902029359),(280,126035018231857714398117941),(281,13577312602188096593959),(295,981901280825409620),(298,631406246227570903356657623197),(300,1144046262788145329),(301,1080943078694789144),(309,116559507521561),(312,1085473625552068770),(316,314473646569853338256736239648),(317,76171182117836390177013924),(321,111225344837137533896097839),(322,124826203092717423957786683),(327,68629589690348594783829128449303920690),(329,1139547611433148585),(332,869296994543542434),(333,9408911461862038323398),(334,9408924951217087725728),(344,633893309312749000191349375135),(360,16644473000),(362,314468809833471633322033012780),(367,63140865388218693927560816063139905564),(369,66498041337256560517398676),(370,29319919505397767626555414),(371,38388006945224996063715360),(372,77380587498734498214191266),(373,887308094182588581),(374,15385021453371428806681),(375,905329086271479872),(390,1139514621721690274),(391,1139514621251829917),(399,77078356160951919358419106),(401,106115020243117),(416,1148554810687496361),(418,140754200363239),(420,74357498236005667501834374),(421,314474553264276597673174933536),(422,140204444549313),(434,108203214796074095909396553),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(446,887312492832915590),(447,1459212463857246212),(452,86867928686625),(454,954875284611965060),(463,2150187984958800258232302042628102),(464,9408884439714182586569),(465,116561118134297),(469,1153060609002537053),(471,963883583378350214),(472,1035941177416278150),(474,12544222866020157857817),(477,1139543212446990500),(480,1376309),(481,1108009767241474203),(486,72846340826363998915141768),(487,633902378359608698477062373582),(488,15053020595190753755202),(490,923326993851793540),(492,1040433780048076967),(493,932334193106534532),(495,21104030014093391959346481738845511724),(496,986377388634980484),(497,14130728428601531318340),(498,119860593524899),(499,103366241001619),(501,99135754550044025355288644),(504,9408852905718483009695),(505,136903492550680),(508,616563963369094323334083297414),(514,76472859994756558921998496),(516,77380144857964063808102545),(519,12101532538946816909380),(522,1085464278562291848),(523,15237582624165011775561),(525,9445818439365111021737),(526,124825649582289029129879566),(529,63475687564417844236139054304015925300),(530,1148554810352263394),(532,9445881522749001294014),(550,126035128903314407644758076),(554,1080987069898621072),(555,1071984270166769830),(570,1531274456545656852),(573,287231408959917638049996210196),(574,1842008532686258180),(582,1540282755446259734),(585,262470492295739760873408970758),(586,3449191),(591,119860593524760),(605,32039854985043498058162180),(610,314471832295657678928018063380),(611,77380144848956864553558185),(613,126941712488478997090025498),(614,1153060606586691772),(615,9335174025162362724533),(616,2576175541550174941234547688718396),(617,1080990362527146057),(619,77380587633858430155210914),(620,14020097521897922011165),(622,287231408923033159851550441492),(626,5192923331761461956805540697096351),(641,1139541010336301218),(644,1896081971496157267),(646,77379812613877415105822880),(648,1135030266232471708),(672,9150589481488032718968),(677,115457101795695841719599151),(678,38386973855493775927328800),(686,1153060609002537147),(687,123158187999257),(690,1017926228882333860),(691,77380144857966262831538351),(693,26643054691),(696,76472675617387814373859476),(709,9445854478608161480873),(712,1076488417469587590),(713,76775977105068577468563553),(714,279805582297442758076450619465),(718,17114800369),(720,72846082535902224762265757),(727,1035937876733272169),(739,140754200355017),(756,119860593524777),(757,1144046262788087982),(758,2535581007852476998544656895000622),(759,1139543212043870372),(763,1080973871396036632),(764,61147003104704681136571173945312116802),(772,131957436235919),(773,109413085282471),(774,1135039063399170220),(778,1085495067304075428),(782,314470321470415540720478142508),(783,136905171460193),(793,70126036420842894237401220),(794,1080995317645164718),(795,1144046262788145326),(796,1144045712428351662),(799,103366241099924),(807,9445881521099398504670),(809,76473745654669071370322120),(810,77682782190773638266167432),(813,5152328797761643523430703074508974),(814,1135039063399170237),(817,1121531563320606913),(823,1153058408837726304),(830,12618036865012607426579),(833,1126036811544150194),(836,12987016787981436035104),(866,309521886338924840860489351197),(874,14093884494345342009403),(880,9076816018191502762162),(881,1144052860663316666),(889,1116978477548609557),(891,29319845709414273399390228),(902,77379369905527143403487256),(907,8560329677933764706449),(908,2393581855892524277896355246293014),(909,314470925970277395074147401766),(911,127558517137613),(915,1153061708313116862),(916,9445872513898734166173),(922,140204444623079),(923,1153061705090981983),(940,287233222348656069942127566868),(941,1751936540138848260),(942,12885237784),(943,1787965337157812228),(944,11400650838089163833364),(945,129660319644891343849947155),(946,12885336088),(947,1157562009605546008),(948,1751958533056086060),(949,9445881522749001547966),(950,12950091770787864870978),(951,15200680126069894455316),(952,3547445),(953,2555846082063747991168796903096350),(954,279805884528888644087987830792),(955,3350797),(956,3547409),(957,1148557009979580604),(958,14499618272979467206722),(961,9408961004756541432034),(962,6442786840),(963,1148557006153965730),(964,115465033918161135642271766),(965,1148554810687889640),(966,3547417),(968,299617157098853710880593018912),(969,3547421),(970,12618036865013211799574),(971,3350817),(972,3252517),(974,9113736524087724253348),(975,14794766178158820032578),(976,14942340130748496445506),(977,1139543212379414692),(978,1819512527466643500),(979,1842030525603495980),(980,126035128804232467466305562),(982,67102504287595721995239566),(983,139649252048921),(984,257520848017045989605989679112),(985,105565196288025),(986,6936791018916199809172),(987,12885426217),(988,26297162157932335048474646),(989,3547447),(990,74357830281905344559308966),(992,80273342496875),(993,1724931989905834064),(994,9445881518899099844731),(995,31058303747765227422242107913627348262702691696644),(996,262473212563341868572330221634),(997,139104932995292),(998,252563344724350999821138575364),(1001,140754200477865),(1002,3481929),(1004,1720444884026662943),(1005,126035128930346450769559629),(1006,756685010740740136),(1007,14610298737421724516418),(1008,1144000075715485717),(1009,126035018231867610875183154),(1010,900800198816596040),(1011,954843394345042004),(1013,314474553264218049226603929629),(1014,37783433354950489835978772),(1016,1153027620096827559),(1018,2576175540341064600133235500367910),(1020,869298644079460514),(1022,77380107761785892322017296),(1024,864771401797632064),(1025,1134987379439861884),(1026,1143994578694602878),(1028,1080944183911415920),(1033,3514721),(1034,963850593599782998),(1036,1035908187637710950),(1037,80273342496792),(1038,1008886589873487968),(1039,2576175540341064627155384631164976),(1041,109963242962969),(1042,3481959),(1044,2454463750953809599533817541165073),(1045,12544276913065118244884),(1046,6678505073937625620628),(1047,810728206269186100),(1048,15053047628335000698926),(1050,314470925970277392874654548041),(1051,9445602264932722991264),(1052,3481969),(1053,657604719426961424),(1054,9482747976646218530880),(1055,124826092412252981700476978),(1056,36574286151890077655572502),(1057,1117012568181407864),(1058,76171218831155811610493076),(1061,4686036011203080978492),(1062,1335337),(1065,9445872513899875238061),(1066,99517144924307),(1068,12618144956902162473030),(1069,8486403092793753395252),(1074,279807698323500492044639010848),(1075,77380661380311127124476073),(1082,70125519857959036698042532),(1083,35062427820024499074736153),(1084,124825944802264998271008806),(1085,74960817064825511073480744),(1088,574472488588427835350440443989),(1089,8855473082259450224692),(1090,12544348967910376710169),(1100,981897982156251301),(1105,115457101809203891151839319),(1106,633902378027486212865582768290),(1113,8744747577974843482260),(1118,76775681952659249403863214),(1119,1144031963700273247),(1121,77077544396104293640642719),(1124,292183169117068167445875990550),(1125,9408970012502665863330),(1131,1008892084881104917),(1136,14094852773213566066719),(1138,1376377),(1141,1080973868241920017),(1142,711649014467035166),(1152,26296571781038489540403204),(1154,9408852905719624155286),(1156,77380661420849020926435487),(1158,314473646385412920766806753312),(1160,345762444845550384554651508451533143056406),(1161,1585320401457225760),(1163,262470492037476332793191841836),(1165,117106042126360),(1167,16712015912),(1169,136352327729177),(1172,262463237744553761983627837444),(1173,111225344864159682557190192),(1175,1008926177124515936),(1177,11274723353),(1179,6936791013416493957144),(1183,77379554359460933263442077),(1184,12986944727638283100177),(1191,99135754595085519656919108),(1198,99136086640987943144554504),(1205,12618144956902162350105),(1210,74357498236005668642668679),(1211,8560329705974398263431),(1218,119687567288493311217205314),(1223,99136086609449551411879953),(1224,77380587498732848208527522),(1225,963883583378350217),(1228,869296994543485073),(1229,140203907670182),(1230,123314603042287727034376258),(1232,1139540462862303411),(1233,954875284611965077),(1234,2454463750954141672455091758825489),(1235,76473708581012746580336760),(1236,115457101809206640602046526),(1237,9445881521099733065823),(1238,8707908162161353261224),(1239,1116972980930379896),(1240,12618104422856248672275),(1241,99516741582876),(1242,9408979019154983493822),(1243,314474553264218049228617269280),(1256,1843368),(1262,1035945576267300947),(1264,981902380337037398),(1271,7342691439533838475398),(1281,16107044917),(1282,6235476935654773530689),(1284,140204713124072),(1286,1044959372122824868),(1295,12618036870511105556559),(1296,14020097521899197399100),(1297,127558517104804),(1299,14093884498194169839678),(1300,572025877991956511),(1301,12618104422856248696854),(1302,940937193163764747767149928516),(1303,1148524020670759074),(1304,1720444882952806462),(1305,869294245831483540),(1306,3383639),(1307,126455716831366),(1308,1720444885033295903),(1309,3416445),(1310,3121505),(1311,309521886338974382107604516944),(1312,1022574139598789428403421913126),(1313,14020088509751603454037),(1314,1153060609606951132),(1315,1153061709319864540),(1316,16712016097),(1317,3383679),(1318,702630267588354072),(1320,2535603292889062664220725840937040),(1321,1148557009912430812),(1324,1157562001754161216),(1325,135802303979684),(1326,869299742987010207),(1327,1035941177416278183),(1328,1121495268899487796),(1329,810713909262090292),(1330,864757104790536256),(1331,136902687227928),(1332,136894835392536),(1333,65976335400984),(1335,65977140707352),(1336,1724945185656176744),(1337,1148557007965921468),(1338,12987070831177568526368),(1339,9150310206077084893214),(1340,1157565308677881920),(1341,1157562001888608320),(1342,17047224446),(1343,636377351706817655673439297705),(1344,1148557007965921461),(1345,16643981365),(1346,3137889),(1347,106390158108042179981795401),(1348,314473646385412919117069566022),(1349,111225640025578959729721392),(1350,1157494381789249600),(1352,3416405),(1353,2892117),(1355,292183169190877664491053039648),(1356,3449173),(1357,314473646385417427664969064521),(1358,35666890761360860284198943),(1359,4686035998008136040479),(1360,15790975944126792171580),(1361,9150346227178059522133),(1362,16175145185),(1363,1153061709319864508),(1364,115457101795695841048797263),(1365,14020088509750529646652),(1366,135802303979668),(1367,12544348983853698424900),(1368,9445818439364976648352),(1369,77380144655277888233537695),(1370,1153060609002799292),(1371,14020088509751603486811),(1372,13577312605488242360365),(1373,309520072655047512638869700640),(1374,117110606307475),(1375,309521886338902317915691253780),(1376,9445872513898734166197),(1377,841870561897722977547578941522),(1378,9408852893621573304462),(1379,9408911458013143376062),(1380,12885336089),(1381,12544308441011691626564),(1382,108203399286036679835312166),(1383,15033172033),(1384,3514709),(1385,7748766872050815147554488925798438),(1386,1134960438653132824),(1387,8892375584755768656008),(1388,12885426229),(1389,3449209),(1390,14647106643978392584196),(1391,954875284611965065),(1392,3383655),(1393,2535563671855448907461402672087084),(1394,9445872508952140120240),(1396,314474553190503132176749076500),(1397,8560329678483520290951),(1398,74357129229057799958372487),(1399,119989023840511190087385094),(1400,72846562326919316090921136),(1402,140754200354985),(1403,38386604875566957466009631),(1404,945889557857612051978509598742),(1405,8892235973167320187016),(1406,3088727),(1407,869283249305419806),(1408,3514711),(1409,72544109484064626829803720),(1410,9445818464106941358256),(1411,11275280409),(1412,1044959372659728548),(1414,12101951378660031799366),(1415,15385147574505182036028),(1416,3449175),(1418,869264005636980760),(1419,3449161),(1420,851279847053607069),(1421,140203907670214),(1422,119688268305299409180672066),(1423,9445602259984048185489),(1424,9445881522749001547998),(1425,12987016787981905764384),(1426,1139543210366369956),(1427,8560081976655388745861),(1428,14093884496544566927454),(1429,7121298999746992775313),(1430,13023964333070359429180),(1431,262470492258846274375257702404),(1432,9298240004618700030148),(1433,76171182140357687318487176),(1434,309521886338924839761984585760),(1435,1040454673453670599),(1436,11990861078954968186946),(1437,12618144956902162448454),(1438,309521886338924840862301519904),(1439,2793801),(1440,1544788004811014176),(1441,99517748903997),(1442,1139538264241578153),(1443,116561118134325),(1444,7748766872050519959116362566647870),(1445,1148555905367113890),(1446,3514697),(1447,9445602257235269116061),(1448,12987016787982039646225),(1450,9445602263832338882705),(1451,574472488588319747308102787092),(1452,940937193163764738970586939412),(1454,9076816018191838306482),(1455,114852565098911131373248581),(1456,103367843513964111937658905),(1457,108203214782563847118676038),(1459,132506990731460),(1460,279807093712985204193264795680),(1461,99136086609449551411879944),(1462,869298643609600157),(1463,7379400237759766667285),(1464,77379554359460933129224351),(1465,77378373754332164943773841),(1466,12886278169),(1467,1139516821281816738),(1468,38388006841633956014825497),(1469,12886376473),(1470,633902378211913112409670434975),(1471,1139547611433074881),(1472,2109568691251538281200733216997384),(1473,900799097895395409),(1474,1139548159443697837),(1475,1139538264241578148),(1476,864776896871931929),(1477,138549740404761),(1478,77380661164111952100982929),(1479,2352987320683521356116354364768264),(1480,117659019165721),(1481,77078097884006443927306402),(1482,9408924972108614082722),(1483,1153060604975915181),(1484,77378373745327714468077713),(1485,99136086640974748803276808),(1486,38388006841633956014825492),(1487,5213094309532466471032427897823368),(1488,869283245211238424),(1489,12544348966810663755796),(1490,136904701649089),(1492,15033172021),(1493,136905372786913),(1494,136904701427878),(1495,12581147876616525348872),(1496,869299194304921649),(1497,292188911588520833979833827348),(1498,981897982156111924),(1499,1135026966690889852),(1500,1035947774888738918),(1502,314470925933311840535187865622),(1503,17181909223),(1504,9408699767386824523935),(1506,16643981377),(1507,9408708777335999340706),(1508,108205022599515166275854434),(1509,287233222348656069942127542292),(1510,12987079838376621506589),(1511,9445818464106471563440),(1512,12987016787981905371153),(1513,911199133069215622283706105925),(1515,131953475919984),(1516,9076843046387410083975),(1517,4686036011203080994878),(1518,103366240837765),(1519,138552693170293),(1520,124257968619629),(1521,1153060609606951100),(1522,1085475274483900564),(1523,8855473099851636269140),(1524,8855401035659521876039),(1525,103366241058837),(1526,127555161366691),(1527,77380587377131808972079252),(1528,9150337241971252297848),(1529,124807187701924),(1531,2778977345597823223246314973347860),(1532,124806717800596),(1533,77380661420849018577494191),(1534,9408911461862038323366),(1535,12080586776),(1536,886400735498763035596462563366),(1537,9298023808193663434908),(1538,9445881521099733713007),(1540,127006747828393),(1541,38388006850642804537008153),(1542,12148039828),(1543,16643981353),(1544,633895424932946841539089547424),(1545,12885893184),(1546,140754200477937),(1547,136905371926552),(1548,1108016365787996358),(1549,14093884498194169970750),(1550,12080021545),(1552,9445818439364506919072),(1553,138004548583588),(1554,17046683769),(1555,77078171589914098054824056),(1556,1148557007630377119),(1557,887303695062114436),(1559,12080586804),(1561,981897982156210240),(1562,9408979023552426025150),(1565,98966516178965),(1568,16912449657),(1569,1572985),(1570,567521727064997912),(1571,14020088509750529450013),(1572,9408965508355497582782),(1573,9445872506202152607909),(1574,9150553421901131186296),(1575,1148557009039663292),(1577,9408979023553701462238),(1578,869298644079050780),(1579,77380661380308928101482672),(1580,12885893144),(1582,990910129817288852),(1583,945892580172179116144766607392),(1584,108312969494662),(1586,76170185763930494244798588),(1587,65893578449967793822720146),(1588,14020376746176210174044),(1589,9076798001594171441302),(1593,314474553190431072933779046432),(1594,314474553190431071832119705631),(1598,122408425186410819356295234),(1599,119688342092277903713206338),(1600,1720444884832075838),(1603,12617949347),(1604,138000857333908),(1607,959366236432547868),(1608,869294244891959444),(1611,287231409033736142291944603668),(1612,15237582629114894729278),(1614,314473646569911886701293961248),(1615,14093884498194169970782),(1624,12987016787982040137801),(1628,140754200477897),(1629,12986944728737324933137),(1631,2576175539736601708340871393149008),(1634,13872496543863466156105),(1638,124255820685381),(1639,292183169190877664491052728342),(1641,299617157098894243277373513760),(1646,13872496543863466238025),(1648,15089778950056423038980),(1653,14093884491596093440062),(1654,279807698175895011507852148768),(1659,304568916554973918433837842454),(1661,135805256892580),(1662,945899833727092300320657358910),(1663,1085495068713197741),(1664,12618104422856248696863),(1667,1855536379099578448),(1672,140754200436967),(1673,129757943226532),(1675,136905037242564),(1677,14093884498192559169598),(1679,12618036868861838139414),(1682,139104933036273),(1684,1148557007496159389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1332049c0930419 0xec175838d0632 0x17ec2dd85730aea 0x1f445b403b8ada) (w 0x15da095c14701d3 0x15da0b4c573039e 0xe320e7c385039a 0x9f60e681e5899a)) (q (w 0x1982159c2bd01d1 0x9c41c08899088a 0xbae2ba85730db2 0xbc65bb862515c9) (w 0xeea1e2c55d04e1 0x11162d281ab0362 0x2f8c2ae868705d5 0x9c417842eb8bf6))) (q (q (w 0x2ddc31789b489ab 0x9f44af455d8f0e 0x17ec17585750ae6 0x169423784450ada) (w 0x22d2222c2b30256 0x24ea2c7c89d0b6a 0x163a2f3c96d0b6a 0x1116074812b088a)) (q (w 0xc5448384d50bcd 0x4ac2d284450612 0x1e8a222c2b301d2 0xf640f944d58386) (w 0x69c0e18b450532 0x169444f858f8ada 0x4ac222889b0566 0xc5413e42b3915e)))) (q (q (q (w 0x17ec01d85750ae6 0x16942d789510ada 0x7140f285728077 0x11bc2b685ef0bf6) (w 0x25b4496858e83cb 0x22bc2d282bd03ca 0xecc2dc85b30076 0x2fb417841e588de)) (q (w 0x9f618a8bd704ea 0xc5413e82bd12cd 0x16e42d9803b03ca 0x169423782b30766) (w 0x25420f2c0e90256 0xc42da8749058e 0x7960f280e90256 0x163c13ecbff01d1))) (q (q (w 0x4ac2d281e51136 0x292c569412b915e 0xbac45a41e595c2 0x1694159c89b114e) (w 0x1d2445a42f1828e 0x3a40a385a705e2 0xc5413e42f18256 0x16b40a3427d85e2)) (q (w 0x3a6095827d01d2 0xb14074412b8576 0x9f44d3895284fb 0x1f44e2812b12de) (w 0xbc615d896e8257 0x1f4074812b062a 0x11163028aa68257 0x1f92175c5cf05d5))))) (q (q (q (q (w 0x16be00c800f002a 0x4aa2dac27517d9 0xbc2095c0e90592 0x3a416480e900fa) (w 0xbc60e1887481d3 0x9f44a98aa30b4a 0xc5409583b308de 0x9f603e8a0701d2)) (q (w 0xecc23782f10075 0x16942d985b9062a 0xbc44a8403b828e 0x16cc2d2803b0e92) (w 0xc5413e81470b72 0x4ac1d9846f01d2 0x1f460989888077 0x13f4382403b8076))) (q (q (w 0x3a6301820c80fb 0x195a095c2370cb1 0x90c095427d8c56 0x26b411085748257) (w 0x17ec33f868117c6 0x234a178c5cd0e82 0x292c38941818302 0xcf619e8bc089fb)) (q (w 0x344a27ec60f09f9 0x18d43b545b98b76 0x140e36d85028bcf 0x180e38086871359) (w 0xea312c2b70075 0x140c3844657857e 0x179a187c30f0e0a 0xe340b445038852)))) (q (q (q (w 0x2e1a2f3c00b02d3 0x2daa33cc6071896 0xd4615470380b2 0x18562e78614806b) (w 0x327a3b5c73f1211 0x1a540f747818d42 0x4be1b5812e83df 0x482068c00501a1)) (q (w 0x1a5466e412186ce 0xdae35489a886cf 0x2aa23d1c3690f99 0x2c6412a47cd8d52) (w 0x1f5e606882c84ab 0x1ed20ecc1ab03b1 0x1a6422647b5990e 0x1f6e34c87da889b))) (q (q (w 0x2902410c6ab11c1 0xda41cf482d8d5e 0xdb61b687c886d3 0x194a1cfc5e10bd9) (w 0x17042c745e18b9a 0x79635481e48b1f 0x2a6a26ec46109b9 0x16a441a45ed8b52)) (q (w 0x1f263598a9c8ca7 0x1f1a147c70f051d 0xc841f3470f825e 0xa9c28385708f8f) (w 0x10122b8c32101ba 0x17941b64405862a 0x2160ca808486db 0x1c3a2f2c0f11191)))))) (q (q (q (q (q (w 0x1adc10d470f8d32 0x195e32b80308437 0x178669286810bc1 0x27ea41ac45b192d) (w 0x281243ac5b70b62 0x177e2d285df1382 0x1c1438486db01d1 0x2266160803a81d3)) (q (w 0x189644c8625113d 0x83a464c1c30bdd 0x28240af806b00de 0x229c01d854f0bbe) (w 0x195c312889914de 0x162c3a184b8841f 0x195c10783b30c4a 0x1e8a107c48708de))) (q (q (w 0xea2efc6170c22 0x2252107c20f178a 0xc2312c187031a 0x18b43c14657857e) (w 0x229a3c1c56d0b7a 0xc343da47a396de 0x83c161803a9133 0x24e43108bfc8077)) (q (w 0x26fa107c1ad0362 0x2c8a470c9c30b4e 0x157453948f989b6 0xd7c13289908abb) (w 0x1b5c4298a4684cb 0x317c3398b3a90a7 0x16fc584440d881a 0xe1c2bc49098ada)))) (q (q (q (w 0xba41b1493d8c0a 0x141442142e986ba 0x8e4106450589f6 0x292c30787888473) (w 0xe3c4058457146a 0x1e2628e82e50aae 0x41a4a5c74515e9 0x8324a6c56d038a)) (q (w 0x1b4c26542218442 0x7b2265c52708c2 0x252c5bd41ed81ae 0x1b4e16482bb12de) (w 0x1b4c15d82c51275 0x227c15e88b68da7 0x1d9444f49518da6 0xae444e49958da6))) (q (q (w 0x227c4a889951296 0x19e430146d38da6 0x5400c836e8c07 0x19e61c5838707ca) (w 0x2be24a8c03f06d1 0x1dfc06949958d56 0x26c2069c0050eb6 0x1e9c418446388c6)) (q (w 0x10a63c384288eb7 0xb423bfc0250371 0x3ec24642d18522 0x1e9e0e9882c8f0f) (w 0x1a2c418c1bb053d 0x9d420d84e514ba 0x1844e244e5862a 0x3dc44b49a7911e))))) (q (q (q (q (w 0x1a1c5f149a981f6 0x1ca628387289363 0x15ca4dac2bb1175 0x1a042fd87cb08fe) (w 0x127a149c2930d03 0x109449244fb89f6 0x176c14944258362 0x14d629a864e8527)) (q (w 0x2dda074cb7701d1 0xa7a0a0c2750282 0x1f2e0d581af062a 0x23824f6c2c71291) (w 0x1a2c14f48e189a6 0x27e618a8ac10386 0x26fa502cc6702a9 0x21d643a89c30b56))) (q (q (w 0x261c4bc85a91301 0x4ee29d813a943b 0x14ee46a8183115d 0x15540a481731129) (w 0x13c627885588293 0x1a942064437886e 0x22d45a88872881b 0x22540c28872944b)) (q (w 0x17b433986529483 0x194e64389068bdb 0x155a278c43909e1 0x211c5258a35081a) (w 0xda2206c8511026 0x291e245848f0086 0x131a527c16f06c1 0x3e456e44c78e92)))) (q (q (q (w 0xedc010837e81f3 0xb24622437f877a 0xb0c38586e5057a 0x13963a484e494ab) (w 0x2084247850910d5 0x33f2284c0fb0d4a 0x28d4580884710de 0x106c44b83270a12)) (q (w 0x226c352874909ca 0x28c45234821862a 0x9cc1ac832719d6 0x2f34512843d032e) (w 0x292c40985571226 0x1a944238851081a 0x103645a851d1162 0xabc2c7871b115d))) (q (q (w 0x199c334848f055a 0x142444b840d0d86 0xc5428e889b0d4a 0xab645a82bd113e) (w 0x229c206c07102a1 0x202c2ab8a25087a 0x208445a82ad146a 0xaf444f8571112a)) (q (w 0x228444d88bb0a3a 0xab61648a5511ca 0x1c1c0f284db1a0d 0x77c2178227115e) (w 0x7c4052809d03a2 0x1a2c40d8067011a 0x6ec41880df01b2 0xd6419b8a5d1132))))))) (q (q (q (q (q (q (w 0x29040b98273112e 0x20842b888b5112a 0x147415e889f062a 0x2394450889b1176) (w 0xb24156816f14aa 0x199436141e58586 0xab62eb8b08844f 0x13ea095c12b15f5)) (q (w 0x131c0a0870d0892 0x229c15985fb0706 0x226c2d386e50e92 0x23940f285ad0b4a) (w 0xace2d38bd68283 0x79415981411141 0xace36988ae8283 0x50616182c90282))) (q (q (w 0x2324450831517e5 0xe0c59244498386 0x16b447281c3114e 0x131e0a082c903ca) (w 0x11260a0844911c9 0x202c51a8a4b1329 0xb2422444fb864e 0x239426a88ae8893)) (q (w 0x112416b84c70282 0xc545f982ac8893 0x23844c382ad8386 0x2382263c57d0b4e) (w 0xab62638981055a 0x131e4c3892d0b1d 0x16cc4bc89150b1d 0xab40e18909098e)))) (q (q (q (w 0x11240a081e511ca 0x22bc2d388b48283 0x22d42d988a683cb 0x5061618140855b) (w 0x792224c5ad114d 0x112445744c78592 0x27440a089ec8893 0x14263e5890689ab)) (q (w 0x22b22c7c0df1035 0x1d2c4fc41418282 0x50427f889f18b2 0x50616484d5057a) (w 0x13563a087491311 0xc416283c1113d 0x169e3b487aa89ff 0x3062383c73906c1))) (q (q (w 0xbfc59e46238c46 0x166c30585988e1b 0x1ab42978d008c17 0x9c618282708e37) (w 0x1da66108ab316e2 0x30ba3d5c23f106d 0xb044be47cb857a 0x25ec0a0897c9043)) (q (w 0x1dae35e876a906f 0x22660d781b10d25 0x23264b0803b12c5 0x244e0a0803b0fcd) (w 0x2656016807303f1 0x24744f6c03b1231 0x278401d824e944b 0x28c6164881a849f))))) (q (q (q (q (w 0x199637886650de9 0xa6a378c5a9129d 0x266a14dc62d074e 0x41a37acb1b00a6) (w 0xac24a7c1cd17f2 0x27440558311060a 0xac62f089d68157 0x15da4cdc51d0bd9)) (q (w 0x1b3c1cf4a478b7a 0x13cc62386ef14ab 0x1b463688a5494af 0x28d403d89ab0919) (w 0x6745b6835c9357 0x29b60178b3294ab 0x196e1e983f50cb5 0x1ed2547c5db15ad))) (q (q (w 0x12b45124a958ff2 0xc4c0704a258966 0x2a7615c87dc9537 0x81c0d685931759) (w 0x1ad439685028b27 0x2861ca80a08a07 0x200244cc4651131 0x5c009800d0586)) (q (w 0xfae1f783ea9547 0x14c244cc6d71131 0x1af444c45318eda 0xf9623483e48edb) (w 0x15e2234c6d70ef5 0x1dee0d881ab0bf6 0x163244cc0c115dd 0x163635881d70732)))) (q (q (q (w 0x6c40d585cf1611 0x2aa62ea8902954f 0x1f4a1a0c6b50681 0x17442da4ad38ea2) (w 0x2b763a78c1495af 0x148c61a833b11c5 0x1f4c4814ae58a26 0x29c653887809207)) (q (w 0x288e0d881ab1445 0x1832573c2c11135 0x20a577c5751446 0x5c2d183a707ca) (w 0x6c40d68013001a 0x6bc64782a28107 0x1f721f2c1ab0026 0x1e0c1d74af3858a))) (q (q (w 0x6b40098593175a 0x6ac1018aee8b27 0xb1c3ee42038362 0x244c2c9893095df) (w 0x121c009800d002e 0x5c0068a308b27 0x2c342bc4a318026 0x97257cc605071e)) (q (w 0x19444d425d8b4e 0x17541bb87dd12ba 0x17c410185790b4a 0x203c51d8b170cca) (w 0xbcc2798553101a 0x14244d98653126a 0x3400b863b120e 0x10f40d881ab0026)))))) (q (q (q (q (q (w 0x28c44988ae71216 0x12a41c645a78576 0x342d28a230aee 0x194e1d981b10356) (w 0x13322d3c5a71135 0xa92266c7450636 0x26ba4d9c907191e 0x20542548b0b9462)) (q (w 0x175442687dc961b 0x5c5188931109b 0x18ec1018013001a 0x2c9616489ae9627) (w 0x5c49c851d1619 0x2c362d38013001a 0x238c498833b0a05 0x247428f81410b26))) (q (q (w 0x1b52103c2070eda 0x81c5864503865a 0x242c1d9863b1626 0x17e2103c5a715ce) (w 0x19448145939072 0x1b5644d87450d72 0x20e2d18af90105 0x183c30889250d7e)) (q (w 0x213c5a688390bf2 0x26bc2d981c710a2 0x24e435685210daa 0xc6c01d881514e6) (w 0x13b427588c1126a 0x5c26d84c309d2 0x6b40d58013001a 0x242c21e890f0362)))) (q (q (q (w 0x81c48c85a715ce 0x6b40d580828987 0x5e429940838362 0x20c40c889b0c22) (w 0x17e43be860f100e 0x169c21e8927121e 0x4c00b800d102a 0x43c44d4083926a)) (q (w 0x51c041837908ea 0x1a5c21e84c30f22 0x21445a688491522 0x16cc0e3884f1072) (w 0x20e35382071232 0x13a62908ae51271 0x146449c8c2911c5 0x13a404145198a2e))) (q (q (w 0x51c40a89350a32 0x3410389190b66 0x242c2d38013002e 0x20ac2fc408395ce) (w 0x1484308810f0c82 0x1af440c89391136 0x24d428c80830d7e 0x169c573890b121e)) (q (w 0x1a5c21e84c30f22 0x5c0068147102a 0x20e44248a910026 0x24642d981c7109e) (w 0xe7a041c6a7040e 0x7bc196810f865e 0x24e41b585170a42 0x5c35f86bd1032))))) (q (q (q (q (w 0xcb64878013001a 0x117c02c8493076d 0x168c14287dd071e 0x183c1cf859b0b82) (w 0x1c542a589250ad6 0x17cc3ef82d506d6 0x5c0f786cd0bea 0x6c40d68013001a)) (q (w 0x28ec34b8927121e 0x2d344238a4b1092 0x1a9c2d981c710a2 0x1e440bc889a80b3) (w 0x17cc51642858d4e 0x1643b944e986f2 0x13a40a38927121e 0x71c4248a911476))) (q (q (w 0x16634b86a70b66 0x10642078ccd0c81 0x169c21e81b10356 0x213c41c8851169a) (w 0x81c48c85b3038e 0x5c00689af0d4e 0x3334565440f8026 0xa142078059156e)) (q (w 0x28ec5258083065a 0x205442488471522 0x1a9c0a38697038e 0x3400b89af0b66) (w 0x10f40d881ab0026 0x130c10389190b4e 0x80c0328aa880b3 0x1f72041c6d51136)))) (q (q (q (w 0x80c44d85d500ca 0x164041891d0076 0x4c00680170c76 0x81c48c8ae71216) (w 0x5c426820280b3 0x51a032c013001a 0xec03289af0b66 0x4c00680170c76)) (q (w 0x1dca032c2071232 0x249c48781ef156e 0x6ac275828517c2 0x28ec34b80650362) (w 0xefc1bc83771092 0x21445a683bd0826 0x1a9c1038919038e 0x344d785b300b2))) (q (q (w 0x169c21e8013002e 0x226c15d85088107 0x2b9c4858083126a 0xa162ea8af28107) (w 0x226c0d881ab0aee 0x4c00b800d0106 0x1f44176801a8363 0xddc1c6895d099a)) (q (w 0x16410389190766 0x194c573890b1136 0x3403288150106 0x1660d88013002e) (w 0x226c02c82850405 0x3400b863b0106 0x100c2bc40598026 0xb4c284890a80cb)))))))) (q (q (q (q (q (q (q (w 0x344d7889b05ae 0x241a041c013002e 0xb643ee41b1981a 0x245431d82030bae) (w 0x344d7808300b2 0x20e44d8013002e 0x245431d85d30405 0x27b2103c08300b2)) (q (w 0xa16257891d096a 0x4c006801715e5 0x12d448e89190102 0x81a040c927095e) (w 0x16448a8083050a 0x164512892080b3 0x20c52482028107 0x16631d80591242))) (q (q (w 0xbcc17c82fb1365 0x20e0d58013035e 0x5c00680591615 0x138c37740598026) (w 0xf6c160849e8357 0x80e02c83e107aa 0x2c92103c4f509d1 0x18da142c81b0d72)) (q (w 0xcb62cf85990486 0x206c16487d31085 0xf841ea83db050a 0xb1440d428580b2) (w 0xa1614287dd077f 0xdd431d86c71661 0x80c619874506de 0x1641ea83e107b6)))) (q (q (q (w 0x206c59282850407 0xb4e16989ae850b 0xdbc1ba863b1661 0x106602c83d5081f) (w 0x1562261cc090fb9 0x232c1ae4115822a 0x2cc2266c72706c2 0x13d642184e38ba6)) (q (w 0x18ec25a824f09c5 0x16bc142836f06ea 0x1641ea83db07c2 0x2784489840e89c7) (w 0xf8427189af050a 0x175c02c83d507b6 0xf841ea83db0b5e 0x18ec27a8aef00b2))) (q (q (w 0xf842d7836f06ea 0x1b9402c83d507b6 0x93c25a8842881f 0x278420788031226) (w 0xf6c1f085af050a 0x2062127c05907aa 0xdbc2d485b70986 0x2002207c24f00b2)) (q (w 0xcb41a6881b0582 0xdd431d86b70b92 0x130e02c83db06e2 0xf3a20cc5d50831) (w 0x28436b872d0a26 0x6c4cd8183100a 0x10642598571125e 0x130c40c863b01ee))))) (q (q (q (q (w 0x1f0401b87e71036 0x2784127840f0522 0xf841ea83db050a 0x17a43ee401b80b2) (w 0xf841ea83db0036 0xb3c24f401b80b2 0x18ec59885d50fba 0x6c417836f06ea)) (q (w 0xf6c14289e10076 0x103e02c83e107aa 0x1c1a24fc4b3125d 0x20ec61982730676) (w 0x5e40c5818d11da 0x3dc05044c382de 0xf3c40d85130986 0x266c40286d70e5a))) (q (q (w 0x106436988190c76 0xf6c14289e10036 0x93c02c83e107aa 0xf541ed83e1093e) (w 0x2a7420787e700b2 0x2c9400dc01b105e 0x19cc248424f9036 0x1a6450b43cf8cd6)) (q (w 0x2cfc37843d58076 0xc921edc45b08e6 0xf8617082010672 0xa5c33a867b157d) (w 0x1bba207c6990ec2 0x13ac50d44198ce2 0x19c575449f8076 0x138e0e189728987)))) (q (q (q (w 0x188a27ac7af1175 0x138c27a4519874e 0x104c1b444e3936a 0xc042fa866486d3) (w 0x1a5427988288827 0x15b45234533830a 0x15ae13a81f28a97 0x15ea2d1c3150cb9)) (q (w 0xd60438035080e 0x21e1e983dd0a1d 0x3272287c51d18e5 0x91c04b45a799ee) (w 0x16be01b8960812f 0x13fa2f4c2c1113d 0x25c439686b50fa6 0x188e122820c8bf3))) (q (q (w 0x257c23784af1191 0x258a329ca6112e2 0x1b4c4b34675895e 0x25cc692896d1336) (w 0x1b564b886530bf2 0x1c1e4b6899b12cd 0x259c4cd829312d9 0x17e44b986530da6)) (q (w 0xa4e4b884871192 0x1b5436982f10e0d 0x194c2fc89730526 0x1d143e9429392e2) (w 0x1ae44b885e912b2 0x24ea149c29312c6 0x2ed2149c293183a 0x2322178c4470896)))))) (q (q (q (q (q (w 0xa4c4b289710966 0xa4e1498965095a 0x1304143803d0925 0xbc457b83b900e6) (w 0x160430d842f08a2 0x105438e865f00aa 0xcc42978245038a 0x239c1b0850d0f56)) (q (w 0x23142d0819d127e 0x1f544378275110a 0x1fec580896d1522 0xdc07385a90fee) (w 0x216c259896108b6 0x25a448384b712be 0x1b343a889670d52 0x12b44b1889f0526))) (q (q (w 0x188a178c9d11492 0xb84330865f044a 0x128c3468ac2844b 0x12cc2d78962882b) (w 0x259a225c969095a 0x582228c5a915ea 0xbc2260c44b0b4a 0x25b426089731756)) (q (w 0x27443a8844b08a2 0x112e336847285e3 0x2d02228c6b715b9 0x216c44f896b0306) (w 0x1b2435c89630a3a 0x25941d984f308a2 0x1d3c2ed829305e2 0x2c4442d87868983)))) (q (q (q (w 0x28e435c886b12c6 0x14941498af50d92 0x13044628b4f11ce 0x241c3a785db04ea) (w 0x130617889650766 0xad2286c273164d 0x11633d812f008a 0x11416e828f0e29)) (q (w 0x17d43df82d50606 0x1bac37780c50f42 0x28ec525811709d2 0x202c3dd878d1522) (w 0x2f440c58817101a 0x1ab4286887d00c2 0x40c127801d038a 0x25a44ad80e50202))) (q (q (w 0x148428b86cd0686 0x1494473851d12c6 0x29b200ec69909d6 0x7142ba857707fe) (w 0xb5464c87e8808b 0x17c42f985f5082a 0x220c147c5a9197e 0x114142897712ce)) (q (w 0x1164346846b0d5a 0x256c1c7801d0946 0x10f436686e512d2 0x148428b851312da) (w 0x227c149869909d6 0x14744b186b90baa 0x220c356828e803b 0x12641b9897712ce))))) (q (q (q (q (w 0x1164346846b0936 0x1b34483896912b6 0x38a142c69912da 0x4a40b3814f0202) (w 0xff420088c5032a 0xddc1c68a5d10ee 0x241c2ba8573037e 0x1a6438583b30dca)) (q (w 0x13ac2ea8285113e 0x149447386b912c2 0x145c290851d12c6 0x13044b6843d0a26) (w 0x25bc14982f112ca 0x80c0808166829f 0x4bc52e803d0252 0x11dc1bc837b0446))) (q (q (w 0x444462847516ae 0x204c2ac816f0306 0x1bac42e88611532 0x241c4b4814f0be2) (w 0x1f4c34c870b0dca 0x1b342ea8285113e 0x239c35c896109d6 0x148428e89630a4a)) (q (w 0x25b421e85130a2e 0xa4c17889650982 0x4541de410192de 0x161c4138b4d1026) (w 0x259c44186a90b52 0x25b421e85690ada 0x4540228100822b 0x13ac2ea889f003a)))) (q (q (q (w 0x130414986e512c2 0x12a44b782f112ca 0xbc44b2851d12c6 0x62c44f401d92de) (w 0x15b443e8967121a 0x17540e280450a1a 0x10f414986cd0dca 0xbc44b284c112da)) (q (w 0x154c27589608203 0x21bc4b188130952 0xa4c3668b291336 0x112c2114115887a) (w 0x345c5488a4b06ee 0x154c2f8880d1016 0x1b342758699147e 0x108a094c43d0526))) (q (q (w 0x2a1c0a7c80b1496 0x80e35582930d9a 0xa4c35586cd029d 0x1c5c2b783f8829f) (w 0xc5c1838b6d07b2 0x119c06b81ed090a 0x239c13984c30036 0x32ec0b7817910fa)) (q (w 0x13cc462814f0aae 0x258c44f820309b6 0x259c09489610952 0xa4c1d98907022a) (w 0x7408085d5087a 0xbc44b284c112da 0xd044b9401b92de 0x6e27f896f0036))))))) (q (q (q (q (q (q (w 0x7628e86990989 0x333a06bc01b14c5 0x116c00e81018222 0x1aac14980d709d6) (w 0x257c25b8965113e 0x20d200ec96f0036 0x7206bc4eb0d32 0x257c33a889f01ee)) (q (w 0x19d200ec96f0036 0x12dc4b2801d0a3a 0x764b7801b12be 0x44639c86b51971) (w 0x6c00e897312be 0x2cb42a9401b92de 0x45634c84eb003b 0x294410085f11359))) (q (q (w 0x2acc1338b6c8253 0x16dc1298648829f 0x99c5bb83c483db 0x94e35f85188407) (w 0x25a142c5fd16cd 0x15c3af40978856 0x1bd41d7405b80b6 0x1cf4327428f9636)) (q (w 0xbc61c9849285bb 0x1eca181c3291901 0x1d24101401b8036 0x1ccc35e84288407) (w 0x14940bc8556860f 0xdce35e8c52862f 0xebe22785dd0811 0xdce313854506e5)))) (q (q (q (w 0x154a129c5bb04a5 0x1e021e2c5210862 0x28ec52586eb042e 0x212c424884705b6) (w 0x1a8436686c317b6 0x117c22e82f0842f 0x15b42e0897685b7 0xfe635e8b9285e3)) (q (w 0x1026275845b0bc9 0x317220ac6dd0395 0x914590438b8716 0x108e36b872509ae) (w 0x1c32214c05b0fbd 0x10ae36684f30d36 0x8e2225c2450c6d 0x59211cc2e1043a))) (q (q (w 0x5960c989990666 0x1b820c9c1870d89 0x41c1b7433388da 0x93c40444598aee) (w 0x116622c81cd08cf 0x1592235c0591259 0x36c233446d8392 0xec45540d581aa)) (q (w 0xec4f244859152 0x100468b449b93aa 0x8243714401880e 0x3642c744078bd6) (w 0x166c0ee8b188983 0xe43ce863f108a 0x130e2e2856d0386 0x734150828b049d))))) (q (q (q (q (w 0x2a9c496424f854e 0x28c4517405980b2 0x1096212846a89af 0x11aa107c20f08d5) (w 0x1a5c1ea44e98ef6 0x14362e0894c87ab 0x20c228cc5b508d5 0x1acc23145658622)) (q (w 0x15be06f894e88c7 0x290a281c6ad0a05 0x1d2417545818d32 0x3a63a480e885d7) (w 0x1d6a112c2390449 0x1d4c3b442398bc6 0x163e1ff865a8b0f 0x229a0a4c51f0291))) (q (q (w 0x7942d68753179e 0x1fe41ec8243115e 0x226c0d382990622 0x166c02489368b37) (w 0x70c14c81f303f6 0x169444d88a1034e 0xb2416189d1028e 0xf642b542998f96)) (q (w 0x15b467f81c3034e 0xa161c08284834f 0xf6639d86dd0a69 0x15b460481c30c65) (w 0xbc32681fa8a6b 0x70c29a84c30aea 0x69e0d3856d1812 0x198a261c2011805)))) (q (q (q (w 0xcc407f459b8bb6 0x2c4424740ff8a4a 0x2ca464e886b0212 0x42628e86ab0c22) (w 0x11cc01382b71201 0x325c667880d1522 0x1686275845b14ea 0x26244bd829912f9)) (q (w 0x18f420882388b5b 0x1e042a9861d046a 0xe142bb423997b6 0x308c5f143858b7e) (w 0x123a208c7490bf6 0x3dc35980e706d2 0x123e162894286d3 0x29622d7c2c11315))) (q (q (w 0xaec4b845b58582 0x255425b88b90b16 0x153c2da45bf8966 0x16d60f388b90b7e) (w 0x16fe2da8299142d 0x175645c82c9142d 0x219c45285ff09ad 0x1022f1c2750e7a)) (q (w 0xcb41a483d30016 0x3f438c45e58ada 0x22e22f4c6b3073a 0x266c4e345f99716) (w 0xaec45c461b93fe 0x60c62a83628c3b 0x1540a8462382de 0xa82319c935022e)))))) (q (q (q (q (q (w 0x18cc05d80c518aa 0x28ac3ff878d0c46 0x11bc24380f70972 0xd3450d851d0d56) (w 0x1d3c13a85bf13ea 0x1a1450580370b4a 0x187414985f90b36 0x14d2311c8b90baa)) (q (w 0x27fc319c56d008a 0x284c2d289c70b52 0x2d420688908c7f 0x3dc5158a351016) (w 0x188c509863f1172 0xd3450d86ab0a3a 0x16fc4fa846f126a 0xdc2d285d50526))) (q (q (w 0xde50585f90c3a 0x95406a81bb0235 0xb0445c40b58fae 0x315a01bc0371316) (w 0x16ec305411b8e7a 0x117422f84928527 0x85a206c47508ee 0x132c2aa884b0272)) (q (w 0x21444098adb09be 0x65c1b041398a3a 0x227c360801a842f 0x5f429282788037) (w 0x116c239432b8656 0x132e3398b0e88bb 0x155631a8b4b0e55 0x4c621e84f30261)))) (q (q (q (w 0x1e52218c4310aad 0x16fe3518cc515fa 0x13bc2a983ed0dd5 0x1756078848c87db) (w 0x1f8a0f6c5f503d9 0x482154c2a90912 0x1240f14121804e 0x6c3e5896e8913)) (q (w 0x1bb410886428037 0x10561ee84148423 0x1904323821304b9 0x2fe05f89288427) (w 0x22d2027c427009d 0x1fe212ec8d9018a 0x1d141ae4427973e 0x9c41b045f9862a))) (q (q (w 0x6a138c74f06ba 0x15b4149461d853a 0x6a149c6bb0c42 0xc5400d46238ff2) (w 0xfbe1f78b5e8c6b 0x33fa31fc0d918c9 0xa9a321c56d0b76 0xba2114cbf30452)) (q (w 0x192618a8bef0902 0x193646784eb18a9 0x13cc327c4ed13ad 0xcdc5b6464d8c9a) (w 0x196e2a28c268ca7 0x2d3a336c6a50d85 0x12bc4f1414f829e 0x19ee35c8c148ceb))))) (q (q (q (q (w 0x229c3a7858b091d 0x233406e82e28d1b 0x9e408c84db09e6 0x271c0bc86cd02b6) (w 0x12a432489bd117e 0x1ab4193868d0966 0x23bc077829d1392 0x1d3c610827114ba)) (q (w 0x30445584119914e 0x25120adc2c51292 0x233c16283131562 0x1b3413c84f309d6) (w 0xdc4eb42e382f2 0x3dc68f464993ce 0x23c447b886b1622 0x19241718a2711e6))) (q (q (w 0xd8a0adc15b117e 0x1f82171c3150406 0x1a645d980bb1466 0x127c47f80fb0a3e) (w 0x56c4f489f713b2 0x2974193829d1a22 0x1a7c3428c2104e2 0x1d3c17186490d92)) (q (w 0x22ac514889682b7 0x19240ad88bb14d6 0x12bc25a85d905c6 0xa7452e8119096e) (w 0x1d3c61086c104e2 0x303425a8a9a8233 0x5c0068915190e 0x40426241198232)))) (q (q (q (w 0x44450a81018a3a 0xdc22d869909d6 0x278c35980f70076 0x22d425b84af13e2) (w 0x44425a89d28223 0x6c08c81119386 0x56e29f84148233 0x462138c4eb08ed)) (q (w 0x8fc110429d9406 0x8941e48afb151e 0x14641b0836305c2 0x8862ec874f04ea) (w 0x89634d86cd09a1 0x462170c2bb0231 0xb8445382210782 0x8fc0f14119853a))) (q (q (w 0x35e28e80d68443 0xa7633088bd0cb1 0x198414e83c90255 0x10c494412b84ea) (w 0x9e417e82f5046a 0xd2c66780c1019e 0x1aac2a686cd0a1e 0x116c34e851d01ae)) (q (w 0xdc60b823589d6 0x12bc53788ab090a 0x1436084b51152 0x4640b788a71162) (w 0x2ec5a1429d8576 0x13ac06b86990a1e 0x22ec342803705c3 0x22ac454848514de))))))))) (q (q (q (q (q (q (q (q (w 0x12bc25a834d0d92 0x1d3c36088a70bb2 0xb140e1803085c7 0x544018434b853e) (w 0xf265c782c500aa 0xc4c46b88d309ee 0xb8407b89210696 0x5bc171845b0d32)) (q (w 0x17643648685096e 0x121c3a784b50c92 0x143c3348cce85c3 0x192417983130c9a) (w 0x9aa1a5c51d090e 0x3dc1a5829f0386 0x5bc17182e1139a 0x1b2434286b3096e))) (q (q (w 0x9ae3a784b50bb2 0x116c49c87e10791 0x3dc4fb84eb0d32 0x65448882a085c3) (w 0x13ac07b82e10626 0x9ac4ec89f70d32 0x121c0b782e30c92 0x1acc1a684b7096a)) (q (w 0x1d3c2ec86c90d0a 0x333c339827884d7 0x273419382e18a3a 0xd6c26d80f713b2) (w 0xc541018ac10076 0x1acc33f826b0a12 0x12d425b834d0d92 0x6c171874f0bb2)))) (q (q (q (w 0xeac170426b82de 0xc54101835b064e 0x166c24742038e9e 0xb8618980dd155a) (w 0xb14179841b1285 0x9e43348327167a 0xb8446684f3199e 0x3dc10189c70d9a)) (q (w 0x26fc357891502de 0x26f428e874f1a22 0x13dc08942038966 0x66446687a311de) (w 0xec01b8699033a 0xb8c10189b90972 0x2722089c48702de 0x46413581130b3a))) (q (q (w 0x26ea089c29d0036 0x48a101c74f0cf6 0x4fc307878f0a06 0x10ec3c9865f0f3e) (w 0x292c431845f085e 0x1fb428b8521166a 0xb9c179876f0dd6 0x31427686cd0d32)) (q (w 0x234432488890836 0x6542728b1f14ba 0x277c48e816f02b2 0x56613a89cb132e) (w 0xebc1ee82450c71 0xa840a581a10a16 0xc5426786010836 0x56445f82e70c92))))) (q (q (q (q (w 0x251c09585650be2 0x276c4f48685058a 0x12dc1a686c91396 0x80c2ec84af096a) (w 0x6c68882e30226 0x4640b7874f053a 0xb2445a41118222 0x2842089c1111422)) (q (w 0xa6446741198592 0xfb411c412b91a2 0x28ec525881303de 0x212442388510272) (w 0x212c361830105ee 0x13cc36686950d42 0x13ac27988ce8273 0x1d3c39c86368297))) (q (q (w 0x15d41c3860c82b3 0x7be2de856d0a96 0x15b46048a7f0a69 0xf0c0aa42038b7a) (w 0x26b43928403092e 0x55610283350dbe 0x10f42db8bd312b9 0x16f42b680010c1e)) (q (w 0x81619980188003 0x6a211cc42108a5 0x20e4000424587c6 0x6435886d162e) (w 0x27d2135ca4b0351 0xec4ed429d8b6a 0xb8e5a0848c85c3 0x8e2173c73915e9)))) (q (q (q (w 0x10c2ef423987f6 0x1aac42c81a91456 0x65444a40438a3a 0x156428f84f3112e) (w 0x2ba217bc16f0aae 0x2c4424643018d32 0x60c5fb431590d6 0x1f8446f81dd03f2)) (q (w 0x116c49c8085152a 0x172401d80370d32 0x21645d80f7093e 0x2ec5e88a930269) (w 0x9cc12f87b51126 0xec01b869906a6 0x13c44a84333893e 0x28d44068b8f01ce))) (q (q (w 0x2a4428a851b0306 0x4d45d988df0fd2 0x1acc50780bb01aa 0xec01b869908b6) (w 0xccc04280f7093e 0x23fc2be874f0226 0xdc2e483450812 0x21645d86b30076)) (q (w 0x21419ac2c11319 0x22ec25b89f70766 0x28541998756810b 0x77c0db84570ca2) (w 0xec1a28085074a 0x26d400d88bb0b92 0x18ca042c4b713ee 0x24e40d3803b08de)))))) (q (q (q (q (q (w 0x27a4042803b08de 0x26d400d40858b92 0xb1445d4085810a 0x21604284f4834f) (w 0xec01b86990269 0xd241e985e6826b 0x6de2b685eb0c6e 0x17941d680d5049d)) (q (w 0x1c01786548667 0x1adc36485351812 0x1ebc003c5bd0ada 0x26d400d808508de) (w 0x21604284af1176 0xd1614580d90549 0x2144ec84e31211 0xeae15b801a8697))) (q (q (w 0x22cc5ec819b00e5 0x15d41c381ef1666 0x1adc2e4856d0a1a 0x2aea0f7c4831296) (w 0x237c0c182ff09e6 0x15b42ba81ef0be2 0x172445d84e30d36 0x27dc21e894b1436)) (q (w 0x2144ec8af50ea2 0xd2c4e48a1514fa 0x77412f81f283df 0x120c0f7801b152a) (w 0x24e40d389570b92 0x29f404289d909c6 0x7be35b8662834f 0x69e53e8451034d)))) (q (q (q (w 0x69c042847f13b1 0x69e3258574810b 0xd2e00d80dd1921 0x21627180850a95) (w 0x3743eb8bf90415 0xe1c32e82288417 0xebe2b685750a96 0x121c2a783b30972)) (q (w 0x282415d801b0e6a 0xfc1b443c38b92 0x28d440680e70d12 0x4d45c787e91522) (w 0x230c05a88c7018a 0x1a644748ccf0a26 0x25e420484eb08b6 0x1b0405383c314ca))) (q (q (w 0x3dc359857d084a 0x262c39a89871306 0xb0415d801b069a 0x2d201fc5c91412) (w 0x82c43f84b90e2e 0x5e45c4818b11d2 0x153c2be8425007e 0xd3439a82c1090e)) (q (w 0x70c15d801b0b92 0x82a01fc2bb0036 0x70c1d740a78386 0xfe01f8084816b) (w 0x80a073c2e70ec9 0x80e2e4856d008a 0x1232105c7351169 0x7207ec0fd072e))))) (q (q (q (q (w 0x43200ec4df0d9e 0x572086c8950c4a 0xbcc27986650be2 0x120c3eb87b5112a) (w 0x172430f862f1812 0x204c053810c82bb 0x39c00d815d10c2 0x228445488a7087a)) (q (w 0x29e45484b505ce 0x18ec2a7875715e9 0xaa40a640e78dca 0xe441b68bad05aa) (w 0x34c00f83b9071e 0xa5c26c80fd08c6 0x1dc451d8b11162e 0x21c4434886b0f76))) (q (q (w 0x183c1bb81b30e26 0x15b430f8d170aea 0x142f885f50be6 0xa0436688b10d66) (w 0x1a6c21e851d003a 0x1e412b8218803f 0x1e5c23e8191036a 0x118c1e882d50aae)) (q (w 0x28d420b881301fa 0x217c43084f309de 0x1bb451f833110ae 0x1400e801f044a) (w 0x1b3428e88b10d66 0x191200ec69b087a 0x65441983590496 0xb5444b84170c2e)))) (q (q (q (w 0x22c400283270662 0xd64225861e803f 0x102c30b86450496 0x1e621e80850c76) (w 0x8b40c880fb0569 0x1e5c30c864504a2 0x155c03c83d1122e 0x1eec41c881305ee)) (q (w 0x346c438886d10de 0x28fc26f84ef003e 0x147445886b3000a 0xd0c21e80850d9a) (w 0x13f4405401f912a 0x7c37485530c3e 0xbcc17e82f505fe 0x1acc140869b003a))) (q (q (w 0x10f404286cd0a3a 0x1174535401d8686 0x21bc5488813150e 0x183c1bb871310d2) (w 0x1ba4373861f1a2e 0x147435986c10be2 0x9c021401f8d9a 0x292c54c846308e6)) (q (w 0x9e42b885d146a 0x1a6427583010dd6 0x229c25a88a908b6 0x10e04286cd0a3a) (w 0x6c03cc1c30451 0x2a445480e7003a 0x1724179801f0086 0x29c073401f810a))))))) (q (q (q (q (q (q (w 0x34e45484b3115a 0x15d432586fb0cb9 0x30240e18079070e 0x2bd42e4856d0c3e) (w 0x1e645484b3115a 0x22ac06980a70039 0x12d445385c90952 0x7645484b3115a)) (q (w 0x22e400e87671169 0x2bd403c801b0da6 0x1b242cd8202803b 0x1e62e4894b0d6e) (w 0x45442b863d04d5 0x444021801f0dde 0x214366851d0152 0x13ac34c88ab05ce))) (q (q (w 0x74237894b0c92 0x13ac34c8026803f 0x2a428e830108b6 0x1adc56988ac804f) (w 0x2eac45a401f803e 0x80c1d54043915a 0x29e57a801d08de 0x29a069c2030d91)) (q (w 0x2284021863b0dca 0x121414e4043803e 0x10e00e846f0086 0x147405983470b41) (w 0x13ac34c86b3000a 0x39e35b80d2814f 0x214105863b0b92 0x7c4508137014e)))) (q (q (q (w 0x7423784851172 0x22841d588ab0086 0x34c00d40fb803e 0x214105863b056e) (w 0x3ec44a82fb0166 0x22ac45c869909d6 0x7c02188a1090a 0x7423785c90d6e)) (q (w 0x11bc2578006803f 0x10e1d5801f003a 0x2654059c19702d5 0x128424e8597048e) (w 0x56412c844b112e 0x2141e98a9f065a 0x187c02282e70082 0x10f42b682f10fa6))) (q (q (w 0x11bc2e486b7116a 0x7425688ad09d6 0x10c450894b1172 0x2b7400f84af114e) (w 0x7602186b71142 0x273200fc8ad13a2 0x5cc13c404385c2 0x11635685250662)) (q (w 0x2dca069c745177d 0x207dcb8d178e 0x14740d4881f03d2 0x10f430f860f0d66) (w 0x7c00e889d0b6e 0x41a680848003 0x2dfa000c5bd1142 0x198c45a40fd8d6e))))) (q (q (q (q (w 0x16f407e88b90002 0x6da000c8a10d6e 0x16f435b87830c62 0x45606988a0821b) (w 0x153c360891b0a21 0x91c3d6414d803e 0x12742f588970896 0x179454f8b370942)) (q (w 0x153c00e86b7010a 0x16f445a843d0766 0x22e426d801f0c3e 0x12a44508115029a) (w 0x2520a6c0011156 0x5ac5be835f04de 0x2565b6833b032a 0x21cc12d817b19d9))) (q (q (w 0x1ce45df4159916a 0xcca0a6c8a1029a 0x133c1a683130952 0x17aa0aec5bd0d6e) (w 0x179436684eb0252 0x22d4307856d1172 0x4a600d88a90d3a 0x181436c800f02d1)) (q (w 0xc6c301810d0e0a 0x7435b81290e8a 0x187c2de856d1142 0x27a086c085003e) (w 0x225c04b81590336 0x1d4250849d012a 0x183c44d889d0692 0x28140ab40758c5e)))) (q (q (q (w 0x1d400880e302aa 0x1adc02083d70802 0x15b43168b030e72 0x18bc5b685bd0a9e) (w 0x157445c84eb0c3e 0x22742db815d021a 0xecc45a843d003a 0x5341f988a91142)) (q (w 0x7c44d80011156 0x55c015809e80eb 0x25c0ac819b00fe 0x128424e8095112e) (w 0x13ac03a800b0692 0x18bc45c8b0316da 0x43439c855d0c5a 0x1adc0ae83f31152))) (q (q (w 0xecc450889b0a9e 0x16dc21e80011156 0x15b400e889d116a 0x7c30f860f0b7a) (w 0x7427f4075829a 0xd544f7837c80ff 0x5b42f8816b1a2e 0x294444b844b048e)) (q (w 0xeb42f584a1093a 0x1b3434c8a9f074e 0xd3445c85e5010a 0x1fc27686c9099e) (w 0x1d444a83f31152 0x16f430f860f029a 0x1adc45a843d0b6e 0x226c00e889d003e)))))) (q (q (q (q (q (w 0x445583b31142 0x170c0f788a08003 0x171c45340018002 0xddc12240758002) (w 0x17c430f8d170c1e 0x44422d80270dd6 0x1ce404286cd0002 0x13ac34c88a100ea)) (q (w 0x7e00f81151172 0x229c00f84af1155 0x44538a670002 0x7e506854a8003) (w 0xcaa013c2a10035 0x7432b40758d9a 0x1cb421140018002 0x1fe2578484803b))) (q (q (w 0x182a042c2fb1815 0x1a0c20386e30412 0x119c020828b07ae 0x10635b85e50ada) (w 0x12e204acb750001 0x15b400f40979756 0x80c5ba401f8b7a 0x12e404b8bbf0e86)) (q (w 0x6a04bc01b0002 0x157a04fc5bd01ce 0x25e0008097096e 0x25c257800716e9) (w 0x157a04bc01b0002 0x25e00080970966 0x2d600d84510169 0x16f407e82c51292)))) (q (q (q (w 0x2522071c0970002 0x10c228809f058a 0x25c243800101c6 0x15d432e82a6813f) (w 0x1040e68039003e 0x7e2f28499075a 0x16f400387450e72 0x12a4257866f0ada)) (q (w 0x1adc2be809f13b6 0x2e9400d809708a2 0x7c25c4041812e 0x1144020854f0d6e) (w 0x1d142de834d0ada 0x200fc01b177e 0x12a400f4097858a 0x7e04b83b3128e))) (q (q (w 0x252c05a80790035 0x2d200fc01f0b92 0x121c25c85c91296 0xecc020854f003e) (w 0x1e61628030803f 0x223200fc001003e 0x7c04a409791d6 0x70c0d3861e812b)) (q (w 0x6c36480410ada 0x25404fc5c90d6e 0x3544bb84b8816b 0x1f1c23340e381ba) (w 0x7e44c98757075a 0x18c4317802d0b3e 0x38c3eb81dd047a 0x1042a7856d0c3e))))) (q (q (q (q (w 0x6c364801f0766 0x2d404a85c90d6e 0x14542708098805b 0x70c1d78202812b) (w 0x172435b801b0d92 0x45ba86e50133 0x119a05ac63b003e 0xc343da8abd01be)) (q (w 0x3dc3c481df03ba 0xb45c484a912fa 0x10421e863b1216 0xb0405a8a8d1316) (w 0x1adc00d86c90d82 0x7c0008b750b92 0xb400384b8805b 0x6c02083b30a9e))) (q (q (w 0x1e00f800116ea 0x2dd4003809f130d 0x1e000801f0582 0x299400fc2c10001) (w 0xb636080070222 0xec10d86751385 0x271a04fc02d000e 0xfa05ac649095e)) (q (w 0x2d427586990202 0x104016846f013e 0x3dc35986c105de 0x7c4bc84af12fa) (w 0x2dd400080070222 0x7e00380010222 0x264016c0790001 0x7e00f86e50c76)))) (q (q (q (w 0xfe25a84a91375 0x21bc375810f0e29 0x1b34356800510c2 0x1fa45258ad10a06) (w 0x26625a89c68083 0x302401783c70a69 0x1724003803f02be 0x2992016c01b005a)) (q (w 0xb401d803f8582 0x1c00086c101a6 0xb404c80b4805b 0x2003c007003e) (w 0x812000c0070576 0x4444bc4007851a 0x6543a7814e803f 0x26615d88a6805b))) (q (q (w 0x208a04fc2bb1155 0xb044bc87510b16 0x12cc2a786c114de 0x42418040b5896e) (w 0x34e36684eb08b6 0x38e22d84eb08e5 0x2b72073c3130035 0x1f0c07a40fd8d6a)) (q (w 0x4262f9837e8203 0x3fa086c7391719 0x19cc64e40ff8c22 0x3dc0c185a6821f) (w 0x146c2a941158a3a 0xe4c20e4129886a 0x53e5f5801a829b 0x1c8a06ec0dd0035)))))))) (q (q (q (q (q (q (q (w 0x10a20aac6290ace 0x17cc55d41578cfa 0x1aa403a41598872 0x576145801a80eb) (w 0x57e30c822f0c8d 0x1a643f9886316b1 0x5a43c9814482d3 0xc7400d414589ee)) (q (w 0x69e0dd801a8323 0x6a0d9c29f0035 0xc1400d41b58546 0x6ee188801a836f) (w 0x6a0f4c2a50035 0x36c00d41ef854e 0x36606c801a81b7 0x6a06fc0df0035))) (q (q (w 0xa2400d41c18382 0x80e185801a83f3 0x6a0e1c1c30035 0x73400d41c98392) (w 0x816190801a839b 0x6a104cb190035 0x2f7400d420b9842 0x86e5cb801a8433)) (q (w 0x6a112c30d0035 0x2fe400d422d97e6 0x2e605c801a845f 0x6a122c8550035) (w 0x315400d42479502 0x96618f801a84a3 0x6a135cb1f0035 0x24dc00d426f8ffa)))) (q (q (q (w 0x32e065801a84f3 0x6a144ca5b0035 0xa4461d415182a2 0xa365f2801a8517) (w 0x6a12ac2550035 0x1e7400d4297880a 0xa861f3801a853f 0x6a151c5710035)) (q (w 0x27e400d41cf839e 0xa4614882b2854b 0x6a153c56f0035 0x161c00d40ab8156) (w 0xace1f2801a8553 0x6a170c5a30035 0x116400d42e7957a 0xbd6236801a85e3))) (q (q (w 0x6a17ec4c10035 0x93c00d40d581aa 0xc16644801a849f 0x6a185c4270035) (w 0x8a400d430d8bf2 0xc461a2801a8453 0x6a189c63f0035 0x3ec00d431d8c86)) (q (w 0x6e191801a81f7 0xc7e4ea8001139d 0x22aa190c56d0709 0x2c429843238592) (w 0x19841fa857a8163 0x199c2c4432b8bfa 0x1a84538432d95c2 0x1b7c0fc86928667))))) (q (q (q (q (w 0xd1e1178576868b 0x31aa1a4c66b1599 0x13bc0ac43698d7a 0xdb6607887a82b3) (w 0x64e33486730325 0x22a21bec113130d 0x14fc390437f8592 0x7a21c2c6bd0dba)) (q (w 0x10441fe868b1346 0x1d2455a8be305d6 0xec01b43918c6a 0x4ae09588da806f) (w 0x15ca1cbc55b0945 0xe9e1c085fd0b9e 0x99e39e826706b5 0xeae2a98a850fb1))) (q (q (w 0x25f419180fd13c9 0xb244f240fd93c6 0x6660cc82a8875b 0x254a126c24d0505) (w 0xe9c4974283981e 0xbf2154c6870dba 0x310c146815100d6 0xe0c02c82bd0592)) (q (w 0x1a54375428d91ca 0x1e443d81508707 0xecc5358059181e 0x4414684b508de) (w 0xecc535803f0016 0x6d2008c28d08de 0x1e6347803f81b2 0x4403c82a7135d)))) (q (q (q (w 0x173c58484b5051a 0x440e182828023 0x892008c4b5051a 0x29aa03cc6fd04fa) (w 0xa3423783b30576 0x19740f740118022 0x1bc16882a684fb 0x3641228282851b)) (q (w 0xf2c146836d1506 0x1640a8828281b3 0x36645b892301b2 0x28d45708b630915) (w 0x54628d86130736 0x7209cc51d0271 0x10cc320401d8d6a 0x57c1198348848b))) (q (q (w 0x292c57086110d52 0x57e4278839108e 0x8ce34e88990819 0x11dc1f480c70975) (w 0x29c01b40c788e6 0x7a605d81e8814f 0x22dc0a084a51155 0x22da141c2bb0966)) (q (w 0xa0c242828d895a 0x2ee2141c2bb057a 0x22aa168c8430002 0xa2c45443499722) (w 0xaec14640c38186 0xa5c2b082a48517 0x10b2141c2830e96 0xa0c4e842978c1e)))))) (q (q (q (q (q (w 0xa0c16188368507 0x2a401b42a58076 0x1b403389ae8153 0x1b3c0d5436d8062) (w 0x21cc12d80f28357 0x193c46e40f3916a 0x110c4a0414b8296 0x2a4451d8a2c874f)) (q (w 0xee60e18030875f 0x85a1e1c2c11155 0x43c64b42179332 0x70e0e18288821f) (w 0xf2645586351041 0xd241e481c30fa5 0xd261e1897c8387 0x22ac15d81c30e8a))) (q (q (w 0x7ee0fd80308793 0x18d41238403189d 0xf2e0ae81b4848f 0xbaa04bcb83012d) (w 0xd92175c5090c6a 0x19c440586d115c2 0xf7659a85591576 0x2fa071c0e3006d)) (q (w 0x2fe34c8413188e 0xd6a1f1c68b004d 0xf96517820d17f6 0x23f446d84f30089) (w 0x4a452b43e78d9a 0xe9a094c4f30cca 0x133401943e9901a 0x1f4c1e040338e72)))) (q (q (q (w 0xfb635a87390783 0x2d221a0c3410061 0x209443785850afe 0x1fdc3fd8b010462) (w 0xbfc27986648463 0x7de0fb803087eb 0xa3c5ca841f0cbd 0x16ec39e8b1b0c42)) (q (w 0x16ec582892e851f 0x1a1c16e43fb84a6 0xfea16ec5450536 0x2e5439e8621070a) (w 0x178c14943fb9242 0x44f989210672 0xa3c1d082a88527 0x1a1c1fd89210b76))) (q (q (w 0x188435d82930e46 0x60c59a428f8e7a 0x13bc65f429389e6 0x16cc4fe42a98be6) (w 0x5dc45643fb8b52 0x22b20bbc38911ea 0x221a0c0c6250302 0xe26444888f0532)) (q (w 0x636439818d1115 0x6260c4818f1159 0xb5c0c7c5191001 0x26bc1b782d7960e) (w 0x2a941b7889b095a 0x2b5c4e843fd88ce 0x226a200c46706de 0xdba16cc03105b2))))) (q (q (q (q (w 0x12cc49844039546 0x10061b784010806 0xe341d980b513a1 0x24c423385cd1446) (w 0x205420087e70532 0x226a05ac36f07fa 0xb5e2d2836f05ae 0xc428c82c11215)) (q (w 0x444d88190b62 0x1643f282d71262 0x6d202cc5a506de 0x226c5ab80bb0192) (w 0x13ac366836f035e 0x200c05a881d0fce 0x119c1ba8c610776 0x24c202cc5a500b2))) (q (q (w 0x16449c82d70b3a 0x63a02cc36f08ce 0x119c2e68933059a 0x6c20c7c36f1136) (w 0x63e0c7836f0906 0x288c0c780810719 0xdbc23385cd1136 0xbcc0f4408180b2)) (q (w 0x13ac548844d08ea 0x11d4064889a831f 0x1b0c4248a91031e 0x1a5c35381af09d6) (w 0x24d42f782d88193 0x31841ba8467031f 0x32404089af06de 0x207463083770fce)))) (q (q (q (w 0x2044d78059016a 0x20416940c986de 0x6c627982b2835f 0x242c2f880830cc9) (w 0x6b42e8856b0aea 0x119c0d781b1160e 0xdbc0648c6106ea 0x2044d780b5103a)) (q (w 0x1b0c424889b1476 0x26bc1b786a700b2 0xdd4233818f0102 0x2044d7836f18c2) (w 0x16434a818e80b3 0x31841b78081135e 0x13a402cc37508ce 0x177401840819006))) (q (q (w 0x20600b80808107 0x1fa05ac0011079 0x221401b407f896a 0x6260c4818c8193) (w 0x56a0c6c1bd006d 0x35c01b415b8d7a 0x63e34c8aae81af 0x6aa0d6c33904cd)) (q (w 0x28a401b41ab8d32 0x6c66058036835f 0x9c20dec50904b1 0x21401b41e98d32) (w 0x96634a8332810b 0xbc2126c5ab0499 0x16c43d3426788d6 0xace0eb85e884e3))))))) (q (q (q (q (q (w 0xeba0a8c6af02a1 0x147407542cd8d32 0x81e34c820681d7 0xc2a11ac235006d) (w 0x1aac08a42d386aa 0x1e637f8078822b 0xc216bc5db0061 0x9b4018426984d2)) (q (w 0x69e0d3803084db 0xc212fc25f0061 0x9d4018427384e6 0xb662e8803084eb) (w 0xc2178c5c10061 0x1714018430b8bae 0xdbe2e580308667 0xc213bc2770061))) (q (q (w 0x984018426384c6 0x1c6038803084c3 0xc2036c06d0061 0x1ac018406780ce) (w 0x7060e0803080d7 0xc20edc1db0061 0x77c01841dd83ba 0x6fe0df803083bf)) (q (w 0xc20e2c1c50061 0x7cc018406f80de 0x7c60f8803083e7 0xda2018c1f50061) (w 0xee42bb41f58a92 0x20c03883cc86d3 0xebe16c8368871b 0x188410783710b31)))) (q (q (q (w 0xccc402837508ce 0x1ad43c5420f88ce 0xf3635d820e86e3 0xeba1fec2bb1035) (w 0xdd402c8467077e 0xf34402405987fa 0xefe264812286eb 0x1f636c831b00f9)) (q (w 0x8321e6c001115d 0x2e6a1fec26d04c6 0x223a200c88f134e 0x10044e244038882) (w 0x183c5178ac68803 0x175403d8a190a26 0xe5449880f116c2 0x184c122407b946a))) (q (q (w 0x28e13080a2848b 0x27ca202c3b90695 0xb144564407895e 0xe940ef84568813) (w 0x102e13b81fa874b 0xbc42b681c5020d 0x10465708bc8820f 0x6d220ac2c913e5)) (q (w 0x7da20bc15d0772 0x1b2220dc1fb146e 0x16a43fa441d923e 0x49c0498058883f) (w 0x24e0b3816b024a 0x4962f983eb0705 0x102a093c2d706e1 0xb24456416780da))))) (q (w 0x8941fb815486e3 0x1b5c30084450e02 0x34009808082ab 0xe0e0d384d68103) (w 0xe9604186210749 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,67),(3,9076816011044274528403),(4,1823994134176776196),(7,119860593524869),(8,16174981321),(10,119860593524871),(12,119860593524883),(13,106114818875444),(14,9408979025201693687970),(15,1121506265894813760),(19,103366039601204),(20,567635518703615654761033194116099912826885),(22,9187564022331298013341),(24,8560081975006121230376),(25,77078208478886550144565408),(26,8560063959507563290756),(27,8322211925),(28,8560307180278673342613),(29,16979255381),(31,959364588171845684),(32,6916616149398410117705336598773838),(33,1139533865390080096),(34,4686022487209253527581),(39,126457260597391),(44,9798992004),(45,14647043593583743614985),(47,109960826789897),(50,1017935025579524260),(51,79723788034088),(52,99136086640974748669124625),(53,110510113611816),(54,79723788017704),(55,110510113595432),(56,110510650499112),(58,38388006922706997792481311),(59,77380661380308926490812592),(60,5132046386948660105942762339450932),(61,4605441480993011562074790314869793722334437401),(62,1153060607526183069),(63,139104932667416),(64,1335420),(65,132506789158952),(66,4685864854623413837849),(67,1135030266232430748),(68,15200585535083281694728),(72,314470925933311842184455307286),(73,4503165401215386987793049950797956),(74,35666890756857257301090326),(75,1080973871396167761),(76,13422362677),(79,14362001461),(80,279805582297442755326731616278),(81,62870599701049876713406504),(83,4685909891720541642780),(84,572010484829167689),(85,9445746381769193807924),(88,3791284592382675540214807494145994126824554516),(89,67102504287595721525436558),(90,1157562001888428096),(91,9445818463007429746864),(92,968361341596360756),(94,15089819494548301324294),(95,4237311747681774469810101278292298413587349508),(97,116558701961237),(99,462803294968578417748619403379960862801945),(100,1531271707766267929),(101,1148557006152826904),(104,15717068780756244143063044),(105,314474553079777631738218061849),(106,1080950232232017972),(107,4685909891720541372436),(108,1117009819066105908),(109,86321663090740),(110,117108525670452),(111,117107988668468),(113,12544308441011423191108),(115,106115556941876),(116,9335137989766461898914),(117,1062190941012775680964485652501),(121,911196409776374506444713959448),(122,14093884498193834369118),(124,1787976885251268612),(125,77380661164097658315481140),(126,1148535560240545856),(127,38387564200849227957665823),(128,314474553079777631738687881296),(131,127007888285736),(132,54504919637412299927881258994663759942),(133,77380661294719090073788573),(134,77078208348279410292686993),(135,21103888044654108532797328184368693268),(136,136902150586440),(137,131954348261448),(138,38387453493360439626801177),(140,136355548889113),(141,77077913376038258994585776),(144,2804229396311583113222),(146,63144982739655388234294234751724757062),(147,140204444622888),(148,517287686287229437464043646337152354467869),(149,9150598488138068492316),(150,9445881516150320775343),(151,32039670540121858879045636),(152,106390084321065883868045337),(153,74357129229057803783684231),(154,1531277205459083284),(156,172884214037704915515739414656665107464221),(157,1148557008704381135),(160,139102516093015),(162,37782068079683264107937804),(163,66527433515093),(164,12987210442765882810399),(165,1135023664799686749),(166,1022571721710216170903888797710),(167,103365099290645),(168,124825760307802113252712527),(169,9335174030108284944436),(170,633902378470275652668515172404),(171,465523892308099012833420471533647876530185),(172,37783212016542351700230176),(173,9445881515601102069975),(174,12013690932),(175,113945944480637461352546351),(176,140204444549345),(177,1126035162276708530),(178,477898356109135971996419629198),(179,8892375568811239186472),(180,15938549880221713530900),(187,123155906043937),(192,123155771826209),(196,123154966519841),(198,4685909891720541683777),(199,1531292598890307652),(200,103915459944500),(201,4612122919273859915805),(204,8892344059557907259444),(209,1315079681447624741),(210,12986944727637813633041),(211,95118829191208),(212,14093884498193632993367),(213,1711436583985127484),(214,1148550409084174511),(215,69824827531295),(216,4685864854623078293529),(217,103366039732276),(218,97867541938228),(219,106115557187636),(220,1315075283132653572),(221,106115557072948),(222,9408979023553701093428),(223,11611185192),(224,90718635196456),(225,9445872513348574822452),(226,11074052136),(227,1693419988264484949),(228,11611185204),(229,633902378359595187678180262094),(230,11074052148),(231,1044959371853865012),(236,9445746381770133381279),(237,96218475716648),(238,127005338427432),(239,127004801294376),(240,29319661241973535297241117),(241,126455515504774),(242,1080990362527146008),(243,1843241),(244,12544348973407935283220),(245,116558702747783),(246,111225787599515054718165033),(247,103365100077108),(248,792724804889280552),(249,1044931881714614312),(250,9408807868623033196694),(251,1044926384022028328),(252,12550823988),(253,1044931881580167208),(255,7379269648765816537155),(257,103916399468596),(258,139100905775156),(259,114860497212371975625351241),(260,851275997957562420),(261,9445818439363969941556),(262,102266259734690),(263,74357460959660969791832104),(264,63145794036039534116643755205296193581),(265,500914421684389411279827512961182669799440),(267,77378373754334913722835089),(268,103363288014900),(269,1153060604707446836),(272,126456656355462),(274,1139514621251829812),(275,1693421087977554024),(276,1044952224156123188),(278,124807187562548),(279,124805576818740),(280,3824750685263518220610074022817959383415562279),(281,65969835572562788519445135619644628998),(282,314468810091766587698415312928),(284,8855513638850856026253),(290,111225344855152483705151561),(291,1148557006959288372),(294,13577312601638340780073),(295,846758102799622196),(296,869298640253255708),(297,132506655056079),(298,77075441242078467832651828),(300,4686036011203483730014),(301,1080943078694789144),(302,1080949679992774677),(303,106114751782952),(304,97318524297256),(305,132503030849576),(306,5192923322692747408753945948192913),(307,72544109484058575287402548),(308,106114751766568),(309,9445602249538486280244),(310,132503030833192),(311,77380107761773794539503632),(312,15237474527328594370601),(313,106114751537192),(314,132504104607784),(315,132503030603816),(316,6936714437379219685400),(317,76171182117836390177013924),(318,76171182140342291471171636),(321,16980385985),(322,132506654974153),(324,135802303840308),(325,123709487513653),(326,123709487513624),(327,9408924972110694588512),(328,139095066451992),(329,309521886338924833163572387865),(331,8191291231262276173935),(332,123703179010133),(333,9408884439714182652111),(334,138555176222816),(335,9113736524087724113972),(336,103364630306868),(337,139102516387892),(338,1139534415145148503),(339,127557644099636),(340,2576175539736601690325922725101645),(342,1080973869852729368),(344,9187564032779208327252),(345,3837386691975114801159),(358,15385147566806989971524),(360,981897982155620454),(361,5213094309532466412485082046595124),(362,314468809833471633322033012780),(363,136905372803112),(364,16175145000),(365,262474421304676026416498253830),(366,77077913376038259464462529),(367,63140865388218693927560816063139905564),(368,8855504620655411175476),(369,29319919527919614054105110),(370,29319919505397767626555414),(371,117110606028852),(372,77380587498735597725696160),(373,1139543210366345268),(374,15385021453371428806681),(375,905329086271479872),(376,15638257704),(378,1017926228882333748),(379,871568124268118714406713032728),(382,959348643239198744),(384,38388006967742993730805780),(385,1720444884832075841),(386,137999716352052),(387,9408979006508989161634),(389,15638011944),(390,9335174003719872446516),(391,9445872497402972487837),(392,959370085729984564),(393,9298118361792853803060),(394,1724930340168450070),(395,12987079838375883300889),(398,132506654711860),(399,116556286443604),(400,127007083233413),(401,14362288214),(405,9445818460806594298020),(406,124825944833793494264635430),(409,132506789404712),(410,139650862661657),(414,1148522919883980959),(416,140204444229672),(418,9408947487359112798260),(419,1044942876696543284),(420,14362869846),(421,959372834509135924),(422,140204444549313),(434,108203214796074095909396553),(435,13872514559911377379401),(436,1044959371517657128),(437,14093884498193834369086),(438,9150242665829321605160),(439,128108608430120),(440,15033376864),(441,1148557009375387855),(442,8523053361275547402280),(446,131948912115776),(447,14228070484),(449,77076142303923308432097320),(450,1153061708313092311),(452,9150598488138068394000),(453,990910129816895621),(454,8892235975917911023656),(456,76473450376138058185850932),(459,77682560721752317327098006),(463,309519165997544756919495245870),(464,9408884439714182586569),(465,116561118134297),(466,9408924972109150609448),(467,12987016787981905403921),(469,38387453493361539474391071),(470,136353803845657),(471,1085491768163991592),(472,1035941177416278150),(474,12544222866020157857817),(476,11073388584),(477,1139543212446990500),(479,10404337488229109555218),(480,140754200477749),(481,14362001473),(482,12987079838376689000521),(484,139104932773974),(485,90169886793780),(486,16710942744),(487,1540298698364862486),(488,15053020595190753755202),(490,136347294294101),(492,1148550411634614491),(493,2353039319605706712966174352154692),(494,11419297443524188041315924698673707894680303550496),(495,21104030014093391959346481738845511724),(496,9408974489714014150812),(497,138001326964788),(498,5192928283521803565767378060279970),(499,74959230689865670297845857),(500,15348200029416728010769),(502,140204444229685),(503,14020088513050675093573),(504,9408852905718483009695),(505,136903492550680),(506,14020088505352818434077),(508,77077913330993465621053602),(509,1117019159009239113),(510,1085469776657268776),(512,6653244428708837631189820144926745),(513,9150233644884560584777),(514,959372834038513704),(515,1008924527520841824),(516,15033172009),(518,6896306499370610955911931900362758),(519,37782326446705681499455508),(520,124827752619216317428064354),(521,14020088508101261893661),(522,136354475016217),(523,81373725884456),(524,14020088509750999482428),(525,8560325168284608544808),(526,140754200477736),(527,2576175540341064595613143198580774),(529,77380661434359819607441570),(533,38388006895683748143300637),(536,12986944728737727979552),(539,12986944719391476154397),(546,1153061709319610556),(548,1035937873579024408),(554,1080987069898621072),(561,188022797295635),(563,131951194325124),(564,140204713058492),(565,1966243),(570,1531274456545656852),(573,287231408959917638049996210196),(580,126455515504777),(582,1540282755446259734),(585,262470492295739760873408970758),(586,3449191),(589,1139547059529613432),(609,1135012671898640540),(611,131956831363177),(613,15385147571205036466236),(617,1080990362527146057),(618,1157564208629350464),(619,1148524020670759033),(620,14020097521897922011165),(622,35062427847049946270531604),(637,13024261573393068515350),(641,210015244632123),(642,9335169515514951745656),(665,309521584181288440345229762577),(669,1035913683048079393),(672,9150589481488032718968),(682,42374132432687432042625728914939805858),(687,123158187999257),(704,1711436585126027349),(710,13208364209916567166983),(711,628946386297930151885222052014),(712,1076488417469587590),(713,70617752574672206731010799249809571906),(714,279805582297442758076450619465),(718,17114800369),(726,9150598488138068787264),(727,138551351017497),(730,138555177050236),(732,132506990731428),(735,36574286151886229029330966),(752,1139547611097366728),(758,4685981958111276752969),(763,1080973871396036632),(772,131957436235919),(774,1135039063399170220),(778,132504910110884),(781,623991300413729154540505931863),(782,9408924951215812640820),(785,869298643609600052),(786,85768417058849),(794,139101174472756),(804,138552828133500),(809,7121303503895436451997),(813,9408956492909435781240),(814,1135039063399170237),(817,1121531563320606913),(818,1711436585126035516),(822,1693419988130267223),(828,119861063303365),(832,9335174033410109538517),(872,37783470270965980770877486),(888,99136086636478846428848196),(889,1116978477548609557),(891,29319845709414273399390228),(897,99136086609449551411879943),(903,462804790350056340991316879557594156417028),(909,1540300897388240927),(911,127558517137613),(915,1153061708313116862),(916,9445872513898264404125),(923,1153061705090981983),(940,287233222348656069942127566868),(942,12885237784),(945,129660319644891343849947155),(946,12885336088),(949,9408965501208202059935),(954,279805884528888644087987830792),(955,3350797),(956,3547409),(959,1315075283132653581),(962,6442786840),(966,3547417),(969,3547421),(970,12618036865013211799574),(972,3252517),(975,14794766178158820032578),(976,14942340130748496445506),(977,900805693085909013),(978,1819512527466643500),(980,126035128804232467466305562),(981,1153027619224346784),(984,257520848017045989605989679112),(987,12885426217),(988,26297162157932335048474646),(989,3547447),(990,74357830281905344559308966),(994,9445881518899099844731),(996,3579082729299630366751),(998,14093884496543895789647),(1004,1720444884026662943),(1005,15385147574503101579341),(1007,14610298737421724516418),(1013,314474553264218049226603929629),(1016,1153027620096827559),(1033,3514721),(1046,124825428261900238379884582),(1052,3481969),(1055,124826092412252981700476978),(1056,36574286151890077655572502),(1061,4686036011203080978492),(1065,1153061709319733421),(1074,279807698323500492044639010848),(1082,1080990367828746281),(1084,124825944802264998271008806),(1088,574472488588427835350440443989),(1100,14647097636781151133702),(1105,115457101809203891151839319),(1119,1144031963700273247),(1136,1080990367828877417),(1148,12987503185538090344480),(1154,9408852905719624155286),(1158,314473646385412920766806753312),(1165,117106042126360),(1167,16712015912),(1169,136352327729177),(1173,111225344864159682557190192),(1182,1139534964834541732),(1210,74357498236005668642668679),(1218,119687567288493311217205314),(1223,99136086609449551411879953),(1224,77380587498732848208527522),(1229,4685981958111478079561),(1230,123314603042287727034376258),(1232,1139540462862303411),(1234,2454463750954141672455091758825489),(1235,9150485859658302169097),(1236,10603913239),(1237,68626588210679803741823939762308300822),(1239,1116972980930379896),(1240,1153060609002856636),(1242,17046683701),(1243,314474553264218049228617269280),(1262,1035945576267300947),(1281,16107044917),(1284,140204713124072),(1294,8855473093258928529472),(1295,12618036870511105556559),(1296,14020097521899197399100),(1303,1148524020670759074),(1306,3383639),(1308,1720444885033295903),(1309,3416445),(1310,3121505),(1312,702640713216827416),(1314,1153060609606951132),(1317,3383679),(1318,702630267588354072),(1319,1153027620231053345),(1321,1148557009912430812),(1322,77379554359468629844836509),(1324,1157562001754161216),(1326,869299742987010207),(1327,1035941177416278183),(1331,136902687227928),(1332,136894835392536),(1333,65976335400984),(1339,9150310206077084893214),(1340,1157565308677881920),(1341,1157562001888608320),(1345,16643981365),(1346,3137889),(1348,314473646385412919117069566022),(1349,111225640025578959729721392),(1350,1157494381789249600),(1352,3416405),(1355,292183169190877664491053039648),(1356,3449173),(1359,4686035998008136040479),(1360,15790975944126792171580),(1365,14020088509750529646652),(1372,13577312605488242360365),(1373,309520072655047512638869700640),(1378,9408852893621573304462),(1380,12885336089),(1383,15033172033),(1384,3514709),(1386,1134960438653132824),(1388,12885426229),(1390,136905708413121),(1391,954875284611965065),(1392,3383655),(1393,2535563671855448907461402672087084),(1398,74357129229057799958372487),(1400,72846562326919316090921136),(1407,869283249305419806),(1408,3514711),(1410,9445818464106941358256),(1416,3449175),(1418,869264005636980760),(1419,3449161),(1422,119688268305299409180672066),(1425,12987016787981905764384),(1429,7121298999746992775313),(1431,262470492258846274375257702404),(1434,309521886338924839761984585760),(1436,11990861078954968186946),(1438,309521886338924840862301519904),(1443,116561118134325),(1445,1148555905367113890),(1446,3514697),(1447,9445602257235269116061),(1450,9445602263832338882705),(1451,574472488588319747308102787092),(1454,9076816018191838306482),(1460,279807093712985204193264795680),(1462,869298643609600157),(1464,77379554359460933129224351),(1468,38388006841633956014825497),(1471,1139547611433074881),(1472,2109568691251538281200733216997384),(1474,1139548159443697837),(1476,864776896871931929),(1479,2352987320683521356116354364768264),(1481,77078097884006443927306402),(1484,77378373745327714468077713),(1486,38388006841633956014825492),(1488,869283245211238424),(1489,12544348966810663755796),(1492,15033172021),(1495,12581147876616525348872),(1496,869299194304921649),(1497,292188911588520833979833827348),(1499,1135026966690889852),(1502,314470925933311840535187865622),(1509,287233222348656069942127542292),(1510,12987079838376621506589),(1511,9445818464106471563440),(1512,12987016787981905371153),(1516,9076843046387410083975),(1519,138552693170293),(1523,8855473099851636269140),(1524,8855401035659521876039),(1528,9150337241971252297848),(1536,886400735498763035596462563366),(1538,9445881521099733713007),(1543,16643981353),(1546,140754200477937),(1547,136905371926552),(1549,14093884498194169970750),(1554,17046683769),(1568,16912449657),(1569,1572985),(1570,567521727064997912),(1571,14020088509750529450013),(1572,9408965508355497582782),(1574,9150553421901131186296),(1580,12885893144),(1582,990910129817288852),(1588,14020376746176210174044),(1594,314474553190431071832119705631),(1598,122408425186410819356295234),(1599,119688342092277903713206338),(1624,12987016787982040137801),(1631,2576175539736601708340871393149008),(1638,124255820685381),(1641,299617157098894243277373513760),(1648,15089778950056423038980),(1654,279807698175895011507852148768),(1661,135805256892580),(1684,1148557007496159389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12410681a703f5 0x1dc25f43eb83b6 0xccc1c28b05176e 0xfde32482750c42) (w 0x102e1ad838303dd 0x6cc34584810e09 0xeea210c63503de 0x7743de44258d0e)) (q (w 0x6402c44278666 0x13e4007c00f002a 0xa0c4bd40158a02 0x1e44d883ba8033) (w 0x1b9404082d90772 0xb641dc857a80f3 0x1ca040c6790bfa 0x67c07d40738056))) (q (q (w 0xeee1f581f2833f 0x46c5828447001d 0x18841ec833304ea 0x29411c809c87b3) (w 0x183c3048a8b0496 0x181c0df8574813b 0x87c11181fa814b 0x88e03381f0843f)) (q (w 0x7c20a6c6130299 0x4c02c42398772 0x108a006c017001a 0x135c1ae4013802a) (w 0xb2458a401784d2 0x9a412f825487d7 0x108e19d819506b2 0xd8a214c6c1097d)))) (q (q (q (w 0x1cfc0ce80e7002e 0x10d61418c40802f 0x1c8408285911209 0x1a440ae81eb0072) (w 0x6cc11681ef0d16 0x1f1221dc5370d7a 0xbcc0dd86ef09ae 0x10ec345876a8897)) (q (w 0x13dc1dc844b0366 0x1b0c4248a3b112a 0xaf400b86970d4e 0x14dc470873f086a) (w 0x10d662184290d7a 0x10d21f8c00d07e1 0x1cc0f844358592 0xd6c20581eb0442))) (q (q (w 0x5c0dd81a7033e 0xaf462182750e7e 0x14dc006843507f2 0x312200bcc430852) (w 0x97c4958b4b0c1e 0x1ce1ac824b04d2 0xc8a00bc01706fd 0x5c47083f9828e)) (q (w 0x51c16484488853 0xd0c214863b01fa 0x55a00bcc43002e 0x54437883bd07de) (w 0x51e51a8395087a 0x199200bc01706fd 0x2c740d587df0be6 0xf1c10f860c82a3))))) (q (q (q (q (w 0xc2c1b485750702 0x2aac0f441578772 0x7a62758a911476 0x3a1c0c2c30b59) (w 0x1ccc183815b088a 0x9cc595415b88d6 0x10a614c8322860f 0x55a21ac63502b5)) (q (w 0x10ee1dc80e7045a 0x1116139807103f5 0x290443986a71349 0x1a5c0a582c90897) (w 0x10d421d844506e2 0xecc089830b0772 0x44e62182bd002e 0x44a211c0e70845))) (q (q (w 0x44e00b84ab098e 0x44e08984c707f1 0x6741b0825f14a9 0x44e089837e86c3) (w 0x7ec0f9806b03c5 0xe0c13a8083035a 0xe0e39e827506b6 0x3c22785430341)) (q (w 0x4b4582865f179e 0x187431183e10c52 0x39c31a873d00ee 0x20c13a838300ef) (w 0x5c6218113057a 0xb740074017801a 0x20e310873d070a 0x15dc01c83ff04f9)))) (q (q (q (w 0x15b417883b90aea 0x5541c2800e8227 0x6d20aac3730e5e 0x109c01c820d03f2) (w 0x342b6831d0772 0x7e40d9427d8666 0x1ac037837485bb 0x17c41bb82cc86e7)) (q (w 0x8340038374859b 0xa1419084270742 0x1c2c2b6831d0772 0x1e1d283330d76) (w 0xe41ff82e103dd 0xbc41dc85750aee 0xaf462182858ada 0xfac6214321802e))) (q (q (w 0x55a1bac2bd0e16 0xc841ba86e50ada 0xccc582808282af 0x20e13a873d0c42) (w 0x5c15e8c4302ae 0x87c0ae83728643 0x15dc1ff860d0036 0xdbc2b683b90aea)) (q (w 0x5c15e81568037 0x102c05d813482af 0x2aec40682f31522 0x10bc2f884eb0ab2) (w 0x46c32c816f07ee 0xa3c30e81bd01fa 0x9d439e86210666 0xd0c19081570c76)))))) (q (q (q (q (q (w 0x1aec00686c11886 0x3f615e8697002e 0x1aec398813b0025 0x12ac08940138a6e) (w 0x5c15e80fd0026 0x3f43608381001a 0x34003827c8027 0xaf400b80130d76)) (q (w 0xf6425582848027 0x3f4009873f0852 0x922009c017057a 0x77419f808f04c2) (w 0xffc32e40178c5e 0x4e009837e811f 0x4a07ec3990e05 0x33342c04013858e))) (q (q (w 0x46e51d8a91031e 0x93a09dc22d0071 0x7e45ae415781aa 0x55e0738156831f) (w 0x6f6143845f107d 0x11a40aa86290449 0x40c09941558d7a 0x19c03684668267)) (q (w 0x89602884a283bb 0xb64018424994be 0x135c2aa40318772 0x93e006826904be) (w 0xec452f804b0471 0x92402382388097 0x1caa143c04b0946 0x21cc036833b013a)))) (q (q (q (w 0x22540e5853306aa 0x704211830503de 0xbf420b8467020a 0x93c02584a3050e) (w 0x238400984650d7a 0x22bc351870b162a 0x229c45a88ad087a 0x115414b406d801a)) (q (w 0x8e412582731256 0x128c028804d008e 0x4c23286bd0752 0x21c1c5404d91c2) (w 0x105c23381c10696 0x22b4036804d05fa 0x22d445380cb0026 0x1a8c361884f1072))) (q (q (w 0xaf458a8695115e 0x1294470870b1886 0x4c25382c90026 0xc2c0e281fa809b) (w 0x188c039405180de 0x5cc44b833b002e 0x13cc225855902de 0x204c45a843d112a)) (q (w 0x1b0c427883910a2 0x1c2c58a86950d4e 0x13425382bd114e 0x22b4202800d0026) (w 0x5e15e801318b2 0x5a036c4f31645 0x77c4ba40178592 0x58c0ae820f00e7))))) (q (q (q (q (w 0xa6c2bb86790dba 0x169408383b90ada 0x13415e84a5002e 0x4c23286bd0e16) (w 0x189c12481f0802f 0x1a2c02c872100ce 0xd2c0d981a101be 0x69c10582e70816)) (q (w 0x9d439e8b930376 0x4423286bd1886 0x3400982bd002e 0xcec0dd835a809b) (w 0x310c13a873d1726 0xaf400b86bd009a 0x20c62c404d801a 0x129402682c9002e))) (q (q (w 0x317200bc2c70026 0x91c621404d8cf2 0x5c2a2853f001e 0x2252041c2bd1882) (w 0x1a9c6698173080a 0x152428988b5112e 0xaf400b80830d2a 0x2041648c430026)) (q (w 0x5c2a2853f001e 0xdc2040c2bd0026 0xb1c04080170a6e 0x4c25388a6802f) (w 0x191a00bc2c9002e 0x20619387111762 0x3a041c1ff133d 0x1964343862b0e3e)))) (q (q (q (w 0x16a445340878cc2 0xbc42ba409d915e 0x25fc275898a8197 0x17ec043410592f6) (w 0x12842164087948a 0x8f422a854702d6 0xd7c132800f0476 0x65438483370c0a)) (q (w 0x3418d807d061e 0x1ae43a283c0801f 0x22a203ec2b715b2 0x68615d816b95aa) (w 0x1861de80610425 0x1f425481a11751 0x686304872680fb 0x21a0d3c7390839))) (q (q (w 0x9d452282d90db2 0x21e00684d501d2 0x1f6145807d1505 0x1412074ca4d1151) (w 0x21c16c85fb016e 0x21e1a184d504ea 0x28ba05bca910e1d 0x3410641c1801a)) (q (w 0x72e0068a5c838b 0x8220ffc00d169d 0x343114209801a 0x8360068b6c8417) (w 0x2dc2107c00d16a9 0x344c84239801a 0x42e006810a8477 0x95211ec00d1731))))))) (q (q (q (q (q (q (w 0x341744247801a 0x2ae00680aa8493 0x592127c00d0679 0x341694165801a) (w 0x996006865284ab 0xb2086c00d0219 0x34135402d801a 0x3ee00680fa84d7)) (q (w 0xe420ccc00d0331 0x3400e4287801a 0xce0068032803b 0xf9210bc00d042d) (w 0x34049428b801a 0xa3e00683608127 0xff203bc00d00ed 0x341dd4297801a))) (q (q (w 0x67e006819e8537 0x552003c00d000d 0x14941d5400d801a 0xb4e0e5835c82ab) (w 0x10f4291808b0299 0x1f3454283c48117 0x1ae43a2841c829b 0x148428b859285d3)) (q (w 0x43e08783791022 0x7fc0ca826905a5 0xadc1748ad8832b 0xaec45442d39506) (w 0xe640eb841e85d3 0x17d402082d50466 0x32fc0a6851718fe 0x1aa436681010552)))) (q (q (q (w 0x22bc04e88b90c22 0x10f404182bb1162 0x425482e90d3a 0x2a0c03e8a030132) (w 0x15c5c0407d85a6 0x2ea202bc39901da 0x26d454184ad00fa 0x1564087847a80fb)) (q (w 0x2ebc23a4083887a 0x1f615c807c81db 0x2a0c56486b9034d 0x69c3b2410f80fa) (w 0x1f454186b9021e 0x43e1258b6880fb 0x203203ec2b900f9 0x12bc03e41d783d2))) (q (q (w 0x163c56f407d9506 0x17fc0df81fb0af6 0x2b620dfc20104da 0x2a0c03e86b915ba) (w 0x7cc24481fa80fb 0x1f615b807c8467 0x92e0ca8265051d 0x223c4d3817f022d)) (q (w 0xe6c2958a8884cb 0x32e2b680ca84db 0xd5c12f83510475 0x21e04389888477) (w 0x13cc26c8a3d1961 0x65412f820c85a7 0x132c406419583fe 0x7fe21e85530b2a))))) (q (q (q (q (w 0xe542d882710111 0x20b2031c43f00c6 0x72c04940898b62 0x13cc0c98a968127) (w 0x2ef44fe4193830e 0x7ec0f882f103a2 0x70613481c0841b 0x476294811d0f51)) (q (w 0x5b2046c08d02c9 0x9a430641658482 0x2cd2187c1fb0aea 0xc8634d82ff09e6) (w 0x2332199c2bb0799 0x236446a88df1336 0x234416989ba866f 0x25e2169c9e313d2))) (q (q (w 0xcf64c389811336 0xcfe47f80f10141 0x280450a81ff1391 0xcdc17f84f30856) (w 0x2a0c000807d05a6 0x10f419041ff8d36 0x1b344f188d11376 0x27a44f382d30a3a)) (q (w 0x7fc30d8a1285a7 0xb4c54180010a3a 0xa420ffc9b500fa 0x1f41e4899b0576) (w 0x26d404c8a031506 0xa4645f833e8133 0xb4a04cc0991751 0xb4e46888ab0306)))) (q (q (q (w 0x22ea0ffc09903fd 0x22d445383219336 0xcdc0ff81830a76 0x2a0c000807d05a6) (w 0x263204ccba90132 0x23e400e41ff867a 0x2844d585131016 0xe5436b872d0d6a)) (q (w 0x1f404f401d8b52 0xfb415d8764813f 0x29aa04cc0991506 0xaec01b80a18766) (w 0x3382169c099013e 0x10e44ce8025042a 0x13740a2840f0886 0xbfc34d80cd03c2))) (q (q (w 0xaec4588a6709e6 0x141d98a8306fa 0x27c1698099056e 0xc3c78122804b) (w 0x1dfc0dc879f0286 0x104c62387990be6 0x287c0a881ab07ea 0x1e4c56887f710c2)) (q (w 0x5a409a81e9081e 0x1a6c050845b019a 0xf3445884f305fe 0x5cc1be82b91506) (w 0x140128183030e 0xb4c04f80990766 0x9615d88948007 0x62001cba90006)))))) (q (q (q (q (q (w 0xa0c4c340998966 0xf2401d80988143 0x2a0c2a7807d053a 0x3362598a828133) (w 0x2b1429e833b0341 0x26d2091c0e51352 0x2f2c22d8123173a 0x33407488a90186)) (q (w 0xf340008751114e 0x1a6c03e88ab1506 0xc15d809905fe 0x3004155836a8133) (w 0x18443578ae11496 0xadc04c8ad88187 0xc25b8a828133 0x279a001c0250132))) (q (q (w 0x13ec1ad40258792 0x23dc11d80f1062e 0x28040ca82490a3a 0xc6c2838d290e8a) (w 0x27fc1e68981087a 0x9400089eb137e 0x17b42978afe8133 0x296418d85070492)) (q (w 0x336012899b053a 0x66c36580971219 0x1d14124870502de 0x271c28e831b0a0e) (w 0x33601280cd137a 0x9240ca816f0521 0x29ec4e4831b0a0e 0x3344fb8a1b1176)))) (q (q (q (w 0x25fa066c099004a 0x9400080cd03fe 0x19041278c04819b 0x26ac0bc883311d2) (w 0xe5421e86b5003a 0x17c445080f70dae 0x28742838a5310a6 0xd044bf89791316)) (q (w 0x404c80cd14f2 0x1f454180250006 0xdc1748a83096a 0x7603e8a83004a) (w 0x2a0c00e82cf0799 0x336167801c8133 0x22e44cd8d291175 0x26406688ad114e))) (q (q (w 0x1f454180250006 0x2a0c25a801d0f6e 0x26416288a88133 0x2a0c0128037003a) (w 0x3c4172401d80fa 0x8f447d816f012e 0x1d1418d81950492 0x1b6c50a851d058a)) (q (w 0x141c3a287291a52 0x284c4e983b3072a 0xdf44f88987116a 0xc000801d13f6) (w 0x1f45418025006e 0xadc00c401d856e 0xdc00e85b50966 0x66541807d004a))))) (q (q (q (q (w 0x190408483ef1671 0xe5430886cd0de2 0x17b429585270b52 0x7641987cf10ae) (w 0x1be037806b00b1 0x42a04cc3411429 0x33645088970e72 0x22ec35a81a71141)) (q (w 0x4457899b01e3 0x11bc5418a6b056e 0x1f415d88ad1156 0x12cc15d88b50572) (w 0xa5420c41099506 0x22643fb82b31476 0x1a6c07c8bcb0922 0x2614357845b072a))) (q (q (w 0xf6c2ca837906f6 0x10f427585a908b6 0x229c45488b1079a 0xaec00288ad1156) (w 0x6434d8a8300fa 0xe7405b40f98212 0x40454488690872 0x9b40d480c1019e)) (q (w 0x1b3430883010a3a 0xf3407884eb08b6 0x22ac08488a91162 0x641d9800500fa) (w 0xaec45682b91506 0x6650182b701f2 0x92a05bc10905d1 0x30644b88a10ea2)))) (q (q (q (w 0x22840d783411175 0x6405b809f0182 0xe15d8a830006 0xadc00181e70031) (w 0x8e410082328007 0xc9c527401983b2 0x2de2128a44813f 0x3052060c3331505)) (q (w 0x27c3f540cf8d02 0x225406788b90856 0xb5c4508275005a 0x22ac28e8a830006) (w 0x2282016c07d0576 0xaec0018a830e9e 0x1abc45488bb005a 0x1f415d88ab0182))) (q (q (w 0x28e406788b8805b 0x26a42468b0110de 0xc16b88a10e9e 0x2a0c45d851d112e) (w 0xe5403e82bb1156 0x22ac45483cd005a 0xadc541807d0576 0x2a0c001859d0572)) (q (w 0xaec00888a6805b 0x4445a3802d0006 0xb454180030c76 0xaec25988ac805b) (w 0xb6174802d1506 0xaec45580a91175 0x2a0c2ce802d00fa 0x8c43dc409f8006)))))))) (q (q (q (q (q (q (q (w 0xa0429783310e36 0x8e436688971352 0x11bc2ce81bf1176 0xecc016845b006e) (w 0xe5435782d70e9a 0x9d44558001115e 0x1f404f88ad1142 0x30600182bb1506)) (q (w 0x30200cc0191351 0x27c45681e7056e 0xddc071409f8576 0x62442e838d1532) (w 0x63411a8a21071e 0x1a7400288ad09d6 0x228417c88a71162 0xc31d809f0222))) (q (q (w 0x22ac01680371506 0x229c25b807d0576 0x305c15d8a83013e 0xb2c54182bb0006) (w 0x18ec04f81111142 0xaf415d8a830006 0x185c29087128007 0xc640e58216805b)) (q (w 0x22e203ec20f0612 0x5c4fb409f8506 0x10c43d040c193b6 0x3c621b8bcd18fa) (w 0x2b8460087370111 0x3e600989d88113 0x3c2084c27515e1 0xc0c740f1830a)))) (q (q (q (w 0xebc33c81c50217 0x15b418e8253084e 0x16209ac0030d7e 0x12418981438796) (w 0x9d415381f303f6 0x51600183b905b2 0xc3c1738bd900b1 0x41c1b483ff0cba)) (q (w 0x1afc2b682f10196 0x10820a8c0030772 0x3c410941698e92 0x57c2818ab90f4a) (w 0x204c4238a4b0c22 0x10f4427883910a2 0x57e178807281e3 0x57418886f902c5))) (q (q (w 0x1cc13341638006 0x1afc2b680cb02c6 0x11941dc85a509a6 0x97c0e240738006) (w 0x77c5ec81f682c7 0x76c0338030830b 0x5a2018c00304c6 0x58c02540678006)) (q (w 0x40c2518133170a 0x243444b85130902 0xbf4144846501fe 0x6cc0fc868b03de) (w 0x19c45a843d0c6a 0x22bc25388a70772 0x2e140e541698006 0x9cc44b83590902))))) (q (q (q (q (w 0x22540b78a4102e6 0x6cc34581ef0546 0x63600186350772 0x22bc0b480f1044d) (w 0xa8c44a88b1000a 0xd0c00b88bb0d42 0xee40338073116a 0xc0c684a7114e)) (q (w 0x8b414482fd02be 0xc31a83b903de 0x316404f88ad058e 0x11c57640739882) (w 0x76c43281f10a26 0x26840e285f104be 0x7e43458289170a 0xc1dc86350366))) (q (q (w 0xc8c1648072808f 0x246c039cc410282 0x1204023409f890e 0xfec0ad8a190c22) (w 0x284421e846513fa 0x26bc25389c500ce 0xc4425481ef01be 0x11e00183b90c6a)) (q (w 0xee43a382d9016d 0x1d0406740678006 0x266c53440b7923e 0x22b445d80b7116a) (w 0x11bc48f84b31412 0x33a0a0c001115e 0x2622067c7410b9a 0x60c16082c5008e)))) (q (q (q (w 0x22dc50b82a311b6 0x27ca023c00300e6 0xb0402389890506 0x11e0398a17116e) (w 0x22dc16082c5010d 0x248a043c073142e 0x57e4f9815b8506 0xb9c1448185135d)) (q (w 0x21c49e898905c2 0xbc406581070582 0x22dc2b68c0f0772 0x21e0018073142e) (w 0x21c023854f0979 0x57c001807301b2 0x11e03988b7142e 0xb0450981451315))) (q (q (w 0x12d401289c71336 0x27fc14e88b90952 0x22e416280470002 0x11c1a085ae810f) (w 0xb140438a1b1172 0x50401240879172 0x27e0438047013e 0x33c53585ed1169)) (q (w 0x1d1425481c30a3a 0x4457807308de 0x11c04384b3115a 0x1ce04f875d0006) (w 0x27c03982bf1889 0xa245bf40738006 0x25fa04fc0030c6a 0xcd400082c1067a)))))) (q (q (q (q (q (w 0x12d40128a09013e 0xee4254891f016e 0x1cc02380870966 0x11e03982c50006) (w 0x9e2039c22d0ae9 0xb84187828917b2 0xbc4065836907fe 0x23c2bb40878ada)) (q (w 0x11c37282f10196 0x50a047c0030772 0x7cc0ed80b785fa 0xb6413a8233054e) (w 0x33e00183b9026a 0x1ab400280f106cd 0x3c425288ac81e3 0x22d40a882ad115e))) (q (q (w 0x1b9425388a7019e 0xd2c44a88b1008e 0x2da067c0030772 0xa9c0f981fb0092) (w 0xc1dc82d904ea 0x11c3728086816f 0x21e00180b70772 0x19b4078c0c3108d)) (q (w 0x4e445684b1114e 0x22d404388af03ca 0x225406788ab016e 0xb0c62183b90696) (w 0x22c445b8695058e 0x33e0018005008e 0x472083c4b1114d 0x4a208ec46109ce)))) (q (q (q (w 0xd64179820b0456 0x52444b833b032e 0x21441398a3b1026 0x13cc361844b1092) (w 0x5c4558695000a 0x2cba094c003112a 0x19cc1de8021024a 0x2d3408e86f10a5a)) (q (w 0x17dc42085bf1476 0x48c4248851112e 0xe5433680ab033e 0x22b4083873f0962) (w 0x22bc0f288950252 0x21c455834b116a 0x310c00b83b9016e 0x22ec34a82c70d4e))) (q (q (w 0x11bc06788b1116e 0x5e0018005008e 0xd2a010c15d007d 0x145c1ef403f8006) (w 0x24343e6836b0c82 0x21e00286cd0c22 0xe3c02780b30801 0x23f419d854903ea)) (q (w 0x27141fd80e501de 0x860018020809f 0xa9c0fd8bf103e5 0xee401082d904ea) (w 0x2f6418740b38006 0xda413383ff0512 0x15b417880cb011e 0xee401080470dca))))) (q (q (q (q (w 0x20e4043408f8006 0x204444782571496 0x1b41358ced1016 0x60c27983e7087a) (w 0x281c37289f30eaa 0x2844308870b11b6 0xfc02384a50006 0x271450883fb0772)) (q (w 0x2cc04789fd01b2 0xb2416282c11312 0xd6205bc003002e 0x107c217832704aa) (w 0x7c433481d1003a 0x9cc1b6826b041a 0x14bc20088fd14ee 0xe544cd85ed0f9e))) (q (q (w 0x2dc4f280f70186 0x281c002804708de 0x28441fd83b90042 0x27f435880d9138a) (w 0xb044c480b3011e 0xc00b82c9058a 0x8bc1708578803b 0x45c1bb80bb03de)) (q (w 0x312205bc0030f62 0xc1410583390486 0x892065c00303de 0x32c06f89af00a6) (w 0x1544d3827303e2 0xfec010865b016e 0x10f427986bd08ca 0x2c5c02788170f1a)))) (q (q (q (w 0x27cc0c1806d101e 0xee401f88db094a 0x28440478047138a 0xb1416089890166) (w 0xb2406c801d1432 0x132029c003002e 0xf5c1e9822f00ca 0x712026c003070e)) (q (w 0x82c116834505ea 0x15413981f103b6 0x37c08b8265135e 0x14c1c3804d0176) (w 0x203c3c68b17009e 0x27cc0c1806d102e 0x11c23284a50d7a 0x8404780d9138a))) (q (q (w 0xfc46d80b31422 0xb1416089890772 0x5c164801d1432 0x19a40a3404d8006) (w 0x28d458b8795079e 0x2034405880f1476 0x13e1ca809500da 0x2ec03d81bb03dd)) (q (w 0x10042208b810f9e 0x67c47e888f134e 0x13c4f9873f0156 0xc4e28395140e) (w 0xc39f819e80a7 0x60c44789f300cb 0x279407b805302fe 0x1ac400e8a19009a))))))) (q (q (q (q (q (q (w 0x28441fd89fd11b6 0xee4059808f007e 0xb1406c89c51312 0x1400b82c90582) (w 0x16200bc003008e 0x7ec0f982a70092 0xee401082d904ea 0x19742ba401d8006)) (q (w 0x1b941a3822f070e 0xa6a01fc003008e 0xa6a026c353036e 0x14e0db820b04be) (w 0x25f415380590452 0xee4254891f0042 0xa2a036c003002e 0x72401383e303f2))) (q (q (w 0x1ce406e834b01ce 0xfa013c003002e 0x62406e82090062 0xee401080590302) (w 0xc00b891f054e 0x80c131829a80f7 0x202a047c0030412 0x228204accb104e2)) (q (w 0xd0419040b3803a 0xf3425a88a1114e 0x11bc53540b7802e 0x261a065c0170d82) (w 0x12d400b40998132 0x164029897e819f 0x8411482a70966 0xc00b83b9123e)))) (q (q (q (w 0x5c25483c280a7 0x64c047889481b3 0xe544cd851d116a 0x8cc2f8810e81bf) (w 0x2254261857b09e6 0x374241809d087a 0x22ec093803f116a 0x1b9445788a701be)) (q (w 0x435980470686 0x8402c80d9096a 0xee4114807b054e 0xc2a78017123e) (w 0x5a03dc2bf0582 0x1ec03682c507e6 0x2cc05b88b480db 0x28e2059c06d00f6))) (q (q (w 0x9ac44b89a9062a 0x18c45088730e9e 0x7c45d83950a3a 0x11c31d80110b3a) (w 0x460018017079a 0xcc044880b05ed 0x144c28f88970676 0x9c44a84f3012a)) (q (w 0x22ec35a88a10e72 0x32c45a843d1336 0x74c00880cf10ea 0x1ec02383cd0166) (w 0x5c000806d0d66 0x9e27982e28023 0x231c1ca80f70a3a 0x7c4c0898d1712))))) (q (q (q (q (w 0x18ec00e859d011e 0x4403d8001008e 0x16411484b500da 0x247c15383b90042) (w 0x9a00ec003002e 0x236407b851d0306 0x11c4fd809917d2 0x44243807b0002)) (q (w 0xfc06e84b500da 0xee448f8229003a 0x132013c003002e 0x3dc02740338006) (w 0x28744c08b89118e 0x9c01989791306 0x3742418cfb083a 0xa9c02c801d007e))) (q (q (w 0x247c25a80210452 0x1ec00280470772 0x4400b80010d66 0x44162800300da) (w 0x5c2598ace8023 0x79c20440178022 0x46008801700a6 0x228200bc2c3116d)) (q (w 0xee4008801d850e 0x144c0b640218006 0x2b40228b3d112e 0x290411f8241015e) (w 0x39c10581b5112a 0x1bc13c815d05e6 0x11140fd81f300d6 0x1b340b588a104ea)))) (q (q (q (w 0x4401088b917be 0x8600182d90772 0x7cc179804904f1 0x112413a884b03f6) (w 0x9f445c816b1142 0x4416c83b9053e 0x44010801d0006 0x4c45d80030772)) (q (w 0x2d5a00ec2c70022 0x2cd42b682f3029e 0x6542258a4103ca 0x5ac3668a9f112e) (w 0x4c2a788b90eaa 0x110c00888a90d2e 0xee4185844510e6 0x7da010c003116a))) (q (q (w 0x1bc02c81c503b6 0x5740fc80a5039e 0x8431a81b3045a 0x12fc00183b90616) (w 0x7400988bb0a9e 0xb1c00880171142 0x61c4db401d916e 0x13ac28e8329014e)) (q (w 0x87c0394021806e 0xc1dc81fb043a 0xfe164801c804f 0x39c150821900b1) (w 0x9c0b140458006 0x6cc03581f903f6 0xc2c1dc80e702ae 0x8b444040478006)))))) (q (q (q (q (q (w 0x1ac01c404d83de 0x7bc11681fb008a 0xee400880e704ea 0x248c01cc00305b2) (w 0xc02640459422 0x746078044809b 0x2f42064045807e 0x285c00689e4809f)) (q (w 0xc00889d5006e 0x14e00182ea801b 0x78c62680af02c9 0x8bc035806f0442) (w 0x7cc02885410ada 0x9d430a8b5703f6 0x173c00889d50772 0x303c0018053142e))) (q (q (w 0x14c50b83e70d9a 0xb044c484ed1422 0x236c0c180d713ca 0x275400e80450de6) (w 0x153c25f803f0022 0x1dc0d640518022 0xee400382750466 0x262460780030b9e)) (q (w 0x14450c801d0582 0x2792003c03f1422 0x8843ac812d0cb6 0x12413e89fd0466) (w 0xcac0fd81f3053e 0x1cf41dc82d904ea 0x444ea800d0d32 0x1c6078003138a)))) (q (q (q (w 0x13b450880511432 0x275437982c11312 0x7402288db0022 0x199450b4007807e) (w 0x8b42f882f30c6a 0xed41bb83690af6 0x2f444068a911476 0x236c22284ed111e)) (q (w 0x18ec00889d5008e 0x248c001830b0772 0x1e003803f003a 0x362bb82cd0ae9) (w 0x12fc01f8c0f000d 0x22e2003c54f0022 0x178445a401d80fe 0x7645c8011003a))) (q (q (w 0x8445d403f800e 0x167445586b31142 0x4445338007095e 0x11645a80070766) (w 0x162024c0a9114d 0x8cc26180310172 0x694439827702ce 0xbcc51088611026)) (q (w 0x1b3434c83b9009a 0x198c4508075112e 0x22a405488ab0d72 0x1c00088af0b9a) (w 0xc372801102d6 0x1ae433188a1057e 0x1c2e680a91156 0x444548045114e))))) (q (q (q (q (w 0x22d40038c17007e 0xfe00883a28063 0x92022c3b30222 0x1c0228037095e) (w 0x4415840458062 0xc10182dc80a3 0x36c017834680a7 0xa5c14d81fb00b2)) (q (w 0xc1dc80b900a6 0x18e09d81ee805f 0x198c16081531315 0x14401b80250d72) (w 0xc402280030b9a 0x3ac5504045800e 0x3dc0268bb305e6 0x26344be86cd0a3a))) (q (q (w 0x17341dc8127095e 0x1ac44c184eb0d32 0xb1400180011302 0xecc088803f0582) (w 0x146179804c807f 0x114003803f0061 0x198c35c84b8807f 0x10fc13b887e80db)) (q (w 0x2e242618b350466 0x292c51c88e9005e 0x13417986ef10ae 0x49c4c684b90d9a) (w 0x1b9408280010772 0x1734036897b0d32 0xc008854f000e 0x114160801f058a)))) (q (q (q (w 0x7e0038031007e 0xbe1d982c106f9 0x261c3a282c50839 0x9435c8a130582) (w 0xfe00889d3006e 0x8bc1a3819104f5 0x274c05d825d03de 0xc2022c0030022)) (q (w 0xd4051406f8582 0xac47d842f012e 0x8bc63a8b350836 0x6ec105803306aa) (w 0x1345ab82f301ce 0xa7c36480450d9a 0x41dc891f0132 0x13ac34c86e5005e))) (q (q (w 0x444e98031007e 0x1c00f806f130e 0xae01882c50006 0xc1dc891f0099) (w 0xd64081808c8067 0x7240e681cb00b2 0xd600180e70542 0x278c01a86c70099)) (q (w 0x43450a80a90d9a 0x236447d80e704de 0x62c0c18179111a 0x1bc4c3802b02de) (w 0xbc4e1803f09d6 0x44018801f13a6 0x107200fc003000e 0x44454402b857e))))))))) (q (q (q (q (q (q (q (w 0xc0088062805f 0x13b405d86f68063 0x15ec44a822f06ee 0xc437d82050aea) (w 0x247c20e88a7087a 0x22ac35c88b90772 0x12bc15f8003006e 0xbc01b88ab003e)) (q (w 0x844554035800e 0xaa010c6ad095e 0x8402488ab0d72 0x18ec2a7870b0eae) (w 0x3541a340218686 0xc1dc806b078e 0x7dc11b82468057 0xee401581fb004e))) (q (q (w 0x87c192403f8006 0xd1c0fc8575078e 0xee40da81ef045e 0xe9c43940458006) (w 0x7a420d880d00e2 0xbec02280bb03d6 0x22ec44b803f112a 0x18ec00080110772)) (q (w 0x1a64372801f0686 0xc00385d309d6 0x116c3e482bf007f 0x8427584af1156) (w 0x7c01780350dca 0x2ec1174021800e 0x1564406800d03d2 0xc417988a7087a)))) (q (q (q (w 0x7c00383b9123e 0xafc00184eb0d32 0x3601780350042 0x22ac01b80a7007d) (w 0x61c0178007095e 0x8615f800d02fa 0xc1dc891f0061 0x2e40ee81fa8063)) (q (w 0xc410484b904c2 0xc00883b9123e 0x18940c482bf006b 0x153c006802102ee) (w 0x3600f863b000e 0xe7407184630241 0x2a2454887db1622 0xc0434c886910d6))) (q (q (w 0x116c36688a30a3a 0xd3445588bb006e 0x861d985d3095e 0x136c276800f1129) (w 0x225c03e825b19da 0x1d1430880ff083a 0x18ec2a788b9188a 0x229c21e8001013a)) (q (w 0x1ae41e688a10042 0x31a445d400f8006 0x34201fc3410062 0x10343688023037a) (w 0x263c045809b0b06 0x96c439805f01e6 0x202c34c86b10c76 0x203454888170ef2))))) (q (q (q (q (w 0x9344078b1701fa 0x13ac2ac88111072 0x3ea011c003087a 0x332024c0030336) (w 0x8c44b804d8a92 0x1a6409b82df0092 0x1ce4126880d1476 0x20e40f680871176)) (q (w 0x15644058a4b1022 0xf34000809d09d6 0x2284453843d1162 0x2fc20640238006) (w 0x1dd43d8839306f6 0x203451d8a910d32 0x12621e84eb0ab2 0x2405f845f1745))) (q (q (w 0x311c3d2804900ba 0x9340f68023112a 0x2c5c41c803f01fa 0x203c4088a911476) (w 0x1a642758559101a 0x404e88b1001e 0x228401088a7087a 0x72c44b4009879a)) (q (w 0xd8c26d821b02aa 0x18d418686110492 0xf3445c8c450e8a 0x306a007c0031142) (w 0x1f3428b85f505aa 0x4041548cbf1496 0x22ec42b86cd0c22 0x2743588341007e)))) (q (q (q (w 0x43445d40238002 0x22840bd8a9f10e6 0x53c206403f82de 0x145c04980410392) (w 0x1844080814d0a26 0x13ac34c843d0d9a 0x55c01e800b01ce 0x22ea01ec0030c76)) (q (w 0x225c081803d009a 0x18ec0738157007e 0x5bc00784eb1162 0x228401088a7087a) (w 0x1bba01ec003079a 0xe6451d840d027a 0x10460d841f10d2 0x53428b85f505aa))) (q (q (w 0x184408082a9197e 0x9ac39c88bb0d9a 0x22545208173112e 0x13ac01181d3007a) (w 0x240b7800f0d32 0x404e86b11162 0x228401088a7087a 0x8425c8003079a)) (q (w 0xbc00683cd1142 0x1c2a780050022 0x8dc0e24009803e 0xac0fd802703ee) (w 0x3600183b900a6 0x32007c0370049 0xb0400440218ba6 0xddc176880c8047)))))) (q (q (q (q (q (w 0x452012c57b1646 0x11c4e588cf0296 0x247c1dc809f095e 0x441a089d917ce) (w 0x9e00180010c76 0x7cc40586670821 0x233c12f81310526 0x16a417980e70416)) (q (w 0x9c4dc8031087a 0x27644eb8be70d9a 0xee448f8341013e 0xc7c358863b0002) (w 0xb1400186c10022 0xa4a013c01112f6 0xbcc46888890886 0x25f40198047088a))) (q (q (w 0xee431d80d30d9a 0x3c2758699123e 0x82015c003095e 0x2a441f440218c76) (w 0x237c22280c91126 0x106a01ec98d13d2 0x3140f58b8f00aa 0x231c02282ef01ee)) (q (w 0xf41a6897d1712 0x1b0400080110042 0x1a64372891f0772 0x9c257800f09d6) (w 0x1c00f80090046 0x2de446a40218006 0x26044ee82f301ce 0x84366802b0066)))) (q (q (q (w 0x44257800f09d6 0x7c01180270002 0x8600180070012 0xc07382050ead) (w 0x13b437d80248057 0x2e24463875712f2 0x153c31d870b0056 0x20c196880a804b)) (q (w 0x3140c185a91646 0xc3088251138e 0x1e3c22f83be807b 0x1e8c3cf80c7027e) (w 0x56459a89c1119a 0x2a6443187931646 0x1bbc430881310ba 0x32fa01fc6cd0d32))) (q (q (w 0x60c2a888cd0b52 0xb428b839f007e 0x292c07a87d90a06 0x1a6436686ef10ae) (w 0x8ac0f981d1007a 0x27c10583530296 0x1c2c308802b004a 0xbcc013863b0a9e)) (q (w 0xee414f841d0062 0xc3588011123e 0xb621e83dc804b 0x5e443f803511d1) (w 0x25e4115802d0316 0x18ec2a780e70412 0xd6001803105e6 0x25e459180c503ad))))) (q (q (q (q (w 0x13ac34c8b89118e 0x8ac0c1802c807b 0xd0410589c911be 0x1a642758035007a) (w 0x1b043588025151a 0x107401882f3004e 0x4448f83b9053e 0x1b3414940258006)) (q (w 0x10f44ff88d50d32 0x26044df809f01ce 0xbcc20e8025016a 0x247c0108031053e) (w 0x9c00080110772 0x14003801f0046 0x2416280030012 0x542238078800f))) (q (q (w 0x1c456874700ce 0xc0d940098006 0x7e00181ee802b 0x68a010c00302b9) (w 0xc31a40238006 0x9e001820a804b 0xa22016c0030459 0xc14f40358006)) (q (w 0xfe00181ce807b 0xc72020c0030155 0xc07340458006 0x13600181988093) (w 0x44a029c0030771 0xc14240598006 0x12e001804a80bb 0x55a02fc00304f9)))) (q (q (q (w 0xc00d40638006 0x284416180a08007 0x1c00e800913e2 0x1c3c240099172) (w 0x12b400b40098012 0x212a00bc007115a 0x1fc45e782f30892 0x7cc11980e90486)) (q (w 0x22843a982750072 0x22dc00988bb002e 0x14c2be8011095a 0x1c00488ad05b2) (w 0x107425b803c8013 0x22ac14c88b70e9a 0x14c16c88ad0012 0x1e1401780070022))) (q (q (w 0x22b2004c8b5000e 0x4402f4017800e 0x22ac25586bf03ce 0x22bc00088b70532) (w 0x22d400b8009005e 0x2b3a00dc2c90013 0xecc036401d800e 0x173400e897f0222)) (q (w 0x444f8801b13e6 0x42c1684067800e 0x109c2dc81c50bfa 0x15b402282530d7e) (w 0x1072022c05313fa 0x14c008874d007a 0xb04004406b85b2 0x8cc12181f280db))))))) (q (q (q (q (q (q (w 0x1eaa037c2750212 0x7cc119806f0ac6 0x1143a982750afa 0x14c16c801b1312) (w 0xb1403384ad00da 0x12dc035401b8012 0x442d682c5008b 0x13dc0b88b8e80d7)) (q (w 0x116c037c8fd00aa 0x7ec09586f307aa 0x27944ea804d0032 0xb6402282750072) (w 0xa0c324875300a6 0x1ac16280198022 0x1b400d82c90afa 0x16b2022c00900ce))) (q (q (w 0x1ba035c9810002 0x1340fd812b0de6 0x4402982750072 0xb144f2845b0d32) (w 0x173c08889e501ee 0x1ac14186490766 0xe61648011063e 0xb6400c803d00bd)) (q (w 0xe4162801100a6 0xb24008804500d6 0x24033806d0036 0x2425681188033) (w 0xf200dc01900ce 0xb1420e8053123e 0x261c1be87510766 0x444e982991422)))) (q (q (q (w 0x6400d89e30582 0x382004c00900ce 0x44023830b007e 0xc420a40198c76) (w 0x7c00a80210032 0x744bf8025005a 0x5c003800900a6 0x5c00389f5058a)) (q (w 0x6e16480168033 0x215a00ec007080e 0x1bbc33b81d110f2 0xd4c27b8b7903e6) (w 0x1d5c30885a911a6 0x1b244f582f30056 0x435c8031123e 0x744de801b13e6))) (q (q (w 0x1ab4385863b00a6 0x273434c86e5002e 0x643668011000e 0x5e00b82c50012) (w 0x1b24469800d0079 0x18ec4bf8757010a 0x1c4e6870b0012 0x3648f80530022)) (q (w 0xca00cc0110971 0x234c27b81b105e6 0x27cc0068019008e 0x22b44ed89cd0036) (w 0x192436680090c76 0x4400b80070086 0x3600388ad058a 0x3445c828318b1))))) (q (q (q (q (w 0x3200bc00d051a 0x17dc04040198956 0xc9c31d8049060e 0x20413985f68037) (w 0x3a442582f306b2 0xc9c1988ba10036 0x213c525883906d6 0x71c12c88a1108e)) (q (w 0x22a445786110586 0x18ec003801111c2 0x6400480170d5a 0x6e00684ad116e) (w 0x1b9400d84ab00b1 0x2431d8011002e 0x6e1648017801a 0xb200ec15b142d))) (q (q (w 0x28ec0d5811b05e6 0x6c00e80168043 0x333200ec00d095a 0xd9412283b70ad2) (w 0x125458b84330726 0x96436883910d6 0x2c08182690125 0x18ec024806306b2)) (q (w 0x20413984028017 0x218437782f306b2 0x1b343f78ad11072 0x20cc030402b864e) (w 0xd944138ae1169a 0xde405884330726 0xac5d184750cee 0x2c46d86f309ee)))) (q (q (q (w 0xcbc28988fd14ee 0x1c5407a83270662 0x1ab400380050a06 0x1b343088a07090e) (w 0x7416089890d32 0x444ea800907f6 0x5c4fe8019138a 0xae00d800d095a)) (q (w 0x1a64571839f0421 0x124c08f8762805b 0x1a4014403188f2 0x117c238812f00b6) (w 0xb40fe80230062 0x1f7c07782b503aa 0x2f43bb87a10f36 0x81c1e8804f09ee))) (q (q (w 0x8e34c8a911476 0x4cc1cb834f0095 0x14e412581030016 0xd431d8063033a) (w 0x14c02480150d22 0x23f419880228017 0x12400a827f0016 0xf4402784f711b6)) (q (w 0x125441c82070b1a 0x2a4451d8021162e 0x21b443780250f76 0xac438886910d6) (w 0x1b3434c82c11312 0x271430883fb003a 0x6c4ea8a0713fa 0x2400280110032)))))) (q (q (q (q (q (w 0x3425680530d5a 0x1b9402c4005802e 0x4400284ab003a 0x1600680090c76) (w 0x12005c29d142d 0x2752002c00d03ce 0x5600889b9096e 0x3e324800f0935)) (q (w 0xba00bc3ad1155 0x6600b88b70532 0x4ac27b80510361 0x3c18580470d9a) (w 0xb0400a89c50b5a 0x4400b80190592 0x3e0f380530c76 0xb0420e875112f1))) (q (q (w 0x247c25b88a7007a 0x440f38053001e 0x3e002800d0012 0xd9a00ac2a50935) (w 0x1ab44ea89cf01e2 0xa6445b401987f6 0x18ec1d980590032 0x2400780150c92)) (q (w 0x140f380170022 0x744111401b801a 0x244139812b00c6 0x3dc20080c90b5a) (w 0x1f3c3f4801b0582 0xa644fe83950186 0x192402c83fb0032 0x18ec0088017002a)))) (q (q (q (w 0x3c1d980050012 0x5600681e700a6 0x1e5200cc3a31151 0x107c43582af1622) (w 0x18441ca83290606 0x1b3435688af1142 0x2c04437836a8037 0x260404887950556)) (q (w 0x116c00d82c101ee 0x1d4432480190692 0x247c01e841d0e86 0x79c02980150002) (w 0x34002800f0766 0x2752000c0090022 0x3044f9400581f2 0x4c14c89f6801b))) (q (q (w 0xa3c0e08362801f 0x309200ac049033a 0x4445b80138026 0x1cfc00a40198002) (w 0x3b416d8b80802b 0x1bcc27b8b8f00ae 0xfec4fe801511b6 0x271402e89a70882)) (q (w 0x1a6407781750956 0x19400588fd111e 0xb044c4828307e2 0x4c5038a190032) (w 0x18ec0038017001a 0x4400080050012 0x2c00788b68017 0x40088007000a))))) (q (q (q (w 0x7ac013801e801b 0xc0fd841b04be 0x2e3c02a89a70616 0x1bcc47e817509ee) (w 0x5402083890256 0x3dc2d6873f00ca 0x27cc50c800d0582 0x3c01b803b07aa)) (q (w 0x14005848708b6 0x2431d80070022 0x22ea001c0530002 0x247c00388ad02c2) (w 0x141a0855e800b 0x1c001800113ee 0x10743a883348013 0x240b084b7007a))) (q (w 0x14c001891f000a 0x1022000c0010022 0x2001c001000e 0x303ce) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h76 h91 h108 h114 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1060 85),Z4153,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1938 101),Z2793⟩,⟨⟨Z287,Z3904,Z287,Z287⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2156 108),(R u121 Z2936 121)⟩,⟨⟨Z551,Z3981,Z551,Z551⟩,Z1520,Z2369,(R Z3205 u122 122)⟩,⟨⟨Z789,Z4072,Z789,Z789⟩,(R u114 Z1750 114),Z2601,Z3415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2837⟩,⟨⟨Z402,(R Z3925 u76 76),Z402,Z402⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2205 108),(R u57 Z3000 57)⟩,⟨⟨(R Z639 u5 5),Z4000,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1545,Z2390,Z3258⟩,⟨⟨(R Z825 u76 76),Z4090,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1797,Z2645,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3835,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1167 85),Z2030,(R Z2880 u64 64)⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,(R u28 (R u27 Z1400 27) 28),Z2276,Z3052⟩,⟨⟨Z695,Z4021,Z695,Z695⟩,(R Z1605 u91 91),Z2421,Z3301⟩,⟨⟨Z923,Z4108,Z923,Z923⟩,(R u108 Z1846 108),(R u114 Z2677 114),Z3613⟩⟩,⟨⟨⟨Z159,Z3878,Z159,Z159⟩,Z1214,(R u57 Z2076 57),Z2911⟩,⟨⟨(R Z507 u76 76),Z3961,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u85 Z1475 85),Z2333,(R u121 Z3150 121)⟩,⟨⟨Z762,Z4039,Z762,Z762⟩,(R Z1657 u92 92),(R u108 Z2474 108),Z3322⟩,⟨⟨(R Z983 u91 91),Z4128,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1066 85),Z4157,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1957,(R u114 Z2798 114)⟩,⟨⟨Z300,Z3908,Z300,Z300⟩,(R u121 Z1268 121),Z2185,(R u121 Z2940 121)⟩,⟨⟨Z566,Z3987,Z566,Z566⟩,Z1530,Z2375,(R Z3210 u122 122)⟩,⟨⟨Z794,Z4076,Z794,Z794⟩,(R u114 Z1757 114),Z2616,Z3433⟩⟩,⟨⟨⟨Z61,Z3810,Z61,Z61⟩,Z1128,(R u101 Z1998 101),Z2841⟩,⟨⟨(R u1 Z411 1),(R Z3929 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u27 Z1344 27) 28),(R u108 Z2252 108),(R u57 Z3010 57)⟩,⟨⟨Z648,Z4008,Z648,Z648⟩,(R u27 Z1560 27),Z2395,Z3262⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4095,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1809,Z2653,Z3531⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,Z2049,(R Z2885 u64 64)⟩,⟨⟨Z475,Z3947,Z475,Z475⟩,(R u28 (R u27 Z1404 27) 28),(R u37 Z2294 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z704,Z4025,Z704,Z704⟩,(R Z1630 u64 64),Z2427,Z3305⟩,⟨⟨(R u114 Z927 114),Z4113,(R u114 Z927 114),(R u114 Z927 114)⟩,(R u108 Z1862 108),Z2682,Z3635⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,Z1219,(R u121 Z2102 121),(R u57 Z2917 57)⟩,⟨⟨(R u27 Z515 27),Z3966,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1487 85),Z2340,Z3178⟩,⟨⟨Z774,Z4044,Z774,Z774⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3330⟩,⟨⟨(R u28 Z1006 28),Z4132,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1078 21),Z4162,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u37 Z1961 37),Z2811⟩,⟨⟨Z335,Z3916,Z335,Z335⟩,Z1288,(R Z2194 u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u28 Z577 28),Z3992,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1537,Z2381,Z3231⟩,⟨⟨Z798,Z4080,Z798,Z798⟩,Z1770,Z2626,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2016,Z2851⟩,⟨⟨(R u65 Z441 65),(R Z3934 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1353 27),(R u108 Z2260 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z660,Z4012,Z660,Z660⟩,(R u27 Z1572 27),Z2404,Z3293⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4099,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1814,Z2657,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1192,Z2057,Z2894⟩,⟨⟨Z480,Z3951,Z480,Z480⟩,(R u28 Z1409 28),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨⟨Z720,Z4030,Z720,Z720⟩,Z1646,Z2444,Z3309⟩,⟨⟨Z936,Z4119,Z936,Z936⟩,(R u37 (R Z1888 u5 5) 37),(R u114 Z2686 114),Z3653⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,Z1223,Z2122,(R u57 Z2923 57)⟩,⟨⟨Z519,Z3970,Z519,Z519⟩,Z1496,Z2344,(R Z3182 u64 64)⟩,⟨⟨Z778,Z4048,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2586 114),Z3339⟩,⟨⟨(R Z1036 u92 92),Z4137,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u37 Z1911 37),Z2753,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,Z4166,Z1102,Z1102⟩,(R u37 Z1972 37),Z2815⟩,⟨⟨Z366,(R Z3920 u76 76),Z366,Z366⟩,Z1320,(R u108 Z2198 108),(R u57 Z2952 57)⟩,⟨⟨Z618,Z3996,Z618,Z618⟩,Z1541,Z2386,(R Z3235 u64 64)⟩,⟨⟨Z813,Z4084,Z813,Z813⟩,Z1775,Z2641,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),Z2025,Z2858⟩,⟨⟨Z455,(R Z3938 u76 76),Z455,Z455⟩,(R u28 (R u27 Z1396 27) 28),(R u108 (R Z2271 u76 76) 108),(R u121 Z3028 121)⟩,⟨⟨Z674,Z4016,Z674,Z674⟩,Z1588,Z2415,Z3297⟩,⟨⟨(R Z906 u50 50),Z4103,(R Z906 u50 50),(R Z906 u50 50)⟩,(R Z1840 u44 44),Z2667,Z3578⟩⟩,⟨⟨⟨Z151,Z3874,Z151,Z151⟩,Z1200,Z2064,Z2907⟩,⟨⟨Z495,Z3957,Z495,Z495⟩,(R u28 Z1414 28),Z2325,(R u121 Z3137 121)⟩,⟨⟨Z724,Z4035,Z724,Z724⟩,(R Z1653 u92 92),(R (R Z2461 u44 44) u64 64),Z3317⟩,⟨⟨Z959,Z4123,Z959,Z959⟩,(R u101 Z1892 101),Z2690,Z3660⟩⟩,⟨⟨⟨Z259,Z3899,Z259,Z259⟩,Z1231,(R Z2141 u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u27 Z528 27),Z3975,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1513,Z2358,Z3193⟩,⟨⟨Z784,Z4067,Z784,Z784⟩,Z1723,(R (R u114 Z2592 114) u122 122),Z3399⟩,⟨⟨(R Z1040 u92 92),Z4148,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1934 101),(R Z2778 u50 50),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1061 85),Z4154,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 Z1939 101),Z2794⟩,⟨⟨Z288,Z3905,Z288,Z288⟩,(R u57 Z1245 57),(R u108 Z2158 108),(R u121 Z2937 121)⟩,⟨⟨Z556,Z3982,Z556,Z556⟩,Z1521,Z2371,(R Z3206 u122 122)⟩,⟨⟨Z790,Z4073,Z790,Z790⟩,(R u114 Z1752 114),Z2606,Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z2838⟩,⟨⟨Z403,(R Z3926 u76 76),Z403,Z403⟩,(R (R Z1338 u92 92) u122 122),Z2222,(R u57 Z3001 57)⟩,⟨⟨(R Z644 u5 5),Z4003,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1546,Z2391,Z3259⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4091,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1799,Z2646,Z3521⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3840,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),Z2031,(R Z2881 u64 64)⟩,⟨⟨Z471,Z3943,Z471,Z471⟩,(R u28 (R u27 Z1401 27) 28),(R u37 Z2278 37),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z696,Z4022,Z696,Z696⟩,Z1606,Z2424,Z3302⟩,⟨⟨(R u114 Z924 114),Z4110,(R u114 Z924 114),(R u114 Z924 114)⟩,(R u108 Z1853 108),Z2678,Z3615⟩⟩,⟨⟨⟨Z160,Z3879,Z160,Z160⟩,Z1215,(R u57 Z2080 57),(R u57 Z2914 57)⟩,⟨⟨(R Z509 u76 76),Z3962,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u85 Z1481 85),Z2335,Z3155⟩,⟨⟨Z764,Z4040,Z764,Z764⟩,(R Z1658 u92 92),(R u108 Z2479 108),Z3325⟩,⟨⟨(R Z988 u91 91),Z4129,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1068 85),Z4158,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1958,Z2799⟩,⟨⟨Z309,Z3909,Z309,Z309⟩,(R u121 Z1271 121),(R Z2191 u44 44),(R u121 Z2941 121)⟩,⟨⟨(R u28 Z571 28),Z3988,(R u28 Z571 28),(R u28 Z571 28)⟩,Z1532,Z2377,Z3211⟩,⟨⟨Z795,Z4077,Z795,Z795⟩,(R u114 Z1758 114),Z2618,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u101 Z2000 101),Z2842⟩,⟨⟨Z429,(R Z3930 u76 76),Z429,Z429⟩,(R u28 (R u27 Z1346 27) 28),(R u108 Z2254 108),(R u57 Z3011 57)⟩,⟨⟨Z650,Z4009,Z650,Z650⟩,Z1563,Z2399,Z3263⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4096,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1810,Z2654,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,Z2051,Z2887⟩,⟨⟨Z477,Z3948,Z477,Z477⟩,(R u28 Z1405 28),Z2299,Z3105⟩,⟨⟨Z710,Z4027,Z710,Z710⟩,Z1636,Z2428,Z3306⟩,⟨⟨(R u114 Z928 114),Z4114,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u108 Z1864 108),Z2683,Z3645⟩⟩,⟨⟨⟨Z177,Z3883,Z177,Z177⟩,Z1220,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨⟨Z516,Z3967,Z516,Z516⟩,(R u85 Z1488 85),Z2341,(R Z3179 u64 64)⟩,⟨⟨Z775,Z4045,Z775,Z775⟩,(R u37 (R u1 Z1677 1) 37),(R Z2511 u50 50),Z3331⟩,⟨⟨(R u28 Z1007 28),Z4134,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1080 21),Z4163,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 Z1969 37),Z2812⟩,⟨⟨Z343,Z3917,Z343,Z343⟩,Z1294,(R Z2195 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u28 Z579 28),Z3993,(R u28 Z579 28),(R u28 Z579 28)⟩,Z1538,Z2382,(R Z3232 u64 64)⟩,⟨⟨Z805,Z4081,Z805,Z805⟩,Z1771,Z2630,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),Z2017,Z2852⟩,⟨⟨(R u65 Z443 65),(R Z3935 u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1358 27),(R u108 Z2261 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z669 u69 69),Z4013,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1582,Z2408,Z3294⟩,⟨⟨Z883,Z4100,Z883,Z883⟩,Z1818,Z2664,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z2058,Z2899⟩,⟨⟨Z481,Z3952,Z481,Z481⟩,(R u28 Z1410 28),(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z721,Z4031,Z721,Z721⟩,Z1647,(R (R Z2456 u44 44) u64 64),Z3310⟩,⟨⟨(R u27 Z945 27),Z4120,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1889 101),(R u114 Z2687 114),Z3654⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3895 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1225,(R Z2138 u44 44),(R u57 Z2924 57)⟩,⟨⟨(R u27 Z520 27),Z3971,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1500,Z2345,Z3183⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2588 114) u122 122),Z3341⟩,⟨⟨(R Z1037 u92 92),Z4138,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u37 Z1912 37),Z2767,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3773,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1103 85),Z4167,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1974 37),Z2823⟩,⟨⟨Z379,(R Z3921 u76 76),Z379,Z379⟩,Z1322,(R u108 Z2200 108),(R u57 Z2953 57)⟩,⟨⟨Z619,Z3997,Z619,Z619⟩,Z1542,Z2387,(R Z3236 u64 64)⟩,⟨⟨Z817,Z4085,Z817,Z817⟩,Z1782,Z2642,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2026,Z2859⟩,⟨⟨Z459,(R Z3939 u76 76),Z459,Z459⟩,(R u28 (R u27 Z1397 27) 28),(R u108 (R Z2272 u76 76) 108),(R u121 Z3036 121)⟩,⟨⟨Z677,Z4017,Z677,Z677⟩,Z1589,Z2416,Z3298⟩,⟨⟨Z920,Z4104,Z920,Z920⟩,(R Z1842 u44 44),(R u114 Z2674 114),Z3579⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,Z1201,(R u57 Z2067 57),Z2908⟩,⟨⟨Z502,Z3958,Z502,Z502⟩,(R u21 Z1449 21),Z2329,(R u121 Z3138 121)⟩,⟨⟨Z747,Z4036,Z747,Z747⟩,(R Z1654 u92 92),(R u108 Z2467 108),Z3318⟩,⟨⟨Z968,Z4124,Z968,Z968⟩,(R u101 Z1894 101),Z2691,Z3661⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3900,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1232,(R Z2143 u44 44),(R u57 Z2928 57)⟩,⟨⟨(R u27 Z531 27),Z3977,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1516,Z2361,Z3199⟩,⟨⟨Z786,Z4068,Z786,Z786⟩,Z1727,(R (R u114 Z2593 114) u122 122),Z3408⟩,⟨⟨(R Z1041 u92 92),Z4150,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1935 101),(R u114 Z2790 114),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1062 85),Z4155,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1940 101),(R u114 Z2796 114)⟩,⟨⟨(R Z296 u69 69),Z3906,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2168 u122 122),(R u121 Z2938 121)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3983,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1527,Z2372,(R Z3207 u122 122)⟩,⟨⟨Z792,Z4074,Z792,Z792⟩,(R u114 Z1754 114),Z2607,Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3789,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2839⟩,⟨⟨Z404,(R Z3927 u76 76),Z404,Z404⟩,(R Z1339 u122 122),(R u108 Z2250 108),(R u57 Z3002 57)⟩,⟨⟨Z645,Z4004,Z645,Z645⟩,Z1550,Z2392,Z3260⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4092,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1801,Z2647,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2043,(R Z2883 u64 64)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,(R u28 (R u27 Z1402 27) 28),(R u37 Z2281 37),(R u108 Z3086 108)⟩,⟨⟨Z697,Z4023,Z697,Z697⟩,Z1609,Z2425,Z3303⟩,⟨⟨(R u114 Z925 114),Z4111,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u108 Z1855 108),Z2680,Z3620⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z1216,(R u121 Z2093 121),(R u57 Z2915 57)⟩,⟨⟨Z512,Z3963,Z512,Z512⟩,(R u85 Z1482 85),Z2336,Z3158⟩,⟨⟨Z771,Z4041,Z771,Z771⟩,Z1659,(R u108 Z2480 108),Z3327⟩,⟨⟨Z989,Z4130,Z989,Z989⟩,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4159,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1959 37),Z2803⟩,⟨⟨Z331,Z3914,Z331,Z331⟩,(R u121 Z1280 121),(R Z2192 u44 44),(R u121 Z2942 121)⟩,⟨⟨(R u28 Z573 28),Z3989,(R u28 Z573 28),(R u28 Z573 28)⟩,Z1533,Z2378,Z3225⟩,⟨⟨Z796,Z4078,Z796,Z796⟩,Z1760,Z2619,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2009,Z2849⟩,⟨⟨(R u65 Z434 65),(R Z3931 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 (R u27 Z1347 27) 28),(R u108 Z2255 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z651,Z4010,Z651,Z651⟩,(R u27 Z1566 27),Z2400,Z3291⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4097,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1811,Z2655,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2054,Z2889⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R u28 Z1406 28),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z718,Z4028,Z718,Z718⟩,Z1640,Z2429,Z3307⟩,⟨⟨(R u114 Z929 114),Z4115,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1867,(R u114 Z2684 114),Z3651⟩⟩,⟨⟨⟨Z179,Z3884,Z179,Z179⟩,Z1221,(R u121 Z2109 121),(R u57 Z2921 57)⟩,⟨⟨Z517,Z3968,Z517,Z517⟩,(R u85 Z1490 85),Z2342,(R Z3180 u64 64)⟩,⟨⟨Z776,Z4046,Z776,Z776⟩,(R u37 (R u1 Z1678 1) 37),(R u121 (R u114 Z2516 114) 121),Z3333⟩,⟨⟨Z1016,Z4135,Z1016,Z1016⟩,(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1082 21),Z4164,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u37 Z1970 37),Z2813⟩,⟨⟨(R Z349 u69 69),(R Z3918 u76 76),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1300 28),Z2196,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z582 28),Z3994,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1539,Z2383,(R Z3233 u64 64)⟩,⟨⟨Z806,Z4082,Z806,Z806⟩,Z1773,Z2636,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),Z2019,Z2855⟩,⟨⟨(R u65 Z449 65),(R Z3936 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1367 27),(R u108 Z2263 108),(R u121 Z3026 121)⟩,⟨⟨(R Z670 u69 69),Z4014,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1583,Z2411,Z3295⟩,⟨⟨Z900,Z4101,Z900,Z900⟩,Z1822,Z2665,Z3574⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1197,Z2062,Z2900⟩,⟨⟨Z491,Z3954,Z491,Z491⟩,(R u28 Z1411 28),(R u101 Z2320 101),(R u57 Z3118 57)⟩,⟨⟨Z722,Z4032,Z722,Z722⟩,Z1648,(R (R Z2458 u44 44) u64 64),Z3311⟩,⟨⟨(R u27 Z954 27),Z4121,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1890 101),(R u114 Z2688 114),Z3656⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3896,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1226,(R Z2139 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z521,Z3972,Z521,Z521⟩,Z1507,Z2346,(R Z3184 u64 64)⟩,⟨⟨Z782,Z4065,Z782,Z782⟩,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2589 114) u122 122),Z3372⟩,⟨⟨Z1038,Z4139,Z1038,Z1038⟩,(R u101 Z1932 101),Z2768,Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3774,Z35,Z35⟩,(R u85 Z1104 85),Z1983,Z2824⟩,⟨⟨Z400,(R Z3922 u76 76),Z400,Z400⟩,Z1331,(R u108 Z2201 108),(R u57 Z2956 57)⟩,⟨⟨Z622,Z3998,Z622,Z622⟩,Z1543,Z2388,Z3237⟩,⟨⟨Z819,Z4086,Z819,Z819⟩,Z1785,Z2643,Z3501⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,(R u85 Z1159 85),Z2028,Z2862⟩,⟨⟨Z463,Z3940,Z463,Z463⟩,(R u28 (R u27 Z1398 27) 28),(R u108 (R Z2274 u76 76) 108),(R u121 Z3037 121)⟩,⟨⟨Z683,Z4019,Z683,Z683⟩,Z1595,Z2418,Z3299⟩,⟨⟨Z921,Z4105,Z921,Z921⟩,(R Z1843 u44 44),(R u114 Z2675 114),Z3598⟩⟩,⟨⟨⟨Z157,Z3876,Z157,Z157⟩,Z1203,(R u57 Z2070 57),Z2909⟩,⟨⟨Z504,Z3959,Z504,Z504⟩,(R u21 Z1452 21),Z2330,(R u121 Z3143 121)⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,(R Z1655 u92 92),(R u108 Z2468 108),Z3320⟩,⟨⟨Z969,Z4126,Z969,Z969⟩,(R u101 Z1895 101),Z2692,Z3663⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3901,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1233,(R u108 Z2145 108),(R u57 Z2929 57)⟩,⟨⟨(R u27 Z532 27),Z3978,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1518,Z2365,Z3200⟩,⟨⟨Z787,Z4069,Z787,Z787⟩,(R Z1735 u50 50),Z2594,Z3410⟩,⟨⟨(R u21 Z1046 21),Z4151,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u101 Z1936 101),(R u114 Z2791 114),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1065 85),Z4156,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1941 101),(R u114 Z2797 114)⟩,⟨⟨(R Z298 u69 69),Z3907,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1251 27) 57),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z3984,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1529,Z2374,(R Z3209 u122 122)⟩,⟨⟨Z793,Z4075,Z793,Z793⟩,(R u114 Z1755 114),Z2615,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3791,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z2840⟩,⟨⟨Z405,(R Z3928 u76 76),Z405,Z405⟩,(R (R Z1340 u92 92) u122 122),(R u108 Z2251 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z647,Z4007,Z647,Z647⟩,Z1553,Z2394,Z3261⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4093,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1808,Z2652,Z3525⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2045,(R Z2884 u64 64)⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R u28 (R u27 Z1403 27) 28),(R u37 Z2287 37),(R u108 Z3095 108)⟩,⟨⟨Z701,Z4024,Z701,Z701⟩,(R u28 Z1618 28),Z2426,Z3304⟩,⟨⟨Z926,Z4112,Z926,Z926⟩,(R u108 Z1859 108),Z2681,Z3632⟩⟩,⟨⟨⟨Z173,Z3881,Z173,Z173⟩,Z1217,(R u121 Z2100 121),(R u57 Z2916 57)⟩,⟨⟨Z513,Z3964,Z513,Z513⟩,(R u85 Z1484 85),Z2339,Z3176⟩,⟨⟨Z773,Z4043,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),Z2485,Z3328⟩,⟨⟨(R u28 Z994 28),Z4131,(R u28 Z994 28),(R u28 Z994 28)⟩,Z1905,(R u37 (R u21 Z2720 21) 37),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z4160,Z1076,Z1076⟩,(R u37 Z1960 37),Z2806⟩,⟨⟨Z334,Z3915,Z334,Z334⟩,(R Z1282 u91 91),(R Z2193 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,Z1536,Z2379,Z3228⟩,⟨⟨Z797,Z4079,Z797,Z797⟩,Z1765,Z2620,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2011,Z2850⟩,⟨⟨(R u65 Z437 65),(R Z3933 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R u27 Z1349 27) 28),(R u108 Z2257 108),(R u57 Z3013 57)⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,(R u27 Z1571 27),Z2401,Z3292⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4098,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1813,Z2656,Z3569⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,Z2056,Z2892⟩,⟨⟨Z479,Z3950,Z479,Z479⟩,(R u28 Z1408 28),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z719,Z4029,Z719,Z719⟩,Z1641,Z2435,Z3308⟩,⟨⟨Z930,Z4117,Z930,Z930⟩,(R u37 Z1873 37),(R u114 Z2685 114),Z3652⟩⟩,⟨⟨⟨Z183,Z3885,Z183,Z183⟩,Z1222,Z2117,(R u57 Z2922 57)⟩,⟨⟨(R u27 Z518 27),Z3969,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1493 85),Z2343,(R Z3181 u64 64)⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2577 114),Z3337⟩,⟨⟨Z1018,Z4136,Z1018,Z1018⟩,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1085 21),Z4165,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1971 37),Z2814⟩,⟨⟨(R Z352 u69 69),(R Z3919 u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1313,(R u108 Z2197 108),(R u57 Z2949 57)⟩,⟨⟨(R Z587 u44 44),Z3995,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1540,Z2385,(R Z3234 u64 64)⟩,⟨⟨Z811,Z4083,Z811,Z811⟩,Z1774,Z2639,Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),Z2022,Z2856⟩,⟨⟨(R u65 Z450 65),(R Z3937 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1395 27) 28),(R u108 Z2266 108),(R u121 Z3027 121)⟩,⟨⟨Z671,Z4015,Z671,Z671⟩,Z1587,Z2414,Z3296⟩,⟨⟨(R Z905 u50 50),Z4102,(R Z905 u50 50),(R Z905 u50 50)⟩,(R Z1839 u44 44),Z2666,Z3577⟩⟩,⟨⟨⟨Z150,Z3873,Z150,Z150⟩,Z1198,Z2063,Z2906⟩,⟨⟨Z492,Z3955,Z492,Z492⟩,(R u28 Z1413 28),(R u101 Z2322 101),(R u121 Z3132 121)⟩,⟨⟨Z723,Z4033,Z723,Z723⟩,Z1652,(R (R Z2460 u44 44) u64 64),Z3314⟩,⟨⟨(R u27 Z956 27),Z4122,(R u27 Z956 27),(R u27 Z956 27)⟩,(R u101 Z1891 101),(R u114 Z2689 114),Z3658⟩⟩,⟨⟨⟨Z247,Z3898,Z247,Z247⟩,Z1227,(R Z2140 u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u27 Z522 27),Z3974,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1510,Z2348,Z3188⟩,⟨⟨Z783,Z4066,Z783,Z783⟩,Z1712,(R (R u114 Z2591 114) u122 122),Z3380⟩,⟨⟨(R Z1039 u92 92),Z4140,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1933 101),(R Z2776 u50 50),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2829⟩,⟨⟨Z401,(R Z3923 u76 76),Z401,Z401⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2203 108),Z2999⟩,⟨⟨Z630,Z3999,Z630,Z630⟩,Z1544,Z2389,Z3240⟩,⟨⟨Z823,Z4089,Z823,Z823⟩,Z1788,Z2644,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3833,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),Z2029,Z2865⟩,⟨⟨Z466,Z3941,Z466,Z466⟩,(R u28 (R u27 Z1399 27) 28),(R u108 (R Z2275 u76 76) 108),(R u121 Z3039 121)⟩,⟨⟨Z694,Z4020,Z694,Z694⟩,Z1599,Z2420,Z3300⟩,⟨⟨(R u114 Z922 114),Z4107,(R u114 Z922 114),(R u114 Z922 114)⟩,(R Z1844 u44 44),(R u114 Z2676 114),Z3603⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,Z1213,(R u57 Z2074 57),Z2910⟩,⟨⟨Z505,Z3960,Z505,Z505⟩,(R u21 Z1456 21),Z2332,(R u121 Z3144 121)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1656,(R u108 Z2472 108),Z3321⟩,⟨⟨Z972,Z4127,Z972,Z972⟩,(R u101 Z1896 101),Z2693,Z3665⟩⟩,⟨⟨⟨Z284,Z3903,Z284,Z284⟩,Z1235,(R u108 Z2154 108),(R u121 Z2935 121)⟩,⟨⟨Z534,Z3980,Z534,Z534⟩,Z1519,Z2367,Z3204⟩,⟨⟨Z788,Z4070,Z788,Z788⟩,(R Z1737 u50 50),Z2598,Z3412⟩,⟨⟨(R u21 (R Z1059 u5 5) 21),Z4152,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1937 101),(R u114 Z2792 114),Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
