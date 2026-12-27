import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2719956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353990062096) (lf 57349) (lf 57349)) (lf 88521357598865) (lf 1613893) (lf 1958123)) (node (node (lf 110510650499205) (lf 10604077086) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 1925339) (lf 1024053)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 14564368533) (lf 3277077)) (node (node (lf 972865490711134344) (lf 15772221512) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472891) (lf 123710025162911) (lf 3293515))) (node (node (node (lf 4630585349) (lf 10201096216) (lf 4630585349) (lf 4630585349)) (lf 8264866511433774596240) (lf 47834058006599) (lf 8855504637150434525356)) (node (node (lf 112711552966797) (lf 1597603) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 7449747535) (lf 17249050813)) (node (node (lf 7822230220957683957892) (lf 126456051843126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499191) (lf 123709622509769) (lf 3211559)) (node (node (lf 85835946946058649289785356) (lf 125358687682646) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956091) (lf 1585320401457250336) (lf 3539297))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 99517413499013) (lf 8486466157489772093634) (lf 140203907735727)) (node (node (lf 927837190414786694) (lf 16107462768) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243471) (lf 53331750412361) (lf 141304358772929)) (node (node (lf 100615582834835) (lf 15772155968) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136309) (lf 16980336853) (lf 3506485)) (node (node (lf 105014032031887) (lf 15301697636) (lf 105014032031887) (lf 105014032031887)) (lf 140200686117047) (lf 1612349146718330950) (lf 3482023))) (node (node (node (lf 1122313) (lf 10469965852) (lf 1122313) (lf 1122313)) (lf 8486322024707362447522) (lf 128107668906121) (lf 13577312605488510795824)) (node (node (lf 10134659219) (lf 15302197348) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 132505178595473) (lf 3326211)) (node (node (lf 1253401) (lf 15436636262) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 1135030265628426396) (lf 3440961)) (node (node (lf 53328528793617) (lf 16912449643) (lf 53328528793617) (lf 53328528793617)) (lf 11806208975238511067168) (lf 132506789404901) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 131951059927056) (lf 1335429) (lf 1335429)) (lf 123705863954577) (lf 97926681115943859833552900) (lf 68727060930637)) (node (node (lf 92919001391241) (lf 138549069316126) (lf 92919001391241) (lf 92919001391241)) (lf 1532079) (lf 7315497029) (lf 2089191)) (node (node (lf 86321931657349) (lf 131953475846196) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 52232641372183) (lf 3424537)) (node (node (lf 32437673631771) (lf 139651399532616) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138589) (lf 122610245099679) (lf 3359063))) (node (node (node (lf 9463472261) (lf 117657945423896) (lf 9463472261) (lf 9463472261)) (lf 303139) (lf 56630687948871) (lf 69826572574823)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 7449862223) (lf 69826438225983)) (node (node (lf 17044108140551) (lf 12214796342) (lf 17044108140551) (lf 17044108140551)) (lf 34638307581975) (lf 123709622493337) (lf 3162411)) (node (node (lf 86322065875085) (lf 131955757547606) (lf 86322065875085) (lf 86322065875085)) (lf 69823350956079) (lf 9445746397715736690848) (lf 3506535))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (lf 8412490009117514285188) (lf 1646665) (lf 140203773255855)) (node (node (lf 97316510998665) (lf 16912769148) (lf 97316510998665) (lf 97316510998665)) (lf 12819243183) (lf 62128917192781) (lf 141303419248833)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 16980386005) (lf 3473719)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 1071984270166769830) (lf 3375481))) (node (node (node (lf 40133852209157) (lf 10940039198) (lf 40133852209157) (lf 40133852209157)) (lf 128104984289447) (lf 8560262138234951729288) (lf 9445818464107210014928)) (node (node (lf 15944596496403) (lf 16107503728) (lf 15944596496403) (lf 15944596496403)) (lf 11215908654132681342992) (lf 123709085556881) (lf 3547567)) (node (node (lf 84626873552489231146975240) (lf 16107724912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33539064504349) (lf 53332690034719) (lf 3178821)) (node (node (lf 53328528777241) (lf 16107110512) (lf 53328528777241) (lf 53328528777241)) (lf 106115557105825) (lf 132506789404841) (lf 83572547584016)))) (node (node (node (node (lf 1597575) (lf 85772107743256) (lf 1597575) (lf 1597575)) (lf 123705863938201) (lf 117111478853765) (lf 139104396091621)) (node (node (lf 6198790635083801870468) (lf 12080021539) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430754) (lf 1679557) (lf 1892535)) (node (node (lf 117108257235077) (lf 105565330604086) (lf 117108257235077) (lf 117108257235077)) (lf 8855301943827497320592) (lf 1540282755446259734) (lf 3375389)) (node (node (lf 120407194837147) (lf 126458065109076) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472861) (lf 9371954918371161194702) (lf 3539287))) (node (node (node (lf 10000375941) (lf 10201423896) (lf 10000375941) (lf 10000375941)) (lf 1351717) (lf 98531217821735768159698950) (lf 69826572574767)) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (lf 8707709976289488437388) (lf 14966972615) (lf 1720444884026638398)) (node (node (lf 47830433718279) (lf 13087801408) (lf 47830433718279) (lf 47830433718279)) (lf 1396146674501730326) (lf 1008925627905638552) (lf 3309867)) (node (node (lf 12684861581) (lf 125359358771296) (lf 12684861581) (lf 12684861581)) (lf 69823216672799) (lf 129757943210148) (lf 3342701))) (node (node (node (lf 11208302727) (lf 116558702215196) (lf 11208302727) (lf 11208302727)) (lf 56628540137479) (lf 57729259970569) (lf 9372022478413690945710)) (node (node (lf 7674638247921714299016) (lf 12215189558) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 62127843385361) (lf 1157563658807279808)) (node (node (lf 118208171532435) (lf 14228676692) (lf 118208171532435) (lf 118208171532435)) (lf 11511308769138242404404) (lf 16980385949) (lf 3326265)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 57731273498697) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 105563719991326) (lf 84122371432583) (lf 84122371432583)) (lf 792726454291169416) (lf 1695949) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 132505178546321) (lf 3227913)) (node (node (lf 10330428900450345598984) (lf 16913031292) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738221912093) (lf 69825498701903) (lf 3375433)) (node (node (lf 35736342700049) (lf 17046683768) (lf 35736342700049) (lf 35736342700049)) (lf 9445602264933595480224) (lf 128108474212521) (lf 10939924496)))) (node (node (node (node (lf 1089541) (lf 11275534360) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 7822338331541218279556) (lf 139104396091565)) (node (node (lf 9887797121270329483268) (lf 12885426211) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 1679501) (lf 8389500989)) (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (lf 12617949332) (lf 999917878962077846) (lf 3522845)) (node (node (lf 120409073901723) (lf 14228062292) (lf 120409073901723) (lf 120409073901723)) (lf 139100905906333) (lf 53332689952801) (lf 3440993))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 118210990497927) (lf 110621361578709332567638062)) (node (node (lf 113811198713999) (lf 15436374118) (lf 113811198713999) (lf 113811198713999)) (lf 7449485359) (lf 14966972559) (lf 141304359002337)) (node (node (lf 47832446984199) (lf 123158187999296) (lf 47832446984199) (lf 47832446984199)) (lf 12282290327) (lf 14967070875) (lf 3178801)) (node (node (lf 86441664369572614550798358) (lf 15033368672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691405471) (lf 1892455) (lf 3342703))) (node (node (node (lf 11208417415) (lf 126454307012636) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 12101532526851584983048) (lf 62129856716849)) (node (node (lf 1543675923) (lf 13423149128) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715618958) (lf 132505178595529) (lf 3227907)) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228341787) (lf 16980222109) (lf 3326271)) (node (node (lf 53328528793629) (lf 16107044971) (lf 53328528793629) (lf 53328528793629)) (lf 1581121) (lf 66528037642341) (lf 3391869))) (node (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 1044931881915957384) (lf 1695939) (lf 991317)) (node (node (lf 29139004465157) (lf 109963242962996) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766697) (lf 8855446076609906966672) (lf 3293455)) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 69825364418591) (lf 3539273)) (node (lf 88521357631641) (lf 565315) (lf 1925227) (lf 13087408144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910169) (lf 46734412161093) (lf 1941613)) (node (node (lf 92919001325701) (lf 15771877406) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 1053962173398220994) (lf 827477)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 14295802005) (lf 3277079)) (node (node (lf 972865490711117960) (lf 131954818023496) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399665309) (lf 140202833862863) (lf 3342667))) (node (node (node (lf 1409392645) (lf 13087473688) (lf 1409392645) (lf 1409392645)) (lf 8265006124671624773776) (lf 56630687899719) (lf 9298240007368015970476)) (node (node (lf 918828891648401540) (lf 13422362659) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 6375989319) (lf 16980484285)) (node (node (lf 1237015) (lf 12214689846) (lf 1237015) (lf 1237015)) (lf 34638441930791) (lf 123709622509721) (lf 3227943)) (node (node (lf 10478020867438799962132) (lf 126458199326806) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35738356211759) (lf 1585320401457250336) (lf 3359079))) (node (node (node (lf 2617319431) (lf 11275567132) (lf 2617319431) (lf 2617319431)) (lf 125906229502117) (lf 7896134315035445444742) (lf 132507191861423)) (node (node (lf 927837191354318991) (lf 983075) (lf 927837191354318991) (lf 927837191354318991)) (lf 7449600047) (lf 62128917192783) (lf 141304224686305)) (node (node (lf 118207768879251) (lf 131954281152576) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 14698586269) (lf 3522869)) (node (node (lf 122608365592731) (lf 15772450916) (lf 122608365592731) (lf 122608365592731)) (lf 106115691307167) (lf 1612349146718330918) (lf 3506545))) (node (node (node (lf 13745036271623) (lf 138548935098396) (lf 13745036271623) (lf 13745036271623)) (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 15436415078) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 123709085556937) (lf 3350935)) (node (node (lf 18143619768341) (lf 1925187) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026805) (lf 1826911) (lf 3506497)) (node (node (lf 53330676293663) (lf 16913358972) (lf 53330676293663) (lf 53330676293663)) (lf 11806208974138999439392) (lf 128108608659657) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 9664659472) (lf 1597573) (lf 1597573)) (lf 123708011454623) (lf 117111747322053) (lf 68727060930605)) (node (node (lf 110511187435657) (lf 139648580960286) (lf 110511187435657) (lf 110511187435657)) (lf 1925295) (lf 1712333) (lf 2089175)) (node (node (lf 99516339658901) (lf 12080578612) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607889) (lf 188022797295686) (lf 3473689)) (node (node (lf 50029859676187) (lf 117661971955796) (lf 50029859676187) (lf 50029859676187)) (lf 139101174472885) (lf 140202699612319) (lf 3424599))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (lf 319523) (lf 56630687883271) (lf 62129856897103)) (node (node (lf 9961593097067841052678) (lf 14362001443) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12684992653) (lf 14027448519) (lf 210015244632158)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579666835849238) (lf 119311307448473) (lf 3195179)) (node (node (lf 10537361549) (lf 14362280022) (lf 10537361549) (lf 10537361549)) (lf 69823350956063) (lf 1876069) (lf 3539303))) (node (node (node (lf 4765048839) (lf 10469531676) (lf 4765048839) (lf 4765048839)) (lf 8412526040113556504708) (lf 57729796874311) (lf 9372026984762366017710)) (node (node (lf 114910844690577) (lf 17046683683) (lf 114910844690577) (lf 114910844690577)) (lf 16040468655) (lf 53331750395921) (lf 1157564759124345056)) (node (node (lf 100615582834823) (lf 13422362691) (lf 100615582834823) (lf 100615582834823)) (lf 66524816023605) (lf 15101239453) (lf 3506487)) (node (node (lf 8191210140627843104910) (lf 139653278580836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 140200551866551) (lf 1908841) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 11275583518) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 8560262142083443769480) (lf 9445818464107210014896)) (node (node (lf 29139004465171) (lf 1376376) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 132505178579089) (lf 3383707)) (node (node (lf 10330320810210796666888) (lf 983107) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 53332690001999) (lf 3227973)) (node (node (lf 35736342732817) (lf 138554572243056) (lf 35736342732817) (lf 35736342732817)) (lf 869299194305052832) (lf 128108608430249) (lf 85771570872336)))) (node (node (node (node (lf 1335443) (lf 86871619387416) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 125907571875973) (lf 132507057823949)) (node (node (lf 7379382255801213173892) (lf 12080930868) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 15906480325) (lf 1761463)) (node (node (lf 117110136316053) (lf 12214362166) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 1540282755446259734) (lf 3391773)) (node (node (lf 102814874558611) (lf 14227955796) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 8265145767599913156766) (lf 3318163))) (node (node (node (lf 11074117765) (lf 15771828248) (lf 11074117765) (lf 11074117765)) (lf 10773348923200854310916) (lf 118211393167559) (lf 69826438291535)) (node (node (lf 113809185431687) (lf 15301640227) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 16040714439) (lf 141304358756543)) (node (node (lf 47832447000599) (lf 109964048269376) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835849238) (lf 1008925627905540248) (lf 3326251)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 69823216607263) (lf 127558718357668) (lf 3211631))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (lf 10846928735012479320070) (lf 57729796874249) (lf 1974385)) (node (node (lf 7674638256168252850316) (lf 12886278208) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 62128917192721) (lf 3162371)) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (lf 11511308765289750364184) (lf 16980287693) (lf 3244349)) (node (node (lf 18144022470681) (lf 15436021862) (lf 18144022470681) (lf 18144022470681)) (lf 140200551768223) (lf 66528037642343) (lf 3539321))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957412) (lf 1679555) (lf 9445818463007429755056)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 132506252353681) (lf 3326217)) (node (node (lf 10330428900450345582600) (lf 17047249022) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723839311917) (lf 69825498701855) (lf 3424585)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620231053472) (lf 132506789159081) (lf 11275468816)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (lf 123705863905425) (lf 8412634141899923931268) (lf 139104127590605)) (node (node (lf 86321394720901) (lf 12886237248) (lf 86321394720901) (lf 86321394720901)) (lf 7315365933) (lf 15906480269) (lf 208915598770236)) (node (node (lf 117110136283269) (lf 117659958689846) (lf 117110136283269) (lf 117110136283269)) (lf 12148048020) (lf 123709622509781) (lf 3490079)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401632412) (lf 193520556818512) (lf 3473761))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 99517145063557) (lf 127007083520135) (lf 132507192058063)) (node (node (lf 96217938911367) (lf 1925155) (lf 96217938911367) (lf 96217938911367)) (lf 4228243495) (lf 16040714383) (lf 141304359002305)) (node (node (lf 84023517438318590189256710) (lf 125357211287616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 15101288661) (lf 3211569)) (node (node (lf 86441664369572614550765582) (lf 138553498501216) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 140200686117051) (lf 61029942616135) (lf 3375473))) (node (node (node (lf 13355901063) (lf 10469859356) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 12101532530700077023240) (lf 13577312605488510992464)) (node (node (lf 1812111379) (lf 14228455508) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 114912858284177) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 15301640259) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819341499) (lf 1008926177527169180) (lf 3350935)) (node (node (lf 35736342749209) (lf 16108052592) (lf 35736342749209) (lf 35736342749209)) (lf 11806208975238779568176) (lf 62129454227529) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 123155906297886) (lf 110512261111943) (lf 110512261111943)) (lf 1044931881915941000) (lf 1794255) (lf 991285)) (node (node (lf 83418980840616371454885892) (lf 116560312827956) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 1744981) (lf 3522833)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 95509714816837451367415836) (lf 123710025195735) (lf 3162443)) (node (lf 88521357631633) (lf 581699) (lf 893035) (lf 109960827043856))))) (node (node (node (node (node (lf 1106053) (lf 9664552976) (lf 1106053) (lf 1106053)) (lf 123705863954585) (lf 55531042054213) (lf 62129722662989)) (node (node (lf 110511187370117) (lf 131951999451166) (lf 110511187370117) (lf 110511187370117)) (lf 1925293) (lf 1679437) (lf 827445)) (node (node (lf 117108525670547) (lf 12080472116) (lf 117108525670547) (lf 117108525670547)) (lf 106114751733905) (lf 118761551593620) (lf 3375385)) (node (node (lf 1269787) (lf 13422755912) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 123710025097375) (lf 3178833))) (node (node (node (lf 2483134469) (lf 109961363914776) (lf 2483134469) (lf 2483134469)) (lf 8265006124671490523280) (lf 47833655336967) (lf 9298226494919463764140)) (node (node (lf 918828892453732493) (lf 13423108168) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992677) (lf 7449731143) (lf 140754468831420)) (node (node (lf 30238247673875) (lf 15772074038) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930775) (lf 119311441666201) (lf 3309863)) (node (node (lf 10478020867438799962124) (lf 14362173526) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 35738356211743) (lf 193520556703776) (lf 3424615))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 125906229436549) (lf 8486430125394151096454) (lf 140203773452463)) (node (node (lf 1187857) (lf 1335416) (lf 1187857) (lf 1187857)) (lf 91277957943850287122137102) (lf 53331750395977) (lf 141304224686273)) (node (node (lf 87421443301511) (lf 12885884992) (lf 87421443301511) (lf 87421443301511)) (lf 66524816023607) (lf 16980336797) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 131956697071716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117039) (lf 1612345848116068390) (lf 3539313))) (node (node (node (lf 40133852209159) (lf 139648446742556) (lf 40133852209159) (lf 40133852209159)) (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 13577312604388730732592)) (node (node (lf 84672462880915) (lf 1376363) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672337) (lf 132505178579145) (lf 3449251)) (node (node (lf 13745439023113) (lf 1925315) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026781) (lf 53332690034775) (lf 3522881)) (node (node (lf 18143888220177) (lf 17046683755) (lf 18143888220177) (lf 18143888220177)) (lf 141300197744817) (lf 128108608659625) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 125907840344261) (lf 110016382146554406048989228)) (node (node (lf 110512261177481) (lf 1376291) (lf 110512261177481) (lf 110512261177481)) (lf 1532067) (lf 15906513101) (lf 2089143)) (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320616) (lf 188022797295638) (lf 3490073)) (node (node (lf 87421711769747) (lf 123159530176596) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 122609976598687) (lf 3473751))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 1351843) (lf 98530627489893313900199942) (lf 62129856897071)) (node (node (lf 9961593105863934074886) (lf 14362632278) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 15906349229) (lf 14966989007) (lf 210015244632126)) (node (node (lf 47830836387863) (lf 139650191573046) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861798) (lf 123709622395033) (lf 3244331)) (node (node (lf 12684894365) (lf 138552827412566) (lf 12684894365) (lf 12684894365)) (lf 69823216705591) (lf 130307766132933) (lf 3178861))) (node (node (node (lf 9597689991) (lf 13087506460) (lf 9597689991) (lf 9597689991)) (lf 1368103) (lf 44535120453641) (lf 8855513644349823500462)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 62128917192777) (lf 1157564759124213952)) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (lf 66524279119897) (lf 16980385997) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 15435915366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200551866527) (lf 62129454243941) (lf 3449251))) (node (node (node (lf 9739988966106397196292) (lf 98966650126366) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128104984289445) (lf 8560262142083443753096) (lf 8892402629997261095088)) (node (node (lf 15944596496389) (lf 16912810108) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 132506252353737) (lf 3178761)) (node (node (lf 10330428900450345598996) (lf 1597560) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738221977629) (lf 69825498701911) (lf 3227975)) (node (node (lf 53328528777233) (lf 139654083887216) (lf 53328528777233) (lf 53328528777233)) (lf 1153027620231151792) (lf 132506789388489) (lf 86871082516496)))) (node (node (node (node (lf 1597587) (lf 10200834072) (lf 1597587) (lf 1597587)) (lf 123705863938193) (lf 125908377247941) (lf 132507057823917)) (node (node (lf 24740957921293) (lf 12214255651) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 13758931085) (lf 206716307046456)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 11363464596172608667668) (lf 14564384967) (lf 3440925)) (node (node (lf 102815008776339) (lf 15772319828) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3375457))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (lf 99517413531813) (lf 127007486189767) (lf 69826438291503)) (node (node (lf 96217938927759) (lf 15302156388) (lf 96217938927759) (lf 96217938927759)) (lf 3288719399) (lf 13893165199) (lf 1153061708313116862)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 1008925627771322520) (lf 3457327)) (node (node (lf 1302559) (lf 15772418144) (lf 1302559) (lf 1302559)) (lf 96114251527134608856825886) (lf 129757741613220) (lf 3244399))) (node (node (node (lf 10134610055) (lf 123155772080156) (lf 10134610055) (lf 10134610055)) (lf 10847144907794593103878) (lf 12101532530700077023300) (lf 62129856913489)) (node (node (lf 7674638256168252850312) (lf 1376323) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 101553310987325458780586000) (lf 3187075)) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (lf 1531963) (lf 14295867549) (lf 3277117)) (node (node (lf 18144022470673) (lf 138553901154406) (lf 18144022470673) (lf 18144022470673)) (lf 9371810785588751548590) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 1794253) (lf 1024121)) (node (node (lf 46730922074117) (lf 12080144436) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 8855446076609906966728) (lf 3178765)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311901) (lf 69825364451415) (lf 3457353)) (node (lf 53330676293657) (lf 1153027620096835744) (lf 1080992019110461640) (lf 98965710602256)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (lf 123708011454617) (lf 8412670172895966150788) (lf 139104127590573)) (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 11879686309) (lf 1695823) (lf 17249050861)) (node (node (lf 6641530511650192507012) (lf 123157516910646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241058964) (lf 119311441764553) (lf 3522847)) (node (node (lf 981886983818403986) (lf 139652204838996) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 1585320401457250336) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125906229469349) (lf 118211393151111) (lf 132507192058031)) (node (node (lf 113810124955783) (lf 1925283) (lf 113810124955783) (lf 113810124955783)) (lf 3154436111) (lf 8781650092566125265038) (lf 141304358904033)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953558581) (lf 16980386011) (lf 3391797)) (node (node (lf 122606352326807) (lf 139653010145376) (lf 122606352326807) (lf 122606352326807)) (lf 106115691372719) (lf 57731273252903) (lf 3441009))) (node (node (node (lf 13356032135) (lf 15771861020) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 12101532530700077006856) (lf 13577312605488510992432)) (node (node (lf 1812127763) (lf 14362673238) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 132506252353743) (lf 3260675)) (node (node (lf 7896026202252887867526) (lf 15302418532) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819325083) (lf 1135030266031145116) (lf 3375425)) (node (node (lf 53328528793625) (lf 983147) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238779568160) (lf 66527500738633) (lf 3359103))) (node (node (node (lf 84122371432581) (lf 125354929586206) (lf 84122371432581) (lf 84122371432581)) (lf 385069) (lf 1925327) (lf 1024101)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 186922681532436) (lf 3522835)) (node (node (lf 972865490711134356) (lf 126457259802696) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557187765) (lf 123710025195679) (lf 3195211)) (node (lf 106113677910173) (lf 1614019) (lf 909419) (lf 116557896908816))))) (node (node (node (node (node (lf 1204357) (lf 15771762704) (lf 1204357) (lf 1204357)) (lf 106113677910161) (lf 46734143692805) (lf 62129722662957)) (node (node (lf 110512261111941) (lf 10604183582) (lf 110512261111941) (lf 110512261111941)) (lf 1433763) (lf 7315529805) (lf 696373)) (node (node (lf 117110136283283) (lf 15772057652) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607913) (lf 1761367) (lf 3408153)) (node (node (lf 17044376608787) (lf 138551887888456) (lf 17044376608787) (lf 17044376608787)) (lf 106115557138605) (lf 140202833862815) (lf 3391829))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 56629748359175) (lf 1957999)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611185293) (lf 5302181903) (lf 2089087)) (node (node (lf 47830433718291) (lf 131953610063926) (lf 47830433718291) (lf 47830433718291)) (lf 31339772698647) (lf 123709622493385) (lf 3326247)) (node (node (lf 10478020867438799912972) (lf 15772336214) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 69823350956087) (lf 15101272225) (lf 3457383))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 131407143362735)) (node (node (lf 82209907356971112272592904) (lf 16912449571) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702695) (lf 62127843418185) (lf 141304224555201)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136281) (lf 15101239501) (lf 3424567)) (node (node (lf 8191075032088930599054) (lf 15301804132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117023) (lf 13208364209916567142438) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 10603487262) (lf 13745036271621) (lf 13745036271621)) (lf 92919941079177) (lf 8560226109437932765320) (lf 141303419314353)) (node (node (lf 1220629) (lf 1925288) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 114912724066449) (lf 3514795)) (node (node (lf 18143619768329) (lf 16107044931) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 69825498701915) (lf 3547567)) (node (node (lf 35736342732825) (lf 17047576702) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744801) (lf 132506789404873) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 139647641436176) (lf 1335431) (lf 1335431)) (lf 106113677893785) (lf 125908377215173) (lf 110016824868412175078228012)) (node (node (lf 110512261243017) (lf 1376419) (lf 110512261243017) (lf 110512261243017)) (lf 1925307) (lf 14027432077) (lf 1892567)) (node (node (lf 99516071190661) (lf 139650057355316) (lf 99516071190661) (lf 99516071190661)) (lf 8855234388183685070992) (lf 188022327394326) (lf 3522841)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 140202699514015) (lf 3490135))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 1368227) (lf 98531217785703672605851654) (lf 69826572574799)) (node (node (lf 9961593105864873598982) (lf 15033172003) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 15906218125) (lf 16040730831) (lf 210015244501054)) (node (node (lf 30238247673863) (lf 12885450816) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973103861782) (lf 1008925627905638600) (lf 3260715)) (node (node (lf 10537312397) (lf 139652339056726) (lf 10537312397) (lf 10537312397)) (lf 69823216672815) (lf 129757943210180) (lf 3309933))) (node (node (node (lf 10134560903) (lf 109961632350236) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 57729259986953) (lf 9372026984762365821102)) (node (node (lf 7674566190327676371080) (lf 12080971828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 53331750363153) (lf 1157564758318907584)) (node (node (lf 100615985488019) (lf 14227767363) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023577) (lf 15101173917) (lf 3309881)) (node (node (lf 8191210140077751713934) (lf 15772467302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 105015642808479) (lf 66527500755045) (lf 3473785))) (node (node (node (lf 9740205138888510980100) (lf 100066161770526) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 128104984289417) (lf 12175328519692063703106) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 17047027838) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 123709085524113) (lf 3211529)) (node (node (lf 10330428896601853558792) (lf 16912449603) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311925) (lf 53332690001951) (lf 3342663)) (node (node (lf 53330676293661) (lf 16912449656) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620231151776) (lf 132506789388457) (lf 9663963152)))) (node (node (node (node (lf 873787397950718084) (lf 10939990040) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454621) (lf 125908377182341) (lf 139104396091597)) (node (node (lf 42333143965709) (lf 12215148598) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 1941709) (lf 2072701)) (node (node (lf 117108525670533) (lf 109963377180726) (lf 117108525670533) (lf 117108525670533)) (lf 12617949348) (lf 14564384919) (lf 3490077)) (node (node (lf 120407194820755) (lf 131955623329876) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 1843297) (lf 3408225))) (node (node (node (lf 11074183301) (lf 10201530392) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 113812943986823) (lf 110620845065368920025317422)) (node (node (lf 113810124972175) (lf 15435874339) (lf 113810124972175) (lf 113810124972175)) (lf 4228259887) (lf 16040845519) (lf 141304359002353)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 12819292327) (lf 1827035) (lf 3522863)) (node (node (lf 86441664234464075638292494) (lf 131956428636256) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 106115691405495) (lf 1062977070777794724) (lf 3285391))) (node (node (node (lf 13355835527) (lf 125354795368476) (lf 13355835527) (lf 13355835527)) (lf 100617059377319) (lf 12101424440460528091144) (lf 62129856913457)) (node (node (lf 7674638256168252833928) (lf 1597608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 123709085573321) (lf 3195139)) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (lf 4228358203) (lf 16980287645) (lf 3277119)) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (lf 9371806279240076607646) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 1044928033423917192) (lf 1925325) (lf 991333)) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849681) (lf 8265082710607389065360) (lf 3211535)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 33538661785629) (lf 69825364418639) (lf 3490121)) (node (lf 53330676293649) (lf 1597507) (lf 1080992019110461608) (lf 105562780467216)))) (node (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (lf 123708011454609) (lf 1630279) (lf 139104127393965)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 5436465223) (lf 141304224653501)) (node (node (lf 7822122132367603810436) (lf 125356540198966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241058964) (lf 119311441764505) (lf 3227941)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (lf 35738356244535) (lf 193520556818464) (lf 3514795))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 125905424130181) (lf 127008023044231) (lf 140203907735759)) (node (node (lf 113811198828687) (lf 16107044899) (lf 113811198828687) (lf 113811198828687)) (lf 7449468967) (lf 1712209) (lf 141304358904001)) (node (node (lf 87421443301523) (lf 12885778496) (lf 87421443301523) (lf 87421443301523)) (lf 31339772813337) (lf 15101288605) (lf 3424565)) (node (node (lf 87421577519247) (lf 126459138850916) (lf 87421577519247) (lf 87421577519247)) (lf 106115691372703) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127004935774343) (lf 128107668971721) (lf 111225344864161882050265136)) (node (node (lf 1234000593027235859) (lf 15033761888) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446959) (lf 123709085573265) (lf 3293443)) (node (node (lf 7896026205551422750854) (lf 15435874371) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104466222637210) (lf 1135030266031079580) (lf 3408193)) (node (node (lf 35736342749201) (lf 1925240) (lf 35736342749201) (lf 35736342749201)) (lf 11806208975238779502624) (lf 66528037642313) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 126454441230366) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 1794243) (lf 1024085)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766673) (lf 14564368581) (lf 3227925)) (node (node (lf 972861642219094152) (lf 13422649416) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187741) (lf 123710025162959) (lf 3244363)) (node (lf 123705863954589) (lf 1630403) (lf 1941739) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf7222fc45f09e9 0x23424fac1d7074a 0x108c28549f7868a 0x24842e9892693f3) (w 0x1c243e6879893f7 0x9041c9831e93fb 0x8ec18f4241822a 0xec435749ff822a)) (q (w 0xeec1e282909403 0x1bac3c485108777 0x15bc501c1710e0a 0x281e2b78510940b) (w 0x1e22504c3890631 0x28363b88a0b8fbe 0x1c14507c7df0e89 0x284e0b68a11865e))) (q (q (w 0x15cc5004a1581ee 0x1f663ed87d89403 0x1ab250bc13302d9 0x2cc0684a198c52) (w 0x1c1250dc483014e 0x287e2868a1d9416 0x1f843574a2182e2 0xcba511c78b0dca)) (q (w 0x1f7c3ee4a25826e 0x28a6511850c944f 0x1462515c1370af2 0x1412516c57f0866) (w 0x28c608d8a2f8822 0x2402503c12d140d 0x28ce484890d0c22 0x26ec4a3820b1111)))) (q (q (q (w 0x28de1028180946b 0x28e61dc83c30521 0x266251dc2030301 0x20dc51ec9850a56) (w 0x103c11e85b6947f 0x26e429689849483 0x1f6c3894a43906e 0x2512522c7970e27)) (q (w 0x291e4dc88870416 0x1df2524c7db0ebd 0x292e23786f70fae 0x1f74526c7df0f29) (w 0x1cfa528c5a3149f 0x1e542d1473f8f9a 0x2956345890e94a7 0x168a52bc5d30cc5))) (q (q (w 0x1d8c52cc6e70f3a 0x297621c805e94b7 0x27bc4f886bb1289 0x1e9c3e0878c94bf) (w 0x298e3ed878694c3 0x16ba532c40f08d1 0x29a62078a678c22 0x29ae499852b1269)) (q (w 0x1e22536c5f10b5d 0x1e242854a4d949a 0x142a538c6eb14df 0x1e7c3ce4a73949a) (w 0xf7a53ac7630f3b 0x1b9c3f24a5b94b6 0x8f44e1829094ef 0x146253cc22d046a))))) (q (q (q (q (w 0x14ac48c4a7b8872 0xe9c3574a7d922e 0x2a061a2832c94ff 0x1d72541c7df0eb9) (w 0x44c4284a85941e 0x7e40bc4a87908a 0xbe41484a898216 0x26541dd899c9517)) (q (w 0xaf41964a8d9152 0xc1c1fa42bd8582 0x2a460fc81c6951f 0x2a4e46d8113119d) (w 0x2a564ba811311f1 0x246254bc7df0f75 0x266254cc8f10226 0x1c5a54dc90b0226))) (q (q (w 0x44c4ce47178dce 0x8f418b4a9d921e 0x24240898996953f 0x1cc43c987809543) (w 0xc62551c27f08de 0xc1c1f64aa5820e 0x2aa621c8016954f 0x732555c235063d)) (q (w 0xf1c1f94aad8406 0x1b8c3994aaf8406 0x97419d473384fe 0x17a559c3bf1563) (w 0x43447d4ab584ba 0x1cf2543ca870216 0x25b400b473d8fb6 0x176441647db918a)))) (q (q (q (w 0xe5c18c496d906a 0xcea55cc119156f 0x2a0c3ee4abb84ae 0x2af611e831c9507) (w 0x9da554c3ff1551 0x1f2a55fc22d045e 0x2b063b087cb8f9a 0xfd2561c57b14f5)) (q (w 0x1462562c3070d8a 0x1f7c3d14ac78b02 0x2afc2f988c08f47 0x2b26308866a8fbf) (w 0x1f72398c73104fd 0x97c13c47dd952e 0x12442414a978bd6 0x2b2e2d484b10a6e))) (q (q (w 0x2b3617c823504f5 0x1432567ca831431 0x1e543c4c6eb0f12 0x5a569c5a315a3) (w 0x2b4a439c86910e6 0xc1c13c4ad58ada 0xe441fa4ad78be6 0x2a141ee4ad9841e)) (q (w 0x2b76045817a95b7 0xcaa56fc1ed0b41 0xe9c196432b950a 0x2b8e3ae83dc95c3) (w 0x2b6e1d38adb0659 0x1642572c1090305 0x7340e284b10a72 0x2ba620785b295cf)))))) (q (q (q (q (q (w 0x1e2a575c1e31025 0x2bbe3f08aed8f9a 0x1f343b94af18a16 0x116c57ac79915e7) (w 0x1d1e3e6874695ef 0x1abc1968af98fc2 0x29be2b68a6e95f7 0x16bc2d982a90c45)) (q (w 0xa8c154827a95fb 0xe541484aff8c46 0x1e2c2854b01870a 0x15b428546e58dca) (w 0x2c0e30d85b08f17 0x16c2582c33d0659 0x293c3574b07847a 0x71c1ae83d49613))) (q (q (w 0x1b8c3704b0b839a 0x1b8e3cf878e8dc3 0x2c12586c1030631 0x29d41ee4b05874e) (w 0x167a588c59f161f 0x13342d24a7394e6 0x2c56526859e9627 0x1e3c373874b0661)) (q (w 0x28160968a048dcf 0x1c3a3bbc79f0eed 0xe3451c470f8dd2 0x2c5e0fe83f507e6) (w 0x169258cc4d30b45 0x1b640014b1b897e 0xb1c1f646d98db6 0x123431246db859a)))) (q (q (q (w 0x722312c66b0ce2 0x1ba43a64b1d831e 0x2c7e12d82908e9b 0x1d0a590c34315c1) (w 0xc141f546e98dd2 0x2c8e12183168e87 0x1152592caf50b49 0x1cb413f4b27899a)) (q (w 0x1dfe3bf846e8e5b 0xa42594c37d0521 0x1efa1c9c3930706 0x2cae3cd87bf8f82) (w 0x233a596c68311c1 0xdc18c4b2f8d0e 0x2cce15283189663 0x2cd61a4834311e1))) (q (q (w 0x2cd4488833f11e5 0x4ac1d88a14966b 0x1c2c3e08774942b 0x2cde4fe85a48eeb) (w 0x18742d84b3982e6 0x7d40f488489677 0x2cfe5318706967b 0x1b4e36a86d30005)) (q (w 0x143a36ac3bf07d5 0x287428746e78dce 0x2d0e0998a171683 0x1e3e3c78a770d55) (w 0xcc253bc20707d5 0x7745024b458266 0x1c263e68708940b 0xcca5a3c16d0ec2))))) (q (q (q (q (w 0x2c543c54b49874a 0x29243c34b4b8ada 0x2926096886e8f0f 0x29ba5a6c06902e5) (w 0x29be2d187950dd6 0x16ca5a7c6590b45 0x19f44c74b51882e 0x1bac3a2833096a7)) (q (w 0x1d1604e80d28dd7 0x2d562888a4d0b45 0x23ba5abc30301a5 0x3925acc8dd0ada) (w 0x2d760828b5b831a 0x2d525afca750b49 0x1f40674b61899a 0x33424784f496c7))) (q (q (w 0x22406a4b6581aa 0x28ae1d88a2a96cf 0x3325b4c0e3038d 0x26c5b14b6b859e) (w 0x2db6047818296c7 0x2ca25b7c2e707bd 0xa941cd4b29870e 0x2d9e1848b66854b)) (q (w 0xf8a195c32b07c1 0xeac3574b47968e 0x12343354b718af2 0xbcc5944b738ce2) (w 0xeea5bac3f307de 0xe2c35283ef0c3a 0xfd417f83ba96ef 0xa8c3524b7987de)))) (q (q (q (w 0x2df6268845a96f7 0x1aaa5bfc0b501a9 0x62c5514b818c52 0x1f343f041898312) (w 0x2cc659883169707 0x2e161c589e31651 0x2e1e1bf838d0521 0x2e262e38a610a1d)) (q (w 0x2e2e1418249062d 0x2a8a3bac77502d5 0x11625c6c6330c6a 0x1f343de4a0d941a) (w 0x2e3e17a83f28f7b 0x28e25c1cb830f49 0x2e461f783f50602 0x16a23d3c7c10f4d))) (q (q (w 0x15fc2d44b938b02 0xd6c1524b9589ba 0xc7a152c31b0632 0x1ef43b94b978216) (w 0x1ef616383f28ee7 0x2e661c38b291472 0xfbc1fa82ff1471 0xbcc05a82d89737)) (q (w 0xe1c5948b991472 0xc041484b999736 0xfbc1fa83b7077a 0x2e7e50587c8973b) (w 0xd7a5d0c3b70521 0x2bbc2864ba3831e 0xac016831e95df 0x19d433c899a974b))))))) (q (q (q (q (q (q (w 0x2ea630886a4974f 0x2eae4cb86291321 0x11725d6c1130a09 0x13b43384baf89a2) (w 0x1b840014bb18bda 0x69c04a81888dc3 0x171a04ac1d50346 0x2d40e641898846)) (q (w 0x2ed605880d49767 0x1ac25dbc2450635 0x2ee631483df1506 0x18a4331877308b5) (w 0x2ccc18d477389a2 0x1c002815e9667 0x15e41d58bb882bf 0x2eee314865c9773))) (q (q (w 0x7323b2c7670ec9 0x2ef61e7833b059e 0x2dc25dfc4230b89 0x12f25e0c57915de) (w 0x108c5c44bc3816e 0x103c1244b898c52 0xfca5e2c31b0a0a 0x1e925e3c20b1472)) (q (w 0xe0414847a58f9a 0xbc28247cd871e 0x2f2e1df833a9793 0x15e43724bcd849a) (w 0x1d9c38e46e58fc2 0x2f3e56083e08e3b 0x2f461c3830107e9 0x9825e9c38b0631)))) (q (q (q (w 0x18043284261845e 0x111e1ff84468ca3 0x192a326c6010c99 0xffc220464b8c02) (w 0x11161ff84448883 0x1072221c3ff0885 0xff420c441d87fa 0x106e1fe841a8833)) (q (w 0x992516c5211459 0x8bc1314265845e 0x193e300864e84c7 0x188a310c5ff0c41) (w 0x8b412446238bfe 0x91e11682468493 0x2eb2125c22d0495 0x42c5044bd58a3e))) (q (q (w 0x183e2fd860e9413 0x94a306c5fb0c19 0x8ac12a42538456 0x10261fc840884ab) (w 0x10c2216c3fb0859 0xfec217443187f6 0x18e62fe8638885f 0x8ca31bc5fd0c6d)) (q (w 0x54c55942298452 0x2a5e03d8a968467 0x2efa559c20d16c5 0xe545bd4b638ba2) (w 0x2b2e1fe8aca96f7 0x2bfa50ac33f1429 0xa345c54aff8bfe 0x2e2e1038b9a851b))))) (q (q (q (q (w 0x2e325c4c5d51711 0x81c5cc4b8d8bfa 0x1dce2ea87729733 0xa50dc0111435) (w 0x1b5c00146df8dbe 0xe36e80028daf 0x9fa06fc6fd01bd 0x1cac13f46dd8e52)) (q (w 0x9fe397827e8dfb 0xb12394c7350589 0x1dec23742c58e6e 0x1cbe3be846e8e57) (w 0x11ba39ac78108dd 0x1f04394446f8f06 0x1c363cf870c8e53 0x1c6238dc79f0e35))) (q (q (w 0x1d9c37d47198ece 0x37e3b380de8df7 0x1b72162c7670589 0x1f5439546dd8faa) (w 0x1b5e3eb86d68e57 0x1cba37ec7d70df9 0x1f1c378472f8fae 0x1bfe3e386fe8de3)) (q (w 0x1c8a38fc7c70e3d 0x1f1c3b547238f8e 0x1d9e3e3876c8e6f 0x9fa001c7b70005) (w 0x1e4c37c427f8f6e 0x1b7e3c986de8df3 0x1d6239ac7930e69 0x1d6c39347598eb6)))) (q (q (q (w 0x1bce3ad86f28e4f 0x5a3a8c75b0ea1 0x11e400b475b92ca 0xff61fe801688f3) (w 0x5a3b5c89d002d 0xffc00b43f787ee 0x11ce239801687ff 0x5a23fc47f002d)) (q (w 0x257400b476d91ae 0x1df64a680168ef7 0x5a3c0c951002d 0x25c400b47839262) (w 0x1e7e4b980168f27 0x5a3dbc969002d 0x245400b47c192aa 0x1f564b080168f8f))) (q (q (w 0x5a3ebc823002d 0x23dc00b482392b2 0x1fe63fc8016913b 0x120a00bc84d002d) (w 0x22842414015802a 0x2e0058482909b 0x2132008c0110905 0x22f43ad4483917a)) (q (w 0x1dae113876a8eb7 0x1db21fbc89f07ed 0x22d43bd476d911e 0x1df6452877c8ef7) (w 0x1e0a3c0c8a90f01 0x23243c947839136 0x1e7e466879e8f27 0x1f023dbc8c10f6d)))))) (q (q (q (q (q (w 0x225c3e347c1915a 0x1f5645c87d48f8f 0x208a3ebc8170fad 0x224c44e48239162) (w 0x1fc63f887f8909b 0x2dda00bc841002d 0x1450d47f98d76 0x2ccc0168248913b)) (q (w 0x543ed489f8636 0x22864ef800b0022 0x22f60a581410fb5 0xcba46bc3a51449) (w 0x24563f388f78e9a 0x92a498c23d0635 0x17ac54b8277053a 0x2b041ee494d84be))) (q (q (w 0x404088876c92a3 0x13b42f9846a92ab 0x257633b898e92b3 0xd2c47849618cf2) (w 0x108c4814965868a 0x18a4481496991f2 0x8ec18d49719212 0x24242ec890092e7)) (q (w 0x272c2ec89ec9437 0x247c2ec8926944b 0x26242ee89ca96ef 0x21f42ee88749737) (w 0x17642ef897a97af 0x247c2ee891697b3 0x263c2ee897497b7 0x173c2ec89d097bb)))) (q (q (q (w 0x2f8633b89c897bf 0x19ec4804be38cea 0x5043b64be58cee 0xbfc5d04be78296) (w 0x2fa61fa83ef05e6 0x2c4a5f5c3bd07e5 0x14742824bed83ea 0xb2416980cc97df)) (q (w 0xa3401b831697e3 0x2dec1648291051b 0x2fce5e983f507de 0x13f25fac4cd08b9) (w 0x3c40b98b3f967e 0x2c96592845c97ef 0xc5c24b82a90c41 0xe2c5f94bf98d4a))) (q (q (w 0xa36146831897e7 0x2fee17f82f30521 0x1aba5fec1250db1 0x13242374bff8ace) (w 0x40c3c04c018986 0x3016302865a9807 0x3922b4c5690b3d 0x301e081818d02a2)) (q (w 0x4f609e80030e05 0x302639a87af0c1d 0x2ffc605ca4f0b3d 0x4941974c0d8ace) (w 0x30463498928981f 0x167a609c1d107dd 0xf1c4374c158ace 0xf044454c17925a))))) (q (q (q (q (w 0x188260bcc17077e 0x9fc3aa4c19892e 0xc380475586f6 0x1fdc0fd88488e03) (w 0x307631485c29837 0x307e1d885730d61 0x3086083811b07ed 0x2282611c43708c9)) (q (w 0x309635284970a82 0x309e2c685891141 0x1702614c0e90dbd 0x543c14c2b8c52) (w 0x1e7a616c00b0022 0x30be4f3800b0022 0x30c604d808101ad 0x3325dac0751769))) (q (q (w 0x1692619c0b1013a 0x17f432d4c358992 0x4bc5fe4c378bf6 0x29ee0aa8a7a97fb) (w 0x1d5a61cca270d5d 0x9fe1ab83b504fe 0x1f6a3abc58d0a31 0x1f6a5dacc31176a)) (q (w 0x1ab261dc15102aa 0x1a9261ec2b70572 0x1cac3c24c3f8d76 0x18041688b008f0b) (w 0xad41994c41845e 0x1c0407d4c43856e 0x128c25485c08e03 0xe2c1c488628953)))) (q (q (q (w 0x311e38787d2988b 0x249a624c38b062d 0x312e49589110d8a 0x1aba626c6191471) (w 0x1aec4a14c4f8742 0x1b144f64c518d6e 0x27ca629cc511292 0x314c4f589470d7e)) (q (w 0x3156623869498a7 0x1c0262bc3a107b9 0xec1fe4c5981b2 0x3176267845c98b7) (w 0x92262fc1070ef5 0x443bd42498c32 0x1e4a630c00b002a 0x1ddc3e84c638236))) (q (q (w 0xe2c4648b8498cb 0x316e1168c5a970b 0x2b061f18ac10d29 0x1aba616c9411859) (w 0x12442af4c678ae2 0x18643524c698a0a 0x34a636c39518d7 0x2032637c0b709c2)) (q (w 0xffa638c7eb0aae 0x1ebc3064c73802a 0x1ee431b460d8e6a 0xfc462686728f5f) (w 0x315e1b38c56989b 0x1f0263ac6b718d9 0x269c00a800b0022 0x31e61de83ec98ef)))))))) (q (q (q (q (q (q (q (w 0x31ee2d18af508b9 0x21825dac1fb1769 0x2bdc2d24c7d86ea 0x1c243b083dc95ef) (w 0x30ec613851898ff 0x320e507832e9903 0xc62642c3c70d69 0xfc2643c3890232)) (q (w 0x3132644c30b040e 0x1b1418584f1040e 0x322e31386aa989b 0x3236091841f0a31) (w 0x323e26c84e51141 0x324628284910835 0x31aa605cc0b0d5d 0x316a649c2911602))) (q (q (w 0x159c39a4c958022 0x159c3bf4c978ae2 0x546174c998ae2 0x29d42cf4c2f93ce) (w 0x2dd416a8b289937 0x2e661038b8b1732 0xa42265c4cb0b49 0xc5a180c30105ea)) (q (w 0x31b41dd4c9d845a 0x327e18083ec98db 0x5a650c11f0635 0xfd2651c1190236) (w 0x10e46394ca58616 0xbdc0694c738866 0x5400887b6994f 0x320c3ae4ca993b6)))) (q (q (q (w 0x32b608383fe9957 0x320a651c1071945 0x12b42354c83874e 0x11ac0178462995f) (w 0x320c3ae83e09963 0x41c2824cb3874e 0x32de56783e0996b 0x32e62cf8a4f0d55)) (q (w 0x32ee17b80b501a5 0x32f608c83930631 0xc5a64fc28d193d 0x9263528b310492) (w 0x168a62ec06b18b9 0x128e26084550946 0xc7265fc06502e1 0xe941974cc18232))) (q (q (w 0x12a42d14cc38256 0x3316025842c8953 0x12a4250849f0b81 0x12863d98638893f) (w 0x12a606a802901a5 0x2d22663c2e107c5 0x11d42ae4b498256 0x1a2c477455d8ac2)) (q (w 0x33263ce87d08ac3 0x1412665c1370a19 0x2a4c666c40f0a56 0x19dc33c88e111b6) (w 0x1a4447189f911b2 0x4b409b881911a2 0x21aa667caed0626 0x48c66785c3179a))))) (q (q (q (q (w 0x2d6457687a50a1a 0x1a4447185070d1a 0x35401480a6979b 0x7bc2cf402981a6) (w 0x322e645866c999f 0x35a668c1230675 0x42c18c4cd3814e 0x335e26b85a899ab)) (q (w 0x2cbc46d4cd98b0a 0x336e25a8446965f 0xc424c81af014d 0xc606780d50542) (w 0x60a0d7c67711c1 0x23b266ec085021e 0x19e446d4cdf8cea 0x338e33a88ea99c3))) (q (q (w 0x23aa672ca271431 0x15e42864ce78cf2 0x33ae34888e299d3 0x1524676cce711b5) (w 0x1f341808bea99df 0x23aa5cecb9d0702 0x1efc32d4beb8cf6 0x23ac6778cde99e3)) (q (w 0x1dce211877299df 0x23b2679c6130ce5 0x1a344684cf599c6 0x2b4e2668ad299ef) (w 0x29ca568cad10b3d 0x33ee4718cf98846 0x1ac43f087a50b85 0x33fe66485a299fb)))) (q (q (q (w 0x60a5cec6c51739 0x282c4fc4d0180fa 0x143419286ae9a07 0x1992682ca0b144e) (w 0x2cb446d4d0789a6 0x2f9e5db8be6965b 0x13342b7842316a9 0x51403e876c9a13)) (q (w 0x8040be8183027e 0x34360a281809a17 0x1ac2687c0710402 0x3fc3b64d118c52) (w 0x342e6878d0b021e 0x198c689cb2b0b49 0x33c6678879a9a2b 0x345e5e883bb07dd))) (q (q (w 0x7b44358d0b0fe5 0x175c4714d0b83b2 0x9245fc4d1991b2 0x23745ac8cfa8493) (w 0x27dc34686930d22 0x342c46988d911d6 0x210c1c5803b178a 0x155c18c831b1666)) (q (w 0x33bc46f888f175a 0x2fac4678ced0226 0x5f40278182978b 0x2f165e28cf497d7) (w 0x23a267dc68d16b1 0x346e4718d0b8ba6 0x33b268ec09d01ad 0x233a68fcbc50a56)))))) (q (q (q (q (q (w 0x2a4c5e94d218cf6 0x23ac691c67b119e 0x33d44758ce109f6 0x349e1c58cde9a4b) (w 0x90e30a82430b61 0x2b42694cd050f29 0x177c4744d2b83b2 0x34be3498cfa9a5b)) (q (w 0x1e2a694cd290b45 0x13ec2974d31883e 0x141c68f8bc519de 0xe745f3833a978b) (w 0x171435788e1049a 0x1b8c3d387e50cee 0x175c21189f90f1a 0x1a4434688e311de))) (q (q (w 0x233c549850719f6 0x2f14475834b13ee 0x347c46c8cef11be 0x27da5e2cd2511a6) (w 0x2f1446e88eb0d26 0x14324fbcd2511a6 0xd3c4754bc58246 0x19ba5f3c9f71032)) (q (w 0x108c2884cef897e 0x23ac1a38cf699f7 0x1e6268fc9f71032 0x174c314859f179a) (w 0x1a4c34888dd11c6 0x234c68f88ef1826 0x233c1a388d117ce 0x304e4fb8819069a)))) (q (q (q (w 0xefc43581dd1815 0x2ea44744d25873a 0x23bc6928c130492 0x23445f388d31a3e) (w 0x20641a688cf068e 0x1f843554c1393ee 0x238c2e98629179a 0x23a4349869111ba)) (q (w 0x2f9c4698c130d8a 0xd1c4688d1f11de 0x27dc40c834d119e 0x233c69388eb19be) (w 0x27dc40c88eb069a 0x14325e6cbe711a6 0x1a444684be78266 0x298653085c49827))) (q (q (w 0x1ab23eec7dd0cb5 0x34bc4684d1f875a 0x20645e688eb068e 0x1ac3b949f793ee) (w 0x2ebe0358bae8ee7 0x143a5e6ca0b0a1d 0xb1c1314d258846 0x19d42a488ec9a4f)) (q (w 0x237c699c8eb1a5f 0x1ab24fbcced13ee 0x15945684d359706 0x34e6115832c9a6f) (w 0x2e8269dc1330a1d 0x1f225d0c3ed18f2 0x7a45fb4c79941e 0x7a459f816c97ef))))) (q (q (q (q (w 0x20c5724b3f81e2 0x34f60f485a495cb 0x5b269fc0ef02d9 0xf826a0c34303ea) (w 0x35161d28d438686 0x288a6a3c0f109f9 0x34ea511c56d074e 0x15b46674d4987f6)) (q (w 0x23de47b8790999f 0x7326a5c6410d69 0x2c626a6c6b505ae 0x15bc6954d4f83c2) (w 0x19e44a74d51826e 0x355633a896e9aa7 0x2c9a6abc67b11e9 0xfe61fc83fb0bbe))) (q (q (w 0x14ac4a98d3b1041 0x256a1fdc3fb0a3a 0x2e7c34a4b278cee 0x160c35a4b9f9a76) (w 0x2c1fb4d598c7e 0x18422c4d5b802a 0x25bc2a4894e9abb 0x5f26afc6750cf2)) (q (w 0x23c0bf4d618406 0x359663286949ac7 0x1ad26b3c40f0a09 0x163c35a4d698b0e) (w 0x282c69d4d6b8c7e 0xe3c3524d6d8f92 0x84c06a4d6f8c3a 0x35ce30885b09ae3)))) (q (q (q (w 0x5b26bac4df0b51 0xe946054a1d943a 0x80456e4d7783ea 0x35e60788b4295bb) (w 0xcba289ca1d0a25 0x5e250ec12b067e 0xf726bdc2010112 0x78c2cf4cab9956)) (q (w 0x35fe0ee859e9afb 0x286250ec3b11439 0x10f428c4d81874e 0x1d2a6c2c1551b07) (w 0x330c1d281b90e36 0x5c238dc3430256 0x103c2d74cc380d6 0x36262b68a7e9b0f))) (q (q (w 0x9e26c5c56d1701 0x14ac5d64d8d80ee 0x2fbe2078bee9b1f 0x19dc33c895b129e) (w 0xfe42ef8d649b23 0x35960f98b1887f3 0xfaa6c9c67912d5 0x1f2434a4d959472)) (q (w 0x256c1c58abc9b2f 0x366633a867712de 0x172c21c8a6512b5 0xfec34a89530cee) (w 0x1e6450587cb1a92 0x29ea1fdc3470f2a 0x76c38d4a658b1a 0x366e2c08a7a8e37))))))) (q (q (q (q (q (q (w 0x3676271840d08c9 0x367e1d281db07b9 0x35526d0c3070ce5 0x235411e85b10c22) (w 0x36962f788d49b47 0x2b0c0084da39b46 0x368c5934ac3945a 0x258c0088d5a9b47)) (q (w 0x360e0a68d829ab7 0x53421c8d9d1585 0x17c446a4ac380f2 0xabe15786229b3b) (w 0xf6a6d3c2450b65 0x12bc35a4da9874e 0xe9c1974dab895a 0xb9c26886629b5b))) (q (q (w 0xab615686229b5f 0x1d821fbc10107ed 0x357c4b54db195e6 0x19863df86609abf) (w 0x1ac26d9c3a70d59 0x23c44f4db594a2 0x13ac04f80d69b6f 0x36e61cb8ba889d7)) (q (w 0x19aa6ddc4d90ce1 0x25aa6dec673095e 0x172c34a4dbf8cea 0x2c1e58388d49b83) (w 0x25ac6ab8da312d5 0xfec58d84649aaf 0x155c42581e9081e 0x23d461084370a02)))) (q (q (q (w 0x154c2a08d5b0cf6 0x19e44a78dbf12de 0x355c4b383f91296 0x357c4ab8913068e) (w 0x1ec46a43fb92d6 0xfe44a58c2107f6 0x244c1a38d5712ce 0x19e44a7867b11ea)) (q (w 0xfee6af895712d6 0x174c233843512bd 0x1a5403084bf0b96 0x1e543e481710b4a) (w 0x4cc3c88a0b0e1e 0xfec6c889531a92 0x154c6ad884b03d2 0x36fc4b785410aae))) (q (q (w 0x252c33c894f081e 0xd1c6ab896707f2 0x25ac6af89571226 0x25aa1fdc96b164e) (w 0x103c231484b8cee 0x254e21984d90bda 0x23d24afc6430cd5 0x2c9a583c67b160e)) (q (w 0x2c1a610c96b1b4a 0x25ac425895b0c22 0x359a4b3c9671842 0x10d423543f787ee) (w 0x2c1e0f783dc886b 0x11a403c808507ed 0x2ba21fbc40f0a56 0x2eb40478085048e))))) (q (q (q (q (w 0x14ac1fb84ab08da 0x256c6c3861d081e 0x259c1fc894b1096 0x255c2a985411ab6) (w 0xfec410896b1abe 0xfdc6ce8b2687ef 0x255c4b383f91296 0x36621fbc96b1abe)) (q (w 0x235449788f50226 0x25ac1fb83450682 0xfde1fd88211226 0x1e41fcc4ad08c9) (w 0x35521fdc14d0a32 0x167a1fbc96b07ee 0x36ac337484b8ade 0x25ac1fb8d529227))) (q (q (w 0x24be07f893087ef 0x359a4a5c4ed08d9 0x1e40c049578202 0x11b2593c14b12cf) (w 0x44c18d4c21811e 0xbc01c817e9a93 0x11d623a85949aa7 0x23546aac23d1a91)) (q (w 0x19ec33b88f512b6 0x355e0898bd292b7 0x6024adc95b12d5 0x364c4a74d5b811e) (w 0x36dc0bf495b92b6 0x364610881789abf 0x11926c9c19506bd 0x124c20e4d998102)))) (q (q (q (w 0x1e026cec4631962 0x2654008800b002a 0x36961e68ba29b47 0xc0c17b82910726) (w 0x3fc08787809b6f 0x193e165864e9b7f 0x9e2545c2ed1515 0x10726e1c25b05e2)) (q (w 0x2a8a6e2c0390a06 0x91a6e3c3ad075e 0xe5c4244dc98076 0x171415f82529b97) (w 0x136c5e142538b82 0x116c0b385a29787 0x7dc0f187ec82cf 0x2bae0fa8aea9b9b))) (q (q (w 0x2c00880150fad 0x3845b44dcf9066 0xd761ae819c96d3 0x374626b84e30021) (w 0x374e2eb85df13a1 0x37565078133065d 0x32a64ed800b1951 0x9c26ebc1d31a7d)) (q (w 0x71a6ecc0370056 0x14ac0c1435d86ba 0x7842d14ddb811e 0x22c2974ddd899e) (w 0x19326efc17902fa 0x1432326c2d70976 0x2244464de18ada 0x2dc26f1c2e70fde)))))) (q (q (q (q (q (w 0x31fc0b64de5944e 0x379e14f827098ff 0x2efa6f4c5730b3d 0x307445b4bbf8456) (w 0x22342f285ef117e 0x1f243d185cb0456 0x37ae08d8972983b 0x230a6f6c51d1461)) (q (w 0x19dc4594def8cea 0x31246f9c23d1be3 0x230c6f788c71beb 0x230c2f78df09bef) (w 0x9c403987ee9bf3 0x2b0412c82db05ce 0xd84580876b069e 0x352418b8107102a))) (q (q (w 0x19dc459823d1262 0x2ae46f5883f03de 0x172c46188bb044e 0x37dc44c8def118e) (w 0x229a6fbcdf9117e 0x230c6fb8df98cf2 0x9b45d04df7911a 0xe2c45d8227046a)) (q (w 0x31246fb88af0d8e 0x2e864468def118e 0x37de2e586951185 0x37c460e868d1195) (w 0x37c260ec8c31bee 0x230c4468df19262 0x37ee0898df89bef 0x30741a788151bee)))) (q (q (q (w 0x2e864618ba11132 0x307607f810f0ed5 0x37de11d802b04ed 0x1dac0278df304ed) (w 0x2e8407083391bee 0x19d446343399186 0x230c45d82271602 0xb24139476b862e)) (q (w 0x2e843b582570676 0x4b45e043398672 0x230c6f983388ed7 0x1ed219cc8c31be2) (w 0xce44464ba18ece 0x231c53488a68673 0x22ca6f8c6750cf2 0x19d433b88c70c22))) (q (q (w 0x22cc11e8d729be7 0x37fe2e585dd1bfb 0x229a700c5c3116d 0x380e46186790a92) (w 0x38162a686210d49 0x2c04703cc1d0631 0x382613b825b04be 0x37fe2ef8dff117d)) (q (w 0x382e5708a0f1b2d 0x22cc11e8ae91bf1 0x38362ec88a31bf3 0x22326ffcdff1119) (w 0x38461c58e0f953e 0x28e2709c20307dd 0x80c1fa83ef16f6 0x38561c588bb044e))))) (q (q (q (q (w 0x1fba6f8cdf11165 0x12fc27885a303ee 0x385c6f986689c2f 0x189c28488a30be6) (w 0x8ac2e185c5177e 0x1f443ce87c90f46 0x172c2e78dfc8a13 0x1a2c455888d0a12)) (q (w 0xcc44658e03115e 0x225446187d30e9a 0x327a284c22b0672 0xe2c1f68ba9060e) (w 0x229a2e2c8bb044e 0x223445188b31482 0x37fc2e786791be6 0x1424520c6950b96))) (q (q (w 0x1712284c899068a 0x2efe45d822718da 0x31e65208c791a71 0x230c4658bbf0a11) (w 0x228a284c339112a 0x172c6ff86771be2 0x1a2445b4bbf8d2a 0x381a284c8cb0a12)) (q (w 0x377254bc307152e 0x15cc54b88a31612 0xfb443387ef073a 0x2a3c1838e150432) (w 0x226440a888d0716 0x22545df8345068e 0x22bc46185090672 0x28044334a979c06)))) (q (q (q (w 0x142419c88951c2a 0x1f245138e03115e 0x8ac1a28ae09403 0x22341ce8aa6993f) (w 0x280440a83471a72 0x1d3464f88990716 0x225446185090fa6 0x2af2500ca970672)) (q (w 0x19dc45388b30226 0x22341a388150cf2 0x230c453c339112a 0x1f245204a978716) (w 0x2a5c63c4a41941e 0xce444a85c5073a 0x171650088b71186 0x22641a28a41193d))) (q (q (w 0x142450088b70b8a 0x14264618339112a 0x17644518df91119 0x1a542e58dff0b8b) (w 0x28064618509117e 0x22cc047823d1c11 0x1764451888d116e 0x89c2e58dff0ba6)) (q (w 0x142445f88c31176 0x290633b88c29147 0x1fbc12c8c1d1af5 0xb6c6f182e704e2) (w 0xe5c41f81ef1582 0x22ec11383611602 0x142445f8e03115e 0x228c11583310246))))))))) (q (q (q (q (q (q (q (q (w 0x223452088b3047a 0x1d3469c83a510ce 0x22544618a010fa6 0x37ec55e48a38672) (w 0x22cc461888d1146 0xe2c54f48a39482 0x22cc45188991403 0x230a451c88d1482)) (q (w 0x22aa520c88d1bea 0xcc446581330d16 0x3832455c22b1642 0x1f2434a85cb1bfe) (w 0x226444688ab141e 0x225445188151482 0x230c28488bf0672 0x22641c588a68a13))) (q (q (w 0x22544618509068a 0x7dc2d245098672 0x383c459481589a6 0x230a451c8c30cee) (w 0x191470048a7868a 0x1692322c22b0c4e 0x96c45b85c30cb2 0xe7405a864505b2)) (q (w 0x1fbc4fa83dd10ce 0x1d943d1879d111a 0x1f243e882db05ce 0xd1434a8ac10fa6) (w 0x1b3c0f7822b1186 0xd845808397107e 0x89c52088991146 0x22bc19c88951176)))) (q (q (q (w 0x89e32985091c06 0x226446583451c15 0x22fc36286b71186 0xce444a822b044e) (w 0x2efc36742278a12 0x1f242848e031186 0xf641158ae1141e 0x8ae4658339112a)) (q (w 0x8aa16cc10f063d 0x8ae19c8895114e 0x230c2ec8e111165 0xce628486c5117e) (w 0x22fc46185df0b89 0xce444c822b0d6e 0x89e28482270b96 0xe9c115caf90d59))) (q (q (w 0x142624984188673 0x16922e2c56d0d55 0x80c6ca4645899e 0x1fbe1be8a9e8cb3) (w 0x2e3a41fc1e502e5 0x345c5e88b290776 0x89c6f788c690cf 0x223603b8178844f)) (q (w 0x77442548958296 0x226631f8dba9097 0x2db2246c48d0b5d 0x1bcc60048a38a5a) (w 0x288c6f046f380de 0x392455c133114f 0xbbc5bf4195832a 0x22ce25f85a2915f))))) (q (q (q (q (w 0x188245bc67b1185 0x134c52c48bb8546 0x230e0418182917f 0x224201dc03b0831) (w 0x2082113c227116e 0x126c157482192b6 0x126e2488dc4855f 0x35ba448c5211b35)) (q (w 0x44c6df48b78d76 0x232e2958956918f 0x36e24abc3431691 0x17a46e1495b8d6e) (w 0x254e28e89529483 0x367a54bc5cd1855 0x14945614af98686 0x2536002894c9587))) (q (q (w 0x219a590c5fb1811 0x1afc63648678d7e 0x253603d894c9693 0x2db6475808d1015) (w 0x2e3e40085cf1005 0x2efe475807b0fb5 0x30a25e8c2351891 0x3252604c22701da)) (q (w 0x124401d4c1d802a 0x30a6093850e8077 0xcb250fca1f02d9 0xae42e14c2b86ae) (w 0x31e621185c098db 0x5ba64aca710f91 0x318264fc3470266 0x19dc4e54c619386)))) (q (q (q (w 0x34e65e687949a2f 0x32b26b7c1330b4a 0x7e40ce4cad8236 0xcc26cac1cd039e) (w 0x43c6804d9b826a 0x50c07f817c9a03 0x36e65f189ee9b3f 0x36e433e8be3138d)) (q (w 0x19d44ef4db98716 0x26ba6dfc9e31b77 0x222a6e1c5730ade 0x370e6e188790ada) (w 0x27bc6e2c67d138d 0x27142ee89829bc7 0x24c46dc4bd997b2 0x4dc5684db98226))) (q (q (w 0x19dc48f89a110fa 0x37c633b89de9bdf 0x36e418c4df39386 0x19dc4d84db98226) (w 0x33a609b8ce89beb 0x26ea6fccdf51371 0x19d44dc4dfb8cea 0x37fe33e89ee9bfb)) (q (w 0x26b2700c1130631 0x7b441e4e038cea 0x7843f54e078fda 0x1fc2703ce0703b2) (w 0x201c008800b002a 0x29465288b809c13 0x4ea663c1f1198d 0x4ee197832d008e)))))) (q (q (q (q (q (w 0x382e02c805d0a31 0x383602780530a31 0x1aaa6ccc4111b31 0x8240e34e0f8aea) (w 0x13a426f800a9c23 0x385e2ef86949c2b 0x2e3204ac2270129 0x89c3694b8d844e)) (q (w 0xe11380028da7 0x1b8236bc2270dad 0x89c36c46e1844e 0x1b7e11386de8db3) (w 0x1cca398c2270e61 0x89c3964733844e 0x1b7611386dc8e5b 0x4f237ec2270df9))) (q (q (w 0x89c551413d844e 0x1d5611387549547 0x3162380c2270e01 0x89c13f4c59844e) (w 0x2ff61138bfc84ff 0x19ca113c2271b8d 0x26aa6e3c2db097e 0x1aba70cc8370a3e)) (q (w 0x95270dc3ab0ae6 0x248270ec6df0e4a 0x165270fc91f0b9e 0x36c0dc4e218a6e) (w 0x2241384e2381b2 0x389e34089ee9c4b 0x386c3f2879d1bd1 0x1a144e34e1b83c6)))) (q (q (q (w 0xaa414e866c9c53 0x18a42e68cfc9c57 0x1bc36986ec9c5b 0x3c40998a1e8da7) (w 0x2c00888228ddb 0x19a2717c9b5002a 0x11ba718c61709ca 0x2a9c40c4e338dc2)) (q (w 0x1aec40b88331692 0x19e44134e358716 0x125c6e785411c6f 0xa443f788189c73) (w 0x205c41982a30c42 0x1aec71c864907da 0x38d41c58c3f092e 0x34ac4084e35906e))) (q (q (w 0x4dc33c88270aae 0x160c2c7882b1026 0x1ad42b185371b9e 0x20dc40e88291c6a) (w 0x125c35d868d0d16 0x20b22c1c38b187e 0xeec45b8c3f8cee 0x20dc41988170b06)) (q (w 0x34ae0ec88128b07 0x38d607b80ef10a1 0x172458fc22f163d 0x1a3c22285189c73) (w 0x15dc210850a9c77 0x38fe0968a1e9c7b 0x39062b585650efd 0x2eda721c2b90c6d))))) (q (q (q (q (w 0x2a144fa4e45821e 0x38ca4fac3a5065e 0xe40c144038806 0x277a542c419005e) (w 0xc1c4734e338cf6 0x19d44f14e4793b6 0x392e2ff86a49c93 0x391a726c67913bd)) (q (w 0x19e44ca4e478bbe 0x394608588329c9f 0x241a729c1131c9d 0x3840c14e558cf6) (w 0x17fc6c34e578302 0x241c1c586a49cb3 0x17fc33a867b13c6 0x121c3c284d49cb7))) (q (q (w 0x198c707856d0aee 0x17e43148bbb0a1a 0x4043ad448792c6 0x278c5c28e4a89ab) (w 0x5143ad47858516 0x397e2a489949cbb 0x278c5c286bb1c95 0x1aec72d4e618516)) (q (w 0x398e4ef8dbb13c6 0x295a732c79d0b49 0x38bc26981f31a26 0xc1470482db0d8e) (w 0x18a423b848108fa 0x279c473830713b6 0x295e4f18e5b1cc6 0x19ec4ca8d57120d)))) (q (q (q (w 0x36e47274d138cf2 0x295c68988329cc7 0x115252bc9df13c6 0x36ec52b4d138846) (w 0x36ee09986ea94af 0x239c0358305100d 0x399e4ef8e4708b6 0x39a61a386911249)) (q (w 0xc7c2da80390831 0x3182735c5ff08ee 0x239c2f28e6d8cee 0x11dc23e848113be) (w 0x39c652b89cf1cdf 0x1a3c4928b45134d 0x107c2e48691049a 0x38244ed84d11cce))) (q (q (w 0x39c43008305060e 0x1f443bb87d30e9a 0x273c7348e470d2a 0x12046e789df14ae) (w 0x295e473847708fa 0x19e44ca8e591cd9 0x277c240847d08ee 0x295e7388a571302)) (q (w 0x241c4ca8db911cd 0x277c52b867b0cf2 0x16c46e485ae94af 0x37260c281c8968b) (w 0x1432704c10902f1 0x107c2854e47826a 0x3fc087875a9cb3 0x16c02b8d949ccf))))))) (q (q (q (q (q (q (w 0x3fc0ce405b801a 0x1b1c2ad419d8216 0x120423b89e30f0a 0x50c080817e9b2b) (w 0x7d40998cb29cd3 0x15b451185109967 0xf8461c875c9447 0x2f3e5e786949cdb)) (q (w 0x16c2738c6771385 0xa3c14589c314f2 0x1d341964e738bfe 0x39cc4834e758fa6) (w 0x239c73bc67b0cee 0x39be7378e7993be 0x1352728ce5110b9 0x28644ed44d58222))) (q (q (w 0x7dc73dc8070612 0x273c52b8941136a 0x28644e74e7d9cde 0x25041d38a271cde) (w 0xdbc4834e7f94ae 0x20cc2a88cd513c6 0x201c0f581f110ba 0x39f473f89db0612)) (q (w 0xe9c6d483e106c2 0x295c4a082db068a 0xdbe3e98765144e 0x289c7378e7b139d) (w 0x36a60a3833a99ab 0xb6c5e68423090d 0x273c2e98a271416 0x50c3ad44879cde)))) (q (q (q (w 0x8ec3ad4e7b829a 0x5240bc4e7d827e 0x1a2c4f34e7f8216 0x1a344924e81874e) (w 0xdac3994e83868a 0x8ec13b4e8586c6 0xdcc5514e878106 0x4e42874e8986ce)) (q (w 0x7d41f04e8b8856 0x39460f78e509d1b 0x39e447385f11ce1 0x158c4fc89a69d1f) (w 0x273c30086b50d16 0x1a543e48a0b1cde 0x199434c89e29d23 0xc244ed84cd1c96))) (q (q (w 0xf841b081f7100e 0x1efc748839d07b6 0x1a543e987cf0eca 0xb6c7418e8f1302) (w 0x239c2e58a571282 0x37ca34cc9df1cf2 0x3a0c5e74df38be2 0x172c4a082db13be)) (q (w 0x1d6a5e7ca571cf2 0x2b9672b8d0f15ca 0x3f607e813f1af5 0x6a40e286b31521) (w 0x2c40a280cf02f2 0x6cc35086d08d67 0x26c0848d7b037e 0x3f4359875b1566))))) (q (q (q (q (w 0x220c42e8ae508be 0x7d40f181ef1066 0x250423e847703a2 0x108c6b741098b2e) (w 0x1a344928e81134e 0x39bc4e789411066 0xc341378109179e 0x295c142828b0622)) (q (w 0x199c4ed8981099a 0xc7a22fce790d32 0x241c1b08e6b0226 0x17d433d8e831582) (w 0x39bc4a082db13be 0x9bc084826d0b96 0xa141458311061a 0x295c73c86990cce))) (q (q (w 0x199c1868df308be 0x295c14582850d32 0x2c9c3ad41099cf2 0x2faa22fc0ff021e) (w 0x10643ad81130a52 0x14a4727466788ee 0x1ae46df46998306 0x16d2359c109136a)) (q (w 0x17fc497810f0cce 0x2502333c6991caa 0x86c33346999d06 0x15440f3885c8ccf) (w 0xb6c725836107c6 0x20cc7248a571282 0x1a543e987650cce 0x17c42f783110d32)))) (q (q (q (w 0xa2c142826f04da 0x1acc73c85cb14ae 0x220a084c109136a 0x1a342c38925074a) (w 0x199e300839d0d6a 0x426738810911cd 0x241c4198d491c9d 0x27dc1a5834f04da)) (q (w 0x1a66341899484db 0x1462084c10913bd 0xdbc3e446b38292 0x1a5408489e713be) (w 0x277c1a28e790b96 0xdbe4738a571282 0xdbc368c6931249 0x277c1368e7886df))) (q (q (w 0x3342136ca571282 0x33543e44a91873a 0xc44062830d0d2a 0x39e42e582850516) (w 0x279c4ef8a5704da 0x17bc7384ae58212 0x2f3e4ef8e7911ce 0xe9c2438cd11249)) (q (w 0xc4457280c5073a 0x1f3c3df8bcf13b6 0xa2c14286950f92 0x295c4a089df0b96) (w 0xdbc4d3810913ce 0x39da084ce7904da 0x42608488e704d2 0x277a134c62d1545)))))) (q (q (q (q (q (w 0x7d472841098212 0xc4657785c484db 0xdbe314856d0266 0x1442243c56d134d) (w 0x133421185d502ce 0x15b42668a5082cf 0xe9c48a86b094af 0x3492572c56d0266)) (q (w 0x1e8c63c4aef9416 0x288c2df8afa979f 0xe9c1a18ae50ada 0x13345294a238266) (w 0x1f8457689f894a7 0x5f22e2c56d0b8a 0x326c1f14cd1821a 0x181c3028aa29937))) (q (q (w 0x181e5788b808c0b 0x1c40c04af18846 0x35be02b844499ab 0x18ce2b886330d55) (w 0x2d726dfc02718b1 0x13142d24df3829e 0x39467398e549c9f 0x277c735c9c30bde)) (q (w 0x19436b873a9cdf 0x39ba738c2eb00d2 0x37c647389db1be2 0x3002737c3a10d59) (w 0x155c42e4e738e66 0x2f9c4924e7983d2 0x2f9e345868d134e 0x3a0e09381310dc1)))) (q (q (q (w 0x2e04747c691139d 0x3a4e5138df11d23 0x1f2274ace33120d 0x20cc1a786951d26) (w 0x3a5e1d3892513be 0x3a5c747c5d31d1d 0x37c44ef83a7124a 0x279c35c86669d2f)) (q (w 0x1b1c72d46679d2e 0x3a043684e5b9282 0x37c474789de9d2f 0x37066e08e769d1f) (w 0x1f246ea8e931249 0x20cc1a788e71b82 0x2f9c4f34e7793be 0x1f2450586671cee))) (q (q (w 0x20cc473834f1b82 0x278c4ef8e5b13be 0x370461c87c88ccf 0x277c419834f11ce) (w 0x396c34589e71d2e 0x26d44ef8667134e 0x199e4ef867513c6 0x1a543e48a271d21)) (q (w 0x2f9e4ef8df11d1e 0x370633182990cb5 0x279a72dc693134d 0x2f9e5f38e778d1a) (w 0x241c624867714f1 0x2f9c1a7834d1282 0x277c473828f0516 0x39425f3c9e31066))))) (q (q (q (q (w 0x394647385cb0bb2 0x3a464ef8e8f9be2 0x1f24749ca271701 0x167a74cc6951d2f) (w 0x1e7472689951cf2 0xd1c74886950fa2 0x277c3338be7124a 0x277c33a89e31066)) (q (w 0x278c7268e5e8ccf 0x39da72fc9b517cf 0x10c1984e778ada 0x2fb403740438266) (w 0x258c2fc8e410de2 0x743338df11066 0x5b40b888150086 0x249473081331282))) (q (q (w 0x199c2b68e7713ce 0x30d43e9870f0e9a 0x1e7472689951cf2 0x20cc4ef86950fa2) (w 0x1bc66f889e31cbe 0xd84725868b0d9d 0x194c1ec8e8107ba 0x20cc73c8df10b2e)) (q (w 0x28c41038cd29cef 0x2604403851d011a 0x169458984bf09a6 0x279c2ab85731106) (w 0x249473b89411cc2 0xa1437889a70d26 0x199c473810908ee 0x1f443ce87d30eca)))) (q (q (q (w 0x39e46f889df0d2a 0x397c4f18e4d132a 0xa164ef8e551066 0x279c34984871369) (w 0x241c3c28e610d8e 0xd1c1a68941124a 0x199c41989df069e 0x3944142448793c6)) (q (w 0xa166f889df090e 0xf72243c6fd0e41 0x19d41424667873a 0x121c12a428593be) (w 0xea41d08730890f 0x1a546f287c88de3 0x1dc060478593be 0x11f41458d7b02f2))) (q (q (w 0x2c2c0e4819d050a 0xa3c1ea82850902 0x394c4ef40c18516 0x19d45f3419d850a) (w 0x18a463c483393be 0x20ce41989b49463 0x21724dac6751cc1 0xa142308ccf1512)) (q (w 0x28246ca44619066 0x282614286971aae 0x17b4230845f1abd 0x201a22fc285028e) (w 0x12fc27885a303ee 0x3a644ef44619066 0x1186230866c9513 0x18044fc898108be)))))))) (q (q (q (q (q (q (q (w 0x1f2450581090bfe 0x276c34a87d10f3a 0x15b434889cf1512 0x117e4ef883313ce) (w 0x133c33685f31301 0x8042d18807097e 0x1e14441845f03a2 0x1a444e78a8913b6)) (q (w 0x15b408485ff0c02 0x279c34a87d10f3a 0xa1447389df1066 0x3040e8859e88bf) (w 0x320c67481231106 0x16441ec845f124a 0x141c240847d0b2e 0x1e743e48a0b0ada))) (q (q (w 0x20cc4f386950fa2 0x2502060c8e713be 0xa1447380c11cc6 0x17cc23040c193be) (w 0x117e08485ff0c02 0x3522060c0c11d29 0xe5c2ad867714f2 0x282436789f71c96)) (q (w 0x120423b828f0516 0x194c0608597050a 0x20cc4ef867513c6 0x39aa230ce33120e) (w 0x3044ef89f70cee 0x1a34060c46113b6 0x1e160418e0888c3 0xe5c07e89ff1cb9)))) (q (q (q (w 0x7bc136885d1af6 0x20ca4e7c2851066 0x15945514a098b3e 0xb8c1cf8a090ad6) (w 0x17e456083dd056e 0x30d43e9876512c6 0xd1434a87d10f3a 0x20cc4ef8461124a)) (q (w 0x35ec73e831e9413 0x12fc06a80b11cce 0x273c50483610b4a 0x239c40382010112) (w 0x241c1428109102a 0x235c44187d10f3a 0xd1434a87d30e9a 0x20cc4ef8461124a))) (q (q (w 0x277c4a089db1c92 0x13dc4e785a493b7 0x19ac33785f3097e 0x11f423b86010d6e) (w 0x20cc2cb81090bfe 0x9c42f4826489ef 0x5143ad823b04f6 0x2246bd80fd0bff)) (q (w 0x7bc0fb885d100e 0xa1441981090516 0x35ec09f85fe81fb 0xa14084828b0112) (w 0x117c26789808213 0x2a8a22fc8330b46 0xf7415b82e1073e 0x1d944b185f91582))))) (q (q (q (q (w 0x24941a286950fa6 0xf822ffc9df08c2 0xdcc39982dd0746 0x132c23785ff06ce) (w 0x201c22f856b0aca 0x278c0ce80fd0212 0x220c4ed88e709ee 0x1d943a6879d11ae)) (q (w 0xd1434a87d30fa2 0x20cc4b185f91282 0x118449280c113be 0x277c48389b5120e) (w 0x3064ef867b0182 0x396a07ec9510d29 0x4440bf41098182 0x4ec0018702833b))) (q (q (w 0x22473f8e548007 0x7dc441885d100e 0x3f40e881e303de 0x269c7408833050a) (w 0x239c4ef83450182 0x4264a08109124a 0x277a09dc02f0831 0x117e14288e71cc6)) (q (w 0x14946b141098212 0x277c0848e5488c3 0x20cc136859e8213 0x106c5ea869884db) (w 0x3044d3828508ee 0x39ec230441b9386 0x2af418f823b0836 0x269c3e8879d04da)))) (q (q (q (w 0x239c08483610182 0x1b42084c285120e 0x3044d38695068a 0x277c33d810913be) (w 0x1992084c45f1282 0x1354142426d8536 0x117e1078cd08837 0x4264ef81091ca9)) (q (w 0x279c060868b134d 0x42441988830ae6 0x106c230844488ef 0xf5220dc28508fa) (w 0x106c03b805b1476 0x1a3c4f385731106 0x147c34985190d16 0xa2c4738e4d132a))) (q (q (w 0x20cc1428481051e 0x4242b180c1134e 0x16c0a4847680b7 0x3a3c06089a7050a) (w 0xe2c6e5405b93be 0x42632d89d88183 0xa16488868d1291 0x1992145c5bf0665)) (q (w 0x1a344eb428f85ce 0x1a3448743338d22 0xdb418a441b91e2 0x11de3468988888b) (w 0x19ca23ec68d122d 0x2ada240c6110bda 0x1b1c1fa44d58216 0x160c41d44f78716)))))) (q (q (q (q (q (w 0x13da2fcc81b1072 0x2c402f45ff843a 0x18442f685b68c03 0x1b4635185b48d33) (w 0x143a381c68d1221 0x312447f475b826a 0x20ce4dd88079272 0x242442ec5e10b5d)) (q (w 0x220e48089031466 0xa421ddc05b0775 0x16c44e429180b6 0x239e02d8aca913b) (w 0x2c5a483c05b1471 0x16c312492580b6 0xe4e02d83928c4b 0x2ca24a0c05b15f9))) (q (q (w 0x16c5c3495180b6 0x1fe602d87f892c7 0x2e2a4c0c05b1721 0x16c5e3499580b6) (w 0x1f3602d87cc934f 0x2dd24dac05b1601 0x16c00549c380b6 0x273e02d8bf28017)) (q (w 0x2de24edc05b17d1 0x16c5fd49df80b6 0x4602d801093c7 0x313200ac05b0029) (w 0x16c64949e780b6 0x28e602d8cbc9413 0xc0253cc05b1731 0x16c433430180b6)))) (q (q (q (w 0x2a2602d8b4890cf 0x31ca565c05b1739 0x16c5614afd80b6 0x2a2e02d8a8a9587) (w 0x3742580c05b1b6d 0x16c70a4b0b80b6 0x196602d8658962f 0x38e2594c05b1839)) (q (w 0x16c58f4b4980b6 0x243c344890280b7 0x2dd6005884c963f 0x1cc25bcc1530675) (w 0x1a343e34b878746 0xe2c64e89ce9717 0x2c00a87c6939f 0x5400887d49723))) (q (q (w 0x7f43f54b998016 0x37a5cecc1b040e 0xe1c1dd40df830e 0x23c2f9894a830f) (w 0x8f42f785b29297 0x2f9e12b8950978f 0x2dd600a801116e9 0xfbc1fa82f90775)) (q (w 0x2fce116831a97d3 0x2e2a5fdc5ef04e5 0x2e2e0098009001e 0x306e4838a8b07d5) (w 0x2abc5f483811515 0x1aec449886d0406 0x31365448aa6983b 0x31ce00580150ed9))))) (q (q (q (q (w 0xeec649ca8b07e5 0x1aec5f4838f0702 0x327435d8c4c97d3 0x122432d4c4d8716) (w 0x196411c827a997b 0x2a2c3f78e0499a3 0xe2c27b8a8f16f6 0x334e1e98d4a951f)) (q (w 0xa426cac319136a 0xd740e64db787a6 0x372e0a280bd06bb 0x16ca6e8c09b0079) (w 0xdac3984de58bca 0x23c4ac436386c6 0x7c43f54df18a5a 0x17bc30885b69c0b))) (q (q (w 0x365635b8d949c13 0x7324a5c52d1295 0x1a241e686b50c9a 0xf4c6a6464d8522) (w 0x385631386b49a9b 0x23a2326cd4d0c99 0x8043f54e338d6e 0x8343f64e3983f2)) (q (w 0x2072724ce39107a 0x9e2725c34f068a 0x3792726c3090be6 0x2d40664e51847a) (w 0x18e03181709ca7 0x2ac272ac69112d1 0xbf41484ab18296 0x4b46eb4e5b85e2)))) (q (q (q (w 0xf3c1e482909baf 0x17e62fc881e8793 0x1a9433982cb1369 0x19ce30b84e51c62) (w 0x38c62c5858f1859 0x397642184d5119d 0x2c00a8011002d 0x39860fb8b189cbf)) (q (w 0x398e47f89311361 0x204408181150fad 0x200449787f09ccf 0x200603b80890106) (w 0x11a423285f309f1 0x39de02782709cd7 0x2e42639c01118e5 0xedc1484b918022))) (q (q (w 0x306e0c78c1a9cf3 0x28a73dc0e11099 0x6cc1f58499060a 0x2a3a051cc1b120e) (w 0x31244644a8f8d8e 0x53c3c14c1b845a 0x95c1e7833b02a6 0x226c4b98319136a)) (q (w 0x39fe12e8b789cfb 0xe544da83c91575 0x17c4545827a9d03 0x241a747c23d0fde) (w 0x384c1fa8e9185f2 0x269e54589a69c27 0x39e274ac38f0702 0x32745474e79877a))))))) (q (q (q (q (q (q (w 0x96403b8270993b 0x28cc2f7866a9d37 0x2c9a74ec9091202 0x101c2014e9f8a5a) (w 0x53c0a988228807 0x2aec0a787d69d43 0x2ccc4da83c91cfe 0x205c41c89730632)) (q (w 0x18c43564ea39026 0x36a61e48da89d4b 0x3a9e18b82350791 0x9da754c3cf1575) (w 0x3a9a755c25f0bca 0x2c741484ea7936a 0x28342854b1d8792 0x1dc3be4a0d8846))) (q (q (w 0x51c102817c9d5b 0x54c0a787da9d5f 0x218407888369d63 0x16dc157803c9d67) (w 0x2cae5958662855f 0x48c0a38bc1110d 0x25a64b4850a9d6b 0x3c641e80f11025)) (q (w 0xc5a75bc1d9110d 0x56a6f3c2351bce 0x52c08f415b9cee 0xa9273bc0e1000a) (w 0x2dc2152c319136a 0x1dcc40546e58dca 0xb6c17789d313d2 0x37dc6ec86910bde)))) (q (q (q (w 0x3ad40708837023e 0x1b9275ac2571262 0x3a044e988870846 0x26d41cb8eb50d22) (w 0x31244a288c5153e 0x38419d46e5847a 0x9cc13b82c9177e 0x8f449885f11bee)) (q (w 0x1a344f84df784ae 0x37dc4c286e51d03 0x27bc4e38a9f136a 0x1e9c63c46e5918a) (w 0x3ad669286290f1a 0x1b9267ec62919f9 0x1a0c33f867909f6 0x2a7c6fb89b48dcb))) (q (q (w 0x23144f789c7130a 0x3ae611c8b3a9bef 0x1b9633c86e51215 0x1f6a726c08d1c99) (w 0x28a75dc13f028a 0x2aae1c489ff1556 0x3af626f84e91141 0x19126d2cda50521)) (q (w 0xbc413d464583ee 0x298469d4ebf8be6 0xbc412c827894c3 0x35466a888869d83) (w 0x19ba761c5851141 0x1a8c178866f8c86 0x1dc3ed4ec5936a 0x3b262c588a09d8f))))) (q (q (q (q (w 0x1f6a765c0d51015 0x1cc6194ecd80a2 0x9345c489d29867 0x18442f785b09713) (w 0x2e5e1cb8b969d9f 0x153420c86d1062d 0x8f427d8931021e 0x26d454f46d1938e)) (q (w 0x3b4613b827b058e 0x3b4e11e808f0be2 0x13f428781350805 0x1e5c3ca8a631416) (w 0x29cc2d285650ad6 0x39c0e88423099e 0x5fc0c089d31016 0xfc03b8eab1a1e))) (q (q (w 0x24bc72287db1d76 0x8f44628ed3130a 0x1b444dc852f1aa2 0x13ec5cb88611da6) (w 0x141c462892907ee 0x31fa09ac9c7047a 0x3acc1a181e7074e 0xe2c1cb894510c2)) (q (w 0xc5c201c83706c2 0x8f433f89ef0a1f 0x20dc0998683138e 0x1ad416b81ce8a5f) (w 0x38c18b89b507a6 0x154418d811f01c2 0x14bc4f886b90b0e 0x19fc4f788c509f6)))) (q (q (q (w 0x38e34189c7047a 0x27a42f28eb513a5 0xc7c01c8ecf0b66 0x20dc099823d0806) (w 0x108c5a1411f8cf2 0x274c0e88343039f 0xe2c3448d4d128a 0x3acc18b88c5136a)) (q (w 0x27c435c85870aa2 0x1c002815d023e 0x27bc283892901c6 0x1a0c4e3823d0cfe) (w 0x38e33c8985106e 0xe2c4a2834313e9 0x1544430831706c2 0x19fc4f780e3110e))) (q (q (w 0x4cc34189c7047a 0x38e33c8929106e 0xe742b18c410d69 0x1bb45a382db04e6) (w 0xd0c0f38c7f0d72 0x25144308eb313e2 0xd841c583970806 0x27bc07185f1153e)) (q (w 0x1a0c4e3823d0cfe 0x19e449488370266 0x4cc11e850e81c7 0x274a08fc679106e) (w 0x35e4211815d8d12 0x251459e88610686 0x3492287c38b072e 0x143c18b452f949a)))))) (q (q (q (q (q (w 0x20dc11e811f13e2 0x2c6c231411f8cf2 0x1c3c200841f0f42 0xd0c6a08b3f1af2) (w 0x251459e88611d66 0x17c454f838b072e 0x26e4298811f130a 0x4d441b813301c6)) (q (w 0x27bc283892909f6 0x19e434189c70cfe 0x4fc3e340e38dca 0x1dec09f887c823f) (w 0x143e28485b0826b 0xc7e0858393063d 0x2c22368c05d04c9 0x2afc76846e5874e))) (q (q (w 0x18a42e246ed847a 0x16c401c85088b8b 0xbec61940398b66 0x130c2148b548a13) (w 0x93c2e14a4d8ad6 0x153c00a462d8c5a 0xe444794b1b8a7e 0x19e44854b3f908a)) (q (w 0x271a071c0e3168f 0xb7c1f04c338d06 0x2bbe57787049883 0x226a63fc4dd1d89) (w 0x8f47674c1b9836 0x274c2f280389a9b 0x3b226a8c9850846 0xb3435a4d798b1e)))) (q (q (q (w 0x26d472d864104f2 0x396a755c319070a 0xe455e4eb5879a 0x23de47b8d249d8b) (w 0x3b2629e854d16e9 0x1eda768c68701c5 0x1940b74ed580ee 0x11b425584469daf)) (q (w 0x189c2e44ed988d2 0x47e0a2811e9db7 0xf8a6bec56f1af9 0x99253ac5a514ea) (w 0x54c3c94edd858e 0xb6c3314edf829e 0xaec13f4ee1897e 0x7cc26985a484ff))) (q (q (w 0x37c4473894a8577 0x76c0b648e789da 0x8b411782729297 0x3b6e20f8eda9be3) (w 0x36a411c82fb04e1 0x134c3314da98112 0x7dc17383e09dc7 0x3b9e05b80d49dcb)) (q (w 0x1b52774c6911251 0x153445046d5860a 0x14f44504eeb8a7a 0x2614521854d19b2) (w 0x341e1738d069487 0x324a5c3c39f170d 0x384c1c78381120e 0x8145214c938406))))) (q (q (q (q (w 0x3442521c9b9106e 0x39e41f64eed8756 0x3bc6046827a9ddf 0x3982779c1450f3d) (w 0x2cae26982e71656 0x398609f81450f05 0x2e424a5c12d1295 0x230277ac58b0b1e)) (q (w 0xfba77bc22d1d9e 0x3a54748c3f51d22 0x82c7484e958416 0x3be602b84429d23) (w 0x241a77dc8b70775 0x13de27b83ef16f6 0x276c1f9838113c5 0x119a4edc3bf040e))) (q (q (w 0xa9c0694efd883a 0x3bfe04688ae854f 0x1a941f68619120d 0x3c0e105886a9e03) (w 0xa42782c63b0ce1 0x176c4f440bb8176 0x104c6d34f07938e 0x3c2632a86aa9b4f)) (q (w 0x1b8c3ca87e50b36 0x189c3354f0b9416 0x2afc54582789e1b 0x22940478abe9e1f) (w 0x3c460738bd2957f 0x3ae4545805b04e5 0x205a789c7ef047a 0x36342214f15957e)))) (q (q (q (w 0x2d2430884ab105a 0x1f3431e86710cd6 0xe3c02d83071be2 0x1a1c4854b498702) (w 0x20d45d4882c9b1b 0x3c665d4887c9e2f 0x2560d380970129 0x26e204bc38b1b19)) (q (w 0x2a7c6194f1b8b8a 0x25c343890b11d6 0x2f465e88e78812f 0x1df2240c4ed0901) (w 0x1df600a800b0022 0x238a78ecc1311c5 0x19e404b4f1f8b9e 0x23a42e98f1c812f))) (q (q (w 0x27142e989be9e3b 0x3b1611e8ec49e43 0x207a782c4d91e09 0x3c8e469889b1da6) (w 0x25e04b86791289 0x2dfa792c3cd0521 0xb1c3354b7f85ee 0x3ca626c8b749e4f)) (q (w 0x2152793c2d11e4d 0xa742d84f2b83ce 0x93476d4b45968a 0x36de1e68db69e5b) (w 0x16c2797ca2714fd 0x33647644f318bc2 0x3cce2c58b989d93 0xd8a354c6a90cc5)))))))))) (q (q (q (q (q (q (w 0x37543824f3585be 0x9a631582689e6f 0x39a208fc147023d 0x1b0c2404e698a3e) (w 0x2eee2e98bba8903 0x3692441c6971105 0x3ac06f4da58726 0x239e29688e681bf)) (q (w 0x32ca6a7c5731a9d 0x2f4c73e4cb38686 0x372e0068dca9cfb 0x1812709c2031c25) (w 0x179478946058bf6 0x9a62fe82689e27 0x2b92636c24f18d9 0x2fcc1524ae58686))) (q (q (w 0x2fce3618c7e854b 0x2c32051c1fd0145 0x174463c4c7f872e 0x32761c58c9c98f3) (w 0x372a284c1fb0a11 0x7f45554dcb88f6 0x3a563638e949557 0x336279cc3cd1411)) (q (w 0x8bc4da4cd9840a 0x136432186709e77 0x7c403581728c87 0x1a9445d83f49e7b) (w 0x3b0e2be8ec29177 0x18fc44c8eb50d69 0x27a42f68a669d6b 0x274c4fc8629130a)))) (q (q (q (w 0x282c27e84010d22 0x1e5c3ca89c714c6 0x7bc66786831972 0x15b46c684d510c2) (w 0x37da533c09713e2 0x363434b84490d06 0x35445a54ccf91d6 0x1a0c4e3823d1262)) (q (w 0x20dc0fa89f109f6 0x333c6c6809714ce 0x299e49489b911d6 0x231454f8bf31dd5) (w 0x363434189c711d6 0x38c4754a6794ce 0x2ecc58e4b4b8bb6 0x37dc4754b1d8792))) (q (q (w 0x24a46c686970892 0x1a444e94bb38d06 0x23ac76885d517e7 0x299c4f4892913ba) (w 0x271a533cbb3130a 0x1a0c20188eb153e 0x299c6c688370266 0x2e8431b440393e2)) (q (w 0x271c76988ea94cf 0x363446284030d06 0x271c6a688ea8807 0x30ca5d0cd8d0d06) (w 0x2c0c09d4bb39a9a 0x8f409dce510dda 0x9142488418999f 0x18442f08f310b5e))))) (q (q (q (q (w 0x2e865d089e88923 0x261418989dd1695 0x175409d89d29697 0x23ac768823d0b96) (w 0x13ec5d08b4b138e 0x100c4c28d8d13ba 0x6660cc835e8277 0x30ca201c1e702d9)) (q (w 0x354641b8b4b9da6 0x24a44c288c50266 0x37de6c6813b0d1a 0x16f4775c6eb0e09) (w 0x274c0fa8d411686 0x271c7698689106e 0x24a44c288c50d06 0x277404b8ed10d1a))) (q (q (w 0x23ac6fb8d8d0276 0xcc42de815c9da7 0x100c5a18705141e 0x1a344948a4303ce) (w 0x37dc4ee80971da2 0x1ae42a8886111d6 0x16f609d8ed31372 0x252a521c8c51695)) (q (w 0xe9452188371422 0x24a46fb85bd110e 0x25c4c288eb0d1a 0x5722dec13b1b1a) (w 0x16f44758ed10baa 0x16f609d89dd1742 0x3542521cbb313d1 0x261434689290686)))) (q (q (q (w 0x16f409d8d8d118a 0x274a04bc09711d6 0x176c2ea89c7199e 0x25c52184490b96) (w 0x13ec6c688eb1da2 0x7d4408409793ba 0x2d7c772413b83de 0x1ad22dec1f709a6)) (q (w 0x19ac2ad82c90a6e 0x256c30885ed0ce6 0x1adc5d489b50c82 0x176e10e89ce8ab7) (w 0x1d22339c2c90d69 0x37543ae47498f7e 0x13c477f495b9d1a 0x396c12b8278939f))) (q (q (w 0x290e18c8385136a 0x25c07389311865 0x1cca04bcd8d11d6 0xc625a1c2e305be) (w 0x3c7c4704b4b936a 0x2ece69688d89743 0x1e2c73a8f2d0d61 0x1f245138a0b0ada)) (q (w 0x26d43208668999f 0x1adc2ad8ba909da 0x19e404b455b8c22 0x19a61d388d0812f) (w 0x275a696c43b07fd 0x240a6a8c9cb0b9e 0x19ec6c6c9010b9e 0x3b461a7881a9bef)))))) (q (q (q (q (w 0x1e7a769c2bf1c39 0x311c0b64eff82a6 0x20b42e7882e988f 0x23c5208b4a9e3f) (w 0x22d42e788b89e5b 0x17742e7897c9e7f 0x25ec2eb89be9e83 0x2f7c7904f419e82)) (q (w 0x23042ec88b497bf 0x3b461a58ed09e43 0x3d0e48485d31205 0x23c4c14f458cf6) (w 0x174c4be4f47906a 0x114c5374f499306 0x236a537c56d089e 0x300452c4f4b812e))) (q (q (w 0x15042a98c7294b3 0x2c7e2b68b1e9e9b 0x5ca7a7c9fd02d9 0x103c47c4f5198aa) (w 0x19ec5f2888311f6 0x2d43e64f538cee 0x15bc71f4f55839a 0x21042ab87809c7f)) (q (w 0x3d5e0098009001e 0x1bc41ee8f3507c1 0x6fc58b80ce9e6b 0x2dc0e641bf8322) (w 0x368a7acc585162f 0x2ba27adc53d0a9a 0x10542da4f5d8bc6 0x149c7644f5f8c36)))) (q (q (q (w 0x3d866f089f09d93 0x22827b1c56d15a1 0x3d9e2a08f658aa6 0x2e427b4c2c90521) (w 0x3327b5c5410aa6 0x19ec47d4f6d80fe 0x15042a98e5e9edf 0x3dce33d88f29ee3)) (q (w 0x2d427bac2e30de1 0x15444284f77847e 0x7fc0df4f798a92 0xdc439841bf8136) (w 0x3dd41f141ff86ca 0xddc3984f7587ba 0x282c6f0436986d2 0x3df6344892c9ef7))) (q (q (w 0x3cd47ba827d06c5 0x1a4433d88f084fb 0x1cc30043639dd2 0x3dfe33d881a9e6b) (w 0x23fa7c0c3471ba9 0x1c146a084031ef2 0x19ec47983a71f02 0x3e0e1a38133012e)) (w 0x19ec7c2c689121d 0x7c1c3631f06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421964425521710937873090615849997337411588),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(24,7674566192526900969608),(28,8560320691077555454101),(29,116561655931045),(33,93694961005834403882016775),(45,1040433780048076967),(49,84626873552489231146950663),(74,386578382675321619935310031556661039235089),(75,16979255381),(81,3914970570949589667401711255453828),(93,6862963503626974257287),(96,1139514621720789020),(111,15975119075657098903571),(113,6235476935654773530676),(120,5829873772402676318229),(126,36573843258877928788131872),(132,111230030337156604477898832),(143,716156463525953590),(154,68914417101837637952241694),(157,702645111263600673),(158,212945636025492529259076435972),(173,4340871461158526861009240978546834),(174,17113743462),(175,963870386419851397),(179,58492969210743569005132254251194064921),(195,9408708777335999340706),(196,108202919607636519171989542),(202,842260551560233107),(204,986392784616775839),(206,7969952790685863182469),(215,15302197369),(223,557121078272726585324201902213),(231,255041944922841821393214185492),(255,14905446628856040898589),(275,2576128490155799620174094440783916),(276,1315106069726666756),(277,170982581846078),(281,869295344739147911),(288,99517413433477),(289,1085495068914524333),(291,810742502202318980),(292,9445872501801958678696),(293,1026919682631049348),(297,108209708009455643145977862),(298,1324114368627269638),(304,1035927981531660455),(305,1035923583082487942),(306,1035927981531652230),(308,279808000370424893023302664236),(310,111225344837124888237309997),(318,8194885799887981708993058002346016),(319,311992928795602618697113722910),(322,105561572507702),(325,767556375848779145243385061398),(326,1026924081684324520),(327,111225344855152482161532945),(328,102266259734690),(338,7084410011350776119444),(339,62870636653088118829883534),(342,1135039063399170237),(343,5111761501465224958596606862622853),(349,1585329197751148561),(350,1396146674501804047),(354,130870278536229392593764366),(364,846776246755074181),(384,1085473625552068770),(392,4685968444013859758102),(399,6678505071188846551193),(405,160950945523586523114898718742),(409,12281954406),(412,1400689310483095607),(430,549711269803552101045015560334),(433,15503622198),(436,14905446626656480772125),(439,38387564200849228427616281),(457,851279847053607069),(477,1148524020670759074),(484,860288145685758111),(507,1491011),(508,67405584369311056089612424),(509,534855084371945943980223701127),(510,887298196832829572),(511,896305396087570564),(513,84627205701971148200394772),(516,11953940565911115702276),(524,954875284611965060),(525,98964502659124),(526,1026937276964839556),(534,12027664488512367419398),(535,12027736546106405347334),(536,12027736550504854511622),(538,70126220906302428560302216),(544,1035945575865450695),(545,963883583378350214),(546,93089686439286747301126164),(547,1035945575865442438),(559,7969952812676565639318),(560,7933005268139210096788),(567,15053020595190753755202),(569,923326993851793540),(570,9371954918370355814558),(571,109963444731976),(572,932334193106534532),(574,140201154904118),(575,986377388634980484),(576,9335137994716411928752),(577,119860593524899),(579,32040297616812779986280454),(582,1044961021658767556),(584,76473450461726245536727221),(589,15302434965),(591,108211847831768195266109472),(592,14462814868921438027822),(593,871608923411475773052359835680),(596,7674638256168252850309),(613,1585320400316006417),(618,139100368904345),(629,72845344589573134576918664),(635,5192923324203904674261184871137439),(644,6383334645262242160775),(647,70126147101307336494710916),(649,232759024105024499357919133716),(663,1589827299149684758),(685,5172640919437395312998133433540770),(686,138553499222172),(688,14429782142),(692,1585320401255530527),(705,9408978994412616089624),(734,4169401045560502714385),(738,4685981958111478079561),(749,633901773084934039686385827993),(764,5608377720134768689176),(767,9335065917328211706009),(768,59847953106111429574983815),(770,279807395833728110513388732462),(771,4685981958111276752966),(774,2271899778577775274351287710793772),(775,13429788191944442740780),(784,1080994217999302828),(785,1135039063399170220),(786,633901471333153050184327233708),(790,13208377720715449131055),(793,1720444883556900943),(795,13503521126143398363182),(796,13503584177088541343790),(801,77380144830928721678827695),(802,1585320400047841297),(805,1144046262788341934),(806,5192928280498603478425379494158486),(807,1144046262788145329),(808,1144045712428351662),(812,58337607564905675761115289),(816,15680241429891399680048),(819,11806776430441095692320),(820,819747499681521727),(823,77380144848943670346776751),(825,9445881514501053227183),(844,9335137994714801275044),(852,911162256478245234053829091376),(857,8191327264457341788313),(872,1035937327917416615),(873,21763099804354644795244548),(874,58337607596429223751049361),(875,1769950938648330244),(876,1787965337157812228),(877,1153027620096827559),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,3514711),(882,1589840493758914615),(883,3210048751589394792470),(884,3547445),(885,1860017436120891414),(886,9335097462316812542088),(888,14905541226988472623148),(889,153825244086824920865449173164300229984260),(892,3318031),(893,3547409),(894,1769972931565568044),(895,3252501),(896,207993875794555023565875363844),(897,140200617967670),(900,3449113),(902,3514649),(903,3547417),(905,3416349),(907,3514653),(908,3547421),(909,3468280650071825137689),(910,3547423),(911,3252517),(913,3252519),(915,3350823),(916,128452426897000134244352014),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1842030525603495980),(922,14942340130748496445506),(923,3252549),(926,3416373),(927,3449141),(929,7121298999746523037841),(930,62870636653085369849487502),(931,3449143),(932,3023159),(934,3547447),(936,3350841),(938,307041168527758110209454997532),(939,7969961827575153287318),(940,3350847),(941,1540278906014588947),(946,3547457),(947,3252551),(949,572004985794191385),(950,92368775725188),(953,314470925933311835585707712529),(954,12138101729434332725256),(955,3514697),(957,1026900988382969956),(958,981897982156275784),(959,14610298737421724516418),(960,954843394345042004),(961,864771401797632064),(962,6235720159176139391109),(963,2793793),(964,227055460081686),(965,1540300898059345990),(967,188574767890526),(969,1134987379439861884),(974,3514721),(975,1143994578694602878),(977,3383655),(978,3449191),(979,3481959),(983,15053047628335000698926),(987,1080944183911415920),(990,9445602264932722991264),(991,3481969),(992,963850593599782998),(995,819735405523927094),(997,3449209),(998,1139516821281816738),(1002,1035908187637710950),(1003,684627416702812184),(1004,3416445),(1005,80273342496888),(1006,14130714927699797540944),(1007,905316444773875824),(1015,1031430430090764457),(1016,657604719426961424),(1020,77078356084364336608592032),(1024,6678482547141717557264),(1027,9335061397779960561716),(1034,1585329197751476241),(1040,548888),(1041,1008886589873487968),(1049,8264880003536931782708),(1055,84626873538978432130621448),(1061,1585320400987086873),(1062,810728206269186100),(1070,1085497268072390852),(1075,9408924951217087725728),(1081,711649014467035166),(1089,76471790025011701868167220),(1094,6235720156976914792583),(1096,1013428127148531847),(1098,6752269527285920596103),(1100,77380661380308926490812592),(1102,4422080338314117699579800034803847),(1103,1026920232118288521),(1104,119860593524856),(1105,8301940149613870915732),(1107,4685909891719199383574),(1109,4685909891719199383577),(1111,62870599741582824055120008),(1113,1585381974309847072),(1115,1148557008569901229),(1117,633901773527669414302416601248),(1118,824242854582845560),(1119,15827815375333310595089),(1121,7969754636150751002757),(1123,815235655193903188),(1125,1031441426146336915),(1131,11437373174605389684767),(1139,77380144799400223604736153),(1147,31133049917342388127719446),(1155,869299742987010207),(1161,633902378027517763353822347440),(1162,1724912745901907990),(1170,9445602257235269116061),(1175,1031423831812808851),(1176,125906229469332),(1184,9298240004618901356740),(1189,84628017399257631876653076),(1190,8523422693281852891271),(1192,869298644079460514),(1193,8892362086054467592393),(1194,959359089875525766),(1195,11437274089914821238809),(1196,72846082639502610793832584),(1197,240186664156296375064135598105),(1198,125358553636948),(1199,77380144848956864486310063),(1200,15302557817),(1201,869298643609600157),(1202,819754096348635193),(1203,7969898751338826875015),(1204,103371643980143588660666420),(1206,8855464059666629992472),(1208,8855473082259450224692),(1209,99517144924293),(1216,77380144655277888233537695),(1226,9445602263832338882705),(1235,633893309312749000191349375135),(1242,1139514621721690274),(1249,77378373754332164943773841),(1255,72845197011121893276901521),(1261,77380587377132908483698833),(1263,77380661164111952100982929),(1265,869296994543485073),(1267,5132046386947922168615372374401169),(1274,19647258430258387018293270),(1275,1376313),(1276,1540287703718486089),(1277,8855473083358559150134),(1278,2892057),(1279,846776247090651269),(1280,1139536612759609513),(1281,232759024105024499357919133704),(1282,29319661174406345270697992),(1283,12618009843414641926169),(1284,77380587593307341140115618),(1285,3383639),(1286,31435871762645741338132488),(1287,3383607),(1288,1265545583910117398),(1289,18740416487078581047050260),(1290,38386530966984125631946777),(1291,84628017358724685541613588),(1292,1720444884228038718),(1293,8855464075059792781364),(1294,11437553313092724842521),(1295,28412966746631784064270356),(1296,28412966746631784064270344),(1297,38387195238940657437827097),(1298,9372026978707803414633),(1299,3383679),(1300,572008835561537558),(1301,69824827285535),(1302,1013428127551529110),(1303,972894630990479493),(1304,108203546837467972772749385),(1305,8744567407048492089396),(1306,9297884160865784561694),(1307,8302007698110253547656),(1308,959366238110498973),(1309,7969862721992052097160),(1310,977365239832674376),(1311,977347095474798616),(1312,1085494515534733448),(1313,5132046386947258031775077941543048),(1314,2892061),(1315,725145517147291678),(1316,6715326459403781218327),(1317,9998612718994336612418),(1318,34155954870289456265691158),(1319,3137889),(1320,38387564200849228897583136),(1321,15200626076827186176032),(1322,118209580613684),(1323,38387564200849228427763744),(1324,8702163913194689032935436039241760),(1325,240188780329896536974230421536),(1326,64987179143083960426365063),(1327,1157494381789249600),(1328,31435871731111196889497625),(1329,3416405),(1330,7969961827575354613895),(1331,12064675088394053337134),(1332,9335137996365947904201),(1333,8006751703236677795904),(1334,1062975419631304873),(1335,38387269025916952812716041),(1336,227055460081734),(1337,436900846740488224),(1338,29319402897473515901288480),(1339,7121298999746992791697),(1340,9445602259984048185489),(1341,8191327264457543114887),(1342,8006706667240404090934),(1343,1720444882952658999),(1344,11437526296993122934822),(1345,3137857),(1346,65289816597521516652134553),(1347,689132662241525788),(1348,77078356138407532808282274),(1349,869296994543542434),(1350,7822288786995836600404),(1351,76472859994752709825937568),(1352,100616454529047),(1353,756688860037677108),(1354,7379386762146062336052),(1355,13208440776058035019846),(1356,6715303975492518330420),(1357,689132664657707060),(1358,9371635122109512581172),(1359,125906699329705),(1360,8855126288044705611828),(1361,262470492037476332793191841836),(1362,117110606307475),(1363,9445818439365111021737),(1364,7933005284632488460420),(1365,58337349278957948676317332),(1366,67102504287595721726804110),(1367,9445881489758954447001),(1368,855784545856987271),(1369,7674552683927042113669),(1370,59848580340445931772117127),(1371,139100368904340),(1372,139102516584605),(1373,855784546259771542),(1374,1031427680908943508),(1375,1044928033222500424),(1376,36573843258876829008003104),(1377,8449622213886123122823),(1378,9335137974922719338656),(1379,8302007728899599098006),(1380,77380587593335931865440432),(1381,9335137974922383736992),(1382,8560158544446727987336),(1383,1445725306958438462),(1384,436900846740176918),(1385,34155733495849772466307094),(1386,4685909891720205828118),(1387,8892235973167320187016),(1388,9445872482559699689625),(1389,38385793119740826197737504),(1390,65289410566464070132859025),(1391,12986944728737794727953),(1392,11437553318590484504614),(1393,15200409884801337065504),(1394,38387453493357689371549721),(1395,5152286701149998147341654684778638),(1396,1044961021927170212),(1397,711652310518341665),(1398,3449175),(1399,1265568125979009046),(1400,4685981958111276752969),(1401,3449161),(1402,2892105),(1403,31435650338658765257310216),(1404,11806208974138932191257),(1405,4685896367175817945126),(1406,65894390187793823386845316),(1407,76171182140357687318487176),(1408,631422264494694302494345109649),(1409,1139538264443166884),(1410,11437553318590417379366),(1411,96717644530288698296041501),(1412,194072325898302),(1413,1013429776953188487),(1414,103366241001619),(1415,13023694084103609974816),(1416,29319919406308679548862496),(1417,1585329197751541792),(1418,188572754493472),(1419,67103020796430335752716433),(1420,12987016787982039646225),(1421,123708883837075),(1422,4503148070054836992469201363058833),(1423,6641287287030120374324),(1424,307042076661112988414421516332),(1425,125906699329709),(1426,31435650338658765123092488),(1427,7969898763983680381063),(1428,981897982156251301),(1429,34156213156237184156049425),(1430,15302557864),(1431,14228553896),(1432,12617949317),(1433,12148121748),(1434,864791196093325337),(1435,154487893917728),(1436,29319402856925724011560968),(1437,1139538264442904740),(1438,864776896871931929),(1439,9334903780586948034588),(1440,154487222747158),(1441,15089945617330784911409),(1442,8707908163810620743848),(1443,12080291892),(1444,2854839791214943215883217793529252466775588888),(1445,1139510223205318804),(1446,84627500849877976820645893),(1447,106389641590200916993515552),(1448,1044961021926867077),(1449,125358553669716),(1450,29319919505397767626555414),(1451,72845455256526777146785932),(1452,1144031964371361887),(1453,716158662482231443),(1454,959354142341644435),(1455,176478126473248),(1456,279803768798001336046537932822),(1457,13208332683068834390054),(1458,4868332964281059952614886513688712),(1459,72845455238512379174199438),(1460,8191075032088595030158),(1461,53199193175658590463164552),(1462,110510113488912),(1463,96718234826099057001496593),(1464,1720444882482896927),(1465,9445818464106941358256),(1466,981897982156111924),(1467,8855464076159304409142),(1468,855784545655709831),(1469,1153060604975915181),(1470,99136086640974748803276808),(1471,72845455265533977341075592),(1472,1720444884228038750),(1473,3137895),(1474,869298644079460476),(1475,14905446628856175190060),(1476,569502895410257326027397734422),(1477,17114095670),(1478,314470321470415540720478142508),(1479,8486529173794392449040),(1480,981897982156128310),(1481,77379554463065167451390111),(1482,77380144799408473029337248),(1483,1139510222534189209),(1484,1035947774888738918),(1485,9371972920119112179817),(1486,725166955476254736),(1487,36573843357961518368350233),(1488,1035953269896061033),(1489,855787295844065437),(1490,103366240837765),(1491,16913170553),(1492,1153060609002873020),(1493,8855473099851636269140),(1494,972894630655205529),(1495,99136086640974748669124625),(1496,77380144857962415681773744),(1497,1080973873006977129),(1498,515043811359123902082040602744),(1499,125906229297285),(1500,2576145825245690521095919175467039),(1501,111225861422538290866479152),(1502,8191178623676855869590),(1503,905303798645293176),(1504,572004985794191382),(1505,71939277553794800009076881),(1506,188026622558295),(1507,1085493417432490153),(1508,972894627433619589),(1509,869295344537821334),(1510,227054990180374),(1511,15237506058024617959497),(1512,76471679394125893476884642),(1513,139101174407316),(1514,968391031027835033),(1515,8412616104406569263134),(1516,1080989268317249641),(1517,8412616117600708796470),(1518,8412670170691841892436),(1519,1080990369707925609),(1520,138553766936697),(1521,16913301625),(1522,15302295673),(1523,58337644489923968843964578),(1524,9408978994411810865312),(1525,972865490711117959),(1526,12987016787980630630425),(1527,1031442526463664276),(1528,7047444454062500708488),(1529,12281905254),(1530,99136086640987943144554504),(1531,29319587378422851043532808),(1532,9445872508401712857269),(1533,8892362064611037724836),(1534,14647012062339038109700),(1535,1720444883154198590),(1536,123314603042287727034376258),(1537,64079746868077093224218708),(1538,111225344864159682825683021),(1539,968373436358566035),(1540,14942159953224739758086),(1541,572010485298741280),(1542,572010485097414688),(1543,11437260579666835742739),(1544,14429388854),(1545,15503523894),(1546,1585336894333083680),(1547,869299739899117598),(1548,131957302001836),(1549,99516742074432),(1550,631425891714888518797667762206),(1551,14093884489946423025695),(1552,70125667467947571225632921),(1553,65289669037080275546341511),(1554,9445872493556829487224),(1555,1004420928095117432),(1556,1540278906014343187),(1557,11437256077716543168550),(1558,981897982156210240),(1559,1144034165945630846),(1560,62871559003799854209179781),(1561,15301804117),(1562,1585329197751574560),(1563,1657386792460812368),(1564,227057674731582),(1565,968361341193584760),(1566,210015244132399),(1567,125354527105048),(1568,96718234826099056733184032),(1569,11437233557518913232918),(1570,869298644079050780),(1571,13909097250749998612500),(1572,139101174407332),(1573,9482446177196128600118),(1574,9408979020801700700329),(1575,1720444882952659003),(1576,1157565308946219072),(1577,1157494381789184064),(1578,154489504727096),(1579,96718751605150747711701024),(1580,207993875794555024665588318212),(1581,108312969494662),(1582,99135754568056224505602065),(1583,68916630846242718391238756),(1584,1026940575633997924),(1585,76170185763930494244798588),(1586,3088713),(1587,1720444883154100286),(1588,76170591758970140203647124),(1589,1153060609002537133),(1590,13208337187765825708079),(1591,72845418376549429549342860),(1592,959345893788844048),(1593,119860593524904),(1594,1148557009375109293),(1595,981902380337037398),(1596,13208364209366677250121),(1597,257520848090832965900827885576),(1598,702630269400129597),(1599,139100368904339),(1600,65289927277984856847450232),(1601,15237582597774652137494),(1602,9445881514501053358239),(1603,117110941851805),(1604,77380144655278989489987729),(1605,945859036502570463696186761310),(1606,999917878961037335),(1607,1085487370991116408),(1608,8412688192242478907524),(1609,77380587377125211902304409),(1610,207264250781766),(1611,122408425186410819356295234),(1612,119688342092277903713206338),(1613,29319919406307579768733728),(1614,9335065917328211648672),(1615,84629271876933285769805832),(1616,64079746899606140114583684),(1617,959366236432547868),(1618,9445818439364976574609),(1619,72845455265533976401526924),(1620,1080983771162443888),(1621,19647332235249631732432918),(1622,7859209291242790887558),(1623,70125925758396699048984712),(1624,8560262142083443769477),(1625,38386973832963681350451225),(1626,972894630655205523),(1627,314470925933212750347128668192),(1628,572017632325910560),(1629,72845455265533977341075596),(1630,111225344864159681416372293),(1631,84627500849877976820662279),(1632,959370086870974621),(1633,84627500849877976820662289),(1634,12027664488512367419431),(1635,96716463916146683206115345),(1636,3088737),(1637,1540282755446136863),(1638,1031441426146336916),(1639,7647042894575060158912220765814839),(1640,38552257027463477718431273704848826504),(1641,9445881516150320652447),(1642,7969714099905612619911),(1643,77379554490087314904653984),(1644,77379554463060768935108761),(1645,1035945575395221638),(1646,7969898762884168753285),(1647,16912810105),(1648,14228455545),(1649,1376381),(1650,1860056472676524094),(1651,1376341),(1652,1540300897387995167),(1653,12282298470),(1654,1736872),(1655,9445818464107209556049),(1656,13023910283277224443984),(1657,77380144830940816776732848),(1658,2064552),(1659,17114136630),(1660,3800466180030908145696),(1661,12618036868861838041110),(1662,38387564205356127059689510),(1663,1697910392141512736),(1664,7969808679346279424133),(1665,1860043277261791305),(1666,15237582613719651131447),(1667,111225344855152483302383633),(1668,279805582297411222430007156758),(1669,1080956277666685031),(1670,7969714103204348756103),(1671,972864940955279495),(1672,14093884491596093440062),(1673,99135754595085519656919108),(1674,34156213156237183216386080),(1675,139653278580857),(1676,1035937876733272169),(1677,1080990365681393769),(1678,62870636653085369849487496),(1679,1720444884026351671),(1680,12080971897),(1681,9334921788394361004116),(1682,1540287703248609302),(1683,1035925232349929606),(1684,314466089897991987591131881504),(1685,5829855727764107403288),(1686,8523301094991194112132),(1687,123709353689209),(1688,1540340482491293783),(1689,15101239464),(1690,197370860912702),(1691,436899197472735254),(1692,194069641347094),(1693,1540278906014588953),(1694,1585320400517308441),(1695,84626873647068672082255894),(1696,84628386334138555909193748),(1697,96716463925153332906426393),(1698,96716463893624286150385689),(1699,1531270607113789465),(1700,117110136406169),(1701,9445881516150320775343),(1702,1139543212245295273),(1703,12987079847173117173777),(1704,9371981942711529709673),(1705,972885831676248197),(1706,1031441424804290713),(1707,1139527816666587289),(1708,9445881516150522241214),(1709,7969898756287098986646),(1710,12101681162681919782980),(1711,68916741616796746657218708),(1712,7969862721992052097172),(1713,7969898756286629200020),(1714,12987016787982039588881),(1715,1031443076219478164),(1716,9445881514501254660255),(1717,9445881516149314142367),(1718,1697904892972556313),(1719,1035941177416278159),(1720,62871263855893024783581320),(1721,1139543212447015076),(1722,77379554490087314904318097),(1723,38386973864488878741905433),(1724,1148540514217484408),(1725,6235715653377287422097),(1726,1585320400987365407),(1727,1585320401456848921),(1728,14093884491596093202487),(1729,8191327264457945718919),(1730,8191327264457945768071),(1731,1062977070777934025),(1732,14093884482798926438455),(1733,14093884491596093464663),(1734,8486529193585601749044),(1735,959377234703327385),(1736,8301741982433502462088),(1737,855787295844065427),(1738,631425893485965107655808901268),(1739,226507516346424),(1740,65289853509024612403519621),(1741,11437373169657520111635),(1742,586853704731496090487578239174),(1743,7969961813278951940243),(1744,77380144848956864553558185),(1745,981901280825409620),(1746,77075699505508196780597405),(1747,1044961021121699973),(1748,567031852584698718711627063441),(1749,1153061706366836926),(1750,11437553318590484504598),(1751,111225344864159680946511889),(1752,2695489),(1753,1720444884026400823),(1754,38387453493361538668937248),(1755,1148522919883980959),(1756,959372835650085017),(1757,15237402448841687744537),(1758,9445818463007429746864),(1759,207994783005536658841307095046),(1760,13577312605488242360365),(1761,1144031963700273247),(1762,15301845112),(1763,9445818463007428714545),(1764,8191210140627843072027),(1765,67103020661321796974485639),(1766,711647912471830561),(1767,981897982155882520),(1768,59243416400319521383055493),(1769,1080990362527146057),(1770,15237402452140289875993),(1771,84628017358723585962909721),(1772,792726454291046533),(1773,7859218291844841676948),(1774,12986944728737324982289),(1775,554661822953339893131590664337),(1776,1540300898059345942),(1777,16913301624),(1778,1040457421158686884),(1779,815246651652620424),(1780,1585336894332600351),(1781,117110136447109),(1782,968391031363379333),(1783,564565342160809266113212563488),(1784,127555161366691),(1785,959367336615452819),(1786,125359358943328),(1787,1035953270701367401),(1788,15302656096),(1789,138553498476640),(1790,15033409632),(1791,16912416869),(1792,117110606307481),(1793,138552827387990),(1794,5756032705080064180249),(1795,711654512695975969),(1796,9335137994714465509540),(1797,999917878961823879),(1798,999917878961578119),(1799,1720444884026613847),(1800,68010268423848631332905102),(1801,77378373745318368619258009),(1802,1153061707239112815),(1803,1693419987928686648),(1804,977398225181523992),(1805,69825498456095),(1806,30830043577577798159613956),(1807,8486529194685113376822),(1808,1144037465621381278),(1809,86441664369572614550757395),(1810,6494015113553259995281),(1811,16912416821),(1812,15301804085),(1813,8892402627796626940069),(1814,38387564200851427920691238),(1815,1008926177124515936),(1816,9408843892471847182400),(1817,1157565308946677872),(1818,954848886466486293),(1819,116558434082840),(1820,725166961448943632),(1821,67103352950438944727810182),(1822,1540300897388191817),(1823,29319661111342756347977748),(1824,119687567288493311217205314),(1825,13503521126143398363185),(1826,125906229338245),(1827,1540282755446136851),(1828,725163654659670032),(1829,819738703185846329),(1830,1085478022457639057),(1831,1585320400316342304),(1832,1040457421158785193),(1833,53199193144132843315757192),(1834,7379521887177514999860),(1835,972865490711109768),(1836,188029843783767),(1837,1085469776657326242),(1838,1139503074969550876),(1839,981897982155915292),(1840,7084265880767993774144),(1841,8264902534729476866100),(1842,235851754373152),(1843,6678405983748827086872),(1844,968391028141875336),(1845,37222765392544992020978127761417830536),(1846,38386863053418398090657824),(1847,1720444884026400827),(1848,18610672720312785016853349397329739785),(1849,2292174757820739162940200808988716),(1850,1697891148137685030),(1851,7822243731756700311687),(1852,869299743725289634),(1853,6641507992001781465140),(1854,76471310414200724954185792),(1855,855784545857036423),(1856,12281954424),(1857,15089828501747556081668),(1858,15089914069593136472110),(1859,8560104494653659881605),(1860,2535563670948496279326200072478766),(1861,1540287703248461831),(1862,96717644530288698027540505),(1863,69218419633349396719222920),(1864,77379554359467529997664415),(1865,1860056472676524126),(1866,9335065917327406284959),(1867,1697926886091186270),(1868,38387859393794253418905656),(1869,6494042136800291659911),(1870,5192886172401683367290121199845428),(1871,8301940157310452310151),(1872,8264965591174996852832),(1873,453140764507470868012605882392),(1874,1720444884227702831),(1875,626455392838612595821153370271),(1876,824254950418931862),(1877,348491518001453017728641284673004371083400),(1878,60452526669359389095264328),(1879,8302007711304795758740),(1880,824246153117728888),(1881,702645112807268373),(1882,42540468476323463933257597833727721631),(1883,711634718332035101),(1884,1139538264442904745),(1885,716156463525953656),(1886,1013429776952729720),(1887,8892235963271715520648),(1888,8892375574860163776647),(1889,1013432525396369528),(1890,70126147101307335890870441),(1891,6235688627930359955576),(1892,5192923324204642602570378518978612),(1893,62870636594528677679530000),(1894,752181411314696312),(1895,1139543212245196964),(1896,810731503931105337),(1897,33551454927356013437829124),(1898,72541784865505680842326128),(1899,84627500849874128328622087),(1900,574473699433001609407595872390),(1901,1044962118283944007),(1902,1035927981732978822),(1903,9297983259302731743356),(1904,13577744987886713684072),(1905,111225344864159682556985361),(1906,96718234970215894479208465),(1907,62871780364728738858016904),(1908,15503130678),(1909,1265542285307985942),(1910,115457101755155197461012511),(1911,77378373745326066140283042),(1912,8560194570494699405457),(1913,76772656299278158145814654),(1914,9408843892471176093750),(1915,1139536611148849264),(1916,963883583378350223),(1917,9408979014204631015586),(1918,4706083592785844875715963922743428),(1919,76773541770015293968515198),(1920,633901773564405267665643651231),(1921,1013416030306050078),(1922,77380144830941916221218992),(1923,1080989262948409417),(1924,14093884491596227657809),(1925,12655038453846882656350),(1926,9445818463007429492847),(1927,8560158547195238596744),(1928,139101174407189),(1929,76473081517817778801025186),(1930,1044928033221836824),(1931,77380587354597864560689176),(1932,77380587593308439107633182),(1933,67704531911908040614010953),(1934,1080956277666684982),(1935,8486529178192438960152),(1936,1080989265834221673),(1937,76473007604740144639770648),(1938,9408699760789754757279),(1939,9445818463007429484711),(1940,72845824353562030937374772),(1941,8264843959344669401113),(1942,5132046386645690659658074191765652),(1943,1860056471401144375),(1944,1085497268072390820),(1945,77077507507122496574054502),(1946,59848063818106017361830023),(1947,10367462016680968249369),(1948,5192928284428313454026564494966943),(1949,1139514621721690279),(1950,84627500890423567606513681),(1951,1035953269560516713),(1952,1035953272043544681),(1953,8855473082259047522356),(1954,1080990366486700137),(1955,8855198339041673674776),(1956,8855473093254163800136),(1957,139102449369175),(1958,139102516789416),(1959,13023653535211940134932),(1960,36573843218329037118275592),(1961,76471199463488965147525192),(1962,42041338539532261265604426541458178193),(1963,139099160346652),(1964,68009715161141307633746065),(1965,1139534415011627092),(1966,1040457422299799716),(1967,1139536614101983396),(1968,12618716926699893350422),(1969,572010484828733462),(1970,1139530566788038776),(1971,139102516789368),(1972,860289795288826018),(1973,1139527817539010614),(1974,53198971783196262018416773),(1975,116560313131092),(1976,1139527817538797596),(1977,105565196853312),(1978,8194885799887981708993058270806048),(1979,1044961021926908037),(1980,139103321096220),(1981,1860056471602651158),(1982,127005807853622),(1983,98966248038424),(1984,15237555588271918473241),(1985,626467482428845602697482805268),(1986,127005673635892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719956,get4 s2719956 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719956 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e1e47f8b1f0a19 0x4cc3e48a0b0a92 0x16e41b1867b11f6 0x15045944f89812e) (w 0x1b141838e9d0c76 0x220c4848ecf082a 0x1a5c33b8e1717ca 0x23ec7c4863b8b72)) (q (w 0xd8c1a380970cf6 0x1b1c76448839f06 0x33a40e8886d1f0e 0x1f243878a0b02da) (w 0xd1c09985b90fa6 0x2132594c09711f6 0x3c2c2864e9d820a 0x152447f8b1f1d93))) (q (q (w 0x4cc59486951ea6 0x25c47d8f83068e 0x16e41b1867b11f2 0x348433d8f851106) (w 0x2ca626f8da29107 0x1e22785c5491331 0x1a244f847898266 0x3e1e344899c9f07)) (q (w 0xdac18a829507c5 0xdae2b68788852b 0x2182785c0971e15 0x5b40f48f898aae) (w 0x25c4cc833f0266 0x1c127c5cf0b1372 0x3c2c4dc8f8b06d6 0x3e0e1b188831f06)))) (q (q (q (w 0x242a37cc6f90159 0x20ea441c8831f06 0x19ec41b4d899b12 0x220c7c5c81b1f07) (w 0x3e3633d89b89107 0x120c008801507f9 0x25127c7c417082a 0x3f27c8c34d0692)) (q (w 0x10945014f9383ea 0x19ec4944a0380ca 0x1da63b484089f2b 0x33fa7cbc69111e1) (w 0x280a67fce17099a 0x1e544594a038262 0x3e662ab89989167 0x3e764308f9b812e))) (q (q (w 0x37827cfc0ef0cf6 0x152447f4fa18266 0xcbc3a586e31f42 0xe9c04b88fb0266) (w 0x220c59a8f9f11e6 0x220a59ac3630642 0x152447d48839f3e 0xdac3e44f9f812e)) (q (w 0x3e8c76486949f47 0x24247cf88ff163e 0x2c7e1a381330b72 0x23ec2dc863b1ea5) (w 0xdac7cf88fe8c77 0x2c7c329863b0f92 0x242c4678347012e 0xd8e1b18b351106))))) (q (q (q (q (w 0x1b4a31dc67b13d1 0x2c7e1fb88d10086 0x3e12524c1331491 0x2fb21b1c88306c6) (w 0x2dd259ace171992 0x3e162a08ec98aa6 0x1e2a7c5c3631f15 0x2b84358824d1db6)) (q (w 0x15b45078a0b144e 0x105c5f24ae1874e 0x3e7e05880ce9db7 0x28a2763c0831d8d) (w 0x3e8e1d88a29826e 0x23fa7d2c67b0fb5 0x1eba7c6c5491f1a 0x3dbc4cc47af8e66))) (q (q (w 0x1f327c6c0971f1a 0x3e9e1f983f5059a 0x9fe198837704fd 0x3d32012c0250451) (w 0x1672114c3c71ad6 0x387a198c6a319de 0x164a1bbc5cb1592 0x1ad42a086a31226)) (q (w 0x7a40778a1e8b3b 0x1672489c133067e 0xeec18082910c82 0xe2c1c783811126) (w 0x33be33b891e9593 0x165c5648ba917c9 0x31340d74fa98a0e 0x165c5648ba91f52)))) (q (q (q (w 0x2af44e54ac98a0e 0x5b40738fa98cee 0xe741a38dd50e0a 0x23bc6dc8aa71076) (w 0x21940ec81370716 0x234a7d5c90f0aae 0x1904283859d05e2 0x282c67d89328b3b)) (q (w 0xcc433587950bda 0x24ec308859d0592 0x7642b785970cee 0x21c409b85571092) (w 0x226c47989b50c82 0x19dc49d43319286 0xcc4344893c8b3b 0xcc45d4859c8663))) (q (q (w 0x313411443319286 0x154c6b5854116ea 0x16ac5fc4229878e 0x80c2c14fad8716) (w 0x160e09181330c9a 0x22dc14887ef11d1 0x1ad43248fad138a 0x15042a98ca90b1e)) (q (w 0xf1c11489091182 0x3eb611a83168453 0x3c061c583071e01 0x8a448788cd11de) (w 0xf361e68d6a9f5f 0x235a7d8ca09185a 0x1ac4c24fb3941e 0xa0c1eb4fb59016)))))) (q (q (q (q (q (w 0x36c38d42838502 0xf5e2a08dce81b7 0x19ba38dc68911c5 0x19be1c087cd0602) (w 0x35aa7dbc58f19a5 0x19ec47f4fb9878e 0xc1c4af87cc9f77 0x3ef61168c4892bf)) (q (w 0x3efe1a6834f11e5 0x1ed27e0ce7f0f05 0x19ec20d47238e46 0x1ed66e98f488837) (w 0x4727a4c6771389 0x3cdc4a54fc381c2 0x1a3448c494b874a 0x13742c285a89e6f))) (q (q (w 0x3f1617a87cc89bb 0x2b22473c21d11cd 0x3edc79242298452 0x334c79c4ac99ad6) (w 0x163c7994f258d6a 0x28241e68b989e67 0x240c7998cd30a82 0x3c921e6c5531172)) (q (w 0x66277ac68d1dea 0x26d43be89170796 0x190431f8c791412 0x222a0cccef50c4e) (w 0xf2e3298faf1f56 0x222e42c81e9105d 0x8a2504c1e9108d 0x334c7d842298ca6)))) (q (q (q (w 0x194c19885411c62 0xc4c114889b0aa6 0x205c0f488408663 0x35ac7db8f389c63) (w 0x233c4358f4d1deb 0x10ba792c88f11de 0x16fc15f84a514ce 0x4e4358832d0f16)) (q (w 0xcb62b68de1074e 0x10be0f7855710ad 0x283c5058a270659 0x1f443ce859e865b) (w 0x3c12533c56d094b 0x19ec11445e78bce 0x3cce1c58d209bc3 0x233c79cc38b1751))) (q (q (w 0x355c6904fab8cf6 0x6bc7d588d29f5f 0x34c15580289f57 0x23447d987949f63) (w 0x23bc792868d1afa 0x20f2792c9f70cf6 0x21147ab8f711dea 0x155c0f181ef10ca)) (q (w 0x172c78686aa9f6f 0xb6c51387cb0d2a 0x167c64d87950f32 0xbdc7d846ab8ada) (w 0x31c44da80bf09c2 0x21147ab8f71107a 0x7440f181ef03ee 0x25c34b83610d56))))) (q (q (q (q (w 0x3c945d485530aae 0x18447d589f70cf6 0x21aa05fc8df035e 0x163c17bc59f03b2) (w 0xf1432486b50ac6 0xfc41e3886a8d57 0x285a64dc1d103b2 0x2c643f44a1783d2)) (q (w 0x7b43f44f0d906a 0x39642324f259022 0x23427abc52b0116 0x13243468aa3073e) (w 0x239447488ef05c6 0x210a7d5c2b711aa 0x3f260f78fc78aae 0x234a161c2c30cb9))) (q (q (w 0x30459f4f339e66 0x19742c78e14967f 0x326c0ec82db10d6 0xed42c1832e8cbb) (w 0x21ac31688cf0eb2 0x15942b7867b1802 0x19742cf85a50ac6 0x1efc355829106aa)) (q (w 0x1f3c3a687a30f3a 0x1a543e987c90fa2 0x234434488e31a16 0x210c3018f4d0d1a) (w 0x3bec2ab88b70d4a 0x239447488d311de 0x3ccc46a89f7111e 0x11b21dac1af017e)))) (q (q (q (w 0x3d5a2c1c52b0116 0x3c4471f465d881e 0x2c6400e8b1e8d57 0x1e740b88a171c8e) (w 0x1f443a6870f1416 0xc842b687d30f92 0x3c2456a47598266 0x1a5428686e30fca)) (q (w 0x23a467f81330eb2 0x22fc3f947598ada 0x3c7434a89950fa2 0x2064355886b0eb2) (w 0x233c2ab88431c02 0x15b444788e90cf6 0x27dc79983b5017e 0x1aae6988464876b))) (q (q (w 0x3f1a45bc0971a45 0x22dc45fc81903d2 0x23a21dac8d3076a 0x12fc32e48b7817e) (w 0x197667f85a311b2 0x33fc46c840f1b1d 0x19247a6499593ee 0x15bc43583d30d6a)) (q (w 0x233c4da89950ac6 0x223c45b81af0cf6 0x12c604499591de 0x282c3758a170a22) (w 0x2e1c3e987c90e1e 0x2b0407e869505c6 0x342c38d404b8266 0x1bac0258cf68dd7))))))) (q (q (q (q (q (q (w 0xd844fb85571086 0x12e40c88e511aa 0x3eac64dce650fa1 0x1bac56080fd0d2a) (w 0x2654025856b0aca 0xed44fb80bf11de 0x233a025c8b706c2 0x103c295867b175a)) (q (w 0x27dc2b68cff11b2 0x30541718e72932b 0x1e741f18c4f0b46 0x1f243e88765144e) (w 0x342c6754c4f8fa6 0x1d644688c4f0d2a 0x155c4da88430566 0x15b44ca88191a42))) (q (q (w 0x235444788e50096 0xed44fb81af017e 0xed47e488b706c2 0xc3416586728097) (w 0x3b40748b1e861b 0x20640998a1702e2 0x234418680290402 0x169434684bf099a)) (q (w 0x21ac0f7858f016e 0x3d343f98d7d1086 0x205430e861b0aae 0x1d341ec88ef0d4a) (w 0x1f443ce87d30e1e 0x6bc05f89f70d2a 0xa645b804b076a 0x2fc01486eb11dd)))) (q (q (q (w 0x12e25286948053 0xc367e4856d13ee 0x167c3ca8ae11825 0x3f242b689f70c37) (w 0xc342e58d0b11c6 0x237c05f83b50052 0xf741718b868053 0x299c47740bf87c6)) (q (w 0x682186c1ef0d6e 0x1c3c07681730036 0xd640d280990e32 0x6867cb89028133) (w 0x17020d2c07102f1 0x21921dac62b0852 0x3a4c67544298aae 0x197440c875911a2))) (q (q (w 0x282c3ce8b190fe6 0x6bc34a87c90fa2 0x141c35d8b5911de 0xa446986c511d2) (w 0x1a742d7462b8b2e 0x103c31585cb0cbb 0x1aec5ac8cff11b2 0x234c36288e90a0e)) (q (w 0x18ae0d785970052 0x210c33d8ab9119d 0x2d14645462b8c56 0x1972339c6110bc2) (w 0x172c32ecbb3081e 0x1d667d788d28dd7 0xa445bc6c511d1 0x321c7c549958b2e))))) (q (q (q (q (w 0x7a40b3884311c6 0x282c283881916b2 0x1f443ce87770f92 0x18ac01486bb132a) (w 0x234c2cb87590d2a 0x1d6645b88d282cf 0x22de27384db18e5 0x7b43f9808b0d56)) (q (w 0x15047e3852b081e 0x234c46c86bb11de 0x282c0b385970052 0x18ac0d786950f92) (w 0x10a20b3c62b117e 0x1b1432e462b8ada 0x234c2e585970052 0x2d620b3c1af02ce))) (q (q (w 0x16942cf84cd1c66 0x1e742cb80290a0e 0x167a32ec6950fa2 0x2c8416146ab8aca) (w 0x197632e88d88587 0x22fe2cb8e330051 0x8c407384451539 0xf6436786991ace)) (q (w 0xb12222c52b081e 0x2e1c13482df049e 0x2ac1b8836503fe 0x238c4688e8b017e) (w 0x1bdc23685e30d1a 0x1cd4397808b116e 0x20843b288e50fe6 0xb0c0ff40ab82c2)))) (q (q (q (w 0x205405542c386e2 0x15bc22288bf186a 0x1504252856d0ad6 0x1aac32e840f0a56) (w 0x6bc2cb8029012e 0x282c3e986e902ce 0x1a543e8879d0f92 0x19cc1898e5c8157)) (q (w 0x6bc4fc88ef11c6 0xf6436780ab1416 0x1f2451385970052 0x1e742d184bf02ce) (w 0x22fc46c86950fa2 0xb1628388bf16b2 0x1e741628b1311b1 0x217a162c6950fa2))) (q (q (w 0xc428244458aae 0x20f426d80b70116 0x39242ab8f7118e2 0x10a435b8445102a) (w 0x14ac252856d0ade 0x1a5c05582c5081e 0x59c0d785970052 0x22e34a87d10f3a)) (q (w 0xa434a830d11d1 0x1a52055c1670b2e 0x2647c942c59936 0xb7c17181ff1546) (w 0x1bd439a87d30e32 0x1f443ce8c350e56 0xb0c74640998d2a 0x206439a80991582)))))) (q (q (q (q (q (w 0x1d9434b88d511ca 0x1e7440a8c350fa6 0x1a543e787bf0fa2 0x1aac055804b0ad6) (w 0x1e740b381af0b56 0x3f1c04586950fa2 0x3462045c1671f92 0x22c2e584490c36)) (q (w 0x165c01486b711de 0x2660b3884303de 0x14ac6b3867b1525 0x6bc04b809911b2) (w 0x67c33d8e5c8133 0x165c01486eb0132 0x304a04cc08b035e 0x29bc68c8a210266))) (q (q (w 0x2362055c1f50892 0x206447780ab1b0e 0x26404585cb02ce 0x18442cb80290d6e) (w 0x1c6c3674099835e 0xa404c80ab9a16 0x22c0b383d90b2e 0x2ac35b8b588133)) (q (w 0x59c1ec808b0132 0x27dc2cb80290a0e 0x1b1411483ca8053 0x242204cc67b0117) (w 0xc1413840ab8cf6 0x2294269808f0fe2 0x3c116822f1182 0x3bca0b3c0130012)))) (q (q (q (w 0x324c43642298222 0xa46dc8be48587 0x247c34889be861b 0xece1d986b08797) (w 0xfd41f982d30f99 0xc14044821901aa 0x604088811e8c37 0x7640478ddb10de)) (q (w 0x744423891714fa 0x19ce10088ae8cbb 0x20f2214c1ef0851 0xcc447946eb8aae) (w 0x1adc2148c528deb 0x1bd2214c6530d2e 0x252237ac0971f6e 0x10a433d86f51f6e))) (q (q (w 0x10a618680970096 0x1fdc73081131af5 0x18da37ac87111e6 0x27e471e82550e46) (w 0x39d43588139057e 0x282c2ce83a71906 0xc3434a87c9144e 0x30b231bc4290ca6)) (q (w 0x11b405b840b0a82 0x7b43fb84f116ce 0x23c2f985571092 0xcb4438893314d6) (w 0x3e8c02581d10c6e 0x1f2401480970852 0x10a6329830d0d2a 0xf2a31bc30d0b39))))) (q (q (q (q (w 0x1f241e5cd030cee 0x290a38dc4290d2a 0x4443c147238226 0x23c6ed8b271cae) (w 0x22de4998a6b1222 0x35ea45fc557108d 0x26563fd884f021a 0x51c4ca852b1ab5)) (q (w 0x7dc3758995917e 0x74445b81e303de 0x25c214871b0096 0x2d2a214c30d0052) (w 0x1c6e46089091542 0x2fc0ff83a31881 0x25ea510c735116f 0x14ac6b14a438cee))) (q (q (w 0x29be33d8a8694cf 0x167258fc1471af5 0x2c86025830d03c6 0x23cc0898bc51af5) (w 0x7b443887f70cf6 0x1a543e48a0b03de 0x2d66266859a968b 0x10a45908b45088a)) (q (w 0x1f443ce8029061a 0x20f2214c04b0d2a 0x2c7e42387eb163e 0x2b764998bc515b9) (w 0x1fdc56e81131ee5 0x7640f68a6b10e2 0x1a543e48a0b03de 0x2b762ab88488fef)))) (q (q (q (w 0x14ac0478bc502f5 0x1fdc53780291486 0x1a543e48a0b012e 0x10a402581d1061a) (w 0x10a63628da0861b 0x3534362867b0585 0xa418686531dee 0xb0e0148d4d1ee6)) (q (w 0x12c0ec81ef061a 0x9e412d87cc94df 0x240c2f28b2199a2 0xc14044890f15e2) (w 0x21b444987f5183a 0xa46dc867b1212 0x12c0f681d9061a 0x37ac37a4b4594de))) (q (q (w 0x7b45a2867b11e6 0xa402581ef03b2 0x3e8c04c8adc8deb 0x1bd402582c303c6) (w 0x1adc3384099861a 0x2194270863f0612 0x1a5c2ab8f7118e2 0x333c4b442c38bde)) (q (w 0x7dc16183a70cf6 0xa42f78d4d0132 0xc3434a87c91416 0x26602586f50892) (w 0x2af4161c5571089 0x274231fca87167e 0x24224b4cc950846 0x1bb24e8c85f156e)))))))) (q (q (q (q (q (q (q (w 0x211442c80890bca 0x2d644e84b458fd6 0x1bd404c867b150e 0x1a543e8879d012e) (w 0x27e433d81a08133 0x353434a87c91416 0x68604c830d0052 0x25a237acd5511e5)) (q (w 0x26434a89270d22 0x1f443ce8b590342 0x97400b40998d2a 0x2c7c6d481110202) (w 0x211c420883d0fd6 0x29ac2078c208343 0x17bc30884291266 0x25a62f8846c9083))) (q (q (w 0x25a24e8c67b11f1 0x25a6207852b011e 0x2d661f5839d1871 0x22418288af0f9a) (w 0x2fa443a87fb1312 0x166c25f816712d2 0x7640f68a6f0fee 0xa404b804b03a2)) (q (w 0x1a543e8879d0f92 0x25a20b3c099061a 0x155c2cd884f097e 0x150426d8e5e8fef) (w 0x213c3f5896909ce 0xa40b387f6915f 0xc3434a87d10f3a 0x1b1464940998132)))) (q (q (q (w 0x36e443688931212 0xc366dc893a82cf 0xd143fbcbe50cee 0x1fc2537c0990052) (w 0x3c116822f1c4a 0x215a5e2c0130012 0x308633b8c139572 0x29bc2cf83cb0f29)) (q (w 0x2a1c2ab8b1e8797 0x7bc0fb834b1873 0xf2c537863703c6 0xf2e04c8029012e) (w 0x23cc50588b30851 0x17bc3088d4d1996 0x2641a283410052 0x250c6dc890894df))) (q (q (w 0xa409b8a6f15a6 0x2641a283410796 0x35340b388f294df 0x34a44874c418ca6) (w 0x36e40b38c1d099a 0x2522627c3410052 0x340c682893d0d12 0x250c26685a30f2a)) (q (w 0xd145378c41189e 0xf2c04c80290682 0x154c33d8b7494df 0x10a433584af0a82) (w 0x18442f786c5060e 0xa46a68f73189f 0x39545384c538796 0x19ec2d188f10f2a))))) (q (q (q (q (w 0xa46dc80ab099a 0x1bd2537ca6f0892 0xa46298a6f0cf6 0x39545394a6f8796) (w 0xd2c2248d4d12ca 0x2424550893094e3 0xd2c72a896498a7 0x1e54505850b1aaa)) (q (w 0x29c462984cd0b46 0xa404b8a6f0696 0x142e1e584490132 0x250a31fc1d90c7d) (w 0xc145904a6f82ce 0x2112538c5e50112 0x7b45438b3f0146 0x3ddc75c8a710fea))) (q (q (w 0x243c57889030bca 0x21b44798893183a 0x25c31f8c4114de 0xd041a280a39aaa) (w 0x19ec31f4a6f8052 0x142c014809703c6 0x19ec051463f8796 0x28e1e5850b0052)) (q (w 0x7bc0fb85570341 0x142c537863f0146 0x28e04c80290796 0x68647c8db91265) (w 0x11a437684ab1d91 0x25a420785f10a82 0x14ac04786370797 0x19ec05180290342)))) (q (q (q (w 0x44c0918a668a17 0x19dc5f2850d12f6 0xa42cf87951416 0x2a54498463f8146) (w 0x23c1e54a6791f2 0xd2c31f8a670a56 0x26401480970a16 0x51443643cb8146)) (q (w 0x444543884d03b2 0x376c0c08e570226 0xd140d0852b011e 0x21ca285c1d10682) (w 0x1974593801703b2 0x395c088810d023e 0x14ac0478ddb0302 0x265443a463f83a2))) (q (q (w 0x7440f181ef03ee 0x265633d81a08cbb 0xf2c285863f0cba 0xa404b80990146) (w 0x36e460e890e8133 0x17f463c89cc8147 0x17ec2fe81088797 0x142e0898b4a8213)) (q (w 0x21f232ec86d10d2 0x299e2b789cd8cee 0x2d8c39782bf0941 0x240215fc3cb18f2) (w 0xf3415f88b50a16 0x1a242d284c519a6 0x194c0b088210d6e 0x2904044880e8797)))))) (q (q (q (q (q (w 0x31e45c389d705c2 0x7fc31c8ac107ba 0x393c39787350f66 0x2ae45a588650566) (w 0x243c54e89cb119a 0x194c53383cb13ca 0x5844108029012e 0x15942b5856d0ac6)) (q (w 0x1e8c3e987650132 0x1a543e8879d0f92 0xf2e33d8637068a 0x1cd41e6c1ff017d) (w 0xacc41e8e4f0943 0x2204442865d1572 0x142e0b0882110da 0x1e7433b8b131389))) (q (q (w 0x18dc1a286950fa2 0x371c56043cb8796 0x2ea41b085a50c73 0x32123d9c6110d6e) (w 0x842044a418d76 0x1a52533c45b08aa 0xd143d9c7b31992 0x17bc6a68c41121e)) (q (w 0x1bd41a282c494df 0x15b41e5867b0146 0x2c8601480990ade 0x1c6c40488010ce5) (w 0x12fc26684cf1212 0x243c54e89308ce7 0x142c3398b208e37 0x1f4c3e887650f3a)))) (q (q (q (w 0x29bc37a83450d2a 0xf2c2d5867b0146 0x15ac2b68029012e 0xf2e04c856f0aca) (w 0x33ba285c68d10dd 0x15b468b83cb0d1a 0x17bc3d946738132 0x299c39b8e408f67)) (q (w 0x23c454c893094cf 0xa404b867b0d1a 0x1c6a1e5c6730796 0x25c33983cb0cf6) (w 0xf2e04c856d0052 0x7bc33b8c131201 0x19ce1e5867b0c6e 0x1b4377875b0dad))) (q (q (w 0x3a2c22a845b0042 0x2d12036c8210846 0x282c3bb806d0aae 0xd1434a87c90fa2) (w 0x28c37a81ef03ee 0x58401486730cf6 0xf2c2cc856f0ada 0x7dc61c45998132)) (q (w 0x19ec051828503de 0xa404b83cb0b32 0xa1604c856f0ada 0x1fda1e5c4db0869) (w 0x68405188f31e46 0x15b40b080290cf6 0x28e14280990ade 0x23c2f981131d55))))) (q (q (q (q (w 0x1adc43a886910da 0x23e454a8d94886b 0x3ad45ba4599914a 0x17cc04786b71d56) (w 0x12fc23685030fbe 0x23c2f985410b4a 0x154c21a85990a56 0x128221ac0970ca6)) (q (w 0xacc41e84a1986a 0x21b432e88851572 0x16660b088211102 0x2d2c42782b30941) (w 0x260c47c8a951572 0x208404b897f114a 0x37ac3db44a182c2 0x2a840bf813f028a))) (q (q (w 0x8046ed465d9212 0x19ce48288050226 0x376a37acc351441 0x19cc37a8a871c92) (w 0x14ac047865d102a 0x25c21a85990942 0x158c0b088210052 0x2642b785650ad6)) (q (w 0x1e743e98765050a 0x28c1a286950fa2 0x2ae442744358cf6 0x2a1c6ed84a191f2) (w 0x19ec21a81d103de 0xa1401480970146 0x395c1148dda8147 0x23c29582031476)))) (q (q (q (w 0x27b411d8ebe8453 0x4fc0a286f50f3e 0x2d2c0bf87650f3a 0x2a7434a87d30fa2) (w 0x7bc33d8345121e 0x8a44a4855710ca 0x2624466852b011e 0x141c0518dc313ca)) (q (w 0x5844108029012e 0x2642b2856b0ada 0x15045c840a3850a 0x17cc34688971d6a) (w 0x2ac221ac6b70aa6 0x40454c884d07a2 0x23c22ccc1130222 0x47c0a38411175a))) (q (q (w 0x14ac047859902fe 0x25c33d850b08fa 0xa1404c856f0052 0xe74558411f8146) (w 0xdb43cf834b01fa 0x21940888101153a 0x155c4a4863f02fe 0x14ac0478229028e)) (q (w 0x47c6e18989125a 0x2642b682850146 0x26601480970a0e 0x28e40981e90dd5) (w 0x34fa08fc4231ad9 0x113428842858266 0x2f4c482444d8b46 0x3904226447d927e))))))) (q (q (q (q (q (q (w 0x132c720444d9c9e 0x1bbc226806f0b3e 0x7407486d90dae 0x2b745e982c280df) (w 0x39c021847d00de 0xc841fb816d02e2 0xc143f5444d8266 0xf1c35d855707e2)) (q (w 0x7cc59f80a315ba 0x11340e881e903ba 0x1d343878a0b0f3a 0x1a543e987c90fa2) (w 0x1a5c33d85f9068e 0x28e35380990052 0x1bd2226c4db1dcd 0x11f619083f70d56))) (q (q (w 0xc840518e4b0095 0x3bd41eb44cb8132 0x166640b86b70aa6 0x11f431fc5571021) (w 0x132c2b58599106a 0x1d9441888131036 0x1e743e48fb30fa6 0x28c72586950fa2)) (q (w 0x11f633d80990642 0x27643d986771381 0x1f24505802900de 0x1c3c0b887d10f3a) (w 0x3dc2265c6950fa6 0x166635b8d6b0aae 0x217c1cb8abd1e91 0xe7437585991212)))) (q (q (q (w 0xfdc2658701181e 0x10c00e80e71f66 0x35040b887c90e9a 0x4cc34a87d30e1e) (w 0xc84725867b08fa 0x25c01480a30132 0x1b4c2668c368997 0x1f2450580e900de)) (q (w 0x1f3c3df87d10f3a 0x13343794599803a 0x16642ab885b1936 0x12c2b284cb102a) (w 0x35040b88043003a 0x1d341fb847d0266 0x1f443ce87d30e1e 0xc840518e4b0d2a))) (q (q (w 0x7bc31f447d8132 0x264051847d03ea 0x11f63628f008147 0x81c265c30516b1) (w 0x206c1c5847d1e1a 0x1f44409879d0cf6 0xa434a8fa30f92 0x20ec2b68817103e)) (q (w 0x28a22ccc0990146 0x11f45538813073a 0x18fe1c588170d8a 0xc9c7898cfd105d) (w 0x19dc286882d064a 0xd0440d856d102e 0x2347474327906a 0x133433b8825105a))))) (q (q (q (q (w 0x282c3ca85a31e1a 0x206c31f8835064e 0x20ec2b685990682 0x264014881f102e) (w 0x19ec48743278146 0x1bc4328aab0b33 0x370c4f288cd1292 0x39c021850d0ada)) (q (w 0x282c3ce816d02e2 0x1f243e8874d0e1e 0xd1c09986950fa6 0xfdc0148507064e) (w 0x279a193c0a30642 0x155c79289cf0f9a 0x18fe40b81d10be6 0xe2c55c84cb1e49))) (q (q (w 0x1a543e4867b1036 0x207c19381d10052 0x264051883b0ada 0xfac7d689068997) (w 0x3c940ec83051026 0x206c1c58ab91022 0x207c40b84cb0682 0xc9c0e880990052)) (q (w 0x1a543c487c88997 0x7a431584cb068e 0xc9e05183270996 0x1f2451380a31b11) (w 0xc841938e4b0d2a 0xe5c7d444cb8132 0x1bc432867b121e 0x5c407389e50086)))) (q (q (q (w 0x7d40998d411f42 0x1c3c505879d0996 0x1f4c3e487d10e9a 0x28c1938e4b0d2a) (w 0x264014832107ee 0xe2c54f8c3e8087 0x264014881f1036 0x103c233406f8cf6)) (q (w 0x17c437640a38be2 0x264346881c864f 0x41c3eb44678086 0x18450688248997) (w 0x38243768401081e 0x19dc416823d0bde 0x20d4014867b1036 0x1a44417462b8132))) (q (q (w 0x10c40e862b0cbb 0xc9c61f462b8132 0x209459587e9011a 0x18ac32e8af10c52) (w 0x19ec40d84671076 0x10c04c881d0052 0x2647bf406f80de 0x3a8c73f84ca88cf)) (q (w 0x204c1e884671bd6 0x1bc2b6856f1076 0x26440e80290d2e 0x1a9c20d406f8086) (w 0x313c5f244678086 0x107c05144cb8052 0x1fd45f2808d0c0e 0x1e542d18b19097e)))))) (q (q (q (q (q (w 0x242452b88f91d26 0x19ec48788f30996 0x240a233c02908ce 0x3e2c23384cb8cf6) (w 0x21c3db44678132 0x3964051460780f6 0x12e1a7804a8c57 0x106a233c06f08ce)) (q (w 0x106e233856d0086 0x119e4888c4d124d 0x2a7c2ce465d8d1a 0x19dc747891e8b3b) (w 0x29cc211891700f6 0x46c083868d0f8e 0x10c0148b8b17a6 0x12c38146738836))) (q (q (w 0x19ce03780430ce6 0xe2c23e8ba91bdd 0x225c48889271896 0x10c01485070d2e) (w 0x1b1455346ab8836 0x2fea36bc38b17a2 0x95c33b893b047a 0x1b5c1c289b51cb6)) (q (w 0x1b5c2ce86971836 0xa420d86971836 0x1bae54f8f488b3b 0xa42ce89430716) (w 0x272a2cec41b0d56 0x25241c58677153e 0x16742cf87951d26 0x1676339841b0052)))) (q (q (q (w 0xe7455d8f3b0675 0x19ce1a783611f26 0x1676037804b0b39 0x1aec1c58a0117f1) (w 0xf440838fc08d57 0x1aac4888deb1cfa 0xf46285865d0ca6 0x39f411981070f3d)) (q (w 0x370c49689491bd6 0x66448f43d187a2 0x1adc2a987b3086a 0x1a543e487a30ac6) (w 0x106c2b683d1069e 0x225c03785070052 0x666021856f10de 0x2cd221ac5f115d1))) (q (q (w 0x10d448b450b869e 0x19dc48f823d0a16 0x15bc1e88199124e 0x10c20d859d0ada) (w 0x1a3403785070052 0x19760a78efe8333 0x8d423c83c91cfd 0xc6418b8c2f020e)) (q (w 0x197433985410aa6 0x370c466892d1bd6 0x15b42b783d10332 0x10c01485070b3a) (w 0x24820ccc41b00de 0x3c4c67743d19efa 0x248444b841b0052 0x24422cec1990086))))) (q (q (q (q (w 0x1bc021859d0096 0x15b40cc83d08b3b 0x26fa1e8c0430b3a 0xe2c54f859d8cee) (w 0xa420d8199127a 0xf44037804b0d22 0x12c2b683328097 0x22fa025c19907a2)) (q (w 0x1bc02581e90086 0x217a199c68d0333 0xf460e88e311596 0x2b1444286d51011) (w 0x2b740e883d10722 0x7a40fa80990052 0x1bc02581f303ba 0x19ec59f43d18332))) (q (q (w 0x203c60b87428837 0x21b436a87f48cbb 0x252220dc41b0cf6 0xf4420d8fbf1d32) (w 0x7d40e880290666 0x12c0f981dd03d2 0x1972199c19900de 0x1a3443289490722)) (q (w 0x1b521e8c1d10ada 0x24f4401887f0722 0x3e2c1e883331116 0x74402180990052) (w 0x7cc0ee81e903ea 0x10e0cc806f0096 0x2cf441e82331945 0x10c0608ab90632)))) (q (q (q (w 0x7d40f481dd0332 0x10e014806f0096 0x174c6288de10155 0xb44368404b8086) (w 0x103c0478ad708d2 0x387c48b8a7d06ee 0x1b142eb85b90b96 0x3c9c56b406f860e)) (q (w 0x21d430887cd011e 0x1bc7d1887d1e32 0x172c01480971926 0x1b1402185d70b9e) (w 0x257c27283d68133 0x209478b86110852 0x16e436280991e3e 0x172c78a85cf0ba6))) (q (q (w 0x166401480430bae 0x174c05540998096 0x1e0c2a080108183 0x232c08884d909ca) (w 0x24ec4998d671082 0x30404c881f14d6 0x175c2e78029012e 0x12c2cc40998086)) (q (w 0x12e04c856d1ee6 0x13e204cc6bb1bc1 0x25a477d848b1b56 0x86435d8bdf0f6a) (w 0xa42cb868917d2 0x20ba0ccc0990086 0x177c78a42339f16 0x172c01480ab0332))))))))) (q (q (q (q (q (q (q (q (w 0x26402582330086 0x21fc7d189d68133 0x19ec0b341999242 0x2ea20b3c02919d2) (w 0x11242ee8bdb1692 0x3daa168c6c50b96 0x59c16889171e0a 0x167c3ca8a0b0b32)) (q (w 0x37c46498dc30332 0x141c32983070d8a 0xa411980430b96 0x12c04c80ab02cf) (w 0x12ac0a2844685a3 0x23c4b484691476 0x1ed40cc840f0a56 0x6662e5850717be))) (q (q (w 0x28ec6ed81110269 0x23c7d1887d0406 0xcce5ec894d0a56 0x232c2078d2d08d1) (w 0xdde7bb852b011e 0xa42e58333132a 0xcce02185df0bb2 0xccc5bb8377122d)) (q (w 0x177c78a85990332 0x10c2e5802905a2 0x12c04c81670466 0x8a42ef89888333) (w 0x6642b68dc313da 0xa4283809902ce 0x12e02582330086 0x177c49d83771265)))) (q (q (q (w 0x26644d85cb0bb2 0x2dd2025c04b1ee5 0x10a44af84e50a82 0x363451988f91752) (w 0x174c2e586971126 0x19ec36285d70b9e 0x10c0b083630052 0x5841b180431e8a)) (q (w 0x5841b184cb0096 0xf8a025cf730096 0x2ea41b085a51b8e 0x1f4c3b286b70c22) (w 0x25a20b3c7d10f3a 0x363447c85411e52 0x175c2dc80290cf6 0x3047bf85530086))) (q (q (w 0x1a2426540c18086 0x249c2ef89168333 0x3d7411683768453 0xddc2ef88f885a3) (w 0x19ec4498a1b1212 0x3040cc43338996 0xcb445989688183 0x363448788f90ada)) (q (w 0x2594014867b11e2 0x175c2e985b90096 0x6660608f7f0086 0x168c576844b0f15) (w 0x2b8453f87950fc2 0x243c481856d1ea6 0x25c329867b11e2 0x12c4b280430b96))))) (q (q (q (q (w 0x8cc19981990182 0x10c2e580290332 0x28cc6c388f88097 0x172c34b867b1b1a) (w 0x194c025816106c6 0x2ac02185d70b9e 0x5841b184cb0ba6 0xcc2025c0430096)) (q (w 0x194c01484670d6e 0x3534186882c8157 0x190c0de85928183 0x5fc755854105e2) (w 0x14ac0478b4b0306 0x20b445a8f410226 0x173c2dc85cb0a0e 0x1adc2cb80290086))) (q (q (w 0x15b47d181348333 0x3afc76089cb0476 0x23c5a5819902fe 0x247c7a081130a56) (w 0xa46a6882d116a 0x10c2e785b90b96 0x15b47d18f18826b 0x6661c5847d0d8a)) (q (w 0x6f649d88b51396 0x103c49981991311 0x6f411e8ef71c12 0x3ce20ccc6530052) (w 0x6644888e1f1896 0x16e432986970156 0x6f602185d70b9e 0x21f416d83a512b5)))) (q (q (q (w 0x15046308ef51132 0x10c2e588b51e82 0x247c35b8553069e 0x173c2dc80291a9a) (w 0x8ce0de81350086 0x4cc2e788a71395 0x103c5118988861b 0xa4186823d1c12)) (q (w 0x4d40de80430bae 0x382209ac04b0466 0x387c48b823d081e 0xa42dc85d7026a) (w 0x24f209ac04b0086 0x2092119c82f1b72 0x2afc79641a18342 0x33a440e430d8226))) (q (q (w 0x204c2cf87951416 0x207c2fc847d0ada 0x8cc0d0830d102e 0xa434b80c10bba) (w 0x12c18980430b96 0x3e8c43f432d826a 0x22e44eb847d0ada 0x114c0cc4331927a)) (q (w 0x1e540b885a30cee 0x10c2b6836b0e0a 0x25220ccc133068e 0x22e18981990116) (w 0x11f42b68a4915a1 0x22c44b8911125a 0x12c01480ab065a 0x666224830c8117)))))) (q (q (q (q (q (w 0xa46a686890b39 0xcb66a6859c861b 0x168c13c84cf1001 0x2b8457d8795049a) (w 0xb6c33b882d12f6 0x2e6c2b683a71cda 0x30fa199c3450b96 0x172c01483330332)) (q (w 0xc341968d4d0086 0x22c09a804b0052 0x35340cc8bda861b 0xa4186881d1242) (w 0x4d402580430b96 0xcb61968028861b 0x22ac33b8d4d1395 0xcb6014832d0d12))) (q (q (w 0xcb433b8d4d123d 0xa409a808b061a 0x8f421a408b8096 0x16e409acbdf0f6a) (w 0x26604c8942861b 0x3c4c4b6432d9b72 0x8cc1968817103e 0x1ec5664233861a)) (q (w 0x41c2a986210ef6 0x1aec5e986a50236 0x172c33b893b0716 0x19543c7430d97b2) (w 0x168c33b89c50a1a 0x28942b6836b0f2a 0x10c1198133061a 0x230478942338052)))) (q (q (q (w 0x2294789430d9286 0x3d7418685df1266 0x2dda186c135047a 0x10c014830d0466) (w 0xffa119c08b0096 0x1724111843b027e 0x3a1c13c82cb05de 0x2ae45a5817f04b6)) (q (w 0x44c295808f1bb6 0x22ac3448a24865b 0x2f64790832d12da 0x172c014859717be) (w 0x20d2196c3d90086 0x1ed2199c82f0ba6 0xcb411e8043086a 0x3b5437643778052))) (q (q (w 0x1bb21e8c835125e 0x177c412892f1d5a 0x27b21e8c5cb07a2 0x1a244c443d78d12) (w 0xf4445583d70bbe 0x8f41bb8f771eba 0x10c2e58029065a 0x177c2078916865b)) (q (w 0x27ec4938b771ca2 0x12c0458233065a 0x24ea025c0430052 0x10a045c93d0b9e) (w 0x175c4e842339bee 0x172c2658d870086 0x8ce11986110086 0x8cc05581bd0661))))) (q (q (q (q (w 0x155c50440ab8052 0x2444490806f103a 0x10c01480970156 0x34ac408406f8096) (w 0x6840cc881f0c7e 0xc4c06085dd1572 0x2d241fa40ab8b96 0x16ac7b983070d8a)) (q (w 0x172c2838be505a2 0x12c0558f8b03a2 0x2ae03780290086 0x21f449d88b508f9) (w 0xd8c0ee8d4d0cee 0xa403780ab02c2 0x15c66d406f8096 0x23c2788b6708d6))) (q (q (w 0x3d0478f8b8f0a56 0x155c45740578b96 0x132c2eb8f7f0052 0x7d40fb805703de) (w 0xa4021804b03a2 0x15c6a6806f0a0e 0x74402180290a0e 0x12c03781f703ea)) (q (w 0x7bc33d82c280af 0x215a055c04b00de 0x2ae425080c18bba 0x353418985cb0332) (w 0x15c0558d4d187e 0xa403781f503de 0x4202bc04b0086 0x11a425584470aa6)))) (q (q (q (w 0x14ac04789690a82 0x4d47a2406f881e 0x15c055c0430052 0x25b40f48c20826b) (w 0x12c02186371f16 0x22120ccc13500ae 0x686460880914e2 0x22943fd8a7110e9)) (q (w 0x7640f681a10bbe 0x213c2ef885e8343 0x2640d081bd8aae 0x6641868f8b05a2) (w 0x10c2e58029026a 0xcca04cc0570096 0x172c5ef87b500de 0x10bc2ec8444826b))) (q (q (w 0xb440de419983de 0x4d40f785cb0332 0x15c025809903ea 0x66628380290086) (w 0x8f47bb8f5d07a1 0x4d40cc8f8b12da 0x12c02b809903ea 0x10c2e580290a0e)) (q (w 0x24f42eb89328097 0x22c36b8be480af 0x12c02180291e7e 0x2667c785ae8117) (w 0x10a43358541095e 0x4d630883070d8a 0x18446c385cb00ae 0x10c2e580290116))))))) (q (q (q (q (q (q (w 0x2f9202bc04b0d22 0x172c014808f0e46 0x10c79f8f410096 0x2aec0e18bbc8117) (w 0x41c0a780e51696 0x1ec6f383c88333 0x8940cc877b1cfe 0x66655c8deb1c9a)) (q (w 0x95c12e8c5f1695 0x19dc43e81991bd6 0x2f943468d510ed6 0x3d0479f808b1e3e) (w 0x12c02180290b2e 0x23e202bc05707b2 0x9ca045c9030bae 0xe144da8e5b04ae))) (q (q (w 0x3bdc119823d153e 0x10c2e5802900ae 0x12c34886530096 0x1a4402540298156) (w 0x8f47c540298052 0x237a021cf5d05a2 0x15e2a4804b8052 0x2f32055cf0311a5)) (q (w 0x14c2314199825a 0xa46fa41a188da 0x3ef444941bd8a92 0xd1c5e68d968387) (w 0xd1c0b642258266 0x4dc64142338266 0xc3608d87d68587 0xe9c6b6828b0d59)))) (q (q (q (w 0x1f4c3a6834f0266 0x2d2a145c7c9144e 0x3a844118abb020e 0xcb64588deb1cfe) (w 0xcc626c84e50015 0x22c419683cf1d4d 0x100c60483cc865b 0xca42e3433383ce)) (q (w 0x398a194c7a3179a 0x16ac41588ff0226 0xa402b81bd0cf6 0xdde3148bce86c7) (w 0x20ca1b1c54906c5 0x1a5c33d88ff047a 0xd3c5cf43d18052 0x10d44bc43d78846))) (q (q (w 0xf44346891d07ae 0xa433d88ff047a 0x21ec196891c87af 0x26f43b5828b065b) (w 0x1a5433d88ff07ae 0xa2e01483d1069e 0x103c704823d1f75 0x174c2eb89b712f2)) (q (w 0x892145c0290516 0x152414543d18846 0x15e02b81bd06c6 0xa402b85491365) (w 0xa2e1db835e80af 0x1b7a1b1c3a71f01 0x215a1ebcc09169a 0x3c4c7dd441b8cee))))) (q (q (q (q (w 0x22c40de80571272 0xa47dd442f8052 0x1bb403b8822888b 0xd8c1964447925e) (w 0x1f2434489bd0ed6 0x111c415834f0d2a 0x11146a689b70bbe 0x12c2f28f77085e)) (q (w 0x15c0de802912f2 0x10c02540298a92 0x6f402b80290bc6 0x1b144a240298a92) (w 0x12e01488ea8087 0x15e17586dd0e71 0x23ba0dec6e50b45 0xeb4357432d8cd2))) (q (q (w 0xbbc5b58270875b 0x2404d823b063e 0x422217c089041a 0x672084c9d9099a) (w 0x46c5db4085810a 0x26943498922833b 0x111e0fb85a2888b 0x24da166c2cd0f79)) (q (w 0x23f2225c9350052 0xa47b744678cf6 0x12861b1875c88fb 0xf52265c6771341) (w 0xd1c48842d585aa 0x25c47e43d5869e 0xa446d450d91f6 0x1ff403589748b27)))) (q (q (q (w 0xa404b87808b3b 0x23ec014890a8bb3 0x22a401488c48bbb 0xe2c36b8bf88bc7) (w 0x15242f186c711b6 0x178c34285dc8bc7 0x11f22eec549131e 0x17742a489991402)) (q (w 0x237223ec54911b6 0x26aa2eec47d0d26 0x280423345e38d26 0x177423e85e30d26) (w 0x268433b89aa88cf 0x1a4c233847d0bbb 0x11f633c87da88cf 0x178e449867b1189))) (q (q (w 0x26aa2fcc679106d 0x119c31bc0970cf2 0xacc04a463f8d26 0x335a321c3610f9a) (w 0x368a32ac5210afe 0x2cba32ecc77012e 0x15fc6ba46698a92 0x14f41878c730ce7)) (q (w 0x2ea41f7854d0592 0x17fc2ed838b16f6 0x1b1c291821d0cd2 0x13a46ec80a6861f) (w 0x1f3430d8fa717e2 0x2f1456c8183071e 0xc1404483f507e6 0x31610e86c7018a)))))) (q (q (q (q (q (w 0x19ec2edc6871331 0x19a633d884c8c37 0x15345ba867b1141 0xc3c10e8c9d0a7a) (w 0xda406f86de8d57 0x197c3e28719012a 0x93c12886a50c06 0x48c34789d30c52)) (q (w 0x7544f489dd0a32 0x180c314865e812b 0x37e6f286a513a6 0x25406f87490669) (w 0x221c4f8886113d2 0xfdc33d89291016 0x172c1ce85190246 0x19e447d40958b66))) (q (q (w 0x327431f80951216 0x2a142a8849d018a 0x52434584bf0a92 0xfd416d83ef0a32) (w 0x2e54238830f1176 0x15fc10e85a90956 0x39c36385230d56 0x11e400c88c3006e)) (q (w 0x50c0a6830f0f9a 0x1b1c2d484ab0a32 0x148c355857f043a 0xbb41668270812b) (w 0x25404188c3006e 0x5340a185e308f2 0x15fc2d484ab0a32 0x8741878c9d0d56)))) (q (q (q (w 0x48204ac6c70a46 0xc3c4518c9d0aa2 0x153400580150a92 0x87404a86550a7a) (w 0x19e46d140958d8e 0x11e4450853d0a92 0x1d1c38a40c58a7a 0x202c4858643143a)) (q (w 0x27744438eb310c2 0xfdc4cc88371252 0x19e47b740df8716 0x18fc06f85490243) (w 0x37e1c585510a92 0xe2c06f859913e1 0x11ac20e85ad0d4a 0x74410f8e0d08ca))) (q (q (w 0x127432a857f0a92 0x3144488b0b0022 0x148429e809515fa 0x82c0ac40c58d8e) (w 0x3c2418655145a 0x14f404a863f018a 0x2c062c54d0d8e 0x140ac40df802a)) (q (w 0x15c431786b083ab 0x5cc01084fc861f 0x298c3d0870f01ea 0x175468940f58f2e) (w 0x5c400e816c866b 0x9442158a608b33 0x30e25c80c28857 0x364a1c7c38f120d))))) (q (q (q (q (w 0x9145a845e38702 0xe1c1be89a68c87 0x2a021bec9f71d22 0x25c48c465f856a) (w 0x19e422546ab9236 0x1ccc3d8860e8d63 0x1b562648c048da3 0x100a372c42316c1)) (q (w 0x1bb61a480ef15de 0x1bbe04b80291319 0x17d2379c9510631 0x9dc1838a8b0fde) (w 0xa4286470384e2 0x1844798450d91fa 0x1c8e33b877a8e37 0x2322399c6791151))) (q (q (w 0x22b42ec87438cea 0x224c1168d488e93 0x2400987810cf6 0x1adc5d4475b801e) (w 0x231433c875a8ed7 0x109c2e3475b902e 0x1634241442784a2 0x17b4574477b8b12)) (q (w 0x1bc23c4c22d0f07 0x142c3ad478b992e 0x3c00980090fb6 0x19d460d86688a17) (w 0x24009800f0a16 0x1e3e33a87da8a17 0xba23d8c3891981 0x23123d9c6fd0e76)))) (q (q (q (w 0xd04197450b8a16 0x24009847c8683 0x32e223ec8a9001e 0x158c3bd887303ba) (w 0x1a3c3ea86290eb6 0x1dee00780090026 0x1f4426981f31cc9 0xd1c5e186950fe2)) (q (w 0x146434987c702b2 0x1d6c2e981610ef6 0x10cc34787d50c96 0x14742a982870ca6) (w 0x1a2c466850b114a 0x4c00485d90f82 0x15042414287801e 0x243ed8553050e))) (q (q (w 0x1702143c00f0026 0x1cca285c5c3198a 0x4c00487db050e 0x311c34a4287801e) (w 0x1f6c14387428b87 0xa1e00780090026 0x3282325c20b1725 0xa1c458822d0a92)) (q (w 0x24009875b02c2 0x4c00487db0e86 0x152c23e4733801e 0xa1e39982871162) (w 0x11f62a3853b0905 0x3c3ed82870cd1 0x2c72143c0130012 0x524563448382ae)))))))) (q (q (q (q (q (q (w 0x19e445047338a46 0x1dee239847908fe 0x1ef614385490f02 0x1f0650c868f0fa9) (w 0x1ef43e2c78f0f25 0x1f7e33c87808f7b 0x1f6c33a87930aae 0x1ef471781ef1cbe)) (q (w 0xa1c239847908fe 0x1f1c1d3879e8f7b 0x21323fbc6930d16 0x155c5ea801706da) (w 0x203e33a8792900b 0xcba40aca9f0ed9 0x174c34a47478e8e 0x1f6c1a7868f0faa))) (q (q (w 0x20c61a7832e902f 0x205c3e48a270f81 0x1f06345879f074e 0x1f063e086930f8d) (w 0x1d941ee88050fbd 0x19d43c98d810fce 0x1f046e787bd07fa 0xa1c23f847908e6)) (q (w 0x22841a2868b0f3e 0x1a4c34787c70faa 0xa1c23f847908e6 0x1d9c285479f8fee) (w 0x30b41c587c48a17 0x11cc23f84790f3e 0x205463047bd850e 0x11cc3ed87bd0cee)))) (q (q (q (w 0x19a4143847f08f2 0x2740d946698fb6 0x1f6c2ec880e8f7b 0x11e4239866918ee) (w 0x372a2ecc28708fe 0x5ca2c2c585040a 0x27ba334c1711b7e 0x1f1604b87c18cfe)) (q (w 0xf141cd47c79332 0x9c23efc35b0502 0x12344a047f784ba 0x1412402c463091b) (w 0x19e44c5480f8222 0x205e5138d10902b 0x205408989310995 0xd3c414834b11fa))) (q (q (w 0x42c6c8434b93ee 0x210603a8f9e9067 0xf3609283d70799 0x215e2b584c116a9) (w 0x1941288eeb02e1 0x21a61fc851890b7 0x1462437c5ef0269 0x1a6a445c4b3096e)) (q (w 0xbaa1bcc3790c16 0x1b7c39d813100c6 0xf7415b87310dfa 0x1044407406387c6) (w 0x225e1c582ac8c17 0x13e244dc5811c75 0x10cc00544f9895a 0x1a3c7a148a395fa))))) (q (q (q (q (w 0x12b42458b74914b 0x137c5ba48a78a6e 0x50c42648ad89d2 0x122c23648af829a) (w 0x22ce10188f29163 0x212e6ea87951095 0x1d9e3b38c991701 0x1cb245ac3a71a69)) (q (w 0x33943ca450b8a16 0x31bc32848b98b4a 0x133c59b8f3c8ca3 0x476002811c9177) (w 0x1aba45fc2131949 0x6445ba48cd922a 0x240633a890c91fb 0x1f345d449158a1a))) (q (q (w 0x1a3c045491f85ea 0x1ec73d85188117 0x118c23488a7010e 0x248e7c289009243) (w 0x22c3478f4312a6 0x9ac734493997ca 0x28ca49ec5b10cda 0x12ac426893d0cea)) (q (w 0x194c2d5888b1b06 0x22bc28f8519119e 0x2594736493d882e 0x211447982db03de) (w 0x28cc2ab81350cda 0x21b41d88675121a 0x163425688f111fe 0x24f434985630afe)))) (q (q (q (w 0x1a2c48789231116 0x194c2d5851f115e 0x23c2445c8cf082e 0x19b431386931b66) (w 0x31743fa830909c2 0x59c5138777121e 0x7d434a87c90fa2 0x3b44200854911fe)) (q (w 0x222c20788f91036 0x1b620b3c9390bde 0x1aca49ec06900ca 0x78440d886d0a4a) (w 0x147449046b383e6 0x48420785f117de 0x143416289f717ca 0x23fc45287f50d66))) (q (q (w 0x12fc26b84d909b6 0x1ace255850d114e 0x2f940908417101d 0x14344538519115e) (w 0x1a4c478480f8956 0x229e0f482c4914b 0x147c4074921868e 0x1a4c47889211036)) (q (w 0x155c2a4884511fe 0x12fc359808b0242 0x3e14090408b8a1a 0x5ca045c9010116) (w 0x8e03380c70046 0x2592045c08b1215 0x134c56f40c78d26 0x16242c68b748d67)))))) (q (q (q (q (w 0x24860a8884c901f 0x3ec248fc6c5123d 0x24fe1798207016a 0x4824a6c1491475) (w 0x118a4adc90b0a82 0x14742a9840f1146 0x1434449895b0242 0x233a286c08b1216)) (q (w 0x168a286c50d0be2 0x14624adc57303ba 0x11d24afc149101e 0x14345f2447588e2) (w 0x114218450d9216 0x120a218c45508ba 0x13042cd448383f6 0x19e454349658ae2))) (q (q (w 0x26561d88db492db 0x17bc0b3813511e5 0x4d658989091466 0x35fa0b3c3471149) (w 0x152448049a58ae6 0x26ce0888bc8934f 0x26fe4578083119d 0x243c2b983b11815)) (q (w 0x155c422868b03b2 0x5f24e7c675121a 0x1f4434a80c71166 0x141420084590eee) (w 0x383420f884d0202 0x23e44d9858d12be 0x1842868f850aa6 0x147c4df886d1272)))) (q (q (w 0x1a4c47889cf1202 0x22cc4d388fe9167 0x3b6c28248b39216 0x242c45781110a3e) (w 0x31c51d88f2915f 0x31e45788b30a3e 0x25c446785ef1115 0x1a3c48189390b82)) (w 0x2ab4436488b97ca 0x1ab4479839d0762 0x8b39b02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421964425521710937873090615849997337411588),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,5679748152584421537332547559735301),(18,1315106069726666765),(20,139102516093015),(24,7674566192526900969608),(28,8560320691077555454101),(29,116561655931045),(33,1157564208629350464),(37,139102516478039),(43,33853833920188962826453008),(45,1040433780048076967),(49,1961803823414759016182111563419314598217376360053566750724),(54,56831149707677812535844777337190285328),(55,5132024103423785234220576025157785),(66,7969952817074343690373),(69,14027227188),(74,1139534415212847257),(75,16979255381),(76,8707908163813171175630),(81,69218862422772157221511304),(85,1013402285940146206),(93,6862963503626974257287),(95,8194885795656482901274490455908384),(96,8412417925680925843484),(97,1004398385019617423),(98,628950012817067022547109953668),(99,532378598834152020207127175220),(109,28412155085388391460806675),(111,5152358504997523792227912499404993),(113,6235476935654773530676),(120,5829873772402676318229),(122,13023784152795743199237),(126,36573843258877928788131872),(132,13577884560991651110985),(142,6641530511650192507015),(143,13909308950172276285465),(144,14228553849),(154,17677869543714034587822731203665816036623216210926697468821536),(157,702645111263600673),(158,212945636025492529259076435972),(173,4340871461158526861009240978546834),(174,17113743462),(175,963870386419851397),(179,7932910666152312995865),(195,9408708777335999340706),(196,108202919607636519171989542),(202,842260551560233107),(204,1860034479557697561),(206,125908377051269),(208,8560262142083443753095),(210,5903647236803349586055),(215,15302197369),(222,38386973864497125750399008),(223,557121078272726585324201902213),(225,139101174259764),(231,255041944922841821393214185492),(234,6715326495144419672197),(255,14905446628856040898589),(274,4464580488032411901977),(275,2576128490155799620174094440783916),(276,8855337975369738035254),(277,170982581846078),(281,84629271876933286239608852),(288,99517413433477),(289,1085495068914524333),(291,810742502202318980),(292,9445872501801958678696),(293,1026919682631049348),(297,108209708009455643145977862),(298,1324114368627269638),(304,1035927981531660455),(305,1035923583082487942),(306,1035927981531652230),(308,279808000370424893023302664236),(310,111225344837124888237309997),(318,8194885799887981708993058002346016),(319,3456787025698743914287274030935318923653128214),(321,1144019320927789214),(322,693272718202672635502240440345),(323,1335409),(325,869298094726373530),(326,1026924081684324520),(327,111225344855152482161532945),(328,102266259734690),(330,792374714829082662683344633876),(338,7084410011350776119444),(339,62870636653088118829883534),(342,1135039063399170237),(343,5111761501465224958596606862622853),(349,1585329197751148561),(350,1396146674501804047),(351,3992146471252161624255490651304732565120294978),(353,124826276740054089982205983),(354,4464580493530641137696),(358,1153027619224346784),(360,70126220964851972092272793),(362,9372022455321329352886),(364,846776246755074181),(379,12987264519496851505181),(384,1085473625552068770),(390,64381978300462753186365464),(391,14093884491595690663998),(392,4685968444013859758102),(399,6678505071188846551193),(403,9335083936124767641736),(404,1022571721747150195295640870967),(405,160950945523586523114898718742),(406,1144014372185055295),(408,1085487370991116421),(409,29233155004771096109321830248753300217136857399302),(410,99136086636478846428848196),(412,1400689310483095607),(416,11437526295343385714710),(421,963836846482661433),(430,549711269803552101045015560334),(433,124826276893188572544688153),(436,14905446626656480772125),(437,15237582615368918556697),(439,38387564200849228427616281),(443,124826276857169123924959305),(444,1711436585461194781),(446,77379554359463681237180473),(455,9334921801041160978591),(457,851279847053607069),(470,1720444882952609847),(473,14093884489946221633567),(474,13208377720715449393231),(477,1148524020670759074),(484,860288145685758111),(485,70126220906301878401376392),(486,1961803823506102849459480448224586518935529353112981790726),(488,36573843430028459395964953),(490,864791192133902361),(491,67297846542059583611342566561849425926),(507,1491011),(508,67405584369311056089612424),(509,534855084371945943980223701127),(510,887298196832829572),(511,896305396087570564),(513,84627205701971148200394772),(516,11953940565911115702276),(524,954875284611965060),(525,125354795540508),(526,1026937276964839556),(531,108202919607636518232317959),(532,76473450484245892672528553),(533,3837386685925652897799),(534,12027664488512367419398),(535,6678482549341814923397),(536,6653437518339196800118881595760708),(538,1031441426146468004),(544,1035945575865450695),(545,963883583378350214),(546,7181353014),(547,12986944728737795022865),(549,9335016377178527531072),(550,62569327548896197049720968),(559,7969952812676565639318),(560,7933005268139210096788),(563,1139534413736370260),(567,15053020595190753755202),(569,923326993851793540),(570,1144037465621373086),(571,109963444731976),(572,932334193106534532),(574,123709354000547),(575,986377388634980484),(576,9335137994716411928752),(577,549710363957796167558068674705),(579,32040297616812779986280454),(582,9298240004618901397700),(584,76473450461726245536727221),(589,15302434965),(591,108211847831768195266109472),(592,97020983042052101526446105),(593,871608923411475773052359835680),(594,207264452165664),(596,7674638256168252850309),(613,125358687854678),(618,139100368904345),(622,77380144799408472492081311),(629,72845344589573134576918664),(635,5192923324203904674261184871137439),(636,8855446084306689687696),(644,6383334645262242160775),(645,487302628465918862921066335602695125450796),(646,139101711269940),(647,70126147101307336494710916),(649,232759024105024499357919133716),(663,1589827299149684758),(685,5172640919437395312998133433540770),(686,138553499222172),(688,14429782142),(692,1585320401255530527),(705,70125556787483128968192145),(706,8301967165713808564359),(713,1139503072822354004),(716,10330428900450345598981),(718,7822320286348798533641),(734,4169401045560502714385),(737,36573843218329037118291988),(738,4685981958111478079561),(748,80273342496881),(749,14228062261),(750,15302574166),(753,9334921800491270922387),(755,9445818460256972906672),(764,10201243672),(767,9335065917328211706009),(768,59847953106111429574983815),(770,279807395833728110513388732462),(771,8855342471824217809008),(773,972894630990520453),(774,2271899778577775274351287710793772),(775,13429788191944442740780),(781,1736757),(784,1080994217999302828),(785,1135039063399170220),(786,633901471333153050184327233708),(789,6937151125369838634485973426880599),(790,13208377720715449131055),(793,1720444883556900943),(795,16980295765),(796,348489191507637114391032792634098184552480),(797,16107044917),(799,139103321989303),(801,1044961021927006341),(802,1585320400047841297),(805,77379554463065167451660447),(806,5192928280498603478425379494158486),(807,1144046262788145329),(808,42207877518690417524345286283314208908),(810,9445746393866841956512),(812,58337607564905675761115289),(814,9335034403677772824780),(815,93696215424967663082151983),(816,15680241429891399680048),(819,11806776430441095692320),(820,381130209245056508359676059865417519267846),(823,5192923329041194462796328870584482),(825,77379554463065167384281233),(844,9335137994714801275044),(852,911162256478245234053829091376),(853,1139528367697477686),(856,1139528366354800704),(857,12987016787982039621649),(872,307042076882518952194490089516),(873,21763099804354644795244548),(874,111225344864159682825822285),(875,76473450290564168848580770),(876,1787965337157812228),(877,1153027620096827559),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,3514711),(882,279805582297442755326731616278),(883,3210048751589394792470),(884,3547445),(885,8855283931627675132016),(886,255041944922882352690147565590),(887,1139533859148005463),(888,14905541226988472623148),(889,869294245563089044),(890,32156604294336873187008631993215293213108999553053),(892,14942214005765513011206),(893,3547409),(894,1769972931565568044),(895,3252501),(896,207993875794555023565875363844),(897,4665449443192947628577975480631432),(900,3449113),(902,3514649),(903,3547417),(905,3416349),(907,3514653),(908,3547421),(909,1139543212379906212),(910,3547423),(911,3252517),(913,1026900988382969977),(915,3350823),(916,128452426897000134244352014),(917,14352044320389790793794),(918,1783483730447679532),(919,14499618272979467206722),(920,1819512527466643500),(921,1013428126947205273),(922,14942340130748496445506),(923,3252549),(926,3416373),(927,3449141),(929,16912769145),(930,62870636653085369849487502),(931,1896049531741986838),(932,7895940630560291979385),(934,3547447),(936,3350841),(938,307041168527758110209454997532),(939,7969961827575153287318),(940,1157564203730337856),(941,1335320),(946,3547457),(947,7748690119768194955010960534372418),(948,14315123807345938309124),(949,1148557009375502524),(950,92368775725188),(953,314470925933311835585707712529),(954,12138101729434332725256),(955,3514697),(957,729663412976517205),(958,981897982156275784),(959,14610298737421724516418),(960,954843394345042004),(961,1085493418573504676),(962,6235720159176139391109),(963,2793793),(964,1085493418573504675),(965,2576128492272046993798201755557932),(967,80273342496893),(969,1134987379439861884),(974,3514721),(975,7932757550916841644097),(977,3383655),(978,3449191),(979,3481959),(983,277332120402588641210264829996),(984,959372835650044061),(985,32038895664264827462058000),(986,1080990367828877417),(987,1080944183911415920),(990,56825896815999337094086801),(991,3481969),(992,16912416853),(994,8053776469),(995,14228062295),(997,3449209),(998,1139516821281816738),(1002,1035908187637710950),(1003,684627416702812184),(1004,3416445),(1005,80273342496888),(1006,14130714927699797540944),(1007,9408974489714014150812),(1015,1031430430090764457),(1016,657604719426961424),(1019,6752301057431852613767),(1020,77078356084364336608592032),(1024,6678482547141717557264),(1026,623994323909329229576287076548),(1027,9335061397779960561716),(1031,8228216242956611608628),(1034,117661972242518),(1035,15237582624166085640254),(1040,548888),(1041,1008886589873487968),(1048,93696215424967663081955350),(1049,8301850071023783952520),(1055,84626873538978432130621448),(1056,62871558931741709610090631),(1061,29319661138377549862395929),(1062,810728206269186100),(1067,29319661214948090383171606),(1069,255037713055279355440497082375),(1070,1085497268072390852),(1075,9408924951217087725728),(1076,534855084371945943980223676552),(1079,9335137994715606556841),(1081,711649014467035166),(1089,76473081297118850762317849),(1093,59487314056861773395291519305988489268),(1094,6235720156976914792583),(1096,1013428127148531847),(1098,6752269527285920596103),(1099,8855504620655411175605),(1100,77380661380308926490812592),(1101,557138307605708116860219867270),(1102,4422080338314117699579800034803847),(1103,1026920232118288521),(1104,119860593524856),(1105,8043748802220925706402),(1106,118209580023860),(1107,36573843403003012199981081),(1109,4685909891719199383577),(1110,8302016732799110881332),(1111,7933059317382052503604),(1112,8560262140434176311432),(1113,4259744533571908298643776850830123009179050036),(1114,1616862092596879415),(1115,8194885795656482901272291365355549),(1116,38387564200849227957911584),(1117,240182432915900689068106874897),(1118,824242854582845560),(1119,9445818439364976550033),(1121,7969754636150751002757),(1123,815235655193903188),(1125,1031441426146336915),(1126,4685896367175817945110),(1131,11437373174605389684767),(1139,77380144799400225215422617),(1147,31133049917342388127719446),(1150,62267206792470830632886324),(1152,138550545686580),(1155,869299742987010207),(1161,29319919505384022590332953),(1162,117659824758836),(1167,9335137994714264248482),(1168,64986404348308216452513844),(1169,959379982408163380),(1170,9445602257235269116061),(1175,1031423831812808851),(1176,125906229469332),(1180,7933059317379904643124),(1182,14647043593583743614985),(1183,515044718680813029445344657553),(1184,9298240004618901356740),(1189,26296534905579584574660628),(1190,7969961819875954598024),(1192,869298644079460514),(1193,8892362086054467592393),(1194,959359089875525766),(1195,11437274089914821238809),(1196,72846082639502610793832584),(1197,12987079838375883300889),(1198,125358553636948),(1200,15302557817),(1201,869298643609600157),(1202,1585336894332985417),(1203,7969898751338826875015),(1204,8449568166842304110745),(1206,689132664724553756),(1208,8855473082259450224692),(1209,99517144924293),(1216,77380144655277888233537695),(1226,314470019017617724775464173599),(1234,1585336894332592153),(1235,1013427026227306548),(1241,972894627769163909),(1242,1139514621721690274),(1249,77378373754332164943773841),(1254,125354929758238),(1255,532378598833980852630532292639),(1261,77380587377132908483698833),(1263,77380661164111952100982929),(1265,869296994543485073),(1274,19647258430258387018293270),(1275,1376313),(1276,1540287703718486089),(1278,2892057),(1279,846776247090651269),(1280,1139536612759609513),(1281,28412966823206172338888711),(1282,29319661174406345270697992),(1283,12618009843414641926169),(1285,3383639),(1287,3383607),(1288,1265545583910117398),(1289,18740416487078581047050260),(1290,38386530966984125631946777),(1291,693275741660924309344107044884),(1292,1720444884228038718),(1294,11437553313092724842521),(1295,28412966746631784064270356),(1296,3568273057008844520987282489614879135558271005),(1297,38387195238940657437827097),(1299,3383679),(1301,69824827285535),(1302,1013428127551529110),(1303,972894630990479493),(1304,108203546837467972772749385),(1306,9297884160865784561694),(1307,8302007698110253547656),(1308,959366238110498973),(1309,7969862721992052097160),(1310,977365239832674376),(1311,977347095474798616),(1312,9408979019154379514015),(1313,125357748330568),(1314,2892061),(1315,725145517147291678),(1317,9998612718994336612418),(1318,34155954870289456265691158),(1319,3137889),(1320,38387564200849228897583136),(1321,15200626076827186176032),(1322,118209580613684),(1324,8702163913194689032935436039241760),(1325,240188780329896536974230421536),(1326,64987179143083960426365063),(1327,1157494381789249600),(1328,31435871731111196889497625),(1329,3416405),(1330,7969961827575354613895),(1331,29961965646353113902888719171839629873414008258626),(1332,9335137996365947904201),(1334,1062975419631304873),(1338,29319402897473515901288480),(1339,7121298999746992791697),(1340,9445602259984048185489),(1341,8191327264457543114887),(1344,11437526296993122934822),(1345,3137857),(1348,77078356138407532808282274),(1349,869296994543542434),(1350,7822288786995836600404),(1351,76472859994752709825937568),(1352,100616454529047),(1353,756688860037677108),(1354,7379386762146062336052),(1355,13208440776058035019846),(1356,6715303975492518330420),(1357,689132664657707060),(1359,125906699329705),(1361,262470492037476332793191841836),(1362,117110606307475),(1364,7933005284632488460420),(1367,9445881489758954447001),(1369,7674552683927042113669),(1370,59848580340445931772117127),(1371,139100368904340),(1372,139102516584605),(1373,855784546259771542),(1374,1031427680908943508),(1376,36573843258876829008003104),(1377,8449622213886123122823),(1380,77380661380295180246335647),(1382,8560158544446727987336),(1383,1445725306958438462),(1385,34155733495849772466307094),(1386,4685909891720205828118),(1388,9445872482559699689625),(1389,38385793119740826197737504),(1393,15200409884801337065504),(1394,38387453493357689371549721),(1395,5152286701149998147341654684778638),(1396,1044961021927170212),(1397,711652310518341665),(1400,4685981958111276752969),(1401,3449161),(1402,2892105),(1403,31435650338658765257310216),(1404,11806208974138932191257),(1407,76171182140357687318487176),(1408,631422264494694302494345109649),(1409,1139538264443166884),(1410,11437553318590417379366),(1411,96717644530288698296041501),(1412,194072325898302),(1413,1013429776953188487),(1414,103366241001619),(1415,13023694084103609974816),(1416,29319919406308679548862496),(1417,1585329197751541792),(1418,188572754493472),(1419,67103020796430335752716433),(1421,123708883837075),(1422,4503148070054836992469201363058833),(1423,418470887030793752442518601744),(1425,125906699329709),(1426,31435650338658765123092488),(1428,68010121088617062100770900),(1430,15302557864),(1432,12617949317),(1433,12148121748),(1434,36574175444392491285413913),(1436,29319402856925724011560968),(1437,1139538264442904740),(1438,864776896871931929),(1440,154487222747158),(1441,15089945617330784911409),(1443,12080291892),(1445,1139510223205318804),(1447,106389641590200916993515552),(1448,1044961021926867077),(1449,125358553669716),(1450,29319919505397767626555414),(1451,72845455256526777146785932),(1453,716158662482231443),(1454,959354142341644435),(1455,176478126473248),(1457,13208332683068834390054),(1458,4868332964281059952614886513688712),(1459,72845455238512379174199438),(1460,8191075032088595030158),(1462,110510113488912),(1463,96718234826099057001496593),(1464,1720444882482896927),(1465,9445818464106941358256),(1466,981897982156111924),(1468,855784545655709831),(1469,1153060604975915181),(1470,99136086640974748803276808),(1471,72845455265533977341075592),(1472,1720444884228038750),(1473,3137895),(1474,869298644079460476),(1475,14905446628856175190060),(1476,569502895410257326027397734422),(1478,314470321470415540720478142508),(1482,77380144799408473029337248),(1483,1139510222534189209),(1484,1035947774888738918),(1486,725166955476254736),(1487,36573843357961518368350233),(1488,1035953269896061033),(1489,855787295844065437),(1490,103366240837765),(1491,16913170553),(1492,1153060609002873020),(1493,8855473099851636269140),(1494,972894630655205529),(1495,99136086640974748669124625),(1496,77380144857962415681773744),(1497,1080973873006977129),(1498,515043811359123902082040602744),(1499,125906229297285),(1500,2576145825245690521095919175467039),(1501,111225861422538290866479152),(1503,905303798645293176),(1504,572004985794191382),(1505,71939277553794800009076881),(1507,1085493417432490153),(1509,869295344537821334),(1510,227054990180374),(1513,139101174407316),(1514,968391031027835033),(1515,8412616104406569263134),(1516,1080989268317249641),(1518,8412670170691841892436),(1520,138553766936697),(1521,16913301625),(1522,15302295673),(1523,58337644489923968843964578),(1525,972865490711117959),(1526,12987016787980630630425),(1527,1031442526463664276),(1528,7047444454062500708488),(1529,12281905254),(1530,99136086640987943144554504),(1531,29319587378422851043532808),(1532,9445872508401712857269),(1534,14647012062339038109700),(1535,1720444883154198590),(1536,123314603042287727034376258),(1537,64079746868077093224218708),(1539,968373436358566035),(1540,14942159953224739758086),(1541,572010485298741280),(1542,572010485097414688),(1543,11437260579666835742739),(1544,14429388854),(1546,1585336894333083680),(1548,131957302001836),(1551,14093884489946423025695),(1553,65289669037080275546341511),(1554,9445872493556829487224),(1555,1004420928095117432),(1556,1540278906014343187),(1557,11437256077716543168550),(1560,62871559003799854209179781),(1561,15301804117),(1562,1585329197751574560),(1565,968361341193584760),(1566,210015244132399),(1567,125354527105048),(1569,11437233557518913232918),(1570,869298644079050780),(1572,139101174407332),(1574,9408979020801700700329),(1578,154489504727096),(1579,96718751605150747711701024),(1580,207993875794555024665588318212),(1581,108312969494662),(1582,99135754568056224505602065),(1585,76170185763930494244798588),(1586,3088713),(1587,1720444883154100286),(1588,76170591758970140203647124),(1589,1153060609002537133),(1590,13208337187765825708079),(1591,72845418376549429549342860),(1593,119860593524904),(1594,1148557009375109293),(1597,257520848090832965900827885576),(1598,702630269400129597),(1599,139100368904339),(1600,65289927277984856847450232),(1601,15237582597774652137494),(1604,77380144655278989489987729),(1606,999917878961037335),(1607,1085487370991116408),(1608,8412688192242478907524),(1611,122408425186410819356295234),(1612,119688342092277903713206338),(1614,9335065917328211648672),(1615,84629271876933285769805832),(1617,959366236432547868),(1619,72845455265533976401526924),(1620,1080983771162443888),(1621,19647332235249631732432918),(1622,7859209291242790887558),(1623,70125925758396699048984712),(1624,8560262142083443769477),(1625,38386973832963681350451225),(1626,972894630655205523),(1627,314470925933212750347128668192),(1628,572017632325910560),(1629,72845455265533977341075596),(1630,111225344864159681416372293),(1631,84627500849877976820662279),(1633,84627500849877976820662289),(1635,96716463916146683206115345),(1638,1031441426146336916),(1642,7969714099905612619911),(1644,77379554463060768935108761),(1646,7969898762884168753285),(1647,16912810105),(1648,14228455545),(1649,1376381),(1650,1860056472676524094),(1651,1376341),(1652,1540300897387995167),(1654,1736872),(1655,125356540370998),(1656,13023910283277224443984),(1657,77380144830940816776732848),(1658,2064552),(1660,3800466180030908145696),(1661,12618036868861838041110),(1663,36574175444404036694376480),(1664,7969808679346279424133),(1665,1860043277261791305),(1667,111225344855152483302383633),(1668,279805582297411222430007156758),(1670,7969714103204348756103),(1671,972864940955279495),(1672,14093884491596093440062),(1674,34156213156237183216386080),(1675,139653278580857),(1676,1035937876733272169),(1677,1080990365681393769),(1678,62870636653085369849487496),(1679,1720444884026351671),(1682,1540287703248609302),(1683,1035925232349929606),(1687,123709353689209),(1689,15101239464),(1691,436899197472735254),(1692,194069641347094),(1693,1540278906014588953),(1694,1585320400517308441),(1696,84628386334138555909193748),(1697,96716463925153332906426393),(1698,96716463893624286150385689),(1699,1531270607113789465),(1700,117110136406169),(1701,9445881516150320775343),(1702,1139543212245295273),(1703,12987079847173117173777),(1705,972885831676248197),(1707,1139527816666587289),(1708,9445881516150522241214),(1710,12101681162681919782980),(1711,68916741616796746657218708),(1712,7969862721992052097172),(1714,12987016787982039588881),(1715,1031443076219478164),(1716,9445881514501254660255),(1717,9445881516149314142367),(1718,1697904892972556313),(1719,1035941177416278159),(1720,62871263855893024783581320),(1721,1139543212447015076),(1723,38386973864488878741905433),(1724,1148540514217484408),(1725,6235715653377287422097),(1727,1585320401456848921),(1728,14093884491596093202487),(1729,8191327264457945718919),(1730,8191327264457945768071),(1733,14093884491596093464663),(1738,631425893485965107655808901268),(1740,65289853509024612403519621),(1741,11437373169657520111635),(1742,586853704731496090487578239174),(1743,7969961813278951940243),(1746,77075699505508196780597405),(1747,1044961021121699973),(1750,11437553318590484504598),(1751,111225344864159680946511889),(1752,2695489),(1753,1720444884026400823),(1754,38387453493361538668937248),(1755,1148522919883980959),(1756,959372835650085017),(1757,15237402448841687744537),(1758,9445818463007429746864),(1759,207994783005536658841307095046),(1760,13577312605488242360365),(1762,15301845112),(1764,8191210140627843072027),(1765,67103020661321796974485639),(1766,711647912471830561),(1768,59243416400319521383055493),(1769,1080990362527146057),(1771,84628017358723585962909721),(1774,12986944728737324982289),(1775,554661822953339893131590664337),(1777,16913301624),(1780,1585336894332600351),(1781,117110136447109),(1782,968391031363379333),(1785,959367336615452819),(1786,125359358943328),(1788,15302656096),(1789,138553498476640),(1790,15033409632),(1791,16912416869),(1792,117110606307481),(1793,138552827387990),(1794,5756032705080064180249),(1795,711654512695975969),(1797,999917878961823879),(1798,999917878961578119),(1799,1720444884026613847),(1800,68010268423848631332905102),(1801,77378373745318368619258009),(1803,1693419987928686648),(1804,977398225181523992),(1805,69825498456095),(1806,30830043577577798159613956),(1808,1144037465621381278),(1809,86441664369572614550757395),(1811,16912416821),(1812,15301804085),(1813,8892402627796626940069),(1814,38387564200851427920691238),(1818,954848886466486293),(1819,116558434082840),(1820,725166961448943632),(1824,119687567288493311217205314),(1825,13503521126143398363185),(1826,125906229338245),(1827,1540282755446136851),(1829,819738703185846329),(1831,1585320400316342304),(1832,1040457421158785193),(1833,53199193144132843315757192),(1837,1085469776657326242),(1843,6678405983748827086872),(1844,968391028141875336),(1845,37222765392544992020978127761417830536),(1847,1720444884026400827),(1848,18610672720312785016853349397329739785),(1851,7822243731756700311687),(1852,869299743725289634),(1855,855784545857036423),(1856,12281954424),(1857,15089828501747556081668),(1858,15089914069593136472110),(1860,2535563670948496279326200072478766),(1861,1540287703248461831),(1862,96717644530288698027540505),(1863,69218419633349396719222920),(1865,1860056472676524126),(1866,9335065917327406284959),(1867,1697926886091186270),(1869,6494042136800291659911),(1870,64381941429492603098791988),(1871,8301940157310452310151),(1874,1720444884227702831),(1876,824254950418931862),(1879,8302007711304795758740),(1880,824246153117728888),(1881,702645112807268373),(1883,711634718332035101),(1885,716156463525953656),(1886,1013429776952729720),(1889,1013432525396369528),(1890,70126147101307335890870441),(1891,761192459464155256),(1893,62870636594528677679530000),(1894,752181411314696312),(1895,1139543212245196964),(1897,33551454927356013437829124),(1899,84627500849874128328622087),(1900,574473699433001609407595872390),(1902,1035927981732978822),(1903,9297983259302731743356),(1904,13577744987886713684072),(1905,111225344864159682556985361),(1906,96718234970215894479208465),(1908,15503130678),(1910,115457101755155197461012511),(1911,77378373745326066140283042),(1912,8560194570494699405457),(1916,963883583378350223),(1918,4706083592785844875715963922743428),(1920,633901773564405263816883191967),(1923,1080989262948409417),(1925,139103321391191),(1927,8560158547195238596744),(1929,76473081517817778801025186),(1933,67704531911908040614010953),(1941,8264843959344669401113),(1943,1860056471401144375),(1946,59848063818106017361830023),(1947,140201960308790),(1950,84627500890423567606513681),(1952,1035953272043544681),(1955,8855198339041673674776),(1956,131956697145456),(1957,139102449369175),(1958,139102516789416),(1959,13023653535211940134932),(1960,36573843218329037118275592),(1962,42041338539532261265604426541458178193),(1964,68009715161141307633746065),(1965,1139534415011627092),(1966,1040457422299799716),(1967,1139536614101983396),(1968,12618716926699893350422),(1969,572010484828733462),(1970,1139530566788038776),(1971,139102516789368),(1972,860289795288826018),(1974,53198971783196262018416773),(1978,8194885799887981708993058270806048),(1980,139103321096220),(1981,1860056471602651158),(1985,10200981528),(1986,1139527817538994228),(1987,127007821119572),(1988,139102516084764),(1989,1139537711398584407),(1990,139100301295703),(1992,105556941905945),(1993,299612925157333125248449970201),(1994,12214255669),(1996,139098757988436),(1997,139098757988439),(1998,139096274690076),(1999,62870046294216368882516103),(2000,12618144956902162227225),(2002,80273342496821),(2003,77380587377129060528570528),(2008,515044718533180521813973803150),(2009,15237402453789557317663),(2010,900799098364567561),(2012,9445881516149314166943),(2014,139101174407331),(2015,864790092622274585),(2017,6641530511650326749316),(2018,9335137974922786513058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719956 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b426681d914a1 0x158c2bf858d11fe 0x1e9c3f188b292bf 0x146420f84b50b82) (w 0x240c484897112be 0x16bc2f788ce9167 0x19d448686111116 0x273c436488b97ca)) (q (w 0x1524063895f91fe 0x222c3d187c90d2a 0x23c44598519083e 0x155c42289230d26) (w 0x19d4486850d11f2 0x24e4345890f0d1e 0x257a063c51f115e 0x23c4063857f0b1a))) (q (q (w 0x31e48589230d26 0x2482286c1171d39 0x59c34a488b82aa 0x24e4457c0c71036) (w 0x7a409a88ce9167 0x155c7c288f9108a 0x19dc5f2890d081e 0x242c063881b0cea)) (q (w 0x23fc45987d10f3a 0x242c4d385051216 0x242c2a98900826b 0x206c0b3890a9167) (w 0x150c5ba4167818e 0x55428c843d121f 0x14344d2886d101e 0x1f443ce88b3026a)))) (q (q (q (w 0x31c40d81670d2a 0x472490c90b1272 0x2ff43bf411d801a 0x127447c8e4f00d2) (w 0x241447a8b751146 0x248a4afc1e91126 0x1a4c478895f08f6 0x1c3c0b981230a32)) (q (w 0x4d407385c30fa6 0x248442281e9182a 0x59c34a87d10f3a 0x206c459890b1272) (w 0x158c2cf447b818e 0x248442281e908f6 0x59c34a87d10f3a 0x242c49c80c71036))) (q (q (w 0x15ec2bf8b7488f7 0x248e09588a49243 0x24024afc0c71036 0x3efc1a388f108ce) (w 0x13ec0e9895f0b86 0x39c48589391036 0x2dc0184467818e 0x79403087f5115a)) (q (w 0x206c2e1816f03a2 0x1f4c38780e7018e 0xc2456c9390d2a 0x18403587f50412) (w 0xd72255c4b50956 0x12ac0b981d116d2 0x146451684b511f2 0x1f4c38788ad0246))))) (q (q (q (q (w 0x1a4c47883470d2a 0x31c40d846710da 0x67c073890b1272 0x23fc490813516ea) (w 0x23fc29d88b308f6 0x152c422413588f6 0x4d623d88ff026a 0x22921aec3a71f25)) (q (w 0x11ee034846797fa 0x393c0b985a31932 0x241447a81e90b86 0x1f4c387851d11f2) (w 0x24e434a87d10f3a 0x23fc48580c71036 0xf2255c1350a36 0x274286884d046e))) (q (q (w 0x120c0ab8b5d0a12 0x22c06741579126 0x1842a18b75016e 0x23e403587f503f6) (w 0x1e744ad886d0a3a 0x206c49c86950fa2 0x146c47f890b018e 0x8de2558845026a)) (q (w 0x7ec05b81ab038d 0x1ac3fa809b1116 0x206c09a851d11f2 0x21b411b890f018e) (w 0x1a543e8879d12b6 0x242c063881b1272 0x211409a851b11fe 0x3db442641ab8956)))) (q (q (q (w 0x6344838509013a 0x2dd405b81c7039a 0x23cc3fa83050a86 0x7440fa81f30246) (w 0x224c0d5817302de 0x256c43687d30e1e 0x24e434a87d10f3a 0x23fc48580c71036)) (q (w 0x12ac42281350a36 0x274637416f919e 0x63c16a8301120e 0x14540e381cd097a) (w 0x2dc0fd86930a2e 0x4d435388930357 0x133448484bf121e 0x23fc0b784cf0fea))) (q (q (w 0x4d428e88f90a36 0x5cc23d877e838f 0x21140f48c150b86 0x206c48288f5038e) (w 0x1e743e9870f018e 0x242c49c86950fa2 0x23fc0b784c1098a 0x4d428e88f90a36)) (q (w 0x77449185c282df 0x31c40d816f10da 0x242c28d88ff1272 0x4d20b7c167026a) (w 0xe9c41841c78a2e 0x8de34a87d30e9a 0x23f216ac1f31985 0x11ee0e681c9016e)))))) (q (q (q (q (q (w 0x6cc0e0808b01a5 0x241c4f1809d071a 0x21b4422847b0772 0x7d40ee81e911e6) (w 0x55a045c89303a2 0xe7460788f109fe 0x184467874d08f6 0x13ec47a8701108a)) (q (w 0x22c2cc817100ca 0x147447c82d50fea 0x1f4c38780e7038e 0x24e428d88ff0d2a) (w 0x31c40d81351216 0x21b20abc16f02ce 0x1f443ce8157134a 0x24e428d88ff0d2a))) (q (q (w 0x31c40d81351216 0xeac711415782ce 0x84c43688f30ae6 0x2114380815703f6) (w 0x166438e84fb11ea 0x1fd4045817100ca 0x1c3c07381c705aa 0x5bc0b386950fa6)) (q (w 0x242c49c851b11fe 0x206c09a851d11f2 0x32642cf4157818e 0x3a472786d90383) (w 0x16640b8806502ae 0x23d416a87f50116 0x23e4063881b120a 0x1f4c38780e70a3a)))) (q (q (q (w 0x59c34a87d10f3a 0x24e428d88ff02de 0x22e0e381351216 0x241447a84671931) (w 0x206c04581631c9e 0x1a543e8879d018e 0x146c47f816f02ce 0x147447c890b1272)) (q (w 0x167c47f4157826a 0x3b40ab81350a36 0x31c40d808b02c6 0x59c34a87d10f3a) (w 0x55e485893902de 0x317422d80490cd1 0x2ffc3bf4213899e 0x7ec23d84c1073a))) (q (q (w 0x3ec436845b0dfe 0x23d400081290092 0x211406c8165120a 0x21b40d5890e81b3) (w 0x242434988f10256 0x19a422e8bf5097e 0x211410987f501b2 0x5940b18e4f02ae)) (q (w 0x1ddc3ce81c70116 0x1f243e8870f144e 0x5bc0b386950fa6 0x206c27d889311ea) (w 0x147447c86a7018e 0x242c28d88ff1272 0x1554422408b826a 0x102207dc08b01b3))))) (q (q (q (q (w 0x5c402484590cee 0x70439b86d900ca 0x3ec0f480e901da 0x1f4438787770f3a) (w 0x23d40b386950fa6 0x31c40d84fb120a 0x23fc49c851d11f2 0x121409a890b0a36)) (q (w 0x59c7a840498116 0x242c49c80c71036 0x241447a8c99127a 0x147447c80c71036) (w 0x121409a851b11fe 0x1f2c45740fb8116 0x4a648589390f32 0x23fc0f480fb0b3e))) (q (q (w 0x31c40d81350a36 0x49445240fb8092 0x7a407d81670b86 0x23fc49c80c71036) (w 0x12409a890b0a36 0x206a024c08b01b2 0x146c47f8129134a 0x262045c0c7026a)) (q (w 0x243430b8be50bde 0x16342c488cf0cea 0x21b440784cd1212 0x12428e88f90116) (w 0x4d4485851b11fe 0x1242b181290b36 0x295409a851b11fe 0x35410680a68093)))) (q (q (q (w 0xe9c6a1408b81a2 0xd424a8418818f 0x3bb45c18a96806b 0x3ee54183dc81b3) (w 0x384015804f0f01 0x52c0a087808253 0xd6c14f8f68826b 0x58e33a899a82af)) (q (w 0xafa0b2c9611331 0x19fc4cc41678b72 0x23020d5c67502df 0x71e11682870e36) (w 0x8362d98b5107f9 0x914109c5d90f6d 0xa1c460420d841a 0x6442be8e10845b))) (q (q (w 0xafe0148cde850f 0x23721adc67513d5 0x254459142bf857e 0x76c41e438d9cf2) (w 0x40c08a82128813 0x116601a85b48833 0x116e41380971051 0x34605b84df01a1)) (q (w 0x119e3ff81df10f5 0x11ee4cc87c51355 0x120e4cc80971355 0x1256080811108f1) (w 0x12ae29d854718e5 0x212186c1070619 0x4443ed40858a56 0x139423644bd8202))))))) (q (q (q (q (q (q (w 0x120424844ff8816 0x79c06382db12c2 0x25c01484a11ef2 0x236a248c1611f16) (w 0xa404b88a9151e 0x21da250c1611f16 0x1284105850d9456 0x25c0148689133a)) (q (w 0x24d42488f868943 0x124601480970942 0x13da250c21f0ce5 0x13de105838b0d8e) (w 0x1c6a28ac0ef107d 0xee308885d0076 0x1d220d2c1450349 0x3c00480130d16))) (q (q (w 0x151c45043bb8776 0x63c0e545178a76 0x166e3c4822c8afb 0x3ee22dac6790f89) (w 0x15247ad45d98d7e 0x19a61de8aba8c2f 0x3c4a186c1130619 0x14b466c41c7838e)) (q (w 0x1bfe1048f588ce7 0x1b5a39bc6c911cd 0x17c416846d79f7a 0x1d2635b8c6a85a3) (w 0xe322f1c3b90bc5 0x1b145d4438d877a 0x8be1178fa6877b 0x28c2368c5fb0da1)))) (q (q (q (w 0x17f43d747898baa 0x1936116864c8f5f 0x156a3dbc1fb1639 0x1b14337455b8bda) (w 0x1be168806e8cdf 0xdda168c3431295 0xcfc14243778baa 0x10862108856850b)) (q (w 0x22ea32fc3af0cbd 0x4bc42d47c583e6 0x1fd60f786f48f97 0x2752199c3430665) (w 0x2722407c9870bae 0x275240dc9d50b9e 0x20e241fc9eb0ba6 0xdcc66348458cea))) (q (q (w 0x2e642eb877c909b 0x215e00582128efb 0x143e728823d0a1d 0x263a42dc5731329) (w 0x24d242ec9a1012e 0xd5c197486d8cf2 0xe9c07d8db286af 0x14c44d40fb83ce)) (q (w 0x1ccc29182050302 0x13cc65347338292 0x25c01489909117 0x1b46368865a9127) (w 0x1df244dc93d0e59 0x19ac25785530a82 0x172c30884290d8a 0x1ed468c83071e82))))) (q (q (q (q (w 0x12be2c988ec8853 0x23da2c9c775175d 0x31a3bac3a70686 0x9ca3bec1f105ce) (w 0x229611e87ef1516 0x19ec5f1823d1219 0x224c0148f86915b 0x27cc34489d4915f)) (q (w 0x4cc33a8d25115e 0x22ce33c89ee915f 0x22ee4f7893117c5 0x23b224cc49901a5) (w 0x64c0d948bb9176 0xc5a0c9c0c913c6 0x39042cf48c1970a 0x44c45d46d98db2))) (q (q (w 0x65c0c68c689177 0x15b468140e581ca 0x69610081a4832f 0x22ec467c8b31335) (w 0x53429289669177 0x1e4c02787f691cf 0x8f477847f78cd2 0x302409285c291e3)) (q (w 0xbac18787f491e7 0x302439c8f5100ce 0x197c0ff86dd0dbe 0x289c3ce80c717fe) (w 0x4bc09287650e9a 0x1f243e8836506e2 0x1a541ae82370fa6 0xbae1d3834f03ea)))) (q (q (q (w 0x19e44568ae91335 0x26b434789d4861f 0x1a543e48a0b1f42 0xfdc1754371869e) (w 0x300416242eb8642 0x95439387b91c86 0x1d546158e6f18ce 0xa5c3e48a2717fe)) (q (w 0xfdc11b812f0cf6 0x1d94063865f0642 0x1a543e983a70e9a 0xbac0fa834f06ba) (w 0x200a39cc6750b72 0x2e64173843d1e6a 0x1cbc3dc84851c86 0x6439087270faa))) (q (q (w 0x319c1268e1d04aa 0x1d542a28c2b1cde 0x238c603867506e2 0x268c43f890310b2) (w 0x289c5ff8a0b1f42 0x4ac09182970f92 0xfdc11b812f0cf6 0x1d94063865f0642)) (q (w 0x1f4c1d3874d181e 0x7d41a7835d0d2a 0x32aa11bc73905d6 0x1d9462b425586ce) (w 0x7bc1ba8a7486bb 0xb7c1d18e8c86cf 0x10f604e8b5686e3 0x2452242c4c10b45)))))) (q (q (q (q (q (w 0x2d1c47d890b0092 0xad415c85c68093 0x1c8609685108b8f 0x992393c5251299) (w 0x4bc76b472f80a2 0x198c14c87b28e73 0x36ec3e447558cb6 0x1ee625a8d6e8f67)) (q (w 0x123c27a84ad1b95 0x2c403880d5019a 0x35424780a6819b 0x123e14082f317e2) (w 0xe2c48f828d0601 0x78c252428d860e 0x129633786a48603 0x12227ac8670091))) (q (q (w 0x1fbc024466f92a2 0x200e1c580488fab 0x56a433cee108d5 0x3b7c1768257020e) (w 0x230449886691bd6 0xd3c1a389471256 0x22ec41c88ad17c6 0x41c3fb415b8cea)) (q (w 0x2a2c4988deb1182 0x318a334c8c90fde 0x23244a886f3154a 0x2f8c2f888a48fdf) (w 0x24aa3fbc0291192 0x22b40ad8669173e 0x22ec41c850717c6 0x1fdc4c38423101e)))) (q (q (q (w 0x22920adc02913aa 0xa4464815b0bca 0x97c12d87ee8cd3 0x1b9c21189d50fef) (w 0xd1c0998669049a 0x1b9e01488bb1072 0x2f8a43fc02917c5 0x19a601487f70cd2)) (q (w 0x1b9c4c385f1061d 0x1fba187c02910fe 0xc3c495825704ba 0x56e014866902b6) (w 0x90a187c10718c5 0x19e44c742438bc2 0x19a65f185e18052 0x1b9e6db858f0395))) (q (q (w 0xd0c0fa8b0f17d9 0xbfc483857c8fdf 0xd3c70b42ff93c6 0x1fde0bb89b28afb) (w 0x84a456c0791a19 0x23d645688c1827e 0xa361c5828d07e9 0x45e08b81050425)) (q (w 0x233a47bcbfd1931 0x31b439448f98cfe 0xebc15e8635049e 0x93c61e872891f7) (w 0xaf61d782bd0c6a 0x1ca60148097132d 0x33746cf88e70425 0x23f6394835a91cf))))) (q (q (q (q (w 0x26a247fc679132d 0x10dc23148fd91fa 0x23fc2a4835a9203 0x23f44f4490393d2) (w 0x32a42a9835a91fb 0x84c53d858d0b12 0x3921adc0491bda 0x41c55281510716)) (q (w 0x23f447f804906b6 0x27a448189830c76 0x39428e88fe81cb 0x39647e89e91306) (w 0x3d221adc52511cd 0x27a433c899717de 0x27ac3fc89ec91cf 0x19dc33a83b1138a))) (q (q (w 0x239a3fcc22d1422 0xd1c3fc816d01ce 0x7841ad88350256 0x23320f0c9e9136e) (w 0x4ac1a383b10ae6 0xc142f888f08ff3 0x22140f0880911d2 0x12448188fd01ca)) (q (w 0x27a47a489830c76 0x2347478f4883c3 0x1244f48983045a 0x46447f48098c76) (w 0x84c13c82590de6 0xe244ff8b0d0c0e 0x181e11681610442 0x3d1c6dc8e8f12c1)))) (q (q (q (w 0x260c1168607106a 0x784072890313d2 0x396404863b0092 0x260c07285f11e91) (w 0xfa437540e593d2 0x18ec02489e901ca 0x27a2072c8e903c2 0x23c74741e19e92)) (q (w 0x181e5f388a487d3 0x8b44748a9f0be2 0x39449380491e92 0x27a433d89e91306) (w 0x18ee33d804881cb 0x20a2375c72913d5 0x2672379c8270b6a 0x18fc5d348098cf2))) (q (q (w 0x233633c8850910b 0x239e028804f0675 0x19d4476815b0c75 0x380a442c8850c7e) (w 0x221634988850c7e 0x261a478c6791321 0x1246ab88fd8cea 0x240e33c89750cf6)) (q (w 0x15cc0ee839d1815 0xf044c483bf10ea 0x236436b80488783 0xe446444905869a) (w 0x7cc42788750ff6 0xe4636281e903ba 0x19e44ba86910851 0x1a4c4bb44298d2a)))))))) (q (q (q (q (q (q (q (w 0x1f443ce859f0ada 0xf041c889050852 0x23f423b8979104a 0xe4644280e51206) (w 0x23b21e0c607153d 0x56e4d688cf02b6 0x23242f983c117c5 0xe44072867511da)) (q (w 0x22ec41c43918092 0x10a633c898c8783 0x1b5c1c583bd0491 0x39402483910d8a) (w 0x11e21c8c67b0493 0x224c4d144778056 0x1b5e377899e8c0f 0x267a3fdc5e11341))) (q (q (w 0x2c542884893812e 0x23f61df8b789193 0x300a481c67f16a5 0xc72482c851022a) (w 0x1ec40244909820e 0x1a6c14c83e28f63 0x1c1c38687d90ec6 0xe7c12a490b86e6)) (q (w 0x2306460817c84ab 0x4e609c84250a21 0x7320dec4cd0379 0x5341094425840e) (w 0x224e449898c8a23 0x4400a879f0cb9 0x1e7e2a685490016 0x1d5a18cc3190091)))) (q (q (q (w 0x76460547578292 0x270a486c5730762 0x23020c3c9df030e 0x23061008d0f1a02) (w 0x72a487cb09169d 0x1ef20e5c0b507a6 0x6340e58da50726 0x15b450f41038206)) (q (w 0x33c15080a68397 0x4442b40a781aa 0x153c58d853f0543 0xa8600a82a08a9f) (w 0x36d2057c6f7015d 0x25c49b462f8c5e 0x1a0c4c646f7926a 0x32fc19947bd9362))) (q (q (w 0xc841fb875f0e0e 0xf5a42bc1e70686 0x199a48ac1ff025e 0x77450a46678eca) (w 0x15142ac82a0923f 0x15042a982a09243 0x24e6584895a9247 0x284a4a5c5730762)) (q (w 0x16740b84951867e 0x138e27182a08b3b 0x3ea395c72b0ed1 0x41c18d40fb8686) (w 0x89e30482268ed3 0x1224afc1e71c09 0x61c02449678712 0x151c26e8c72830f))))) (q (q (q (q (w 0xf6443580ab0a76 0xe241dc8ba28157 0xee670080488713 0x169226ec62910b5) (w 0x7a465c49719e9e 0x1a2c46e49798ada 0x337c4758029131f 0x35824cac8eb11de)) (q (w 0x265467649a38292 0x269e33a84ae932b 0x339c4d349b791ba 0x12ba4dfc8eb134f) (w 0x2cc402449c38cf2 0x273e4d388dc938b 0x28ac05549d191d6 0x23742da88db0a4e))) (q (q (w 0x221446886c9132a 0x12ac46d40ab91d6 0x15245f1488599ce 0x23ac67388db12a6) (w 0x2e82055c0ab110a 0x23ac67089530d1e 0x2342442c8eb139e 0x1abc4ca49d78d26)) (q (w 0x23424ecc7c9144e 0x27641d883918722 0x15cc329844911d6 0x1a544ca80ab11be) (w 0x221644288eb13ee 0x21ac4e784330ead 0x339c46d852b110a 0x5443b6488591d6)))) (q (q (q (w 0x37b453d876d8a32 0xef459649cf8a3a 0x1634219838b139e 0x23b443589bf11ba) (w 0xe2e475863b19c6 0x20641c587f90721 0x237c3298449110a 0x2ae4ca88eb0156)) (q (w 0x23ac1c5cf4d19bd 0x23ac33c88db0156 0xfcc7e283ee8157 0x360c2fb8cae8723) (w 0x10cc28e868f00f2 0x1fe4532886a877b 0x23441de85f79032 0x14744ca80ab0d26))) (q (q (w 0x23ac67184af11ba 0xef669988df09f6 0x1db20a8c1510a31 0x167c6cc886b0ac6) (w 0x134c3ce87f3134a 0x1a5416287d1097e 0x2ac47489f703d2 0x34cc46f851d132a)) (q (w 0x12bc46e8f4d0866 0x155c42184fb11d6 0x6ba3b6cce311da 0x1db440c895517de) (w 0x13ec47584af11ba 0x10cc1fd476d99c6 0x234420785f707f7 0x3d343b68693077a)))))) (q (q (q (q (q (w 0x237428e88ed132a 0x13ec4758ce3095e 0x346a1decd3311be 0x12bc46e83bd0d1e) (w 0x2ac47584fb19c6 0x194c5d988a68157 0x23ac05588d9099a 0x1a3c68c43bd93ee)) (q (w 0x17de55c863a895f 0x2c1c1f085c703fd 0xc062b983008b8f 0x20622fbc5f711d9) (w 0x2a4c46f884305d6 0x19ec5f785490aae 0x19d4476867711c2 0x1a4c34788d11a36))) (q (q (w 0x194c27d88e511de 0x2ae34580ab11a6 0x1f243b6ca271b65 0x254c05588e88fe7) (w 0x13ec4db81af0716 0x46608c80488157 0x2b8a085c10b0091 0x30f4331438b9a06)) (q (w 0x1aa41f046318c62 0x1f3c3df87d30eca 0x278401489928cc7 0x25840e389c28d53) (w 0x221601486970242 0x33a47c684f710ed 0x141c36b8f871152 0x14344ce48a78052)))) (q (q (q (w 0x19ec0248c4d1e02 0x143604b88a90d8a 0x234621185d70449 0x82c4e18c9d0241) (w 0x1b5c51588770d2e 0x25c34a87c906d6 0x1eca090c507068e 0x48437b8db30b7e)) (q (w 0x1a5411287c9144e 0x25c4c883470a0e 0x2ea41c2863a8243 0x1b5c36184811cb6) (w 0x1bda112c5071446 0x265c3fd82250a1a 0x4842e988db0b9e 0x25c45485071322))) (q (q (w 0x282c1b588a68243 0x71c46d4225812e 0x4847c5809712c2 0x79c7bc448182c2) (w 0x265c12686570656 0x107c31384910b92 0x3e8469d8db30dae 0x1d2c3a686e30fce)) (q (w 0x120437b83a7065e 0xd1c09985070b96 0x1f22240c121012e 0x12461a3869506c6) (w 0x1f2424882250d61 0xd1c09084810d2a 0x3bc14a41218a0e 0x13a4594422583ce))))) (q (q (q (q (w 0x12060cf8f78852b 0x122248c5f111d5 0xc5c0244235846a 0xc6e18d8048862f) (w 0x122120c2410091 0x44c0244387870e 0xc7618e80488227 0x12208ac1150091)) (q (w 0x41c02440ff81fe 0x43e0878048820f 0x12208dc11b0091 0xe0c024423b8476) (w 0xe161c280488707 0x12211ec23d0091 0xc4c1234245848a 0x92e189824a848f))) (q (q (w 0x1221cbc3970091 0x2adc0244395872a 0x173e56680488a1b 0x1221c9c3930091) (w 0x2eb4024463b974a 0x1ac65ea80488caf 0x1223d9cb7b0091 0x26d402448a79666)) (q (w 0x25565db804891c3 0x1224d2cc070091 0x2fe4024497392e6 0x24c64988048936b) (w 0x12244fc89f0091 0x312402449b797a6 0x270e63a8048937f 0x1224e7cc450091)))) (q (q (q (w 0x328c02449d99472 0x279653c804893bf 0x1224f3ccdd0091 0x2af402449fb9512) (w 0x231e463804893ff 0x122504cdeb0091 0x37b40244a0d9abe 0x24be49780489427)) (q (w 0x12250dcb010091 0x36e40244a1f9a92 0x28a66cf8048944b 0x122518cd010091) (w 0x39140244a33995a 0x17fe2ff80489473 0x12226ac4d50091 0x3a3c0244a499b2a))) (q (q (w 0x295e733804894ab 0x122532ce510091 0x36940244a6b978e 0xa96152804894df) (w 0x122538cb0d0091 0x32740244a73953e 0x2006400804894eb 0x12253ccc4d0091)) (q (w 0x2e5c024431f863e 0x29fe6a6804894fb 0x122541cab90091 0x3b1402441c7838e) (w 0x2a1e63f8048950b 0x122544cda70091 0xc4c4414a019402 0x156e2ad80489107))))))) (q (q (q (q (q (q (w 0x3e32547cb4b0091 0xc9c0244a938626 0x10be2178048864f 0x122321c6430091) (w 0x1c0c024437d86fa 0x2a761898f8a8e07 0x12254fc3131f85 0x225c02448339066)) (q (w 0x2a8665a8048912f 0x122552caa50091 0x13dc024438d871a 0x836106804889ef) (w 0x122287c50f0091 0x1064024430d861a 0x476189811c8833 0x1220cec19d0091))) (q (q (w 0x22ec0244313914a 0xb6616c8048914b 0x1221adc35b0091 0xa3402443c18782) (w 0x56e0ad8048851b 0x12245dc9090091 0x2414024430f861e 0xfa61f48048920b)) (q (w 0x122121c2430091 0x40c02448c19182 0x1da63b480488207 0x64a024c3890091) (w 0xc2c11682f312c6 0x21dc5158a8c8327 0x1ac28a430b9316 0x150c2aa82a08713)))) (q (q (q (w 0x21dc04b88788a2b 0x1d46cc87da9213 0x2506248894092c7 0xc72271c4d709c5) (w 0xb3c06a4a2b8706 0x8561c98215058e 0x3b2a163c93f0cdd 0xcca546c4bf09a6)) (q (w 0x1c3c0b8806506e2 0x7bc5f687a10eca 0x1b21b8c1330686 0x175419a84891a0e) (w 0x2774510868913a6 0x282c4f484cd12d6 0x26e40f784211a6e 0x1ad43508318954f))) (q (q (w 0x163c54783d30c92 0x3d9c553833d0226 0x1e843b28795118a 0x1e6c3df879915e6) (w 0xdc441b84cd0b4a 0x27c44ee896b13d2 0xdc64dc81ef1ec6 0x289c7588b71110d)) (q (w 0x163e31487f287a7 0x389a324cc3f106d 0x2fbc6e246a18cf6 0x28b42a489ef01c2) (w 0x2f8c2a3853b002a 0x28b40708bef0a92 0x3862a3853b002a 0xac4b184950121))))) (q (q (q (q (w 0x201423285f11c1a 0x19f44e3840f1ace 0x11da35ac22d13de 0x359c23bc4651c1a) (w 0x140c23b4805881e 0x2a3e072894288ef 0x8b44028be30d69 0xa8427188a30afe)) (q (w 0x14ec2a48521045a 0x33d235ac0e10a8e 0x15240ac804f12b2 0x10cc51686b501c2) (w 0x11e2027c6930a42 0x5662198477145e 0x22440ac85490e85 0x384276857f009e))) (q (q (w 0x56446286b50a42 0x384290804f1122 0x13e2bf86b509da 0x5846c1875b02b1) (w 0x384290857f009e 0x12aa027c6b509da 0xffc1fe84630be6 0x13c008847d0016)) (q (w 0x151c07086b509da 0x13f2027c5210a76 0x3e1a070c87701e2 0x221449a40f1874e) (w 0x1cdc7a540f181e2 0x2664442899082b3 0x29cc4ae43fd9316 0x236c23bc9991006)))) (q (q (q (w 0x236c1f4895c88fb 0x1a521f4c8a91332 0x18fc22544ab8bae 0x141c37780290d56) (w 0x1cde349892a8d6b 0x1a4c2254743935a 0x152448c48058c7e 0x1a4c48e4805900a)) (q (w 0x1d0e3a18805133e 0x141c402c67b02b5 0x1ad63a186b5128e 0x1ad23a1c0971165) (w 0xebe1d483af0cf2 0x38b235ac21b1461 0x2182442c5730762 0x7646f44891919a))) (q (q (w 0x236e36283909167 0x167a4acc36d1955 0x8f42db4a2f992e 0xbd41f64aa78be2) (w 0xcc423642f58d7e 0xe3c4c043318bda 0x24c21c7c6c50722 0x60a1c8c8dd0226)) (q (w 0xe4440a49818216 0x29e470143919356 0x237449b867b1352 0x4346664a799356) (w 0x2ab6245855e9557 0x151c5858c230541 0x84c03c840f0a76 0x2ac6295860b1196)))))) (q (q (q (q (q (w 0x2ab255bc4db1845 0x146423289230a6e 0x14ac0a6843907f6 0x19ec32b4aad80f2) (w 0x25a255cc40f0a56 0x2ab42f8806f091a 0x182c46582131562 0x1be2078aab0a56)) (q (w 0x1be0378ab911d5 0x11b4231807907fd 0x182c46587da891b 0x150471349698a56) (w 0x122c32b89690022 0x182c2f6848d09b2 0x166c20788cb0a56 0x262037cab900de))) (q (q (w 0x1a82246c55f0c22 0x13b426c848d0a82 0x17b420784630916 0x154c2a0848c8917) (w 0x1b5a2afc9530bda 0xac6b346578a92 0x91e13582469197 0x19ec027855f1c4d)) (q (w 0x38ac123866c8abf 0x323c01b84b31db2 0x359c3088f671106 0x17b420786a10a82) (w 0x26ac03788370916 0x389a123c55f0cf6 0x19ec20782470d32 0x91c08e8d66848f)))) (q (q (q (w 0x1364480411d80de 0x4147d242478022 0x15542a182471ace 0x122e20785ed023a) (w 0x150c24588cb0661 0x359a08ec40f023a 0x1232198c11d0232 0x11cc23c846309da)) (q (w 0x2a842f6859b07fe 0xcc6198840f023a 0x68612384e50341 0x474544840f0662) (w 0x383423442478bda 0x2ba411e89d10872 0x2a24123847f0a6e 0x103c2cd811d1542))) (q (q (w 0x147415f411d8bda 0x19ec535411d823a 0x37ea08ec11d081e 0x56c4a342478dae) (w 0xcc62f68a68857f 0x24c450481070fb5 0x1e0c11e88ea87ff 0xcc47134473823a)) (q (w 0x218208ec473023a 0x79c4dc83318a96 0x1bc41b894503ea 0x11fe2a589b888e7) (w 0x74404080311acd 0x47429d84e30a4e 0x202c4dc8517016e 0x21840e9888703ca))))) (q (q (q (q (w 0x206037883708fe 0x1d41098b691acd 0x3b0c05b8081014e 0x221c40585470a2e) (w 0x11fc43081d303ca 0x26e4293853b09c6 0x7440378837023a 0x29e0828d668103)) (q (w 0x119223fc075156d 0x2ed417f84b112c6 0x29c28a84db016e 0x74408e840f0b36) (w 0x221c0f9880b08e6 0x2040f4886103ba 0x23aa053c06f106e 0x6cc06480a38146))) (q (q (w 0xbfc1bf818f0962 0x136c05b8bb513c6 0x4742cd85150a02 0x7cc405847303a2) (w 0x7a443081dd110e 0x29c03788370102 0xbfc25880a2814f 0x11cc0e8859b01aa)) (q (w 0x218428a80b709b6 0x7cc405811d03d2 0x20dc04081dd110e 0x1b2c1f840c980de) (w 0x1d140d889070dce 0x2dc064819301a6 0x63428a855709b6 0x221c43080a7020a)))) (q (q (q (w 0x7cc0ee81e91016 0x74423980810b2e 0x1bc41b811d0b36 0x15542ab89408103) (w 0x2db2053c11d081e 0x27a403788370576 0x32638787a1023a 0x3bc030808102e6)) (q (w 0x1bc41b80a710c2 0x23ac03d83fe820b 0x2d424c4105820a 0x81c33782c705e6) (w 0x6c67b38e268327 0x2efa163c38d0675 0x26e42938d670056 0x1524713402b820a))) (q (q (w 0x103c0158aa105e7 0xae08289b90a4e 0x41608e840f1281 0x1a741358eef1251) (w 0x3e444fb833f0d46 0xb41548bbf1542 0x166c2488ae90b5e 0xac0378837081e)) (q (w 0x125c5364105820a 0x27da135c40f13ee 0x9ac08242a9810e 0x3240b541058056) (w 0x26e403080810246 0x218407781050a4e 0x3260378837014e 0x9ae5e582670869))))))))) (q (q (q (q (q (q (q (q (w 0x15bc0b589fd1ac9 0x3241358887025a 0x27dc19f8b6d1252 0x1bc41b8f9101de) (w 0x29c43080610102 0x26e428e89ab0056 0x4744f481050a4e 0x41c49888ea8193)) (q (w 0xac1548bbf0192 0x32607486d88057 0x2fbc50981070425 0x1e843fa4105823a) (w 0x1244234426b8ec6 0xc9c24b8afe8553 0x103c47585f1154e 0x11b217fc02b023a))) (q (q (w 0x149c29d84e30922 0xac08e840f1372 0xfc671382fe86ff 0x1e842d184bf0c55) (w 0x204382870f1416 0x29da1ffc37f0056 0xdb44a28305077e 0x1c5c0d3443586c2)) (q (w 0x202c21a83150e82 0x24a400f801b00ce 0x375c1428173110e 0x218447580f307fe) (w 0x20417f8837014e 0x95c787401b80de 0xa4200fc3810f9a 0x3c3c13d82570472)))) (q (q (q (w 0x29140d143819516 0xa2c0c280f30b3e 0xcfc494801f0702 0x29c43088eb0be2) (w 0xac1f8808106fe 0xbfc00d8f910b36 0x167a1ffc06f106e 0x84a21ac37f0102)) (q (w 0xedc73f846d8bc6 0x19c37c8368876f 0x6e4526816b0582 0xedc443812d036e) (w 0x10d43d0870f0e3a 0xe04145818507fe 0x3e4419f8929003e 0x218447585f10036))) (q (q (w 0x2044ee859b014e 0x3cc00080190056 0x274c08e89e906fe 0x20dc1f882ff1106) (w 0x9fc18a401b80de 0x1c14118873d141e 0x285c4a885b30e0e 0x1a34494833f0266)) (q (w 0x7e4f889dd07b2 0x285c386870f04d5 0x29e346892880cf 0x19e4a28f9100ce) (w 0x27a407989dd12d6 0x7e248801e830b 0x20408e840f030a 0x1bc41b82ff01e6))))) (q (q (q (q (w 0x27c42b785650ad6 0x3e241bf801b0ada 0x2a7c434401b87e2 0x14747b385570866) (w 0x6400d89ab17de 0xbfc015806f081e 0x10cc154401987e2 0xac207851d1ece)) (q (w 0x2904033401b87e2 0x15bc2b6888713e2 0x25ac20f84b31192 0x28a033c0ef13ba) (w 0x218469b80670056 0x274c5268f670aae 0xfc400d89ab1106 0x20dc04082ff06fe))) (q (q (w 0xae08e89e900de 0xa14494868d1ec1 0x1e843ca870f1416 0x218401584bf0b4a) (w 0x26ac1bf80810aae 0x20dc1f882ff0036 0x4cc053402b80de 0x27c42b6859e80cf)) (q (w 0x20414289290d1a 0x26ac037883705fe 0x1e54382837f0036 0x27c2051c3f11f12) (w 0x4cc494868d1b16 0x244c2b7801e81e7 0x3dec4f8868d1252 0x155c43080ef01e6)))) (q (q (q (w 0x27a41bf8081081e 0xbfc44189d3023a 0x26ac037883707e2 0x7e0518a270036) (w 0x6c4d580670055 0x1d8a033c06f106e 0x18a413e8e0f14b2 0x1b7c03389f10ada)) (q (w 0xac09881271d06 0x289c00f89451f22 0x2044ee896b0146 0x4744f4837f0032) (w 0x6c4d5888313a6 0x1bc41b83f105fe 0x27a45c089f08033 0x29a00fca270ac6))) (q (q (w 0x167c3d0870f050a 0x20400f855710c2 0x220c4e9811d06fe 0x1bc41b83f105fe) (w 0x642b1801b1356 0x7e3ca859e8037 0xdfc00c85630036 0x1af46ac40198102)) (q (w 0xae02286e08037 0x3172022c4cf088d 0x2372033c69518ca 0x17da040c9a7095e) (w 0x1d645d440a38cea 0x23b440183d911d2 0xef442140f38cea 0x49e69788df0146)))))) (q (q (q (q (q (w 0x6bc093867b01e5 0x49e4d3898e81e7 0x210c47282eb13ad 0x2044d388dd0146) (w 0x49c47780f311a6 0x238a079cd2f11be 0x1a3c20f832d0b8e 0x128c3ab87350d26)) (q (w 0x23b435884011e9a 0x1f4c3b2851f0cea 0x393c3bb87c90f46 0x210c0f78c150d4e) (w 0x21ac3e8879d0146 0x23944fb86950602 0x235469788df11b2 0x269c46e80f31032))) (q (q (w 0x269c46e85610cf6 0x158c2c682f6824f 0x5ec20f8d5c8263 0x21ac0a482030eae) (w 0x125428284011166 0x26547a681311b06 0x1f4446987770f3a 0x147c0408695024e)) (q (w 0x28c42180f31032 0x237c4fb888f11b2 0x23b44d388dd1a5e 0x2562040c0ab0cea) (w 0x23aa051c3a5026e 0x1d9c21640818102 0x23ac0408ce08157 0x1f2451386308103)))) (q (q (q (w 0x1d0a079c7cf0f7e 0xe9c58341278d02 0x2f605e805e8263 0x27c20bdc53d0f3d) (w 0x1a2c027899d0cf2 0x6be2a48482830b 0x6de27d80971029 0x11f2135c5491029)) (q (w 0x9ac0db80290cf6 0x120a0c2c185035e 0x34443f3874d0682 0x4dc0ac8a8f07d2) (w 0x16a448485630762 0xff430b84d70ce6 0x1b1c1ec85491316 0x87429681850892))) (q (q (w 0xa441b41598c6e 0x5660ac882908b6 0x13c0dbc5f9104d 0x221a0acc159012a) (w 0x37a135c8770cf2 0xa0c1f640df8a7a 0x2442f9826f0c42 0x31420e800d08ca)) (q (w 0x1b1c351864b0942 0x37c26b84331b3a 0x752137c04f0a42 0x28740704007800e) (w 0x1c1c3828a63141e 0x11ac200806102d2 0x17c419f8e3508c6 0x11aa070c1611402))))) (q (q (q (q (w 0x38404884650b5a 0x1c062826f001a 0x192c09181d1042e 0x135c51686550942) (w 0xc842a680df0866 0x5840c286a70d8e 0x1e290804f02b2 0x1b1c352861b1005)) (q (w 0x2052003c007009e 0x1c0ac81850242 0x1e2a480070906 0x26aa006c2ed0101) (w 0x120a048c98519f6 0x152433d8f83012a 0x74c2a88860818b 0x3a5404040df942a))) (q (q (w 0x1a2c4f880df110e 0x15240d78999118a 0x274a062c67b018a 0x44c18540df8d1e) (w 0x13dc4db83ef0f66 0x87431b81c30bfe 0x31440186c7012a 0x172c5428bdc81c3)) (q (w 0x87c2ce41598102 0x209c0408a7503a2 0x384413834718aa 0x314401899902b2) (w 0x29d40404159800e 0x4ac43b81698416 0x384062882702b2 0x5a6062816882b3)))) (q (q (q (w 0x164a0acc54902b1 0x3acc202812b1e0e 0x26144f4880b1f6a 0x6164e38837110e) (w 0x200c5d486791865 0x74e3638159018a 0x6120eac23b0639 0x29d40e8867914e6)) (q (w 0xa8425081690102 0x14f42a8854d03a6 0x56406288030d8e 0x29d2003c00701c2) (w 0x20400380c50b4e 0x1c31b8158800f 0x217433b8482800f 0xa44b040c58a92))) (q (q (w 0x143c16c845a81c3 0x26745498363047a 0x3c41ed83610d12 0x1f2401485970bca) (w 0xd1434a87d30eca 0x3c600380970896 0x19320acc6c31751 0x1ae42c386a50c3a)) (q (w 0x265c67281699012 0x34941b0812302b2 0x235c484876507b6 0x31404080f10c0e) (w 0x1d343e48a0b0892 0x112c1a286950fa6 0x6160148007012e 0x202431386b91ad1))))))) (q (q (q (q (q (q (w 0x74e1ce83a70652 0x108c46b8909030a 0x1f243a680f10c0e 0x31422486950fa6) (w 0x25c22583450052 0x1ca20c2c081000e 0x175c2ef86070076 0x1972105c0290892)) (q (w 0xd4017853d01a2 0x299428789091606 0x267454982c3047a 0x265c17387fd0d12) (w 0xa42cb85e50076 0x1c04b844b068a 0x2c4463402f85b6 0x20046bd829501aa))) (q (q (w 0x29fc4cb82e70ffa 0x48c22d853d0cf6 0x235c6928d6d1212 0x112401786070846) (w 0x1f2450580290b56 0x1d340e8818505b6 0x20410586950fa6 0x25c2258345018a)) (q (w 0xbc0784035800e 0x112c1a286950f92 0x74a017c007012e 0xd1434a87c90052) (w 0xee00380970896 0x8144cb837702d1 0xd84091845b02b2 0xec1ee8d251ada)))) (q (q (q (w 0x181c21188d71212 0x1d345058035005e 0x1a543e987c90eca 0x112c1a280810416) (w 0x31422480070052 0x4cc3ba402f812e 0xcf40eb80a2806b 0x25e797875c8077)) (q (w 0x332051c5491371 0x340c5f940c58402 0x12b455940cd8f2a 0x6440c685910fb6) (w 0x202068c1c5039a 0x155c24140f19af6 0x13845b3808082b3 0x120c7b38371016e))) (q (q (w 0x21841008f0b0a0e 0x51c49481231f36 0x134c67886b282d3 0x12e044804a830b) (w 0x25420c8cc190d49 0x74e0ee812b0762 0xe4c53889c50fb5 0x82e73f88c51d52)) (q (w 0x82c758811512e5 0x1fc03987da8417 0x5a44d542178102 0x1a4c72541698292) (w 0x1c94129426f903e 0x9fe014884484a7 0x20a4145c679104e 0x20a2137c26f052b))))) (q (q (q (q (w 0x9fe71b869304fe 0x20da11cc2390101 0x17bc04042a98cea 0xb0e53980808583) (w 0x117422a801d0055 0x1f5402d8312803b 0xae2f285cf0bca 0x169202dc6791231)) (q (w 0x230a17bc4d303da 0x202180c523043a 0x2f044d5430b8112 0x2ff40e043138a46) (w 0x5cc0b68e4f00d2 0x246a194c70d0f3a 0x1ab2196c0070c7e 0x8ac19743418fba))) (q (q (w 0x1d721b8c6290457 0xa3a1bbc6290eda 0x17a4040428f89a2 0xe062f9808086ff) (w 0x2021dbc201162d 0xe442ee43bd944a 0x8ee11d808087b7 0x22921f4c27b0101)) (q (w 0x91418e88031bfa 0xfc61de810f0f7a 0x43c1f883010101 0x19d4452430187b6) (w 0x28a43ed809507e3 0xc7204ac523043a 0x8d404043fd92ce 0xef404a842887ff)))) (q (q (q (w 0x2544dc830107b6 0x20204ac3db0602 0x10b60c0830180ee 0x26e221ac25f0101) (w 0xfec73544478852 0x10e40028327083a 0x19fc452407980f2 0x111a1fdc803064f)) (q (w 0x8f4040441d877a 0x874291842c888f 0xf6c04a814d083a 0xff608583fc812b) (w 0xa3220ec0ff0635 0x3fc4db428d8d8a 0x91612282d8885b 0x70e0e1828d06b5))) (q (q (w 0x213a16cc68b07b5 0x29fc4b040c18182 0x20433a88a5144a 0x84c0a6888c88ab) (w 0x116e216880303aa 0x216c4b081c71755 0x214443b84cd03b2 0x17d222ec99d132e)) (q (w 0x8d42e7827104be 0x1de03b822d0cb2 0x7560ea851108c1 0x2aa403c84750a31) (w 0x86408781750426 0x70c047872703aa 0x200c1168a250a4a 0x117454c4079885a)))))) (q (q (q (q (q (w 0x5d65128679152a 0x1a4c0ba89ff12c1 0x1e4401820f0406 0x5d20e1c597144a) (w 0x1f544b041758216 0x187422c82b083ab 0x8b432c8077046a 0x75454540779006)) (q (w 0x84c349817500ee 0x1e40e1845b021e 0x8b42cb8a25085a 0x20416c845507e2) (w 0x22920bac09507b6 0x295403c89c70cfa 0x1e61168597011e 0x19ba0e1ca251205))) (q (q (w 0x221c1018e13059a 0x24a40158703121a 0x1b2c3498ec710c2 0x24bc11e83fd13e2) (w 0x8b42cb86970386 0xf6c04a817500f2 0x221c0ec84dc8057 0xff4109886100ee)) (q (w 0x8f412289d31516 0x200c11681c70faa 0x26142668a25085a 0x1a4c4948c3313d2) (w 0xac452899913e2 0x2540ba8079144a 0x3b1c13d402b87b6 0x30cc497823d0bde)))) (q (q (q (w 0x5d401583071332 0x28c4405402b944a 0x50c0a687da80ef 0xae015808080f3) (w 0x20204ac2710101 0x1a2c015417584b6 0x86466a402b87b6 0x286c68e8a6e8387)) (q (w 0xbb474d41c796fe 0x8d61ff83ba83ab 0x8f64c6856f10ed 0x2182122c6751331) (w 0x96e4948887121a 0x229212fc3fb0631 0x97c1de8803048a 0x16d4015425f8632))) (q (q (w 0x9c600c89c68057 0xfc213dc9e711e9 0x97c0898a9b08ee 0x1a04015c02b0102) (w 0xb3633d802a84bf 0x17cc2a0849b0341 0xa0412581d48343 0x1a4c7ca41d58056)) (q (w 0x3d9c4f7424b8056 0x165212fc4b104be 0x253402f84b90a82 0x874345868113de) (w 0x17e0a681810056 0x27a431485d50309 0x21bc714418593e2 0x1a8c36d8261030a))))) (q (q (q (q (w 0x274c19086030d3a 0xac4c2868113de 0xf6402184a4830b 0x344452786b284c3) (w 0x12b40c2826113d2 0x1a044f7805f1c42 0x97c34589f10762 0x3c125802b0ac6)) (q (w 0x1a3c4e9845f10c2 0x8744dc894d110e 0x5340e1880b0302 0x61613b808080bf) (w 0xac02f8d830361 0x934442405f859a 0x68406189e914ba 0x271c0bf81c303aa))) (q (q (w 0x221c34089ef00de 0x60410e89b9129a 0x1a2c4f885190056 0x5340078e691552) (w 0x17c16689d30102 0x228a02fc24b0d1e 0x3a92061c5530a82 0x177c4e941a1875e)) (q (w 0x10bc43941b18baa 0x75c3f641c3907a 0x1dc3ed41d583d6 0x5c2a5813480ef) (w 0x204a10ec1410296 0x2042125c1e703ae 0x20aa125c24b0812 0x97e575887b03b6)))) (q (q (q (w 0x9860f781e31079 0x4ee09d8f2b1055 0x3fc00b81d710e5 0x19e443b4277821e) (w 0x22440eb826a859b 0x1f43f6426b8a52 0xb6641e887303d6 0x77c00b807d0fd5)) (q (w 0x60c0a082d903ae 0xb660e8817d17d6 0x60403881d51121 0xb6408982771cee) (w 0x1ff20eac1d104d6 0x7ac135c80b0cf2 0xf3c15281131122 0x7541ec807111ce))) (q (q (w 0x2c455a808080e3 0x44c44881eb04d6 0x1ccc220807102f2 0x7442c286911d3e) (w 0x231a038c1d5028e 0x1d6c08780ff0ef6 0x3c4135427782c2 0x3abc294889103d6)) (q (w 0x7540a3807104ee 0x19e444a878080e3 0x14a40e880810f0a 0x51c0858b5b1d5e) (w 0x229c1e441d580e2 0xb418d427791ce 0x75413b87db005b 0x1d6c0a3883316b6)))))))) (q (q (q (q (q (q (q (w 0x756038810b02c2 0x21dc43c8bd701c5 0x9ac0ef8881110e 0x14a40ea89310112) (w 0x42c0be85230a5a 0x22604081d100e2 0x74444381df00ed 0x38e33c821c80ef)) (q (w 0x1fdc13581df0599 0x5dc03b80e300fa 0x67c044814b0282 0xfc203bc1d500e2) (w 0x226038807d89aa 0x224443831313e1 0x1dc0bc81830246 0x744038810b03aa))) (q (q (w 0x78c43940718d1a 0x373423340779046 0x78c4b988de8113 0x52c0a08077021e) (w 0x21aa03bc071028e 0x1dc43d81ef0386 0x51c0a581410112 0xb40bc407780e2)) (q (w 0xb603b81d1021e 0x5e413b8b5b1045 0x38e0b0875b0216 0x21540f580f10ffd) (w 0x74403b802d01c6 0x224c19340e380e2 0x38c0898693131a 0x2182071c07110f6)))) (q (q (q (w 0x3c60f7810b12da 0x7bc1908b1f0101 0x50607180f103ee 0x2d4068407d80fa) (w 0x221c4058277079e 0x1d6c28f89d900fa 0x5e40fb807102c2 0x38c07881d102fa)) (q (w 0x1f60a0868d00ee 0x1fc2068c6931bbd 0x344044827716b6 0x3c40bc814100fa) (w 0x1d6c0e880e303ee 0xb403b807102c2 0x42c1858178805b 0x75c0f1808910aa))) (q (q (w 0x1c403b802d036a 0x152c71b402d83a2 0x76c01681b504be 0x2a0c349890880e3) (w 0x1c603886751112 0x1de2a5850d174d 0x54c03ec6791209 0x6a42748f9e8113)) (q (w 0x14437f81c50022 0x346058853f066e 0x38e1e485090101 0x7c413580d10676) (w 0x22403e8295001e 0x744349854b00ee 0x1c6038819f005a 0x26c31d81bf0365))))) (q (q (q (q (w 0xa540fa824680ef 0x1c6038802d0d26 0x1c44dc81f5106d 0x137c2a7407d805a) (w 0x2d404d84a91116 0x26c44f80ce8113 0x3af4105811512aa 0xf3c05a853f1d62)) (q (w 0x3ac408a8076819f 0x1de06788c50726 0x1dc44381db106d 0xb403881d100fa) (w 0x1f5c4b9808080ef 0x204c0a9814f14ae 0x67c01687e903be 0x7c440540cf80ee))) (q (q (w 0x1c403b80cf01e3 0x33e12e808080ef 0xb441b807101e1 0xb441b40f180e2) (w 0x27c7cf411580e2 0xf243db88e71d86 0x13cc46280b1087a 0x32ec04f88a08283)) (q (w 0x1bfc10582630a7e 0x50427986910676 0x90453887da8297 0x5de1e783c90726) (w 0x50646281410296 0x1f6a0a5c8c502ed 0x98c6938b5b0112 0x52c348833b0416)))) (q (q (q (w 0xc62044c1410832 0xcec47380d1042a 0x2c41438ebd01c6 0x76c44388c50112) (w 0x1f403b80f1022a 0x20da038c1d100e2 0xa9a03bc86103ce 0x3c1e48317053a)) (q (w 0x33943e4407d8162 0x13bc42f884f0afa 0xaac069408989e6 0x2c4044807d053e) (w 0x79c4af886510b2 0xf241ce813b03a2 0x92c348868d001e 0xb413f802d00e2))) (q (q (w 0x1f6016807100ee 0x92c03e8e7f0101 0x5a03ec02d00e2 0x2260a788cd1412) (w 0xc6400b81950735 0x23344ef8a09114e 0xf6434b80810112 0x79c03e802d0496)) (q (w 0xa4466401780e2 0x5c431869310a6 0xc5a00bc1e700e2 0x5c13f407d87fe) (w 0xb40388077005a 0xb653f8722802f 0x1c648d80290d55 0x202044c6791251)))))) (q (q (q (q (q (w 0x3b3c04040d184ea 0x1f6c016808081c7 0xb67d287930426 0x138a078c7430d51) (w 0x277c482411589da 0x5062c68d848277 0x182a0a5c5cd0769 0xf1417a414f8a56)) (q (w 0x65608e855a82ef 0x3512090c0290241 0x8b410641a983b6 0x6d62fd860c8367) (w 0x40a0dfc2d3091d 0x259c0c941038026 0x70e17c80808327 0x2020eac2fb0101))) (q (q (w 0xc1404041df85fa 0x82e183808083d7 0x202106c5e50101 0x17ac04042158be2) (w 0x9061848080843b 0x202125c2f10101 0x234040425d85de 0x23e0478080811b)) (q (w 0x202041c0830101 0x1cc040407f80fe 0x1ee03d808080e7 0x20212bc2570101) (w 0x8fc040425984b2 0x21e0438080847f 0x20212fc2670101 0x9e4040426384e6)))) (q (q (q (w 0x99e22385b28103 0xb2135c20b0101 0x1bc49a402d8f1e 0x71a037c93b1266) (w 0x38e4185806d097e 0x30f402b41c7833e 0x141c01786d680af 0xd341a782be84e7)) (q (w 0x9de2b98d7684eb 0x9e60ef824b0521 0x9fe12b82c90675 0xa1e11f8413055d) (w 0xa56047838108d5 0x26144d584230e41 0x262c2c08876853b 0x184c20a85b6853f))) (q (q (w 0x202c7da8b7c854b 0x108c0cc42a7930a 0x158c09187b68333 0x34ec4fc8d251252) (w 0x221a155c423118a 0x3ac416d89f11772 0x239c19d80950d1a 0x13406942af819e)) (q (w 0x8342d8404d81ae 0xafe041818281a7 0xb2641c8029104d 0x17a166c02912e9) (w 0xc2c0c0405f8602 0x51409f802c85a7 0x51603d8468827f 0x172216cc2db01a1))))) (q (q (q (q (w 0x287a176c43b086a 0xc2c11142ef8476 0x2d42178c17f02fa 0x141217ac20d047e) (w 0x4ac11542f9882e 0x732115c3470762 0x17a17dc5190f72 0x111c18d405f800a)) (q (w 0xc162238a1e85fb 0x43e087823b0639 0xc1e1f48edd0309 0x1f6a0efc1df07d1) (w 0x7340c6818f0176 0x141c12340bb8392 0x18d4356418d9372 0x82c56c418f8752))) (q (q (w 0xe04067826a8393 0xffc1f4424780f6 0x9ae12c80510522 0xc2640d811d101d) (w 0x2c00880150059 0x1c31f89188017 0x111c6b94011926a 0x87c0c340158582)) (q (w 0xc4e12c8092830f 0x2a193c26b04c5 0x2e5429d83378a8e 0x754158434d8a36) (w 0x16c21c9c239013a 0x3e9211cc61d0472 0x2521cdc3010106 0x25fa1d4c0cf00e6)))) (q (q (q (w 0xe5403e41098212 0xebe346805a80fb 0x11ba1dac34f04dd 0x3a1423743bb9686) (w 0x9b614b826c877b 0x159414d839f04d1 0x36bc77284891582 0x7dc1738045051e)) (q (w 0x1a2c4c5806d066a 0x25d44c88997099a 0x1ddc3ce87bf0cf2 0x1f443e787651416) (w 0xd1434a87d30f92 0xebc19083f70f6a 0x1b6214886d02c2 0x1a9c34588af1315))) (q (q (w 0x209c34a87c91416 0x1ed4725867912ea 0x21b403683af0642 0xd8431c82c480db) (w 0x1adc16086110ed6 0x7d400b881c851f 0xfa4041802c8537 0xc7c515824b064e)) (q (w 0x111c20e82c10216 0x175c14789608217 0x1ff40e38850851f 0x21dc14781f703de) (w 0x1f445058fb30eee 0x24641a286950f92 0x175c454867b0d1a 0x1a2c5d3898b02c2))))))) (q (q (q (q (w 0x19e44ba899100da 0x7d41478ba6838f 0x26440e383b5104e 0x21b4036867912ea) (w 0x2cc150406d8852 0x13602680d5013e 0x2e9c4c5802f1e6d 0x1b433c89750d16)) (q (w 0x1b605b800a805f 0x4c004800f0059 0x70c0068a6e8013 0x3e1e381fd07d6) (w 0x2462009c011174d 0x209c2eb868d07a2 0x19e44ba89911316 0xbc33d802b0d16))) (q (q (w 0x27e1738ee2805f 0x77a059c61d0725 0x93416c41c787fe 0x1dfc304869a83bf) (w 0x846108898083ef 0x27406a825d14dd 0xa3e04688410162 0xc7c0c28259060d)) (q (w 0x854223868d011e 0x22a433d802f12c2 0x219c06842d98cf2 0x30a4126841f0b7e) (w 0x5c438080611b36 0x4cc74582330b32 0x282c3e9870f0e9a 0x1a543e787bf0f92)))) (q (q (w 0x3cdc22382150ba6 0x7d44ae819f129e 0xb642988827076a 0x24d433d802f131a) (w 0x26444cb868b1316 0x23c10842d98cf2 0xd8418e42118a5a 0x34416d83e3063f)) (q (w 0x1c040308d9b049a 0x8cc2cc817101ce 0x1f4c387874d0eca 0x282c7458133088e) (w 0x8ce2e986950f92 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,421964425521710937873090615849997337411588),(3,139103321989175),(4,163),(5,14631420108),(6,12953460911),(7,77076142290410862833541172),(8,1139534415010627648),(9,1013426472511766592),(10,139104396025908),(11,100609676443681),(12,125908377215096),(13,1148550411231813822),(14,8296317647994327530687072294838290),(15,226505905651744),(17,5679748152584421537332547559735301),(18,1315106069726666765),(20,139102516093015),(21,12953264180),(22,9798992004),(23,1148544363045388409),(24,7674566192526900969608),(26,38387195193896964582727705),(28,8560320691077555454101),(29,3210026233041367851037),(33,1157564208629350464),(34,12986944728737325260817),(36,869297543091298356),(37,9335011852140034465879),(38,4868318109604165922084120947654791),(39,123709488275657),(43,945824577541351380459794563088),(45,116560447348790),(47,7969961830873352577159),(49,1961803823414759016182111563419314598217376360053566750724),(51,299612925157369157343735128081),(54,981896879624298639),(55,7084238830028674629696),(56,1139528365683712054),(57,9731907719),(59,702645112807104545),(60,968358042658701432),(61,13490004103),(62,16979959860),(63,9731907717),(64,127555161342088),(65,10268778629),(66,959377231817392261),(67,13490004101),(68,12214509622),(69,4219246330294658315468693994274948),(70,13490069641),(71,13490135177),(72,103371053684300245210218518),(74,96768164659336),(75,1445725305683058743),(76,8707908163813171175630),(79,111225344864159682557124625),(81,139102516084832),(83,17113743414),(85,34894767842420658075219174058499441811031088185350),(87,14462598659850004193286),(89,9335083928977405091985),(93,36889930966756450204000665196936855672),(94,62569216823395208158838919),(95,8194885795656482901274490455908384),(96,8412616103307057635356),(97,9335020892328396644514),(98,4868332962466785702914012541493383),(99,96718751334929271772938265),(100,3925075450783618357533251969228888729494536196),(102,13024225540747758854217),(103,12282290311),(104,1044931881714614408),(105,129757876101284),(108,314470925933374897526839713823),(109,28412155085388391460806675),(111,14429388902),(112,139103522725975),(113,139104396026020),(114,131954348261448),(120,68177841971287),(121,13909417050859064918063),(122,13023784152795743199237),(125,38387453349227657217417241),(126,36573843258877928788131872),(127,84122639949876),(129,631416521322206814367086944308),(130,8449577176790337634356),(131,117107988783156),(132,13577884612119143186529),(133,8892362056913650917428),(135,103364361756724),(137,117108257234996),(138,123709689569481),(139,1080981019094589574),(140,117108525670452),(141,117107988668468),(142,132506520821961),(143,13909308950172276285465),(144,76471974253766605508370457),(147,5839167541),(148,954846144130785364),(152,792320012116377257676275900445),(154,7822243730107432730708),(156,12617996332615961337863),(157,671110017394835484),(158,212945636025492529259076435972),(159,87421443301508),(160,972895730904850567),(162,8560262138234951729287),(165,13208377720165559361615),(167,117111478493317),(168,8191327264457341788307),(171,105016045478050),(172,139102583496824),(173,9298122889581065871412),(174,17113743462),(175,963870386419851397),(177,138552693170260),(178,15302557780),(179,487305287043602413890328299680920874065986),(180,626445720325115910430153842753),(183,14228103288),(186,15503581351),(187,1148550409084174511),(189,1139534414608212033),(194,127554490237064),(195,77380661308229888955785268),(196,108202919607636519171989542),(198,15033172055),(199,1720444883556638767),(200,9445872508401712857260),(201,62871263914442569658015796),(202,77078356138427324688515124),(203,15237582618668124790857),(204,15237474523479363805209),(206,125908376657972),(208,115457101804704690242060335),(210,716156463324733575),(212,11806208971389683359769),(213,1736829),(215,139103322161272),(216,126451421356105),(217,72544109497569374169514036),(218,277331515718263861816842534956),(219,14228324376),(222,314470925711982431899725783072),(223,477902587829124472164515381380),(224,980554901272097694701622673440),(225,12953460909),(227,1085495065156059188),(228,9445872508949119606937),(229,314466089639597932580322852884),(231,255041944922841821393214185492),(233,38386973688841894594027540),(234,11879686289),(239,1044925282630639655),(240,16107995248),(245,12953460881),(251,8032775075259019681440898671460412),(255,14905446628856040898589),(261,16174817457),(262,15638257893),(264,1013420427614298164),(265,131951194325124),(266,15638241481),(267,80274080735352),(270,15638257865),(274,792374714829082662683344609305),(275,172884213875453066930966378404622432133164),(276,8855337975369738035254),(277,4686017990753968709657),(278,1966243),(279,9445872482559699771552),(281,1422327231121384898891362115724258902713978264811617878041),(282,9408708777334388236340),(283,2576165633193640807843323886100505),(284,139103792046253),(285,11074052148),(286,8265096195010676318292),(287,15369281669),(288,16174686353),(289,1085494519158644788),(290,14228103252),(291,1085478024068391047),(292,7121267437711665987636),(293,16174686383),(297,122114716118265313477705734),(298,37781330205429911982964758),(299,12282355879),(300,11745419399),(301,6715326497341832101985),(302,11879702673),(303,11208532105),(304,711654509541597217),(305,127555161342116),(306,1035927981531652230),(307,127558718357556),(308,279808000370424893023302664236),(309,70124560519169266597027892),(310,13577312602188096708653),(311,864774699459485720),(312,117111478222948),(313,9334597489634342150199),(314,9298122851647712862233),(315,4685909879623900192793),(316,132503634845858),(317,594276508267553502920076091444),(318,8194885799887981708993058002346016),(319,100617193644182),(321,1144019320927789214),(322,84628017354219986402648089),(323,623994323909329221326392590469),(325,83571004596248),(326,9335137974920974434356),(327,42373361604542616188348556314930110516),(328,102266259734690),(330,8892303535410215698585),(333,5608247083309310836769),(334,846815671781787608762110173209),(335,8302039252440206442526),(336,131956026753228),(338,8892375604549931081892),(339,812149117375392979105582989337),(340,10201571352),(341,56827985787969369835217742328976973849),(342,1135039063399170237),(343,2118819907804907691140859111506422713775783968),(349,1585329197751148561),(350,1052364497245899770231645462575),(351,972865490711117957),(352,16175145189),(353,15369470004),(354,4464580493530641137696),(355,69218124440399974285623348),(356,5608368711287790272536),(358,9334953287748799856712),(360,3210026233039891406868),(361,972865490711134353),(362,84628386370167902683971601),(364,631421964071232014733079191673),(373,2576165633193640785307732891901977),(374,1071984270166794375),(375,117108257103924),(376,554662426678370931948009996436),(377,123709353295925),(378,127008962683013),(379,1585329197751181329),(380,1031443076219043973),(381,4665503919507254166315983365726358),(382,15369142324),(383,1031441426146066484),(384,10268778631),(386,125908376821812),(387,8560325178182092259462),(388,76171219002310186616430697),(389,10268844169),(390,959348643239198744),(391,9298118361792853803060),(392,4685968444013859758102),(393,60452748093341967397757060),(395,12617809972),(396,12617678900),(397,11007066164),(398,103365100077108),(399,90169886089268),(403,70124560519167617329586228),(404,583945645280939089262663033418265217146900),(405,160950945523586523114898718742),(406,1139534415145738326),(408,123709353295900),(409,3568500366793346693032449944603238202729480198),(410,99136086636478846428848196),(411,123709689602254),(412,1400689310483095607),(416,38387564232380474274218046),(421,963836846482661433),(422,9445818456958974992544),(427,11437256077716543168534),(429,8855405539812126695476),(430,130870906009264021897150496),(433,124826276893188572544688153),(435,37782510891631169438613533),(436,14905446626656480772125),(437,15237582615368918556697),(439,38387564200849228427616281),(440,38387564200829984893755414),(443,11843381714603527905335),(444,1711436585461194781),(446,77379554359453235674554420),(447,16175145191),(448,16175145161),(449,103916399468596),(450,139100906020916),(451,106115557072948),(452,84627500849889521961213969),(453,2089320948200337799179258728742944),(454,8449478085502699847732),(455,9335137974920974434463),(456,1031441972680376372),(458,139100905906228),(459,139100905775156),(461,84122438541365),(468,824255499839086727),(470,1720444882952609847),(473,14093884489946221633567),(474,864774699459551289),(475,67103020796429785594249361),(476,117110606078004),(477,2292174755704676234238833057022001),(478,2150158270771006118245676865724462),(480,138546787024920),(484,860288145685758111),(485,70126220906301878401376392),(486,1961803823506102849459480448224586518935529353112981790726),(489,1022593786377482731589559050305),(490,864791192133902361),(491,67297846542059583611342566561849425926),(500,127555161325704),(507,1491011),(508,67405584369311056089612424),(511,11611185204),(513,84627205701971148200394772),(524,1080950232232017972),(525,125354795540508),(526,90170222338100),(528,3579060206902842753046),(530,67102504287595721525436558),(531,108202919607636518232317959),(532,123159530381408),(533,3837386685925652897799),(536,6653437518339196800118881595760708),(538,15503515783),(545,963883583378350214),(546,7181353014),(547,15369281588),(549,9335016377178527531072),(550,62569327548896197049720968),(566,76473413397078218976051332),(572,932334193106534532),(573,14363033720),(575,7969925795479465107591),(576,139103321694292),(577,139102583947384),(578,12986944728737727979552),(579,32040297616812779986280454),(586,7859245309593845407878),(591,108211847831768195266109472),(597,1693419987257598008),(606,959350843269759096),(613,125358687854678),(618,139098758258740),(629,72845344589573134576918664),(634,9408924951215812640820),(636,8855446084306689687696),(639,72846340893926240267346056),(645,487302628465918862921066335602695125450796),(649,232759024105024499357919133716),(651,123709354000504),(663,1589827299149684758),(686,138553499222172),(692,1585320401255530527),(705,70125556787483128968192145),(711,13909417050858997686327),(716,10330428900450345598981),(730,712789),(734,4169401045560502714385),(737,36573843218329037118291988),(738,4685981958111478079561),(748,1148550410023739551),(749,14228062261),(750,15302574166),(752,1139536058171293783),(753,1139516821147476115),(755,9445818460256972906672),(768,59847953106111429574983815),(770,279807395833728110513388732462),(771,1139537163924217958),(775,13429788191944442740780),(785,1135039063399170220),(786,633901471333153050184327233708),(790,13208377720715449131055),(791,314470925711982435748956061728),(793,1720444883556900943),(799,139103321989303),(801,1044961021926613044),(802,1585320400047841297),(804,15302066200),(807,1144046262788145329),(808,42207877518690417524345286283314208908),(811,1139528367764086880),(815,93696437038099775996960815),(816,15680241429891399680048),(817,62642445447189708727783369215259836448),(819,15975740591099454357536),(820,125352446558295),(823,869298643609600052),(856,968391031027605556),(857,12987016787982039621649),(858,8302007694811181654068),(872,500916249433740747871159991840370332123180),(873,21763099804354644795244548),(874,111225344864159682825822285),(875,1139533865389334624),(878,1751958533056086060),(879,1823994134176776196),(881,3514711),(882,279805582297442755326731616278),(884,3547445),(885,1080932088410931287),(886,255041944922882352690147565590),(887,1139533859148005463),(888,14905541226988472623148),(889,117661972496408),(890,32156604294336873187008631993215293213108999553053),(891,1139528367697559616),(893,3547409),(894,1769972931565568044),(896,207993875794555023565875363844),(900,3449113),(902,3514649),(903,3547417),(905,3416349),(908,3547421),(909,1139543212379906212),(910,3547423),(911,3252517),(916,1139542655241158743),(917,2150183033198864486649485104529412),(918,1783483730447679532),(919,1035927981531652233),(920,1819512527466643500),(922,14942340130748496445506),(923,138552894521398),(924,84627500849890621204365319),(926,3416373),(927,3449141),(929,8322211925),(931,1896049531741986838),(932,1148557009375166637),(934,3547447),(936,3350841),(938,61146779990770191806619569453269368848),(946,3547457),(948,117108995416116),(949,1148557009375502524),(953,314470925933311835585707712529),(955,3514697),(958,96718751551107551914565649),(963,2793793),(964,13208440776058034905161),(965,2576128492272046993798201755557932),(974,3514721),(977,3383655),(978,3449191),(979,3481959),(983,33854018585804027250196524),(984,959372834509135924),(986,1080990367828877417),(987,549700692145365843257385468049),(991,3481969),(992,16912416853),(994,29319144643054282863706129),(995,14228062295),(997,31132533331943280693420039),(998,1139516821281816738),(1004,3416445),(1005,80273342496888),(1007,9408974489714014150812),(1015,279803768023138999710949761049),(1017,1697926885889548343),(1020,4686017983607143129113),(1021,1139536064412590180),(1025,139101174472756),(1026,1135024766794563705),(1027,9335061397779960561716),(1031,9298194951023394496617),(1034,117661972242518),(1035,15237582624166085640254),(1040,548888),(1048,93696215424967663081955350),(1055,9298240003512342618217),(1061,29319661138377549862395929),(1062,96718677547953526489161745),(1067,69122147955566191652788911287486849046),(1078,116561118437440),(1087,125358620745815),(1099,8855504620655411175476),(1100,77380661380308926490812592),(1101,2150116177182228783602249391816713),(1102,4422080338314117699579800034803847),(1105,8043748802220925706402),(1109,4685909891719199383577),(1110,7969898751339229552775),(1112,8560262140434176311432),(1114,1616862092596879415),(1115,8194885795656482901272291365355549),(1116,38387564200849227957911584),(1117,959370085729984564),(1118,824242854582845560),(1119,9445818439364976550033),(1120,72543518886474056333402164),(1126,116558702518300),(1127,16913170556),(1128,4464575984432985858073),(1133,9335137974922853499040),(1136,1139514621251829812),(1139,104465886683271),(1144,126458065264742),(1145,551277541094890581455194688992101229813766),(1147,21103644608692608973194863281422131204),(1148,16913170517),(1149,8620910540316525224013882689249327),(1150,869295344537821319),(1151,131955623403632),(1153,15302557821),(1155,869299742987010207),(1157,10367633155116075687968),(1158,572010482681241629),(1159,314470926228504788307146055712),(1162,209530557990172604677963060854804173387077892601733138),(1167,38386973823950984403214361),(1168,139104328728733),(1169,139104328786126),(1170,9445602257235269116061),(1180,38386973864497125548875801),(1182,14647043593583743614985),(1183,515044718680813029445344657553),(1189,4685909887870237401113),(1195,11437274089914821238809),(1197,12987079838375883300889),(1200,15302557817),(1202,1585336894332985417),(1203,106115556941876),(1208,29319402856925724011577364),(1212,4685968444013389520921),(1233,7969961819875954598036),(1234,968361341596360756),(1241,972894627769163909),(1242,9445872508401712857140),(1243,139101174136884),(1247,139101174267956),(1249,1148557009375043636),(1250,12617556020),(1254,125354929758238),(1255,869298640253255708),(1261,77380587377132908483698833),(1265,869296994543485073),(1266,9445602249538486280244),(1267,7969898751338826735668),(1274,19647258430258387018293270),(1277,77078356138407532808126516),(1278,2892057),(1281,28412966823206172338888711),(1282,29319661174406345270697992),(1283,12618009843414641926169),(1285,3383639),(1286,68916741616781353293086772),(1287,3383607),(1288,1265545583910117398),(1289,968391031362986036),(1291,693275741660924309344107044884),(1292,1720444884228038718),(1296,3568273057008844520987282489614879135558271005),(1297,38387195238940657437827097),(1299,3383679),(1301,842263300809064500),(1303,1002837821979234539649806909472),(1305,7859209280796557885492),(1306,9297884160865784561694),(1307,8302007698110253547656),(1308,125904350126132),(1309,7969862721992052097160),(1310,977365239832674376),(1311,977347095474798616),(1313,125357748330568),(1315,725145517147291678),(1316,631425893485965097210247020596),(1317,9998612718994336612418),(1318,34155954870289456265691158),(1319,3137889),(1320,38387564200849228897583136),(1321,15200626076827186176032),(1325,240188780329896536974230421536),(1327,1157494381789249600),(1328,31435871731111196889497625),(1329,3416405),(1331,29961965646353113902888719171839629873414008258626),(1340,1148535560240545856),(1341,8191327264457543114887),(1342,1139500876215558196),(1344,11437526296993122934822),(1345,139102516387892),(1347,139098758209588),(1350,435803256100726314392596783185),(1352,100616454529047),(1355,13208440776058035019846),(1357,689132664657707060),(1358,1139537709519003701),(1361,262470492037476332793191841836),(1362,117110606028852),(1364,7933005284632488460420),(1367,9445881489758954447001),(1376,36573843258876829008003104),(1377,8449622213886123122823),(1380,77380661380295180246335647),(1383,1445725306958438462),(1385,34155733495849772466307094),(1386,4685909891720205828118),(1389,38385793119740826197737504),(1394,38387453493357689371549721),(1395,5152286701149998147341654684778638),(1396,1044961021927170212),(1400,4685981958111276752969),(1401,3449161),(1402,2892105),(1403,31435650338658765257310216),(1404,11806208974138932191257),(1410,11437553318590417379366),(1411,96717644530288698296041501),(1416,29319919406308679548862496),(1417,1585329197751541792),(1426,31435650338658765123092488),(1434,36574175444392491285413913),(1436,29319402856925724011560968),(1437,1139538264442904740),(1438,864776896871931929),(1440,154487222747158),(1450,29319919505397767626555414),(1455,176478126473248),(1457,13208332683068834390054),(1458,4868332964281059952614886513688712),(1462,110510113488912),(1463,96718234826099057001496593),(1465,9445818464106941358256),(1471,72845455265533977341075592),(1475,14905446628856175190060),(1476,569502895410257326027397734422),(1478,314470321470415540720478142508),(1486,725166955476254736),(1491,16913170553),(1493,8855473099851636269140),(1496,77380144857962415681773744),(1498,515043811359123902082040602744),(1501,111225861422538290866479152),(1503,905303798645293176),(1505,71939277553794800009076881),(1510,227054990180374),(1516,1080989268317249641),(1520,138553766936697),(1521,16913301625),(1526,12987016787980630630425),(1527,1031442526463664276),(1529,12281905254),(1531,29319587378422851043532808),(1534,14647012062339038109700),(1535,1720444883154198590),(1536,123314603042287727034376258),(1540,14942159953224739758086),(1541,572010485298741280),(1542,572010485097414688),(1543,11437260579666835742739),(1544,14429388854),(1546,1585336894333083680),(1551,14093884489946423025695),(1554,9445872493556829487224),(1555,1004420928095117432),(1560,62871559003799854209179781),(1561,15301804117),(1562,1585329197751574560),(1565,968361341193584760),(1566,210015244132399),(1567,125354527105048),(1569,11437233557518913232918),(1579,96718751605150747711701024),(1580,207993875794555024665588318212),(1581,108312969494662),(1587,1720444883154100286),(1590,13208337187765825708079),(1597,257520848090832965900827885576),(1598,702630269400129597),(1600,65289927277984856847450232),(1601,15237582597774652137494),(1604,77380144655278989489987729),(1606,999917878961037335),(1607,1085487370991116408),(1608,8412688192242478907524),(1611,122408425186410819356295234),(1612,119688342092277903713206338),(1615,84629271876933285769805832),(1621,19647332235249631732432918),(1624,8560262142083443769477),(1625,38386973832963681350451225),(1627,314470925933212750347128668192),(1630,111225344864159681416372293),(1650,1860056472676524094),(1655,125356540370998),(1657,77380144830940816776732848),(1660,3800466180030908145696),(1663,36574175444404036694376480),(1665,1860043277261791305),(1668,279805582297411222430007156758),(1672,14093884491596093440062),(1674,34156213156237183216386080),(1675,139653278580857),(1679,1720444884026351671),(1691,436899197472735254),(1692,194069641347094),(1693,1540278906014588953),(1694,1585320400517308441),(1696,84628386334138555909193748),(1699,1531270607113789465),(1701,9445881516150320775343),(1703,12987079847173117173777),(1705,972885831676248197),(1717,9445881516149314142367),(1718,1697904892972556313),(1720,62871263855893024783581320),(1721,1139543212447015076),(1724,1148540514217484408),(1727,1585320401456848921),(1728,14093884491596093202487),(1750,11437553318590484504598),(1751,111225344864159680946511889),(1752,2695489),(1753,1720444884026400823),(1754,38387453493361538668937248),(1758,9445818463007429746864),(1759,207994783005536658841307095046),(1760,13577312605488242360365),(1762,15301845112),(1764,8191210140627843072027),(1768,59243416400319521383055493),(1769,1080990362527146057),(1774,12986944728737324982289),(1777,16913301624),(1785,959367336615452819),(1786,125359358943328),(1788,15302656096),(1791,16912416869),(1795,711654512695975969),(1797,999917878961823879),(1798,999917878961578119),(1803,1693419987928686648),(1804,977398225181523992),(1805,69825498456095),(1811,16912416821),(1812,15301804085),(1814,38387564200851427920691238),(1819,116558434082840),(1827,1540282755446136851),(1829,819738703185846329),(1831,1585320400316342304),(1833,53199193144132843315757192),(1844,968391028141875336),(1847,1720444884026400827),(1848,18610672720312785016853349397329739785),(1856,12281954424),(1860,2535563670948496279326200072478766),(1861,1540287703248461831),(1865,1860056472676524126),(1867,1697926886091186270),(1880,824246153117728888),(1881,702645112807268373),(1883,711634718332035101),(1885,716156463525953656),(1894,752181411314696312),(1897,33551454927356013437829124),(1908,15503130678),(1916,963883583378350223),(1918,4706083592785844875715963922743428),(1923,1080989262948409417),(1933,67704531911908040614010953),(1947,140201960308790),(1950,84627500890423567606513681),(1952,1035953272043544681),(1962,42041338539532261265604426541458178193),(1966,1040457422299799716),(1967,1139536614101983396),(1969,572010484828733462),(1970,1139530566788038776),(1971,139102516789368),(1978,8194885799887981708993058270806048),(1988,139102516084764),(1992,105556941905945),(1996,139098757988436),(1998,139096274690076),(2008,515044718533180521813973803150),(2010,900799098364567561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719956 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ec08182870425 0x234240828f0b0e 0x76c3fe887709de 0x67c45481d103e2) (w 0x40e10a8211104e 0x85408182331e6d 0x209c0cf8997129e 0x8441da89610422)) (q (w 0x24d433d802f05b2 0x19e44c8868b1316 0x2b041b083168207 0xfa448c82db068a) (w 0x174c10a84470d1a 0xbc0478991132e 0x21444c681ef0cf6 0x258433c89350206))) (q (q (w 0x45429e8ba683b7 0x614183805d08d6 0x19ec0478215088e 0x28da08ac02f0a5a) (w 0x7c6296820504f6 0x1a340ed811512c1 0xccc1d18830822b 0x3cdc0edc1331d16)) (q (w 0x1d943a6870f1416 0xed434a87d30f92 0x40c4288115104e 0x264c49a89970ba6) (w 0x1a2c4c58991129e 0x6545d341038cf2 0x61402e8306822b 0x2584454811480bb)))) (q (q (q (w 0xbc33d86790206 0x7ac04683e88207 0x3e4b3800e822b 0x263443b823d1afd) (w 0x30d42cc80c8832b 0x21440f48a170193 0x4cc2158195001e 0x1c3c3ce868b1316)) (q (w 0x263434a87d30fa2 0x174c4a78993045a 0xbc22480e51322 0x19ec0158827068e) (w 0x246400986790206 0x3e33c810307b2 0x3a009c1e91869 0x1ec132400f8d1a))) (q (q (w 0xe040bb83e904c6 0x82c1f682350416 0x112432982490d7e 0x13c42c5822081cb) (w 0x2dcc3388bb10016 0x1f7c3208d4b0c4a 0x1afc44c84f50cde 0xe1c4b388030056)) (q (w 0x19ec1c0820b01ca 0x240178103001e 0xbe0f782c4801f 0x7ec04e81d501ad) (w 0x92c0ba808081af 0x55430040e586fe 0x40e21f843500e6 0xab2007c689001d))))) (q (q (q (q (w 0x9a436841778926 0x2444015881c832b 0x24ec015882c83ab 0x8ce33a83c0845b) (w 0x84a11ac06b1ce1 0x2a109c07300fe 0xb04068423d8a82 0x19ec1194249888e)) (q (w 0x9961e683328467 0xb2134c8f307ad 0x39a40c1827b8222 0x147c0e88e070616) (w 0xe0404784fe850f 0x21240ec8870851f 0xb0467942ad84c2 0x72636281c885b3))) (q (q (w 0x7ec275806d01a9 0x24101838e80db 0x1b4270800a8667 0xac2036c24109d6) (w 0x36cc22242b18c3e 0x241c743878bfa 0xe4e12b87cc871f 0xebe5c683b31545)) (q (w 0x6521d9c5710c5d 0x7ec03641959b82 0x5cc405806100db 0xae43d743c59e7a) (w 0x6600c8e288573 0x168c3ca8a270c65 0x24e21e6c4c10ae2 0x1a2c4f843cf8ae6)))) (q (q (q (w 0x4c4194876287a3 0x8c46b943db83de 0xcf41bb81308463 0x274c1b686931252) (w 0x1734138898486ef 0x4c2138c9d30362 0x25e1b6833d012e 0x2ca1f8c5890015)) (q (w 0x86c16940b38732 0xb4e12e8e528437 0x221a1a0c6290681 0x178c14843999296) (w 0x2ed454680d7016a 0x26144058b6d03d6 0x7f425f84cd09a6 0x1a0c4cc40d78012))) (q (q (w 0x24f45fe817087f7 0x1c31f892887fb 0x104e4a28e270813 0x1c3c68f83890ea9) (w 0x1f0c3f287a918da 0x2c4c1948d150f42 0xcfc07781e90c52 0x25ac4ee8985099a)) (q (w 0x10b6316850a882b 0x1a2c4f880190829 0x27a413889d307b2 0x20dc2ed88611822) (w 0x176a20ac68f1372 0x389c20a842f8aae 0x24fc16c89c6882b 0x202c64486850f9a)))))) (q (q (q (q (q (w 0x82c4b884bf099e 0xf64021833f03d2 0x218407781d3110e 0x68a16cc009130a) (w 0x202c1b482071b92 0x1c6415e838907ae 0x27743d0879b0e1e 0xcfc3e580ef12d6)) (q (w 0x32241038f54857b 0xaf42d284cf1016 0x74c44383d90086 0x277419487e50e96) (w 0xcfc077896b03d2 0x16347b342078012 0x48c0928206857b 0x81e4c2886105b2))) (q (q (w 0x241c30c87cd0d49 0x10c15e82070786 0x3bc0e9888707b2 0x3d9a103c00910c2) (w 0xb0430882bd9b7a 0xb661ec80430416 0x30c6478cb11901 0x14742a983810a82)) (q (w 0x3bc0e98887040e 0x2fda061c00910c2 0x176a103c40700d2 0x30e71383d10186) (w 0x2419d839307d9 0x274c0618c1086d3 0x1a3c20a88371372 0x10540fe838e8187)))) (q (q (q (w 0x74c1e843898186 0xe3e07b8f9883a7 0xe3c1c481d3110d 0x304441b89b90186) (w 0x15542a1800a8187 0x30e0618e2683a7 0x226a1c4c0190bb5 0x5cc15b835901ba)) (q (w 0x8940d183e312e2 0x7d41b680ef160e 0xd662ab8e26856f 0x1c6415b838f90c2) (w 0x1e843b2870f0dd2 0x26144f484cd17da 0x25ac4dc89451f22 0x30c1c485db13ba))) (q (q (w 0xf6c1e842b7906e 0xdb47c8896b13ba 0x20dc43080ef128a 0x167c727878a8727) (w 0x1d8c3d08225160e 0x1c1c386870f0e7a 0x15a203c36d03ea 0x89458383e30742)) (q (w 0x1c4c513873f0ebe 0x3740d187110e2a 0x5cc0208069027a 0x7d470d84070806) (w 0xf4407787c506da 0x194c4b589dd0a0e 0x21841c98f91128a 0xadc4dc88370186))))) (q (q (q (q (w 0x13141de4041930a 0x31c2d28965056a 0x1e845828bff07ba 0x1c3c5078a270ec6) (w 0xe9c0fa87050e1a 0x32643ce8e4e80af 0xf745888bfd0ec6 0x3761d381f51956)) (q (w 0xf1209ec55713dd 0x247c02b88870a8a 0x3dc0fa896b13ba 0x26641e8867f13de) (w 0x26e44a28f9106b2 0xadc0208c11130a 0x38a2020c8370186 0x30e2ed8057823a))) (q (q (w 0xa42020c2b70082 0x2448340f78012 0x89600489248347 0x1f32148c0090cdd) (w 0x2447042b58012 0xe4e00489e2856f 0x27ea1d0c00908f1 0x2445143bd8012)) (q (w 0x101e0048a32878b 0xf2220ac0091491 0x244ed43c98012 0x10f600487b68877) (w 0xe321bec00906f9 0x2424a438d8012 0x55e0048156887f 0x236a146c0090519)))) (q (q (q (w 0x244f244418012 0x64e004819288ab 0x2aa2163c009058d 0x2456444598012) (w 0x2ee00480ba88b7 0x9e2085c0090215 0x2419342798012 0x61e0048186864f)) (q (w 0x176a004c00904d5 0x389c020826b8a92 0x289c3148c1e8083 0x1a4c3ca89d31252) (w 0x27c42b985a10d1e 0x221c14389e90d16 0x17c491843f1346 0x58428389991c32))) (q (q (w 0x27a44c284cd128a 0x389c4dc86870082 0x39a40a7802c850f 0x23c292899900be) (w 0x22c202fc0410d0e 0x17c4a2440d881a 0xddc1e8405f850e 0x17c43089e91372)) (q (w 0x854206405f8d1e 0xdde0f58094850f 0x9ae340826b13dd 0xb64714405f80be) (w 0x389c4cc894500be 0xad401b81be881b 0x11041fa8179012a 0x82c10c830b045e))))))) (q (q (q (q (q (q (w 0x6fe343840c806f 0x1d7c39e82310629 0x8be19e836d0262 0xe07580f90005) (w 0x1a144e382c1045d 0x1d741288a0f0006 0x386c1d3813115b6 0x25ac283868b13e2)) (q (w 0xdb402f804102c2 0x27bc43081ef067a 0x26e2001c1bf0d02 0x30444e9800304d6) (w 0x68c1f740038d1e 0xc1ac89988083 0x10cc14a40038d0e 0x121a02fc52509b2))) (q (q (w 0x70c02040eb808e 0xe82020c22503fa 0x15fc19b41318282 0x98c39783e8837f) (w 0x8be54e8e26844b 0x2a742048f1b13a5 0x120a118c0031356 0x644c2426b8032)) (q (w 0xc4f78483052b 0x27a44f789450462 0xaac03b423193e2 0xa4c3b286e304fa) (w 0x1e2437887ab0f52 0xc4d589dd1432 0x3742155c8370692 0x3ac408b8417047e)))) (q (q (q (w 0x45e6f9821302a6 0x45e08b80b30879 0xeec3b982ab1015 0x221c11886291cde) (w 0x2bc42bb87350af2 0x274c4f48837130a 0xc4d589ef153a 0x54e4b589dd13e2)) (q (w 0x9f4153811700ed 0x1f9c3f0876515e6 0x158c211834902a6 0x120c13880351252) (w 0x1cd42bc88870462 0x20dc4c28af10aee 0x27bc54e89d313d2 0x27744f880031356))) (q (q (w 0xcd201ac9c712d6 0x1e8c3bb87bb197a 0xd42e084c70f52 0x120c13884230c52) (w 0x27bc54e89d3130a 0xc4d589e913e2 0xc13540358d0a 0xa5201ac9ef006a)) (q (w 0x274c01a857515e2 0x27a44f78a9d0906 0x1a0400189ab13e2 0x24a421d8886806b) (w 0x1c3c5058285140e 0x2bdc3d087951f6a 0x108c0f484cd1626 0x274c13888611372))))) (q (q (q (q (w 0x2a7424185570812 0x27a44d589ef14be 0x26144a280350d4e 0x45e34088370006) (w 0x54e001822f1355 0x2fb208bc389022d 0x274c4c284231a72 0x20dc08b89290266)) (q (w 0x54c4f480031356 0xc4f784830032 0xd601a868d0d02 0xd408bc2f31371) (w 0xd600189ab0f8e 0xcfc405843b1251 0x26145aa8513099e 0x10244dc80031356))) (q (q (w 0x27c42ec8f648463 0x3bc0f482310ada 0x155c4dc88610a82 0xc4d580430812) (w 0x389c4a28035106e 0xc4d589d30846 0x54e2ed8153130a 0x389c105804306d1)) (q (w 0x24a41df8123006a 0x251441b81530266 0xd402b80031356 0x94a0a9c6871332) (w 0x2d5469b873508a6 0x27744b58e4f0842 0xa140b580650846 0x20dc0ee812d01de)))) (q (q (q (w 0x26ac0a988870ade 0x49c4cc838f0006 0x282c38787a70f2a 0x274c14e87910f1a) (w 0x54c443856f106e 0x8bc00189851356 0xd2077c0031356 0x26e2061c0ef0186)) (q (w 0x33e2061c0c30826 0x24a474081f50ada 0x261406186ed0266 0x30e00189ab106e) (w 0x3ed2077c15913dd 0x3ba036c06100da 0x30c43080030d02 0x26ac11789d31372))) (q (q (w 0xc4f781af0006 0x15c24140c38d02 0x389c06180350006 0x15e21b80bc806b) (w 0xfba05ecad513e1 0x80c1e3800d056a 0x3da061c6bb155e 0x2cec0ba843508da)) (q (w 0x54e10682f50b92 0x172475d825f02f1 0x80c10682f502a6 0x27a426680bc82a7) (w 0x2f64c280031356 0x30c4438d0902b9 0x26ac4f78035017a 0x25144f489850006)))))) (q (q (q (q (q (w 0x27c40618886817b 0x21820acc56d0ade 0x5ae2ab80c31d6e 0x172408084350059) (w 0x54e17a820d02a6 0x120c0a986270621 0x274c01a89ef02b2 0x27a400189ab0b8a)) (q (w 0x2b9c25a8ef8845f 0x8e40d1822f0463 0x165c10682f51d76 0x27c42e289d303a2) (w 0xd44f7848302d6 0x26144f480031356 0x5ae4a280bd1c52 0x5ac44381d91f11))) (q (q (w 0x2f400189ef0906 0x60c0888eba817b 0x2f2088c2031476 0xc4f784830032) (w 0x2184359880a817b 0x5ae3ca820f0432 0x72443081d91ec5 0x26ac4a28333110e)) (q (w 0x59a107c003006a 0x1e345aa87a7098a 0x24421084231a6e 0x2464d5896b130a) (w 0xe040b3c8991ecd 0x27c434489d30122 0x271c43081d9041e 0xb640e48159110e)))) (q (q (q (w 0x251401a820b0666 0x194c00184831356 0x2f64f780bd0086 0x4420ecc1c301ed) (w 0x2f2088c999147a 0x4dc05340bd8d02 0x30e4f780c3110e 0xfbc1f9800d0569)) (q (w 0x71429c8098841f 0x1a7c16b8647039a 0x12dc0e64099856a 0x2641f5864f0976) (w 0x68c1188153041e 0x80c241820d0472 0x31425e81788133 0x26471440c58616))) (q (q (w 0x17144e98137110e 0x26ac06189e913e2 0xd42cb812313de 0x5e204cc9850006) (w 0x26477441538736 0x26144f485c513a6 0x26ac01a80c313e2 0x3346ee40998006)) (q (w 0xdc09b880b1252 0x10c19981c9110e 0x25144f781590132 0x261401a80bd0246) (w 0xde34080031356 0xe746888a2702d5 0x1a4419d89e913a6 0x1f6c49480cf048e))))) (q (q (q (q (w 0x6044438101026e 0x4444f8808502fe 0x30c2418159147a 0xc4d589ef0e86) (w 0xd404784490246 0x2f44a280370d02 0x10e0d180ba806f 0x218204bc56d012d)) (q (w 0xc4d5809701de 0x25e34089f1006e 0x2c404cc10104f5 0x80418580d502f2) (w 0x168c16d880b097e 0x1d743ca83df008a 0x26144f8856d1a06 0xc2c04c81788163))) (q (q (w 0x1e54022880b0402 0xe7419d80cf1a06 0x51c34889d30162 0x386c2da88871332) (w 0x15b401b81ef06da 0xc4d5898513e2 0x26601a80971252 0x51c0fc8df302a5)) (q (w 0x386c44340b1821a 0x16d44cc80b10177 0xc4d589f1006e 0x218401a80971252) (w 0x15c7b340998132 0x1a043ed89ef019e 0x28f4042817f0202 0x23c22486871332)))) (q (q (q (w 0x24a401a81470132 0x27c401b80bb012e 0x35ac33387a080af 0x21635b8f670c8a) (w 0xf8c3b1879d05ed 0x15c04289e905ce 0x24a419e836d03de 0x2167138985006e)) (q (w 0xf7204bc3b71ecd 0x133404b839d16be 0x158c1b681ef13d2 0x214405803502d2) (w 0x24a419e81271332 0xc4d58985006e 0x2dc7d88748812f 0x154c7b3845b09c2))) (q (q (w 0x15c04b82410d6e 0x2144058201033e 0xc4d581271332 0x69a01ace27006a) (w 0x1a1438f8315004a 0xb8c36f872d01f2 0x391c09c83a3073e 0x282c05f8b0707c6)) (q (w 0x1e543b286e90e32 0x7bc26685a30f42 0x35aa012c33d06da 0x1adc7b38b11073a) (w 0xd401289e91c4e 0x7bc02b89dd12d6 0xcf4093899906da 0x26ac4c280371252)))))))) (q (q (q (q (q (q (q (w 0x9602b868d0006 0x94443803b014d 0xc4d5803700ae 0x942178860804b) (w 0x662ed80191c4e 0xfa404a820d1711 0x266400c8116804b 0xe00189ab024e)) (q (w 0x289c0c483231431 0x2a00cc6290f46 0x2a01ac54108fe 0x1eec332403789b6) (w 0x21c03d802c8077 0x2162628af680af 0x185404e86510cd5 0xca2043c2810606))) (q (q (w 0x19ec001409783d2 0xc841fb80968007 0x10c400e876e812f 0x26630389d4803b) (w 0x276431802910a5 0x682058c32d126d 0x266a05dc7c9144e 0x2c44d640118022)) (q (w 0x2f600681d88163 0x1ae03581f302e5 0x24b2061ca79135d 0x26b2066c91b0d16) (w 0x24da06ac9f30d16 0x26f2077c9490d16 0xeba07cc99f0d16 0x7742b985691c9e)))) (q (q (q (w 0x1bbc4dd41018c66 0x1c6038892a821b 0x1cd2088c44b128d 0x393c60a8c97090a) (w 0x8f2093c1ef022f 0x2c44cf41398aa6 0x51e008898c8163 0x54e4e5868b1341)) (q (w 0x5664d4868b13d9 0xda0b4c5e70015 0x3c4222403789ce 0x51e33c814681e3) (w 0x2c433c80290021 0xb344bb40b18dae 0x5e6184883e82d7 0x30c401680750099))) (q (q (w 0xfc2026c0370726 0x1a2c4c440758b1a 0x3c4ce418192ee 0x68633b81528313) (w 0x16340a081510059 0x150409c8411078a 0xb220a8c51d0a0a 0x15ec0df41a78e86)) (q (w 0x45e0f68116837f 0x520a8c55302a1 0xc18241c58006 0x24ac41f82ea8393) (w 0x46434988630d1e 0x72441c811d17de 0xc4d680d513c2 0x175c18f80fc839b))))) (q (q (q (q (w 0x20e40fa83d9076a 0xe9c0e689870392 0x766001844701aa 0xbac0ec811910c5) (w 0x20e4347880f13aa 0x3544d689e10392 0x26b439b8003039a 0xe9c50c8236839b)) (q (w 0x12ac0cb87c883b3 0x65e2838099130e 0x47434a8e9713d5 0x1a4404c819702f2) (w 0xed42b688ab00e2 0x141c0e4883907b2 0x35b42554197839a 0x1a2404c41ed8846))) (q (q (w 0xed40f6c1ed0407 0x141c0e4883907b2 0x261c0cb89f3039a 0x1a34038420f823a) (w 0x734283820f0433 0x2ba2107c19713e6 0x47c4c3822f842a 0x27ac1da85d30d2a)) (q (w 0x20e40e683d9041e 0x47e00184470392 0x2647ae8b35130d 0xf641da8447023e) (w 0x73410789eb0a0e 0x86400181c91072 0x734283819713e6 0x20c46078914823f)))) (q (q (q (w 0x1d3438780c70cbe 0x1a5407e87d30eca 0x5e20cbc3a703ce 0x65c39b41cd8d1e) (w 0x13c4318987039a 0x20e44d680d50a96 0x7241da89e112de 0x13e08f89bb07b2)) (q (w 0x3dc18e83830139 0x5c40ba80e703ce 0x107c22785c9193e 0xce437186271a76) (w 0x1f2419786950e96 0x234404c824306c6 0x141c08e82c1130e 0xed41d38a11088e))) (q (q (w 0x20e4027813307b2 0x1a520f3c0030392 0x174c107c6290fe6 0x261c3e48e168433) (w 0x86404c8f5d06c6 0xf641da81e713d6 0x72441c804f0a0e 0x261a04cc003088e)) (q (w 0xf641da811d03da 0x72441c804f0a0e 0x27208ec09913e6 0x1c3c50581db0a96) (w 0x1f4c3e487650e9a 0x27844b785d30d2a 0x27ac10185071376 0x20e404c89f3023a)))))) (q (q (q (q (q (w 0x47c1ec81c9076a 0x2a4204cc04f0a0e 0xc3c1ee85c3019e 0xb0c17e836101ce) (w 0x1a543e98765002e 0x264038869102f2 0x13c1ec83b50a0e 0x13e00181c91072)) (q (w 0xfa4028830f0635 0x111c160820b04c6 0x111c11740518006 0x3cc0ca40998006) (w 0x7a42668c150026 0x1f3c3df87d10f3a 0xc3c18c409d8c52 0xbec40681550326))) (q (q (w 0x37040d184bf09a2 0x160428d89870526 0x131c307411d8006 0x79417487551776) (w 0x1b74134873b0f5a 0x2ec08e87310dfa 0x222404e89bb146a 0x18a411584271a3e)) (q (w 0x25bc41c85ab0b72 0x73443180d513c2 0x289c3d187d30e1e 0x385c3e787bf0f92) (w 0x111c3d88099130e 0x251c02889eb135a 0x1cdc00181c9009e 0x1464d6868f13aa)))) (q (q (q (w 0x251c028850702b5 0x1cda027c003009e 0x20e40278275068e 0x10e40a2404f8392) (w 0x103c082851d042a 0x32342e040518006 0x1f843a687a5065e 0x1a3c41740998fce)) (q (w 0x1a2c41d881f0b1e 0x20d470b80291052 0x1cc408b8754813b 0x18a40798d1f1b82) (w 0x1f443ce87c9144e 0x2ee26687cf0f7e 0x111c0e289bf0139 0xa44148051104a))) (q (q (w 0x27600181c9009e 0x20a404e86931039 0x27602780290392 0x560018015009d) (w 0x1a3c3da820f12f9 0x1444c180290302 0x3544df893281ab 0x144223804f002a)) (q (w 0x76442f40d58006 0x1f2451383870aae 0x2152079c0290d2a 0x163c42c41058aae) (w 0x4142a5885f0d1e 0x289c1c3819701e6 0xfdc01486950f92 0x1a3c6e940f38642))))) (q (q (q (q (w 0xa459a8158820b 0x45c2a489bc822f 0x714082868b01e6 0x3ce04e80d5009e) (w 0x3a42b8872b0039 0x2ec60a8cff01da 0x212459e8013012e 0x13ec4a184cd0aae)) (q (w 0x1ddc19083f70052 0x26fc34a87d10f3a 0x14422385ab0212 0x41434a87cf0f7e) (w 0x3407b401d8006 0xc22388068177 0x13c0e2801d0a92 0x76079809d01aa))) (q (q (w 0x3cc00e89bf01dd 0xc223804f0052 0x9640398248803b 0x3dd206ac0030496) (w 0x211c16f812703fe 0xa6c2d185570cc6 0x1d9449383f7099a 0xc3e8879d0fa6)) (q (w 0x3bc2a4891c81df 0x249c70b8029019a 0x3344df8910819b 0x71434989170452) (w 0x724028801d01e2 0x760018447009e 0x111c27d822f02d5 0x336001804f003a)))) (q (q (q (w 0xa44d48b350cad 0x214c0f48b1281e3 0x1e7407880b11506 0x544d48e170fa2) (w 0x2740278029019a 0x170a00ac003003a 0x50200ec0fd1522 0x46c01681390a02)) (q (w 0x26fa04ec003020e 0x200c16140b18006 0x9bc078c003019b 0x3ce00a804f0392) (w 0x111c34989bf07a9 0xc027801501e6 0xd2c066844a81e7 0x13c014801501e6))) (q (q (w 0x27bc00ac00309f6 0x540e48836809f 0x111c07189e881e7 0x27418e40e38006) (w 0xd843f740fd8006 0xe9c1e7888701fa 0x46c17c40fd899a 0x24a422380fc820b)) (q (w 0x3cc07189450d26 0x540288985009e 0x26fc00a83d10006 0x28c0018447009e) (w 0x1f6a027c04f002a 0xe14083824b064e 0xbf4160819d056e 0x26142e289e90586))))))) (q (q (q (q (q (q (w 0x38e001844705fe 0x24a44f4836b14a5 0x38c4e986910e36 0xbfc4c2856d03ea) (w 0x20dc0518003088e 0x27bc02789ab0392 0xe1413c40f3802a 0xb0435b876b057a)) (q (w 0xcd207ec0030c22 0x14142008bed15ea 0xc17f8985099a 0x7d40998970822f) (w 0x45c07380a7023b 0x261407e89e9099a 0x14cc0ae800305fe 0x72441b82ff0b2e))) (q (q (w 0x27c44f7804f1356 0xc00a894501e6 0x3c400a89ef0146 0x2512078c01513de) (w 0x20dc078834305b2 0x3ce00a89ef0392 0x13c4d580e313dd 0x544f780a3002a)) (q (w 0x251444b8316809f 0x34c1a180f31ebe 0x3c43488929088e 0x544f781c9106e) (w 0x26fc4a240e38006 0x3f600189ef01e7 0x111c07e8343014d 0x3c44e9804f13e2)))) (q (q (q (w 0x540e480e3106e 0xd0c49440158006 0xc1c88828809f 0xfa410f8312814f) (w 0xd343218263044a 0x1a3c160820b0d92 0xc0e48051088e 0x540e482a880a3)) (q (w 0x3c651580f681c7 0x83406981770b65 0xc22380150d2e 0x254006829081fb) (w 0xc7068e0b062e 0x5208fc1bf022f 0x78c68441458cea 0x1fc6e84159826e))) (q (q (w 0x3dc06a802d082e 0x269451581fb010e 0xc16084470232 0xb546df806a80ff) (w 0x1ec2033c00300ce 0x101c18d40878006 0x356001851b0a32 0x2c92082c0030209)) (q (w 0x133c0358c59004e 0x221c03f880b1f6a 0xc841fb84fb0256 0x7d43e588610d4e) (w 0xbfc34789d3130a 0x46600180e3028a 0x1e743f38101110d 0x1d2c3a6837300fe))))) (q (q (q (q (w 0x9546d68cab1f6a 0xc841fb811902e2 0x274c17f898513ba 0x7d400a86a70d1e) (w 0x51443083a701c6 0x393c74441018006 0x23ec08ccbff07ba 0x1e8c51387630f42)) (q (w 0x1c2c386870f141e 0xc841fb81010e0a 0x7d41e683a713ba 0x544c2868f13a6) (w 0xc0a282ff01c6 0xb7437e80ae8203 0x31c62b884d0046 0x36ca011c7650df6))) (q (q (w 0x1de43f384570b76 0x1ac62c80270046 0x1fc4058fb5099e 0x13ec095812f110e) (w 0x1a9c4ee832107ee 0x1a3c4e981f5079a 0xbfc0718015130a 0xc080814510c2)) (q (w 0x114c03f83988047 0xbfc07189851f6a 0xc353868f028a 0x7d40118170804f) (w 0x2184080802701c6 0x63c08c4023828a 0x1c3c51387630f42 0x9e1e687050e1a)))) (q (q (q (w 0xdd41ed80ed01b9 0xe9c36680270046 0xfdc34b83d903ea 0x38c4c289dd0642) (w 0x1a9c34789d305fe 0xc0a289b9002a 0x309c21280928047 0xf0c00482cf1876)) (q (w 0x190c1f4825b0512 0x21c105822504c6 0x5841908023128a 0x51417f80e31372) (w 0x1a3c22382c1054a 0x90412440098006 0x8e00180611f6a 0x5144f4800907a1))) (q (q (w 0x1f9c1ae83ba8013 0x294450c86090ace 0x6c44e98341196e 0x1a3c26683b313ba) (w 0x5419083f7074e 0x7d417f89850012 0xc07181451372 0x89a013c14507a2)) (q (w 0x18cc50c865b0ace 0xc841fb862914a2 0x1efc1bc83d100d7 0x1e543cd87d9144e) (w 0x274c0f48d3d0f2e 0x21c34788610362 0x242668027128a 0x111c07180151372)))))) (q (q (q (q (q (w 0x51417f898513ba 0x180c34d40098006 0x1d7c3ec80150b62 0x111c16083a707ba) (w 0xdd4071816100ee 0x541908051128a 0x27a4004854b10c2 0xf4400181451356)) (q (w 0x37a013c1451356 0xdd407180fb0c52 0xf442a58861002a 0x9c0a289ab0012) (w 0x160408b80d480a3 0x146c091812b110e 0x160461d82fa80ff 0xe741d88887148e))) (q (q (w 0x27c403f83710b2e 0x251434789d30d16 0x146c082802700a2 0x111c07189ab0012) (w 0x26001814505fe 0x36c50180690e01 0xfdc2b78a0505a2 0x9e00181f50642)) (q (w 0x221c0368b4102e1 0x13ec4308543004e 0x26e44c2813303ea 0x2144858aa2804f) (w 0x934127802302e2 0x277419083f714c2 0x7d42108d3704aa 0x8e4c284230266)))) (q (q (q (w 0x1f6403182990d35 0xd9c3d087970eca 0x350422980e91a7a 0xc841fb81710b32) (w 0xdd409981f504aa 0x1a6c72781b480a3 0x1c3c48587d90f42 0xdd401180510e0e)) (q (w 0x1a244e98423004e 0xc841fb85ab13d2 0x34dc45589f113ba 0x4cc0fa80150842) (w 0xbfc4c280e30012 0x8e00181451372 0x1dc43ca8e4f14cd 0x274c21186e5179a))) (q (q (w 0x277419083f70362 0x27c40118689099a 0x13ec2d588ab03ea 0xbfc0048133130a) (w 0xc0a289b901c6 0x9e00187688047 0x190c1f48ecd04c5 0x111c01382c10416)) (q (w 0x24f40fb40518006 0x1f6418e817106c2 0x1e5c07380e90e1e 0x34dc21089710f42) (w 0x1444f484cd1626 0x2514043886103d2 0xfdc00a89b90046 0x26144ee84470642))))) (q (q (q (q (w 0x51417f80090266 0x145a011c00301c6 0xe741d389f10036 0x152c63e8caa8037) (w 0x152c03b40638266 0x5400d806300d3 0x38c0a2800902c2 0xcc4011401b8046)) (q (w 0xde43984063828a 0x215c3ec81cf1812 0x108c530824f00c6 0xfdc0d889d30856) (w 0xbfc4c289dd0642 0x51400d825513d2 0x38c0048133002a 0x189c33040638006))) (q (q (w 0x172438584d105ce 0x84c02981711016 0x6cc21a80d100c2 0x124c31188bb0546) (w 0x34c07e82670c06 0x5434b8063041a 0xbfc0998985088e 0x6c4f4800901c6)) (q (w 0x5840348003028a 0x6e01180e3028a 0x5c4153806106ed 0x9345e687050ee2) (w 0x6c44e9842314c2 0xc5a011c133130a 0x14e001844701fa 0x9340f582170129)))) (q (q (q (w 0x108c0f28a611016 0x14c0d889d30046 0x144013886113d2 0x2400d8945010e) (w 0x111c0a282ff130a 0x1f6a004c00301c6 0x1aa00dc105023e 0x202c1728a270f7e)) (q (w 0x115468a87950f36 0x7a412d84cd1626 0xc8434b89b90d96 0x18a4353886113ba) (w 0x6a011c00313d2 0x21c00a80230a36 0x27a40d88447004e 0x14c4e982ff130a))) (q (q (w 0xd1c1a1894500a2 0x5600180e30012 0xa9c0f582170049 0x4cc00c84230ee2) (w 0x111c01380151356 0xbfc4c289e90362 0x2514028805313a6 0x38c00483470686)) (q (w 0xd1c1e880158006 0x2c4a00cc0e30012 0x6643b8401b8a5e 0xdf40c38887054e) (w 0x108c00d89b90d82 0x61a00dc003130a 0x202c4dc80030d82 0x4cc00d81e503d2))))))))) (q (q (q (q (q (q (q (q (w 0x544f880191356 0x27a40d889d310c2 0x111c0288053010e 0xd0c17f8985128a) (w 0xc0718009068e 0x6140ab88e68013 0x25200ac0cf04c6 0xe3414888e7001a)) (q (w 0xc06782c3088e 0x240a28c108033 0xa9c6d88b6e8037 0xe740ab83a91016) (w 0x172c16089e9055e 0x9c1b087db002a 0x67400b84470586 0x6c4d5842301c6))) (q (q (w 0x1a444e982ff130a 0xc0a280091252 0x6401387da802b 0x24494819d088e) (w 0xc0a28015128a 0xb404183068013 0x24085855c802b 0xf0415480030b2e)) (q (w 0x13e200cc003038a 0x53423585190196 0xa1c00a805d07d2 0x1a3c10a808f06b6) (w 0x14940018447083a 0x96415b83168037 0x8e0018301030a 0x43c0c28175056d)))) (q (q (q (w 0x8c01680150106 0xba011c003083a 0x246442884cd068a 0x19e4012c975132e) (w 0x7bc45c40278012 0x21844c283a7099a 0x274c49489f113d2 0x8c2e5820d004e)) (q (w 0x111c1e08a7d0036 0xc2cb8019014e 0x6e00481aa8033 0x83401140198032) (w 0x29c3458018804f 0x21b200cc009036e 0xbe00180090056 0x2471b40518032))) (q (q (w 0x17612c818480a7 0x14600480511c6d 0x18e41b802b1289 0x66001801900a2) (w 0x14600481c5174d 0x29f42e582150049 0x2446787430046 0x14433a8003088e)) (q (w 0x9600c828b0032 0x64034c0090f8d 0xbc0294019804a 0xc00c80630032) (w 0x3c455899c8033 0x2642012c05b0cf2 0x214417585d30d1e 0xc416580f0805f))))) (q (q (q (q (w 0xdc5e180b7089a 0x156405981fb078a 0x23422385451242 0x158c01780318006) (w 0x16f460589750ffa 0x265c4c981f5166a 0x21dc33a899b074e 0x24007899d0ff2)) (q (w 0x16c33c80091316 0x584725802500a2 0xb0a012c0190012 0x3340b1402f8006) (w 0x122028c0030012 0x14449a40498006 0x9633c80250012 0xc2238967062d))) (q (q (w 0x1514024804c80a3 0x13600181fd134a 0x5ba029cd7313dd 0xb04029805b8012) (w 0x9400189e9088e 0x18e34589aa80a7 0x19fc00489990e86 0x1564613803080d7)) (q (w 0x16f4443880b0f82 0x26ac1a1865304ee 0x244cc83a71156 0x1e1c5104031928a) (w 0x3d40108c351a8e 0x5cc092812f0da6 0x861a181f50806 0x1c3c3b187a10de9)))) (q (q (q (w 0xd0c0fa80210e1a 0x8426183b28043 0xc44308eb30b7a 0x7d41a183a7181a) (w 0x244cc8161128a 0x99a010c44913ba 0x1e5c5318d470802 0x218408a880b0576)) (q (w 0x111c004899900a2 0xc72018c003042a 0x1ac4cc405181ce 0xc401089f10012) (w 0xfdc00c892900a6 0x252c1e84021804a 0x26142668929110e 0x26ac00c80530042))) (q (q (w 0x9400489990e86 0x2d9404d81308063 0xb6c07b80b505a6 0x2e1c1bd83e106aa) (w 0x7ec3a980bf04da 0x4945fe86df0166 0x13f4405806108a2 0x1f1459c816d0e72)) (q (w 0x58429a865313ba 0x67c4f784cd0b2e 0x3d43a189ab134a 0x1d9400481f51332) (w 0x1e5c53187a10e1e 0x26145f6879b0f7e 0xe5c01880510006 0x14c010892907ee)))))) (q (q (q (q (q (w 0x251422389ef0032 0x22da018c003004a 0x4943d086df0eca 0x2ce44b88bed00ca) (w 0xc44308eb3040e 0x5841fb894503ea 0x277400489990032 0x844c284cd1252)) (q (w 0x27bc4df8053004a 0x860018447004a 0x111c010834301e5 0x944f789290032) (w 0x944cc867f0006 0xe418e40198012 0xc5a010c0030012 0xc18d40258006))) (q (q (w 0xe600183188063 0x3fa028c0030639 0xc08340538006 0x1ae001811a80cb) (w 0xd42036c00306a5 0xc401407f8006 0x2360018394810b 0xa42049c0031535)) (q (w 0xc358409b8006 0x2ce00182b6815f 0x26d205ac0031349 0xc4db40b78006) (w 0x32e00189c2817f 0x279a066c003139d 0xc4e240d18006 0x35600183bc81a7)))) (q (q (q (w 0x284a06dc0031419 0xc51c40dd8006 0x3c600184d481c7 0x2a1a079c0030829) (w 0xc54140f58006 0x3f600183b881f7 0xc3207fc0031549 0xc1e041018006)) (q (w 0x41e001828c820b 0x2302085c0030275 0xc08941158006 0x45e00189668227) (w 0x1ad208cc0030831 0xc163411b8006 0x4960018446823f 0x8ea015c0030055))) (q (q (w 0xc00b41318006 0x4ee00183fe802f 0xbf20a2c0030839 0xc08741578006) (w 0x56e0018210821f 0x71a03ec00300f9 0xc0f8416b8006 0x5be00182ee82db)) (q (w 0x7520b9c0030459 0x2b0c00a40038006 0x5de0928145042a 0x54059830100b9) (w 0x5609281450042 0x4fc016805302f9 0x9a010c8ad01a2 0x642144027824a))))) (q (q (q (q (w 0x14e00c89b90012 0x7144f78009174d 0x2447f801b8036 0x1ff200dc01b13d2) (w 0xcbc6d781230436 0x1f9c3f1874d0f7e 0x1ed45d589751b02 0x148c329899102ee)) (q (w 0xd141d3801b00a6 0x4401380091332 0x4140298009104e 0x5dc41b40118cf2) (w 0x46c03c821a80bb 0x33943dd8daf1016 0x148c00a89850b96 0x1744e9801b0c52))) (q (q (w 0x25141d38027106e 0x4140038011106e 0x16c33a801180a6 0xa7c04c40118022) (w 0x174c11586791b02 0xe9c1a385070c52 0x14c0a3852111e2 0x4400c80090036)) (q (w 0x11340bd40158cea 0x2db440582db0412 0x154403b877d018e 0x9e0b08007128a) (w 0x27bc0038d811289 0x255c5b681de80b7 0x1d943a6877d0352 0x1c4a2805b0fce)))) (q (q (q (w 0x2b3c013405b93de 0x25141d3805b110e 0x274c33f89ef000e 0x2410a80151332) (w 0x4402981250036 0x6c1a3820e802b 0x2400c8146804f 0x6c32987b5004e)) (q (w 0x23c433a8011002a 0x28644e940278012 0x1c4a283a70036 0x16e013805313de) (w 0x218403b83d7116d 0x1e9460784270aa2 0x1f843b2874d0e1e 0xe9c1a1805b0fce))) (q (q (w 0xfdc4f78007128a 0x18a4008816113ba 0x9c4c281b113a6 0x19fc029801b002a) (w 0x1a3c00480271332 0x209c015806e800f 0xcaa008c0090b56 0xb6c126813703ae)) (q (w 0x5b41f4818510ee 0x56c04783a7119a 0x262c09286f30022 0x560048975042a) (w 0x25d400a812102c5 0x194c33c80091316 0x5600380530036 0x233a013c0091331))))))) (q (q (q (q (q (q (w 0x1c33f80538906 0x5600a80270012 0x9e05383471355 0x1a41a286790021) (w 0xd1c0344011804e 0x1c00a80270022 0x2400388148023 0x541398ba6802b)) (q (w 0x11ec00880190012 0x2662003c0070012 0x2433c80118312 0x18c4f84015800e) (w 0x16d400380150033 0x1e00380090022 0x246200ac18d01f1 0x1e00380090112))) (q (q (w 0x19e402940278d26 0x38c0a2802c80a7 0x9fc04a405b824a 0x38c02d81350602) (w 0x1c12b81250012 0x209c1da801c80b7 0x95c4cc85d300b6 0x39c01783610166)) (q (w 0x5c1ec801b02ae 0x2400386911322 0x6c122899a8037 0x24029401b8012) (w 0x6c33f801b004e 0x2405886f68037 0x76013801b024a 0x95c04a8129023d)))) (q (q (q (w 0x2449a809b001a 0x1c0ab802f024a 0x7447c40078036 0x60a003c0070012) (w 0x32444d9810f035a 0x74c28f811300be 0x19dc4434009800e 0x6e0038e1b10fa)) (q (w 0x212200ec00717c5 0x6c0018871121a 0x78400386490012 0x37e400385dd000e) (w 0x19dc4cc4003800e 0x1c00181648013 0x24ac3fc89ee8007 0x19d46e2401b9112))) (q (q (w 0x33ba017c007004f 0x2732029c0070ff2 0x14c4e6405b800e 0x21c202fc00700bb) (w 0x18e48889450ff2 0x17c4948277110d 0x1c6fc800300c6 0x147453d802c8007)) (q (w 0x36c648405f81ba 0x2bc28f81491aa6 0x30fc031c0070226 0x1a60038961000e) (w 0x2664037c063106d 0x104401e406980d2 0x80409f80a50262 0x840bf816b03f2))))) (q (q (q (q (w 0x14ac0478381051e 0x1c26540218226 0x17a01ec0691356 0x5442a9806500ea) (w 0x106a032c01d00bf 0x1f24513838705d6 0xcba034c0070d2a 0xe9c32f8a8101d6)) (q (w 0x1f9c63382b880eb 0xd9403a874d0672 0x7d406383dd052e 0x1c33b89c1074e) (w 0x3b40238ed280eb 0x303c540832f1b66 0x1d8c5078a27012e 0x27044bd80750eba))) (q (q (w 0x3d0406085b90cee 0x19400e855700d2 0xf546778007074e 0x37fa023c00707ee) (w 0x1a600389c700be 0x1d67278a2f0e61 0x2ff203bc0071b89 0x1cb41eb81710002)) (q (w 0x303c61e81ff046a 0x31c14b874d0e1e 0xe9c1a183dd06ca 0x49c61e81fe8003) (w 0xf7406380010f42 0x61d3834303ea 0x7fc2cf88f71885 0x25c0938e4f01da)))) (q (q (q (w 0x1f9c3f2874d0f3a 0x277409e88610002 0x31c03b8069130a 0xe9c1a181f507ba) (w 0x1e62e880de8003 0x393c07683fd0381 0x2182044c79d012e 0x1c246078089027a)) (q (w 0x1d743b08763141e 0x1a44c280770002 0x24a44ee83a70686 0xf40fa83f7008e) (w 0x177400381650006 0x3a40444001800e 0x19dc4a24003812e 0x1c000803d9276))) (q (q (w 0xb2000c0071bf2 0xc2023c0ff01a6 0x203bc06b0262 0x2cc02340018d26) (w 0xcec04bc257019e 0x177203ec07d0792 0x213a000c0070002 0x37448b887513ea)) (q (w 0x50c01c802d06c2 0x44c1788123029a 0xe204cc0630a3e 0xafa04dc17d035a) (w 0x50c01c802d035a 0x147c089809b029a 0x2641a289168137 0x5340a1802d01ba)))))) (q (q (q (q (q (w 0x147c031809b05e2 0xd1467740998226 0x2f6404c84cd058a 0x5340a1802d01ba) (w 0x18c04d82ad05e2 0x1c32981130a3e 0x2640038c3e8133 0x19452140998002)) (q (w 0x14e029805b000e 0x3bc4958c5700e9 0xb8c16f838703b2 0x198c3b28a270f3a) (w 0x33fc3e987c90fa2 0x14c70b84cd0bbe 0x2640b081f507aa 0x14e00083f70ca6))) (q (q (w 0x5340a18c5b0061 0x44c04d806305e2 0xc670c8837015e 0xd5c0dd84a70859) (w 0x22d43f3874d0e3a 0x9c43148d1101b2 0xe9c4e389dd13a6 0x19f400d405b800e)) (q (w 0x16c10e83cb184a 0x271c4c2851d16da 0x31c171877d1016 0x1d7457c836103ea) (w 0x4ac1a185731906 0x6e00388871252 0x221c00d84cd079d 0x49a00dc929074e)))) (q (q (q (w 0x7d445b826513fa 0x303c044405b8686 0x1d843b18a0f0e12 0x4bc3a340638eba) (w 0xb7c093805b0f32 0xe9c03180c7116e 0x37fa02dc34303ea 0x261402d88610aae)) (q (w 0x271c018801b00d2 0x1b3c029892913ba 0x41fb86a70ca6 0x17740038165000e) (w 0x60038df9000e 0x1a4c00080070079 0x19e4000c0070bba 0x168c52783ac8037))) (q (q (w 0x400d8c328063 0x68c1f54001800e 0x4e200dc11703fa 0x146401c850307f2) (w 0x21407f845900ae 0x4ec04a403d81ba 0x8841f540538386 0x140c07b8035001a)) (q (w 0x14c015803906be 0x374016803d00b2 0x3fc2a0819b00ae 0xfb2006c05f010a) (w 0xd6042820b0d8a 0x2c401a813b0345 0x146098805080b7 0x3fc080805f805a))))) (q (q (q (q (w 0xf6433b817280c7 0x1a4c02e4069800e 0x82c00d405d800e 0x21c020813b0d96) (w 0x892020c0cd10c6 0x17d41e181a30276 0x1fac0f5810307d6 0xf6401f8067173a)) (q (w 0x1f4c387884f07ee 0x19e00380c10d2a 0x16c033810b00bd 0x33407f804101f6) (w 0x127c05540418d26 0x1a3c4be4067952e 0x260c5ec803f00ce 0x14201fc00712f6))) (q (q (w 0x4c01f802d00d6 0x1efc08480031306 0x1c3c3d18a270f3a 0x1f4c3e487d10f9e) (w 0x16c07f8bd90d2a 0x1040f4801d010a 0xfdc353834700ca 0x4034805d0d26)) (q (w 0x1c3498cef000e 0x4e08c805e8007 0x19d4003800312c1 0x5a2001c0071bea) (w 0x82c36285590a8a 0x14c05d8080803b 0x7402b8013086a 0x87404280b50092)))) (q (q (q (w 0x9609d8024803b 0x2c09884d91df9 0x15642a283e9078a 0x3d402b820b0702) (w 0x19e4001400b800e 0x378a001c0070996 0xfe001802d800e 0x16844e988170f29)) (q (w 0xf940408a8d043a 0xe74042819107ce 0x31ea020c00713d2 0x15cc20284cf00f2) (w 0x26140e8880b1f6a 0x2c08388bf110e 0x26e44e386c500b6 0x2664042802b106e))) (q (q (w 0x202a005c00701f6 0x7740f98887009a 0x35c2026c02b106e 0x2a425f880b03d6) (w 0x1e740dd895b1a9e 0x1abc3f387e50e3a 0xac41b812b0762 0x7452889d280a3)) (q (w 0x134028888701ae 0x27a43498929177e 0x21407a8013000a 0x31ec0308050803b) (w 0x1334015883703ba 0x28409d82b0809b 0x50405e82a10036 0x13444380490a8a)))))))) (q (q (q (q (q (w 0x261429a84051e0e 0x26e44e3802b003a 0x3ec34989291332 0x3d4005801313d2) (w 0x10a00dc007010a 0x221c0fe8155004a 0x1400d85630ae6 0x26ac4dc800b0026)) (q (w 0x407a80850006 0x138444e4005807e 0x1cc09c85530a82 0x21434980470506) (w 0xfec02d80350416 0x1a9c02d81070442 0x2e003802b138e 0xa0c02c80550081))) (q (q (w 0x154c03d800d007a 0x21840f486a70a3a 0x11c4dc85730016 0x1a4c0158837010a) (w 0x133449c400d910e 0x24a41d8800d130a 0x27a401588370d26 0x26e444385730016)) (q (w 0x2e00389c707f6 0xfec042809d0071 0xfc4d589c70016 0x1c00180050002) (w 0x271c2f082328003 0x4dc7b14003800e 0x3ec43081ef110e 0x160008029128a)))) (q (q (q (w 0x6945bf80b300c5 0x12fc405804b0402 0x340c3ca85a3008a 0x7bc0028021130a) (w 0x3ec0148861128a 0x20dc000856d0226 0x4143a180090052 0xc33e80010006)) (q (w 0x1ca411940058002 0x16000800513d2 0x251433e86790221 0x141c0028a231276) (w 0x3f2002c0070002 0x110a004c0e50166 0xb842e487af093a 0x296c15981750c7a))) (q (q (w 0xd8405980311b6a 0x202c0318985099e 0x240258301011e 0x274c0f783a706fe) (w 0x3ec0148861128a 0x4002856d0a0e 0x260038164800b 0x240148005106d)) (q (w 0x160008743020a 0x414002872913d1 0x4001867d0002 0x141c4558110800b) (w 0x7d4605400b8e86 0x362b68945074e 0x1400686750015 0x1c07040058002))))) (q (q (q (q (w 0x49c3a7400b820a 0xe2c681806d0f2a 0xbc44e983ab147a 0xd8403e8691110e) (w 0x5bc07e8861117a 0x24c49480f1002e 0x27744a288371332 0x15b408287430016)) (q (w 0xbc41080050002 0x36003887e8017 0x384009c00717c1 0x4b47b1401b800e) (w 0x7d403e801d910e 0x42838483128a 0x841e9801e8043 0x1dc4a281f50ada))) (q (q (w 0x24a400085070906 0x2c002801b13de 0x371433a80058002 0x251a002c007000a) (w 0x20da005c9450052 0x20144f7401b834e 0x4e00989ee8043 0x72012c0711251)) (q (w 0x27a4430805b03d2 0x141c010802901f6 0x27a200ec02b0036 0x7400240318dd6) (w 0x1600380270002 0x143e3800712c1 0x62c52540058002 0x221c0dd81b9015a)))) (q (w 0x1b5404f880b022a 0x1c743d287bf0296 0x93c3f387e10fc6 0x18a47168d1104a2) (w 0xfdc329856d0b9a 0x7bc4ee83a70642 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033426006),(1,6711599128),(2,123153826054241),(3,229),(4,1736788),(5,959372282068394048),(6,14295179351),(7,17114497145),(8,14228111444),(9,2064508),(10,15033417824),(11,12281454625),(12,8456699990),(13,83571205922840),(14,161644366335534220363511289074182348751535605876498454),(15,226505905651744),(16,138552827977852),(17,1139538261288714393),(18,117659959001142),(19,1867901),(20,139102516093015),(21,1581209),(22,2064504),(23,125),(24,131949717749847),(26,139104395731134),(27,119860794826897),(29,15200626082875171274800),(35,14295728262),(37,9335011852140034465879),(39,819721107241639961),(55,968391028544307224),(63,1405189058732695606),(65,10268778629),(66,16980123837),(69,4219246330294658315468693994274948),(70,16980091053),(71,13490135177),(72,291314939340098697144733657227126095740950),(73,84122639728724),(75,139102516600999),(81,139102516084832),(89,16980091054),(91,1153060608935755964),(95,16980123796),(97,963839597006733376),(98,2676394352219188243344921554520417710950719608),(100,263423248625114337890618327133942461278082224122667014),(101,140204713058477),(106,1148557009375207615),(121,9408979020803646677140),(125,16980287645),(126,14295728281),(130,16912449560),(134,1008874494372872279),(137,14295441557),(142,240186664709712208074304069652),(152,1351813),(156,16980287694),(159,87421443301508),(167,117111478493317),(169,125352782102614),(172,279805582297411222432221945887),(174,17113743462),(175,963870386419851397),(178,15302557780),(179,5192928284428313638691743215255672),(208,125352782274646),(215,139103322161272),(222,314470925711982431899725783072),(229,314466089639597932580322852884),(270,15638257865),(288,16174686353),(302,11879702673),(304,711654509541597217),(336,131956026753228),(361,6457081089159628685448),(374,1071984270166794375),(376,554662426678370931948009996436),(439,38387564200849228427616281),(448,16175145161),(485,70126220906301878401376392),(500,127555161325704),(507,1491011),(509,14228062309),(513,84627205701971148200394772),(528,3579060206902842753046),(533,3837386685925652897799),(557,9445881516149313994911),(577,139102583947384),(705,70125556787483128968192145),(770,279807395833728110513388732462),(820,125352446558295),(900,3449113),(929,8322211925),(936,3350841),(974,3514721),(977,3383655),(1021,1139536064412590180),(1061,29319661138377549862395929),(1087,125358620745815),(1115,8194885795656482901272291365355549),(1150,869295344537821319),(1153,15302557821),(1159,314470926228504788307146055712),(1200,15302557817),(1212,4685968444013389520921),(1296,3568273057008844520987282489614879135558271005),(1311,977347095474798616),(1318,34155954870289456265691158),(1320,38387564200849228897583136),(1327,1157494381789249600),(1385,34155733495849772466307094),(1394,38387453493357689371549721),(1455,176478126473248),(1457,13208332683068834390054),(1529,12281905254),(1536,123314603042287727034376258),(1540,14942159953224739758086),(1561,15301804117),(1625,38386973832963681350451225),(1675,139653278580857),(1691,436899197472735254),(1724,1148540514217484408),(1856,12281954424),(1865,1860056472676524126),(1885,716156463525953656),(1971,139102516789368),(1998,139096274690076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719956 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xf2c2c1840b0541 0x4c475d8223006e 0x744e9821d0046 0x23c0c1817f0246) (w 0xc843a18985147e 0x6c08980030016 0x218400286530a82 0x4082802901f6)) (q (w 0x3ec43081ef037a 0x142b681050052 0x2b92001c0010016 0x15b40fa8cb3121e) (w 0xc1d380050002 0x1d0c0b280010016 0x2722001c0070002 0x7600389c70ff6))) (q (q (w 0x5c2b68e93003d 0x14009802917e6 0x141c00180250016 0x43a181650002) (w 0x25e2001c02f000e 0x2e10e82ed0c4e 0x274c0058ad31309 0x11c2b6813306de)) (q (w 0x3ec43081e9010a 0x1d44600400b8052 0x34dc0e58a5100fe 0x221c348812d13a6) (w 0x25c05f88fd01ce 0x21840f4800b004a 0x3ec023896b13ba 0x6c01080850052)))) (q (q (q (w 0x14000856d0a0e 0x9c001802b07b2 0x1d0c0044003800e 0xc48180030002) (w 0x21405b4003800e 0x408689b8800b 0xc4d8867d0006 0x25842a48001800e)) (q (w 0x1c4e48007138e 0x20c09f40038cea 0x271a004c17d0306 0x19dc001c0070006) (w 0x27bc2a483fa8017 0x6000800b0006 0x6000867d0005 0x81429481130011))) (q (q (w 0x261a7804e8007 0x54a005c6770039 0x400389c70cd2 0x19dc00080188027) (w 0x9040b340178026 0x23c29581830446 0x9842b780910702 0x4dc07d86b7002a)) (q (w 0x24c4f88887035e 0x6c0148031004a 0x4c1ec80170a0e 0x6600084fb020a) (w 0x22a00ec6770025 0x3d9c23884db0172 0x3f4059808d04ba 0x60c178822302be))))) (q (q (q (q (w 0x5644c28a3f011e 0x24c28383d9002a 0x5c014888709f6 0x942a4800101f6) (w 0x6400b85070036 0x1bc4d54019820a 0x154c6bc401f803a 0x8600089f101e6)) (q (w 0x14ac0bf814f1d75 0x8e27d8093011e 0xb4c1f480331d75 0x202c100804b018a) (w 0x3ec00182db05ce 0x8c27d80930042 0x13345af40278052 0x1e8c302803a8057))) (q (q (w 0xe7c5b184211a6e 0xf8c1ef8323064a 0x2cc15980270056 0x17d426680fd06c2) (w 0xc42e68023130a 0x5443081ef0042 0x94049800301f6 0x7c283801b0052)) (q (w 0xfdc2dc84fb0032 0x400381050026 0x4c34180108007 0x4e2001c0010006) (w 0x5635b80cb08b6 0x26e200cc3a51095 0x544438019035e 0x4283848313e2)))) (q (q (q (w 0x5c7ce89ee802b 0x132408e4019803a 0x7d445b8a211812 0x1e7406484028037) (w 0x6c3b087630e12 0x293421580191a6e 0x4cc4ee83f703ea 0x27bc00a80310b9a)) (q (w 0xc004801d1252 0x120c0518013002e 0x744f780170a0e 0x2a001c0130cfa) (w 0x2633a80030d26 0x40048e810005 0x1c00081a08007 0x27c4001815c8013))) (q (q (w 0x27c2001c001003a 0x2e00380011a2e 0x4e345887f0185 0x251452f800513dd) (w 0x19f400080070006 0xc0094005938e 0x4e00380010016 0x27a401680d50069)) (q (w 0x2c0018013128a 0x4400680088007 0xc32980050002 0x600080070022) (w 0x427d800f1865 0x70016 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h20 h44 h58 h64 h92 h110 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3910,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z180,Z3975,Z180,Z180⟩,(R u85 Z1060 85),(R u101 Z1901 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,Z1223,(R u110 Z2156 110),Z3417⟩,⟨⟨(R Z616 u92 92),Z4109,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1530,Z2415,Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,Z825,Z1770,Z2802⟩,⟨⟨Z293,Z3992,Z293,Z293⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u110 Z3200 110)⟩,⟨⟨Z510,Z4058,Z510,Z510⟩,Z1341,Z2254,Z3500⟩,⟨⟨Z692,Z4125,Z692,Z692⟩,Z1557,(R (R Z2459 u46 46) u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,Z926,Z1812,Z2841⟩,⟨⟨(R Z349 u69 69),Z4010,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1143 21),Z2016,Z3300⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,Z1398,(R u110 Z2361 110),Z3569⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,Z1586,(R (R Z2615 u49 49) u59 59),Z3830⟩⟩,⟨⟨⟨Z141,(R Z3958 u124 124),Z141,Z141⟩,Z984,Z1864,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4026 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1196,Z2047,Z3327⟩,⟨⟨Z565,Z4090,Z565,Z565⟩,Z1500,(R u110 Z2381 110),Z3616⟩,⟨⟨Z786,Z4158,Z786,Z786⟩,(R Z1631 u64 64),Z2674,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,Z812,Z1737,Z2767⟩,⟨⟨Z184,Z3979,Z184,Z184⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z496,Z4046,Z496,Z496⟩,Z1227,Z2188,Z3434⟩,⟨⟨Z621,Z4113,Z621,Z621⟩,Z1538,Z2421,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3930,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z836 1) 21),Z1782,Z2811⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z3231⟩,⟨⟨Z517,(R Z4062 u124 124),Z517,Z517⟩,Z1358,Z2262,Z3517⟩,⟨⟨Z702,Z4129,Z702,Z702⟩,Z1562,Z2486,Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3946,(R u1 Z103 1),(R u1 Z103 1)⟩,Z932,Z1818,Z2852⟩,⟨⟨Z391,Z4014,Z391,Z391⟩,(R u85 Z1157 85),Z2025,Z3310⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,Z1406,(R u110 Z2367 110),Z3577⟩,⟨⟨Z773,Z4146,Z773,Z773⟩,Z1591,(R Z2643 u113 113),Z3858⟩⟩,⟨⟨⟨Z156,Z3962,Z156,Z156⟩,Z1022,Z1868,Z2906⟩,⟨⟨Z460,(R Z4030 u20 20),Z460,Z460⟩,(R Z1203 u20 20),Z2052,Z3339⟩,⟨⟨Z586,Z4096,Z586,Z586⟩,Z1506,Z2386,Z3632⟩,⟨⟨Z790,(R Z4162 u124 124),Z790,Z790⟩,Z1646,Z2680,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3918,(R u65 Z27 65),(R u65 Z27 65)⟩,Z816,Z1753,Z2790⟩,⟨⟨Z188,Z3983,Z188,Z188⟩,(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1936 101) 110),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z500,Z4050,Z500,Z500⟩,Z1232,(R (R Z2195 u44 44) u59 59),Z3451⟩,⟨⟨Z648,Z4117,Z648,Z648⟩,Z1542,Z2429,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,Z883,Z1791,Z2815⟩,⟨⟨Z331,Z4000,Z331,Z331⟩,Z1128,(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R (R Z1365 u25 25) u59 59),(R Z2272 u124 124),Z3524⟩,⟨⟨(R u110 Z717 110),Z4133,(R u110 Z717 110),(R u110 Z717 110)⟩,Z1572,(R (R Z2589 u113 113) u122 122),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R u65 Z117 65),(R u65 Z117 65)⟩,Z956,Z1834,Z2858⟩,⟨⟨Z402,(R Z4018 u20 20),Z402,Z402⟩,(R u85 Z1168 85),Z2030,(R Z3316 u124 124)⟩,⟨⟨Z551,Z4082,Z551,Z551⟩,(R Z1416 u20 20),(R u110 Z2371 110),Z3587⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,Z1598,Z2650,Z3863⟩⟩,⟨⟨⟨Z172,Z3966,Z172,Z172⟩,(R Z1036 u92 92),(R u101 Z1889 101),Z2910⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,Z1215,Z2056,Z3353⟩,⟨⟨(R Z590 u44 44),Z4100,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1514,Z2390,Z3652⟩,⟨⟨Z794,(R Z4166 u124 124),Z794,Z794⟩,Z1656,Z2689,Z3899⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3922 u20 20),Z35,Z35⟩,Z820,Z1760,Z2794⟩,⟨⟨(R Z270 u5 5),Z3987,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u110 (R u101 Z1940 101) 110),(R u58 Z3176 58)⟩,⟨⟨Z504,Z4054,Z504,Z504⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2218 u105 105),Z3458⟩,⟨⟨Z660,(R Z4121 u124 124),Z660,Z660⟩,Z1546,Z2444,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,Z922,Z1800,Z2830⟩,⟨⟨Z336,Z4004,Z336,Z336⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3293⟩,⟨⟨Z532,Z4070,Z532,Z532⟩,(R u123 Z1387 123),(R u101 Z2317 101),Z3545⟩,⟨⟨Z747,(R Z4138 u124 124),Z747,Z747⟩,Z1582,Z2594,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3954,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,(R Z1842 u44 44),Z2869⟩,⟨⟨(R u1 Z408 1),(R Z4022 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1180,Z2043,Z3321⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,(R u21 Z1461 21),(R u110 Z2375 110),Z3612⟩,⟨⟨Z781,Z4154,Z781,Z781⟩,Z1606,Z2658,Z3874⟩⟩,⟨⟨⟨Z176,Z3971,Z176,Z176⟩,(R Z1040 u92 92),(R u101 Z1894 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z476,Z4038,Z476,Z476⟩,Z1219,Z2061,Z3388⟩,⟨⟨(R Z612 u92 92),Z4105,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1520,Z2401,Z3660⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2700,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z809,Z1723,Z2753⟩,⟨⟨Z181,Z3976,Z181,Z181⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z491,Z4043,Z491,Z491⟩,Z1224,(R u110 Z2161 110),Z3427⟩,⟨⟨(R Z617 u92 92),Z4110,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1532,Z2416,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3927,(R u1 Z40 1),(R u1 Z40 1)⟩,Z827,Z1773,Z2803⟩,⟨⟨(R Z296 u69 69),Z3993,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u110 Z3204 110)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,Z1346,Z2256,Z3501⟩,⟨⟨(R Z694 u46 46),Z4126,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1558,(R (R Z2460 u44 44) u64 64),Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3943 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z927,Z1813,Z2842⟩,⟨⟨(R Z350 u69 69),(R Z4011 u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1144 21),Z2019,Z3304⟩,⟨⟨Z542,Z4075,Z542,Z542⟩,Z1400,(R u110 Z2362 110),Z3570⟩,⟨⟨Z766,Z4143,Z766,Z766⟩,Z1587,(R (R Z2616 u49 49) u59 59),Z3831⟩⟩,⟨⟨⟨Z146,Z3959,Z146,Z146⟩,Z985,Z1865,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4027 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,Z2048,Z3328⟩,⟨⟨Z566,Z4092,Z566,Z566⟩,Z1501,Z2382,Z3618⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,(R Z1632 u64 64),Z2676,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3915 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z813,Z1749,Z2768⟩,⟨⟨Z185,Z3980,Z185,Z185⟩,(R u85 Z1068 85),(R u110 (R u101 Z1933 101) 110),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z497,(R Z4047 u124 124),Z497,Z497⟩,Z1228,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3436⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,Z1539,Z2424,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z842 1) 21),Z1785,Z2812⟩,⟨⟨(R Z322 u5 5),Z3997,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,(R Z1362 u25 25),Z2264,Z3519⟩,⟨⟨(R u110 Z706 110),(R Z4130 u124 124),(R u110 Z706 110),(R u110 Z706 110)⟩,Z1563,Z2541,Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3947,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,Z1824,Z2854⟩,⟨⟨Z399,Z4015,Z399,Z399⟩,(R u85 Z1159 85),Z2026,(R Z3311 u124 124)⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,Z1407,(R u110 Z2368 110),Z3578⟩,⟨⟨Z774,Z4147,Z774,Z774⟩,Z1592,Z2647,Z3860⟩⟩,⟨⟨⟨Z159,(R Z3963 u20 20),Z159,Z159⟩,Z1027,Z1869,Z2907⟩,⟨⟨Z465,(R (R Z4031 u20 20) u124 124),Z465,Z465⟩,(R Z1205 u20 20),Z2053,Z3341⟩,⟨⟨(R Z587 u44 44),(R Z4097 u124 124),(R Z587 u44 44),(R Z587 u44 44)⟩,Z1511,Z2387,Z3635⟩,⟨⟨Z791,Z4163,Z791,Z791⟩,(R Z1653 u92 92),Z2683,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z817,Z1754,Z2791⟩,⟨⟨Z189,Z3984,Z189,Z189⟩,Z1076,(R u101 Z1937 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z501,Z4051,Z501,Z501⟩,Z1288,(R (R Z2196 u41 41) u59 59),Z3452⟩,⟨⟨Z650,Z4118,Z650,Z650⟩,Z1543,Z2430,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z906 u20 20),Z1796,Z2823⟩,⟨⟨Z333,Z4001,Z333,Z333⟩,Z1129,(R u101 Z1996 101),Z3247⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,(R Z1366 u59 59),(R Z2274 u124 124),Z3525⟩,⟨⟨Z718,Z4134,Z718,Z718⟩,Z1573,(R (R Z2591 u113 113) u122 122),Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3951,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z957 u20 20),Z1837,Z2859⟩,⟨⟨Z403,(R Z4019 u20 20),Z403,Z403⟩,(R u85 Z1169 85),Z2031,Z3317⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,(R Z1418 u20 20),(R u110 Z2372 110),Z3601⟩,⟨⟨Z778,(R Z4151 u124 124),Z778,Z778⟩,Z1599,Z2652,Z3864⟩⟩,⟨⟨⟨Z173,Z3968,Z173,Z173⟩,(R Z1037 u92 92),(R u101 Z1890 101),Z2911⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,Z1216,Z2057,Z3359⟩,⟨⟨(R Z591 u44 44),Z4102,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1515,Z2392,Z3654⟩,⟨⟨Z795,Z4167,Z795,Z795⟩,(R Z1657 u92 92),Z2692,(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,Z821,Z1761,Z2796⟩,⟨⟨Z284,Z3988,Z284,Z284⟩,(R u21 Z1085 21),(R u101 Z1941 101),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z505,Z4055,Z505,Z505⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2250,Z3465⟩,⟨⟨(R Z666 u69 69),Z4122,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1550,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z923,Z1801,Z2838⟩,⟨⟨Z343,Z4006,Z343,Z343⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3294⟩,⟨⟨Z534,Z4071,Z534,Z534⟩,(R (R Z1388 u89 89) u92 92),(R u110 Z2356 110),Z3546⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1583,Z2600,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3955,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,(R Z1843 u44 44),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4023 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1182,Z2044,Z3322⟩,⟨⟨Z560,Z4087,Z560,Z560⟩,(R u85 Z1475 85),(R u110 Z2377 110),Z3613⟩,⟨⟨Z783,Z4155,Z783,Z783⟩,(R Z1628 u64 64),Z2659,Z3875⟩⟩,⟨⟨⟨Z177,Z3972,Z177,Z177⟩,(R Z1041 u92 92),(R u101 Z1895 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,Z1220,Z2117,Z3399⟩,⟨⟨Z613,Z4106,Z613,Z613⟩,Z1525,Z2409,Z3661⟩,⟨Z805,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,Z810,Z1726,Z2765⟩,⟨⟨Z182,Z3977,Z182,Z182⟩,(R u85 Z1064 85),Z1905,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z492,Z4044,Z492,Z492⟩,Z1225,(R (R Z2167 u105 105) u122 122),Z3432⟩,⟨⟨Z618,(R Z4111 u124 124),Z618,Z618⟩,Z1533,Z2417,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3928,(R u1 Z41 1),(R u1 Z41 1)⟩,Z829,Z1774,Z2804⟩,⟨⟨(R Z297 u69 69),Z3994,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,Z1347,Z2258,Z3505⟩,⟨⟨(R Z695 u46 46),Z4127,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1559,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,Z929,Z1814,Z2850⟩,⟨⟨Z353,(R Z4012 u124 124),Z353,Z353⟩,Z1154,Z2022,Z3305⟩,⟨⟨Z543,(R Z4076 u124 124),Z543,Z543⟩,Z1401,(R u110 Z2365 110),Z3572⟩,⟨⟨Z771,Z4144,Z771,Z771⟩,Z1588,(R (R Z2618 u49 49) u59 59),Z3832⟩⟩,⟨⟨⟨Z150,Z3960,Z150,Z150⟩,Z988,Z1866,(R Z2885 u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4028 u20 20),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1198,Z2049,Z3333⟩,⟨⟨Z567,Z4094,Z567,Z567⟩,Z1503,Z2383,Z3619⟩,⟨⟨Z788,Z4160,Z788,Z788⟩,Z1641,Z2677,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,Z1750,Z2776⟩,⟨⟨Z186,(R Z3981 u20 20),Z186,Z186⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z498,Z4048,Z498,Z498⟩,Z1230,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3437⟩,⟨⟨Z645,Z4115,Z645,Z645⟩,Z1540,Z2426,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z862 65) 85),Z1787,Z2813⟩,⟨⟨(R Z323 u5 5),Z3998,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,(R (R Z1363 u25 25) u59 59),Z2267,Z3521⟩,⟨⟨(R u110 Z713 110),Z4131,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1566,Z2579,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3948,(R u65 Z115 65),(R u65 Z115 65)⟩,Z936,Z1825,Z2855⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,(R u85 Z1166 85),Z2028,(R Z3313 u124 124)⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,Z1410,(R u110 Z2369 110),Z3579⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,Z1595,Z2648,Z3861⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3964,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1028,Z1870,Z2908⟩,⟨⟨Z470,(R Z4032 u20 20),Z470,Z470⟩,Z1213,Z2054,Z3351⟩,⟨⟨(R Z588 u44 44),(R Z4098 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1512,Z2388,Z3645⟩,⟨⟨Z792,Z4164,Z792,Z792⟩,(R Z1654 u92 92),Z2685,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z818,Z1755,Z2792⟩,⟨⟨Z261,Z3985,Z261,Z261⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,(R Z1309 u25 25),(R u123 Z2204 123),Z3454⟩,⟨⟨Z656,Z4119,Z656,Z656⟩,Z1544,Z2432,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,Z920,Z1797,Z2824⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R Z3261 u125 125)⟩,⟨⟨Z528,Z4068,Z528,Z528⟩,(R (R Z1367 u25 25) u59 59),(R Z2275 u124 124),Z3540⟩,⟨⟨Z724,Z4136,Z724,Z724⟩,Z1577,(R (R Z2592 u113 113) u122 122),Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3952,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z959 u20 20),(R Z1839 u44 44),Z2865⟩,⟨⟨Z404,(R Z4020 u20 20),Z404,Z404⟩,(R u85 Z1170 85),Z2033,Z3318⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,Z1447,(R u110 Z2373 110),Z3602⟩,⟨⟨Z779,Z4152,Z779,Z779⟩,Z1601,Z2653,Z3866⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,Z1038,(R u101 Z1891 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z474,Z4036,Z474,Z474⟩,Z1217,Z2058,Z3372⟩,⟨⟨Z592,Z4103,Z592,Z592⟩,Z1516,Z2394,Z3656⟩,⟨Z796,(R Z1658 u92 92),(R Z2694 u124 124),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z822,Z1763,Z2797⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,(R u85 Z1103 85),Z1958,(R u110 Z3198 110)⟩,⟨⟨Z506,Z4056,Z506,Z506⟩,(R (R Z1339 u89 89) u122 122),Z2251,Z3467⟩,⟨⟨(R Z669 u69 69),Z4123,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1553,(R (R Z2457 u44 44) u46 46),Z3762⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,Z924,Z1809,Z2839⟩,⟨⟨Z344,Z4008,Z344,Z344⟩,(R u21 Z1141 21),Z2009,Z3298⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,Z1395,(R u110 Z2358 110),Z3564⟩,⟨⟨Z757,Z4140,Z757,Z757⟩,Z1584,Z2604,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3956,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,(R Z1844 u44 44),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4024 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,Z2045,Z3323⟩,⟨⟨Z562,Z4088,Z562,Z562⟩,(R u85 Z1487 85),(R u110 Z2378 110),Z3614⟩,⟨⟨Z784,(R Z4156 u124 124),Z784,Z784⟩,(R Z1629 u64 64),Z2661,Z3880⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1221,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3410⟩,⟨⟨(R Z614 u92 92),Z4107,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1527,Z2412,Z3663⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1727,Z2766⟩,⟨⟨Z183,(R Z3978 u124 124),Z183,Z183⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z495,Z4045,Z495,Z495⟩,Z1226,Z2170,Z3433⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,Z1537,Z2418,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3929,(R u1 Z44 1),(R u1 Z44 1)⟩,Z830,Z1775,Z2806⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z3211⟩,⟨⟨Z516,Z4061,Z516,Z516⟩,Z1349,Z2260,Z3506⟩,⟨⟨(R Z697 u46 46),Z4128,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1560,(R u110 Z2474 110),Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,Z930,Z1817,Z2851⟩,⟨⟨Z375,Z4013,Z375,Z375⟩,(R u85 Z1156 85),Z2023,Z3306⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,Z1404,(R u110 Z2366 110),Z3575⟩,⟨⟨Z772,(R Z4145 u124 124),Z772,Z772⟩,Z1589,(R Z2619 u59 59),Z3854⟩⟩,⟨⟨⟨Z152,Z3961,Z152,Z152⟩,Z1018,Z1867,Z2903⟩,⟨⟨Z459,(R Z4029 u20 20),Z459,Z459⟩,Z1202,Z2050,Z3337⟩,⟨⟨Z570,Z4095,Z570,Z570⟩,Z1504,Z2385,Z3620⟩,⟨⟨Z789,Z4161,Z789,Z789⟩,Z1642,Z2679,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,Z815,Z1752,Z2778⟩,⟨⟨Z187,(R Z3982 u20 20),Z187,Z187⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,Z1231,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3439⟩,⟨⟨Z647,Z4116,Z647,Z647⟩,Z1541,Z2428,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3933,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z868 65) 85),Z1788,Z2814⟩,⟨⟨(R Z326 u5 5),Z3999,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z520,Z4065,Z520,Z520⟩,(R (R Z1364 u25 25) u59 59),(R Z2270 u124 124),Z3522⟩,⟨⟨(R u110 Z715 110),Z4132,(R u110 Z715 110),(R u110 Z715 110)⟩,Z1571,(R (R Z2588 u113 113) u122 122),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z954,Z1828,Z2856⟩,⟨⟨Z401,(R Z4017 u20 20),Z401,Z401⟩,(R u85 Z1167 85),Z2029,(R Z3315 u124 124)⟩,⟨⟨Z550,Z4081,Z550,Z550⟩,Z1413,(R u110 Z2370 110),Z3586⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,Z1596,Z2649,Z3862⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3965,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1034,(R u37 (R Z1888 u5 5) 37),Z2909⟩,⟨⟨Z471,(R Z4033 u20 20),Z471,Z471⟩,Z1214,Z2055,Z3352⟩,⟨⟨(R Z589 u44 44),Z4099,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1513,Z2389,Z3651⟩,⟨⟨Z793,(R Z4165 u124 124),Z793,Z793⟩,(R Z1655 u92 92),Z2686,Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z819,Z1758,Z2793⟩,⟨⟨Z262,Z3986,Z262,Z262⟩,(R u21 Z1078 21),(R u110 (R u101 Z1939 101) 110),Z3158⟩,⟨⟨Z503,Z4053,Z503,Z503⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u123 Z2206 123),Z3456⟩,⟨⟨Z657,Z4120,Z657,Z657⟩,Z1545,Z2435,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z921,Z1798,Z2829⟩,⟨⟨Z335,Z4003,Z335,Z335⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z3292⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R u123 Z1385 123),(R u110 (R u101 Z2304 101) 110),Z3543⟩,⟨⟨Z746,Z4137,Z746,Z746⟩,Z1580,(R Z2593 u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3953,(R u65 Z127 65),(R u65 Z127 65)⟩,Z967,(R Z1840 u44 44),Z2866⟩,⟨⟨Z405,(R Z4021 u20 20),Z405,Z405⟩,(R u85 Z1171 85),Z2042,Z3319⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R u21 Z1449 21),(R u110 Z2374 110),Z3610⟩,⟨⟨Z780,Z4153,Z780,Z780⟩,Z1605,Z2655,Z3868⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,(R Z1039 u92 92),(R u101 Z1892 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z475,Z4037,Z475,Z475⟩,Z1218,Z2059,Z3384⟩,⟨⟨Z600,Z4104,Z600,Z600⟩,Z1517,Z2399,Z3658⟩,⟨Z797,Z1659,(R Z2695 u124 124),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,Z823,Z1765,Z2799⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z3199⟩,⟨⟨Z507,Z4057,Z507,Z507⟩,(R (R Z1340 u92 92) u122 122),Z2253,Z3491⟩,⟨⟨Z671,Z4124,Z671,Z671⟩,Z1554,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3763⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z925,Z1811,Z2840⟩,⟨⟨Z346,Z4009,Z346,Z346⟩,(R u21 Z1142 21),Z2011,Z3299⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,Z1397,(R u110 Z2359 110),Z3566⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1585,Z2613,Z3829⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,Z972,Z1861,Z2882⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z4025 u20 20),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1191,Z2046,Z3325⟩,⟨⟨Z564,Z4089,Z564,Z564⟩,(R (R Z1496 u89 89) u125 125),(R u110 Z2379 110),Z3615⟩,⟨⟨Z785,(R Z4157 u124 124),Z785,Z785⟩,(R Z1630 u64 64),Z2664,Z3881⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,Z1222,(R u110 Z2154 110),Z3415⟩,⟨⟨(R Z615 u92 92),Z4108,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1529,Z2413,Z3665⟩,⟨Z807,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
