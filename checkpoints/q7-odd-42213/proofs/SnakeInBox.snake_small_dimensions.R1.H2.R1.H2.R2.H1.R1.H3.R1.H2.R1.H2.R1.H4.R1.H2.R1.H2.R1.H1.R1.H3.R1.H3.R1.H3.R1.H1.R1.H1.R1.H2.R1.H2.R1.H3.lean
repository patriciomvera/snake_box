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
private def s2721193 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12885606464) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846928735012479320070) (lf 53331750395921) (lf 3514795)) (node (node (lf 86321394720901) (lf 15301656676) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 53332555767837) (lf 3490135)) (node (lf 30238247673863) (lf 139101174472861) (lf 9445746397716005126304) (lf 13087473688)) (node (lf 8191210140627843104910) (lf 47833655336967) (lf 131407344681134) (lf 15033172003))) (node (node (node (lf 10000375941) (lf 15033983072) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 132505178579089) (lf 3522845)) (node (node (lf 7674566190327676371080) (lf 1925246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148048020) (lf 139103322218653) (lf 3211631)) (node (lf 119307280507017) (lf 69823216672799) (lf 61029808136231) (lf 10469425180)) (node (lf 53328528777233) (lf 119311039013061) (lf 9445818464106941382832) (lf 1376310))) (node (node (node (lf 13355901063) (lf 123158724870216) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 120960776315028) (lf 3522869)) (node (lf 46731190542357) (lf 35737953542169) (lf 69825364451415) (lf 3473791)) (node (lf 102815008776339) (lf 141300197728417) (lf 128108474212521) (lf 11275583518)) (node (lf 88521223381137) (lf 1794255) (lf 141304224522429) (lf 105565196386356))) (node (node (node (lf 84122371432581) (lf 14228111444) (lf 84122371432581) (lf 84122371432581)) (lf 12819226767) (lf 15101272265) (lf 3178821)) (node (lf 117108525703317) (lf 35738221912093) (lf 12986944728738600452128) (lf 123154966773776)) (node (lf 103914654638229) (lf 46734143692805) (lf 132507057823917) (lf 1376419)) (node (lf 1368227) (lf 7449747535) (lf 141304224686273) (lf 1597494)))) (node (node (node (node (lf 1597573) (lf 12885778496) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 62128917192721) (lf 3227913)) (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 105181121517887267174711324) (lf 3375457)) (node (lf 47832447049751) (lf 139100905906333) (lf 130307766132933) (lf 123155503644696)) (node (lf 18144022470673) (lf 113812943986823) (lf 13577312605488510992464) (lf 835619))) (node (node (node (lf 7231862348606289805445) (lf 1597542) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 132506252353681) (lf 3227943)) (node (lf 1204243) (lf 34638441930775) (lf 139103053652125) (lf 3457393)) (node (lf 972865490711134356) (lf 105015844126878) (lf 13208364209916567142438) (lf 109961632350236)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 1024053) (lf 13423149128))) (node (node (node (lf 13745036271623) (lf 15772221512) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 52232641372183) (lf 3506487)) (node (lf 46732801187861) (lf 12819341499) (lf 69825364418591) (lf 85771570872336)) (node (lf 981886983952629915) (lf 1153027620231053472) (lf 15638012073) (lf 10603749406)) (node (lf 123705863938193) (lf 1053962173398220994) (lf 140754468700348) (lf 116560312827956))) (node (node (node (lf 110511187370117) (lf 876630) (lf 110511187370117) (lf 110511187370117)) (lf 35737416622097) (lf 1008925627771322520) (lf 3457353)) (node (lf 99516339626117) (lf 95509714816837451367415836) (lf 123710025179345) (lf 131951059927056)) (node (lf 8117288054694580748428) (lf 112713432342661) (lf 139104127590573) (lf 1335350)) (node (lf 99517145063557) (lf 14966989007) (lf 17248821441) (lf 15033172022)))) (node (node (node (node (lf 1335443) (lf 12885934144) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 132506252353743) (lf 3375385)) (node (node (lf 87420906365063) (lf 16107044966) (lf 87420906365063) (lf 87420906365063)) (lf 7084346957107568115856) (lf 139103053766869) (lf 3490145)) (node (lf 86871553228934) (lf 69823350956091) (lf 129757943210180) (lf 15771828248)) (node (lf 53328528793625) (lf 12101532530700077023300) (lf 13577312604388730732592) (lf 1925283))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 8855446076609906966672) (lf 3309867)) (node (lf 10403111059) (lf 1396149973103861798) (lf 1826911) (lf 3252619)) (node (lf 1269787) (lf 11806208975238779568176) (lf 57731273498697) (lf 125354795368476)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 2105577) (lf 15302197348))) (node (node (node (lf 40133852274697) (lf 14227783764) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 1540282755446259734) (lf 3277117)) (node (lf 86321931657363) (lf 1548349) (lf 123160269373598) (lf 98965710602256)) (node (lf 51129505521685) (lf 581699) (lf 1941739) (lf 123155906297886)) (node (lf 123708011454617) (lf 14027432133) (lf 210015244632126) (lf 12080431156))) (node (node (node (lf 110512261177481) (lf 1032278) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446929) (lf 14967070875) (lf 3260747)) (node (lf 6641530511650192507012) (lf 103916399665309) (lf 123709890961569) (lf 86871619387416)) (node (lf 1302559) (lf 125908377247941) (lf 1957999) (lf 1335363)) (node (lf 125906229436549) (lf 16040845519) (lf 3187075) (lf 1925174)))) (node (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957384) (lf 132505178579145) (lf 3490073)) (node (node (lf 113810124955783) (lf 16108052592) (lf 113810124955783) (lf 113810124955783)) (lf 11363464596172608667668) (lf 139103322218709) (lf 3408231)) (node (lf 10330428900450345598996) (lf 69823350956079) (lf 1062977070777794724) (lf 86871887822876)) (node (lf 18143888220177) (lf 12101532530700077006856) (lf 141303419117745) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 1032259) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 121510599237781) (lf 3391797)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 69825498701911) (lf 3416479)) (node (lf 102815008792731) (lf 11806208974138999439392) (lf 132506789388489) (lf 131951865233436)) (node (lf 123705863954585) (lf 1679555) (lf 17181769944) (lf 16107503728))) (node (node (node (lf 110510650499207) (lf 14227955796) (lf 110510650499207) (lf 110510650499207)) (lf 12819243183) (lf 123709622493337) (lf 3473729)) (node (lf 117108525670547) (lf 33539064504349) (lf 53332690051153) (lf 13087408144)) (node (lf 121506840682651) (lf 46734412161093) (lf 62129722662989) (lf 131951999451166)) (node (lf 8265006124671490523280) (lf 15906480325) (lf 17249050865) (lf 138550545711156))) (node (node (node (lf 7379454317793297612932) (lf 15772418144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751783057) (lf 68725987057755) (lf 3359063)) (node (lf 30238247673875) (lf 106115557138589) (lf 141302345375905) (lf 98966247473176)) (node (lf 122606218076311) (lf 8412670170696942895236) (lf 69826438291535) (lf 14227767331)) (node (lf 1368103) (lf 62128917192783) (lf 3293443) (lf 12885450816))))) (node (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 62128917192777) (lf 3547567)) (node (node (lf 95118293082253) (lf 15301697636) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 68725987057741) (lf 3539287)) (node (lf 47830433718279) (lf 103915996946589) (lf 9445746397715736690848) (lf 109961363914776)) (node (lf 8191210140627843072142) (lf 56630687948871) (lf 1974385) (lf 15033720928))) (node (node (node (lf 11074183301) (lf 15301640259) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 132506252353737) (lf 3359007)) (node (node (lf 7674638256168252850316) (lf 138554572243056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103366241058964) (lf 139103053717709) (lf 3285391)) (node (lf 119307817394325) (lf 106115691405471) (lf 1612349146718330950) (lf 105563585773596)) (node (lf 53330676293661) (lf 128106595131529) (lf 9445818463007429755056) (lf 12886278208))) (node (node (node (lf 13356032135) (lf 125357748158536) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 118761551593620) (lf 3359031)) (node (lf 29138736029701) (lf 1405158271937314840) (lf 52232909938719) (lf 3506559)) (node (lf 120407194820755) (lf 869299194305052832) (lf 16175145161) (lf 98966650126366)) (node (lf 106113677893785) (lf 1925327) (lf 139104127525053) (lf 12080144436))) (node (node (node (lf 92918464454789) (lf 15033172054) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 123709622395033) (lf 3227975)) (node (lf 99516071190661) (lf 68723839311917) (lf 1585320401457250336) (lf 125353990062096)) (node (lf 121506840682645) (lf 97926681079912863791333380) (lf 139104396091597) (lf 12080021539)) (node (lf 1351717) (lf 6375989319) (lf 141304224555201) (lf 13422362678)))) (node (node (node (node (lf 1204359) (lf 15772155968) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 123709085573321) (lf 3178773)) (node (node (lf 1171471) (lf 15301853284) (lf 1171471) (lf 1171471)) (lf 132504104607913) (lf 123709890978005) (lf 3408225)) (node (lf 47832446984199) (lf 9298023808194401632412) (lf 130307766132901) (lf 125354526933016)) (node (lf 35736342749213) (lf 109964519030918) (lf 13577312605488510992432) (lf 1335398))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 8855446076609906966728) (lf 3309863)) (node (lf 1812111379) (lf 31339772698647) (lf 9298167940976811344076) (lf 3482023)) (node (lf 972861642219094152) (lf 1581121) (lf 1612349146650951718) (lf 116558702215196)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 827477) (lf 14228455508))) (node (node (node (lf 40133852209159) (lf 131954818023496) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 188022797295686) (lf 3522871)) (node (lf 83417800140907063963435012) (lf 12685107355) (lf 123710025195679) (lf 86871082516496)) (node (lf 981886983818403986) (lf 1153027620096835744) (lf 1080992018976014504) (lf 109961766567966)) (node (lf 123708011454621) (lf 6241787981) (lf 139104060407996) (lf 12080300084))) (node (node (node (lf 110512261111941) (lf 1925206) (lf 110512261111941) (lf 110512261111941)) (lf 62126769446959) (lf 6376104027) (lf 3490121)) (node (lf 117108525670533) (lf 106115557187765) (lf 141302345490641) (lf 138548129792016)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 8855504637150434525356) (lf 12885426211)) (node (lf 125906229469349) (lf 16040730831) (lf 141303419248833) (lf 15301640246)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 123709085573265) (lf 3408153)) (node (node (lf 113809185431687) (lf 16912449638) (lf 113809185431687) (lf 113809185431687)) (lf 8855234388183685070992) (lf 121510733455517) (lf 3514795)) (node (lf 1253401) (lf 35738356211759) (lf 129757943210148) (lf 131951596797976)) (node (lf 35736342749201) (lf 12101424440460528091144) (lf 132507057856721) (lf 16107044899))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 1744981) (lf 3326251)) (node (lf 84672462880915) (lf 1396149973103861782) (lf 53332690034775) (lf 3449251)) (node (lf 32437673631771) (lf 11806208975238779568160) (lf 62129454243913) (lf 10469818396)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 2105561) (lf 1376358))) (node (node (node (lf 9740205138888510980100) (lf 123159530176596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243471) (lf 1540282755446259734) (lf 3375425)) (node (lf 99516071190675) (lf 35738222026805) (lf 123160269275294) (lf 9664118800)) (node (lf 51131384569877) (lf 1614019) (lf 1958123) (lf 125354929586206)) (node (lf 123708011454609) (lf 14832771277) (lf 210015244501054) (lf 12080472116))) (node (node (node (lf 110512261243017) (lf 125359358771296) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 122060556427418) (lf 3293515)) (node (lf 7822122132367603810436) (lf 139100906021045) (lf 141302345474257) (lf 10200834072)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 69826572574823) (lf 1597603)) (node (lf 6641602578041397330052) (lf 8781650092566125265038) (lf 3227907) (lf 16107044918)))) (node (node (node (node (lf 10000343173) (lf 704579) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 114912724066449) (lf 3522841)) (node (node (lf 1187857) (lf 16912449643) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 123709890928797) (lf 3424615)) (node (lf 10330428896601853558792) (lf 69823350956063) (lf 61029942616135) (lf 10940022812)) (node (lf 35736342732825) (lf 110514274869385) (lf 9445818464107210014928) (lf 1032227))) (node (node (node (lf 13355786375) (lf 1597566) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 119311307415701) (lf 3424565)) (node (lf 46730922074131) (lf 35737953558581) (lf 53332690001951) (lf 3359103)) (node (lf 120407194837147) (lf 141300197744817) (lf 132506789388457) (lf 138548935098396)) (node (lf 106113677910161) (lf 1794253) (lf 2072701) (lf 16912810108))) (node (node (node (lf 92919001325703) (lf 15772319828) (lf 92919001325703) (lf 92919001325703)) (lf 16040468655) (lf 14564368585) (lf 3506497)) (node (lf 117110136283283) (lf 35738221977645) (lf 1585320401457348688) (lf 109960827043856)) (node (lf 103914386186389) (lf 55530505183301) (lf 62129722662957) (lf 138549069316126)) (node (lf 1335331) (lf 15906611405) (lf 17249050849) (lf 12080627764))) (node (node (node (lf 15944059559941) (lf 131956428636256) (lf 15944059559941) (lf 15944059559941)) (lf 132504104607919) (lf 53332555816989) (lf 3408215)) (node (lf 47830433718291) (lf 139101174472885) (lf 9445746397716005191888) (lf 10200989720)) (node (lf 7010483411371519295630) (lf 8412670172895966150788) (lf 69826438291503) (lf 14228414548)) (node (lf 30239724199943) (lf 53331750412305) (lf 3326211) (lf 13087801408))))) (node (node (node (node (node (lf 1204357) (lf 125357211287616) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 53331750363153) (lf 3383707)) (node (node (lf 112710479126669) (lf 15772450916) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 53332555702301) (lf 3277149)) (node (lf 47832447000599) (lf 139100905971885) (lf 9445746396616225063072) (lf 116558433779736)) (node (lf 1318945) (lf 56630687883271) (lf 62129856716849) (lf 15301640227))) (node (node (node (lf 13221666949) (lf 15302418532) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 123709085524113) (lf 3490079)) (node (node (lf 7674638256168252850312) (lf 16107159664) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103366241058964) (lf 121510330736797) (lf 3375473)) (node (lf 119307817394313) (lf 106115691307167) (lf 1612349146718330918) (lf 10469531676)) (node (lf 35736342700049) (lf 119311039013001) (lf 1024101) (lf 1376323))) (node (node (node (lf 7305658333200028598407) (lf 13422608456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 120960574849172) (lf 3424567)) (node (lf 46730922074117) (lf 4228358203) (lf 69825364418639) (lf 3539327)) (node (lf 837756402579759250) (lf 1153027620231151792) (lf 16175145129) (lf 10603642910)) (node (lf 123705863938201) (lf 1794243) (lf 140754468831452) (lf 13087703092))) (node (node (node (lf 110510650499205) (lf 15301640278) (lf 110510650499205) (lf 110510650499205)) (lf 8781505959783715618958) (lf 15101272217) (lf 3375433)) (node (lf 117108257235077) (lf 68723839311901) (lf 1585320401323032608) (lf 9664512016)) (node (lf 121508719763613) (lf 117111747322053) (lf 139104396091565) (lf 12080930868)) (node (lf 99517413531813) (lf 7449862223) (lf 17248952545) (lf 14227767350)))) (node (node (node (node (lf 1335431) (lf 131954281152576) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 132505178595529) (lf 3227925)) (node (node (lf 25840603766799) (lf 876646) (lf 25840603766799) (lf 25840603766799)) (lf 132503030800529) (lf 139103322218715) (lf 3440993)) (node (lf 87421443301523) (lf 1564735) (lf 128108474179749) (lf 10201382936)) (node (lf 53328528793629) (lf 113263053914246) (lf 13577312605488510795824) (lf 1925155))) (node (node (node (lf 1006706695) (lf 1597547) (lf 1006706695) (lf 1006706695)) (lf 1925295) (lf 8265082710607389065360) (lf 3244331)) (node (lf 10134659219) (lf 34638307581975) (lf 8265136760400524181660) (lf 3506545)) (node (lf 972865490711134344) (lf 35738356228129) (lf 1908841) (lf 10469687324)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 827445) (lf 1376342))) (node (node (node (lf 13745036271621) (lf 138551887888456) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 188022797295638) (lf 3227961)) (node (lf 83418980732527781374738436) (lf 12819325083) (lf 123710025097375) (lf 10939924496)) (node (lf 981886983952621714) (lf 1597507) (lf 893035) (lf 116558836432926)) (node (lf 106113677861009) (lf 5436448781) (lf 1153060608667254972) (lf 123157382692916))) (node (node (node (lf 92919001391241) (lf 16107044950) (lf 92919001391241) (lf 92919001391241)) (lf 35737416605713) (lf 14967087323) (lf 3195211)) (node (lf 117110136348821) (lf 106115557187741) (lf 141302345490593) (lf 9664708624)) (node (lf 8117414157133615939724) (lf 117111478853765) (lf 9298240007368015970476) (lf 12886237248)) (node (lf 125905424130181) (lf 16040714439) (lf 1157563658807279808) (lf 835638)))) (node (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 132505178595473) (lf 3424537)) (node (node (lf 96217938927759) (lf 1032294) (lf 96217938927759) (lf 96217938927759)) (lf 8855301943827497320592) (lf 139103053766813) (lf 3539297)) (node (lf 31338296188951) (lf 35738356211743) (lf 127558718357668) (lf 138548666662936)) (node (lf 53328528793617) (lf 12101532526851584983048) (lf 141303419347153) (lf 16107462768))) (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 1531274456545656852) (lf 3457327)) (node (lf 1220629) (lf 1396146674501730326) (lf 69825498701915) (lf 3219847)) (node (lf 50029859676187) (lf 11806208975238779502624) (lf 62129454227529) (lf 10469859356)) (node (lf 88521357598865) (lf 12175328519692063703106) (lf 1908953) (lf 1376363))) (node (node (node (lf 84122371432583) (lf 125358553464916) (lf 84122371432583) (lf 84122371432583)) (lf 91277957943850287122137102) (lf 123709622493385) (lf 3408193)) (node (lf 117108257235091) (lf 35738222026781) (lf 122610177917086) (lf 105562780467216)) (node (lf 85837127663781805736230924) (lf 1630403) (lf 1941613) (lf 10604036126)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 1720444884026638398) (lf 15772057652))) (node (node (node (lf 6198790635083801870468) (lf 15033221216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318524493969) (lf 1810525) (lf 3342667)) (node (lf 7822230218758660702340) (lf 139100906021021) (lf 141302345474209) (lf 10939990040)) (node (lf 86441664369572614550765582) (lf 7822338331541218279556) (lf 62129856897071) (lf 13422362659)) (node (lf 8412490009117514285188) (lf 1712209) (lf 3252619) (lf 16912449590)))) (node (node (node (node (lf 11074084997) (lf 1597526) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 132506252353741) (lf 3391773)) (node (node (lf 97317584773257) (lf 16913358972) (lf 97317584773257) (lf 97317584773257)) (lf 12617949348) (lf 139103322218701) (lf 3457383)) (node (lf 10330428900450345598984) (lf 69823216705591) (lf 61029942616103) (lf 11275567132)) (node (lf 53328528777241) (lf 128107132035271) (lf 9445818464107210014896) (lf 1335422))) (node (node (node (lf 10134610055) (lf 116561655005256) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 121510330671253) (lf 3473717)) (node (lf 15944596496389) (lf 31339772813337) (lf 69825498701903) (lf 3383707)) (node (lf 102814874558611) (lf 106115557105825) (lf 15638241481) (lf 10470015004)) (node (lf 123705863954577) (lf 1925325) (lf 1711436585126035516) (lf 1376382))) (node (node (node (lf 110511187370119) (lf 131955623329876) (lf 110511187370119) (lf 110511187370119)) (lf 12819226791) (lf 119311307448473) (lf 3522881)) (node (lf 86321931657349) (lf 35738221977629) (lf 12986944728738600452128) (lf 116557896908816)) (node (lf 121506572230805) (lf 42336097181701) (lf 62129722466349) (lf 10604232734)) (node (lf 319523) (lf 14832738445) (lf 17249050817) (lf 12885426230))) (node (node (node (lf 24740957921293) (lf 138553498501216) (lf 24740957921293) (lf 24740957921293)) (lf 132503030849681) (lf 53332555767885) (lf 3424599)) (node (lf 30238650343447) (lf 106115557073053) (lf 8302034753247350751392) (lf 105563317338136)) (node (lf 8191075032088930599054) (lf 1630279) (lf 110621361578709332567638062) (lf 704547)) (node (lf 56628540203047) (lf 53331750395977) (lf 3350935) (lf 109964048269376))))) (node (node (node (node (node (lf 1335429) (lf 12885737536) (lf 1335429) (lf 1335429)) (lf 95668720124038) (lf 62127843385361) (lf 3178761)) (node (node (lf 918828892453732493) (lf 131956697071716) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607917) (lf 68725987057693) (lf 3318163)) (node (lf 47832446984211) (lf 139100905971869) (lf 1876069) (lf 10201251864)) (node (lf 18144022470681) (lf 98530627489893313900199942) (lf 62129454063665) (lf 15302156388))) (node (node (node (lf 13221798021) (lf 835651) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 132505178546321) (lf 3522847)) (node (node (lf 7674638256168252833928) (lf 16912466044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638441930791) (lf 139103053717661) (lf 3441009)) (node (lf 720660063086346376) (lf 105565935583406) (lf 1612345848116068390) (lf 13087506460)) (node (lf 53328528744465) (lf 128107132035209) (lf 1024085) (lf 1597608))) (node (node (node (lf 1122313) (lf 13422649416) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 990910679573102740) (lf 3473719)) (node (lf 46732801155093) (lf 1414164371881811994) (lf 52232641437727) (lf 83572547584016)) (node (lf 981871590655615122) (lf 1153027620231151776) (lf 132506789159081) (lf 105563719991326)) (node (lf 106113677893777) (lf 1925339) (lf 140754468831420) (lf 109963242962996))) (node (node (node (lf 92919001325701) (lf 835670) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 14564270233) (lf 3424585)) (node (lf 117110136316053) (lf 33538661785629) (lf 141302345490653) (lf 15771762704)) (node (lf 121506572181645) (lf 125907840344261) (lf 139104127590605) (lf 442403)) (node (lf 125905692598437) (lf 14027448519) (lf 17248952513) (lf 704566)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (lf 128104447385737) (lf 114912858284177) (lf 3277077)) (node (node (lf 43432789811215) (lf 1925222) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607889) (lf 123709890977949) (lf 3473761)) (node (lf 87421443301511) (lf 35738356244535) (lf 130307497435301) (lf 10201423896)) (node (lf 35736342749209) (lf 1646665) (lf 13577312605488242360368) (lf 1335403))) (node (node (node (lf 2617319431) (lf 1925315) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 8855378520966094717072) (lf 3260715)) (node (lf 10403094675) (lf 11437260579666835849238) (lf 9298167940976811278492) (lf 3539313)) (node (lf 972865490711117960) (lf 35737953509409) (lf 62129454243941) (lf 123155772080156)) (node (lf 88521357631633) (lf 8560262138234951729288) (lf 696373) (lf 15033761888))) (node (node (node (lf 40133852209157) (lf 13422805064) (lf 40133852209157) (lf 40133852209157)) (lf 3154436111) (lf 188022327394326) (lf 3391803)) (node (lf 83418980840616371454885892) (lf 104466222637210) (lf 123160269373646) (lf 11275468816)) (node (lf 1286173) (lf 565315) (lf 909419) (lf 10603905054)) (node (lf 123705863905425) (lf 7315628109) (lf 210015244632158) (lf 125356405981236))) (node (node (node (lf 110511187435657) (lf 16912449622) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 14832853147) (lf 3244363)) (node (lf 117110136283269) (lf 139101174472891) (lf 123709890961617) (lf 85772107743256)) (node (lf 8117414157133615890572) (lf 125907571875973) (lf 9298226494919463764140) (lf 1597475)) (node (lf 125906229502117) (lf 13893165199) (lf 3162371) (lf 876598)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 123709085556937) (lf 3473689)) (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 123709890928845) (lf 3359079)) (node (lf 10330320810210796666888) (lf 69823350956087) (lf 129757741613220) (lf 10201579544)) (node (lf 53330676293663) (lf 12101532530700077023240) (lf 141303419347121) (lf 16912449571))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 121510599237829) (lf 3375413)) (node (lf 15944596496403) (lf 11437260579666835849238) (lf 53332690001999) (lf 3391869)) (node (lf 87421711769747) (lf 11806208975238511067168) (lf 16175145189) (lf 15771861020)) (node (lf 106113677910169) (lf 1695949) (lf 17248887001) (lf 1925288))) (node (node (node (lf 92918464454791) (lf 14227914836) (lf 92918464454791) (lf 92918464454791)) (lf 11879702695) (lf 15101272277) (lf 3440961)) (node (lf 99516339626131) (lf 68723839311931) (lf 1843297) (lf 9664225296)) (node (lf 88521223397525) (lf 1613893) (lf 68727060930661) (lf 15771877406)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 1720444884026638398) (lf 131953475846196))) (node (node (node (lf 7379454313395251101828) (lf 15033262176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 53332555817045) (lf 3391829)) (node (lf 1237015) (lf 106115557138605) (lf 141302345441489) (lf 11275534360)) (node (lf 88521357615255) (lf 8412634141899923931268) (lf 69826572574767) (lf 13423108168)) (node (lf 8412526040113556504708) (lf 53331750412361) (lf 3260675) (lf 1032246)))) (node (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 123709085556881) (lf 3440925)) (node (node (lf 6493974569610265067656) (lf 1032299) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12617949332) (lf 123709890863261) (lf 3506535)) (node (lf 10330428900450345582600) (lf 69823216672815) (lf 57731273252903) (lf 98966515908636)) (node (lf 35736342732817) (lf 114912455614601) (lf 8892402629997261095088) (lf 12080971828))) (node (node (node (lf 11208417415) (lf 13422477384) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 120960776315076) (lf 3506485)) (node (lf 29139004497941) (lf 35737953558553) (lf 69825498701855) (lf 3441023)) (node (lf 120407060603027) (lf 141300197728433) (lf 15638241449) (lf 10603487262)) (node (lf 123708011454623) (lf 1695939) (lf 141304224653501) (lf 12080037940))) (node (node (node (lf 110512261111943) (lf 138552693194836) (lf 110512261111943) (lf 110512261111943)) (lf 16040452263) (lf 14564368537) (lf 3547567)) (node (lf 99516339658901) (lf 68723839311925) (lf 1585320401457348640) (lf 9664380944)) (node (lf 121508719730843) (lf 55531042054213) (lf 139104396091621) (lf 1376291)) (node (lf 1351843) (lf 5436465223) (lf 141304224686305) (lf 548918))) (node (node (node (lf 42333143965709) (lf 15033417824) (lf 42333143965709) (lf 42333143965709)) (lf 106114751766697) (lf 68725987057749) (lf 3473751)) (node (lf 47830836387863) (lf 139101174472877) (lf 9445746397716005191840) (lf 10201096216)) (node (lf 8191210140627843104918) (lf 56630687899719) (lf 132507191861423) (lf 1335382)) (node (lf 56628540137479) (lf 62128917192781) (lf 3449251) (lf 116561118134336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c454c3150665 0x22b61bf844a9157 0x22be30a86b30d19 0x22c607481e90549) (w 0x1142459c3210ba5 0x47430886050cf2 0x114245bc4bb116b 0xbe414f48b98976)) (q (w 0x22f635e86789177 0x1af432148bf8cca 0x230e15986111183 0x231e06388c58232) (w 0x1ada464c4bf1165 0x41408c46b78d72 0x23362b985d09197 0x11042af802506ed))) (q (q (w 0x512467c5c5087e 0x1842468c157015e 0x235622688d3917a 0x174a46bc051023a) (w 0x17fe33e85ff0d7e 0x236626684cb0791 0x1aea46dc1090565 0x43c00a48dd8d7a)) (q (w 0x42422748df821a 0x238e2ff844c91c3 0x110a472c1090992 0x3fc45c48e786da) (w 0x1f642af87ce9173 0x176c40148e98fae 0x17a440748eb8bba 0x1712476c8eb10fa)))) (q (q (q (w 0x6e409648ef91d6 0xc8c192823291e3 0x23ce0db812c864b 0x23d63e3845b0f91) (w 0x23de22f84671079 0x23dc381845b0e09 0x119c232884091f3 0x1c0c230870891f7)) (q (w 0x1ae430e48fd91f6 0x23fe07384408c3b 0x176c480c5490b71 0x1f1c3e6879f0fb2) (w 0x18ec359861e9207 0x187e173829902aa 0x18ee45385dd1021 0x1eba482c55f0b89))) (q (q (w 0x1a22483c7ab08b2 0x242e35d89098d7a 0x1a24271490d89c6 0x180434884e2921f) (w 0x1aac33f49118cb6 0x1ae433b49138d3a 0x245634484dc8cef 0x144248bc55f0a21)) (q (w 0x242433c49198a82 0x246e33c844a9213 0x1a4248ec9090895 0x247e32d86918d26) (w 0x2486361869109c1 0x8ca491c365087d 0x77c0f281eb110a 0x249e18b85d2924b))))) (q (q (q (q (w 0x194a494c49909f5 0x2304329492b8d7a 0x24be2a185b8925b 0x24c638f80e70e55) (w 0x1f1a499c27f0465 0x93c158493588ce 0xa2c1a5424f84a6 0x24de0d6817c84a7)) (q (w 0x1e7a49cc2bb0531 0x1f1a49dc7ab01ce 0x1a9249ec83d01ce 0x250634b893f8d7a) (w 0xcda4a1c55f0b99 0x39c0954945925a 0x217c07387d8928f 0x1f6c07388609293))) (q (q (w 0x25360f5829c9297 0x253e3eb80e710b9 0xed431886870ce5 0x36c14f4951843e) (w 0x2556145834492a7 0x17224abc2fb0b91 0x17f4319495985a2 0xc1c2e44633843e)) (q (w 0x138448588b292b7 0x37c07087c892bb 0x129c22049319262 0x25860d6874092bf) (w 0x258e1d783d10761 0x17324b2c6b90c71 0x20fa4b3c4a90ac6 0x12e4271496988ce)))) (q (q (q (w 0x25b6253895a92d7 0x3b44b7c307053d 0x24ae49586ba92e3 0x7444004973866e) (w 0xa2c10d497590c6 0x7140d6875092ef 0x77c0f0821692f3 0x25f611f823292f7)) (q (w 0x166a34bc6bd0d2d 0x18c410f497f8abe 0x1aee49f86ba8c63 0x12844ad493f8ba2) (w 0x4fe09f84729303 0x11324c1c92b1199 0x1a2433cc6050cf2 0x1d3a4c3c4e3130b))) (q (q (w 0x26263bf881d11be 0x20643bd88df0e99 0x151c145821891bf 0x70c180834a9317) (w 0x263e4968332931b 0x13824c8c5a51085 0x1bc09649938342 0xabe49682ae932b)) (q (w 0xac24cbc3170561 0x1c524ccc317131e 0x374097499b8b52 0x267e1ec856c933b) (w 0x1c2a4d0c36b0a29 0x1a0422549a38b5a 0xac44d2c6490c02 0x19f24d3c3170972)))))) (q (q (q (q (q (w 0x26a635f867d8d66 0x1acc33349ab8896 0xe5c4d7c68d135b 0x1acc32249b189c6) (w 0x174c15886458d7e 0x246e25c891a9367 0x144428a82430ad9 0xbcc1828232936b)) (q (w 0x26e62d2870a936f 0x1c524ddc4b90895 0x16ac38549bd8b4e 0x27062b38512937f) (w 0x8ca4e1c2bb0561 0x174a184c2f50612 0x17f42fd49c59216 0x8fc2cb899e8bf7))) (q (q (w 0x7ac289821b0a2a 0x267e34884da8bfb 0x1a024e3c3570a21 0x272e32489c98d26) (w 0x174a4e6c0d7053d 0x3a44b749cf861a 0x270e18b89c293a3 0x1c124e9c3171365)) (q (w 0x247c19949d58b5e 0x137a4ecc4df13af 0x100c272491d923a 0x277648484de93b7) (w 0x19243008681089d 0xad24f0c2b713bf 0x180634086010c92 0x1ea2340c10508a2)))) (q (q (q (w 0x3fc45b49e388b6 0x19ae349866a916f 0xc9230dc6030c35 0x6c41a5834905fa) (w 0xc94176834693cb 0x6c44f2827f0466 0x27a620484e293cf 0x24f5c0c10e3d)) (q (w 0xd122f9c5f50be6 0x166a2fac25d04ae 0xf542b7442d885a 0x16824f6c59d0b42) (w 0x2d421a49ef87ea 0x192e301864a93e3 0x27ce27289af0725 0x19024fac2bf132d))) (q (q (w 0x18b410f46418c06 0x19be33783b48c5b 0x8ca4fbc2eb0465 0x1bb2181c30305e2) (w 0x1aac35449f9880a 0x22224fdc68f0d53 0x14d41c849fd8b56 0x1764452435f86be)) (q (w 0x16ac44549ff914e 0x280e09d84729403 0x184a502c5af0fb5 0x1ec231cc6390d72) (w 0x16bc3cf4a078b56 0x164430186ae9413 0x8c14f46038cba 0x2836120829e9417))))) (q (q (q (q (w 0x1f02507c5af0f9d 0xafc3df4a118b5e 0xaf43e04a138582 0x231a50aca130fba) (w 0x27d2463c0fd0642 0x19a24a2c317128a 0x185e30b86698d56 0x47a4f5c0c713d5)) (q (w 0x102436d4a178c2e 0xb444cc4a198806 0x287602886ce9437 0x1c8a50fc5690a25) (w 0x184a510c1a9033a 0x17bc0004a238cee 0x16bc3ec45ef8be2 0x1806300844e8be3))) (q (q (w 0x234c2274a25820a 0x28a60828a279196 0x137a515c48109bd 0x6ec1a14a2d833a) (w 0x1e8415f87a28687 0x22de0c888b6945f 0x195c30ac6b30c29 0xcdc519c1191463)) (q (w 0x28de18a82b6946b 0x28e625c89dd1375 0x246a51dc0ff0e89 0x1e8a48dc6890c0a) (w 0x16142714a3d8bba 0x29062d687ea947f 0x1ec2521c5ad1009 0x1a2426f4a458b4a)))) (q (q (q (w 0x29261b98514948f 0x291a525c5a510a9 0x47a523c19d090e 0x190c15a4a4d8186) (w 0x16a431d46058c0a 0x114448484e28c87 0x293e30b811c9213 0x1ef2528c5a90f75)) (q (w 0x1f3a529c7ad0972 0x295e1b58a558b4a 0x28e252cc4031211 0x120439d4a5b8902) (w 0x297e2ec85a094bb 0x1ffa472c32111c9 0x119c2dc4a618b5e 0x1bc0da812c94c7))) (q (q (w 0x1bb403687bc94cb 0x169c3f24a67825e 0x29ae039812e94d3 0x277c15c4a6d88ce) (w 0x29be2d387c893bf 0x16e24fbc2f713ed 0xabc19b4a7188ca 0x29ce2d78852855f)) (q (w 0x144a340c2bd0d01 0x229a53ac51507b2 0x21fc2ed8a778b52 0x3040cd8a2894f3) (w 0x29f62d3885294f7 0x29b2519ca330671 0xc6c2e94a7f835a 0x6fc1944a818992))))))) (q (q (q (q (q (q (w 0x884112834b068a 0xa7c01181f50472 0x24fe49f858a9507 0x2a161bf84c908a1) (w 0xd241a3827913ed 0x2a260608720950f 0x115c545c499087d 0x171c285829c951b)) (q (w 0x8fc2e3450b8b72 0x2a0c0f78324951f 0x292541c29d068e 0x15cc2e74a91812a) (w 0x4cc09a89509527 0x2a5635d858e8267 0x1acc35f4a978b9e 0x2a6e4d485d69533))) (q (q (w 0x27da505ca0b0539 0x8ca54ec2fb113a 0x201217ec2ed05fa 0x244c2274a9f8b56) (w 0x7d414e4aa18a52 0x22fc1ca4aa3844a 0x2a9e35986a6954b 0xa82554c0390259)) (q (w 0x2aae071812f003a 0x2a0a556c4c91165 0x2a0e0df832505ee 0x1412557c4cb0295) (w 0x2ace24e8ab1882e 0x1d0a54cca990d35 0x23663e287d511b2 0xd1c1a582870649)))) (q (q (q (w 0x1a76355869c956b 0x4ca55bc0691339 0x13243ad408d811a 0x4a255cc86f114e) (w 0xa9255dc12d0036 0x2a9c3334abd81be 0x2a9e12b83488ccf 0x2afe17b89f7064a)) (q (w 0xd1c1a582850649 0x9e404a82649583 0xbdc4fb8abf064a 0x12840794abf9582) (w 0x2c2f185c90932 0x26a42264ac38006 0x2b1e2af85c6958b 0x2b2642e857310ad))) (q (q (w 0x2b2e436837f1095 0x110a566c5e31301 0x17ec0004acf81ce 0x1fcc08487588bf7) (w 0x2b4e04880a495a3 0xa8256ac22b0615 0x24ac2ea4ad783e2 0x2b6e2b9833515b3)) (q (w 0x15cc2c78667072d 0x28341504667880e 0x140018110941b 0x1b0c4e4845295bb) (w 0x90c24e856a95bf 0xa742e385c90a16 0x197632f865c95c3 0xcd2571c6c5066a))))) (q (q (q (q (w 0xdfc2934ae58636 0x15cc1bf8aa095cf 0x110c1b581f49543 0x28bc37e4ae98542) (w 0x6fc192834895d7 0x2bbe1bf89de95db 0x15cc2948a990ba9 0x1acc34d4af186fe)) (q (w 0x1ace24c84408d37 0x2bce17f82ef0465 0x4bc57ac01f0885 0x2b8c5404af781ca) (w 0x197c3134ae38636 0x2a3428485c48c4f 0x11844974af98932 0x2134172872895f7))) (q (q (w 0x116424c88fe95fb 0x2a0418d897295ff 0x2c062a885c492e7 0x2c0e3ad81090fe9) (w 0x2c1617b82870695 0x1602583c2fb053d 0xd541c645818aa6 0xdee1a9837a871b)) (q (w 0xdda1bac35306e9 0xd4c1bc437786a6 0x81e0f0820686f3 0x15aa1c5c3550715) (w 0x15442b6456b8aa2 0x15be2a8856e8adb 0x7ca0fac1df03e9 0x77c0fb41f383be)))) (q (q (q (w 0x2bee2f28afa83ef 0x80245dc0df1175 0x774101420183ba 0xd8e1a783628407) (w 0x15f21c3c351070d 0x14c4573457d8a9e 0x2a1607f8a849613 0x2a3a51bc109146d)) (q (w 0x23ec4814305860a 0x231e15e88c69207 0x2a8a512c2bd1449 0x6ec5604a8f845e) (w 0x2b062ed8af89547 0x2512467c3c5119d 0x14cc5784945857e 0x2a862998aa095e3))) (q (q (w 0x199a55fc1bb157d 0x17e400046678a66 0x62fb80008bf3 0x95210fc62f043d) (w 0x193c16342558c6a 0x17de33683b4858f 0xed2317c6710769 0x19d41da46358ce6)) (q (w 0x188e35e8622876b 0x952163c6b9058d 0x1a4c30c42558d56 0x189634986248c33) (w 0x17da310c65f0c41 0x1ac430445f78d6a 0x1836358860c8c13 0x1932314c6b10c51)))))) (q (q (q (q (q (w 0x1ac4331464d8d62 0x635180008c9f 0x18ba10fc6a3043d 0x1a1c2fc462f8d46) (w 0x18d634386348bf3 0x5232fc82f0029 0xd4c00a43bf877e 0x198e3b7801486a7)) (q (w 0x52336c82d0029 0xd5400a434d869a 0xee61dc801486ab 0x521e2c3c50029) (w 0x209400a46718f4e 0x19d640a80148ce7 0x52343c8190029 0x20dc00a46938ff6))) (q (q (w 0x1aae41d80148d47 0x52358c8330029 0x1f8400a46b5903a 0x1af641480148d73) (w 0x52380c7010029 0x1f1400a476f9042 0x1b6636c80148f4f 0xf2200ac7270029)) (q (w 0x1dcc1e440138026 0x2600483c88e4f 0x1c9a007c00f0791 0x1e4432f43c98f22) (w 0x76e0ed86628cbf 0xd32331c78f0cd9 0x1d84338434d8ee2 0x19c63c386728cdb)))) (q (q (q (w 0x1a1a339c7770ce9 0x1db434946758ef6 0x1a4e3cc86a28d0f 0x1ac2351c79d0d55) (w 0x1dfc35a46ab8f2a 0x1ad63b486b88d63 0x1c0235cc78b0d79 0x1e0c3b746bd8dea)) (q (w 0x1c9e3b287a68e03 0x52366c6cd0db1 0xeec46740158e36 0x17f629f85fc8db3) (w 0xa84506801d03e9 0x1da618a88da8e37 0x1b143b7c64b0565 0x1e3e0f582a08ee7))) (q (q (w 0x1e462b582470b91 0x1e9e10b823903ed 0x1f1606a80e50cd9 0x1f863e3837f0fa1) (w 0x130e26384c30c69 0x1fee3eb85730fa1 0x205618d83150fed 0x1c7a40cc1e90541)) (q (w 0x171240ec2df05ca 0x10fc1ec87918f22 0x2340ba48218b8a 0x2360ba808f02e6) (w 0x276a047c47509c1 0x8c14e48258352 0x9641198829951e 0x2c1c1a58347060a))))) (q (q (q (q (w 0x20be2018398905b 0x15aa419ca230869 0x172414e83db0486 0xbec41648378b8e) (w 0x20ee414829e905b 0x9e614282790465 0x1d32467c0f90be5 0x12d42e94a238642)) (q (w 0xfe41ff83b4951f 0x15342a7858a95f3 0x2c3648584de9617 0x137a07cc0f90565) (w 0x11de23b8b0f896a 0x87e174821f0ca1 0x2c3a000c0010c1d 0xa1404442e988f6))) (q (q (w 0x1b540d78722850b 0x194601383768c1f 0x1752587c4a70b91 0xd32588c321097e) (w 0xeaa589c0db01de 0x3b42204b158712 0x2c662518922962f 0x17e258dc0ef0881)) (q (w 0x15cc2914b1d816e 0x2400786a2963f 0x1940534b219142 0x1645694b238102) (w 0x2c961ff84e495a7 0x1b2a080c101119d 0x5ca467c1c70362 0x23742e94b278c4e)))) (q (q (q (w 0x2cae525885e9653 0x7842a9825f136d 0x600080ce965b 0xf8e1f183e50a45) (w 0xf9617d82f90e75 0xa72597c3f70cdd 0x2dc2444b3185f6 0x18bc2f986850176)) (q (w 0x153c2e74b338cde 0xeb621383ac966b 0x12f427183e10b9d 0x2ce60138352966f) (w 0x19c259dc56503e9 0x2cf60048013001e 0x2a7259fc0ef0d25 0x2ce254ec2fb0f32))) (q (q (w 0xf5c2574b3983be 0xfd41d84b418886 0x2400786b09687 0xe625a2c86b0026) (w 0x195c1994399935e 0x28c408f49af8c2a 0x2d1e56c83369463 0xa7a5a4c8c10565)) (q (w 0x173a5a5c2f901da 0xfd426e4b4d8ae2 0x2d3e32288c889bb 0x110422183d706ed) (w 0x2d4e00280db16a3 0x18d2586cb0d0ba5 0x19ba5aac4bd096a 0x2c825abc4bd096a)))))))) (q (q (q (q (q (q (q (w 0x27da590c8a10026 0x2a8c55f8a8704c6 0x121c26f4abf8376 0xa1c13d823296b3) (w 0x2d6e0ef829c850f 0xd2a5aec16301e5 0x3cc15041c7838e 0x47c45784e296bf)) (q (w 0xe661cc84da96c3 0x216c3a68abf0db9 0xa3c1a54b638ef6 0x226455f86e896cb) (w 0x221455f86e296cf 0x2dae5a4865296d3 0xeca5b6c0db06a9 0xeba1b4c41b06d2))) (q (q (w 0x2d225b7c96306f6 0x1941b44b71862e 0xec400f83a880cb 0x2dc4329833686d3) (w 0x230415b4b73862e 0x2dde06d844296eb 0x11d4240895b0e41 0x137c48585ce96f3)) (q (w 0x28a5bdc5731217 0xa7a051c27d012a 0x27a13ec0ed0606 0x3f43a74b7d8122) (w 0x282c59d829c96ff 0xc541594b3b8b8e 0xf8c2714b8181fa 0xce019838687c7)))) (q (q (q (w 0xe1e07e831502e9 0x17e408081ff0569 0x148a5c1c6310c5a 0xf7e1f183e107be) (w 0xf8602b80630d0d 0xf8e0fc82670431 0x204a2bec6a10af9 0x1a861a8834f0722)) (q (w 0x4340878aab0cd9 0x4242264b858372 0x11742214b878f42 0x179c2dc4b8986d6) (w 0x116c4974b8b8a86 0x2e3e20284e2971b 0x68c5154b91834e 0x2e4e29b8a069457))) (q (q (w 0x26543d44b958f72 0x112c226837f01ee 0x19f413886cf039e 0x175416886bf15b6) (w 0x2e542c1857315c2 0x119457f85b90f56 0xc5c3d987ad0f6e 0xa7a4cac5db0f42)) (q (w 0xb943cf871d01be 0x140a5cac2d105be 0x1eaa5cbc4cd0816 0x3940718b999412) (w 0x43c3368069025e 0x2e625cdc465021a 0x17433687c501a6 0x2e6c55d8129025a))))) (q (q (q (q (w 0x16b43d84b9988c6 0x17a42dc853d1737 0x14f45224b9d88c6 0x1e8c15d87a0973f) (w 0x62c4ca4b9d973a 0x2604416871d0f46 0x1ef426485a50f76 0x16e429e87ad0f62)) (q (w 0x1d0423187610f6e 0x2e865ce879f1732 0x1094037808b0149 0x9c419786cf02ea) (w 0x424362862704ce 0x23343d684c90f42 0x17a43d187b30636 0x2e843de8afb0f72))) (q (q (w 0x4ba197cb990e82 0x1c7436780df00de 0xcbc56d818b0326 0xc6c5ca87ad0992) (w 0x17a43dd87bd0f46 0x1e7c3d98ba10bb6 0x2bec3dc8463173a 0x1e7a197cb990e82)) (q (w 0x1eea56dc7b10b5a 0x59c0444b958b4a 0x29411e802107ba 0x155c49f40218142) (w 0xc14563829282cf 0xa4e17d834b04b2 0x4ba1eec5690b8d 0x1ef249fc06901c6)))) (q (q (q (w 0x43c3364b9991ca 0x23744664b9d821a 0x2e8e4c183349743 0xb943dd85db15c1) (w 0x1ecc3de8ba305a2 0x1e7c57d87b904e2 0x1edc3d082bb062a 0x1d0438e86cf0f46)) (q (w 0x6e40e281cf03a2 0xcbe231832f030a 0x825d1c499088d 0x3c02a80930826) (w 0x38c1a3866d0526 0x2c1c17d882d01a6 0x12342f187610f6e 0x148a010ca09093a))) (q (q (w 0x15cc049c67f0d3a 0x12c41bf87b90896 0x14b43d687b30b26 0x23bc28284ff0f7a) (w 0x1ea426b84650b72 0xcbc01085e30656 0xf5428487908043 0x16e44778a8d0b26)) (q (w 0x1eac48384990a0a 0x135c19585e30042 0x19fc35485888043 0x15543dc844b0ae6) (w 0x17141fa85930962 0x23be296850509fe 0x272426486c30ba9 0x3dc5c2844f0e82)))))) (q (q (q (q (q (w 0x170c28b829b0252 0x1ee42a58ae10ae6 0xdfc3de85b90f6e 0xdd43d487ad0f66) (w 0x2bfc2328aab093a 0xdfc4778b930bb6 0x1eb43d987ab062e 0x176c2dc8aff0f7a)) (q (w 0x1e8c15d879f08ca 0x1e8419787a90042 0x1eb426489948043 0x1e8c15d879f0f7a) (w 0x6140dc81d10e82 0x1eea010c7a10042 0x265601088ef8b4e 0xa8429b84970ca1))) (q (q (w 0x24ec3dc88ff159e 0x2b8c15d82710f3e 0x16e43d687bd0f42 0x135c4ca87ab120e) (w 0x6e43a08185065e 0x1e8c17281cf0d9e 0x1eec0e2871d03a2 0x23343d946518042)) (q (w 0x9c419a865311ba 0x17943de87b90636 0x1b3c3d182e50ca2 0x73c0e887410e3a) (w 0x1eec0c281b9038a 0x169c49d46518042 0xdfc33e8452932b 0x132455687b30d7e)))) (q (q (q (w 0x19b408687410f5a 0x1eaa5c2c03701ee 0x2aac3cf4b938b4e 0x4bc3d08b8508ca) (w 0x11943de89950252 0x1eec19787a90b52 0x148a010c6510042 0x2912197c6bf0d36)) (q (w 0x16a449d46518a6e 0x2e961bf8666932b 0x2c440c683f51241 0x11d421e87410756) (w 0x1e4408780410ae6 0x150c29e812d0f72 0x1c743e28b1900ba 0x1ee25d3c7b301c2))) (q (q (w 0x19fc29b869d163e 0x14b42d6844b0f62 0x1ecc5d387a906fe 0x1eec2ee87ad14a6) (w 0xaec3d187bd0b52 0x29425d3c0210f5e 0x2e9c3d04ba98bba 0x2eae5d485b8974f)) (q (w 0x1e845d382bb0f46 0xaec5d487a2974f 0x2eb62dc8ba98f42 0x14dc3dc84030731) (w 0x11d41eb87a906ee 0x110c22083570746 0x2eb42968af714a6 0x1ebc5d3812f008e))))) (q (q (q (q (w 0x2e1c3a043998042 0xe4c20286cf036a 0x114407b812b008e 0x1ecc45e89ad06fe) (w 0x61426f86890d1a 0x110c220847506ae 0x102449085d4970f 0x150c3d987b90ae6)) (q (w 0x1b3c3a083211756 0x1e8c0e681b70f7a 0x2e1c3d487a10576 0x843d7844108ea) (w 0x1eba5d3c399030a 0x1eb25d5c02114a6 0x137a5d3cbab174e 0xdfc48e4bad930a))) (q (q (w 0x2c425d7c7a90f66 0x24862b984091242 0x1ea41bf84051211 0x42449087b90a86) (w 0x7340db86cf0e82 0x1ecc3de82bb0f46 0x1ebc2dc87ad0f42 0x2ea41cc81850042)) (q (w 0x1afc34d85248733 0xdda5d4c5d51243 0x14241ec856b0a86 0x17242e2843f05fe) (w 0xaec3d185dd0b72 0x11d424387bb0f42 0x39401087af0732 0x2eac5d380e10e3a)))) (q (q (q (w 0x2e9e030812e8733 0x174a5d8c8bd1159 0x22f446e844d0552 0x2ece2d787aa8553) (w 0x16ac3d543998732 0x1eb45298bac976b 0x1eac18388ee976f 0x12ec1bf89089773)) (q (w 0x2ee414f4bbb8806 0x2ee61cc879f01be 0x6d45dec10f0259 0x15cc2ea4bbf80aa) (w 0x2f0e18d84bf1783 0x2bc25e2c0d30cd9 0x1ef452983170556 0x2edc3d487b90f42))) (q (q (w 0x1ecc2dc853d0a6e 0xaae3d685ab0f62 0x1ee43de8a5316f5 0x169c3dd82ab0bb2) (w 0x68c3d584810f66 0x2ee438e80210f5e 0x2bc659d88368557 0x177459dc2fb0a16)) (q (w 0xaac3d18b930f76 0x7d2155c3990f3e 0x4ba5bdc0270a1a 0x4ba01bc129006e) (w 0x1ef45c38129170a 0x1ea43d087ad14a6 0xa840138a0d15d2 0x1ebc0738761159e))))))) (q (q (q (q (q (q (w 0xe643cf82ab0042 0x17bc33083628557 0xe6623382aa86c7 0xaac330c45f1725) (w 0xaa43444ae98f76 0x2e160c68bac8553 0x1eea574c2fb15d1 0x117c5d946618cc2)) (q (w 0xaac574879f170f 0x2e1e5c382aa95d3 0x1b3c3dc81cd16c9 0xd1a5b2c4050806) (w 0x22cc3a042938526 0x136c34488dd036e 0x22cc4e783469167 0x2d9426d868911ba))) (q (q (w 0xe643d480210f5e 0x1ef457487a11756 0x19862ee86609167 0xa7a459c2ab1166) (w 0x11d42e449cf9276 0x1eec23f89ce96cb 0xa5c459866116ca 0x2ba415580210f5e)) (q (w 0x22ce2af87b88cc3 0x1e7a4e7c68909b5 0x1eca330c661170e 0x2ba634488bd115a) (w 0x100c3dc855f140d 0x172423a8ae909b6 0x117c3d687ab0b8e 0x1ea415580210f5e)))) (q (q (q (w 0xa7c3cf4ae98732 0x1ebc5298ae89757 0x15cc54d4ae98042 0x243a5dcc8ad1537) (w 0x22b45dc88bd065a 0x16cc574432d8806 0x12ec2714ae98556 0xdfc51c4bc7832e)) (q (w 0x68c3d987bd1793 0x1e7c183871d0902 0x1ea401087af170e 0x2ba433087a30732) (w 0x8422f87aa8043 0x1eac47787ad0556 0x49a010c2ab08be 0x28ba06ec0dd00c2))) (q (q (w 0xaae01086f70656 0xbb6176827913c9 0x11321ccc5730f65 0x1eb43d08661820a) (w 0x1a2445e80210dee 0x174a5c3c4df15d3 0x1a743618b09054e 0x414228867f1392)) (q (w 0x8437b87a106fe 0x2f2e3d987ad0f7a 0x173a5e6c09308a1 0x138c34488dd0732) (w 0x2f3e2f387b90806 0x2ba62018ae909c5 0x1e8415e8b4b0f3d 0x11fc24387ab0e3a))))) (q (q (q (q (w 0x1e8c5c380210dee 0x2ba43dc4bd18556 0x2f3c5e887bb120a 0xaac3d18bcb0f62) (w 0x2ba65c384750f7a 0xbec5e5c2bd0f3d 0x8437b85c90f42 0x2e1c23a82ab0f46)) (q (w 0x116c5cf85b8979f 0x2f3c3dd847f0f56 0x2f3e57487a9170e 0x11043d080ed1795) (w 0x1c7422d80210dee 0x1eec23f84870f56 0x2ba43d48bcf0bba 0xaac3d18b8708ea))) (q (q (w 0x2e1e489852695d3 0x2a8a35dc6bb0b11 0x2b1454942ed85da 0x4543d687b31797) (w 0x1c7417685e70f72 0x1d040d386cf033a 0x8437b8ae90322 0xaac3d187b70ec2)) (q (w 0x28345bd41158f7a 0x2ba618e85d08557 0x10fa08aca530229 0x2f3e22a8b7b86d6) (w 0x113a5d2c0511749 0xdfc2274bd1917a 0x1eec5cf87a917a7 0x1bdc3d0810505f6)))) (q (q (q (w 0x115c2dc87b30042 0x4543d785e90f5a 0x14a415385d097ab 0x19fc4e4869d0d86) (w 0xdfc296857317aa 0x1ef43d08b9f0f52 0xbec3dd84570b72 0x1ebc2f487ad0f66)) (q (w 0x19443dc4b9f822a 0x1eec22b85b9173e 0x4543d785e905f6 0x194617d87bb1726) (w 0xc1419481bf0695 0x45a5cfc221044a 0x1b3c38e80510182 0x1bdc0c281d30396))) (q (q (w 0x2f5608a87af0042 0x2840c3808b02e9 0x282c044871d00f2 0x127427784a11586) (w 0x2c1c41682930b92 0x1a0c30d862717aa 0xc943a084c9089a 0x1d843db830d173e)) (q (w 0x1ef423087a90ca2 0x1ebc2f487ad020a 0x1e601086f7022a 0x1d0430884c90cf1) (w 0x4543d781bf17aa 0xd1c03c88ee8527 0x8437b81050526 0x1eb423087a90ca2)))))) (q (q (q (q (q (w 0x1ef408a87af0bd2 0x23ba03cc7ab0f42 0x1eac08a87af0bc6 0x1ea429e81f49587) (w 0xd1c1a282930472 0x4143d585b90f7a 0x1e8414e8a0b0f5a 0x1e456180210dee)) (q (w 0x2e643a040798ca2 0x1e843d680791506 0x1ebc3b087b71586 0x17fc5424079822a) (w 0x7d4264853d0f52 0x2a0c3d982390e82 0x115c2dc8a0b053a 0x8437b87610f6e))) (q (q (w 0x1e43de81150f5e 0x19441a3830d0696 0x19941cb42938f5a 0x1442038a8397a2) (w 0x14dc3d487b906fe 0xca2561c52d0a7a 0x2b0c41481f50442 0x282c14f829d0f66)) (q (w 0x3f422b87ad0b72 0x1ebc01086f70f42 0x1e43288741022a 0xa4c0df81d30d9e) (w 0x7d2414c1150f5e 0xa743d982391586 0x16e43d081051416 0x8437b84570f5a)))) (q (q (q (w 0xa4c0e986cf00f2 0x20a41a281150f5e 0x12642e440798ca2 0x1ebc2f480788527) (w 0x2a642e84079822a 0x1e7c15e87a0822b 0x28bc01086f700f2 0x140a010c0210dee)) (q (w 0x41422740798846 0xe4c02886d68ca3 0xd3c1a883f50852 0x28be18b88389053) (w 0x13fa561c5af102d 0x942204b998bd2 0x20cc08c4b9f887e 0x2f560e88b989067))) (q (q (w 0x1b14313832102e5 0x26725ebc8c9097e 0x169c40b499d80ce 0x86414486d697b3) (w 0x1f0a5edc04700a2 0x1e3c1bb4bdd8b5e 0x4ec3a44bdf800a 0x2fc08c4be18e4a)) (q (w 0xafc0d4811897c7 0x6440ce8be097cb 0x2f9e2d2882297c3 0x28bc3fc4be986e6) (w 0x115c5614b999732 0x2fb615f833697d7 0x2fbe26485ff08a5 0x2e7a5f8c9010f49))))) (q (q (q (q (w 0x120421a4bf388b6 0x2bc1a64bf58182 0x116c5f9844117ef 0xc5c2ff4bf388de) (w 0x15143d24bf98972 0x100c5fec83117f7 0xd3c1a8852d0722 0x16a43e14bff8cd2)) (q (w 0x11045cf8bf69803 0x28e2601c46f08be 0x2b7a602c4810346 0xd440848a810992) (w 0x30260dc84fe980f 0x3022605c3510ca1 0x302c37f8c0988ca 0xd444dd881f0bb6))) (q (q (w 0x30262ed8c08981b 0x232a515c4b91455 0x1bfc15f819b0182 0x1a24515881f1812) (w 0x303434188bd0c36 0x11bc238813b0e4a 0x176c23284fe981b 0x65c0c7881f0dfe)) (q (w 0x1a0c3138173030a 0x1d2408484c908a6 0xd442d38835181a 0xc5c23784710262) (w 0xa845ef8b38981b 0x1dbc3414bdf888a 0x41415f86510edf 0x303440b8c030dfe)))) (q (q (q (w 0x2f7a607c351062e 0xaf43d287c31626 0x1b5c55f87c297bf 0x12e408c88d7017e) (w 0x115c2d9881f17c2 0x50c392834d173e 0xacc19087490276 0x1a0c325861b17be)) (q (w 0x204c37f81050ca2 0x1dc41a88bf31806 0x1fe423783bb1056 0x255a0a1c839181e) (w 0x11945ea48d78bba 0x20d446b8bdc97ab 0x1fe40a188170b4e 0x1f7c40d8839181e))) (q (q (w 0x3945fb414388de 0x2f86071834c97bf 0x2e1608484bb1709 0x111a5f9c45911fd) (w 0x204a5fbc0eb06da 0xd444704c038846 0x26ec25c85fe91c3 0x2c9c3414c0f86a2)) (q (w 0x238425d8109164f 0x7140dc81469823 0x4241a88bee9827 0x2c9e593845297df) (w 0xd442274c1586a2 0x4c004834c982f 0xf4c60dc4111833 0x6dc0a34c1d9056))))))))) (q (q (q (q (q (q (q (q (w 0x90c0f94c1f8386 0x308e0db81289843 0x1c92612c0730255 0x107460d4c27826e) (w 0x2f860578be09837 0x110a614c50f0889 0x129c2e54c2b86d6 0x2bc075834c985b)) (q (w 0x20a64148c02985f 0x300e2b981150a45 0x30c632881050edd 0x2682619c2d1053d) (w 0x157c2894c3583d6 0x309e6138748986f 0x20e418b8c0f1035 0x115c24c8b9e981f))) (q (q (w 0x303c40f4c39869a 0x282c3e14c0f9872 0x30ee0a582cb0b5e 0x274661d89d117b9) (w 0xcdc27185850ba9 0x272432e86890d86 0x26ec25c8683117a 0x205c4e8834c8b0b)) (q (w 0x1f7c0a187f9181e 0x26062ed898093a3 0x9640a689e70f49 0x5641a58347059a) (w 0xc042ee882b0ee2 0x50c18085dd0b92 0x6fc1a3414d93a2 0xf6c2ee8433095a)))) (q (q (q (w 0xa2c29f856a93cf 0x462607c3450b72 0x28a440d4c3b91a6 0x67415e8c3d817e) (w 0x307c1a34c3f86a2 0x30e440f8c3f0dfe 0x171c3e189e7102e 0xb2c1668a0b0b92)) (q (w 0x534392814b028e 0x1f7c1a689d10bba 0xe8c03b414d8286 0x4ac6078443013a) (w 0x117c1a283470b72 0x2fc61d88b893a3 0xa7c3e1881b057a 0x1bfc07e818d06a2))) (q (q (w 0x177424c881f13a2 0xd3c41948b987b6 0x274614f87c29067 0x3f40c38833057a) (w 0x7441a348338182 0x205c25688330dfe 0x4f43a487251172 0x1411282cd0282)) (q (w 0x11d42ee80b1015e 0x744094413d87b6 0x9644be414188ca 0x20ac3b883470696) (w 0x70c0db81489067 0x30f439248b99066 0x1f0c0c28159057a 0x1bfc1a8829f1066))))) (q (q (q (q (w 0x17242e3813d1172 0x274209ec0af0bba 0x2742419c8170b5e 0x28e441c48b98576) (w 0x68c613497d86a2 0x25f4505c19713cf 0x12644194c0f88ea 0x20ce0578c0f103e)) (q (w 0x20e45f789e70b09 0x176c2ec881f1062 0x22e41a888330b92 0x1fe440d8a2f015e) (w 0x30ec229413d827a 0x2fac3598ac28b0b 0xaf41594833903e 0x9cc03b48b981fa))) (q (q (w 0xd24093846704f2 0x52419281b70252 0x177418082ff15e6 0x279e165882b0ee2) (w 0x25f25f5c3511471 0x207c40b8a0b0902 0x4dc392846508be 0x282e2408bea92fb)) (q (w 0x205c220847517d5 0x6e440f88391416 0x2bc4be8129030a 0x1fe409b87250162) (w 0x19244e488e092fb 0xc1c3e182bb0ed2 0xb2c4be87490292 0x144f3881b0ff2)))) (q (q (q (w 0x1609e80b1015e 0x25f632a867717e9 0x1f0c1838a7b0e49 0x279e15f83510b5e) (w 0x197415f8a2f0665 0x1944341819b05a2 0x207a505c3510e4a 0xc540c784571822)) (q (w 0x4dc0af87490882 0x206c4f388171416 0x289a505c0af0262 0x289e0828351033a) (w 0x20ca517c4570d65 0x206c05f82bd144e 0xc0417d87250f86 0x1437f8a0b0ff2))) (q (q (w 0x1f7c0a680af027a 0xf5c22140058286 0xce43fc413d8882 0x1e9410c8bdb04ce) (w 0x53608e804717fe 0x116c419cb410881 0x19fc0fc814d1026 0x1a0c082861b0cba)) (q (w 0x2c4c40d83510ca2 0x67441a85a90f86 0x4143008725103e 0x2c4c619881b06a2) (w 0x53641a85a90f86 0x1f0c589878f17cd 0x20d40a682bd0f4a 0x4ac0bb812e829b)))))) (q (q (q (q (q (w 0x2f7c22f883282ef 0x4ba0a6c14d0dfe 0x11042218159003e 0x5661a68c2f08be) (w 0x110a505c5490f49 0xd34617883517d2 0x1f7c0a18005029a 0x2c4e2d489d0944f)) (q (w 0x2d0658982f91801 0x85c10d82570605 0x20ac3b881e91162 0x47402387a51802) (w 0x2d043fc82bf0352 0x1a0c33f861b17fe 0x206c40981050ca2 0x56437f8a2708b6))) (q (q (w 0x207c41a8351069a 0x50c002814d185e 0x2f5c41c41598fbe 0x206c37f81050322) (w 0x2c4a513c81f08be 0x1d24513844102be 0x5346178159026e 0x20d40a181310fbe)) (q (w 0x2dac199414d800a 0x20d40a68bd882b3 0x65c26f414d800a 0x2d065ec8834944f) (w 0x11025f3c82b1835 0x205c5ef8be98936 0x2c4a5efc4650b4e 0x5240a382cb015e)))) (q (q (q (w 0x2aec1a6414997be 0x249c3fc8141015e 0x206c22589c90d86 0x12c40a481b902f2) (w 0x204a0a0c46506a2 0x206c49f8c17154a 0x3dc0588047069a 0xd440dc812902ee)) (q (w 0x23c2058cbe1069e 0x305c1d3874901ee 0x19ac4e486a111c2 0x20c42b985230d3e) (w 0x140c2dc83f5183a 0xd442f481d117aa 0x2c43a4414988ca 0x1fe42d48c070f86))) (q (q (w 0x206c41381410292 0x2c623288351072 0x7144098a6d0f49 0x209c165830b0a66) (w 0x2f84418829f141a 0x16a42dc87c30bca 0x14b423288350656 0x5262f485b88283)) (q (w 0x5043fc417788ca 0x236a0a0c52d02ee 0xd3618a8179934a 0x300a058c1410161) (w 0xe9e413814186a2 0x2a4a470cbfb0b71 0xcbe1a88573065e 0x140a180b10fbd))))) (q (q (q (q (w 0x115c5ec40b1829a 0x17945fd85b90287 0x2a960a18834934b 0x4142b98093182d) (w 0x2c4e1a8881b104e 0x1bfc4d28bdf9062 0x1441a814d0162 0x41422949a58fbe)) (q (w 0x2fae605881a97c3 0x22e25f7c35117c1 0xc5c46648b98642 0x1fe4418882717f7) (w 0x115c2dc85e90bca 0x272436185a7102e 0x20d44d28beb0a5a 0x53405886ff000a))) (q (q (w 0x16a441a40058fbe 0x1600288388163 0x19220a6c5331061 0xc540b986258c4a) (w 0x5ce15f80fd1702 0x14524d2c3170281 0x1fe24e0c9c106ea 0x6140e58c15062a)) (q (w 0x6cc27f41cb8212 0x1fe429989a497d7 0x17942f488391062 0x7ac4c08b5e934b) (w 0x50c41a85ab1046 0x205c2d787c30f4a 0xc005845708ca 0x2b042dc4143903e)))) (q (q (q (w 0x52c60687f89583 0x20e4165830705f6 0x2d7e4d2882b15c2 0x2d7c600c5370b71) (w 0x2b064d28ac1102e 0x2d7e4d288e116bd 0x51a601c4990b89 0x14145d184cd02ae)) (q (w 0x164c1bb800f09f6 0x2c36c8c030ac6 0x20e20abc4990006 0x1acc07386ff1626) (w 0x205c2dc81571062 0x2b04411853116be 0xe3c0a1800b1056 0x30220abc81f134a))) (q (q (w 0x52c0a280f108e2 0x2c2e482cb02b6 0x209c0ab89a50006 0x207c517881f0932) (w 0xfa420e800e828b 0x56e27f850508e2 0x55c3e181451585 0x43c0c14145904e)) (q (w 0x4720abc00b1826 0x1b5c15f8ac180a2 0x6140df81bd0ff2 0x5360a683909587) (w 0x2b0c28183f50822 0x1a0c33f861b0cd2 0x13341a783510ca2 0xb340ab86ff020a))))))) (q (q (q (q (q (q (w 0x51c0a584cd0132 0x205c24b849b001e 0x2c415846f0b4e 0x55e40f89a50286) (w 0x14140ad83f50299 0x19fc30d86691586 0xd4408286510d06 0xcba237c34f1056)) (q (w 0x12c441888390a66 0x1bfc0dc84ff02b6 0x13520adc82b08de 0x13fc282847107d2) (w 0x1fe46038838865f 0x51a237c74903a2 0x4c425884710396 0x20a40a641478e92))) (q (q (w 0x19a40a384fb07ea 0x11bc37f86510cfe 0x20d40ab815b065e 0xd3c1a889a5028a) (w 0x209c0a1881f0016 0x17f441141459036 0x5043d2852f00be 0x1fe42d483170f86)) (q (w 0x17a441c88351062 0x16e441585db0bca 0x207c0a181451026 0x282c3ef8005104e) (w 0x1f7c00281451026 0x5161b585108287 0xc1c4ad815d053d 0x2fd441a87c30e4a)))) (q (q (q (w 0x19ec33b85a70b5e 0x116c37f88170ca2 0xd3c1a88bf108ce 0x51e0a187df1036) (w 0x5361a889bb1071 0x20c40abc28d0b41 0x101420185710dae 0xd441c8852307ea)) (q (w 0x7e410c415b869e 0x15c2d085710a56 0xfd420286d7051a 0x56c299883106a2) (w 0x19fc334869d17fe 0x25ac41c415d829a 0xa2c36b87f90356 0x72e2998831051a))) (q (q (w 0xb344e183450ff1 0x79c11987c30596 0x20e40fc820503d6 0x20ac3b882190436) (w 0x11c0e585311046 0x1a240ad815d0726 0x192c334869d17fe 0x534341867f117a)) (q (w 0xd440a388130f4a 0x1f7c40d8005069e 0x249a002c143104e 0x179c41c87f90972) (w 0xd4441c89bb1352 0x53625c8a92828f 0x20c441c89bb1352 0x50c0028351028e))))) (q (q (q (q (w 0x163ef881b104e 0xa7a0a1c05b0431 0x69c4f4415d8b82 0xcbe070895e8397) (w 0xcca0b9c18f02e5 0xbe40b5446f8336 0x14ae0c7833288e3 0x3c5f3496b862a)) (q (w 0x2d7e0078c189587 0x2f9e109825d0691 0x2b0e208882b1585 0x14525afc82b16bd) (w 0xf4421f4bf183e2 0xea402e838c9813 0x206a505ca0b0766 0x1fe441c8749180e))) (q (q (w 0x2f5627e8bd50372 0x301e24b849d1681 0x6e426a4bd597aa 0xeec1db850509ab) (w 0x208c1b38a0a981b 0x209c4d2852f1026 0x179441883b7074e 0x30342f487f9062e)) (q (w 0xe9e41c8bd5180e 0x2f7a058c5db0161 0x1e9429688390a8a 0x26961d386ff0b72) (w 0x1afc33e8bef1035 0x17a441c87f9124e 0xe9c37f84b1134a 0x724042816c934b)))) (q (q (q (w 0x9c439286d7093e 0x25ac19b82d105ca 0x20c42ed8835000a 0xafc41c83170bca) (w 0x17a43fc818f0fbe 0x194c4608b8082db 0x17a43fc82bf02da 0x6cc27e416d8fbe)) (q (w 0x2334413449f893e 0x66c199865311ba 0x1d2424f872505ca 0x1fe418b82bf02da) (w 0x17a441c88351062 0xe9c37f85db0bca 0x13ea0b6c7df134a 0x1f7c4d2816d180e))) (q (q (w 0x20e458f882682db 0xe9e34b83510a5a 0x16e224fc3170565 0x101c2c743a7874e) (w 0x1b5c3fc89a584e2 0x1d2236bc1cf03a2 0x114c5af8109099a 0x140c28284b108da)) (q (w 0x204c58986ff0dae 0x272440d87a51202 0x20e42b985230d3e 0x1a940b687df06a2) (w 0x209c2dc852d074e 0x5e61908178874f 0xe9e1d388e11061 0xa74236c2470ad9)))))) (q (q (q (q (q (w 0x1e9441181eb0a26 0x20c40a0852d0a5e 0x1f0c18b88270283 0x17a405888390ff2) (w 0x5b41d385db0bca 0x19ac350416d8fbe 0xe3c29985230d3e 0x209c41c857306a2)) (q (w 0xe9c4808812874f 0x1a863d2816d07ea 0x11cc246848b1681 0x1435088311586) (w 0x5043e1400582da 0x13cc27c80b11732 0x1f7c00285db0bca 0x16413883902da))) (q (q (w 0x204c058c3a71061 0x13ac2dc89010a8a 0x5b41fa87a5000a 0x204c1fa80b0800b) (w 0x5b4002841d082e 0x171a058caa5000b 0x166c2d1825b136e 0x1dc4414855f0a6e)) (q (w 0x2c7a0a0c5db1056 0xd4441c88270a66 0x16ac41181411062 0x1a742d787c30162) (w 0x204c328867f0cd2 0x118440d88170dfe 0xd44002845708ca 0x298c37f40058fbe)))) (q (q (q (w 0x1b0c0a688268163 0x12e41a8844b1392 0x50641c8005103e 0x206a0b6c30d02fd) (w 0xc5c2e841418282 0xe9e48685d484b7 0x1c6a27cc45b17b1 0x4ac61586a180e6)) (q (w 0x114c37f80f701ce 0x205c35f867d1816 0x20e425c85a7124e 0xd442d487c309f2) (w 0x1f7c40d8005103e 0x20c42ec892e88a7 0x31c4e846d78282 0xafc51489e7016a))) (q (q (w 0x116c37f88170352 0x114c41a86d708ce 0x1440f87df06a2 0x13e42dc44539036) (w 0x114c3fc85e70a86 0x27c227cc1411062 0x235c17c829f08ea 0x16bc5fa87c30e4a)) (q (w 0x20d436b845b102e 0x302c33d867709f2 0x1440f87df069e 0x2c422987f91036) (w 0x150c22987f90bce 0x2ff2058c1411062 0x51c40d44538282 0x20c4002881f0fbe))))) (q (q (q (q (w 0x114e22985b90282 0x157c28981eb17b9 0x1e940ad85311046 0x19a434e85a7106a) (w 0x20e441389bb0cfe 0x206c40b81470b6a 0x1f7c1a8845308be 0x5044188005103e)) (q (w 0x16e2229c0b11026 0xa8227cc43308d2 0x7ac33dc5150876 0x56c29888230daf) (w 0x22d20adc5b9104e 0xa2c5ed8349030a 0x20e425c8bf90ff2 0xc341a88a2503f2))) (q (q (w 0xaf4341864b0566 0x13e440b815b0f86 0x19fc334869d17fe 0x50441881471816) (w 0x1440f80b11026 0x114c37f87df020a 0x108404280a6800b 0x206c00287a4814f)) (q (w 0x2c61b583a8800b 0xcca0a0c57f0b39 0x12ec26f41478346 0xd46069878e82b7) (w 0x114e28a8c210a21 0x30aa27cc4230765 0x39c15046ff81aa 0x7c012812a8e4b)))) (q (q (q (w 0x1dc6039812c8e93 0x1452350c6a10255 0x4c33a47df8876 0x1fe642d800f0012) (w 0x204e06980e30ce9 0xdea411c2731265 0xed221ec025087a 0x25421e7c3cf08d6)) (q (w 0x7ca235c31d063e 0x144c2888241004e 0xe5c2988804904f 0x19fc150866903d6) (w 0x114450a8aeb016a 0x10141bf811d022e 0x1f74082811300a2 0xc1c3914829834e))) (q (q (w 0x2d4060829f1057 0x23860f58a9e9063 0x95c10b492f8542 0x26dc14d89338436) (w 0x2386470829c93a3 0x27445108047022d 0x186c49788e1060e 0x20c425c844d0d06)) (q (w 0x16d450a8aeb1022 0x200c089880b0eda 0x8022dac80108c2 0x806291852704a2) (w 0x20c616082bb0df5 0x2400780130d79 0x36c05948e18e22 0x52e166814a8167)))))))) (q (q (q (q (q (q (q (w 0x2304166c1050565 0x27461648232925f 0x8424f3c18717c5 0x5f24f8c0230036) (w 0x354221414b8296 0x1174097417d88be 0x6542714a0b80e6 0x125c4914a25880a)) (q (w 0x2a9625c844c9247 0x1e6c3c4837f134d 0x272432849a783ba 0x119432486f31587) (w 0x1e243c0899706fe 0x2bae0ee89a70f36 0x1132589c5a70f2d 0x236c08486491392))) (q (q (w 0x2d7e2d387789683 0x16a43b14b8188be 0x2f5629f875e9733 0x2f663cb85a50f0a) (w 0x2f6e32586c51199 0x2f764e486c31501 0xdfc584891308a1 0x2fbe2d5877897bf)) (q (w 0x4625fac5a50f09 0x77457349af935e 0x2ff622f8ace95cf 0x76a40cc0ef1031) (w 0x30da0edc0d301c6 0x150c3c94bff83d6 0x149457385730eea 0x1e12603c52d03ba)))) (q (q (q (w 0x2bfe29b8aff17de 0x2b8417d8bfb0ed5 0x1a743608aff0f26 0x16e43cd8789180e) (w 0x1d9c3be878d0bb6 0x424478873e8f1b 0x76c0944ae181ee 0x2b8439f805b0372)) (q (w 0x76e3b380f70212 0x1cfe24e856b0b8d 0x1e123c6c4650f19 0xc345774ae1986a) (w 0x118408283470eea 0x255c3be878909e2 0x1d9c0ee82fb0b72 0x2bbe2ed878d0de6))) (q (q (w 0x1df42308aeb0ee9 0x1dac15f8aeb8b72 0x1e34379876715de 0x2b0c34f4aef8bb6) (w 0x1e243be8b0906fe 0x152429f87750f0a 0x1e343798aef0ebe 0x2f7a3c6c76703ba)) (q (w 0x7743cd87890972 0x16e433d84689587 0x2b0c3c2853f03d6 0xe3c0898767020a) (w 0x1df433dc78d0f02 0xbec4aa879295df 0x14942da830d0ae6 0x1a7415a82b913ea))))) (q (q (q (q (w 0x1134341867f0c96 0x4143cd87890972 0x240422d877d0ef2 0x1d9c0ee8aef0eea) (w 0x15aa577c78d0f02 0xf6c182828b03d6 0x255c1a285c7053a 0x27d42da830d05f6)) (q (w 0x1a0c32582b50572 0x1dd422d8779089a 0x1df425c81050cf6 0x2bbc29685b90f36) (w 0x1e343c0876703ba 0x11c22f89468b6b 0x19ac1af83970ef2 0xdfc20180f70d3e))) (q (q (w 0x1e243c98ac31612 0x14fc2a287750f0a 0x1e040ee852d0a92 0x16d4379877d0f1a) (w 0x7ac61b87928cd7 0x2c2457387850a66 0xdfc225867f0d3a 0x1e6c3c487750972)) (q (w 0x1df433585b908ce 0x1e040ee85b50de6 0x6dc1a345b58f1a 0x16d62da875e8cd7) (w 0x16d233dc2fb1299 0x15cc490478d8bba 0x1e240ee8921919a 0x1dac3b3879b062e)))) (q (q (q (w 0x17643c9478d8f1a 0xa923c6c5b50f1a 0x16fc14e4aef81c6 0x14bc3c281eb0a26) (w 0x1d7c2ec87930f12 0x16d63c6852d0b6a 0x1e363bc8ae10ee9 0xdd2570c6450ba1)) (q (w 0x15143af4aff87b2 0x2f662da8bd897df 0x1e6c3c48aa10ee9 0x16e43798461020a) (w 0x2f542f481dd02ee 0x1e5c5fa87670efa 0x115c5af4aa18b6a 0x17a42da87970b72))) (q (q (w 0x2a86550879317de 0xc5c15c81db0ebd 0x1d9c0ee84650f36 0x76e550876b0efa) (w 0x2f5608282bf0569 0x1d9c0ee81db0de6 0x76e550876b0efa 0x2fbe3c48c070f35)) (q (w 0x16e415f84650de5 0x15cc3c44aeb95d6 0x174457585e50f26 0x1b145f7879b062e) (w 0x76c323864b0d3a 0x1df43b38aa10ed6 0x1e6c0a6878883b7 0x16d42d28796829b)))))) (q (q (q (q (q (w 0x2a860ee8bd48c8f 0x2b9a575c5b51625 0x1e2435f87750d36 0x2bac3bc814d1342) (w 0x1df4323878503d6 0x5365ec81db0f02 0x1d7a323c4b90b9d 0x1e343af414d829a)) (q (w 0x1e24299852f0b4e 0x5345ec85b50f2e 0x1cc07b8946829b 0x169c3af82b90ef2) (w 0xc5c49386c50c96 0x774233879b0972 0x76c3c0877d0ece 0x1e6a15cc5b50f2e))) (q (q (w 0x2a8432489c9154a 0x1d9c15c86f3020a 0xae60ed87810efa 0x1dac2f38b8d16bd) (w 0x1e4c2da87970572 0x1b5c3c242b9829a 0x44c08284691586 0x16e43be82b90eea)) (q (w 0x5343c985e70ebe 0x1d9c5ec81db0f02 0x1b5c5c086f28daf 0x16d43cb85e70b72) (w 0x5360a6879317b2 0x9c3af81eb06ed 0x1c94073813d0886 0xae4575877908be)))) (q (q (q (w 0x1bcc15f89a68b6b 0x1dd40a6876b0b6a 0x1df40ed87810572 0xbac4a6414d8ece) (w 0xae60cc811e83b7 0x56a2dac14d1731 0xf54288415b8322 0x1e3623085b88daf)) (q (w 0x1e4e0a685af0ec5 0x2c924a3c46314d5 0x12842e449a788fa 0x2a8622b85b894d7) (w 0x1e4c3bc8ac38bb6 0x1a02573c5b50f2e 0x1dd437984b906fe 0x117c3b3879b0f12))) (q (q (w 0x1d8c0ee85b908b6 0x1e043c98779029a 0x16d43cb85dd15ce 0x1bce5fc8aa48b6b) (w 0x7744e94775820a 0x1e043cd84b90ece 0x7762da876b15ce 0x1dac0ee82bb0ecd)) (q (w 0x7760a687630b6a 0x1d8c29f85ad0f09 0x5363af81dd029a 0x14120eec2751521) (w 0x5343be45b587d2 0x1d7e033812e829b 0x16742d183eb0b01 0x1d9e01383748ec7))))) (q (q (q (q (w 0x1dae2b1841d0b45 0x2a4a3bcc301158d 0xf5c21e477d9532 0x1e060738812887b) (w 0x302237fc45d0dfd 0x1764482478587a6 0xf3e2a683ce8f13 0x2c7a36cc4910db1)) (q (w 0x63c1c347938a5e 0x1e5e15f896a870f 0x2d9a3cdc78716d1 0x9cc5f348138f2a) (w 0x13441e084d292d7 0x134e25c8bb889a3 0x2dba196c4b90659 0x2d724e9c3af004a))) (q (q (w 0x2c72548c0030016 0xd8a573c14d017a 0x12e44084363829a 0x2c4e24a895a95d7) (w 0x1c9258ec5450f45 0x117c0738acf0556 0x7ac58488048557 0x2c7e10c821b03f2)) (q (w 0xe5c4f7c57113dd 0x1e3c4028531179a 0x2c7c02383e101b6 0x1a7441486d5051a) (w 0x1a0c33f861b0cd2 0x1ff4403837f08a2 0x2bac08287a3171a 0x1f7456188031002)))) (q (q (q (w 0xf8637e85d9163a 0x1ffc58e8bff153d 0x234c32843e187c2 0xf861f087a29053) (w 0x144428983d70ecd 0x2014469c55f0f12 0x117c23387ff0b56 0x176458e83e10b72)) (q (w 0xdfc07d844e87c3 0x235646a81189587 0xdda126c24d0a49 0x4f4286c0270a1a) (w 0x148a575c0e7159e 0x221459e4b1d86fe 0x108c22a84fa963f 0x2cf645f8650964b))) (q (q (w 0x32a5aec0ef16d9 0x32e0a685ef0c16 0x21f25afc0e3174d 0x7440974b678b4a) (w 0x16944404b6988b2 0xd4c257844496db 0x22725c0c3b9078a 0x12ec4384b998b4a)) (q (w 0x12e43ae4ba7897e 0x2e025d3cba70e9e 0x2baa5c0c1df01ce 0xd0410c82111202) (w 0x39c14f4aeb867a 0x83c575812e9773 0x117c5dc80e70416 0x20640a18b808417))))))) (q (q (q (q (q (q (w 0x4ba0a1c2f905f6 0x2d4a19ec33d041a 0x7ac10c814300e6 0x50e073845f067a) (w 0x82409783410b71 0x2ee4073820b0286 0x50e07382a108be 0x82636581a10e31)) (q (w 0x8240c681950d91 0x1024202884a8413 0x2400986cc8417 0x13fa19ec6e7001e) (w 0x42c06545b58b6a 0x2a4a065c105020e 0x2dac198490d921a 0x9144e84aeb862e))) (q (q (w 0x24dc0b4816b04c2 0x1e3c5a9424582fe 0x2a542ea426181b6 0x173e26085ce926f) (w 0x274607f818f0239 0xf2e27183cb09bd 0x17ba099c14d0265 0x5342fd45ef829a)) (q (w 0x17ce0a685f28bf7 0x18c22fcc14d0bf1 0x5340464631829a 0x18ce0a68632811b) (w 0x2542316c14d0c59 0x53410f4951829a 0x2a560a68b32843f 0x402000c14d0001)))) (q (q (q (w 0x5345c14101829a 0x5360a6846a9667 0x1c1a235c31b0a55 0x14fc440452b88be) (w 0x1fd42ec87f296a7 0x217c2ec885c96d7 0x2dae5b585b89703 0x2e0e389845f10b9)) (q (w 0x2f5618d84bf0ba5 0x1a125ecc3cb0769 0x14ac428462f8c5e 0x1524039821a8d0b) (w 0x1fcc2a2821a97cf 0x138c369840300da 0x12fc5f387e3144a 0x2daa5f7c267032e))) (q (q (w 0x1fcc2a2845f0b52 0x97c18485c896d7 0x1fd43908a5f0bb2 0x2dac3f2847f0902) (w 0x1fcc03685450432 0x12fc51284030da6 0x2dae1fa84750fe2 0xec41be89bb0fcd)) (q (w 0x1f8c233854900e6 0x137c27183f516d6 0x20c45f781df097e 0x1b0c34886bf0cfa) (w 0x8415d833504ce 0x2f54362865d0666 0x1baa418c1970636 0x167a5b5c84d080a))))) (q (q (q (q (w 0x14bc5d44bd58b02 0x17bc3034ba98ae6 0x100c2c7460780a6 0x2fd625c85d497df) (w 0x1c025fdc10511a9 0x21e40098009001e 0x301e2fd83b497ff 0x84a5acc1a316b1)) (q (w 0x1caa605c219003a 0x2352606c0c7017e 0x19ba607c18f01fe 0x22aa608c4b70966) (w 0x22ae18a82b3125a 0x289a496c359180d 0x11742234c0788fe 0xb3615e82cc9827))) (q (q (w 0x144a60ac5510b8d 0x15441de85110ece 0x305e2d3885a8ecf 0x306609680ad025d) (w 0x228260dc5af10b5 0x2ffc4358c1d89a6 0xef423384651092 0x307e18683c70786)) (q (w 0x59a0a2c5510289 0x14f40a241678ae6 0x1e3629e878c9843 0x2fbc201899f0d59) (w 0x1ab461088488d5b 0xef45ff84ad0972 0x1ab623a83c70786 0x30524cfc5dd1829)))) (q (q (q (w 0x2a76116889d153a 0x216a4f3c61913cd 0x12643564c218932 0x16bc2d6885b110a) (w 0x11840a284ac8d5b 0x14cc2dc88851092 0xf1c1de852d0a5e 0x118422d84ac984f)) (q (w 0x21aa617c3c7077a 0xc043ea8c270d5a 0x17744cf85c5153a 0x15cc2a88267113a) (w 0x1edc14588991142 0x267e2d28b1e8d5b 0xf0c1de85b90a7e 0xdfc1c84b1f878e))) (q (q (w 0x14fc288835710d6 0x1a9c4d6899f0aa2 0xef429984070b1e 0x1a9e2b983c70786) (w 0x1a9c424845b182d 0x39c4a346a7963e 0xcf413386a6933f 0xef41e383c30512)) (q (w 0x1edc14588990d5a 0x17a40a146a79142 0x16a42d387d510b6 0x2c7e35386ad0f6e) (w 0x11fc25c81a71215 0x17a442d886b17fe 0x14cc4428849028a 0xf0c1de852d0a5e)))))) (q (q (q (q (w 0x2d120a2c573078e 0x2ffc2048a970972 0xf1c1e183bd0bd2 0x228444c81450ae6) (w 0x1ab43538b1f11c2 0x1edc144828b067a 0xf1c1e183bd04ce 0x22746168736828b)) (q (w 0x5160a2888e867b 0x2aa2353cc2110f1 0x4145b9403f807e 0x2fe422846ad8352) (w 0x2ca43294a978972 0x221449285129553 0x24962a88231045a 0xb4416e82df0679))) (q (q (w 0x1041c6433d8aa2 0x2ca62d58924963f 0xcb444c828d0859 0xafc38884671092) (w 0x135c2d987f110d6 0x15441e183bd0aa6 0x228444781451016 0x2ca659487d4865b)) (q (w 0x119442d87110582 0x202c196887908ae 0xc5c618432d828a 0x21ac424837f0fe2) (w 0x202c23284610e22 0xcb444788a1028a 0x2fe6356886a96e7 0x227414685d90859)))) (q (q (q (w 0x212426985a71132 0xef42a9846710d6 0x21e444785510786 0xef45fc8710877b) (w 0x202c43c8267062e 0x18ca1dec85b028a 0x1fc2216c2d305b6 0x22841968b73077a)) (q (w 0x2fe65d88652877b 0x21ac38886ad0fe1 0x2dcc43c83bd08be 0x5144058267065a) (w 0x169c44e432d9142 0x1ab443c85db077b 0xafc13385b910d6 0x22725b9c1451016))) (q (q (w 0x14bc0b34c219602 0x59e2ed8899113a 0xcf4575810510d5 0x1fc415f82670faa) (w 0x59a575c1451016 0x21ac35688790bca 0x216c57589250b72 0x1fc415f831716e6)) (w 0xcb4447880b04ce 0xb3c1451142 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,67),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,1376313),(25,12027664488512367419431),(27,972865490711117959),(31,972869339471618183),(50,8560262140434175893637),(60,77380144799411771631280288),(70,3189150858733424164177580376726053472253952017),(71,12987503176741796053024),(73,1544795152307773510),(81,72845455265533977341075596),(83,72845344589573134576918664),(88,70126147119328882568274118),(89,959366236768223379),(101,215421516141055859897210675204),(110,5903665252851260727429),(124,11437260579666835742739),(128,14647012062339038109700),(138,197370860912702),(153,2150128559605231334346751075393563),(158,118761551667348),(159,999920078253432979),(160,77380144848956864486310063),(161,8265100717857529208985),(162,15772164273),(163,96717644530288698296041501),(164,127558450086081),(165,4503234731599910820776388678795406),(166,2576128490155799620174094440783916),(171,77380144857964063808102545),(172,19647332235249631732432918),(173,12986944727638752878617),(174,1157564207287672980),(179,1058473467660541977),(182,8191075032088930598975),(185,3468280650071825137689),(187,127558449897625),(188,38386863152501987939377183),(190,117111142949011),(227,9445602263833278390417),(229,12987016787982039588881),(237,1031430430090764457),(238,62870599741582824055120008),(249,810742502202318980),(250,1026915284316102788),(251,1026919682631049348),(256,108209708009455643145977862),(257,1324114368627269638),(259,11678310534),(260,711654512695975969),(261,1080973868241920017),(271,307041168527758110209454997532),(290,318541185977412686956187226029941211709588),(294,13208337187765423038502),(295,1396146674501804047),(297,9445818439364976648352),(298,128452426897000134244352014),(301,1720444884026400823),(304,7969952816526467080339),(316,8633945523490613641361),(318,8634035592734180655261),(322,61662338040781445480423556),(323,8892384591956164354210),(329,1153060607929000124),(340,13023973324874504937527),(341,1049455823313764505),(343,160950945523586523114898718742),(348,84626873538978432130621448),(355,1878035133500973082),(358,11437373172956055117849),(372,12987079838376621506589),(374,77379886400846562447302801),(382,8633945525139679756445),(385,8633927506343123763357),(386,1153060604975915181),(388,9335106447525364908189),(402,8633945526239057166495),(406,1058473470344962217),(407,1139529467276009625),(414,1058463014783000629),(417,7121298999746992791697),(422,28412966809700322869960735),(424,1031423831812808851),(425,887298196832829572),(426,896305396087570564),(431,99136086627470547662479430),(433,247610980104290664207699984388),(436,8560262142083443769477),(442,954875284611965060),(443,1026932878649892996),(444,1026937276696404100),(445,1026937276964839556),(451,86441664383096057816621070),(453,13423403142),(454,13826056326),(460,92367500484719),(467,38387453493361538668937248),(470,72846340826363998915141768),(474,15053020595190753755202),(476,923326993851793540),(478,16913358933),(479,932334193106534532),(482,986377388634980484),(484,119860593524899),(485,1585320401457225760),(487,15053034108739421585474),(494,1153060608197230765),(495,108211847831768195266109472),(496,1139543209762267200),(497,1044928031409709095),(498,869298644079050780),(534,15089914069593136472110),(542,125359158239381),(553,8560320682280120287364),(565,96718751334932021088870425),(566,1135039063399170237),(567,96716463925156082222342169),(568,66498041337256560517398676),(571,12987079838376621940768),(591,11437553318590484504598),(609,122407650373614628820762655),(616,15034212510),(617,38387564200849228427763774),(618,8302039255746795020441),(622,12987449133546267705376),(636,72846340934460285912645768),(645,9445872502353593598133),(646,1049450876786745509),(661,119311306506264),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(702,14462814868921438027822),(704,16040706222),(706,232759024105024499357919133716),(730,9445746396616225054880),(743,1720444884026613847),(759,1751936540138848260),(760,138550545711189),(761,1787965337157812228),(762,1153027620096827559),(763,14499618272979467206722),(764,1823994134176776196),(765,1842008532686258180),(766,77682782123221293123051656),(767,188574767759422),(768,3210048751589394792470),(769,11843318661460032880688),(770,1860017436120891414),(771,21763099804354644795244548),(772,3252489),(774,3252501),(775,7084274891259944075280),(778,3449113),(779,2695449),(780,3514649),(781,3547417),(782,3416349),(783,1866120348840281120601586962432012),(784,3547421),(785,3383583),(786,2547999),(787,3547423),(788,3252519),(790,1783483730447679532),(791,12876304794493026664514),(792,1819512527466643500),(793,1842030525603495980),(794,14942340130748496445506),(796,2531609),(797,141295700901952),(800,3547445),(801,141295700410421),(802,3137847),(803,1720444884026662999),(805,3547447),(806,3252537),(807,3252551),(808,1540278906014588953),(814,3547457),(815,129202415255684),(816,1540282755446136857),(817,80273342496875),(819,314470925933248783541657018376),(820,3481929),(821,9445602264933595340953),(822,92368775725188),(823,14610298737421724516418),(824,1026900988382969956),(825,900800198816596040),(826,954843394345042004),(827,3416405),(828,227055460081686),(829,1139536612759609513),(830,3449175),(832,28412966809694825110355993),(834,119302783664152),(835,864771401797632064),(840,3514721),(841,1134987379439861884),(843,3383655),(845,3449191),(846,3481959),(848,68916741616796746657218708),(849,80273342496894),(851,1139539913172844628),(852,3481969),(853,1080944183911415920),(854,314466089639638478173122199577),(856,80273342496854),(857,1139534415280119956),(858,80273342496822),(859,3416445),(860,80273342496870),(861,14130714927699797540944),(862,684627416702812184),(870,657604719426961424),(875,1044961021658767556),(876,77380587593325485431103688),(889,4685909891719199383574),(895,1031441426146336915),(896,1008886589873487968),(909,1026920232118288521),(914,117110136406169),(915,810728206269186100),(927,633901773527669425849167741100),(932,972885831676248197),(943,7969754636150751002757),(945,9445818463007429492910),(947,1058473471150555336),(948,11437373174605389684767),(949,77380587593332632860598448),(951,1544768760807088150),(952,7969898756287098986646),(953,1724912745901907990),(954,4685909891719199383577),(956,9445872508951535820957),(958,1616862092798517342),(960,815235655193903188),(962,118761551700173),(964,139104396026076),(966,140752858128585),(967,125906229469332),(968,9445872508401713119436),(969,13208440776058035019846),(971,11806208974138932191257),(973,77379665039928123292680208),(979,574473093641759578005508784260),(994,959359089875525766),(1007,8560320693827206938773),(1008,900818887359651892),(1020,981901280825409620),(1021,1080962875139153972),(1033,77380107761785892322017296),(1034,4362592287),(1036,117110136447109),(1038,810733703222796349),(1040,77380587588826833874518229),(1041,8633945523490613698722),(1042,106389641527147772022104089),(1043,8707908163811224748200),(1044,1265559328744988697),(1045,9334917296341484306460),(1046,5192923326925279062997258722361504),(1047,99136086640987943144554504),(1048,4685909879624235917343),(1049,76170591758970140203647124),(1051,9445872508401712857269),(1053,1026924081684324520),(1108,96716463916146683877261343),(1109,19647258430258387018293270),(1110,1540287703718486089),(1111,2892057),(1112,846776247090651269),(1113,1139541013221933168),(1114,232759024105024499357919133704),(1115,29319661174406345270697992),(1116,11437553313092724842521),(1117,106115020071065),(1118,3383639),(1119,2810185),(1120,3383607),(1121,1265545583910117398),(1122,18740416487078581047050260),(1123,38386530966984125631946777),(1124,1720444883153903647),(1125,84628017358724685541613588),(1126,1720444884228038718),(1127,869283249304879120),(1128,837758051981418645),(1129,9335137996365947896008),(1130,28412966746631784064270356),(1131,139102986444981),(1132,8302039248048467902494),(1133,11437373172956122243103),(1134,3383679),(1135,7822108621017824526366),(1136,981897982155882520),(1137,572008835561537558),(1138,69824827285535),(1139,972894630990479493),(1140,8744567407048492089396),(1141,141304223498304),(1142,141295566454848),(1143,16912810069),(1144,8302007698110253547656),(1145,7969862721992052097160),(1146,977380080823631924),(1147,119307279958088),(1148,119302649348120),(1149,119307280056392),(1150,119303454654488),(1151,990910679572979865),(1152,140751985516713),(1153,6641516985454590230580),(1154,1153060609002873052),(1155,977373488384573524),(1156,29319919505397767626555414),(1157,4685968444013859799072),(1158,38387564200849228897583136),(1159,1855536379099480096),(1160,1445708813008764960),(1161,2941271),(1162,15200554017583746646048),(1163,1139543212447015108),(1164,1062975419631304873),(1165,1589840493960421446),(1166,3579091739247999762464),(1167,2892097),(1168,4685981958661636341798),(1169,1013428677710029001),(1170,1058473467928977508),(1171,1720444882952658999),(1172,77380587521269540660617424),(1173,3137857),(1174,17614096571487847391846150224063021060),(1175,15237402452140289875993),(1176,689132662241525788),(1177,1044931332160127112),(1178,977380085454143540),(1179,314470926191642825358326612016),(1180,93089686457302246463143956),(1181,756688860037677108),(1182,7379386762146062336052),(1183,7969898762884168753285),(1184,3023207),(1185,9445872508951536042172),(1186,38385793097218428873474073),(1187,8301940149613870915732),(1188,9297848145814540156980),(1189,689132665060360244),(1190,125906699329705),(1191,8855126288044705611828),(1192,262470492037476332793191841836),(1193,117110606307475),(1194,9445818439365111021737),(1195,1153060607593291957),(1196,140754468700221),(1197,1153060607593193629),(1198,314466089898014505589134327839),(1199,1139529467276009620),(1200,756693258621624350),(1201,8560262140434176327816),(1202,3416373),(1203,9445872508949925167261),(1204,119307279974472),(1205,77379812613877415105822880),(1206,1153060607123431581),(1207,139100368904340),(1208,139102516584605),(1209,38386604798998067085049887),(1210,725163659089330240),(1211,8892375584755768656008),(1212,725165861937872926),(1213,127554691555464),(1214,11843246591219194896409),(1215,77380587593335931865440464),(1216,139103321890973),(1217,1445725306958438462),(1218,194070111248406),(1219,3579091736498750619670),(1220,689133764974657566),(1221,8892235973167320187016),(1222,9445872482559699689625),(1223,11474167581912007639072),(1224,125357748363336),(1225,106389051217826614903808017),(1226,756688860038013012),(1227,11437553318590484504614),(1228,38385793119740826197737504),(1229,138548666081304),(1230,7969754636151019479173),(1231,68009936571621333592703129),(1232,1044961021927170212),(1233,125354526547992),(1234,111225344864159680946511889),(1235,12987016787981436035104),(1236,3137879),(1237,210562785665094),(1238,3449161),(1239,160950945671164970507236982804),(1240,257520848090832965900962103304),(1241,4685896367175817945126),(1242,76171182126846890114384068),(1243,9335106447525834768546),(1244,125354527137816),(1245,1540300898059345990),(1246,138548666343448),(1247,125354526810136),(1248,76473118411316372855619716),(1249,11437553318590417379366),(1250,194072325898302),(1251,129757943210053),(1252,3514711),(1253,2810167),(1254,103366241001619),(1255,1855536379099578448),(1256,84628017399257631876653064),(1257,574473094970082794893888102536),(1258,116558433525784),(1259,13023694084103609974816),(1260,240188780772618394743259725856),(1261,12987016787981905764384),(1262,1544788004811014176),(1263,3210048754887929675798),(1264,26296719400042470800932886),(1265,119311307178056),(1266,77379886400854259230040221),(1267,129659360427713059084247062),(1268,12987016787982039646225),(1269,810733700538114069),(1270,5192920853161189796119410466226348),(1271,9445818460804647608401),(1272,792726454291046533),(1273,240188175867022762855245283336),(1274,11437553318590417256473),(1275,8633945525140149616802),(1276,648587622084124745),(1277,3023201),(1278,138553766936661),(1279,141295700902000),(1280,15301853269),(1281,999920078253449373),(1282,12080627797),(1283,15302197333),(1284,12080971861),(1285,7859218291844841676948),(1286,12148121748),(1287,125356405981269),(1288,105565196558400),(1289,98960409042969),(1290,105565196328985),(1291,12138209819673881640968),(1292,900799097895395409),(1293,57126430742550716526936096),(1294,756683907134595081),(1295,1139538264442904740),(1296,864776896871931929),(1297,7822131125818600448055),(1298,12986944728737324982289),(1299,12986944728738600329247),(1300,26296719373020321737285652),(1301,106390158035979087915786269),(1302,12986944728738600034329),(1303,139103322153108),(1304,11843061914494528815112),(1305,160950341060645181805954252820),(1306,160950945523554989120541605908),(1307,93694961046367352297668639),(1308,4685909894469454970912),(1309,711616573504430103),(1310,141304224088128),(1311,106389641590200916993515552),(1312,15301263413),(1313,125357210992693),(1314,15302197373),(1315,15200680120022714261529),(1316,1044961021926867077),(1317,125358553669716),(1318,84626873647068671813681157),(1319,12138209819673881657352),(1320,16912810037),(1321,11275083871),(1322,125356406186036),(1323,7859218307239346413620),(1324,279803768798001336046537932822),(1325,38386973832974677473230877),(1326,9297861642867715055701),(1327,9335137999664684073136),(1328,116561117970485),(1329,140753059258521),(1330,7969898750789071061137),(1331,7969714099905478246416),(1332,14228103222),(1333,1153060607928795293),(1334,905316444572688532),(1335,116560313163828),(1336,140753059455129),(1337,123159530176565),(1338,127558718431396),(1339,16912465973),(1340,141295700672565),(1341,215427259092159913787543232537),(1342,123159530414176),(1343,7416352313389977116820),(1344,1720444882482896927),(1345,31435281403777291066195976),(1346,103367843513964111937658905),(1347,633896029395861152452834492561),(1348,702608274738061333),(1349,1139534415280120004),(1350,139103322153156),(1351,1720444883154198590),(1352,8154415732221512163463),(1353,1720444884228038750),(1354,168797668150216573936684183442075429158916),(1355,38386973832966430800666646),(1356,3137895),(1357,12655038453846748414014),(1358,1153050710176604284),(1359,125357211164736),(1360,140753059455189),(1361,77379886400860856299806865),(1362,1540300898059345942),(1363,9445602264932722991264),(1364,176480139853886),(1365,972877036053012613),(1366,1720444882482815007),(1367,68010305438936717872816274),(1368,77379554481080115515695264),(1369,77380587521266241387438240),(1370,633898146528692006745246269599),(1371,7969898751339095335045),(1372,138549069316191),(1373,972865490711134341),(1374,846776246755106969),(1375,77379886400857008009109649),(1376,84627500849877976820662289),(1377,12618036865012607426579),(1378,210562785665046),(1379,1153060609002873020),(1380,1080980467325198420),(1381,1080973869248733255),(1382,1139534413736353949),(1383,972894630655205529),(1384,1080950779504418839),(1385,62871559003799854343397511),(1386,9298023808193663434908),(1387,125906229297285),(1388,1445725306757038142),(1389,15302295720),(1390,10604437637),(1391,1724930340168450070),(1392,170982581846078),(1393,38386604799000266108305439),(1394,96718751334932020552007711),(1395,14942159953224739758086),(1396,1720444884026351671),(1398,633896030576466281221019943071),(1399,846776246755074181),(1400,9445872501801958678696),(1401,9335106449725394895010),(1402,972894627433619589),(1403,972894628239057029),(1404,123314603042287727034376258),(1405,16175079625),(1406,9298059818841827450941),(1407,1067469673342738564),(1408,140754468823260),(1409,1134993975838171159),(1410,9445818439364506919072),(1411,139101174407316),(1412,13208332683068834390054),(1413,1657386792460812336),(1414,4685909895569302077472),(1415,1153060607123488925),(1416,14093884489946423025695),(1417,1153060607526084765),(1418,65289669037080275546341511),(1419,990910679572979869),(1420,1139529467276402889),(1421,990910679572979845),(1422,13208364209916567281737),(1423,13826056343),(1424,119860593524862),(1425,62871559003799854209179781),(1426,77380144799411771899814089),(1427,232759024105051520956086042646),(1428,1058473467122982964),(1429,138553767657556),(1430,1139542110049312935),(1431,980480551227314684194674253890),(1432,139101174407332),(1433,3456759802610970293229149224906298101430632452),(1434,210015244607582),(1435,14094897809208430420000),(1436,108312969494662),(1437,9445872495205224456360),(1438,1481732110858772505),(1439,76170185763930494244798588),(1440,3468379733113595944991),(1441,8560262138234951237713),(1442,119860593524822),(1443,314470018906806646048475709472),(1444,1860020734723022870),(1445,117110941851805),(1446,210022760964190),(1447,1400689309610598431),(1448,8412688192242478907524),(1449,128104446869604),(1450,122408425186410819356295234),(1451,119688342092277903713206338),(1452,12987070831177568362525),(1453,12617949347),(1454,7859209291242790887558),(1455,7969808679346279424133),(1456,240188780329855988082560630792),(1457,77379074744117759553290256),(1458,140754468438109),(1459,138553498312800),(1460,8301994206003069091976),(1461,9298059812248247607377),(1462,15301845094),(1463,574473094970082794893887996036),(1464,15237582597774652137494),(1466,15237289858851003482134),(1467,972894630655205523),(1468,77380587323042429324140598),(1469,1031445275444158665),(1470,53198639737299335484866695),(1471,711616023815725079),(1472,1157541660789178452),(1473,1080983215097413656),(1474,3579082729297818148893),(1475,1544791853705510950),(1476,1031441426146336916),(1477,132505648308417),(1478,140753663336649),(1479,12986944728737324990481),(1480,12986944728737324933137),(1481,14228455549),(1482,16912810085),(1483,77379554463060768935116959),(1484,16913358949),(1485,15302197301),(1486,756692158841544836),(1487,120960776315013),(1488,1860056472676524094),(1489,9335065929974743072916),(1490,314470925933311835585707712529),(1491,10603995231),(1492,38387564200851427920691238),(1493,103365368512564),(1494,3579091739247999451158),(1495,60452489523641072220823584),(1496,1860043277261791305),(1497,14228455477),(1498,14228455525),(1499,756658069886468118),(1500,117110606307481),(1501,279805582297411222430007156758),(1502,7969714103204348756103),(1503,972864940955279495),(1504,14093884491596093440062),(1505,115457101755155197662339103),(1506,6678478043542895771780),(1507,12986944724889504325663),(1508,38387195238943407693439008),(1509,4685981958111276752918),(1510,33249297426092078395867158),(1511,1031448024491663561),(1512,227054990180374),(1513,1540287703248609302),(1514,72846488539933675269521582),(1515,38386973688830349721944086),(1516,8276094660117651752209828521984032),(1517,1400689310684733502),(1518,1544804497015447583),(1519,31133566520765789206003734),(1520,12617996332615760011289),(1521,84626873647068672082255894),(1522,84628386334138555909193748),(1523,905320293467455641),(1524,1013428677709635732),(1525,77379554490089514531545245),(1526,96716463925153332906426393),(1527,111225344864159682557190192),(1528,1044961020786155653),(1529,1013430876733087897),(1530,14093884489946423287870),(1531,8117540287063193264261),(1532,1445712111543705673),(1533,28412966746644428917776404),(1534,117111143178393),(1535,1008926177124515936),(1536,140753663467736),(1537,1153060608667295957),(1538,38386973832974677473501213),(1539,106390084249006641368277023),(1540,990910679573209293),(1541,1044931881915957381),(1542,954848886466486293),(1543,28412966787177375252815892),(1544,119687567288493311217205314),(1545,8117526769666905809044),(1546,140754468823228),(1547,15772319869),(1548,972865490711109768),(1549,15772319797),(1550,71028561330444216144830526),(1551,8670947100776257691751),(1552,140753260740732),(1553,7969862721992052097172),(1554,7969898756286629200020),(1556,8744788136213569904788),(1557,1031443076219478164),(1559,1058467423031206044),(1563,1139543212447015076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721193,get4 s2721193 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721193 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c2e081650615 0x39c47f820d025e 0x51411882270e4a 0x15cc5fa420d8b72) (w 0x17642ed889910f2 0x194c46e85a9113a 0x1f5415d833d0662 0x21ac3f88317041a)) (q (w 0x514447880b04ce 0x228460d81458b72 0x83619681670e22 0xa7415080df0615) (w 0x216c1068b28844f 0xcb40b38711028a 0x11fc61041459142 0x5143db416788ea))) (q (q (w 0x8360d48336828b 0x30645df899d0cbd 0x12642d5885a865b 0x22742ed8b01133b) (w 0x2fbc2c588790aae 0x99c58e86970d4a 0x22142a488490a5a 0x151444c85730a7e)) (q (w 0x223c45081450f6e 0x24943db414590d6 0x162e15f8bfa8aaf 0x2282492c98f0599) (w 0x16a43ea498f862e 0x22840c28a3895d7 0x307c0b3837f0692 0x21e442d886b1092)))) (q (q (q (w 0x5dc22f8467111e 0x154c0a2859d1132 0x1a9a0b3c5b90aa2 0x184408c85af033a) (w 0x21ac1bf810517a2 0x30bc44780bf1092 0x171418087d50e6e 0x154444e8a9d182a)) (q (w 0x2b1432346a78b72 0x21ac2b984b9020a 0x22644478b019142 0x15442a981450b3a) (w 0x2dce0b38b298e22 0x16e460bc457182d 0x2dcc60b88789837 0x16e40b387110d4e))) (q (q (w 0x212460e888e8d4f 0x1194233887910d6 0x154c0a2859d1132 0x2ca45b9c5b90aa2) (w 0x2ca6353880b131e 0x223c39b837f14f5 0x1c442a885c50942 0x1a9c405898f16e6)) (q (w 0x115c42d84611092 0x16e4594887910d6 0x1a9c60d889c8d4f 0x1a9e3f88b2910f2) (w 0x2a743ea82bd0fe1 0x306c43c498f8d4e 0x167444c888f1602 0x263c2a88553028a))))) (q (q (q (q (w 0x5160b387110fe2 0xc5c15f8b730e21 0x202c35388a10fe2 0x22ec4194145828a) (w 0xef20b3c0e708be 0x2baa1dec1450bba 0xf1c1de885b02ce 0x5142f485dd113a)) (q (w 0x19843f841678e22 0x15cc32386bf0cfa 0x223c0b388a10972 0x17a443c85e71132) (w 0x1f520b3c86b028a 0xccc168833d1772 0x1cdc36281a30cba 0x1fc418b832f0baa))) (q (q (w 0x15cc0b3880b08be 0x12e42ec8899111e 0x176c43c88a110d6 0x22fc1af433d828a) (w 0x100c1bf88ad110a 0xd7e42d88490ece 0x2aec057805d0cbd 0x6b40bf8129025a)) (q (w 0x3dc08487370eae 0x19f4348844d1456 0xc5c2ea86bf0d86 0xd7c23387f1064e) (w 0x202c118822d10b6 0x2264447857302ce 0xf1c1e184cf0bb2 0x21e4450886b0972)))) (q (q (q (w 0x23fa0bfc1450bb6 0xaec3ea80e702ba 0x5fc22f833d0fe2 0x5760b3880b028a) (w 0x5fe25c84031219 0x41418b87730ba9 0x15cc3f8822d8972 0x22842ec8899111e)) (q (w 0x59c405815d0e22 0x21ac0a285db10f2 0x51415f87f0828b 0x57438881671016) (w 0x1f542d28556828b 0x5160a2889d0b52 0x18aa0aec8bd17a5 0x2c720b3c2010bf2))) (q (q (w 0x14844d942018d2e 0xafc11684b9152e 0x243a118c105062e 0x16b43ea43278806) (w 0xcf62ee8c1505f6 0x1eda1afc1e30531 0xcf41dec8850a7e 0x5141de8b99028a)) (q (w 0x1afc33e88ac867b 0x24321dec4b90c8e 0x136a1e1c4bf0322 0x21e21e3c4030972) (w 0x1a7c34883c7133a 0x21ac2b98475163a 0x14b42a885c51142 0x212429f8885111e)))))) (q (q (q (q (q (w 0x5142a288990a92 0x51429f88851732 0x15464a08b1c899f 0x10fc22180e1095d) (w 0x1cdc036832c8aa7 0x68c38886e70eae 0x6140d481ab032e 0xcb40bf886a865b)) (q (w 0x21e419e880b0b6e 0x226426788a10bb6 0x223c2a488490a8a 0x22145cc81450f6e) (w 0x5160a287b70a7e 0x249a196ca310671 0xcf618b81050ee6 0x133e1bf89ab1525))) (q (q (w 0x13f22abc4b917c1 0x11e457c462b884a 0xcc223cc4df09c6 0x2a4a32fc2e304de) (w 0x121c51646a791ba 0x41401782b48dcf 0xc6418886308e23 0xc662b98b1c8623)) (q (w 0x254200fc01f088d 0x9b6125826d061e 0x225a39bc2fb1055 0x4e40bd47578b12) (w 0x1ede06f896e8ecf 0x1f5617d85e30695 0x24402247f183a2 0x1c7c3bc87d6808b)))) (q (q (q (w 0x21dc25087348ef3 0x20ae0dc87189017 0xcca419c1070565 0x8ca0a8c15302a2) (w 0x5141924153828a 0xc960a289e48467 0x27b22fec1450bf9 0x5141844849828a)) (q (w 0xc0e0a283028613 0x27da42dc1451369 0x51417e486b828a 0x21e60a28ab485fb) (w 0x2bb2442c1451545 0x514579488f828a 0x22760a289b69133 0x22450c145150d))) (q (q (w 0x5144164009828a 0x9e60a28278905b 0x4a007c145001d 0x51413e4013828a) (w 0x22ee0a28abe84fb 0xbb2143c145050d 0x51441142ed828a 0x5160a282449047)) (q (w 0x1c9a122c10d0d25 0xc4c31848bf8012 0x20b65ad882c9283 0x263e20b840b1641) (w 0x24009800f0d71 0x6ec0d886c8933b 0x3c45f460f8c1e 0x77c15048bf8026))))) (q (q (q (q (w 0x26ce02d82069357 0x14ec0f385610a31 0x7ac4b5886a8a33 0x24009866c8ac3) (w 0x26de4118348936b 0x208c2e481db0e7d 0xbec3ea8253060a 0x2640a581828e7f)) (q (w 0x31c37d4099821e 0xb6c318414b8f7e 0xb9438e49e585a6 0x251e0e2894693db) (w 0x27de38480c70f99 0x113a516c1a50d91 0x32437c43818702 0x1c2a227c9eb0dde))) (q (q (w 0xe024f5c7cf018e 0x20ac39743818216 0x6d4364482b92f2 0x7043654979835a) (w 0x4ba4bcc9790e32 0x258438e4a7b80da 0x2a1e18485c892c3 0x2a7613b828302a5)) (q (w 0x54a551c547042a 0x5bc0b580830272 0x6fc3a241398612 0x1ea4231862a82d7) (w 0x1024369416f8d9e 0x27a60d589e8956b 0x512544ca890df5 0x3a435e4145826e)))) (q (q (q (w 0x23c255fc6ef01ae 0x3c4da4aeb88c6 0x3044b7873c936b 0x5ac3f44aed816a) (w 0x1cfe2f1873e82d7 0x76c2a088230435 0x43c09341db83d6 0x4340a24af380b6)) (q (w 0x2c0613f8232828b 0x223a335c66b0696 0xbfc1778b299046 0x2e665ad873e96e7) (w 0x2f86102805b0421 0x14ec0fb4c159046 0x24b260bc2110432 0x440a2492d86c2))) (q (q (w 0x2bae0398aea828b 0x306e26584cd117d 0x30762ef84110a01 0x160260fc05b0ce5) (w 0x37c4a34c21881a 0x309e13982fc928f 0x4a2616c20f025d 0xa843b24c2f8372)) (q (w 0x244c5e94c3183be 0x30ce23089009227 0x1c5a61ac9fb0b1d 0x1c2261cc73d0182) (w 0x29aa61dc72f0182 0x119c3b84a6b8bb6 0x19fc34e8b1c8ee3 0x30fe54987d0987b))))))) (q (q (q (q (q (q (w 0x11320f3c1e7143d 0x194250fc1090976 0x65c5d64b87970e 0x3072620c1090976) (w 0x177c4824c1d899a 0x157c29d85129887 0x2af61838abc988b 0x1cfa623c3d706e9)) (q (w 0x22744a64c4983a2 0x312e10b821b04ae 0x31360f580730a82 0xafc0cd8317135d) (w 0x31461bf8a28989f 0x23c2629c10d0d69 0x16e262ac05b021e 0x1a8a62bc5450bca))) (q (q (w 0x16c3494c5980b6 0xc0c1524c5b80ce 0x17f42dc4c5d81be 0x304262fc53f08ca) (w 0xd641b081070be6 0x272421a8bd30896 0x149c34c869f0cee 0x1a4c015889306fe)) (q (w 0x1e3c24080b501c6 0x95c43e8c5d0e76 0x86c10b8c5f03f2 0x14fc0f5835118b6) (w 0x1fd43cc884d1112 0x41e00285a70b56 0x81a1acc37b0765 0xa8412b89d30086)))) (q (q (q (w 0x1cc2a48be7042e 0xf9c1ac436188ce 0x27f21accb6f076e 0x16e42fe85278b4e) (w 0x41c2a4807308ce 0x141426a84fa820f 0x17141db83bb07aa 0x197435744d58f22)) (q (w 0x67c4d283350d33 0x2f8413382750dc6 0x22745a983170ae6 0x222c443880505a2) (w 0x315c62488370b72 0x1cc43c385db08ca 0x68c402469f957a 0xa7444582fb1472))) (q (q (w 0x21cc240888106fe 0x34c07186710d3e 0x210c3f587310542 0xf1a34fcabd0b56) (w 0x1a944d243c79236 0x3dc0e78bd10dc6 0x83c2b9812b025e 0x119462b85b9110e)) (q (w 0x21ca107c37f0bb6 0x2014398820f180a 0x222c14f82fb060e 0x20da107c88106fe) (w 0x246e2ed846518ae 0x201437185d91175 0x68c0d08753110e 0x120448e8b85078e))))) (q (q (q (q (w 0x1cc448d88730972 0xdfc10780df0536 0x210c3f5888b1102 0x41c34f81df0b56) (w 0xf1e2df8512841f 0x1a7e0f5897b1895 0x7ac34f80671381 0x41c219820f0a7e)) (q (w 0x21cc52d8730841f 0x37c0c285ab1116 0xe3402086a1025a 0x7a45b7835906fa) (w 0x1a7c2dc83610bb6 0x83c2a4807308ce 0x307a083c433020e 0x169c426420f80ce))) (q (q (w 0x27062b983bc9237 0x26a65e989a91199 0x274e2a285d90b71 0x296e08282bf093d) (w 0x2d4e06089810e61 0x1cc440282d1189d 0x176c4c088d70b92 0xc5c0cd833697cf)) (q (w 0x297c4028267057e 0x1cc427884ef0e7e 0x151462b898117ce 0x22043c38573110e) (w 0x2d4c58e888b0ae2 0x1a0c33f865d0d3a 0x13be082888117a6 0x222c44389c11101)))) (q (q (q (w 0x13bc234887313a6 0x16ac42187eb0e16 0x13be08384330a4e 0x1454289802515fd) (w 0x1cfe36088cc804b 0x1fd257fc3170d3a 0x941504be78b4e 0x14fc60fc1eb004b)) (q (w 0x13be21984ef1897 0x13bc61985db0a4d 0x317e08389be98bb 0x2422630c5a710f9) (w 0x318e25b83f90706 0x2012632c1911759 0x169c4534c678b4a 0x31ae2d5887298d3))) (q (q (w 0x25be05a896f1511 0x1faa544cc6b0eea 0x6a42c58c6d8b56 0x28045448c6b0972) (w 0x1d4c2ee879a8b17 0x56c2d581a7100a 0x113445e8689175a 0x11d446b8a9e82b7)) (q (w 0x12e4636810502b6 0x149c2c58c6b1402 0x56e0838c5d18be 0x149e289836708d9) (w 0x152457d829d0a2a 0x7f4292458b83d6 0x1c437545758aea 0x4143798c689513)))))) (q (q (q (q (q (w 0x162c4de8c6117ce 0x273402f8692953f 0xf9439d81db1162 0x11fc2408799101e) (w 0x76c0d38a8898bb 0x12e43cc880f175a 0x2f9c63481050b4e 0x2a7c4de8c6118ba)) (q (w 0x56c27781070b16 0x2a262ed8c32937b 0x120451582a913b1 0xc5c0cf87090972) (w 0xb4417d8abf0dfa 0x1c5c14e86c70f1e 0x200a154c1eb0df6 0xb4417d872f189e))) (q (q (w 0x1e3c14e80b501ae 0x1fa443f8701020a 0x35c39049d983d6 0x35c39e4a9f8d6a) (w 0x2a7c08286f30d46 0x1fc03d8362953f 0x188433b8155086a 0x2eb434a868b0206)) (q (w 0x1fdc36984b91456 0x1ee24081a9000a 0x26bc3ae84b102d9 0xafc5c28bad0de6) (w 0xa74168807b020a 0x76405480af015a 0x2a7c0a7848101e6 0x2d4219832b0352)))) (q (q (q (w 0x1c8c4e6868680f7 0x11d424088d70e6e 0x2a659887dc80ff 0x1cdc36489cd0d99) (w 0x2042056c19d034e 0x2b45d684b91662 0x1ec03f80a9020a 0x2a2415489d90f1e)) (q (w 0x1a7c02f806b00e2 0x56c28381eb137a 0x41c277838f0a92 0x1fe086872680f7) (w 0x6fc44782410695 0x2be1338ba48153 0xcda081c7a70431 0x12ec63241078d32))) (q (q (w 0x1ec2d387d882db 0xd8e2d587ce83b3 0x176c23285b90a7e 0x144418c88e889df) (w 0x1fea310c50706ae 0xfd458e857112fe 0x14fc3ed86210722 0x19fc334869d06c6)) (q (w 0x1f8427786f90ca2 0x2a242ed87c70fa2 0x1ec0ec85bb0f7e 0xd8e03d83628c43) (w 0x311428881ed188d 0x16ec3eb88e90f12 0x26ea345c53f0a0e 0x30fa39bc7db0fc2))))) (q (q (q (q (w 0x12e439b89c90d86 0x1cde219868b0fb6 0x1c7c09681ad0e85 0x113451580f70212) (w 0x1afc361867d0d22 0x1f5c3e083171782 0x16e44e987d10bba 0x1cdc25c807308ce)) (q (w 0x1be41b1853f0fb6 0x18843e681d90f7e 0x1bcc3e0473780f6 0x2eb23d3c7bf020a) (w 0x1e243bc8475033a 0x1f5a3bcc5dd0b06 0x27243618779187e 0x1f6c25c87a7089a))) (q (q (w 0x1f3439b810506c6 0x1ec3df81d90c42 0x766135833680f7 0x2faa1b1c76f0899) (w 0x24c22546218942 0x24e1c184c50af2 0x1842225c46518ad 0x7ac622415d82ba)) (q (w 0x1cde56e87488af3 0x24023a4c19b18a1 0x48c14f477988ce 0xf8417d825312ff) (w 0x16ac44349af93a6 0x1de462589af137b 0x1c41d649af8866 0x8cc1e081d5071a)))) (q (q (q (w 0x1594548843d095a 0xa7c563816307b6 0xd2c1a285c716b6 0xa2c46b846905f6) (w 0xeb62a289d307c2 0x14423b7c76f17a5 0x22fa1d0c5a30742 0x8ca24ec48d093a)) (q (w 0x15a62e383470ad2 0x9124e6c5af00f5 0xf9c1c64245821e 0x1e4a548c3af0766) (w 0xdbc28a4abf86fe 0x43c62941ed83da 0x43c08686a297cf 0x1f8c53f872097d7))) (q (q (w 0x139448f833894ff 0x311e08a8524923f 0x81a456cc3d1159 0x86c10b8c3d84ae) (w 0x12ec18a8b40989f 0x99c2c74b418576 0xdfc5414c5187ea 0x144138832c9507)) (q (w 0x28c4199432d834a 0x1e623080789463 0x84a629c18f0231 0x210a62ec1df03c2) (w 0x1c2a62fc70b0ef2 0x16e2630c87302ee 0x2bc3694c658a7e 0x21cc6198842815f)))))))) (q (q (q (q (q (q (q (w 0x1fa461987e298d3 0x2a6654c8bc098db 0x31be0d58271066d 0x54a638c0970149) (w 0x31ba639c28104ea 0x31d620481ab1222 0xe42134c269168d 0xe143004c7787ea)) (q (w 0xaec24f460183fe 0x2506187894098f3 0xbfc1778233136d 0x2f024dbc1b70cd6) (w 0x2a740a04c7b8636 0x157c56382f50612 0x132460741418a76 0x306408786a285eb))) (q (q (w 0x119c0398ab70ee2 0x27043864c0f835a 0x30d44f44c7d8e06 0x21d261ac40904e2) (w 0x140a63fc5b908ca 0x3fc6294c8188ca 0x320e064873c98a7 0x32160ef8c450f29)) (q (w 0x12e40848ac51621 0x321e1198346958b 0x15cc56286f10362 0x1bd41808ac70e26) (w 0x2c0658083469913 0xd2a645c1b1064a 0x6fc5b98b019602 0x2c060df8b0096e7)))) (q (q (q (w 0xc0438583dd1911 0x42e085860087bb 0x18063f585370fe5 0x1faa644c4670f51) (w 0xca2646c7e30a7a 0x8fc1a58345036e 0x150c2b58221044a 0x24d41ed85b90a7a)) (q (w 0xa7c2e485c70f8e 0x323e17d879e847f 0x1e7a648cac50e95 0x119c2854c9395e2) (w 0x325e42287d1192b 0x3266233853d0b71 0x23ec09185691921 0x1f8c425850b0ae6))) (q (q (w 0x325c64c87c70eee 0x2bc247dcc93158e 0x23ec3ed884f192a 0x273437b8c8f047e) (w 0x323c5d5423f8b5e 0xd1c182823291f7 0x2e143aa43058faa 0x1f5643a87330fda)) (q (w 0x1f543dc89c10f5d 0x119409185690f7a 0x1e7c5ad80df0a16 0x172423a8c93158e) (w 0x8fc47d86f7191e 0x27343d185af139a 0x2352091c9cd147a 0x24b211fc0ff0322))))) (q (q (q (q (w 0x15a43a0434f869e 0x235411f87d5830a 0xa7c0828af1016a 0x843b087a105f6) (w 0x273425c85af0f3e 0x235247dc5dd0246 0x24b607f84c9030e 0x28f62ee82fb15e1)) (q (w 0xd8e264832106c5 0x2d42b4892d0e81 0x28f428584f10e3a 0xbec4ab8acd053e) (w 0x1e7c01087610f5e 0x48c4e688fb0b5e 0x12ec11f41238bba 0x48c4e687bc847f))) (q (q (w 0x220a091c9cd0f46 0x7ac3da45698b56 0xbec14e85ab1106 0x20b247dc5af0fa6) (w 0x7442328c490a16 0x321a416c2fb0bba 0x23ec404492d837e 0x322437b41238246)) (q (w 0x2b3617f81f691f7 0x171c1a285650465 0x21d40bb870c95e3 0x31262d787d09757) (w 0x220464c87b31896 0x321e2ee84330e1a 0x119c29988d30f71 0x14b437b88fb0f62)))) (q (q (q (w 0x157c14583a09913 0xa2436343a18bba 0x242c0c281a10692 0x15cc5c286f10466) (w 0x1bbc24083a10e26 0x1c2c25c81e707ba 0x1bd437d871708d2 0x17742dc84d70866)) (q (w 0x14cc4d78a0e83cf 0x14b42dc84671086 0x16e42d7893487bb 0x1a2a4d7c1230a5a) (w 0x312c4d785330b5e 0x32240f3846707ba 0x14b42198c870b72 0x79e2d585dd0246))) (q (q (w 0x234c389846510f5 0x16e447e838f0a66 0x16ac0f38bab18c2 0x1774091852d0866) (w 0xbec1d6883683cf 0x20dc12984f10bba 0x1eca1d6c2fb11ae 0x1f4417d829d03d6)) (q (w 0x234a1eec8810b5e 0xe862ee85b90742 0x294c11f87d517f5 0x14cc3d484610f5e) (w 0xa7c56380b50f72 0x1ec43b0879f05f6 0x14b42ee85b90042 0x16e41d687ce847f)))))) (q (q (q (q (q (w 0x12e45e543ad8bba 0x14cc3e384610f9a 0x17742dc87d70fb6 0xe8433d81050a5a) (w 0x14b4219823f075a 0x1faa11fc1130246 0x8fc3d087bf0cf6 0x79c2d583dd0b5e)) (q (w 0x203423389d283cf 0x14c429787fd0f46 0x14cc406423f8dfa 0xe8629687fd11a6) (w 0x1e8c1d08c4d1421 0x10cc37e823f100a 0x79c403876d0246 0xeb61f087c0847f))) (q (q (w 0x14bc40683e11421 0xf760f388070246 0x17c05a80ad022d 0x1a7c150804700e2) (w 0x186c2d787c103d6 0x200c25c844d0d06 0x20141d08a8903da 0x8fc08287a307ba)) (q (w 0x79c40888070fba 0x2b6091852d0866 0xd8a091c5af0fa5 0xdbc5f841e78212) (w 0x25ec411821883db 0x1ddc039897a847f 0xdbe2d786f886c7 0x19ca1d0c37d16dd)))) (q (q (q (w 0xf760098009001e 0x5ae08280ff02d5 0x168a31cc6390531 0x95c2ce467b8ac6) (w 0x209c563425784be 0x1a2e29b85d90abe 0x249a3eac19b0e5d 0x17e44f2482791ba)) (q (w 0x159c25485c492f7 0x159e3228bc08953 0x306a4d7c1a917f5 0x2e5c24e84ff1566) (w 0x17141ea8790893b 0x2c2c2a8888c87ab 0x9ac4f245518a9e 0x2ace49786109423))) (q (q (w 0xce2585c4a1150d 0x1daa5c2c1ab1222 0x179403c476b8bbe 0x162e544858a80f3) (w 0x1ab2054c1df0151 0x2c04c46ad857e 0x19ae0db866a8133 0x932469c53711a5)) (q (w 0xaf4492424d83fa 0x8b615f822c924b 0x23219ec2bf0679 0x2e342b5408d8312) (w 0x2e7c1bb85c9048e 0x10fc1ec85b90a12 0x176c24c85c508ae 0x2c762988b1c8a13))))) (q (q (q (q (w 0x2625ccc2fb1731 0x3440a240998782 0x2dce2f18b72828b 0x1ca20b6c0ff02d9) (w 0x256e23a848112b6 0x22025cfc5ab1085 0x230c4654bab8b56 0x1184310871d0336)) (q (w 0x238c3d784b10bb6 0x1e8418b81050de6 0x8405682f50e82 0x2fee2a18a6297e3) (w 0x32645034c1b8bb2 0x3dc53286ce98c3 0x1ebc25c86f318ea 0x23943a08c610bb6))) (q (q (w 0x1e8418b8c1b0f72 0x845f886f711f6 0x23ee3de80ad0f52 0x29964398c050e61) (w 0x31da2a8c551112d 0x11d415984fb0892 0xe042a8834f086a 0x22f433b89ad1066)) (q (w 0x194c32a86571182 0x281a198c4b10662 0x133c3dc834f91a6 0xe061c784330972) (w 0x1eca21ac4131369 0x26a445943818702 0x12842d585cd0f62 0x28a40cd871d060e)))) (q (q (q (w 0x1e8418b8021020a 0x176c3d9837f015a 0x2f12224c3810f5e 0x2aac09486cf00aa) (w 0x3dc0dc827111e2 0x13043b787410662 0x1ee416884cf11ca 0x16ac3d888d30a16)) (q (w 0x11942dc852d0126 0x1ebc2ed84490dee 0x1e8418b87b30702 0x1ef447d838f0042) (w 0x24e05684331412 0x2732198c8471399 0x303c3ae43818a5e 0xcc2224c84f0e2e))) (q (q (w 0x31b2198c52d0a92 0x1efa260c4d70bb6 0x19f44dd45518b5e 0x2dd22e6c37d0d7e) (w 0x232c51486110a3e 0x1ec3e8849d030a 0x1f1c3a185db08c2 0xbd42d787cd0fa6)) (q (w 0xc5c08282bf0de6 0x25e43b842f5815a 0x113451589e901ee 0x1afc361867d0d22) (w 0x1f5c3fd85d5158a 0x240c49a89d30972 0xbd42d786f90f8e 0x16ec5028551062e))))))) (q (q (q (q (q (q (w 0x28e217ac093015a 0x2de433bc90b0a36 0x17643f687ef00f6 0x26f2459c4b9052e) (w 0x19da478c307129a 0x1ec47887390902 0x12e414b88971122 0x2a7c3c746779166)) (q (w 0x120434f805f00d6 0x15cc297890b0fd6 0x19dc3f787ed00f6 0x2b40d484b9052e) (w 0x13043fb87e30fd2 0x14bc03d44c18662 0x1fb43f587ef0fe6 0x1bec60d8363189a))) (q (q (w 0xcc426087e3052e 0xad21b1c09305ea 0x230444a84c18a3e 0x6a45f28a290c22) (w 0x1ec1b18105057e 0x2a2443f8297113e 0x24c05682f5109e 0x22ce297888a8cef)) (q (w 0x225460d8c4d114a 0x213c03d86770e2e 0xbd414b879d113e 0x16ac63446778126) (w 0x2b43798c6a91e3 0x1ac4ec48fb820a 0x2a2447d869f00be 0x41405686f30662)))) (q (q (q (w 0x176c62588f091f7 0x41437988fb1082 0x317a478c0ad0866 0x26f42ec88fb8b56) (w 0xaa602f82a89207 0x1a7c6428c4d00e2 0x240e26b83311206 0x2eac5b785cd1781)) (q (w 0x119c039836103d2 0x173625c8433137e 0x1a7c03880730551 0x135c19889030b9a) (w 0x1a7c1a8820e8553 0xcc41548703173e 0x31342978872841f 0x1c2443a887b00f6))) (q (q (w 0x176c42088770f06 0x83c47e89d30b72 0xd8c33b831711e2 0x2b419882f5052e) (w 0x15a44e6420f8126 0x47a17ac52d0553 0x1fca1b1c1a500a2 0x15a64e987ed0a66)) (q (w 0x1fac29988d30fe5 0x10cc4e685ab0fda 0xaa22e6c7ef071e 0x1dba154c52d0a7e) (w 0x16bc18b87d1020a 0x173605685cd057e 0x274c38685330e25 0x220233bc38f08d2))))) (q (q (q (q (w 0xe3c219889111a6 0x10cc4698a0e8d3f 0x270c28e85d491e3 0x1a0c4e4864b0d86) (w 0x1f5c43d84b91376 0xe3c34f837f11e2 0x16ac0568551062e 0x14742998c488a3b)) (q (w 0x273228ec20f140a 0x48e049851d0246 0x48c2ed8a7106dd 0x83c1548a050b9a) (w 0x14c444a41238126 0x1476445889f139a 0x29922a8c2bf135d 0x19dc440837f0f6e))) (q (q (w 0x12e44e687eb0aa2 0x14742d588731106 0x2b4219838f1896 0x1cc415f87488aa3) (w 0x16ac3f5870b1102 0x15442ed8a711302 0xe3c15481231896 0x10cc0568093041e)) (q (w 0x48e2648c7a8127 0xc5c15d88db0c8a 0x15460cd8118841f 0x1c722e6c6050c21) (w 0x6a437746778182 0x32c379469f8346 0x1d2637987bc8197 0x1439080cb0e79)))) (q (q (q (w 0x1d22065c0c1018a 0x2b43a4c7a1020a 0x261a441c7af0dee 0x6d409448db974e) (w 0x31d407b87410d9e 0x843dc86f311ca 0x1ef425c87a1062e 0x2b460d8467016a)) (q (w 0x220e44180930f5e 0x1eca1a7c433069d 0xd3c3d487b9099e 0x220c3d787bd0972) (w 0x24741bf8baa869f 0x23c65a9870a9107 0x4ac0fa81b915b9 0x1c6c1508a0d025e))) (q (q (w 0x19dc37b41f588ca 0x2d44c081f50cef 0x7d6504834f0126 0x140233bc9810ced) (w 0x19dc049471b8366 0x4a233bca09069e 0x13243a281b917ce 0x1fdc3008c8d099e)) (q (w 0x176c23285b90fda 0x1d0407b8c2e8c03 0x1ea43d988e50ede 0x2b5c30087bd062e) (w 0x141c33b84651932 0x8404980b503ea 0x2824056834f0bb6 0x1efc064872083eb)))))) (q (q (q (q (q (w 0x180664187da869f 0x4722bbc577168d 0x230430a86778e22 0x240e329865711fb) (w 0x31c3ed80c70f4d 0x27dc056832b06de 0x6cc24e47a78126 0x118450288e50e86)) (q (w 0x24c063814b089e 0x1f420a5c7a70bb6 0x1f4c03d89eb0a62 0x31c0a587c703ea) (w 0x23a42e2449d8126 0x113c28384a10b76 0x14cc3e8444f8bb6 0x1f1c24e844f11d3))) (q (q (w 0x31c3e9807b0296 0xdbc04987a703ea 0x18045a084488297 0x44c049887f0fee) (w 0x7d40a5838f015a 0x79c379882a86df 0x2ad446d41e78576 0xd3c53f87f30382)) (q (w 0x3241b781e70fd2 0x1de42ec838f015a 0x4ac07b8a6d030a 0x24c05a81f500e6) (w 0x11320f3c14b08ce 0x1efc25c83171536 0x1f343e887db0fae 0x176409580f703ce)))) (q (q (q (w 0x2d43bc846700e6 0x2b40fa814b0126 0x1fcc46987ea83cf 0x12e44e684cf0a62) (w 0x10cc3f687e90fde 0x100c35d8b34869f 0x153c43b88970972 0x1f3a1b7c9cd0a9a)) (q (w 0x1f1c46987d10a62 0x112447487d68893 0x16bc3e9807b0f8e 0x79e0fa843303ce) (w 0x3244e6880b09a9 0x29c4277852d0a7e 0x135c2ed844b08ca 0x7d40a5809303ce))) (q (q (w 0x52e57687168193 0x79e064896f0125 0x7ac61d80cb11f5 0x176414f82a1060e) (w 0x2b404980b5052e 0x2252224c1f50192 0xa940f5888b0a5e 0x227c452830700f6)) (q (w 0xa5c04980b51872 0x21ea227c1f50192 0x1c3224ec7130eea 0x113c43a80ad0eea) (w 0x1c2a26ac1e70892 0x1c3a277c8730eea 0x14bc0ad88770462 0x127426a878f09de))))) (q (q (q (q (w 0x24c05a8449089e 0x79c0fa80c9015a 0x52c2b4836e82b7 0xe3c23489d30126) (w 0x7d4064843302b6 0x30ec0658c7c8297 0x147414f849d060e 0xa5c04980b51896)) (q (w 0xe3c23480ad13a6 0x7d4064843302b6 0x2c7c5b740cb8296 0x4ac1b081e906b2) (w 0x26ac2338073189a 0x237428d85d48297 0x28ac0d186891472 0x21143db895b0e52))) (q (q (w 0x56e25c80ad0bb2 0x56c425852f1089 0x1ec42187e3062e 0x2104423884f1896) (w 0xa5c21983310296 0x32404980b503ea 0x14720a5c0cb015a 0x10cc1c78c4b069e)) (q (w 0x56e0fa80c90296 0x79e0d184811105 0x1cc4198c53100f5 0x12e40f387350e66) (w 0x31fc198887283cf 0x17643db81e710ee 0x10cc1c78c4b052e 0xe3c6258baa83cf)))) (q (q (q (w 0x7d4064814b0866 0x225c1988886869f 0xc5c14b834f09a6 0x312c28e81e702b6) (w 0x32c0a58433071e 0x56e0fa80c9015a 0x21ec439853500f5 0x14740f3815b10ee)) (q (w 0x32414b84331896 0xe3c06580ad03ea 0x2b60fa82a90296 0x24c53885ab11e1) (w 0x176c61984331896 0xbd40fa80c9015a 0x2b42ed8c331896 0x24e0fa80c90866))) (q (q (w 0x2b6137826b0c65 0x13fa064c89d053d 0x1e82065c48d0996 0x22742e4414b862e) (w 0x1fe087807e82b7 0x18c20f3c0930f55 0x23520fac3110aee 0xb6c0fa42a981f6)) (q (w 0x26d20faca1105a6 0x257a17ac4910946 0x22bc08c433181b2 0xd860118446869f) (w 0xc441998a11066d 0x302c12181f686df 0x12e45d644498426 0x96612c8152889f))))))))) (q (q (q (q (q (q (q (q (w 0xc4224ec36b1481 0x128439544d384de 0x9040a944d58932 0xb54170863089df) (w 0xccc26983388a37 0x147645e8aa489a7 0xdbc269821d13c9 0xdbe02b8044843b)) (q (w 0x19e2269c4130ff1 0x2c3a2b4c4b9020a 0x4c1a945778602 0xdcc1b883c9001e) (w 0x17562538a028793 0x310a300c1051549 0x69456046bb8932 0x4fe09f80128e6b))) (q (q (w 0x3323d3c1051475 0x33600285ef0c16 0x2cba09cc1af0271 0x17be1e584e305d2) (w 0x1b3a305c48512a1 0x244050480b84e2 0xc8408488e29057 0x22ae16e88aa9107)) (q (w 0x2262457c5ad10e5 0x236e1a4834b04ba 0x10fa155c2ab0b71 0x2fc46a48e38922) (w 0x23a608282bd033a 0x1142478c0710431 0x279c32448fb8212 0xb3608482cd057a)))) (q (q (q (w 0x14421a6c2bb0699 0xa2c5784935886e 0x23043b4495b85f6 0x88411283288ed3) (w 0x2ae0558172844b 0x5ce08481050de1 0x47a166c3210599 0x2b342e346398c72)) (q (w 0x257e22482131816 0x25be3fb82bd0e2d 0x26062af89350f11 0xe5a4c3c45f13a5) (w 0x116c48049a9949e 0x86414486ec935f 0xaae22f82aa9377 0x2cec51e85371301))) (q (q (w 0x10e414f43e187c2 0x20da4dfc2fb0b92 0x128c5ff49d985f6 0x66456049e58922) (w 0x27a60ef8b3093cf 0xfca0bcc4c902f1 0x4144d4438b8716 0x27ae22e8b1887e7)) (q (w 0x27de22a840b09f5 0x115622a841709f5 0xf52502c45f0b71 0x2acc6294a078932) (w 0x14cc3d94a09862a 0x257a507c7b90f52 0x8624afc5450516 0x9ec44c4a11851a))))) (q (q (q (q (w 0x1ccc0ce870c9453 0x28e624284e49457 0x11742204a3b87fa 0x271251ec0e1094e) (w 0x2a52527c4df061a 0x6744654a65817a 0x29fe08287e29197 0x2a561b5845d087d)) (q (w 0x250254dcb5b0ec9 0x2a7e19c833304de 0x19b2552c3ff1471 0x2ace0d78b2315a6) (w 0x136a244c62f0911 0x2cda317c3ff090a 0x11ec26f4ab591ba 0x1843394ac18966))) (q (q (w 0x2b361b58c12958b 0x138c26f847b15f1 0x146c18981d895a7 0x30920ecc635153e) (w 0x15041d9463588ba 0x2b5e1b5845d00e6 0x2bb62a78b1d1119 0x15362a6854f0ead)) (q (w 0x2c242fb82510af9 0x2a7a128caed163a 0x2a940ec454f8a36 0x17de0828bd28afb) (w 0x17ea3abc10517c5 0x28e2576c0c30172 0x103c6384a398802 0x2b06560857c95e3)))) (q (q (q (w 0x17e24adc5e112b5 0x1a9c3444a4d949a 0x2c3e12b898a9613 0x1142591c6f31129) (w 0x147e45e86050a3e 0xf9c1c689eb001d 0x1cc56b88e3075e 0x1442302c36b08ba)) (q (w 0x41463c49eb8792 0x146e573851a95af 0x2cbe1d9803b0751 0x316259ac9e90ec9) (w 0x10640044b3781aa 0x2b9c2a74b41881a 0x59a2a7c19b0aa2 0x18aa0b3c37f1586))) (q (q (w 0xab42944ae78392 0x802156c69717a2 0x22f42fb42018ae6 0x17de33b854e8a53) (w 0x1b3a1a1c2890685 0x8ac0ad467793ce 0x133c4064b53845e 0x2dd625c88070ffa)) (q (w 0x1ee45bcc4cf0f79 0x2e7e3d787b314a6 0x1a2445e869702cd 0x26c4271804b009e) (w 0xaac37b416786fe 0x41454b4bab95b6 0xdfc3d787bd0f42 0x2e7c56d8bab07c2)))))) (q (q (q (q (q (w 0x2a5e5d8861087c3 0x11021f0c5d907c1 0x39c22f829f0b82 0xf861f08b9e95b7) (w 0x1eca5cfc65b03b1 0xf8628487a907c2 0x2eae0d181ab0d91 0x1ef25e2c45f065d)) (q (w 0x1794451414b8296 0x2ec44874be390fa 0x2f9e0d584e2921f 0x2a9a5f8c2eb050d) (w 0x1b642174aa784ba 0xf5236cc3bb0782 0x123436c8423179e 0x303e2d58864980b))) (q (q (w 0xeec1e0842f1886 0x1a642c64c13891a 0xf563c683d48d33 0x1b644284c1b8846) (w 0x1b662468c1b1826 0xf0421785930b71 0x1a6419a45938776 0x218418b82710ae6)) (q (w 0x1ffc36e885710ba 0x164c2118c050fca 0xb442aa86d90126 0xfd40c285c90b8a) (w 0x13fc0de81bf09f6 0xeec3c84593891a 0x1b6621486d88d33 0x1abc32e87970fcd)))) (q (q (q (w 0x21c429985730b12 0x21b40e9880110ce 0xb442aa86d9085e 0x1c1c41f85c90b8a) (w 0x13fc1dd83c10e9e 0x164c24684fb07ea 0x123427d8c1b0126 0x123460d84fa8d5f)) (q (w 0x10bc22587ac8db3 0x24c35781cf0db2 0x13ec27f83bb0782 0xb2c46846af891a) (w 0x1ace24686b308e6 0x1324084837f164d 0x1f9442b81310642 0x214441e847310c2))) (q (q (w 0x6142e486b30e9a 0x1abc2c9848d09fe 0x108c24683d488e7 0xf5624684fb08e6) (w 0x20443ae88a90fed 0x123604987ca88e7 0x16bc42845938f92 0x20f2359c5090d5f)) (q (w 0x1e4236cc6dd00a2 0x157c43247979632 0x234604987ac9153 0x24c3bd4b278f56) (w 0x24c3fc4c058efe 0x16bc3934c13968a 0x47400c81189837 0x7fc1c28b868033))))) (q (q (q (q (w 0x30be18b8158984b 0x185407c80190bf5 0x17ee32986571182 0xbc1c38625146d) (w 0x4746038001005a 0x184434480ab0032 0x41425d87691412 0x1b4403787c68003)) (q (w 0x1b2c08686cc805b 0x2b12034c06f00d2 0x1a43a586db021a 0x1a60978129006e) (w 0x2922037c2ff0465 0xb2c18540ab83e2 0xbac594415f82be 0xb2e0108b0105ee))) (q (q (w 0xe1e3f380930fc9 0x20c2312caa90665 0xb7c4184a3785ba 0x2c065d88688958b) (w 0x2f7a52cc37f14b1 0xf445ea4b2983f2 0x5742a843d1876e 0x25da5eac2c1017e)) (q (w 0x21ac14f49778a8a 0x114e29b8452980f 0x3ca602c5091809 0xa2c62e40f385f2) (w 0x77c11182269873 0x1b414a4227845e 0x341118213189e 0x30ee11481e103be)))) (q (q (q (w 0x19b2621c5a90f31 0x4435a4c498a7e 0x1e02629c00d000e 0x3415082270126) (w 0x1c9a113c77f03be 0x341138c598b5a 0x310a62ec011000e 0x1e1c29b85130abe)) (q (w 0x89c39381df18ba 0x310e0088007001a 0x14fc62ec5ad0ce1 0x3411387271876) (w 0x19b46218011000e 0x1bd40088007001a 0x30ee0ef8724844f 0x1d92621c13d06ed))) (q (q (w 0x157c28b4c3b9876 0x14e44d0451783be 0x6845c74c6183be 0x1c00886b0971f) (w 0x27043ca4c69801a 0x1e743c185370ce6 0x17746028a051932 0x16b42d487870f32)) (q (w 0x1bd400680070022 0x1dea635cc69044e 0x31ae6358c6d8b5e 0x2ac2638c5a50ce1) (w 0x179c5fd4ab1892e 0x1dec2d3879897f7 0x1bd41138b350e4a 0x1bd60ef8c6b0eca))))))) (q (q (q (q (q (q (w 0x1cfa53ac1df14e9 0x41c5f7473f862e 0x144c53a856c820f 0x1e2c4e0879c8adb) (w 0x3400380110d62 0x77c111856c97df 0x1e2e37a878a8adb 0x34003801118e1)) (q (w 0x446244c6b8f32 0x31ac2b6800d000e 0xcc2914c6b8b06 0x2cd43b640338a4a) (w 0x31c429e856c8a47 0x1c00885830b76 0x15b65f78777001a 0x1e1c29e89a118d9))) (q (q (w 0x16b45f7877703be 0x1ae411886b48f0f 0x440038c690f3a 0x1e643c38523001a) (w 0x30ca291c78b0ada 0x126c223456d8bd2 0xa84076830a888f 0x8bc0ef82231536)) (q (w 0x3014635422f8eca 0x13fa185c5230f06 0xbc08d45238916 0x1e1e2d386748f07) (w 0x16bc33a4a9b8d26 0x31a629f8c7097df 0x17e226dcb0909b5 0x31c205dc0bb018a)))) (q (q (q (w 0x193c01940c590b6 0x169c34940338cde 0x2c262d286928c9f 0x10fa635c53d10b5) (w 0x1c42184c6d8936 0x3172218c3a9075e 0xd4c2c184310a82 0xefc1e283dd06aa)) (q (w 0x31de336830b0772 0x2a2c63dc5a90d25 0x116c185835318ee 0xee41df83c507ba) (w 0x19d2545cbef0616 0x162c21f86710702 0xea421884f30d72 0xd4c33185831202))) (q (q (w 0xf742a48b4506aa 0xc2c1dc83bf078a 0x193a1c0ca8b0e4e 0xe0422d86751826) (w 0xee41df83c507ba 0x116c21f43818616 0xe061c0866c87bb 0x10c61c085330d71)) (q (w 0xee41a985830189 0x1a4c63486930616 0x13ce29f885a818b 0x14245ff89c10d45) (w 0x1ec33a86b9018a 0xe0421882970cc6 0xf141dc83bf168a 0x306c062c66d0616))))) (q (q (q (q (w 0x19c40628c588863 0xd4c1dc85bb09e6 0x2ffa062c5830616 0x1ae435189c1151a) (w 0x2d141a980c50d26 0xc2c1e283b9077e 0x31621886750702 0x19b2218c45f0aa5)) (q (w 0x116422340c5818a 0x13340dc8098888f 0x197430d854e8133 0x1b5c42d44f3857e) (w 0x154e07284428a9f 0x15603080550d61 0x18602d80670d61 0x110a327c0591055))) (q (q (w 0x1132286c13d0a1a 0x3342f981051822 0x117c56d8900819b 0x128c1bb8bfc8cc7) (w 0x7ac0f486630882 0x2b6c155466388be 0x310c5fe46638cc6 0x1694445467588be)) (q (w 0x198c45387bd03d6 0x198e3ed88611296 0x229a36bc54916a1 0x11042e087278b4a) (w 0x222c36b85b9053e 0x196c34a8ac08daf 0x318c2a886190c36 0x142415f819b10fe)))) (q (q (q (w 0x1694453863b13fe 0x227c43887f7020a 0x1c9a415c8951072 0x20ac2dc8545106e) (w 0x2d4076829b0e7a 0x7ac44581e90dae 0x20ae29488708daf 0x15142db89d90e4d)) (q (w 0xc8c1a149d99116 0x2f7c4358153174e 0x276410c81f9040a 0x11c02886ed0512) (w 0x18445f281171022 0x213c445879d1056 0x674438810508b6 0x1c9a1a1c45710fe))) (q (q (w 0x1842545c88b05f6 0x2a2c4088be51056 0xd0c35180db053e 0x116c427845710fe) (w 0xd0e4388717020a 0xd0c39e89710e4d 0x2f321a1c88b0fb6 0x168445d8571174e)) (q (w 0x229437685450bce 0x1e741fa8403080a 0x8fa393c87106fe 0x11c5c381f913b2) (w 0x21c41bf888b0a62 0x301c115845b109e 0xe5a415c0b50f3a 0x9cc393882b167a)))))) (q (q (q (q (q (w 0x1f6c3ce8811180e 0x222c298845710fe 0x41422d884f06fe 0x9421cbc0b510e2) (w 0xff430884b30d2e 0x47445a840307ee 0x9461bf85311352 0x12221fbc5451421)) (q (w 0xe44412835b0b4a 0x194c33286890afa 0x296463184b30a52 0x1bb41fb88a50806) (w 0x7e4128804700a2 0xe5c0d482bf170e 0x20e444f81050686 0x14c422b887f0e2e))) (q (q (w 0x213c438837f1116 0x22543fb886108b6 0x7ac0f481e50dae 0x198c38b87db10c2) (w 0xd0e24184e484a3 0x90c3b1435b87fa 0x1ef21cbc2210472 0x9c1b0425184a2)) (q (w 0x4b459b812886c3 0x142453b43f797d6 0x424455873c87fb 0xaec22f8871065e) (w 0x14a62d6888a8907 0x120c3fb457d8a7e 0x120e2d488a70eba 0x120c2be86431409)))) (q (q (q (w 0x11d44f944838f7a 0x1014220835706fe 0x3540be818510e2 0x1a8c1fb86ed109e) (w 0x16c00e806d00e6 0x7622f8895008e 0x4ac221802717d5 0x12cc25b826c82fb)) (q (w 0x138c51c83390666 0x18fc4b286910caa 0x1cf415d82dd1272 0x227c0db81ad1022) (w 0x16a44ff426d9072 0x195419c82710cc7 0xb7415d829912ca 0x20445df86ed1756))) (q (q (w 0x3845f5873d11e6 0x2d406a80e50d46 0x117c0f187f702fa 0x761fe887f003a) (w 0x2efc0c2826d0dd9 0x39420186a307ee 0x143445280b501aa 0x21c442785450fee)) (q (w 0x120c00e89af140a 0x78c22f83fd10fe 0x57408c401d8f7a 0x129c61485c482bb) (w 0x16b42d4888b114e 0x57405a80bf0e7a 0x41444a89af109e 0x1c5c4b788710fee))))) (q (q (q (q (w 0x7fc2e6811c82fb 0xc4c4ef41ff8096 0x1bb2136c10503fa 0x69c408873d05da) (w 0xfde3ce81a9033a 0x16d42658c091641 0x115c0c284ff0a0a 0x2a21fec3f710fe)) (q (w 0x66440886ed0512 0xff424d873d0336 0x322a054c3f710fe 0x5f21fbc325184e) (w 0x190c054c7170152 0x29e20bec7bd003a 0x29e405443fd8352 0x173629482508907))) (q (q (w 0x14841ff855d0b19 0x1aa415a8651019a 0x194c32c88c1117a 0x17e44a08a9f04de) (w 0x30c4ff88950216 0xa642d480b9017e 0x24941608839113e 0x2a7c33140cd8e2e)) (q (w 0x6405c87110bf2 0x23040828119023a 0x195431f86190c6e 0x41406682c112ca) (w 0x21c438b8839113e 0x1c5c05483fd03c6 0x1fdc00e817d0906 0x33643082510f7a)))) (q (q (q (w 0x2d41b5815d109d 0x4142538441087e 0x25ea085c7f710e2 0x57413680b90186) (w 0x414160837f03fe 0x213c22d810a83ff 0x1cf4438889503fe 0x33416f82dd114e)) (q (w 0xb041fe85cd0fee 0x20e444f80a902fa 0x94400e87170f7a 0x181c4e840a990c2) (w 0xac05c80c30c22 0x1a8c504876918ea 0xd8419887f7102a 0x22545dd884f08b6))) (q (q (w 0x129c41c80ff0976 0x27fc38b818f0582 0x21c42ed887f0b76 0x20544ac89248173) (w 0x63c05c88710fee 0x15da05cc4a70e2e 0x2e440880cd8c76 0x2e63ae801d0b76)) (q (w 0x11c02881f91375 0x21fc5d388b70d02 0xdfc3ae85b908ae 0x21c44d7884f112a) (w 0x2e605c8a768217 0x19543ae818708e5 0xb0416e829912ca 0x5f605f81e30656)))))))) (q (q (q (q (q (q (q (w 0x190c38b857d0215 0x1c5c0be88110fee 0x2a405c873d12de 0x218412887bd003a) (w 0x2a60d68144803b 0x300205cc0230ebd 0xdb42a9410b8bca 0x5f6070873c828b)) (q (w 0x111a0ffc4930881 0x36c220425181c2 0x21fc28488a684db 0x2afc444436190c2) (w 0x1f644a4869b0f1e 0x228c091820f0d7e 0x213444987bb0896 0x14fc3dd43fd8a12))) (q (q (w 0xd841fe87f487ff 0x18d401043fd8a12 0x83c1388949168e 0x2bec44988a30ae6) (w 0x2ae4375831707fa 0x6e40e7880f0eb6 0xd84284818503a2 0x1eea1fec4d70866)) (q (w 0x4b409480d518b6 0xff6284846507fa 0x22244518a99157d 0x15b4632844b109a) (w 0x1d6c55c83210f76 0x21bc1fe8893021e 0xd84232880f11da 0x354349843309ae)))) (q (q (q (w 0xff2223c50901ca 0x192c63c886f01ee 0x228c2b985d10d8a 0xd8418b844b1126) (w 0x10cc4a4844709ae 0x111e28487bb0a12 0x14244518c570f75 0x6e462d812e88e7)) (q (w 0xff4107875b021a 0x10cc1b08473088e 0x1424232889309ae 0x14243dd850910de) (w 0x24021b0c5090fea 0xddc53683fd89ea 0x4f42208acf1032 0x25243ec84650f1e))) (q (q (w 0x1eec219850906c2 0xffc5a843618a12 0x111c2218b690746 0x5dc0e887f515ee) (w 0x11942848361101e 0xe8e5aa863086c3 0xffe1db83c1095d 0x2d1a058c53d0161)) (q (w 0x1102223c3a70b0e 0x10cc23a84871262 0x120e49387be88e7 0x148652a853f0f3d) (w 0x154e20f8413117d 0x164a2aec53f14e1 0x1e7a2bec7d906c2 0xdac635458d8aba))))) (q (q (q (q (w 0xc643e345cd9246 0x1f4c03d87c90b9a 0x1a6c3cf84650f96 0x176c18b88cd0d7e) (w 0x1f5c3ed85e90f82 0x29ba303c58d0bca 0x181c29987c70b9a 0x1f642f287d708ca)) (q (w 0x1f443df858d0bb6 0x1f3c2d2857c8b1b 0x16941b0457d8b1a 0x85c14081f68b1b) (w 0x1fc0fc81d70432 0xcbc18b836d1752 0x17743df87c10886 0x26bc0398a0b0a92))) (q (q (w 0x1f6c28387d10afa 0x1e7c31a845f0fb2 0x15f43e687db0972 0xa0426787c68503) (w 0x15f43e687db0972 0x181e18b8ba88503 0x54a140c2810fa1 0xc5c08a463584c6)) (q (w 0x269c1ef8032822b 0x123624687d88067 0x1f2c26488830f7d 0x1e42321c7430fb6) (w 0x2c645e788d9164a 0x1f243ec85db0932 0x5c43e3848d11ea 0x23d44e946438c86)))) (q (q (q (w 0x1b5e246879f0fb2 0xa040fc80e50205 0x1cc30287cf0c0e 0x17743e0822d0df2) (w 0x1b5c3eb87fb135e 0x1f4432187cd0972 0x1e7c2a487bf0f96 0x1f643e3848d0f92)) (q (w 0x8c437c41038fb6 0x27043eb89870503 0x164c08187db0fa2 0x1f42246c79f0fb2) (w 0x257a321c7d71382 0x4144c087cf1652 0x274c4c385450df2 0x40c3e889c10fae))) (q (q (w 0x17742c987db0972 0x1f643df848d0f82 0xf843458642891b 0x40c1c787db091a) (w 0x1a22081c7d90b26 0x123620184e51742 0x1f2a210c4210cf5 0xc07841038206)) (q (w 0x19ee18b87be8c87 0x1076208841d117d 0x1f343ec85090b25 0x72428241038206) (w 0x1f3c2d281028b27 0x148629081028daf 0x17a42dc845714dd 0x18d2290c5210206)))))) (q (q (q (q (q (w 0xb242d185a1048e 0x18d613f81f6848f 0x2772388c56d0041 0x281437c8557033a) (w 0x169c25c87e10f92 0xe3c24387bf0f96 0x151408185210f9a 0x1f8447d47278bce)) (q (w 0x232435f87cb0cfa 0x1d0c3b1c4bf0f7e 0xa2c393871f064a 0x1f341c787650bce) (w 0x169c08147278a42 0x1f6653781028f9f 0x1f2a40ac4b90f95 0x237461f482b9382))) (q (q (w 0x20ac3e848398d12 0x1f3439387d71057 0x1c9e3cf87db0a42 0x121c204883909c1) (w 0x70c0e6871f0da2 0x29ba455c103030a 0x4a402e838101aa 0x22de3e3812d1576)) (q (w 0x1d0c38f8ab700fd 0x102427081950342 0x63403f874291b3 0x23ee3e4893101ca) (w 0x29405083650509 0xfd4020803d0756 0x38407284e10702 0x4bc2d387c911f6)))) (q (q (q (w 0x2364368802d1832 0x12e445588b71072 0x119c5fd87d70f96 0x2952016c1030f8e) (w 0x121c3e48931159a 0x1f1c016847508fe 0x179c5c6402d8206 0xf45e587d6807b)) (q (w 0x1c9c3e387c90fa2 0x1efa01ec1030b4e 0xb437c803d020a 0x1c9c3e387110f9a) (w 0x1c443e688150f96 0xf63ed87270f8e 0x155a020c47f02d9 0x414325867d0982))) (q (q (w 0x191c37c86c50d7e 0x1efc29987cb005a 0x1f6c01e87d10ff6 0xf6c1ee402d8b06) (w 0x1f241b5891910b6 0x1f2c1de807b0f8e 0x1b5c29f87d10ff6 0x16ec3e98583005a)) (q (w 0xb63cf87db0206 0xa162f385450b71 0xb63cf802d0fae 0x22f424383f5139d) (w 0x15c42ab871f0b42 0xef41bf83250df2 0x1f2447a874308be 0x1f2c25c807b1106))))) (q (q (q (q (w 0x1d943e987bf0fa2 0x179c01681030fb6 0x23d21c0c5450516 0xb408183ab8b4e) (w 0x1a24373871e8983 0x1d0c25c851f064a 0x1f2c37c87d1020a 0x1f2422f87bf0ec6)) (q (w 0xe04260838f0f9e 0x1f6c01e87650516 0xf62f3802d0206 0xbf21c0c7730ba5) (w 0x6c4260c87904f6 0xf43cf44e1864a 0x1f5c41587da807b 0xb408183ab007a))) (q (q (w 0x12e40828380805b 0xe0622f87d8807b 0xb601685210f99 0xeae13d8899158d) (w 0x12e027804b0be5 0x257228fc06d0f3d 0x2e943e84521897e 0x1f5c36887c704e2)) (q (w 0x22fc20e85530816 0x1f042be86f907a6 0x122c537441d805a 0x1f6c3e58103083a) (w 0x12e4241441d8f9a 0x1c4634488dd0907 0x29ba393c4e50f96 0x1c9c0d1871f0926)))) (q (q (q (w 0x107423a83f50fb6 0x1c9e01687c10206 0x1f04388c7110fb5 0x6ac272841d005a) (w 0xb43e0847507ea 0x147c0974763883a 0x117c3b186d10382 0x12ac37c84af01c2)) (q (w 0xf4c20e84d70e4e 0x12ae3e581030b76 0x1392241c4830fb5 0x12ac0d487cb0e22) (w 0x1f0420e847507ea 0x116c615441d805a 0xe4410086648957 0x10fc3e583570fb6))) (q (q (w 0x14cc20e83f508ae 0x2f3c52a43918f8e 0x295c1ee451f883a 0xeec1e0841d0856) (w 0x1f841c843bb8b06 0x1f241dd851f0f96 0x10244c943918206 0xeae2f083aa8777)) (q (w 0x10ae25f819109c5 0x55a019c4770065 0x85a0abc4270a8e 0x13fa23bc2190c6a) (w 0x2bd220ec503083a 0x39400f451f81ca 0x12fc4e28a26803f 0x190e00586428c6b))))))) (q (q (q (q (w 0x17ba332c1010cdd 0xc5c5f6471196ae 0x1d8e29a89a48e4f 0x9623b2c92b0665) (w 0x193a11dc2c90476 0xc8c3b342598836 0x1cb213cc1af04f2 0x1f2c191c707017e)) (q (w 0x193e0368a108837 0xd4a3b3c5a710c1 0x1aaa3b9c5151492 0x1dcc0f886ab818a) (w 0x1dce185879483e3 0x1aaa3cfc4c9168d 0x1c1a06bc0d701d2 0x21ba074c7050126))) (q (q (w 0x3941df47e18b52 0x125c4da47fb81aa 0x10641d948158916 0x178c182482b86ca) (w 0xae2182c1bf05f6 0x14e428942b9817e 0xc2c3ca81df0abe 0x33c3c182b683bf)) (q (w 0x33e30681010be6 0x321215bc10513c1 0x145c3b9430b8616 0x183663087728a2f) (w 0x1dca3c1c49913c9 0x77c62647959872 0x20b64f4882c83bf 0x115241cc1b715e5)))) (q (q (q (w 0x176c1494455892e 0x22ae22b8c6c9107 0x193a058c45b0161 0xc2c0a0464f8a8a) (w 0xc2e0f088da8283 0xc6245bc5e10aed 0x8ec12343198a66 0x8062998200848f)) (q (w 0xf423abc2bd0ead 0x39c33a43d187b2 0x173622d85cc8ceb 0xec245fc5331505) (w 0x1c6a46cc07308c6 0x1aaa247c48f0996 0x4ec09b871b8012 0x4ee1108ad4826f))) (q (q (w 0x236e432809310a9 0x1d7a2f5c5eb04a5 0xb14159475f81c6 0x9660428258858b) (w 0x157441e88190ce9 0x14b441f884700f6 0x15763e384650b72 0x211e423807b107d)) (q (w 0x14b42978c1f1085 0x1794425883d108e 0x2642423c7c7108a 0x213442380e70f1e) (w 0x1f1e3d487c70bb6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1393928618923222524613739407415181847596072985),(2,67),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10330428900450345598981),(14,11073994836),(15,8117540287059971874949),(16,1376313),(18,8560320691077555593380),(22,12953485364),(25,267919558568477607174841064820129045995182326215622688),(27,972865490711117959),(30,38386973832962032150175769),(31,972869339471618183),(32,4612122915425703157785),(34,59847953106111429574983815),(37,14647043593583743614985),(42,689131017068421206),(48,761192459464155222),(50,8560262140434175893637),(52,65287897906425674170875920),(55,9334921801041160978591),(60,1085491220154228896),(61,6235476935654773530676),(63,6641544022998964535348),(70,389300641935232441916208542080267184160785),(71,12987503176741796053024),(73,16979255381),(76,8301967165713808564359),(81,72845455265533977341075596),(83,72845344589573134576918664),(84,8191345248066774179987),(85,1044961021927006341),(86,15089945617330784911409),(87,3590343064965224055401564355346457),(88,1031441426616492230),(89,959366236768223379),(92,7969754638899999875205),(93,14942245541958624911366),(98,80273342496881),(100,1139510223205318804),(101,77380587521267891392741535),(102,76472417272881743771172928),(103,36266966372909010088715243976622569009057630404612),(107,1080963426908545158),(110,5903665252851260727429),(116,139102449238040),(121,524944914301482137382556942468),(124,11437260579666835742739),(128,14647012062339038109700),(129,12080611380),(131,18777576763039185704515063686598361120),(133,132506520920280),(138,1616862092596879415),(145,115457101755155196991250463),(153,2150128559605231334346751075393563),(155,72543150154257864512987270),(156,626464157218677831915835392145),(157,1135012671898640540),(158,118761551667348),(159,8191345273908451582099),(160,77380587593330982384902301),(161,8265100717857529208985),(162,972894630990520453),(163,96717644530288698296041501),(164,127558450086081),(165,11274821695),(166,2576128490155799620174094440783916),(168,96717496956336108350971925),(169,102266259734690),(171,9445818464104860688529),(172,19647332235249631732432918),(173,9445872497403442348194),(174,255041944922841808748360679444),(175,9298154414233064145051),(179,141574580417182622171313540291119479521305),(181,7121168344774290382871),(182,436899747228540953),(183,557140121178733820764601516048),(185,711652309847171095),(187,127558449897625),(188,4685864846376472862751),(190,959350843269693468),(191,38387564200849228427763744),(227,9445602263833278390417),(229,12987016787982039588881),(236,3568273057008844520987282489614879135558271005),(237,69218419633349396719222920),(238,62870599741582824055120008),(239,9335083936124767641753),(243,139102449369175),(246,1044961021121699973),(248,594281345004088332439992287366),(249,810742502202318980),(250,67128589932964404224782481017440477216),(251,1026919682631049348),(255,986407079945412756),(256,15237582624166085582921),(257,1324114368627269638),(259,11678310534),(260,711654512695975969),(261,1080973868241920017),(262,96717644530288698027540505),(263,314470925933311831188131192863),(270,8194885799887981708993058002346016),(271,307041168527758110209454997532),(274,12819210398),(275,12886237208),(278,38387453493357689371549721),(279,1135024216971960372),(280,38387195238940657437827097),(281,869299742987010207),(285,105016045478050),(287,8560158547195238596744),(290,9297875169613139968124),(291,77380144830929270763659426),(294,13208337187765825708079),(295,1396146674501804047),(296,1013427027301343385),(297,9445818439364976648352),(298,128452426897000134244352014),(299,9445818463007429484711),(300,61964864567030738534408327),(301,1720444884026400823),(304,7969952816526467080339),(308,2576138394884560044429112944885777),(310,990910679572979859),(316,477898356109135971996419629198),(318,959366238110498973),(320,3651210100816438670854732003074100),(322,132505648242857),(323,1085473625552068770),(329,1153060607929000124),(340,28412966746631784064253971),(341,1153038614743285913),(342,1022571721747150195295640870967),(343,160950945523586523114898718742),(347,26296719400042470800932889),(348,84626873647067022546313224),(354,11437256077716543168534),(355,1878035133500973082),(357,77379554359463681237180473),(358,38386604753960420403027993),(372,12987079838376621506589),(374,9445602249538486378641),(378,1139532216055480488),(382,869298643609600157),(385,851279847053607069),(386,9335065917328211591327),(388,1139514621251829917),(389,9445872482559699771552),(392,14905541226988472623148),(396,13208440776058034905161),(401,702645110525304853),(402,9445602257235269116061),(403,15200626076827186176032),(406,279796514173050885457527865361),(407,1139529467276009625),(408,1139529467276009619),(414,4685896380920317272089),(417,12987070831176628936736),(422,28412966809700322802835487),(423,13023653535211940134932),(424,1031423831812808851),(425,887298196832829572),(426,896305396087570564),(428,574473094970082798192624205956),(429,12987070831176427577376),(431,11363937476332707291156),(432,123709353566332),(433,84627500890423567606513681),(436,8560262142083443769477),(439,59848063818106017361830023),(442,954875284611965060),(443,1026932878649892996),(444,1026937276696404100),(445,1026937276964839556),(448,119309092462644),(451,16980279350),(453,71939277558301698305409158),(454,13826056326),(456,66196400173633820154298420),(459,1153054011328667813),(460,92367500484719),(464,574473094970082794889727213639),(465,2576128492272046993798201285656620),(467,38387453493361538668937248),(469,9335137994714264248482),(470,1139543209761308724),(474,15053020595190753755202),(476,923326993851793540),(477,106389641527148872808505361),(478,4685968447312595968073),(479,932334193106534532),(481,38387564200849227957657625),(482,986377388634980484),(483,9482765992151152566436),(484,1031444175731146949),(485,1585320401457225760),(487,15053034108739421585474),(488,8892375591354717569198),(490,9445872500154973249752),(494,120960574890180),(495,108211847831768195266109472),(496,9335079439123485098071),(497,1044928031409709095),(498,869298644079050780),(505,17281728712931895807741588297992052744),(507,9445602253386978418845),(510,8302030247447693172897),(511,1135030266232430748),(525,810733705034907669),(526,77379554490087313092378676),(528,77380587593332631518183569),(533,12987079838375883300889),(534,15089914069593136472110),(536,76170591758968490332553369),(538,8302016732800721682577),(542,125359158239381),(547,21103786617749298645746112017904107552),(548,71637415128336662732808358),(549,132506252026009),(551,4685909894469454659606),(553,8892362075606892216452),(554,9445746397715535339721),(565,96718751334932021088870425),(566,1135039063399170237),(567,96716463925156082222342169),(568,66498041337256560517398676),(569,65289853261284844677865524),(571,574473094121388434720839237764),(572,8276094665860639745236720700375072),(577,14094123173579177074740),(580,2515281262251981731506388558430236),(582,314470925933356882029019906080),(583,9445746396065931976861),(590,959377234769395765),(591,11437553318590484504598),(596,1153060608197370013),(597,125908377215124),(608,633898145015986920813239722141),(609,122407650373614628820762655),(615,4685981958111276752969),(616,15034212510),(617,68010121088617062100770900),(618,1139534415614607388),(621,38387564200849228897681488),(622,12987449133546267705376),(624,9445818439363231735965),(631,851282595832701090),(633,589387837002604726374606239248603918024710),(636,72846340934460285912645768),(644,16980386005),(645,9445872502353593598133),(646,8597155632979574562964),(651,139103590449315),(652,1085493417432424617),(653,2150098845719558013830939430526982),(654,1860056471602651158),(655,972894627769163909),(656,38386973855489925824380959),(657,77379554490088964776173728),(659,623994323909329221329681359012),(660,15301853237),(661,119311306506264),(678,1657456611449176144),(679,9298240004618901397700),(680,84627205701971148200394772),(681,8302016732799110881332),(683,103367843486942513972305945),(686,77379554390982280954314804),(688,5192871331931180512407868379775136),(691,11474446833129337110590),(692,15237582615368918556697),(693,1080994217999302828),(694,123708548587689),(695,1135037413527748780),(698,13208377720715449131055),(699,1153060607123529885),(700,1139543212245295273),(702,123707138973748),(704,16040706222),(706,232759024105024499357919133716),(709,1031448023216332969),(710,123709353566309),(713,77379554481080115716661393),(730,9445746396616225054880),(742,9298240002969365553353),(743,1720444884026613847),(746,9335052420825128099997),(757,8892344059559652171936),(759,65803925514002631188525785215066701853),(760,138550545711189),(761,1787965337157812228),(762,1153027620096827559),(763,1961826287425753689298559800113078265787056847611368775702),(764,1823994134176776196),(765,67963292101413421790570497892226875398),(766,9482761486899036364936),(767,188574767759422),(768,12618144956902162227225),(769,11843318661460032880688),(770,76473118411316922678583449),(771,314470925933374897526504087590),(772,3252489),(773,17614238568165740544017971682778382365),(774,125908377215139),(775,725166955476254736),(778,3449113),(779,2695449),(780,3514649),(781,3547417),(782,3416349),(783,1866120348840281120601586962432012),(784,77380587521269540660175005),(785,3383583),(786,38386863053418398359158816),(787,3547423),(788,3252519),(789,68010268698602296885641361),(790,1783483730447679532),(791,12987016787982040014877),(792,1819512527466643500),(793,1842030525603495980),(794,4685909894467978510367),(796,148569731631237256790002532360),(797,141295700901952),(800,3547445),(801,810733705035423879),(802,3137847),(803,1720444884026662999),(805,3547447),(806,3252537),(807,1085460430070161553),(808,1540278906014588953),(814,3547457),(815,96718677764131257546375213),(816,1540282755446136857),(817,141295700803637),(818,2150158270771006118240176891420676),(819,314470925933248783541657018376),(820,3481929),(821,77378373745318368619258009),(822,92368775725188),(823,14610298737421724516418),(824,1026900988382969956),(825,900800198816596040),(826,8412674674295496188036),(827,693297202197227855158268076054),(828,227055460081686),(829,810717756277645364),(830,3449175),(832,28412966809694825110355993),(834,119302783664152),(835,864771401797632064),(837,1139543212245287080),(840,3514721),(841,1134987379439861884),(843,3383655),(844,9445872508401713119451),(845,3449191),(846,3481959),(847,702645111263600673),(848,68916741616796746657218708),(849,80273342496894),(851,1860056472676524126),(852,3481969),(853,131951194325124),(854,38386973832963681350451225),(855,14227783733),(856,80273342496854),(857,139103321112629),(858,80273342496822),(859,3416445),(860,80273342496870),(861,1139543212245655765),(862,684627416702812184),(870,657604719426961424),(875,15302295604),(876,7822320286348798533641),(883,12987070831177568067609),(889,4685909891719199383574),(890,10939588632),(895,1031441426146336915),(896,1008886589873487968),(904,65803925514002631188444720421774032925),(909,8855419053362740609158),(914,117110136406169),(915,96718751334929271772938265),(922,84627500890423567606530065),(923,972885832011817093),(927,15643410993787695538231),(932,756658069551194137),(939,84628017354219986402648089),(943,7969808684294551576709),(945,111225344864158031679070225),(946,14130498728526183071776),(947,14228111485),(948,15237402453789557317663),(949,9335137996365679403184),(951,31133049917342388127719446),(952,905316444572688534),(953,1966243),(954,4685909891719199383577),(956,140750978621593),(958,1616862092798517342),(960,815235655193903188),(961,1139532216055480416),(962,118761551700173),(963,954843394345042045),(964,139104396026076),(965,1335320),(966,140752858128585),(967,125906229469332),(968,9445872508401713119436),(969,13208440776058035019846),(970,127556302217379),(971,633901773527669423100053332169),(973,77379665039928123292680208),(975,2576138392768939860103511956258847),(979,86867257270295),(987,139100368904345),(994,959359089875525766),(995,9482639873764298915892),(999,12080291892),(1002,8264843959344669401113),(1004,14228553780),(1007,8560320693827206938773),(1008,16912138293),(1016,9335065917328211706009),(1020,981901280825409620),(1021,7859245309593845407878),(1029,756683909819277361),(1033,77380107761785892322017296),(1034,1013431426489106600),(1036,117110136447109),(1038,810733703222796349),(1040,77380587588826833874518229),(1041,869296994543542434),(1042,106389641527147772022104089),(1043,1860056471401144375),(1044,1265559328744988697),(1045,72846340893926240267346056),(1046,1139534413736353945),(1047,99136086640987943144554504),(1048,4685909879624235917343),(1049,11437373172956122243091),(1051,9445872508401712857269),(1052,7121204408210355814535),(1053,1026924081684324520),(1060,633901471333153050184327233708),(1069,9298240004618901356740),(1077,869298644079460514),(1084,77380144655277888233537695),(1089,139103322153148),(1090,9445602263832338882705),(1095,77379554359460933129224351),(1100,1139516821281816738),(1102,1139514621721690274),(1104,77378373754332164943773841),(1108,1139543212781502550),(1109,123709353918621),(1110,4058752127208505663561),(1111,125359358738485),(1112,846776247090651269),(1113,1026889991857184871),(1114,232759024105024499357919133704),(1115,1139543211171651741),(1116,11437553313092724842521),(1117,9445602259984048185489),(1118,3383639),(1119,34155954825249611298553864),(1120,3383607),(1121,1265545583910117398),(1122,18740416487078581047050260),(1123,38386530966984125631946777),(1124,1720444883153903647),(1125,693275741660924309344107044884),(1126,1720444884228038718),(1127,869283249304879120),(1128,16979918933),(1129,1139543212245549256),(1130,28412966746631784064270356),(1131,139102986444981),(1132,70125999509340898131779737),(1133,139103523471460),(1134,3383679),(1135,7822108621017824526366),(1136,981897982155882520),(1137,1139531116745236676),(1138,69824827285535),(1139,972894630990479493),(1140,29319919505384022590332953),(1141,141304223498304),(1142,141295566454848),(1143,16912810069),(1144,8560194570494699421841),(1145,7969862721992052097160),(1147,119307279958088),(1148,119302649348120),(1150,8539917007906005832258872856985607),(1151,990910679572979865),(1152,140751985516713),(1153,794783801424073806498626715655),(1154,1153060609002873052),(1155,977373488384573524),(1156,29319919505397767626555414),(1157,4685968444013859799072),(1158,38387564200849228897583136),(1159,31133418946813199999639584),(1160,1445708813008764960),(1161,1616848896913907734),(1162,15200554017583746646048),(1163,1139543212447015108),(1164,1062975419631304873),(1165,138551887568968),(1166,3579091739247999762464),(1167,240188175866986728559863005216),(1168,4685981958661636341798),(1170,215421214167891416914290016281),(1171,1720444882952658999),(1172,77380587521269540660617424),(1174,77379554359467530198991007),(1175,15237402452140289875993),(1176,689132662241525788),(1177,1044931332160127112),(1178,8707908163813372534997),(1179,314470926191642825358326612016),(1181,756688860037677108),(1182,7379386762146062336052),(1183,7969898762884168753285),(1185,9445872508951536042172),(1186,38385793097218428873474073),(1187,8301940156211544694937),(1189,689132665060360244),(1190,125906699329705),(1191,8855126288044705611828),(1192,262470492037476332793191841836),(1193,117110606307475),(1194,9445818439365111021737),(1195,1153060607593291957),(1197,76473450290563068531589279),(1200,756693258352181276),(1201,8560262140434176327816),(1202,3416373),(1203,9445872508949925167261),(1204,119307279974472),(1205,77379812613877415105822880),(1206,1153060607123431581),(1207,83571339894837),(1208,139102516584605),(1209,38386604798998067085049887),(1210,725163659089330240),(1211,1085473624411111560),(1212,725163654659670032),(1214,11843246591219194896409),(1215,977384485380432025),(1216,9335137996365947936981),(1217,1445725306958438462),(1218,194070111248406),(1219,1139543211171455129),(1220,689133764974657566),(1221,8892235973167320187016),(1222,9445872482559699689625),(1223,1013429776953188478),(1224,125357748363336),(1226,756688860038013012),(1227,11437553318590484504614),(1228,38385793119740826197737504),(1229,138548666081304),(1230,119860593524838),(1231,68009936571621333592703129),(1232,1044961021927170212),(1233,125354526547992),(1236,2109568691251538389290972765929480),(1237,12148039828),(1238,3449161),(1239,140751784190121),(1240,257520848090832965900962103304),(1241,783719255103447177),(1242,119860593524904),(1243,77380587377125211902304409),(1244,125354527137816),(1246,131956697071701),(1247,9445872495756322545845),(1248,4685981958111478079561),(1249,11437553318590417379366),(1250,194072325898302),(1251,129757943210053),(1252,3514711),(1253,2810167),(1254,761166618121920597),(1257,139104395919529),(1258,116558433525784),(1259,13023694084103609974816),(1261,12987016787981905764384),(1262,1544788004811014176),(1265,119311307178056),(1267,84627500849876327553220625),(1269,8707908163813171175630),(1270,756690507694350397),(1271,9445818460804647608401),(1272,792726454291046533),(1274,11437553318590417256473),(1275,77379554490089514330611913),(1276,648587622084124745),(1277,3023201),(1278,138553766936661),(1279,141295700902000),(1280,15301853269),(1281,999920078253449373),(1282,140753059356825),(1283,77380587588826834210037969),(1285,7859218291844841676948),(1286,12148121748),(1287,131954818482281),(1289,98960409042969),(1290,105565196328985),(1291,12138209819673881640968),(1292,900799097895395409),(1293,57126430742550716526936096),(1294,756683907134595081),(1295,1540284404713578527),(1296,864776896871931929),(1297,7822131125818600448055),(1298,12986944728737324982289),(1300,9335137974922786513058),(1301,702645111599407137),(1302,5756032705080064180249),(1303,139103322153108),(1304,160950945671164970507236966408),(1305,160950341060645181805954252820),(1306,160950945523554989120541605908),(1307,4685909879623765975069),(1309,12986944719391476154397),(1310,1139527817203261593),(1311,106389641590200916993515552),(1312,15301263413),(1313,125357210992693),(1314,15302197373),(1315,15200680120022714261529),(1317,125358553669716),(1318,67297846524725400636117739498574512134),(1319,7047228246642347704352),(1320,16912810037),(1321,11275083871),(1325,11437553330685716389913),(1326,9297861642867715055701),(1327,9335137999664684073136),(1328,116561117970485),(1329,140753059258521),(1330,168797668150216573936684183444274720972806),(1331,7969714099905478246416),(1332,14228103222),(1333,139103321948317),(1336,140753059455129),(1337,123159530176565),(1338,127558718431395),(1339,16912465973),(1341,7969754636150751002769),(1342,123159530414176),(1343,900767759061950487),(1344,1720444882482896927),(1346,103367843513964111937658905),(1347,9445872497402972487837),(1348,139103322054825),(1351,1720444883154198590),(1352,8560262138234817020038),(1353,1720444884228038750),(1354,1031445275242733721),(1355,1265568126448885833),(1357,1135023664128901252),(1358,1085469776657326242),(1360,140753059455189),(1361,596747854320938922644857962632),(1362,12987016787980898795549),(1363,1153027619224346784),(1364,176480139853886),(1365,972877036053012613),(1366,1720444882482815007),(1367,68010305438936717872816274),(1368,77379554463064067738771616),(1369,515043811359164435578936770705),(1370,15238595941778422620192),(1373,972865490711134341),(1374,1139510222534189209),(1375,108203546837467422882717769),(1377,12618036865012607426579),(1378,4686035998006323879967),(1379,1153060609002873020),(1380,1080980467325198420),(1381,1080973869248733255),(1383,972894630655205529),(1384,1080950779504418839),(1385,8276094662233603991441753449431069),(1387,93696436884977388666396697),(1388,1445725306757038142),(1390,10604437637),(1391,1724930340168450070),(1392,170982581846078),(1393,38386604799000266108305439),(1394,96718751334932020552007711),(1395,68010268698602296885616785),(1396,1720444884026351671),(1397,8301940149613803806870),(1398,15089733919008555704326),(1399,846776246755074181),(1400,62569327548896197049720968),(1403,972894628239057029),(1404,123314603042287727034376258),(1405,16175079625),(1406,9298059818841827450941),(1407,13245334264205453828151),(1408,1589827299619561545),(1409,1134993975838171159),(1410,9445818439364506919072),(1411,139101174407316),(1412,1134987379439861861),(1413,9445872500151751557277),(1414,4685909895569302077472),(1415,5192893616968946733665959965696136),(1416,14093884489946423025695),(1417,1153060607526084765),(1418,65289669037080275546341511),(1419,990910679572979869),(1420,1139529467276402889),(1421,990910679572979845),(1422,13208364209366677250121),(1423,13826056343),(1425,3763572688033721802774),(1426,77380144799411771899814089),(1427,16980279464),(1429,138553767657556),(1430,1139542110049312935),(1431,8560262142083443753095),(1432,139101174407332),(1433,3456759802610970293229149224906298101430632452),(1434,139101174259764),(1436,108312969494662),(1437,9445872495205224456360),(1439,76170185763930494244798588),(1440,1085487370991116421),(1441,8560262138234951237713),(1442,119860593524822),(1444,1860020734723022870),(1445,117110941851805),(1446,210022760964190),(1447,1400689309610598431),(1448,8412688192242478907524),(1449,1153060607593242805),(1450,122408425186410819356295234),(1451,119688342092277903713206338),(1452,12987070831177568362525),(1453,12617949347),(1454,7859209291242790887558),(1455,7969808679346279424133),(1456,240188780329855988082560630792),(1457,77379074744117759553290256),(1458,140754468438109),(1459,138553498312800),(1461,9298059812248247607377),(1462,15301845094),(1463,574473094970082794893887996036),(1464,15237582597774652137494),(1465,9335065917327406284959),(1466,72542928739268188256788544),(1467,972894630655205523),(1468,6198614972155459985481),(1469,1031445275444158665),(1470,53198639737299335484866695),(1471,711616023815725079),(1472,1157541660789178452),(1473,1080983215097413656),(1474,240188780329896535874450358289),(1475,31435871731111196889497625),(1476,1031441426146336916),(1477,132505648308417),(1478,140753663336649),(1479,12986944728737324965905),(1480,12986944728737324933137),(1481,14228455549),(1482,16912810085),(1483,77379554463060768935116959),(1484,9335065917328211648672),(1485,15302197301),(1486,756692158841544836),(1487,4772513297729498170630211276337890656881213469),(1489,9335065929974743072916),(1490,314470925933311835585707712529),(1491,10603995231),(1492,38387564200851427920691238),(1494,3579091739247999451158),(1495,60452489523641072220823584),(1496,1860043277261791305),(1497,14228455477),(1498,14228455525),(1499,756658069886468118),(1500,117110606307481),(1501,279805582297411222430007156758),(1502,7969714103204348756103),(1503,972864940955279495),(1504,14093884491596093440062),(1505,115457101755155197662339103),(1506,139102516387993),(1507,12986944724889504325663),(1508,38387195238943407693439008),(1510,33249297426092078395867158),(1511,1031448024491663561),(1512,227054990180374),(1513,1540287703248609302),(1514,255041944922882352690147565590),(1515,38386973688830349721944086),(1516,8276094660117651752209828521984032),(1517,1400689310684733502),(1518,1544804497015447583),(1519,31133566520765789206003734),(1520,6494042136800291659911),(1521,1157563651021733984),(1523,12986944728737795022865),(1524,1013428677709635732),(1528,8892199942172083364002),(1529,1013430876733087897),(1530,14093884489946423287870),(1531,8117540287063193264261),(1532,1445712111543705673),(1533,132504641609881),(1534,117111143178393),(1537,1153060608667295957),(1538,16980385955),(1541,1044931881915957381),(1542,954848886466486293),(1543,15301525589),(1545,1139530566720929996),(1546,477901076671890490673880834183),(1547,596741507091464576815783280772),(1548,972865490711109768),(1550,76473450434699699634307231),(1552,1085498915863208110),(1553,7969862721992052097172),(1554,3837386685925652897799),(1557,1031443076219478164),(1558,70427898747191049426509972),(1559,38385793119740826197688342),(1560,10939957300),(1561,140752589496489),(1562,34156213156237184156049425),(1563,1139543212447015076),(1565,117108928356404),(1566,11879637126),(1568,3579082729298489434143),(1570,1139543212245196964),(1571,4685968447862754230310),(1572,1049464617057697924),(1573,1031440876323643561),(1575,1044928033289470086),(1576,13577744987886713684072),(1577,1335350),(1578,8302007703608214364295),(1579,132506252411049),(1581,9297920205609078169724),(1582,1026900988382969909),(1583,9445759879369774923800),(1585,34155954870289456265691158),(1586,140752858054825),(1587,125357211492416),(1591,96718234970215894479208465),(1592,1026900988382969981),(1593,837766848812695697),(1596,11437553318590417379350),(1597,1134987379439861813),(1600,9445746397715199426713),(1609,9445872501801958572084),(1612,140752857931929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721193 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15763e3855d0f51 0x66c18b876504b5 0x211e06c84408f8f 0x1faa47ac0931235) (w 0x142442b48fb8b4a 0x1e7a48dc8670126 0x132c291479f8636 0x248e2d688888a47)) (q (w 0x14bc4268be31865 0x2732495c4d70a62 0x217c42688930a66 0x112c1b08aeb1146) (w 0x24e643787bb1136 0x24e438a81050fe9 0x24e64378b0310de 0x14bc444858b0be1))) (q (q (w 0x24044498be3139a 0x1eec26b889b08c2 0x222462585f09283 0x2734426885f0a62) (w 0x226c42f89411126 0x2c722f8c86f0f76 0x16e429f88891226 0x224c453857310de)) (q (w 0xc5c15f876e9227 0x244c47687f50edf 0x244e44988a710de 0x40c4a0c49b162d) (w 0x192c2798ad70e76 0x13ce22b88351136 0x15d427986c504b5 0x22244958c25022a)))) (q (q (q (w 0x15b440785cd0fea 0x229c2b98913109a 0x315c38a88a31126 0x4562f8845706c2) (w 0x24e443787bb09ae 0xd8407b811486c3 0x4563dd84d710de 0x1c9a1b0c1cf14f5)) (q (w 0x2f3a279c1a504e2 0x1a5455a45758916 0x2c322f8c6110c36 0x21f406f873b0346) (w 0x20d606f8a5d022a 0x244e44989c11099 0x8641a58aa705f9 0x6741f2834a9257))) (q (q (w 0x76c4fe4939830a 0x1e6408b80471293 0x3041f2829e822f 0x186c49c8117016a) (w 0x414234844d0d06 0x12e43fa84330226 0xa2c08a887d114e 0x1ec29685e70b72)) (q (w 0x16bc08187bb1136 0x312c29888888183 0x30438a8a63109a 0x40c21985e71126) (w 0x1eec2d7807b0a5a 0x14cc44940c19136 0x222208bc8a3109a 0x1cc0ed88930a5e))))) (q (q (q (q (w 0x1c44a441db8f32 0x22f434481cb0dd6 0x76c38a8105089a 0x12e406088a3022e) (w 0x21f43cc88a70fea 0x16bc03d8103022a 0x20d2060c89b0f76 0x1dd438a83170972)) (q (w 0x16bc08188a70fea 0x304407811510fa 0x3043c789fc8183 0x3063dd85af0206) (w 0x75c213828d0b3d 0x15bc1ff82450b02 0x4f447f86a11416 0x4ec0f281e90cea))) (q (q (w 0x15143c7829f0e4a 0x45e22f81150286 0x229a09ec5ed135d 0x228c09e884d02fe) (w 0x203c44981a3022e 0x217c08a887d0286 0x2fca08bc73b0182 0x98462d413d8916)) (q (w 0x1eec0738a0b025e 0xa7c0b288fe83b7 0x1eec437811701ce 0x45e22f81db01ce) (w 0x59642f80c110dd 0x2be41a14117822e 0x11e425b84b3076a 0x91616b815883b7)))) (q (q (q (w 0xb5e34885fb03b5 0x834157865b03f6 0x7ee0d4810504d6 0x83608282d70cb5) (w 0x20cc00c85a7019d 0x76c34a864b0c36 0xccc316863305ca 0x4140d482450cbe)) (q (w 0x1f043df8a1303f6 0x1f4c3e18103005a 0x195c47e820c819f 0x1f4c0d480cf0ca6) (w 0x1f0450981030f86 0x33e3df8105005a 0xada0edc1051205 0x41408e802f0062))) (q (q (w 0x20ca017c1051186 0x14c1018ac31396 0x18b430486290be6 0x194c19b827104d6) (w 0x47412287c31692 0x1f4c01788c30032 0xb8c50987bf020a 0x66081802d0f82)) (q (w 0x2ec3e4845717d1 0x64157826b0c62 0x9143e1881d05c6 0xbc4618119016a) (w 0x40c06787cd0fa6 0x1f0450987bf020a 0x1f045098159005a 0x663df8105005a)))))) (q (q (q (q (q (w 0x13f42a983910fa1 0xbe21984570936 0x1f6c01784b10679 0x1b4438f87cf0f92) (w 0x640c281a50336 0x1f043df80cf0f9a 0x662be86f9005a 0xb43e0867b0fb5)) (q (w 0x101c4d440198032 0x61440e8c2e805f 0x12c43a1841d0366 0x1f6c082833d11ca) (w 0x40c22b8a150f7e 0x15f437c802d0f82 0x1f6400c87d70bca 0x1dd43ed40198f96))) (q (q (w 0x643e687cb0f7e 0x247a018c02d0f82 0x14e0d182e5090e 0x1d0c0c2807f0251) (w 0x110c31a8b0d06e6 0x1efc25c831708e6 0x1f3c3e489310fb6 0x40c00c87cd0dae)) (q (w 0x1be43e5802d0f82 0x12e45ac40318062 0x120c36187db0d22 0x1f3401687c10206) (w 0xe0401887cb0032 0x1f6c3e887cb0502 0x1f3401687c10f7e 0xe410340198032)))) (q (q (q (w 0xd1c5f88348805b 0x20ec14340318bce 0x1fc45cc807f8756 0x1fa05dc1d105f6) (w 0x274a03fc28b05f6 0x303c42840cf92fe 0x2ec3d681430af2 0x101429040bb8efe)) (q (w 0x2fec3f3883f10e2 0x1d3c39686df090e 0x6140e181cd12ea 0xcac3bf82530cd6) (w 0xd22081c0bb022e 0x97c131823f024a 0x50c2dc8c4b1092 0xa2c2258bfb0a8a))) (q (q (w 0xbac3bf886b05ee 0x212205dc0bb0206 0x40e17b828b0ac2 0x6205dc5e70175) (w 0xbec00c412590d6 0x86462883b083f7 0x14943c981f906fa 0x152439f869d0d52)) (q (w 0x14bc2b987ad00e6 0x83606d8b3e8407 0x1722122c7df0549 0x11fc1f242818872) (w 0x120442f42878e56 0xa1e1438487054b 0x1104222845b06ed 0xade2d48018855f))))) (q (q (q (q (w 0x213a16bc5a710a9 0x1d2a1a1c8a517f6 0x3021b9c75917f6 0xe4604983818b4e) (w 0xc921f2c8f712d2 0x15143d4441d8982 0x120e2f384798b72 0x1ee2260c3e51096)) (q (w 0x2ef22a9cbfb0ef2 0x16a4451456180ba 0x2fec2a985798bba 0x43435545538982) (w 0x1ee22fdc5610afb 0x442304c87b0ada 0x253c44380370dfe 0x17ec2d385a510ba))) (q (q (w 0xde5fd8019127e 0xbec2ee850b106d 0x17401b812c8a17 0x154c00c850b1146) (w 0x18a62608bfb07ca 0x1aac06980370251 0x142c451893f0c52 0x2fec1f285530032)) (q (w 0xb0c15940378982 0x2f5c09a866f0c9a 0xfec2008321000a 0x1b1432584870a42) (w 0x2b4443641359192 0x1ba41b98739026a 0x7340db81c310f6 0x228c01b818503a2)))) (q (q (q (w 0x1fcc2a980190a16 0x225c1f281130656 0xde1a184c117f6 0x217209ac5a5110d) (w 0x98c43542c38722 0x151462585eb1092 0x20fc04987a90516 0x179c582883d08d2)) (q (w 0x3b423843438062 0x4c423a84870e52 0x21340c88bd7161a 0x115c4df8841174e) (w 0x3f4427830d0686 0x2c1401882330e96 0x1f8c23c87030bce 0x40c12943438bce))) (q (q (w 0x1b0c2eb87af0ae2 0x424264844d1392 0x1eaa081c8630ea2 0x11fc39582f904a6) (w 0x94e0c88b0d090e 0x1afc33e87a70899 0x59412985d30e9e 0xd2a081c103174e)) (q (w 0x1d9a129c2fb00fe 0xc4119830d0206 0x179c1298165160a 0x1f9c02087e48207) (w 0x8cc08187e90e8a 0x94c0b28b050062 0x239437840418bce 0x10438b86fb0e0e))))))) (q (q (q (q (q (q (w 0x2e2c230845b0a86 0x2c1401882330686 0x116c07940418bce 0x1ddc5ad89ab1716) (w 0x1060208011000e 0x2eb2079c39110d9 0x4140ce8103890e 0x2d2c39c43438972)) (q (w 0x228c452886d0686 0x18241a1c45b0a16 0x1c4c3f980f310ba 0xdc00c80411096) (w 0x3ce48087b88083 0x3cc22d85af10b9 0x3ac06c86aa81e7 0xf9607588e686e7))) (q (q (w 0x212c079c57901e5 0x97427743fb8082 0x91c1d2898b12ee 0x24041a4834b0592) (w 0x150c2f3828b0f2a 0x9762d48164848f 0x114a164c2471765 0xdac61589a10046)) (q (w 0xb245cd845b0a86 0x10414b83fb048e 0xf601e883e8593 0xf2200c2c90f51) (w 0xa2c1a4884f061a 0x1f8c15e85e70802 0xf602082c907f6 0xf438182470ded)))) (q (q (q (w 0x20fa01ec3fb006e 0x315c3d4404191ea 0x10062d48114848f 0x115c020c0411079) (w 0x21041fd824708e3 0x24d201ec03d0592 0x213448288d30abe 0x16e42d688430b52)) (q (w 0x22e2123c5e70a8a 0x91c3d442c9969e 0x23445c687aa848f 0xfee1238a510bce) (w 0x1cb446381b10e9d 0x11e60c287e710a2 0x13062d18c210b39 0xc02f81f712ed))) (q (q (w 0x120403e861e89df 0x214443186df0c5a 0x1d5c18e810110d2 0x230430c82b1056a) (w 0x2fc14c86370c7e 0x24c395407d857a 0x7dc00b807d08f2 0x16841d2897703c6)) (q (w 0x97c168830102ae 0x13bc10382490bea 0x614224856503f2 0xa2c2b68543052e) (w 0x179c4d783871202 0x13041d28b0e802f 0x5a03ec28b0b46 0x594002807d0abe))))) (q (q (q (q (w 0x26bc2a1803d0b52 0x179c12383fb1202 0x21c40498860802f 0x26bc00b825d04bf) (w 0x5e2f3824707f6 0x1bdc2f389af13a9 0x5e01b80170e06 0x91e38280e90701)) (q (w 0x179c3818b8d0e0e 0xe062b88848863b 0x2e341d2c5a702c9 0xa1c5d643fb8bce) (w 0x1eaa143c4b905f2 0xa742d2885503d6 0x1f944298105050e 0x2bec0c2831d07f6))) (q (q (w 0x1d9c2f38b8d02ca 0xa1e2f38b8d02ca 0x414430844f10a5 0x255c1c3809308ea) (w 0x179c5c68afb050e 0xa1e0c28019063a 0x179c17d8b65089d 0x2d2c081872887f7)) (q (w 0x61408283fb109a 0x1f8c22b88410972 0x40c1c8883c8207 0xa1c427831d0906) (w 0xdc01e80170032 0x1dfc4ad83a48207 0x98c2c0428790a2 0x75425681570782)))) (q (q (q (w 0x158c4aa829f02c6 0x169c0b282fb11ae 0x21443d6807d050e 0x150c5c68b8b15f6) (w 0x5c00c8103107e 0x5e01e80370bce 0x15b443d83430585 0x5c389884b0f72)) (q (w 0x1fcc00b886d006e 0x3cc00c403d802e 0xf600b884b007a 0x15ec0fe824d04a9) (w 0xea203ec31f049e 0xf6c2b740f38712 0x55e08b87148207 0x58e23f84870e55))) (q (q (w 0x21720eac8dd0c8d 0xadc08a424d8b4e 0x95608a887c849f 0x1ffa131c09310c5) (w 0x169c42842878b4e 0xbee2d482548587 0x87218ec9dd08a1 0x211c062421d96aa)) (q (w 0x12e43fb431f97ee 0x1cac049872c8687 0xf6e1f087ac8783 0x106c1fdc5dd0aed) (w 0x106e400885110de 0x2d8223cc5a71495 0x1694398448380a2 0x13062508592895b)))))) (q (q (q (q (q (w 0x1132277c45f0881 0xafc2a8450b8966 0x8dc19c4551820a 0x186435b865b0b7a) (w 0x2f1a171c2e30c26 0x4a22a9c7690d12 0x9c45c245638afa 0xcdc1f189c28adf)) (q (w 0x139434a865d0c96 0x214a19bc2bb062e 0x281c282426384c6 0xa7c00c43e38932) (w 0xc840c68b0c8af3 0x2d7c2b14581897e 0x154a2b1c1b5177e 0x129c39645538806))) (q (q (w 0x16864e28a3e8b27 0x19603282590d0d 0x1f1a2dec10516fd 0x27b43dd45d385ca) (w 0x1cb42e988008baf 0x175e2eb87a28ba7 0x294050823d0111 0x286007871a8113)) (q (w 0x8f608281a9089d 0x2822f5cb2711dd 0x20421740a18026 0x5a6001813702d2) (w 0x17d63ff80931001 0x182643985ab10a5 0xafc0cd82e502b1 0x11e4444461f820a)))) (q (q (q (w 0x18d62d288648c53 0x1ba2323cb4b0e39 0x13944ed820b8416 0x16ac3ff464d871e) (w 0x12cc23d8bac8cbf 0x18440a881188cd7 0x2012337c65302a3 0x16ac42e465f8cbe)) (q (w 0x1ade3ba88508cf7 0x20fa368c9e31725 0x1be642886d788b6 0x1c6e0b2845b1099) (w 0x219238fc5af0df1 0x186408d473f8b5a 0x128c05047438c92 0xaf446244918922))) (q (q (w 0x1b1432588b88ecf 0x105e20b80a08ed3 0x10723bbc03d0ff9 0x1c6220ec1b10bce) (w 0x3f402888cf0c1e 0xcac0c28119023e 0x1e3e2d3883c8c1f 0x16a42ae86610e05)) (q (w 0x2a4c35f867d0fc6 0x12c4422884b109e 0x162c15b4799907e 0x4543cc88fb0f7f) (w 0x1f0e15f87c68f83 0x23643b88359163d 0x1524039893f11fe 0x174a3b8c58b08c2))))) (q (q (q (q (w 0x15cc4dc82bf0cc2 0x2db449386bf0cfa 0x139c2768c670ee2 0x93c480858b09d6) (w 0x1e64230856d0962 0x222a127c7c1022a 0x1e6412785a50f7e 0xafc237424f822a)) (q (w 0x13ac3b8871288df 0x240427384ed08de 0x1b1432e85a90032 0x1ce418b892705ca) (w 0x1f04127880d114a 0x12c43cc856d08c2 0x162c47d424f822a 0x45420084eb8032))) (q (q (w 0x251c2ae44ed8fc6 0x162c63345d38032 0x15b408a84010032 0x1c2c19e88648cc3) (w 0x174c2c585a51116 0x19842d484b10032 0x13b6127811509da 0x1042e9c4571281)) (q (w 0x13b412785a90032 0x24c41f424f822a 0x93c276c509107a 0x12645e787968cc3) (w 0xc5c2b38ad68cfb 0x176c61986608acf 0x198657d824f849e 0x93e127845718ad)))) (q (q (q (w 0x1023b8c5a70229 0x1002020c661049e 0x452127c55d09da 0x11ba276c4ed0f1e) (w 0x19742e9872915fa 0x15cc12d83170d8a 0x21142388c571096 0x1f8c42784ed0a12)) (q (w 0x13b42848115056e 0x17a463289908abb 0x142408a855d0ffa 0x1c0a238c4ed08e2) (w 0x267a127c471049e 0x16a400c88ff09ea 0x1694230870b18be 0x11c612787bf049e))) (q (q (w 0x29c422a89f711c1 0x9542ed849907aa 0x152402084d708e2 0x3a2238c24f08c2) (w 0x11e2276c5db14e2 0x45420080190b16 0x9c45724401849e 0x11c4276840089eb)) (q (w 0x1dc2200c24f0a92 0x122c21f44719512 0x1ec2c588b289db 0x227c44a85af0032) (w 0x2184438855d849e 0xecc452898f09da 0x93c230854909f2 0x157462b88a489db)))))))) (q (q (q (q (q (q (q (w 0x118443084f990e2 0x176c494455d849e 0x118426b85a504aa 0xf562ed83d48ba7) (w 0xf54330c5a50229 0x222c2e98461131e 0x104276855d06d6 0x118427c44ed849e)) (q (w 0x36c15044f9849e 0x12645e7888a8abb 0x642d482550b5a 0x13e4430801d0aba) (w 0x13b4035805f0d46 0x11aa276c24f09ae 0x2f6a235c31b1306 0x93a27cc8b90642))) (q (q (w 0x198442a45d388e2 0x2b5a2c5c58b1512 0x2b243f2831715c2 0x162c00c856d0ffe) (w 0x19862f289008b17 0x174c42884610b16 0x162e2768401049e 0x22410382950431)) (q (w 0x15741cd813b0482 0x2d741df8443053e 0x15b42a482b71032 0x126c3b985bb08c2) (w 0xfbc12783890816 0x162c24b848b0142 0x226127846107fa 0x30bc103c19b1459)))) (q (q (q (w 0x3dc47d8c670483 0x2834168815f0166 0xefc2d4801912a6 0xda4038805f087a) (w 0x15241d883a90162 0x102c04487730b76 0x126c24b848b0142 0x13b420084610ada)) (q (w 0x4d2044c24f0b16 0xccc32988dd119a 0x81a058cb6d062e 0x12b2059c1850c56) (w 0x23ec05980b105ca 0x15b45e78c6708c2 0x2c458b82b68163 0x118427684010112))) (q (q (w 0x1984020824f0b16 0x282044c24f08c2 0xf5422a89f7164a 0x22412a85db0932) (w 0x118402084d70b16 0xafc6334041849e 0x315c2b685cd11f6 0x226544811508c2)) (q (w 0x45415f82c109d5 0x11c43ff40b19512 0x100402080890162 0xa1a020c24f0ada) (w 0x16fc23681651716 0x31942ee825c8113 0x2c600c8a610032 0xa741b380890a25))))) (q (q (q (q (w 0x2c448081eb0a2a 0x2c632f80898a92 0x177404485ab1655 0x22431480b11202) (w 0x22605889010bba 0x2c63d589951711 0x2ce3a0818f0f45 0x1ea43d98bdd1509)) (q (w 0x12c426787ac826b 0x81e2538bf682bf 0xc72127c2f90031 0x294c1bf8105033a) (w 0x28143d687a10dee 0x5c2f387b30a6e 0x121c2d287b10b06 0x97638e87af1726))) (q (q (w 0x141c3dd838f07b5 0xa1e5da8583002e 0x16741f582f511a5 0x1e242af83ab0b46) (w 0x1eec14387b10a6e 0x5c1c785e70ec2 0x10743a042878b06 0x1d843d087ad11ca)) (q (w 0x976143825d0f7a 0x1eec22b810b1489 0x1eaa12ec25d0a12 0x1ef212ec25d0bd6) (w 0x1b3c50e82670cce 0x1ecc3b082ed064a 0xa1e2f4825d0f72 0x19da14ac09311dd)))) (q (q (q (w 0x140c30888150826 0x57c5e8871d09fe 0x6fc0108105050e 0x1ecc3d0845706fe) (w 0xa543d585e90f7a 0x30620afc25d0f72 0x104c04c80c500ee 0x1de27f8503102a)) (q (w 0x26640a83c9087d 0x16d4266849b00ed 0x57c37b8af70132 0x115c29185b90a96) (w 0x9743dc82950f56 0x1eb41c781bf0bd2 0x16943c687b080ef 0x1dc3d48b270f76))) (q (q (w 0x2ac44da40998bd2 0x11845cb80990a46 0x17a40df80770f52 0x26647287ac80ef) (w 0x1e8403b87410f7a 0x57e59387ba80ef 0x1eb20dfc4cf0f51 0x1ecc36882879382)) (q (w 0x9743dc80770f5e 0x1ebc14387b2852b 0xa1e12e87b900ee 0x1ea43d6845b03cd) (w 0x1ef414a87bb050e 0xa1e32382b683cf 0x7be0f782f70539 0x169c3d5814f050d)))))) (q (q (q (q (q (w 0x102452984da850f 0x1ebc12e87b90f66 0x1a214ac7bd00ee 0x1bdc4e08bbf0f8a) (w 0xa1c38e819d0f5a 0x1ebc0f387b302e2 0x1eac12e87b900ee 0x1b3c0c287bd0b4e)) (q (w 0x1e82034c475052a 0xaac00c40998132 0xa7e2d486f7052b 0x1ef404c80690e81) (w 0x2665dc801880d3 0x27043d484ab1489 0xaae3dc87b30f5a 0x4a4097801f1739))) (q (q (w 0x1d043678bbf0f8a 0x6740c681a10dee 0x61403482870e3a 0x1eac0f380770f5e) (w 0x294c485401f8b4e 0x1ebc38e848700d3 0xa1e3de87b30ae6 0x15cc3d7847500d1)) (q (w 0x1dc00f87bd0f66 0x1842034c25d0f72 0x3dc08c87ad03aa 0x9e455941d58042) (w 0xfd420486cf0122 0x294c0bf890d0f52 0x1ee43d987610f5a 0x1ef403b87af04ba)))) (q (q (q (w 0x2d43d9857303aa 0x3ac33680e10dee 0x211c3d787bd0556 0x1dc00f828700d2) (w 0x169c3d5825d0f72 0xb243d0406983ce 0x1bdc00c80690e82 0xa1c15580e101da)) (q (w 0x169c3d587bd003e 0x9743dc80770f5e 0x1a63b48b10803f 0x1ef2048c34f09c9) (w 0x1a641b587a91382 0x3ae3dc87b311c6 0x1ef44e08b190f51 0x1ecc24880eb136a))) (q (q (w 0x1dc3d7825d0f72 0x2c9c3d681e70bba 0x1e42075c01f0f76 0x1ea43dd81d596f6) (w 0x9e63dc87b31382 0xa1e25c819d1215 0xa1c37b8c991735 0x9e423a84a70e3a)) (q (w 0x1ee42b989c10f52 0x6403b87af04ba 0x1ecc0f385dd1676 0x7c3dd87ad164e) (w 0x7e3de80eb076e 0x2d449d88cb0ded 0x28a41a340778042 0x7fc21a40eb8692))))) (q (q (q (q (w 0x241c1b884fd03cf 0x1bdc128849b01c2 0x62c0c786cf0e3a 0x1eac3d781850326) (w 0x7fe46e825a831f 0xb7c128c0ed0031 0x96e3d185bb0bae 0x9763de83990f71)) (q (w 0x195c30a88cb0f41 0x1b9a13cc7ad0042 0xb8c4a88695096e 0xc3c03b866b0c36) (w 0xce412587a1020a 0x1a7c24382790666 0x24ec07686f70e3a 0x843d280b504b6))) (q (q (w 0x1eb400f87a30f6a 0x1e8203bc0190866 0x31043d0424b820a 0x1eb213cc01f0f46) (w 0x37c00c42ab8722 0x1eec477899481bf 0x13941e68076856f 0x6a424385a902aa)) (q (w 0xaac3d5825b0f46 0x184c30e801f016a 0x3b438e861b0d2a 0xaac3d585a90032) (w 0x1dc125811880ef 0x6a405a80210f5a 0xadc37b801f0f46 0x11fc13c40778f76)))) (q (q (q (w 0x2ebc0588a4481db 0x1e8c0cb84ef08ea 0x3b43d584bb003e 0x121c00087a08163) (w 0x1e9405886f702da 0x7c3d181970042 0x1e82000c7410b52 0x1e8a058ca53067a)) (q (w 0x1bdc3d6801f0e92 0x1eac23a807709de 0x2e72076c7bb08fe 0x294400c812916be) (w 0x1dc3d6800108be 0x6ac36781850f76 0x7c3d181a90dee 0x27a0aac7bb1726))) (q (q (w 0x2e7204fc1810476 0x5b609781290a3e 0x1eac0b8896108be 0x92c5db4181829e) (w 0x415581810dee 0x3b43dd80770f5a 0x52c3d1400182aa 0x2aa40a34077803e)) (q (w 0x843de8a5300ee 0x175c38e801f0f46 0xc22000c01f0002 0x1fe44b380850146) (w 0x10a42ef8c1d091e 0x53c26a81bd0ef6 0x2162ed848e80ef 0x215a051c41f09a5))))))) (q (q (q (q (q (q (w 0x214442e84b1099e 0x176c28040ed907a 0x6f405180ed02ab 0x218403b814f09aa) (w 0x2c4c27b80848303 0x21623080190302 0x3d409c81dd0f55 0x1dec212846300b2)) (q (w 0xa5c0a784d5037a 0x2e001800b010a 0x176c28080ed10c1 0x1dc0a784d5037a) (w 0x280c051400b8016 0x135400584e9010b 0x25404f400b829e 0x2040b483090036))) (q (q (w 0x4dc09f86ab14d6 0x107c209842509d2 0x53c26a81bd0ef6 0x552005c00b00ee) (w 0x2c0de814f09aa 0x133c230883c8017 0x12c4430885110ae 0x2e03b885d0016)) (q (w 0x132c05185db0981 0x21427e40778016 0x6f40a784d50016 0x79400c400b80ee) (w 0x20614e801880ef 0x62042c2a10031 0xbdc00c409f85d6 0x39e073801881db)))) (q (q (q (w 0x6207ac2a30031 0xa5c07841379162 0x34e069801881e3 0x6206dc0db0031) (w 0x3bc00c40e381c6 0x4fe0f4801881df 0x620aac2f10031 0x7ac00c416985e6)) (q (w 0x77614b81f28303 0x620f2c29703ed 0xc1c00c41e98536 0x7ce47f801883d7) (w 0x28520fbc5fd0031 0xc0c00c423b852e 0xa6e567801884f3 0x6214eca0d0031))) (q (q (w 0x2aac00c42a1913a 0xaae45080188547 0x6215bc8370031 0x2cc400c42e3960e) (w 0xbb6596801885d7 0x6213ec27d0031 0x22ec00c42f196c6 0xbde3cd801885e7)) (q (w 0x6217cc8130031 0x255c00c4303927e 0xc265f98018860f 0x621a7c7810031) (w 0x1a8400c43679032 0xd461a8801886d3 0x621c4c7250031 0x25b400c41438286))))) (q (q (q (q (w 0x98613080188733 0x621cdc7f10031 0xa5c60b43ab8f6e 0xf364a680188793) (w 0x621edcb990031 0x77c00c43eb91ae 0x96012801883bf 0x621f7cabd0031)) (q (w 0x25c400c43fd9896 0x10a64168018884b 0x6221ac2970d15 0x56c00c41ed83da) (w 0x326064801882b7 0x6221ec2970891 0x2ac00c444996a6 0xb2e16580188157))) (q (q (w 0x62229c29708a5 0x9b400c44558cea 0x118e5fe801884db 0x62238cb770031) (w 0xc1400c447f92a6 0x7c60f88018860b 0x6223bc29708ed 0xa5c32140d781ae)) (q (w 0x4f609e80188917 0x62247c75f0031 0x2bbc00c4117822e 0xa5e14b841a892f) (w 0x620abc1570031 0xc400c425384a6 0x2ee05d80188063 0x62122c2450031)))) (q (q (q (w 0x1fc00c420d841a 0x33e067801880ff 0x6220dc5630031 0x2c5c00c44ad9636) (w 0x132e2ae80188983 0x218200cc1ef0031 0x21443a681ef91ca 0xae602882b889a7)) (q (w 0x28624984a50141 0x67426dca17105d 0xad63a182b489cb 0x193214bc32b052d) (w 0x22140ce858913f6 0x1d3c396855508ea 0xf0c2bb85c70b92 0xa6416888710ae6))) (q (q (w 0x20fc2018533052e 0x177428489af10c6 0x16bc42885a910de 0xaf443381130efe) (w 0x226214bc5830f5a 0x13942e480471266 0x14fc28a8357086e 0x218c39f85dd18ca)) (q (w 0x1eb415e877f0a12 0x219c299829703c6 0x138c11b83a2852f 0x16242c78ae91476) (w 0x2374354807d0d22 0x100c0ce88c10d2e 0x218c31b863d0c7e 0x206c4348509052e)))))) (q (q (q (q (q (w 0x21c42b98533057a 0xb44563407d90ce 0x78c1cb863903ca 0x8641098c0b008e) (w 0x16b44548256846f 0xac418683451132 0x1b7c15c86111182 0x8dc0fc830b0376)) (q (w 0x21bc5b98863033a 0xa2c15e877f0b52 0x20fc3d685450bce 0x8de08983230e5a) (w 0x16f419081870ecd 0x1cb419182370e9e 0x24aa0c3c8710226 0x53c08d860f008e))) (q (q (w 0x115c1648862846f 0x186411b80c710a2 0x16f42dc88b90c92 0x13842a2828b0e9e) (w 0x179c1c781870f5a 0xaf43bf886d007a 0x13e43a740c790e2 0x61e063887110ce)) (q (w 0xfdc11bc5dd0fc1 0x61e3bf87ad030e 0x21ba12bc5bb0fc1 0x1aba12bc2570d66) (w 0xc8c396883f00fa 0x1f608980c7030e 0x8dc1c7871f1201 0x16a4437807d0f5a)))) (q (q (q (w 0x7f4135894480fb 0x61e3e1872c818f 0x136a14bc25710c5 0x2544061804f06ba) (w 0x237407c8ae91666 0x12d425e85331182 0x30e2b98403074e 0x20942c4842d079d)) (q (w 0x194c34486a50666 0xe9c13784bd0186 0x14cc0d480c7020e 0xaec20183170ae6) (w 0x1d34049874e8187 0x215c0498866818f 0xac6205841684df 0xea41d9803b03e1))) (q (q (w 0x11645f4403b88e2 0xae625c86a683e3 0x203205bc0b70551 0x2f841a742a9807a) (w 0x21740848bba8593 0x20f40c280cf0e9a 0x1f943bc834b136e 0x7ec3bd85dd10ae)) (q (w 0x4a2067c39b10a6 0xc0c2b085fb069e 0x15c421e859c86bb 0x2f7a1cdcbcd03f2) (w 0x3021d1c1090976 0xc845d440c18126 0x34402a43c3897e 0x133a02ac129025a))))) (q (q (q (q (w 0x26cc10943cf8992 0xb1410f43f78436 0x1974325833318f2 0xb740ac421f862e) (w 0x102e15f8c2e858b 0x8de4288237135d 0x194c46e88cd10cd 0x105e15d83170666)) (q (w 0x8ac48281e51545 0x21b42ec8a870442 0x6a44cc81f9082e 0x21c402f8a3d0e0e) (w 0xcc425382070d62 0xaec02088630efe 0x1be43f382371002 0x772103c851071e))) (q (q (w 0x144422180230486 0x164c43740238a2a 0xeca0eec2df05ba 0x21e2115c5391682) (w 0x1be2f080eb00de 0x214211bc5ab10a1 0x90e4328c0f0b1a 0x7da16fc3171241)) (q (w 0x7de2d4835100c2 0x14fc2dc85db10de 0x90e23282430f5a 0x7de31a85bb03ed) (w 0x39c502850d0109 0x1de4089852b082f 0x10de2d482c3085b 0x16ac34241f783ee)))) (q (q (q (w 0x234c607443d90ca 0x12d64e9843308ce 0x21c4246c3170919 0x303a25ec8670346) (w 0xfbe39683ef0302 0x12d44368969097a 0x4a225fc24310c6 0x7ac06f81371312)) (q (w 0x12343968185032e 0x90c4318867097a 0x12fc43884b510da 0x16ac0ef8864826f) (w 0xfba09bc137107e 0x90c43181370902 0x7dc43788010b5e 0x4bc07286b0826f))) (q (q (w 0x1b40da8bbf1832 0x9c40d5810683bf 0x70407b8054820f 0x1b1416d872d043e) (w 0x65c5e18831146e 0x41c36f81df0e9e 0x21a415d82df03fa 0x15cc18b824310c6)) (q (w 0x261c436853310e2 0x2d4202ac86710de 0x44456e8be10302 0x18409581df04ea) (w 0x125a083c0e704c2 0x262409f84ad0b82 0x4ac08381d702e2 0x9840648061025e))))))))) (q (q (q (q (q (q (q (q (w 0x15421280e7085a 0x2004121877f071e 0x44c09b868510a2 0x219202ac1f710de) (w 0x20fc2a486050406 0x261c436887100aa 0x21bc09b88510d0a 0x2004433811303ee)) (q (w 0xfda064c7e700ab 0x23c2e2410792d6 0x16243968555031a 0x99c3548691131a) (w 0x2f0449b86c10d86 0x219c29985730806 0x218c5d38779107e 0x26dc3a783210486))) (q (q (w 0x1f9c3bf80c90bba 0x302c0f2408f90e2 0x234c112830b020e 0x261c075828b0a8a) (w 0x26dc047886d0176 0x3243bf85dd0ef2 0x3ac21b886e81d7 0x18406a82c2820f)) (q (w 0x32447981118252 0x41c2d980eb10de 0x18405c8c4e826f 0x4dc0868989021e) (w 0x41c2d885b302e2 0x2e656e8aba80c3 0x1b7a088c1110259 0x1cc036883f144a)))) (q (q (q (w 0x1d3c46486c30d22 0x21c40308ba70fce 0x2f5a09bc24310c6 0xb3c36f8131032a) (w 0x8fc19d833f0512 0x3064358803f0432 0x2e408880f7026e 0x16cc2d880610e9e)) (q (w 0x218c075886f020e 0x1f9c43880c90486 0x2ec204886c80c3 0x2e624385a90a42) (w 0x274c4c388d30879 0x1774047877910da 0x1b7c3a780b910de 0x70c0e681b70e5a))) (q (q (w 0x21c43f38061030a 0x90c43181130192 0x77440040618f5a 0x2e623d860a811f) (w 0x216a05dc40f1629 0xdac1ce83e70922 0xeba064ca9507a6 0x1aac02e80c90a7a)) (q (w 0xdac22e81450dfe 0x32429e83b28193 0xdac37f86ab00ba 0xd52064c45d028a) (w 0x3ae1d983a900ba 0xd541d7807308a5 0xdac14d86ff0c1a 0x32429c845d028a))))) (q (q (q (q (w 0x1de42cc83c8820f 0x3ac14d80230a32 0x10c30686ff028a 0x14e422e805d075e) (w 0x176083836b0192 0x326257855f13d5 0xdac48c8595135d 0x109c615801b00ea)) (q (w 0x1741b583af0752 0x6c61540758a72 0xe3c02080228037 0x166a011c53906d6) (w 0x8c1ff855f0bb2 0x2a441c6839f07da 0x8e29c836b00ea 0x174011848b1855))) (q (q (w 0x3ca011c36b087e 0x2e3203ac00f081a 0xea4075c5110b2a 0x183461580d906aa) (w 0x2dec252849300ea 0x3661b585390046 0x124c06c801b0455 0x6e1b5802316f6)) (q (w 0x8e00d82511855 0xea421f84230191 0x18341aa83b9077e 0xdac00d84710a72) (w 0x106459740238046 0x7b41b5802300ea 0x1f9a011c5390036 0x2cba03ac7a70b7a)))) (q (q (q (w 0x7b401183c501d6 0xdac306801b08e2 0x167a00dc45b0a72 0x16405d40238afe) (w 0x2ee3198ad280b3 0xf2c36185cf0911 0x11345d686891392 0x318c25c85730cf2)) (q (w 0x1ea40da835c8193 0x1b3c16e88f90dee 0x31bc199823102fe 0x10cc3d0814b0f7a) (w 0x1e8c0d187b30042 0x2ea06cc583003e 0x8d4135869105aa 0xc6c3cf86c30666))) (q (q (w 0x1ed43de85730246 0x68c3d987a50042 0x1d0425d801f0f46 0x3ae2028be68177) (w 0x16a438e825117d1 0x1e8c37b87a10f86 0x1ecc2b98457003e 0x16a4073816c81e7)) (q (w 0x3ce07984570372 0xd8a083c0e709dd 0xd5c05a83930c2e 0x28741bf843f0882) (w 0xfd43d486f70d9e 0x13ec59281b9037a 0x1e8c3d9802109fe 0x179422b87ad003e)))))) (q (q (q (q (q (w 0x92c12087a08223 0x140c0dc81bd0dee 0x44440a849b0822 0x8407987b90bca) (w 0x115c3d6801f0f46 0x96c5f485d681e7 0x16ec22b801f01e6 0x2e943de40f38f7a)) (q (w 0x202c37b86cf0f52 0x1ee40dc81bd0562 0xf5408884ff09f6 0x3cc08a85db0932) (w 0x1eb400f87a30f66 0x28744d440f388ae 0x1ea4507841306fe 0xfd43c282b1136a))) (q (q (w 0x842ed83d509f6 0x1eb407f84570f66 0xba088c0f30e82 0xbe01086cf143a) (w 0x1c743d083150c3d 0x283c1bf802f0392 0x7c3d187b30f52 0x1ee43d680ff030a)) (q (w 0x11ac3de402f8f76 0x1ecc0108ae70bae 0x1ef2091c01f0f46 0xbc091880b12e6) (w 0x1e8c01087b90222 0x1d0422b87ad003e 0x1ef2017c18501e6 0xbc2f28b25026a)))) (q (q (q (w 0x1d043d6801f0f46 0x424162402f81e6 0x1c743d08111862a 0xbc37b8107038a) (w 0x7c3d18021030a 0xbe07987410f5a 0x96c2eb841f03cd 0x843cf83331016)) (q (w 0x1b1432e831b08ae 0x1e8c3dd87ad1502 0x2afc0b74107803e 0x63c0c986f70f62) (w 0x1afc34d81070166 0x9743de87b91502 0x13f427f85db0bca 0x1e8c3d98433005e))) (q (q (w 0x115c26b87ad003e 0x1d92017c0f30e82 0x175c3de8a810636 0x1c740c580210f5a) (w 0x126400f87a30936 0xbe0798741005e 0x7c3d180b10f59 0x197406c80ba8163)) (q (w 0x1eb43d98bc10d8a 0xbc3d78a530f7a 0x2ce00f87a30296 0x176414a84351735) (w 0x2c437b80b30f72 0xbc3d780010f7a 0x2ce5c683e08163 0x40588bc50e39))))) (q (q (q (q (w 0x1bda058c02f0f5e 0x1ecc3d080b10462 0x1ef43d6801f0f46 0x106a017c02f0f5e) (w 0x31bc16e86cf01ce 0x28f432e871d028e 0x13445e086f70d8a 0x1ecc01083170462)) (q (w 0x12c43d6801f0f46 0x1e8422d8583005e 0x863de85090f5e 0xbc2588b790f65) (w 0x863d680210f52 0xbd41f483f10b35 0xbc29b855f0f12 0x2cc01087b90bb2))) (q (q (w 0x1eb401087b90bb2 0x1e8c19e87bc8043 0x1e8401784b1003e 0x843dd829f0f5a) (w 0x2c42738bce8163 0xbc01080010f5e 0x2ee0108b948167 0x2ec3d880b3037d)) (q (w 0x2c42f287bd0f72 0x12c401080010f5e 0x63d987ad005e 0x40af40219726) (w 0xc5c0a340018042 0x7a017c97d0043 0x24c121401f8082 0x2ce11283448163)))) (q (q (q (w 0x200fc38f003d 0x142407440bb84e6 0x3ce632800081b3 0x2c423285ad10aa) (w 0x41e28485e301b2 0x2dcc43088e5018d 0x301403e80930002 0x134a083c1070a12)) (q (w 0x2cd418282e301ce 0x22fa058c1070162 0x13c41f54123880e 0x1b64091885d18ae) (w 0x41ed81d30dba 0x41c4288857020a 0x7c41e80b10e0a 0x2c424c83068163))) (q (q (w 0x2058c1070bc6 0x41c00f813187fa 0x236a083c0b10866 0x2c421981070b56) (w 0x4d62848236820f 0x4d409bc09303dd 0x146c237414b8a12 0x1b74005872b0aa2)) (q (w 0x2d2432986110e6a 0x216408282bf000a 0xc5c430400b8126 0x2e1c61281fd0016) (w 0x8dc005c09306fe 0x41c2fa814b018e 0x52e284826f0a62 0x52c074844b056d))))))) (q (q (q (q (q (q (w 0x52e2ed850911b6 0x11bc18b850910c1 0x5b6284885c82bf 0x22f42848bd310ad) (w 0x414168815f0ca6 0x14241e0415f8126 0x5bc0af80d882df 0x1ffa06cc14b03d6)) (q (w 0x24c06c815f8a12 0x4d443240d9820e 0x41c02a80d981b2 0x31541a7836080ab) (w 0x142423280c70dba 0x4d6049818b033e 0xc220c7c5090db9 0x237c09441958932))) (q (q (w 0x31541a781b90546 0x67e0ca80c708ca 0x1dac25683771745 0x5b424c845901ce) (w 0xe3c298853510ae 0x142446d41bf8a5a 0x6fc54e816c8387 0x4cc16341bf8a6a)) (q (w 0x23426184c70c62 0x15342c8855b0ab2 0x196420386230d52 0x5b40c786530caa) (w 0x99c54e8c73066a 0x67c0848315000a 0x41c08982270126 0x22f40848bd2811b)))) (q (q (q (w 0x4cc0ca88568267 0x24c18a83350ca6 0x6560f482c88267 0x24c0b682710265) (w 0x67c1b0818f0896 0x70c0df808d032a 0xb440b48249026a 0x89c15080550126)) (q (w 0x52c06c81070226 0x5bc0af80d908ca 0x52c0f580550126 0x14242fa4055820e) (w 0x3660828584811b 0x218418b8bdb15ad 0x28c36e41338126 0x6e40658c810ec6))) (q (q (w 0x80406384b10d4a 0x21844728ac9099e 0x217409980e908ca 0x9bc2ed82370126) (w 0x1d340bc88608147 0xaec049837f0016 0x28c22580e90d5e 0x142446d826f0a62)) (q (w 0x2e02a8107011a 0x4143b740558002 0xaec0c58110811b 0x31e41386528147) (w 0x1d9a065c77d0f25 0x3f60c880fd0642 0x2099c9c10e25 0xa9439d41358a76))))) (q (q (q (q (w 0x1b4000414b82c6 0x1b7404986de80db 0x21442d783fc82bf 0x1041c7800b0d76) (w 0x15e2005c7e70002 0xafc0d480b51436 0x13c080871082db 0x1a4408f81191476)) (q (w 0x19244fa404f8c32 0xafc0d4816d009e 0x5b614085788233 0xf7c05e86650239) (w 0x13c0238a8f1476 0x1a5c46e86150d22 0x194c32b865b0432 0xb44150802104ee))) (q (q (w 0x14c408c81f902da 0x219439686d7062e 0x6041cc85b910e2 0x17643bf881b10d2) (w 0x151400588630352 0x43f382bf10ce 0x172208cc0610e0e 0xcac2ec82d1011e)) (q (w 0x1cfc08c408f8232 0x21c20c7c5d9120a 0xa644b286550042 0x63c25383230e5a) (w 0x218c0f18119011e 0x1c1c3f382bf0016 0x274c000408f80c2 0x23c622873e8233)))) (q (q (q (w 0x46421c80850002 0x814358418f811e 0x56c54e83670426 0x17643bf84cb0892) (w 0x23c0c7873f0a8a 0x17640c789050002 0x21920adc237011f 0x1764168815b158e)) (q (w 0x15141eb851082b7 0xd5c017418f8abe 0xafc43188710a22 0xbe42880610e0e) (w 0x1cb40a084951689 0x157c482818f005e 0x1f9c2a2800b0bb2 0x303c0ad808f0002))) (q (q (w 0x1722017c08f10a2 0x1f43f3408f8bb2 0x200404781fb0283 0x23e0308707005e) (w 0x11a421c807d05c5 0x1c1c00589d30fce 0x200400b838f00c2 0x40478583005e)) (q (w 0x1f61e682b6805f 0x7ec0f581871001 0x184383807d05a2 0xbc43688710ae6) (w 0x1f600087e710ce 0xaca047c3170fcd 0x219c436857315c2 0x1f9c15f8871011e)))))) (q (q (q (q (q (w 0x20040308707005e 0xca0adc07d0bba 0x11fc3968851009e 0x27c41b786ab01ae) (w 0x99c36f81f906fa 0x1c9c27985250f26 0x1b0c32e869b0d22 0x206c43486c50d7e)) (q (w 0x2d415f81a90ae6 0x15cc2e8886d0a5e 0x219c0308707011e 0xf34432857910da) (w 0x1f9c0ad80f700ea 0x21c401780610e0e 0x218c2ee88010002 0x11ba019c07d0bb6))) (q (q (w 0x1f9a047c3171306 0x23c43340d78f86 0x7ac39680610e0e 0x1774400803305a2) (w 0xbc436887100fa 0x35c38340338fce 0x219c436857300c2 0x81c41f407d85a2)) (q (w 0x206c43480c30b5e 0x4017886d10ce 0x184383803310e2 0xbc03e872d0fce) (w 0x200203ec2d110e2 0x184383807d0282 0x1f601982970066 0xcc03081410e0d)))) (q (q (q (w 0x99c47886de811f 0xc5c0d4872718de 0x5060ff865281af 0x15cc16f81f901ae) (w 0x50206bc83f0582 0x23c40088670ae6 0x506017886d10e2 0x172c428850f07b9)) (q (w 0x86c19b847508fa 0x99c2c386df00e2 0x5043938c6f043a 0x15cc40d8869088e) (w 0xc5c0d482c100fa 0x218c06b852f10ca 0x200441f85490082 0x44388033011e))) (q (q (w 0x21b443380610e0e 0x1f9a03ec7e7005e 0xcc434881b0186 0x21c4047880100fa) (w 0x1c1c017886d10ce 0xbe019829700c2 0x2019c5470001 0x4fc000407d8286)) (q (w 0x30e10d8000811f 0x203bc0770001 0x14fc000405b80b6 0x5062d3811681af) (w 0x82a0adc1810001 0x178412941819432 0x1d642c088a4830f 0x20c7c7f30e72))))) (q (q (q (q (w 0x12ec3a641958422 0x121c0c7419f90a6 0x2c320c7c87b0e72 0x214a0dfcba70296) (w 0x1fa20e2c0010286 0x18443f875111ca 0x1194616808483a7 0x75e00081d102ee)) (q (w 0x77645e84051229 0x1b820efcc3b0ef5 0x8243a8872f0312 0x237454988568313) (w 0x58c25c83bb0d12 0x1f439588610dba 0x7ec08b824f00c2 0x7ec08b85a7038a))) (q (q (w 0x6fa0f1c57903ae 0x1cac43082f1031a 0x169c0e980010286 0x73417982ab061a) (w 0x160c3b981e30136 0x15e40fd8117049e 0x193c00041d383ae 0xd241948aa703c7)) (q (w 0x27c127818f051e 0x75c2bc81fb022e 0x78a0e6c1cd03a6 0x73417982f903c2) (w 0x18204dc1d30136 0xa5442e41cd8722 0x8cc1a4882304f6 0x6dc0e681df024a)))) (q (q (q (w 0x74c2bc809f01da 0x77e0a1829481db 0x169c0df8a230fc9 0x1d740ee8a1e837f) (w 0x58c0df87f70dda 0xe4442941bf974e 0x5c0ef81bf03bb 0x26c076818f0312)) (q (w 0x45c127806103a6 0x5e0eb857903f6 0x7ec08b85a70389 0x1f204dc1d70af2) (w 0x16043a6407d83ae 0x58c430872b0fca 0x45c127807d0b4e 0x1f604d857903f6))) (q (q (w 0xd04611848f0af9 0x1f441c8579002e 0x1aac09f821a8137 0x11e2076c10d0242) (w 0x49c03386ab06a2 0x20e404d85b701da 0x45c2f380010286 0xd0419f81d703f6)) (q (w 0x5e03e8579002e 0x14b403dc07b0001 0x252c44f806102ee 0x112c000407d802e) (w 0x217444b807a8137 0x3b6142800080f7 0x5dc232852d00f6 0x1ee00b80e700c2)))))))) (q (q (q (q (q (q (w 0x60c0bd809f155d 0xd400c8233125a 0x31542b0812d0a96 0x44c37a80df021e) (w 0x1ec062858303a2 0x5dc00b80e301a6 0x1faa01ac4650bd2 0x41fe875311ca)) (q (w 0x169400b80e700c2 0xd403e8429022a 0x1ee6198000806b 0x22201ac5e9006a) (w 0x5c073832b08ce 0x33c649407d8002 0x1bd40fd88d300fe 0x39c030807d0226))) (q (q (w 0xc203fc5e7002e 0xbc40db81a1149e 0x1fc0a585810e9a 0x270425c894f0bce) (w 0x24c408986f501be 0xd4429807d127a 0x5c07387e500c2 0xe4400b80e710c2)) (q (w 0x39c0e6885700c2 0xc62d48017802e 0x201ac5af002d 0x104000407d8112) (w 0x226200800080ff 0x23ca067c0ed1145 0xf0c3ad81b70bf6 0x1cc0a2847703f2)))) (q (q (q (w 0x222400b80010a92 0x228c4e0884d00ba 0x95444980610bce 0x1fd40b2845f114e) (w 0x38e4d7800081bf 0x33a06fc16501be 0x229c06f884d1382 0x594449825508be)) (q (w 0x1cdc1bb40cf80c2 0x15ac13f80b281bf 0x79460a40b38b86 0x171c17f82ef1132) (w 0x110c07287fb0166 0x208424884a301be 0x5c4c389b718ca 0x177422f81130f16))) (q (q (w 0x17740718001019e 0x23dc03e40b3819e 0x18419589c1107a 0x1f94058885310ae) (w 0x218401a80b3019e 0xe8a03ec0350166 0x1d340cf81090736 0x44db85450516)) (q (w 0xdfc46988550a62 0x1f401b885d071e 0x215c3f280b110a6 0x18406785dd0166) (w 0xd4089878b002e 0x2b7c55640318062 0x1743f140358212 0x152400040378fd6))))) (q (q (q (q (w 0x2c607081f080fb 0x1c62059c2170001 0x1c22067c1a3032e 0x50206fc69f0faa) (w 0x1b8208bc85304c6 0x1c22090c6c70352 0x245a093c1a50356 0x41c35a413f8a76)) (q (w 0x2c2402a8c528283 0x19c41a983650ce6 0x854000414386e2 0x1aac57d8376828b) (w 0x42c35541438286 0x1fa0a1c4570286 0x14dc53a8375071e 0x1fe1a981430d56))) (q (q (w 0x1414148809d0761 0xf402085a3071a 0x150c1db83d707b2 0xdec1c7842308c2) (w 0x50c2f2807f06f2 0x8a411180c50d56 0x1514000407f86a6 0x50e3c58352813b)) (q (w 0x78459c8047042d 0xd4c00086ab0a8a 0x1b343478b9082c7 0xf441ca828d0cd2) (w 0xd5c339837706fe 0x1aac2a281430452 0x58c1a986b90002 0x1ac403f87010972)))) (q (q (q (w 0x1ad4118876c82c7 0x58c1c78177807a 0x1ac403f8701018a 0x1e741a986b90286) (w 0x14c40bb416386a6 0x1fc38080c50d72 0x1e740a186b10ce2 0x2a6a03fc35302c6)) (q (w 0x1aac59c807f186e 0x14dc61b8c7a8287 0x58e3558b3900fe 0x30c42f3843b0b71) (w 0x14dc59c8c37045e 0x58c03f83530d56 0x1fc35585370286 0x1c0402a804080ff))) (q (q (w 0x1ae435a86a30462 0x89c3b680010d62 0x106349807f0a2e 0x10435585450f29) (w 0x22dc35540418002 0x41435a41438d26 0x11d425c837f063a 0x1a8c03f84450d62)) (q (w 0xefc1e2803d133a 0x67406280410772 0x5043808143002a 0x5b44e940158d26) (w 0x7ec56386b107c2 0xe3c0a1801501e2 0x17840628113007a 0x238200ac6ab0d26)))))) (q (q (q (q (q (w 0xf141df80150062 0x114a00ac0410772 0x317403f86ab027e 0x31603f84630d26) (w 0x1c0435a82310d45 0x1af400a868708ae 0xefc1e2899d018a 0x1a8a078c0410772)) (q (w 0x11d43c186b5047a 0x1a1c03f80f1087e 0x1a4c06286bd002a 0x563588041077e) (w 0xee434983c51825 0x5600a8041077e 0x482020c4230561 0x70406e40c5824e))) (q (q (w 0x3c60d7825881bb 0x13d2090c5311159 0x10242b741278326 0x44615d8110827f) (w 0x1920a0c2bb0589 0x9fc0004065835e 0x58e14180008287 0x20b6c2890001)) (q (w 0x150400041778516 0x60e146800082f7 0x20c4c2770001 0x1c4000418f84ea) (w 0x1ce039800080e3 0x2033c0670001 0x15c000406380c6 0x17e02f800080af)))) (q (q (q (w 0x20c9c2050001 0x84c000406b80d6 0x610c8000833f 0x1452064c0c10191) (w 0x16a400a41a582b6 0x312403f81a5036f 0x1ffa0d2c01518e2 0x6fe40287fd00ba)) (q (w 0x1e1a0e0c46716dd 0x16ec03f83b90862 0x26c089878b078a 0x16e200ac0150d56) (w 0x1fe22b85e5013a 0x7163868031100d 0xec20e6c5d91285 0x6920e8c0730066))) (q (q (w 0x16e2087c10f021a 0x153c01d41d380fa 0x20ebc36b0a7a 0x56c1c441df84ce) (w 0x30c2cb851283c3 0x79e2f685b883c7 0x21fc0f5caff0631 0x21043f480311006)) (q (w 0x4645b341ed90ea 0x7b643981ed10f6 0x46443f81eb10f5 0x200c43a85a910fa) (w 0x7ae42087e90062 0x7740f581e103d9 0x30c61e80b283d7 0x7ac22f81dc83db))))) (w 0x58e0b180c283bb 0xc548802703d9 0x774233807d00e6 0x7)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127555161342088),(1,1008890438096781399),(2,67),(4,119860593524869),(5,139104395993174),(7,119860593524871),(9,119860593524883),(10,84122438516868),(11,12953264180),(12,125907034808372),(13,132506520821961),(14,11073994836),(15,15101141185),(16,792320012116377257676275900445),(17,72846488539933675336630447),(18,8560320691077555454004),(22,11678310537),(23,2072662),(24,1581209),(25,16175145161),(26,4685896380920652816415),(27,959350839980916790),(29,39881545959617351220865758086777028660),(30,12952928328),(31,972869339471618183),(32,123709689569481),(34,59847953106111429574983815),(37,14647043593583743614985),(39,4783682726141453019239735569762428659135881236),(41,37782510891631169438613533),(42,1139536065150394423),(43,9731907719),(44,7969925795479465107591),(45,10268778631),(46,125908377215129),(47,13490004103),(48,1253462),(49,9731907717),(50,38551993385853120788729408145759281216),(51,10268778629),(52,38387453493340096380002329),(53,13490004101),(54,10268844169),(55,9335137974920974434463),(56,13490069641),(57,13490135177),(58,10603405335),(59,11611185204),(60,1085491220154228896),(61,17181712585),(62,1908937),(63,16175079637),(64,12617809972),(66,11007066164),(68,15100084248),(70,38387195193896964582727705),(71,11074052148),(72,240188175866946180767973294100),(73,16979255381),(76,117110606078004),(77,16175079577),(78,1974505),(79,106115557187636),(80,1080985420899664029),(81,3210026233041367851037),(83,72845344589573134576918664),(84,8191345248066774179987),(85,1044961021926613044),(86,15089945617330784911409),(87,3590343064965224055401564355346457),(88,123709353599129),(89,127554490237064),(91,28412966746631784332730387),(92,2150175606465101724096830399414301),(93,12953460911),(96,8322211925),(97,127555161325704),(98,1008889889078911009),(99,1445725305683058743),(100,172884047721946165269810483385545120776214),(101,4685981958111746572358),(102,76472417272881743771172928),(103,711654509541597217),(105,84122639949876),(107,1908965),(108,232759024105024512002772639764),(109,117107988783156),(110,707149264204210309),(111,1008892088639037473),(113,17181614281),(115,117108257234996),(116,139102449238040),(117,12986944728737325260817),(118,16175005889),(119,117107988668468),(120,7564070381167729320071),(121,17181745368),(122,103365100077108),(124,11437260579666835742739),(126,38386973688841894594027540),(128,14647012062339038109700),(129,1135037413527888044),(131,139103321989175),(133,132506520920280),(135,87421443301508),(136,26296534901074885502820381),(138,16913277052),(139,1008922875031978036),(140,16980517080),(144,4058747622509366665289),(145,34155954825245759585263624),(146,869298643609600052),(147,96718751551107552250159121),(152,125908310097972),(153,594257162724064806676216750104),(154,16175145189),(155,1139527259796201503),(156,626464157218677831915835392145),(157,1135012671898640540),(158,1013430326977044532),(159,34155733495837676966182929),(160,19647332212729982784610326),(161,12953460909),(162,1044931881714614408),(163,96717644530288698296041501),(164,127558450086081),(165,1135023664799686749),(166,2576128490155799620174094440783916),(168,68461732384272830628379679893424906262),(169,102266259734690),(170,103916399468596),(171,138546787024920),(172,19647332235249631732432918),(173,15369281588),(174,255041944922841808748360679444),(175,139102449172496),(177,1085495065156288648),(178,16913170556),(179,141574580417182622171313540291119479521305),(180,139100906020916),(181,7121168344774290382871),(182,12953460881),(183,139103321686044),(185,711652309847171095),(187,16174817457),(188,4685864846376472862751),(189,15638241481),(190,959350843269693468),(191,38387564200849228427763744),(192,1080973871396167761),(193,16174686353),(195,9335137974920974434356),(196,16174686383),(199,11879702673),(201,11745419399),(202,96768164659336),(207,127555161342116),(210,9798992004),(219,80273342496821),(223,7084238830028674629696),(224,574473094822459301056023167108),(225,139103523577956),(226,6845628440),(227,9445602263833278390417),(229,12987016787982039588881),(230,1139543212245614780),(232,8892303535410215698585),(233,17181638857),(234,633901773527633392103809712329),(235,623994323798590216689606213684),(236,3568273057008844520987282489614879135558271005),(237,97019507009774634582351879),(238,1008916277962211415),(239,127554490007601),(240,125908376821812),(241,9482711948955623915656),(242,1026915284114505781),(243,9298240004618565910720),(244,103914923008052),(246,127554355789958),(249,990910679572750388),(250,67128589932964404224782481017440477216),(253,139101174472756),(262,9298118361792853803060),(263,314470925933311831188131192863),(278,38387453493357689371549721),(280,38387195238940657437827097),(281,869299742987010207),(285,105556941905945),(286,38386973855493774786355225),(290,70126147123832480853164084),(291,116558433804312),(294,131955623436400),(295,106115556941876),(296,117108525670452),(298,16912449632),(299,15100198965),(303,16980279422),(305,139103255036000),(308,2576138394884560044429112944885777),(310,990910679572701236),(311,16980279398),(316,851275997957562420),(318,959362389014454324),(323,38387453493360439626801177),(329,1153060607929000124),(334,11611045940),(336,1139514621251829812),(340,131948912115776),(342,1022571721747150195295640870967),(343,8412706206641256824964),(346,16926990787603447708549128),(347,9445872508401712857140),(348,15237582624166085664855),(357,77379554359453235674554420),(358,38386604753960420403027993),(363,125358553669732),(372,12987079838376621506589),(373,139101174267956),(374,1139542110049198132),(377,9445602249538486280244),(379,77379665039916024704958480),(381,16912220213),(382,869298643609600157),(385,7969898751338826735668),(392,14905541226988472623148),(398,29319919527919614054105110),(399,66498890031621679220834417),(402,9445602257235269116061),(403,15200626076827186176032),(406,279796514173050885457527865361),(407,1139529467276009625),(408,1139529467276009619),(417,53332690001974),(422,28412966809700322802835487),(428,574473094970082798192624205956),(429,12987070831176427577376),(431,11363937476332707291156),(436,68916741616781353293086772),(441,1080981019094589574),(448,633901471333126026384050061423),(451,16980279350),(452,117108995465268),(453,71939277558301698305409158),(454,13826056326),(456,712789),(459,1153054011328667813),(460,1153060607123234868),(464,574473094970082794889727213639),(466,16913170517),(467,38387453493361538668937248),(469,139098758258740),(470,1139543209761308724),(474,15053020595190753755202),(478,4685968447312595968073),(480,139102449270812),(483,9482765992151152566436),(487,4685981958110806876191),(494,120960574890180),(497,633901773527669425848832401568),(498,972894630990553221),(501,139102986444852),(505,17281728712931895807741588297992052744),(509,139102516682909),(511,1135030266232430748),(517,38385793119740274898313238),(523,9445705860370213838900),(526,1085473623941308573),(528,77380587593332631518183569),(530,139102516387892),(533,12987079838375883300889),(551,4685909894469454659606),(554,8412674674293616967732),(566,1135039063399170237),(569,65289853261284844677865524),(572,15302557821),(575,117110606028852),(577,1967626488462807551761082495434769),(590,959377234769395765),(591,11437553318590484504598),(596,1153060608197370013),(597,125908377215124),(608,990910679572783156),(613,117108995416116),(615,4685981958111276752969),(618,1139534415614607388),(622,12987449133546267705376),(633,96718751551107551914565649),(644,16980386005),(645,1540284404982276118),(653,2150098845719558013830939430526982),(654,1860056471602651158),(657,77379554476576516424859807),(659,623994323909329221329681359012),(660,15301853237),(680,84628017399257081986621460),(681,279803768539683864220835176479),(683,103367843486942513972305945),(688,7969898751339229552775),(691,2576145825245948874594892160344089),(692,15237582615368918556697),(698,1031448024424554697),(699,1153060607123529885),(700,12617678900),(706,232759024105024499357919133716),(720,314470926228504788307146055712),(730,9445746396616225054880),(746,9335052420825128099997),(759,65803925514002631188525785215066701853),(760,1265581320789680160),(761,1787965337157812228),(762,139102449565760),(763,1961826287425753689298559800113078265787056847611368775702),(764,1823994134176776196),(767,188574767759422),(768,12618144956902162227225),(769,11843318661460032880688),(771,314470925933374897526504087590),(772,125359359688800),(778,3449113),(780,3514649),(781,3547417),(784,77380587521269540660175005),(786,38386863053418398359158816),(787,3547423),(790,1783483730447679532),(791,12987016787982040014877),(793,1842030525603495980),(797,141295700901952),(800,3547445),(802,3137847),(805,3547447),(808,1540278906014588953),(814,3547457),(817,141295700803637),(821,3579078225696647258134),(823,8356583033199127512619436105474070),(829,131955623329893),(830,77380587588825184338616521),(832,28412966809694825110355993),(840,3514721),(845,3449191),(846,3481959),(853,131951194325124),(854,38386973832963681350451225),(859,64077754349465416191369241),(861,1139543212245655765),(875,119311306506312),(883,12987070831177568067609),(889,4685909891719199383574),(904,65803925514002631188444720421774032925),(909,138553028739144),(922,84627500890423567606530065),(939,84628017354219986402648089),(947,18740379584583234373206036),(954,4685909891719199383577),(955,109958679560256),(962,118761551700173),(964,139104396026076),(969,13208440776058035019846),(979,86867257270295),(1008,16912138293),(1042,106389641527147772022104089),(1044,1265559328744988697),(1045,72846340893926240267346056),(1060,633901471333153050184327233708),(1089,139103322153148),(1090,9445602263832338882705),(1095,77379554359460933129224351),(1100,1139516821281816738),(1109,123709353918621),(1111,125359358738485),(1114,232759024105024499357919133704),(1118,3383639),(1120,3383607),(1124,1720444883153903647),(1125,693275741660924309344107044884),(1126,1720444884228038718),(1129,1139543212245549256),(1130,28412966746631784064270356),(1134,3383679),(1137,1139531116745236676),(1138,69824827285535),(1140,29319919505384022590332953),(1141,141304223498304),(1142,141295566454848),(1147,119307279958088),(1148,119302649348120),(1149,15301845046),(1154,1153060609002873052),(1156,29319919505397767626555414),(1157,4685968444013859799072),(1158,38387564200849228897583136),(1159,31133418946813199999639584),(1160,1445708813008764960),(1161,76169705905376451808206935),(1165,16980385894),(1166,3579091739247999762464),(1169,138553766936629),(1170,215421214167891416914290016281),(1171,1720444882952658999),(1175,15237402452140289875993),(1191,8855126288044705611828),(1201,8560262140434176327816),(1207,83571339894837),(1212,725163654659670032),(1216,9335137996365947936981),(1218,194070111248406),(1227,11437553318590484504614),(1229,138548666081304),(1232,1044961021927170212),(1233,125354526547992),(1236,2109568691251538389290972765929480),(1238,3449161),(1240,257520848090832965900962103304),(1244,125354527137816),(1246,131956697071701),(1248,4685981958111478079561),(1251,129757943210053),(1252,3514711),(1259,13023694084103609974816),(1267,84627500849876327553220625),(1271,9445818460804647608401),(1276,648587622084124745),(1279,141295700902000),(1280,15301853269),(1282,140753059356825),(1296,864776896871931929),(1301,702645111599407137),(1303,139103322153108),(1304,160950945671164970507236966408),(1305,160950341060645181805954252820),(1306,160950945523554989120541605908),(1307,4685909879623765975069),(1309,12986944719391476154397),(1312,15301263413),(1313,125357210992693),(1315,15200680120022714261529),(1318,67297846524725400636117739498574512134),(1325,11437553330685716389913),(1327,9335137999664684073136),(1329,140753059258521),(1330,168797668150216573936684183444274720972806),(1331,7969714099905478246416),(1332,14228103222),(1337,123159530176565),(1339,16912465973),(1342,123159530414176),(1343,900767759061950487),(1346,103367843513964111937658905),(1347,9445872497402972487837),(1355,1265568126448885833),(1360,140753059455189),(1362,12987016787980898795549),(1378,4686035998006323879967),(1380,1080980467325198420),(1381,1080973869248733255),(1385,8276094662233603991441753449431069),(1387,93696436884977388666396697),(1388,1445725306757038142),(1393,38386604799000266108305439),(1398,15089733919008555704326),(1400,62569327548896197049720968),(1405,16175079625),(1408,1589827299619561545),(1413,9445872500151751557277),(1420,1139529467276402889),(1422,13208364209366677250121),(1423,13826056343),(1425,3763572688033721802774),(1431,8560262142083443753095),(1441,8560262138234951237713),(1444,1860020734723022870),(1446,210022760964190),(1448,8412688192242478907524),(1451,119688342092277903713206338),(1459,138553498312800),(1461,9298059812248247607377),(1462,15301845094),(1463,574473094970082794893887996036),(1464,15237582597774652137494),(1466,72542928739268188256788544),(1470,53198639737299335484866695),(1472,1157541660789178452),(1473,1080983215097413656),(1475,31435871731111196889497625),(1478,140753663336649),(1479,12986944728737324965905),(1487,4772513297729498170630211276337890656881213469),(1491,10603995231),(1492,38387564200851427920691238),(1496,1860043277261791305),(1501,279805582297411222430007156758),(1503,972864940955279495),(1504,14093884491596093440062),(1506,139102516387993),(1508,38387195238943407693439008),(1510,33249297426092078395867158),(1514,255041944922882352690147565590),(1516,8276094660117651752209828521984032),(1519,31133566520765789206003734),(1530,14093884489946423287870),(1532,1445712111543705673),(1537,1153060608667295957),(1542,954848886466486293),(1554,3837386685925652897799),(1559,38385793119740826197688342),(1562,34156213156237184156049425),(1571,4685968447862754230310),(1587,125357211492416),(1591,96718234970215894479208465),(1612,140752857931929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721193 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc0e085ad0711 0x17b2013c07d00e6 0x1664013836b04c6 0x7b402183b1075e) (w 0x1cc01880b30186 0x9e233807d0b72 0x9c0ad805d14e5 0x45a0e0c1dd0006)) (q (w 0x10c000823903ca 0x1cc5b78359071a 0x9e013846700fa 0x2640f985c116cd) (w 0x70443980270b5a 0xc233807d0b72 0xafc3f4400383ba 0x2df2013c0030e12))) (q (q (w 0x1dc061404380ae 0x2660c9803902a6 0x45e05f85770e79 0x2400780130349) (w 0x1ffc08387e48013 0x4e04c819e801f 0x26629184cd0011 0x16e02d8067036d)) (q (w 0xed2083c00310c5 0x6cc36540ad815a 0x25c00441538392 0x1c00681a4812f) (w 0x1dc0b140078022 0x1d6c0c88714801b 0x5b403880c28023 0x646083870882c7)))) (q (q (q (w 0x436097810d00b5 0x1bea0d9c15b0049 0x1c2a0dbc7dd002e 0x1aaa00bc805002e) (w 0x512031c05700c6 0x520e0c15b026a 0x1cc415401581ca 0x6343a340e58066)) (q (w 0x2920c6c0cf0e46 0x25e0d780a7012e 0x29c04b84150011 0x1c03740978306) (w 0x25e0d7809680df 0xb7415d80c70041 0x1ccc070870c814f 0x5f60be8716818f))) (q (q (w 0x220d7c91b10e9 0x120a0e4c413083e 0x4720eec405034e 0x22080c04b0202) (w 0x8ca0f5c4a50926 0x1c19241ef800e 0x7de003827883e3 0xbf2092c0070249)) (q (w 0x1c44241ff800e 0x80e003888e8403 0xa82102c0071131 0x1c13e4207800e) (w 0x82e0038b0a8413 0x4e2108c007150d 0x1c1654139800e 0x61e00381868427))))) (q (q (q (q (w 0xbca10ac0070839 0x1c01d4217800e 0x75e00381d68077 0xd1a003c0070025) (w 0x34402d401383de 0x4a068c12d0252 0x4e0f881b10286 0x820a1c5ad1101)) (q (w 0xb4061402185ba 0x2b143fa402d833e 0x131406542198e8a 0x180c19c421b8706) (w 0x12c58085ee843b 0xb0425c8a97023e 0x2f5407d80bf0352 0xc442bd8268823f))) (q (q (w 0x1342f985f90c5a 0x2bb42858bd8809b 0x17c41c288bd0d2a 0x47445a86110c36) (w 0x126024804c823b 0x7fa026c39703c9 0x4e0f880130176 0xd1c1a480bb0409)) (q (w 0x68c488802083e3 0x12e405341ff8576 0x6ac4eb80ea840b 0xc5c15d8624843f) (w 0x12e45fc81468447 0x5606a8014828f 0x2472112c4a70271 0x4ba113c1a3090e)))) (q (q (q (w 0x652114cbbf002a 0x35400a805b007e 0xfe4e088a6802b 0x21bc451871b1126) (w 0x5ac028812281ab 0x71408287ec8247 0x8ae3ab87ec82d7 0x2704394422f838a)) (q (w 0x8ce39c87330e7a 0x21ec420812310e9 0x1d5c3f941238322 0x29fc38142358e26) (w 0x8d411bc9c10a3a 0x1a54344861b045e 0x1b6a117c4b909c6 0x1b9437686e11382))) (q (q (w 0x3f211ac6df0dd2 0x7143f68755017e 0x1fcc166875881fb 0x1f8c034874a8473) (w 0x8e611c89c10ae6 0x8e438989c10e05 0x1e9c5dd40fd81fa 0x2254452884f0eba)) (q (w 0x3f611980fd0e2e 0x1cbc3f482cd0ea1 0xbc07e819110fe 0x1f8c08f87ec81fb) (w 0x12e400280a70fde 0x29c10286fa814f 0x4145ea40a796ea 0x213c40887f70473)))))) (q (q (q (q (q (w 0x8cc0538717112a 0x8fe04687e8814f 0x210443f880310ea 0x29e01780a70322) (w 0x3fe07f89850855 0x3f411781bb0301 0xcac0178233030a 0xdfc29983f2845f)) (q (w 0x1bb43fb818100a2 0x2254452884f12de 0x3f411781bb0e2e 0x29c01781850656) (w 0x6ec091823481fb 0x21ec26784c90ea2 0xbc43a884110fe 0x228a07ec0fd014e))) (q (q (w 0x29dc3f085a91226 0x3f607e82fb0247 0x23dc5c189c110ad 0x1fb2117c11308be) (w 0x12e44e0840303fe 0x8cc0188b750483 0x90e07e80610006 0x6d411a8b0101d5)) (q (w 0x12e412188910eb2 0x8cc0188b75146e 0x90e07e80610006 0x6d40c081ff0fc5) (w 0x2dd451b82430e96 0xc11980310972 0x144a0c0c0fd00c2 0x16b42aa888b01ae)))) (q (q (q (w 0x8d413881ff843a 0x44415d875d036a 0x1840018403030a 0x225442788a50a66) (w 0x1fdc018881105ba 0xc1198093003a 0x48c07e818100c2 0x3f607e80610006)) (q (w 0x138c34a861b0455 0x12e44e084030e1a 0xaf406c4111805e 0x2b2c05f87f301b3) (w 0x12e408888910e26 0x4cc5154111805e 0xbc1198111033a 0x1f8c30887568223))) (q (q (w 0x212c381819d046e 0xbc1198111108a 0x1d9c18681f08223 0x29c3fb85dd020a) (w 0x1c5c0ce80bf01fa 0x29e01781110466 0xdfc3f488290ead 0xbc43a88410322)) (q (w 0x80417f81ee8223 0x23ac370813383e2 0x4440cd81991006 0x1cbc26784c90ea2) (w 0x21ec420887f10ea 0x3f401780a70322 0x29c17d8123014f 0x4461208060814f))))) (q (q (q (q (w 0x2dd408882050fe5 0x7fa088c0610062 0x299a0c0c2bb05ba 0x6041338271002a) (w 0x14cc20180311022 0x743fb845f112a 0x8cc08888a504be 0x204200ac0610126)) (q (w 0x814030411196ea 0x68c00a884f0fc6 0x18411980310222 0x29c03080030246) (w 0x117c114401581fa 0x25e409640a780da 0x48e2d4873a81fb 0x1f82096c1b5014d))) (q (q (w 0x18ec2dc4181805e 0x1a54552807d03b2 0x1d5c30c861b0cb6 0x1fdc44f8005057a) (w 0x666060886108b6 0x66438b805d0a51 0x12dc25c88a510c2 0x7520ccc0c10966)) (q (w 0xdac1ee41d59632 0x1f942d687eb03e3 0x15cc48584750182 0x7fe47487f70fda) (w 0x9bc386805d0285 0x1bf42d681be8287 0xe3c47c85b90bba 0x1bb2100c07d0182)))) (q (q (q (w 0x218438b875d025a 0xc5c56c8020843b 0xaec09f821d0ae6 0x50c06082010146) (w 0x1c3c01888088043 0x204401887168147 0x5340fe8ba88403 0x18bc26f82e90172)) (q (w 0x6fc10d82b90d12 0x8042dc85dd0dfa 0xb7416c82e70146 0x140a1807d0042) (w 0x86060838f11f2 0x1c54018807d03cd 0xe3c47c81990042 0x4b436940218182))) (q (q (w 0x14bc51b8c350e8a 0x15cc01880370fba 0x1fdc3f687e50df6 0x664060838f0042) (w 0x540c0819903fe 0x1fcc16e82228043 0x66401082a9114a 0x860c08015071e)) (q (w 0x17d40c680a70da9 0xde0c285dd0dfa 0x28e38a8031101d 0x28c03e80370b71) (w 0x6740d181a111f2 0x30400a838f0042 0x17444440218302 0xc43ff40378e2a))))))) (q (q (q (q (q (q (w 0x119c0e940a78e0a 0x862d480208173 0x116c0e985dd0245 0x48e39185af0e56) (w 0x1ccc39082310e79 0x3dc07e41238246 0x83c2b986f3186a 0x119c039873d0972)) (q (w 0x1cc429780310e46 0x1cb4060872b00ba 0x1c842d487330dde 0x1ce439680150246) (w 0x38c42940218042 0x1762d4839111da 0x4143b3831710fd 0x218c05f805d0fd2))) (q (q (w 0x1cbc02e80df0322 0x54010810710c6 0x86284800e802b 0x135c12a81810182) (w 0x35c47d405d802a 0x3f62f484570b72 0x1c1a02ec5a900b9 0xab4466406180c2)) (q (w 0x1c4a083c57311ba 0x2252091c80d0062 0x1fb40828141062e 0x1e1404c412d8336) (w 0x115c24c84ff0a0a 0x1d43698387037a 0xb745ea832d020a 0x2662ed82c1017e)))) (q (q (q (w 0x4140a08317109d 0x95409680990fc6 0x17412b819b09ae 0x1fca04cc5a9002a) (w 0x2244436884b0472 0x3ca02ec05d0132 0xe1c074805508ca 0x135c12a85db0a12)) (q (w 0x22402e80150b52 0x3a02ec05d002a 0xbc04984610cfa 0x5426b82550bb6) (w 0x66c18b89248113 0x19f41c380e904be 0x176c01784610172 0x5426b825505ba))) (q (q (w 0x1762d4805d0112 0x5426b816f04a9 0x21ba00ac5a900ba 0x3fc3aa402f805e) (w 0x177444a80130972 0x224c0e288070806 0x1760178875108a 0x270412a88ed0aed)) (q (w 0xfec4264089805e 0x33445340898112 0x200a02ec05d0112 0x54017805d0222) (w 0x129c2ee81d480bb 0x22622d8893100e 0x10c1b5808303c9 0x2bc4050831f07ba))))) (q (q (q (q (w 0x1bac038816302da 0x1d6c34481b10396 0xf9408280690a3a 0x28c3fa85730972) (w 0x74c47685dd0c76 0x10e03e808908b6 0x16647180590011 0x19402c836b1485)) (q (w 0x1d1c34481cb0daa 0xcc408280690a3a 0x19625c8573101e 0x2044032832f0df9) (w 0x203c3ee84a7063e 0x116c04480431006 0xbc00a805d00fa 0x1d3409b87e48087))) (q (q (w 0x217c3ff85dd0026 0xbc06080150086 0x228c1fd885c8027 0x30400a8013101a) (w 0x4145914013805e 0x2f1438640438fda 0x10e43a88930086 0x17611889c10fc5)) (q (w 0x10c02e823f1081 0x8440c7814480bb 0x2d40ae406581ae 0x129c160818f0272) (w 0x8d40ca81050352 0x7e400e804700a2 0x154c5c389a90eba 0x17416080c1020a)))) (q (q (q (w 0x10c299837f0352 0x100c00a802f0026 0xbc00a805d0fee 0x5402e884f0026) (w 0x17443f8013005e 0x17601780150026 0x10c01fc03f1099 0x95400a802f0026)) (q (w 0x53c064405d80ba 0x186c0248a4c80d3 0x1a5416d82d303ea 0x6a416081cb027e) (w 0x3c424e80588093 0x1a407d80490da6 0x1411884b90fde 0x14a2015c1a90056))) (q (q (w 0x1f4060801d1342 0x1fbc3d380688093 0x6a402482310056 0x116c253831f000a) (w 0x258c20780088057 0x13cc1be86e10762 0x17544e486530ca2 0x1d4425886491182)) (q (w 0x1fa4107856715ae 0xc7c02f802b10fe 0x116c03e802f094e 0x1260f889228057) (w 0xdcc04883f5165d 0x116c1b584ab016a 0x41402484751246 0xac12a87f50352)))))) (q (q (q (q (q (w 0x10c160805d00fa 0xae00a802f0026 0x2a40d6805b025d 0x1c5c0be875d08be) (w 0x872024c4a7029e 0x1c0a02dc1970356 0xbc06088f9065e 0x12202ec02b002a)) (q (w 0x243a024c4b10976 0x12402d80698806 0x19145fa40499382 0x16e15d8317093e) (w 0x16a041c32f0df5 0x1e4c385405b8ae6 0x164022836b06fa 0x265c36381f901e2))) (q (q (w 0x1974325869b18de 0x2fd407b86c50d7e 0x83c18b805b0de2 0xaec19787170ae6) (w 0x17418f805f0106 0x304253804911f2 0x64400a802f0086 0x342022c0130056)) (q (w 0x2e2024c1ad021a 0x17638a80598bda 0x12ec02e80691099 0x117c024875b032e) (w 0x644022871501c2 0xbc00a80430056 0x97a015c0130656 0x216400a814f0192)))) (q (q (q (w 0x30442f826f102e 0xe1a021c1a9005e 0x217c0098043020a 0xbc060802b10a6) (w 0x9bc02d825e8087 0xbc06087e510be 0x344117825e808b 0x3dc084874d035a)) (q (w 0x3a43f28015008a 0x10c01780c110be 0xbc060802b10a6 0x8c4452402b8026) (w 0x4c43d87f31122 0xcba009c02b005e 0x217400987131706 0x30400a802b1146))) (q (q (w 0x13cc0a94013805e 0x2304258865309fe 0xae56b8567041e 0x10e149816107c5) (w 0x10bc287806300c9 0x16d428284a91156 0x82c0b081930b8a 0x12840ea80431106)) (q (w 0xdcc22b83310bb6 0x45400a8043945e 0x23412f40458026 0x16e007883d0fca) (w 0x118412f802b0fc9 0x135c0d784a100b6 0x45400785db002a 0x304022885d0026))))) (q (q (q (q (w 0x10c08a402b805e 0x35c02a883c8087 0x11942ed85b90172 0xac02180e90fca) (w 0xbc0608013022a 0x17c0d24013802a 0x117c024401580d6 0x53c38680c70eaa)) (q (w 0x1d1c01886f08057 0x4e2d480128087 0x23a4022c5770e65 0x201c3f684b90bb2) (w 0x4c43a889304de 0x20a408d405b8302 0x36202ec10506fe 0x1b2c25c806f030a))) (q (q (w 0x4c37086eb0daa 0xd7c0a2405f8302 0x1a0434181f90c82 0x4ca031c4b90aae) (w 0x200c3a880658376 0x17c0c1806304aa 0x5e402e804700a2 0x16c1bf8013013a)) (q (w 0x774369405d8302 0x67446a807500ca 0x1f7425c85770e42 0x1740c087f50fd2) (w 0x69c25c88b480bb 0x17e364872f00a2 0x12e402881a70239 0x60440188090daa)))) (q (q (q (w 0x8542bb875a80c7 0x4c002805f00c6 0xdfc0bc8105017e 0x19439d405f8302) (w 0x2d341324063842a 0x2540fc86c3061a 0x89434089c90bfe 0x203c39184b90aae)) (q (w 0x6041bf80631006 0x71a031c0130306 0x1d6c38c87470602 0x5e402f818300c6) (w 0x2d40c0837f0026 0x15dc390405f817e 0x17c3fa87dd00c7 0x16e02d805d017e))) (q (q (w 0x1762ec85e7101d 0x1a63ff846901d9 0x1ae3f6816b0ecd 0x1d2037c1050ecd) (w 0x171c2c2856503de 0x1bc3fa87e90686 0x4c02e806b06fe 0x224a035c30d0302)) (q (w 0x18c3fa4045808a 0x1ac05f804500be 0x5dc1a58345030a 0x4c02e805b05a2) (w 0x16b40e68804808b 0x17c06c8a21094e 0x201c3ee84b906fe 0xb440228803101e)))))))) (q (q (q (q (q (q (q (w 0x4c02e818100b6 0xe4c2af89c6808b 0x1a3429889ad0fd6 0x1442028b8f1362) (w 0x2c743f54051833a 0x1a7452f87890ae2 0xc7433f83f508ea 0x1d143d38a851212)) (q (w 0x67402886d300ca 0x12e41bf85770e42 0x5dc3fa87e90fda 0x604022823b057a) (w 0x116009809d00ba 0x41402381f90569 0x1fdc08b80c3033e 0x2740bb88a7003a))) (q (q (w 0x17440881810026 0x44c1c78069008a 0x1a4022896f0026 0x1160098113071e) (w 0x1ff43ff801b1485 0x4c2c18045007a 0x1140108114808b 0xe2a010c5af0b52)) (q (w 0x25402b857f082a 0x175410880970012 0x95425381830842 0x1cbc3a886e10962) (w 0x2a1439a84510b52 0x2741c7837f17aa 0x186408282c10026 0x19244e4860110ea)))) (q (q (q (w 0x26010818115ae 0x24420801b115d 0x19244e4860110a6 0x604010801315ae) (w 0x129c48285288013 0x2f5400988a70e7a 0x21840108181020a 0x14a2022c009112a)) (q (w 0x2184009884f0036 0x262d48009008a 0x129c2d689050fd5 0x14009811f0e42) (w 0x1fa401087ef0fda 0x6c52040458302 0x1fdc00980450fc6 0x16a400487e50fea))) (q (q (w 0x24145ea84d48013 0x1542af8c0304de 0x60408280210026 0x11600484d705f6) (w 0x16e009809d1541 0x18840c28c0d00dd 0x272422684b100f2 0xc5c47286490e9a)) (q (w 0x20f4230886115ae 0x84009811500b6 0x1140c081050012 0x16c3f240458b52) (w 0x602004c009008a 0x2600480458722 0x16a43fa877504a9 0x8400980090bb2))))) (q (q (q (q (w 0x242c186630302 0x14243f240098026 0x863f480c104aa 0x17642848b8d1081) (w 0x98c57d883c80b7 0x16e060825500b6 0x17e427801b1115 0xac3f682050e65)) (q (w 0x1840e2889510ae 0x26042dc402b8012 0x126070804880c7 0x17600985a900b9) (w 0x1943638b01171d 0x28c10a86ef0972 0x16e422f86fd0b52 0x274053820100ba))) (q (q (w 0x1840b8802b0026 0x24144d1405d8012 0x27450286ef094e 0x8144cd80090026) (w 0x27450287170df6 0x24030805d0026 0x124102873a80cb 0x27fc38a845f0fea)) (q (w 0x176400480610b06 0x17403285a90026 0x60c02680c28093 0x3ac36e806d01ba) (w 0x2e0442f868911a6 0x16a45d880f70e56 0x1f9425c86f3040a 0x17402488610e0a)))) (q (q (q (w 0x1842c181710056 0x4c04e838f0012 0x12650286fa8057 0x5e402485e70fb9) (w 0x714100804306fe 0x2740048061014e 0x23943f6404d8026 0x1bca032c8950eaa)) (q (w 0x184502804902e6 0x1a6009809d0012 0x16a43ad88e50fe9 0x2403080690bb2) (w 0xd343fb40698026 0x1941bf80690eba 0x184015804d174e 0x23943f2404d8012))) (q (q (w 0xac02688610e9a 0x2322026c00900c2 0x5cc22889c90d86 0x27437e85e70092) (w 0x80425c80430026 0x1f72032c00900c2 0x12e40328031006a 0x80402e804306fe)) (q (w 0x2403080a7038a 0x1fdc0158218806b 0xaec3f280490bb2 0x4c04e804d006a) (w 0x6c385402b8012 0xdc426401b8e06 0x4c00485ad0232 0x2401588f90b52)))))) (q (q (q (q (q (w 0x2e42d48b80806b 0x160c01a883d0e0a 0xae004802b0026 0x16a412a86bb00a9) (w 0x644009809b0df6 0x6a01ac02b0012 0x240c8809b0b5a 0x6e01a802b0026)) (q (w 0x64400d809b0e09 0x2600480130056 0x22009c39100c1 0x6740274009808a) (w 0x3c42f401b800a 0xae02585ee801f 0x20f2007c00f10a5 0x78201ac83f0182))) (q (q (w 0x83404240378012 0x5dc0cf80c30072 0x10e004815b026a 0x6240c980570381) (w 0x2417540458012 0x13e2b48326809b 0x24430c8485173d 0x15e0d481051196)) (q (w 0x26a40fc80470165 0x8c44534047970e 0xfa02ec2551126 0x10c45180d503ae) (w 0xbc3fa805d101e 0x224c12a80370e2a 0x1764031403f8012 0x2684381404381ae)))) (q (q (q (w 0x1c5c02187131382 0x56c06b85090322 0xbc01b80090e1a 0x56c4d0405d807e) (w 0xfaa031c00901ae 0x8c414387fd08ea 0x210439485730fc6 0x196004884b108a)) (q (w 0x22f445a86890055 0x225c3f98557020a 0x2dc00284cf06fe 0x2242015c4b9033a) (w 0x67401587ed009e 0x16e2015c4b90466 0x200c47681fb048a 0xac43a87e9011a))) (q (q (w 0x10c212806300ca 0xbc02e815b01ae 0x13e004803f0a12 0x211442082310fc5) (w 0x1ae031884e80d3 0x6742998403008d 0x35c212873d114a 0xdfc021810502b6)) (q (w 0x13c03587f70012 0x21fc017803f00ba 0x225401f804f0a12 0x2dd44014047809e) (w 0x1fb40bf87f2809f 0x13c15f802701be 0xafc3fb406580ca 0xbc02680651022))))) (q (q (q (q (w 0xdc0ad804300c6 0xfc2848047084a 0x132a01fc00900ba 0xe40d240438012) (w 0x5dc061819f0156 0x240ad8043026a 0x121c0ce8bc88073 0x11b42cb802c808f)) (q (w 0x144c12883710276 0x2042dc80850a2a 0xfc2dd815b01ae 0x196195805d8012) (w 0x12c51880b50109 0x1a4407c835b16ae 0xccc329865b1182 0x21a443883170c4a))) (q (q (w 0x240ad81a9007e 0xdc423685128097 0x1ae01f85bb0a2a 0x35c12282d10095) (w 0x1b5c3f3800502b6 0x184032845710c6 0x27c003404b8012 0x242dc8081067e)) (q (w 0x49405d800680cb 0x194122806f813e 0x10c40080ab034a 0x1d6004815b01ae) (w 0x1140fb404b8096 0x87c5c186ef0d8e 0xc5c4e084b9028e 0x2ac02181a50866)))) (q (q (q (w 0x35c0ad824505a2 0xdc03187030e1a 0x1c5c00484570322 0x17401b804b0df6) (w 0x11403540798656 0xdc06f80c503ee 0x2ac0ad8043034a 0x30ba022c00901ae)) (q (w 0x6240034083820a 0x22600481f702aa 0x99c0c189f900a5 0x22439e813b005a) (w 0x16ec283805f10fe 0x17422b8245007e 0x56c02181a50656 0x1ac00480d70156))) (q (q (w 0xb44025808300a7 0x91422b804500f2 0x35c195805d02b6 0x22439040458012) (w 0x270425c87f3044e 0x1fa4029805f86fe 0x69402287ed0fc6 0x10c12280ab08ae)) (q (w 0x56c06b806300ba 0x24195804b007e 0xec2ba8040808b 0xee004836b0a7a) (w 0x10601b80390df9 0x27041004053808a 0x71401b80630e06 0x12c029812300f3))))))) (q (q (q (q (q (q (w 0x291c3914053808a 0x91425c80890a3a 0x2ac02e8811034a 0xfc0ad80390086) (w 0x12c0298105008a 0x172029c0090a6e 0x56c02181a500ca 0x17600480d70156)) (q (w 0x35c02e806b0489 0x14e004805302b6 0xfc2dd845b03ad 0x1bc40140658012) (w 0x9140558457034a 0x56c06b805d0086 0x114029806f8012 0x14c01c87dc80a7))) (q (q (w 0x27043fb4083808a 0x20c3f980650fc6 0x19602987ed0096 0x1d1410b80af0405) (w 0x1fdc26784c90032 0xec2f487f30fc6 0x1943f484570216 0x14c3f681b70fba)) (q (w 0x66004804b008a 0x6403082bf0fcd 0x89c04486ee8077 0xdfc4e084b90e26) (w 0xfc38687030e2e 0x69401b803b00c6 0x56c12280ab0086 0xde00480d700ba)))) (q (q (q (w 0x1fb43f1805f0fed 0x2ac0d28037057e 0x18c02e8043048a 0xfc00c815b01ae) (w 0x1d401bc0090076 0x17403c8b82808b 0x11401b84330082 0x12e243831c8083)) (q (w 0x1c8c1bf81050972 0x1f7440388111442 0x160c01c80890eee 0x1140208037007e) (w 0x69402e824500c6 0x35c055815b0086 0x67402540378012 0x91401b806a8073))) (q (q (w 0x240ad80d700ba 0xec22b8026806f 0x1bc01b801900ba 0x93c0404019806e) (w 0x78a01bc00902b6 0x298c004815b00e6 0x14f400c870510ba 0x2400c81310026)) (q (w 0xbc118825e8077 0x6442b87ff10be 0xba01fc38f007a 0xfe01f80418182) (w 0x6401f83870fe9 0x234c42f403f8076 0xfe01f80410032 0x1ffc00c86b710c1))))) (q (q (q (q (w 0xe3c01e85a70032 0x11400c8a68808b 0x6ca01dc03f0076 0xfe00480190a6e) (w 0x10442e403b8076 0x6412640458032 0xee01d8045808a 0x298c0ad83c70101)) (q (w 0x2142025c0090a7a 0x14e00c88571382 0x64025883d10c2 0x2400c870502ae) (w 0x17b464c883c8097 0x160c26b801900a6 0x1c1405388610656 0xec02585bb0032))) (q (q (w 0x8c443040138026 0x12e009801910a2 0x14e3ba85a7005d 0x14c00c825f0749) (w 0x219a025c0130096 0x6402588570722 0x14e2d380408097 0x12e00c804b0fca)) (q (w 0x2144395814b050d 0x2b240ad804d006e 0x242c1801910c2 0x12c02980190ffe) (w 0x202009c03b0026 0x2404240378012 0x12e00485788077 0x942026c00901e9)))) (q (q (q (w 0x24069405d8012 0x18600480da80bf 0x5a2031c00901dd 0x240f440658012) (w 0x1be00481fa80d7 0x253a03ac00903e5 0x2414e40798012 0x20e00482068103)) (q (w 0xbb2042c009056d 0x2410440898012 0x24e00482f6811b 0xda204ac0090605) (w 0x241c440978012 0x26e00483988133 0xeaa04fc0090759 0x241f540a18012))) (q (q (w 0x9600480248147 0x1092053c0090425 0x2422a40a98012 0x2be004826c8157) (w 0x11fa05bc00908e5 0x240ab40b98012 0x2fe00481868177 0x4f2061c0090981)) (q (w 0x2410b40c58012 0x32600480e6818f 0x56a066c009049d 0x2404740d18012) (w 0x1de0048076811f 0x32069c009082d 0x24003400d8012 0x260048016800f)))))) (q (q (q (q (q (w 0x43c0d2805f0251 0x29f200bc561012a 0x214c02080190026 0xfa009c0130032) (w 0xfe022801315f6 0x149a022c0cd0095 0x16e428a80370bb6 0x6441e817b08c2)) (q (w 0x160c009805301a2 0x35c0124013807e 0x4c1c7801901a2 0x23c1b680288027) (w 0x6b40da810f010e 0x39400b812b001a 0x32422e80730066 0x2f40808710801b))) (q (q (w 0x5e348801b1476 0x6603080630349 0x6e031808f0075 0x230430a80f9002d) (w 0x5e32986570cb6 0x112012c0770059 0x1694017402980ba 0x26e2017c01310ca)) (q (w 0x4c23c40338026 0x12c2e08074807f 0x67a022c07d14c6 0x297c157808900d6) (w 0x1b1c2e481830842 0x138c075847507ea 0x37c5d8868909be 0x281447c801b0e1a)))) (q (q (q (w 0x2742ec809f0232 0x4c054802f0972 0x4ac039884a80a7 0x113c34480f71762) (w 0x68c03a847509be 0x1c4c03c87391706 0x2a40298891101a 0xbc02084b90176)) (q (w 0x203c118889280a7 0x223400b815080bf 0xafc5b880690e66 0x2e34118823d062e) (w 0x41400285d9013e 0x5e0548a21005e 0x5c44882311019 0x5e017805300be))) (q (q (w 0x297c00080890b91 0x60c036847507ea 0x68c0af84df09c6 0x28434483c101d6) (w 0x27447c87051762 0x21745c081190462 0x5c0b288570ffe 0x601780410972)) (q (w 0x2ec04e85d90091 0x48200bc7e50fe6 0x1b4c0c18a5f0ae2 0xdfc0b3805107ea) (w 0x1fac39080690a62 0x28843f68b8d000a 0x1fd405485d9013e 0x4c01784b9013a))))) (q (q (q (q (w 0x10400080170fe6 0x602080010fca 0x7ac081840d0045 0x30c0408b510312) (w 0x4c00d805d011a 0x121c05b86ee802f 0x7441ff8b1e8047 0x4c0648075012e)) (q (w 0x12406784dc8093 0x1a4401980ab001a 0xbc25c89270d86 0x16ec00b80230036) (w 0x26e2006c013013a 0x319c009800d08be 0x17b4069400d8026 0x343898b8300b2))) (q (q (w 0x3621980010b76 0xbc006877518cd 0x401f80130002 0x26404780aa801b) (w 0x4c47d401b8026 0x6241c083bc8047 0x23404087e30b66 0x2742dd87ed002e)) (q (w 0x200bc01300ba 0x28a000c00d0046 0x2ec434484df08ea 0x71425c80bf030a) (w 0x884012400d8656 0x15c40bb809d1092 0xcac0e2800d077a 0xcac09180130bce)))) (q (q (q (w 0x10e4025400d807a 0x3b4012c06f0146 0x4c44388890067 0x24244f78bcc8093) (w 0x224c008837f0a62 0x31c5b589088023 0x1cec008837f033a 0x27401480251126)) (q (w 0xc42f380ed02ee 0xa9c2ff4011871e 0x22445658bdf0aae 0x4445180a90056) (w 0xf41c784b90092 0x592008c00d020a 0x44234885d0232 0xbc1c8838f0062))) (q (q (w 0xe2008c001007a 0x4c440873106fe 0xf425c80290b4a 0x2172015c00d020a) (w 0x44015846901da 0xf41c780310722 0x1fd2008c02f0002 0x1f943f980ed004a)) (q (w 0x9600880010082 0x1fb400b80470e41 0x3401e87f3071e 0x1f9407689bc801b) (w 0xf41c7803108d2 0x44012800d0026 0x8b2000c02f0002 0x12e40d486ad0b42))))))))) (q (q (q (q (q (q (w 0x3618b8001005e 0x210c008c0c90089 0x117c4e080130e16 0x5e009870b1102) (w 0x2d0a00dc0110035 0x1f41d3802580e2 0x6c38180df0d8e 0x1afc34d879306fa)) (q (w 0x15cc5e088f9186a 0xbc25c89c10a5e 0xc5c00080a90866 0x1c3422f801a8057) (w 0x117c008401b8056 0x5c00d86fd009e 0x42c1802f0176 0xfd400a83b0802f))) (q (q (w 0x11d41be84e3015e 0x1c8c1438bcd0d12 0x147422d807d1442 0x13c054852f0ae6) (w 0x3402f8805100e 0xbc25c8017020a 0x5e00980010b06 0x1f8a00dc0130fd5)) (q (w 0x10cc37d88f90022 0x444e087ec8023 0x9448640118176 0x30d43f1807d0da6) (w 0xdf42b9852f1382 0x6e25c801b0196 0x270400d845b0fc5 0x2a451087dd0fda)))) (q (q (q (w 0x400b80110fea 0x34c3814011805e 0x10cc47c85b900fa 0x1c3422f80d2802f) (w 0x6e00b838f1382 0x6c3ba80e3009d 0x442dd85ed005e 0x4401180010b06)) (q (w 0x23c1d087928023 0x7e435f80b30d36 0x181c5e088f900e6 0x12e418b800d048e) (w 0xd403e88550ffe 0x402088571382 0x1f940098011005e 0xfa006c0110082))) (q (q (w 0x5a006c00d0022 0x2ec0e285dd1382 0x67427140118656 0xec401483f50e76) (w 0x32c03e807106fa 0x222406a884d0dd6 0x440e589c10b06 0x21200bc0130972)) (q (w 0x5c00dc06f0bba 0x4142c1851d0d12 0x224a008c0130022 0x4c2c180110036) (w 0x4c00d87f48023 0x42c1802f0022 0x16940044011801a 0x1cc200bc0130013))))) (q (q (q (q (w 0x147434486e70052 0x4c19580170972 0xcac00b81050b4a 0x3401780110046) (w 0x160c00d81648023 0x4c008800d0002 0x6009801108f2 0x18440fe851b0aa1)) (q (w 0x2d245c38159184a 0x36082837f0a62 0x644439831700b6 0x1cbc43a8877103e) (w 0x26c00180df004e 0x443e802f0bb2 0x4600087e90026 0x21ec00880331005))) (q (q (w 0x77a008c00110fa 0x1f405c8a35002a 0x7e40fe82d10a36 0x311c612840b1082) (w 0x6440828317001a 0x14bc2b98877103e 0x9c397887510e6 0x44054800301be)) (q (w 0x4c000802f10fa 0x212001c0010fd2 0x200c476800d80de 0x21f400885830006) (w 0x21cc2d280130002 0x430480130002 0x70c44440018026 0x43a001c0130002)))) (q (q (q (w 0x46094812f00ce 0x221c16b807f0001 0x952001c0130006 0x2e00084d70016) (w 0x2c00bc5a50005 0x5c08a400b90da 0x11640648010802f 0x15402d40118372)) (q (w 0x4c26b8021022a 0x1541c3401b8b4a 0x8608a80350026 0x2c001801b0001) (w 0x6e28480008017 0x2c33d8001002e 0x1b405240038006 0x1b8c04581cf0392))) (q (q (w 0x2b8c093817504ce 0xb94264818b0212 0x31400887310ea6 0x189c32e802f0162) (w 0x142408a88cd0d8a 0xc18b88810002 0x296c385400b8026 0x2334362864b0016)) (q (w 0xc3f583171102 0x9542d28013005e 0x2e00084d70036 0x95401085db00f5) (w 0x2c01f800109ae 0x954284800e8017 0xbc00084d70182 0x260098009001f)))))) (q (q (q (q (w 0x4c0058c67001d 0x24c30889e68023 0xdfc3a98107014e 0x44218731079e) (w 0x4c01781050006 0xa40a4852d0b4a 0x3c008801f0bd2 0x2c004800108ae)) (q (w 0x4c005800f16da 0xc07e87dc8007 0x6005800f0002 0x2c000803f001d) (w 0x414497866e8003 0x192c30d85f68007 0x2608286950cba 0x28cc005c1db14c9))) (q (q (w 0x18cc05681d905c2 0x242718ad307f2 0x19ac0018313061e 0xe24281a9020a) (w 0x12dc0ec800b00ad 0x19ac242800309b2 0x262001c1a9020a 0x21840008433003a)) (q (w 0xbc1c880010e2e 0xdc0c980828017 0x1f400a81ed0166 0x624003400f8086) (w 0xdc00c808300ca 0x2092003c09d0076 0x21c412480030012 0xafc44f804d0106)))) (q (q (q (w 0x44c05480df0e7a 0x4453850910fe 0x41400180908013 0x2405a802f057e) (w 0x213c00388a50806 0x21fc39e80df001e 0x1445385090152 0x227c3fb800b0226)) (q (w 0x222c00e85a50002 0x2804009800110c2 0x2044001c0130002 0x64c00c40058002) (w 0x5dc01d802d033e 0x229a003c005013a 0x14001863b001a 0x1c2d280010026))) (w 0x4430801d1116 0x40098a010026 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h20 h44 h58 h64 h92 h123 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721193 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4069 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z957 u20 20),Z2026,Z3337⟩,⟨⟨Z284,(R Z4141 u115 115),Z284,Z284⟩,Z1220,Z2342,Z3722⟩,⟨Z520,Z1542,Z2485,Z3927⟩,⟨Z774,Z1774,(R (R Z2858 u115 115) u127 127),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4086,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),Z2053,Z3458⟩,⟨⟨Z401,(R Z4161 u127 127),Z401,Z401⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2371,Z3820⟩,⟨Z600,Z1572,Z2613,(R Z3945 u91 91)⟩,⟨Z792,Z1855,Z2910,(R (R Z4018 u20 20) u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4105,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),(R (R Z2166 u105 105) u122 122),Z3570⟩,⟨Z472,Z1406,Z2394,Z3884⟩,⟨Z656,Z1648,Z2689,(R Z3963 u20 20)⟩,⟨Z814,(R u101 Z1895 101),Z3200,Z4035⟩⟩,⟨⟨⟨Z178,(R Z4123 u127 127),Z178,Z178⟩,(R u85 Z1169 85),(R u124 Z2266 124),Z3632⟩,⟨Z498,Z1514,(R Z2459 u64 64),Z3909⟩,⟨Z709,Z1727,Z2792,(R Z3982 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1961 37),Z3305,(R Z4052 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4073,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,Z2031,Z3353⟩,⟨⟨(R Z298 u69 69),Z4146,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,Z2354,Z3758⟩,⟨Z531,Z1546,Z2579,Z3931⟩,⟨Z779,Z1798,(R Z2880 u64 64),(R Z4003 u115 115)⟩⟩,⟨⟨⟨Z87,(R Z4090 u115 115),Z87,Z87⟩,(R u85 Z1065 85),Z2057,Z3501⟩,⟨Z406,Z1347,Z2375,Z3829⟩,⟨(R Z614 u92 92),(R (R Z1605 u91 91) u127 127),(R Z2619 u59 59),Z3949⟩,⟨Z796,Z1865,(R u58 (R u57 Z2953 57) 58),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z146,Z4109,Z146,Z146⟩,Z1129,Z2188,Z3578⟩,⟨Z478,(R u85 Z1475 85),Z2401,Z3896⟩,⟨(R Z668 u69 69),(R Z1657 u92 92),(R u124 Z2693 124),Z3967⟩,⟨Z818,(R u101 (R Z1904 u69 69) 101),(R (R Z3207 u122 122) u125 125),Z4039⟩⟩,⟨⟨⟨Z182,(R Z4127 u107 107),Z182,Z182⟩,Z1190,(R Z2271 u107 107),Z3656⟩,⟨Z502,Z1525,Z2466,Z3914⟩,⟨Z719,Z1751,Z2797,(R Z3986 u91 91)⟩,⟨Z923,(R u101 Z1986 101),(R u124 Z3309 124),(R Z4056 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),Z2045,Z3432⟩,⟨⟨Z331,(R Z4150 u115 115),Z331,Z331⟩,Z1229,Z2361,Z3762⟩,⟨(R (R Z564 u91 91) u107 107),Z1557,(R (R Z2588 u113 113) u122 122),Z3935⟩,⟨Z784,(R Z1839 u44 44),(R Z2885 u64 64),Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4095,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),Z2061,Z3524⟩,⟨(R u65 Z443 65),(R (R Z1363 u25 25) u59 59),Z2382,Z3854⟩,⟨Z618,(R Z1628 u64 64),Z2650,Z3953⟩,⟨Z806,Z1869,(R u124 (R u123 Z3083 123) 124),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z159,(R Z4114 u107 107),Z159,Z159⟩,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3602⟩,⟨Z486,Z1500,(R (R Z2431 u107 107) u127 127),Z3901⟩,⟨Z684,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3972⟩,⟨Z822,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4043 u115 115)⟩⟩,⟨⟨⟨Z186,(R (R Z4132 u107 107) u127 127),Z186,Z186⟩,Z1202,(R u101 Z2317 101),Z3666⟩,⟨Z506,Z1532,Z2474,Z3919⟩,⟨Z724,Z1755,Z2806,Z3991⟩,⟨Z929,(R u101 Z1998 101),Z3318,(R Z4060 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1040 u92 92),Z2049,Z3437⟩,⟨⟨Z344,Z4155,Z344,Z344⟩,(R Z1309 u25 25),Z2367,Z3786⟩,⟨(R Z588 u44 44),Z1562,(R Z2593 u122 122),Z3940⟩,⟨Z788,(R Z1844 u44 44),Z2905,Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4101 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2156,Z3564⟩,⟨Z462,(R (R Z1367 u25 25) u59 59),Z2388,Z3875⟩,⟨Z647,(R Z1632 u64 64),Z2685,Z3957⟩,⟨Z810,(R u101 Z1890 101),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z174,Z4118,Z174,Z174⟩,(R u85 Z1157 85),Z2262,Z3617⟩,⟨Z492,Z1506,Z2437,Z3905⟩,⟨Z701,Z1723,Z2765,Z3977⟩,⟨Z829,(R u101 Z1937 101),(R u124 Z3301 124),Z4048⟩⟩,⟨⟨⟨Z191,Z4136,Z191,Z191⟩,Z1216,Z2332,Z3716⟩,⟨Z515,Z1538,Z2481,Z3923⟩,⟨Z763,Z1762,Z2823,Z3995⟩,⟨Z936,Z2019,Z3325,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u20 20),Z2028,Z3339⟩,⟨⟨Z287,Z4142,Z287,Z287⟩,Z1221,Z2343,Z3724⟩,⟨Z521,Z1543,Z2486,Z3928⟩,⟨Z775,Z1782,Z2859,Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4087,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),Z2054,Z3460⟩,⟨⟨Z403,Z4163,Z403,Z403⟩,(R (R Z1339 u89 89) u122 122),Z2372,Z3823⟩,⟨Z604,Z1582,(R (R Z2615 u49 49) u59 59),Z3946⟩,⟨Z793,Z1860,Z2911,(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4106,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R (R Z2167 u105 105) u122 122),Z3572⟩,⟨Z473,(R (R Z1420 u20 20) u60 60),Z2395,Z3885⟩,⟨Z657,(R Z1653 u92 92),(R u124 Z2690 124),Z3964⟩,⟨Z815,(R u101 Z1896 101),Z3204,Z4036⟩⟩,⟨⟨⟨Z179,(R Z4124 u107 107),Z179,Z179⟩,(R u85 Z1170 85),Z2267,Z3645⟩,⟨Z499,Z1515,(R (R Z2460 u44 44) u64 64),Z3910⟩,⟨Z710,Z1735,Z2793,Z3983⟩,⟨Z883,(R u37 Z1969 37),Z3306,(R Z4053 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1019,Z2042,Z3412⟩,⟨⟨Z300,(R Z4147 u127 127),Z300,Z300⟩,Z1226,Z2356,Z3759⟩,⟨Z532,Z1550,Z2580,Z3932⟩,⟨Z780,(R (R Z1815 u107 107) u115 115),(R Z2881 u64 64),(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u85 Z1066 85),Z2058,Z3505⟩,⟨(R u1 Z411 1),Z1349,Z2376,Z3830⟩,⟨(R Z615 u92 92),Z1606,(R (R Z2620 u49 49) u59 59),Z3950⟩,⟨Z797,Z1866,(R u58 (R u57 Z2954 57) 58),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z150,Z4110,Z150,Z150⟩,(R u21 Z1131 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3579⟩,⟨Z480,(R u85 Z1481 85),Z2412,Z3897⟩,⟨(R Z669 u69 69),(R Z1658 u92 92),(R Z2696 u115 115),Z3969⟩,⟨Z819,(R u37 Z1907 37),(R (R Z3209 u122 122) u125 125),(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z183,(R Z4128 u107 107),Z183,Z183⟩,Z1191,(R u37 Z2278 37),Z3658⟩,⟨Z503,Z1527,Z2469,Z3916⟩,⟨Z720,Z1752,Z2802,Z3987⟩,⟨Z924,(R u101 Z1987 101),Z3310,(R Z4057 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),Z2046,Z3433⟩,⟨⟨Z333,(R Z4152 u115 115),Z333,Z333⟩,Z1231,Z2362,Z3763⟩,⟨Z565,Z1558,(R (R Z2589 u113 113) u122 122),Z3936⟩,⟨Z785,(R Z1840 u44 44),Z2897,Z4009⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4096,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2117,Z3525⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1364 u25 25) u59 59),Z2383,Z3861⟩,⟨Z621,(R Z1629 u64 64),Z2653,(R Z3954 u115 115)⟩,⟨Z807,Z1870,(R u124 (R u123 Z3084 123) 124),(R (R Z4027 u20 20) u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4115,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1143 21),(R (R Z2196 u41 41) u59 59),Z3614⟩,⟨Z488,Z1501,(R (R Z2433 u107 107) u127 127),(R Z3902 u91 91)⟩,⟨Z690,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3973⟩,⟨Z823,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4044⟩⟩,⟨⟨⟨Z187,Z4133,Z187,Z187⟩,Z1213,(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨Z507,Z1533,Z2475,Z3920⟩,⟨Z747,Z1758,Z2811,Z3992⟩,⟨Z930,Z2009,Z3321,(R Z4061 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4083 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),Z2050,Z3439⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1331,Z2368,Z3787⟩,⟨(R Z589 u44 44),Z1563,Z2600,Z3942⟩,⟨Z789,Z1848,Z2906,(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4102 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z2158,Z3566⟩,⟨Z463,Z1395,Z2389,Z3880⟩,⟨Z648,Z1641,Z2686,Z3959⟩,⟨Z811,(R u101 Z1891 101),Z3158,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,(R u85 Z1159 85),(R u124 Z2263 124),Z3618⟩,⟨Z495,Z1511,(R (R Z2456 u44 44) u64 64),Z3906⟩,⟨Z703,Z1724,Z2766,Z3979⟩,⟨Z830,(R u101 Z1939 101),(R u124 Z3302 124),(R Z4049 u127 127)⟩⟩,⟨⟨⟨Z258,Z4137,Z258,Z258⟩,Z1217,Z2333,Z3718⟩,⟨Z516,Z1539,Z2482,(R Z3924 u91 91)⟩,⟨Z771,Z1763,Z2824,Z3996⟩,⟨Z953,Z2020,Z3327,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z2029,Z3341⟩,⟨⟨Z288,Z4143,Z288,Z288⟩,Z1222,Z2344,Z3746⟩,⟨Z522,Z1544,Z2487,Z3929⟩,⟨Z777,Z1785,Z2869,Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),Z2055,Z3465⟩,⟨⟨Z404,(R Z4164 u127 127),Z404,Z404⟩,(R (R Z1340 u92 92) u122 122),Z2373,Z3826⟩,⟨Z609,Z1587,(R (R Z2616 u49 49) u59 59),Z3947⟩,⟨Z794,Z1862,(R u58 (R u57 Z2951 57) 58),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4107 u115 115),Z139,Z139⟩,(R u85 Z1110 85),(R (R Z2168 u105 105) u122 122),Z3575⟩,⟨Z474,(R u21 Z1449 21),Z2399,Z3886⟩,⟨(R Z665 u69 69),(R Z1654 u92 92),(R u124 Z2691 124),(R Z3965 u91 91)⟩,⟨Z816,(R u101 Z1898 101),(R (R Z3205 u122 122) u125 125),Z4037⟩⟩,⟨⟨⟨Z180,(R Z4125 u107 107),Z180,Z180⟩,Z1180,(R u124 Z2268 124),Z3652⟩,⟨Z500,Z1516,(R (R Z2461 u44 44) u64 64),(R Z3911 u115 115)⟩,⟨Z713,Z1749,Z2794,Z3984⟩,⟨Z920,(R u37 Z1972 37),(R u124 Z3307 124),(R Z4054 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4075,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z2043,Z3415⟩,⟨⟨Z308,(R Z4148 u115 115),Z308,Z308⟩,Z1227,Z2358,Z3760⟩,⟨Z539,Z1553,Z2583,(R Z3933 u115 115)⟩,⟨Z781,(R (R Z1817 u107 107) u115 115),(R Z2883 u64 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4093,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1068 85),Z2059,Z3521⟩,⟨(R u65 Z434 65),Z1358,Z2377,Z3831⟩,⟨(R Z616 u92 92),Z1612,Z2647,(R Z3951 u107 107)⟩,⟨Z804,Z1867,(R u58 (R u57 Z2955 57) 58),(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨Z152,Z4112,Z152,Z152⟩,(R u21 Z1133 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3583⟩,⟨Z481,(R u85 Z1487 85),Z2417,Z3899⟩,⟨(R Z670 u69 69),Z1659,(R u37 (R u21 Z2710 21) 37),Z3970⟩,⟨Z820,(R u37 Z1909 37),(R Z3210 u122 122),Z4041⟩⟩,⟨⟨⟨Z184,(R Z4129 u107 107),Z184,Z184⟩,Z1196,(R u101 Z2304 101),Z3663⟩,⟨Z504,Z1529,Z2471,(R Z3917 u127 127)⟩,⟨Z721,Z1753,Z2803,Z3988⟩,⟨Z925,(R u101 Z1996 101),(R Z3314 u127 127),(R (R Z4058 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1038,Z2047,Z3434⟩,⟨⟨Z334,(R (R Z4153 u115 115) u127 127),Z334,Z334⟩,Z1232,Z2365,Z3764⟩,⟨Z571,Z1559,(R (R Z2591 u113 113) u122 122),Z3938⟩,⟨Z786,(R Z1842 u44 44),Z2899,Z4010⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),(R (R Z2139 u41 41) u44 44),Z3540⟩,⟨Z459,(R (R Z1365 u25 25) u59 59),Z2385,Z3868⟩,⟨Z622,(R Z1630 u64 64),Z2659,Z3955⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),(R u124 (R u123 Z3086 123) 124),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,Z1154,Z2260,Z3615⟩,⟨Z489,Z1503,(R (R Z2434 u107 107) u127 127),Z3903⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),Z2753,(R Z3974 u115 115)⟩,⟨Z825,(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨Z188,(R Z4134 u115 115),Z188,Z188⟩,Z1214,Z2329,Z3670⟩,⟨Z509,Z1536,Z2477,Z3921⟩,⟨Z749,Z1760,Z2813,Z3993⟩,⟨Z932,Z2011,Z3322,(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z4084 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),Z2051,Z3452⟩,⟨⟨Z396,Z4159,Z396,Z396⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2369,Z3789⟩,⟨(R Z590 u44 44),Z1566,Z2601,(R Z3943 u20 20)⟩,⟨Z790,Z1850,Z2907,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4103,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1105 85),Z2161,Z3568⟩,⟨Z470,Z1397,Z2390,Z3881⟩,⟨Z650,Z1646,(R u124 Z2687 124),(R Z3960 u127 127)⟩,⟨Z812,(R u101 Z1892 101),(R (R Z3182 u61 61) u64 64),(R (R Z4033 u20 20) u127 127)⟩⟩,⟨⟨⟨Z176,Z4120,Z176,Z176⟩,(R u85 Z1166 85),Z2264,Z3619⟩,⟨Z496,Z1512,(R Z2457 u44 44),Z3907⟩,⟨Z704,Z1725,Z2769,(R Z3980 u127 127)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1940 101),(R u124 Z3303 124),(R Z4050 u91 91)⟩⟩,⟨⟨⟨Z261,Z4139,Z261,Z261⟩,Z1218,Z2340,Z3719⟩,⟨Z518,Z1540,Z2483,Z3925⟩,⟨Z772,Z1765,Z2830,(R Z3997 u107 107)⟩,⟨Z954,Z2022,Z3328,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z988 u91 91) u115 115),Z2030,Z3351⟩,⟨⟨(R Z297 u69 69),Z4144,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1223,Z2345,Z3756⟩,⟨Z528,Z1545,Z2541,(R Z3930 u107 107)⟩,⟨Z778,Z1787,Z2878,Z4002⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4089 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),Z2056,Z3467⟩,⟨⟨Z405,(R Z4167 u127 127),Z405,Z405⟩,Z1346,Z2374,Z3828⟩,⟨(R Z612 u92 92),(R (R Z1601 u91 91) u127 127),(R (R Z2618 u49 49) u59 59),Z3948⟩,⟨Z795,Z1863,(R u58 (R u57 Z2952 57) 58),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,(R u85 Z1111 85),(R Z2169 u122 122),Z3577⟩,⟨Z475,(R (R Z1470 u25 25) u61 61),Z2400,Z3895⟩,⟨(R Z666 u69 69),(R Z1655 u92 92),Z2692,Z3966⟩,⟨Z817,(R u101 Z1901 101),(R (R Z3206 u122 122) u125 125),Z4038⟩⟩,⟨⟨⟨Z181,(R (R Z4126 u107 107) u115 115),Z181,Z181⟩,Z1182,(R u124 Z2269 124),Z3654⟩,⟨Z501,Z1517,Z2464,Z3913⟩,⟨Z715,Z1750,Z2796,(R Z3985 u91 91)⟩,⟨Z922,(R u101 Z1985 101),(R u124 Z3308 124),(R (R Z4055 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4077,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,Z2044,Z3417⟩,⟨⟨Z309,(R Z4149 u115 115),Z309,Z309⟩,Z1228,Z2359,Z3761⟩,⟨Z543,Z1554,Z2586,Z3934⟩,⟨Z783,Z1818,(R Z2884 u64 64),Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),Z2060,Z3522⟩,⟨(R u65 Z437 65),(R Z1362 u25 25),Z2379,Z3832⟩,⟨(R Z617 u92 92),Z1623,Z2648,Z3952⟩,⟨Z805,Z1868,(R u58 (R u57 Z2956 57) 58),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z156,(R Z4113 u127 127),Z156,Z156⟩,(R u21 Z1141 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3591⟩,⟨Z484,(R (R Z1496 u89 89) u125 125),(R (R Z2429 u107 107) u127 127),(R Z3900 u20 20)⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),(R Z3971 u107 107)⟩,⟨Z821,(R u37 Z1913 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z185,(R Z4131 u107 107),Z185,Z185⟩,Z1197,(R u101 Z2311 101),Z3665⟩,⟨Z505,Z1530,Z2472,Z3918⟩,⟨Z723,Z1754,Z2804,Z3990⟩,⟨Z927,(R u101 Z1997 101),Z3317,(R Z4059 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R Z1039 u92 92),Z2048,Z3436⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,Z1288,Z2366,Z3784⟩,⟨(R Z587 u44 44),Z1560,(R (R Z2592 u113 113) u122 122),(R Z3939 u127 127)⟩,⟨Z787,(R Z1843 u44 44),Z2900,Z4013⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z2154,Z3563⟩,⟨Z460,(R Z1366 u59 59),Z2387,Z3874⟩,⟨Z645,(R Z1631 u64 64),(R u124 Z2684 124),Z3956⟩,⟨Z809,(R u101 Z1889 101),(R u124 Z3095 124),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z173,(R Z4117 u115 115),Z173,Z173⟩,(R u85 Z1156 85),(R u124 Z2261 124),Z3616⟩,⟨Z491,Z1504,Z2435,Z3904⟩,⟨Z698,Z1712,Z2764,Z3976⟩,⟨Z827,(R u101 Z1936 101),(R (R Z3237 u59 59) u61 61),Z4046⟩⟩,⟨⟨⟨Z190,Z4135,Z190,Z190⟩,Z1215,Z2330,Z3708⟩,⟨Z512,Z1537,Z2478,(R Z3922 u20 20)⟩,⟨Z751,Z1761,Z2815,Z3994⟩,⟨Z934,Z2016,Z3323,(R (R Z4064 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,Z3454⟩,⟨⟨Z400,(R Z4160 u127 127),Z400,Z400⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2370,Z3791⟩,⟨(R Z591 u44 44),Z1571,Z2604,Z3944⟩,⟨Z791,Z1851,Z2908,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),(R (R Z2164 u105 105) u122 122),Z3569⟩,⟨Z471,Z1400,Z2392,Z3883⟩,⟨Z651,Z1647,(R u124 Z2688 124),Z3961⟩,⟨Z813,(R u101 Z1894 101),Z3199,(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z177,Z4122,Z177,Z177⟩,(R u85 Z1168 85),(R u124 Z2265 124),Z3620⟩,⟨Z497,Z1513,(R (R Z2458 u44 44) u64 64),(R Z3908 u107 107)⟩,⟨Z707,Z1726,Z2790,(R Z3981 u20 20)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z3304,(R Z4051 u91 91)⟩⟩,⟨⟨⟨Z262,(R Z4140 u127 127),Z262,Z262⟩,Z1219,Z2341,Z3721⟩,⟨Z519,Z1541,Z2484,Z3926⟩,⟨Z773,Z1773,Z2842,(R Z3998 u107 107)⟩,⟨Z956,Z2025,Z3333,Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
