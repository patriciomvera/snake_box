import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2722759 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 14362673238) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568160) (lf 108203214782563847118798918)) (node (node (lf 112710479093893) (lf 3211591) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185293) (lf 1925315) (lf 11611185293) (lf 11611185293)) (lf 1053962173398220994) (lf 139104396091565)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 93091568025198314593337380) (lf 6241689621) (lf 2056437)) (node (node (lf 86441664369572614550798350) (lf 125354795368476) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810909) (lf 69825498701903) (lf 114852565098911132447113276))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9463472261) (lf 9463472261)) (node (lf 127005338443943) (lf 123157382692916) (lf 127005338443943) (lf 127005338443943)) (lf 565315) (lf 62129454243941)) (node (node (lf 114908697043081) (lf 3424597) (lf 114908697043081) (lf 114908697043081)) (node (lf 11745419407) (lf 16643981384) (lf 11745419407) (lf 11745419407)) (lf 1695823) (lf 132507192058031)) (node (node (lf 118209782145159) (lf 10939924496) (lf 118209782145159) (lf 118209782145159)) (lf 93696104703966975552176150) (lf 6510272585) (lf 8389566565)) (node (node (lf 1318945) (lf 10603790366) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 140202833862815) (lf 14093884496544365527102))) (node (node (node (lf 4764917767) (lf 3162411) (lf 4764917767) (lf 4764917767)) (node (lf 128104984289417) (lf 126456051843126) (lf 128104984289417) (lf 128104984289417)) (lf 97926681079912863791333380) (lf 136904835915945)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849681) (lf 131956428636256) (lf 132503030849681) (lf 132503030849681)) (lf 8781650092566125265038) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 8255135771) (lf 8523800663)) (node (node (lf 88521357598865) (lf 12215148598) (lf 88521357598865) (lf 88521357598865)) (lf 69823216705567) (lf 123710025212065) (lf 141304358969585))) (node (node (node (lf 92919001325703) (lf 3424567) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532067) (lf 131954281152576) (lf 1532067) (lf 1532067)) (lf 1035941177349128326) (lf 1925347)) (node (node (lf 99516071190661) (lf 3539313) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187603) (lf 139653412798566) (lf 3557187603) (lf 3557187603)) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 51129237069845) (lf 131951596797976) (lf 51129237069845) (lf 51129237069845)) (lf 12550824091) (lf 68725987057693) (lf 8389615707)) (node (node (lf 1335331) (lf 1335403) (lf 1335331) (lf 1335331)) (lf 105015642808479) (lf 57731139264549) (lf 9482770506747171700928)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1376363) (lf 99517413499013) (lf 99517413499013)) (lf 106115691421873) (lf 108203214782563847118569510)) (node (node (lf 17043571204103) (lf 3408201) (lf 17043571204103) (lf 17043571204103)) (node (lf 15906218125) (lf 16644595832) (lf 15906218125) (lf 15906218125)) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 87421443301511) (lf 3539325) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025198314593222676) (lf 6376054855) (lf 2056419)) (node (node (lf 122608365609119) (lf 131951865233436) (lf 122608365609119) (lf 122608365609119)) (lf 139101174472891) (lf 69825364451359) (lf 139104664395965))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 15772057652) (lf 127005875364007) (lf 127005875364007)) (lf 1614019) (lf 62129454243913)) (node (node (lf 7674638256168252850316) (lf 3211615) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16040452239) (lf 125358687682646) (lf 16040452239) (lf 16040452239)) (lf 6375989319) (lf 140203773452495)) (node (node (lf 2214797335) (lf 13087408144) (lf 2214797335) (lf 2214797335)) (lf 100617327796375) (lf 991329) (lf 7852564533)) (node (node (lf 35736342749201) (lf 126454441230366) (lf 35736342749201) (lf 35736342749201)) (lf 9298023808194401632412) (lf 122609976598687) (lf 141304358887615))) (node (node (node (lf 11208302727) (lf 3309867) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 136351656640566) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125357547602052) (lf 136905372803241)) (node (node (lf 29139004465171) (lf 3539303) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751766673) (lf 126459138850916) (lf 106114751766673) (lf 106114751766673)) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 10404369013426366930962) (lf 98966247473176) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524816023577) (lf 14832853147) (lf 7986667575)) (node (node (lf 123708011454623) (lf 1335363) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405495) (lf 141302345474209) (lf 141304358904001))) (node (node (node (lf 92919001391241) (lf 3473723) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703013) (lf 589891) (lf 3288703013) (lf 3288703013)) (lf 5436416069) (lf 62129722662989)) (node (node (lf 810733704834072708) (lf 3539315) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840499) (lf 16644923512) (lf 12550840499) (lf 12550840499)) (lf 745555) (lf 958515)) (node (node (lf 86322065875085) (lf 86871887822876) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026781) (lf 139103322218715) (lf 17114833147)) (node (node (lf 811043) (lf 16643981347) (lf 811043) (lf 811043)) (lf 7084410014100092207262) (lf 107598678058756990325784612) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 16912810108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557105825) (lf 128108608413863)) (node (node (lf 113809185431687) (lf 3195211) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485359) (lf 17047249022) (lf 7449485359) (lf 7449485359)) (lf 14027432133) (lf 62129856897071)) (node (node (lf 118207768879239) (lf 3441023) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574676) (lf 122060220809366) (lf 1859763)) (node (node (lf 105014031999119) (lf 10603487262) (lf 105014031999119) (lf 105014031999119)) (lf 106115557138605) (lf 123710025195735) (lf 9445872513900345000124))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 66527500738633)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 88520954929289) (lf 125353990062096) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 991257) (lf 16712114357)) (node (node (lf 53330676293661) (lf 136350046027806) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 9371950412022486253726) (lf 1153061709118554302))) (node (node (node (lf 11208417415) (lf 3375413) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380318609442) (lf 13087801408) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 56630687948871) (lf 1117024664621449384)) (node (node (lf 29139004465157) (lf 3342701) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030800529) (lf 136354743648356) (lf 132503030800529) (lf 132503030800529)) (lf 62127843385361) (lf 132507057856721)) (node (node (lf 120407194837147) (lf 13087473688) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 6510321755) (lf 141303956283625)) (node (node (lf 123705863938193) (lf 14362632278) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372703) (lf 9445746397716005126304) (lf 141304224751809))) (node (node (node (lf 24740957921293) (lf 3408193) (lf 24740957921293) (lf 24740957921293)) (node (lf 3020201997) (lf 15033172035) (lf 3020201997) (lf 3020201997)) (lf 1679555) (lf 68726792429645)) (node (node (lf 30238247673863) (lf 3424633) (lf 30238247673863) (lf 30238247673863)) (node (lf 12550824083) (lf 17047576702) (lf 12550824083) (lf 12550824083)) (lf 14698569875) (lf 974899)) (node (node (lf 6936696433977169445004) (lf 98966515908636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977645) (lf 139103322218653) (lf 17114816699)) (node (node (lf 1859747) (lf 17046683683) (lf 1859747) (lf 1859747)) (lf 1581121) (lf 9003074085041039229092) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3244315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 12080144436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1153027620231151776) (lf 1044962122311188646)) (node (node (lf 783713206245908614) (lf 3342667) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12819243183) (lf 15435874376) (lf 12819243183) (lf 12819243183)) (lf 15906480325) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 83572547584016) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 794711) (lf 8389599349)) (node (node (lf 8191210140627843104918) (lf 100066161770526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 140202833862871) (lf 2089087))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 12214403126) (lf 128104984289447) (lf 128104984289447)) (lf 4899512325) (lf 136904835916005)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (node (lf 97318524493969) (lf 125359358771296) (lf 97318524493969) (lf 97318524493969)) (lf 16040714439) (lf 62129856913457)) (node (node (lf 87971199107220) (lf 136349106503696) (lf 87971199107220) (lf 87971199107220)) (lf 31339772813337) (lf 8120770585) (lf 8523817079)) (node (node (lf 88521357631641) (lf 1376419) (lf 88521357631641) (lf 88521357631641)) (lf 35738356146207) (lf 6510338081) (lf 141304359002361))) (node (node (node (lf 1122313) (lf 3506485) (lf 1122313) (lf 1122313)) (node (lf 1925293) (lf 125357211287616) (lf 1925293) (lf 1925293)) (lf 118211393151111) (lf 876643)) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (node (lf 8855301943827497320592) (lf 15772467302) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123709085573265) (lf 9445818464107210014928)) (node (node (lf 981886983952629915) (lf 125354526933016) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845873339) (lf 6510321741) (lf 16712106216)) (node (node (lf 123708011454617) (lf 15302156388) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 6913040483) (lf 141303956250849))) (node (node (node (lf 95117487743109) (lf 3522881) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686309) (lf 15435874371) (lf 11879686309) (lf 11879686309)) (lf 1794255) (lf 139104396091621)) (node (node (lf 30238650327047) (lf 3187075) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339638579221) (lf 138555109113976) (lf 31339638579221) (lf 31339638579221)) (lf 6241804357) (lf 811091)) (node (node (lf 1302559) (lf 13087506460) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 1826911) (lf 14020088513050675347548)) (node (node (lf 10773132750418740527108) (lf 12886278208) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738356162593) (lf 9003074085041038983332) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 99517145063557) (lf 15033761888) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779502624) (lf 108203214782563847118798886)) (node (node (lf 918828891648401540) (lf 3227975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218149) (lf 16107044931) (lf 15906218149) (lf 15906218149)) (lf 1679437) (lf 132507057627309)) (node (node (lf 87421443301523) (lf 3441021) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337364) (lf 12544308438262308438036) (lf 2007267)) (node (node (lf 86441664369572614550765582) (lf 126454307012636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570745373) (lf 53332689936415) (lf 14020088509751603462204))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 125356405981236) (lf 100616656707719) (lf 100616656707719)) (lf 581699) (lf 66527500755045)) (node (node (lf 114910844559497) (lf 3490133) (lf 114910844559497) (lf 114910844559497)) (node (lf 16040452263) (lf 16912449608) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 140203907735759)) (node (node (lf 6715326495144419672198) (lf 11275468816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730989123407757334) (lf 6510272537) (lf 1024117)) (node (node (lf 18144022470673) (lf 117658348077086) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 140202699612375) (lf 14093884494345342271550))) (node (node (node (lf 4765048839) (lf 3195179) (lf 4765048839) (lf 4765048839)) (node (lf 792726454291169416) (lf 12214689846) (lf 792726454291169416) (lf 792726454291169416)) (lf 125907840311429) (lf 136905372803301)) (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 136354475212896) (lf 106114751766697) (lf 106114751766697)) (lf 1712209) (lf 111225344864161882050265136)) (node (node (lf 17044376608787) (lf 10200834072) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 104576584825608357357961242) (lf 8523800631)) (node (node (lf 106113677910169) (lf 12885426211) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672815) (lf 141302345490641) (lf 141304358969569))) (node (node (node (lf 84122371432581) (lf 3473719) (lf 84122371432581) (lf 84122371432581)) (node (lf 1925307) (lf 136352327729216) (lf 1925307) (lf 1925307)) (lf 44535120453701) (lf 2056427)) (node (node (lf 99516339626117) (lf 3359091) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 16107044971) (lf 3959873587) (lf 3959873587)) (lf 1080978823360118928) (lf 9445818463007429755056)) (node (node (lf 85837127663781805736280084) (lf 136349643374616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224227824150620029082) (lf 8389369933) (lf 8389615675)) (node (node (lf 303139) (lf 1925283) (lf 303139) (lf 303139)) (lf 140200551833775) (lf 55531981545509) (lf 9482770506747171569856)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1925288) (lf 125906229502117) (lf 125906229502117)) (lf 106115691323553) (lf 108203214782563297027211302)) (node (node (lf 25840603766799) (lf 3457353) (lf 25840603766799) (lf 25840603766799)) (node (lf 1433647) (lf 16912449603) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 1957999)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 118211661586583) (lf 2056403)) (node (node (lf 87421577519247) (lf 136349911810076) (lf 87421577519247) (lf 87421577519247)) (lf 103916399665309) (lf 69825364418591) (lf 139104127525053))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427527) (lf 131953475846196) (lf 127005338427527) (lf 127005338427527)) (lf 1630403) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8781505959783715618958) (lf 126458199326806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7449731143) (lf 140203773452463)) (node (node (lf 84626873552489231146975240) (lf 9664266256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015642742935) (lf 794649) (lf 958517)) (node (node (lf 53330676293663) (lf 10604077086) (lf 53330676293663) (lf 53330676293663)) (lf 9298010295745849426076) (lf 140202699579551) (lf 141304358756543))) (node (node (node (lf 13355786375) (lf 3326251) (lf 13355786375) (lf 13355786375)) (node (lf 1044931881915957384) (lf 138550679928886) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1630279) (lf 1117024664621465828)) (node (node (lf 3556941843) (lf 3260777) (lf 3556941843) (lf 3556941843)) (node (lf 132504104607917) (lf 15301697636) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 10404369013426501148690) (lf 100065759117336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 14967070875) (lf 2039929)) (node (node (lf 88521223381137) (lf 589859) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 1153045214564942032) (lf 141304358772929))) (node (node (node (lf 756683911430455428) (lf 3522875) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094042157) (lf 1597512) (lf 4094042157) (lf 4094042157)) (lf 99135754491495030974873608) (lf 62129722662957)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 16912449643) (lf 12148170899) (lf 12148170899)) (lf 679955) (lf 1007735)) (node (node (lf 103914654638221) (lf 10469269532) (lf 103914654638221) (lf 103914654638221)) (lf 68723839311931) (lf 123709890977949) (lf 16980599003)) (node (node (lf 1351843) (lf 16644333688) (lf 1351843) (lf 1351843)) (lf 9371810785588751548590) (lf 107598678076771388835266596) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 17047027838) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 131407143297191)) (node (node (lf 96217938927759) (lf 3244363) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228243495) (lf 14362001480) (lf 4228243495) (lf 4228243495)) (lf 14832771277) (lf 69826572574799)) (node (node (lf 118209782161559) (lf 3473791) (lf 118209782161559) (lf 118209782161559)) (lf 1098977826827436180) (lf 118211594469526) (lf 1728691)) (node (node (lf 122608365592727) (lf 10940039198) (lf 122608365592727) (lf 122608365592727)) (lf 106115557138589) (lf 140202833862875) (lf 9445872513899808129212))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 105565330604086) (lf 97318121824421) (lf 97318121824421)) (lf 5167980613) (lf 66528037642313)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 136353804124246) (lf 62126769446929) (lf 62126769446929)) (lf 16040730831) (lf 9372022478413690945710)) (node (node (lf 88520954912905) (lf 126453501706256) (lf 88520954912905) (lf 88520954912905)) (lf 104465886920854) (lf 8120967241) (lf 16980549861)) (node (node (lf 35736342700049) (lf 138549069316126) (lf 35736342700049) (lf 35736342700049)) (lf 35738356211759) (lf 1843297) (lf 1153061709118423230))) (node (node (node (lf 13355901063) (lf 3391797) (lf 13355901063) (lf 13355901063)) (node (lf 1433773) (lf 12885491776) (lf 1433773) (lf 1433773)) (lf 56630687883271) (lf 1925227)) (node (node (lf 3557007381) (lf 3211631) (lf 3557007381) (lf 3557007381)) (node (lf 132504104607889) (lf 138553766936676) (lf 132504104607889) (lf 132504104607889)) (lf 62128917192721) (lf 132507057660081)) (node (node (lf 120407060603027) (lf 10201137176) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 8389369947) (lf 140754200461544)) (node (node (lf 123708011454621) (lf 15033172003) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 1153045214564843680) (lf 141304224686305))) (node (node (node (lf 42333143965709) (lf 3440961) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315234853) (lf 15033983072) (lf 7315234853) (lf 7315234853)) (lf 1794253) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 3449251) (lf 47832447000599) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 136355548954736) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 761939) (lf 1007715)) (node (node (lf 8117288054694580748428) (lf 100066027552796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977629) (lf 139103053652125) (lf 16846119099)) (node (node (lf 1351717) (lf 17046986878) (lf 1351717) (lf 1351717)) (lf 35738356260921) (lf 8707908163813707907236) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3277083) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 13087703092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1153027620231053472) (lf 1071984270166769830)) (node (node (lf 927837190414786694) (lf 3178833) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879702671) (lf 876616) (lf 11879702671) (lf 11879702671)) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 100615985488007) (lf 85771570872336) (lf 100615985488007) (lf 100615985488007)) (lf 93694038668630720082395158) (lf 712777) (lf 8121131109)) (node (node (lf 8191210140627843104910) (lf 105563719991326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472861) (lf 123710025162911) (lf 14093884496544902529118))) (node (node (node (lf 4764803079) (lf 3211559) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715013) (lf 128108608659625)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 126458870415456) (lf 132503030849705) (lf 132503030849705)) (lf 13893165199) (lf 62129856716849)) (node (node (lf 84122707067016) (lf 138548129792016) (lf 84122707067016) (lf 84122707067016)) (lf 66524279136309) (lf 1794139) (lf 8121147495)) (node (node (lf 88521357631633) (lf 12080021539) (lf 88521357631633) (lf 88521357631633)) (lf 69823350956079) (lf 6510321745) (lf 141304359002353))) (node (node (node (lf 40133315338245) (lf 3522869) (lf 40133315338245) (lf 40133315338245)) (node (lf 1433763) (lf 126456722931776) (lf 1433763) (lf 1433763)) (lf 127007486173319) (lf 1007723)) (node (node (lf 99516339626131) (lf 3441009) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 981886983818403986) (lf 126454038577176) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325107) (lf 8389402717) (lf 17181909224)) (node (node (lf 123708011454609) (lf 15435874339) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 15504023779) (lf 141303956250817))) (node (node (node (lf 95118293082253) (lf 3547567) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685025453) (lf 15436636262) (lf 12685025453) (lf 12685025453)) (lf 1925327) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286629) (lf 139654620758136) (lf 33538930286629) (lf 33538930286629)) (lf 761925) (lf 811059)) (node (node (lf 52229017165851) (lf 10469572636) (lf 52229017165851) (lf 52229017165851)) (lf 68723839311901) (lf 69825498701915) (lf 14020088513050675347516)) (node (node (lf 10773348923200854310916) (lf 1376323) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738222010417) (lf 1892455) (lf 3326211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 15302197348) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 108202919607636519910162470)) (node (node (lf 918828892453732493) (lf 3293511) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12684992653) (lf 16107724912) (lf 12684992653) (lf 12684992653)) (lf 5436448837) (lf 8855504637150434525356)) (node (node (lf 100615582834835) (lf 3473789) (lf 100615582834835) (lf 100615582834835)) (lf 93091568007182266614972436) (lf 1761367) (lf 2007251)) (node (node (lf 88521357615255) (lf 10469859356) (lf 88521357615255) (lf 88521357615255)) (lf 106115557187765) (lf 69825498701855) (lf 141304224653501))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 127005875314855) (lf 126455917625396) (lf 127005875314855) (lf 127005875314855)) (lf 680003) (lf 57731273498697)) (node (node (lf 6493974569610265067656) (lf 3391835) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819226767) (lf 17046683720) (lf 12819226767) (lf 12819226767)) (lf 6376005711) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 98965710602256) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730988573316399126) (lf 5839069209) (lf 8389566517)) (node (node (lf 35736342749213) (lf 123155906297886) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 122610245099679) (lf 115457101795695841518534718))) (node (node (node (lf 9597689991) (lf 3244331) (lf 9597689991) (lf 9597689991)) (node (lf 1044931881915957412) (lf 15772074038) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 125358017388738) (lf 132506789388457)) (node (node (lf 7748434236364146507923) (lf 3424615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390276241) (lf 138553498501216) (lf 97318390276241) (lf 97318390276241)) (lf 62127843434569) (lf 13577312605488510795824)) (node (node (lf 32437673631771) (lf 10939990040) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 14967087323) (lf 7986798679)) (node (node (lf 123705863954585) (lf 12886237248) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 123710025113761) (lf 141304358969537))) (node (node (node (lf 92918464454789) (lf 3522871) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944579064430754) (lf 138551351017536) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 4899528773) (lf 1941613)) (node (node (lf 702645114753925252) (lf 3391859) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3691405331) (lf 16108052592) (lf 3691405331) (lf 3691405331)) (lf 1728595) (lf 1007733)) (node (node (lf 85837127663781805736230924) (lf 138548666662936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1548349) (lf 8389369885) (lf 8523833435)) (node (node (lf 319523) (lf 16107044899) (lf 319523) (lf 319523)) (lf 140200551833759) (lf 107598678076773038304280644) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597573) (lf 3424531) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 16107503728) (lf 125906229436549) (lf 125906229436549)) (lf 141300197744817) (lf 131407277777095)) (node (node (lf 43432789811215) (lf 3539273) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719399) (lf 16913031292) (lf 3288719399) (lf 3288719399)) (lf 5167947789) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 846776247694688404) (lf 122609976533143) (lf 2056371)) (node (node (lf 105014032031895) (lf 138548935098396) (lf 105014032031895) (lf 105014032031895)) (lf 139100906021045) (lf 69825364353055) (lf 9445872513900345131228))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 136351522422836) (lf 127005875298439) (lf 127005875298439)) (lf 1728707) (lf 66528037642341)) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 14362173526) (lf 1450033) (lf 1450033)) (lf 7449862223) (lf 140203773255855)) (node (node (lf 88520954929301) (lf 117657408552976) (lf 88520954929301) (lf 88520954929301)) (lf 104465887019174) (lf 991305) (lf 16980582645)) (node (node (lf 35736342732825) (lf 15771877406) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 8265145767599913156766) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3440941) (lf 11208351879) (lf 11208351879)) (node (lf 1044931881915941000) (lf 139650191573046) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 56630151028807) (lf 1080992019110461608)) (node (node (lf 29139004497941) (lf 3309929) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751733905) (lf 15772450916) (lf 106114751733905) (lf 106114751733905)) (lf 62128917192777) (lf 132507192074417)) (node (node (lf 87421711769747) (lf 105563317338136) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 9224371956933029675162) (lf 8121032761)) (node (node (lf 106113677893785) (lf 1335368) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 1013431976714698912) (lf 141304224751857))) (node (node (node (lf 756688309476966532) (lf 3350935) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315267629) (lf 14362001475) (lf 7315267629) (lf 7315267629)) (lf 12175328519692063703106) (lf 68727060930637)) (node (node (lf 30238247673875) (lf 3375481) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 16913358972) (lf 12550856883) (lf 12550856883)) (lf 14698602707) (lf 974947)) (node (node (lf 121506572181645) (lf 10940022812) (lf 121506572181645) (lf 121506572181645)) (lf 33539064504349) (lf 139103322218701) (lf 16980598971)) (node (node (lf 1368227) (lf 16912449571) (lf 1368227) (lf 1368227)) (lf 9371810785588751483038) (lf 107598678076773038304034852) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3293463) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 100067638165556) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728417) (lf 1071984270166999238)) (node (node (lf 113810124972175) (lf 3260747) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449468967) (lf 15033172040) (lf 7449468967) (lf 7449468967)) (lf 15906513101) (lf 69826572574767)) (node (node (lf 100615985488019) (lf 3506559) (lf 100615985488019) (lf 100615985488019)) (lf 9002857884217955877012) (lf 122060220711062) (lf 1126034062429536434)) (node (node (lf 7010483411371519295630) (lf 11275583518) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 139101174472885) (lf 123710025195679) (lf 9335178535360133824700))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 12214362166) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 13282196226605860044872)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 138552827412566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027448463) (lf 1974385)) (node (node (lf 720660063086346376) (lf 15771762704) (lf 720660063086346376) (lf 720660063086346376)) (lf 855784546461073558) (lf 6510157849) (lf 16980549813)) (node (node (lf 53330676293657) (lf 139648580960286) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 6510338141) (lf 1153061708313116862))) (node (node (node (lf 13356032135) (lf 3424565) (lf 13356032135) (lf 13356032135)) (node (lf 1417379) (lf 117660629778496) (lf 1417379) (lf 1417379)) (lf 98530627489893313900199942) (lf 893035)) (node (node (lf 3556941829) (lf 3285391) (lf 3556941829) (lf 3556941829)) (node (lf 7084346957107568115856) (lf 139653278580836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 101553310987325458780586000) (lf 141303419314353)) (node (node (lf 120409073885339) (lf 117657945423896) (lf 120409073885339) (lf 120409073885339)) (lf 12685107379) (lf 6241869853) (lf 140754200461544)) (node (node (lf 106113677861009) (lf 15033720928) (lf 106113677861009) (lf 106113677861009)) (lf 106115691307167) (lf 1153045214430625952) (lf 141304224686273))) (node (node (node (lf 9887797121270329483268) (lf 3473729) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315365933) (lf 15301640259) (lf 7315365933) (lf 7315365933)) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 30238650327059) (lf 3473785) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (lf 680005) (lf 1007699)) (node (node (lf 8117414157133615939732) (lf 105563585773596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311925) (lf 1135030266232520908) (lf 9372081034554964132026)) (node (node (lf 55528894341157) (lf 12080971828) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260913) (lf 9003056068993060733092) (lf 3260675)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 12080185396) (lf 100617059377319) (lf 100617059377319)) (lf 1153027620096835744) (lf 1071983720075411622)) (node (node (lf 927837191354310790) (lf 3375445) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040468655) (lf 1925192) (lf 16040468655) (lf 16040468655)) (lf 15906480269) (lf 140203907735783)) (node (node (lf 118208171532423) (lf 86871082516496) (lf 118208171532423) (lf 118208171532423)) (lf 93696104730989123407855654) (lf 991319) (lf 991349)) (node (node (lf 8191210140627843072142) (lf 10603749406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103915996946589) (lf 140202833862863) (lf 14093884496544902529086))) (node (node (node (lf 1543626759) (lf 3227943) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289445) (lf 123157516910646) (lf 128104984289445) (lf 128104984289445)) (lf 6778626117) (lf 136905372803303)) (node (node (lf 14161191059) (lf 3506533) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783057) (lf 15033262176) (lf 106114751783057) (lf 106114751783057)) (lf 16040845519) (lf 62129722499121)) (node (node (lf 87971199107208) (lf 139647641436176) (lf 87971199107208) (lf 87971199107208)) (lf 35737953558553) (lf 6376104027) (lf 8121147447)) (node (node (lf 106113677910173) (lf 12080930868) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956063) (lf 6510321697) (lf 141304359002337))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 1532079) (lf 12885778496) (lf 1532079) (lf 1532079)) (lf 127008023044231) (lf 1941739)) (node (node (lf 86321931657349) (lf 3457393) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (lf 123709085556881) (lf 8892402629997261095088)) (node (node (lf 981886983952621714) (lf 10201423896) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325083) (lf 6510321693) (lf 2056315)) (node (node (lf 7084274890716363292816) (lf 15436374118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866551) (lf 8634112179769926238370) (lf 141303956119745))) (node (node (node (lf 112710479126669) (lf 3178821) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906250925) (lf 1925187) (lf 15906250925) (lf 15906250925)) (lf 1794243) (lf 132507057823917)) (node (node (lf 47832446984199) (lf 3375485) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339638464533) (lf 139654889193596) (lf 31339638464533) (lf 31339638464533)) (lf 761877) (lf 679987)) (node (node (lf 52229017165847) (lf 117658213859356) (lf 52229017165847) (lf 52229017165847)) (lf 33538661785629) (lf 69825498701911) (lf 14020088513050675216444)) (node (node (lf 99517413531813) (lf 1597608) (lf 99517413531813) (lf 99517413531813)) (lf 96716463925156082222497824) (lf 61029942616103) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 15436415078) (lf 125905424130181) (lf 125905424130181)) (lf 11806208974138999439392) (lf 108203214755541699262988326)) (node (node (lf 918828892453707908) (lf 3375433) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906349229) (lf 16643981379) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 3506557) (lf 118207768879251) (lf 118207768879251)) (lf 93091568025196665124454420) (lf 6376054867) (lf 2007219)) (node (node (lf 105014166282391) (lf 15771861020) (lf 105014166282391) (lf 105014166282391)) (lf 106115557187741) (lf 69825364451415) (lf 141304224522429))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774343) (lf 12080472116) (lf 127004935774343) (lf 127004935774343)) (lf 811075) (lf 66528037642343)) (node (node (lf 7674566190327676371080) (lf 3277149) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 132507191861423)) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (lf 105015642841255) (lf 794697) (lf 958565)) (node (node (lf 35736342749209) (lf 125354929586206) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697964) (lf 140202699579599) (lf 141304358887647))) (node (node (node (lf 10134560903) (lf 3260715) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 131953610063926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112163408068740) (lf 136904835899561)) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 139653010145376) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192783) (lf 13577312605488242360368)) (node (node (lf 50029859676187) (lf 11275534360) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 16846135515) (lf 7986798647)) (node (node (lf 123705863954577) (lf 1597475) (lf 123705863954577) (lf 123705863954577)) (lf 69823216607263) (lf 141302345490593) (lf 141304358904033))) (node (node (node (lf 92919001325701) (lf 3391803) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (lf 5436416071) (lf 68727060930661)) (node (node (lf 810731505810817156) (lf 3424627) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 16643981419) (lf 12282405043) (lf 12282405043)) (lf 712787) (lf 958563)) (node (node (lf 103914654638235) (lf 139648178307096) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 105181121531399715726917660) (lf 8523833403)) (node (node (lf 417827) (lf 16107462768) (lf 417827) (lf 417827)) (lf 140200551768223) (lf 107598678076773038304280612) (lf 9482770504547611443392)))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 16644374648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744801) (lf 131407277777063)) (node (node (lf 87420906365063) (lf 3162443) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228259887) (lf 17046683715) (lf 4228259887) (lf 4228259887)) (lf 7315628109) (lf 62129856897103)) (node (node (lf 100615582834823) (lf 3408255) (lf 100615582834823) (lf 100615582834823)) (lf 1098981675319574692) (lf 122060220809414) (lf 1859795)) (node (node (lf 105014032031887) (lf 139648446742556) (lf 105014032031887) (lf 105014032031887)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 9445872513900345131196))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 138550545711156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1859779) (lf 62129454227529)) (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (node (lf 62126769446959) (lf 15772336214) (lf 62126769446959) (lf 62126769446959)) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (lf 104465887019158) (lf 598041) (lf 16712114405)) (node (node (lf 35736342732817) (lf 131951999451166) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 9371954918371161129118) (lf 1153061709118554334))) (node (node (node (lf 13355835527) (lf 3244337) (lf 13355835527) (lf 13355835527)) (node (lf 385069) (lf 12885450816) (lf 385069) (lf 385069)) (lf 56630687899719) (lf 1117024664621465768)) (node (node (lf 3556974613) (lf 3309933) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607913) (lf 131956697071716) (lf 132504104607913) (lf 132504104607913)) (lf 53331750363153) (lf 141303419363505)) (node (node (lf 102815008792731) (lf 10201096216) (lf 102815008792731) (lf 102815008792731)) (lf 8254873627) (lf 1810525) (lf 13872496543863466164280)) (node (node (lf 123705863938201) (lf 14362001443) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372719) (lf 1153045214564941984) (lf 141304224751841))) (node (node (node (lf 15944059559941) (lf 3375425) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094009381) (lf 14362894422) (lf 4094009381) (lf 4094009381)) (lf 1695949) (lf 68727060930605)) (node (node (lf 30238650343447) (lf 3408249) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 17046683755) (lf 12282388627) (lf 12282388627)) (lf 14430134419) (lf 974931)) (node (node (lf 121508719730829) (lf 11275567132) (lf 121508719730829) (lf 121508719730829)) (lf 68723570860085) (lf 123709890863261) (lf 17114816731)) (node (node (lf 1466531) (lf 16912769148) (lf 1466531) (lf 1466531)) (lf 9371806279240076607646) (lf 9003074085041039229124) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 105565196386356) (lf 56628540137479) (lf 56628540137479)) (lf 1153027620231151792) (lf 1071984270166999206)) (node (node (lf 113810124955783) (lf 3293515) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702695) (lf 15301640264) (lf 11879702695) (lf 11879702695)) (lf 14832738501) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 3539327) (lf 118208171532435) (lf 118208171532435)) (lf 1098981675319459988) (lf 999917328870719638) (lf 2007157)) (node (node (lf 8191075032088930599054) (lf 98966650126366) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557073053) (lf 123710025162959) (lf 9445872510601273245884))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 13087719478) (lf 97318121824393) (lf 97318121824393)) (lf 6778593349) (lf 132506789404901)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783081) (lf 139652339056726) (lf 106114751783081) (lf 106114751783081)) (lf 14966972615) (lf 62129856946225)) (node (node (lf 720660063086346376) (lf 131951059927056) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558581) (lf 8120967193) (lf 16443547829)) (node (node (lf 53330676293649) (lf 1376291) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 53332690051153) (lf 1148555359906676926))) (node (node (node (lf 7305658333200028598407) (lf 3473717) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1532077) (lf 123158187999296) (lf 1532077) (lf 1532077)) (lf 127008023109831) (lf 909419)) (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320616) (lf 15435915366) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 132506252353743) (lf 132506789224625)) (node (node (lf 837756402579759250) (lf 123155503644696) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107355) (lf 68725718605853) (lf 17181909236)) (node (node (lf 123705863905425) (lf 15301640227) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117039) (lf 1859683) (lf 141304224555201))) (node (node (node (lf 86321394720901) (lf 3506497) (lf 86321394720901) (lf 86321394720901)) (node (lf 90673421238059478307602444) (lf 15302418532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1695939) (lf 110016824868412175078228012)) (node (node (lf 47832446984211) (lf 3539321) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (lf 679957) (lf 1007667)) (node (node (lf 8117414157133615890572) (lf 10469531676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 1135028616763637916) (lf 2072701)) (node (node (lf 55528894275589) (lf 12215189558) (lf 55528894275589) (lf 55528894275589)) (lf 35738356228145) (lf 9003074083391570215076) (lf 3293443)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391773) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 96218610196615) (lf 117659824472116) (lf 96218610196615) (lf 96218610196615)) (lf 1597507) (lf 1908841)) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 16107044936) (lf 12819226791) (lf 12819226791)) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 9663963152) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855638) (lf 712729) (lf 8121131061)) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971885) (lf 123710025097375) (lf 14093884496544902398014))) (node (node (node (lf 2617434119) (lf 3309863) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 125356540198966) (lf 128104447385737) (lf 128104447385737)) (lf 6778560517) (lf 132506789404841)) (node (node (lf 10403111059) (lf 3539301) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 15772418144) (lf 132504104607919) (lf 132504104607919)) (lf 16040714383) (lf 13577312605488510992464)) (node (node (lf 87971199090824) (lf 85772107743256) (lf 87971199090824) (lf 87971199090824)) (lf 66524816023607) (lf 8255168603) (lf 8523800679)) (node (node (lf 123705863954589) (lf 12214255651) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705591) (lf 12986944728738600452128) (lf 141304359002305))) (node (node (node (lf 92918464454791) (lf 3408183) (lf 92918464454791) (lf 92918464454791)) (node (lf 1925295) (lf 15772155968) (lf 1925295) (lf 1925295)) (lf 963883583311200390) (lf 1958123)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 132505178579089) (lf 9445818464107209818288)) (node (node (lf 1286173) (lf 15771828248) (lf 1286173) (lf 1286173)) (lf 16845889723) (lf 68725987057741) (lf 8523849851)) (node (node (lf 8265006124671624773776) (lf 1925155) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 1876069) (lf 141303419248833))) (node (node (node (lf 112711552868493) (lf 3162439) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992677) (lf 1597547) (lf 12684992677) (lf 12684992677)) (lf 1925339) (lf 139104396091597)) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93089501971846011145191444) (lf 565269) (lf 111830139851395718072385586)) (node (node (lf 86441664369572614550798358) (lf 123155772080156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810925) (lf 53332690001951) (lf 14020088513050138345532)) (node (node (lf 95119098552453) (lf 1376328) (lf 95119098552453) (lf 95119098552453)) (lf 11806208975238779568176) (lf 61029808136231) (lf 3391749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2bfe0d283b50801 0xc361868707062d 0x8260718209073a 0xc32580c2e7065d) (w 0x2c160718b038406 0xf14583c75f0f3d 0xf5c1324b098e86 0x1bd43cf4b0b879a)) (q (w 0x14c2604b0d8dde 0xa740ae859f033a 0x22da587c25d0532 0x2c4646c88b79202) (w 0x1e4e3cb87010f25 0x1cac3cbc0cf0605 0xe4c1884b1385ba 0x2c5e2d3850e962b))) (q (q (w 0x2c2258cc90d10b9 0x240447f4b1b8b0a 0x17e258fc8af163b 0x7ea2f9c5f30e06) (w 0x143f587ed105e 0x2c86346879c8bf3 0x572591c70b0f5d 0x2c960b9817706ae)) (q (w 0xc7a593c6f7063d 0x2cae07d8b2985ba 0x242a596c10d0a21 0x2cc647e8b2f921a) (w 0x162c599c77d0f3e 0x6259ac75f0e82 0x236259bc1030212 0x1afc3bc8b39963a)))) (q (q (q (w 0x2cf606683029677 0x2cfe398873515f1 0x2d063e887cf14ad 0x2d0456287dd14c9) (w 0x2d0e0e2813c9683 0xf2e1e583d504c9 0x18021eac1c30279 0x240440f4b458bb2)) (q (w 0x242c48688ec903f 0x2d264808870968f 0x26925a5c8fb1121 0x4f45a6c1d90386) (w 0x201c47186fe969f 0x2d463e585ce91c7 0x21525a9c7b90eb5 0x189c3634b5591e6))) (q (q (w 0x2d3e5a78a5696af 0x2d3c0ec81c51335 0x235c3634b4f827a 0x2d6e58c885096b3) (w 0x227a5aec3e5065d 0xcec182489f9202 0x22c645988b096bf 0xff45b0cb4910a5)) (q (w 0x245445885be87fb 0x15041a7814a96c7 0xd3e3af879a8297 0x22822a0c72d0ead) (w 0x166c28848a191e6 0x2d9e3af879c96cb 0x1e7a5b4c7690f1d 0x24344374b6b876e))))) (q (q (q (q (w 0x2dbe48688fc96db 0x9925b8cb1910dd 0xb3c20e4b738586 0x2dde24e879496eb) (w 0xbfa5afc2dd16bd 0x235a17fc3090dd2 0x1ba64608309921a 0x2de6398872d145d)) (q (w 0x20525bdc6790f25 0x2dc420247f98ff2 0x200e4018822902b 0x11b442488ab112d) (w 0x1d5c550482384a2 0x1cd43968a2c96fb 0x2e06111833096ff 0x2e0e55087311439))) (q (q (w 0xc325c2c2eb0621 0xf6420d4b8783fa 0x1ff44254b898386 0x1c14289484b84a2) (w 0x214c48088ee9717 0xf441118332971b 0x2e463b68264971f 0xcc2596c5ab1659)) (q (w 0x9e41324b938e0e 0x2e5e4808852972b 0x2a264f58a890031 0xc425ccc67f0f25) (w 0x8741994b9b8742 0x2e7e1ee8264973b 0x10145b6cb6d1215 0x2e8e5b084069743)))) (q (q (q (w 0x2e9618386fd0a05 0x2592451c8b31145 0x76450b48b38ab6 0x76452a4ba79442) (w 0x73452b4ba9954e 0x171c3c84bab839e 0x73c0dc89a4975b 0x2ec647988f0975f)) (q (w 0x2ed63a78bb390e6 0x166c28a4bb7880a 0x2eee48688c09773 0x1d943cf4bbd916a) (w 0x2f063898330977f 0x15325decbbd0c0d 0x2e40ca4bc38ed6 0x2f162b685ca832b))) (q (q (w 0x21241284bc789b6 0xc26184890a9093 0x89c1254bc98f3a 0x2f36383878c9797) (w 0x54e27881530a99 0x2f3e39f8b6d1641 0x2f4608881070031 0x214c18f880110bd)) (q (w 0x1c7c5af833b05ba 0x37c09f4b5f8e7a 0x267c00c4bd3839a 0x444083899f9326) (w 0x2cdc4d14bd5821a 0x2cde5ea89d114de 0x27025ebc56102c9 0x2f660f681ef0662)))))) (q (q (q (q (q (w 0x2e6e17387351735 0x293408781050031 0xe6c20e4bdb9522 0x2dc42004bdd839a) (w 0x2f865aa890297bf 0x1df25f1c8f31205 0x15843be4be597c2 0x2fa6308875897cf)) (q (w 0x2a8a5f5c5271525 0x149c50e4bed8a4e 0x2bfc5b8831a97df 0x2c6447e4bf1876a) (w 0x10042de877c97e7 0x2174486886f11fa 0x1d7c1db8743063a 0x1df45f9831c8b7b))) (q (q (w 0x2fce3af83b70e86 0x254a5fac5271471 0xedc18e4bf78a4e 0x37406b801897f3) (w 0x294c3e28aa497f7 0x2f7c18e4bfd8a4e 0x27fa5efc743076e 0x2d2447f4bff8a4e)) (q (w 0x1e0c600c4011693 0x268433381ab076a 0x2a943e08b2d153e 0xb741ba833717e6) (w 0x641d681949807 0x1a4033879f0136 0x144409c813d0af2 0x2c6c4d0810d0386)))) (q (q (q (w 0x1de447e88071216 0x1d7c3ed8a9f0cce 0x300c5fe8a530e86 0x2fd4293855b152e) (w 0x2fbc5ff82250442 0x1cb4398872f17da 0x2fdc3ac87050e2e 0x15410981ed0856)) (q (w 0x18442958beb08ae 0x4fa0cac6110eb6 0x14640ca480781ba 0x2c6e3968758832b) (w 0x16f61ba87250b79 0x15845fecbe50601 0x2502601c7250702 0x2d2c4694c058356))) (q (q (w 0x1012603c69b08da 0x1da43d74c09877a 0x218647988609817 0x1e7c18e8c0d9222) (w 0x211447587f0981f 0xe7c1324c11800a 0x23fc3be4c13871a 0xb741804c159002)) (q (w 0x306637985e6982f 0xc7260dc2e70625 0x307e19b8c1d85ba 0xe8c1324c218e86) (w 0xd741f5438f871e 0x1fea1d1c19d032e 0x23e444747fb8ffa 0x17923fec46d1012))))) (q (q (q (q (w 0x9fc13248098df2 0x2c04189831107b6 0x36c00c488f85ce 0x24fc173831101c6) (w 0xd941ba837b1292 0x2e1606d8b849847 0x1de2612c2ed04c9 0xedc6104c278ebe)) (q (w 0x252c58089489843 0x30ae1db8c0e9853 0x1df2616c76b0e29 0xf146074c2f8ebe) (w 0x30c63af87430b0a 0x294a619c3c90831 0x1d4a61aca59086e 0x199c5234c378e5e))) (q (q (w 0x2d842004c39947e 0x120261ec3031877 0x1b8436d84af0d06 0x9f436c46838856) (w 0x1d245954c3f8dc2 0x1b6461f86889657 0x31063b882648d13 0x1dea621cb490ef5)) (q (w 0x1adc3bd4c458cde 0x31263988754988f 0x12625c8a11205 0x105a3f8c7f30fe2) (w 0x2a7a3f9c29f052e 0x288a626ca970cce 0x28e2627ca1d086e 0xc3a628ca3f086e)))) (q (q (q (w 0x20144324c5385ce 0x3156110826490cb 0x216a62bc3ad0f39 0xb34056485b900a) (w 0x10fc21c8a9698b3 0x304660882508873 0x94262dc20b18a5 0x1bec18e4845908a)) (q (w 0x27fc1128a3898bb 0x284c1128a4c98bf 0x318e37985e498c3 0x992449c89308d9) (w 0xe2c1324c65870a 0x2d243c14c67873a 0x237646f88dc98d3 0x21e4364880511c1))) (q (q (w 0x31ae0178310900b 0xc12636c27f0621 0x222a637c72b019e 0x30c179488b91be) (w 0x1334269892a8187 0x31c603b817685e7 0x12639c6f70f3d 0x1ec23f5c7ed0fd6)) (q (w 0x198c62047ed87a6 0x78c0f38c6e9883 0x1d241da832298df 0x31de3b487b098eb) (w 0xc6e19186f10635 0xcba191c3e50f6d 0x15e42884c798e0e 0x1bdc3be4c7b81d6))))))) (q (q (q (q (q (q (w 0x214c47f8c7d8606 0xb6c19748019002 0x32060a680c498ff 0x1c94483885918f9) (w 0x321603180a69907 0xb74615c7431855 0x32260e0813c990f 0x263c5fd81b90271)) (q (w 0x19c5004bfb936a 0x2e605c81969917 0xc02646c3b5183d 0x199c3bc4c8f9876) (w 0x19bc1bf877a9923 0x11b45a588a89927 0x325615080a49697 0x65a642c0771909))) (q (q (w 0xacc2014c97829a 0x326e39887589933 0xea2632c39118c9 0xc24360427f84fe) (w 0x2d6c1814c9d8f36 0x327e308875a96b7 0x2fea650c52f1549 0x15941908c8d01d6)) (q (w 0x240c3bd87830dd6 0x215448088f310be 0x10ac0f6821310a6 0xb741ba872500aa) (w 0x2f4428d8ab697f7 0x4fc09c8aa500ce 0x31c069898f039e 0x293416e8bfb0606)))) (q (q (q (w 0x2b543338a13044a 0x32844b387590e5e 0x10ac0f6872506ea 0x2bf43ee8a670c22) (w 0x2b1c3ec8af70f9e 0x17325e8cc9f032a 0x326c5184bfb895e 0x31825e8c61117a2)) (q (w 0x2f4464d8a31066e 0x184456387dd14ce 0x28825e8cc9f032a 0x89451e83371936) (w 0x6543e28a570c22 0x280c64f8bd10f86 0x327c5e887c3032a 0x323437685e498c3))) (q (q (w 0x2404479885f1172 0x22d247fc8ff1206 0x179442e8ca1921a 0x1dec37586f3183e) (w 0x18bc21b83b511fe 0x199c5968a95134a 0x684200485d86ea 0x328e28d8a9491ff)) (q (w 0x84c42e8ca5954e 0x1c145018225147a 0x2b043978ab90e2e 0x2fa43988a210f82) (w 0x1f0c56287c514ae 0x65464f8bd10f72 0x1edc2d58aa690bb 0xc844d283ad01e6))))) (q (q (q (q (w 0x1dec3758c8d183e 0x2404479885f1206 0x255c589885310aa 0x199c1ba82dd10ba) (w 0x1cbc3988ab91442 0x28f45f487010e2e 0x295c6308a03044a 0x1f0c3e28ac1158a)) (q (w 0x327c5e887b90f82 0x214e0ca86130426 0x21562c583bd0f3d 0x1b6a42ec10b065d) (w 0x2725e8c6e1092a 0x2f243604be98542 0x318639887569793 0x1e3c3868279061d))) (q (q (w 0x1a343cd4c9f84fa 0x5140a38822994f 0x242e650890a9953 0x1e6c650c3090d8d) (w 0x32b647989109957 0x18f4657c7d90ea9 0x94c12b83ec9963 0x1cc41988a149967)) (q (w 0x1f743ab4cb58e0e 0x22e265cc731196f 0x32f63bd8cbb97c6 0x165c2874cbf8bda) (w 0x106c0e983aa9983 0xb9c6358c529987 0x33162c8850e98d7 0x13bc2894cc789da)))) (q (q (q (w 0x4645444cc98232 0x1b7c30786e29997 0xf4c2cc87b28c1f 0xe545768c64999b) (w 0xe1c1cb8264999f 0x334e2d087b299a3 0x180c3bd8b6f1181 0x230639085d90cce)) (q (w 0x95c174820f061d 0x14c02a833096df 0x335e0f9830c99ab 0x1ac266cc5770b95) (w 0x1a644114cdb8972 0x23cc46d4cdd8d2e 0x8ba66fc8c50d82 0x2f041978ce1853e))) (q (q (w 0x337c3014ce38e26 0x3396024813c99bf 0xcc41978cd519c1 0x3a2670c1130a26) (w 0x12409e813b039e 0xa7c117800f000e 0x2302673c331065e 0x337a460c75f0d1a)) (q (w 0x337e2ec868d0cce 0x38409f80250625 0x1e9437b832499d3 0x23cc46f891110c6) (w 0x1b02675c8c5118e 0x15945d24ced9622 0x33425d2c0d30702 0x33be20d841d079e)))))) (q (q (q (q (q (w 0xafc1328cd11865 0x1802619ccef0596 0x33ac3014cf18de6 0x140c625878099d7) (w 0x1c8421e86711897 0x22e647988b899e7 0x32aa656ccad1189 0xb2c1e54cab8ebe)) (q (w 0x231a67ac419083a 0x166c2e948c791be 0x33e60898bd899ef 0x165c2e94ce199c2) (w 0x15bc2ea4cfb89ae 0x15ac2e74cfd89b6 0x12f43594cff8b22 0x8ba680c5d30dbe))) (q (q (w 0xcbc0f68297021e 0x22c6084d03865a 0x60c0a281430112 0x1dea044c1a302fe) (w 0x1a2c3d74d058cce 0x10dc3338cbe9a0f 0x17b465d8780997f 0x144c30883309a13)) (q (w 0x22ea686c1131a17 0x8c09c48bb91be 0x1cbc3ac48df827a 0x1d6a688c6391a1f) (w 0x34563ec8d138c7a 0xc4c188835304fd 0x345e06f830c84ff 0x99268cc2970835)))) (q (q (q (w 0x10741e483cf0596 0x8a41964d1b8832 0x23c65f188f09a3b 0xf241324be38efa) (w 0x34860a783629a3f 0xc32691c3d30659 0x3332692c023004a 0x19e43c74ccd8f96)) (q (w 0x34a63c78aec9a4f 0xba45cac2991729 0xc5e20e8311062e 0x1de4695cb390d91) (w 0x1c0c388830e9a5b 0x1c0c38883129a5f 0x106c14e87b09a63 0x12542ea4d339616))) (q (q (w 0x1fee3fd80049a6b 0x58c0b280711951 0x164428a4d378346 0x106c15386de9a73) (w 0x1d7c6964d3b857e 0x34fe2cc85149a7b 0x22c65483831a6d 0x20ac0c1817f011a)) (q (w 0x1062045c1a31042 0x1fb2046c365075a 0x147455741838e02 0x8b419847ed8226) (w 0x35063a088549043 0x2cd26a1c35307d9 0xf8c5cf4b35877a 0x35162b2877c973f))))) (q (q (q (q (w 0xc4a6a3c25d0751 0x174a6a4c737041a 0xa8c1964d4b8986 0x2c0414f83309a9b) (w 0x2db43d14d4f85ce 0x9926a8c68d0806 0x180a6a9c76d1a9e 0x353c6a14d558bb2)) (q (w 0x31b41894d579602 0x35662cc851098db 0x356e00480070249 0x84c6aec3ad0665) (w 0x358634686c09abf 0x2cd266bc36519ad 0x2cd61bd85650e46 0x100c43cc87b10f1))) (q (q (w 0x100a6b2c9171ac7 0xa840ce4d67877a 0xcca6b4c3e10666 0x13443644d6b852e) (w 0x35be5cf8b009adb 0x181a6b8c4e10159 0x355a6b9c44f0bb2 0xb9c1888d4f111e)) (q (w 0x35ce3a28d72911f 0x2926bacc410f61 0x1c526bbc049009a 0xf2c20d4d79817a) (w 0x1441964d7b8392 0x32fe3918cbe9afb 0x1a343048cad0f45 0x23126bfc741089e)))) (q (q (q (w 0x134448c48c591e6 0x360e18c8cf89b03 0x9926c2c5790b9d 0xd26c3c3990712) (w 0x9741d54d898862 0xa7463b4d8b84a6 0x35ac20d4c779b0e 0xf441994d6b879e)) (q (w 0x199c63484029b1b 0x1d7c6b288549b1f 0x32fa6b2c741077a 0x21ec4164cbf8ebe) (w 0x364630687ae905b 0x25ca42ac75f10a9 0x260a6c9ca4b06f6 0x25ea6cacadf06f6))) (q (q (w 0x36665518d9786f6 0x1d7418f83ad0f65 0xef45d04d9b8dee 0x42c5ae4ba190aa) (w 0x10726cfc2e71b3b 0x17da1c8c3910596 0x1eca6d0c78d0e12 0x368e620826507be)) (q (w 0xc5c386865d0f1d 0xc5e1ca84190622 0x3696551843715a5 0x369e17382eb0249) (w 0xae0158281041d 0xaa140c04d17d1 0x198c3ba402b83d6 0x1ace32f86b28eeb)))))))) (q (q (q (q (q (q (q (w 0x1182357c65f0d5d 0x10bc2ee44618856 0x117e215845e8bbb 0x111a222c4290889) (w 0x10a422444478852 0x8c60f682308893 0x1ac2117c1ed045d 0x197434246b18cbe)) (q (w 0x1a1e32e86868d0b 0x842107c1eb041d 0x1cc4629421183d6 0x306e3988c1a97d3) (w 0x2e52061c3610185 0x197c66d436183d6 0x2c5606f8b14972b 0x19d233bc6550ced))) (q (q (w 0x79410c46758caa 0x86e0f2821a8433 0x1152220c4210881 0x78c0fc44558846) (w 0x1a6e32b869a83f3 0x2c4a0fdc1e303f5 0x46c5c74b138672 0x2f6e4f98bda971f)) (q (w 0x35ca642c1cb1909 0x1cfc5904cdb8c4a 0x36a639c879e9ae7 0x2fe25b5c74316d5) (w 0x3ec63a4bf98e86 0x36863998da098eb 0x327a42ac74110a9 0x9643414c9f873e)))) (q (q (q (w 0x2dbe1308b6e8d07 0x337a5d2c7251749 0x18844604cdf8c42 0x32fe3178cbe9183) (w 0x303a679c56319e5 0x1c846844c0f8e86 0x363e3908d8e9a13 0x3542209c41318ed)) (q (w 0x1d045d04c778e7e 0x35463148d7e9743 0x366a66ec65719b9 0xa6c5874d7f8dd6) (w 0x2c3e4a88c228537 0x3382611c74719d5 0x78c2fc4ce18632 0x1fde3fb80048bf3))) (q (q (w 0x123f7c7ef0009 0x1ffc00f40058fea 0x1fd640680b4803f 0x94205ac80f0169) (w 0x210c12847ff9082 0x9464238250901b 0xd4213bc84d04ed 0x21a41a8480f90ce)) (q (w 0xd4643583509083 0x11b2421c89108d9 0x225c2364847912a 0x11b644c846c909b) (w 0x1bfa2a1c8a50a85 0x239c37f486791ca 0x1bfe47486fe90d3 0x7a413c90d104d))))) (q (q (q (q (w 0x2404407401f9202 0x150e4808542901f 0x1fd2433c90110cd 0x23cc43447f591e6) (w 0x209643d882490d3 0xd4205ac87b0169 0x23e443f435190f6 0x1ffe47c87fe90d7)) (q (w 0x1fba418c8fb1061 0x23ec40647ef91f6 0x210e47d8842901b 0x20f2419c8eb1065) (w 0x23ac441483d91d6 0x20d646a883490f7 0x1243fc8d51195 0x2354128400591aa))) (q (q (w 0x211e46a884684a3 0x1fda441c8ab1109 0x22ac42647f79156 0x20e64368838909b) (w 0x6240ec86d1039 0x11dc00c486d9502 0x10b6216801888ef 0x62214c4290031)) (q (w 0x29fc00c4885938e 0x107e20f80189123 0x62215c42b0031 0x11c400c442f885e) (w 0x11f623e801888e3 0x6244ac9fd0031 0x29ac00c489794ee 0x229652880189133)))) (q (q (q (w 0x62455ca8d0031 0x2a1400c48cb9522 0x2396537801891ab 0x62473ca370031) (w 0x254400c48e994f6 0x23ce539801891d7 0x6247cca1b0031 0x25e400c48fb9252)) (q (w 0x5e00b84808033 0x1202006c00d0901 0x278c43640138026 0x17760f885dc8903) (w 0x2212061c1ef0185 0x2784448486d83c2 0x107e4e4841e910b 0x31aa217c1f1085d))) (q (q (w 0x26e444a48918e62 0x225e4ec8896912b 0x229244cc9cd1131 0x27bc45548a5938a) (w 0x232e4f988ca9157 0x239246ac9e711a9 0x270447348e593a2 0x23a64ee88e891cf)) (q (w 0x23ca475c94511d5 0x26f447c48f393aa 0x23ee49088fa91f3 0x327a00cc96d0031) (w 0x1cfc66f49018e6a 0x230639f88c0921b 0xa6a209c4090825 0x2514587429b801e)))))) (q (q (q (q (q (w 0x24a65da84069243 0x26324a8c3bd176d 0x30424bcc37306ea 0x83a4e2c2e105be) (w 0x271e1898c6d004a 0x3400980171511 0x1c8468249e395d2 0x286e112861893fb)) (q (w 0xc4251bc29905b1 0x1c343b88c6d0752 0x1d3c5c6830294a3 0xcba535c33b05ba) (w 0x2ecc2004a6f973e 0x29de1de8a738e9e 0x29ee15986671ad9 0x302c3d982a707d1))) (q (q (w 0x1a345124a7f8ed2 0x10dc5524a819456 0xed45264a8595aa 0xacc5db4a8d877a) (w 0xcfc5da8afe9523 0x2ece1018312961f 0x2ede39a8bb585ce 0x31ae552863115a9)) (q (w 0x327e4d386311341 0x337e3168633152d 0x33ae51f86311471 0x25c2528c70114a1) (w 0x10b2682c37506f6 0x2b4a6b6cbc10446 0x172a6cdc7190e36 0x36b62ce8dab89ae)))) (q (q (q (w 0x36be4d083b51471 0x36c656986311545 0xcdc16e8b5b1655 0x41444a4db3876a) (w 0x41447c4db5821e 0xacc4954db7821e 0x89430b4db9953e 0x106a6dec69d1b77)) (q (w 0x104e6c3841307ae 0x347a6dfcba30601 0x107420c82bd0592 0x37061e7841a9a3f) (w 0x347e68f8d87057a 0x2b2209c4130831 0xa940524dc38986 0xbc1874dc58532))) (q (q (w 0x9945b782e91b8f 0x107420c89010532 0xac0bb4317862e 0x1bcc3bc4b6f861a) (w 0x1c8445b8b1d0bce 0x1e4413e8b909b93 0x1da43d94b918f26 0xe5439a83169b97)) (q (w 0xb2415e8264862f 0x373607687f0857b 0x11b25dfc57b177d 0x144a6e7c4c70996) (w 0xba46904dd18e16 0x13bc08b80c49ba7 0x375606d814d05d6 0x375e42688cf0ced))))) (q (q (q (q (w 0x1a12172c2e5063d 0x1db43c84dd98936 0x9e613c820e9bb7 0x1e426eec68d1aa9) (w 0x5c4524ddf8936 0x232a6f0c00d0026 0x378e578800d0026 0x37962ec868d0c01)) (q (w 0x379e047807b0149 0x275a6f4c3c10f3d 0x37ae0f181e90bce 0x17926e6c0f11b99) (w 0x29d45458ded8cce 0x2baa210c421084e 0x37be32a865b0ef6 0x37226f8c75f13f9))) (q (q (w 0x14526e4c6670ab6 0x1d8c3be4df38b52 0x332e0908cca9beb 0xa3e14782910f39) (w 0xc426fbc11f0a25 0x1eec6054df985ce 0x37f63dd8dca9bf7 0x7b432f82a31825)) (q (w 0x38061b58df49bff 0x10601f80410c0d 0x1792370c69d0dc1 0xe546294e038bb2) (w 0x1d9c6d44e058e6a 0x1bec2f24e078762 0x382e1b284009c13 0x3836339826b0ef5)))) (q (q (q (w 0x3832707cc630ef5 0x225a60cc6731832 0x383600680170026 0x1ecc3db869d0fd1) (w 0xe544f78cce8fd3 0x384608f8334999f 0x3782709c5790a29 0x1c4c2884de194be)) (q (w 0x384e2258e129c2b 0x179270bc75d0f6d 0x1e7270cc6550cb2 0x1a8c6054e1b8ece) (w 0xe7c3408b689c3b 0x233c33a4e1f8e6a 0x21ec4494675909a 0x1a841148616919f))) (q (q (w 0x3400988e49c43 0x1e82711caaf002e 0x2db43d0c7a30dd6 0x1db43ca47a3880a) (w 0x389e08f89b09c4b 0x2daa714ccad0f41 0x2c64597831f0dee 0xafc5858d749c57)) (q (w 0x1e7a6bac7c90596 0x2c8c2874e2d965e 0x38c665d85e49c5f 0x1c8433884850ef2) (w 0x38d622585149c67 0xedc600cc01185d 0x302c1538da29c6f 0x83a6d1ce1f1b96))))))) (q (q (q (q (q (q (w 0x32cc3988c531122 0x2322107cb011aae 0x310c2004d5790ca 0x16042bd88929887) (w 0x2bc400b8de28af7 0x387e3a1879c9bc7 0x2d7271cc68b0f41 0x1ee45b44e3b823e)) (q (w 0xb2c15f82649c7b 0x7bc0f5830e9c7f 0x145c38786189c83 0x391645b85e49c87) (w 0x2352160c2c10151 0x391e57280170026 0x39264378b19063d 0x101a715c7431c55))) (q (q (w 0x31a61bc866f18d2 0x1772715c3b71c55 0x21bc20245dd8cc2 0x338a725c3b71c56) (w 0x142e18c850b17b2 0x1aba6e3cdc70621 0x372c6058e4d854e 0x1d7c5e784049c9f)) (q (w 0x3946277842c979f 0x21ca729c2e71c75 0x1f043a94e55918a 0x10d433885e49caf) (w 0x10c22a4e598e42 0xecc10a831c9cb7 0x85c1904e5d8e8e 0x21143fb8dcd1cbf)))) (q (q (q (w 0x128c3004e619092 0x840544e63894e 0x168c2874e658156 0x36f631f8dbc9ccf) (w 0x185a730c7471cc1 0x39a63cc861510a6 0x1182735c3750ef5 0x39be3068e6d8972)) (q (w 0x14c25b850d08bd 0x1dd61af87748a1b 0x2804738c51b13fd 0x1a343af8b3a9ce7) (w 0x65c152809a9ceb 0x50c3fa409b8332 0x1a343af8c9c8feb 0x1f3c2a04c9d8e7e))) (q (q (w 0x39e658e89fc9cef 0x2f2273dc7c30ead 0x3a25e4c6670ebe 0x39f609f813d1ab6) (w 0x2eb273fc5791b51 0x1f4c3c645c18b82 0x3a062968a0e975b 0x44c741c51b1401)) (q (w 0x36402488949d0b 0xcc44478ce9027a 0x3a1e17389b91416 0x1aa744c6790f19) (w 0x4e409e80e9001e 0xf4c2094e8b91be 0x3a3629689fe8827 0x3a4673b8e8f941e))))) (q (q (q (q (w 0xe246c38e3f1b81 0x1f3c3ab4e939a36 0x3a5e6858ce09d2b 0x3a6e5008e998226) (w 0x27d419b89f70a36 0x1d5c38287070e62 0x7644fc89ff0eb6 0x281274ec9ff1d02)) (q (w 0x35cc4fe8a071a22 0x21bc4388b2f163a 0x1d7c1de82b30806 0x1f0c3ec8a13141a) (w 0x27e41bd8e9d1d02 0x7644ca896f1246 0x6840e281cf03ae 0x3a767488a1113fe))) (q (q (w 0x2daa4e3c9c7027d 0x12c4fb85150af2 0x2804088813d1d0e 0x30bc47e8b2f0a36) (w 0x25bc44a837b0aca 0x37c06c80e10e46 0x284c3af89f507e2 0x22540838e829d0f)) (q (w 0x17dc5024e9f808e 0x1dea750c6650cce 0x13441598ea11a56 0x1f6430f8723141a) (w 0x248c1b287571936 0x349401280270e22 0x284c3af8ce900c6 0x1cc473d8e87027e)))) (q (q (q (w 0x4e409f8e9f13ea 0x27d43988e7b1d0e 0x18446648e829a57 0x12414f822f112a) (w 0x3a1e6da832f0662 0x1874502868b1791 0x1a346504e9f9a22 0x1d0474f8a071ae6)) (q (w 0xeb426882b31402 0x12c19989230a26 0xbbc44a804900ba 0x283474387110e26) (w 0x284c3ec861f0ebe 0x36d473d87570eb2 0x22e440485029d0f 0x20263c189031142))) (q (q (w 0x199c4b78e9f8aca 0x225450680d70c5e 0x339c02484371a2a 0x1c1c3978331140a) (w 0x4e409e80c71d0e 0x1c9417a89b91b6a 0x237a673cd2b06ea 0xcdc4fb8ce71d0a)) (q (w 0x27fc7468a0f1a56 0x339e74e8e911422 0x312e37986f91895 0x241428186f50f01) (w 0x179445e88bb1146 0x25bc1c08e9e9a57 0x2804088889501ba 0x2dc39889f50a36)))))) (q (q (q (q (q (w 0x4fc09e8757018e 0x27e474e86510fba 0x2834333872119ce 0x281421b8e911422) (w 0x228c2814db593fe 0x1e042f286f5117a 0x1d6a743c7211896 0x3a865078e9f8fba)) (q (w 0x25ba751c9f90a5a 0x27d42b2830d01be 0x1bcc0f982fb0ef2 0xd9439085e50bda) (w 0x3a9e08981389d4b 0x339c4ff8db51d45 0x3aa639787569b6b 0x339c4fc8eab8fba))) (q (q (w 0x36d64ff8db51d02 0x36d430f86331d41 0x339c4fc89ff141a 0x3a8634e8d749b6b) (w 0x27dc74f833b141d 0xd546ba8d030d9a 0xf3420c8c6513ea 0xafc3ef8e9d1c7e)) (q (w 0x26e467389f91d42 0x39bc3d742bf9416 0x1b362cc850f06ab 0x2dc0748e7d000e) (w 0x4fc09e87010e0a 0xcec5078e9f1cf6 0x319466889f713ea 0x106c20e83d307ae)))) (q (q (q (w 0x26e450582bf1712 0x27e46da87df1d3a 0x4347414b8999ce 0x3a0a6bac35307de) (w 0x362c06e88950222 0x2e2474889ff1aea 0x36d43ef841d0836 0x4f405b8ce713f2)) (q (w 0x1cc47428e9d027e 0x3a744ff813d0eae 0x339c4fc8db50fbe 0x30426bace8d141e) (w 0x13ac0fa8215042e 0x21844348ba5064a 0x22c450c8a116aa 0xf1416e896f0906))) (q (q (w 0x27d400d80dd001a 0x27dc3988895132a 0x1d5c088810d0b2e 0x151428d8a010226) (w 0x176421b85790a9e 0x28142e985d50e7e 0x345432186d7140e 0x28244fd89b71d3e)) (q (w 0xb4c491875f0fbe 0x26e45058e3f0696 0x3ac05b80c713f2 0x28444ff8e8f0e46) (w 0x284c6da8ce71d22 0x4f409f8d751712 0xcec4fa42d39d3a 0x2d5602584608daf))))) (q (q (q (q (w 0x2e2628885130b2e 0x38fc045834b1141 0x25bc69d8d0101a6 0x17542a7856f0936) (w 0x26dc505848309b6 0x1c8c4dc8a0913f6 0x176416e875f0f32 0x32450c3c5140e)) (q (w 0x2652608c461198a 0x33ec0868c111142 0x225400d80631246 0x2e240758047020e) (w 0x281421b8a0b0c9a 0x3a944fe48a193fe 0x304633388b7163a 0x2c22662c10d16c9))) (q (q (w 0x28344fb8c11121e 0x28443af8d151a1a 0x10dc3838e9f1d22 0x26544ff872f140a) (w 0x1f743ab8705198a 0x39c45008ce713f2 0x338445089f69823 0x3a747488a111822)) (q (w 0x1c1c3828e9f05a6 0x1d5c39889f50e5e 0x280467389f90fba 0x18c27148a19ce2) (w 0x41c23088951a2a 0x14440298493095e 0x1c142e7850f0ba6 0x1cfc5034d018eae)))) (q (q (q (w 0x34042bc8c111142 0x339c4fc8e9d0fba 0x22867388a0105a6 0x3a0236bc6d713ed) (w 0x1b8a450c9ff1142 0x187c751467b8cf6 0x228667389ff1142 0xf4c1eb8c650dad)) (q (w 0x26e4505841b083a 0x30463978e7a8daf 0x38ba632c0d312dd 0x138c686c4af0966) (w 0x124c36b82bf0146 0x34042e985cf141e 0x1f2c7388a010b32 0x27e474e88a11426))) (q (q (w 0xc1a051c2d319ce 0x1d5a15fc1f310b6 0x2c7c2df42d38f8a 0x199c71887828daf) (w 0x1792450c72906ea 0x44c2884b1f8cca 0x28143168a0c99cf 0x1d7c60a890e9a03)) (q (w 0x35d62948a02982b 0x3a4a209c7bf0825 0x18c09f47d58faa 0x1cb43e887569b6b) (w 0x38c65ff8a029c5f 0x14a450740a38146 0x1cb43e687569cfb 0x3a4e2938a029d0b))))))))) (q (q (q (q (q (q (q (q (w 0x3a760898bc10a25 0x3a8628884b708c1 0x1aba751c7c10eb5 0x1b22752c4b90c1a) (w 0x34cc6684ead89a6 0x1ff403a4d33872e 0x3a8675085128ffb 0x42409e4eaf89de)) (q (w 0x180202ec05d0382 0x1e82226c68f089a 0xef42c28eb18d1a 0x202e419880a9d67) (w 0x3ad64ff862b140d 0x3ade0708d250275 0x4fa75cccbb0f05 0x283275dc139008e))) (q (q (w 0x17c275eca070c4e 0x225275fc67d0416 0x185a760c0d701ba 0x2172761c615032a) (w 0x176c2f84ec587c2 0x24c14b80a49d8f 0x35361538d4c9d93 0x35f61738d7d1601)) (q (w 0x8ba765c4bd0d5d 0x18e43aa4ecd80a2 0x329e39f8ca69d9f 0x3b462ec87211bd9) (w 0x329c184c3090d7d 0x1f143d94ed38d1a 0x6740de815a9dab 0x14c4507419f833e)))) (q (q (q (w 0x3b5e2988946837b 0x1d7c2b283811665 0x14bc4a34b338e56 0x28e4ff80a31db3) (w 0x27fa76dccad0f39 0x3b7e4a38edd8a5e 0x347a770c1d319b1 0xe7462d4d1f83b6)) (q (w 0xef42c58d5098b7 0x176431085e69dc7 0x7940f3831c9dcb 0x3ba658c88ec9dcf) (w 0x3bae0ec87dd0b9d 0x1182776c067100d 0x149c5344eef8c82 0x3bce19e84049de3))) (q (q (w 0x1e7277ac64913f5 0x23f41ff8c47988e 0x219c4718871121e 0x109416e833706ea) (w 0x3bde1db875f084e 0x2a1c77cc52d14d1 0x3bf634e87ae9df7 0x2c925fdc59717f5)) (q (w 0x16743da4eff8102 0x3c0e1bd8c2e9e03 0xc0a782c4b50339 0x70c09c4f0781a6) (w 0x3c2e354861c9e13 0x22fa786c4d90ba5 0x12dc2894f0f90b6 0x21441814f118a22))))) (q (q (q (q (w 0x242c2f24f1391c6 0x3c5e19c831e9e2b 0x4d278cc2dd01de 0x100278dc1c100d2) (w 0x31c09c4f1d9c92 0x3c8639883109e3f 0x1d6a791c75f16d5 0x32b43004f258f86)) (q (w 0x109c211868d1ae6 0x3ca632089fa9e4f 0x1082795ca790eb2 0x27f2796ca750e42) (w 0x3bd43ad4f2f86ea 0x29b428d8a689deb 0x29e2799c5991e63 0xf1478c4f299e52))) (q (q (w 0x18043ae8d069e33 0x10942118bbb11c6 0x191c4fd4d07884e 0x143c02985109e6b) (w 0x3ce62938a709e6f 0x47422cc4590a29 0x8ac25e86b09e77 0x1d62115c6190c2a)) (q (w 0x32bc1154f3d8e06 0x34fc28985150e0a 0x8ae22e861900a2 0x144a79fc6790be1) (w 0x2c4435f4f4180a2 0x3bda7a1c5e51623 0x6fc2e74ef78e4a 0x3d1e321875a9e8b)))) (q (q (q (w 0x3d263d78e4d0f65 0xb7439283370605 0x3d361b983029e97 0x3cda744c7331d11) (w 0x34d43c94f4f8e16 0x1f5c0ec85ce9a6b 0x3d4e16e83029ea3 0xed47aac1a70801)) (q (w 0xbac27780c49eaf 0x172a7acc10701b2 0x23b43a74f5b8b32 0x3d7e14c86de9ebb) (w 0x165c22cc11108b1 0x3d8e2ed85f49ec3 0x349a5e1c5911785 0xedc1ff4d278e66))) (q (q (w 0x164c3b7854c9ecb 0x3da60848b429ecf 0x3bda7b5c1d90ba5 0x2a0c5278ef78e86) (w 0x1f643ee8a8f1516 0x31127b6c7c30f9e 0x6fc2e64c4586f2 0x1d5c5434f6f8ade)) (q (w 0x3ccc6834f719df2 0x108c3a38de5151e 0xb747948a751776 0x1c5c398872f1432) (w 0x3be45438a351ee2 0xedc18f4d078c3e 0x2a1c683875a9e67 0x1d6c5434d079df2)))))) (q (q (q (q (q (w 0x188453a4f719df2 0x1c5c396872f0842 0xacc26886c68843 0x2a1c21087569ee7) (w 0x3ca468388b51df2 0x108677c8a871ee2 0x2a1c2108ef51505 0xa1c34344219df2)) (q (w 0x341e30f87588d0f 0x2a2c3af8a831e4e 0xedc3988f2b0e62 0x2a3c5278a190e86) (w 0x1f3c3ec87dd1eda 0x2a1c51a84210f86 0x13b479b44219df2 0x3bd6324875a946b))) (q (q (w 0x19043ac4ef98fb2 0x3ca67968a8a9e4f 0x108653484211e71 0x1d62795c3750601) (w 0x1c8475c4f2d8c8e 0x1f40564f398cce 0x1c8c60044df89be 0x368e3dd8da29edb)) (q (w 0x107a7b8c1b10801 0x143a20fc06100ce 0x13b42884f7588c2 0x3de62968a869eef) (w 0xcc27bdca691a1e 0x8945c44f7d85de 0x107c17784ef0662 0x107e4fd84210226)))) (q (q (q (w 0x3dea7bfc1cf0271 0x3cd65348f791e6a 0x1d5a7bcc7d316f5 0x1d527bdc72d0f72) (w 0x4f27c0c72d0f9a 0x12410785150312 0x8bc3ed87c119aa 0xa7c19381130c9a)) (q (w 0x171c20f813c9f07 0x29c438285110eb6 0x107e21081131de2 0x335420f8eef1d2d) (w 0x1c1c28885130b2e 0x44c7788a710e0a 0x37c447441f8842 0xdd41bd8a1912ee))) (q (q (w 0x3ca445d890513fa 0x2a3c5418a4f0ebe 0x39ec3ec87dd0c3e 0x44c20f87570eb2) (w 0x3cd453a8a7d1392 0x3bc45388e771516 0x107e77d8f310842 0x4ea527c2250661)) (q (w 0x1e4a53ac0270062 0x12c74e4e9786a6 0x18f47c04ef18092 0xb9c39b83129df7) (w 0x3cc62cc87ae9e53 0x3ca270ec59d1c39 0x146c55a4f29840a 0xf7c6e94f359546))))) (q (q (q (q (w 0x144422e8e509ba7 0xa743584e518a2a 0x814174830e853b 0x2dce15b8b729f0b) (w 0x3e1e247853d08d9 0x11327c4c69d0c35 0x6ac48e444d8c52 0x6d46024f8b836e)) (q (w 0x9941c78e24980b 0x32c06a87fa9c4b 0x4c00b88ea9f1b 0x2e27c7c95f001a) (w 0x13b45e140b9816e 0xd740ad4bc38ad2 0x18ac3198ada82b7 0xa1c1a982649f23))) (q (q (w 0x391a7c9c7910f1a 0x3e1a723cae5001a 0xc0c3bd801d0ff6 0x90a7cac3010efa) (w 0xc0a7cbc02f0046 0x13b473349c5938a 0x3e660ad81969ccf 0x2f9e3af838117cd)) (q (w 0x14527cdc0e118d9 0x9cc3c14f9d8226 0xaa425f86ae9f3f 0xdfc7cf83009f43) (w 0xe9a7cfcb1d172e 0x3caa7d1c25304ba 0x26fa795c1e303ce 0x44c4c88fa59862)))) (q (q (q (w 0x3e9e0f381e5021a 0x3ea64368067136d 0x30c47d5c9bf020a 0x3eb602381e703ca) (w 0x26447d7c1031f51 0x4e409f80471f5a 0x3ea409f4fad839a 0x3ec60e181030212)) (q (w 0xb9c436841519d1 0x26fc08781051bf2 0x7947d889911862 0x3eb44b58c031376) (w 0x3ec60f181e70ebe 0x103c4c88b011f49 0x1cc47d881390386 0x3eb44b58c031376))) (q (q (w 0x27c44e989ed0ebe 0x7943e287dd0fa2 0x223a7d2c1e303ce 0x3eb64ef81e10e62) (w 0x1c941ba8c3b1e55 0x30c44df8fad1376 0x79c0f281ab077a 0x25aa61dc7991386)) (q (w 0x3eb40dc89bb1806 0x300e0f181e70272 0x1444272872310cd 0x303c2bc857d139e) (w 0x1d0c5fc83b710be 0x79c0f28c03137e 0x1d7c3cc89c303d2 0x26ea601cc3b1322))))))) (q (q (q (q (q (q (w 0xdcc1d689bf1602 0x2194203840517f2 0x30ee0f381e510f2 0x26da7d6c5211395) (w 0x3ec6159891f00d2 0x1840338eaf10d9 0x3ed64db8fb38c82 0x31c09d872d0eb2)) (q (w 0x3ee67d689ce9f6f 0x3e9460189ed1f6e 0x191c4db4c03818e 0xdd45d18f2a9f6f) (w 0x1d6464d87171376 0x3eb47da89ce9747 0x31c09c81a11746 0x3e944e18fb113da))) (q (q (w 0x1ee43e089e5018e 0x31c09d8c0313e2 0x275c68889da9747 0x242448b89fd1ae6) (w 0x26441bd8c3b077a 0x6840e781c512d6 0x1d7c09d81391f62 0x1f0c4f289ed13e2)) (q (w 0x2e8c4e987d90f9e 0x2e8e0638fa51386 0xedc58c886f07fd 0x300e0f381e517f2) (w 0x273c4c88ee31395 0x30ee0f281130216 0xedc43289171ae5 0x276c61d89bf17f2)))) (q (q (q (w 0x30ee0f381e51a22 0x26ec771c6411935 0x276c6018375136e 0x1f0c4f881e5121a) (w 0x247a601c7d913ca 0x21b45d081a900c6 0x42c08289cf1322 0x275c60189bf0226)) (q (w 0x27944f8875f1876 0x300e02387d90f86 0x26440858c2b137d 0x30ee0238fae9857) (w 0x205663a83b51029 0x6ac02381e51f56 0x3ea27d5cc3b1322 0x274c7d589cf020e))) (q (q (w 0x26fa601c0471806 0x392c7d4c9cf0226 0x274c2c281ab1f56 0x27b43dc87cf13e2) (w 0x3ac61d89911806 0xdd460d89ba9807 0x21e44368401004a 0x35044df8917020a)) (q (w 0x7940d583bd1862 0x273c3af804703ce 0x273c2be8c2b1f4e 0x274c4f8875f1f4e) (w 0x1f343ec87c113da 0x7946018fb113ca 0x15f67d289c303ce 0x4fa601c7251e55))))) (q (q (q (q (w 0x273c28c89d3038a 0x247a615c57d021a 0x25ac4f281cb0566 0x10044f683730f9a) (w 0x2e5c4378c03080a 0xed418d885f1632 0x276a61dc1a103ca 0x79432089cb1aa2)) (q (w 0x27942c283bd136e 0x1f343ac89f113a6 0x350639687b90f9e 0x15843c186bd0b7d) (w 0xacc48f81cb12d6 0x1f044e989e50afe 0x215420389f10f86 0x2cbc45888711212))) (q (q (w 0x214442c8b9710b6 0x27b4601872506ea 0x26fc08989cf1a82 0x15f409f81a11876) (w 0x270c0758c2b1322 0x2c0c4db457f9f4a 0x21b45ef8b0386ca 0x44c0888107137e)) (q (w 0x274c0d58d41139e 0x7943dc87cf13e2 0x26447d289c303ce 0x30ee2bf89bb1856) (w 0x2c644378b030801 0x26fc43683b50636 0x7940898111020e 0x26440758fa51386)))) (q (q (q (w 0xc6e2bf89bb1856 0x10040e5837b12d5 0x2c64159886f123e 0x7941da8c75102a) (w 0x80c4db48158342 0x43c0828c1b10da 0x3c8240ac815137e 0x245c17388791c16)) (q (w 0xef46188855137e 0x20544f287c113e2 0x79c0f2831b139e 0x30ac4c88fa51386) (w 0x30ec4f6857f1376 0x2e847d4431b8342 0x247c1bd82b317e2 0x75c4f289f112d6))) (q (q (w 0x274c3ec87c3039e 0x79c0f281a10636 0x26440758fa51386 0x4fc61d89ed1856) (w 0xc6e0638ba30afa 0x21b22bec8d30d35 0x304c4488311016e 0x2c046be832d043a)) (q (w 0x1cc417389df03c2 0x20567cb8bb68aff 0x250c4e785251395 0x274a292c10f0242) (w 0x273c4a185231cee 0x14944368119020a 0x3846a44815902a 0xa6440a89b6923f)))))) (q (q (q (q (q (w 0x21b240acd4f053e 0xb9c18880b70a4a 0x205460988910e62 0x35e2292c1e113be) (w 0x99443685dd06be 0x7840fe8223044a 0x26dc39882e713be 0xc4444885250662)) (q (w 0x277c40a8c13061e 0x1496173873103c2 0x26da581c68d13b5 0x304c1878525040a) (w 0xb9c4ef81e1102a 0x15fc4db45258e62 0x14bc4e545258a4a 0x205646089da8aff))) (q (q (w 0x181a5d0c641136d 0x7a40f28745089e 0x33546b6850a9747 0x14542888e5101b2) (w 0x35bc3d58c6d1f36 0x277c0f081131602 0x15fc4a1873105ce 0x274a5dbcfb918c2)) (q (w 0x2ede3988bb71cf6 0x2fc64c883ad10b9 0x231c48988550f3a 0x7a40f2868d0c06) (w 0x2c02615c7410ebe 0x231c089891318ae 0x1a346158603139e 0x27945d089db0e7e)))) (q (q (q (w 0x1d5c30f89c30fb2 0x7a40f28c9b1972 0x15fc4a1873105ce 0x27b45db89f10ebe) (w 0x16145f84c2b8a4a 0x231c4898ca70f3a 0x7a40f2868d0c06 0x10dc2f44bf18e7e)) (q (w 0x7a40f188b71863 0x3a747c18b009877 0x273c22587570226 0x30ec4618ba30c0e) (w 0x190c4eb89cb0e42 0x187c5f889e50c92 0x1cc417381e903ca 0x27b43af857f1286))) (q (q (w 0x1cfc61589d30a4a 0x1d645db89f113b6 0x15843bc46438e62 0x22ec58a890512d6) (w 0x199c3ab8deb0fca 0x18e44f289d70e42 0x190c64d861f0c7a 0x27c43af8c2b13a6)) (q (w 0x27b42bf8943176e 0x149617387310a4a 0x199c6f58cbb0ef1 0x44c289464393ae) (w 0x2ede29689ca962b 0x14962928bf193d2 0x30c2615c68d0c05 0x2e0261dc1e903c6))))) (q (q (q (q (w 0x6945394c578242 0x16647ce4c7586f6 0x88c08783309a83 0x35b60d28a769aa3) (w 0x21b26bcc7050189 0x922436c0d901c2 0x1002705c2030046 0x75c0554e4b834a)) (q (w 0x3bc409e4f2b89c2 0x2edc74a89e89f07 0x2c647ae4bb78e6a 0x187c5d189ca9d2b) (w 0x272c61d89d69747 0x1c4c1894c3b8c8e 0x3ec5a189909ebb 0x21b409c4fa581d6))) (q (q (w 0x3e944c88061038a 0x14944df80eb01f6 0x15b4342878e90db 0x3e9e0e184189f4b) (w 0x272a714ce290c05 0x3eae4e98fa98a4e 0x3b8c4ed4bb7976e 0x26dc29289bf0e8e)) (q (w 0x3ebe606879c9f5b 0x7943af8bf9076e 0x27b429289bf03ce 0x13345884fb1976e) (w 0x1c8433389cb0bce 0x27b40f481e313ae 0x2c463988f2d176e 0x279472bc6491cad)))) (q (q (q (w 0x2c4639889b71622 0x341a7dac499088d 0x2c465888fbb8e62 0x26443bd85ab1c2d) (w 0x1b241d683b507ea 0x219446c89051dce 0x179c45f88b71176 0x275c26687210cce)) (q (w 0x7a40f186471396 0x2edc4f68525137e 0x2c443458fbb1f5a 0x26da4c8c9b71936) (w 0x1f043aa8b118c92 0x274c398899113ca 0x1f924c8c7311cf6 0x1cc43ab87591622))) (q (q (w 0x26441f885b3176e 0x2e8458189e49c2f 0x274c3ab87590fb2 0x26444f88fb11c2e) (w 0x1e0a4c8cfad0e62 0x133436483fb0ab6 0x1a344f88e7b13a6 0x2eec46c89050c06)) (q (w 0x179c45a88b71176 0x275c4ed87210cce 0x1924323864113ca 0x26dc4e587590c3e) (w 0x7a40f181e51322 0x3eb43988bb713da 0x275c39086429323 0x2c0e2bc8ca68c87)))))))) (q (q (q (q (q (q (q (w 0x270c7d48cb713a5 0x238a4c8c7311322 0x385e0f481e709ce 0x22d42f3861f0ea9) (w 0x78c39086671c2e 0x3edc74f4e1783d2 0x1d7c73d89f09dcf 0x27b477389d71c2e)) (q (w 0x273c7d68731176e 0x106a5dbc7dd1322 0x2c4474f4e1783b2 0x26da5dbcbb713ca) (w 0x27c41db832510da 0x26fc0f381e51cf6 0x273c7d687310a4a 0x21b65db89c31322))) (q (q (w 0x250c079833d0641 0x26fc0f381e510da 0x26444e78fad0a4a 0x276a079cbb71386) (w 0x1d52292cba11746 0x14943ac486d8f86 0x1cc40798863118e 0x3ee2079c991139e)) (q (w 0x3ce07989d31322 0x14960f481e51855 0x71408688df1ca1 0x3ce0798bf09323) (w 0x37aa4f4c52d13d1 0x3e125d0c9d70cce 0x117a5d1c737070a 0x300a5dbc6170972)))) (q (q (q (w 0x2fc607989bb0686 0x3cc4dd87251741 0x30ae34e8e689743 0x27f26f5c51b1395) (w 0x27943af88e311fa 0x79c3e187d913e2 0x3cc4dd872503d2 0x3b9c1ba89c29dcf)) (q (w 0x3b9e07989bb0fba 0x31bc182831b1285 0x26ec39581e303ce 0x12c42ea431b81e6) (w 0x3ea61de84009f0b 0x39a213ec27d0d09 0x18f434e87550e06 0x18bc4e54fad8f82))) (q (q (w 0x30ae31e8c2a9f63 0x1d6a7dbcb111d45 0x8942304b119622 0x14442898331096e) (w 0x26dc4a18c570226 0x216c6108bf1137e 0x156c3be890910ca 0x1d7c58887d913a6)) (q (w 0x27b41ba8fb713e2 0x1c1438387170e5a 0x273c07989bb03ca 0x19243ac4b119bd6) (w 0x3bd2588c9b71622 0x2c444e18bf18fb6 0x1c143838ce09623 0x2c4658889b699c3))))) (q (q (q (q (w 0x1bac4e98ee70eb5 0x17ac3bd855b09f2 0x27b433383750f06 0x1d64397872d13ae) (w 0x2c444f281e903c6 0x22ec07989bb0e56 0x7a642d890910ae 0x26ec395861f1875)) (q (w 0x26dc0f484f981e6 0x27c20f4c8571176 0x1eac1128375102a 0x31e4288833113da) (w 0x199c68789d6902b 0x274c3af855b0ef2 0x1f443ee89f113da 0x279427c875b0f8a))) (q (q (w 0x3cc4dd872b1622 0x216c48488571176 0x7a64db81e91386 0x3eaa61dc5791c29) (w 0x1cfc2924ee78fba 0xdd44f68f7b13e2 0x276c0638bbb060e 0x19047d9813b116a)) (q (w 0x250c4db811309f2 0x270c19b8343137e 0x78c0f3831b1dce 0x2c444f28deb139e) (w 0x7a407989bb0e56 0xd0c63744f98c3e 0x14960f480f31376 0x4ea637c4f90a81)))) (q (q (q (w 0x26fc06381131f66 0xdd419b8307136e 0x250c63789ed1806 0x273c0f181e70a4a) (w 0x3cc4dd872b1bd6 0x90420e4c0383d2 0x31c4f8813f1a66 0x7840f38307197e)) (q (w 0x734380872b13be 0x272c21b8ba512d6 0x2e8445e88a313ae 0x279427c87570e5e) (w 0x78c0f4861f1622 0x3cc4dd8e2f13da 0x27c20f3cc031386 0xab45b9890d079a))) (q (q (w 0x79c1b2841d0832 0x10dc5d2896b039a 0x79432089cb13b6 0x26ec0f189df03c2) (w 0x228c4eb81e901e6 0x1d5c3978ba1117a 0x187c58889e509f2 0x300c4e18e2f13da)) (q (w 0x15fc4a141e1936e 0x3ec432141e183c2 0x156c4eb89f10ebe 0x27b44e9872f0f8a) (w 0x38bc74f87590eb6 0x78e0f08b1113ca 0x1cb4089881513ad 0x26dc38287070e5e)))))) (q (q (q (q (q (w 0xc6c19b8759137e 0x279407989bb03ca 0x250c0f081e91622 0x273c0f189c30a4a) (w 0x3ce0f0875b1bd6 0x27a20f0c067027d 0x111a079c9cb01e6 0x136c37140338066)) (q (w 0x15b469a41e38cfe 0x79e71a860683cb 0x7a60eb84e10ba5 0x253a18dc6270e9d) (w 0x1cb471e43cd883e 0x13e63e38dac883f 0x3e1a292c73718b5 0x18846f2457f8caa))) (q (q (w 0x20563178a7a8c87 0x3aba4a1c76914a1 0xcf47ab494f801e 0x26de3928be692d7) (w 0x29aa14dc4790535 0x19546eb49bb8e7a 0x270e2438e32937f 0x347a373c6e71895)) (q (w 0x1ce453b49cb8fae 0x274e39e8b0e939f 0x383a4a8c73912a1 0x9a460c49d78e42) (w 0x277e1588c6893b7 0x26ea321c73f0c85 0x1c844ed49bb8e3e 0x279639f8e2893b7)))) (q (q (q (w 0x27a62a8855908d9 0x1c04354859d0f5d 0x27c63de8c0a93db 0xca528c5dd0e29) (w 0x19243aa4a6b892e 0xc1478785e894ef 0x191c1224a7b8e52 0x2c4662e8602961f)) (q (w 0x2e862ec844f0c01 0x1e4a5d2cacd1c19 0x7a25f3c681073e 0xe410c4c038b32) (w 0x44408388ca8073 0x312e774831e9833 0x316e007800701d1 0x36d262ec6690bc9))) (q (q (w 0x36409c4c6981c2 0x1cf45264c6f820e 0x18c454f4d1f8e72 0x3b92699ccdf159e) (w 0x133c54f4d359d72 0x1c1c52744cf89a6 0x16f616e85bc9b5b 0x4c006801711f5)) (q (w 0x3e142e74db5926a 0x37963dc8c0a9baf 0x1b1a6f5c5710f29 0x334a706c28d052a) (w 0x39241ff43d987b2 0x383e1db874305ba 0xc7c18e803f01fd 0x11c02585149c53))))) (q (q (q (q (w 0x2d1e5a3874e9c67 0x38f639c833b1612 0x242cd81171ca1 0x32843d04e49802a) (w 0x242443c83fe9943 0x1e5e16f87969d5f 0x3ae626e84d90019 0x32a2044c0f30111)) (q (w 0x3cc0454ca981e6 0x34de0798d368117 0x1faa66ec0f319b9 0x3cc00247eb81e6) (w 0x1fbe07987ee800b 0x1fc23fdc0f30ff5 0x3cc3fb47f181e6 0x212607988488fef))) (q (q (w 0x2112425c0f31095 0x3cc3ff484581e6 0x2036079880c8fff 0x208a128c0f304a1) (w 0x3cc6e6482381e6 0x39860798e609b9b 0x3e524e2c0f31389 0x3cc7c64ee781e6)) (q (w 0x3ba62a285ac81e7 0x31ca77ac3bd1ea9 0x27a42df4c738de2 0xac435d86931096) (w 0x2a82787c2910cae 0x191c5644f558a4e 0x1cb43f24f578c82 0x17947ab875b0eb2)))) (q (q (q (w 0x1adc2df88230916 0x1ae475986bb0d26 0x1e641f886b50562 0x2efc32b81ab0b66) (w 0x1e7c3b386f30dca 0x16141de87a10522 0x1cb47618ade8917 0x2fb235dc7590e06)) (q (w 0x3e1e3ac8f858e5a 0x19247c6c527153d 0x122e2458f959f0e 0x22c443884031eaa) (w 0x215c42c8b971176 0xef42c28b070356 0x3c3c7c64857879a 0xf343cf87670356))) (q (q (w 0x3c3e2c283bd0f42 0x2a6441184350bc9 0x3acc34986b71eae 0x1bcc3728bbf0cae) (w 0x1e84148879f0ece 0x190430f8585077a 0x3c3c45788b71f1a 0x2c1c7c383cd0c92)) (q (w 0xc1c13483bd0b0a 0xd141a180a310ae 0x1b9463981ab187a 0x10d61de85850f3e) (w 0x2bd2457cc770d75 0x10f42814f579636 0x7d4425882313d2 0x3d5c3e68d0f15a6))))))) (q (q (q (q (q (q (w 0x1d6c35d86970d32 0x1e8432b868b161a 0xf343b38bbf160e 0x1e7c3728c3d0686) (w 0x100c438889f18e6 0x2c1c3d0868b115e 0x2a7c63b8a988d77 0x1aec32486410a4e)) (q (w 0x28c42b8307086a 0x6ac61e83450686 0x16143cf86e518e6 0x30f41a28f55077a) (w 0x1614639879f0dca 0x2a2221ac3bd0356 0x86a35dc0d701ba 0x3d5241fc7f7107e))) (q (q (w 0x2d8418048578a52 0x60244fc3431dea 0x52401ec17f007a 0x1fdc424418181e6) (w 0x3a143238ace915f 0x27a65ff872d0eb2 0x2ce05880b302fd 0x1a640fd86350bc9)) (q (w 0x7d44f44635849e 0x21fc31a8250961b 0xf40a4881b106a 0x233431a48358cae) (w 0x1fc43fb8845106e 0x132c2448b0d106a 0x18d63a586570b0a 0x18d4236881d0301)))) (q (q (q (w 0x13fc06985bf094e 0x195c5f6852709fa 0x1d9c00e86f30dca 0x1e845838bbf0f3e) (w 0x16140d588270166 0x22c406783cd077a 0x21bc4388877116e 0xef40d582fd0802)) (q (w 0x2fb20c0c857086a 0x122417ec5eb13d2 0x16fc6e784a7108e 0x13f427f881b103a) (w 0x129e1e686570292 0x1614059803d01a6 0x5fa31ac8771162 0x129c40881018202))) (q (q (w 0x34c28c80d50fde 0x1e8443b88b10c6a 0x1d9c3798bbf160e 0xcdc44f83cd10ae) (w 0x1e7c3728181191e 0x6ac21a80b318e6 0x4020bfc3bd0b0a 0x1fbc40c88110292)) (q (w 0xbf2080c3cd0fe2 0x206c128826d0562 0x354080803d0292 0x2cc28c84ff01a6) (w 0x5fc20182910356 0x2efc58387a10cae 0x227c42b87670de6 0x1b940c08c8f066e))))) (q (q (q (q (w 0x10d44138c730f3e 0xf61de85850356 0x100c7ca86b51e1d 0x22fc45e88791162) (w 0xef42c28b070356 0x22b424584028167 0x28c059803d10de 0x60444f83cd191e)) (q (w 0x1b945838c730356 0x215c1de85850f3e 0x2ce6d68f26807b 0x33c61e41018226) (w 0x18ec30b41498686 0x3b0a0bfc5db044a 0x94632081819e7a 0x94417ec5271531))) (q (q (w 0xf439f87391eaa 0xef42c287a10d16 0x1a4121403d97fe 0x16fc280830684a3) (w 0x17a440686bd05be 0x8640f9883b0bce 0x355410980430486 0xabc158868d00d2)) (q (w 0x1cfc39485d90c86 0x2a6454b8a9f1b72 0x216c2c285271536 0x2444462890f116e) (w 0x100c15689151162 0x1904324861f066e 0x21e420080a30c8e 0x6ac1de803d122e)))) (q (q (q (w 0x21e4200834317ee 0x6ac1de803d122e 0x1c5c6178f84886b 0x156c7c2448b8eb2) (w 0x2c7421a848b0eb2 0x1b7221ac03d121e 0x10d47aa448b8d66 0x245c43c8401068a)) (q (w 0xf60d583bd007a 0x279221ac2131bb9 0x129e2ec868d0c42 0x72c31ac0690279) (w 0x211441e82188d7b 0x1fbe2668ca08dbb 0x343a408c4cd0d8d 0x18409e481b8c8e))) (q (q (w 0x3400988f2903b 0x11b2413cabf002e 0x3ebc60e47fb8ff6 0x20d610a86990786) (w 0x20de27781190a21 0x21de12580250489 0x254a43fc70d1799 0x2b8244fc9611b02)) (q (w 0x175245ec7390e76 0x7b462a48cd83b2 0x4447198136922b 0x1c4c089832e93d3) (w 0x39442308514961b 0xc0c00e85f8977f 0x1e405245f98602 0x1afa5e6c063057a)))))) (q (q (q (q (q (w 0x2cbc349879b094a 0x129647a88dd11da 0x3156129825d0749 0x3606113845d0c31) (w 0x30926dcc2910d35 0x3096199832f043a 0x2e5c2b280d318f9 0x2e7c3db4c7d963a)) (q (w 0x21614480849b9f 0xed418f8b7115fd 0x1cac1b98f068513 0x38ce2968a929bbb) (w 0x14b454e4f0f8a3a 0x9c018813e9eaf 0x19045054f85888e 0x3e56206875b1f0f))) (q (q (w 0x3e567ca852d15d1 0x3eae57282cf1415 0x17c27cacf951539 0x197423a85ef0066) (w 0xf4c5784faf8cc2 0x14a44134fb1948a 0x3ede2998a9c9f67 0x282a7dcc2391415)) (q (w 0x3eee070830d0406 0xb9c7dec1130661 0x3f062068c609f7f 0x44409e80611415) (w 0x14747118c6f0902 0x11d47dd8fc115d2 0x1024205847f08f6 0x3a5674a831e9f77)))) (q (q (q (w 0x4fa7e0c4610a25 0x282a7e1c13d016e 0x146c54e4fc58482 0x4447e4caaf1f8f) (w 0x3f1409e8fc30902 0x3d5c574875b0816 0x44c7e44481881a 0x3f16205848111be)) (q (w 0xe042b286671a55 0x1cb43c74d2b8e56 0x17646958aed1f97 0x191c54e8ba5086e) (w 0x11fc23d84750cc6 0x3a527e6c61f0cba 0x1cac7e68ae90676 0x31c01782490c3e))) (q (q (w 0x19c5728987027e 0x10341d682cf1dda 0x102c46f80eb0812 0x1204003825f0462) (w 0x1d1c7dd8a2905ba 0x3e5456c8fc5148a 0x189c7d5440b9416 0x2c863af8b208903)) (q (w 0x11fc20585311f1d 0x2f2274ac47508f6 0x166455f4fbb8d1a 0x3e3c28f852b1c46) (w 0x3d2423a847f0816 0x10347ca866315e2 0xeb41568fbb08f6 0x102e35a8f9515b2))))) (q (q (q (q (w 0x3ec63a3873f1f61 0x3f1632e86631f95 0x1e74583858919b9 0x3ec42058faa9f97) (w 0x3f145768f9515b2 0x10342048e9515d2 0x10243108faa8813 0x1d52204cf9515b2)) (q (w 0x2b34397840d0c8e 0x282c74a8ae90812 0x28a41ca878e8813 0x198c38c871f15da) (w 0x2f8c3a7440b8cba 0xcb4522440d8ebe 0x2f8e3eb8fb28eab 0x182274ac72f1f5d))) (q (q (w 0x19bc4114e359c6a 0x3eae3e287b09f2b 0x3b361968ecd065d 0x11fc23d87cb1f65) (w 0x10247d58ae908ea 0x10243d886630cbe 0x102a7d7c6630cbe 0x1e242ea440b8e2e)) (q (w 0x134c55f81d90832 0xcec3aa47898986 0x2ec46aa874f0426 0x2d5c46b88db1776) (w 0x1ccc5148ba50f12 0x11ec23a87070e6a 0x4f23aac40b08fe 0x29143f68333046e)))) (q (q (q (w 0x2a723c4c74f0676 0x23d446e8b5709a2 0x10446678a290f12 0xab420587550f1e) (w 0x102432e825f0cc6 0x11fc23d82cd1b6a 0x2bb4346873f08ea 0x282c1678ae50902)) (q (w 0x14c44af8faf15e2 0x11d423f847b17c6 0x38bc574440995da 0x212a204caed0812) (w 0x1134236826f069a 0x14f472c85e713fa 0xa4c45b8b1d1776 0x199c46c88d71cea))) (q (q (w 0x1764390890d1f76 0x13445d28cab0d8e 0x1d6c54e861f0c8e 0x194c23f847b08ea) (w 0x1d7c346873f14fa 0x102e29e882284df 0x14cc4af8f6b157d 0x134465585790a72)) (q (w 0x2ba42408a9d09c6 0xb346da82ad04de 0x1cfc23a847f08f6 0xb3c57284090d1a) (w 0x9be7d78af11416 0x199c56686471d29 0x134c65585b51cea 0x3d5c57487dd104e)))))))))) (w 0x11ec1668db5055a 0x1a3439f847508fe 0xb3c5728faf15e2 0x9be13784091416))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(15,126033025614159698469126149),(21,125355601207437),(25,13691822245),(28,1324087980348203017),(30,4685909879624235917343),(32,108203214755541699262603271),(46,87421443252359),(66,1067465272343003277),(68,389300641935207681905832873525591345864708),(69,38365811920806453636391324482660539411576364630033),(70,1153027618216861757),(77,549707643026093256057979797638),(81,1376313),(89,1121523313090568342),(90,130869245464505973024653331),(92,8191075032088595030158),(97,100067639189659),(121,1842008535035191302),(128,9187518998431061581977),(164,287221736446443471758726266905),(165,1270082716897075218),(169,9224371956933029240979),(173,981889732597473426),(191,1071983720276615337),(192,1121527164670107745),(193,9445881518350417797303),(202,1121523314164293729),(207,4503234732205480656826965045690510),(222,16644374553),(240,761196308224704645),(241,77380587593332632860598448),(242,9445872500153832145056),(243,7261652348470038079605539724869670),(244,9445818456959444263057),(252,1315079681447600132),(253,1315106069726666756),(260,99517413433477),(263,5152348602382944499075917903282326),(264,1026919682631049348),(268,1324087980348203014),(269,1324114368627269638),(277,75264192600716641195188359),(279,1035923583082487942),(280,1035927981531652230),(296,6494015113553259995281),(311,8670839006686136303719),(315,126941195826498353548787724),(316,1026918033095172228),(318,1080994217999302833),(319,623995531359238162279860240532),(320,113260906135695),(324,2393485283571957786742675004956694),(327,14093884496544902029359),(333,557135889458790364289495687303),(334,1144046262788145329),(350,8633945523490613641361),(351,130872307921278477994967060),(352,72845455265533976401526924),(361,140204444647617),(370,93696104730989123407626259),(377,79172421296209),(382,15435874401),(383,11363464596172608667668),(388,14130714927699797540944),(390,103366241058964),(395,5192923326925279062997258722361504),(397,113643491687329515422146616),(401,9408965508355497320607),(423,14093884498194169970782),(424,130870721258093759498174490),(426,77380661420841873899577478),(432,1053947328648847525),(455,9335106447525364908189),(456,9445818439364506919072),(465,5152281742740121736583994464714894),(485,8633945526239057166495),(486,548888),(490,869282149525799048),(492,9445881521098324451487),(510,93391917921215851992055840),(516,1058452027183431783),(517,2150170654704944627616125928456236),(518,2576175541247943486328691237552184),(521,77078356106882334879662240),(527,1148557009912430780),(528,1491011),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(538,886415545467305669203459891301),(540,15301386245),(544,11953940561512800755716),(546,15302492357),(547,13691822212),(548,15302434948),(550,108203214796074095909396553),(554,12027664488512367419398),(556,999917328669024391),(559,117661570228358),(560,126457663250566),(566,15053020595190753755202),(568,923326993851793540),(571,932334193106534532),(574,986377388634980484),(581,5152328797761643523430703074508974),(594,933445177517486532621052477519),(595,38387564200851427920691238),(615,131947905556497),(623,72845344589573134576918664),(636,1148550411231920335),(645,69521167678161807717236870),(646,14966907031),(658,1031424932129906845),(672,17181942009),(673,126035018123768025208995866),(701,119688342092277903713206338),(702,14462751817976295047214),(703,15053034108739421585474),(734,314474552489310662051536216102),(736,76473782561664169179316385),(750,15436906723),(761,1062977070777794724),(764,419247151880939454853340902423288399151110),(775,77380144848956314797605031),(794,761196308224721041),(801,13208440776058035019846),(826,2271899778577775274351287710793772),(827,13429788191944442740780),(829,77380144830940816776732848),(833,633898146676441616215547707565),(834,1080994217999302828),(835,1135039063399170237),(836,5192920853161189796119410466488524),(845,13503521126143398363182),(855,1080995317645164718),(856,1144046262788145326),(857,1144045712428351662),(861,9150292209824074612856),(862,761194658957279377),(870,633902378359536632635680505990),(875,14056855885013754445856),(878,32038674285319895036256262),(880,77380661380308928101482672),(883,37782916805584028181168148),(884,3023207),(895,130568490055422470280331314),(954,1144052860663316671),(969,1153060608667254972),(971,93091568025199964062130201),(976,1720444884026638398),(977,314470018906806646048475709472),(1002,76473450475217251263070368),(1012,5172638446277990141194655717916862),(1013,1751936540138848260),(1015,2576145827361938038853907807453232),(1016,1787965337157812228),(1017,1153027620096827559),(1018,1042370297902406326266942881811),(1019,1823994134176776196),(1020,3318039),(1021,262470492037476332790507159556),(1022,2150158270771006118234128973406212),(1023,1751958533056086060),(1024,1032479775975929095683020595220),(1025,3514653),(1026,11843318661460032880688),(1027,720662262310830213),(1028,2535588435190407518493646774566932),(1029,2400525),(1030,1769972931565568044),(1031,126035017979635242799349786),(1032,111225344864159682557190192),(1034,111225787599526599590420497),(1037,16711983273),(1038,761196308224721031),(1039,3416349),(1040,1040432131183132807),(1041,262470492037476332793191841836),(1042,3547421),(1043,1008926177124515936),(1046,3547423),(1048,3219749),(1049,3252517),(1050,314473646569880338961296433199),(1051,122060220588179),(1052,3350821),(1054,3252519),(1055,30830043577577798159613956),(1056,128150638163960843855085594),(1057,14499618272979467206722),(1058,1783483730447679532),(1059,14794766178158820032578),(1060,1819512527466643500),(1061,1842030525603495980),(1062,14942340130748496445506),(1065,1121523314164293758),(1066,14093884498192089227295),(1067,2031713),(1069,3547445),(1070,855784546461016217),(1072,3449143),(1074,3547447),(1075,126035018231867610875183154),(1076,127243944051482240049889330),(1077,3187015),(1078,1148554810553598177),(1083,1044931881915957381),(1084,3547457),(1085,3252551),(1087,1153060608667254963),(1089,3318087),(1090,80273342496875),(1093,3481929),(1095,5152336224795940374695112271380628),(1096,1121499673590669445),(1097,14610298737421724516418),(1098,92368775725188),(1099,1026900988382969956),(1100,80273342496840),(1103,1080947483116970008),(1104,2535581006341135292622127065735221),(1105,3514709),(1106,864771401797632064),(1109,1134987379439861884),(1111,262463237744553761983627837444),(1112,3514721),(1113,1134990675491397656),(1115,3416421),(1116,3449189),(1117,3481957),(1118,139653412757623),(1120,38388006967746293205008422),(1122,3449191),(1123,3481959),(1125,1143994578694602878),(1126,9445746396615688069273),(1127,12064648055249806393410),(1130,1080944183911415920),(1134,3481969),(1135,87971199107205),(1137,124826092412252981700476978),(1138,963850593599782998),(1139,819735405523927094),(1140,1035908187637710950),(1141,684627416702812184),(1144,3121529),(1145,1008886589873487968),(1148,810728206269186100),(1149,657604719426961424),(1151,11806641322452408827960),(1152,1153060604975915181),(1157,3137893),(1158,38388006967746293204910118),(1162,8634116660276118233255),(1167,1031423832416788613),(1168,604170053135926692917126078488),(1172,2454463750953809455401036138545184),(1185,9408969986663605567636),(1191,126458266828947),(1192,2576165636215955190224169480749087),(1205,11806208974138932191257),(1212,1134992872366907445),(1224,69823768117495329786683545),(1231,711649014467035166),(1243,14020097521897922011165),(1245,4464580473187998277652),(1247,307042076661112988414421516332),(1249,37783433336941040001228877),(1250,3434472669205577010997255577311419462680887300),(1251,604183654621506695799975911572),(1253,76473192180267822683013265),(1255,2576165636215955190226369040875551),(1257,299616552193046385068060434461),(1259,940942028867007175288410374204),(1261,114861087508177387602190381),(1263,309520072839492420532810653728),(1265,1117012568181407864),(1266,314470019275912684102266372134),(1268,8191322730618124664967),(1270,9445881518349948297423),(1272,1148557009174143198),(1278,14020088513050473963580),(1293,8560329705973257527465),(1306,122060489285767),(1307,8855301951524280041616),(1319,1040432131183288470),(1320,9224471041622993944754),(1333,14832672933),(1335,77077654900915705845399702),(1337,2454463750953809455402135918673952),(1338,108312164221061),(1339,1153058410181042345),(1341,2109620692288900960889202582781972),(1343,633902378470167539338148495518),(1344,8855473082259450224692),(1346,139653278580805),(1348,1116972980930379896),(1350,1144014365272825887),(1352,20106967047816328580607980009158869009),(1407,96716463916146683877253149),(1408,104465887043734),(1409,14094316844858177626215),(1410,846776247090651269),(1411,14093884498194169839678),(1412,14093884498192558907423),(1413,9408893426020367302818),(1414,968389931113570457),(1415,9187509969790390550692),(1416,59489240650539215899052608955766726694),(1417,1387141674270367769),(1418,968389381894627481),(1419,1148536116574019782),(1420,3383607),(1421,16980582632),(1422,3416445),(1423,107603142224867673034735684),(1424,115457101809206640602046526),(1425,1153061708313116883),(1426,544759509646406076895413289100),(1427,93696289450634738238152726),(1428,93696104730989123407880214),(1429,93694961032856553415680031),(1430,1148536116573626521),(1431,3383679),(1432,3137917),(1433,38388006990259340922232861),(1434,4686035992508765560861),(1435,689133764974657566),(1436,3121521),(1437,2535603292889062664220725840937040),(1438,762606125262424593148619759641),(1439,134702322122872),(1440,1157562001754161216),(1441,1013397337601654920),(1442,108203214782563847118823494),(1443,14130750960895399886904),(1444,3121473),(1445,12950091770787864870978),(1446,869283249036984350),(1447,5645379301272462032926),(1448,9408852909568585900192),(1449,140204713124072),(1450,126457663250569),(1452,15200626083974682902576),(1453,93998262389909286474366996),(1454,1148518522240098454),(1455,36572293687334791498874900),(1456,2629941),(1457,14130642861308592652320),(1458,1013428127752511638),(1459,14093884498194169970750),(1460,9445881522748867313852),(1461,14093884496543291547703),(1462,3137857),(1463,564567155771003225575670390932),(1464,2629943),(1465,8633945523490613698722),(1466,9445818439364976648352),(1467,76473782561661419192287373),(1468,136905640345652),(1469,9445872508951536042172),(1470,140753863901256),(1471,139104663568436),(1472,824256599686299783),(1473,134698228056116),(1474,1098981675319402643),(1475,846776247359185044),(1476,8486515702034146181257),(1477,134704604430486),(1478,3088693),(1479,869295344739147911),(1480,5192923329947815094563755007525026),(1481,134702456684694),(1482,1144046262788087982),(1483,3416373),(1484,9445872508950931939516),(1485,1139511323186667668),(1486,855784546259771542),(1487,9408893424920318804130),(1488,886400735498763035597402202185),(1489,1031430430090764457),(1490,1026940575633997924),(1491,6641553030194527731764),(1492,7895931627206777421888),(1493,725165861937872960),(1494,76473782561672966145056988),(1495,725165861937872926),(1496,3449209),(1497,9002826357370692731013),(1498,9002835366219214913669),(1499,70126220951341722831732870),(1500,1013428126947205270),(1501,3383655),(1502,107900983300638041969311782),(1503,67103316016394208050987140),(1504,116010759012502),(1505,1139534415481462938),(1506,9445872500154973159629),(1507,9445872508951267623117),(1508,2576175540341064627155385100779568),(1509,8560329678483520290951),(1510,38883833842328280688153713251624009861),(1511,2576175538829538215070548445495328),(1512,9445818464106941358256),(1513,869294244422164616),(1514,968358042658701342),(1515,703187724824897537175839735820),(1516,10939973686),(1517,9371635123209427206198),(1518,9445872482559699689625),(1519,314456417236916848212670988320),(1520,3121461),(1522,11400650854583918886972),(1523,9445872508950931742893),(1524,1121499673590669476),(1525,14362091606),(1526,16912449633),(1527,12080390196),(1528,136905372475561),(1529,21104030021515892747557267085877198886),(1530,12214607926),(1531,10201341976),(1532,93696436785893249061896230),(1533,8302025743298712887456),(1534,2535603292888287675761057946026020),(1535,1376353),(1536,2576175539735826751411898984890400),(1537,77380661380305078736593041),(1538,711652310518341665),(1539,2271904730338006202848682145497134),(1540,96718751334929821528752159),(1541,1153061709319880926),(1542,3137847),(1543,314473645684251975838515740710),(1544,140204444524769),(1545,9335106447525834768546),(1546,14130777986341454708796),(1547,93091568025198314727579684),(1548,9371914347487110922366),(1549,1121496924677243028),(1550,93696104730989123407880230),(1551,93696104744503220824875046),(1552,11437553318590417379366),(1553,21103725755664602793293956060455157782),(1554,70729171034457117501440150),(1555,14020097521899197530204),(1556,7010447377619986317336),(1557,1148554810352263394),(1558,9335151503865624019122),(1559,14020097521899197399100),(1560,107598678058756990325825572),(1561,633898146528692003996467200157),(1562,125357211033664),(1563,140754200363237),(1564,8855464076159572877366),(1565,118209513701471),(1566,2352920464969264934159934936055828),(1567,9445818464106941382829),(1568,1148555905367113890),(1569,2535603292888877994092713793224736),(1570,114852565098911132782436397),(1571,520014597561169297226174272228399463759921),(1572,140754200363189),(1573,113945612209534162084184086),(1574,1080989263283986504),(1575,125356405727284),(1576,125356539945014),(1577,1098981675453816996),(1578,864795044384989340),(1579,968374537145360519),(1580,62871263824369476659413128),(1581,98966516703367),(1582,881448370989392170525762625604),(1583,127004800778294),(1584,17181909173),(1585,107598936367221066481573956),(1586,92369446150165),(1587,8633927506343123763357),(1588,815239503753126021),(1589,1144039658134380649),(1590,1098977826827509908),(1591,968373436425642131),(1592,66497856775238581375606917),(1593,1720444882952634419),(1594,20771641897890264323577387452530417693),(1595,2576145825245948775514051426254880),(1596,134702926586006),(1597,118211593625623),(1598,126035128903294064733364253),(1599,104465886789683),(1600,63475173286816934754680979),(1601,129359674799147903906914324),(1602,7674552683927042113669),(1603,314473645684265486637397876774),(1604,716156463458951304),(1605,963854442091814998),(1606,93696104744499372399837215),(1607,2352920464969264934159934936088608),(1608,114852565098911132782731356),(1609,114852565098911132782338093),(1610,53199193175658590463164552),(1611,67101286662874168734933134),(1612,96718234826099057001496593),(1613,16712007861),(1614,314474553079800153585719427120),(1615,1026907584580100126),(1616,314470926191642825358326612016),(1617,15033172055),(1618,15034138720),(1619,14093884496544566927454),(1620,2150128559605231334346751075393563),(1621,2576175540341064627155384631164976),(1622,3137895),(1623,1121530463808979169),(1624,1121530463808970977),(1625,1144019871287582878),(1626,9187582021885594353716),(1627,136905574064321),(1628,136904298733749),(1629,3121509),(1630,13171538285660035973180),(1631,38388006967745191814332452),(1632,1013428127752904902),(1633,42540407589468783513700220804445634732),(1634,1013428127752511641),(1635,123709756727494),(1636,118210789040275),(1637,9150553435095270719608),(1638,9408965501208202059959),(1640,8633945525139679756445),(1641,9445881521098324426911),(1642,109413689344135),(1643,99515734925349),(1644,633901470742785174533660311708),(1645,13208332683068834390054),(1646,314470321470415540720478142508),(1647,125352446664809),(1648,9039940542241757790361),(1649,69521019978091384634785926),(1650,752189108969980039),(1651,999917328870596761),(1652,9002826357370088792197),(1653,1026920778719633462),(1654,13171484235866900856880),(1655,633896029395829624506663829661),(1656,108203399286036679835312198),(1657,37783433323419794349195284),(1658,633898146528692006745246269599),(1659,9445746393866908729503),(1660,968374536138596406),(1661,9445818456958974943392),(1662,9445818456958303469725),(1663,9445746396066401747101),(1664,1080989266169765993),(1665,69520245214845787398537369),(1666,810733703222796349),(1667,16712106089),(1668,2535603290470878943056945564057636),(1669,70428452356703584127434902),(1670,9445881505704490705103),(1671,16712007909),(1672,16711999717),(1673,140754200436967),(1674,136905372786913),(1675,846776246755106969),(1676,9445602264932722991264),(1677,633898146528692006746655572128),(1678,1040435979809603759),(1679,139650191532151),(1680,75564874335441879278280861),(1681,1148524020133937318),(1682,103366240837765),(1683,9445872513900143747260),(1684,77380476926381189179605116),(1685,2535581006341135292608931919274004),(1686,2535603292889062655211326757535792),(1687,124807187701924),(1688,124806717800596),(1689,131956697145449),(1690,2535588436701712375976671587041316),(1691,3166850113202627131669033295454382120826470417),(1692,1013430327111630998),(1693,77380144848943669407244448),(1694,2576175539736601708340870654853168),(1695,1148541614467629206),(1696,9408852905718818726041),(1697,9371810785588952809630),(1698,14020088513050674954269),(1699,9298023808193663434908),(1700,1031423832416747653),(1701,1153045214564450385),(1702,131403921899695),(1703,100617462079638),(1704,824256599686324359),(1705,626473528607483721824894992534),(1706,108203214782563847118823462),(1707,2941239),(1708,1148541614467727510),(1709,963870386419851397),(1710,100616455241791),(1711,100615380787239),(1712,111225861386506744800010288),(1713,15975173135897138167840),(1714,314474552120375782775898505247),(1715,96718751334932020552007711),(1716,8191178623676855869590),(1717,9445602261084432236694),(1718,21103948896836493291803338118088876061),(1719,77077654900917355112841366),(1720,72846082459336082153635976),(1721,14093884496544566927422),(1722,15033761913),(1723,6494006103054195196039),(1724,9039706321523815121043),(1725,633896030576466281221019943071),(1726,104465887043719),(1727,767600205018230451037509443606),(1728,8560329705974398263431),(1729,118209782243481),(1730,1153045214430232671),(1731,9335106449725394895010),(1732,6051198665896525602885),(1733,1135011022027219100),(1734,869295344537821334),(1735,2535581005434108737882547498123296),(1736,77380661420841874503745735),(1737,9297978754048064987190),(1738,9298194926832661831741),(1739,702630266178904125),(1740,1134992872836702269),(1741,138553766912117),(1742,1148518522240098457),(1743,1148518522441425049),(1744,77380587570812985120686244),(1745,631425893486019173392600809631),(1746,138553766936645),(1747,7896021713497137275014),(1748,14093884496545103724606),(1749,9445818456959444811983),(1750,1103508914581086358),(1751,819741998432395327),(1752,1135032458745421929),(1753,287228385649131817761157406740),(1755,6752319063033396625460),(1756,13503521126143398363185),(1757,8781695141208057634985),(1758,9408924972110828724393),(1759,2352920464364654436887582388551712),(1760,9445602261084499468448),(1761,6493974569610130817105),(1762,7047444454062500708488),(1763,1098981675319574661),(1764,126035128889807458127323172),(1765,1153061709319749822),(1766,14647012062339038109700),(1767,631424986680973997978596769954),(1768,138003139313814),(1769,77078245219249011094184093),(1770,968373436358566035),(1771,1153045214430617760),(1772,1080994217999442092),(1773,9445872510600199241915),(1774,11363487114170745634845),(1775,77380587633871627382005948),(1776,981897982156210240),(1777,1144034165945630846),(1778,1148557009912447198),(1779,435807185773826451725500874887),(1780,115457101795695840444506143),(1781,76473782561670216627486877),(1782,881451091183207301929778298948),(1783,1711506404651393084),(1784,14020097521898996146236),(1785,968387732626989206),(1786,14020088509750529458235),(1787,968389381894627487),(1788,1098981675453816980),(1789,1148557009375576286),(1790,1148557009375445182),(1791,1139542110049312935),(1792,14020088509750529499195),(1793,107598678076773038438522948),(1794,1139516820879220900),(1795,14093884495993535733819),(1796,107598678076773038304034867),(1797,8560104494653659848837),(1798,13577312602188096593959),(1799,314456417236916848212872396822),(1800,7932955736241568268447),(1801,118207567093831),(1802,122060220555414),(1803,9445746381771072995481),(1804,13134604256868827963460),(1805,14093884494345342009403),(1806,9445881522748665897167),(1807,14093884496544365264951),(1808,8892375605650314944687),(1809,981902380337037398),(1810,5132053815798301307210009802981533),(1811,9150553435095270621214),(1812,421996328048354498179238603032272612556818),(1813,124826276771579287373799446),(1814,15237582629114894598206),(1815,16980582593),(1816,1835176),(1817,14362288214),(1818,7261652348470038079608838326902822),(1819,2576175539735826751410799204818976),(1820,1720506457818644542),(1821,1148536114761842847),(1822,2576175541247869645303700829675551),(1823,8892384591956164354210),(1824,134153036538019),(1825,70126220933327874010955926),(1826,126034796825896133218549828),(1827,1080983771162443888),(1828,1040455223410417811),(1829,96716463925156082222358557),(1830,1080995317645164735),(1831,77380661434356521609445582),(1832,8523395679379461947524),(1833,1148536114761867423),(1834,2941249),(1835,1148554810553671849),(1836,107599010100150317097787465),(1837,12027664488512367419431),(1838,93695551342177711003418671),(1839,767558491468895913001336619015),(1840,28317776302989068642133190450579977017154502541316),(1841,108203214755541699263078479),(1842,7674638256168252850309),(1843,140202431144134),(1844,9408961004756541432034),(1845,114852565098911132446892085),(1846,131407076188294),(1847,131407277514886),(1848,1376343),(1849,1753256),(1850,2576175539736601708340871393149008),(1851,16980582625),(1852,15385147574504980783164),(1853,140204444647649),(1854,16644374625),(1855,14094316844858177691710),(1856,16644374601),(1857,14362673225),(1858,16980582641),(1859,7707625167042290613445144036737044),(1860,9445872513900143747292),(1861,54407860709328791826251920),(1862,1376377),(1863,2031784),(1864,16980385960),(1865,15033761865),(1867,9445872506202152755387),(1868,70427862038360383542329497),(1869,70427677449319707057528918),(1870,968382783818088601),(1871,136904768757953),(1872,1035946125889290374),(1873,140204444623080),(1874,1080995317846433966),(1875,968374535937269908),(1876,17181909221),(1877,136904567431361),(1878,111225344855152483302244369),(1879,14056711752231344865328),(1880,14093884491596093440062),(1881,115457101755155197662339103),(1882,126455112474729),(1883,846776246016852101),(1884,8634089656273022886021),(1885,87971199090823),(1886,1080990365681393769),(1887,73753367372096930460377261),(1888,756691059329900678),(1889,9187550532977523703905),(1890,824256600089026713),(1891,9003074085041173471396),(1892,52896666541324006669254792),(1893,1080995317645303982),(1894,8486358058452854882472),(1895,1153058410180960485),(1896,107599010140684363347304516),(1897,314473646385435442613838397520),(1898,9408965514402811355326),(1899,11275534457),(1900,11275534409),(1901,13245334269154263154750),(1902,1376281),(1903,1376408),(1904,5192920848324896149779745273815201),(1905,136904701288617),(1906,107598678099293235598630948),(1907,2329623706497693643784698395311419545327031819479585800198),(1908,8265145769249180598430),(1909,9187491980684071280793),(1910,761196308493181061),(1911,9187528000683587739782),(1912,968374535467376775),(1913,96716463925153332906426393),(1914,96718751334932021088870425),(1915,38388006967726499579748405),(1916,136905372737705),(1917,139104932995303),(1918,9445881521099398504670),(1919,4462669916623847844076646281920645),(1920,9445881514501254799550),(1921,114852638899398225093468189),(1922,67103094659984316997820566),(1923,93091568025198314593337373),(1924,869282149525799060),(1925,9408879933364501004454),(1926,9445746397715132317841),(1927,1753209),(1928,118211594543254),(1929,20273120547284908781218140492195577876),(1930,115758927359171785233547332),(1931,767558489956258394258014412822),(1932,93696437024583479422345241),(1933,6235715653377287422097),(1934,2393485284176568275008928950255638),(1935,87971199107093),(1936,1121499673456427156),(1937,14093884498192558989367),(1938,140204444549345),(1939,136905574113449),(1940,1031424932129874068),(1941,72846082459332233862955144),(1942,136905574097065),(1943,114852565098909482709688373),(1944,9445881521099197128919),(1945,767561212105432901075004178454),(1946,16913186940),(1947,122060220809351),(1948,13171538280711226884156),(1949,999917328669073543),(1950,16712007907),(1951,76473561187228334476247204),(1952,968389381894496391),(1953,2353039321721917269672125079879748),(1954,9445746397716004724893),(1955,140754200436965),(1956,77380661420845722727334094),(1957,93091900089111838659616788),(1958,762606125446892033885715275796),(1959,138003609215111),(1960,9335065933273747693721),(1961,93091568025198314727579668),(1962,16643981409),(1963,1925241),(1964,968373436022988947),(1965,9445881507354093740240),(1966,1098994319703179412),(1967,77380144857966262831538351),(1968,1013428127551135879),(1969,9003056070092773687460),(1970,96718751334932021089067056),(1971,9408852908469007302810),(1972,1013397337601540231),(1974,314474552304843224613311152160),(1975,8302034746649542385821),(1976,96717644530288698296041501),(1977,111225344864159680946511889),(1978,8486502191235264528518),(1979,122060489285782),(1980,9335137994716412084412),(1981,17114833145),(1982,100616455241875),(1983,1013396238090027156),(1984,139104932995304),(1985,7932924198398115102855),(1986,112163407790233),(1987,136904970150119),(1988,9408924972660920205478),(1989,711647912471830561),(1990,16107044961),(1991,981897982155882520),(1992,1080990362527146057),(1993,5192923331761572821935160869372066),(1994,20771479616327491572077834781940203566),(1995,792726454291046533),(1996,4503234731599910820776388678795406),(1997,9002826357370961207429),(1998,999917328065290393),(1999,1032479775975929093483795988525),(2000,131957436235919),(2001,1135012671898681519),(2002,42540427933790804778689814218281549996),(2003,9445602264933595340953),(2004,96718751334932021088878623),(2005,9408965514403885097150),(2006,140204444623079),(2008,1058452028122914919),(2010,15906414724),(2011,15771574369),(2012,129208254079143),(2013,2576175540341064600133237580742704),(2014,968374537145335961),(2015,968374537346662553),(2016,8486470663288824971398),(2017,87971199082632),(2019,1925207),(2020,1925334),(2021,4259615217133407037068699517697311712884391967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722759,get4 s2722759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b9413786291539 0x282c2048723059e 0x1026295882684df 0xc342fb8031088d) (w 0x198432e84750e6e 0x117e087845e8823 0x2afc74f8eef1415 0x2a74296852715d2)) (q (w 0x146c557448188f6 0x120454e845d0a67 0x1852240c26f15b2 0x33923aac61d1f72) (w 0x197c3aa478980a2 0x19841378ad90902 0x12060d2895084df 0x217a3aacf5715d1))) (q (q (w 0xcdc60e83751cf2 0x1cc4572875f1452 0x1d0c1db8aed159a 0x34443ac8a451a2a) (w 0x89455f88531cee 0x185c76186150426 0x297c330865f0c82 0x1b623f6c75504de)) (q (w 0x3b0c55f87d909c2 0x1fb416a82d70c7a 0x97c32f82590eaa 0xb5613786610cba) (w 0x36ea3f6c1130279 0x261a46dc6610cbe 0xdd41b98aed1bd6 0x2f042884b579452)))) (q (q (q (w 0x333e0858b4297c7 0x2b943f38b211a51 0x2afc0db893505a2 0x9bc52f865d0cc6) (w 0xb5456c873b0e96 0x39744114ce58f32 0x1d9424482751cc6 0x1b1c70d86f70de6)) (q (w 0x189c3468d731ac2 0x1cec1568a7d0ca6 0x2eec58c82d515b2 0x297c1db833f165e) (w 0xcfc7b2427584de 0x194e173832c8913 0x257a694c01d03f1 0x198c7984db58a62))) (q (q (w 0x149c54e4dbb8cbe 0x2ba47928abf1bd7 0x47c1994e799eae 0x2d865b083fe9d2b) (w 0x15fa798c6211f75 0x85c34b80f381e6 0x2dac181877b185e 0x2e5c58e8c1f0f3a)) (q (w 0x21bc4388b19165e 0xedc19b82dd07fe 0xdd43af872b0e7e 0xcc408583ec8aff) (w 0x97c3ac8707065a 0x15fc5764f6584c6 0xc4c06f83a89ed7 0x98c12c83a9861e))))) (q (q (q (q (w 0x3d5c64d8ae89f5f 0x3cc458d8aec9f67 0xb5456c873f055a 0x3d5c5748e7915e2) (w 0x29143e68f6a9f73 0xab453e8f650eb6 0x2bc416a8ad914be 0x9bc7ab8ae91cf2)) (q (w 0x2afa53ecfb31452 0x257c3ad87d90a56 0x2ba47dc8ae514fa 0x1c1c1964a7d9eae) (w 0xedc52287591ecb 0x343c5664f6b875a 0x2bc47b58a7d1f73 0x297c7ab8ae91cf2))) (q (q (w 0x3cdc7ba4a7d84de 0xdac1bc88229cf3 0x42c08985ac9f77 0x1d3a23dc47f08f6) (w 0x3edc574447f8e36 0x11ee23d87b68b5b 0x3ede3b085530ef1 0x257c17387371f5d)) (q (w 0xd141a48a451452 0x111a7d7ca5f067e 0x17dc0eb8c6908ea 0x3f16330865d0e6e) (w 0xeb44d685a10f6d 0xd9452283ff12d6 0x198c01884111e52 0x9bc52f82ad0cbe)))) (q (q (q (w 0x198432e87370bee 0x17dc7e2895f088e 0x198432e84750e6e 0x3ebc3a788f710f2) (w 0xb5456c873b04de 0x2ba43de8aed0e32 0xb6c19644118f86 0x31c4dd8303148a)) (q (w 0xeb429c895f027e 0xdd449483ff0342 0x21e442d84111452 0x192c7d7874f11ee) (w 0x90411e8719153a 0xb6416b8aed0e76 0x1f0c36a87bd15d2 0x297c156825f04b2))) (q (q (w 0x187c16a8ad904de 0x8f66f58abf14fa 0x2afc11e8dbb1f91 0x16e4202423d9bd6) (w 0x20443f788e110f2 0x3cc45768e77157e 0x2b3439f861f055a 0x9bc52f8a9d0c8e)) (q (w 0x282c3248ae50d1a 0x2b6411e8af114fa 0x3a5452242d785aa 0xeb41de83b7135a) (w 0x9bc52f82d70823 0x145a16bc23d15e2 0x145223ac11f1782 0xcf44af8539821a)))))) (q (q (q (q (q (w 0x190c2258475148a 0x15e42c28bbb135a 0x2afc40887ef11ae 0x10447988aed1cee) (w 0x1a347e38aaf05ae 0x19245668a9d15ca 0x297c1568a0b0c8e 0x1cfc53e861f04de)) (q (w 0xb5456c823d15e2 0x2ba45a18db485af 0xb5c2d6447585ae 0x16b423a8abe8b5b) (w 0x1d3a120ca7d0482 0x90450544758e3a 0x9040868db48483 0x282a120c2d715d2))) (q (q (w 0x6a4572893505a2 0x2374244840504ea 0x23dc47688f510f2 0x8f457883b7055a) (w 0x297c16b8ae9067e 0x29f430f847504de 0x2bc416a8ad90e7e 0xb5c574833f047a)) (q (w 0x26b213ac26f14be 0x3392120c2750482 0x198c38382e716ae 0x297c16b8ae90cba) (w 0xd9411e8af104de 0xcb408f83ec84eb 0x10141ff82750662 0x21e45978a0b0822)))) (q (q (q (w 0x98c12f88f711da 0x2bc41378a5f055a 0x1d3c1208a45047a 0x2b6439f8a7d0c3e) (w 0x1c7411e8af105aa 0x257a11ec2d715d2 0xd141a48a291f7e 0x297c1208a45047a)) (q (w 0x8f616b8ae904de 0x2abc16b851d15d1 0x44c118423d847a 0x8ba120c13d0f12) (w 0x3d0211bc049046e 0x8cc2f8427580aa 0x8f4330865d0472 0xb5e02a84608467))) (q (q (w 0x3eca2d6c6911045 0x2ba22dcc23d0472 0x8f411c8f570eb6 0x2bb420f8af08dab) (w 0x10141b28375076e 0x2ba4156865d080e 0x9bc52f83371eae 0x261c0dc8788883f)) (q (w 0xc6412f82311bba 0x32344d68871172e 0x2c6416a8ad90e8e 0x8f410982dd10de) (w 0x297c2dc8a29066e 0x6843c4465d84de 0xc64118865d083e 0x28a411e82d504be))))) (q (q (q (q (w 0x9047e4441f8b72 0x97c16a82370342 0x6241f64241847a 0x1c1463c85110f56) (w 0x98c0898759027a 0x97c16a823704de 0x107c522823d0472 0x336a0c4cf5715d2)) (q (w 0xeb454e84031caa 0x84c56c82ad18f2 0xb540c48aaf0482 0x2bb41ba881b159a) (w 0x8f411c87590e5a 0x3d5c574841f148a 0x9bc52f85b91452 0x2bc4792847a846f))) (q (q (w 0x42c19589ad1aca 0x1cb45768375046e 0xab432f86630eb2 0x8f411c826f14be) (w 0x107c52285b91452 0x2abc1208f5715d2 0x3d5c574875b0312 0x8ca0c4c23d0472)) (q (w 0x8ce7ab8ae90e5e 0x8e47ab875915d1 0x24345724237847a 0x2afc3e187d915e2) (w 0x8dc3968aed0a56 0x257c36a8233159a 0xb5456c82ad0312 0x3d5c574823d0426)))) (q (q (q (w 0x1d7c3bd41899416 0x2cec2668a9c8467 0x2b3433386210ab6 0x1d7c3ac87170e5e) (w 0x2b6434687d115da 0x197c3ee8abf1d86 0x2bc43ed8ae50cc2 0x17e211bc75b0f8a)) (q (w 0xb74181831f0162 0x31144fe8217066e 0x1d7c39283751842 0x2c7448b885b10ca) (w 0x8e61db8b21121e 0x185c52282131841 0x8f6330865f11b6 0x230459082131ed5))) (q (q (w 0x219411e8ad90e7e 0x27f447e8b2f1212 0xdd43e18af10ebe 0x8dc52f8c9b1452) (w 0x37ac55f87d915ca 0x282c3ad8b1b15da 0x8f67c382379f72 0x90656686471415)) (q (w 0x8dc57286491415 0x37ac65b8abe84bf 0x36ec5908af084df 0xeb47d8851b155e) (w 0x10dc2f288b5165e 0xb562ec87210cce 0x98c12c8cc3082d 0xb5454e41898312))))))) (q (q (q (q (q (q (w 0x8f456c825f0312 0x2afc3ee826f0e62 0x2bb411b861f1bd6 0x62611b82411c5e) (w 0x37ac55f8dbb0a65 0xfd46b9423d953a 0x235c48989fd0d82 0x230c5dd88c7163a)) (q (w 0x9063af868d0cce 0x104459084371e29 0x2e846aa8aaf0426 0x1cfc34682598482) (w 0x1c84333823d15e2 0x297c30f854115da 0x19245728a9d0312 0x2b643238acd0bb2))) (q (q (w 0x2afa11ec2370c82 0x2a743e1825f8a4e 0x97a131ca0b047a 0x282c11e8a9d0f9e) (w 0x1c843338258847b 0x1cfc346823d15da 0x2b942ec826315e2 0x192456c8acd153a)) (q (w 0x187c50586410c8e 0x6260c48a5f046e 0x8de33586691045 0x27f211cc73f0471) (w 0x13c230423d9d5e 0x97e16f830084b3 0x98e2c086970f35 0x9be00e80b1115d)))) (q (q (q (w 0x1b1a16ac3b11c35 0x14f43bc43f58d26 0xdbc3bd44118ec2 0x9ac411441f8ec6) (w 0x11ee3af8ca684d7 0x1c6439c8b47160d 0x16e615883fe8a67 0x203441d465d86f2)) (q (w 0x19861d684008cbf 0x19b43bc84870d7d 0x23d446e88ef163a 0x197e32f821a890f) (w 0x198e1dd83b11091 0x1d52334ccf11ae5 0x1c1466241898312 0x182610986088d2f))) (q (q (w 0x329c36ac6f30c05 0x1440947558d1a 0x9c22340059c52 0x111e1778c80804f) (w 0x1fc23cdc7330be1 0x1ef46e547d181aa 0x211c45385668fdf 0x21142a98e008acf)) (q (w 0x19cc3bd48139126 0x229e3b1877a908f 0x1b2246dc6bf15c5 0x7d417f490d8566) (w 0xde4423493586e2 0x257e6cf89a4908f 0x186a4b5c0df1735 0x257c51e49879c72))))) (q (q (q (q (w 0x229e1b588a692bf 0x26b61ca87d70839 0x354a505c3d3065d 0x8b430c4a298312) (w 0xf3c0f68264948b 0x62419783310792 0x29f6173833094bf 0x12ae25184ab0d7d)) (q (w 0x1e8254ec7671bd1 0x154c4494aaf8d2a 0x15c44bd48938ac6 0xdbc12f4abf952a) (w 0x2b360e2896884bf 0x2b660f781ed0659 0x1eca572c2df11c5 0x257c4ab43d387a6))) (q (q (w 0x28f43e98a4692bf 0x2bb631b85ee95d3 0x2bb207bc0f705c9 0x62458542e58bb6) (w 0x9960c4826495db 0xe3a1e5c1890795 0x624633438f8312 0x2c2e0c48cd095e3)) (q (w 0x33ba344c1890d11 0x62467a4b1b8312 0xd860c4836096af 0x346a5cdc189173d) (w 0x6246bd4b9f8312 0x319e0c48d869783 0x223a609c1891825 0x6246b7488f8312)))) (q (q (q (w 0x29be0c48a6e98f3 0xc5a006c1890019 0x6245c843178312 0xaf60c482bc9723) (w 0x5a009c1890025 0x6246d140178312 0x330e0c48e3e9903 0x104a3eac1890fa9)) (q (w 0x62461944138312 0x272e0c489ca9867 0x2dca668c1891f25 0x6247124b738312) (w 0x33960c48eb899b7 0x373a612c1891849 0x6245e64cef8312 0x6260c48914979b))) (q (q (w 0x24563b182e311c5 0x33d60e681d912fd 0x257e510895f158d 0x263a68dc00d11f1) (w 0x354e4b989691b3e 0xc5a6b7cd2311cd 0xc5e1ca87351c82 0x35ee006801711cd)) (q (w 0x3e2205ac1430169 0x84c6aa4d878c7e 0x346e0098d1a9b47 0xb0c5764db5802e) (w 0x33d26ddc419083a 0x7b46b74dcf81a6 0x540f7800b0022 0x3400b88949adf)))))) (q (q (q (q (q (w 0x37ae5b9841a9bd3 0xe641c48e2595da 0x1efe0ec87bf1b76 0x2e445d1876d1f49) (w 0x2dd415b890116e6 0x1db639a8395135a 0x107420c83c916e5 0x319c5b98dc0935b)) (q (w 0x179a5bac9ad0712 0xf9c1324b918bb2 0x37061748a7e9747 0x25c714cf990339) (w 0x1dc01a40978212 0x38fe1ba87829c73 0xffa74ac63b1ec5 0x17e618085f904d2))) (q (q (w 0x3abe1b383711091 0xc4a75cc37b12dd 0x17a278ac1ef03d6 0xf9c6e545e98bb2) (w 0x372e7d0819c87cf 0x3ca64b080cf1455 0x1e5403d807d0d09 0x2b344bf4f4182ee)) (q (w 0x70448d4acd975e 0x72c48e4baf8372 0x4fa5d7cbaf12d2 0x199c2f64f5780d2) (w 0x1cdc1028e948bdb 0x2e6c5788b869ec7 0xe5c7124b8787c6 0xe1e3e58dbb070e)))) (q (q (q (w 0x23ca1cbc7bd0b9d 0x992712c0d701ba 0x104a7b5c2bb058e 0x53c13244139ade) (w 0x7640e789749adf 0x1cdc1028c529f0f 0xf841ed82649f13 0x1c341028f409f27)) (q (w 0x1cd41d08311061a 0x3e8625c87ae9e83 0x3400b80130031 0x36c07188ea9f4b) (w 0xb9c5c04faf927e 0x2d617080b49703 0xb861b881f50601 0x246a7d8c2ef149d))) (q (q (w 0x37a27d9c1cf03ae 0x4c6bd4de98026 0x3ee61e482649af7 0x86a7dfc2e7149d) (w 0x1c345bb4fc58526 0xc447a081fd0106 0x2c1439a830d02ee 0x1db63eb876c8107)) (q (w 0x2dde03081090269 0x10747a0c2c30795 0x2dcc5e04fa79f4e 0x3ee27e3c3990712) (w 0x39043b64fb9879e 0x1914108476d8e6a 0x23ca720c2430496 0x1e727e4c1150236))))) (q (q (q (q (w 0x9cc1804fcd8d2a 0x30ce3ef8c329f9f 0x3f463ef87d314c9 0x1b027e9c28f07fd) (w 0x8441224fd58d2a 0x99c66e4fd790ee 0x8943018ad69fb3 0x3f6e32c86570426)) (q (w 0x26b458d82b71615 0x42c0e28138935b 0x46c08a8a889fbb 0x19045db86189fbf) (w 0x3f865ca8616976f 0xcb4121827b1735 0x3f963208a249fc7 0xb9c6368a5f111d))) (q (q (w 0x74c3ee89ac9fcf 0x29de3ec8a76935b 0x2dc003810f01c9 0xc44609827e81cb) (w 0x3fae28e8aa09fd3 0x2c7410c883d1025 0x243c14682b11386 0x114c23d8c9d1da6)) (q (w 0x190c6aa850908a2 0x1d7c626868d0482 0x39ec5298f35154a 0x1d142ec8cb91cee) (w 0x2a5c54c8a95153e 0x1d6432486410c8e 0xc642828feb0e62 0x147c1e6851b0a32)))) (q (q (q (w 0x2a5a10cc51b143a 0x146c55087590c8e 0x86439387170a3a 0x204e59c89fc8433) (w 0x278a350c6a10c2d 0x13744f149c38ad6 0x31046e94b3989b2 0x35e41884dd384ca)) (q (w 0x35e617580db029a 0x1f4c7f5c4e10ba9 0x3fbe35386de9fdb 0x379a6b1c2b31ac5) (w 0x1f4c7444de780be 0x33c63468cf09fe3 0x67268bc3a11a2d 0xacc6c74ff38532))) (q (q (w 0x3fde28d8aa09feb 0xf9c6094ff98a3a 0x1847b443e7861a 0x3fee3ec875a9ed3) (w 0x39a2631cc631921 0x22aa7fec6410d56 0x269a7ffc06700c2 0xc32800c8970206)) (q (w 0x326a801c0df15e2 0xf9c53f50058c8e 0xc341c683951e2a 0x401e43c88e087cf) (w 0xacc10982511255 0x9045e48d55055a 0x2a64529868d076e 0x326c3ab86410fba)))))))) (q (q (q (q (q (q (q (w 0x2a7c3988e7b154a 0x2cbc6b94bc99df2 0x294c77283b7116a 0x1d5c32087dd1532) (w 0x1cc473d8aa51936 0x2f240f98ef9153e 0x1d7c77c8a97189a 0x40143988e7b154a)) (q (w 0x2a5451c87230e92 0x146c28c85051e6a 0x2f2473b8a949793 0x3fe410c85190a36) (w 0x2f2643489028433 0x3ed2802c28f1fa9 0x3ed62fa85f10062 0x180a6f3c2c51bcd))) (q (q (w 0x3e52804c691042a 0x146c4a94f958cda 0x5a10cc2190a3e 0x1012805c56b0ade) (w 0x146c50e500da00e 0xa543ce42198432 0x403e28f8962852b 0x27c2808cbbb1689)) (q (w 0x15bc4e150138d52 0x2b0473d8af69387 0x15ac8058d1aa02b 0x3f4e1dd8fd29a37) (w 0x405e18184fd0ef9 0x190a7eac2af1fa9 0x216c2fc5019889e 0x8945db501b90f2)))) (q (q (q (w 0x30967c98c24976f 0x355280ec6411531 0x3354215501f9db6 0x408e14b8230a043) (w 0x38fa812c24d0492 0x1cac2b28ddd17c2 0x158c2a98822a04f 0x40ae26d85d4a053)) (q (w 0x30da816cb971bb9 0x19043ad4c378c8e 0x4140878898a05f 0x3d162d08f44a063) (w 0x36ea1c3c1d3070d 0x1b9c69550339616 0x34c81ac5650702 0x40ce0e69032a06f))) (q (q (w 0x40cc1eb82b70835 0x60c10e8eca87af 0x1c1c3808d2307a6 0x3eac7658ed48307) (w 0xf4e16182b715da 0x348e0f581ed0489 0x2a5a765ce9f1571 0x7341eb4ed5986e)) (q (w 0x114c22887fa87af 0x1fdc057889888a7 0x90c424806700c2 0x1fee1098215042e) (w 0x1b1a7d5d02d10bd 0xacc20244d389a6 0x20141ff502d836e 0x40ce0db8406900b))))) (q (q (q (q (w 0x40e62b4856d13c5 0x3cce16e83371e65 0x37aa756c2b31d59 0x3e9c1cc83890796) (w 0xef475843898386 0x31de1598c769bd7 0x3f1c20e8f410831 0xa8c1994f418392)) (q (w 0x3f1e0e489949f4f 0x40ee568862f15e5 0x185a79fc7331e7d 0x2cbc3aa503d8d56) (w 0x42c6b5503f9776 0x1cc69b50418386 0x3f8430c504382ca 0x3400988989fc3))) (q (q (w 0xcec7a95045802e 0x9940c4903c9ea7 0x1a9e35386d8a07b 0x25fa823cb6d18e5) (w 0xf7c5d15049835a 0x19860d0866087bf 0x3b925d1c6371d8d 0x42c09e4ced99da)) (q (w 0xe961a983a49d8f 0x3612825c2dd1bb9 0xbb442e504d839e 0x3aba827cf9304ca) (w 0x1a3c2d65051855e 0x42c6e583228b5b 0x374638432387ca 0x372e8238c3c98e3)))) (q (q (q (w 0xc0a2a5c54b02b9 0x2d8616e83b716c2 0x247a042c49d0109 0x1cbc767449d85ce) (w 0x38763de8e1c923f 0xf62601c7c71805 0x1f4c0f143d98f96 0x3b3e39c834e83c7)) (q (w 0x3da613c719184d 0x1d0c79940f78e92 0x3d4e38f8f529e67 0x2e82640c5ab1901) (w 0x189c6b04ba18e8a 0x16f619b85bc9ac3 0x3cc23cbc72b0f2d 0x18841204f318e7e))) (q (q (w 0x2c8639f8b208483 0x98a649c7251925 0x1ca417042638e7e 0x17b639085ec85c3) (w 0x30ca6e9caf11ba5 0xc642094c3383a6 0x2d606480b48827 0x38fa735c7251cd5)) (q (w 0x1c846484e3f8e4a 0x40263a390089923 0x383a7cfc7251f3d 0x2c5e64e0f866e) (w 0x31f63928c7c979b 0x264241ac7431069 0xb9c6e049918b36 0x3e00780969b83)))))) (q (q (q (q (q (w 0x8da04bc6551f29 0x108c22942378caa 0xf4e16783d28847 0x16b2229c73f207d) (w 0x3c5444745ad8cae 0x38f638f8e3c911f 0x522695c0d31a55 0x1cfc3aa41498e56)) (q (w 0x3e5678a8fe88eab 0x33b2041c3a10105 0xcdc5b04ced8c42 0x1fee54d87fa96c3) (w 0x2e12773c7251dcd 0x2e827f4c7350742 0xe543b64ba18c4a 0x379e0dd8de68edb))) (q (q (w 0x31f25e6c1d51799 0x11e40074c7d8702 0x3d063eb8f40801f 0x35523fdca690ff5) (w 0x72c09f503f8dd2 0x36160d08d84a08f 0x37a2829c4af0c29 0x18a44b0505589b2)) (q (w 0x1e3c13e841ca0af 0x416628c8ca284fb 0x7cc0fb81f50ff5 0x416e73b90588ff7) (w 0x2da282ecd570c0d 0x372c2004b699bbe 0x377e3b288229b97 0x24fa82dd05b1fed)))) (q (q (q (w 0x4da82fc1b1036a 0x34c50e506180c6 0x34c4c1506392f6 0x419e34a87a2a0cb) (w 0xc5a7f9cff30745 0x2374431431783b2 0x41ae28e905aa0d3 0x40f2836c3b713ed)) (q (w 0x992341cf6b0d06 0x376e39a8c131bb6 0x3dae31886231531 0x3dac54b862b1591) (w 0x276431889cc9ed7 0x1c243818790a07b 0x41c60e78c5aa0df 0x2a62839c0eb1e65))) (q (q (w 0x212283aca9f0c4e 0xd9c1b8866320ce 0xbfc0fb89c4a0cf 0x419a49ac729126a) (w 0x7b419849c5a0a2 0xeb463f506783de 0xaf40544c7f8606 0x1f4c3dd8ac6a0ef)) (q (w 0x10048288404a0f3 0x62c67280a6a0a3 0x14c50d418b82a2 0x8425dbc641176e) (w 0xa0e12288770506 0x286a83dc29904c9 0x62a83ec42f0856 0x21220c5c077037e))))) (q (q (q (q (w 0xc0a83fc36d06fa 0x35bc0cd508185be 0xaae25984b10556 0x35be1b882b116c1) (w 0x248a841c153002d 0x4147d850858566 0x28de6598a369f63 0x1732843c08f014d)) (q (w 0x136c6bd508989c6 0x2e8e3998ba29af7 0x106c20e829f18cd 0x1b6c33c8282a117) (w 0xfba0c4c63f0312 0xfa2141c25304ae 0x349a36dc25304ae 0x164c77e508d8e12))) (q (q (w 0x42460a28844a11f 0x18527c8cf9120e9 0x18a450350758966 0x1f52849ca0d13fe) (w 0x167480947d583b2 0x2f9e5f38dda8b3b 0x114634784511689 0x319a347c0631131)) (q (w 0x2ac20e841b054a 0xa96166806903aa 0x7ac0f6825111f5 0x94600a800b0022) (w 0x236e32a865711b5 0x2a921d7c3af1019 0x18cc51c4ddb8c66 0x12442f75013948e)))) (q (q (q (w 0x18c45295095892a 0x18c44c0509794b2 0x376e6ed8af6a133 0x426e4bd86331311) (w 0x427652d862b14a5 0x427e570862b1549 0x17327e3cfc713f1 0xdcc72550a183ae)) (q (w 0xdc47e78d609c97 0xab42444d618562 0x98412e8be69f9f 0x194e1128652a147) (w 0x246a852c06111e5 0x284a853c1b1036e 0x16c00f506da0da 0x7dc21d80d100de))) (q (q (w 0x20341b38300803f 0x86c41f883b03ee 0xc7c07e82e10e52 0x219442d8c1f01ee) (w 0x1aba02dc33705ba 0x3254121406f8972 0x1dc10190030572 0x3de03481cb0016)) (q (w 0x3f657184cd11b5 0x1d6210dc3751885 0x156c55e443b9716 0x282c38382d28d5f) (w 0x282e2968a9a91b7 0x2ab408980b31411 0x1c1473d4c9595ae 0x25742978a9aa153))))))) (q (q (q (q (q (q (w 0x282c5738c952157 0x149c54d4a0b9486 0xd147258984992b 0x289c0e78879215b) (w 0x182c7cd88df1192 0x26ac1d688850e76 0x29bc66a8ae70426 0x39ec5f18e3b065e)) (q (w 0x20dc32c865713c2 0x1c142cc8d410896 0x1c2c6668a5d0e26 0x182e52181131ab2) (w 0xd52478c8f10e9d 0x1d6c380850f1e6e 0x16643e18e7b2152 0xd542988ae686ab))) (q (q (w 0x325455e860b12ba 0x182e5058aef155a 0x282e5138e6b14b9 0x35c64acef11109) (w 0x3e1c09c88df027a 0x19547358381130a 0x2a6a666c1130cb6 0x196432b86030c56)) (q (w 0x187c07e8a9a9c77 0x35cc7ed8d5c81fb 0x196c3208ad70e7e 0x15e43d04d5d8c3e) (w 0x3e6e1998be3075a 0x2eec5978d5d1411 0x1d6457180fd11ae 0x39dc3968e85157a)))) (q (q (q (w 0x3bbc50440fd8226 0x14442898275096e 0xcbc38387130eb2 0x10dc70c4d5d8226) (w 0x2b2c54d87211c33 0x187c4f28ad71a22 0x1e8448788b70cb2 0x33343574fdb8cae)) (q (w 0x196c4fe8c910d5f 0x33343ed8ae2999b 0x2b2c5138e6b14ba 0x2c747ed8d0f1936) (w 0x196c32a87a1121e 0x35741d682130cae 0x1812666c0fd15d6 0x184456b873f1db6))) (q (q (w 0x112c38287590c3e 0x33342bc85150a22 0x44c32c86570cb6 0x18166ae83ad0426) (w 0x144c13a84b71ddd 0x1d6c3828e990a22 0x357419386050eae 0x1abc3bc43278226)) (q (w 0x3e6c4878b1d1bde 0xcc41738a270e4a 0x195407e8aeb064e 0x3f608986570cb6) (w 0x44c46f8c950279 0x3d6475b8884864f 0xc9a302c35306ba 0x7641f6461198de))))) (q (q (q (q (w 0x18442948abd1322 0x38ec56b822d0c0a 0x84c3ce8911118a 0x353c5808331075a) (w 0x195c32d89e105ce 0x2b9c39c81130f32 0x42b452e460581fa 0x245c0ec81cf10f2)) (q (w 0x3e6c19389ab075a 0x8947d889910666 0x2b9c089865713c2 0x2db43ce461181fa) (w 0x26ac4c283bd1c96 0x195c32d81c5039e 0x1abe2778b888cb3 0xc9e089813d064e))) (q (q (w 0x76452e83450cb1 0x2b9c39c8611064e 0x14a455e432781fa 0x18145138a09064e) (w 0x3f652180fd15ce 0x42aa193c7050a1d 0x3f6556860b01fa 0x86e0d383bd0435)) (q (w 0x16fa302c4371a55 0x1a2c3d145838b06 0xf343f888928b7f 0x2b143ec8af48c17) (w 0x1e7435b8e6a8c23 0x214442d8b2f1212 0x1c9416e830316c2 0x173232cc7430ebe)))) (q (q (q (w 0x30f23bcc59f1e0a 0x44c19a49e181a6 0x144c2d48460866b 0x19247514a438a22) (w 0xf0c10a901e95af 0x2f843c04c958e86 0x1c9406985650606 0x1d0c78c47818702)) (q (w 0x2f041c28cc2999b 0x34621c2c39116ae 0x1ef47274391853e 0xd5c0b3815696af) (w 0x2a821abc185017e 0x34664b18bc18a5e 0x35762b485cf038a 0x38ee549852f12a9))) (q (q (w 0x11e427186d11f01 0x15a4396878d08e6 0x172c6ae8e4f8ed6 0x35762b485cf038e) (w 0x3c3a75bc53112a9 0x173c6ae81851eee 0x2f0c75b41858ad2 0x7146ae906b030a)) (q (w 0x3ada0c2c5690b9e 0x3cdc2304d5da0d6 0x418c5af8a1c9d6f 0x14b45298daf18be) (w 0x11f430b803503e6 0x428c04286d10d96 0x55c837879304c2 0xd5c089812d0262)))))) (q (q (q (q (q (w 0x3ddc79b80eb017e 0x6142768bc31cf2 0x3fc422281cf1ea2 0x172c2e781d709c6) (w 0x11cc2b4876b08f2 0x7b413240859e1e 0x48c23086171c42 0x1b2c7bb850f1e6e)) (q (w 0x41bc3c986810da2 0x13b45e1815502ce 0x6142e585cf08f2 0x4c62b4876b02a6) (w 0x14c40b3c52d12a5 0xf2436984168d03 0xd5c09181570f26 0x2f0c7bb8f37017e))) (q (q (w 0x74c0c285cb09da 0x1a021e4c5690b9e 0xf240ee4085810a 0x95c399868509c2) (w 0xd5c0ab87910f26 0x1dac2398f77017e 0x6142b485cb0b9e 0x4c427141579786)) (q (w 0x11cc23c815703a2 0x4c62b485cb0b9e 0x28a0abc4e11c9d 0x238443c8ef5186e) (w 0x2adc314868d0d7e 0x247c52a8f491556 0x138c3428ab103b6 0xd94332828702ae)))) (q (q (q (w 0x2a4c39687910f1a 0x4c455989a312aa 0x173c3b5847308f2 0x6142b485cb0986) (w 0x2802098c08520d6 0x3cca0abcab31df2 0x292416e83371f56 0x298c4c58afb030b)) (q (w 0x44c3c88d1516fe 0x3bf47bb80eb06ae 0x55c2768bc31cf2 0x3d440e781d709c6) (w 0x11e483580850262 0x172c2e7876b08e6 0xdcc4e740858ad2 0x55e15383ea8263))) (q (q (w 0x7760d981a71239 0x1f5c1abc5910109 0xfae82d8ab28793 0x39dc0ec83c91aba) (w 0x1a168358a00882f 0x2802365d06b13a1 0xf243eb89d116ea 0x10621e4d06b082e)) (q (w 0x38141ca820b1f72 0x105e45b8e02872b 0x39dc368c5311781 0x1e4e21b8e028da7) (w 0x1b4c5afc68112c5 0x5c07446d39cee 0x35ac08985b096ff 0x138c0f28c672082))))) (q (q (q (q (w 0x1f5c2e78dd70baa 0x1f540ec84130792 0x388a1e4c6d31396 0x360c3654413a0d6) (w 0xf2636983c90b63 0x1f5c2d88b750d09 0xc5a365c6d303b2 0x1f5c2d88b75072a)) (q (w 0x3a2a18bc6d303b2 0x272c18b86cb0226 0xf242b885b116ea 0xc5e3eb86d303b2) (w 0xe56287870f0c39 0x1ccc2fa870f0a1d 0x12bc00984608793 0x1b2e2968a1c8b63))) (q (q (w 0x13746f446d3945a 0x272e2cb8f0c8fab 0x371426e8f97010d 0xe6463382a52116) (w 0x106c1288bdd027e 0x27c1668069083a 0x5a043c1d90fae 0x3a409784611a72)) (q (w 0x1db4720818918b6 0x2f741c8825d04a6 0x1f5c15b841b054e 0x2dfa04fc1d91d22) (w 0x27c27188cd0ad2 0x2f7404381d90eda 0x27e3eb8e91056e 0x249c49c89bb1249)))) (q (q (q (w 0x3e442088ae8313 0x7d434980891952 0x7c59783070f4a 0x221c445882d10b6) (w 0x10dc235888d1112 0x2bcc568872b0e86 0x26c45508afb1316 0xeb416e89bb15ce)) (q (w 0x14b451c42a58986 0x1b4a420ca490733 0x18ec0c48841054a 0x1c243ae86170c3e) (w 0xa2c3b683170842 0x96c3df83890722 0xa9c20e836517ba 0x7643eb82b70836))) (q (q (w 0x7643b686d2910f 0x211407c87f09117 0x7c18381f50112 0x2234444882d10b6) (w 0x2b443b3843708d6 0x26c45508afb1316 0xa9416e89bb0cb6 0x187c0c488411116)) (q (w 0x1c0c38b87330c2e 0x2e2422588870f1a 0x3f0c27780590a26 0x15e407480af020e) (w 0x173c26184db092a 0x27c241856d119a 0x150418b8421018e 0xe4414580870eda))))))))) (q (q (q (q (q (q (q (q (w 0x2f7412d87bf0712 0xa9c1d6841d06ca 0x3a443eb82b70836 0x2e5c7a9401f83b2) (w 0xb7418f885f01a6 0x6447c87430676 0x41c60c88e71512 0x7c09c8ebb01d6)) (q (w 0x1efc3b68541062e 0x10741b28bdd04b6 0x1f5c15b841b075a 0x78200fc1d91d22) (w 0xadc1c8801f1f2e 0x7e74881d90fae 0x368481e80d31375 0x27044de89eb12da))) (q (q (w 0x319c24a849103d6 0x79446683650736 0x1f5c2a083170ada 0x411202cc1d90eda) (w 0x1644f1809f8a5a 0x1f5c1ab8541003e 0x1c7c3a7401f9d22 0xf2469940598676)) (q (w 0x312c02c40af8c3e 0xe6402cc2dd0676 0x145407580af1a3e 0x13ac05a4189875a) (w 0x2094821907f0fee 0x1e3c33286c311c2 0x1a3410a82170e66 0xe541248add0c96)))) (q (q (q (w 0x2b9c28a80eb0426 0x1b0a05ac1a315e6 0x1e3c56e86650d1a 0xc920f2c7331d2a) (w 0xb7405a81e520d2 0x26c457d898b15e6 0x10840c48a491272 0x187c1d6851501d6)) (q (w 0x150418b86d30792 0x153c25080870eda 0x130c6eb8f850ae2 0x145408684b313e2) (w 0x9f420e82ad0832 0xc9c67d846f1d22 0x165c0ec85d3095e 0x2b72043c7d7003e))) (q (q (w 0x21c68f8a490e8e 0x31c1af827d1d2a 0x19c0f0802f16e6 0x11dc20e84190036) (w 0x33ec2a0831718ce 0x27c4748846f1f0a 0x145408381110966 0x1f5c2e984af064e)) (q (w 0x21e00f859703b2 0x347c05783c500b1 0x26f44f5899313e6 0x145407581eb1382) (w 0xadc1c8824280b3 0x21c03381e1005e 0x444083805908ee 0x12cc28a89f1021a))))) (q (q (q (q (w 0x165c2e98f85095e 0x1db400f846f19f6 0x15040ec83171d22 0x14c4475401f8fae) (w 0x259a043c01f00b3 0x1e32057cafb0a62 0x1e0a05acdd11716 0x1e820c4c77f0dca)) (q (w 0x18520f2c5810d26 0x1fba13ec6a908ae 0x40c34742a58b32 0x4e475d89a11256) (w 0xf441974389827e 0x1d7473f85108723 0xec303439b8e16 0xd5c5e390448077))) (q (q (w 0x11ae389850e8793 0x1606215842d0a1d 0x1a2c34e879d1195 0xedc3af823c8c0f) (w 0x172c2a78e3e847b 0x201443884c3163a 0x39bc287468f87fe 0x1ed4380870b0ea6)) (q (w 0x1f0c34783ad0f66 0x199c11e88cb0b32 0x212c46886768d1f 0x1b0e3ec8c608cef) (w 0xf2369ce2d10dd 0x6545c9476d86e6 0x1dfe1ba803c832b 0x10660e98b0b0831)))) (q (q (q (w 0x122a3c1cf650ead 0x4292245c46f0922 0x19044fa449180ce 0x1f5e3248d228f7f) (w 0x7bc12a87310751 0xb621d4c26103d6 0x954122902500d2 0x96c0f681eb0022)) (q (w 0x275443c903284ab 0xacc7b9868f11c2 0xcdc008800b002a 0x4f23f7c62f06ea) (w 0x101c1da81a1166e 0x1b04470887907fe 0x23ec1288069055a 0x141431786670fde))) (q (q (w 0x2c6c188e7066e 0x1fbe1ba80150022 0x22543f7881b13b1 0x27bc00a80110016) (w 0x2b5c44a47ef9ef6 0x2c3f788d5100b 0x20123f7c0150022 0x2016008800b002a)) (q (w 0x1b2446c88b70f25 0x5434789d5099a 0x1c9419b80110016 0x1a3e333862906ea) (w 0x94615682b304a1 0x1a3c12a864713b1 0x279c4dc82510bf6 0x360c47389ef100a)))))) (q (q (q (q (q (w 0x22647bd83a911f2 0x440058015114a 0x2774320861684a3 0x1fbc34589b904a2) (w 0x7b47bd83a911f2 0x2c44c88a503e2 0x2252128c0150022 0x272411c88d51df2)) (q (w 0x2c0088c9b11f2 0x34547f04255802a 0x2754473825513ba 0x267c1f6803d066a) (w 0x96c0f881ed03de 0xdd412889f304c2 0x544528c9b11f2 0x20fa0f7c0110016))) (q (q (w 0xa3401f80b1003a 0xffc7998c170606 0x245c43c886510b6 0xb7419b85bd0c0e) (w 0x2c00a8743076e 0x1c943af89c90022 0x34544ea89dd06ea 0x277430c8617172a)) (q (w 0x27cc12d81f103da 0x1f5c156857e83db 0x7b411c88d51372 0x23e40f7810d17b2) (w 0x5445289c91936 0x9444f980110016 0x5467c88e683db 0x22520f7c0110016)))) (q (q (q (w 0x8e446a82558c92 0x2724008800b002a 0x986320889484b7 0x2c00a825b13ba) (w 0xea44de425b8022 0x22943bb81ed04b6 0x27cc008800b002a 0x27520f6c1ef04a2)) (q (w 0x94673b81ef8a4e 0x226212dc6471129 0x54005801104a2 0xffa0f6c1ed13de) (w 0x146c44c425186ea 0x2744008800b002a 0x7b64a289eb03da 0x225219ac6791745))) (q (q (w 0xea6008800b002a 0x2c1f6c52d1131 0x3dba303c011002a 0x2d1c3ce468f89ba) (w 0x1f5e38c875f0e72 0x27c23f7cb4b0b1d 0x13742e648058b32 0x7b630381ec905b)) (q (w 0x221e3b487bb1a4d 0xb7406580d50009 0x6a442782b49113 0x1f4606587d0856b) (w 0x145404d84bb032d 0x213e25784608137 0x219c489850708f5 0x1d7c80c88c3118e))))) (q (q (q (q (w 0xf1459045078bb2 0x331445a899f165e 0x23943ab87050f26 0x191c44b86670a0e) (w 0xb743a389e70752 0x27bc44c87250c3e 0x7b43ee8e9f1cee 0x54008800b128a)) (q (w 0x141e063813e8753 0x5474f82550751 0x9560f680110016 0x27541d4c5271399) (w 0xc9a12ac9f304aa 0x7642cc85d3109e 0x149c28d89d511ca 0x9543e282d31132))) (q (q (w 0x2c00a860713d6 0x17ec0f689450022 0x360c28d89d084ab 0x2c47389cd128a) (w 0x95612a80150022 0x26f43038cb913d5 0x27340f781ed04aa 0x1f2c2cc85d283df)) (q (w 0x181e806881084ab 0x2ca2445c3bf1c35 0x396c300488d8676 0x14bc0f748af8c06) (w 0x543ad864111d2 0x27543ee80110016 0x4400588990752 0x22621d4c9b9002a)))) (q (q (q (w 0x2c00a88d18a5e 0xea61d481ed0022 0x1b024ddc4930b9d 0x1884346875f1026) (w 0x14c454448138cce 0xacc0d984069383 0xedc62384889393 0x2a224f3c7190ebe)) (q (w 0x5400583a907da 0x4345dc400b8022 0xea600585808023 0x23b43a786332089) (w 0x1d0c38e833f1c56 0x2b5c73b89e295af 0x11f4075811311ce 0x15e4005847108ee))) (q (q (w 0x23447c783a90a26 0x11c423b842b08fa 0x1602594c00b085a 0x2ca44658b4b8b32) (w 0x1a343eb4b298016 0x22525bac33f0c4e 0x23e406f813f00d2 0x3c8c48b88651e66)) (q (w 0x144c075811311ce 0x6a47c78fa511f6 0x232c4cf81a7034a 0xea42bc85990b36) (w 0x10ac23e8b291156 0x2c216847108ee 0x10ac28943a98342 0x2cdc594c00b085a))))))) (q (q (q (q (q (q (w 0x209c0da81ab1f1e 0x11c423b847d0752 0x1df21d4c5050016 0x2c5a54b7f8aa6) (w 0x2d2c29388269697 0x2c23e847108ee 0x11f42388477208a 0xdd478e4b4b8016)) (q (w 0x14ac4754b8b85ba 0x2e8e29388989727 0x11f42d985af0b01 0x2ee65a5800b08ee) (w 0x17925e3c64120f9 0x17647698bdd88c6 0x225c33387210c86 0x1d7c30f86471132))) (q (q (w 0x225c79788f8988f 0x311c3ac872f0e62 0x244445b8b1d118a 0x2f1c4748deb121e) (w 0x39dc455875f112a 0x2ee4413850f0af2 0x11dc215847d133e 0x232c005842d08e2)) (q (w 0x10b42158df71696 0x15e42c04bb98016 0x23a43208614978f 0x10bc3d08eb10d16) (w 0x209a625c00b0856 0x48c29a850f0b36 0x2ee48228513024e 0x11c423b842b08fa)))) (q (q (q (w 0x27064e0800b085a 0x11c423b847d15ad 0x2b5e5a588cb0016 0xdec47c80df1f49) (w 0x39dc09f88ab06ea 0x23ec44a806903ae 0x21bc20084050566 0x11c423b847d1c56)) (q (w 0x311c4744bb98016 0x22dc4628f27188f 0x243c48887311936 0x39dc62588f91156) (w 0x278c5dc80a3066e 0x44c2d788e715ae 0x10ac28980eb021a 0x2d2c46583a9085a))) (q (q (w 0x11dc23889c11f1e 0x16042bc800b08fa 0x2cdc28943a98016 0x27047c783a9077a) (w 0x10ac23e8b4b1196 0x2c216847108ee 0x113441143a98a0a 0x2cdc1e288e69383)) (q (w 0x2b5e59485050226 0x2ca6544805980b2 0x1c6441380871155 0x1ac229bc74f0a6e) (w 0xa8e30c86150546 0x10ac15182611651 0x2c23b8799085e 0x15e476742618d6a))))) (q (q (q (q (w 0x23b4455850f165e 0x2ca2043c537010e 0x11dc1d48de11972 0x1024005847108fa) (w 0x2c238847708fa 0x22ba29bcad711d6 0x2b5c5c94b2990f6 0x1e0c4628da29727)) (q (w 0x11ec09186211222 0x166c28988ab112e 0x1f74396872f0af2 0x3784216842b0a1e) (w 0x1a3456b83ad0752 0x209c13088e90e7e 0x11f423884771726 0x189c04341238016))) (q (q (w 0x209c0918a89068e 0x3784216842b1726 0x11c423e84770752 0x1a3456b88eb0016) (w 0x23e413088e90e7e 0x32dc20440878a6e 0x2b5c47583a91bc2 0x11dc02c89e3010e)) (q (w 0x166005847108fa 0x144c08988d111d5 0x21e005842d0856 0xc7c0518641188d) (w 0x244443288b7118a 0x2c1c16e8917121e 0x150463088ab11f2 0x15e428980eb1d3e)))) (q (q (q (w 0x10b4215850f0fba 0x11f423b83a91bc2 0x1d0c02c800b08e2 0x22aa091c08711ce) (w 0x3c5a130cb071c5e 0x96c5d2434785ba 0x1cc42ad87591922 0x22ac3af834711f2)) (q (w 0x243c4328b1d1c5e 0x2cdc4758261122e 0x10b4215851301d6 0x1641d48de10a0a) (w 0x209c04388e70e86 0x11f423884770246 0x1e642d781790016 0x2c23e84770246))) (q (q (w 0x2c5e3800b0b02 0x16404f8a8880b3 0x2c23b847d08e2 0x21e58a88e680b3) (w 0x232a04fc5990a1d 0x60a02cc0591696 0x3d8c44a425b8f96 0x18a431788e9174a)) (q (w 0x11c423b842908fa 0x862130c8990016 0x388c13082f5110a 0x11f4238847700b2) (w 0x388a130c8950016 0x11c423b80590a36 0x16644c800b08fa 0x187430a82250ca1)))))) (q (q (q (q (q (w 0x10263838d50868f 0x3e2cf81c5001d 0x3cda214c5971e6d 0x7645a845378b22) (w 0x1dc434186148b5f 0x1a7431f87090ede 0x90a30ec7c71dfa 0x38447246518446)) (q (w 0x43c5c0468381b2 0x41408788e48ee3 0x22163e18f448f07 0x232e723800d00b1) (w 0x378a468cb1d0311 0x24f2473c4d909ba 0x17c5e548e983ae 0x2b425a80a495af))) (q (q (w 0x2cde2d28f76962b 0x2d2e3928375191d 0xc045a8c6f713f9 0x22fc45d885b120a) (w 0x2e0639286671dca 0x2e4e52f82ed04c9 0x185630a84bd0a1d 0x12f625c84bd0a29)) (q (w 0x18625dcc4571981 0x2fc0b84bc78bb6 0x15240ae4bcb816e 0xe0c337818882bb) (w 0xdec0d784068707 0x311e3ec8f468a93 0x172a625c5911eed 0xc1a62fc4d70fb2)))) (q (q (q (w 0x22ec42d890516a2 0x199c3928ee5117e 0x92413a90249177 0x323e2938aa498cf) (w 0x2ee01780bb0855 0xcdc0d680cd1879 0x12b43ce4cc185ba 0xfc597860b1e46)) (q (w 0x3c74437801d0192 0x38dc2008b4b187a 0x1d7c16e833717be 0x1c941db8cc10e86) (w 0x166c5df460b86f6 0xed419b8b2a9697 0x3dec73d8ac49657 0x33063e386e0977f))) (q (q (w 0x36d267cc1070a25 0x12c62a284b10926 0x28541d6885d132d 0x1d7c5b5879f10aa) (w 0x23479847418e82 0x2cc4590408d9026 0xd941d6877b10ab 0x234156841d0836)) (q (w 0x2363af87210cce 0x3c8a34bc6970ead 0x27d2691cd05182a 0x8644fa4d399df2) (w 0x1d6c6a8c61f144e 0x236234bc697143e 0x13646da48d191a2 0x15045174d5d89ba))))) (q (q (q (q (w 0x1cbc79689f49ad7 0x36863898cc49b07 0x368e239856f1dfd 0x28726dacf2713e9) (w 0x289c10c8dc58c5e 0x69477689709bc3 0x28541da84030342 0x287c4c88113132e)) (q (w 0x4fa6f0c9bd1bc2 0x24940178de383ae 0x19c15682b3049a 0x242443c8de09bef) (w 0x37dc3af86670ef6 0x34140e78eec9bc3 0x360c51189f51bc2 0x2de438b8e9f142e))) (q (q (w 0x3c945184de19b6a 0x28aa6f0cde11c0b 0x37866f08e219a72 0x341450f82b31ac9) (w 0x73c2888925132e 0x6842e381d7038a 0x3a7c50b875b11be 0x37846da8b790e0a)) (q (w 0x35967028d391456 0x33b2154c2a90139 0x19c6fb824903e6 0x9046aa821313ea) (w 0x28ac54086670c42 0x28c439f875b0fb2 0x360c51187211e4a 0x35945128e9f142e)))) (q (q (q (w 0x35963e787529503 0x2a065408a2f16f2 0x35ae51787cf1ad5 0x2406e8da31a35) (w 0x36d601480ac9a37 0x22e43c94de1827e 0x3bb468281891206 0x249432081d7144a)) (q (w 0x28ac33382b313ea 0x1c84540861f1a72 0x37de6c18a231ad6 0x3746828c4f1011) (w 0x20265118721018e 0x25c434b89ed1a35 0x28c42a487c31cf6 0x13444708d3d10f2))) (q (q (w 0x2494051864d102a 0x1c8409f806300ce 0x202435a8a1d1bee 0x35ac2a78a230cce) (w 0x20266c18a810c3e 0x249468288d11029 0x199c40481d7039e 0x153c6b58d831446)) (q (w 0xc9c50f4809943a 0x27b61de8c0091a3 0xfba404c8091c41 0x106c6c583ef86a6) (w 0x28c469e82ad083a 0x143c68d8e6f0f5e 0x187c00381131772 0x346e46f854f0eee)))))))) (q (q (q (q (q (q (q (w 0x346c69ec51b143d 0x2a043ab87010e0a 0x199c34b8a1d0e42 0x360c5118d391456) (w 0x1f742e984c31ad6 0x16cc4048ba7142e 0x96c73381249a37 0x3bb4518857705a6)) (q (w 0x2894326884f011a 0x288c2e984931a36 0x1ddc54080070012 0x1a5c2d98ba711be) (w 0x360c4048a170fba 0x49669c8a2b1ad6 0x1d7c5848b311921 0x44c5188a151a37))) (q (q (w 0x15e42588d3d04aa 0x265c69c8a2b024a 0x2e9c3ee88df0d2e 0x16cc50e8809142e) (w 0x153c6b58d831446 0x8643668a1e824b 0x1f0c73d87010e0a 0x2a0430f8007144e)) (q (w 0x1b364858b208963 0x3e7450a83b70f26 0x190c80c844b143e 0x187c7758a170482) (w 0x199c50e81250e42 0x28946b58d831446 0x12c45188a810c82 0x75c6f0412593ea)))) (q (q (q (w 0x130c26882ad124a 0x4942bc8ed3193a 0x28942588a310ebe 0x199c4fa864100ce) (w 0x2a0430f8d831446 0x27b2092ca1d1ad6 0x3882258c56506f6 0x35447924125824a)) (q (w 0x28c42cc8a1f1462 0xbbc68584609013 0x3bc447c84ef1992 0x3bbc74c4a819b6e) (w 0x1c143838c5b0a26 0x4ec09e85c70eae 0x165c0928db71502 0x28c0598a249503))) (q (q (w 0x28ac1098c01094e 0x32d41de8d05034a 0x1d6c3ac8a170fb2 0x166c4cb8a811d3e) (w 0x1c842bc880912e2 0x28546db8d831446 0x30543a044a7824a 0x1d6450b87071a0a)) (q (w 0x1c842bc88091d3e 0x129c50f8d831446 0x2a0640a8a1c8e83 0x129c50f8d510e81) (w 0x265c68d8e20894f 0x348c50b87dd0d2e 0x1c844048579094e 0x285a253cd831446))))) (q (q (q (q (w 0x265c34b8b6b0fba 0x23f459785791a36 0x1d7c69c8a2b1922 0x1a5e6c18a231012) (w 0x3bc43a0cd3d1439 0x3dfc09e80d711f2 0x73c34b8a151b6e 0x27d2253c125094e)) (q (w 0x4f406b88f900c2 0x28546db81cf1efe 0x15944b84697824a 0x1a5e2538697142b) (w 0x40a250aca15094d 0x2347f24c018d26 0x360c5118e9f0fba 0x1afc2628a1c982b))) (q (q (w 0x3f541b590290d26 0x2c7446e89fd188a 0x265c584890f1226 0x286410c8a1f0b36) (w 0x1d7c3908579144e 0x305450b8dc50cce 0x1a5c50a81cf13ea 0x129c4048d831446)) (q (w 0x1a5e0eb8fea894f 0x129e6b584a71c41 0x23743ad861f0d91 0x34142b28189120a) (w 0xacc2a08a2f0cce 0x73c261892512e2 0x173c2e58a1703ae 0x129c6c18a231dd6)))) (q (q (q (w 0x237454048099456 0x24946828189120a 0x16cc5d381d7039e 0x25c66c18a230cce) (w 0x1bcc45b8c4f0bc9 0xacc3648d2d11b2 0x28ac51186670e4e 0x138a4cbc4c30c3e)) (q (w 0x39ec38087af0966 0x28c460a89f4942b 0x24944cb8a17142a 0x174c249875b1b06) (w 0x129c515854f12e2 0x183446849259012 0x39ec7a487af0a36 0x35742a384d90eb6))) (q (q (w 0x25c42e98925143a 0x129c51588090a9e 0x39d43df8a248a8f 0x174c26185471462) (w 0x129c3ad861f12e2 0x199c404854f0e4e 0x28ac6c18a23145e 0x41c47c45478a82)) (q (w 0x151e69c85468f7f 0x190a3dfc1110f7d 0x112c51288098482 0x26f43df85151ca2) (w 0x285c3e78a2f0e82 0x28ac3e18a310fba 0x49425385470fb2 0x3dfa092cd831446)))))) (q (q (q (q (q (w 0x1d9465344a781ae 0x220443d88430af6 0x15ee59488448a8f 0x394408e81170b01) (w 0x21944628b108b03 0x2fbc6b58a208e83 0x143c42785d28f7f 0x3022214c5970852)) (q (w 0x2f745a24881834e 0x23f44818bbb1172 0x188470148d18bb2 0x1d4c752850e91f3) (w 0x1d4e3d987010e16 0x1e7448b87411221 0x1f6c68947418e86 0x25c61298fd6924b))) (q (q (w 0x2cbc2a3c547115d 0x28d423049979776 0x12fc15449bd9cce 0x12fe3e48efc8553) (w 0x28724facb23162d 0x28b409289490a5e 0x387a092ca210d96 0x4347bb46cb876e)) (q (w 0x15d623c85749293 0x18d2092cbef0249 0x2cbc334463583ae 0x1032334c68d1776) (w 0x1802206c7190e72 0x10472f4a158b5a 0xf5608683d4942f 0xca638983290a2d)))) (q (q (q (w 0x143c50cc44b0c01 0x1b2a50fc4e50df2 0x10c36e4a21964e 0x28962cc8b569447) (w 0x1a8e35185a71bf5 0xcc2513c45d0a25 0x2362515c2ef0232 0x20543338417882e)) (q (w 0x1afa516c7210c4a 0x18845a246e98dd2 0x3162518c73f0482 0x12ec0cf41db83b6) (w 0xbb4177846108f2 0xf445c78391044a 0x357c3aa419f9b1a 0x1c6411947559d62))) (q (q (w 0x28d63b78f488467 0x1ecc66882a71815 0x7442e64a818ed2 0x22dc58e89d69623) (w 0x18bc35f88d913af 0xa9c3584b278cce 0x2ca61db8ef28d63 0x1a3431084170d81)) (q (w 0x2d5e3178f72882f 0x73c00480dd1b45 0x25ec06f8952971f 0x32b43214ba7943a) (w 0x21ac44d4bdd9bd6 0x128c15984d508aa 0x28c47698c9d0086 0x1a3431082410c06))))) (q (q (q (q (w 0x199c3af85d90e7e 0xd4c13d907a89ab 0x3c445aa85128c07 0x226e08f8a4e90d7) (w 0x1c4c22586091c21 0x182608f85110a2a 0x2c02518c3531bf1 0x1cdc05e8a310182)) (q (w 0x37e405b8b00817b 0x2f438a835906be 0x2f639b82e70bb6 0x82c2f8828718a5) (w 0x1cdc2ed822904ca 0xcc2060c0bd002a 0x28c606082e7016e 0x82c2f882870629))) (q (q (w 0x3534132420b8e6e 0x30430b8a310416 0xb9c2ed8015017a 0x8347da8d48817b) (w 0x2cd44bd40c18e6e 0x82e5298aa51342 0x176c1168cd50c31 0x41f444a4a3185ce)) (q (w 0x176c06080bd1462 0x3afa05ec00b05ce 0x16446a40c18e6e 0x28c622e8a4491ab) (w 0x25a2522c4ed1859 0x43c4104b55834e 0x31b4537888e9043 0x18ec7464bef85ce)))) (q (q (q (w 0x38c46a4c09817a 0x30245074c1581b6 0x2f605e863b0c72 0x269231cd06b12a9) (w 0x2a9a604c92f0352 0x3c2a616c9550a56 0x3182116c22d08b6 0x109c572445b8f86)) (q (w 0x234c421880d084a 0x1ae4247826d0d36 0x37bc256853d0522 0xffc3a78c2f1cd6) (w 0x23bc4848da90f3a 0x2e5c42d8b2f10e2 0x1c643bb873910a2 0x10961ba83450ebe))) (q (q (w 0x1adc256853d180d 0xffc6d4879d0522 0x2cbc47b88790e72 0x123c3bb8def11da) (w 0xdd4617875f1cd6 0xa464778b1d0e32 0xcd2213c2ed06c1 0xb9633c82e514d6)) (q (w 0x83418882eb00b1 0xc82106c30d0e6e 0x3f02190c31f1f8a 0x1dea34dcc57149e) (w 0x210e1bc83ff04da 0xdec1ff8b49185d 0x53c0cd4a6b876e 0xb741e28c0e829f))))))) (q (q (q (q (q (w 0x1e0e089878295cb 0x252205dc1eb0175 0xf3c5ce41eb8b4a 0x252612b8bcc879f) (w 0x31c25cec2f50431 0x1c9c70c4bcd8396 0x9560ec8254989f 0x10ea20fc725083d)) (q (w 0x47c1c8443b8226 0x14de27685368723 0x222a62cc4ef19f1 0x169c686488b8e86) (w 0x32763918fb698e3 0x114211ccef70471 0x1c9c3c944518e8a 0x19de32a86768f27))) (q (q (w 0x1852618c7271861 0x43c7c1461588ae 0x27d62d389f4996b 0xe12668cf151fcd) (w 0x126424543858fbe 0x19a639f86688917 0xf9a5f7cf1517dd 0x1f4c1e443e78e6a)) (q (w 0x234631288d08793 0x287a50bc747142d 0xd1414846ef8dde 0xaae25a82aa8523) (w 0x279a10dc7250435 0x68c82149e78e72 0x22261e68888943f 0x2b7a02dc74900b5)))) (q (q (q (w 0x290267ccaa30c56 0x28ba682ca390c56 0x282a685c965019e 0x1dbc8474a0b8caa) (w 0x17844714d0d8f8e 0x310414b86168bc3 0x135c2604c418e12 0x25ec31589829a47)) (q (w 0x2a8c3198af49a5b 0x268431989ae9a73 0x5440a688ca9a7b 0x8cc1398c169a9b) (w 0x23dc42d871906fe 0x351a6a8c8ef163a 0x10b40434d4784a6 0x1f6c62440878856))) (q (q (w 0xc9c5404c498c92 0x179a6aec5990f7a 0x1c941814d5f84d2 0x32426b5c2dd0672) (w 0x14b454a4d838ebe 0x1c941c08b3c9b1b 0x41c08888f2967b 0x36a6070830c9b47)) (q (w 0x36de26c84dd2089 0x31343af8c111549 0x2df2608c1890efa 0x371650e87310e96) (w 0x3244255836b2051 0xac458e88dd1be2 0x3254798890f1226 0x4451c8daf0d96))))) (q (q (w 0x355422582131d3a 0x2a5c62682411012 0x8645498c9b0c8e 0x1f745298a691536) (w 0x1cfc3e78aa30ebe 0x2a947938a990d1a 0x2a7c50e87311cf6 0x28743988d070fb2)) (q (w 0xe5a50ecdc513fe 0x166479b43978b32 0x166c4dd8cf69bc3 0x4f40258b4a9377) (w 0x43400881c511be 0x1697 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,28317910084321058956377862563986749229162681122820),(5,163),(6,119860593524869),(7,8301967165713808564359),(8,1013428126947205273),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1139534415212847257),(19,13691822217),(21,125355601207437),(25,13691822245),(28,1324087980348203017),(29,886400735277397600360252645383),(30,4685909879624235917343),(32,108203214755541699262603271),(44,80273342496881),(45,589386673847065438610858665177499052711982),(46,87421443252359),(55,1080995317645107374),(65,626470203544961933733667250324),(66,1153060607929073883),(67,64985740238497216365363254),(68,389300641935207681905832873525591345864708),(69,38365811920806453636391324482660539411576364630033),(70,633883636688441236072824627301),(75,309519165997544756919495245870),(77,549710363109187388973622886534),(79,1148541614467727558),(81,1376313),(87,139654620971134),(89,1121523313090568342),(90,77380587570808036982833302),(92,8191075032088595030158),(93,896314743211597958),(94,127008962437301),(96,8892375604550803300525),(97,100067639189659),(114,824244503850426503),(121,269899643983874462139260510214),(123,6678482549341814923397),(126,7181353014),(128,9187518998431061581977),(145,616562149574230250707682844785),(146,1474612),(152,21103948891881104918316399135075590173),(164,19647332235247982129446937),(165,1270082716897075218),(167,67102393593621030745907342),(169,9224371956933029240979),(171,9372022455321329352886),(173,981889732597473426),(174,995397782834733202),(179,10201538584),(191,1071983720276615337),(192,1121527164670107745),(193,633902378175100719843279036585),(194,614073270296354544392610226198),(196,1711436585126035516),(197,557121078272726585324201902213),(202,75264672216047711417450593),(207,67102725662048600336883862),(222,16644374553),(237,68009752068145200797679752),(238,711647910324084761),(240,761196308224704645),(241,9335137996365679403184),(242,14093884491595690663998),(243,7261652348470038079605539724869670),(244,9445818456959444263057),(245,120410952949913),(246,12886237208),(247,10939588632),(252,1315079681447600132),(253,1315106069726666756),(260,99517413433477),(261,76773873806907768482488392),(262,8449455562004655816817),(263,5152348602382944499075917903282326),(264,1026919682631049348),(268,761166618121920564),(269,2576175541549805776640902447751193),(277,75264192600716641195188359),(278,9408879933364500881543),(279,1035923583082487942),(280,1035927981531652230),(281,14020097521899533074492),(283,279807395833728110513388732462),(284,38388006967746290789048373),(286,2576175538829464428093154095718448),(288,108505778346419773397311553),(296,96718677547956825762471984),(298,9408852905719489896601),(300,126457663250575),(301,631423475597468443238395732137),(303,93091900318794869966807076),(304,815231805896556657),(305,14093884496543895789647),(306,102266259734690),(309,2150158270771006118243477641109550),(311,2150098843603384418180325745795078),(314,118211594215559),(315,126941195826498353548787724),(316,1026918033095172228),(318,9408884439714182652111),(319,623995531359238162279860240532),(320,113260906135695),(321,1144019320927789214),(324,2393485283571957786742675004956694),(327,14093884496544902029359),(328,7646782895130054670844387771531317),(330,115457101795695838296924199),(333,557135889458790364289495687303),(334,1144046262788145329),(337,76775645027646455489872070),(338,1148557008301646014),(340,131402243891334),(341,34730280319139297086324912641604313245),(346,980482363435267818592701521951),(350,869296994543485073),(351,130872307921278477994967060),(352,72845455265533976401526924),(361,140204444647617),(362,14093884494345342033979),(363,126457663250599),(368,93091014645394101443641389),(370,9335151512112766689501),(377,79172421296209),(382,15435874401),(383,11363464596172608667668),(388,14130714927699797540944),(390,103366241058964),(395,139103321989303),(397,113643491687329515422146616),(400,6288274921542192701679705044205574),(401,5172633491494854327295388845072537),(403,134705074331846),(404,8191322751510859112615),(410,1139543212379906212),(419,614090803816416130059610931383),(423,14093884498194169970782),(424,130870721258093759498174490),(426,140204444491991),(427,1153060607929049303),(432,105015844151461),(449,14020088508101261893661),(450,72846082535908821832040607),(451,9408852893622244491421),(452,5903647235698736742416),(455,1139514621251829917),(456,968380035039117471),(458,8781690632659889864870),(459,9408979012007419895968),(460,12214804534),(461,115461677007078480159907902),(465,5152281742740121736583994464714894),(466,7084410015749225414812),(468,7932757550916841644097),(471,118780872779649556926545964),(484,76473450434700799683182664),(485,869299742987010207),(486,548888),(487,869295345141883030),(489,631424987086784337258376143010),(490,968380033428299912),(491,77380661164101506740494489),(492,1148555359034024095),(495,1148522919883980959),(499,633902378470167533840254664852),(501,139104865665144),(502,80273342496889),(503,9371806280889344049310),(506,111225861386504544165945392),(510,93391917921215851992055840),(516,1103482525362364551),(517,2150170654704944627616125928456236),(518,38388007003775639375806520),(520,14020088509751603486811),(521,1139530566855147724),(523,314471832996706020120186093616),(524,77379554359468629844836509),(527,1711436585125765173),(528,1491011),(529,262474421489161483201370275844),(530,765085332285368784425711026229),(531,860288146155643045),(532,77379738971038301327843488),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(538,886415545467305669203459891301),(540,15301386245),(541,9187523502031695700121),(544,11953940561512800755716),(546,15302492357),(547,63475357754257671850197139),(548,15302434948),(550,108203214796074095909396553),(552,108203030288100962368938063),(553,124826276857169123925016614),(554,12027664488512367419398),(556,999917328669024391),(557,140204444491957),(559,7896134314484615553175),(560,126457663250566),(565,122060220711091),(566,15053020595190753755202),(568,923326993851793540),(570,1693419988264484920),(571,932334193106534532),(573,14093884498193834369118),(574,986377388634980484),(575,13872496543862660833336),(576,2576165636215955190224169480740893),(579,933444573054567718107344601165),(580,96718751587136349269319728),(581,628946386297930151885222052014),(584,8264902537481343279200),(590,1031424932129742981),(594,933445177517486532621052477519),(595,1013396238090027155),(597,13577312604388730724423),(600,314474553190286936850955493405),(606,131406069620886),(607,9408965510005369061569),(615,131947905556497),(617,111225344864159682556985361),(618,172884213875438210139559112320511715639361),(623,72845344589573134576918664),(636,1148550411231920335),(643,87971198992405),(645,69521167678161807717236870),(646,14966907031),(658,1031424932129906845),(665,38388007003775639510040632),(667,123709756727431),(668,999917328065093785),(672,17181942009),(673,126035018123768025208995866),(675,19185017531999678667649133965369652763422021286116640177061954),(676,96718677547953526690521105),(677,1004404982089474194),(691,2515281263158786803703400460992540),(698,1135030266232430796),(701,32702415028987521927355516848328005818250493804588),(702,14462751817976295047214),(703,314474552710676099483480530992),(704,8523395679379462021252),(705,106389051208812818512216095),(718,1148557008704381135),(726,279808000370424893023302664236),(727,9408852909568585900185),(728,1035947775090065607),(732,96718234826099057001693229),(734,38388006895667805359087654),(735,591773725641465189799872036896),(736,76473782561664169179316385),(750,15436906723),(752,8376937259345317314067443151683621),(756,107598678058758090038738980),(758,107599010140684363212816420),(761,1062977070777794724),(764,29233467219286267020100236437038176639956897906694),(769,105016045478050),(770,309519165813126866773886803997),(771,18777576763039185704515063686598361120),(772,59487456038678643604649163526769541223),(773,314474552821352054828417941533),(775,77380144848956314797605031),(776,9482761497890326970464),(778,8560329705974398599375),(782,77077913371531361771659426),(794,1013402835159793809),(796,139102583455768),(801,13208440776058035019846),(808,6752301057431852613767),(809,1040435979809628329),(812,21104030014080092151882122247295901716),(814,96718677764131257546375213),(815,32040297616812779986280454),(816,11806776483217989402680),(817,14905541226988472623148),(820,124826276857169123924820030),(826,2271899778577775274351287710793772),(827,37480722248663321169739820),(829,77380144830940816776732848),(832,1245305),(833,7896021699202881994838),(834,16980295848),(835,1135039063399170237),(836,633901471333153050184327495884),(839,8302034744997187920017),(843,9445818456959310045329),(845,64987511364639416651161750),(848,8892375605650314879142),(849,1148557009375387855),(851,77380144848956864553672879),(855,8486515702030119624841),(856,1144046262788145343),(857,1144045712428351662),(861,9150292209824074612856),(862,761194658957279377),(865,136905372737717),(869,14093884496544365289527),(870,13171547294508356788286),(872,2031641),(873,11843381719552337100862),(874,108203399286036679835312166),(875,14056855885013754445856),(877,864796144030818462),(878,32038674285319895036256262),(880,77380661380308928101482672),(883,37782916805584028181168148),(884,13245271212161739063376),(887,108207052178212438181470291),(895,130568490055422470280331314),(928,2576168110282645202702860428959782),(937,5192928283219350957119112755003566),(938,7748766888976957276835357435682910),(950,4685909879623765975069),(952,824258248953766023),(954,1144052860663316671),(956,68010194853064910488985750),(959,4686035998006323879967),(960,37783433354930696478933021),(961,824242854582845526),(964,91819959591047),(969,13134568226422474448969),(971,11363464597822077575193),(973,9335115478367811158180),(976,1720444884026638398),(977,314470018906806646048475709472),(991,136901278269492),(1000,1787965339506745350),(1002,8302016732800855900305),(1003,38388007003778938716012600),(1012,5172638446277990141194655717916862),(1013,1751936540138848260),(1014,968374535937269896),(1015,2150173131189928875084353894891550),(1016,1787965337157812228),(1017,1153027620096827559),(1018,1042370297902406326266942881811),(1019,1823994134176776196),(1020,3318039),(1021,239586869357215350160862717411691260600357),(1022,2150158270771006118234128973406212),(1023,1751958533056086060),(1024,1032479775975929095683020595220),(1025,3514653),(1026,1148557009174143191),(1027,720662262310830213),(1028,38388006967746293205090369),(1029,2400525),(1030,1769972931565568044),(1031,126035017979635242799349786),(1032,111225344864159682557190192),(1033,38388006967746293205008432),(1034,111225787599526599590420497),(1037,16711983273),(1038,761196308224721031),(1039,3416349),(1040,1040432131183157383),(1041,262470492037476332793191841836),(1042,3547421),(1043,1008926177124515936),(1046,8302034753246612160657),(1048,3219749),(1049,3252517),(1050,38387896242220013063675951),(1051,122060220588179),(1052,3350821),(1054,3252519),(1055,30830043577577798159613956),(1056,16644489270),(1057,7708107968796210795440332832440365),(1058,1783483730447679532),(1059,114852565098911131977130029),(1060,1819512527466643500),(1061,1842030525603495980),(1062,14942340130748496445506),(1063,126457864577158),(1065,1121523314164293758),(1066,14056991010046415265854),(1067,2031713),(1069,3547445),(1070,855784546461016217),(1072,3449143),(1074,3547447),(1075,126035018231867610875183154),(1076,127243944051482240049889330),(1077,1035946125889290377),(1078,1148554810553598177),(1083,1044931881915957381),(1084,3547457),(1085,3252551),(1087,1153060608667254963),(1088,96718751334929821528743961),(1089,3318087),(1090,9408960997608909955229),(1091,1148557009375502524),(1092,421969742839342269609615743143273851691014),(1093,1720444884026351671),(1094,93696215663658443332821014),(1095,76775792421428668772040852),(1096,1121499673590669445),(1097,14610384314611744227394),(1098,92368775725188),(1099,1026900988382969956),(1100,80273342496840),(1101,8523364136590958207135),(1103,1080947483116970008),(1104,2535581006341135292622127065735221),(1105,3514709),(1106,864771401797632064),(1107,14020088509751603241019),(1109,1134987379439861884),(1111,59489565169092874325779411905010057288),(1112,3514721),(1113,1134990675491397656),(1115,3416421),(1116,3449189),(1117,309519165776233357734404456468),(1118,139653412757623),(1120,38388006967746293205008422),(1122,3449191),(1123,3481959),(1125,8855419053362740609158),(1126,9445746396615688069273),(1127,12064648055249806393410),(1128,7727890247903465320234632484626505),(1130,131951194325124),(1133,1148554807130644630),(1134,3481969),(1135,87971199107205),(1137,124826092412252981700476978),(1138,963850593599782998),(1139,9371959419221404950654),(1140,9371959387881565306896),(1141,684627416702812184),(1144,14056963984600561680440),(1145,1008886589873487968),(1148,107598678099293235598630980),(1149,657604719426961424),(1151,11806641322452408827960),(1152,1153060604975915181),(1157,3137893),(1158,111225344855152482161532945),(1162,1022576255735541137062188507191),(1167,140754200355045),(1168,604170053135926692917126078488),(1170,136905372786881),(1172,2454463750953809455401036138545184),(1178,419245490366227134823456305071734728589318),(1185,9408969986663605567636),(1188,7121222419309793493125),(1191,126458266828947),(1192,2576165636215955190224169480749087),(1199,67704494910301063121977368),(1205,1139511323186667673),(1208,70126110063690805383864486),(1212,1134992872366907445),(1219,945856316234855744563084771390),(1224,8523409190178344132761),(1227,2531777676972748915800324392997263833619170441431098130498),(1231,711649014467035166),(1238,75263934175139180162859165),(1243,14020097521897922011165),(1245,9445746393866707402911),(1246,9408875427566655824078),(1247,307042076661112988414421516332),(1248,32702415033070910310111986987623380248706257633324),(1249,9150598491985956544632),(1250,67128589932964404224782481017440477216),(1251,604183654621506695799975911572),(1252,96718234826097957221376017),(1253,9445746393866841620625),(1255,2576165636215955190226369040875551),(1257,299616552193046385068060434461),(1259,126035128867289459990233148),(1261,114861087508177387602190381),(1263,309520072839492420532810653728),(1264,2352920464969264934159934936055837),(1265,1117012568181407864),(1266,314470019275912684102266372134),(1267,63478344906699133715565043604680835127),(1268,8191322730618124664967),(1270,2576175539735826751410799204630559),(1272,1148557009174143198),(1274,9445881514500583710918),(1278,14020088513050473963580),(1285,14020390286112150470763),(1290,3991994022591623291395634858234270115495886892),(1291,7261870192367526728186649626689543),(1292,108206203191135883687157858),(1293,8560329705973257527465),(1294,1121520012541624372),(1295,386578382959305066761281567924922548912145),(1296,63476924660179302297729896441815949334),(1297,32039153918684608174850087),(1298,77078356133924276428005582),(1299,1040449725516660871),(1300,76473819180408546650243222),(1301,118209782268051),(1302,309519165776233364882236907537),(1304,8560329705974398378119),(1306,77380661375804228358594766),(1307,76775644847480476873769104),(1313,8486470663285670854790),(1314,9335151503865624060082),(1319,1040432131183288470),(1320,9224471041622993944754),(1327,869295345343234198),(1333,2576175539735826751408600114397213),(1335,9408663734191759048854),(1337,2454463750953809455402135918673952),(1338,108312164221061),(1339,1121530463808921769),(1341,2109620692288900960889202582781972),(1342,100617462005910),(1343,633902378470167539338148495518),(1344,77380661434358720095813794),(1346,139653278580805),(1348,1116972980930379896),(1350,1144014365272825887),(1352,20106967047816328580607980009158869009),(1358,14093884494344268242975),(1367,14093884491595489198127),(1375,1139532208202645532),(1382,725163659088871452),(1387,8560329678483520364679),(1388,12752183459),(1394,314473645684224953690861387807),(1396,9482765964655509372982),(1398,1148524020670759074),(1400,851279847053607069),(1407,96716463916146683877253149),(1408,104465887043734),(1409,14094316844858177626215),(1410,846776247090651269),(1411,14093884498194169839678),(1412,14093884498192558907423),(1413,869298643609600157),(1414,968389931113570457),(1415,9187509969790390550692),(1416,8302034753246813462673),(1417,1387141674270367769),(1418,7637744768020833730696),(1419,1148536116574019782),(1420,3383607),(1421,77378373722804218773110941),(1422,3416445),(1423,107603142224867673034735684),(1424,14093884498193834369086),(1425,1153061708313116883),(1426,544759509646406076895413289100),(1427,309519166034487785762796896316),(1428,96718751334929271772938265),(1429,11437373174605322559519),(1430,1148536116573626521),(1431,3383679),(1432,3137917),(1433,38388006990259340922232861),(1434,4686035992508765560861),(1435,120410952949910),(1436,9150598490336890331256),(1437,2535603292889062664220725840937040),(1438,93091900048575593386844185),(1439,134702322122872),(1440,1157562001754161216),(1441,1013397337601654920),(1442,108203214782563847118823494),(1443,14130750960895399886904),(1444,3121473),(1445,8302003220349753483417),(1446,869283249036984350),(1447,5645379301272462032926),(1448,14020088508101865996339),(1449,140204713124072),(1450,5829873724570430832665),(1451,111225344864158031679070225),(1452,15200626083974682902576),(1453,93998262389909286474366996),(1454,1148518522240098454),(1455,16644243480),(1456,314471831225602389870454898708),(1457,14130642861308592652320),(1458,1013428127752511638),(1459,14093884498194169970750),(1460,77380661434362020106969276),(1461,14093884496543291547703),(1462,3137857),(1463,564567155771003225575670390932),(1464,2629943),(1465,869296994543542434),(1466,314474553374970576210902892599),(1467,6235720160275651002503),(1468,136905640345652),(1469,9445872508951536042172),(1470,140753863901256),(1471,14020088513050675208252),(1472,309519165776233357734605922340),(1473,134698228056116),(1474,1098981675319402643),(1475,631407152995754114171500994708),(1476,8486515702034146181257),(1477,2535593373953062369972965936988182),(1478,3088693),(1479,8301958157964865118341),(1480,107598678076773038438522916),(1481,7121267466852751392918),(1482,1144046262788087982),(1483,3416373),(1484,9445872508950931939516),(1485,1148522920622260386),(1486,815244448400998487),(1487,77380144655277889642840224),(1488,13208364209366677250121),(1489,80273342496865),(1490,1026940575633997924),(1491,671075930386694168),(1492,7895931627206777421888),(1493,725165861937872960),(1494,76473782561672966145056988),(1495,725163654659670032),(1496,3449209),(1497,9002826357370692731013),(1498,9002835366219214913669),(1499,75264155684703895750516887),(1500,1040455223410835663),(1501,3383655),(1502,107900983300638041969311782),(1503,1148554810552713312),(1504,16643981337),(1505,1139534415481462938),(1506,9445872500154973159629),(1507,1044962122512515238),(1508,115154685855335948302827570),(1509,6936696433976968110220),(1510,8117414155484079988869),(1511,2576175538829538215070548445495328),(1512,9445818464106941358256),(1513,869294244422164616),(1514,968358042658701342),(1515,703187724824897537175839735820),(1516,10939973686),(1517,9371635123209427206198),(1518,314470925933374897526839713823),(1519,314456417236916848212670988320),(1520,3121461),(1521,999917327058518166),(1522,11400650854583918886972),(1523,77380587593326032837787810),(1524,1121499673590669476),(1525,14362091606),(1526,16912449633),(1527,9002875899716178198676),(1528,136905372475561),(1529,21104030021515892747557267085877198886),(1530,12214607926),(1531,10201341976),(1532,93696436785893249061896230),(1533,8302025743298712887456),(1534,2535603292888287675761057946026020),(1535,1376353),(1536,21104030014093996422269793254708199468),(1537,9408924968811555397777),(1538,711652310518341665),(1539,2271904730338006202848682145497134),(1540,8264852992934283845665),(1541,1153061709319880926),(1542,3137847),(1543,314473645684251975838515740710),(1544,7707932216071049655201506303475772),(1545,1139514621721690274),(1546,1080963426908545158),(1547,93091568025198314727579684),(1548,9371914347487110922366),(1549,1121496924677243028),(1550,93696104730989123407880230),(1551,93696104744503220824875046),(1552,11437553318590417379366),(1553,21103725755664602793293956060455157782),(1554,6752283043033209102486),(1555,14020097521899533074524),(1556,7010447377619986317336),(1557,1148554810352263394),(1558,123159664853078),(1559,14020097521899197399100),(1560,13134550210374361751588),(1561,8892344059559316570269),(1562,125357211033664),(1563,140754200338601),(1564,8855464076159572877366),(1565,118209513701471),(1566,2352920464969264934159934936055828),(1567,9445818464106941382829),(1568,631425288912419899384035377314),(1569,2535603292888877994092713793224736),(1570,114852565098911132782436397),(1571,136905372770529),(1572,1121528811319894185),(1573,123709756727446),(1574,1080989263283986504),(1575,1603340298196131913),(1576,125356539945014),(1577,1098981675453816996),(1578,864795044384989340),(1579,968374537145360519),(1580,118210788794515),(1581,98966516703367),(1582,881448370989392170525762625604),(1583,9187564039927511089359),(1584,17181909173),(1585,63145550647122476797166260155119796292),(1586,92369446150165),(1587,574473699396090096414495113352),(1588,815239503753126021),(1589,1144039658134380649),(1590,1098977826827509908),(1591,968373436425642131),(1592,1153061706769506511),(1593,1720444882952634419),(1594,20771641897890264323577387452530417693),(1595,2576145825245948775514051426123793),(1596,9408663735841026490518),(1597,118211593625623),(1598,1878069767848763421),(1599,6247435289318091103689826774720532),(1600,77078356138419626764943519),(1601,129359674799147903906914324),(1602,7674552683927042113669),(1603,314473645684265486637397876774),(1604,716156463458951304),(1605,963854442091814998),(1606,93696104744499372399837215),(1607,17046683745),(1608,14020088513050473963612),(1609,14020088513050473570349),(1610,314473646274736963223181254703),(1611,67101286662874168734933134),(1612,96718234826099057001496593),(1613,16712007861),(1614,208915598770267),(1615,1026907584580100126),(1616,314470926191642825358326612016),(1617,15033172055),(1618,15034138720),(1619,14093884496544566927454),(1620,2150128559605231334346751075393563),(1621,2576175540341064627155384631164976),(1622,3137895),(1623,1121530463808979169),(1624,1121530463808970977),(1625,1144019871287582878),(1626,968374535937269895),(1627,136905574064321),(1628,136904298733749),(1629,3121509),(1630,13171538285660035973180),(1631,38388006967745191814332452),(1632,77077913376038260135559344),(1633,1085473625552068770),(1634,1013428127752511641),(1635,123709756727494),(1636,118210789040275),(1637,9150553435095270719608),(1638,11437553313092724842521),(1639,1013410532143865992),(1640,9372044968370992496788),(1641,9445881521098324426911),(1642,109413689344135),(1643,99515734925349),(1644,633901470742785174533660311708),(1645,626471413061253001856599474333),(1646,314470321470415540720478142508),(1647,125352446664809),(1648,9039940542241757790361),(1649,69521019978091384634785926),(1650,1013429776952729733),(1651,999917328870596761),(1652,9002826357370088792197),(1653,1026920778719633462),(1654,287236245327382478658266857508),(1655,77078245444448234050519202),(1656,886403456061535570322036416582),(1657,37783433323419794349195284),(1658,869283249036984348),(1659,9445746393866908729503),(1660,1135033558257049705),(1661,9445818456958974943392),(1662,9445818456958303469725),(1663,9445746396066401747101),(1664,1080989266169765993),(1665,69520245214845787398537369),(1666,1035927977974374454),(1667,16712106089),(1668,2535603290470878943056945564057636),(1669,1135006072345427989),(1670,1148550411634614491),(1671,16712007909),(1672,16711999717),(1673,140754200436967),(1674,136905372786913),(1675,1139510222534189209),(1676,16644243576),(1677,314474553079768622890031177759),(1678,1040435979809603759),(1679,139650191532151),(1680,75564874335441879278280861),(1681,72846562295392469364818062),(1682,103366240837765),(1683,9445872513900143747260),(1684,1315079681447600149),(1685,309519165813126866773551259677),(1686,1035913684323213340),(1687,124807187701924),(1688,124806717800596),(1689,131956697145449),(1690,2535588436701712375976671587041316),(1691,3166850113202627131669033295454382120826470417),(1692,1135039055815188585),(1693,77380144848943669407244448),(1694,1080950780108546078),(1695,1148541614467629206),(1696,9408852905718818726041),(1697,9371810785588952809630),(1698,14020088513050674954269),(1699,1135012671898640540),(1700,1031423832416747653),(1701,1153045214564450385),(1702,72543150154257864512987270),(1703,100617462079638),(1704,933445177628180476522553319469),(1705,54709649410832983379918876),(1706,108203214782563847118823462),(1707,2941239),(1708,1148541614467727510),(1709,963870386419851397),(1710,77078356066364783788081314),(1711,881448370804924729788666880045),(1712,4103756365509630146113385443087270155504730157),(1713,130870389230212331186946065),(1714,1139547611298857185),(1715,96718751334932020552007711),(1716,8191178623676855869590),(1717,93091900066591091609247764),(1718,21103948896836493291803338118088876061),(1719,314471832996512338944708681748),(1720,72846082459336082153635976),(1721,14093884496544566927422),(1722,15033761913),(1723,6494006103054195196039),(1724,6936791010669057196179),(1725,72846082648514208632062006),(1726,104465887043719),(1727,767600205018230451037509443606),(1728,8560329705974398263431),(1729,14020097521898996146268),(1730,1153045214429700129),(1731,9408924972108949561510),(1732,6051198665896525602885),(1733,1135011022027219100),(1734,15033376864),(1735,2535581005434108737882547498123296),(1736,77380661420841874503745735),(1737,9297978754048064987190),(1738,9298194926832661831741),(1739,702630266178904125),(1740,1134992872836702269),(1741,138553766912117),(1742,1148518522240098457),(1743,1148518522441425049),(1744,1013428125672136857),(1745,8265109703064537825376),(1746,138553766936645),(1747,7896021713497137275014),(1748,846776246755074181),(1749,9445818456959444811983),(1750,1103508914581086358),(1751,819741998432395327),(1752,1135032458745421929),(1753,287228385649131817761157406740),(1754,62870636594532526574338181),(1755,1013429776952729672),(1756,13503521126143398363185),(1757,77380661164111952570761376),(1758,9408924972110828724393),(1759,2352920464364654436887582388551712),(1760,633902378470167539337812926622),(1761,6493974569610130817105),(1762,140754199052340),(1763,1098981675319574661),(1764,126035128889807458127323172),(1765,21103847425351937794003856275733217300),(1766,14647012062339038109700),(1767,7121168376110975983637),(1768,138003139313814),(1769,77075699505508196780597405),(1770,968373436358566035),(1771,1153045214430617760),(1772,1080994217999442092),(1773,1144046255204147305),(1774,11363487114170745634845),(1775,2576170584952838601561957374214188),(1776,1148541614467727495),(1777,1013394038731186312),(1778,1148557009912447198),(1779,6383334645262242160775),(1780,119860593524904),(1781,115457101755155197461012511),(1782,881451091183207301929778298948),(1783,1711506404651393084),(1784,14020097521898996146236),(1785,968387732626989206),(1786,14020088509750529458235),(1790,1148557009375445182),(1791,1139542110049312935),(1792,14020088509750529499195),(1793,107598678076773038438522948),(1795,14093884495993535733819),(1796,107598678076773038304034867),(1797,8560104494653659848837),(1798,13577312602188096593959),(1799,38385793119740276307787798),(1800,7932955736241568268447),(1801,118207567093831),(1802,122060220555414),(1803,9445746381771072995481),(1805,14093884494345342009403),(1806,1148557009375469775),(1810,8264848494286016135264),(1811,9150553435095270621214),(1812,549711269803552101045015560334),(1813,124826276771579287373799446),(1815,16980582593),(1816,1835176),(1817,14362288214),(1818,7261652348470038079608838326902822),(1819,2576175539735826751410799204818976),(1820,59243416400319521383055493),(1821,14362542166),(1822,314474553374930038865783070751),(1823,14020088505352482988085),(1825,70126220933327874010955926),(1826,126034796825896133218549828),(1828,1040455223410417811),(1829,96716463925153882997776413),(1830,1080995317645164735),(1832,8523395679379461947524),(1833,1148536114761867423),(1834,2941249),(1835,1148554810553671849),(1836,107599010100150317097787465),(1838,93695551342177711003418671),(1840,28317776302989068642133190450579977017154502541316),(1841,108203214755541699263078479),(1842,7674638256168252850309),(1844,9408961004756541432034),(1845,14020088513050138124341),(1846,131407076188294),(1847,131407277514886),(1848,1376343),(1849,1753256),(1850,2576175539736601708340871393149008),(1851,16980582625),(1853,140204444647649),(1854,16644374625),(1856,16644374601),(1857,14362673225),(1858,16980582641),(1859,7707625167042290613445144036737044),(1860,9445872513900143747292),(1862,1376377),(1863,2031784),(1865,15033761865),(1867,9445872506202152755387),(1868,70427862038360383542329497),(1869,70427677449319707057528918),(1870,968382783818088601),(1871,136904768757953),(1872,1035946125889290374),(1873,140204444623080),(1875,968374535937269908),(1876,17181909221),(1877,136904567431361),(1878,111225344855152483302383633),(1879,14905446628856040955950),(1880,14093884491596093440062),(1881,115457101755155197662339103),(1882,126455112474729),(1883,8486502191235264528583),(1884,756690507694350397),(1885,87971199090823),(1886,1080990365681393769),(1888,756691059329900678),(1889,9187550532977523703905),(1890,824256600089026713),(1891,824246703410585736),(1892,52896666541324006669254792),(1893,9187523509178185056352),(1894,8486358058452854882472),(1896,107599010140684363347304516),(1897,314473646385435442613838397520),(1898,1153058405146722376),(1899,11275534457),(1900,11275534409),(1902,1376281),(1903,1376408),(1904,5192920848324896149779745273815201),(1905,136904701288617),(1906,107598678099293235598630948),(1907,284377893859581741964303672503540174671538277199265798),(1908,8265145769249180598430),(1909,9187491980684071280793),(1910,761196308493181061),(1912,968374535467376775),(1914,96718751334932021088870425),(1916,136905372737705),(1917,139104932995303),(1918,9445881521099398504670),(1920,9445881514501254799550),(1921,114852638899398225093468189),(1923,93091568025198314593337373),(1924,869282149525799060),(1927,1753209),(1928,118211594543254),(1929,20273120547284908781218140492195577876),(1933,6235715653377287422097),(1935,87971199107093),(1936,1121499673456427156),(1937,14093884498192558989367),(1938,140204444549345),(1939,136905574113449),(1940,1080962876816883733),(1941,72846082459332233862955144),(1942,136905574097065),(1944,38388006967746293205024816),(1945,11437553318590417379350),(1946,16913186940),(1947,122060220809351),(1948,13171538280711226884156),(1949,999917328669073543),(1950,16712007907),(1951,9335137996365948010660),(1952,9335065917327406284959),(1953,2353039321721917269672125079879748),(1955,140754200436965),(1956,77380661420845722727334094),(1957,93091900089111838659616788),(1958,762606125446892033885715275796),(1959,138003609215111),(1961,11363739317949035880468),(1962,16643981409),(1963,761196308224704657),(1964,968373436022988947),(1965,9445881507354093740240),(1966,1098994319703179412),(1967,77380144857966262831538351),(1968,1013428127551135879),(1970,134702926586022),(1971,9408852908469007302810),(1972,1013402835562471559),(1973,126459139006569),(1974,314474552304843224613311152160),(1976,96717644530288698296041501),(1977,111225344864159680946511889),(1978,8486502191235264528518),(1979,122060489285782),(1980,9335137994716412084412),(1981,17114833145),(1982,100616455241875),(1983,1013396238090027156),(1984,139104932995304),(1987,1013398437112578076),(1988,1031427681043259561),(1989,711647912471830561),(1990,16107044961),(1992,131956831363177),(1993,860288145685758111),(1994,604172774658078561908974387348),(1995,792726454291046533),(1996,4503234731599910820776388678795406),(1997,115460348697398782632910958),(1998,999917328065290393),(1999,126035128795205474451865645),(2000,9445881521098123239623),(2001,1135012671898681519),(2003,1076464776828543126),(2004,96718751334932021088878623),(2006,140204444623079),(2007,6678405983748827086872),(2009,1013398437112283152),(2010,9003056068993060470933),(2012,869299743725289634),(2013,2535563670948496279326200072478766),(2014,968374537145335961),(2015,1040432131384615062),(2017,87971199082632),(2019,1013402285940146206),(2020,8264965591174996852832),(2021,4259615217133407037068699517697311712884391967),(2022,115457101795695841719599151),(2023,96720596288596104649867319),(2024,1157557610485874752),(2025,7748672788607977055102741042888751),(2026,111225861386506744799698991),(2028,428365641083155444199657586746),(2030,1013410532143866004),(2031,9150409306713055330424),(2032,76775645027646455489609894),(2033,5172482445580949881309593787973768),(2036,139100368904339),(2038,9335137992517052792977),(2039,77380144848943670346776751),(2041,5152281742740121750094793346826382),(2042,2535581005434108737882547497992209),(2043,16643981399),(2044,2031703),(2045,136905372795105),(2046,9408961000907847622825),(2047,9297920205609078169724),(2048,68914417101837637952241694),(2049,6678505071188846551193),(2050,7748791630851748451635522859499567),(2051,3023169),(2052,108203030288100962167349295),(2053,1013431426018943123),(2055,136349643374679),(2056,124825944802264998271033414),(2057,1080963974248079414),(2058,9187577558966287073376),(2059,7708078258235267946310986071711794),(2061,4828269243116819972885765104556769432370823174),(2062,1121524411662123080),(2064,7342628397935618048132),(2065,1035927981732978822),(2066,70126183859670450447646854),(2067,37782916652441848634556445),(2068,309517049787010571166598676524),(2069,9445818456959310471328),(2070,96718234970215894479208465),(2071,140754200354985),(2072,824242854582845512),(2074,2535581007550171806198802233401364),(2075,309519165960714331811377225757),(2076,9335169517714511872120),(2077,9150666049822886010953),(2079,111527760786504077349265446),(2082,119860593524808),(2083,707149264069992584),(2084,8264843959344669401113),(2085,11363487114170879877149),(2086,9445746396612265189471),(2087,6752292051881731285145),(2088,8194885795656482901275589967519776),(2089,8781695141208057848015),(2090,8302016732800721682577),(2091,8855121760255218360344),(2092,1835095),(2094,93998336375069806460190758),(2095,702645111263600673),(2096,5903647236803349586053),(2097,98966516072469),(2098,1035913683047718933),(2099,12282257558),(2101,2072663),(2102,1144014372185055295),(2104,8301845569623179829383),(2105,11437661439067005837365),(2106,8560329705973995921606),(2107,515041393876433066745964642444),(2108,1157564208629399648),(2112,93091568025199964062130196),(2113,75566055071188231870718099),(2114,756683909819277361),(2115,62870046294216368882516103),(2116,594279229125681128751108456592),(2118,9445872508951536099516),(2120,119687567058781688916320283),(2121,131956831748201),(2122,9003056068993060839629),(2123,1026926276277772352),(2124,8412417925680925843484),(2125,1080949680596918300),(2126,1035933475532513344),(2127,1144040757646008425),(2128,8302034753246813429905),(2131,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a62160c4e10581 0x37e656e8df78a5a 0x37ee26c85970b99 0x1c2c2378f4f1ee9) (w 0x37e673b8df89c0b 0x5340b886030335 0xacc7074e198172 0x2d043088afd06e6)) (q (w 0xc7a70fc5b30f86 0x334c55a83ad0e92 0x2b7a3a4c0eb021a 0xc9c3a387af0c1a) (w 0xed455a831f0b32 0x1c043a489b31656 0x2bf43e18bbf0eb6 0xcdc16e80eb1e66))) (q (q (w 0x2de43ab460d8b66 0x2efe2978aa28e93 0x2592710cc710ba5 0x124c2e94e238a5e) (w 0x41c409d4e2d8b9e 0x3c444358461027a 0x2cfc3828f350a26 0x2efc4b286410e96)) (q (w 0x25e419b89e09c83 0x7640e78a65131a 0x372a4f0c2dd0342 0xf140d28979066e) (w 0x1fdc27587f49c8f 0x1fd604488491056 0xdf43c988b904ed 0x1fd433581f500e2)))) (q (q (q (w 0x2dcc166834b1276 0x3e5c1568e4714ca 0x308c1098217042a 0x31c4c683270af2) (w 0x10a409f8eed08c2 0xb741e2801b13c2 0x3ffc52581230d1a 0x44c0888afd1366)) (q (w 0x2bac1aa8cc5020e 0x1c5c38289ef1516 0x2a8c3a8861f16f2 0x2b7c2ec864915ea) (w 0x25943978ad30c82 0x3cd472080eb177e 0x3ffc0838f3484ef 0x26340e78429827e))) (q (q (w 0x2cfc06380d31a16 0x1d465088b790e96 0x388a3faceb7064d 0x292a214caa30852) (w 0x44c4c6893b1c3e 0x14bc4b281cf03ae 0x10a479a875b16f2 0x10a650882771546)) (q (w 0x444091802f18cd 0x1f0c57e8f350226 0x3be43ad812f15ea 0x284413b870512ca) (w 0x4be21480b70bf6 0x26cc6aa8e551101 0x84c15683430d1a 0x9345a08611023e))))) (q (q (q (q (w 0x17ec3ad90250492 0x3cd41aa8afd0e7e 0x2de42d98aa30c4a 0xbc13b872f15a6) (w 0x49c07380070046 0x2cfc21480b7025e 0x40ba073ca110e96 0x146c551412f9682)) (q (w 0x2e5c4bc83028853 0x18344f0885f1dda 0x22ac1de82dd066e 0x44408389b31496) (w 0x2bf479a8cc50226 0x25943ad812f0f86 0x1d440738adf177e 0x2de438b87050b66))) (q (q (w 0x2632073ca1104ee 0x48c43784a71c96 0x292c46f83371c56 0x1d6c6d68af50b8e) (w 0x9dc5bc89651df2 0xef451385110af2 0x2bf42d98a11025e 0x1c145b289b306aa)) (q (w 0x1842097cbbf01ce 0x1d6c306cb4117ba 0x15e44d9812f15be 0x14445b28afd0896) (w 0x1c142d983550a26 0x284413b872f15a6 0x2632073cf3501ce 0x31c09184a71c8e)))) (q (q (q (w 0x3bc4b2813911be 0x2b7c1158a4f1496 0x26cc57a8b410c1a 0x2bf422585790b8e) (w 0x14445b28ef90eb6 0x3ac2d983550a26 0x1cbc56982771e6a 0x1c14383871716f2)) (q (w 0x39e50880e70e06 0x231c43289131441 0x8da097c3b71192 0x2ecc3df42778a7e) (w 0x171c4f0812308d6 0x3ffc09d813f0222 0x1c9c77c8af518b2 0x191c5698bbf12ca))) (q (q (w 0x2d041db8a110eb2 0x2bf42d980e70eae 0x3d5a29fcf3506aa 0x14fc525460d83ae) (w 0x190c109844b1d3a 0x3dcc46b8bbb1aaa 0x1d5c5a0860d1276 0x2b4c30f8aa30b66)) (q (w 0x1a3439f87590c8e 0x2bf40738f2715be 0x3cd477c8af506aa 0x14fe5df89651422) (w 0x402436582771bd5 0x3a740088a4b1366 0x113416a82130896 0x2eec5978d550c86)))))) (q (q (q (q (q (w 0x3dcc15988d7082e 0x1764346873f1516 0xb7419b8c3c84ef 0x28bc1b981a50c23) (w 0xedc7768c69131a 0x43452581231366 0x4f47e181130222 0x9dc49d81d700d2)) (q (w 0x3694393853f018e 0x2b7c5698bbf12ca 0x2d04551861f0c8e 0x1d647938afd15ea) (w 0x3cd41aa8ef90eae 0x48e0738a110b66 0x9de0d982b31651 0x289a29fc8b71861))) (q (q (w 0x2d72115c22b0e1e 0x14b455147518e1a 0x1fce6c587f28f7f 0x1b823fbc5211545) (w 0x36481046e18f92 0x24a2415c2e701c2 0x1c147ae48498342 0x22ae5f68ac49103)) (q (w 0x24a63df8af90246 0x24ee08384ef1ab1 0xc4c1b281f31a69 0x15224f0c6670622) (w 0x327441145498566 0x12e43444485890a 0x1fd638287f48d13 0x27be391856514d5)))) (q (q (q (w 0x15d2517c5651c6d 0x165c7ce457588de 0x29ae06e9060949f 0x145c026819f045d) (w 0x67458683331ad2 0x193a026c11f07a2 0x67e2f785f7040e 0x2a42118c0490461)) (q (w 0xf4639e83b50352 0x96228bc4791469 0x36479042598976 0x38cc55945f785d6) (w 0x2a2e1c08f52946b 0xff41814ad381a6 0xff606982dd06e6 0x3062ed86370181))) (q (q (w 0x203a31bc76f0f65 0xb8e3b382e3077e 0x2fba3b3c7d31789 0x68409c480f8e0a) (w 0x5e408490009653 0x16542cf8ba48213 0x16a42d28ba48b2b 0x28605084c08b3f)) (q (w 0xa6e26c829b0155 0x2aa050c04b0141 0x225c02380510556 0x130628c8aa88557) (w 0x1f42ca8ab90b3e 0x169628c8ab88b3f 0x53415e82ab1749 0x66c0a7819d02a2))))) (q (q (q (q (w 0x167c03b807d0376 0xaae4ec807b0796 0x225c3b982f11a41 0x23c5d282651616) (w 0xf2c15580950126 0x1dc03e807b13b2 0xbc40b78d208557 0x99444b877302a6)) (q (w 0x254049808f174a 0x1dc03e807b13b2 0xa6c2d241538b3e 0x225c08e80471552) (w 0x5440a68265174a 0x54c0cd814f033a 0x1f403d81bb13b2 0x1302023c59f00ee))) (q (q (w 0x136402b8ab9023a 0xa6405080ab095e 0x3e4c1328157053e 0x2aa202bc9d907be) (w 0x474050c9590a3e 0x9741d1814f8212 0x27641ef8f9300ae 0x5440a7819680af)) (q (w 0x1f40dd8057174a 0x11c155859f00ee 0x45c050405780f6 0x225c0a681970212) (w 0x167c03b81bb00ae 0x3140b6854c80af 0x225c278835f06b6 0x23c0c78ba504ca)))) (q (q (q (w 0x15c0c880950126 0x1f403b859f008e 0x19d2023c9d900f6 0x1e7425688231f9a) (w 0x17c5024057960e 0x2e9404a84d9014e 0x23e0df856b0ade 0x386444b80651409)) (q (w 0x29c4ec85950152 0x2e9404a81bf09b2 0x23c023856b0ade 0x33c46534047808e) (w 0x2560888a26811f 0x27fa050c9430249 0x29e3ed875b0c92 0x220c22a40c5953e))) (q (q (w 0x3c840968b008213 0x3184173840f082a 0x53e2d18516822f 0x54673084eb10cd) (w 0x54e6668c0d1611 0x2f920abc5a31eed 0x1c7c56983810aca 0x23520b7c75f02db)) (q (w 0x46446a418f9d76 0x38541c841bb8242 0xccc3f98b9284bb 0x8ca14dcfb91602) (w 0x23c461342ab91e2 0x1c7c1c082aa857b 0xd6e28e895485e3 0x25f21afcd250249))))))) (q (q (q (q (q (q (w 0x183c5c443918a3a 0xa1c2778a2b09b6 0xa6c04390450596 0x2e7c46f813d1896) (w 0x30cc0898cb519f6 0x1474549868103b2 0x2a7c18b87df139a 0x107c41142878632)) (q (w 0x9ce13982fe8537 0x2a9a119c37f0466 0x2d2473542cba0d6 0x14c0ce42ff84a2) (w 0xe8e29a8bf680a7 0x321e5c7cf06ad 0x1bdc73543df8886 0x110e0918ac4881f))) (q (q (w 0x86a260c5930c6d 0x2f8473544f18ebe 0x1ac43d4875a8a9b 0x3d9450d86170972) (w 0x165611286410e06 0x2aa45588cbf156d 0x19042ca87588b3f 0x16965fa8a3c8b2b)) (q (w 0x183e2ca902f0fba 0x1692358c72d1e4d 0x14bc51c45a58b2a 0x159477689728ee7) (w 0x3f0c373822700b2 0x1a40eb80c70492 0x1dcc4a542278c1a 0x205449382270ee7)))) (q (q (q (w 0x241445c88dd0bca 0x31446f881f31206 0x199c5268375197e 0x1cc407387c3024a) (w 0x1d643ad8e770e2e 0x28fc51c862f0c82 0x183c51985a51a22 0x27d2113c595148e)) (q (w 0x17522cac6a908ae 0x89c4fb45a589ba 0x22e470483028c1f 0x10dc484890310b6) (w 0x187c50989ff1be2 0x199c05187591cf6 0x6944b747f38e42 0xeb4253875f1886))) (q (q (w 0x237c19780871426 0x3a644ca822b1ab2 0x28c00589910226 0x1c1c382860f044e) (w 0x8ac2e3875a8457 0x39c45008e9919ce 0x89c3f987050e0e 0x183c1ba87210cce)) (q (w 0x3dfc0898e728457 0x8ac06380d312de 0x8ae3078227128e 0x259a2e3c51b1439) (w 0x167a3f9c953197e 0x1fcc50e81130b8e 0x306c18881f306ca 0x116c1738731111e))))) (q (q (q (q (w 0x208402c459f824a 0x167c4a380e101b2 0xfc4115812505ce 0x8ae30782271a22) (w 0x27e22cfc2271ce1 0x251a115c22b044e 0x1d6c38287071d36 0x167c11587dd0eae)) (q (w 0x271a115c2270c1e 0x28122cfc1cf01be 0x8ae1138d110456 0x1bf437a854d0605) (w 0xc0a2a6c3750e4a 0x89c76e440f881e 0x39dc091422b8456 0x25f2115c22b0c1f))) (q (q (w 0x8ac50647f3a0d6 0xf8c68e422b844e 0x23c61138bfe911f 0x1623b6c76d12f5) (w 0x4fc75d810500c6 0x5740b849438272 0x8ac4788a02938f 0x14bc4ab4227844e)) (q (w 0x406080822b952a 0x4040598f3d176d 0x89c51e8a030c7a 0x15bc2b5800c8203) (w 0x27665f08c2e91e3 0x4060808d15044d 0x289e51c89f58a4e 0x186a569cd13044d)))) (q (q (q (w 0x10aa30dc69f08ae 0x286c51886cf10ee 0x404113863d1d86 0x286e5138a2b15a6) (w 0x1d6408981950875 0x2c2e2938a52832b 0x89c56987db0202 0x89c31e81949683)) (q (w 0x2a4a0caca270202 0x2d260ca89f593ea 0x2dce113863d1935 0x7b444d87111435) (w 0x4943bf852b1282 0x289c080822516e6 0x2d041138ad30fb6 0x4045a483a28e23))) (q (q (w 0x2d244fa871113fe 0x1c4664d81248747 0x2ad40ca853512c9 0x1f3408083a31546) (w 0x1fdc0cac22715a6 0x4041138ad30f9a 0x40429081948747 0x42c05989fe8a43)) (q (w 0x14844d08a2712a6 0x4041d18b410efe 0x1c440ca81010a46 0x4020cac2270c7a) (w 0x21dc5ed43a38a56 0x1b3c50982250166 0x289c1d189670302 0x1f040ca81010c7a)))))) (q (q (q (q (q (w 0x40ba059c22715a6 0x146c55241018fba 0x21c2113cab7032b 0xbfc12886f31c8a) (w 0x26d4333862f076a 0x26440738ad5150a 0x27cc7938d111cee 0x299c19b872b154a)) (q (w 0x2cc50982270202 0x148629789668747 0x2b1a1d1caa50746 0x14d655285238a4e) (w 0xe8e55283a30a45 0x9347e1802f0751 0x1a40eb860d15ae 0x323c56385210c82))) (q (q (w 0x2a9411382b3127a 0x89e1d182ad1426 0x89c53381010a69 0x3be456342279426) (w 0x284c1138af7191e 0x4947718a12844f 0x2c746314227844e 0xe8e3338721116e)) (q (w 0x2cbc30b868b0d95 0x30bc5f988fd0426 0x324c14d45238ebe 0x1f3628c8bea8537) (w 0x2a9a3fbc5270189 0x178c373489b9d3e 0x23f442d88e3060e 0x34c1c0877d1212)))) (q (q (q (w 0x328a2f1c7230aca 0x1f3444d86411d3e 0x345455847cd8c82 0x146c68a8a9e93e7) (w 0x1624f9cca513e6 0x2c7471f41038206 0x2cac6d9885f09fa 0x89a4fac3750e46)) (q (w 0x3c9c3e187030a46 0xcdc16e86410eb6 0x196250dc3750166 0x1f0c11383b709fa) (w 0x1c8c320875b1436 0x2cc19b89f3194a 0x19624f9c12506ea 0x3b8c4f94a27876e))) (q (q (w 0x295428d8a5293e7 0x110a4f9c7cd13e6 0x2c9a4f9c9f30d62 0x2ac454984cd086e) (w 0xdd429182271f5a 0x344452a8aa9066e 0x1c0c32081810d16 0x3b8c09282dd0e2e)) (q (w 0x1cb479a855b0166 0x40c09c44cd9e4e 0x26840dc8b771dda 0x1464266410392f6) (w 0x2222266c9f30f9a 0x303479947cd807e 0x144c2bc80eb0f42 0x1b2a4f9c3b70a1e))))) (q (q (q (q (w 0x1afc37988d7165e 0x1f347994ad39e86 0xf4617890910ca 0x1cac3a183b70b7a) (w 0xc722dec375066e 0x1f3616e831f0f9a 0x308407582131c85 0x25e46df4ad79e66)) (q (w 0xb6409f81a10396 0xab40f981ff005e 0x235403388770492 0x143c2888853020e) (w 0x30ac7348ffd0f4e 0xcdc16e83f1044e 0x1d6c39687050166 0x190479387031b02))) (q (q (w 0xa74309897083ff 0x12b4603429d972a 0xffc7e986cb0d6e 0x21bc48b8def1cd6) (w 0x217c58c8865163a 0x185c1098c21181e 0x1d7c2b18553053a 0x1f9407383751436)) (q (w 0xc6421085fb0546 0xcdc39582dd07e2 0x1cb43818d11024a 0x1d0c3cc86410eb6) (w 0x22aa073c0b3076e 0x245c42d830106ea 0x41c72885790f42 0x91443b81f30856)))) (q (q (q (w 0x1a2c36789f30c26 0xb661db833705ba 0x2fcc61084fd16b5 0x185c221821306ea) (w 0x39c3ec82d91d86 0x1c143968d810c2a 0x1904793875b0e06 0x49419b872b05ba)) (q (w 0x255a073c0b31dc6 0x39c3208ef90302 0xb6626683f103da 0x2c7418184fd185d) (w 0x1b2c48b890f10b6 0xdd43af82d90d16 0x1cac16e8efb12ca 0x2cc7718125066e))) (q (q (w 0x13341f881ed01ce 0x30bc2eb8bc885b3 0x196427e84f70a46 0x1ac44b283750ebe) (w 0xedc07382d912c2 0x7b426686410e86 0xcdc39582dd07e2 0x39e0598ee3024a)) (q (w 0x2fda16cc7031e4d 0x3b8c092872b03fe 0x174a215c4cd01ce 0x130c44f893f03a2) (w 0x10dc3338b27204e 0x1664397895312b2 0x10ac4ab886d0f86 0xdd416c8e690d16)))))))) (q (q (q (q (q (q (q (w 0x2d4c7d6896512c2 0xcdc073822703fe 0x3b8c09282dd0e56 0x39e26686410166) (w 0x25340808bf712ad 0x249458541ff81ce 0xa7415142d981ce 0xa743e28b0a853b)) (q (w 0x1d6c64d818105b2 0x1c1430a80e71a22 0x13343208f270e06 0xc9463d8b088303) (w 0x1d0c1e2885f121e 0x2294083851085b3 0x25d46078eed0af2 0x1dec2b282fb1f0e))) (q (q (w 0x22dc58e83a30bda 0x185c317821305b2 0x199c3af8a53186a 0x2984113829d078a) (w 0x264468a87c31336 0x34440f68a5914ae 0x3604073875b0e2e 0xb7438187050c2a)) (q (w 0x2cc3208c9b024a 0x3c9c39681810886 0x4e2073c4cd03fe 0x33d47128eed1b46) (w 0x10dc317903712fe 0x3b2c5608667152a 0x110c0738101124a 0x1cb40928d810302)))) (q (q (q (w 0x3c9c64d8d110e06 0x39e32084cd03fe 0x6060738e9f1405 0x27a0ffc11111a9) (w 0x225204fc5991b22 0x3bac79b88f12016 0x346c3c0857912de 0x26545028a0d0cce)) (q (w 0x2ee404f82270ebe 0x494380870505ba 0x32e465b89910146 0x2cc0c08a030fba) (w 0x24940058d1101ce 0x1afc349829a813f 0x2b9458e88dd1c1a 0x2c24333890f1226))) (q (q (w 0x26545048a05141a 0x89c3af83190842 0x187c2bc85990986 0x28c77588cd024a) (w 0x1f7465c8e9f1322 0x24940058d110166 0x153c2b185531406 0x39c4a380e7013e)) (q (w 0x6060738a02813f 0x27e073809f1ce5 0x110a14dc0e7128d 0x27e204fc09f1c5e) (w 0xa760598227076e 0x2052215c6a91e01 0x2652266c549200e 0x38b46f445d78b42))))) (q (q (q (q (w 0xed42eb8995038a 0x1f0c260842b13f2 0xa7450183ad0166 0xa7614d809f01ce) (w 0x10ae333843713ad 0x272c4ca89bb1bd1 0x30f41e59085034a 0x28c069868516c2)) (q (w 0x13061b982dd0f9e 0x4c00b83a90825 0x28322ebc56d001a 0x17b607381811a2a) (w 0x8f20ffc1ff1ca1 0x18c692908506ca 0x3aec09f82eb04c2 0x28c0e780df0b3e))) (q (q (w 0x2644741423d8e62 0xdec62181a5132a 0x2814333823d12de 0x2cc17a8a1d0e46) (w 0x110c3af85ed0146 0x27c0f6829d1cee 0xa6c0c08d1101ce 0x21948398138847b)) (q (w 0x27f462189090342 0x31c392875f0cce 0x49450283750cb2 0x17b40518d11047a) (w 0x60473b84430166 0x8f6073829b053a 0x173c44a88f118c9 0x166449d89e91396)))) (q (q (q (w 0x16c1818a01018e 0x421415781a110b6 0x27f417f8c431212 0xb7405183190842) (w 0x199c504872506ea 0xabc01f826e80b7 0x307c18f83010606 0x219442d83ff0cba)) (q (w 0xb7418c842110f2 0x1f52130c72506ea 0x173c2ea8dd70b26 0x20544ff426f83ae) (w 0x38fc2a7826f1246 0x1d8c13088e11212 0x2814333805b0dd6 0x247c05185fb1412))) (q (q (w 0x2cc3e18c61024a 0x110c2f6823d044e 0x604073829d1cee 0x39c04f89f90536) (w 0x7fc0838e5080b7 0x6062938a96813f 0x16e0738bff00b5 0x63a073c10d1be5)) (q (w 0x37c1c98c6f1a4a 0x237a0c7c1cd17a6 0x3c8409241ff821a 0x372466b8188847b) (w 0x9862ad8667163a 0x37c6348ebb0751 0x15cc592426f98de 0xa7621b89fe8537)))))) (q (q (q (q (q (w 0x72c137c26f0249 0x27e475c8a1085ff 0x29541bd897c8727 0x15ce00988ca8753) (w 0x16c0928ee31db9 0x1ed435587528b3f 0x402c2b585728bdb 0x5c2b946158ade)) (q (w 0x16960e885a48ae7 0x169467f89cb0ae5 0x137458846ab83a2 0x5cc03b84e28d63) (w 0x302a0b9c0071a9a 0x24da354c6a90b4e 0xd9c61e44cf899e 0x197c1458fe08d6f))) (q (q (w 0x3b72367c5fb0426 0x1d4e396805b1e4e 0x16a3b1c52b00b5 0x2c746f847a78a3e) (w 0x35fc626878090a7 0x1f0c2cc8fad0e5e 0x294c799822710da 0x214458c86410202)) (q (w 0x167c19c82dd167a 0x19064ff805b0166 0x52c22086670f01 0x206443e8a9f091a) (w 0x37343f58cb10a06 0x2d9400d870509ca 0x58c0b2859b0b02 0x3b407881291342)))) (q (q (q (w 0x273432080eb01de 0x15942978a93152a 0x1c9406683190842 0x216445188030702) (w 0x1d4c3b18443167a 0x2cc2cf833905ba 0x1f146dd40cd80b6 0x2a5408089fe81db)) (q (w 0x25ea077c05b0a5e 0x40602d80f18a5e 0x2e2c2a781a10b9d 0xb741ba83b70a46) (w 0x294a094c7430e4a 0x3ac094814b8a5e 0x2682094c3390a22 0x166c0a984418a5e))) (q (q (w 0x1c0c38281290af2 0x2cc31e8cb10fb2 0x2a7a094c59f00b6 0x33c32c81538a5e) (w 0x52c1db83750672 0x110c02d80b30252 0x4a6077859f0ea6 0x6840a583750291)) (q (w 0x18542f685cf075a 0x1f0c2cc85951f5a 0x167c16e8129044e 0x3bc080805b0166) (w 0x289a059c7530886 0x14bc02d40ef86ea 0x1d8c0598a9500b7 0x16c54940b3819a))))) (q (q (q (q (w 0x2f846b5405b8166 0x16a059c7250ef6 0x114469b405b8f4e 0x23f41dc88251776) (w 0x10f46088ff51212 0x25ec8318d2b0aca 0x29a40eb81cf1256 0xdd439585d91536)) (q (w 0x33654f906b0246 0x51c2d684230c01 0x2eec0b18143028a 0x7d448488fd104a) (w 0x22ec21e84391822 0x25ec8318d2b0aca 0x176454f8a9b14d2 0x48c3958745152e))) (q (q (w 0x129c46a4101a0d6 0x3340808eed2062 0x2e743238a97203a 0x41ac091821906ea) (w 0x187c28f89530c92 0x40c435e40cd9536 0x6a44bd892b1dda 0x268406681a1034a)) (q (w 0x254c3838d9d0812 0xd54549851f0eae 0x2352066cf250f86 0x268477680d71ed2) (w 0x27d44bd8acd0206 0xcdc4a98c4d204e 0x86428f8f3505ba 0x191c30f85b320d6)))) (q (q (q (w 0x14143248a9f1536 0x33679280cd1472 0x1c041938fa10fe9 0x40e19b8b8a8203) (w 0x4a62cc81011cf5 0x1f0c02d80cd1526 0x50e2cc8100819b 0x1ebc23784b319b1)) (q (w 0x34da113c5171e92 0x231440f84512012 0x1764044808b1052 0x36dc0ed40fb81f6) (w 0xa1407d892b00d2 0x106c1d68aed04ce 0x147c4a981d901da 0x2a4c11385790b26))) (q (q (w 0x10f421c89a10286 0xf4c1ec90631472 0x2e0c2b28d2b0702 0x48c380873104b6) (w 0x16c3a58e2f1cf6 0x2a7c54d8a690c3e 0xe1c4bd901d0bb2 0x33452986490016)) (q (w 0x3c943238a970f86 0x3b640d8a96819b 0x2a5c07dc5651b05 0x243c58e881b153e) (w 0x2a944bd875f194e 0x33402d8a99153e 0xe046a242278af2 0x99e5988df084b7))))))) (q (q (q (q (q (q (w 0x89c091428588f6 0x269c2cd8aa8844f 0x243c4298a9686ab 0x2a64552847b1036) (w 0x48c2bc80cd00b6 0x1c845c843b9953e 0x313430f81f3116e 0x1d645f4890f152e)) (q (w 0x2a9451c847b1036 0x15e4066805b1532 0xdd409283650e62 0xee654f81230772) (w 0xee451c89ad14a5 0x12121dcc2270016 0x3b4c47c841f0956 0x10843338643192a))) (q (q (w 0x231445b868d0632 0x1c9448988dd1222 0x243c58e875f1926 0x6221ecc62108f6) (w 0x2c744eb83030a02 0x2d12211c725172e 0x158c81485ad0956 0x199c0c488a7193a)) (q (w 0x135454b44398c42 0x1d642b986470906 0x147c54985910b2e 0x16cc3a582391706) (w 0x2a9402d8a990772 0x2a7c2bc8123019a 0x12160468ed488a3 0x114452987dd03a6)))) (q (q (q (w 0x2a9402d8a99044e 0x114654f8123019a 0x8e452987dd0909 0x11444a98a1d039e) (w 0x2a7c1dc8a99154a 0x33402d8123044e 0x198a113cef91cee 0x3b94360888304d2)) (q (w 0x22e446e88af1642 0x240c4828e63165e 0x1cfc6c18b3b11fa 0x199c34682410bb2) (w 0x224a1dcc75f0c42 0x135425488af10f6 0x1a3431083b90ac6 0x2a7c09182411012))) (q (q (w 0x1f743ec87cf14a6 0x1cfc54d8a690b66 0x16c54c85d90e4e 0xa1425487ee88a3) (w 0xdd410d85530ac6 0x1d7c62683b91012 0x1c9c2ef8a9b14d2 0x110a10dc343153e)) (q (w 0x2a642d9821b0a82 0x2a942288dc500b6 0x12bc770421b819a 0x1fd4046846f08f2) (w 0x38bc65b8123064e 0x89c54f821b14a6 0x1144549805b1532 0x86e0668aa50a3e))))) (q (q (q (q (w 0x1fd423784d70d11 0x192453b8f81064e 0x147c54984510436 0x334552822700b6) (w 0x764529421b8bbe 0x112c25788090ba6 0x11443ab83270fea 0x48c02d8a991526)) (q (w 0x73c2bb44519cee 0x11e423785cb0ba6 0x159456685ce890b 0x3b4c59d858b0a9e) (w 0x12363af868d0b66 0x7640e781c50415 0x12366a5848c8417 0x20241ba85090509))) (q (q (w 0x82c24687dd14a6 0x48c3108c4d08a2 0x287477c8e77153e 0x177c393821b12a6) (w 0x2a9402d8a99044e 0x147c54940cd819a 0x33606680ec8417 0x3b63ee81d90119)) (q (w 0x228210dc2b31acd 0x108a113c5d90c42 0x108e3338b1d16a2 0xef477a8b6d1641) (w 0x12361db8b8a88a3 0x30f2253c72d1ac9 0x265a255c2dd076e 0x324459d88fd0996)))) (q (q (q (w 0x1cfc34686670c42 0x151a265c75f0bb2 0x132c2af85b70dd2 0x176439f847b04c6) (w 0x1a34333875f0c42 0x19ac0fa8cec84c7 0x1cbc32644cb8562 0x135602d875b0eae)) (q (w 0x14064ca81a713f1 0x33fc6f4856f0b49 0x1f6c3ab45099396 0x16c0a18e928a47) (w 0x29a2a3c0a70fb6 0x151c291455f9d06 0x149c05345238abe 0x76476f45479406))) (q (q (w 0x14bc053455f8a8e 0x2cbc66e87a48b03 0x330c27488510696 0x1b7c78983030ce6) (w 0x1acc06983810f02 0x126c2b78d3b12de 0x37a424184db0baa 0x15e42c883c505ba)) (q (w 0x33843fa875f13ee 0x1d5c67d81251422 0x146c5008cb91cee 0x28c4fd8581128e) (w 0x284c39f87db1372 0x16c50385d90a46 0x311c502855f0e4e 0x1fd224dc0a70a8e)))))) (q (q (q (q (q (w 0x16c3ab859b19f6 0x157c24d89951d06 0x13542a380a70fb6 0x164c28b40a78fba) (w 0x7c76f449b80b6 0x151e3108ed08a47 0x1c841318b311b05 0x29e0538e3084c7)) (q (w 0x157e21f81f714f5 0x4922c0c10d1e11 0x29c74745939b8e 0x251c05381bc8b2b) (w 0x169630489948b3f 0x1b60558e6500d9 0x16de503805b141d 0x23b44328b2f1441))) (q (q (w 0x174e3a183b711ee 0x28c4b78393145d 0x25bc0d2877713f2 0x14222f6c72313f2) (w 0x15b4815450983a2 0x1d9a31eccfb1bd2 0x3d7c3d8464189b6 0x15428546638d4a)) (q (w 0x44c6738be30a2a 0x19ae4f081248a17 0x492344c7251001 0x2c0409240df81be) (w 0x11e42d189bc8d4b 0xbae17581248d7b 0x66e0cd86030149 0x2cbc365850b13ed)))) (q (q (q (w 0x32ac363857911ae 0x281c39f875f0d1a 0x1ba605389f900b6 0x37a23a2c8910249) (w 0x1d4e2cd8b370d1e 0x1d8e34a828f0d8d 0x1d9e12a87cb18e1 0x4921cec39d0249)) (q (w 0xc3c09241fd83fa 0xc4e1898124861f 0x492104c2090249 0xc5409243118622) (w 0xc361868124862b 0x4923bdcb050249 0xbd407440e381c6 0x36e06d812481d3))) (q (q (w 0x49206cc0d90249 0x1cc409240e181c2 0x1cd639a81248e63 0x49239bc7370249) (w 0xb9c09242038406 0xeae17a83aa85cf 0x492174c2e90249 0xe34092438b8716)) (q (w 0x8161028124871b 0xe9a108c2f50421 0xc2c09243a785ea 0xe861d081248617) (w 0x4921cfc39f0249 0x314c0924781967e 0x1e9e5f481248f4b 0x4923d8caf10249))))) (q (q (q (q (w 0xbd406147eb9836 0x20066cf81248187 0x49240cc9010249 0x9fc092485398da) (w 0x21b6609812484ff 0x49243bcc790249 0x33a4092487b9a9e 0x220e6a4812490fb)) (q (w 0x492448cd2f0249 0xbd46c548939a62 0x22966ea8124913f 0x492455cda70249) (w 0x37fc09248af9902 0x232e6be8124918b 0x492107c20f0249 0x394c09248f196de))) (q (q (w 0x1496292812491f3 0x492480cf590249 0x382c092491f98c2 0x259617a8fa2924b) (w 0x4924b8cc6f0249 0xbd462d499798d2 0x127624e81249337 0x4924d6c2f518a9)) (q (w 0x25ac09249bd9452 0x272e53e812492d7 0x4924e6ccd10249 0x3ebc09249d79b82) (w 0x27d67df812493c3 0x49250dcdd30249 0xbd47944a219f2a 0x28a66bc8124944f)))) (q (q (q (w 0x492517cf890249 0x2e1c09240838106 0x29f66a9812494f7 0x492572d0030249) (w 0x345c09243e787ce 0x2c065c2812495e3 0x418a582cfe90249 0xbd41d24b1185ea)) (q (w 0x194e3298124874b 0x492593cbe70249 0xe1409240f781ee 0x1b0e3618124870b) (w 0x4923b8c7710249 0x116c0924b2b9972 0xbd617a8a0a88b7 0x492505cbef0249))) (q (q (w 0x30540924b379892 0x83610681249677 0x49205ec0bd0249 0x36a409248819102) (w 0x2cfe5da8124967b 0x492415c82b0249 0x1a0c0924117822e 0x203e40781248d07)) (q (w 0x4922fbc5f70249 0x63c09240c18182 0x4961308124831f 0x2aca0edc06903b5) (w 0xb7478342619fee 0x2d264cd8eba9683 0x1e7458384ad0fdd 0x37471c4b518ebe))))))))) (q (q (q (q (q (q (q (q (w 0xd34147826a96a7 0xaac25286c10822 0x23d446e88ef163a 0x23b4597834f0fae) (w 0x1c6439c874f090e 0x8ec117426b8ebe 0xd3609e83310f12 0x60c55880ed156d)) (q (w 0x2aac18b8ab50c92 0x1d5c3978aa900b6 0x2acc44d8a010fba 0x3320c1caa71e1e) (w 0x1c7c09843178a5e 0xd3e38983108263 0x40a4411843d0745 0xe8e3338b1d193a))) (q (q (w 0x10e2208ca7b0ca5 0x1bdc375830317c2 0x23644618b8103ea 0x10e61ba86210846) (w 0x20f409580390075 0x24d437888450082 0x242442d83030f2e 0xabc21c80b31cd6)) (q (w 0x17640678667080e 0x205c4388b8103ea 0xdd431084231186 0xba41c583148073) (w 0x10637586d48077 0x2e02095c5ab0a71 0x26da18ac37f03ea 0x3a1a1c5c5610dae)))) (q (q (q (w 0x101e3908e031976 0x121e1bd87230ef9 0x1c945cb8b1d081d 0x7b404388ea881f) (w 0x15863668546810f 0x1b363a7868911dd 0x3ac236ac75f1f95 0x9b46af46d7968e)) (q (w 0x1dbc2d187ae8f2f 0x10a683584288edf 0x9762cd811f04b9 0x37b23d7c52d14a5) (w 0xc4a40bca59186a 0x203a41ec32708d6 0x265a49acce70226 0x1c8c12d49b783ae))) (q (q (w 0x2d1e2cc8e2084b7 0x41da1c8c3911315 0x95c03584dd00fe 0x297c04e869b13c6) (w 0xbbc7888b890452 0x312c54484ef1456 0x44c09e8cb511be 0x14bc561896303b2)) (q (w 0x5da035c9eb0a4e 0x5e4035407f938e 0x1b6270806c80d7 0x146c524806b1565) (w 0x11e42bb8dd680d7 0x124c2d7417788de 0x12aa114c59904aa 0x40e42ea446f866e))))) (q (q (q (q (w 0x35c23844ab99f6 0x30dc50045af81ba 0x271e6958ab08d37 0x3d0477c8437156a) (w 0x2aa42ec8a01019a 0x16c55589d10d36 0x16cc44d861f0fba 0x356c06e868312fa)) (q (w 0x2ea40c188df027e 0x60e00385b314aa 0x4fc09d81c51155 0x38410187310626) (w 0x28b234dc0a3000e 0x183449688ab886e 0x374302897c94bf 0x2ad455485d914be))) (q (q (w 0x18a434d8e771036 0x28c0668ef91562 0x1a6e0c1805b1556 0x181631485d90c09) (w 0x18145adce771569 0x1a0c4be881b1552 0x3be4558800701ba 0x2db602d8aab019a)) (q (w 0x206c55a84cd1551 0x73c496897d1cee 0x2ac45b6813f0c1a 0x1a6c0c180cd1df2) (w 0x24b20c1cc8b1402 0x103c46c88150c6a 0xdd43338a5f018e 0x2aac73b8783156a)))) (q (q (q (w 0x2ac4066818300b6 0x397421c44cd9df2 0x103c2a6885f1e26 0xdd43338a5f018e) (w 0x1ca42ec8a6d155a 0x1d1c77c8ab1019a 0x28ec16e805b1556 0x2aa45008b5b099a)) (q (w 0x386c6ef440f9566 0x13142648b2f1ae6 0x3d0c45a82af0562 0x10dc3938793082e) (w 0x1a34312873f0bb2 0x10e43338b5a8873 0x16c5558a6d155a 0x3be455880cd1552))) (q (q (w 0x1cc473d8ab7076e 0x10d22a6ca01099b 0xcc430f8ab10482 0xb9c38886c3156a) (w 0x153451d8e770f06 0x1cc473d8ab70e7e 0x60c02d8aab081e 0x39aa207caa91566)) (q (w 0xccc17383ad10aa 0x9046aa82130662 0x199c39f868d0ebe 0x181406b897c886b) (w 0x116c20488e514be 0x2ad421a8ab71cf6 0x18940c18e770f06 0x2ac402d8aab019a)))))) (q (q (q (q (q (w 0x99c59041839df2 0x28ec19b84cc84cf 0x2acc20780a30306 0x38bc55a41839552) (w 0x280477c8ab101da 0x2954554805b1556 0x25f2204cab30306 0xe1c77c8437138e)) (q (w 0x2aac2ec89d1019a 0x16cc44d861f00b6 0x247c5008f7b156a 0x29543ee8409156e) (w 0x60e5598aa90306 0x218c3a088c70081 0xe1e1db8c210d1a 0x102657f8b711919))) (q (q (w 0x2802207c54f1b09 0x2acc0c1872f1e5a 0x16f44ec83028307 0x156c19b82dd06ea) (w 0x60c5f58aa6899b 0x16f62d680408a9b 0xc42306c7c1123d 0x153231ac3a101be)) (q (w 0xbac188469b9e1e 0x215606f813e8e83 0x21b20e4c1c90709 0x17321c2c7870d4e) (w 0x1a9e49184c3038e 0x37aa3c3c71f1e99 0x1f0c509486396c6 0x4f47788ec09137)))) (q (q (q (w 0x8e44fb81131286 0x213c663426f84de 0x1d4c2e68de9023a 0x11444ca859b0d1e) (w 0x7446fd826f128e 0x146c7b98a011246 0x17ec05189ff2126 0x244c46e868d0d6a)) (q (w 0x15944b7855b1406 0x11ec4878b1d185e 0x1cfc18d411d8e46 0x37c75d820c8d1f) (w 0xe4c1ba8edf039e 0x2ffc501811d06ca 0x283a08ec9f90eee 0x2ec408e80a70636))) (q (q (w 0x28c391847b1222 0x148c6ba411d8e7e 0x83650080a7141e 0x384436e8d6105cd) (w 0xeb483683b70086 0x84c14989950dee 0x37ac65387a1011e 0x2cbc22988dd1c0e)) (q (w 0x23b447a885b1776 0x1c74313868f11ee 0x1cfc3cc80a31412 0x39dc718408f8d1a) (w 0x28040478a0f1422 0xd9c840408f8852 0x83404789f88527 0x23e08e84291422))))) (q (q (q (q (w 0x4765ff8c471405 0x14ca106c08f141a 0xc6e50780a31d6a 0x44199877905ad) (w 0xef40898995038a 0x280418d83ad20da 0x35d450787990a3a 0x1b4c7d4431b941e)) (q (w 0x33140d08995077a 0xd94385875d0c7a 0x1f4c7bc8bad06ae 0x1ccc33c85291406) (w 0xc6c2148a111402 0x28c4a3820d141e 0x23c506873f0bf6 0x14c408e8a0e841b))) (q (q (w 0x23e106808f141a 0x23e047859513f1 0x1ccc3de85991501 0x37a2106c9b90d0a) (w 0x172c6388f491c0a 0x53e2cc8c47029e 0x3a3a18dc565090d 0x37a2229c5fb029e)) (q (w 0x121e0eb86bd1bf6 0x248c76b81d7105a 0x27e4051896f0a92 0x143a291c5991422) (w 0x42543878de1109e 0x16640e785cd0c9e 0x23dc43c85231dae 0x28c50887230e9e)))) (q (q (q (w 0x1f1c5068ebd0e76 0x83422987c3141e 0x284c2ca8bff1406 0x6f22a4c5fb011e) (w 0x67a0dec4530f86 0x22543878b25005a 0x116458b80e71d82 0x199435e84e30b62)) (q (w 0x173484284c30d92 0x251c49d81cf090e 0x23742918549037a 0x1d3c47b88f510f2) (w 0x283c5068ebd0e76 0x28c22987c30f8e 0x1c8c2ca89f90bf6 0x284c2cc820d1422))) (q (q (w 0xb65ff8a03011e 0x39cc016872f1d1d 0x23e1dd8aae805b 0x3a3a073c269182d) (w 0xb4503819f80b6 0x6f606787cc805b 0x836663853708c1 0x19a41d6860920d9)) (q (w 0x1a3439f87991776 0x248c0e3882c88a7 0x37a422988d71ee6 0x12a42c68995041a) (w 0x1a3431485790942 0x114e05389f9140e 0x14ec2e68dfb0fa9 0x15e44ca858f038e))))))) (q (q (q (q (q (q (w 0x172a243ca030a0a 0x120c3e783cb20aa 0x162404b88231422 0x9b440688a9090e) (w 0x3dcc36386bf1246 0x280c2bc89fb1412 0x23fa04bc0a713f2 0x1f3c3c885cf06ca)) (q (w 0x2c843ce8a110eba 0x27e4346873f0146 0x2cbc4708879014e 0x1694836426d91ae) (w 0x2eec13683ad077a 0x1a3439f879911ae 0x2842136c0a713f2 0x251c4ca839308a2))) (q (q (w 0x42840e381d10f9e 0x248c26185cd0b96 0x114c1368f73012e 0x3a04053872f13f2) (w 0x15e405185271406 0x281c3468629005a 0xe4c2004097833e 0x172c0d081d10f9e)) (q (w 0x29c4fc80a30b9a 0x13641068de8838f 0x3dcc49181c709ba 0x14b450780a713f2) (w 0x245c489887911ba 0x1a34314873f1c36 0x1342cf41c7940e 0x27dc4fc8fc7132a)))) (q (q (q (w 0x71c1df83b10782 0x14e2026c5791d26 0x6d433489470896 0xabc408860711ae) (w 0x28c05389f90776 0x1020e3c68d0c52 0x39f21dfc7631c1a 0x15e42c28995038e)) (q (w 0x1cfc1df41c7940e 0x23b45978bbb0d1a 0x1b1a1dfc8f511ba 0x9b41578f730d4e) (w 0x3a04053872f13f2 0x1a343148579132a 0x25c0e38a03140e 0xf2e016819f009a))) (q (q (w 0xabc7ea8bcf137d 0x1cbc4fc850104da 0x177c4fd80a3014e 0x67c503802d0af2) (w 0x42844a38e81049e 0x130c26484d11246 0x280c50386290af2 0x16342c48179038e)) (q (w 0x13404b83cb078e 0x1b1a127c02d033e 0x1cbc4fc826d055e 0x93c2968a0f014e) (w 0x13404b81c71406 0xb42bc86290d1a 0x16c2016c19f140e 0x1c2c28785cb1c0a))))) (q (q (q (q (w 0x283408e8e80809b 0x1634236402d805a 0xb44ff40978b12 0x67c3e1814e805b) (w 0x2ffc501802d1426 0xb673989ff1d02 0x4427782591c51 0x28040f58cc5021a)) (q (w 0x47602d89ff0a36 0x1f3c3a4872b0981 0x142c4fb85ed1422 0x27e41de805b12de) (w 0x2cd4214414f814e 0x4744ca814f1402 0x47605389f912de 0x146c6f48b471401))) (q (q (w 0x284c3e18e2d0a2e 0x27fc6238a0d023a 0x11e4106411d80b6 0x47476f414f80b6) (w 0x28441c98f6c823b 0x284c2eb83bd034a 0x166c2cc8597132a 0x15146238a0d1d06)) (q (w 0x25bc016854f0146 0x1d5a0cfc0a713f2 0x1cbc0cf811d0b92 0x27fc74089ff005a) (w 0x421426886e8823b 0x424c506826f1246 0x283c02d8c47140e 0x15c450889ff0a5a)))) (q (q (q (w 0x67e08e81cf005a 0x37a45a387c31d01 0x73c016856f0ad6 0x146c500819f1426) (w 0x27fc76c89ff023a 0x307401f888c805b 0x27e40538e80823b 0x27fc74989ff005a)) (q (w 0x67e1db8f70805b 0x1a3437a8b030ddd 0x340431085b6838f 0x7ae506802d140a) (w 0x73c284826f1135 0x14bc51689471246 0xa744ff84a71422 0x16c3268a07140a))) (q (q (w 0x29c4fc802d0d6a 0x27fc7498e8d141e 0x1bcc58f8794841b 0x33f46f4424f8eba) (w 0x83450687d919f6 0x73c5ff8a03029e 0x3b742968947141e 0x39cc4ff8bff1406)) (q (w 0x25bc0698710841b 0x199c203426d841a 0x129c50883930aca 0x193413685271406) (w 0x28340f589ff053a 0x8344b7802d140a 0x7ae053805b140e 0x1bd46ee8be104b5)))))) (q (q (q (q (q (w 0x320c45185030dfa 0x28441c986c304db 0x8344b787270146 0x281414e80a713f2) (w 0x1f642a081eb005a 0x39dc508402d83d6 0x8344b7802d0aca 0xb4069891e805b)) (q (w 0x7ac106896f0fb2 0xb674789ff1d26 0x2ada051c56d1731 0x3c3c0c140a7a0d6) (w 0xadc0164183a0d6 0x83600f8f0e83d7 0x39dc4b1426f82ce 0x7c0c1426f84de))) (q (q (w 0x39dc5e0818384de 0xa7606689fe84df 0x60e0c1853104dd 0x30e5e180c31489) (w 0x9be0168ef907d5 0x346215bc59113c5 0xb2137c26f003e 0x9bc396839394ee)) (q (w 0x2a6c6278aca84df 0x834340826e878f 0x12cc829420d84de 0xf2e3408d1884df) (w 0xeba229c2030619 0xc84446883b0766 0x1cf416e80030162 0x15344aa40038676)))) (q (q (q (w 0x41ac297852d0163 0xebe2c58bdc8643 0x108416e871f0bf1 0x1e421d9c33f0632) (w 0x3072243c78f1bb2 0x1d0c58c8b2f052a 0x17c54442958786 0xab4052802d00ca)) (q (w 0x129e08683ea8787 0x12a623c847309c5 0x13061738a7b0659 0x35ca264c6530059) (w 0x1a345dd8b2f0082 0x142629489628a03 0xb2100c2010059 0x2c7407d450b8c8a))) (q (q (w 0x2c840e9890f127e 0x3be401640fb811a 0x148e31889528a2f 0x256229cc9f50059) (w 0xdd421145238a46 0x1506517802c8a77 0x18022a2c76116fd 0x1bcc02087d10086)) (q (w 0x38043be8689108a 0x31d2020c375163a 0x89401640438e32 0x166430e802c8a93) (w 0x163e31287928ad7 0x26322cac3b70521 0x7822cfc55b0aba 0x1a401645a583b2))))) (q (q (q (q (w 0xc861908a928b6f 0x17263a5854d1859 0x17222ebc205161d 0x1d2c2a68955062e) (w 0xc243ce4317805a 0x1726268890c8613 0x9b20bfc17f0059 0x18fc016426d81a6)) (q (w 0x17e61e285328bdb 0x247c303cd8d1585 0x38409f830d082a 0x1876101802c8c13) (w 0x1f1448f46098c12 0x1916126802c8c7b 0x2430484910059 0x114e229802c8013))) (q (q (w 0x38400485a50059 0x2cac2968a888013 0x25c444c81d912e2 0x7f4016449183b2) (w 0x1a6c2488d8c8b4b 0x10544b846098012 0x1824561891f0bee 0x1a6c004849111e6)) (q (w 0x1056030802c8013 0x17de0888491827a 0x2ae4304c6470059 0x2c844878b1d1b06) (w 0x2d3408b8a3d078a 0x63c4bf85650bee 0x2aec3ed8ac71582 0x247c38884430c7a)))) (q (q (q (w 0x24303805b1c5e 0x81401641178d36 0x25cc2fc898e840b 0x764248464792d2) (w 0x1a6c0048111022e 0x45e382834e8013 0xc4a0f7c1ef13b9 0x133a1a7c0d905d6)) (q (w 0x14a400442f385e6 0x193e84c897a899f 0x25ea041c0df0105 0x98c54c46858aba) (w 0x2a6c5528a9700b6 0xf3429382639542 0x1a2600484cf024e 0x18646f806111a9))) (q (q (w 0x133c34487f715e5 0x206c7aa46898012 0x1a2600484cf0d12 0x1a244948e2f1ea9) (w 0x20a344c009099e 0x38bc2ae898b039a 0x63c2cf40838a9e 0x133c34d86890106)) (q (w 0x2cdc7aa40838012 0x20e00484cf0106 0x24e20c7c0d90e81 0x44c43d455d932e) (w 0x1a3e6ab83248d13 0x1a9e08381111511 0xd8a041c0830059 0x90c016436385d2)))))))) (q (q (q (q (q (q (w 0x886110802c8487 0x20c004863d1ea9 0x3842294009899e 0x12c08b85128107) (w 0xc42025c1110276 0xb208bc7010e1a 0x206c01644539cae 0x4fc01288d4899f)) (q (w 0x3fe4004463d9d76 0x1b765f8802c8d93 0x171e36485c70011 0x262e390590011) (w 0x171e01680cd1529 0x2602364c51b0a32 0x2364c1898f011a 0x1e6454a855b04c5))) (q (q (w 0x16f2131c0cd0e96 0x2eec48a87610ff6 0x10f447e81f50bc6 0x34ac0c488bb09ea) (w 0x2c444bd83d30702 0xf5c2ec86210e02 0x156c3a387c505a6 0x2a645528a97189a)) (q (w 0x1cac02d81ef152a 0x33400482dd0d6a 0x1b24062881b04c6 0x98e0168127079a) (w 0xf4e083886b1f85 0x16212dc75f04b5 0x44c65a894f11be 0x153402d8a3900b3)))) (q (q (q (w 0x98c062874b0d92 0x2a942c2838a8b7b 0x268408982f311b6 0x2451c8a9512f6) (w 0x70c0ea80c50d6a 0x16f40d081d9039a 0x1d2c364854d04c6 0x16602d8058818b)) (q (w 0x272131c5270189 0xb244a480ad096a 0xb2603181d504a6 0xe2e3ee87c5158d) (w 0x3bb446a8c191039 0x76430283d3131e 0x2b845638af715aa 0x1cbc382805b0012))) (q (q (w 0x98c1c584d50eae 0x3143a586c90a9a 0x2ae43028ac087a7 0x50c1eb8abb12fe) (w 0x7bc00484d507a6 0x1cbc062812700b6 0x1534131838b0eae 0x7be36e874b0d92)) (q (w 0xe2e2b784db1199 0x4341ea894f00c1 0x253a030c05b0386 0x20720e1c05b020e) (w 0x3b44d743d38222 0xf5602d89a9134a 0x58a0edcce503b5 0x85410b87f12122))))) (q (q (q (q (w 0x20a419284eb103e 0x68c044886110d2 0x19cc0ed89370116 0x15cc20385790906) (w 0xa41c085650fea 0x3ac4c48177018e 0x6c46f8eed03c2 0x176431283d311aa)) (q (w 0x32dc0ec87dd029e 0xf345608adb15c6 0x1ddc395805b024e 0xb7421b81c30ebe) (w 0xf541e287430012 0x314016806104c6 0x1b743a586c90a9a 0x419481a402983de))) (q (q (w 0xf4c46a8eed011a 0x240ec87dd01da 0x1b740f7879900b6 0x1d2c364854d0386) (w 0x199c01684370bbe 0x2aea044c0c50c5e 0xf1401480890ac2 0x7bc02d826307aa)) (q (w 0x1b740168061086e 0x1d2c364854d018a 0x181467a80588053 0x149c0448abb147a) (w 0x1b242a6805b0012 0x22601480c50e96 0x76474f87070699 0xf3c2938ac1196e)))) (q (q (q (w 0xa40448a470226 0x1b242a6805b005a 0xa636e80c50e96 0x1b7401484cf159d) (w 0x206c03089a68113 0x2aec7558ac880c3 0x2ccc4c0408b80b6 0x19341e988971dda)) (q (w 0x133c51f8ecb078a 0x1b7402d800900b2 0x22c39f80890386 0x1b242a6802904c6) (w 0x33d2046c1ef0e96 0x243c58e808d04b6 0x2240f7800908f6 0x23601482630116))) (q (q (w 0x3b651e8eab147d 0xf4c4c08eed11a9 0x2c7412d802d1036 0x3b41e28b21121e) (w 0x1b740f7800900b2 0x98c04580890386 0x1d2c364854d0052 0x23743b18a1e80b3)) (q (w 0x23f44828825165e 0x159412d84d11212 0x373c55e892f0702 0x1640ec81d519ea) (w 0x49c1e6808d0b1a 0x224314875f0012 0x98c045873f018a 0x235202cc1ef0052)))))) (q (q (q (q (w 0x1f742fb89a503fe 0x1645a6806109aa 0x1b740e1802904c6 0xa63a586c90a9a) (w 0xa471785270885 0xa60148e2f1546 0xb202cc6f31429 0x1c2425f40618492)) (q (w 0x20fa044c5a704fa 0x18c454a408b851a 0x7f43d2408d9572 0x21da062c36506ea) (w 0xcdc20040ed8226 0x16c555417786ea 0x18a43198adc8347 0xcb410e87b083ab))) (q (q (w 0x2d420edc2e715b2 0x18c05241e1965e 0x414150899f00ee 0x76c681832d021e) (w 0x37c296838883df 0x1ec45cd81ee83ff 0x1cc411e88531416 0x247406f81ff1362)) (q (w 0xb9c18c880114fa 0x3b220f7c1ed0f32 0x23ac50d8077004a 0x278408a87eb10a6) (w 0x1cc446586a5065a 0xd6a0ffc3e505ce 0x417c0ff896311f2 0x6dc0f78c051232)))) (q (q (q (w 0x7b40d081b10356 0x116c4b141ef87e2 0x351c76641ff8a3a 0x255210ac2e70b26) (w 0x7bc4ab811f03fe 0x1fa0ffc3e50d4a 0x95c1ce807b1796 0x23ac05f836280ff)) (q (w 0x1fc3bd811704ca 0x130435281db043a 0x1fe49f89e114f6 0x2e6c16281fd0ca1) (w 0x1fc111805f065a 0x6940d48919005a 0x68417381ff1282 0x25f202fc3f103da))) (q (w 0x1fe4c282190fda 0x26ac10c87ed1345 0x2b9430f807f034a 0x94c16281fd049a) (w 0x267a03fc0690342 0x1dc40d081a5132e 0x200403f8877020a 0x2fe02f83f103da)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51510039270701650262369069227596488723),(2,28317910084321058956377862563986749229162681122820),(4,12953264180),(5,163),(6,119860593524869),(7,8301967165713808564359),(8,1013428126947205273),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1139534415212847257),(19,13691822217),(20,16711688345),(21,125355601207437),(22,168),(25,13691822245),(28,1393954484703910892719129084686172580873502745),(29,9002853371271070253108),(30,4685909879624235917343),(32,20942606016411371638347428213423160801718251885269235074973740),(33,2535600817613114759186888637276189),(35,68917073748249971617046628),(37,7932946712547625590836),(38,633901168695811224612172939479),(41,67102725648525156399825031),(43,285857938298936282707408083334315654616395251412582444),(44,3992000829069911751694300647170392525063536684),(45,2040039),(46,87421443252359),(47,631418940022364695234773000216),(48,127554490237064),(53,9150454321263617163295),(54,4888617840696665883006955257184390),(55,1080995317645107374),(63,30409599678914082935671112530026463265),(65,103364361756724),(66,1153060607929073883),(67,64986847011609844342243352),(68,77077913376038259464462529),(69,30830043591088597041725444),(70,1026943868463816800),(71,14093884491595489222703),(74,1040449725516685447),(75,123315119551120690450546719),(77,549710363109187388973622886534),(79,72544072572557129944342660),(80,9408969986661927780404),(81,9445872508951267483836),(83,139654957023358),(87,139654620971134),(88,117655797940248),(89,309521886043610281053641711636),(90,77380587570808036982833302),(92,8191075032088595030158),(93,896314743211597958),(94,127008962437172),(95,42373807772990170177182800551008772120),(96,1085494519158644788),(97,626471412692340663122442764341),(98,73751227284039010009751613),(102,136904298537032),(108,84122639949876),(109,86321663205428),(111,86321931657268),(112,84122639835188),(113,86321663090740),(114,824244503850426503),(115,762606125262424594248332877869),(116,702643465285042229),(118,77076953924637605676392500),(119,314474553079606472410241867796),(120,10469212185),(121,269899643983874462139260510214),(123,6235706646177697013812),(125,348486532179303863010143132755383070212120),(126,7181353014),(128,9445881518349881163991),(129,309520675531379683284700364822),(132,14942250052158476574726),(139,138001326964788),(142,767559398716689968332360032263),(145,138555177050236),(146,1032486727631527872911997935668),(148,9445881520548904444119),(149,1148536115768320153),(151,888879335955602834946219499542),(152,2576165632587738844808485624078365),(161,9445881518349881188567),(164,19647332235247982129446937),(165,12885426201),(167,136904298946775),(168,171559418060985621485493547106140721390246825567769100644532822020),(169,16107044889),(171,140202431144086),(173,981889732597473426),(174,995397782834733202),(179,10201538584),(182,4612235524106072006685),(183,4686036011199792324637),(185,39881302521181483182598833949612605573),(187,96718677547956825695363104),(191,130857387729079),(192,15301640289),(193,16980385985),(194,614073270296354544392610226198),(196,1711436585126035516),(197,557121078272726585324201902213),(199,1098981673440272436),(202,17046683735),(205,36889910659587441266796815693953204360),(207,792320012116377257676275900445),(209,136903559790678),(221,1080982120351064196),(222,6287839156975481951380010592092181),(225,136903627317395),(227,945894396807558010311237492819),(228,8892344059557907259444),(234,1117019159009239113),(237,7010614028955859263540),(238,711647910324084761),(240,4605276767710550536411412497807127082120495134),(241,9335137996365679403184),(242,14093884491595690663998),(243,7261652348470038079605539724869670),(244,9445818456959444263057),(245,12953460911),(246,12886237208),(247,631418940022116997255267622936),(252,1315079681447600132),(253,1315106069726666756),(254,95119098552372),(256,15369347237),(257,92919806599220),(258,15369281588),(260,95118292983860),(261,14361886745),(262,139104395993281),(263,5152348602382944499068770406547508),(264,1026915284114505781),(266,41875631344678594525256793293012901940),(268,761166618121920564),(269,792320012706673068033370742801),(272,15503581351),(275,309519165776233375327597371445),(276,9408852905719288570009),(277,15033630816),(278,9408879933364500881543),(279,1035923583082487942),(280,1035927981531652233),(281,7708078258839841559098541828579348),(283,279807395833728110513388732462),(284,38388006967746290789048373),(288,108505778346419773397311553),(289,96768164659336),(295,59155777866239717244710829840044695620),(296,96718677547956825762471984),(298,9408852905719489896601),(300,15436669071),(301,1711437685778194461),(302,1013428126611857567),(303,93091900318794869966807076),(304,16644751480),(306,102266259734690),(307,38388006967746293205024828),(309,21104030033901641661387213545088237624),(310,2535588430353375912314643411279901),(311,1044962122311278799),(313,93091309770781282659573780),(314,118211594215559),(315,96718751551107551914565649),(316,1026918033095172228),(318,9408884439714182652111),(319,623995531359238160629116338228),(320,113260906135695),(321,1144019320927789214),(322,38388006967746293205286972),(323,8301904128510815764552),(324,2393485283571957786742675004956694),(327,14093884496544902029359),(328,7646782895130054670844387771531317),(329,93091568047717962198982676),(330,124826276897675129070723119),(333,5131989433544352968066905574359180),(334,16711950408),(337,76775645027646455489872070),(338,1148557008301646014),(340,131402243891334),(341,2576175541247943486330891066114104),(346,980482363435267818592701521951),(347,74961702855361106359713912),(350,2576175541247943486330891066376248),(351,130872307921278477994967060),(352,72846082454832482526281868),(356,477897147035715376582063341701),(357,139103255052384),(361,140204444647617),(362,14093884494345342033979),(363,126457663250599),(364,8438014772809279175623210403414047),(368,93091014645394101443641389),(369,15385156547615750807578),(370,9335151512112766689501),(371,12282388532),(372,12550823988),(373,12013690932),(376,2576175541247943450299891802611741),(377,131951059804241),(378,14020390255875379257397),(382,15435874401),(383,64985555771055928104198196),(388,2576168112700828914875934930763838),(389,103914923008052),(390,103365100077108),(391,1098981675118133300),(392,1098981675118002228),(393,1098976176620339252),(394,37783101291044110783127597),(395,16711860310),(397,1711436586065338397),(400,16980295766),(401,5172633491494854327295388845072537),(403,134705074331846),(404,8191322751510859112615),(410,1139543212379906212),(419,614090803816416130059610931383),(422,576949578293925116660155621526),(423,1098968479300739124),(424,130870721258093759498174490),(426,8412728730129971986462),(427,1153060607929049303),(431,103363288014900),(432,105015844151461),(449,14020088508101261893661),(450,42041724011790268927789950927698673716),(451,2576145825548512271807736621473830),(453,77380144799402424238579865),(454,139100906020916),(455,1139514621251829917),(456,136353804419100),(457,136905574195425),(458,8781690632659889864870),(459,9408979012007419895968),(460,12214804534),(461,115461677007078480159907902),(463,139100905906228),(464,139100905775156),(465,567611759503734256304188129306130849841196),(466,7084410015748688412725),(467,9298023808194401632309),(468,7896071240446439505981),(469,9298010295745312423989),(471,314470925933374893678549016607),(473,435612607391058122191267726686163176669190),(476,172884213936310199262715391661666451652673),(479,113945944480637461352546351),(481,614066621905435571060833452081),(483,195728371441768),(484,76473450434700799683182664),(485,2031768),(486,548888),(488,2454458798286957949166765570514961),(492,2576175538829649066693219569819701),(495,1031444175261311109),(499,633902378470167533839113682996),(501,139104865665144),(502,80273342496889),(503,9371806280889344049310),(506,111225861386504544165945392),(510,2352920464969117355703745498054685),(515,2535568626940816239306471794769940),(516,2393485283571957786744324742176797),(517,2150170654704944627616125928456236),(518,38388007003775639375806520),(519,1153045206041075745),(520,631419242253896213419093295156),(521,1139530566855147724),(522,10268778631),(523,314471832996706020120186093616),(524,77379554359468629844836509),(527,1711436585125765173),(528,1491011),(529,1032479775865302696976548560949),(530,765085332285368784425711026229),(531,860288146155643045),(532,1015895),(533,126035128889807458127126588),(534,950348591616016516),(535,124804368744580),(538,3712052377868048269411659817984065),(540,21103786612797840941451953055822520382),(541,9187523502031695700121),(544,10603446297),(545,138555176222816),(546,15302492357),(547,63475357754257671850197139),(548,15302434948),(550,108203214796074095909396553),(552,2576175538829538215069448933728281),(553,140204444647665),(554,12027664488512367419398),(556,999917328669024391),(557,140204444491828),(559,7896134314484615553175),(560,126457663250566),(565,122060220711091),(566,15053020595190753755202),(567,314471831225602389870454767636),(568,923326993851793540),(570,1693419988264484920),(571,932334193106534532),(573,14093884498193834369118),(574,986377388634980484),(575,13872496543862660833336),(576,2576165636215955190224169480740893),(578,77380550627781392704594073),(579,633901773896676373164203671724),(580,96718751587136349269319728),(581,628946386297930151885222052014),(582,2576175540339293496502987849465878),(584,87971199107207),(589,9445881520549575532763),(590,1031424930250530868),(594,933445177517486532621052477519),(595,9335169481426064302200),(596,131956093886608),(597,5192923331156999191128259740041336),(600,314474553190286936850955493405),(606,131406069620886),(612,127006345191476),(613,287236245327359959558202499117),(614,2576175539736011313429877187059736),(615,2040037),(617,111225344864159682556985361),(623,72845344589573134576918664),(632,314474552895139031673011953689),(636,1148550411231920335),(640,124826276857169123924754470),(643,87971198992405),(644,136349643186200),(645,16175145189),(646,14966907031),(651,16712081633),(656,139648178307145),(657,1026904286045216792),(658,1031424931592904756),(665,38388007003775639510040632),(666,17047486590),(667,123709756727431),(668,127005875159092),(669,1032479775865302696976884105269),(671,15385052987366927048740),(672,125906699345972),(673,126035018123768025208995866),(674,1711436585662898236),(675,13134644792563942072388),(676,15503646887),(677,1004404982089474194),(678,117658012811350),(686,74959304463334464452722704),(687,257522057164118435732297777157),(691,2515281263158786803703400460992540),(693,9408924972110761877666),(697,131956026753228),(698,138553499295951),(701,32702415028987521927355516848328005818250493804588),(702,14462751817976295047214),(703,314474552710676099483480530992),(704,968380033428299924),(705,106389051208812818512216095),(711,1603340847884836937),(713,1098981675117879348),(714,7646782895130054670844387771473973),(718,1148557008704381135),(719,138548934877277),(722,11611185204),(726,279808000370424893023302664236),(727,7563894739682481840262),(728,1035947775090065607),(731,10268844169),(732,96718234826099057001693229),(735,591773725641465189799872036896),(736,76473782561664169179316385),(739,16710893640),(740,111225344855152481691770897),(745,113945944467105218839371798),(747,9187509969790390550580),(750,15436906723),(752,8376937259345317314067443151683621),(753,2535603293493341066040609612382237),(756,107598678058758090038738980),(758,16175145191),(761,1062977070777794724),(764,314474553374930038865850195999),(769,105016045478050),(770,37783101291044111923978269),(771,16644833376),(772,16712016101),(773,314474552821352054828417941533),(774,140204444622900),(775,16711950460),(776,287221736446443472858439221268),(778,1080987620459790493),(781,8892375605649576943782),(782,11074052148),(794,9335151477473183735860),(795,1153061707239350462),(796,139102583455768),(798,8855180337290299998354),(800,1139543211977195725),(801,13208440776058035019846),(802,127555161325704),(803,42206680655955148702089181132784861212),(807,1026906485068472348),(809,1040435979809529908),(812,21104030014080092151882122247295901716),(814,96718677764131257546375213),(815,32040297616812779986280454),(816,11806776483217989402680),(817,77380661420846272885686447),(820,124826276857169123924820030),(821,40545064506817418961390684971266179124),(826,2271899778577775274351287710793772),(827,37480722248663321169739820),(829,77380144830940816776732848),(832,1245305),(833,7895895596213285339188),(834,85768417288264),(835,1135039063399170237),(836,968374536943902772),(839,108505446021267780706549782),(843,9445818456959310045329),(845,14362550358),(848,8892375605650314879142),(849,1148557009375387855),(850,104465886789684),(851,9150553418602596302968),(852,9445881522747994726607),(853,77380107905922524633079953),(855,8486515702030119624841),(856,8302034753246612136081),(857,1144045712428351662),(859,2352920464969228040671787516952596),(861,9150292209824074612856),(862,140203169374423),(865,136905372737588),(869,14093884496544365289527),(870,20771641897890264323698983542957973524),(871,42207857218949957398502548658251423750),(872,2031641),(873,11843381719552337100862),(874,519972560685220443149892958278675641761823),(875,21103948896836493624020395472378642488),(877,864796144030818462),(880,77077913376038258994585776),(883,37782916805584028181168148),(895,130568490055422470280331314),(904,16712007732),(920,16712114228),(922,16980549684),(923,16443547700),(930,1121499673590276148),(936,1148555905970987158),(938,7748766888976957276835357435682910),(947,9408852905719422787737),(950,47152792874854010675699743),(951,1153061708313092311),(952,824251650810110004),(953,12215058486),(954,1144052860663316671),(956,68010194853064910488985750),(957,846769649215381556),(959,4686035998006323879967),(960,134698496884788),(961,824242854582845526),(963,762607636604166552172183658516),(964,91819959591047),(971,107598678058756990325628973),(973,9335115478367811158180),(976,1720444884026638398),(977,314470018906806646048475709472),(978,1098981675453677620),(979,1121499673590530100),(983,12885893184),(984,851275997957562420),(991,16912449657),(1003,38388007003778938716012600),(1012,5172638446277990141194655717916862),(1013,1121496923536261172),(1014,968374535937269896),(1015,2150173131189928875084353894891550),(1016,1787965337157812228),(1017,139102583488540),(1020,3318039),(1022,2150158270771006118234128973406212),(1023,1751958533056086060),(1024,1148518520964980788),(1025,3514653),(1026,1148557009174143191),(1027,720662262310830213),(1028,38388006967746293205090369),(1029,2400525),(1030,1769972931565568044),(1031,7785390790849267400756),(1033,38388006967746293205008432),(1034,111225787599526599590420497),(1035,7221102377590960354330889394339904),(1036,1153060604707446836),(1037,16711983273),(1039,3416349),(1040,1040432131183157383),(1042,3547421),(1043,1008926177124515936),(1045,7342628389138921070644),(1048,3219749),(1049,3252517),(1050,38387896242220013063675951),(1051,122060220588179),(1052,3350821),(1054,8191322751509583790132),(1056,16644489270),(1057,7708107968796210795440332832440365),(1058,1783483730447679532),(1059,114852565098911131977130029),(1060,3265767563345017791948793716342832),(1061,1842030525603495980),(1062,14942340130748496445506),(1065,1098976177224319028),(1066,720662262310830132),(1067,2031713),(1069,3547445),(1070,855784546461016217),(1073,21103786600415720133422095515993243679),(1074,3547447),(1075,126035018231867610875183154),(1076,127243944051482240049889330),(1078,1139514621251829812),(1083,9408663730892552978484),(1084,3547457),(1085,100617059221556),(1086,9002812836675132104756),(1087,1153060608667254963),(1088,116009483796532),(1089,1031422181135917108),(1090,9408960997608909955229),(1091,1148557009375502524),(1092,421969742839342269609615743143273851691014),(1093,1720444884026351671),(1094,93696215663658443332821014),(1095,1148544910854865071),(1096,124807187562548),(1097,124805576818740),(1100,80273342496840),(1103,1135011021691519029),(1104,2535581006341135292622127065735221),(1105,3514709),(1106,968361341596360756),(1107,14020088509751603241019),(1109,37783101291044111924076561),(1111,77078356138419625489850420),(1112,3514721),(1113,1134990675491397656),(1115,3416421),(1116,3449189),(1118,139653412757623),(1120,38388006967746293205008422),(1122,1139542110049198132),(1123,3481959),(1125,104465886666804),(1127,12064648055249806393410),(1128,7727890247903465320234632484626505),(1130,131951194325124),(1134,3481969),(1135,87971199107205),(1137,124826092412252981700476978),(1138,963850593599782998),(1139,9371959419221404950654),(1140,9371959387881565306896),(1141,684627416702812184),(1144,564567155770944674382266662964),(1145,1008886589873487968),(1149,657604719426961424),(1152,968358592548855860),(1157,3137893),(1162,1022576255735541137062188507191),(1167,17181909044),(1168,604170053135926692917126078488),(1170,8560050449807722979380),(1172,2064508),(1178,67103315953355358341333044),(1181,1148541614467260563),(1192,2576165636215955190224169480749087),(1199,67704494910301063121977368),(1202,1135012671898640437),(1205,1139511321576022068),(1208,968361891083739188),(1212,1134992872366907445),(1219,945856316234855744563084771390),(1224,8523409190178344132761),(1227,720660062750679092),(1229,85771907293237),(1231,711649014467035166),(1238,864795044049289269),(1243,1013394038529761332),(1245,9445746393866707402911),(1246,76473819180403598176731188),(1248,32702415033070910310111986987623380248706257633324),(1249,9150598491985956544632),(1250,67128589932964404224782481017440477216),(1252,96718234826097957221376017),(1253,100616455241780),(1254,9372044968368912105524),(1255,2576165636215955190226369040875551),(1257,299616552193046385068060434461),(1259,633902378470167539337678536756),(1260,11400659863432441069628),(1261,114861087508177387602190381),(1263,309520072839492420532810653728),(1264,5608481308422950846488),(1265,1117012568181407864),(1266,314470019275912684102266372134),(1267,63478344906699133715565043604680835127),(1268,8191322730618124664967),(1270,2576175539735826751410799204630559),(1271,38388006751547669480865821),(1272,1148557009174143198),(1273,532377692803725957057456037941),(1278,14020088513050473963580),(1285,9002875899714097807412),(1291,7261870192367526728186649626689543),(1292,108206203191135883687157858),(1293,77075441242078467832651828),(1294,1121520012541624372),(1295,386578382959305066761281567924922548912145),(1296,604172774658065048909860995124),(1297,32039153918684608174850087),(1298,77078356133924276428005582),(1299,1080947480969256981),(1300,6936691930377273630772),(1301,118209782268051),(1302,309519165776233364882236907537),(1304,8560329705974398378119),(1306,16644751446),(1307,76775644847480476873769104),(1313,8486470663285670854790),(1314,9335151503865624060082),(1319,8302003220901925413017),(1320,9224471041622993944754),(1333,5903665252851260727429),(1335,9408663734191759048854),(1337,2454463750953809455402135918673952),(1338,108312164221061),(1339,1121530463808921769),(1341,631407152995700067127346233396),(1342,47153752236140336288874524),(1343,633902378470167539338148495518),(1344,77380661434358720095813794),(1346,139653278580805),(1348,1116972980930379896),(1349,93091900341310668878880788),(1350,1144014365272825887),(1352,20106967047816328580607980009158869009),(1358,14093884494344268242975),(1375,1139532208202645532),(1382,725163659088871452),(1385,172882718493960285385667454614096216334391),(1387,51512290927688938728386912515430735925),(1388,12752183459),(1394,6420205617060791918644),(1396,9482765964655509372982),(1398,1148524020670759074),(1400,1139500876215558196),(1407,96716463916146683877253149),(1408,1098981673708707892),(1410,139098758209588),(1411,14093884498194169839678),(1412,14093884498192558907423),(1413,12885696576),(1414,968389931113570457),(1416,85766739238933),(1417,1387141674270367769),(1418,7637744768020833730696),(1419,1148536116574019782),(1420,3383607),(1421,77378373722804218773110941),(1422,3416445),(1424,14093884498193834369086),(1425,1153061708313116883),(1426,544759509646406076895413289100),(1427,77380587593326032367927348),(1428,84122707066913),(1429,136904298733620),(1430,1148536116573626521),(1431,3383679),(1432,3137917),(1436,9150598490336890331256),(1437,1080950232232017972),(1438,846766900167876660),(1439,9002835359620735737908),(1440,93091568025198314727579677),(1441,1013397337601654920),(1442,108203214782563847118823494),(1443,9445881507353758130336),(1444,720661712555008053),(1445,8302003220349753483417),(1446,869283249036984350),(1447,5645379301272462032926),(1448,4259615217133325877717608864581077478777798686),(1449,59243416400322270162124933),(1450,5829873724570430832665),(1451,111225344864158031679070225),(1452,15200626083974682902576),(1454,1148518522240098454),(1455,16644243480),(1456,314471831225602389870454898708),(1458,1013428127752511638),(1459,14093884498194169970750),(1460,77380661434362020106969276),(1461,14093884496543291547703),(1466,314474553374970576210902892599),(1469,9445872508951536042172),(1470,140753863901256),(1478,3088693),(1479,8301958157964865118341),(1483,3416373),(1485,1148522920622260386),(1488,13208364209366677250121),(1489,80273342496865),(1491,671075930386694168),(1493,725165861937872960),(1495,725163654659670032),(1496,3449209),(1500,1040455223410835663),(1501,3383655),(1502,107900983300638041969311782),(1504,16643981337),(1505,1139534415481462938),(1507,1044962122512515238),(1509,6936696433976968110220),(1510,8117414155484079988869),(1512,9445818464106941358256),(1514,968358042658701342),(1515,703187724824897537175839735820),(1516,10939973686),(1518,314470925933374897526839713823),(1519,314456417236916848212670988320),(1520,3121461),(1521,999917327058518166),(1526,16912449633),(1529,21104030021515892747557267085877198886),(1531,10201341976),(1532,93696436785893249061896230),(1533,8302025743298712887456),(1534,2535603292888287675761057946026020),(1536,21104030014093996422269793254708199468),(1537,9408924968811555397777),(1538,711652310518341665),(1539,2271904730338006202848682145497134),(1540,8264852992934283845665),(1547,93091568025198314727579684),(1548,9371914347487110922366),(1550,93696104730989123407880230),(1552,11437553318590417379366),(1554,6752283043033209102486),(1556,7010447377619986317336),(1559,14020097521899197399100),(1560,13134550210374361751588),(1564,8855464076159572877366),(1565,118209513701471),(1566,2352920464969264934159934936055828),(1567,9445818464106941382829),(1568,631425288912419899384035377314),(1569,2535603292888877994092713793224736),(1570,114852565098911132782436397),(1571,136905372770529),(1573,123709756727446),(1574,1080989263283986504),(1576,125356539945014),(1579,968374537145360519),(1582,881448370989392170525762625604),(1583,9187564039927511089359),(1589,1144039658134380649),(1592,1153061706769506511),(1593,1720444882952634419),(1595,2576145825245948775514051426123793),(1598,1878069767848763421),(1599,6247435289318091103689826774720532),(1602,7674552683927042113669),(1603,314473645684265486637397876774),(1604,716156463458951304),(1606,93696104744499372399837215),(1607,17046683745),(1609,14020088513050473570349),(1610,314473646274736963223181254703),(1611,67101286662874168734933134),(1612,96718234826099057001496593),(1615,1026907584580100126),(1616,314470926191642825358326612016),(1618,15034138720),(1620,2150128559605231334346751075393563),(1622,3137895),(1623,1121530463808979169),(1625,1144019871287582878),(1626,968374535937269895),(1630,13171538285660035973180),(1632,77077913376038260135559344),(1634,1013428127752511641),(1636,118210789040275),(1637,9150553435095270719608),(1639,1013410532143865992),(1641,9445881521098324426911),(1642,109413689344135),(1645,626471413061253001856599474333),(1646,314470321470415540720478142508),(1647,125352446664809),(1649,69521019978091384634785926),(1651,999917328870596761),(1653,1026920778719633462),(1655,77078245444448234050519202),(1657,37783433323419794349195284),(1659,9445746393866908729503),(1660,1135033558257049705),(1661,9445818456958974943392),(1663,9445746396066401747101),(1666,1035927977974374454),(1667,16712106089),(1668,2535603290470878943056945564057636),(1670,1148550411634614491),(1671,16712007909),(1676,16644243576),(1677,314474553079768622890031177759),(1679,139650191532151),(1681,72846562295392469364818062),(1683,9445872513900143747260),(1684,1315079681447600149),(1686,1035913684323213340),(1689,131956697145449),(1692,1135039055815188585),(1694,1080950780108546078),(1695,1148541614467629206),(1696,9408852905718818726041),(1697,9371810785588952809630),(1699,1135012671898640540),(1704,933445177628180476522553319469),(1706,108203214782563847118823462),(1708,1148541614467727510),(1710,77078356066364783788081314),(1713,130870389230212331186946065),(1718,21103948896836493291803338118088876061),(1719,314471832996512338944708681748),(1720,72846082459336082153635976),(1723,6494006103054195196039),(1725,72846082648514208632062006),(1729,14020097521898996146268),(1731,9408924972108949561510),(1732,6051198665896525602885),(1734,15033376864),(1735,2535581005434108737882547498123296),(1737,9297978754048064987190),(1738,9298194926832661831741),(1739,702630266178904125),(1740,1134992872836702269),(1741,138553766912117),(1744,1013428125672136857),(1745,8265109703064537825376),(1749,9445818456959444811983),(1751,819741998432395327),(1752,1135032458745421929),(1754,62870636594532526574338181),(1756,13503521126143398363185),(1758,9408924972110828724393),(1761,6493974569610130817105),(1765,21103847425351937794003856275733217300),(1768,138003139313814),(1773,1144046255204147305),(1776,1148541614467727495),(1777,1013394038731186312),(1778,1148557009912447198),(1779,6383334645262242160775),(1781,115457101755155197461012511),(1784,14020097521898996146236),(1786,14020088509750529458235),(1787,15436030054),(1788,139103657795686),(1789,8302025743298712567953),(1790,1148557009375445182),(1792,14020088509750529499195),(1798,13577312602188096593959),(1799,38385793119740276307787798),(1801,118207567093831),(1803,9445746381771072995481),(1806,1148557009375469775),(1810,8264848494286016135264),(1811,9150553435095270621214),(1814,1153045214564819104),(1815,16980582593),(1818,7261652348470038079608838326902822),(1819,2576175539735826751410799204818976),(1821,14362542166),(1822,314474553374930038865783070751),(1823,14020088505352482988085),(1828,1040455223410417811),(1829,96716463925153882997776413),(1830,1080995317645164735),(1832,8523395679379461947524),(1836,107599010100150317097787465),(1838,93695551342177711003418671),(1842,7674638256168252850309),(1845,14020088513050138124341),(1846,131407076188294),(1847,131407277514886),(1850,2576175539736601708340871393149008),(1851,16980582625),(1853,140204444647649),(1858,16980582641),(1860,9445872513900143747292),(1867,9445872506202152755387),(1870,968382783818088601),(1872,1035946125889290374),(1873,140204444623080),(1875,968374535937269908),(1876,17181909221),(1878,111225344855152483302383633),(1879,14905446628856040955950),(1880,14093884491596093440062),(1881,115457101755155197662339103),(1885,87971199090823),(1890,824256600089026713),(1891,824246703410585736),(1892,52896666541324006669254792),(1894,8486358058452854882472),(1906,107598678099293235598630948),(1907,284377893859581741964303672503540174671538277199265798),(1908,8265145769249180598430),(1912,968374535467376775),(1914,96718751334932021088870425),(1916,136905372737705),(1918,9445881521099398504670),(1921,114852638899398225093468189),(1927,1753209),(1928,118211594543254),(1933,6235715653377287422097),(1935,87971199107093),(1937,14093884498192558989367),(1941,72846082459332233862955144),(1944,38388006967746293205024816),(1945,11437553318590417379350),(1946,16913186940),(1947,122060220809351),(1948,13171538280711226884156),(1949,999917328669073543),(1951,9335137996365948010660),(1953,2353039321721917269672125079879748),(1955,140754200436965),(1956,77380661420845722727334094),(1957,93091900089111838659616788),(1959,138003609215111),(1962,16643981409),(1965,9445881507354093740240),(1968,1013428127551135879),(1971,9408852908469007302810),(1973,126459139006569),(1976,96717644530288698296041501),(1977,111225344864159680946511889),(1978,8486502191235264528518),(1981,17114833145),(1982,100616455241875),(1987,1013398437112578076),(1989,711647912471830561),(1990,16107044961),(1992,131956831363177),(1993,860288145685758111),(1996,4503234731599910820776388678795406),(1997,115460348697398782632910958),(1998,999917328065290393),(1999,126035128795205474451865645),(2003,1076464776828543126),(2004,96718751334932021088878623),(2009,1013398437112283152),(2010,9003056068993060470933),(2012,869299743725289634),(2013,2535563670948496279326200072478766),(2014,968374537145335961),(2017,87971199082632),(2020,8264965591174996852832),(2022,115457101795695841719599151),(2023,96720596288596104649867319),(2024,1157557610485874752),(2028,428365641083155444199657586746),(2030,1013410532143866004),(2031,9150409306713055330424),(2033,5172482445580949881309593787973768),(2038,9335137992517052792977),(2039,77380144848943670346776751),(2041,5152281742740121750094793346826382),(2042,2535581005434108737882547497992209),(2043,16643981399),(2044,2031703),(2045,136905372795105),(2050,7748791630851748451635522859499567),(2051,3023169),(2052,108203030288100962167349295),(2055,136349643374679),(2056,124825944802264998271033414),(2057,1080963974248079414),(2058,9187577558966287073376),(2059,7708078258235267946310986071711794),(2061,4828269243116819972885765104556769432370823174),(2064,7342628397935618048132),(2065,1035927981732978822),(2067,37782916652441848634556445),(2068,309517049787010571166598676524),(2070,96718234970215894479208465),(2076,9335169517714511872120),(2077,9150666049822886010953),(2079,111527760786504077349265446),(2083,707149264069992584),(2084,8264843959344669401113),(2085,11363487114170879877149),(2086,9445746396612265189471),(2087,6752292051881731285145),(2088,8194885795656482901275589967519776),(2091,8855121760255218360344),(2092,1835095),(2094,93998336375069806460190758),(2095,702645111263600673),(2099,12282257558),(2105,11437661439067005837365),(2106,8560329705973995921606),(2108,1157564208629399648),(2113,75566055071188231870718099),(2115,62870046294216368882516103),(2116,594279229125681128751108456592),(2118,9445872508951536099516),(2122,9003056068993060839629),(2123,1026926276277772352),(2125,1080949680596918300),(2126,1035933475532513344),(2127,1144040757646008425),(2128,8302034753246813429905),(2131,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fe4b480f7133d 0x3dc10187eb0721 0xb441408f2a81ef 0x1a446a88f308ee) (w 0x1a407080f680d3 0x21dc1968105017e 0xb9c03f8b9b01da 0x20040f783f103da)) (q (w 0xe42034c05f0ee2 0x3f8c089832b03b6 0x19c59e81350fd6 0x68417380e10406) (w 0x23ec0d4899e80ff 0x41406c8138817f 0x20040d0807f017e 0x69448e407f8ee2))) (q (q (w 0x7b4034807f035e 0xb402f880107e2 0x1a62ae8a8880bf 0x1474496899711c9) (w 0x43c089845b00d2 0xf94352407f820a 0x17c0d681a712d2 0x82406d899e817f)) (q (w 0xcc443b8a7b0446 0xb43528b5d20ce 0x17c0d382e7017e 0x280c0ed877a817f) (w 0x25fc4d28fc907ca 0x334c38087a483df 0x235450d87c703fa 0x2b64196877b043a)))) (q (q (q (w 0xb41f282e703b6 0x2fc0f7811b022a 0x17c0da81a7035a 0x7be02f81a70882) (w 0x25a408f851f12f9 0x69c0d680bf03de 0xf94264405f80be 0x2cfa0f7c05f017f)) (q (w 0x1c0c0f89021124a 0xb9c6de8d870c7e 0x18542e741f1844a 0xd1c11687ad0f52) (w 0x2cec0fe90211122 0x29ec5cd87b101c6 0x194c44781f10016 0x16c0d082e7005a))) (q (q (w 0xc320f8c05f017a 0x223c3d88bcb0056 0x2dc20880bd05ce 0x17c0d081f1002a) (w 0x6b40d28940802b 0x2dc5aa893e816f 0x6840d4807e816f 0x1fe0f78015016e)) (q (w 0x267c0d789971239 0x1fc05b81a114fa 0x5405b8821020a 0x17c3cc82e70632) (w 0x69c4ab401583de 0x47c03fcc05134a 0x2fc03f41ef8226 0x57205fc05f002a))))) (q (q (q (q (w 0x3ba40b887e907ba 0x45c47885750056 0x223c20887b115ca 0x2c082896b01be) (w 0xfc417380bf1002 0x17c05e805b0342 0x6205ec01503de 0x25a205fc8f30362)) (q (w 0x25fa08bc1b10356 0x200408b895f034a 0x543cc8319024e 0x41244ab415d817a) (w 0x2f40ae81efa0be 0x5602f8539002a 0x36400c81a5133d 0x14744d1405f81c2))) (q (q (w 0x6bc031891c817b 0x246a0aec969133e 0x6940d4801900c6 0x3aec09f810502ba) (w 0xcc200cc1a10272 0x6402f80e50f12 0x24e200cc1a105ce 0xcc202fc92d0a3a)) (q (w 0x42c072c2e70092 0x57600c8ccf0032 0x1b0c341851d13c5 0x235423b808708fa) (w 0xc6407080d908e2 0xb2043c12703da 0x21c7ee41f19e36 0x661f8801902ba)))) (q (q (q (w 0x21e00c80df1fb9 0x68400c80df0271 0x26c40d4806882bb 0x21f446a40698342) (w 0x7f617387310d86 0x2f2101c51d0f05 0x80c031805f0352 0x43c08281fd00d2)) (q (w 0x21c0d0815d0226 0x68400c80df027e 0x23cc0d5899e8033 0x1a67c58c0880bf) (w 0x6940d580f71405 0x17c03480e10226 0x64085810f020a 0x6c40ff899480bf))) (q (q (w 0x414034805f134a 0x17e00c810b021e 0x429c49781af12fd 0x18c012887b15ca) (w 0x7b40d080e1026a 0x17c00c83f1024e 0x39422388f2810f 0x2f606f8135101e)) (q (w 0x24ba072c7311399 0x2f44bf81af03e2 0xfc40d0805f010e 0x315c01640f78032) (w 0x2fe02e80be82bb 0x6bc49780f701b2 0x6844d280bd12fe 0x21c02f801907e2)))))) (q (q (q (q (q (w 0x45c05f90a6817b 0x21c00c80df01b2 0x21e02f80bd1652 0x25fc06f85b70269) (w 0x5e40d281ab00d2 0x68400c805f010e 0x57202fc6810033 0x379c016408785ce)) (q (w 0x62c0b840bd9f26 0x421a05fc07706be 0x76c01640f78092 0x24640da892e822f) (w 0x6cc0db895682bb 0x1e9c1b08d7682e3 0x36c3d8807b11e6 0x21ec7c983db01c6))) (q (q (w 0x2b0c35280e50662 0x1e9a0c5c2e713aa 0x1ec6f38d7704f2 0x38c4f087b10a4a) (w 0x394198887b1f26 0x6d40f689630d4a 0x6841f882e70316 0x1fc02f815f002a)) (q (w 0x1ee00c817102ba 0x1ec40128ec90659 0xc4418980771f26 0x23ac398802590a6) (w 0xb9c0f6896313c2 0x38c012418b82be 0x27545618fc90e62 0x46c08a818b036a)))) (q (q (q (w 0x1fc0b8815d00f6 0x640d083f105ce 0x18540b9402580be 0x399416084d909ba) (w 0x1ee04980e300ee 0xa5c03d806d11a9 0x24c08a811b043a 0x1b617383e1065a)) (q (w 0x3b3203dc0e3017d 0x29dc38a84130eea 0x11dc217805b0e62 0x11f446a842d08e2) (w 0xb9c3d8807b1fbe 0x2c08a811b023e 0x69c4c9406d80da 0x147c4d1407b928a))) (q (q (w 0x26c40d3896280ff 0x267c090807e8127 0x69c39887451602 0x54012806d0126) (w 0x1fe00c805f0342 0x26bc13385d7134d 0x16c4d4873114ee 0xeb414f8299005a)) (q (w 0x48c08b8015136a 0x1fc1b287b10742 0x1b4049807b034e 0x17c0d08015004a) (w 0x206c4ac407b8032 0x256c2c5844f17ba 0x278459f407f80b6 0x1fc4aa81210376))))) (q (q (q (q (w 0xb40668a7712c2 0x1cc403d894112ce 0x540d0806d0126 0x9402f815f0032) (w 0x23ac59f802c80db 0x250408d811513c2 0x258c48c87310352 0x1b402f815f0032)) (q (w 0x24b428d892a80f7 0x1ec0d981dd023e 0x88c016406d80da 0x38c06d88fb00f7) (w 0x6cc49c80e50662 0x1b402f801505ce 0xcc403d89e080ff 0x1fc049c96301ca))) (q (q (w 0x57c00c801505ce 0x24a03fc06d00be 0x57c00c801505ce 0x2352049c06d00be) (w 0x2fe06d80e300f6 0x8bc107802b01ed 0x13843ec8a771e8e 0x21ec3d887a7017e)) (q (w 0x1cc407290670662 0x6841f882e700b6 0x1fc0368025002a 0x8245148a88804b) (w 0x27ac1f08f930f62 0x2f4352402b8d4a 0x944d889eb0056 0x1b403f8093034e)))) (q (q (q (w 0x6b44b1402580be 0x1ec198402b9316 0x9405b811b05ce 0x16943d2406d8032) (w 0x2582049c86d00ff 0x84c49089591182 0x48c671881b1df2 0x47c73b8b651396)) (q (w 0x256c1f881ed0e62 0x29dc82b40bd80b6 0x21ec11780cd0432 0x257439882e70662) (w 0x33205fc05b12b6 0x66a072c9550a36 0x6340c880790046 0x351c7c98a210326))) (q (q (w 0x164c0728639042a 0x255405f811511d6 0x24fc0d78919017a 0xfc417381ed12ce) (w 0x7bc05b80150342 0xac398805b00da 0x2f600c802500be 0xb9c198887b045d)) (q (w 0x202440d8980817f 0x33453b844f1312 0x25f43f98123005a 0x33602d89830e62) (w 0x3144c088c11311 0x48c40d8ef90426 0x39dc4e580bf184a 0x263c4c180cd023e))))))) (q (q (q (q (q (q (w 0x1cc405e81ad12da 0x1b402f802b00b6 0x5401280b703de 0x1f4c05140158032) (w 0x963b48b688033 0x3d6a015c4730535 0x91c016405f8f8e 0x28e324802c80db)) (q (w 0x126a05bc52b17ed 0x16a479d40bd8f86 0x31632d82f4817f 0x29aa066c73d1119) (w 0x1c9412f40e58396 0x4562b786b081ef 0x2d4a08bc3372095 0x1cd431a406380c6))) (q (q (w 0x57639185448237 0xb920b8c05b1e91 0xcec6a841738e66 0x63639088468317) (w 0x27a0c8c72b1681 0xd143c3409f8016 0x47639e811c8327 0xb220cdc0091269)) (q (w 0x1a6464a4007800e 0x4be3a1812e835b 0x19d20d9c657180d 0x1ce415e41b58caa) (w 0x77619f83d083b7 0xaaa0f6c73905e1 0xcdc24641ef8e72 0x7f6317842a83e3)))) (q (q (q (w 0x157a0ffc7290995 0x694098420381aa 0x83e19b83868263 0x18da10ac1a90435) (w 0xdd432c421995da 0x88e19b83fc8437 0xe12112c3370811 0x1b94127422d8f16)) (q (w 0x8f639c86d6845f 0x9b2123c6210869 0x33c44442498702 0x93e390866a849b) (w 0xb9c18c8bd914dd 0x98e161802c84bf 0xb2136c2c50059 0xb340164279858e))) (q (q (w 0xa5e167802c851b 0xb214cc63b0059 0xaec016429b85a2 0xaae15c802c853f) (w 0xb2033c0670059 0x8ec016406580ca 0x87610e802c8477 0xb210fc21f0059)) (q (w 0x8fc0164207840e 0x8d611a802c847f 0xb2122c2450059 0x1cfc36a402d8496) (w 0x15e32a80568497 0xae639b82050be9 0xeaa099c1330c89 0x142c15c42bb86a6))))) (q (q (q (q (w 0x145c5d188f28573 0xaf646a83ed1512 0x1072160c0a30eb5 0x7446b842c3852e) (w 0xaf2162c0770536 0xaf2163c0671456 0xa452d42c980f6 0x992166c05b12b6)) (q (w 0x1112167c279053e 0x41c03b80630056 0xae0e584a70d4e 0x3fc417800103f5) (w 0xd9c1b887f90ffe 0x85c18183051d5e 0x1d1c18e81bd063e 0x216c43282dd066e))) (q (q (w 0x131c2c140018e56 0x3fe1ba8f4a80c7 0x105411d8f7d0579 0x10dc203423b80ce) (w 0x165c15b42d18aca 0xedc3a1831e856f 0xbc603d832c85cb 0x11605680450151)) (q (w 0x2a655a81ef156d 0xaf217ac067027d 0xc167e1813d021e 0xc14188c4150579) (w 0xc0c00e81fa860b 0x20341b782df01ee 0x35c15e401d9062 0x3a9c46f8cb501ef)))) (q (q (q (w 0x2c3413a8ea0863b 0x145213ac1130666 0x3ac2bc86f31432 0xf14066823d0f3a) (w 0x2cbc5dd88f710ca 0x1ce438f874f11da 0x484199423d8d1a 0x14b44bd434780f6)) (q (w 0xd7e1b885b886b7 0x3da1b0c5b70279 0x44c09e81391de2 0xd8e83a85cc81ef) (w 0x43e08781050579 0x28b21c2c5491f79 0xc3455c816b1b12 0x19c30e8609027e))) (q (q (w 0x1a456281030e22 0x37943a383b5125e 0x368c51e8e25190a 0x12bc25d84b901d6) (w 0x2c5c7888ce71e6e 0x295c02d8abb0b4e 0x1a659689a50052 0xd455c84311459)) (q (w 0x24bc388861d0c12 0x4fc0d081cb0206 0x2040338747076a 0x4446d18a3d0b5e) (w 0x2aec4ea80eb0226 0xd60148a5700b6 0x1d5a040c3b50c21 0x3ef41a387070f56)))))) (q (q (q (q (q (w 0x1c941ba8081147a 0x4f406380df0342 0x118416b84150276 0x2b1401a85110a26) (w 0x26940148a571ef6 0x2a540348827165a 0xb0201ac05b0d7a 0x5ae56080698f82)) (q (w 0x13f407f4035806a 0x151c45f885b044e 0x16dc3f68a3c8583 0x24bc0e582ff0582) (w 0x1d5c3dc8ac5145a 0x2ae421b84531582 0xa452b805b1576 0x2b0c01a8705152a))) (q (q (w 0x363456184cf1b1a 0xb062978a94806b 0xd665280350455 0x34c2b2871f0d99) (w 0x32a40b142ff86e6 0x18140b54387834a 0x2aec55c8ac5152a 0x25fc02d84cf1ef6)) (q (w 0x181a0b5c607006a 0x3ce42a343898c1a 0x2ae456284370aca 0x16c2678f7b1576) (w 0x2b0454a852d1586 0xd44bf816b0712 0x2b147bd860682d7 0xd44bf816b06f6)))) (q (q (q (w 0x5ae0148606806b 0xd6115803514ae 0x2324461886502a1 0xdbc193844b0c86) (w 0x2cc18a82030af2 0xce416e83d9035a 0x1d7c39580cf0e7e 0x2ce31085d90cce)) (q (w 0x2eec59781c711c5 0x5ac4ab41518e7e 0x38d20b5ca570582 0x1d547cd85790426) (w 0x71e3468bbb165e 0x14540cec2590339 0xb417682ce8407 0xdcc53942c19f7a))) (q (q (w 0xbb638f81a1159a 0x2cbc7588e130cd1 0xce63128a94862b 0x3634561805b1576) (w 0xe246878ab88713 0xe266c68ac30c3e 0x2ae21c8c0e11105 0x18243ac439d899e)) (q (w 0x2b1c3468ba11572 0x2eec02d8abb006a 0x1bdc07582e4879f 0x28f41db86cb062a) (w 0x355422582131d3a 0x2a9c2678ab9168a 0x2c645dd8b2f079e 0x2b1c346873f02d6))))) (q (q (q (q (w 0xf4602d8abb006a 0xab412181f31861 0x355423382130d8e 0x2b1c346873f168a) (w 0x133c55c85d9006a 0x3634561805b1576 0x163411b858e87a7 0x1d940e08e5d134a)) (q (w 0x1b2c3d0813d0dee 0x29c41db812f01d6 0x244c16a88c910ca 0x2aec39f868d118e) (w 0x2b1c6c68ac300b6 0x382097c16b006a 0x25fc15e83bd1c96 0x7040e5807b134a))) (q (q (w 0x44c09d813d1f36 0x231c489812f147a 0x133c0e18ab907a6 0x3dcc49788b510de) (w 0x2b1439683d111ae 0x2aec01a8ac70d1a 0x5ac6c68ac300b6 0x2a5456282cb0712)) (q (w 0x2b0c5628e851582 0x119c7a1412f9b1a 0x1c84404866708ca 0x182454a8ab90bb2) (w 0x1ad434687e50eb6 0x2b1c3bb805b1576 0xf460b583f1006a 0x1d6451e870513e5)))) (q (q (q (w 0x113c55387110876 0x5ac01a8ac70896 0x21721eac05b1576 0x28f44d287590e0e) (w 0x2d9c36583ad077a 0xf545a288c71226 0x5ac02d8abb0e7e 0xf5601a8ac70ebe)) (q (w 0x10ec1ebc4b705ad 0xf6602d8ce71f7a 0xb4109905d1841 0xf6451e857f055a) (w 0x1c1c3989059154e 0x1cfc0b58a710e0a 0xd4563805b1576 0x4bc1e88ac10146))) (q (q (w 0xf6e6c68ac30712 0x2b041eec0a30eb1 0x3634561838907a2 0x15e464343e1825e) (w 0x2a9c1ec8327147a 0xf6c225844f0bfe 0xf8438287070e62 0x16c55d85d907aa)) (q (w 0xd4563875f02d6 0x4bc1e88ac10146 0xe746c68ac30712 0x4be54a8d8d1586) (w 0xb3c37f82bf0c89 0x17a215fc34b05be 0x22dc43382f70672 0xafc66e879d121e)))))))) (q (q (q (q (q (q (q (w 0x13f427d84f302ba 0x199c0c68ac10146 0x1cfc4ea8a710bb2 0x3634561805b1576) (w 0x123c3928375025e 0x2b1c3af816b1cd6 0x19cc2f5418d806a 0xafc4718cdd05ee)) (q (w 0x158c27e84fb09e6 0x22e45b3879f0a7a 0x63447e8903165e 0x176439f89d514e2) (w 0x2b0405187250ebe 0x2b1c2678ab904ce 0xdd402d8abb006a 0x3634561816b025e))) (q (q (w 0x413c6798fd8831b 0x269416f82f91d8a 0x139c2c5858711c6 0x1e7c2bc8ce7154e) (w 0x27545388b2f16ce 0x1c943af85d90e7e 0x28c3ac87070e0a 0x133c55c82671582)) (q (w 0x16c55d8035158e 0x5ac19b8a3d06ea 0x23f40c68c2e857f 0x2b0c01a8ac7057e) (w 0x5ac1ba812f1b1a 0x1c1c1ee418d8e4a 0x2694409885d1582 0x6341d683bd07ee)))) (q (q (q (w 0x2aec01a8ac706ea 0x28f42678ab900b6 0x2b0c097816b066e 0x40fc5ab418d9b1a) (w 0x704199892f0426 0xef44d2810b1d8e 0x133c55c873f075a 0x3a14560868d0c3e)) (q (w 0x16c55d8035158e 0x2b143968759152a 0x5ac19b8a3d031a 0xafe6c68ac3025e) (w 0x24bc64c900716ad 0x2ae476381c10342 0x3a14560868d099e 0x16c55d8035158e))) (q (q (w 0x28f40c68ac5152a 0x2b0c097816b066e 0x2a9a17bc2bf1b1a 0xf3c22582131d3a) (w 0xd456386690a02 0x2a5430f805b1576 0x32b47cd42f98eb2 0x1a3430f811307a6)) (q (w 0x16c55d8035158e 0x235c45a8759152a 0x3a1456082bf05f2 0x28f40c68ac50e5a) (w 0x2b0c097816b066e 0x113c1d743279b1a 0xabc11b84388673 0x100c16a858d0b12))))) (q (q (q (q (w 0x84c0d0891313ca 0xf4c193813d118e 0x269419c8aa70226 0x1cfc55e8a7105ee) (w 0x187c2678ab90bb2 0x2aec01a8ac70d1a 0x21bc3ac8a9500b6 0xafc17c88d7116a)) (q (w 0x2b143968e851582 0x5ac19b8a3d031a 0xbde6c68ac3025e 0xfec2f484690d8d) (w 0x22d446b82f705f6 0x1a3454a82bf05f2 0x3a143ac8ac10c3e 0x6343948ac50e5a))) (q (q (w 0xcdc51e84cf1572 0x2aec0b58035158e 0x4bc6c68ac300b6 0x44c19c8aa6825f) (w 0x2b1c762887b134a 0x16c55d816b006a 0x44c4e5418d85ce 0x21b43d382cb046a)) (q (w 0x1c4448f87e5031a 0x5ac1f8803513aa 0x30ec3d0418d8d6a 0x231c0f98913061e) (w 0xc5445a83d31862 0x1764314868d0e62 0x2b1c1db805b1576 0x4bc0c68a3d006a)))) (q (q (q (w 0x368c6c68ac302d6 0x1744d28339154e 0x1cc40c78083057a 0x1a347b9892f025e) (w 0x18a40b58035158e 0x3634561805b1576 0x8d63478d5480bb 0xc4c12182db0426)) (q (w 0x3ac6d180e10c3a 0xaf410f8242857f 0xafc09d80e10616 0x1cc402d8abb0386) (w 0x21b415582cb1586 0x27547b9892f00ba 0x2b1c1db868d0e7e 0x28f41e88ac5006a))) (q (q (w 0x18a40b5812f031a 0x3634561805b1576 0x1d9411b8ad280bb 0xb5423284670dca) (w 0x19a4804844d0d96 0x17446b8bbb165e 0x17640c68a3d076e 0x5ac097873f14e2)) (q (w 0x18a401a8ac70d1a 0x3634561805b1576 0x2a546c68ac3073a 0x2b0c051871080bb) (w 0x174560812f1b1a 0x84c0f9806c80bb 0x4be14d84de80db 0xb1a02ec05d0455)))))) (q (q (q (q (q (w 0x1054115418d8a92 0x19c15e429b80ba 0x14b456181c3057f 0x8ac14d805d152a) (w 0x3892115cca500bb 0xa6e09c813d082a 0xb2e322902300c1 0xccc19884270059)) (q (w 0x1e03c800685ef 0x19c11f834f0579 0x5f45394079882a 0x152414c8bc6847f) (w 0xaf45cd88ca85f3 0x18217dc61d0b4a 0x1a645b342f785ee 0x7d42f343278776))) (q (q (w 0x32f40fac7250ce6 0xce6392837f0ce6 0x1e3443684930cc5 0x1cd43b4867f004a) (w 0xd2e44385dc804b 0x12413285a50c89 0xf5c41b4049843e 0x19c16382bd1992)) (q (w 0x88435042c7882a 0xd4c24343898bda 0xaf21cec3e90db6 0x5e0068013002e) (w 0xca1d7c56d0ad2 0xb3c2f78f3f03c6 0x2dec74483590e12 0x142c39986790016)))) (q (q (q (w 0xd662cb8daa8067 0x2621e7c82b0335 0x116400883950542 0x165c22b8d2303d2) (w 0x29fc24a8e968133 0x339c1ab85cb001a 0xa9400f809f198a 0x1aa41d78a810e0a)) (q (w 0x3cfa006c5990016 0x142c102822d211a 0x135c242422d8016 0x142c10285f28543) (w 0x16646f08f74872b 0x330461f8c4087a3 0x1c10c43d38d3a 0x264404f857309c6))) (q (q (w 0x2c3b382550452 0x76420e40078b32 0x1d9c35e80168433 0x12412242298452) (w 0x2f4426b80168093 0x34342f682970dc2 0xe040c842558d3a 0x33fc1c5801687ab)) (q (w 0xafa1c5c1d919f6 0x14a401a43d7882a 0x8ee11d813c806b 0x97a1edc2ef07ad) (w 0x1cd4089887b0126 0x41406c8a0a8127 0xb9c43e8304820b 0x272c07082c884bf))))) (q (q (q (q (w 0x1fa164c1051416 0x191203fc735073e 0xaf4033808304f6 0x2b9432581591202) (w 0xb2412b85a50e6e 0x44c0768689010e 0x59a076c00b1002 0x39b428741598692)) (q (w 0x1ecc3da870b1e9e 0x1c541c6834a84af 0x168c27689d714fe 0x1eec4578025002e) (w 0x1da435187350126 0xafc32240938016 0x2b9401d829f0092 0x1cdc1a7850b01be))) (q (q (w 0x85c1d9403b840a 0x9ee39d8c8d076a 0x1ab45a381c50739 0x289415288050202) (w 0x4062cc87bd0ed2 0x1684191810b0ea1 0x15c425985d08593 0x16643de8a25100a)) (q (w 0x2afc72582ec860b 0x12e41e58d5d168e 0x28941528805075a 0x16cc3a58aa30f7a) (w 0x21e428e8a930016 0x294c1a2874f11ee 0x2a6439d8f910e3a 0x10433685ac85db)))) (q (q (q (w 0x13f47008e3f1f3e 0x28e416e80ff1cba 0x24ec0e783d70fda 0xdd44bd815d0796) (w 0x2c745dd82ed18fa 0x23bc476886510b6 0xd1439d874f11ee 0x2a6c54c8a9f1526)) (q (w 0x1d2c2968a6914a6 0x1c7401a851d1f22 0x814096883c8083 0x4045a384b9097a) (w 0x3b43de8a25100a 0x4062cc86bd1252 0x73c4f482bf027d 0x2442b942ed81be))) (q (q (w 0x11602280ab00fa 0x11426e84d90ae5 0x237c22c8898808b 0x26840e2810d1696) (w 0x3b44bd8a3913a6 0x1d2c49d86bd05da 0x16645298f910016 0x10438e86811526)) (q (w 0x24629680350a3a 0x24ec08082ed1b2d 0x244340859914a6 0x1474020852d1526) (w 0x2d1a020c0350e96 0x1ef451282a50cc2 0x2ae0e282c88123 0xf22076c641002d))))))) (q (q (q (q (q (q (w 0x16642968aa31c3a 0x40678780350082 0xa840e78e2d002d 0xb262cc87c70d7a) (w 0xa843898cd508c1 0x30f2191cce71f3a 0x25ec58883ad035e 0x300c16482571256)) (q (w 0x1f1c16e853112a6 0xd2e2cc83450e3a 0xd2c51c83230d01 0x1043e385990a5a) (w 0x4041ba8777006a 0x24c49441019e1e 0x24e08080410d02 0xcfc539852d1b31))) (q (q (w 0xae47b583990e7a 0x38b402f81a1092e 0xf4400b870f09b6 0xc8c12b82a1075a) (w 0x1043e386bd0592 0xd42cc81010e3a 0x3c3c34080930eee 0x24e1d78a808083)) (q (w 0x1a02020c0410f5d 0x10602080350452 0x3c3a080c1cd100d 0xacc26940418082) (w 0xc8e10982428573 0x35021a5c43d18b9 0xe7e0058599079e 0x19121d9c1cf10a9)))) (q (q (q (w 0x180c12143cf853e 0x154165432b8656 0x168c00b405580c2 0x106c0f5841887bb) (w 0x117415441eb83a6 0xa0614086170c32 0x1524089818d05ed 0xaa614c85db1462)) (q (w 0x55c38283df0be9 0x1ef400641579ab2 0x1dc15680a4801b 0x6a4437892b04a2) (w 0x40c1ad8b190342 0x36bc1408289019a 0x55c075810d1342 0x176c14c820704fa))) (q (q (w 0x24ec1eb83450082 0xdd451c82dd0e7a 0x1d3c21188ee82af 0xdd40ab8d33152e) (w 0x2a7c51c8aa30e7a 0xf2c296809f001a 0x166438e80410e96 0x3c3c3d78035068a)) (q (w 0xa060898be282af 0x1042a485990d02 0x55e787803502ae 0x9f4144c4db002d) (w 0x166477e870907a6 0xf4e7878d0d0f8e 0x55c2f680350016 0x22400b41578082))))) (q (q (q (q (w 0x22634e87c90ede 0x1e3e58255000d 0x55c01a8f0f0d02 0xb9c1c241578082) (w 0x1264343830c84ab 0x1cdc2f885f51f6a 0xe162ed8299040a 0x1eec012876f002d)) (q (w 0xba418943df8d46 0x1cdc1c48fb504ca 0x2c2ed80c1040a 0xba418740c18bda) (w 0x17b45e88088861f 0x22614b87c90d3a 0xf862cc87bd0125 0x1ef439a859d0125))) (q (q (w 0xd43df80938b32 0xfb6005804102ae 0xbb62cc893b05d9 0xf2c296839f1471) (w 0xff601a81570e96 0x2682204c3850081 0xd6c19f8daf0086 0x14b41768a531322)) (q (w 0x1cf42048d330796 0x24c1f683fd0632 0x55c020800b0e96 0xf4a049cf0f006a) (w 0x10400580930bda 0x243404035806a 0xa0201ac157006a 0xab46e140418b32)))) (q (q (q (w 0x27a049c6c10d7e 0x3e9c6774157936e 0xca2176c25307c6 0xccc19787b700de) (w 0x2892037c70d05da 0x152a176c7bd168e 0x3ed2175c2e905d6 0x12f41f043299122)) (q (w 0x44c35243d3900a 0x1a8c01283dc87c3 0x3b21eec7bb1bfa 0x16643e38e1d010a) (w 0x1bc43759016810b 0x2e5c58e8bb10e9e 0xdd41ff887110e6 0x244ac40ed8e3a))) (q (q (w 0xff61b78df487db 0x2ff21f6c3ed14b1 0xcec519440986ea 0x14c2304411868a) (w 0x1bc197405384b2 0x9b4052406f8016 0x104e005856a814b 0xf5a20cc50b0cf5)) (q (w 0x17b42a482c11456 0x84628582108583 0x196c32b86cb01f9 0x6640a683d6883b) (w 0x108e08f89408333 0x29344b382a918d5 0x26a2213c035213e 0x18ac4cc8c9f0552)))))) (q (q (q (q (q (w 0xaa4699442b9342 0x81c2f9442d9f22 0x10d616f86b6885f 0x3b1a211c1130845) (w 0x10ee0e181b907ae 0x111681690070571 0x149c5508f7b1549 0xbcc7068a22888f)) (q (w 0x27945ee836711ae 0xef401e81c70396 0x8ec0ff85d90b0a 0x2a5c4d0873f0d1a) (w 0x44c21d8a990eb2 0x254c02d872d099e 0x3f4223852b1542 0x2a7c29385050632))) (q (q (w 0x43409e403d8a4e 0x8ee0dc85b703ff 0x21a20ffc1b903fd 0x19dc32f85d9045e) (w 0xb9461086bf007e 0x219445b88dd055e 0x243c48889131942 0x21340f28693122e)) (q (w 0x11bc21a89c506ca 0x13cc2dd85b51ade 0x1ddc2a784fd09f6 0x1cb42ac85510e56) (w 0x1d0c1db833705ba 0x24ac11d89a083cb 0x7940db81ab12a6 0x2a842108a391536)))) (q (q (q (w 0x149c01e84470a56 0xf1a01ec527153e 0x3d520dbc41d1216 0xb0201ec03d1d0a) (w 0x1cb468341e58016 0x254a01ec03d1eaa 0x1a12117c95b0c52 0x2fb201ec03d0a4e)) (q (w 0xc7201ec03d0ab6 0x37e455d423b8226 0xb960a782888583 0x14e3bc80530a29) (w 0x172c638804d02e1 0x1363e180bd0b32 0xedc58c90730629 0x5c62478566817b))) (q (q (w 0x2a5a179c03d00b9 0x39dc179431d8a5e 0x7860f0885086cf 0xa6e0dc810d0535) (w 0x1d64382870707b1 0x2b044558a94878f 0x72c49783c70146 0x2ae402d8abb0476)) (q (w 0x14fc16c43c7899e 0xb4322821303e6 0x2a540e1862507ae 0x2aec2678ab90bb2) (w 0x1d6438282dd00b6 0x3a8c563857f055a 0xa6c4d28a710146 0x16c55d83c7147a))))) (q (q (q (q (w 0xa6e3698400805b 0xb6626c84dd002d 0x19bc3788b2f00ad 0xef44cc43c790de) (w 0x2fec16b4401876e 0x16c08f8be30a2a 0x784589443b8b36 0x2b8c4b08a47076e)) (q (w 0x1dca0f0c42106ea 0x141439f81e10472 0x6fc21d81790a2e 0xd0c06780ee83c3) (w 0x7844ad8adb1482 0x145c02d81bf0876 0x2e5c139824a83c3 0x10d44378871165e))) (q (q (w 0x69c1de84f11dea 0x289c4b089af0686 0x9ce1ba872b1506 0x99c40983f90071) (w 0xd0c228899d134e 0x99a1fcc3750e56 0xfe44a08959077a 0x9cc11c80fd099e)) (q (w 0x199c1e3427386ea 0x13c477a8149086a 0xd0c06781a7077a 0x29e44ad8adb1352) (w 0x14143af81e104e6 0x145c1ba872b00b6 0x24f40a788e6819f 0x2c4c5cb88711392)))) (q (q (q (w 0x10ec2e68343149a 0x166c0df8af712ce 0x52628b8375110a 0x2b52026c05b0099) (w 0x69c2678ae10072 0x259c4da8aef0686 0x5240268af7151e 0x1cac02d8517019e)) (q (w 0x44406e82bc8073 0x70c1eb813d027e 0x158c1798039039e 0x153c1b384430aa6) (w 0x317c1724039807a 0x1f0c2cc804d0b96 0x17473b8442809b 0x133c1238980819f))) (q (q (w 0x9cc11c8973023e 0x260c4c785171312 0x13406785650ac6 0xf42a7850500ba) (w 0x1fba067c03900b6 0x99c142844d077a 0x1cfc14e85d90482 0x26144c789891302)) (q (w 0x15942a985631306 0x133c73b844312f2 0xf3402e804d0a2e 0x16c01c80cf024e) (w 0xe601e854f0a0a 0x1dc15e405d8796 0x1160e88b15008a 0x2d2a067cb2f16cd))))))))) (q (q (q (q (q (q (q (q (w 0x2c0e7801117f6 0x173c26d82b68293 0x4ba0e8c7d30956 0x3c7c6e5412f8b6e) (w 0xcdc07b8a4883c3 0x4bc49c81a903c2 0x2bec5c783bd0d4e 0x73c2bc8599056e)) (q (w 0x3ca0f0c3751362 0x310c14d803f0b1a 0x1d0c2378bdf03e2 0x339c52482dd066e) (w 0x1d7c1de84ed0352 0x138457d89e31272 0x17343e384d709b6 0x2be41ba81e10b9e))) (q (q (w 0x73c543872b03a2 0x2b0c02e81491362 0xfe01c854f007a 0x2e3c35381cf06c1) (w 0x2b0c2a78149056e 0x3ce01c805d007a 0x2dac3b28b090acd 0x1e8c4378693165e)) (q (w 0x3dc5248337080a 0x3cc49c81a90566 0x2bec2418b8f077a 0x2b9c2bc8599056e) (w 0x26c40e7815f150e 0xf4561805d0292 0xe401f8af30a9e 0x5a41e18b5881e7)))) (q (q (q (w 0x4e4027868d017a 0xaf456e81d50a2a 0x2924579809f0d4e 0xac2ef81fa809f) (w 0x305c42281f31066 0x217c1588b9705c6 0xe3c7998e0f0516 0x3945e680eb06ca)) (q (w 0xcdc027801b01ba 0x1fb484181411492 0x16dc550876b1786 0x2b9c6fd8b3909ba) (w 0x1cac2e684c315e6 0x173c1f887990fc2 0x5c2015c00b039e 0x37ac362853d0b1a))) (q (q (w 0x2e3c271404f8d1a 0x2fec0278add013e 0x237479980eb0a2a 0x21bc43a8b19165e) (w 0x24e40d482b3080a 0xef43f087770056 0x2a1c57383f10f32 0x2bcc0a489b102be)) (q (w 0x173426185cf007e 0x292419b854f01e6 0xf456181cf0476 0x292027c03900ba) (w 0x1dc4b283a7013a 0x14dc0aa809f179a 0x2ce42768f670d7a 0x73c1cb85cd1bf6))))) (q (q (q (q (w 0x138a03bc93b07ae 0x2b4414c85db04fa 0x1bac3a389fd15ba 0xaf40758b8f0206) (w 0x31c58e89e9026e 0xacc202808110e2 0x1c9403b89390352 0xe5c1eb8af906ea)) (q (w 0x13c1da8afb1276 0x173411d8a49066e 0x26c401f8af301e6 0x153c02e81cf0292) (w 0xf401c8ac307e2 0x13e65983a4807f 0x19041ab8359002d 0x159457c409d8fa6))) (q (q (w 0x1b7c1568222814b 0x1cac19786b31492 0x88c7de8a4881e7 0x1b8c36c82ad0c26) (w 0x21fc05a80f30bda 0x61205ac72b0cfe 0x2d4079c0eb0226 0x641de89ad009e)) (q (w 0xadc0d085c51362 0x7443e985970b36 0x1e644c583f1013a 0x3de0eb8360816b) (w 0x7cc1eb8a370485 0x31cc18383331456 0x2b745978b970a92 0x85463b886f10e2)))) (q (q (q (w 0x11bc52480f71272 0xdcc1f8872b01e6 0x6942bc8af30f32 0x5562cd89b1077a) (w 0x21bc099861f0a01 0x2b7464c802f146e 0x24e41d6813b1686 0xf5c109854911be)) (q (w 0x2f8c81080f7065e 0x292467388370e26 0x1e641b983f108de 0x4ce005851515e6) (w 0x173449c8c4b1671 0x3cc09981a1035e 0x2d406981550e56 0x17401f898b0a9e))) (q (q (w 0x29401e80391586 0x4ce01c803f1316 0x136c00b8d0d0d79 0x393202fc05f09f2) (w 0xa946ae800d0972 0x2c02f859913e2 0x1740998afb014a 0xe4561803f1316)) (q (w 0x253201cc54f007a 0xc2201eca570a56 0xf201fc73f0d1a 0x22ca01ec0391c5e) (w 0xe401e816b0a56 0x258c2958ac2807b 0x1a54600403d807a 0x1594078893e80bb)))))) (q (q (q (q (q (w 0x2c6c1318fb8814b 0x3ec4ac40f18016 0x3ee4ad896712c2 0x2a645528a9b0165) (w 0x14bc54f8a39152e 0xeb4078842101f6 0x48c05281d303d6 0x1f7471787571d52)) (q (w 0xf468c804d00b6 0x2532052c00b0a9e 0x145c01c80a50296 0x1a9a01ec03d1a32) (w 0x3d5456140a580ce 0x4e408383d68167 0xf407dc13f01e3 0x1aec35384908267))) (q (q (w 0x4cc2b2898b01ba 0x2cc00f8af903b2 0x4ce01c8a63007a 0x295a0afc7df0715) (w 0xa401c81699616 0x22d20b5c03d0266 0x28cc40b82dd02a2 0x1d7c4ba8f870476)) (q (w 0x48c39485d90aca 0x298473b8a590c42 0x49c1668517099e 0xa42a7804d14ce) (w 0xe401e813302d6 0x1d1c804857a8073 0x13620c8ad0807b 0x4ce1b7837f1089)))) (q (q (q (w 0x5461ba87251c6d 0x9920b5c1470ff9 0x2c3d841718016 0x74e0058b9a830b) (w 0x39420f0c00b10d9 0x2c66d41eb8016 0x7ce00589bc83e3 0x3e4a0fdc00b1321)) (q (w 0x2c59342158016 0x98e0058602848f 0x20aa132c00b1695 0x2c0e442738016) (w 0xee005803a8393 0xbea012c00b0049 0x2c19542858016 0xb3e00582ce85cb))) (q (q (w 0xf7a024c00b0091 0x2c1e942f38016 0x2e00583dc85f7 0x15c4183c7d30065) (w 0xcae0e388d68613 0xcdc05e886f033d 0x235c15c419f86e6 0xd0e39f868d038e)) (q (w 0xd862d583e500dd 0x26c4008810d0339 0x15e413a8a49078a 0x2cbc590847b075a) (w 0x2bec3af877d11fa 0x76401c8add0452 0x346400f8af90e4a 0x24e41468242833b))))) (q (q (q (q (w 0xbc1928a1f0426 0x237c09f80eb01a6 0x15e42c6809f00ce 0xf143a18b091f9a) (w 0x7645438ae705ba 0x209443281fb1362 0x1df447e8b2f1212 0x2bcc0038afb0ebe)) (q (w 0x2be439283810072 0x26c40358d19003e 0x2a84579819d03f6 0x298c00f8af90702) (w 0x214408b40079a32 0xbe579898b017a 0x574225843300b1 0x9241c1831b07fa))) (q (q (w 0x2444d88af90022 0x2eec438890915fe 0x45c4288b9710b6 0x346454380390e56) (w 0x2bcc55081d506e6 0x2b743a38007066e 0x2cc003802f15f6 0x2a840ea8add1316)) (q (w 0xcac363402f95e6 0x3dca02cc68d0e7e 0x207c46e8a1f0d22 0x34c64c887110ea) (w 0x26c416b83ad0942 0x2ac6a0804100de 0xe402c8afb0b32 0x2b741b98a8715ce)))) (q (q (q (w 0x1c15981af03aa 0x44c07b893909a2 0x29245798aa11a32 0xbe4c580b3005e) (w 0x4e459c8db5013d 0xab449c81550b6e 0x2d8462581a1035e 0x1cac06980f308de)) (q (w 0x16652483731a32 0x19945688299085d 0x9248138431086e 0x3404f8af90e4a) (w 0xe402c8afb0b32 0xcdc16e8aa11a32 0x90a02cc0071492 0x28dc22e813b0176))) (q (q (w 0xccc1988e9d07ae 0x3dc0208a2b00df 0x164089854903f6 0x1c1f88d19005e) (w 0x8d2003c98b0166 0xa0c15d402f8e8e 0xa5c20d82650432 0x1f7c0ec8cfb003e)) (q (w 0x2cc114800700b3 0x26c2048ca631a32 0x1ae18c825d00d6 0x1ac048808900b1) (w 0x1c68c8a630166 0x34400240599542 0x3fc002c2dd0192 0x242410b886510b6))))))) (q (q (q (q (q (q (w 0x182c6178bf3034a 0xcdc16e8373076e 0x26c2035c7250e8e 0x7a40e28939143e) (w 0x40e4250859719f6 0x1f4c0428afb016a 0x1c5438ae70072 0x22668c898b06e6)) (q (w 0x140c15684370099 0x6bc26d84e50446 0x24e42bb83d1075a 0x1af402f82a104ae) (w 0x2bec2cc87c71806 0x39740448af900d6 0x216458c88031146 0x1cac069811710a2))) (q (q (w 0x2a1c57380390a0a 0x2a84003898b024e 0x2b0c02c833705ba 0x13668c8add1eaa) (w 0x17643128bbd0b1d 0x349c3c78ad10cca 0x112c109832f009e 0x71438587050e26)) (q (w 0x33ec7888f9d0502 0x1cfc05a90390b2e 0x1c3e9808515f6 0x2b7402c83f11542) (w 0x13452480b30226 0x81c2fa404f9a32 0xaf4382870f14ea 0x165c22c8f11106e)))) (q (q (q (w 0x514125405f8226 0x2d2404d4085877a 0x2144d8859b038a 0x5940a0807100e6) (w 0x23f44128b2f02c6 0x2a1c01c8c2f1212 0x24e40d78d1906e6 0x1c64c580d30e4a)) (q (w 0x350402082a105ad 0x1c457d85990f8e 0x1c07b804f15f2 0x29240898add00b2) (w 0x10668c80b3009a 0x2be430d90390169 0x24245fc8c2f0426 0x1cac428885b1632))) (q (q (w 0x2bec16e8337022e 0x7942f684131492 0x1c68c80390082 0x2cc4c5805906e6) (w 0x10634f8098800f 0x1360d5858510c5 0x4f409c80d707ad 0x1a9c1eb8100809f)) (q (w 0x298c0e6804f020e 0x1fc202ccd19000e 0x1122038c0f901ea 0x19940f8849f0e66) (w 0x2b4049826d0556 0xadc2e18b8f00fa 0x24e42db802b0d56 0x235c2b88f730292))))) (q (q (q (q (w 0x1a3411c80bd15f2 0x73c11d8a4900b2 0x18a40038d190166 0x1f65508add15e6) (w 0x270c09b80bf0d75 0x1c0e78149021a 0x45449c40899a32 0x20422c80130352)) (q (w 0x292402c80c70d76 0x1c68c81cf0476 0x11415682508027 0x2c644f1893910de) (w 0x40c18f8b8f0352 0x4c09b80eb0d4e 0x1c9404489b1076a 0xc141eb8af906ea))) (q (q (w 0x2bec35e893b0b32 0x16419b82dd00fa 0x73c11d8a490e8e 0x2b740038d190166) (w 0x96464b83d68027 0x4342cd80110112 0x34640598007039e 0xdd44ec80fe808b)) (q (w 0x3d844e181d115f2 0x4dc06386bb0e56 0x346400381cf0072 0x2062b881d080fb) (w 0x16dc16286a700f9 0xe40a881a91272 0x16411d8a49066e 0x34640e7808115f2)))) (q (q (q (w 0xb2457d407d800e 0x1144d8808100fa 0x1c05981cf0026 0x1f457d40139a32) (w 0x1f622b89c2808b 0x20622b859706c5 0x219480d80f9063d 0xb743a18c2f1212)) (q (w 0x2261ba83b5066e 0x270c5c780772111 0x2bec2cc827d013e 0x2b442ed82990112) (w 0x29243958a870072 0xfc411d81fb1362 0x346400381cf0026 0x8409f40778166))) (q (q (w 0x13bc04f86bb164a 0x73c5dc859708b2 0x52403e80108043 0x1f600980071a32) (w 0x13a010c4790041 0x1c0598091839e 0x12a42e640939a32 0x2e3c15b89e30056)) (q (w 0x2bec01080930d4e 0x73c0098571001a 0x16403e8d19000e 0x5f479940218166) (w 0x242403b88651a36 0x86c0a88c2f0196 0xcdc3958af30072 0x73c11d8a49076a)))))) (q (q (q (q (q (w 0x1f44d880071a32 0x8457c83750166 0x201c04f402180b2 0x2bec49d859907ae) (w 0x1c0e780130042 0x112003c0b31a32 0x1f44d880130826 0x288a003c0b3000e)) (q (w 0x18bc564401385aa 0x1db44d040218c52 0x2dc73b822a8057 0x14bc4b04045800e) (w 0xa9c0c3839c80b3 0xbb4152880505f6 0x234473a40778ed2 0x199c6c1868d0e7e))) (q (q (w 0x29645338a5b00fb 0x39ec4ab40938042 0x1f426789588133 0x14bc4ad8967045e) (w 0x110c392805b0072 0x16400380b7008a 0x2ae3e18128808b 0x1c022805b0456)) (q (w 0x2dc00385c7016e 0x2f5406e8968808b 0x2ebc09f813d021a 0xcdc1db819f088a) (w 0x149c11540ad8d1a 0x31c7d9813e816b 0x1be437388150bc6 0x228446c86fb0dda)))) (q (q (q (w 0x1d7c21b81fd0cce 0xdd40108ae11592 0x2b5454282268177 0x23f408981c6817f) (w 0x8e4617873f147e 0xdd405d80bf00fa 0x8639280210126 0x54450b817d0499)) (q (w 0xedc79980ff1e46 0x24e39f82dd066e 0x31c4c4808502c5 0x4ec0d081cf135e) (w 0x291c08987ed199e 0x2cbc45c8e590126 0x219442d88251776 0xce448488fd1206))) (q (q (w 0xdd431285d90efa 0x2bdc5308acf0ebe 0x16c282802115b6 0x133c09383cd0052) (w 0x110c39281c307ae 0x2d40558e770b66 0x114003805b0072 0x2f7426381088043)) (q (w 0x161402681ab20a2 0x83c056886f042e 0x141419b83b7017a 0x72c015404d8c42) (w 0x1fb41a1892b0382 0x2a540268a390226 0x2a941dc8aa31cee 0x2a6c0e183d70a0a))))) (q (q (q (q (w 0x1884394802914a6 0x2a6454f84cf152e 0x31c823402b80b6 0x13608b80ff12f6) (w 0x18c5eb816b02c5 0x72c06389a112f6 0x1fb409d83610342 0x10f40268a390226)) (q (w 0x3b9475681f71256 0x22e446e88b103ea 0x241c54a885b104a 0xa744848903120a) (w 0x31341ba82271c7e 0x17640158f7b1546 0x294c54b87290c42 0x8454d8a99153e))) (q (q (w 0x16c01c84cf07ae 0xf3400381c30052 0x80a010c045024e 0xae086859b038a) (w 0x4467b89bb0b61 0x2f841ea4045838a 0x122c013404d84b6 0x19f410086450be6)) (q (w 0x1912013c25304f2 0x8aa042c2450462 0x1c05b80a31ff6 0x266c09d40938042) (w 0x2ae08681ff1486 0x2662056c0291615 0x2fb4647877f099a 0x1c1c38b83d90156)))) (q (q (q (w 0x3a141eb87590e0a 0x49c02d85050146 0x28f2055c0ad0386 0xb41ec897f00d6) (w 0x1d6422187050e0e 0x2b1c55d8a57157a 0x141428b80a31d0a 0x49c1e6802900b6)) (q (w 0x8404980690156 0x4d2003c039000e 0xf6c17b402187ae 0xb62f685490662) (w 0x4da01cc00704c1 0xcdc07740698332 0x2be40c18a6280d7 0xe400383168127))) (q (q (w 0x2ae1158519000f 0xc5a056c51b153d 0xa452940bb8852 0x14bc54c402992a6) (w 0x3262a68e3a817f 0xe414e851b000d 0x3b141a640078156 0xe602d81c50216)) (q (w 0x1a055c11d0cbd 0x9bc00b40d18a52 0x176c14c80c3212a 0x60c52e40c38e66) (w 0x3f45778aeb0d96 0xd4206bc65b0cae 0xb7c54e83c102f6 0x23b459788f706de)))))))) (q (q (q (q (q (w 0x3be3af80070e72 0x1a079c21d0659 0xd452640f98a5a 0x42601a8ae08207) (w 0xce3e981730065 0x2bf2085c591002d 0xd44da4115806a 0x4de01a8a668253)) (q (w 0x2bba0a0c035158d 0x1c7c1494149806a 0x6f20a8c007068a 0xedc7998b6b047e) (w 0x23b459788f710ca 0xd1439c871f0e9e 0x39c2444155800e 0xdc400383450e3e))) (q (q (w 0x1d7c0aa80fe81cf 0x62c3a7415586ea 0x58e003871f0676 0x30820b5c2c115bd) (w 0x2ae00383b70156 0x1e6a0b9c03515a9 0x2a520bdc2990bb6 0x2bda0beca53041a)) (q (w 0x15e44c34187806a 0xedc6108ad70426 0x23b459788f710ca 0x66601a8ab68317) (w 0x2a52053c035014d 0x2a7a0ceca530306 0x67e4bd8a970612 0x2a920d5c531000d)))) (q (q (q (w 0xd44c741c1806a 0x294c1438a38838f 0x7b20f8ca9503d3 0x7d600386670c5a) (w 0x2e5c58e82330369 0x123c2a984fd0b1a 0x310c4f6829b10e2 0x1d7c39c871f1f52)) (q (w 0x6d61de8007068a 0x254a0fec1190579 0x259a0d5c0f90356 0x18c455441ff806a) (w 0x34cc0f282019526 0x1c7b581ab000e 0x2ac422f802c840f 0x5fc17c82a90972))) (q (q (w 0x81c6fb802d8356 0x337c003417f800e 0x6ac1548a92840f 0x1ad431982071f22) (w 0x23f20bfc00702fe 0x32c3be80890bc2 0x3fc18084f709fa 0x327c1db842506ea)) (q (w 0x193c0af81fb212e 0xf3438f875f02da 0xb7469981ab024e 0x31ac675873d0676) (w 0x16fa106c007006a 0x24ac36c82ad0352 0x136c33f81e30af2 0xebc00b83c90d2e))))) (q (q (q (q (w 0x83e0d587d306ae 0x1b6415681a10b7d 0x19fc0f185790baa 0xebc00b809d09b6) (w 0x425c1ab83b70082 0x8346d8801f0fa6 0xcec699861f0356 0xd4635817f19d6)) (q (w 0x1c04680070402 0x1a046c0071ed6 0x3e451c420d9e1e 0x385c1f7821881f3) (w 0x85e0fd82970fbe 0x4340e28e490041 0x2244d040218356 0x8429684fd0196))) (q (q (w 0xedc2128303018e 0x49c1e6871f06ea 0x1c19d82dd0356 0x742c6857c8437) (w 0x86c3d7401d96ce 0x1c01a8389042e 0x47480d421b8356 0x14b40e04223951a)) (q (w 0x177c07c821b044f 0x2a7a114c0070bb6 0x1c114822f8a5a 0x5fc106808d0456) (w 0x1c01987be8453 0x185c345888a8067 0x308408e82130d9e 0xcc117423181ce)))) (q (q (q (w 0x8a41158033800e 0x2360038df7011a 0xabc35c888b0155 0x35bc5b08b19165e) (w 0x45c069837310a2 0x2a4a114c0070e3e 0x8ce04680070c66 0x1ac27e80cb0111)) (q (w 0x6ac09383cd0e3e 0x1434027406b800e 0x2afc2e680810546 0x34f40358aa30186) (w 0x8a484d81cf03f6 0x376c2ed862d0c3e 0x404c19d8a9b006a 0x18cc0d586b5152a))) (w 0x6b800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4828255632321293287687482596838969228377964568),(1,51510039270701650262369069227596488723),(2,28317910084321058956377862564097429696354120278022),(3,983093),(4,12953264180),(5,9408979020803177168948),(6,77078356133924826183819417),(7,8301967165713808564359),(8,1013428126947205273),(9,519972560543223769790212591988882803097639),(10,100609676443681),(11,14631420108),(12,1139543211977056444),(14,157161152781452451451730537153209601009914233216923578895192915999),(15,1139534415212847257),(16,8523409190178142715957),(18,9445881522748665733172),(19,9372031484513434247341),(20,136894030020632),(21,8486515702032804077721),(22,8523427186981311529013),(23,2231322579063421482364384059899926),(25,8523427210071861231669),(26,2089081),(28,75264229467159548195496089),(29,1085493414815014964),(30,32702359277124525600797663009032324197346728927276),(31,314473646385435442613838282814),(32,77380144826435018595885209),(33,2535600817613114759186888637276189),(34,77379738971039950930436249),(35,68917073748249971617046628),(36,8560127016499953066036),(37,7932946712547625590836),(38,4686035975465664421917),(39,87971467567254),(41,4665511348961063143014308028604566),(42,8560325187529149284488),(43,34894767858756870447681648983888226573354873077804),(44,131951596798025),(45,2040039),(46,2576175538829833547640355621912620),(47,70126147159862378658979993),(48,127554490237064),(49,106389641527147772424486943),(50,9731907717),(51,10268778629),(52,549702807322814799190749790356),(53,38386103582457909249567591320980561973),(54,1044931879700324389),(55,2832521349671452811678481566352134114773188752),(56,14647012062339440762884),(59,348491518001460447787023995789063837188278),(60,1099006412451815476),(61,12282290311),(62,2576175539736601690325922993635401),(63,139100503253044),(65,103364361756724),(66,8560325178182897877156),(67,118209782014004),(69,30830043591088597041725444),(70,4132543606553349636149),(71,14093884491595489222703),(72,123705595469974),(73,1117016410968490048),(74,1040449725516685447),(75,123315119551120690450546719),(76,9408961008049706500120),(77,549710363109187388973622886534),(78,9335137992517187502295),(79,8855477608954727702660),(80,9408969986661927780404),(81,16712081641),(82,9150553418602596343928),(83,139102583242873),(84,42208100563266110285959880101333532728),(85,421971238626584757636342786949056246956076),(86,16107044951),(87,139654620971134),(88,117655797940248),(89,16644833400),(90,1835081),(91,1245281),(92,8191075032088595030158),(93,16711860348),(94,8377167518912596803964546518016053),(95,15435874329),(96,132506655170612),(98,1711473419906539573),(100,14362280022),(102,11437526295343385714710),(103,15237582630764162170942),(104,794677),(107,14094456510322830041174),(108,84122639949876),(109,86321663205428),(111,86321931657268),(112,84122639835188),(113,86321663090740),(114,707149264204210309),(115,96725429335512629555666989),(116,702643465285042229),(118,309521583664603946653300727856),(119,113945944534655914513539103),(120,968361891083747465),(121,104465887019183),(123,123705327009937),(124,12214255669),(125,118208238657684),(126,7181353014),(127,11363757335096324431892),(128,869281050014056581),(129,100064014835766),(130,9002875899714299125812),(132,126452293902438),(133,1013432526134952140),(135,100615582834820),(138,138546921832569),(139,1387144423049437213),(141,1139508572796952628),(142,93696215411453565665189895),(145,138555177050236),(146,1032486727631527872911997935668),(148,86869875302430),(149,1148536115768320153),(151,8892253969423082397841),(152,314473343821745464454160834589),(153,14610384314609596538926),(155,105561572974656),(160,123153759019104),(161,9445881518349881188567),(164,8456708203),(165,12885426201),(167,136904298946775),(168,1387144423317872660),(169,16107044889),(170,762609452206721453886154399797),(171,594281042625100027280762216500),(172,83571004416057),(173,981889732597473426),(174,208915598630972),(175,8892344071654615523481),(177,38388006990264838010609709),(179,10201538584),(180,15033958464),(181,126452159529056),(182,4612235524106072006685),(183,4686036011199792324637),(184,12483674284),(185,125352782274660),(187,96718677547956825695363104),(189,1139540463600836772),(190,1139543203318923328),(191,824216463015067701),(192,15301640289),(193,16980385985),(194,103915527053364),(195,131949852041328),(196,1711436585126035516),(197,7647042894578307240754746445193269),(198,8523364136589280223366),(199,1098981673440272436),(200,11363464596172743024669),(201,93091752515155400356765716),(202,17046683735),(204,117656200880214),(205,8191322743262508384308),(206,139094663954496),(207,9335065872792554111004),(209,136903559790678),(213,1245237),(214,38387896246749454301323311),(217,277332120254960645426268094510),(218,21104030011614790321829462489478463519),(219,8412287313595083702337),(221,1080982120351064196),(222,6287839156975481951380010592092181),(224,8456708168),(225,136903627317395),(227,85770363674652),(228,1085491218207727668),(232,626472622171562600512659652728),(233,140200551833772),(234,1117019159009239113),(237,314474553374984089761181564984),(238,299616552525263421529078882321),(240,139100905914420),(241,9335137996365679403184),(242,1085494518219202713),(243,7261652348470038079605539724869670),(244,8301579830301693575222),(245,1040453574142902404),(246,314474553374948058761917800477),(247,314474553374984089761181302840),(248,4464616521777367482422),(249,9335183005420361007156),(250,38388006967745190673424413),(252,1315079681447600132),(253,1040455223410417817),(254,968374535333134468),(255,83571340419096),(256,1026938370905677910),(257,69521425950588288814538902),(258,15369281588),(259,125351909728309),(260,95118292983860),(261,14361886745),(262,1753141),(263,23112682195910750735424800791661249147194524999711),(264,8892380076810255237173),(266,105015642783903),(267,5152328796250227926933142314008729),(268,9445746381770938777753),(269,2687554254885229991149216948911316691281436725),(270,12282355879),(271,11745419399),(272,15503581351),(273,21745780895932126730198432785595157694414011891059758347837458),(274,292173496529775498564542390301),(275,1032313),(277,1835104),(278,633901773564567415396318699572),(279,16107118704),(280,157161756505142733768472592858419793210348226430741000415777054773),(281,7895679397590098165813),(283,279807395833728110513388732462),(286,35725578552354923345286464728943992863),(288,108505778346419773397311553),(289,96768164659336),(291,9445872508950931685428),(295,4949348694679860699544089774489652),(298,1040449723704746036),(299,9445881510103007027390),(300,15436669071),(303,9002835354673269063732),(305,12819341489),(306,1013428127484076185),(307,38388006967746293205024828),(309,21104030033901641661387213545088237624),(313,896316941429547060),(315,96718751551107551914565649),(317,3568541233077613930667586103680500830335918098),(319,623995531359238160629116338228),(322,1148518521367576628),(324,1085491219885859022),(327,14093884496544902029359),(328,7646782895130054670844387771531317),(330,124826276897675129070723119),(331,16174817457),(332,15638257893),(335,16174686383),(336,77380550699840636949487769),(341,11879702673),(346,980482363435267818592701521951),(347,9150598493086072537208),(348,111225344864159682557124625),(350,9798992004),(351,84122438541446),(353,1153054008711544992),(355,1035946124077375625),(357,8560325178182092259462),(358,136896043286552),(359,16174760113),(360,2535568626940816239296025897181204),(361,140204444647617),(362,14093884494345342033979),(364,123709689569425),(368,93091014645394101443641389),(369,15385156547615750807578),(370,7047507517102942773384),(371,12282388532),(372,12550823988),(373,1004401133798776884),(376,104465887019143),(377,9408979020804720877620),(378,87971199090821),(379,1044935730005196936),(381,9408979022453115904150),(382,15435874401),(383,309521584181288422751903064093),(387,1139543212245655772),(389,103914923008052),(390,103365100077108),(391,1098981675722113076),(392,84122438541444),(393,1098976176620339252),(394,1022603457747123634779745738814),(395,16711860310),(397,1711436586065338397),(398,15301640217),(400,16980295766),(401,96768030212135),(403,115457101809206639930646575),(404,73753035317170260656955444),(410,1139543212379906212),(419,118210252169351),(421,107598678099291036441133133),(423,1098968479300739124),(424,130870721258093759498174490),(426,8412728730129971986462),(427,1153060607929049303),(428,9445818456959310553295),(429,10469974044),(431,96718234826099056733233197),(449,14020088508101261893661),(450,1135039062996721716),(451,25942836127355921462632722268036149248402267545620),(454,139100906020916),(456,1031422181471461428),(457,136905574195425),(458,1085497267937902644),(460,12214804534),(461,115461677007078480159907902),(463,9408852905717811847220),(464,139100905775156),(465,567611759503734256304188129306130849841196),(468,7896071240446439505981),(469,9298010295745312423989),(471,139103322218702),(473,1013396238089912372),(479,113945944480637461352546351),(485,2031768),(486,548888),(487,1085495065290506376),(488,9408875429215654789326),(491,10268852361),(496,968378385771470900),(499,633902378470167533839113682996),(501,139104865665144),(502,1026875694917255192),(506,111225861386504544165945392),(512,819742002123382847),(515,2535568626940816239306471794769940),(516,2535603292888287698279056082878500),(517,2150170654704944627616125928456236),(518,38388007003775639375806520),(519,1153045206041075745),(520,864791192133902389),(521,1148550411634614487),(522,10268778631),(523,314471832996706020120186093616),(526,1720444883825246273),(527,1711436585125765173),(528,1491011),(529,968374535332282392),(531,7932667471775656230936),(533,64985592664530880846807070),(534,8855405529916052021353),(540,21103786612797840941451953055822520382),(544,10603446297),(545,138555176222816),(550,108203214796074095909396553),(553,140204444647665),(554,12027664488512367419398),(557,140204444491828),(565,122060220711091),(566,15053020595190753755202),(567,314471831225602389870454767636),(570,1693419988264484920),(575,13872496543862660833336),(576,2576165636215955190224169480740893),(590,1031424930250530868),(594,933445177517486532621052477519),(600,314474553190286936850955493405),(614,2576175539736011313429877187059736),(615,2040037),(640,124826276857169123924754470),(643,87971198992405),(644,136349643186200),(645,16175145189),(651,16712081633),(656,139648178307145),(657,1026904286045216792),(665,38388007003775639510040632),(666,17047486590),(669,1032479775865302696976884105269),(672,125906699345972),(673,126035018123768025208995866),(675,13134644792563942072388),(676,15503646887),(703,314474552710676099483480530992),(704,968380033428299924),(713,1098981675117879348),(714,7646782895130054670844387771473973),(719,138548934877277),(722,11611185204),(726,279808000370424893023302664236),(731,10268844169),(736,76473782561664169179316385),(740,111225344855152481691770897),(745,113945944467105218839371798),(750,15436906723),(756,107598678058758090038738980),(758,16175145191),(764,314474553374930038865850195999),(775,16711950460),(782,11074052148),(798,8855180337290299998354),(802,127555161325704),(803,42206680655955148702089181132784861212),(807,1026906485068472348),(814,96718677764131257546375213),(820,124826276857169123924820030),(832,1245305),(834,85768417288264),(836,968374536943902772),(845,14362550358),(849,1148557009375387855),(850,104465886789684),(851,9150553418602596302968),(855,8486515702030119624841),(862,140203169374423),(869,14093884496544365289527),(871,42207857218949957398502548658251423750),(872,2031641),(883,37782916805584028181168148),(904,16712007732),(920,16712114228),(922,16980549684),(923,16443547700),(960,134698496884788),(961,824242854582845526),(964,91819959591047),(971,107598678058756990325628973),(979,1121499673590530100),(983,12885893184),(991,16912449657),(1003,38388007003778938716012600),(1013,1121496923536261172),(1014,968374535937269896),(1023,1751958533056086060),(1027,720662262310830213),(1028,38388006967746293205090369),(1029,2400525),(1033,38388006967746293205008432),(1036,1153060604707446836),(1039,3416349),(1042,3547421),(1048,3219749),(1050,38387896242220013063675951),(1052,3350821),(1056,16644489270),(1057,7708107968796210795440332832440365),(1060,3265767563345017791948793716342832),(1061,1842030525603495980),(1067,2031713),(1069,3547445),(1074,3547447),(1084,3547457),(1085,100617059221556),(1088,116009483796532),(1089,1031422181135917108),(1096,124807187562548),(1097,124805576818740),(1103,1135011021691519029),(1106,968361341596360756),(1107,14020088509751603241019),(1115,3416421),(1116,3449189),(1118,139653412757623),(1122,1139542110049198132),(1127,12064648055249806393410),(1134,3481969),(1135,87971199107205),(1140,9371959387881565306896),(1152,968358592548855860),(1162,1022576255735541137062188507191),(1167,17181909044),(1168,604170053135926692917126078488),(1172,2064508),(1181,1148541614467260563),(1192,2576165636215955190224169480749087),(1208,968361891083739188),(1227,720660062750679092),(1243,1013394038529761332),(1248,32702415033070910310111986987623380248706257633324),(1253,100616455241780),(1254,9372044968368912105524),(1255,2576165636215955190226369040875551),(1259,633902378470167539337678536756),(1261,114861087508177387602190381),(1263,309520072839492420532810653728),(1267,63478344906699133715565043604680835127),(1268,8191322730618124664967),(1271,38388006751547669480865821),(1294,1121520012541624372),(1297,32039153918684608174850087),(1301,118209782268051),(1302,309519165776233364882236907537),(1306,16644751446),(1314,9335151503865624060082),(1319,8302003220901925413017),(1320,9224471041622993944754),(1337,2454463750953809455402135918673952),(1346,139653278580805),(1349,93091900341310668878880788),(1350,1144014365272825887),(1352,20106967047816328580607980009158869009),(1382,725163659088871452),(1396,9482765964655509372982),(1400,1139500876215558196),(1407,96716463916146683877253149),(1408,1098981673708707892),(1410,139098758209588),(1411,14093884498194169839678),(1413,12885696576),(1420,3383607),(1422,3416445),(1424,14093884498193834369086),(1425,1153061708313116883),(1429,136904298733620),(1431,3383679),(1432,3137917),(1437,1080950232232017972),(1441,1013397337601654920),(1446,869283249036984350),(1447,5645379301272462032926),(1448,4259615217133325877717608864581077478777798686),(1451,111225344864158031679070225),(1455,16644243480),(1459,14093884498194169970750),(1466,314474553374970576210902892599),(1470,140753863901256),(1478,3088693),(1491,671075930386694168),(1493,725165861937872960),(1501,3383655),(1504,16643981337),(1515,703187724824897537175839735820),(1518,314470925933374897526839713823),(1529,21104030021515892747557267085877198886),(1547,93091568025198314727579684),(1548,9371914347487110922366),(1550,93696104730989123407880230),(1556,7010447377619986317336),(1559,14020097521899197399100),(1564,8855464076159572877366),(1569,2535603292888877994092713793224736),(1570,114852565098911132782436397),(1571,136905372770529),(1573,123709756727446),(1574,1080989263283986504),(1576,125356539945014),(1599,6247435289318091103689826774720532),(1604,716156463458951304),(1606,93696104744499372399837215),(1607,17046683745),(1609,14020088513050473570349),(1612,96718234826099057001496593),(1615,1026907584580100126),(1623,1121530463808979169),(1625,1144019871287582878),(1626,968374535937269895),(1637,9150553435095270719608),(1639,1013410532143865992),(1647,125352446664809),(1653,1026920778719633462),(1660,1135033558257049705),(1661,9445818456958974943392),(1666,1035927977974374454),(1668,2535603290470878943056945564057636),(1676,16644243576),(1679,139650191532151),(1684,1315079681447600149),(1686,1035913684323213340),(1689,131956697145449),(1692,1135039055815188585),(1695,1148541614467629206),(1697,9371810785588952809630),(1699,1135012671898640540),(1706,108203214782563847118823462),(1708,1148541614467727510),(1713,130870389230212331186946065),(1718,21103948896836493291803338118088876061),(1725,72846082648514208632062006),(1729,14020097521898996146268),(1735,2535581005434108737882547498123296),(1737,9297978754048064987190),(1738,9298194926832661831741),(1740,1134992872836702269),(1741,138553766912117),(1744,1013428125672136857),(1751,819741998432395327),(1756,13503521126143398363185),(1768,138003139313814),(1773,1144046255204147305),(1777,1013394038731186312),(1781,115457101755155197461012511),(1784,14020097521898996146236),(1787,15436030054),(1789,8302025743298712567953),(1792,14020088509750529499195),(1810,8264848494286016135264),(1811,9150553435095270621214),(1819,2576175539735826751410799204818976),(1822,314474553374930038865783070751),(1829,96716463925153882997776413),(1836,107599010100150317097787465),(1838,93695551342177711003418671),(1845,14020088513050138124341),(1847,131407277514886),(1851,16980582625),(1853,140204444647649),(1858,16980582641),(1875,968374535937269908),(1878,111225344855152483302383633),(1880,14093884491596093440062),(1881,115457101755155197662339103),(1885,87971199090823),(1906,107598678099293235598630948),(1907,284377893859581741964303672503540174671538277199265798),(1921,114852638899398225093468189),(1927,1753209),(1937,14093884498192558989367),(1944,38388006967746293205024816),(1945,11437553318590417379350),(1946,16913186940),(1951,9335137996365948010660),(1962,16643981409),(1968,1013428127551135879),(1973,126459139006569),(1976,96717644530288698296041501),(1977,111225344864159680946511889),(1981,17114833145),(1990,16107044961),(1992,131956831363177),(1996,4503234731599910820776388678795406),(1998,999917328065290393),(2004,96718751334932021088878623),(2009,1013398437112283152),(2010,9003056068993060470933),(2013,2535563670948496279326200072478766),(2023,96720596288596104649867319),(2024,1157557610485874752),(2038,9335137992517052792977),(2039,77380144848943670346776751),(2041,5152281742740121750094793346826382),(2042,2535581005434108737882547497992209),(2043,16643981399),(2044,2031703),(2050,7748791630851748451635522859499567),(2052,108203030288100962167349295),(2055,136349643374679),(2056,124825944802264998271033414),(2057,1080963974248079414),(2058,9187577558966287073376),(2068,309517049787010571166598676524),(2077,9150666049822886010953),(2086,9445746396612265189471),(2092,1835095),(2108,1157564208629399648),(2125,1080949680596918300),(2126,1035933475532513344),(2127,1144040757646008425),(2128,8302034753246813429905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4441eb81010579 0x426c040c04f020e 0x294c69c81d9009a 0x2a5419d806b033a) (w 0x8cc01a8ddb2026 0x18cc35a817f040e 0x3e440d58007011a 0x136003808d0d6a)) (q (w 0xe62035c69b0355 0x79409383cd0b2a 0xe62044c0070356 0x23600381ab03ca) (w 0xf3409880050325 0xb7442d81ab024e 0x23dc43283b7023a 0x1c38f83450e9e))) (q (q (w 0x78c1b28fce800b 0x5c3df80c38032 0x62c07584571896 0x17b4044808d1e66) (w 0x1d3c47b886510f2 0x79468f871f068a 0x23600380350356 0x323408e808b07fd)) (q (w 0x7dc01089b5151a 0x3fc60b80c70006 0x49c1e6871f06ea 0xb8401a8d1f0356) (w 0xe003834505ba 0x17541b282ad1091 0xebc26d801903c6 0x41e41ab8041002e)))) (q (q (q (w 0x5cc0818003022a 0x219442d808d0292 0xd143a788f710f2 0x347c2f6804d0e3e) (w 0x1c01a81ab03ca 0x85c44f82188007 0xd40af82970fbe 0x22e0d581e5000e)) (q (w 0x23600387770f5e 0x5f2080c08b14c9 0x23400381010a5a 0x7ec4d740038006) (w 0xf340038291077a 0x1a046c1ab024e 0x6343f64101845e 0xc0804107996a))) (q (q (w 0x36844d4400380d6 0x44c1d683bd065e 0x404148816a8203 0x1d3c0d58127079a) (w 0xd445e871f068a 0x5540b54101800e 0x23dc42d81011482 0x13438f83450e9e)) (q (w 0x1c01a88bd0212 0x1c0018df68203 0x19c40340038456 0x13e0d5804f0f06) (w 0x3dc0374109839e 0x152408981fb1456 0x1be0d58007006a 0xc35a83f101f2))))) (q (q (q (q (w 0xd6a08ac20d0202 0x1340038739000a 0x5ae29689a08293 0x23c055417f800e) (w 0x27c063857902a2 0x1ad40d580e50272 0x3ccc0758007068a 0x23c296892a811f)) (q (w 0x73c0fd817f03ba 0x107408a80e70292 0x21e4432885b165e 0x4043a788f711da) (w 0xc026871f068a 0x1c39c820d0356 0x1bc0ec8106811f 0x40141d1406f8356))) (q (q (w 0x28fc61c84a5083e 0x6ac09383cd01fa 0x23b459786b500de 0x1d7c64988f511ba) (w 0x1c7c3a788ef163a 0x15a055c0070e72 0x19b41e2855706a2 0x7b44d3877d02c2)) (q (w 0xf340fa83811516 0x23dc42d81ab024e 0x1d7c64988ed165e 0x1c7c3a788ef163a) (w 0x15e16e80070e72 0x4cc066801b00e1 0x15e46f883c5013e 0x2614323898112d2)))) (q (q (q (w 0x49c1e681fb00ae 0x1ad403781ab006a 0x23bc58e88f710ca 0x1d3c476875f052a) (w 0x6e00387390e3e 0x20402bc7af000d 0x6ac055801b039e 0x15c00f87be8037)) (q (w 0x23c003804d0036 0x6e001820d0356 0x1bc00d833b0731 0x1c10680030d6a) (w 0x1c11380071bee 0x22404640038456 0x1ce438f83450e9e 0x86c519401b800e))) (q (q (w 0x2262ed85df14c2 0x2cbc14a801d0bf1 0x1d3c47b88ed10b6 0x1ce40b1875f0e3e) (w 0x26bc19d83c5000e 0x22c0fd8ae3148e 0xcc3bb801b0112 0x1340d58007005a)) (q (w 0x6e03580030bbe 0x8641a980270755 0x1f7c00f81d90836 0x296c285815f052e) (w 0xc0d58adb0202 0x76003806b006a 0x32c01082231369 0x216c1ba80ff018e)))))) (q (q (q (q (q (w 0x22c47b8a6710ca 0xb7419d87770e9e 0x347c0818033030e 0xd400e802d0036) (w 0xf34003871f00d6 0x177c02681ab024e 0x1bc07c401b8006 0x741db8230803b)) (q (w 0x219442d8b2f083a 0x1d3c47b88ed10f2 0x1ce401a871f068a 0x762ed8299000e) (w 0x6aa010c16f000d 0x841ad80278102 0x3e40d5805703b2 0x8600386b500de))) (q (q (w 0x1ad4106801d00ad 0xb602680030036 0xdf408e86cf1839 0x26cc0c883c506da) (w 0x76401381fb131a 0x8406b802d003e 0x23b4432885b165e 0x3e419d874f11ee)) (q (w 0xa6403785db003a 0x1ad4001804d0e3e 0x6ac10680350036 0x3a2001c0070e72) (w 0x3a9c3f688df0d5e 0x7640138a410226 0x1d7c4c1816d0356 0x7c0ec8adf004e)))) (q (q (q (w 0x1c001810114b6 0x1c11381ab041a 0x1c28e80038456 0x760e680268037) (w 0x1c2fd85290035 0x10240368bf28037 0x1c19d875f0e3e 0x212a010c37505ba)) (q (w 0x273c04b80ef1086 0x49c1e6871f077a 0x1c1a2875f0356 0x2c7447b887906ea) (w 0x123c1de853311de 0x39ac38f83750efa 0x23bc58e80070ebe 0xd5c14485d4804f))) (q (q (w 0x14b454f87d319f6 0xd6c0e787bf0ae2 0x23b40d5822b017a 0x141400280d10006) (w 0x22f4208871f0e9e 0x1c00d820d006a 0x17541ac8d7a800b 0x28f45238ae906ae)) (q (w 0x173426183be805b 0xd7c16a85791446 0x1a346f586690a02 0x25cc2b881cf005a) (w 0x23dc43c8131077a 0x23b4597841d0006 0xd445e871f0e9e 0x28f400385050036))))) (q (q (q (q (w 0x112016c1ab041a 0xc54574803386ae 0x7142cd8203075a 0x28f40168999021a) (w 0x23b40d580051496 0x22f4208871f0e9e 0xc003801b006a 0x1ebc106850501a2)) (q (w 0x160038227000e 0x4342cd83ad00a5 0x153c4cc8acd16a2 0x574013848f05fe) (w 0xc9c7358a3d081a 0x49c1e6815506ea 0x2c7447b885b0356 0x1d3c4768b2f11de))) (q (q (w 0x6c01a88bd0e3e 0x8342828003000e 0x31406887af0ebe 0x1d3c4778b1d000a) (w 0xd445e84110e3e 0xad2013c0070036 0x3b429d89db00e2 0xed413d831f02ee)) (q (w 0x21e40d58127079a 0xdd44778b1d116e 0x32c43282dd1cba 0x23dc42d80ff01aa) (w 0xd445e871f0e9e 0x1a2016c0070036 0x6f4086859b075a 0x31c0e7802d0252)))) (q (q (q (w 0x50408b80ff038e 0x140138103026e 0x219442d80d10006 0x1c7c0d5874f11ee) (w 0x83401a88bd0a0a 0x1600384110036 0x188c551819f1529 0x34400186270c56)) (q (w 0x1c002820d0a0a 0x694069846e804f 0x1c38f802706e6 0x26843e98032804f) (w 0x9c5518f91152a 0x1c06880030c56 0x834282801b0356 0x6c0038d05000a))) (q (q (w 0x1c00d909d000a 0x1c7c2664027800a 0x83428281ab024e 0x4282016c027000e) (w 0x842a78dfb0216 0x24ac2db84e1025e 0x15fc15681b50352 0x34b47c88a95039e)) (q (w 0x187c00d8127079a 0x18ac313862306ea 0x83428280070006 0x17f406740338356) (w 0xcc725822510de 0x1c00d8035117a 0x141400183b706ea 0x154c5a84033841a))))))) (q (q (q (q (q (q (w 0x401089170ac6 0x49c1e6814d07ae 0xedc0038035117a 0x65c54d85050006) (w 0x71400d801104b2 0x26840868a950b36 0x34b2000c20d0356 0x3fcc000802182da)) (q (w 0x4340e2859b04b2 0xcc54a89a10022 0xc311862b106a 0x141400d81ab005a) (w 0x1c208820d006a 0x9c3af80050c3e 0x14003801b1a0a 0x1400d8007213a))) (q (q (w 0xd400d8005213e 0x740d54001800e 0x7c4c64005841a 0x3f44161401d92fe) (w 0xfc45628af503b2 0x9e296819c803f 0x8f40c88365003e 0x1414001885b07e2)) (q (w 0xcec38f874f11ee 0x1c00d8035117a 0x6ac1068005003a 0x96405c83d6803b) (w 0x1604086859b1686 0x6c56289b30022 0x9c0d58b4d041a 0x7600383f1003a)))) (q (q (q (w 0x3b9c1c0800506b5 0x4742c6865701ea 0xf1471e87d7063e 0x216c0d58127079a) (w 0x219416e88ef163a 0xcec38f874f11ee 0x6c01a88bd0ebe 0x2e4074401f800e)) (q (w 0x166c5a182590046 0x25fc0088581021a 0x2d34106801b12d2 0x3ea008c0050356) (w 0x1c0088a8b018e 0x7c0d58b4d041a 0x1d3c47b885b003a 0x6c01a88bd0e3e))) (q (q (w 0x33e2008c0070676 0x2a7c00d800702fa 0x4431583f10c4e 0x83428280070006) (w 0x1400d8020803b 0x743af80070022 0x142968aa4800b 0x4003803501a2)) (q (w 0x4c2000c0070732 0x460038005868a 0x90c17b8cb30421 0xab403d83471582) (w 0x24bc06e8e251522 0x4ec1a28951077a 0xb1c5d581cf0396 0x141438f804f0342))))) (q (q (q (q (w 0x1c00d8035117a 0x8340d580010226 0x25fa00ec17901a2 0x160038a57000a) (w 0x7e003801106b5 0x1ad4068852d03e1 0x8600380010632 0x44c00d86af07ad)) (q (w 0x9e10681ab0002 0x7e00e801f0041 0x254448d82b31311 0x1c38f83450022) (w 0x1fb40d0801f0f5e 0x44c00380f7004e 0x1410681ab0002 0x29ca002c0d1003a))) (q (q (w 0x4ec0d080c718fe 0xd445e871f0fda 0x6ac00081130036 0x460038345041a) (w 0x4200ec0d10455 0xd141b9874f171a 0x9c3f68b4f159a 0xd445e871f003a)) (q (w 0x408980070036 0x14068820d0356 0x3440848140800b 0x83428281ab000e) (w 0xf5c008401f8002 0x216c00081ab05de 0x1c7c1a2874f11ee 0x1c00d8035117a)))) (q (q (q (w 0x3dc49e401186e6 0x29cc7b881af0282 0xdcc008832f075a 0x23dc43c801f038e) (w 0x1409b83450e9e 0x6c01a88bd0e3e 0x6ac0008113000e 0x42454a4005841a)) (q (w 0x1c06880030c56 0x410685050356 0x6d45514011800a 0xf341de81a5041e) (w 0x1c1a281ab024e 0x333c215401f86e6 0x34b4013805f003e 0x189c84e8f6b085a))) (q (q (w 0x16cc00186230c56 0x141400d8007003a 0x8340d580010632 0x109c00880050c3e) (w 0xc640038127000a 0xe10681ab0002 0x6ac0ec80270fd9 0x740018001041a)) (q (w 0x174c07583148003 0xe34683b711da 0x2552002c33d1491 0xb642e640078d36) (w 0xaf406c85088023 0xe34018829f0092 0xe54448889303c2 0x142c10286791e7e)))))) (q (q (q (q (q (w 0x14a45be401b8002 0x7629380010e6e 0x7e15e80670595 0x16cc1f887e30039) (w 0xd47aa401b8036 0x5c200dc01b0043 0x206410f81e1061e 0x420a864500c2)) (q (w 0x18411081e0804f 0xaf400f80670106 0x9e000834f004e 0x6c1f887e70039) (w 0x259a00dc0210b66 0x7600081370012 0x298a010c21f00c1 0x6c29489630012))) (q (q (w 0xf3c0f0401b8002 0x3cfc00f8891082a 0x1cdc1a7850b066a 0x6a016c001040a) (w 0x265c15e401b8a56 0x406f81cb1d76 0x1cdc194830c8063 0x133c00d40338002)) (q (w 0x2bc406f863c8037 0x135c11640498002 0x255c3e98307075e 0xb6000801b005a) (w 0x822026c0010625 0x4186404f8002 0x15e00080d880a7 0x7e202fc00101c1)))) (q (q (q (w 0x439840698002 0x1b6000873480d7 0xb9a037c0010e6d 0x417440718002) (w 0x226000830a8103 0x1e02045c0010741 0x43d3408d8002 0x25e00086a4811f)) (q (w 0x612055c0011851 0x43f540b98002 0x3160008710817b 0x782065c00104fd) (w 0x443d40cd8002 0x3460008882819f 0x282069c0011149 0x446240a18002))) (q (q (w 0x35e000859281ab 0x247a06cc0011201 0x44b840dd8002 0x396000849c81c3) (w 0x2732073c00103e5 0x44eb40e98002 0x3be00083e681db 0x2c0207ac00115e1)) (q (w 0x458240f98002 0x3fe000824681f7 0x116a080c0011655 0x45d341038002) (w 0x4260008a1c820f 0x93a085c0011395 0x444041158002 0x4760008272822f))))) (q (q (q (q (w 0x36a092c0010249 0x406f40db8002 0x4a60008b3a81bf 0x722071c00101c5) (w 0x44db412f8002 0x46e000811a8263 0x812099c0010335 0x400441378002)) (q (w 0x526000818e8013 0x1872025c0010095 0x400a414d8002 0x54600085a4802b) (w 0xd3a0aac0010d11 0x401d415f8002 0x1e600080788077 0x1502012c0010049))) (q (q (w 0x404141618002 0x58e00083b28107 0x4120b6c00104bd 0x403f41058002) (w 0x5be000828480ff 0x21a0bbc0011a51 0x41c840878002 0x5fe000838482fb)) (q (w 0xfb2005c0010015 0x417941858002 0x55e0008156830f 0xe7a060c0010181) (w 0x412a418b8002 0x63e00083e0831b 0x82000c00105d5 0xcc00f80cd082a)))) (q (q (q (w 0x8609b806f02be 0x24a20c8c22f15e5 0x1c3c289402d805a 0x18402880551f6a) (w 0x1bc0af801f082a 0x3fe40034051826e 0x134115851700a2 0x105432282cf0102)) (q (w 0x6c037815f003e 0x14628581370bf6 0x255c0378caf16bd 0x146028850b0036) (w 0x14602884cf0321 0x27ba02ac01b0455 0x260c5708085055a 0xec01980c11a8e))) (q (q (w 0x243bb81370a16 0x1860d28e368077 0x144016833f0075 0x30452d402d806a) (w 0xb60048051005a 0x1c8c2b2837b00c1 0x311c0608adc8077 0xb6016805500a2)) (q (w 0xb44ad805b16bd 0x1e14019402d80a2 0x4dc0bd8299004e 0x2b6c4b0802780de) (w 0x2b6c0bf802d00a2 0x1b44016c051005a 0xaf2019c055188e 0xcc0a9405181c6)))))))) (q (q (q (q (q (q (q (w 0x311c420402d805a 0xb400d8a3d148e 0x14b40018a52805b 0x3e443a780550306) (w 0x1d0c01686b51252 0xf2a019cdf70e3a 0x1d2c4948033004e 0x4440be82bc8067)) (q (w 0x1804225851508d6 0x3ac43ce85790de6 0xcfc3d740618d1a 0x15449481830066) (w 0x2eec59780608067 0x4c435380f680c3 0x235c7b980859272 0x57c550861f00c2))) (q (q (w 0x4dc03784cf0042 0x258c56e802d0d1a 0x298c1db80271cee 0x60c0198e7712c6) (w 0x8602a87431252 0x14a013c3b716e9 0x279c4c1836501be 0x21e458e8b2f0636)) (q (w 0x1d3c47b88ef11da 0x1d0c016833f004e 0x1ebc38c875f026e 0xb435a8f910012) (w 0x24e2019c0210d02 0xc6c7b9898b0062 0x75403088fd11ae 0x2b7455083b70d1a)))) (q (q (q (w 0x24267815f14c6 0x1d7c09b874300de 0x133c016803312c6 0x843bb817f0042) (w 0x1a02010c02d0d6a 0x133c68c8021024e 0x2a82010c021024e 0x2be2018c9530212)) (q (w 0x51417140338886 0x51c2a1406186d2 0x1d942c4855509d2 0x38e26283f48183) (w 0x4264b181011299 0x15401880211e1d 0x3cd405d83ea80ab 0x8410580548177))) (q (q (w 0x49e0d18ab280ab 0x51600383411565 0x154010851b000d 0x2b0a010c0550a5e) (w 0x70455040558282 0x2aca0a3c0210283 0x14b40a341538332 0x58c052813882f7)) (q (w 0x1a9a052c0df039e 0x1ef417d80ef00be 0x39744e040ef8b32 0x57437b86f30cda) (w 0x2c7418d81891c02 0x21c44ef8b191776 0x1c8c57f81a510de 0x4e63a3837b0aca))))) (q (q (q (q (w 0x4340e282591f31 0x4e44d8812b0056 0x16645738add0d7a 0x262c0048a631276) (w 0x294077892902fe 0x1ad4210806f12c6 0x1540a38137005a 0x5ec57d8ab30036)) (q (w 0x4ae0a3852f0042 0x4ae095851b028d 0xd41a0833f0039 0x3dcc03985ac803b) (w 0x5941c18e0102ba 0x21d440f8b1d11ba 0x45c64c80c710e2 0x159407b8d591272))) (q (q (w 0x298c052898b06f6 0x1eda039c7230012 0x2042358e6f07d2 0x34400f80a11a8e) (w 0x1a9c088805f0106 0x5e41da81a500e6 0x298c49d85990842 0x24a4052898b0012)) (q (w 0x3bc0bf8add03aa 0x1540a28afb12c6 0x50403781370036 0x4ac00e802d0d6a) (w 0x3c04d401f8042 0x714132815b01ee 0x7c4d8802b021a 0x294077817f0d7a)))) (q (q (q (w 0x1ad403789631276 0x2bec2cc8137005a 0x1540958145003a 0x3e368801b0042) (w 0x326200dc2ab0485 0x3fe4007401d835e 0x694202400f899e 0x7fc4b1401f876a)) (q (w 0x3c26788408043 0x19a40098500801f 0x8aa009cb2f0d1a 0x57c15e402b8a52) (w 0x3c09b806f01ca 0x3c0438b5f005b 0x1ce295822a80df 0xcba040c02305c9))) (q (q (w 0x26e1d683bd1c4e 0x133c03784cf0da1 0x90a050cf0f00df 0x105403d82f104c6) (w 0x58409b8071005a 0x284559900f001e 0x6ea007c4cf00de 0x874067832d0102)) (q (w 0x29c05d402d80e2 0x1d0c524406f9e6a 0x364c617407b8e72 0x206007833f1b36) (w 0x2b444c587211e05 0x4d2040c00f0102 0x37c0dc814d0622 0x28608680f501a6)))))) (q (q (q (q (q (w 0x2ca053c1110579 0x17c15e402b8056 0xd740a881708177 0xaf402b80d900a6) (w 0x13c10a40578106 0x47c069832f057a 0x26a027c08700e2 0x534029409b80e2)) (q (w 0x142029c129057a 0x534322405181b6 0x3a40a681fc81a3 0x1ac0438051017a) (w 0xac05180c480a3 0x28c3f280dc8147 0x12a051c02b0f32 0x3c0c0404b81be))) (q (q (w 0x14c02580b6817b 0xc5c74280fb0116 0x3222025c02b0146 0x30446740d3821a) (w 0x3acc5ee890f08aa 0x34c4d0858500c6 0x235c1a582b91256 0x44418a88ad116a)) (q (w 0x1a3431085d9006e 0x6a01bc1b10e4e 0xb6c01781df0426 0x13406680eb021a) (w 0x534041813f0276 0xedc01b82bd00be 0x1a1434680bd0c42 0x1e40e1804b12f6)))) (q (q (q (w 0x1ac0518317018a 0x8546a1401b8056 0x1fc0c7815500ae 0x2a6c00d8a39010e) (w 0x1e647c683cd12a6 0xac05183171d0a 0xac02d82fd0a4e 0x15a00dcb0b0a56)) (q (w 0x21c0c78155019a 0x6e00d822a8057 0x8ac00d8009016d 0xbe08980e88037) (w 0x6e11585190035 0xde568852d152d 0x3fc08e8a4f075d 0x1b43cc8155005e))) (q (q (w 0xda025c01b0fa6 0x3c00d8acf0a2e 0x18e0788162806f 0x5d2051c1cf01be) (w 0x73c024809d0002 0x22c08d80df01f6 0xaf2000c5710142 0x20c0a480171ec2)) (q (w 0x1f4c1ab806d0032 0x246c1d78fec8033 0x29cc0d081a919f6 0x1f4c00c836515fe) (w 0x43a788f710f2 0xd5c022816a8093 0xc42022c01b0fa6 0x384045c13d11be))))) (q (q (q (q (w 0x8ba050c1c5021a 0xdc38d83b70092 0x5a024c01b0e72 0xd5c02085ed0186) (w 0x1244d787d3008a 0x23dc43c801b0142 0x1ce401b871b0e9e 0x5a022c9290d02)) (q (w 0xa7c0f18f6b0082 0x1f4c00c8357019a 0x34cc020c00f0c3e 0x6c0228523001e) (w 0x116003800f1252 0x25cc4cc83651ad9 0x1ce402580190082 0x10600d80a10002))) (q (q (w 0x1c6c020802b148d 0x108c067402b806e 0x11401586808083 0xafa015c929000e) (w 0x73c0b189e901c2 0x10c1ad404581be 0x14cc2bc80450e72 0x2840b5801b076e)) (q (w 0x73c03140498036 0x327c01d81070c9e 0x28401b80490c62 0x4ca024c00f0036) (w 0x1144b98f9d023a 0xef402185330af2 0x2840b5801b0e72 0x3c67540438036)))) (q (q (q (w 0x18c0c68f6a80c7 0x1240218063801e 0xae3408f0f0056 0xebc3c584d71fdd) (w 0x4ea021c0cd0fa6 0x90c0a680890d4e 0x78c36f807901aa 0x27415b85c50cfe)) (q (w 0x33414f804303a2 0x39dc57987d30032 0x6c494808d0033 0x26c401d898a8087) (w 0x12600d80a1014a 0x1e40b1803b1311 0x1ac1c980c5135e 0xee00d80a10092))) (q (q (w 0x29244c580150961 0x6c05080a51362 0x21c05d802e8113 0x1ac1c98a470386) (w 0x6c3cc803b0112 0xee01b80430e42 0xec4b0851712c5 0xae00d802b0162)) (q (w 0xac01dc0090f5d 0x19c42b181da8087 0x10c0b3409d8e36 0x298428b8a628087) (w 0x10c08480b78012 0x14c4015c01b0056 0x39c2a48a508087 0xaf427781191456))))))) (q (q (q (q (q (q (w 0x1c4043807f01ae 0x2f0203fc00f00da 0x6c28b802b0086 0x2a7c297802a8087) (w 0x2944b1402b8086 0x2ee05181670087 0x2f600d80a30795 0x258a061c33f0731)) (q (w 0x30a00cc06d0032 0x6c00c81670096 0x11b441c81768097 0x17a472c8797070e) (w 0x34e1bd87210bb2 0x1b9c418826902ed 0x19c472c88d31a12 0x162406981b31b72))) (q (q (w 0x3c8c365828f0b1a 0x209459788b90806 0x242447e890310f2 0xc42b284370102) (w 0x29240d283bd06f6 0x30c57389b11316 0xdc05e801b00f6 0x12c494875f079a)) (q (w 0x5546a180568097 0x2d7c02bc087031e 0x12e3cc83f10096 0x6c49481830f5d) (w 0x35601d8166817b 0x15a05bc0b712c5 0x35405b40578012 0x90a025c01b0096)))) (q (q (q (w 0x332c0a6804d0046 0x33414f821d019e 0x1c4019808d00fe 0xac368804a8047) (w 0x6c05086808097 0x17645dd81e681ab 0x30bc56e88fd0e7e 0x15941bd82130a92)) (q (w 0x8c198898b0e42 0x2924038811f009e 0x3544b18a63067a 0x12c2cd80a1025e) (w 0x6c01580370b66 0x8e00d8517146a 0x254c031833f0075 0xd040f4403b8c62))) (q (q (w 0xdc318803b0692 0xee011801b0056 0x342025c6a703d5 0xab42bc804b00ce) (w 0x21e459784031e46 0x2b74040890911fa 0xef401886250aca 0xdec4d88a49034a)) (q (w 0x262c05080571252 0x10c4b18019016e 0x187c00d80370f32 0x8c015803b1782) (w 0x2aca00cc01b0a2e 0x1894549403b8e9a 0x6401d805b1556 0x6601580370046))))) (q (q (q (q (w 0x16240694023845e 0x100c79186cb095a 0x21e44128b2f1172 0x30bc48488fd1206) (w 0xdec0d68565086e 0x262452381a5077a 0x2840518057135e 0x29845718a830f32)) (q (w 0x48c390875f0202 0x2ac454f86251cee 0x16c56d80370036 0x16400c802315e6) (w 0xc200cc019153e 0x3fe400c40238a36 0x24fc00489748057 0x6c28b802a806f))) (q (q (w 0x161a480048057 0xee531800912c5 0x6600c802b0159 0x24b44aa80eb01ed) (w 0x11fc54880030ba6 0x1884346801b0e36 0x44c040038032 0x3da015c00f1552)) (q (w 0x246c0708131014e 0x426c38d81dd1f66 0x1ad419080011316 0xae00d802b0032) (w 0xac51d800112e5 0x6494801b16be 0x4c407b8149014d 0x2a444e7893106ca)))) (q (q (q (w 0x64568871d19be 0xae007801b077a 0xacc4708879003d 0xc404280439ee6) (w 0xef400c868d0006 0x27a001c01b034a 0xe6c09e89330b82 0xaf4088841501ee)) (q (w 0xd9459781490106 0x11fc54889cf11da 0x1b400c86b50e36 0x8da025c01b077a) (w 0x30446e85c900c2 0x1a54349887110ea 0x641598043003e 0xc0258031010a))) (q (q (w 0x6c190802b079a 0xc2001c06d034a 0xac001862d0c5e 0xc840d2806d0032) (w 0x4a001cb5f0036 0x12044768377055e 0x1c6c23f89cf0096 0x28ec5248ceb1296)) (q (w 0x6400180fd147e 0x3c0d283bd00f6 0x26c2000c9290002 0xc82000c00102d6) (w 0x24a45af801b0142 0x103c53940018002 0xe00d8533081a 0x14cc1d4854f2099)))))) (q (q (q (q (q (w 0x3652009c0a903b6 0x1ad40228083013e 0x15e41b2801b0032 0x366c66f80030a66) (w 0xedc3bb8019004e 0x1ddc3f08049001e 0x1e641f880190d6a 0x1c6c3338012803f)) (q (w 0x7c55480b10402 0x1f8403d801b076e 0x6435a80010eee 0x4e007879907e2) (w 0x1a4c1b583792051 0x9ac0f7801f8d2a 0x30e4675871b03b6 0x1ad407e8a3f1492))) (q (q (w 0x3c00083cd0032 0xdac1bc840a804f 0x27429986950d26 0x18b40ed826b03de) (w 0x25744b1871b0cce 0x9c1db801312b2 0x3c1e680190002 0x37442e087888003)) (q (w 0x17c08e82bd1f3a 0xbc082810b019a 0x6c3cc811302aa 0xfc4787801380da) (w 0xfc400980b10002 0x3ea402040138002 0x5403f8365019a 0x1ce43a788f710f2)))) (q (q (q (w 0x25644b1871b0c5a 0x400c801312aa 0xe8c4c04013801e 0xde434a869311de) (w 0x1f5c23a837b06d6 0x22439c8d330006 0x63c3918091075a 0x6435a801b0226)) (q (w 0x9aa001c00f0632 0x18b405481db003e 0x2aa4058871b0cce 0x3f41e680190f32) (w 0x4c49480010632 0x1a4c7dd401f801e 0x9ac0f785530d2a 0x199c316809d03b6))) (q (q (w 0xc4ac89630e36 0x4c3f08929003e 0x1e64000831901fa 0xf341f880190d6a) (w 0x4e45644001801e 0x2b2c51f89a71302 0x261421c4003801e 0x64333837b1b2a)) (q (w 0x26a40d289828027 0x1d7c00982671886 0x100400c86670e46 0x28403c81630006) (w 0x39dc49480c50062 0x1ac02d83cd0032 0x6c000874b0162 0x118c45b85468007))))) (q (q (q (q (w 0x2024590803f121e 0x254c091875f0cce 0x256c1db86211cee 0x6400189591296) (w 0x3c00d800100b6 0x1e6401c80568007 0x7e00d80c500e2 0xeb4090892104cd)) (q (w 0x3554109832d0662 0x256c39f868d0482 0x187c091801f12b2 0xc03880c51cee) (w 0x16c3a5806b0162 0x3c00c801b0002 0x2d5a001c0c30003 0x64346831511ae))) (q (q (w 0x25438585c0804f 0x4f40138add013e 0xaf407b84151272 0x6c0a480830d4e) (w 0x1ad481d8ad100da 0xbd2013c00f0032 0x38404586a700be 0x172407182368057)) (q (w 0x21d4060806111ba 0x24e41598c9910e2 0x334145802b03ae 0xc481d802706ca) (w 0x262c4d883b7034a 0x24a40018ad11492 0x2ec1e680190d6a 0xe007801b0142)))) (q (q (q (w 0x2c1c493857902ad 0x21e45978a41003a 0xef448488fd04ce 0x25cc6c989991be2) (w 0x28400c86b5147e 0x9e00787770036 0x37c449c8d631211 0xac1bd81a503ae)) (q (w 0xedc568898b1362 0x2840018027067e 0x6c00080190176 0x258a001c00f00f6) (w 0x28402b402782b2 0x6c3cc80270006 0xc6a001c001000e 0x2b241db8b211662))) (q (q (w 0x1d7c00c8a3f1302 0x75c2834027801e 0x742f289330dce 0x21e445c8565086e) (w 0x99c48489031306 0x1c8c00d80131be2 0x9c20080190cce 0x7c05080a300f2)) (q (w 0x187c73b812300b6 0x4e035801b0eb2 0x6479883fb04cd 0x2ac211894a803b) (w 0x741d683b7077a 0xc4009895912b6 0x39dc02d874b0246 0xf3400080070006))))))))) (q (q (q (q (q (q (w 0x14c4000c00f0036 0xc5e080008007 0x360c453805c800f 0x2cbc58e8b67188a) (w 0x1c843af886f10e2 0x6a009c0190cce 0x3c18e401f8c1e 0xfc251803c805f)) (q (w 0x176440482410872 0x64333875f0d1a 0x187c02d80bf0063 0xde41b5806b0eb2) (w 0x1d7c00c86671886 0x7c0d383bd0e46 0x6da01cc001000e 0x10e451c403d801e))) (q (q (w 0x199c01e80391482 0x16c00c83bd005e 0x187c2108001003e 0xe6003806b0eb2) (w 0x9dc49880470021 0x2c840df891710f2 0x269c5648027076e 0x6400d8a3f06aa)) (q (w 0xc2008c00f0002 0xedc00c826706d6 0xf4009865d017e 0x16c00c8743076e) (w 0x7c03587590c3e 0x40a2009c001000e 0x11341dd83b10562 0x90421c807d082e)))) (q (q (q (w 0x28e4628873f0bb2 0x199c00980fd1482 0x187c01c87230022 0x16c00c8759029e) (w 0x1c00f801b00d6 0x10e2008c00f0842 0xdec6ca8d9912ee 0x1c8c3af87771886)) (q (w 0x1102009c0190cce 0xeb41de8097023e 0x1e64028802f0026 0x3f400a801f00b6) (w 0x400380110632 0xc5c0018ab2800f 0xb40264003800e 0x3340678ccb029a))) (q (q (w 0x39dc002807100fe 0x16cc01980190d6a 0x3241a4808d0036 0x1e00080030692) (w 0xd941bd80531315 0x24e403282428023 0x21e42018c99055a 0x5340088df11212)) (q (w 0x15240858a2b1996 0x54043801d15ba 0x1ad4002809b15a2 0x1600783490032) (w 0xfcc008c3f71025 0x6451f8a41003a 0x3cc46ca4013801e 0x1ddc00c83fb07e6))))) (q (q (q (q (w 0x64008801c803f 0xbc00f80bf0023 0x1402d801300a2 0x42002c33d0f32) (w 0x2aa4093801d07e6 0xc1a48007000a 0x2f4000c00f0002 0x1ffc41780688007)) (q (w 0x40018092800b 0x1a02001c60f0036 0x159401b40078012 0xa403c807d02c6) (w 0x1ac0808759129a 0xec16687210c42 0x400c801b030a 0x4045e04011801e))) (q (q (w 0x6c00080110296 0x600087ae8023 0x2001c0030035 0x60018011000e) (w 0x8c00d40038a3a 0x2001c0030002 0x2b42000c0030a3e 0xe000800f02e6)) (q (w 0x2912003c001044d 0x943d6801701da 0x61c00587bb0d46 0x1ef403b400b80da) (w 0x2c550852700aa 0x1b42fd85dd07e2 0x2e000800f15f6 0x1c00580a10165)))) (q (q (q (w 0x4494802100de 0x9c4002400b8da2 0x13d427f891517ae 0x22742259010800b) (w 0x31c09685031a7e 0x139459180cb0d16 0xa8412b83d10e26 0x28b457987c70286)) (q (w 0x2a8431284370aca 0x262c01581d71272 0x215c02a80a50b32 0x29244b18ab30e8e) (w 0x17ec1f8800715f6 0xc00587210eee 0x2f0429880038002 0x2e28e80038006))) (q (q (w 0xe0058ff70005 0x2e03883e301e5 0x2bec4b1818b0165 0x2f0400080070006) (w 0x3fdc000800702a6 0x104c0594003800e 0xc56e8afb1566 0xdec7fa40118002)) (q (w 0x159449c83b5034a 0x262c0ab89b115f2 0x2942cc80a1001a 0x44579885700aa) (w 0x292457d8ad112c6 0x1c559800315ba 0x36368800f0002 0x32008c5b71bc5)))))) (q (q (q (q (q (w 0x360038aa10a36 0x43c03382e50105 0x2bec0e981511a32 0x2b742a48331065a) (w 0xc003800d00e2 0x145c29a40038002 0xb42003c0010006 0x2bf4333800d86f6)) (q (w 0x263c2938ac71cee 0x188409d80c701be 0x1e456a805b15c2 0x2a944b3806b018a) (w 0x4e00780010006 0x4457e8a2d1279 0x2a142938ac71cee 0x2a940098c1900be))) (q (q (w 0x16c570874b0162 0x2bdc4b38ad50006 0x1c0ca800f0002 0x149c55c40078002) (w 0x179a008c00f152e 0x2eec45c9009000a 0x242447e8903104a 0x15942038189087e)) (q (w 0x2a7c6268a950e8e 0x2a6c51c81071b32 0x442ec80c50c3e 0x3dec49480c701be) (w 0x1ac00384531cf6 0x4052002c00f0006 0x4001806b0a4e 0x149c006897e8027)))) (q (q (q (w 0x187c00280130cce 0x37c0088723018a 0x3dec49481a1018e 0x1ac00384531cf6) (w 0xbf455d40058006 0x70c045813b000a 0x39ec3a5805b0162 0x4164001800700d6)) (q (w 0xc003806b1cf6 0xab41918324800b 0x1d1c2ad8d8f10be 0x2a7c54a8daf024a) (w 0x16c54b8a991472 0xc035804d05b6 0xd940d080b5001e 0x17c041814d027e))) (q (q (w 0x43430f8929057a 0x3147bd81c30222 0x1c0358e7b08a6 0x1600280eb0006) (w 0x1d2c00290590161 0xc003806b1cf6 0x2a6408a8a9e800b 0x1d62006c00f152e)) (q (w 0xc035800500f2 0x254c2938098800b 0xc0358007000a 0x1cc73d8aa4800b) (w 0xc002800100d6 0x1c2978004800f 0x1e0008c8e800b 0x1ac0038453153d))))) (q (q (q (w 0x3e40b740078006 0xc03580b9011e 0x2a92005c0050016 0x202c03a40118002) (w 0x3b94756827100d2 0x209445c88dd02ca 0x240c482843d087e 0x31c0c484071212)) (q (w 0x25ec6cc87230c42 0x2a5c54c800d189a 0x3dec005859f1546 0x16c00386b50022) (w 0x54038800300d6 0x1e293800f000a 0x5b2005c5170005 0x4144948a2d11d2))) (q (q (w 0x1403583f11cee 0x2b54001805b15c2 0x2c57b8a85154a 0x3c0008007158e) (w 0x160008aa50a42 0x1c00281030455 0x2405740038006 0x16000800314ce)) (q (w 0x1401a86d10075 0xc0b440058006 0x1ac0018a671cf6 0x14d2001c001000a) (w 0x1403582d30002 0x1400181010006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h20 h42 h44 h64 h92 h100 h106 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722759 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,(R Z4024 u20 20),Z922,Z922⟩,(R Z1629 u64 64),Z2615⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,⟨(R u85 Z1108 85),Z4094,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2794⟩,⟨⟨Z536,Z3875,Z536,Z536⟩,Z1310,(R u42 Z2135 42),(R u121 Z2931 121)⟩,⟨⟨Z748,Z3953,Z748,Z748⟩,Z1519,Z2390,Z3183⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z4041,Z969,Z969⟩,(R u37 (R u1 Z1666 1) 37),Z2648⟩,⟨⟨Z392,Z3710,Z392,Z392⟩,⟨(R u85 Z1167 85),(R Z4111 u100 100),(R u85 Z1167 85),(R u85 Z1167 85)⟩,Z1958,Z2839⟩,⟨⟨Z558,Z3899,Z558,Z558⟩,Z1365,(R u44 Z2228 44),(R u57 Z2951 57)⟩,⟨⟨Z777,(R Z3969 u100 100),Z777,Z777⟩,Z1545,Z2418,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1034,Z4058,Z1034,Z1034⟩,Z1735,Z2682⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1218,Z4137,Z1218,Z1218⟩,Z2009,(R Z2881 u64 64)⟩,⟨⟨Z618,Z3919,Z618,Z618⟩,Z1404,(R u37 Z2296 37),(R u57 Z3011 57)⟩,⟨⟨Z808,Z3986,Z808,Z808⟩,Z1569,Z2465,Z3295⟩⟩,⟨⟨⟨Z175,Z3575,Z175,Z175⟩,⟨(R u85 Z1069 85),Z4075,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z499,Z3832,Z499,Z499⟩,⟨(R u57 Z1245 57),Z4153,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2057,Z2910⟩,⟨⟨Z678,Z3936,Z678,Z678⟩,(R u85 Z1490 85),Z2345,(R u57 Z3111 57)⟩,⟨⟨Z830,Z4007,Z830,Z830⟩,Z1596,Z2545,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z4028 u20 20),Z926,Z926⟩,Z1634,Z2619⟩,⟨⟨Z305,Z3653,Z305,Z305⟩,⟨(R u85 Z1112 85),Z4098,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1908 37),Z2804⟩,⟨⟨Z543,Z3879,Z543,Z543⟩,Z1314,(R u44 Z2175 44),(R u121 Z2939 121)⟩,⟨⟨Z760,Z3957,Z760,Z760⟩,Z1530,Z2398,Z3203⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z4045,Z980,Z980⟩,(R u101 (R u65 Z1692 65) 101),Z2653⟩,⟨⟨Z403,Z3752,Z403,Z403⟩,⟨(R u85 Z1171 85),Z4125,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1969 37),Z2849⟩,⟨⟨(R u44 Z572 44),Z3905,(R u44 Z572 44),(R u44 Z572 44)⟩,Z1381,(R u44 (R u42 Z2235 42) 44),(R u57 Z2955 57)⟩,⟨⟨Z785,Z3974,Z785,Z785⟩,Z1550,Z2426,Z3246⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),Z4062,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R (R Z1762 u100 100) u106 106),Z2691⟩,⟨⟨Z465,Z3792,Z465,Z465⟩,⟨Z1222,Z4141,Z1222,Z1222⟩,Z2023,(R Z2885 u64 64)⟩,⟨⟨(R Z643 u5 5),Z3923,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1413,(R u101 Z2311 101),(R u57 Z3015 57)⟩,⟨⟨Z813,Z3991,Z813,Z813⟩,Z1580,Z2477,Z3299⟩⟩,⟨⟨⟨Z184,Z3594,Z184,Z184⟩,⟨(R u21 Z1077 21),(R Z4079 u100 100),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u44 Z1829 44),Z2765⟩,⟨⟨(R Z510 u106 106),Z3841,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u121 Z1268 121),Z4157,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 (R u42 Z2070 42) 57),(R u57 Z2918 57)⟩,⟨⟨Z702,Z3940,Z702,Z702⟩,Z1503,Z2358,(R u121 Z3132 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4011,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1600,Z2565,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R Z4032 u20 20),Z934,Z934⟩,Z1646,Z2630⟩,⟨⟨Z333,Z3663,Z333,Z333⟩,⟨(R u21 Z1133 21),Z4102,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1932 101),Z2813⟩,⟨⟨Z547,Z3883,Z547,Z547⟩,(R Z1337 u92 92),(R (R Z2219 u108 108) u123 123),(R u121 Z2943 121)⟩,⟨⟨Z767,Z3961,Z767,Z767⟩,Z1537,Z2409,Z3207⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z988,Z4049,Z988,Z988⟩,Z1712,Z2661⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,Z4129,Z1197,Z1197⟩,(R u101 Z1986 101),Z2856⟩,⟨⟨Z596,Z3910,Z596,Z596⟩,(R (R Z1391 u92 92) u123 123),(R u44 (R u42 Z2239 42) 44),(R u121 Z2976 121)⟩,⟨⟨Z793,Z3978,Z793,Z793⟩,Z1557,Z2434,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4066,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1782,(R Z2699 u100 100)⟩,⟨⟨Z476,Z3817,Z476,Z476⟩,⟨Z1227,Z4145,Z1227,Z1227⟩,Z2030,Z2897⟩,⟨⟨Z648,Z3927,Z648,Z648⟩,Z1470,(R u42 Z2330 42),Z3089⟩,⟨⟨Z818,Z3998,Z818,Z818⟩,Z1585,Z2485,Z3303⟩⟩,⟨⟨⟨Z261,Z3615,Z261,Z261⟩,⟨(R u21 Z1082 21),Z4085,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u101 Z1890 101),Z2770⟩,⟨⟨Z520,Z3860,Z520,Z520⟩,⟨(R u121 Z1280 121),Z4161,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨Z718,Z3944,Z718,Z718⟩,Z1511,Z2371,(R u121 Z3144 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4015,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1606,Z2589,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3445,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z957 u20 20),Z4036,(R Z957 u20 20),(R Z957 u20 20)⟩,(R Z1655 u92 92),(R Z2644 u123 123)⟩,⟨⟨(R Z347 u69 69),Z3670,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1157 85),(R Z4107 u100 100),(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1937 101),Z2824⟩,⟨⟨Z554,Z3895,Z554,Z554⟩,Z1341,(R u44 (R u42 Z2224 42) 44),(R u57 Z2947 57)⟩,⟨⟨Z773,Z3965,Z773,Z773⟩,Z1541,Z2414,Z3211⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,(R Z4053 u100 100),Z1022,Z1022⟩,(R u42 Z1727 42),Z2675⟩,⟨⟨(R u65 Z437 65),Z3778,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1214,Z4133,Z1214,Z1214⟩,(R u101 Z1996 101),Z2866⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3915,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1397,(R u44 Z2243 44),(R u57 Z3000 57)⟩,⟨⟨Z804,(R Z3982 u20 20),Z804,Z804⟩,Z1561,(R u44 Z2442 44),Z3291⟩⟩,⟨⟨⟨Z141,Z3569,Z141,Z141⟩,⟨(R u85 Z1064 85),Z4071,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1809,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z488,Z3827,Z488,Z488⟩,⟨Z1232,Z4149,Z1232,Z1232⟩,Z2046,Z2906⟩,⟨⟨(R Z668 u69 69),Z3932,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1482 85),(R u42 Z2340 42),(R (R (R Z3102 u92 92) u108 108) u123 123)⟩,⟨⟨Z822,Z4002,Z822,Z822⟩,Z1589,(R u57 Z2490 57),Z3307⟩⟩,⟨⟨⟨Z285,Z3619,Z285,Z285⟩,⟨(R u85 Z1103 85),Z4089,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1895 101),Z2790⟩,⟨⟨Z529,Z3866,Z529,Z529⟩,⟨Z1291,Z4165,Z1291,Z1291⟩,(R u42 Z2122 42),(R u57 Z2926 57)⟩,⟨⟨Z724,Z3948,Z724,Z724⟩,Z1515,Z2382,(R Z3179 u64 64)⟩,⟨⟨(R Z904 u20 20),(R Z4019 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,Z1614,Z2593,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z923,(R Z4025 u20 20),Z923,Z923⟩,(R Z1630 u64 64),Z2616⟩,⟨⟨(R Z296 u69 69),Z3645,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1109 85),Z4095,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1905,Z2795⟩,⟨⟨Z539,Z3876,Z539,Z539⟩,Z1311,(R u42 Z2142 42),(R u121 Z2932 121)⟩,⟨⟨Z749,Z3954,Z749,Z749⟩,Z1520,Z2391,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,Z4042,Z970,Z970⟩,(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z398,Z3713,Z398,Z398⟩,⟨(R u85 Z1168 85),(R Z4112 u100 100),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1959 37),Z2840⟩,⟨⟨Z559,(R Z3900 u20 20),Z559,Z559⟩,Z1366,(R u44 Z2230 44),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z779,Z3971,Z779,Z779⟩,Z1546,Z2420,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1036 u92 92),Z4059,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1757,Z2684⟩,⟨⟨(R u65 Z449 65),Z3786,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1219,Z4138,Z1219,Z1219⟩,Z2011,Z2882⟩,⟨⟨Z619,Z3920,Z619,Z619⟩,Z1406,Z2299,(R u57 Z3012 57)⟩,⟨⟨Z809,Z3987,Z809,Z809⟩,Z1571,Z2469,Z3296⟩⟩,⟨⟨⟨Z178,Z3577,Z178,Z178⟩,⟨(R u85 Z1073 85),Z4076,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1819,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z502,Z3833,Z502,Z502⟩,⟨(R u57 Z1248 57),Z4154,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2060 u100 100),Z2911⟩,⟨⟨Z694,Z3937,Z694,Z694⟩,Z1496,(R u42 Z2346 42),(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4008,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1597,Z2551,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R Z4029 u20 20),Z927,Z927⟩,Z1640,Z2620⟩,⟨⟨Z308,Z3656,Z308,Z308⟩,⟨Z1129,Z4099,Z1129,Z1129⟩,(R u37 Z1910 37),Z2806⟩,⟨⟨Z544,Z3880,Z544,Z544⟩,Z1331,Z2211,(R u121 Z2940 121)⟩,⟨⟨Z761,Z3958,Z761,Z761⟩,Z1532,Z2401,Z3204⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,Z4046,Z981,Z981⟩,(R u101 (R u65 Z1698 65) 101),Z2655⟩,⟨⟨Z404,Z3756,Z404,Z404⟩,⟨Z1180,Z4126,Z1180,Z1180⟩,(R u37 Z1970 37),Z2850⟩,⟨⟨Z586,(R Z3906 u100 100),Z586,Z586⟩,Z1384,(R u44 (R u42 Z2236 42) 44),(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z787,Z3975,Z787,Z787⟩,Z1551,Z2427,Z3247⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u92 92),Z4063,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1765,(R Z2694 u100 100)⟩,⟨⟨(R u42 Z469 42),Z3797,(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1223,Z4142,Z1223,Z1223⟩,Z2025,Z2888⟩,⟨⟨(R Z644 u5 5),Z3924,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1447,(R u101 Z2317 101),Z3052⟩,⟨⟨Z814,(R Z3993 u100 100),Z814,Z814⟩,Z1582,(R Z2482 u108 108),Z3300⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3596,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u21 Z1078 21),(R Z4080 u100 100),(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1841,Z2766⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨(R u121 Z1271 121),Z4158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u42 Z2074 42) 57),(R u57 Z2919 57)⟩,⟨⟨Z711,Z3941,Z711,Z711⟩,Z1504,Z2359,(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4012,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1601,Z2566,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z4033 u20 20),Z936,Z936⟩,Z1647,Z2639⟩,⟨⟨Z334,Z3665,Z334,Z334⟩,⟨(R u21 Z1140 21),(R Z4104 u100 100),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1933 101),Z2814⟩,⟨⟨Z548,Z3884,Z548,Z548⟩,(R Z1338 u92 92),(R (R Z2220 u108 108) u123 123),(R u121 Z2944 121)⟩,⟨⟨Z769,Z3962,Z769,Z769⟩,Z1538,Z2411,Z3208⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z4050,Z1016,Z1016⟩,(R u42 Z1723 42),Z2664⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1202,Z4130,Z1202,Z1202⟩,(R u101 Z1987 101),Z2858⟩,⟨⟨Z602,Z3911,Z602,Z602⟩,(R (R Z1392 u92 92) u123 123),(R u44 Z2240 44),(R u121 Z2977 121)⟩,⟨⟨Z794,Z3979,Z794,Z794⟩,Z1558,Z2435,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1060 85),(R Z4067 u100 100),(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1785,Z2700⟩,⟨⟨(R u42 Z478 42),Z3820,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1228,Z4146,Z1228,Z1228⟩,Z2031,Z2901⟩,⟨⟨Z651,(R Z3928 u100 100),Z651,Z651⟩,(R u85 Z1475 85),(R u42 Z2335 42),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z819,Z3999,Z819,Z819⟩,Z1586,(R Z2486 u108 108),Z3304⟩⟩,⟨⟨⟨Z262,Z3616,Z262,Z262⟩,⟨(R u21 Z1083 21),Z4086,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1891 101),Z2771⟩,⟨⟨Z522,Z3861,Z522,Z522⟩,⟨Z1282,Z4162,Z1282,Z1282⟩,(R u44 (R u42 Z2118 42) 44),(R u57 Z2923 57)⟩,⟨⟨Z719,Z3945,Z719,Z719⟩,Z1512,Z2375,(R u121 Z3150 121)⟩,⟨⟨Z883,Z4016,Z883,Z883⟩,Z1607,Z2590,Z3322⟩⟩⟩,⟨⟨⟨⟨Z35,Z3446,Z35,Z35⟩,⟨(R Z959 u20 20),Z4037,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1657 u92 92),(R Z2645 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3689,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1158 85),(R Z4108 u100 100),(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u101 Z1939 101),Z2829⟩,⟨⟨Z555,Z3896,Z555,Z555⟩,Z1362,(R u44 (R u42 Z2225 42) 44),(R u57 Z2948 57)⟩,⟨⟨Z774,Z3966,Z774,Z774⟩,Z1542,Z2415,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z4055,Z1025,Z1025⟩,Z1728,Z2677⟩,⟨⟨(R u65 Z440 65),Z3780,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,Z4134,Z1215,Z1215⟩,(R u101 Z1997 101),Z2869⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3916,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1398,Z2276,(R u57 Z3001 57)⟩,⟨⟨Z805,Z3983,Z805,Z805⟩,Z1562,(R u44 Z2446 44),Z3292⟩⟩,⟨⟨⟨Z154,Z3570,Z154,Z154⟩,⟨(R u85 Z1065 85),Z4072,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1810,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z491,Z3828,Z491,Z491⟩,⟨Z1235,Z4150,Z1235,Z1235⟩,Z2051,Z2907⟩,⟨⟨(R Z669 u69 69),Z3933,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1484 85),(R u42 Z2341 42),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z823,Z4003,Z823,Z823⟩,Z1591,(R u121 Z2516 121),Z3308⟩⟩,⟨⟨⟨Z287,Z3620,Z287,Z287⟩,⟨(R u85 Z1104 85),Z4090,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1896 101),Z2791⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨Z1299,Z4166,Z1299,Z1299⟩,(R u44 (R u42 Z2128 42) 44),(R u57 Z2927 57)⟩,⟨⟨Z728,(R Z3949 u100 100),Z728,Z728⟩,Z1516,Z2385,(R Z3180 u64 64)⟩,⟨⟨(R Z906 u20 20),(R Z4020 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1617,Z2594,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,(R Z4026 u20 20),Z924,Z924⟩,(R Z1631 u64 64),Z2617⟩,⟨⟨(R Z297 u69 69),Z3649,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1110 85),Z4096,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1906 37),Z2802⟩,⟨⟨Z541,Z3877,Z541,Z541⟩,Z1312,Z2170,(R u121 Z2933 121)⟩,⟨⟨Z751,Z3955,Z751,Z751⟩,Z1527,Z2392,Z3199⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z971,Z4043,Z971,Z971⟩,(R u37 (R u1 Z1677 1) 37),Z2650⟩,⟨⟨Z400,Z3735,Z400,Z400⟩,⟨(R u85 Z1169 85),(R Z4113 u100 100),(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u37 Z1960 37),Z2841⟩,⟨⟨Z564,Z3901,Z564,Z564⟩,Z1367,(R u44 Z2232 44),(R u57 Z2953 57)⟩,⟨⟨Z780,Z3972,Z780,Z780⟩,Z1547,Z2421,Z3237⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1037 u92 92),Z4060,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R (R Z1759 u100 100) u106 106),Z2686⟩,⟨⟨Z455,Z3787,Z455,Z455⟩,⟨Z1220,Z4139,Z1220,Z1220⟩,Z2017,(R Z2883 u64 64)⟩,⟨⟨Z621,Z3921,Z621,Z621⟩,Z1407,(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨⟨Z810,Z3988,Z810,Z810⟩,Z1572,Z2470,Z3297⟩⟩,⟨⟨⟨Z179,Z3579,Z179,Z179⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4077,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u44 Z1820 44),Z2753⟩,⟨⟨(R Z507 u106 106),Z3835,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u57 Z1251 57),Z4155,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2064,(R u57 Z2915 57)⟩,⟨⟨Z697,Z3938,Z697,Z697⟩,Z1500,(R u42 Z2348 42),(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4009,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1598,Z2562,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3405,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4030 u20 20),Z929,Z929⟩,Z1641,Z2626⟩,⟨⟨Z309,Z3660,Z309,Z309⟩,⟨(R u21 Z1130 21),Z4100,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1912 37),Z2811⟩,⟨⟨Z545,Z3881,Z545,Z545⟩,(R Z1335 u92 92),Z2214,(R u121 Z2941 121)⟩,⟨⟨Z762,Z3959,Z762,Z762⟩,Z1533,Z2402,Z3205⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z4047,Z982,Z982⟩,(R u101 (R u65 Z1703 65) 101),Z2658⟩,⟨⟨Z405,Z3758,Z405,Z405⟩,⟨Z1182,Z4127,Z1182,Z1182⟩,(R u37 Z1972 37),Z2852⟩,⟨⟨Z592,Z3908,Z592,Z592⟩,(R (R Z1389 u92 92) u123 123),(R u44 (R u42 Z2237 42) 44),(R u121 Z2973 121)⟩,⟨⟨Z789,Z3976,Z789,Z789⟩,Z1553,Z2430,Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3530,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u92 92),Z4064,(R Z1041 u92 92),(R Z1041 u92 92)⟩,Z1771,(R Z2696 u100 100)⟩,⟨⟨Z471,Z3799,Z471,Z471⟩,⟨Z1225,Z4143,Z1225,Z1225⟩,Z2028,Z2892⟩,⟨⟨Z645,Z3925,Z645,Z645⟩,(R u21 Z1449 21),Z2325,(R u44 Z3072 44)⟩,⟨⟨Z815,(R Z3994 u100 100),Z815,Z815⟩,Z1583,(R Z2483 u108 108),Z3301⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3613,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u21 Z1080 21),Z4083,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2767⟩,⟨⟨Z515,Z3858,Z515,Z515⟩,⟨(R u121 Z1274 121),Z4159,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2102 121),(R u57 Z2920 57)⟩,⟨⟨Z715,Z3942,Z715,Z715⟩,Z1506,Z2369,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4013,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1603,Z2567,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3428,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z4034,Z954,Z954⟩,Z1648,(R Z2641 u123 123)⟩,⟨⟨Z335,Z3666,Z335,Z335⟩,⟨(R u21 Z1142 21),(R Z4105 u100 100),(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1934 101),Z2815⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,Z1339,(R (R Z2221 u108 108) u123 123),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z771,(R Z3963 u20 20),Z771,Z771⟩,Z1539,Z2412,Z3209⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨Z1019,Z4051,Z1019,Z1019⟩,Z1724,(R Z2672 u20 20)⟩,⟨⟨Z429,Z3775,Z429,Z429⟩,⟨(R Z1205 u20 20),Z4131,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u101 Z1988 101),Z2859⟩,⟨⟨(R Z612 u92 92),Z3913,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1393 u123 123),(R u44 Z2241 44),(R u121 Z2979 121)⟩,⟨⟨Z796,Z3980,Z796,Z796⟩,Z1559,(R u44 Z2436 44),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1061 85),Z4069,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1787,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u42 Z479 42),Z3823,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1229,Z4147,Z1229,Z1229⟩,Z2033,Z2903⟩,⟨⟨Z654,Z3930,Z654,Z654⟩,(R u85 Z1478 85),(R u42 Z2336 42),(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z820,Z4000,Z820,Z820⟩,Z1587,(R Z2487 u108 108),Z3305⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3617,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1085 21),Z4087,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1892 101),Z2776⟩,⟨⟨Z524,Z3862,Z524,Z524⟩,⟨Z1288,Z4163,Z1288,Z1288⟩,(R u44 (R u42 Z2119 42) 44),(R u57 Z2924 57)⟩,⟨⟨Z720,Z3946,Z720,Z720⟩,Z1513,(R Z2376 u106 106),Z3155⟩,⟨⟨Z901,(R Z4017 u20 20),Z901,Z901⟩,Z1608,Z2591,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,(R Z4038 u100 100),Z967,Z967⟩,(R Z1658 u92 92),(R Z2646 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3707,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1159 85),(R Z4109 u100 100),(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1941 101),Z2837⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,Z1363,(R u44 (R u42 Z2226 42) 44),(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z775,Z3967,Z775,Z775⟩,Z1543,Z2416,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1028,Z4056,Z1028,Z1028⟩,(R u42 Z1729 42),Z2678⟩,⟨⟨(R u65 Z441 65),Z3782,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1216,Z4135,Z1216,Z1216⟩,(R u101 Z1998 101),Z2875⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3917,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1400,(R u37 Z2278 37),(R u57 Z3003 57)⟩,⟨⟨Z806,Z3984,Z806,Z806⟩,Z1563,(R u44 Z2448 44),Z3293⟩⟩,⟨⟨⟨Z172,Z3572,Z172,Z172⟩,⟨(R u85 Z1066 85),Z4073,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z3829,Z496,Z496⟩,⟨(R u57 Z1239 57),Z4151,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2052,Z2908⟩,⟨⟨(R Z670 u69 69),Z3934,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1487 85),(R u42 Z2342 42),Z3105⟩,⟨⟨Z824,Z4004,Z824,Z824⟩,Z1592,Z2537,Z3309⟩⟩,⟨⟨⟨Z288,Z3632,Z288,Z288⟩,⟨(R u85 Z1106 85),Z4092,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1898 101),Z2792⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,⟨Z1302,Z4167,Z1302,Z1302⟩,(R u44 (R u42 Z2130 42) 44),(R u57 Z2928 57)⟩,⟨⟨Z731,Z3951,Z731,Z731⟩,Z1517,Z2388,(R Z3181 u64 64)⟩,⟨⟨Z920,(R Z4021 u20 20),Z920,Z920⟩,Z1627,Z2601,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,(R Z4027 u20 20),Z925,Z925⟩,(R Z1632 u64 64),Z2618⟩,⟨⟨(R Z298 u69 69),Z3652,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1111 85),Z4097,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1907 37),Z2803⟩,⟨⟨Z542,Z3878,Z542,Z542⟩,Z1313,(R u44 Z2171 44),(R u121 Z2934 121)⟩,⟨⟨Z756,Z3956,Z756,Z756⟩,Z1529,Z2394,Z3200⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z972,Z4044,Z972,Z972⟩,(R u37 (R u1 Z1678 1) 37),Z2652⟩,⟨⟨Z401,Z3746,Z401,Z401⟩,⟨(R u85 Z1170 85),Z4124,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1961 37),Z2842⟩,⟨⟨Z565,Z3902,Z565,Z565⟩,Z1378,(R u44 (R u42 Z2234 42) 44),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z783,Z3973,Z783,Z783⟩,Z1548,Z2425,Z3245⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z4061,Z1038,Z1038⟩,(R (R Z1760 u100 100) u106 106),Z2688⟩,⟨⟨Z459,Z3789,Z459,Z459⟩,⟨Z1221,Z4140,Z1221,Z1221⟩,Z2019,(R Z2884 u64 64)⟩,⟨⟨Z622,(R Z3922 u20 20),Z622,Z622⟩,Z1410,(R u101 Z2310 101),(R u57 Z3014 57)⟩,⟨⟨Z812,Z3990,Z812,Z812⟩,Z1573,Z2471,Z3298⟩⟩,⟨⟨⟨Z181,Z3591,Z181,Z181⟩,⟨Z1076,Z4078,Z1076,Z1076⟩,(R u44 Z1823 44),Z2764⟩,⟨⟨(R Z509 u106 106),Z3837,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u121 Z1265 121),Z4156,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 (R u42 Z2067 42) 57),(R u57 Z2916 57)⟩,⟨⟨Z700,Z3939,Z700,Z700⟩,Z1501,Z2353,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4010,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1599,Z2563,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R Z4031 u20 20),Z932,Z932⟩,Z1642,Z2627⟩,⟨⟨Z331,Z3661,Z331,Z331⟩,⟨(R u21 Z1131 21),Z4101,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1913 37),Z2812⟩,⟨⟨Z546,Z3882,Z546,Z546⟩,(R Z1336 u92 92),(R (R Z2217 u108 108) u123 123),(R u121 Z2942 121)⟩,⟨⟨Z764,Z3960,Z764,Z764⟩,Z1536,Z2404,Z3206⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z985,Z4048,Z985,Z985⟩,(R u101 (R u65 Z1704 65) 101),Z2659⟩,⟨⟨Z406,Z3759,Z406,Z406⟩,⟨Z1191,Z4128,Z1191,Z1191⟩,(R u101 Z1985 101),Z2855⟩,⟨⟨Z593,Z3909,Z593,Z593⟩,(R (R Z1390 u92 92) u123 123),(R u44 (R u42 Z2238 42) 44),(R u121 Z2974 121)⟩,⟨⟨Z791,Z3977,Z791,Z791⟩,Z1554,Z2432,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),Z4065,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1773,(R Z2698 u100 100)⟩,⟨⟨(R u42 Z475 42),Z3816,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1226,Z4144,Z1226,Z1226⟩,Z2029,Z2894⟩,⟨⟨Z647,Z3926,Z647,Z647⟩,(R u21 Z1467 21),Z2329,(R Z3074 u64 64)⟩,⟨⟨Z816,Z3997,Z816,Z816⟩,Z1584,(R Z2484 u108 108),Z3302⟩⟩,⟨⟨⟨Z258,Z3614,Z258,Z258⟩,⟨(R u21 Z1081 21),Z4084,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1889 101),Z2768⟩,⟨⟨Z518,Z3859,Z518,Z518⟩,⟨(R u121 Z1277 121),Z4160,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2106 121),(R u57 Z2921 57)⟩,⟨⟨Z717,(R Z3943 u20 20),Z717,Z717⟩,Z1507,Z2370,(R u121 Z3143 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4014,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1605,Z2588,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z4035,Z956,Z956⟩,(R Z1654 u92 92),(R Z2642 u123 123)⟩,⟨⟨Z344,Z3668,Z344,Z344⟩,⟨(R u85 Z1156 85),(R Z4106 u100 100),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1936 101),Z2823⟩,⟨⟨Z551,Z3886,Z551,Z551⟩,(R Z1340 u92 92),(R Z2222 u123 123),Z2946⟩,⟨⟨Z772,Z3964,Z772,Z772⟩,Z1540,Z2413,Z3210⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z1021,Z4052,Z1021,Z1021⟩,(R u42 Z1726 42),Z2674⟩,⟨⟨(R u65 Z434 65),Z3776,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1213,Z4132,Z1213,Z1213⟩,(R u101 Z1995 101),Z2863⟩,⟨⟨(R Z613 u108 108),Z3914,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1395,(R u44 Z2242 44),(R u121 Z2981 121)⟩,⟨⟨Z797,(R Z3981 u20 20),Z797,Z797⟩,Z1560,Z2437,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z139,Z3568,Z139,Z139⟩,⟨(R u85 Z1062 85),Z4070,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1808,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z486,Z3826,Z486,Z486⟩,⟨Z1230,Z4148,Z1230,Z1230⟩,Z2045,Z2904⟩,⟨⟨(R Z665 u69 69),Z3931,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1481 85),Z2339,(R (R (R Z3101 u92 92) u108 108) u123 123)⟩,⟨⟨Z821,Z4001,Z821,Z821⟩,Z1588,Z2488,Z3306⟩⟩,⟨⟨⟨Z284,Z3618,Z284,Z284⟩,⟨Z1102,Z4088,Z1102,Z1102⟩,(R u101 Z1894 101),Z2778⟩,⟨⟨Z528,Z3864,Z528,Z528⟩,⟨Z1290,Z4164,Z1290,Z1290⟩,(R u44 (R u42 Z2121 42) 44),(R u57 Z2925 57)⟩,⟨⟨Z723,Z3947,Z723,Z723⟩,Z1514,(R Z2380 u106 106),Z3158⟩,⟨⟨Z903,(R Z4018 u20 20),Z903,Z903⟩,Z1611,Z2592,Z3325⟩⟩⟩,⟨⟨⟨⟨Z61,Z3452,Z61,Z61⟩,⟨Z968,Z4040,Z968,Z968⟩,Z1659,Z2647⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨(R u85 Z1166 85),(R Z4110 u100 100),(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z1957,Z2838⟩,⟨⟨Z557,Z3898,Z557,Z557⟩,Z1364,(R u44 (R u42 Z2227 42) 44),(R u57 Z2950 57)⟩,⟨⟨Z776,Z3968,Z776,Z776⟩,Z1544,Z2417,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,Z4057,Z1031,Z1031⟩,(R u42 Z1732 42),Z2680⟩,⟨⟨(R u65 Z443 65),Z3783,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1217,Z4136,Z1217,Z1217⟩,(R u101 Z2000 101),(R Z2880 u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3918,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1401,(R u37 Z2290 37),(R u57 Z3010 57)⟩,⟨⟨Z807,Z3985,Z807,Z807⟩,Z1566,(R Z2459 u64 64),Z3294⟩⟩,⟨⟨⟨Z173,Z3574,Z173,Z173⟩,⟨(R u85 Z1068 85),Z4074,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z3830,Z497,Z497⟩,⟨(R u57 Z1242 57),Z4152,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2053,Z2909⟩,⟨⟨Z671,Z3935,Z671,Z671⟩,(R u85 Z1488 85),Z2343,(R u57 Z3106 57)⟩,⟨⟨Z827,Z4006,Z827,Z827⟩,Z1595,Z2541,Z3310⟩⟩,⟨⟨⟨Z289,Z3642,Z289,Z289⟩,⟨(R u85 Z1107 85),Z4093,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1901 101),Z2793⟩,⟨⟨Z534,Z3874,Z534,Z534⟩,Z1309,(R u44 (R u42 Z2132 42) 44),(R u57 Z2929 57)⟩,⟨⟨Z747,Z3952,Z747,Z747⟩,Z1518,Z2389,(R Z3182 u64 64)⟩,⟨⟨Z921,(R (R Z4022 u20 20) u100 100),Z921,Z921⟩,(R Z1628 u64 64),Z2613,Z3330⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
