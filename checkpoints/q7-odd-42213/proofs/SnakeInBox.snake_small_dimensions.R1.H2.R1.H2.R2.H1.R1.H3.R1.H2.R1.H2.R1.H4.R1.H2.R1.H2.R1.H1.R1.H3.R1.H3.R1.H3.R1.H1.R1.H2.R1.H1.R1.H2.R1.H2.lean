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
private def s2714857 : Store4 := (node (node (node (node (node (lf 155653) (lf 93091568007182266614972436) (lf 62129722662957) (lf 131951865233436)) (node (lf 10403111059) (lf 69823350956079) (lf 8121032761) (lf 589891)) (node (lf 52229017165851) (lf 7449731143) (lf 3178789) (lf 52229017165851)) (node (lf 127005338443943) (lf 69825364451359) (lf 3211631) (lf 127005338443943))) (node (node (lf 11074084997) (lf 35737953558581) (lf 69826438291503) (lf 139648580960286)) (node (lf 702645114753925252) (lf 35738221944865) (lf 140754468831452) (lf 17046683720)) (node (lf 35736342749209) (lf 132506252353681) (lf 3391797) (lf 35736342749209)) (node (lf 3288703013) (lf 123710025113761) (lf 3187075) (lf 3288703013))) (node (node (lf 84122371432583) (lf 33539064504349) (lf 9445818463007429755056) (lf 105565196386356)) (node (lf 100615985488007) (lf 6778560517) (lf 141304224686305) (lf 138553766936676)) (node (lf 123708011454623) (lf 712729) (lf 3506497) (lf 123708011454623)) (node (lf 12819226791) (lf 61029942616103) (lf 86871082516496) (lf 12819226791))) (node (node (lf 96217938927759) (lf 139100906021045) (lf 1024117) (lf 117659958689846)) (node (lf 87421711769747) (lf 1794255) (lf 3350935) (lf 87421711769747)) (node (lf 55528894275589) (lf 6241869853) (lf 3490145) (lf 55528894275589)) (node (lf 106114751766697) (lf 13282196226605860044872) (lf 10201137176) (lf 106114751766697)))) (node (node (node (lf 1335429) (lf 103366241058964) (lf 68726792429613) (lf 10940039198)) (node (lf 3556941843) (lf 69823216672815) (lf 8389615707) (lf 15033983072)) (node (lf 88521357615255) (lf 14027448463) (lf 3309861) (lf 88521357615255)) (node (lf 128104447385737) (lf 123710025195735) (lf 3457393) (lf 128104447385737))) (node (node (lf 13221666949) (lf 66524279136281) (lf 1974385) (lf 1335368)) (node (lf 30238650327047) (lf 11806208975238511067168) (lf 1153060608667254972) (lf 14362173526)) (node (lf 35736342732817) (lf 679955) (lf 3359031) (lf 35736342732817)) (node (lf 12685025453) (lf 1153045214564843680) (lf 3416479) (lf 12685025453))) (node (node (lf 92918464454789) (lf 35738221977629) (lf 958515) (lf 117659824472116)) (node (lf 1253401) (lf 56630687899719) (lf 141303956250817) (lf 139653412798566)) (node (lf 123705863938193) (lf 794697) (lf 3244363) (lf 123705863938193)) (node (lf 8781505959783715618958) (lf 1071984270166769830) (lf 9664266256) (lf 8781505959783715618958))) (node (node (lf 1187857) (lf 139101174472877) (lf 958517) (lf 12214689846)) (node (lf 837756402579759250) (lf 6241787981) (lf 3383707) (lf 837756402579759250)) (node (lf 125906229469349) (lf 8389369885) (lf 3424613) (lf 125906229469349)) (node (lf 106114751733905) (lf 136905372803301) (lf 10201423896) (lf 106114751733905)))) (node (node (node (lf 1597575) (lf 103366241058964) (lf 8855504637150434525356) (lf 13087522846)) (node (lf 3556941829) (lf 106115691372719) (lf 2072701) (lf 15033172040)) (node (lf 7010483411371519295630) (lf 62127843418185) (lf 3162411) (lf 7010483411371519295630)) (node (lf 1044928033423917192) (lf 123710025162911) (lf 3391859) (lf 1044928033423917192))) (node (node (lf 2617434119) (lf 94905178124558541550665754) (lf 111225344864161882050265136) (lf 16643981347)) (node (lf 118207768879251) (lf 581699) (lf 1720444884831944766) (lf 138552827412566)) (node (lf 53330676293649) (lf 12544308438262308438036) (lf 3522871) (lf 53330676293649)) (node (lf 15906349229) (lf 107598678076773038304280644) (lf 3359103) (lf 15906349229))) (node (node (lf 24740957921293) (lf 68723839311901) (lf 811091) (lf 12080472116)) (node (lf 84122707067016) (lf 127008023109831) (lf 3162371) (lf 138554572243056)) (node (lf 123708011454617) (lf 598041) (lf 3391829) (lf 123708011454617)) (node (lf 62126769446929) (lf 57731273498697) (lf 126453501706256) (lf 62126769446929))) (node (node (lf 7674638256168252850312) (lf 139100905971869) (lf 2039991) (lf 139650191573046)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3277083) (lf 85837127663781805736280084)) (node (lf 8412490009117514285188) (lf 123709890977949) (lf 3359079) (lf 8412490009117514285188)) (node (lf 3959857203) (lf 893035) (lf 98966515908636) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 11437260579666835947542) (lf 62129856897071) (lf 125354929586206)) (node (lf 86321931657349) (lf 9371810785588751548590) (lf 14020088513050138345532) (lf 1925192)) (node (lf 8191210140627843072142) (lf 123709085573265) (lf 3309867) (lf 8191210140627843072142)) (node (lf 1433773) (lf 1843297) (lf 3424633) (lf 1433773))) (node (node (lf 13355786375) (lf 1548349) (lf 132507192107217) (lf 1376328)) (node (lf 100615582834823) (lf 1630403) (lf 141304358904033) (lf 139653010145376)) (node (lf 88521357598865) (lf 122060220711062) (lf 3375425) (lf 88521357598865)) (node (lf 7449485359) (lf 130307766132901) (lf 3473791) (lf 7449485359))) (node (node (lf 112710479126669) (lf 68723570745373) (lf 8121131109) (lf 139650057355316)) (node (lf 17044376608787) (lf 1695949) (lf 3260675) (lf 17044376608787)) (node (lf 1351843) (lf 104576584825608357357961242) (lf 3391835) (lf 1351843)) (node (lf 132503030849705) (lf 66528037642341) (lf 10939990040) (lf 132503030849705))) (node (node (lf 1812111379) (lf 69823350956091) (lf 1892567) (lf 12885778496)) (node (lf 6936696433977169445004) (lf 1695823) (lf 3440925) (lf 6936696433977169445004)) (node (lf 10846928735012479320070) (lf 139103053652125) (lf 3539303) (lf 10846928735012479320070)) (node (lf 31339638464533) (lf 1958123) (lf 117658213859356) (lf 31339638464533))))) (node (node (node (node (lf 9518817198302440767492) (lf 93091568025196665124454420) (lf 68727060930637) (lf 136349911810076)) (node (lf 84672462880915) (lf 69823350956063) (lf 1693419988130267192) (lf 1597512)) (node (lf 52229017165847) (lf 7449862223) (lf 3195173) (lf 52229017165847)) (node (lf 100616656707719) (lf 69825364418591) (lf 3285391) (lf 100616656707719))) (node (node (lf 13221568645) (lf 66524279136309) (lf 110620845065368920025317422) (lf 12080930868)) (node (lf 810733704834072708) (lf 11806208975238779568176) (lf 140754468831420) (lf 123159664394326)) (node (lf 35736342749201) (lf 1080978823360118928) (lf 3424565) (lf 35736342749201)) (node (lf 4094042157) (lf 1153045214564942032) (lf 3219847) (lf 4094042157))) (node (node (lf 92918464454791) (lf 68723570860085) (lf 1007733) (lf 12080144436)) (node (lf 118208171532423) (lf 125358017388738) (lf 141304224686273) (lf 131956831289446)) (node (lf 88521223381137) (lf 8120885321) (lf 3522881) (lf 88521223381137)) (node (lf 11745419407) (lf 13208364209916567371846) (lf 10939924496) (lf 11745419407))) (node (node (lf 113810124972175) (lf 139100906021021) (lf 8389566517) (lf 123157516910646)) (node (lf 120407194837147) (lf 1794243) (lf 3416479) (lf 120407194837147)) (node (lf 10773132750418740527108) (lf 68725718605853) (lf 3514795) (lf 10773132750418740527108)) (node (lf 97318390276241) (lf 128108608659625) (lf 117657945423896) (lf 97318390276241)))) (node (node (node (lf 1597573) (lf 12617949348) (lf 110016382146554406048989228) (lf 11275583518)) (node (lf 3556974613) (lf 69823216672799) (lf 8389615675) (lf 16643981379)) (node (lf 88521357615247) (lf 13893165199) (lf 3326245) (lf 88521357615247)) (node (lf 128104984289417) (lf 123710025195679) (lf 3482023) (lf 128104984289417))) (node (node (lf 13221798021) (lf 66524816023605) (lf 62129856946225) (lf 14362001443)) (node (lf 47832447049751) (lf 1153027620231151776) (lf 2089087) (lf 15772336214)) (node (lf 53330676293661) (lf 761877) (lf 3408183) (lf 53330676293661)) (node (lf 15906250925) (lf 1153045214430625952) (lf 3441021) (lf 15906250925))) (node (node (lf 92919001325701) (lf 68723839311925) (lf 1007715) (lf 123157382692916)) (node (lf 720660063086346376) (lf 56629748359175) (lf 141303956119745) (lf 16643981419)) (node (lf 123708011454621) (lf 991329) (lf 3260747) (lf 123708011454621)) (node (lf 1450033) (lf 1908841) (lf 117657408552976) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 139101174472861) (lf 2089209) (lf 131953610063926)) (node (lf 981886983818403986) (lf 7315529805) (lf 3522835) (lf 981886983818403986)) (node (lf 99517413499013) (lf 68725718491165) (lf 3457381) (lf 99517413499013)) (node (lf 132504104607913) (lf 132506789388457) (lf 136349643374616) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 1499191) (lf 9298240007368015970476) (lf 10603790366)) (node (lf 86321931657363) (lf 106115691307167) (lf 14020088513050675347548) (lf 15301640264)) (node (lf 8191075032088930599054) (lf 62128917192781) (lf 3195179) (lf 8191075032088930599054)) (node (lf 1044931881915941000) (lf 123710025097375) (lf 3252619) (lf 1044931881915941000))) (node (node (lf 4765048839) (lf 12819341499) (lf 13577312605488510795824) (lf 16644333688)) (node (lf 87421443301511) (lf 680003) (lf 1720444884026638398) (lf 139652339056726)) (node (lf 88521357631641) (lf 1761367) (lf 3391803) (lf 88521357631641)) (node (lf 1433647) (lf 107598678076773038304280612) (lf 3383707) (lf 1433647))) (node (node (lf 42333143965709) (lf 33538661785629) (lf 679987) (lf 131953475846196)) (node (lf 87971199107208) (lf 118211393151111) (lf 3187075) (lf 138555109113976)) (node (lf 123708011454609) (lf 991257) (lf 3424597) (lf 123708011454609)) (node (lf 11216124826914795126800) (lf 66528037642343) (lf 136349106503696) (lf 11216124826914795126800))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 2089191) (lf 12885491776)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 3326235) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 139103322218701) (lf 3408231) (lf 1368103)) (node (lf 3557187603) (lf 909419) (lf 100066027552796) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 11437260579116744491030) (lf 69826572574799) (lf 131951999451166)) (node (lf 99516339658901) (lf 9371806279240076607646) (lf 114852565098911132447113276) (lf 16107044936)) (node (lf 1318945) (lf 132506252353741) (lf 3326251) (lf 1318945)) (node (lf 1532077) (lf 6510321697) (lf 3449251) (lf 1532077))) (node (node (lf 13355835527) (lf 35738222026805) (lf 141303419347121) (lf 14362673238)) (node (lf 118207768879239) (lf 55530505183301) (lf 141304224751857) (lf 126459138850916)) (node (lf 106113677910169) (lf 794711) (lf 3408193) (lf 106113677910169)) (node (lf 7449468967) (lf 129757943210180) (lf 3539327) (lf 7449468967))) (node (node (lf 112710479093893) (lf 106115557187765) (lf 991349) (lf 105565330604086)) (node (lf 32437673631771) (lf 1679555) (lf 3293443) (lf 32437673631771)) (node (lf 1368227) (lf 122060556427418) (lf 3277149) (lf 1368227)) (node (lf 106114751783057) (lf 62129454227529) (lf 98966247473176) (lf 106114751783057))) (node (node (lf 82814444134824463330082835) (lf 35738356211759) (lf 1892535) (lf 136352327729216)) (node (lf 8117288054694580748428) (lf 5436465223) (lf 3490077) (lf 8117288054694580748428)) (node (lf 10847144907794593103878) (lf 1826911) (lf 3260777) (lf 10847144907794593103878)) (node (lf 93089501971846011145191444) (lf 1941613) (lf 123155772080156) (lf 93089501971846011145191444))))) (node (node (node (node (lf 1106053) (lf 93091568025198314593222676) (lf 68727060930605) (lf 138548935098396)) (node (lf 1220629) (lf 69823216705591) (lf 17181909224) (lf 14362001475)) (node (lf 86441664369572614550798358) (lf 14027448519) (lf 3227941) (lf 86441664369572614550798358)) (node (lf 8486285992611741450374) (lf 69825364353055) (lf 3375473) (lf 8486285992611741450374))) (node (node (lf 10000375941) (lf 35737953558553) (lf 132507192058063) (lf 12215148598)) (node (lf 1237015) (lf 11806208975238779568160) (lf 140754468700348) (lf 125358687682646)) (node (lf 53330676293663) (lf 712787) (lf 3506485) (lf 53330676293663)) (node (lf 7315267629) (lf 1013431976714698912) (lf 3375485) (lf 7315267629))) (node (node (lf 92919001325703) (lf 68723570860061) (lf 958563) (lf 13087703092)) (node (lf 118209782210711) (lf 112163408068740) (lf 141304224555201) (lf 136354877866086)) (node (lf 106113677893785) (lf 5839069209) (lf 3547567) (lf 106113677893785)) (node (lf 16040452263) (lf 13208364209916567371814) (lf 98965710602256) (lf 16040452263))) (node (node (lf 113810124955783) (lf 106115557138605) (lf 958565) (lf 125356540198966)) (node (lf 120407060603027) (lf 1053962173398220994) (lf 3514795) (lf 120407060603027)) (node (lf 10773348923200854310916) (lf 8389402717) (lf 3375461) (lf 10773348923200854310916)) (node (lf 106114751766673) (lf 132506789404841) (lf 123155503644696) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 12617949332) (lf 139104396091621) (lf 98966650126366)) (node (lf 29139004465157) (lf 106115691405495) (lf 8523833435) (lf 16644595832)) (node (lf 105014166282395) (lf 1712209) (lf 3211559) (lf 105014166282395)) (node (lf 792726454291169416) (lf 123710025162959) (lf 3539313) (lf 792726454291169416))) (node (node (lf 7231862348606289805445) (lf 66524816023577) (lf 13577312605488510992464) (lf 14362632278)) (node (lf 84023517438318590189256710) (lf 1153027620231053472) (lf 1720444884832075870) (lf 131955757547606)) (node (lf 35736342700049) (lf 565269) (lf 3424567) (lf 35736342700049)) (node (lf 12684992677) (lf 6913040483) (lf 3473789) (lf 12684992677))) (node (node (lf 92919001391241) (lf 35738221912093) (lf 1007699) (lf 125356405981236)) (node (lf 720660063086346376) (lf 56630687948871) (lf 141303419248833) (lf 16644923512)) (node (lf 106113677861009) (lf 794649) (lf 3293515) (lf 106113677861009)) (node (lf 62126769446959) (lf 62129454243941) (lf 123154966773776) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 103915996946589) (lf 2040039) (lf 136351656640566)) (node (lf 981886983952621714) (lf 7315628109) (lf 3277079) (lf 981886983952621714)) (node (lf 125906229502117) (lf 105181121531399715726917660) (lf 3506533) (lf 125906229502117)) (node (lf 132503030800529) (lf 136904835899561) (lf 86871887822876) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 34638307680295) (lf 69826572574823) (lf 117658348077086)) (node (lf 99516071190675) (lf 105015911309471) (lf 14020088513050675347516) (lf 15435874376)) (node (lf 8191210140627843104918) (lf 62127843385361) (lf 3244331) (lf 8191210140627843104918)) (node (lf 385069) (lf 122609976598687) (lf 3375481) (lf 385069))) (node (node (lf 10134560903) (lf 12685107355) (lf 13577312605488242360368) (lf 17046986878)) (node (lf 100615985504407) (lf 811075) (lf 14093884496544365527102) (lf 136354475212896)) (node (lf 88521357631633) (lf 6376054855) (lf 3522875) (lf 88521357631633)) (node (lf 3288719399) (lf 107598678058756990325784612) (lf 3408255) (lf 3288719399))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 13651140117477859147826) (lf 136351522422836)) (node (lf 87971199090824) (lf 1035941177349128326) (lf 3227907) (lf 139654620758136)) (node (lf 303139) (lf 8120770585) (lf 3490133) (lf 303139)) (node (lf 106114751783081) (lf 62129454243913) (lf 85772107743256) (lf 106114751783081))) (node (node (lf 1204243) (lf 9298010295745849426076) (lf 2089175) (lf 117660629778496)) (node (lf 103914654638235) (lf 15906480325) (lf 3375389) (lf 103914654638235)) (node (lf 56628540203047) (lf 123709890863261) (lf 3424615) (lf 56628540203047)) (node (lf 3959873587) (lf 1007723) (lf 13087506460) (lf 3959873587)))) (node (node (node (lf 9463472261) (lf 12819292327) (lf 69826572574767) (lf 136350046027806)) (node (lf 99516071190661) (lf 1581121) (lf 14020088509751603462204) (lf 16643981384)) (node (lf 18144022470673) (lf 123709085556881) (lf 3244337) (lf 18144022470673)) (node (lf 1532067) (lf 12986944728738600452128) (lf 3473785) (lf 1532067))) (node (node (lf 13355901063) (lf 35738222026781) (lf 132507057660081) (lf 16644374648)) (node (lf 118209782161559) (lf 6778593349) (lf 141304224751841) (lf 131956697071716)) (node (lf 123705863954585) (lf 712777) (lf 3440961) (lf 123705863954585)) (node (lf 11879702695) (lf 129757943210148) (lf 83572547584016) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 139101174472891) (lf 8121131061) (lf 13087719478)) (node (lf 50029859676187) (lf 1794253) (lf 3318163) (lf 50029859676187)) (node (lf 1351717) (lf 1810525) (lf 3211615) (lf 1351717)) (node (lf 132504104607919) (lf 66527500738633) (lf 100065759117336) (lf 132504104607919))) (node (node (lf 10134659219) (lf 35738356211743) (lf 1761463) (lf 138551351017536)) (node (lf 8117414157133615890572) (lf 6376005711) (lf 3522845) (lf 8117414157133615890572)) (node (lf 100617059377319) (lf 69825498701915) (lf 3309929) (lf 100617059377319)) (node (lf 93091568025198314593337380) (lf 68727060930661) (lf 125354795368476) (lf 93091568025198314593337380))))) (node (node (node (node (lf 1204357) (lf 103915996881045) (lf 68726792429645) (lf 139648446742556)) (node (lf 29139004465171) (lf 69823216705567) (lf 8523849851) (lf 14362894422)) (node (lf 86441664369572614550798350) (lf 14966989007) (lf 3260709) (lf 86441664369572614550798350)) (node (lf 8486322024707295297670) (lf 105784551419033653416149022) (lf 3408241) (lf 8486322024707295297670))) (node (node (lf 11074183301) (lf 66524816023607) (lf 132507191861423) (lf 589859)) (node (lf 30238650327059) (lf 11806208975238779502624) (lf 139104060407996) (lf 126458199326806)) (node (lf 35736342732825) (lf 745555) (lf 3522869) (lf 35736342732825)) (node (lf 7315234853) (lf 1153045214564941984) (lf 3391869) (lf 7315234853))) (node (node (lf 84122371432581) (lf 35738221977645) (lf 958547) (lf 12080185396)) (node (lf 7896026205551422750854) (lf 1630279) (lf 141303956250849) (lf 138553901154406)) (node (lf 123705863938201) (lf 8120885273) (lf 3195211) (lf 123705863938201)) (node (lf 12819226767) (lf 13208364209916567142438) (lf 13087408144) (lf 12819226767))) (node (node (lf 113811198697607) (lf 139101174472885) (lf 7852564533) (lf 126456051843126)) (node (lf 120409073901723) (lf 1679437) (lf 3547567) (lf 120409073901723)) (node (lf 99517145063557) (lf 8389369933) (lf 3391845) (lf 99517145063557)) (node (lf 132504104607917) (lf 136904835915945) (lf 125354526933016) (lf 132504104607917)))) (node (node (node (lf 1335431) (lf 12148048020) (lf 139104396091597) (lf 100066161770526)) (node (lf 3557007381) (lf 106115691405471) (lf 8523833403) (lf 14362001480)) (node (lf 87421577519247) (lf 62127843434569) (lf 3227943) (lf 87421577519247)) (node (lf 8560081976655523119240) (lf 140202833862871) (lf 3359091) (lf 8560081976655523119240))) (node (node (lf 1543626759) (lf 4228358203) (lf 13577312605488510992432) (lf 15033720928)) (node (lf 100615582834835) (lf 1153027620096835744) (lf 1720444884832075838) (lf 136353804124246)) (node (lf 53330676293657) (lf 6241689621) (lf 3473719) (lf 53330676293657)) (node (lf 15906218149) (lf 1876069) (lf 3539325) (lf 15906218149))) (node (node (lf 756683911430455428) (lf 68723839311917) (lf 1007667) (lf 126455917625396)) (node (lf 87971199107220) (lf 56630687883271) (lf 9482770506747171700928) (lf 136355548954736)) (node (lf 123705863905425) (lf 991305) (lf 3342667) (lf 123705863905425)) (node (lf 62126769446957) (lf 66527500755045) (lf 125353990062096) (lf 62126769446957))) (node (node (lf 7674638256168252850316) (lf 139100905971885) (lf 2040023) (lf 138550679928886)) (node (lf 1286173) (lf 14832771277) (lf 3293463) (lf 1286173)) (node (lf 125906229436549) (lf 139103322218715) (lf 3539301) (lf 125906229436549)) (node (lf 3691421747) (lf 136905372803241) (lf 10940022812) (lf 3691421747)))) (node (node (node (lf 873787397950718084) (lf 11437260579666835947558) (lf 62129856897103) (lf 123155906297886)) (node (lf 99516339626131) (lf 105015642808479) (lf 14020088513050675216444) (lf 876616)) (node (lf 8191210140627843104910) (lf 132506252353743) (lf 3260715) (lf 8191210140627843104910)) (node (lf 10994736881380318609442) (lf 9371950412022486253726) (lf 3408249) (lf 10994736881380318609442))) (node (node (lf 11208302727) (lf 12819325083) (lf 13577312604388730732592) (lf 12080971828)) (node (lf 118208171548823) (lf 1614019) (lf 141304358969569) (lf 138553498501216)) (node (lf 123705863954589) (lf 12617996332616565440534) (lf 3350935) (lf 123705863954589)) (node (lf 4228259887) (lf 107598678076773038304034852) (lf 3441023) (lf 4228259887))) (node (node (lf 95118293082253) (lf 68723570810909) (lf 8389599349) (lf 138550545711156)) (node (lf 1269787) (lf 12175328519692063703106) (lf 3252619) (lf 1269787)) (node (lf 319523) (lf 6376104027) (lf 3424599) (lf 319523)) (node (lf 97318524493969) (lf 66527500755017) (lf 86871619387416) (lf 97318524493969))) (node (node (lf 1543675923) (lf 1564735) (lf 2089143) (lf 126456722931776)) (node (lf 86322065875085) (lf 15906611405) (lf 3391773) (lf 86322065875085)) (node (lf 56628540137479) (lf 139103322218653) (lf 3457383) (lf 56628540137479)) (node (lf 1482805) (lf 1941739) (lf 10469572636) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 104465886920854) (lf 69826438291535) (lf 138549069316126)) (node (lf 99516339626117) (lf 35738356260913) (lf 139104127525053) (lf 16912449608)) (node (lf 35736342749213) (lf 132505178579089) (lf 3375413) (lf 35736342749213)) (node (lf 1053944579064430754) (lf 141302345490641) (lf 3539321) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 68723839311931) (lf 9445818464107209818288) (lf 100067638165556)) (node (lf 100615985488019) (lf 6778626117) (lf 141304224751809) (lf 136354743648356)) (node (lf 123705863954577) (lf 991319) (lf 3473729) (lf 123705863954577)) (node (lf 12819243183) (lf 127558718357668) (lf 85771570872336) (lf 12819243183))) (node (node (lf 87420906365063) (lf 103916399665309) (lf 8389566565) (lf 12214403126)) (node (lf 10404369013426366930962) (lf 1695939) (lf 3326211) (lf 10404369013426366930962)) (node (lf 55528894341157) (lf 8389369947) (lf 3318163) (lf 55528894341157)) (node (lf 132503030849681) (lf 66528037642313) (lf 13087473688) (lf 132503030849681))) (node (node (lf 10403094675) (lf 69823350956087) (lf 2039929) (lf 139650862661696)) (node (lf 1302559) (lf 7449747535) (lf 3359007) (lf 1302559)) (node (lf 96218610196615) (lf 69825498701855) (lf 3309933) (lf 96218610196615)) (node (lf 93091568025198314593337364) (lf 62129722662989) (lf 126454307012636) (lf 93091568025198314593337364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5e08f827d0549 0x1b661a5833f0d45 0x27c0b5826d0411 0x1b6e24384b082d7) (w 0x16a42b346dd8516 0x14a236fc5870acf 0x16a42d346e18b66 0x134c28081648dc7)) (q (w 0x12ba268c00309a2 0x8d407644d3882a 0x862076c0fb01fa 0x7bc10c46e5889e) (w 0x16c2374c0ab0dcf 0x1bb62d286eb8b66 0x121c1c184970962 0x1bc637185868ddf))) (q (q (w 0x34a379c42d0926 0xa4c0cf46f5827a 0xeb41e1428f851e 0x16c42d985948527) (w 0x1be62d4853a8def 0x168c2a344f789ee 0x54409d86168a8f 0x13a42c784548df7)) (q (w 0x148e2cd852289d3 0x15422c7c5850869 0x158c2b045518b52 0x1bf637c85208ac3) (w 0x154a37fc4870959 0x121c25745538b36 0x1c0e13f84b08e03 0x1692382c5b30a71)))) (q (q (q (w 0x1b8429c47078b66 0x1c2e0f0819e8e13 0x7ea386c1eb055d 0x1aca0fdc2050892) (w 0x1612102c46b08de 0x137427744498b66 0x139627284fa89bb 0xb5c28c855f0a99)) (q (w 0x11bc34744ef832e 0x146a387c69d09f7 0x129228dc19709c2 0x16a4290471184e2) (w 0x18cc34680168e27 0x1c5620784a88d1b 0x87a138c2710419 0x1c142d8417d82fa))) (q (q (w 0x15562b185548e0b 0x158e32581510c81 0x1c5e35181510ce9 0x4ce0a381330c2d) (w 0x14f629e859b0b31 0x1c6e15487198906 0x15c238ec3910671 0x1234258471f8b66)) (q (w 0x1c8e1b983a28e43 0x16c228cc519032d 0x1c9625784498892 0xd6a388c3770e21) (w 0x184400b40e581ca 0x11f431246118c12 0x51413582ae8e4f 0x1cae38482a48e53))))) (q (q (q (q (w 0x16aa396c5230b55 0x1cb424b472f8b36 0x1cce1a4868e8e63 0x191a39ac3490d3d) (w 0x1b842d247378692 0xa941cd84968e73 0x14a42d985390b4a 0xe6e243827f042e)) (q (w 0x9fc24b8739042d 0xd2432f4529890e 0x1cee13f82168e73 0x1cae13f872b042d) (w 0xa9437cc6f90b4d 0x1cfe04c80d48e7b 0xe6a3a0c2f50825 0x7f21cdc24b08c6))) (q (q (w 0x151c2c047438e62 0x155a3a2c42305ae 0x166c29645578b36 0x164c26a452d8b6e) (w 0x984137819e8e8f 0xc3a385488e93 0x7bc0fe474785ae 0x1d3622583b28e97)) (q (w 0x8843a7c1ef042d 0x98c139819e8ea3 0x44c11b829884c7 0x138426f42738232) (w 0x6ac21d87408533 0x5a41de8193077e 0x137e22883b08877 0x124a270c0970419)))) (q (q (q (w 0x9fc3a84741890e 0x1d5624384968ea7 0x1d5e33283fd0cd5 0x7fc3acc6fd0549) (w 0x1be637c84948eb7 0x1252202c4050929 0x154c2d5442b8856 0x135c26a80028ebb)) (q (w 0x1a4c1fe869a89ab 0x191c15e864c89af 0x14c627385308ebf 0x65a273c4e70a4d) (w 0x112c1d845158a2a 0x15262a482d68a4f 0x97e136825f033d 0x832136c58b0b11))) (q (q (w 0x15407e41ad835a 0x162622784b081fb 0x169c0ff844f092d 0x20a271c4e30a42) (w 0x12c31d408381c2 0x1fe03f81128a43 0x7f22d3c27d0ea1 0xff424947598eb2)) (q (w 0xb5c2a3855c8ec3 0x15760e1806a8a8f 0xa9a3b1c0e10225 0x1124217476583a2) (w 0xc141d24767895a 0x1dae2d985648ed3 0x10ba3b6c33d0d21 0xee410547258e4a)))))) (q (q (q (q (q (w 0x128a1dcc4850946 0x1054256476f8356 0x36c06e84ee8ee3 0x16c63b585b08ee7) (w 0x15a23b5c59b0b6d 0x1c1c2b847758e5e 0xeb41fe83c5092a 0x5c4105457188be)) (q (w 0x10542b847078336 0x841074571890e 0x86a3bbc09d01aa 0x16dc29784b5089e) (w 0x15d42bb859b0b16 0x1dee36f842e8ef3 0xf123bec44b0785 0x1d7424d47798ef2))) (q (q (w 0x166c2b4475d8662 0x1dae3b585748ad3 0xaac15781e7051d 0x15de2c585768eff) (w 0xea23c0c3910751 0xe9a3c1c317071a 0x12523c2c38906e2 0x1dd424d478787fa)) (q (w 0x162c2b543b7876e 0x34c00f80ce8ad7 0x1dd60de82ac8b17 0xa3414881e7033d) (w 0x16623c4c2ab055e 0x1cbe24b85998e5e 0x8223c5c28d033d 0x10da3c6c01f0042)))) (q (q (q (w 0xeaa3c7c4930de2 0xa64001479185e2 0x3cc02887728533 0x1e3a028c11d01e2) (w 0x9dc155478f890e 0xa0c37747938472 0x5be0b7820e8ddf 0x12ca3cac30d0751)) (q (w 0x105415387978e0a 0x1e6e1d683c48f33 0x31a0d6c1ad041d 0x1e62063c007000a) (w 0x1bba3cec3830506 0x1bbe128836908c2 0xa9c2a1c5450a85 0x1e8614182a68f3f))) (q (q (w 0x10da3d1c1bd043d 0xc8403947a5862a 0xd161a2869c8f4f 0x1ea60a0828f0559) (w 0x1c9a2bac59b0ae9 0xdec1d3459b8426 0x9a412e819e8e4f 0xa443d182ac8f57)) (q (w 0x19bc12885f28f47 0x1b1c12885fe8f5b 0x9940f382ae8f5f 0x1ec6133820c84cb) (w 0xb0a15cc2b905a9 0xadc16242c3856e 0x61e0ad8186856f 0x10420c2c15b0309))))) (q (q (q (q (w 0xfdc20942c587ee 0x5c60ac817085ab 0x5e21fbc3f10815 0x55c0bd417982ae) (w 0x58e0aa816282af 0x5920bdc3f30845 0x9bc3b7416582aa 0x6760ce870684df)) (q (w 0xeda205c3cd0ae1 0x55426843b788be 0x104626d800282ab 0x1ea001c4d90005) (w 0x14440cb407b89d6 0x108e28981968827 0x8c20cbc517032d 0x14d411844d18a66))) (q (q (w 0x13662a582d68463 0xb5a26dc54d05ad 0x15641ac42d78a9e 0x11562c8845486b3) (w 0x1342275c5b309fd 0x16a41ac44d18b52 0x11562d4845486b3 0x1ea27ec54509f9)) (q (w 0x1514118407b8a8a 0x104e2d084128463 0x108a27fc5a30a05 0x164c28244238b46) (w 0x14162c9850e8a07 0x15ea283c5830a0d 0x160c001450f8b06 0x65e2c181968007)))) (q (q (q (w 0x104226cc58309b1 0x157c26d44118abe 0x142e29b850a89b7 0x5a279c53709e5) (w 0xb6c00b42df85be 0xb8e171801685b7 0x5a288c683002d 0x197400b45138d0e)) (q (w 0x14ce2ef80168a2f 0x5a29ac689002d 0x171c00b45378c8a 0x5e2fa80168a8b) (w 0xb9200ac01505c9 0x44172400b8016 0xb9631485108023 0x145a288c62d0a25))) (q (q (w 0x176429945138c4a 0x14ce31785348a2f 0x151229ac6230a6d 0x17bc00b45378b86) (w 0x10ee1f6843a802f 0x5c22a2c2830e35 0x5c610781ad0042 0x2c00880150d19)) (q (w 0x117c3c3454b8d9a 0xb140d884a48a9b 0x120c29e82a48a9f 0x1e922acc2830a7b) (w 0x193a2afc1d107fa 0x1c6a2b8c653082a 0x59c107457b83a2 0x18641ee86128b07))))))) (q (q (q (q (q (q (w 0xf641ef86928b23 0x19941ee865e8b27 0x92c12885f08b43 0x153e2a784a08b47) (w 0x16a622b84590d81 0x14d22d9c3170745 0x1e2a2e1c0b9015e 0xabc15581db03ca)) (q (w 0x171e14882ac83cb 0x76e0f287ab03b6 0x1aa0f2c30d00e5 0x82a2ecc1bf038e) (w 0x67c0ce85df804e 0xabc155826f037e 0xc9c3a3419d8f62 0x6bc16245ef8652))) (q (q (w 0x128c252820b05ee 0x676133819c835f 0x12ca17bc37d0e41 0xf0a1bec28b06fe) (w 0x1aa2fac3ad082a 0x12c202bc05f00ae 0x121c2a64619850e 0x6dc0dc84ae8c5f)) (q (w 0xfe40e28748836f 0xeb41d841c582b6 0x1916133820a87f3 0x197620481a30929) (w 0x1972293c5270929 0xce2204c4090e9a 0x12ba32ec2c706f6 0x15fc1fb4683891e)))) (q (q (q (w 0x4428843f789b6 0x136e35580150016 0x12c22bfc7970551 0x1cf43aa46878dd6) (w 0x15e2360c27f0d13 0x1be415245798a62 0x79c0ee819e8df3 0x79e0ac820a83bb)) (q (w 0x8620efc1df00dd 0x832383c5390dc2 0x101c1d845df8bbe 0x85a38dc45f0576) (w 0x1ba13dc27b02ea 0x125200ec071003a 0xcf431c406f8496 0x1cf6237863b0e43))) (q (q (w 0x1d1e20a84870de5 0x1d3620a84870ecd 0x1c961fe84870e49 0x12823b3c34f0c79) (w 0x34027476f881a 0x162c06780d30146 0x18f41a78638809f 0x1eac0ee85c68c7b)) (q (w 0xcc23c3c78904ba 0x16ac2a9856909be 0x11443ae44df893a 0x113424d475d8896) (w 0x15ac2aa85ad0662 0x121224dc3b10ada 0x1cf43b3456d8996 0x130c3c3473d8c72))))) (q (q (q (q (w 0x1d9e02380d48987 0x10409c80b301a5 0x1e2620a84b28f0f 0x3523c5c28306fe) (w 0x10b23cbc0cf006a 0x112620a87710892 0x12ba3d2c1bd0309 0x54c0ed476b8ed6)) (q (w 0xeb41e683b282a7 0x1ec6370859483b7 0x1ece0a884cb074d 0x12ba3dac04b0e7d) (w 0x1694151842b8856 0x1154274853b0b6a 0xacc0f782210496 0xad613f8487056a))) (q (q (w 0x1da23dbc34f0d01 0x16c0764769871a 0x1ee6128875480b7 0x7fa184c3090231) (w 0x4ec06747bb811e 0x1c4625e87108f7b 0x15ba3dfc3190751 0x147c0ff47c189ce)) (q (w 0x13406547c389d2 0x1c1c15241398272 0x1f1e04280ce8f8b 0x12123e4c4870e05) (w 0xcf434047cb896e 0x1edc345846f0d0a 0xb4e16983388f6f 0x1b7c21640c38186)))) (q (q (q (w 0x118c15a47cd8762 0x1f3e1f48484856b 0x7bc231822103fd 0x1f4e12481fe8fa3) (w 0x1152254c7910951 0x7bc0ff445583de 0xe3405d82d28fab 0x1f5e1c4835a85a7)) (q (w 0x1bd23ecc27f0545 0x4f41cb47db8166 0x101612784048fbb 0x10d23efc27f0431) (w 0xb523f0c1d1062a 0xfbc24242d58362 0x1ca3f2c4c70fc7 0x33a18fc31f00b2))) (q (q (w 0x21406547e7828e 0x25410747e9829e 0xcf435847eb82d2 0x5a410547ed8d3e) (w 0x1c2e0ea870a8fdf 0x1fc6176835705ad 0x1fce09881250b81 0xa62253c263094d)) (q (w 0x1fa3fac0890122 0xdbc3eb407f80fa 0x8de11b80ea8faf 0x1b0e1eb83df0d85) (w 0x125400d82990fe1 0x1fde0fe849703fe 0x1fe6013801f0319 0xce211bc2370225)))))) (q (q (q (q (q (w 0x2740b747fb817a 0x1ffe15e83b48ffb 0x2006128811f0a79 0xa92401c11f0ab1) (w 0xb142514805823e 0x4ec155480786e6 0x202e29684ae9013 0x18c2406c2f5056d)) (q (w 0x96c3f74631869e 0x204619e8626901f 0xa92183c3070755 0x6ac16248138506) (w 0x2044237862a8357 0x18ae02580d4858b 0xb1631382c50c61 0x1102015c02b056d))) (q (q (w 0x12a2220c40f0636 0xc841d444a986e6 0xfc43f84627829e 0x17d61e685f48c63) (w 0x1d722afc3db0abd 0x13140a94445888a 0x149e22f852682a7 0x102622f81a10811)) (q (w 0xeec1de82f30055 0xfa420684bb0ede 0x8043e083b48057 0x1ec410c42f388ce) (w 0x3400280a28777 0xaec1ff83b087d3 0x1d9a15dc451088e 0x254067440d813a)))) (q (q (q (w 0xf7434d44478162 0xe6a228c5930d7a 0xc1c1d3439b83de 0x6d40dd8434860f) (w 0x7bc38382a2836b 0xc405641bb84fe 0xce2383c219042e 0x120a3aec0350072)) (q (w 0x88c36e86f78dee 0x1ec609f81128ecf 0x1fc618e83190015 0x1423b9c2c50ee5) (w 0xb140014051858a 0x17be16285ee8007 0x135214cc2c50531 0xb1420844d5858a))) (q (q (w 0x146616285188823 0x145228dc2c50a35 0xb142094515858a 0x108e16284228827) (w 0x13ba0cbc2c5032d 0xb143fb44ef858a 0xb1616287f48fef 0x199a3fac3490d39)) (q (w 0x1e2e3c5847108da 0x11c433784bb0cd5 0xd2434d4811890a 0xfbe3c5881107de) (w 0xa0c1bf86db0fea 0x1d6c11582210e7a 0x12c42218589024a 0x1a323c5c28306fe))))) (q (q (q (q (w 0x1fd2408c0930132 0xbc08348158696 0xb1406f802f820a 0x1a9401586ac820f) (w 0x12ec3f1402b88de 0x1dc03c81048977 0x5941f083b080f3 0xaa082c1950842)) (q (w 0x4140cb402b82be 0x37c27885070a1e 0x412017c3f3005e 0x104428a85090afa) (w 0xbac015802f09aa 0x11fc1f9837f0626 0xb5c27981068057 0x23c1ce82ff0056))) (q (q (w 0xd2419d832b065a 0x112c22183f30e6a 0xbdc258848f0036 0x13ac03c84b30db6) (w 0x1edc141837f024a 0x14ec2a085670ac2 0x4940fc82a50a72 0xae40a878b0506)) (q (w 0x1d6411083ef0e79 0x1b6c2c481250056 0xa0c1bf84b10886 0x1340c6402b902a) (w 0xa941108738805f 0xa0c01585bb0a86 0x5cc0c64079824a 0x1fd4238807881bf)))) (q (q (q (w 0x16ec2a182a50456 0xae09282830056 0x1e628a850502f1 0x1d3a082c29905ad) (w 0x5d421082891016 0x5e60a883aa820f 0x65605d875d0199 0x65e23c82b90671)) (q (w 0x7f40ff801b02a9 0x12b417e842c82ab 0x9b42ca86eb0836 0x6e40bd41f98b3a) (w 0x11a412487ba82f7 0xa661a7868e8373 0xd3c34c42eb867e 0x8c01480d485ef))) (q (q (w 0x1f406a4023856e 0xcf434c42b781a6 0xff424d42fd8d56 0xbfe234825706d2) (w 0x1c92189c48709a5 0x1cbc241432d882a 0x11bc17e437f890e 0xd5c27742fd8d9a)) (q (w 0xec608f8544873b 0x1bd21f0c0bd01a5 0x89c3ec43ef816a 0x58e00d81628937) (w 0xcb2256c6fd0545 0xb14318432d879a 0x1d540bb841f058b 0x12bc38181ff092a)))))))) (q (q (q (q (q (q (q (w 0x1bac38986e30ea2 0xa8c29c853b0dc2 0x11a413f822103de 0xbf220fc24b090e) (w 0x116424142f785ee 0x12241af849285fb 0xfe01f82b88963 0x125220cc41909dd)) (q (w 0x1dc0aa44b3890e 0x8840f781ff0432 0x1d4c202854d02ee 0x14c424384630496) (w 0x16d437185bb09ce 0x134a03bc27f0626 0x16e42a6842f053e 0x1c7c2bb86e30b0a))) (q (q (w 0x121c20a83fd0ae6 0x10041ff84ee853f 0x13c601d82b889d7 0x10d213cc2790d05) (w 0xd5c24944f38836 0x68c27745058912 0x141e24387708347 0x142622b86f70db5)) (q (w 0x1432287c1cf0545 0xba421644238846 0x165c37184030926 0x55a174c59d04da) (w 0x1df426941578846 0xf1622583c48807 0xe383800309d9 0xdb626c855b06d9)))) (q (q (q (w 0x10da211c48b0929 0x26c138448b83a2 0x108e11f842284e3 0x124e13384c5055d) (w 0xbee17d83010859 0x1522180c48f0c31 0x17da26cc36706be 0x17b2276c69106ee)) (q (w 0x1304335450d827a 0xbdc0cf45418cc6 0xa3e17b828e833f 0x98a21dc2f70875) (w 0xbdc12f426385ee 0x151617b877e84bf 0x1eaa2a4c2f70f51 0xbdc3a4455b85ee))) (q (q (w 0x2e17b800a8ac3 0x420cec2f70339 0xbdc00a401185ee 0x77617b81dc802b) (w 0x54a261c2f70985 0xbdc385415385ee 0x129e17b84a68aef 0x87a17bc2f70fe1)) (q (w 0x79c0ce457d8182 0x144a30cc267033b 0x1ea289c00b002a 0x15dc156407b81b2) (w 0x1294407880681b3 0x124c386826f0aee 0xa342bb426f84ce 0x171a249c2af0556))))) (q (q (q (q (w 0x124c12e855b0aee 0x19411b81188927 0x15401640658166 0x2ce1f183be805b) (w 0x7f40aa81a10545 0x8ec123851882ab 0xed61d683b4846f 0x4ce099850d0bf5)) (q (w 0x67a286c04d01a9 0x145a14ac297052a 0x171e2ea8097013e 0x16fa03dc1f300f5) (w 0x144a0f9c147029e 0xa340cf45138022 0x9be262826e851b 0xa3a2bec1830af9))) (q (q (w 0x202415781e183c2 0x9742bb85488bab 0xa44146457784d2 0xa460f3826e851b) (w 0x18c60bf80450319 0x6320bec29702f9 0x19f234cc561037e 0x10ba33ec4cd0982)) (q (w 0x11417246ab883a 0x2d409e80ce8d9b 0x30405f868c8dfb 0x1c2e1f3864e8e0f) (w 0x28234cc2070d31 0x1f603e80050172 0xcf4238833f0d39 0x1bc6378854c8143)))) (q (q (q (w 0x152a386c3710a95 0xeaa392c319063a 0x10fa397c4c10642 0x7443cf4427884e) (w 0x15e02180568e6b 0x46239cc4c10edd 0x5441374749837e 0x1d4619e869c84df)) (q (w 0x1143ed475d867e 0x26c12f82088edf 0xfb421d84848413 0xeac3ee83a28efb) (w 0x128416c82dd05e2 0x150c2c6477f8a9e 0x85610a83128f17 0x102c2d286eb09d2))) (q (q (w 0x1a5411c83ad0a9a 0x1f9434d846d0416 0x102e23586a1090e 0x1bac27482150f35) (w 0x10540ed85650e3e 0x5742368695075a 0x1a6c34984d70816 0x11ac35084870fca)) (q (w 0x1df402586cc842b 0x197c23082150fd6 0xc9419987ed0d22 0x45a10ac33d0676) (w 0x1e741bd8613027a 0x75c2e481290f32 0x5fc31886990396 0x114008856100ce)))))) (q (q (q (q (q (w 0x27417280eb001e 0x8e42fb820f012a 0x19e133867304c2 0x172430981d10f39) (w 0x35408d814f027a 0x9fc0338189040e 0x99c1b783730ce6 0x1a540d7877f0472)) (q (w 0x1a6c23683ed0e22 0x1a8425e87e5090a 0x11ac19986910cbe 0xcec19e821500cf) (w 0x2032050c75d0142 0x3ae1df83bd0052 0x15e43cd4117841e 0x15e0f18056842b))) (q (q (w 0x102e1a0833d0bc1 0xdd400a40a18142 0xcf432344e986e2 0xd042f540a18142) (w 0x1a661ba870c8af3 0x17d2355c1cd0d55 0x1dac3cd42c98592 0x61e0de81868d9b)) (q (w 0x1c361b3835f09dd 0x1212388c7130371 0x1df6349876b87da 0x41616782cd0209) (w 0x114208807505c9 0x5dc0c685190096 0x14aa03ac17302ea 0x75c0cf42cf8e22)))) (q (q (q (w 0xdcc2a541e383c6 0x8843ef471186de 0xa3c06c479983de 0x4ec2ea826904ba) (w 0x976141878881b3 0x1dfa147c4bb0d35 0x1df434884ed075e 0x1756238865e89db)) (q (w 0xaaa3cfc46d0d29 0x5042bb82af03c2 0x1156234845483c3 0x54413783b90339) (w 0x1b3a0cec267097e 0x1e8a137c6bf07b6 0x14209dc13b016a 0xb92028c0f300a6))) (q (q (w 0x14e00a800b0022 0x1622079c2230fa9 0x1e442a743b98e0a 0x1dec0ed44bf8942) (w 0x6e60f781b88a9f 0x10622bbc1470e4d 0x26407e4419882e 0xee61dc875a81fb)) (q (w 0x7bc13f84ad03fd 0xaee1ed82ba895b 0x1d02220c4c10881 0x1174079458988ae) (w 0xace15985ee81e7 0xa7a1cdc2210735 0x21c03d429f879a 0x1be231806e80f7))))) (q (q (q (q (w 0x6ea2f7c45f0ec1 0x3403241bb8442 0x13ae1f884ea80cb 0x1062082c2b10209) (w 0x11743b342b187e6 0xbfe04782fe8833 0x12b22a7c3cd0a9d 0x1a5c03a44ad8442)) (q (w 0x1c1623187f680eb 0x15a148c2670521 0xb840324057826a 0x4d626281e080cb) (w 0x1c9a03ac68100e9 0xe0c12e41e18236 0x1d061b7877e8e4f 0x14b6374852d0e4d))) (q (q (w 0x6ae25181ab055d 0x14b613f82210a59 0x1722374c33b0ed9 0xe4c0e883a90632) (w 0x92430984ad027a 0xafc082452d8a5a 0xcc4246833702c2 0x154422a85570406)) (q (w 0x16d42db84e700f6 0x7bc23483250b76 0x4161c180ab075a 0x5740b0815f00e9) (w 0x76c3e0820280eb 0x123424784eb00ea 0x7543bc8105096a 0x2ac1c1828b0366)))) (q (q (q (w 0x6ac30982390ab6 0x14b4339815101b2 0xd741b9805305f2 0xeb43a0877f082a) (w 0x18a4350828f03de 0x13b41e583ed0d2e 0x12142ea879f0efa 0x12ec23486e9097a)) (q (w 0xccc205864708d6 0x1c843db833b067a 0x1784238806680eb 0xcec390807500cf) (w 0x3c203ac33d0682 0xee415240ab89ee 0x37e0e580de81b3 0x1d42082c48d09dd))) (q (q (w 0x11c066407580ea 0x9ce3a48272851f 0x14ba15fc1510c31 0x12f4374432584da) (w 0x12ec323808f09da 0x102c19d833d08d6 0x1d639080750666 0xd0419d833d00cd)) (q (w 0x19e3a8872100ea 0xf3c34a4075867e 0xf5c35d433787ba 0x1e6219bc3370d26) (w 0xf4c34a43b9814a 0xbdc036440b8d36 0x462087c0e3021e 0x67a031c39300c6))))))) (q (q (q (q (q (q (w 0x4dc08741bf837e 0x94c28c410f80aa 0xd0c2f041378482 0x94e1a383448483) (w 0x9ae13584c50949 0x1b2072c0e50029 0xc6c28942f780be 0xabc0e0855a8687)) (q (w 0x66c14d4345855a 0xd1c12041998332 0x906361840a8337 0x188a14dc1510985) (w 0xb3414941e783ce 0x71c2ad42cd882e 0x53403882af055a 0x14da0a6c1e9009a))) (q (q (w 0x3c0ac815b005e 0x17f2017c0130012 0xf7c300415b87ba 0xf5c33941c78bee) (w 0xf5c35043478cee 0x53c1d2440b8d92 0x11561248804882f 0x4c609581310b7d)) (q (w 0x8240eb855d0319 0x50c004805502ce 0xd3c34b4209809a 0x12d423886ca896b) (w 0x166424144b58cd2 0x194403786788977 0x1edc26a84d88987 0xe4c18483a489b3)))) (q (q (q (w 0xa240ba86cc8613 0x152412d81dc8513 0x1dd20eec2650a8a 0x3d407441c18382) (w 0x2060848081046a 0x17ac12dc3510d39 0xdbc1d3813d04cb 0x1a3c1a885e289db)) (q (w 0x13b403384f788de 0x13b61b783a7027a 0x67a289c3530bc5 0xfc15c81c9001e) (w 0xbac170833908f2 0x42c191843d0872 0xb840738109021a 0xe9c09f84ed05ba))) (q (q (w 0x128425281b10746 0x1f5c289403f86de 0x4f42768075007e 0x144a01fc36f074e) (w 0x3415c40e780ea 0x8d404080e90672 0x1f5c006c479094a 0xe9c0a3803f0103)) (q (w 0x3a6175836f05c2 0xe9c3eb80f50949 0xd3c2f040f586de 0x3a4085c3530213) (w 0xe9c170800c81d3 0x3d43eb803f06de 0x3d62388660801b 0x1d400684f70d5d))))) (q (q (q (q (w 0x1f9431d400d81d2 0xb3c3cc410d8d5e 0x67e33681ef0442 0x53c19180810219) (w 0x1d4074800d028e 0xe8c1d382dd05c2 0x1562006c03f06de 0x4842e0403f8492)) (q (w 0xe240064081825a 0x1922074c4c5001b 0x19c35741b180ea 0x54407480e700cf) (w 0x1d431d40e788e2 0x8d603a862c8393 0x131431684930c75 0x39e03a80e701d2))) (q (q (w 0x99c0b6828d0555 0xd5434740e98c8a 0xa362b383f882db 0x11bc167c35304b5) (w 0xd5615e83f885c3 0xb841fcc10b0bd5 0x11c435742e188de 0x178c03a83530873)) (q (w 0xe5a21ec07505c2 0x156c09d87a3017a 0xc1c1d583230952 0x11dc07384c5074e) (w 0x10f40a9829b02a2 0x4ee2cd823481cf 0x124c0e440e781ce 0x10f40a884c50276)))) (q (q (q (w 0x124c07482be8393 0x10f40a884c50276 0x72405e804e81d3 0x4ec249815301d2) (w 0x10f40a880e706ee 0x11bc31e404f898a 0xc1400882b881cf 0x4ee1a7864681d3)) (q (w 0xe343df41538caa 0xc743fc805c8393 0x156c0a683450bb2 0xbc39480d504d2) (w 0x7a402682af055a 0xbe0a884c500d2 0x19b402ec34f0cbd 0x5e417884a080d3))) (q (q (w 0x14a0a6c4c506e6 0x5342a58053869e 0x536262800d08de 0x5e6111845d0905) (w 0x7a61e583bf08a1 0x7bc11183bb02f1 0x2940f4805d02f3 0x1ea11ac2770672)) (q (w 0x14409b84110652 0xfec218858d09fa 0x10540ba81770946 0xce405284790d8a) (w 0x1ee08e86cf0d96 0x1b141fd84150861 0x86a059c0b30946 0x7bc03d80b3064a)))))) (q (q (q (q (q (w 0x187436a86030d9e 0x1edc11a866d0ba6 0xf2c13b8339014a 0x11bc0278153077e) (w 0xd7417c802f0522 0xc34183802306ee 0xaac19c80b708ea 0x39c0d582af0396)) (q (w 0xea4182878305b2 0x13140a6838d02a2 0x643158027010a 0x2ec073855b05be) (w 0xea418283390162 0x5341c68151098a 0x7a41458178805f 0x188c31986090c6a))) (q (q (w 0xce405281590c4a 0x7540e0818c80f7 0xbc025862b004e 0x2ec058807b05be) (w 0xc1419c8475016e 0x1e0c1c683a90046 0x39c148814d05b2 0x13142378151009e)) (q (w 0x1264221849c8047 0x13e0508648805f 0x14e203dc33f0ce9 0xf9c31b40b38d0e) (w 0x4c19e82e481cf 0x11bc316800f0012 0xd3c17241378c66 0x2600780130012)))) (q (q (q (w 0x115c24386f7095d 0x4e2a38386801f 0xa004c009026d 0x4de0f780890122) (w 0x536091851d03a5 0x54e0bb82cb078d 0x79a0acc3050571 0x1b9a0bcc62304ce)) (q (w 0x7dc0bc41ab8446 0x70617783a682f3 0x105424386f1085d 0x126a0e9c3fd079a) (w 0x115c243827f0856 0x79e05b871c83ab 0x89c1e98415001d 0x86e1af849683d3))) (q (q (w 0x8d60f7824b0f89 0xb6c23780530d19 0x14e00482df05c6 0xb7c029833d09b5) (w 0xb9400482e305b6 0xe4c09e806480a7 0x25404e851080cb 0x114025851084cf)) (q (w 0x2e005805284d3 0x13ba148c6e3005d 0x91412c836306d6 0x118c1258758848b) (w 0xa6e227854c84b3 0x15ac27385ad03fa 0x118c1fe81db0ade 0x7f626387ce83b7))))) (q (q (q (q (w 0x13643e48303095d 0x6c04380310dd6 0x9643ad87c50a72 0x88439586c1054a) (w 0x118c13f848703de 0xe440cb401b84a2 0x74c3c9832c832f 0x1254376831283a7)) (q (w 0xabc156823904ee 0x117c1fe81d30396 0x1f9431b41d3890e 0xf2c050863684b3) (w 0x11bc32484850557 0xa461488586857f 0x195c0d8c46f0361 0xb663b586368597))) (q (q (w 0x13e31b846f009d 0x194c02783d50c8d 0x16a027c2d9098e 0x193a02dc2dd06ea) (w 0x191a027c04f08da 0x53c06a42d987b6 0x7440c985c5004e 0x194a16dc04b0396)) (q (w 0x5742a742df84b2 0x18dc02582db0322 0xf3414f879b02e6 0x131c329857107fa) (w 0x117c3e58659090a 0x15b4320804f0c9a 0xb6e165846d0c9e 0x9606a802500e5)))) (q (q (q (w 0xbc2d5856906a9 0x53c32787b50b46 0x74431b85c507ce 0xf2c12c865307fa) (w 0x1934165845f05b6 0x1d7c26f42e3809e 0x117c04280990b46 0x11ac32c42ef8c9a)) (q (w 0x171418a878f05e3 0xb8c22f80d5008e 0x19341fe82ef0c8e 0xb6c1e582cb06ba) (w 0xa442af42e3809e 0x53c0a385c50b46 0x13c32683fd05c6 0xa46323835d0596))) (q (q (w 0xb7a171c2830d11 0xcf432442918522 0x193c0e982f085df 0xe642b1864d08da) (w 0x13c14886410996 0xa4612c86530596 0x9fc1aa85b10625 0xb1c32487fb0c7e)) (q (w 0x190414f85f50592 0xa4422f83cb0f66 0x13c32683fd0c8e 0xb6c1f3864f0596) (w 0xa4631b846b0cb2 0x72c2e2814f0049 0x11243a6830d062a 0x1964243829106f6))))))))) (q (q (q (q (q (q (q (q (w 0xf9c025864f08d6 0x13c32683fd0c6e 0x191c16582db0796 0xda412882e2804b) (w 0x9601282de8523 0x192432c82ab0f95 0x191a155c659071e 0x132c32042c98abe)) (q (w 0x1bac1bd82bf0e06 0x96432985ef0b4a 0x13c32682ab090e 0xb6e1778646857f) (w 0xafe15f863f08fa 0x24c29a80450c6d 0x170c0a387e701a6 0x17c2177c0250c7e))) (q (q (w 0xafc17782f186d2 0xbc617882be85df 0x15b426581d30e15 0x191a182c04f0c9a) (w 0x1c3420d842d061e 0x153420286ab047e 0x16d42dc86e304da 0x19241c8860d0dba)) (q (w 0xdec32886430142 0xb641fe848708be 0x51c31b83050c82 0x13c32682ef05e2) (w 0xb2c16f82bf0556 0x12141e584368557 0xda401785ad04da 0x6c432b83fd0b46)))) (q (q (q (w 0xc342e285f103a2 0xe8c320814f028e 0x13c32687b3074e 0xb2215fc6530556) (w 0x168c01785ad04da 0x158c0a781470b8a 0x13c32683fd0732 0x1d1c073864e8593)) (q (w 0xea4186846b0cb2 0xaac24283cb0592 0xff415f835d08ca 0x194c027864d0cae) (w 0x2c429a40e78362 0x39e12c80e68363 0x17d20d8c0bb0361 0xb1c3278259853e))) (q (q (w 0xb6c0d8833908f2 0x132c32084bd0cae 0x131c32984b70cb2 0x193401282ab01ce) (w 0xd443234025809e 0x4ec32a80250bb6 0x9fc25740258c96 0x9639b8024809f)) (q (w 0x105438f86eb0805 0x4ee22b837e81cf 0x13a0d8c2c70785 0xcc03c429f8dca) (w 0x1e614685868067 0x117c1e8855f07fa 0xaae22b84b2851b 0xafe2b386e30a4d))))) (q (q (q (q (w 0x10541e68079085d 0xb261ed87e080f3 0x51c003809900b5 0x17dc04d85e0800f) (w 0x6a40df405b8c8e 0x1bbc2fb41a98466 0x6fe33986a10c26 0x1ec2165c6d90d5d)) (q (w 0x5b216cc0e30716 0x5b612986af0336 0x25e04b809f00a5 0x185a0cdc0750bc5) (w 0x1a8a129c5cd0246 0x125216dc5e3069a 0xb7e12782a3034a 0x6720b6c0c902d9))) (q (q (w 0x50c07e417982f2 0x18e09f806281fb 0x1da09fc4610961 0xddc1354077856a) (w 0x9ae2328354833b 0x77215ac4650ffd 0x47402841dd899a 0x4763db813680a3)) (q (w 0x4de34f83d70d8d 0xbbe32f83d70ccd 0x17fa178c3f10985 0x2a182c5f707ae) (w 0xeca183c0e301c2 0x1ec33d43258342 0xca624385ee80f7 0x1c3a196c34f0d21)))) (q (q (q (w 0xf2c050c47f0142 0x5a408b4345890a 0x2841e583cd0d26 0x11b434a84c70d36) (w 0x18e2050c6390c8e 0x1e02050c0a1068a 0x65a0e0c3910382 0x79c09e80d30072)) (q (w 0xc840ef4039816e 0x77e1a78694832f 0xd1618c838d0749 0x1fb21a6c14f0a19) (w 0xdc41ad435588de 0xd3c34f40e381c6 0xd6c1aa86d286b7 0xa3e04c828e86c7))) (q (q (w 0xdae13e81230af5 0x832185c30b09e1 0xa64357437f812a 0xb2a1c3c7e30533) (w 0xb2e1c384cd0992 0x23c079c25701e5 0xdbc1b984da870f 0x7d414284d08727)) (q (w 0x130439141f5891e 0xe5e08d80ce850b 0x1cc2071c38b01c5 0x11741c3825706d2) (w 0xe2e25d82aa870f 0x921d1c4bb0b11 0xcfc2fc43a98f1a 0xdc01a821e8767)))))) (q (q (q (q (q (w 0xcfc23e868e806b 0xaac0d381fa8777 0xf408c41a784aa 0x7ee227806e807b) (w 0xeaa12ac72d00dd 0xcf405042ab863a 0x113412a81fe878f 0x956125846308a6)) (q (w 0x17920fdc1fb03fd 0x1d521f3c69106a2 0xb441e444038e5a 0xcf435042d1884a) (w 0x10162b686a28793 0x1e6408ec0310239 0xac3aa85af0a62 0x884234827f0736))) (q (q (w 0x47410b402b8496 0x14a08ec1ef0432 0xde4076439b8176 0x19d412885f881db) (w 0x2e008800a86f3 0xdc61ba84e906e2 0xaaa005c0150015 0x72400540158292)) (q (w 0x560a480150f0a 0xc1c07d80550645 0x91419440fb800a 0x1a6a0e4c4870a9a) (w 0xa240e4424586a2 0x121c20a83cd059a 0x19cc265876a8393 0x1a84236869500ee)))) (q (q (q (w 0x72434980a108d6 0x1a5c34084710cbe 0x16dc2ba85b50dc6 0x11ac35084870ee2) (w 0xdec23686950d36 0x18ba0e4c5f709f6 0xaae28382898dda 0xba0e4c1c906a9)) (q (w 0x1b8c15f81ff065e 0xa4a15fc4630e26 0xd9c38682b105f6 0xff40178423027e) (w 0xd0427d402f879a 0x132c0e9877c827f 0x2840a380770ce6 0x1a54350813f0bc2))) (q (q (w 0xd540e4869b0baa 0x1a3a0e4c46b08da 0x724149c46f00ea 0x4cc1d341c98fca) (w 0x1bcc1c1835d06d2 0x121c20a83990892 0x51c09e81be8563 0x1e5415841bf82a2)) (q (w 0x92c19a82aa8563 0xac4265867304b2 0xf3426b84fb037e 0x1f94149869b06aa) (w 0x119409f85e10142 0x11b434a81c9075e 0xd5209fc46b0d42 0xa4c34d867300ee))))) (q (q (q (q (w 0x1a5405087e50ada 0xfb423586a108da 0x4fc34984710cbe 0x132c0a881d28143) (w 0x6fe0e887a0827f 0xff4371829b057d 0x8d613f82348393 0x9660f7827f0eb5)) (q (w 0x73c200815f0a9d 0x85610a87528527 0xa6e160816105e5 0x92155c0b70f79) (w 0x1bac14f42b18bbe 0x9fc2cf85950a62 0xa1618d8284853f 0x9215fc46309c5))) (q (q (w 0x6dc21a409b8136 0x82c01242c1883a 0x83e10780248417 0x920b5c16b0049) (w 0x844012420d841a 0x27e04f80248423 0x92051c1f70145 0x2740124095812a)) (q (w 0x59e0b38024813b 0x9213ac1f704e9 0x5a4012426184c2 0x81e103802482d3) (w 0x92166c43b0049 0x6b4012425f84be 0xbce2b08024835b 0x9217dc7770049)))) (q (q (q (w 0x6bc012416f82de 0x5c60b88024835f 0x920e2c1c50049 0x111c01243078fd6) (w 0xca620680248647 0x92197c1f707d1 0x9c401243358ffa 0xd062e3802484e3)) (q (w 0x921aac4e10049 0x45c01243758fde 0x5e60bc8024822f 0x92104c2090049) (w 0x7dc17841dd83ba 0x25e04b802483ef 0x92178c5830049 0xdfc012426784ce))) (q (q (w 0xdfe3a886ae804b 0x1e5a1c1c1ef0f75 0xc0c00943e9865e 0x4e24384af0db6) (w 0x1a3a016c0990059 0x21409c430386a2 0xdf422186150402 0xdf611081ef009e)) (q (w 0x8ec357845d0eb1 0x1aa4353815708da 0x1a8c3f4820082af 0x1054269837d0886) (w 0xc40c6815d02ae 0x1d4c3cc8173014a 0x1b8411081ef04fe 0x68a0abc04d0dd6))))))) (q (q (q (q (q (q (w 0x10bc282822f036e 0x165c371838b03f2 0x1bfc007859d04da 0x120c17485950dd6) (w 0x10e20d1c48708ae 0xd4405041f985d6 0x18ec1f68404845f 0x67435881d30d4a)) (q (w 0x1a9c1cc85f90296 0x52e35784cb08da 0xba01fc45d007d 0x57c22781ff0e5a) (w 0x7242c3857303b6 0x1c2017c24b079a 0x97c0a481bd0386 0x944230849680e3))) (q (q (w 0x1c4c37181fa82bf 0xafc2cb41bd88c6 0x1bdc3c441c38906 0x6960d2832483b7) (w 0xca20fdc34f0ce5 0xecc30142bf829e 0x18ec16586ac85d3 0x19b423e86ae8597)) (q (w 0x88412c4325867a 0x1e0c38883aa84b3 0xece3b5863a86fb 0xaf435882ff0d59) (w 0x18ec05081350fca 0x18b41d986a5075a 0xf2c265846d0d4e 0x99c2fc8399080a)))) (q (q (q (w 0x162c06a80c70132 0xe6433a871703f2 0xaf414642ff800a 0xefa146c34d0b96) (w 0x37c10a43b387da 0x19843598415095a 0xecc352847108d6 0x99c2fc824908d2)) (q (w 0x21404c80270052 0x1ab41ea82ff000a 0x11b435380a10fca 0x4f423880c6800b) (w 0x18ec00280d501a2 0x9ec01740058a42 0x6f412a852b0f86 0x92c1fe828d010a))) (q (q (w 0x119c1d686850d52 0x1a9c3f286ad0142 0x11c433081ef08da 0x7fc042834c804f) (w 0x15bc0e884e70b96 0xf44233826b00f2 0xacc1984029857a 0x23c292829b0aaa)) (q (w 0xe4c2fc82f90372 0xffc250835d06ee 0x7bc23386a907f6 0x139c0ab85ca805f) (w 0x15940e581d10542 0x9ac03c80290ade 0xa4c0bb8175005e 0x81415e8415042a))))) (q (q (q (q (w 0x7bc01386b1097a 0xf4435684710cc2 0x119c31d80a10fca 0x11b435386a5075a) (w 0x1a0c08240278d5e 0xc3c18886eb09a6 0x1f342b281cd039e 0xaf4232826b00f2)) (q (w 0xa620a83d1075a 0xff435884bd035d 0x1a1435482390052 0x1acc352846d0d4e) (w 0x1f9435680a108d6 0xb2436f82b4805f 0xd3410785cb02ba 0x105405083d1075a))) (q (q (w 0x1f94356846d0d4e 0x2aa03cc46b0d66 0x185436b8773023e 0x1e404282670ede) (w 0xd741c981b305f2 0x6bc25085f905e6 0x100435884bd04e2 0xa41fd83fd07fe)) (q (w 0x1a9c342862d0d52 0x1ab405086a508da 0x1acc13f802f0fca 0x9c07a863b08d6) (w 0xa2418940278d5e 0xb243c581be8053 0x78c30a85cb023e 0x81c13386310ede)))) (q (q (q (w 0x1e42fc82f304c2 0x1ac425e8271035e 0x105413f802f0052 0x1984110846b0d66) (w 0x2843f286ad08e2 0x1a9c31680270e7a 0x9e35286af08da 0x5e435881d30595)) (q (w 0x132c23686a70d4a 0xaec0b082b2805f 0x15a40a983310406 0x13e438f85530a46) (w 0xe4c17c805109ea 0x156c0d984bf06ba 0x62c2e582af0472 0x144404782b7009a))) (q (q (w 0xfa40a58615057a 0x1054358819d026a 0x2843f286ad027e 0xbc23381ef0c76) (w 0x1a9c342862d0d52 0x1c5c352800508da 0xf2c0fc86610996 0xe640138675080a)) (q (w 0x1635782050d5e 0x9e36b87090b4d 0xb32017c35d03c1 0x1ac403b830704d2) (w 0x12143308675097a 0x11c435686b3080a 0x18ec3f2846b07da 0x11b43538399000a)))))) (q (q (q (q (q (w 0x100c0ff40058d5e 0x8840f7824b0056 0x1ccc351402b86ca 0x2ae1758079800a) (w 0x772063c09b01a9 0x11743e940df8282 0x4161b4815e81eb 0xf12045c08b0239)) (q (w 0x1c7c20a82c1036a 0x167413685950dd6 0xe041c282d6823b 0x1d3c01881aa826b) (w 0x5061b98714827f 0x1603a82eb0009 0x4240a5c02305d5 0x55e23785ea82a7))) (q (q (w 0x120a9c1530336 0x96c002c1530046 0x1d4237830282a7 0x18e20a9c00502a6) (w 0xd4c0a9415f8142 0x1f940334005800a 0xe242a541538e7a 0x54c011826482c3)) (q (w 0x42c0a9c15308de 0x9920a5c1530296 0x59c10841538216 0x5e603c85e282eb) (w 0x1d603a8351069e 0x1edc0f7845d02a9 0xac43464155844e 0x18cc0be825f06aa)))) (q (q (q (w 0x27c178417d8afa 0x1a320bec17d0e0e 0x1ac39e80490086 0x2dc03340438396) (w 0x1bac1e284d28093 0x1cf2033c4150e3e 0x1f9439e406b87d6 0x66e12581c88317)) (q (w 0x86a0cec3750e79 0x115c40041af8912 0x6f619f8660836b 0x1cf20dfc1510c55) (w 0x1d4347404d809a 0x11fc03c82da80eb 0x11fc03c85e3045e 0xc5424541c98e7a))) (q (q (w 0x7761f2873c83a7 0x11bc0f0c32d0d69 0x59e0b3873c83c7 0x1cf20c9c1930e79) (w 0x78c055417582ea 0x78c0df873c83c7 0xd3c34641bf813a 0xb940a8832308de)) (q (w 0xcb40fcc1510646 0x1ad2101c1bf0156 0x6fc0fc820308de 0x11439e41bf8156) (w 0x1cf20fcc0d3008b 0x5a439e420387da 0x78c0a881f882d3 0x6fe05581bf0176))))) (q (q (q (q (w 0x6fa0f1c095041d 0x56c2fb42058696 0x85623787f482b7 0x6fe05581bf040a) (w 0x1a32102c3290ba5 0x1cf210dc0b10176 0x60439e418d831a 0x5d604e81748303)) (q (w 0x6fa117c75d037d 0x6fa117c22f078e 0x1a420dfc22f0dd2 0xcf419d873d0142) (w 0x28423780788143 0x64439e407988fe 0x92c11082a48143 0xf541ef86c48323))) (q (q (w 0x17b41048610845f 0x4a408f85c08413 0x816102868c84ab 0xcfc2e583290a21) (w 0x2e405e8471040a 0x81608d8123015e 0x986299812b002d 0x99e09581250bd9)) (q (w 0x25400b811f0c21 0x11c2e04269813a 0x9ae2f686110252 0x48c00b80470b7d) (w 0x354057826b023e 0x5e08d80cf0f2e 0x104238825505d1 0x9a403e80d308fa)))) (q (q (q (w 0x174a00bc11b002e 0xba409485cb067e 0x19401c804108e2 0x10600b83ef002e) (w 0x19604e809500a5 0x1bf203ec1390e79 0x5e00b804100ca 0x10601a81ad0529)) (q (w 0x46c00b809b019d 0x2bc17d8052802f 0x5e08d80170172 0x182a032c7f304a5) (w 0x81430b812b0412 0x2d405c80af00ca 0x8410740af802e 0x2bc08d809d0196))) (q (q (w 0x10404185328043 0x106004809b0196 0x17ec094807d0b99 0x46c05780210082) (w 0x1e1c130407d802e 0x173403e8095016b 0x185c02085fb0252 0x8405780170236)) (q (w 0x99c05a81308083 0x8400b809b012a 0x860578041072e 0x17ec04d804d0195) (w 0x3fc08f812500ca 0x46c00b80af0042 0xbda010c10b002f 0x44400880f7063a)))))))) (q (q (q (q (q (q (q (w 0x38c10e803700c6 0x15c39e401180be 0x43c07c4037852a 0x1ad2020c0550752) (w 0x11c42f5405788e2 0x8402b812f00c7 0xdc407d4057802e 0x740cb8319063a)) (q (w 0x76030809f00aa 0x5bc02a817100d9 0x1c1c392817d013e 0xa5c030847101c6) (w 0x14c04f804080c3 0x2405f80c104be 0x4842f5404180c2 0x15c02084710c3a))) (q (q (w 0x10600b80210236 0xd0428b82f10e79 0x48c2eb80c1017e 0x10407780170b7a) (w 0x172c19e85c880c3 0x1840968081018a 0x60c39e40418082 0x4b423885d280c3)) (q (w 0x8400b80630042 0x8400b806280cb 0x5ac1aa868c80c7 0x18cc14b829504be) (w 0x20c00e868c80db 0x87c0be81850f4a 0x7604b806d08f6 0xd400880710419)))) (q (q (q (w 0xb643928037043e 0x1874319801d00be 0x194031812108e2 0x46c01080570082) (w 0x180c09385ea8023 0x5c008802108e2 0x5e26081408023 0x1cf200ec2dd01d9)) (q (w 0xe540614021831e 0x1061fa81f6806f 0x6e202bc143051d 0x11c016405f8442) (w 0x11e23081ae805b 0x3d2031c4690705 0xfcc3a240658456 0x1c61f883f680db))) (q (q (w 0x8d203ec22706d5 0x47c01f40818442 0x9e1108026807f 0x1cf2041c1eb0e79) (w 0x7b439e409587c6 0x27e0ec873c812f 0x1cf2057c1d70e79 0x5fc39e404b8096)) (q (w 0x2e60c4873c816b 0xaba05fc23304e9 0x5243d340c18106 0xb0a061c055012e) (w 0x2c402a802d003a 0x760a180490436 0x2b4280800102c9 0x8ec12384dd0826))))) (q (q (q (q (w 0x5dc0ff8201046e 0x88410b808b0432 0x11a4273853103de 0xb612587d08003) (w 0x1872024c38d02c1 0x1c1c0e586d50f3a 0xd410f818d08ee 0xe2c359403580c2)) (q (w 0x12c06a40558d62 0x3160228052815b 0xdec22581b10671 0x6ac0ed84af014a) (w 0x1c7c2cf85310516 0x117424185950dd6 0xd3c2fb40cb882a 0x3b6123850e81c7))) (q (q (w 0x70a07ac04d01a5 0x924047836908ba 0x47c3b980f081f3 0xf9c03c81e081e3) (w 0x3fe185811881f7 0x1974073410f8672 0x82088c6eb0f12 0xc7a010c17302ba)) (q (w 0x12c0294097812e 0x64c0c380a08233 0x2e40f180528243 0x14f205cc0450096) (w 0x108438041038206 0xdbc00541258502 0xe342d9412786e6 0x4ae0a882ae8253)))) (q (q (q (w 0x422096c0450231 0x5dc0aa412f845a 0x1a3a098c5a704fa 0x4e61a7833f08ea) (w 0x31a0a0c1450e7d 0xc6c00540c7828e 0xbd416a82108293 0x5a41de83bf01d6)) (q (w 0x72c0f24155812a 0xa8a0b0c42f085a 0x5ae22d824b0e32 0x196a0b7c24b0e85) (w 0xae20b8c22b0446 0x12d201ec30b007a 0x5f61fa83f3009e 0x45608a80e10259))) (q (q (w 0xce20bfc46b0d41 0x44201ec309007a 0x60e13f86e10772 0xa920c2c2ed06d9) (w 0x1bac38040b38166 0x79c3b48038830f 0xc6c0244189828e 0x63e260837d074e)) (q (w 0x36204bc04d012d 0x11f433640d98f8e 0x48c06c82210327 0xa0c10d80970ba6) (w 0xe3c02486d5000e 0x92c30e814706f6 0xc41c282c481b3 0x1cac04086f90166)))))) (q (q (q (q (q (w 0x19b40f7822104b2 0x121c141812308fa 0x12e419086d50ba6 0x92c06c83a7074a) (w 0x1a2c234818f0da6 0xb840c4861d028e 0x11bc1ae82150d6a 0x86c0a380f48063)) (q (w 0xd740c48049000e 0x11bc17082150d6a 0x123436e836c800f 0x14e420d86eb0e06) (w 0x19b411082a90afe 0x174c09181d108fa 0x1b541738283000e 0x1b2c1bd838f0092))) (q (q (w 0x62430e80ef0d16 0xd7410a86b505c2 0x1e23780310d9e 0x60c07b80430b1d) (w 0xce4067803b082a 0x86c02986c5045e 0xee33686cf08f2 0x140c00e83af02c9)) (q (w 0x7d43a5851502ba 0x6cc29581cf0e26 0x8e413187990376 0x26402b80fd014a) (w 0x19b4110803b0032 0x1f5c1f080e501ae 0x1c9418e804d0d3a 0xc3436786cb068a)))) (q (q (q (w 0x12ac2678469074a 0x240a383a7053a 0xd5c1c281848033 0x7620a825d0866) (w 0x7401dc4790d89 0x14e429f86eb04da 0x174c09181d10552 0xa0c26784910032)) (q (w 0x1a2c365829d0956 0x1b3c0c4861d01de 0xe9418683a70062 0x19b4110835d000e) (w 0x85435a814708fa 0x1b52003c46f05c2 0x11bc003801d88ea 0x34094800a800f))) (q (q (w 0x1282018c4c1050a 0x2f40cf4043881e 0x10c0244057814a 0x3d2021c0310982) (w 0x9640c94081829e 0x47c1248469017b 0x2f206bc3910c3a 0xcbc0ac40bd8492)) (q (w 0x46c1d28479019e 0x11a402b8339017a 0x180c1ae808f01ae 0x11bc35a82e1000e) (w 0x1e237801d042a 0x86a02bc46f04c9 0x1fd435a40bd8096 0x33c058812c81af))))) (q (q (q (q (w 0x15c06ac0d501b3 0x204410d81f881cb 0x3941b486030132 0x35c01186d302a2) (w 0x1e4003867b00ae 0x118c360400780ae 0x2417940578496 0x26600484a680f3)) (q (w 0x37a072c0090351 0xddc39c40098012 0x79c05b80fe81bf 0x11f4336828b0c3a) (w 0xc4c283827706f6 0x121c24b85a50dd6 0x1c36284750daa 0x8c369846302a2))) (q (q (w 0x95c367847904ca 0x99433d80230da6 0x60c28f805e81df 0x3bc00e86cf0c06) (w 0x8bc362860301ae 0x11e40c986cf0d3a 0x4ac0cc80be81df 0x8c04182ad0072)) (q (w 0x3bc26681510f06 0x19ec13280d708ea 0xe410983248073 0x23400140398d3a) (w 0xb4001c1ef010e 0x16bc0bb853109ce 0x6c3aa8529023e 0x8840f7824904fe)))) (q (q (q (w 0x14430e401b88c6 0x1e0c313813d0ba6 0x10c38882f9071a 0x1a2c36580070982) (w 0x994301824901de 0x1b4c00d801c80a3 0x1b84272827b00a2 0x23c02f851f0a4a)) (q (w 0x1a2c36580070666 0x8840f786030192 0x1b143fa86b50072 0x10a00dc19304ca) (w 0x5cc36982d10e22 0x1b842d7873b0eaa 0x17c234851f09ce 0x19b436a81ef0442))) (q (q (w 0x6c23e81dd08e6 0xe412480ef000e 0x4b200dc0d70c06 0xe606980cf0126) (w 0x2c410d812d0281 0x6c33d81450072 0x29c26a404384ca 0xfec04c40518152)) (q (w 0x1640398161015e 0x6400a8049073e 0xddc3f085d3009a 0x1dc0c186d30b0a) (w 0x11f43368043082a 0x6c13280d7028e 0x1a7436286cf07aa 0x33401b8810802b))))))) (q (q (q (q (q (q (w 0x51c0c480b70d32 0x7200cc2650036 0x1d8c0964015802a 0xe440f380190616) (w 0x35c00d8147016e 0x100c016401984ca 0x1a640c786d30496 0x214408846905a6)) (q (w 0x6c0a38007019a 0xddc0c7403784ca 0x30c10d803680b3 0x15c09185d3009a) (w 0x11f43368221000e 0x51c02c86d30086 0x187400e801b04ca 0x11e406b80150032))) (q (q (w 0x5613c8032800f 0x3a2003c46f000d 0x4f40f387810382 0x6e2bc86ae8033) (w 0x33200ec00706fd 0x1c0e44037822a 0x3ec19d8007803a 0x15e19e869a8087)) (q (w 0x740af833d000d 0x761a580078086 0xc0414381010461 0x1bac2cf824303e2) (w 0x1a021c4870b2a 0x4e43384059869e 0x1de1c4800a80e7 0x19fa041c1390c41)))) (q (q (q (w 0x4e435c40878272 0x1c0c081808a811b 0x167c298827f0f32 0x117424185950dd6) (w 0x121c01680070456 0x52c34840938496 0x1434840998ce6 0x37c34d40a98ce6)) (q (w 0x1a057c5f70d26 0x4e435040bf86a6 0x33609c86068187 0x1c206bc3bb0cbd) (w 0xe1438986e3034e 0x14ec176835f0656 0x204c37c82e30166 0x1c115848708ba))) (q (q (w 0x2fc2f040718506 0xf74352405980b2 0xbac00340b38d1e 0x37e1a780c2817f) (w 0x2fa074c34f0d35 0x1c0ef80ef88f2 0x4b40a0805281eb 0xe601c80b10176)) (q (w 0x1edc01f800300c9 0x7bc27380590192 0x167c298827f027e 0x1c22e822b0906) (w 0x1961a786128007 0xe60a2803900b1 0x11740b780210a51 0x7bc0038223090e))))) (q (q (q (q (w 0xb7c28d40218496 0xa0c2ac81350086 0x8ac24387b708ba 0x167c2a1824b000e) (w 0xa0c28485970dc6 0x1174125849705da 0x1b8c003848700de 0x5241d540438b2e)) (q (w 0x1a6c2608783001a 0x51c1ad8377069e 0x16407d818301c6 0xc00e80f50b2a) (w 0x5c422e84830666 0xd0a001c007017e 0x150400683ab0252 0x472058c6630cd6))) (q (q (w 0xdec01983a5061a 0x39c03380ed04f2 0x51c058841504ba 0xfc14185f306ee) (w 0x5f407a859f0a86 0x117424185950dd6 0x16405f8663000e 0xfe00680188067)) (q (w 0x43c13b81110a82 0x183c05b813d0722 0xc33786630066 0x1174241859500b2) (w 0x3d400380ef02e2 0x1c0fd80bf003a 0xf2001c00701be 0x4c05b839104ee)))) (q (q (q (w 0x3e41ae860f0266 0x4ec023804305da 0x92c092806f0cc6 0x139c02c87b70126) (w 0x1bac2cb86e30b3e 0x3bc22e84830b2a 0x2fc19980f5000e 0x10400e81fb090e)) (q (w 0x120c2cb86e30006 0xce003817108ba 0x66c20480510299 0x4c410c819102d6) (w 0x159c2a187b704fa 0x9ec12585970dc6 0x244044853103de 0x120c2cf84e7005a))) (q (q (w 0xda01ec00708ba 0x22c05b839104ee 0x2140a3803d0106 0x23402f802d019a) (w 0xc0198073010e 0x14c4273801d01ea 0x117402c84830b3e 0x1c0b880bf0666)) (q (w 0x1a7c05786908007 0x3d41e983d7079e 0xb60038003003a 0x92408f808f04b1) (w 0xb6003845d005a 0x1a4430984c1007d 0xf5c016869f0482 0x164003801d01ea)))))) (q (q (q (q (q (w 0xbbc00180bf01de 0xd1c00180ef000e 0xb6001800701de 0x164064845d0055) (w 0xb400380bf0666 0xd1403b84168057 0xc8404b802106ba 0x1c409185c9009a)) (q (w 0x1a440a3841f0396 0x3bc3db83050482 0xf4c1e7824b0796 0x2fc00380f507ae) (w 0xf040c3403380b2 0xcc22a80270a72 0x9e07a827f0496 0x16ec1b3835f0025))) (q (q (w 0x38409680010042 0x3d413f80c90f6e 0xc2c08986970666 0xe4409e80ef03ce) (w 0x16430980b70d22 0xe1c1824001817e 0xc2c13980010027 0x79c05b813d0722)) (q (w 0x41c01386910c26 0xac07a83cf07ae 0x2fc09c80ef00b2 0xc1e5800702e2) (w 0x3bc177802d090e 0x1c1a38003000e 0xc205800301de 0x6003813901de)))) (q (q (q (w 0xe05f803900b1 0x862fd80230c09 0x1b440a8867d0181 0x2a2011c29d0d6e) (w 0x8e40118027869e 0x139c14e80cb00c6 0x1174241859f01ea 0xc01080070446)) (q (w 0x4b2010c059017e 0xe4437a830b00fe 0x187c0f382ab016e 0x1bec05f80ef0d6e) (w 0xa74010802700b2 0xc0714021800e 0xfcc053870504ae 0x3c10c813f070a))) (q (q (w 0x139c3db828b0832 0x14c40f785970dc6 0x88c22e84830b3e 0x28a007c007090e) (w 0x1bd4185801f00fe 0x79c15580b70722 0x2fc07785ed0bf6 0x7e00180590df6)) (q (w 0x7c079808501a9 0x16437d80bf000e 0x167c2738021001e 0x1c111845d0906) (w 0x1c04c8136801f 0xa741e9869b01de 0x1c07a800f07ae 0xc0778012803f))))) (q (q (q (q (w 0x7c2438007001e 0xc1a786a08007 0x40038139003a 0x2fc23e800700ba) (w 0xa7c05281108003 0xe20a827f0b2a 0x1c3a003c0ab0bc5 0x482007c3490696)) (q (w 0x82a009c0530096 0x11405080b500f2 0x60403c401d8002 0x4c02581750142) (w 0x40f1801d00a6 0x178c0df8674803b 0x2d4050401f8002 0x3e19d800e8043))) (q (q (w 0x50c3cb832900a5 0x842011c0010136 0x842013c00101d6 0x404e402b8002) (w 0xce0008206805b 0x71201bc00100f1 0x419140398002 0xfe0008334807b)) (q (w 0x16a020c001022d 0x404d40438002 0x260008008808f 0x9c2025c001057d) (w 0x40b4404d8002 0x16600081be80a3 0x59a012c0010049 0x4008405b8002)))) (q (q (q (w 0x17e00081e28023 0x672031c0010171 0x40ba406f8002 0x1ce00080c680e3) (w 0x55203bc00102c5 0x11401040018002 0x17c0138013006e 0x3a4367401380a2)) (q (w 0x1ac02880408043 0x862378020804f 0x10602882030081 0x1b3c19f8021000d) (w 0x3ea010c0270082 0x47c360400f801e 0x9e230836904a2 0x7602880950039))) (q (q (w 0x1ae23782cf0041 0x3c03581fd02d9 0x8601082450042 0x19ca034c46f00d1) (w 0x3c002834f0006 0x10a41b182410906 0x1ae0ef845b0042 0xd8c035801d02a5)) (w 0xfc029406b88fe 0xf0c16383390176 0x1e24257837b0896 0x79882a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138554573119717),(1,7647000773181136668702445471727671),(2,16980385985),(3,14362001432),(4,132506252222623),(5,14631420108),(6,1153060607929049303),(7,224),(8,12281454625),(9,9335097462869789687961),(10,63473212937128244490034498712673550375),(11,1139543211977056444),(12,77379738971039950930436249),(13,136353804386424),(14,1139537714687164569),(15,117653516058648),(16,1876080),(17,86321931632785),(18,12617719955),(19,38388006751547669480726557),(20,38388006967746293205024828),(21,12617810068),(22,10268876933),(23,1153045206041075745),(24,9335137992517187502295),(25,12684927125),(26,22655394198536800139848255766213893227380730200096),(27,16980091054),(28,139104261480615),(29,136353871233126),(30,118208238657683),(31,15369183365),(32,2040037),(33,81918448336920),(34,10268778631),(35,10537345173),(36,9150598493086072537208),(37,123705326968965),(38,16979828889),(39,14093884496544365289527),(40,1876133),(41,9798992004),(42,42208100563266110285959880101333532728),(43,16107044951),(44,1581209),(45,1351813),(46,12214804534),(47,11007107219),(48,12282290311),(49,15637618825),(50,10604191774),(51,124826276857169123924754470),(52,14429896758),(53,567041524470695320382733746231),(54,277332120254960645426268094510),(55,1876156),(56,12617719941),(57,123705595469960),(58,16980295766),(59,160531650748437),(60,520010944253209506857273707672187725209662),(61,136353804714048),(62,299616552525263421529078882321),(64,123705327009937),(79,16174686383),(86,87971199090821),(89,1026938370905677910),(94,9150553418602596343928),(97,8456708168),(98,84122438541444),(107,8120762422),(108,968361891083747465),(111,1032313),(113,10469974044),(114,12819341489),(115,124826276857169123924820030),(116,16107118704),(120,25942836127355921462632722268036149248402267545620),(130,1711436586065338397),(132,10201538584),(133,1245305),(134,1085491219616694358),(136,1022603457747123634779745738814),(140,84122438541446),(147,139103322218702),(151,83571004416057),(157,38388007003775639375806520),(169,2031768),(171,118207701516312),(173,1026906485068472348),(175,16711950408),(188,117655797940248),(189,13503521126143398363185),(191,16711139400),(197,16712081633),(198,96768164659336),(199,626472622171562600512659652728),(201,136353871233078),(202,8191322730618124664967),(209,21104030033901641661387213545088237624),(210,107598678058756990325628973),(218,309521583664603946653300547613),(219,1720444884831576111),(222,117659958976566),(227,1080949680596918300),(228,16711860310),(233,111225344855152481691770897),(234,63478344906699133715565043604680835127),(244,314474553374970576210902892599),(249,1013398437112283152),(250,15385156547615750807578),(253,12885893184),(269,9150553418602596302968),(279,1117019159009239113),(288,131956831363177),(301,16643981337),(306,16644243576),(310,3481969),(311,9150666049822886010953),(328,314474553190286936850955493405),(332,16644751446),(335,113945944467105218839371798),(356,111225344864158031679070225),(359,2031641),(361,1013428127551135879),(363,15053020595190753755202),(373,1753209),(382,1693419987324936248),(385,14362001433),(411,126459139006569),(428,126035018123768025208995866),(433,2064508),(444,7896071240446439505981),(453,314474553374984089761181302840),(461,968358042658816132),(462,2150170654704944627616125928456236),(465,314474553374984089761181564984),(472,2576165636215955190224169480740893),(474,107598678058758090038738980),(475,2535603290470878943056945564057636),(484,17046683735),(508,16644243480),(531,77380144848943670346776751),(544,9335137996365679403184),(546,37782916805584028181168148),(602,876598),(629,279807395833728110513388732462),(633,111225861386504544165945392),(638,3547421),(639,3219749),(644,38388007003775639510040632),(645,3350821),(670,299616552193046386167907811360),(673,3547457),(684,2576165636215955190226369040875551),(692,3449189),(699,9445746396612265189471),(700,136349643374679),(701,2454458798286957949170064172515345),(709,87971199107205),(712,1026907584580100126),(713,125352446664809),(720,1026920778719633462),(724,138553766912117),(791,14020097521898996146236),(875,96716463916146683877253149),(881,3416445),(885,3383679),(902,309517049787010571166598676524),(909,107599010100150317097787465),(911,3383655),(919,9335137992517052792977),(922,130870389230212331186946065),(936,16643981399),(938,14020097521899197399100),(939,8855464076159572877366),(942,2031703),(946,96718234826099057001496593),(961,9445818456958974943392),(982,9297978754048064987190),(983,9298194926832661831741),(987,67),(988,114852638899398225093468189),(996,14093884498192558989367),(1008,111225344864159680946511889),(1025,2576165636215955190226369040867357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714857,get4 s2714857 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714857 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14035822703f5 0x1e2035c00f06c6 0x20203cc71f0dd6 0x1fe2e9804b0436) (w 0xf2c03c85850fc2 0x11bc009805f0d3a 0x1b14010841500a2 0x9fc00e846f0bd6)) (q (w 0x1ac23785eb0cf6 0x160078363000a 0xaa009c27f03d1 0x7542ff8239008e) (w 0x150c37186eb020a 0x120c2cf85970b2a 0x14401082270026 0x1640fd8457090e))) (q (q (w 0x42c01084290482 0x8c2e9401d800a 0x161408287e10c06 0x105411780790b4a) (w 0x19ec362869d04fe 0x14402c846f00be 0x8400e85eb090e 0x1244000800508de)) (q (w 0x60108429000a 0x99400080c90215 0x600080c908de 0x7d2002c15f0d39) (w 0xd6200ec23d01b6 0xe041b0832701ba 0xc3c2794023891a 0x1400082ea8057)))) (q (q (q (w 0xcf4003406b801e 0x1ac1a8806b0002 0x4061869c8003 0x33a03cc34f00d7) (w 0x11c0a38073017a 0x1b5423a86ae8107 0x60008079010b 0x104000833d00d5)) (q (w 0x9f408f82a88003 0x1a6000806880d7 0x1054073801500cd 0x10433640158dd6) (w 0x60008069037a 0x14401f805f00a5 0x17e23e80008083 0x3940c6406785d6))) (q (q (w 0x1040228061006a 0x1bc11c8051007e 0x11ec36280110042 0x17c03386af0002) (w 0x17c03386af0af2 0x6a010c00108e2 0x8403d82eb00b2 0x6000847100be)) (q (w 0x89c2d487ad0ea9 0x117c3dc401b8002 0x400d86bf0c06 0x1afc1a786928037) (w 0x8600086a508de 0x11c01ac0d900e5 0xcfc010403f828e 0x1afc0c5800e8043))))) (q (q (q (q (w 0x8600086bd0042 0x9400582d300a5 0x1304006801700e2 0x16fc093872e8017) (w 0x14f408d81230f06 0x130400582390dae 0x134241859f0a86 0x3400c8064802f)) (q (w 0x312006c00f0982 0xf400cc0d30b16 0x3a2020c13d016e 0x8422c827f002e) (w 0x11e40064017801e 0x3c02080170c36 0xcda006c3630216 0x3400bc00108f2))) (q (q (w 0x8e4401400d800e 0x2c00b85f30c1e 0x3c020804d08fa 0x5c23e866a802f) (w 0x34085802108b2 0x462006c363000e 0x51c0398195007a 0x6d40714017808e)) (q (w 0x9fc284837b002e 0x3c0208065001e 0x56c0a38034808b 0xf742c880270086) (w 0x3c0208021008a 0x11f42f940358002 0x6d4284837b002e 0x104032800f0506)))) (q (q (q (w 0x42d04043801e 0xd4021804588fa 0x3608582eb001a 0x49c24f8317084d) (w 0x34201ac0370982 0x63402d80330436 0x110421f80630072 0xc402483a1081e)) (q (w 0xdc04f8035031e 0x11bc36784c10016 0xc600783630017 0x20c30e80270c05) (w 0x11bc013c00f0082 0x180c00882908067 0x104041861d0cda 0x117c019846f001e))) (q (q (w 0x5e40ab80210062 0x1640fd400d801a 0xe8a018c00d0023 0xce22c840706ce) (w 0x19ea018c0310211 0x55c01ac05908de 0x3400f80310073 0x96c018c353001b)) (q (w 0xc4086846f001a 0xd440064031801e 0x17aa006c0310d36 0xc601f81090106) (w 0xfe007803f02a5 0x17aa021c22700b9 0x11f4021400b8016 0x1da005c00f0016)))))) (q (q (q (q (q (w 0x69407882d70a16 0x117c1d683b50e36 0x68403b404784a2 0x16041db844509fe) (w 0x1b40bd84070e36 0x6dc1c28381008e 0x15a415387c9009e 0x16ac2a184fd0dd6)) (q (w 0xaf400d85af0b4a 0xa0c128800506d2 0x1874301866d023e 0xfc00780430d96) (w 0xd8c24387b70042 0x422005c47d0016 0xd42f5401b8022 0x34167800b0036))) (q (q (w 0x3c020810a8017 0x19ec11281928037 0x104004801b0bd6 0xa64007800d0016) (w 0x42004c00f0316 0xf742f08045044e 0x2c11480d68017 0x24006802107ba)) (q (w 0x141e8803a8017 0x24005800f0042 0x1204357400b88de 0x1a9c1e8868e8023) (w 0x24005801108da 0x3a4004c00d0042 0x1b3c23786ac8017 0x12004c0090016)))) (q (q (q (w 0x1d74004400b867a 0x2402b800f0316 0x178c05280808013 0x15ec001829f0b96) (w 0x1054007845905fa 0x17f2001c009079a 0x202006c001009a 0x16fc01e804b0736)) (q (w 0x71c22c807d03e6 0x10a403a804d0c06 0x36007800d0012 0xfe4006804d0be5) (w 0x941cd400d86c6 0x173c11c804b0102 0x116c2c9857b0ab2 0x3c14180090d7e))) (q (q (w 0x150c03540118002 0x6e3f081d10b1a 0x1054001800500fe 0x3c08f82830012) (w 0x20423c85d08007 0x9403880530176 0x11642bd85590472 0x8600782830012)) (q (w 0x9b40e9801d09d5 0x106c29d853f0046 0x74400d806b083a 0x84002807f0012) (w 0x1d400887b70006 0x12001c11f001e 0x4400183d907b6 0x3c03a811f0012))))) (q (q (q (q (w 0x73400a400387f2 0x841d88595049a 0x177422c82fd0ab2 0x1994330866d0b42) (w 0xa0c0048003096a 0xd8c0068001023e 0xc032861c8007 0x3c02080748007)) (q (w 0xe001836307f2 0x142409d802f0a79 0xd742bb400d801e 0x1541d1850906f2) (w 0x5c23c87ae8023 0x34284837b001e 0x2400985a90b26 0x9c000827f0922))) (q (q (w 0x242148491099e 0x42006c4ab053a 0x5e4059845907fa 0x3c13f800d0d4a) (w 0x10a40018491099e 0x4255829d0012 0x8fc127870c801b 0x68c1c5841d0836)) (q (w 0x1d5c2d084590746 0x10a425a86650cda 0x400187b70012 0x8fc127839c8023) (w 0xcc284841d0836 0xf641d181a30716 0x17a42f5845907fa 0x4413f800d0bce)))) (q (q (q (w 0x43db80090006 0xc23e82ea8007 0xe001847d02f2 0x3623f846f02f1) (w 0x4602180038006 0x105408885850591 0x2042e9803b0012 0x1afc00780710436)) (q (w 0x4004842904de 0x86c01680ac8027 0x13aa00ac03d0032 0x7413681d30056) (w 0x1d9429d853f0046 0x540a785d303a2 0x4c11c80370366 0x9fc08f800504de))) (q (q (w 0x1afc33686030c3a 0x2421483630022 0x3c02080310f6e 0x11e433340058002) (w 0x1eb430782830052 0x3c02080090cca 0x16ba008c0010922 0x53c31785d30e6a)) (q (w 0x187400a8251023e 0x89c13f86bf0c06 0xc402080050022 0x400780030012) (w 0x1609785ea8003 0x1c002847d0001 0x6003846f0006 0x96c000400386a6))))))) (q (q (q (w 0x1aba000c46f0006 0x600081c90006 0xe2001c0590215 0x11bc12d40058002) (w 0x40fd4005800a 0x7a001c0050006 0x600080030606 0x2c0074003867e)) (q (w 0x37c000c0030002 0xcfc001c001010a 0x143a88002800b 0x41e4800d0007) (w 0x5fa002c00308d6 0x12000c0030002 0x106a2 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h42 h44 h64 h92 h100 h106 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have good : Claims4 f s2714857 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1312,Z2766,Z3957⟩,⟨(R u65 Z443 65),Z1562,(R u44 Z3072 44),(R Z4079 u100 100)⟩,⟨Z728,(R u37 Z1970 37),Z3488,Z728⟩,⟨Z969,Z2398,Z3820,Z969⟩⟩,⟨⟨(R u65 Z64 65),Z1395,Z2824,Z3980⟩,⟨(R Z507 u106 106),Z1620,(R (R Z3205 u122 122) u125 125),(R Z4113 u100 100)⟩,⟨Z783,Z2057,Z3564,Z783⟩,⟨(R u21 Z1077 21),Z2470,Z3866,(R u21 Z1077 21)⟩⟩,⟨⟨Z172,Z1506,Z2911,Z4035⟩,⟨Z555,(R u42 Z1732 42),Z3304,Z4146⟩,⟨Z813,(R u44 (R u42 Z2227 42) 44),Z3618,Z813⟩,⟨(R u85 Z1166 85),Z2601,Z3897,(R u85 Z1166 85)⟩⟩,⟨⟨Z334,Z1533,(R u57 (R u42 Z2952 42) 57),Z4055⟩,⟨Z645,(R u101 Z1895 101),Z3328,Z645⟩,⟨Z903,(R u42 Z2336 42),Z3762,Z903⟩,⟨Z1219,(R Z2672 u20 20),(R Z3928 u100 100),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1335 u89 89) u92 92),Z2771,Z3962⟩,⟨(R u42 Z469 42),Z1571,(R u57 Z3111 57),Z4086⟩,⟨Z751,(R u101 Z1988 101),Z3495,Z751⟩,⟨Z1031,Z2409,Z3829,Z1031⟩⟩,⟨⟨(R u65 Z70 65),Z1404,Z2859,(R Z3994 u100 100)⟩,⟨Z529,(R Z1631 u64 64),(R Z3210 u122 122),Z4127⟩,⟨Z791,(R u57 (R u42 Z2074 42) 57),Z3572,Z791⟩,⟨(R u85 Z1104 85),(R Z2486 u108 108),Z3875,(R u85 Z1104 85)⟩⟩,⟨⟨Z179,Z1512,(R u57 Z2918 57),Z4040⟩,⟨Z565,Z1773,Z3308,Z4153⟩,⟨Z818,(R u44 (R u42 Z2234 42) 44),Z3665,Z818⟩,⟨Z1180,(R Z2643 u113 113),(R Z3906 u100 100),Z1180⟩⟩,⟨⟨Z353,Z1541,(R u57 (R u42 Z2956 42) 57),Z4059⟩,⟨(R Z665 u69 69),(R u37 Z1907 37),Z3341,(R Z665 u69 69)⟩,⟨Z924,(R u42 Z2348 42),Z3778,Z924⟩,⟨Z1225,Z2684,Z3934,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1339 u89 89) u122 122),Z2802,Z3968⟩,⟨(R u42 Z479 42),Z1584,Z3158,(R Z4105 u100 100)⟩,⟨Z771,Z2023,Z3517,Z771⟩,⟨(R Z1039 u92 92),Z2415,Z3835,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),Z1470,Z2882,Z4011⟩,⟨Z542,(R u37 (R u1 Z1672 1) 37),(R (R Z3234 u59 59) u64 64),Z4131⟩,⟨Z797,(R u42 Z2142 42),Z3579,Z797⟩,⟨(R u85 Z1111 85),Z2562,Z3880,(R u85 Z1111 85)⟩⟩,⟨⟨Z261,Z1516,(R u57 Z2926 57),Z4044⟩,⟨(R (R Z615 u92 92) u108 108),Z1808,Z3317,Z4163⟩,⟨Z822,(R u44 (R u42 Z2238 42) 44),Z3708,Z822⟩,⟨Z1202,Z2650,Z3911,Z1202⟩⟩,⟨⟨Z404,Z1545,(R u123 (R u121 Z3029 121) 123),Z4064⟩,⟨Z694,(R u101 Z1934 101),Z3446,Z694⟩,⟨Z932,Z2359,Z3784,Z932⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2710 21) 37),Z3944,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1364 u59 59),Z2813,Z3973⟩,⟨Z496,Z1601,(R Z3182 u64 64),(R Z4109 u100 100)⟩,⟨Z775,Z2046,Z3524,Z775⟩,⟨(R u85 Z1060 85),Z2435,Z3860,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,Z2888,(R (R Z4022 u20 20) u100 100)⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),Z3298,Z4140⟩,⟨Z808,(R (R Z2218 u105 105) u108 108),Z3614,Z808⟩,⟨(R u21 Z1133 21),Z2580,Z3884,(R u21 Z1133 21)⟩⟩,⟨⟨Z288,Z1520,(R u57 Z2948 57),Z4049⟩,⟨Z619,(R u101 Z1889 101),Z3323,Z619⟩,⟨(R u85 (R u65 Z862 65) 85),Z2299,Z3735,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1215,Z2658,Z3921,Z1215⟩⟩,⟨⟨(R u1 Z411 1),Z1557,(R u123 (R u121 Z3039 121) 123),Z4073⟩,⟨Z718,Z1958,Z3454,Z718⟩,⟨(R Z957 u20 20),Z2375,Z3792,(R Z957 u20 20)⟩,⟨Z1302,(R u101 (R u85 Z2742 85) 101),Z3951,Z1302⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1313,Z2767,Z3958⟩,⟨(R (R Z455 u89 89) u105 105),Z1563,(R (R Z3074 u59 59) u64 64),(R Z4080 u100 100)⟩,⟨Z731,(R u37 Z1972 37),Z3489,Z731⟩,⟨Z970,Z2401,Z3823,Z970⟩⟩,⟨⟨(R u65 Z65 65),Z1398,Z2829,Z3984⟩,⟨(R Z510 u106 106),(R Z1628 u64 64),(R (R Z3206 u122 122) u125 125),Z4124⟩,⟨Z785,(R Z2060 u100 100),Z3566,Z785⟩,⟨(R u21 Z1078 21),(R Z2482 u108 108),Z3868,(R u21 Z1078 21)⟩⟩,⟨⟨Z173,Z1507,(R u57 Z2915 57),Z4036⟩,⟨Z556,(R (R Z1759 u100 100) u106 106),Z3305,Z4150⟩,⟨Z814,(R u44 Z2231 44),Z3619,Z814⟩,⟨(R u85 Z1167 85),(R Z2615 u59 59),Z3899,(R u85 Z1167 85)⟩⟩,⟨⟨Z335,Z1536,(R u57 Z2953 57),Z4056⟩,⟨Z648,(R u101 Z1898 101),Z3331,Z648⟩,⟨(R Z904 u20 20),Z2339,Z3763,(R Z904 u20 20)⟩,⟨Z1220,Z2677,Z3930,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2776,(R Z3963 u20 20)⟩,⟨(R u42 Z475 42),Z1572,(R u57 Z3112 57),Z4097⟩,⟨Z752,(R u101 Z1997 101),Z3496,Z752⟩,⟨Z1034,Z2412,Z3830,Z1034⟩⟩,⟨⟨(R u65 Z71 65),Z1407,Z2863,Z3997⟩,⟨Z531,(R Z1655 u92 92),Z3211,Z4128⟩,⟨Z793,(R u44 (R u42 Z2130 42) 44),Z3574,Z793⟩,⟨(R u85 Z1106 85),(R Z2487 u108 108),Z3876,(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1513,(R u57 Z2923 57),Z4041⟩,⟨(R Z612 u92 92),Z1775,Z3309,Z4156⟩,⟨Z819,(R u44 (R u42 Z2235 42) 44),Z3666,Z819⟩,⟨Z1182,Z2647,Z3908,Z1182⟩⟩,⟨⟨Z400,Z1542,(R u123 (R u121 Z3026 121) 123),Z4061⟩,⟨(R Z669 u69 69),(R u37 Z1908 37),Z3410,(R Z669 u69 69)⟩,⟨Z926,Z2349,Z3780,Z926⟩,⟨Z1226,Z2686,Z3937,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1341,Z2803,(R Z3969 u100 100)⟩,⟨Z486,Z1587,(R Z3179 u64 64),(R Z4106 u100 100)⟩,⟨Z772,Z2025,Z3519,Z772⟩,⟨(R Z1041 u92 92),Z2417,Z3854,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),(R Z2883 u64 64),Z4012⟩,⟨Z543,(R u37 (R u1 Z1677 1) 37),(R (R Z3236 u59 59) u64 64),Z4132⟩,⟨Z804,Z2170,Z3591,Z804⟩,⟨Z1129,Z2563,Z3881,Z1129⟩⟩,⟨⟨Z262,Z1517,(R u57 Z2928 57),Z4046⟩,⟨(R (R Z616 u92 92) u108 108),Z1809,Z3318,Z4165⟩,⟨Z823,(R u44 (R u42 Z2239 42) 44),Z3710,Z823⟩,⟨(R Z1205 u20 20),Z2652,Z3915,(R Z1205 u20 20)⟩⟩,⟨⟨Z405,Z1546,(R u123 (R u121 Z3036 121) 123),(R Z4067 u100 100)⟩,⟨Z697,(R u101 Z1936 101),Z3449,Z697⟩,⟨Z936,Z2369,Z3786,Z936⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2716 21) 37),Z3945,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1367 u59 59),Z2814,Z3977⟩,⟨Z497,Z1605,Z3183,(R Z4110 u100 100)⟩,⟨Z777,Z2051,Z3525,Z777⟩,⟨(R u85 Z1062 85),(R u44 Z2448 44),Z3861,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1501,Z2900,(R Z4024 u20 20)⟩,⟨Z547,Z1724,Z3301,Z4141⟩,⟨Z809,(R u44 (R u42 Z2224 42) 44),Z3615,Z809⟩,⟨(R u21 Z1142 21),(R (R Z2588 u113 113) u122 122),Z3886,(R u21 Z1142 21)⟩⟩,⟨⟨Z291,Z1527,(R u57 (R u42 Z2949 42) 57),Z4050⟩,⟨Z621,(R u101 Z1890 101),Z3325,Z621⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2325 u105 105) u125 125),Z3746,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1216,Z2659,Z3923,Z1216⟩⟩,⟨⟨Z429,Z1558,(R u123 (R u121 Z3040 121) 123),Z4076⟩,⟨Z719,(R u37 Z1959 37),Z3456,Z719⟩,⟨(R Z959 u20 20),Z2382,Z3797,(R Z959 u20 20)⟩,⟨Z1309,Z2753,Z3952,Z1309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1314,Z2768,Z3959⟩,⟨Z459,Z1566,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4083⟩,⟨Z747,(R u101 Z1985 101),Z3491,Z747⟩,⟨Z985,Z2402,Z3826,Z985⟩⟩,⟨⟨(R u65 Z66 65),Z1400,Z2838,Z3986⟩,⟨Z512,(R Z1629 u64 64),(R (R Z3207 u122 122) u125 125),Z4125⟩,⟨Z787,(R u57 (R u42 Z2067 42) 57),Z3569,Z787⟩,⟨(R u21 Z1080 21),(R Z2483 u108 108),Z3873,(R u21 Z1080 21)⟩⟩,⟨⟨Z175,Z1510,(R u57 Z2916 57),Z4037⟩,⟨Z557,(R (R Z1760 u100 100) u106 106),Z3306,Z4151⟩,⟨Z815,(R u44 Z2232 44),Z3620,Z815⟩,⟨(R u85 Z1168 85),(R Z2616 u59 59),Z3901,(R u85 Z1168 85)⟩⟩,⟨⟨Z344,Z1537,(R u57 (R u42 Z2954 42) 57),Z4057⟩,⟨Z651,(R u101 (R Z1904 u69 69) 101),Z3337,Z651⟩,⟨(R Z906 u20 20),(R u42 Z2341 42),Z3775,(R Z906 u20 20)⟩,⟨Z1222,Z2680,Z3931,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2790,Z3964⟩,⟨Z476,Z1580,(R u57 Z3117 57),Z4098⟩,⟨Z753,Z2011,Z3500,Z753⟩,⟨(R Z1036 u92 92),Z2413,Z3832,(R Z1036 u92 92)⟩⟩,⟨⟨Z87,Z1413,(R Z2880 u64 64),Z3998⟩,⟨Z534,(R Z1657 u92 92),(R (R Z3232 u59 59) u64 64),Z4129⟩,⟨Z794,(R u44 (R u42 Z2132 42) 44),Z3575,Z794⟩,⟨(R u85 Z1107 85),(R u57 Z2490 57),Z3877,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,Z1514,(R u57 Z2924 57),Z4042⟩,⟨(R Z613 u108 108),Z1782,Z3310,Z4157⟩,⟨Z820,(R u44 (R u42 Z2236 42) 44),Z3668,Z820⟩,⟨Z1191,Z2648,Z3909,Z1191⟩⟩,⟨⟨Z401,Z1543,(R u123 (R u121 Z3027 121) 123),Z4062⟩,⟨(R Z670 u69 69),(R u37 Z1913 37),Z3427,(R Z670 u69 69)⟩,⟨Z927,Z2353,Z3782,Z927⟩,⟨Z1227,Z2688,Z3940,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1352,Z2811,Z3971⟩,⟨Z488,Z1591,(R Z3180 u64 64),(R Z4107 u100 100)⟩,⟨Z773,Z2030,Z3521,Z773⟩,⟨(R u21 Z1044 21),Z2426,Z3858,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),(R Z2884 u64 64),Z4016⟩,⟨Z544,(R u37 (R u1 Z1678 1) 37),(R Z3237 u59 59),Z4138⟩,⟨Z805,(R u44 Z2175 44),Z3596,Z805⟩,⟨(R u21 Z1130 21),Z2565,Z3882,(R u21 Z1130 21)⟩⟩,⟨⟨Z284,Z1518,(R (R u57 Z2929 57) u59 59),Z4047⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1814 u100 100),Z3321,Z4166⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2243 44),Z3713,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1213,Z2653,Z3918,Z1213⟩⟩,⟨⟨Z406,Z1551,(R u123 (R u121 Z3037 121) 123),Z4069⟩,⟨Z700,(R u101 Z1937 101),Z3451,Z700⟩,⟨Z954,Z2370,Z3787,Z954⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2720 21) 37),Z3948,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u123 Z1385 123),Z2815,Z3978⟩,⟨Z499,Z1606,(R Z3184 u64 64),(R Z4111 u100 100)⟩,⟨Z779,Z2052,Z3547,Z779⟩,⟨(R u85 Z1069 85),(R Z2459 u64 64),Z3862,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1503,Z2901,(R Z4031 u20 20)⟩,⟨Z548,(R u42 Z1726 42),Z3302,Z4144⟩,⟨Z810,(R u44 (R u42 Z2225 42) 44),Z3616,Z810⟩,⟨(R u85 Z1156 85),(R (R Z2589 u113 113) u122 122),Z3895,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1530,(R u57 Z2950 57),Z4052⟩,⟨Z622,(R u101 Z1891 101),Z3326,Z622⟩,⟨Z883,Z2329,Z3752,Z883⟩,⟨Z1217,Z2661,Z3924,Z1217⟩⟩,⟨⟨(R u65 Z434 65),Z1559,(R u123 (R u121 Z3041 121) 123),Z4077⟩,⟨Z723,(R u37 Z1960 37),Z3458,Z723⟩,⟨Z967,Z2385,Z3799,Z967⟩,⟨Z1310,Z2764,Z3953,Z1310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1331,Z2770,Z3960⟩,⟨Z465,Z1569,(R u57 Z3106 57),Z4084⟩,⟨Z748,(R u101 Z1986 101),Z3493,Z748⟩,⟨Z988,Z2404,Z3827,Z988⟩⟩,⟨⟨(R u65 Z69 65),Z1401,Z2842,(R Z3993 u100 100)⟩,⟨Z524,(R Z1630 u64 64),(R (R Z3209 u122 122) u125 125),Z4126⟩,⟨Z789,(R u57 (R u42 Z2070 42) 57),Z3570,Z789⟩,⟨(R u21 Z1083 21),(R Z2484 u108 108),Z3874,(R u21 Z1083 21)⟩⟩,⟨⟨Z178,Z1511,(R u57 Z2917 57),(R Z4038 u100 100)⟩,⟨Z564,Z1765,Z3307,Z4152⟩,⟨Z816,(R u44 Z2233 44),Z3663,Z816⟩,⟨(R u85 Z1169 85),(R Z2619 u59 59),Z3905,(R u85 Z1169 85)⟩⟩,⟨⟨Z345,Z1539,(R u57 Z2955 57),Z4058⟩,⟨Z660,Z1905,Z3339,Z660⟩,⟨Z923,(R u42 Z2346 42),Z3776,Z923⟩,⟨Z1223,Z2682,Z3932,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2793,Z3965⟩,⟨(R u42 Z478 42),Z1582,(R u57 Z3118 57),(R Z4104 u100 100)⟩,⟨Z761,Z2017,Z3501,Z761⟩,⟨Z1038,Z2414,Z3833,Z1038⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1449 21),(R Z2881 u64 64),Z4000⟩,⟨Z541,(R Z1658 u92 92),(R (R Z3233 u59 59) u64 64),Z4130⟩,⟨Z796,(R u42 Z2135 42),Z3577,Z796⟩,⟨(R u85 Z1109 85),Z2541,Z3879,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1515,(R u57 Z2925 57),Z4043⟩,⟨(R (R Z614 u92 92) u108 108),Z1785,Z3312,Z4162⟩,⟨Z821,(R u44 (R u42 Z2237 42) 44),Z3670,Z821⟩,⟨Z1197,Z2649,Z3910,Z1197⟩⟩,⟨⟨Z403,Z1544,(R u123 (R u121 Z3028 121) 123),Z4063⟩,⟨Z671,(R u101 Z1933 101),Z3428,Z671⟩,⟨Z929,Z2358,Z3783,Z929⟩,⟨(R u57 Z1239 57),Z2691,Z3942,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1363 u59 59),Z2812,Z3972⟩,⟨Z491,Z1596,(R Z3181 u64 64),(R Z4108 u100 100)⟩,⟨Z774,Z2045,Z3522,Z774⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2434,Z3859,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1487 85),(R Z2885 u64 64),(R Z4017 u20 20)⟩,⟨Z545,(R u101 (R u65 Z1692 65) 101),Z3296,Z4139⟩,⟨Z807,(R Z2196 u59 59),Z3613,Z807⟩,⟨(R u21 Z1131 21),Z2567,Z3883,(R u21 Z1131 21)⟩⟩,⟨⟨Z287,Z1519,(R u57 Z2947 57),Z4048⟩,⟨Z618,(R u37 (R Z1888 u5 5) 37),Z3322,Z618⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2278 37),Z3719,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1214,Z2655,Z3919,Z1214⟩⟩,⟨⟨(R u1 Z408 1),Z1553,(R u123 (R u121 Z3038 121) 123),Z4072⟩,⟨Z702,(R u101 Z1939 101),Z3452,Z702⟩,⟨Z956,Z2371,Z3789,Z956⟩,⟨Z1288,(R u101 (R u85 Z2736 85) 101),(R Z3949 u100 100),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1388 u89 89) u92 92),Z2823,Z3979⟩,⟨Z502,Z1608,Z3204,(R Z4112 u100 100)⟩,⟨Z780,Z2053,Z3563,Z780⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2469,Z3864,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1504,Z2909,Z4034⟩,⟨Z550,(R u42 Z1729 42),Z3303,Z4145⟩,⟨Z812,(R u44 (R u42 Z2226 42) 44),Z3617,Z812⟩,⟨(R u85 Z1157 85),(R (R Z2591 u113 113) u122 122),Z3896,(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1532,(R u57 Z2951 57),(R Z4053 u100 100)⟩,⟨(R Z643 u5 5),(R u101 Z1894 101),Z3327,(R Z643 u5 5)⟩,⟨Z901,(R u42 Z2335 42),Z3756,Z901⟩,⟨Z1218,Z2664,Z3927,Z1218⟩⟩,⟨⟨(R u65 Z437 65),Z1560,Z3052,Z4078⟩,⟨Z724,(R u37 Z1961 37),Z3460,Z724⟩,⟨Z968,Z2392,Z3816,Z968⟩,⟨Z1311,Z2765,Z3954,Z1311⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
