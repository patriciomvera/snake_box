import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2666258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1867876) (lf 57349) (lf 57349)) (lf 127555161342088) (lf 5839167571) (lf 3162371)) (node (lf 82209907429028706310520840) (lf 34638307680295) (lf 136903761928345) (lf 3277117)) (node (lf 100615985488019) (lf 69823350956087) (lf 106389051217826615441096736) (lf 3252619)) (node (lf 8191075032088930599054) (lf 127007083520135) (lf 974931) (lf 1294366))) (node (node (lf 9463472261) (lf 15906218149) (lf 103366625961301253300994070) (lf 3178765)) (node (lf 46732801122323) (lf 66524816023607) (lf 68725718605909) (lf 3457353)) (node (lf 119307280507029) (lf 140200686117023) (lf 57731139018789) (lf 3383707)) (node (lf 88521357631641) (lf 119310502125705) (lf 1876149) (lf 117659958689846))) (node (node (lf 11208302727) (lf 16040468655) (lf 48934106603545) (lf 3391773)) (node (lf 99516339658901) (lf 1548349) (lf 139103322218701) (lf 3473751)) (node (lf 102815008792731) (lf 106115691323553) (lf 131407143297191) (lf 100065759117336)) (node (lf 123708011454609) (lf 6241755205) (lf 8523849851) (lf 138551351017536))) (node (node (lf 10268778629) (lf 3691421747) (lf 123709622509781) (lf 3260715)) (node (lf 47830836387863) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3342691)) (node (lf 88521223397525) (lf 117111747322053) (lf 1117020816129425608) (lf 123155772080156)) (node (lf 56628540137479) (lf 14966989007) (lf 8523604031) (lf 138552693194836)))) (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1744981) (lf 3252619)) (node (lf 1543675923) (lf 93696104703966975552176150) (lf 1794139) (lf 3522881)) (node (lf 118209782210711) (lf 34638307647519) (lf 123709890961569) (lf 3473785)) (node (lf 18144022470681) (lf 1035945575865442438) (lf 811091) (lf 100067638165556))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 122610110881991) (lf 3358995)) (node (lf 46730922074117) (lf 66524279119897) (lf 53332555767837) (lf 3244363)) (node (lf 720660063086346376) (lf 140200551833759) (lf 13134550210374361710628) (lf 98965710602256)) (node (lf 106113677910169) (lf 8560262142083443769480) (lf 8121147479) (lf 1490998))) (node (node (lf 1122313) (lf 16040583343) (lf 48934106505241) (lf 3408159)) (node (lf 99516339626117) (lf 35738221977629) (lf 9298154428528259072156) (lf 3244381)) (node (lf 120409073901723) (lf 869299194305052832) (lf 1908841) (lf 123155503644696)) (node (lf 55528894275589) (lf 14832771277) (lf 2072701) (lf 123158724870216))) (node (node (lf 13490135177) (lf 3691405331) (lf 123709622509721) (lf 3375413)) (node (lf 47832446984211) (lf 139101174472885) (lf 140202833862871) (lf 3506533)) (node (lf 8117414157133615939724) (lf 1026937276964839556) (lf 139104127590605) (lf 136349911810076)) (node (lf 12282355879) (lf 16040714439) (lf 17114579134) (lf 126458199326806)))) (node (node (node (node (lf 872488965) (lf 2064508) (lf 872488965) (lf 872488965)) (lf 1417261) (lf 12544200349672429731860) (lf 3350935)) (node (lf 10403094675) (lf 104465886920854) (lf 8255168603) (lf 3260741)) (node (lf 1253401) (lf 106115691405495) (lf 1013431976714698912) (lf 3219847)) (node (lf 35736342749209) (lf 57729259986953) (lf 2072825) (lf 125356405981236))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 999917878962077846) (lf 3277079)) (node (lf 46732801187861) (lf 8254890043) (lf 68725718556701) (lf 3375445)) (node (lf 972865490711134344) (lf 1581121) (lf 57731273252903) (lf 116557896908816)) (node (lf 106113677893785) (lf 745551) (lf 8523800631) (lf 109964048269376))) (node (node (lf 9740205138888510980100) (lf 35737416605713) (lf 53332287332377) (lf 3309861)) (node (lf 7822230220957683957892) (lf 68723570810925) (lf 69825498701911) (lf 3277151)) (node (lf 981886983952621714) (lf 46734412161093) (lf 66527500738633) (lf 138548666662936)) (node (lf 11611185285) (lf 1695823) (lf 68726792364093) (lf 136352864600136))) (node (node (lf 95117487743109) (lf 33538661720085) (lf 123709622493385) (lf 3506485)) (node (lf 84022336846697872777953286) (lf 103915996946589) (lf 140202833862815) (lf 3457383)) (node (lf 52228882915351) (lf 56630687899719) (lf 130307430383788) (lf 100066161770526)) (node (lf 15503515783) (lf 53331750412361) (lf 8523849825) (lf 139652339056726)))) (node (node (node (node (lf 2483134469) (lf 139654889193596) (lf 2483134469) (lf 2483134469)) (lf 7315234829) (lf 990910679573102740) (lf 3383707)) (node (lf 29138736029715) (lf 104465886920854) (lf 14967070875) (lf 3293511)) (node (lf 84628054252196339615170568) (lf 106115691372703) (lf 194620404039779) (lf 3416479)) (node (lf 35736342732825) (lf 99135754527527676485877768) (lf 2072805) (lf 139650057355316))) (node (node (lf 2617434119) (lf 7449600047) (lf 1777753) (lf 3522841)) (node (lf 99516071190675) (lf 12819341499) (lf 123709890977949) (lf 3490133)) (node (lf 50029859676187) (lf 4362575905) (lf 108203214755541699262988326) (lf 138548129792016)) (node (lf 123708011454621) (lf 1794255) (lf 2039929) (lf 125357211287616))) (node (node (lf 110511187370119) (lf 11879686289) (lf 66526963769417) (lf 3309863)) (node (lf 30238247673875) (lf 95509714830349899919622172) (lf 52232909938719) (lf 3408225)) (node (lf 51131384569869) (lf 55531042086981) (lf 15638257865) (lf 100066027552796)) (node (lf 15369281669) (lf 6375989319) (lf 2089087) (lf 123159530176596))) (node (node (lf 43432789811215) (lf 11363464596172608667668) (lf 119311307448473) (lf 3424567)) (node (lf 118208171548823) (lf 35738356244535) (lf 9371950412022486253726) (lf 3359091)) (node (lf 88521357615255) (lf 12027736546106405347334) (lf 140203773452495) (lf 117658348077086)) (node (lf 96768164659336) (lf 123709085556937) (lf 8389599329) (lf 136354475212896))))) (node (node (node (node (node (lf 155655) (lf 136354743648356) (lf 155655) (lf 155655)) (lf 127555161325704) (lf 6107603027) (lf 3187075)) (node (lf 82209907429036952849055752) (lf 93694038668630720082395158) (lf 9150593986187843240136) (lf 3326269)) (node (lf 118208171532435) (lf 35738356146207) (lf 123710025212065) (lf 3375481)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 974899) (lf 136350046027806))) (node (node (lf 10000343173) (lf 12684992653) (lf 103367511432038939215151126) (lf 3244301)) (node (lf 29139004497941) (lf 66524279136281) (lf 51133398294557) (lf 3490121)) (node (lf 88520954929289) (lf 140200551866551) (lf 59930162274341) (lf 3539327)) (node (lf 88521357631633) (lf 128106595147913) (lf 1745077) (lf 123157516910646))) (node (node (lf 13355786375) (lf 12819226791) (lf 53332287348809) (lf 3440925)) (node (lf 117108525703317) (lf 33539064504349) (lf 123709890863261) (lf 3490135)) (node (lf 120407194837147) (lf 869299194305052832) (lf 130857454854342) (lf 105563317338136)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 8389615707) (lf 139650862661696))) (node (node (lf 110511187370117) (lf 3959857203) (lf 136903762043093) (lf 3309867)) (node (lf 30238247673863) (lf 139100906021021) (lf 123710025195735) (lf 3391845)) (node (lf 103914654638235) (lf 112713432342661) (lf 1941613) (lf 125354795368476)) (node (lf 1324087980348203014) (lf 16040730831) (lf 115457101795695841518534718) (lf 139652204838996)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 51132995625029) (lf 3260675)) (node (lf 3422724115) (lf 93696104730989123407757334) (lf 6376104027) (lf 3547567)) (node (lf 118209782145159) (lf 69823216672815) (lf 1013431976714764496) (lf 3506553)) (node (lf 18144022470673) (lf 1646665) (lf 811059) (lf 105565196386356))) (node (node (lf 11074183301) (lf 1433647) (lf 119311441649815) (lf 3490067)) (node (lf 46732801155093) (lf 66524816023577) (lf 68725987057693) (lf 3260747)) (node (lf 7969714099905612644488) (lf 140200551768223) (lf 13134568226422339960868) (lf 100065222246416)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 8121147447) (lf 136351656640566))) (node (node (lf 40133852209159) (lf 16040452239) (lf 66526426882073) (lf 3440927)) (node (lf 117108525670533) (lf 68723839311925) (lf 1826911) (lf 3277149)) (node (lf 837756402579759250) (lf 106115624206496) (lf 66527500755045) (lf 125354526933016)) (node (lf 1315079681447600132) (lf 15906513101) (lf 68727731888189) (lf 125357748158536))) (node (node (lf 24740957921293) (lf 1482805) (lf 136903762043081) (lf 3391797)) (node (lf 47830836371463) (lf 106115557073053) (lf 123710025162911) (lf 3539301)) (node (lf 8117414157133615890572) (lf 1630279) (lf 139104127590573) (lf 138548935098396)) (node (lf 15503581351) (lf 16040845519) (lf 140203706269886) (lf 1753174)))) (node (node (node (node (lf 1409359877) (lf 2080894) (lf 1409359877) (lf 1409359877)) (lf 4094042157) (lf 12544182333624451366932) (lf 3416479)) (node (lf 10403111059) (lf 12752183462) (lf 8255135771) (lf 3342661)) (node (lf 18143619768329) (lf 106115691405471) (lf 1013431976446263456) (lf 3309947)) (node (lf 53328528793625) (lf 57729259970569) (lf 2040037) (lf 126455917625396))) (node (node (lf 1543577607) (lf 3154436111) (lf 122060287959190) (lf 3375385)) (node (lf 46732801122309) (lf 4228341787) (lf 105181121531399715726917660) (lf 3391829)) (node (lf 972865490711117960) (lf 35738356260897) (lf 56631493189671) (lf 123154966773776)) (node (lf 123705863938201) (lf 181425459019852) (lf 7986798679) (lf 116561118134336))) (node (node (lf 9740205143286557491204) (lf 12953460911) (lf 66526426865737) (lf 3162407)) (node (lf 7822230220957885309060) (lf 68723570810909) (lf 53332690001951) (lf 3293535)) (node (lf 1286173) (lf 55530505183301) (lf 15638257893) (lf 139648178307096)) (node (lf 15369347237) (lf 5436465223) (lf 14020088513050138345532) (lf 138551887888456))) (node (node (lf 112710479093893) (lf 11363464596172608782372) (lf 136904298930389) (lf 3522869)) (node (lf 100615582834835) (lf 139100905906333) (lf 140202699612375) (lf 3506535)) (node (lf 52231030431767) (lf 47833655336967) (lf 138554371571884) (lf 105563719991326)) (node (lf 127005875364007) (lf 53331750363153) (lf 8523849793) (lf 125359358771296)))) (node (node (node (lf 4630618117) (lf 11879686309) (lf 1761367) (lf 3178761)) (node (lf 46730922074131) (lf 35737953558581) (lf 122060556427418) (lf 3342663)) (node (lf 84628054252200188107210760) (lf 140200686117047) (lf 1876069) (lf 3441021)) (node (lf 53328528777241) (lf 99135754527527676485861384) (lf 2072789) (lf 105565330604086))) (node (node (lf 4764917767) (lf 91277957943850287122137102) (lf 53332287348821) (lf 3244315)) (node (lf 117108257235091) (lf 12685107355) (lf 123709890928845) (lf 3539285)) (node (lf 10404369013426501156891) (lf 96716463925156082222497824) (lf 108203214782563847118569510) (lf 85772107743256)) (node (lf 106113677861009) (lf 14631420108) (lf 8121032761) (lf 126456722931776))) (node (node (lf 13490004103) (lf 106114751766673) (lf 53332287234073) (lf 3162411)) (node (lf 47830433718291) (lf 106115557187765) (lf 69825364418639) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 46734412128261) (lf 16712016101) (lf 105563585773596)) (node (lf 1026919682631049348) (lf 7449862223) (lf 8523833439) (lf 125358553464916))) (node (node (lf 927837190414786694) (lf 103366241058964) (lf 136904298930377) (lf 3506487)) (node (lf 100615582834823) (lf 35738356244511) (lf 1843297) (lf 3391859)) (node (lf 105014032031895) (lf 118211393167559) (lf 140203773452463) (lf 123155906297886)) (node (lf 127555161342116) (lf 123709085556881) (lf 8389599297) (lf 138553498501216))))) (node (node (node (node (node (lf 141838207991812) (lf 138553766936676) (lf 141838207991812) (lf 141838207991812)) (lf 483375) (lf 5704933395) (lf 3195139)) (node (lf 6493974569610265067656) (lf 93696104730989123407855654) (lf 8265118743802991411352) (lf 3277119)) (node (lf 118209782145171) (lf 34638576148511) (lf 123710025179297) (lf 3408249)) (node (lf 8191210140627843072142) (lf 963883583378350214) (lf 1007715) (lf 138549069316126))) (node (node (lf 11074084997) (lf 15906349229) (lf 103367511405016791359471638) (lf 3457297)) (node (lf 46731190542357) (lf 35737953542169) (lf 53332555767885) (lf 3162443)) (node (lf 119307817394327) (lf 140200551866527) (lf 13134568226422340206660) (lf 85771570872336)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 8523817079) (lf 125356540198966))) (node (node (lf 13355901063) (lf 16040452263) (lf 53332287348761) (lf 3490077)) (node (lf 99516071190661) (lf 68723570860085) (lf 139103322218653) (lf 3539287)) (node (lf 120407060603027) (lf 106115624304816) (lf 130857454854310) (lf 109961363914776)) (node (lf 1351717) (lf 7315496973) (lf 8523833435) (lf 116561655005256))) (node (node (lf 13490004101) (lf 3557187603) (lf 123709622509769) (lf 3457327)) (node (lf 47830433718279) (lf 106115557138605) (lf 140202833862875) (lf 3424613)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 68726792429645) (lf 126454307012636)) (node (lf 1324114368627269638) (lf 14027448463) (lf 17114710238) (lf 123159664394326)))) (node (node (node (node (lf 9798992004) (lf 138553901154406) (lf 9798992004) (lf 9798992004)) (lf 1532079) (lf 51132995510293) (lf 3293443)) (node (lf 82814444134824463330082835) (lf 93696104730988573316399126) (lf 8255152219) (lf 3178821)) (node (lf 6715326495144419672198) (lf 69823216672799) (lf 8302034753247350751392) (lf 3539321)) (node (lf 35736342749213) (lf 57729259987013) (lf 679987) (lf 109963242962996))) (node (node (lf 13221666949) (lf 4228259887) (lf 122609976533143) (lf 3178773)) (node (lf 29139004465157) (lf 4228358203) (lf 68725718556749) (lf 3293515)) (node (lf 972865490711134356) (lf 7084410014100092207262) (lf 1062977070777794724) (lf 105562780467216)) (node (lf 106113677910161) (lf 647245) (lf 8523800679) (lf 138550679928886))) (node (node (lf 40133852209157) (lf 1450033) (lf 53332287332425) (lf 3326241)) (node (lf 7822230220957885309074) (lf 35738221912093) (lf 53332690034775) (lf 3342685)) (node (lf 981871590655615122) (lf 106115489988768) (lf 57731273498697) (lf 1245208)) (node (lf 1315106069726666756) (lf 14832738501) (lf 8389501021) (lf 126457259802696))) (node (node (lf 24740957888517) (lf 33538930286629) (lf 119311441666201) (lf 3424565)) (node (lf 47832447049751) (lf 139101174472877) (lf 140202833862863) (lf 3359079)) (node (lf 1302559) (lf 47834058006599) (lf 130307497500845) (lf 139648446742556)) (node (lf 12282290311) (lf 16040714383) (lf 140203706269886) (lf 136353804124246)))) (node (node (node (node (lf 2483101701) (lf 138555109113976) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 12544200348022960848916) (lf 3514795)) (node (lf 84672462880915) (lf 12752183446) (lf 14967087323) (lf 3211591)) (node (lf 84628054144109948558278664) (lf 140200686117051) (lf 1013430876934635680) (lf 3342715)) (node (lf 53328528793617) (lf 99135754527527676485877828) (lf 2040021) (lf 1474612))) (node (node (lf 2617319431) (lf 7449468967) (lf 118761685827734) (lf 3408153)) (node (lf 83417800140907063963435012) (lf 8254906427) (lf 123709890978005) (lf 3424597)) (node (lf 17044376608787) (lf 4362592317) (lf 108203214782563847118798918) (lf 1179664)) (node (lf 106113677893777) (lf 1695949) (lf 7986798647) (lf 117660629778496))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 48933972287513) (lf 3211559)) (node (lf 1237015) (lf 68723570745373) (lf 69825498701855) (lf 3318163)) (node (lf 51131384569883) (lf 55531042054213) (lf 136904835915977) (lf 86871887822876)) (node (lf 12148056197) (lf 6376005711) (lf 16980484317) (lf 139651399532616))) (node (node (lf 17043571204103) (lf 11363464596172608782356) (lf 123709622493337) (lf 3359031)) (node (lf 118207768879251) (lf 9298010295745849426076) (lf 140202699579599) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 56630687948871) (lf 1957999) (lf 109961766567966)) (node (lf 1035927981531652230) (lf 123709085573321) (lf 8523817057) (lf 126458870415456)))) (node (node (node (lf 4630683653) (lf 12685025453) (lf 52232641372183) (lf 3227913)) (node (lf 29139004465171) (lf 31339772813337) (lf 1810525) (lf 3375433)) (node (lf 84628054252200188107194376) (lf 106115691307167) (lf 57731139264549) (lf 3539325)) (node (lf 35736342700049) (lf 114912455614661) (lf 2072757) (lf 109963377180726))) (node (node (lf 4765048839) (lf 11879702695) (lf 48934106603593) (lf 3277083)) (node (lf 99516339626131) (lf 12819325083) (lf 139103322218709) (lf 3359063)) (node (lf 10404369013426501148690) (lf 106115691421873) (lf 131407277777095) (lf 86871619387416)) (node (lf 123705863905425) (lf 1679437) (lf 13872496543862660726840) (lf 1572928))) (node (node (lf 84122371432581) (lf 12953460881) (lf 66526963769369) (lf 3195179)) (node (lf 17044108140551) (lf 106115557187741) (lf 52232641437727) (lf 3162467)) (node (lf 85837127663780156267462668) (lf 55531042021381) (lf 15638241481) (lf 109961632350236)) (node (lf 1368103) (lf 6375989263) (lf 8523833407) (lf 1736788))) (node (node (lf 927837191354310790) (lf 1499191) (lf 123709622395033) (lf 3522871)) (node (lf 118207768879239) (lf 35738356211759) (lf 6510338141) (lf 3424627)) (node (lf 105014032031887) (lf 127008023060679) (lf 131407076245678) (lf 125354929586206)) (node (lf 1044931881714614408) (lf 123709085524113) (lf 8389402689) (lf 139653010145376))))) (node (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (lf 163831125229612) (lf 5839151123) (lf 3227907)) (node (lf 7674638256168252833928) (lf 93696104730989123407855638) (lf 9150562459341049888920) (lf 3350935)) (node (lf 100615985488007) (lf 69823216705591) (lf 123710025113761) (lf 3449251)) (node (lf 1318945) (lf 1035941177416278150) (lf 1007699) (lf 139648580960286))) (node (node (lf 10000375941) (lf 15906218125) (lf 103367511432038939215052822) (lf 3522833)) (node (lf 29138736029701) (lf 66524816023605) (lf 68725987057749) (lf 3195211)) (node (lf 119307817394313) (lf 140200551833775) (lf 13134568226422340206628) (lf 86871082516496)) (node (lf 123705863954589) (lf 8560262138234951729288) (lf 8121147495) (lf 126456051843126))) (node (node (lf 13356032135) (lf 12819226767) (lf 66526426882121) (lf 3522845)) (node (lf 117108257235077) (lf 35738221977645) (lf 139103053652125) (lf 3178845)) (node (lf 120407194820755) (lf 106115624304800) (lf 127558852591782) (lf 116558433779736)) (node (lf 55528894341157) (lf 14027432133) (lf 13946306041455445753914) (lf 117661166649416))) (node (node (lf 10268844169) (lf 3959873587) (lf 136904298930391) (lf 3522863)) (node (lf 47832447000599) (lf 106115557138589) (lf 123710025162959) (lf 3457381)) (node (lf 8117414157133615939732) (lf 125907571875973) (lf 68726792429613) (lf 1277980)) (node (lf 1324114369164140550) (lf 14966972615) (lf 17114710206) (lf 125358687682646)))) (node (node (node (node (lf 1089541) (lf 2031736) (lf 1089541) (lf 1089541)) (lf 12483674284) (lf 12544200349672429731908) (lf 3326211)) (node (lf 10134659219) (lf 105015642742935) (lf 6376087635) (lf 3227973)) (node (lf 7895918115861830975622) (lf 96114251527134608856825886) (lf 1013431976714764448) (lf 3187075)) (node (lf 18144022437905) (lf 40136939708425) (lf 13651140118577370775602) (lf 123157382692916))) (node (node (lf 13221798021) (lf 7449485359) (lf 122060287959238) (lf 3195157)) (node (lf 46731190509573) (lf 4094124083) (lf 51132995575837) (lf 3342667)) (node (lf 972861642219094152) (lf 9371806279240076607646) (lf 1892455) (lf 109960827043856)) (node (lf 123708011454623) (lf 745549) (lf 8523800663) (lf 139650191573046))) (node (node (lf 40133852274697) (lf 35737416622097) (lf 66526963769429) (lf 3178789)) (node (lf 7822230218758660702340) (lf 33538661785629) (lf 53332690001999) (lf 3211615)) (node (lf 981886983952629915) (lf 1613893) (lf 66527500755017) (lf 136349643374616)) (node (lf 12148121765) (lf 15906480269) (lf 8389369917) (lf 1638472))) (node (node (lf 9887797121270329483268) (lf 31339638464533) (lf 136903762043033) (lf 3473717)) (node (lf 47832446984199) (lf 139101174472861) (lf 123710025097375) (lf 3408231)) (node (lf 52231030448159) (lf 56630151028807) (lf 139104127393965) (lf 98966650126366)) (node (lf 15503646887) (lf 1712209) (lf 8523849849) (lf 138552827412566)))) (node (node (node (node (lf 4630585349) (lf 139654620758136) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 12544200349672429617172) (lf 3547567)) (node (lf 1220629) (lf 12282282134) (lf 14832853147) (lf 3227975)) (node (lf 84628054252200188107210772) (lf 106115691372719) (lf 6913040483) (lf 3391869)) (node (lf 18143888220177) (lf 99135754527523827993837576) (lf 2039989) (lf 138550545711156))) (node (node (lf 4764803079) (lf 4228243471) (lf 122060220711062) (lf 3490073)) (node (lf 86321931657363) (lf 8254873627) (lf 139103322218715) (lf 3473749)) (node (lf 32437673631771) (lf 35738221944865) (lf 108203214782563847118798886) (lf 136349106503696)) (node (lf 123705863938193) (lf 1794253) (lf 7986667575) (lf 123158187999296))) (node (node (lf 10268778631) (lf 12953460909) (lf 66526426865689) (lf 3260711)) (node (lf 17044108140563) (lf 95507501207548606221221916) (lf 69825364451415) (lf 3342687)) (node (lf 51131384602653) (lf 46734143692805) (lf 16712016103) (lf 98966515908636)) (node (lf 15369412773) (lf 7449747535) (lf 139104060407996) (lf 117661971955796))) (node (node (lf 25840603766799) (lf 11363446580124630417428) (lf 136903762026697) (lf 3408183)) (node (lf 100615985504407) (lf 1564735) (lf 140202699579551) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 56630687883271) (lf 69826438291503) (lf 116558836432926)) (node (lf 15637733513) (lf 123709085573265) (lf 8523817025) (lf 1835104)))) (node (node (node (lf 4630814725) (lf 15906250925) (lf 103367511432038939215151174) (lf 3326217)) (node (lf 46731190509587) (lf 66524279136309) (lf 53332555817045) (lf 3408201)) (node (lf 88520954929301) (lf 140200686117039) (lf 55531981545509) (lf 3359103)) (node (lf 87046201075363972919820304) (lf 114912455614601) (lf 1876181) (lf 116560447045686))) (node (node (lf 10134560903) (lf 12819243183) (lf 66526426882133) (lf 3326235)) (node (lf 86321931657349) (lf 104466222637210) (lf 123709890928797) (lf 3408215)) (node (lf 87421711769747) (lf 106115691421857) (lf 128108608413863) (lf 98966247473176)) (node (lf 123708011454617) (lf 6241787981) (lf 16712007896) (lf 136352327729216))) (node (node (lf 9731907717) (lf 864788446912544912) (lf 66526426767385) (lf 3244331)) (node (lf 30238650343447) (lf 139101174472891) (lf 69825364418591) (lf 3309923)) (node (lf 85837127663781805736230924) (lf 11953940561512800755716) (lf 16712016073) (lf 116558702215196)) (node (lf 56628540203047) (lf 14027448519) (lf 8523735135) (lf 136353669906516))) (node (node (lf 82209907356971112272592904) (lf 31339772698647) (lf 136904298930329) (lf 3178813)) (node (lf 118209782161559) (lf 35738356211743) (lf 6510338081) (lf 3473779)) (node (lf 7010483411371519295630) (lf 118210990497927) (lf 139654017433774) (lf 126454441230366)) (node (lf 127554490237064) (lf 941365585509941392) (lf 8120967233) (lf 126459138850916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206e1b88443083d 0x207607480ef0009 0x75606481d504f5 0x83a40fc4010845) (w 0x1b8a410c315063e 0x160421048238e32 0x134c2228421884e 0x9840558274884f)) (q (w 0x209627a842e888b 0x19d2413c7210d79 0xa1c31988298e42 0x20ae0558261022e) (w 0xa6238bc7190e2d 0x83c19385e7048a 0xa662eb82e305e6 0x180c416c64f0399))) (q (q (w 0x45a417c0050c02 0x52a418c0e70882 0x542048c1610122 0x5860b2816b0576) (w 0x108a419c8270c65 0xa1a41ac5830b1a 0x20e6076883784c2 0x20ee200843d0821)) (q (w 0x109238fc7210e3d 0x10042db843d01da 0x139c1bd8430907b 0x20fe05182748863) (w 0x21062c682a50592 0x195a213c0e1084d 0x6bc3c246578dea 0x83a421c7fb0f82)))) (q (q (q (w 0x4c2189c313063a 0x145c29a431d8352 0x120423f87c8908b 0x1fe423e87d0908f) (w 0x11ec3a44847908e 0x211e423874f0e8a 0x1e5a320c7190c81 0x1c8435848498b22)) (q (w 0x6bc3df484b8d7a 0x1dea3dfc7f90f06 0x5fa3fcc1bf0352 0x1be42c7417f8642) (w 0x13c428746f98c32 0x157c2df484d835e 0x19b6383866c8abf 0x1b02427c3210bd1))) (q (q (w 0x19a2360c6f10dee 0x162429448519052 0x2156194829490a7 0x1b6442bc7190d65) (w 0x216e14f827690b3 0xade24982b70279 0x124e3e188550f35 0x10ca42ec7070d69)) (q (w 0x6a40bf485f89d6 0x105c42c850082ff 0x11f43db4859889e 0x6c43aa48618f62) (w 0x219612b820e90c7 0x8ce11b82330509 0x1d820c0c1a10301 0x216a11bc75d08fa))))) (q (q (q (q (w 0x165c424485b84c2 0x191630a86449093 0xecc33186d50d59 0x7b414b4867840e) (w 0x21ae0e7827a90d3 0x21b60d483210695 0x21be33587190e09 0xea2438c59d0ed5)) (q (w 0x83a1d4c3a7078e 0x1c6433548738436 0x1ae436d867090eb 0x21e6209827710ef) (w 0x83a43dc1e90521 0x1b6c35c487d8646 0x1e3c0df878a90ff 0x6cc0d887b69103))) (q (q (w 0x6cc0d0877a9107 0x221e2b185d6910b 0x104c444c8570e09 0x1bb639086ec9117) (w 0x81a446c58d0825 0x125c28746638cc6 0x22460f78296911f 0x19da0a2c1450935)) (q (w 0x98433582870c26 0x224e2d5885b053e 0xd3244ac4ab02bd 0x1c6a44bc1b105de) (w 0x1c1c38d466d8cda 0x10e429f85be9133 0x227605f81329137 0x181a33cc7070cf1)))) (q (q (q (w 0x1432f889f8e02 0x87c11082029143 0x227c35445738ae6 0x9ca44fc3b3000a) (w 0x1c0435448a384c2 0x229e268841e914b 0x98414248a98b5e 0x22b62d8829b1157)) (q (w 0xb8e17182f3041d 0x1a92307c6110c1d 0x18461d986210e1e 0x103c457c5890a49) (w 0x184e30986b30dc6 0x19ec371c6db0d85 0x22b618088ac9163 0x22ce25480b10821))) (q (q (w 0x1e5245ac4290b7d 0xd543d848b78b2e 0x17f43cd48b98f72 0x22d629f88b49177) (w 0x37c3da83210ef1 0x111414185b70596 0xbdc14e8261050a 0x19c435886190cea)) (q (w 0x22ea30ac6b90c2a 0x1e8421387710642 0x1ac430c86bd0c2a 0x16fc1d08202884f) (w 0x7143da882104ae 0x19a422282770596 0xa7414286750c32 0x16042c684010f42)))))) (q (q (q (q (q (w 0xdac1c284270822 0x2ac17b83e7094e 0x11c0ee88b7116a 0x107a213c89b0a7e) (w 0x179a30ac4010b6e 0x17943a68541084e 0x100420844278a82 0x109e0f784268c33)) (q (w 0x10a62df84290bc9 0x20e233ac8b10841 0x16543ee46b98b6e 0xa22213c4271073) (w 0x98421088b59162 0x1b6c35148bb81ce 0x22f62f888128d47 0xc4a31cc6170c71))) (q (q (w 0xd341a588bf85d6 0xb741a348c1834a 0x69412b820f0626 0x23161aa840e9187) (w 0x1c6a463c0a50ead 0x181c002471b90ba 0x109c45e46098c12 0x104442588a6884f)) (q (w 0x104242ec4010b5e 0x1e42453c2770b1a 0x45a464c78d06aa 0xd543ce48cb81aa) (w 0x185c33e48cd8f4a 0x233e0f5820e8cfb 0x2ac14e826104ed 0x185e30b867291a3)))) (q (q (q (w 0x1f2a339c25d010d 0x81a469c35d06ae 0x197c10348a19142 0x23562c582848cbf) (w 0xeca46bc1870239 0xb6c10748d98d52 0xbc4170820e91b7 0x23762cb879885c3)) (q (w 0x19ae33587190c69 0x9da46fc8230d3d 0xc3441548e18156 0x1a82471c5b101be) (w 0x2ac46346a18dee 0x16c406f828a918f 0x239e42b863491cb 0x180630186010009))) (q (q (w 0x2042301c30d11c9 0x109e21388e58b22 0x1092474c8270cd1 0x39c13088eb916a) (w 0xc6c2f348ed8b6e 0x1044473811691df 0x16dc17f828a91e3 0x22a620088a891e7)) (q (w 0xa0e14585830505 0x472145c5b71175 0x7bc3cd48bb814e 0x23de0a1816691eb) (w 0x1e12475c5b711d5 0xbdc186834b1186 0x1c04303881d051a 0x2cc3e083b30d52))))) (q (q (q (q (w 0x22b43b5849f094a 0x19ec459840f0826 0x1b0c39086db0d62 0x179440c88a90d7a) (w 0xe141aa83d107ce 0x7ac2df84810fa6 0x14fc023836b03ba 0x2014213889b0a82)) (q (w 0x16dc42482610b26 0x1fbc20081ef0f5a 0x127e2c885950fc2 0x22b43b581b10f81) (w 0x1b6c358867b1166 0x22a435e86c30e42 0x12042df44a58802 0x20642f283e7070a))) (q (q (w 0x7743f7849f094a 0x150429f804706d6 0x1eb442484271136 0x16442ca87e103de) (w 0x129623785be893f 0x127e213853f093e 0x4ca303c0490731 0x1a741ca46a980d2)) (q (w 0x1b0e17288da8d7b 0xe141f385e51179 0x11c2df846f0902 0x127c21385410a7e) (w 0x127e23f85be884f 0xf9c1c247ef8ffa 0x16fc21484810bca 0x23b23f7c0470fde)))) (q (q (q (w 0x214413a481d8802 0x1e8c14e828a9093 0x211c3f2878f03de 0xf9c1c2838b08f6) (w 0x165c21c85e50996 0x16e40ee85bf0852 0x150429f804706d6 0x20743f1428b884e)) (q (w 0x10e423384730fe2 0x1ebc46e836b0b7e 0xa2c0ee87530ffa 0x14fc2a084270fde) (w 0x10a414e88dc8853 0x1fbc14587530f5e 0x7bc29f8541084e 0x10942c485348517))) (q (q (w 0x11ce258883a8853 0xd1c1a6825b1041 0x150625884108a7f 0x1f8e09b813910cd) (w 0x1fbe1a5821d068d 0x1b9240ec69f0735 0x138c21746e59132 0x214627485e8908f)) (q (w 0x141421a48998636 0x212c208489b886e 0xbac10748a9903e 0x13c42f442dd85ba) (w 0x230e45c8412915b 0x35407084930ee5 0x236e0dc834c8927 0x109246ec8df072d))))))) (q (q (q (q (q (q (w 0x10f441d88df9096 0x20ee20085b306e2 0xd2c1a6831705b9 0x23e61fc851491db) (w 0x1c6c2e948fb8982 0x1bdc378471b882a 0x23f627585128de3 0x23fe27184b90a1d)) (q (w 0x4d403a80771141 0x62c0ba8177026e 0x77406a829680eb 0x1b9e37b86e69203) (w 0x240e09880230259 0xc4a11ec23d0695 0x24161a3834d04b6 0x151a483c21f0699))) (q (q (w 0x209c381490986d6 0x2436188820e9217 0x1042487c31b0525 0xdc43e749119112) (w 0x8fc43949138fd6 0x245612085e690e7 0x145248bc8210696 0x183c00249198796)) (q (w 0x57c03587e28c1f 0x1f8c16a818b02b6 0x5dc0ba807900ee 0x1ae0c586430c96) (w 0x1de16082f7068d 0x1e618b823d0525 0x5d63d480ed0f01 0x190c20f817102b5)))) (q (q (q (w 0x1ad438c87070d7e 0xc9c43e41718d66 0xb56122829282ef 0x14da321c3270bce) (w 0x13a4219464b8a2e 0x1a2634586888d67 0x14e235ac1770529 0x1f8e2d983710a2e)) (q (w 0xd2a43ec31b0529 0x150248dc1af0626 0x143a48ec43f0802 0xb7c107491f8996) (w 0x2c42a0492185da 0x82410682f49247 0xbd648a8920841b 0x107a454c4011151))) (q (q (w 0xc64148491586e2 0x249e17b85e8924b 0xd7c1d988a50d1d 0x22962fb88128d1f) (w 0x2152494c5fb1021 0xc942f4492b81ee 0x15044084325841e 0xd54402492d8ece)) (q (w 0x1194218492f8fa6 0x111614e84448863 0x206a3f1c54d0fc5 0x3b4479481b8b66) (w 0x217621d885c91e7 0x124a471c29d11c5 0x6b4482449381ce 0x20ae14e882a920b))))) (q (q (q (q (w 0x12306c60d0009 0x182c00246058c0a 0x182e314808c800b 0x81a046c62b0119) (w 0x197410346298cb6 0x81e33082068c57 0x8ea32dc6650475 0x1a941d9423b8cce)) (q (w 0x198635383b28cbb 0xeca332c6ab0765 0x1abc1d946678d5a 0x1a9637085188767) (w 0x1462353c6df0a31 0x1bec2c745198dba 0x1ab637e858e8d57 0x171a2c7c6ff0b1d))) (q (q (w 0x1c4c2e346af8e2a 0x182e390860a8b8f 0x1892355c7190d55 0x1bdc32d46258dee) (w 0x1ab638386ac8cb7 0x23231bc6db0c6d 0x1a2c323408d8db6 0x189e34586268c8f)) (q (w 0x194a11dc68b0475 0x1c3c31446538e1e 0x1976387865c8c53 0x18ba28cc70f0a31) (w 0x1c44302462f8e22 0x18ae388862a8c0b 0x1872330c7110cc1 0x1c0434b461d8e02)))) (q (q (q (w 0x1a4637a86908d17 0x81a002c6f50009 0x1bd433242078dea 0x1a5e36a86988ccb) (w 0x183234cc6d50da5 0x1b54333460d8daa 0x18fe343863e8ccf 0x1a0a30fc6870c3d)) (q (w 0x1a1c32646838d0e 0xbd619e82f48c9b 0x3ec19ec0f30019 0xbfc07682868d0f) (w 0x1b560f785468da7 0x20ea36dc67d050d 0x2c4169892302e2 0x5c625883710802))) (q (q (w 0x76a11fc23f04bd 0x1ae212fc1ff0436 0x9d236ec30d053e 0x222c2de46df90de) (w 0x1e22370c2a70162 0xcb237ac2a1054e 0xcb62f285e90492 0x1bde26e84d90ccd)) (q (w 0x1bee40383550fa9 0x1e543d482610da5 0x16a421f881e8dfb 0x1c062a588088dff) (w 0x4d613281350c15 0x5c621e85b302e1 0xa6c13088490d71 0x13dc427460b85fe)))))) (q (q (q (q (q (w 0xbd418f834a89ef 0x96c48642f59242 0x1c1e1a6834704aa 0x954387c3170695) (w 0xd1a388c7071242 0x100c44f471385ea 0x239c20b4715880a 0x294390c11d0e33)) (q (w 0x223413a488b8952 0x83a486c87510ae 0x1822498c25b04aa 0x99c450493381b2) (w 0x24d608180949143 0x36449bc269050d 0x24ee18c82949273 0x1dc2465c1871195))) (q (q (w 0x1e1a49ec7af0642 0x24f649e83190636 0x24fe04d80d7022d 0x10442c68581050d) (w 0x18d431988571052 0xa1a4a0c0df022e 0x68c3ad49438b1a 0xdec41241a38e5a)) (q (w 0x24ce07189328e5b 0x1c9e0da81a50e4d 0x1a120a8c15102d1 0x5a6156830f040e) (w 0x17a2187c37d085d 0xd6430946858652 0xd6438a46138aca 0x1c324a2c411082e)))) (q (q (q (w 0x145c29249478c72 0x252e18d83449293 0x14ae1e083c30a55 0xe6a1e1c3c30a49) (w 0x37c144494d87e6 0x16f43788708929f 0x1c26201840e8de3 0x1ac24a8c8570825)) (q (w 0x2944a049538df2 0x255e0da834c92ab 0xeea4acc8230a49 0xda41d3495b86f6) (w 0x17f440843698752 0x15f24afc7bd12bb 0x25862f485e50492 0x25324b1c5750c95))) (q (q (w 0x1594292494d809e 0x784144435386a6 0x198c32f860d1266 0xf5c1e985348acb) (w 0x25960f4829287af 0x105a4b3c4f3085d 0x15924b4c35d0152 0xa2c2a245658b6a)) (q (w 0x3c2145c5d90a86 0x144a4b5c0050c62 0x13be277896d87ea 0x25be03180c50265) (w 0x1c6a389c31b0e25 0x10522c2c5850b12 0x14942c386e910fe 0xe1a20ac5850ba6))))) (q (q (q (q (w 0x10cc21a84e70086 0x11a407c885e8b0b 0x1c6e1ef842e8dd3 0x15f242fc0ff0865) (w 0x245c16e453d8a7a 0xf9c1c3491785d6 0x1bfa4b8c4350866 0xfc099497381da)) (q (w 0x1a341af4975825a 0x9bc29449778c02 0x109c2a2426f8826 0x208c13744278a86) (w 0x212c462426f90ae 0x92416a481b9036 0x25e61f5857c85ab 0x12120f9c1f3121d))) (q (q (w 0x22a2242c5bf0b2a 0x90416e497b8b5e 0x69419083470bd6 0x5dc2f4497d9182) (w 0x209c376842892ff 0x26060d7834c8853 0x104a388c1c10e21 0xd5420b4983915e)) (q (w 0x77c4504985889a 0x228614182871272 0x123e245848f0821 0x21ca4c3c0e70849) (w 0xaf61a68347057a 0x222a439c8290e05 0x1c6408b488b8336 0x26260df850e8e33)))) (q (q (q (w 0x45a44ec0611139 0x21dc13a498b8146 0x17ac125818490ef 0x263619088ac830b) (w 0x32e06583650831 0xd9606a84690865 0x5820ebc1d704f5 0x13b42f5407380e6)) (q (w 0xaf615e827a82c3 0x9d24c7c4e712d9 0xbbc2eb49918162 0x1b6e36d86c49327) (w 0x1baa4cac3f70a25 0xf9c21a46eb8c2e 0xa7414349978866 0x266e13080df1333))) (q (q (w 0x266a1c1c3831049 0x6e4288499d861a 0x26863518396933f 0x268e21780450865) (w 0x4a224cc499111d 0x16642b8488f80ae 0x246648c85d6934b 0x9d24d3c2610d55)) (q (w 0xfe428649a984c2 0x26ae21f85bc8a1b 0x126a4d6c4e30935 0xf8c2f549af89ca) (w 0xc0414349b187c2 0x26ce2e086f88603 0x59a4dac387085d 0x7fa4dbc1b10182)))))))) (q (q (q (q (q (q (q (w 0x16409849b983de 0x157a4dec0fb1377 0xc6c14849bf8902 0x270e15c85d69383) (w 0x4c24e2c5550b7d 0x272623e89c780d2 0xa224e5c4e90bc9 0x9042bf4835906a)) (q (w 0x219612988648aff 0x14d429c823503c5 0x284059860e83c7 0x26b625b89ac8a73) (w 0xfd44e6c3f90775 0x153e2a78808939f 0x83a4e8c2a90b79 0x840fc42b98572))) (q (q (w 0x8c0fc40218052 0x7c4b540238056 0x9d413c826104ca 0x154c36a4029881a) (w 0xc6c48b83468aa7 0xa2401e842493a7 0x1c34381867d104e 0xf4c1bc49d581de)) (q (w 0x275e4a385bc87a7 0x1b0421049d9822e 0x7e2360c3710fc6 0x42c434421d843a) (w 0x27761aa852893b7 0x21ea4a3c9470239 0x12410149df862e 0x7b4049810e93c3)))) (q (q (q (w 0x27960d4834693c7 0x18624f3c1cf03f5 0x65c08e4619894e 0x15141f4838493d3) (w 0x223e07d888e870b 0x16f24f5c3850da9 0x27be21f89ed853e 0xf3e1e782270ae1)) (q (w 0x120a354c47d0d51 0x120e096812900d2 0x1452095c0690255 0x171435543e187c2) (w 0x27ce030813293e3 0x246246bc04911ad 0x16a44d549198982 0x26de17389b69357))) (q (q (w 0x222a09ac09d0269 0x16dc369488b88a2 0x253622d894c8da7 0x261a4b8c00b12e1) (w 0x16a445449878b6e 0x10a62d9842893eb 0x27524fbc1b113a5 0x16dc41a49d58b6e)) (q (w 0x33400480d2906b 0x33625686128013 0xda2069c43f13e9 0x5aa016c3a7005a) (w 0xe9e2eb8369879e 0x184e4e882a90dbd 0x1d6a36fc1c904ed 0x209c41a49f5898a))))) (q (q (q (q (w 0x36c21248359052 0x16cc1b88449080e 0x9dc375852893f3 0x45c419881e8dd7) (w 0x8b446a85369067 0xdc429a422d845e 0x39c08c422f8a2e 0x17bc40948d58546)) (q (w 0x1e124fec81113f7 0x1eb440c89ff9256 0xa9c13b4a018ea2 0x36c2114a038b16) (w 0x3f407a800c940b 0x2c00380d0940f 0x198436784e09413 0x16cc1b884249417))) (q (q (w 0x180431680b4941b 0x18541ea83988c5b 0x2e40964a0f86da 0x242c4d54a1181ea) (w 0x4ca509c6ff1217 0x1fc250ac475037e 0x1e1a26ac4d509a6 0x135626a877909a2)) (q (w 0x1de640085510f9d 0x1e823f8c5f91021 0x17b23d0c5a90b56 0x16dc3f64a178af6) (w 0x1f3a3d0c7a10f56 0xf8428747ab87e6 0x3a4077862c87c3 0x13b428847ed81ce)))) (q (q (q (w 0x7bc4874a1987ea 0x91c11182b89437 0x60c0c0816502ce 0x6061be884682cb) (w 0x2a4307869b06f1 0x24fc08d8117006e 0x2a41ad84128447 0xde434a86610c0a)) (q (w 0x5bc1418939007a 0x215c41389870446 0x1c0c26c867d0c72 0x26ac509870d0e0a) (w 0x88e15180e10802 0x91e1fd83f70775 0xae607081910235 0xd6e306865903c9))) (q (q (w 0x1bba1fbc5390765 0x145c117835504de 0x15c098426f8b66 0x1a5616e88da8cc3) (w 0xc843a086b90e79 0x27b246dc2f70636 0x940fd49ed8b56 0x111c20f40258402)) (q (w 0x117c22a87de943b 0x2ac051875e943f 0x89c112816a8ebf 0x237646e852482d7) (w 0x212510c441103d 0x288e02e893100e2 0x896112821f0691 0x169426d836d1439)))))) (q (q (q (q (q (w 0xdcc29c86a4943b 0x3844194a2586e2 0x5dc2f64a278322 0x28a616489908bdb) (w 0xa1a515c351113d 0x9842db829d01ce 0x185c42b88a6945b 0xde2453c70d0e0a)) (q (w 0x792517c8d90d16 0x23c0994235846a 0x2ac08c4a318262 0x28560638a149467) (w 0x16344c34a3580c6 0x3a42114a378512 0x128c25788d89473 0x39c4a189869477))) (q (q (w 0x1c0c413870d0cfa 0x9c61388416947b 0x85e10a82170a4d 0x22b251fc9a31369) (w 0x11c1c348ad8652 0x29060e281fa808f 0x78e0f1860d0cb1 0x115415280ab1219)) (q (w 0x15602a81309487 0x243605583551219 0x1c261aa84a10e11 0x36e06d80e50c1d) (w 0x28da072c891070d 0x28de0738037006a 0x144428783fd090d 0x291e01e860e948b)))) (q (q (q (w 0x195209dc2b30275 0xd2a315c1e50c56 0x13144c94a498632 0x29360e281f89497) (w 0x214a527c46d138d 0x39421b485386aa 0x64407089d881cb 0xddc2124a518b52)) (q (w 0x24a2529c0db0c1e 0x1b2c2594a558b3a 0x1b3425946658cca 0x109420f80db091e) (w 0x104c1e08703104e 0x1c1442b84010822 0xec61d884b294af 0x1fdc3d488ad0f01))) (q (q (w 0x1c241bc4a59914a 0x1c26307869b0766 0x296e1d98359081d 0x1e6c3b988ad0f85) (w 0x50c4e74a5d8f6e 0x6bc27881830a22 0x1b1c1ec865c8287 0xf0424784b314ae)) (q (w 0x215c20084110826 0x137452e4a578e0a 0x4ec0464a5f89b6 0x24e41348197031e) (w 0x18fc30f860f00a2 0xd541ae8a370766 0x20c446a848f0782 0x261c1ec84110826))))) (q (q (q (q (w 0x39c510843f0802 0x13141d348d58b52 0x7742a349398372 0x6940dc877a94c3) (w 0x1fcc49c880494c7 0x16743d64a658ec6 0x5c1c7868e94cf 0x123c212811907b2)) (q (w 0x104420983c11442 0x22b43cc438f8802 0x28863c4876f0f1e 0x81e16c82070d01) (w 0x24e2340c15704f1 0x71c13c493985de 0x35442a4a69858e 0x145c4d98a5694d7))) (q (q (w 0x183c1bc819704ca 0x4644ec803700a2 0x187c06d868b084a 0x16a426d83b311b2) (w 0x1c0c413870d0c72 0xd7424784110782 0x1004055841306aa 0x10fc4d5870510ae)) (q (w 0x1a2e18d85e88c3f 0x26ce39f859d0ea1 0x29b63a088ad0e79 0x1e743ba88ad0fa9) (w 0x29c62ce87c094df 0x143a11cc2390c95 0x227a0a1c143090e 0x1be2325c35706da)))) (q (q (q (w 0xc5c1074a738562 0x29d614a83178622 0x2bc25184af113d 0x28942e286f8913f) (w 0x10041aa83510c96 0xdb41af4a778142 0x1b1c365865d0d22 0x1a9a32ec3c10966)) (q (w 0x199e1b683710cce 0x1a3c34683750a31 0x172c37c866706be 0x145228cc3c10cba) (w 0x1d343fb83fd08fa 0x236232ec7350f9e 0x1d8a333c4ad0942 0x1d72346c7f3098a))) (q (q (w 0x1eda348c7c9098a 0xc0c32f46a793ea 0xeb41d842fb85f6 0x104c1e089768763) (w 0xac435746cb8822 0xad437c42b1891a 0xdcc3254285850a 0x3ac29c42b586a2)) (q (w 0xd4415a83b3084a 0x137426c80a10802 0x192e0d5875486a3 0x1ef43d489f70ecd) (w 0x29e63a689f59026 0x1ee253dc5990e95 0x143a53ec7a50d16 0x27dc3b54a7f898a))))))) (q (q (q (q (q (q (w 0x20643e087510f5a 0x27de132860e9033 0x1092046c0e90119 0x18c41ec84dd01e2) (w 0x100429c80050766 0x32078c0a10166 0x1684402463181f6 0x1a2c3c54a818f2e)) (q (w 0x227a541c7990f12 0x15ec2f2409f813e 0x24de0748936913f 0xa12542c5790775) (w 0x213c3cc428584ce 0x29ca543c76f0f16 0x2244b54a7384ce 0x1d240d7873c8113))) (q (q (w 0x6fc3b0496b8ff2 0x85c16b4a898362 0xb5e1738346842f 0x104a16ac2d50bd9) (w 0x29b43a945ed813e 0x29fe23e8a7e94db 0x2a2e25b84c10775 0x26c1ac8a530765)) (q (w 0x10044b48411081e 0x1d9a529c43f0b52 0x1c92546c7bd034a 0x68e0d181ad034a) (w 0xc8403c86c3068d 0x1d4c39e874112d6 0xc8416b40798e86 0x286c3d441ad834e)))) (q (q (q (w 0x23d4194829285af 0x202416b87730f36 0x1e040d687668e4b 0x1ea247ac0a50f7a) (w 0x15d429b81dd121e 0x258a29bc93d0bd6 0xca414985eb03ba 0x1bb429b87730f36)) (q (w 0x100447a84110d62 0x1fdc28b843f0b52 0x1e44fe84cb0e4a 0xb6c43240798fe2) (w 0x14de1a5834705b7 0x1d4c39e896b0642 0x6b43b547258e86 0x8e247ac7850ff6))) (q (q (w 0x159c45086630502 0x99c33f82170ba6 0xddc35586010c1a 0x1c5c41180e70a2e) (w 0x61c17b8536842f 0x28dc01e811b0506 0x16a447a82170e12 0x18e433e80e704d6)) (q (w 0x261c4b486ed0e1a 0x26c0528703104e 0x215c20783590822 0x100415189ab0e0a) (w 0x1f0210bc7bd087e 0x85c409423991ea 0xd641ec8a0b0922 0x215c413840f130e))))) (q (q (q (q (w 0xa8c4d587050e06 0x10043f880790e4a 0x1a2c3d44079887e 0x23145298222842f) (w 0x1c143818857104e 0x16a420082a31356 0x85c3de4223887e 0x1374265874d0446)) (q (w 0x1e6409807909b2 0x1dba140c68b0e81 0x2ac1bbc8c712fa 0x19fe4e887948a6f) (w 0x1c2620888570e0a 0x16a420082810a6e 0x2ac3ca4537887e 0x1c1442b84110e2f))) (q (q (w 0x14dc3a682a31356 0x1e4265843f0802 0x2ac48889d08a6f 0x23d63c587431143) (w 0x1d4e3cc88a10ea5 0x215c06683f70821 0xa7c4f689d50e0a 0x1d4439f828104c2)) (q (w 0x10042d4843f11ea 0xa0612982dc819b 0x1e243c781b913a5 0x1c241fbc0ab118e) (w 0x137426c80cd0446 0x23d43a9853709a6 0x10fc2d4840100f2 0xb6c4f240798996)))) (q (q (q (w 0x3363c0832110da 0xa7c4ea42db80f2 0x25f43b3453784c2 0x1c263ca87810162) (w 0x1fee3fd86a90fa5 0x244616d84cb0e11 0x94c12b83250f01 0x1e544f7893d0696)) (q (w 0x215c38283258b52 0x1fc44b589110822 0x132c21f840105b6 0xe5216dc0790222) (w 0x29e2488c3d907aa 0x258e42b870513de 0x14e216dc2db0f79 0xb6c4fe49698a6e))) (q (q (w 0x274e0df87f685b7 0xd2c1a682e51041 0x1b0c410834693ab 0x27564ea825304ae) (w 0x274a529c7f7037e 0x1c144f64a8f89a6 0x2c44628a7910ae 0x283253cc7950f9e)) (q (w 0x100453c484b9096 0x44404b86a9087e 0x27bc10b4a798fee 0x1c14548c5a90f2a) (w 0x2a3c53c841110ae 0x134c265843f0802 0x1e416d84d314a6 0x1d9a03cc7bd13fa)))))) (q (q (q (q (q (w 0x1d340eb80a505ce 0x1d5216dc0971002 0x298e5318761035e 0x85a16dc07905b5) (w 0x26ac4fe874d0546 0xb6c20888570e0a 0x85e265843f0802 0xd1c1a682571041)) (q (w 0x1c5e38b874c85b7 0x19fc3a64a79842e 0x29e420888570e0a 0x10fc2d48401042e) (w 0x19fe41085e8842f 0x103a53cc5a11001 0x1f3c42b882706a2 0x2a4435487050e06))) (q (q (w 0x6c43f887f70e12 0x10043ca80b10ece 0x25c265843f0b52 0x22040588a888e13) (w 0x85c53c8708951f 0x19f435c407980f2 0x1e440947098e1a 0x1fc45298a9080f3)) (q (w 0x104442b87050996 0x1e44fe8401087e 0x138203cc7bd042e 0x2a1a10bc3ad075e) (w 0x215c52d43ad8b3a 0x27b429b87050a72 0x10041d680ab0e82 0x1ea21d6c68b087e)))) (q (q (q (w 0x1a2c2e489b30546 0x296e4f78740875f 0x26ac1d78a7993a2 0xebe20888570e0a) (w 0x134c26784cd075a 0x1a2c21f85a90802 0xfda1d6c4cb00f2 0x16741bb43f78b3a)) (q (w 0x88e26c822286ef 0x25c3c78939118d 0xddc26e8222899b 0x172426589b307ee) (w 0x1d2449c873a8447 0x25c11180ab0162 0x299c54142238a36 0x1a2c2e489b30546))) (q (q (w 0x104442b87051356 0x1c1453c8401087e 0xeb4111841110ae 0x10fc2d484010d16) (w 0xd0a111c0790996 0x16743a9434390ca 0x16a4200822306ef 0x1d8a111c079087e)) (q (w 0xba40eb877d12fa 0x1d3405280ab0f2a 0xebc26984cb012e 0x88c21f85a90802) (w 0xeb626580790d16 0xebe05585990f21 0xebc17481d714c9 0x172404b8a7b014a))))) (q (q (q (q (w 0x16a452d89b283af 0xa8c2cc87a4875f 0x215c38289ab075e 0x1a2c1d681d70822) (w 0x1724265843f0802 0x10041bb822300f2 0x75e03c843f0b52 0xb6c111c2df10c9)) (q (w 0xdde3b781a910da 0xc944f781a90ee1 0xeb6432834a864b 0x2a3c17ac2f505b5) (w 0x220417a43af8b3a 0x1e8c0df82f487ef 0x1c142ce83f713de 0xebe1d7841110ae))) (q (q (w 0xfde17a81a910c5 0x22cc42b87050649 0x134c066837707ee 0x75c21f85a90802) (w 0xebc26580790d16 0x10fc2d484010d16 0x1e60eb80790996 0xd1c0ebc31110c9)) (q (w 0x21943874325869a 0xc941bbc2df1242 0x1ef403c8812875f 0x133e2cc83a680f3) (w 0xf8c09088910af9 0x1d02090c5110a1e 0x278a387c7890156 0x83c15f829302f2)))) (q (q (q (w 0x10044b448638d6a 0xdc2124881887e 0x17fc03c49698c1e 0x3844b482b892fb) (w 0x16a420082ab0136 0x291c21242b9887e 0xbfc07688f3126e 0x1f4a4b4ca0b0766)) (q (w 0x4a43548049141e 0x10943c280d50356 0x16a420083d909ba 0x24a403c49e3887e) (w 0x4ae23e812a93df 0xbf4299c53303c9 0xbf620e82870512 0xae650582b90765))) (q (q (w 0x283e3a480ab0f1d 0x7a400682e103a9 0x215414981070202 0x295403c41d58652) (w 0xbe42e386aa8653 0x22c49b842505fa 0xe05a87ed0006 0x25a2045c3730849)) (q (w 0x1f3a05ac4dd09b2 0x145c29447ed8d52 0x616195818492d3 0x181a523ca0d0ffd) (w 0x2c439f460787de 0x104252dc8c70e76 0x26ac38288570e2e 0x1e419486f514cb))))))))) (q (q (q (q (q (q (q (q (w 0x285a53cc401087e 0x6cc53f432b8656 0x1fda50bc78f1192 0x29fe21280d50256) (w 0xbf453f4a8f87b2 0x2a3c50584910d56 0x21140f242fd8da6 0x81414283d907b6)) (q (w 0x1be424885c71416 0x133a142c6590dda 0x9cc16082fd0d22 0x16a446282850a3e) (w 0x209c30b89ef0b92 0x85c0a980970e06 0x183432c88810dae 0x284207801d0a6e))) (q (q (w 0x10fc38288570822 0x98436988850802 0x26ac386867d0f52 0x25f403c83290dea) (w 0x354523428594f2 0x133c17181850656 0xa14346877d06be 0x1b5c3698217110a)) (q (w 0x285c44082610d26 0x1c3433e84cb02a6 0x7404b8703104e 0x1c1442b8411081e) (w 0x1e419486f51356 0x27bc53c8401087e 0xeea10bc7a912fa 0x13bc28788fb096e)))) (q (q (q (w 0xd6405a876f0356 0x1e3c464879108fa 0x1d9a142c4cb0802 0x16a410b82850162) (w 0x209c386867d13de 0x1044207801d0e06 0x1bd44d5870510ae 0x100421f80790652)) (q (w 0x763d4897d14f2 0x1d8210bc5750bd5 0x72142c8850c96 0x7640989ef0b32) (w 0x10043ca82a714c9 0x6cc3b342fd887e 0xd6605887f70657 0x1fdc3c083510fd9))) (q (q (w 0x1044207809706b2 0x1c143818857104e 0x1a143ca82a71356 0xbf421f85a90802) (w 0x1e4194801d0bfe 0xb8c26742fd8996 0x3dc0d0848286b3 0x320d0c4fb09aa)) (q (w 0x4a40b28061027e 0x1f541a8878701ee 0x6cc262888f0d52 0x2c43b681a10ffa) (w 0x209c208840f012e 0x26ac382870310ae 0xbf43a98799054e 0x1e44f78329003a))))) (q (q (q (q (w 0x16e4200841b0812 0x76265843f0b52 0x1e615582a10e81 0x1daa09fc4fd0039) (w 0x1e6a0b2c78503aa 0x6863b887a3035a 0x10044c382a31215 0x6843ac41ad887e)) (q (w 0xf642fd8725035a 0x74256848b1416 0x18e441382b885fb 0x294438687030152) (w 0x122c21f80791356 0x275203cc4dd003a 0x1e43cd82b98372 0x183a03cc7410f46))) (q (q (w 0x46c49f80a9146e 0x3b421f85a91062 0x23541c7411b8546 0xa0c01e86090152) (w 0x209c08d816f126e 0x1c2c33e863910ae 0x26ac38687050e06 0x10fc2d481ad0546)) (q (w 0x1e43a6811b81da 0x12b426e83b311b2 0x1cea03cc01d0916 0xecc03c87590236) (w 0x12b417e84dd11b2 0x1e6408801d0916 0x27641ec81891415 0x2940d680e70546)))) (q (q (q (w 0x12c425787ad0ea2 0x122c21f85a900f2 0x1e609f859d003a 0x68217ec35d0825) (w 0x16743ac8a010bf6 0x68609f80790222 0x684194c4b114cd 0x167411c41a1803a)) (q (w 0xe6c2ce87fa8473 0x104c04b80030026 0x19f442b88270d46 0x1c3438287030e16) (w 0x195c11c82a11356 0x1b3c36886990c5e 0x138425683bf0782 0x10fc2d484011416))) (q (q (w 0x684088801d0916 0xe03c813f050a 0x3044db82e70579 0xd4624e87bd057b) (w 0x27543ad435f850a 0xd7e2fd828506be 0x304241859d13c5 0x3542dc841b0812)) (q (w 0x16a41ec843f084a 0xd5c1ca40c18802 0x3043b0850f046e 0x109407780e90c02) (w 0x1c0c38588270d46 0xec415086c71356 0xf641ea835f0472 0x16a420082850006)))))) (q (q (q (q (q (w 0x7424e84cb087e 0xe0d08079027e 0x1f02060c1ab0f01 0x20420d0c59d13aa) (w 0x7400184b10b3a 0x8e609f87f68007 0x6cc1afc5fb0eb5 0xd42248c4b1037e)) (q (w 0x1e411c84910bf6 0x27541af4351803a 0x74258849106a2 0x299c1a8c23900f2) (w 0x12460df8a7086bf 0xb3419d82510e69 0xad451781df10ce 0xf413380af0826))) (q (q (w 0x1b4c49b80b5084a 0x19f442b882711e6 0x1c3438287030d12 0x124415082ff1356) (w 0x6cc0de8767095e 0x10fc2d48401030e 0x3b426e801d0916 0x21c415e8a708923)) (q (w 0xe6c2ce87d2857b 0x18b404b80130d52 0x24dc2098425007a 0x215c41386a311e6) (w 0x1c14381870b0cfa 0xa8417f89ab0e1a 0x19941df83c1057a 0x127421f85a90802)))) (q (q (q (w 0x197215ec0ed0222 0x219c166833b04a2 0x104c15a8a2f03be 0x109401e8267015e) (w 0x23cc36980b5126e 0x1a2433e8857104e 0x26ac38687050e06 0x68415082ff031a)) (q (w 0x3b424882bd095e 0x137411c835106be 0x100403c81110006 0x122c24e843f0b52) (w 0x218a001c13f003a 0x9ec0e7817705aa 0xb840bb896480f3 0x294203cc07905e2))) (q (q (w 0x7b400640b58556 0x1a2c3de41a18526 0x21aa128c4cb0006 0x99e193817705c2) (w 0x43c170809302cd 0xa5414981ed03d2 0x17ec128410f84ce 0x87610e827a83db)) (q (w 0xa4c0918177039e 0x18410e4123852e 0x3ec434421d839e 0x25c03c810e81f7) (w 0x59434587c1016a 0x106c0a9859d03aa 0x1e1453589d880f3 0x16a43e080b50556))))) (q (q (q (q (w 0x43e0c3868b016b 0x27543e081990169 0x21c4052859d021e 0x1e621f89b300f2) (w 0x4ba05ac28f0bd1 0x72a087c06908fa 0x208c2098529015e 0x24bc3f186ef10ae)) (q (w 0x1ad4108810f0fa6 0x7bc4068517016a 0x10fc200812303ba 0x32057ca810b42) (w 0x2e4062811f10d2 0x12bc37b8651015e 0x167450081b310e2 0x8e40f680790222))) (q (q (w 0x9f4265801d093a 0x87400640af8006 0xa5c14980f302ee 0x1bcc02489a0821f) (w 0x2d43f183710252 0x43c0ee81ef101a 0x2a0444787fb06aa 0x3ec00640b5887e)) (q (w 0x2bc05a80b9018a 0xc0f680790b3a 0x7424e84cb027e 0xecc08d8a0a8007) (w 0x122c25384ad0cce 0x1e60d683d9003a 0xb6a001c0030f29 0x4841ac40af922e)))) (q (q (q (w 0x2d62f483270bca 0x104c1ca8373013d 0x1c1438588570d46 0x14204fc43f0802) (w 0x63c1aa835d006e 0x45c1c784250232 0x199c505861d01c2 0x104c25684a70916)) (q (w 0x4ec04640518802 0x104c00f8609126e 0x14dc130888104ee 0x10fc2d48401053e) (w 0x1c3430b867d0e16 0x2e631f870510ae 0x16a446a80e7071d 0xfdc3ad40fb887e))) (q (q (w 0x14e4209410f8ed6 0x282c27083c10dae 0x2e4364411b8916 0x122c08d83b10d9a) (w 0x215c200843f0a6e 0xc840a140b98e0a 0x1dc43ac879b034e 0x1d0c0d380ae823f)) (q (w 0x6e43b941218e7a 0x2bc3de4123834e 0x48e11c8123025f 0x47c09188550ea9) (w 0x1c0c413842501aa 0x16e4200841b0812 0x1274265843f0b52 0x122c2568a0b07b2))))))) (q (q (q (q (q (q (w 0x47e11c84fb003a 0x47c4e881210e75 0x8e4001843f0b52 0x84c16c411f8bf6) (w 0x19340cf82630102 0x47413b82790d06 0x5c00f801b0d9a 0x104c1ea83dd0762)) (q (w 0x185c31388570236 0x1c3438280010c72 0x2ac4e882a914ae 0x7421f85a90802) (w 0x6e11c84fb0006 0x194c31481e70475 0x14d419b8333058e 0xf741ed86c704c6))) (q (q (w 0x9dc501827907b2 0x433284b3023a 0x295c1e08017003e 0x215c37684130036) (w 0x1c1438186390c2e 0x2ac4e882a90e1a 0x16a4200811f14da 0xc00e848b087e)) (q (w 0x2ba000c23909f6 0x1cec3a1801b8372 0x14417e8a568103 0x18e442b8827071e) (w 0x38438687050e06 0x100405589d10552 0xc00e843f0b52 0x1d3426e823909f6)))) (q (q (q (w 0x6bc3b840018002 0x13ec52e868b00a3 0x1dc4427879a823f 0x4843458a5c8243) (w 0x13ec2658a5909f6 0x6244ec41218472 0x48e2d482a901c2 0x405881210e9a)) (q (w 0x1e6a000c003087e 0x220c090c759015e 0x1d6a09dc4fb0eb2 0x1ec209fc1bf0366) (w 0x4ba0a1c861138e 0x1a2c3ad412f827e 0x409d84cb025e 0xdc08d412f8472))) (q (q (w 0x215c488839b072a 0x46e38586a30e0a 0x27da045c0eb0115 0x3c4209827506ae) (w 0x10fc2d484010116 0x24a2075c4dd0766 0x127426587a9016a 0x8e4000812f0656)) (q (w 0x9641ff40f1803a 0x7143b281ef03f2 0xe6c295822f0092 0x16641de83c10ec6) (w 0x8dc1f784dd0cca 0x15d41f1817708fa 0x17a428785110eaa 0x17ec3b588ad0bca))))) (q (q (q (q (w 0x1a8c19580f10eb2 0x1c0c38588230dda 0x4bc15389ab0e0a 0x1274265843f0b52) (w 0x13ec001801d0916 0x52a078c0010472 0xeec448849b01e6 0x142c1fa83f90afa)) (q (w 0x6fc27d88610f62 0x3c304412f8356 0x35409ac687026a 0x22c11787bb1122) (w 0x230c35888270dda 0x166453e812f0716 0x23642ba83270646 0x1e6c52f85e50bd2))) (q (q (w 0x16a420087c1023e 0x122c24e84cb087e 0xc058815309f6 0x7407884af0962) (w 0x47e0008239037e 0x4be19d824f0e69 0x1a3c53488670606 0x7c06084dd01d6)) (q (w 0x209c514827904c6 0x1c0c344861710ae 0x1b844d5870d0e0a 0x6f408f82a70592) (w 0x10fc2d48401030e 0x408882390916 0x3c425780030162 0xbd43d640c1803a)))) (q (q (q (w 0x1c4c4ff411f8f36 0x59627d811f14ba 0x22420cfc68b0f81 0xe543dd841d026a) (w 0x209c350826f0116 0x27c35886b71356 0x166453e88b91186 0x15d423e886107de)) (q (w 0x1a2c2f2850f0a22 0x137446c811f033e 0x10fc2d4840102ca 0x13ec245849d0996) (w 0xc05880010472 0x7407884af0962 0x22443bf409f8182 0xf6c212853501aa))) (q (q (w 0x1f3a09aca0b07b2 0x4d4075850f08fa 0x28a42c587a91256 0x185c42b88270dda) (w 0x26ac38687050e06 0x30404f82a70592 0x408880f1095e 0x132c21f85a90802)) (q (w 0xc00e848b093a 0x143a000c23909f6 0x1ec204fc4cb08fa 0xb4441640c1815e) (w 0xd5c014885b0c02 0xa7c08d840d06aa 0xf544f6870d0c2e 0x3ae256848b1416)))))) (q (q (q (q (q (w 0x3ac060c0c10eb9 0xf6421280e9013e 0x122c24e85a91416 0x209c200853709f6) (w 0x12b421f89ed0e06 0x403c874d027e 0x1e611c801d0006 0xecc2e7888104e9)) (q (w 0x98414f848b09ba 0x10fc4f6870d0c2e 0x17ec03c409f895a 0xc000801d013e) (w 0x195429986f880f3 0x28444086050d5e 0xc141e084130166 0x199414484250612))) (q (q (w 0x2e426e80ed0d72 0x7424585a900f2 0x14dc14f823909f6 0x1c3433e82610802) (w 0x1c0c413870510ae 0xc21f800113da 0x1be428f81cc80f3 0x183c30086af0c9e)) (q (w 0xb0c0aa82cf011a 0x216c13a8413003e 0x215c03c80b10962 0x1c14381870b0c2e) (w 0xa7c29b82610e1a 0x1004001800113da 0x74245843f0b52 0x6e417783248003)))) (q (q (q (w 0x761118a488007 0xeba03cc1410685 0x4409408d837e 0x27e06a80d28003) (w 0x1fc205cc87d0f51 0x3c63ca80eb8b3a 0x46e06a887d0925 0x218a09aca1b0af9)) (q (w 0xc6c1a2825304ae 0x296c04f86b48283 0x1d440a082ef05da 0x1d4417a841b0e82) (w 0x100447a85f91142 0x27e135843f0b52 0x1cec38982ef0281 0x5563a087430ea2))) (q (q (w 0x5960708a8d0f01 0x69e249893d0529 0x3540708165023e 0x106c0aa82a91426) (w 0x3c404f84a9094e 0x2cc044409f8002 0x27e2ff809e8113 0x55607382a31425)) (q (w 0x404f81658e9a 0x6b62ce8794813f 0x1d9c0d882f50fe1 0x7361f485e48397) (w 0x1ef20eac38907ce 0x34c05881cb8396 0x35405c87bc83cf 0x12a40e541e783ce))))) (q (q (q (q (w 0x3c20e5c0f103ce 0x22ca0f3ca13053e 0xfdc3ca89ed1112 0x79c07687f1019a) (w 0x1be2066c43f0802 0x79e307851f0562 0x404f80cd0395 0x1b7c0f3409f8f7a)) (q (w 0x336209827704ea 0x48204fc5ff013d 0x54c3d1879b0372 0x1c5c15c87bc8243) (w 0x2043a441cb8fee 0x1e3c2d087f283cf 0x84600d878a83db 0x84e3b380a50e99))) (q (q (w 0x4069809f0396 0x846108878e8397 0x2754028c0e100a1 0x1e8c3a0879b0f12) (w 0x21f408d8742843b 0x72c08dc21d01aa 0x50419241cb813e 0x48420d87bd05ce)) (q (w 0xca43c442118422 0x1b0c0a0421d8eb2 0x88e48781e913aa 0x88c3ad84b114e1) (w 0xe9402281d48447 0xbb43c681f30d6a 0x1414024804f1242 0x4540a087290a0e)))) (q (q (q (w 0xd3c0c4871105ea 0x104c5108a830f2e 0x296c3ab878f123a 0x874111873f0f16) (w 0x1afc31c88570422 0x100420d881f0d8a 0x72c08d843f0b52 0x40b2809f0002)) (q (w 0x59652987bc8237 0xeea0e5c57b0bcd 0x59408d41d589ca 0x1e5452a8795013e) (w 0xdb415a85ec8237 0x596251843f0802 0x14620f9c01f0d95 0x172c25086f90a3e))) (q (q (w 0x1044209841f003e 0x84642d82751246 0x104413b80cd03e5 0x27c3fb41f38826) (w 0x88e0e38272843b 0x190c490422f858e 0x248c3a882f50282 0x1d0c040874110ae)) (q (w 0x284c40f82a90d7e 0x10fc2d484010836 0x1d0c43e87408103 0x4843ac42378552) (w 0x38406a81a68243 0x248c0f38121034f 0x26ac3828857013e 0x404080d5046e)))))))) (q (q (q (q (q (q (q (w 0x10fc08d821d0802 0x1e6c028811e8243 0xbb40a040518e82 0x69c3a1875105ea) (w 0x35420d80510d6a 0x87400080810242 0xb7403c40518236 0x7cc0b2841080f3)) (q (w 0x1e439d8a5b1246 0x107c2788183030a 0x209c39e896b11b6 0x3a433e861710ae) (w 0x1c1438180d501da 0x14dc3a18a130e1a 0x55414f826113da 0x10fc2d4840100a2))) (q (q (w 0x46c135809f0002 0x2ac3a64051843a 0x29ea040c11b00f3 0x4863a88411019a) (w 0xa9c50980e114b1 0x24bc2a9880c8307 0x1440c1874c83cf 0x60e000809f0236)) (q (w 0x13140c2c18506b1 0x9d4165812083e7 0x55413080e90102 0x209c20f803b0306) (w 0x1c14381861710ae 0xa9c4d58a130e1a 0x10fc2d4840100a2 0x27d2028c11b0002)))) (q (q (q (w 0x206028811b0162 0x1aaa060c13f0181 0x231415a8a250b86 0x3041b68667081e) (w 0x354413841f0256 0x284c38287030c12 0xa7c13089ed0a6e 0x10fc2d484010102)) (q (w 0x2cc05080970002 0x14408d80b1027e 0x4442d48963043a 0x206028811b0162) (w 0x1ce07980730d0d 0x1cc14c816b0d69 0x2d427684e50776 0x1c4c45686a70eb6))) (q (q (w 0x4fc088813b1032 0x1a9c44f835880e7 0x1dcc3e087bb09e2 0xdc4087813f015e) (w 0x209c20f812b0182 0x284c38180d501da 0x204039829f13da 0x100404b80b1027e)) (q (w 0x27c000843f0b52 0x206028821d0236 0x1ef2057c31b0fdd 0x2bc35a40c1837e) (w 0x35406087bd0f52 0x44fa84b101a6 0x43e0408051043a 0x185c42b88270421))))) (q (q (q (q (w 0x27b438687050e06 0x1004087829f04c2 0x27c000843f0b52 0x1ad2087c0810236) (w 0x1a1c1dd82990ade 0x2d405f84ed09ca 0x206438986a70eb6 0x44409f813b00e6)) (q (w 0x4862cc88c280e7 0x107c1b888910f75 0x4ee09086b1104e 0x83427681350bcd) (w 0x1c4c16d831b033e 0x7542874135823e 0x48423e8a1911f6 0x127442b81350f82))) (q (q (w 0x100440f80d30d7e 0x4ea090c43f0b52 0x2bc3e081430716 0x47c09080d50d6a) (w 0x100403981530182 0x20ba039c43f0b52 0x104c00f8215019a 0x215c42d82750822)) (q (w 0x1c1438180e90c2e 0x27b429b8a130e1a 0x43c039829f04c2 0x10fc2d484010102) (w 0x46c135809f0002 0xa62039c051043a 0x1d92040c4c502d6 0x2043ae83711122)))) (q (q (q (w 0x4ac3d486b51252 0x2c404b80d50656 0x43e27881f28183 0x13143ba84f10309) (w 0x48617183a6823f 0x79433182f91155 0x4d41158120826b 0x43c2cc877d045e)) (q (w 0x47c1b884c504c2 0x1c3430b867d1252 0x2cc30286550c1a 0x35409580a10076) (w 0x3040768285012e 0x26ac3818827083e 0x87420085a9087e 0x403982a71426))) (q (q (w 0x14404f811b0162 0x27e08d80b10ece 0x29a433182fb025d 0x7c30686090d96) (w 0x98c13c8029056a 0x28a416484a304ca 0x4440c381bd0656 0xec38686170d12)) (q (w 0x215c20084130822 0x10fc15389ab0e0a 0x3544e48a6e8053 0x3064e487d28143) (w 0x89c27280b702a1 0xa6405a808105e6 0x2840b682950646 0x3044e4879d0d6a)))))) (q (q (q (q (q (w 0x3542008411093a 0x20606a89c90eba 0x2332050c1e70f59 0x16643ff40b58b32) (w 0xd5405080b51122 0x354040838b06e2 0x206200841306d6 0x1e741ba88910f99)) (q (w 0x7c30489c911b2 0x128c1328279056a 0xa40408a290592 0xec386861701aa) (w 0x1c0c413841f0bf6 0x1440008a130b52 0x104c20883c1043a 0x1c1442b8401013e))) (q (q (w 0x46c03982a71356 0xb1c4174029887e 0x216c13a80cd003e 0x104c014826101d2) (w 0xec2fd809f0822 0x185c42b8827083e 0x284c38687050e06 0x46c03982a71356)) (q (w 0x421f85a90802 0x16744fe40019026 0xee11881e48053 0xa4a028c5f50001) (w 0xa8c07d407383de 0x27e2f780008103 0xa600085d90051 0x28639f85990999)))) (q (q (q (w 0x760d7801d0649 0xc4a014c0290f29 0x27941a680b584ae 0xb7c432891a8183) (w 0x3ee06080cd85da 0x26f2028c0510fed 0x4c1cb410f88fa 0x28aa009c3570826)) (q (w 0x2a4307411b86ae 0xd541c7409b8136 0x215c00940a98826 0x4e38586a30e0a) (w 0x203208fc6a513e1 0x2244090c7bb003a 0x3dc2f785f7025f 0x14ec01c8088826b))) (q (q (w 0x215c37684290826 0xfbc1ca869f0d3a 0x6ac09a851106e2 0x4442ef87810fee) (w 0xa421f85a90802 0x426f84d10996 0x27443a64039893a 0x1e420988570e0a)) (q (w 0xa421f85a90802 0x4d607d879a8113 0x17bc3cd80fb0f59 0x1dc43d181ab0bee) (w 0x137c26880890072 0x24943de40398002 0x4ba09dc1ef0113 0x3dc09d412f86e2))))) (q (q (q (q (w 0x14ec0ee80888277 0x3dc097813b0242 0x13442d487810fee 0x2262ef85ef09be) (w 0x1d2439e801d0ea1 0x1344135808911ea 0x1ac437688a109be 0x17bc01489ab054e)) (q (w 0xe420788570e0a 0x42d4843f0802 0x1eb40d580fa8113 0x1dc43d187410f36) (w 0x26ac15385ef0112 0x228420788570e0a 0x10fc2d484010072 0x426f84d10052))) (q (q (w 0x2c414281288073 0x27243e74089812e 0x1e043fb80f70356 0xe400084df09a2) (w 0x1d4400e87428073 0x2744094c73d0243 0x1e420988570e0a 0x16a4200809f0bee)) (q (w 0x426f8029087e 0x22244e8412f8072 0x9ac50787490826 0x16a42008039025e) (w 0x42688029087e 0x17dc00040398f52 0x204400e87bc825f 0x1e0209dc09f025e)))) (q (q (q (w 0x1fdc09d800109be 0x4d209dc00109a2 0x27c3d685f70356 0x134409d87710f46) (w 0x22ea09ac00109be 0x36c00b801f0d02 0x16a4154861f071e 0x10342688029087e)) (q (w 0x136c26b83c10766 0x1c3430b86390002 0x1c0c413870510ae 0xa421f85a913a2) (w 0x36c094874881b7 0x13441e08665025e 0x426d84d709be 0x4a604f81350072))) (q (q (w 0x13443a485f70241 0x228400084df0e7a 0x16a421f80290252 0x48604f81350802) (w 0x36c1e085ef0cc9 0x4d409087411142 0xa421f85a90802 0x426d84d709a2)) (q (w 0x17dc3de40398072 0x4862fa87f681b7 0x6fc192837713f9 0x4a600085d901b6) (w 0x384408801d0f01 0x7ea097c7bd0e9a 0x1d3209ac02503b6 0x4bc509813b8552))))))) (q (q (q (q (q (w 0xa400081290bee 0x1ea4028809f0072 0x46c307811e8073 0x24e2028c35706aa) (w 0x25c52d809f8b32 0x4a61428482823f 0x1dd43d880fb0fa5 0x3ee14281290256)) (q (w 0x1d243a1811f0ea1 0x3ee04b840901f6 0xe5430783bf0765 0x1c2c351811b0026) (w 0x7c28f89768027 0x47e20982770782 0x47c07dc0b101f5 0x9ac2dc841b0026))) (q (q (w 0x1b7442b86170a6e 0x135c2fa85ef0bee 0x10042ed86ab09b6 0x35451689370e0a) (w 0x42f08287083a 0x19f42d48261053e 0x10fc01c89ed0e1a 0x46c07d40138052)) (q (w 0x354009840f0822 0x178449b8287145a 0x16e420d84d709b6 0x98414f826b0b52) (w 0x1c1442b84010a6e 0x27b4386867d0dba 0x17dc01c8029087e 0x4e00085f50bde)))) (q (q (q (w 0x46e45582350bc5 0xd1c32f82c10445 0x1a9417b830b060e 0x19942e286ab0236) (w 0x224024839b077e 0x1824302865501b6 0x16a40598881081a 0x1a8c38f861704c2)) (q (w 0x287406a85ef0e16 0x215c0b2828506e2 0x1c0c41386150e0a 0x284c07484010a6e) (w 0x1b742fa829f0026 0x10fc4f6870d0cfa 0x1d3401c80290002 0x28741b880510826))) (q (q (w 0x100429b82610b52 0x554000870510ae 0x27b438188270c2a 0x4c50980e9087e) (w 0x14601c8029053e 0x1972044c26b01f5 0x55c0ac896b00fe 0xf4c25980530f7a)) (q (w 0x186c45581df0466 0x177432f869b0d9a 0x183c30486010b8a 0x7c10a86ab14e6) (w 0x9dc13a811f0782 0x100420d80890826 0x14424e885704c2 0x100429b85a90b72))))) (q (q (q (w 0x1b7431386170e0a 0x17bc2fb870d0cfa 0x18540aa80010bea 0x10fc4f68703104e) (w 0x4c50980e901aa 0x7e01c8029053e 0x103c2088a770111 0x185450980d5003e)) (q (w 0x17bc2fa801302aa 0x215c41386dd0bee 0x1c3438287030cfa 0xa7c13089ed0a6e) (w 0x106c00080290072 0x10fc2d485b90802 0xc9414088ec8003 0x151a00fc1b10027))) (q (q (w 0xe5a014c557070a 0x11ec2af40398d3e 0x14e0dc801280a3 0x237203fc3c10cc9) (w 0xf2c28840898a2e 0x100442588c48167 0x18dc371838e81b7 0x3a633b867b10ae)) (q (w 0x3ee2ac83810059 0x46e2ab857b0515 0x18408fc0570019 0x12e426183ba8253) (w 0x4be12f82008257 0xb8a09fc03506b5 0x440741438492 0x5562f9881282a3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1139534413736370333),(2,220453289377796),(4,954862087519273109),(9,106115154313373),(13,140202833617053),(14,1139534413736370335),(15,106115154288793),(16,96768164470917),(17,96768164536453),(18,127555161342085),(20,9187518997882446594182),(22,574473094970082794893888102536),(28,125732122559045669837373448),(29,1324114369768120326),(35,1035941177416278183),(40,16711950537),(41,123708011634845),(42,7969714099905612619911),(53,571695147521385064611347100862937682837521),(57,15503704247),(58,5801001898111737049873366395265028),(59,106113610014781),(60,83568588398613),(63,37480242601799905253564444),(64,583981373029937081151914220967024587382804),(68,2190757759856118258619976816033800),(69,846786653429897554816993058823),(70,1139534413736370329),(72,837758051981418645),(77,1842018978516606982),(79,1139534413736157332),(80,626455997190711291417698140181),(84,31243389005767658931994203340403706352030797971476),(87,1148524020133896352),(89,8744770122915042140320),(90,106115691323551),(92,140200685781046),(96,869298092914237593),(101,8117540287063193264261),(102,1139534413736419487),(105,36573474445607390108893204),(109,255046176864330880180107681814),(114,67103316016415100986638470),(116,51676131908086442891469407647510478868),(117,12147695713),(120,8120967220),(125,571997214891512034340801413255),(135,8301940157310452310151),(141,140204444541103),(143,84122438541444),(144,15033426041),(145,2454429080169601484093288356192276),(148,10268852361),(149,123709890871453),(151,8560316169883460108420),(154,8560316169884131492006),(157,83571004350517),(159,3763342978061292347396),(160,77076917076194252033368216),(161,1139542110183596189),(162,999920078253432979),(168,136346421878869),(170,17046675521),(176,1148548761964372158),(180,38083524784862568542208030),(184,2535556242401824443232662807896093),(186,100066162040855),(187,140200551833772),(191,77076142159802075190575246),(192,8523409192380991725769),(208,104465886756996),(209,725166955476254736),(211,55313005218724215127220247),(214,2072628),(229,140203236245679),(230,140202632405191),(235,106115691372721),(241,59485346393230877836646685712473702404),(246,123152013983796),(259,37479061866046405432672284),(262,1135011022027219100),(265,85772108210197),(267,140202632265839),(274,1067459227310989472),(278,59489240650537402473218025833338626086),(281,93696104703966975552249871),(286,869299193432563872),(287,864796143695265936),(291,123709689569425),(312,841827035254919523731119710245),(320,106115557105821),(321,11437260579666835849238),(347,1270082716897075218),(348,1148541612991094941),(363,140203236270134),(365,140200686092448),(366,106115557081245),(369,139100905914525),(378,140204712665248),(384,767561212105432901075004178454),(391,1040453574210543817),(393,106115691282591),(395,106115691372716),(398,7969862721992052097160),(402,106115490046112),(406,9408839382274747580574),(414,824242854582861956),(425,107599010100150317097787465),(429,3763342978061292322820),(434,1013431976378703895),(436,71637267518359673010102420),(449,1148544913069760719),(455,3813890259493122457932811898056132311214374932),(467,76472970796818189708927124),(468,8560262140434176327816),(470,106115624288416),(471,139101174423712),(473,224306412503116),(481,107598235323386772811522116),(487,15906668685),(491,108203214755541699263078479),(496,1013430876934627488),(522,63140865368410444705342629295335899156),(528,12617996333166656798742),(531,1121527164670107745),(532,1022571721747150195846537592854),(536,1013428127551529110),(546,11363577188362450542617),(569,102763306745121808962527252),(578,9187523506980571906200),(583,12544213862120780636180),(588,1013430327178428571),(591,136904768757913),(594,136904768675993),(631,8302007724501753921695),(635,140202162528415),(646,68010268698602297154412704),(670,1076488417872240814),(671,1148524020469334161),(672,102763306749625409193877524),(679,126451958227017),(681,127008962560183),(687,16711876809),(690,421967249968927848407219898209318868238340),(697,1135037413796184200),(703,139654017433777),(706,69521536635570077278847113),(711,15643388478538002350130),(768,213856219611140),(769,93696436745360301518741529),(770,216055242866692),(771,99139628564472732379062342),(772,218254266122244),(773,26296534923593984560586772),(774,222652312633348),(776,147890354372684),(777,2454463747326441678224943078383636),(779,3547445),(780,102763306790159455443656724),(786,3481873),(789,3763397025106856566790),(792,824242854582960260),(795,3514649),(796,3547417),(800,3416349),(801,17114259631),(802,3514653),(803,3547421),(813,128452426897000134244352014),(815,217707194990636),(816,972865490711134343),(817,222105241501740),(821,2531609),(822,3121461),(825,7674714817361918132360),(826,11474298200596664598550),(828,3449143),(830,3547447),(831,140202632290476),(837,140202632290487),(842,1013416030843027613),(843,3318087),(848,3481929),(849,3514697),(852,1013420427815624852),(853,15385134061506068627506),(854,15532708014095745040434),(857,1148541614534877334),(858,140200014872726),(860,93694961032856553415680031),(862,124523196739434889154707524),(864,255046176938117856474140295190),(874,127558852591799),(877,103669742742809814099181590),(881,3514711),(882,3121509),(883,3481957),(884,123709487833241),(885,2109620692288900960889202582781972),(886,3383655),(888,13245307245356535971896),(892,15237560108916392214578),(893,9371972920119111884869),(894,767577837123087575189492793375),(895,12618117933655130808342),(896,126451958227045),(899,869298094457749649),(900,113944468511401592092008479),(903,6715425574331791884309),(904,1139534413736370321),(906,3136320334185749331972),(907,98966247743509),(908,1866199586675050582155596822396948),(909,999917878962168015),(912,1866199586675050582155596822380552),(915,869283249304879120),(918,1148536666665377993),(943,954848886466486293),(956,125357748330601),(976,136353804632183),(981,109957673000977),(991,9150310206077084893214),(1009,13208332683068834390054),(1015,106115624181920),(1016,16912425057),(1020,869283249036984350),(1037,17115859209289541455071325853751853129),(1038,125732122559049518329397256),(1039,103367511432038939215175702),(1040,140200686117036),(1041,3416421),(1042,1148536666665377990),(1043,3383639),(1044,3383607),(1045,2393542236369772647757286555721750),(1047,3689546993467687747588),(1049,19608019702233996569353263451172159508),(1050,1022566885453503851782761398294),(1051,93696104730989123407880214),(1052,2039892),(1053,31133234447846165530722324),(1054,103366367693365725098336287),(1055,93089501971846011145134105),(1056,11363568183911840456729),(1057,9297884160865784561694),(1058,108203214782563847118823494),(1059,1013430327178879174),(1060,11474145060614866092052),(1062,9408852908468805836959),(1063,140202632290463),(1064,140202833797310),(1065,107598235323379625314820132),(1066,140200014766230),(1067,3416405),(1068,2454411750822624829774249354067988),(1069,11363739315200122454036),(1070,38386973855493776128655380),(1071,999917878961954969),(1074,12953534641),(1078,1148524019664019609),(1079,3088693),(1081,3088695),(1082,3416373),(1083,12580949705037439189012),(1084,1785062519713513823478733091405844),(1085,104465886994582),(1086,140200686051478),(1087,3514709),(1091,139102986403949),(1093,29319587378422851043532808),(1094,12544182333623511703572),(1096,15503646870),(1097,36572293687334791498874900),(1098,703187724824897537175839735820),(1099,1139516820409262233),(1100,1148541614467588279),(1101,1013428126947221654),(1102,972865490979594373),(1105,11363464596172743024676),(1106,17046642753),(1107,933434598162037657476048125972),(1108,292182262422707962826025254932),(1109,93696104730989123407880230),(1110,140202833535135),(1111,13134568226422340083780),(1112,2810167),(1114,103669742715787666243502102),(1115,2039860),(1116,8412616123095850721344),(1118,17046675553),(1119,869299744127836317),(1120,106114684543133),(1123,810733700538114069),(1124,8412616116498780954676),(1125,84630747904707702707920916),(1126,8412616117598292582454),(1127,127006076666023),(1128,11363577185613537116185),(1129,1026930671908069381),(1131,84630747841657307924733972),(1132,217709342736460),(1134,2190757759251544668348219971371016),(1135,103065279950113134065795094),(1136,93090424309049696622772249),(1137,314463369482712331315556114457),(1138,2039932),(1139,2793753),(1140,2810165),(1141,1785067471473744751977227037753366),(1142,869295345208918173),(1143,140203706032311),(1144,1866199586675567090989660689842196),(1147,66499000599473590939918484),(1148,8302025743848334500000),(1149,9335065929974206242976),(1150,8302007728900270194847),(1151,8302021240249377882269),(1152,12281241623),(1153,972865490711134341),(1154,106115489849489),(1155,1067459227176771744),(1156,127558852329543),(1158,8458014895210186520411667782082585),(1159,140200686051494),(1161,117661166788679),(1162,846786653983331405525146026057),(1164,9335065929974206136480),(1167,1013430876934242399),(1168,139101174472878),(1169,102763306749625409194074141),(1171,17114579007),(1172,16912425025),(1173,140200014766233),(1174,102767992528866555550384148),(1175,9298185943824139460677),(1176,106115355779217),(1177,1787959290313760772),(1178,968361341395042451),(1181,106115154305174),(1182,869299739899117598),(1184,15287907014040200980392813865637978132),(1185,93696104825568014184669206),(1186,6896269356938044451899889581867012),(1187,113944505377854945593819144),(1188,13134568226422474448964),(1189,1148524020469522608),(1190,99135754568056224505602065),(1191,767558489734897463723427094553),(1192,15384980920975722315796),(1193,12581228962302216781874),(1194,15287907014040200980392813865638010905),(1195,869298093987963025),(1196,15385071003414905503812),(1197,981902929958609095),(1198,16912228417),(1199,16913006689),(1200,140203169398990),(1202,12752183471),(1203,1148538315999994054),(1204,13134550211474074664996),(1206,8302034751047723458720),(1207,7969898762884168753285),(1208,8486475169636828758163),(1209,103367622112502831582208031),(1210,972865490711117959),(1212,131407076384942),(1213,314465183129844807774209490964),(1215,140202632208556),(1216,1013416031648350367),(1217,7221379650771543236786418746949652),(1218,102762421346446116274118676),(1219,103366404595866019574505497),(1220,8302034753247350628505),(1221,693273020434118520415205924886),(1222,140202833617055),(1223,8302007728900203421856),(1224,93090424327065744601137181),(1225,1139540462862344349),(1226,8302034751047723122833),(1227,118761685901462),(1228,767558489956258394258014412822),(1229,93696104730988573517668377),(1230,93696437024583479422345241),(1231,8302034753246813757597),(1233,122060287959175),(1234,139104127385772),(1235,126035018231857714196570165),(1236,11363464596172743024660),(1238,1139534415481462938),(1239,1148541614803345562),(1240,140201759989950),(1242,69521425955105635424600198),(1244,1044962119425228936),(1245,7969898751338826875015),(1246,7969898763983680381063),(1247,16711753881),(1248,1148524020133838998),(1249,1139540462862327995),(1250,136904701575369),(1253,140203706294487),(1254,1013429776953229513),(1255,123709689569481),(1256,113643491687322916674248729),(1257,106113677860960),(1258,140200686035104),(1259,10367615169857845919800),(1260,2454463747326441660198998019063828),(1261,14429905031),(1262,107598235323386772274618404),(1263,106115154436246),(1264,127555161325577),(1267,1044934631164846246),(1268,693273020434010430175254290440),(1269,70126220897290829648150662),(1270,13872496536165005320245),(1273,972865490711117957),(1276,12618036865012607426579),(1277,17046675577),(1278,17047715961),(1282,846786653651262990050518048787),(1283,118207768879236),(1284,954862087519248519),(1286,103366958002694580072947734),(1288,7969961813278951940243),(1290,8301994206003068993669),(1293,140203236270263),(1295,1117009261793714201),(1297,477901076598062975933941399685),(1299,19608019702233996569393809042360705044),(1300,93090424349583742737989661),(1302,11437373172956055117849),(1303,30830929165428868883472390),(1304,972865490711109768),(1305,693273021504043199033845661704),(1306,8301994210403799998597),(1308,846786653651262990050518294547),(1309,1783476585434300445),(1310,7646760601025529179849719768604697),(1311,8486502191785355886792),(1312,127555161341989),(1313,1032467685131204875410242707481),(1314,5030594721826793206153853552230545),(1317,1139540463197888669),(1318,96768164429861),(1319,968384431541919894),(1322,12147695681),(1324,544988335832481822),(1325,810733705034899477),(1328,127558852591655),(1329,869283245211238428),(1338,106115154411670),(1342,9408866420359413891126),(1346,1148549312122929356),(1347,8191165085933495549982),(1348,869283249036984348),(1349,139103322218702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2666258,get4 s2666258 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2666258 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea0abc5cd12b1 0x1afa0acc4e509da 0x17c4408415782ae 0x36c0ab8a0c82cb) (w 0x743b741578a2e 0x12c08c416b8f12 0x7641b3852c8307 0x21fc1c741858aba)) (q (w 0x19a433888270c6e 0xa20eac445033f 0x39c0ea41d983de 0x9e4335811683ab) (w 0x7ce200881a83cf 0x5a2108c51f0825 0x17cc3d841698462 0x88e0c88116843b))) (q (q (w 0x16fa115c1550f79 0x28c4318422f8aae 0x7dc14b42358262 0x16fc23f874c83ef) (w 0x75605581d4846f 0x1d820fbc1f70261 0x1a2a009ca890026 0x155c11b42398996)) (q (w 0x8ee16e82da846f 0xd3211bc2370fed 0x8ea127c1b105ba 0x94c1a5423b8362) (w 0x1f3a11dc23b063e 0x7a44bc4251937e 0x97e487868b11de 0x20842f389790bd1)))) (q (q (q (w 0x76a132c25704a6 0xe841004267804a 0x97a137c1ef0daa 0x1443fb425f9436) (w 0xa162c9880084e7 0x8ea145c593125d 0x1b6c40f423b8362 0x104c03f84108533)) (q (w 0xad61f783948563 0xaf6130829b0601 0xeb2163c56f0775 0x30417682df0626) (w 0x85410342cd8352 0x5060a083ae840f 0x23c431a807f12a1 0x11fc28942d5822e))) (q (q (w 0x88e070822285b3 0xd1a170c5930fe5 0x69446080b5816a 0x2d605a834c834b) (w 0x2d2066c1af019a 0x22d421140b5835e 0x179c1f585e885e3 0x137c0c4883285e7)) (q (w 0xa6217cc5af01c2 0x15f217dc4df061a 0x148420942fd848a 0x1afc30b885711a2) (w 0x1004073881f0d8a 0x3b417d43018156 0x542181c26105f7 0x164440741518b22))))) (q (q (q (q (w 0x16a414f8302860f 0xc8e16687808627 0xc9419183130f51 0xc1c3a685f513a6) (w 0xc9643282008647 0x1a4193c5990ef1 0xbb416f88cf064a 0xc1c0a885490646)) (q (w 0x17d43fa41518e9a 0xc4c3d383af037e 0xc1c0a882cd0efe 0x22440ba41518e9a) (w 0x12a426980d301aa 0x1fdc3b387810162 0x204c11d82f5037e 0x1d340a88809059a))) (q (q (w 0x15f20a8c1ad060e 0x166440042cd8482 0xc1c000854b05eb 0xc44192415182a2) (w 0x20840e543138526 0x20ca0e5c92105da 0xebc43d818701aa 0x1d9c17c87808647)) (q (w 0xbd2001c003003a 0xc3d482f58602 0x16a415480ab0fee 0x16742fa87950002) (w 0x42d482f48007 0x204c0a087a9035a 0xe00181110836 0x28608880ab0141)))) (q (q (q (w 0x224c33b851d0d55 0x16a42f085db145a 0x4200826101ce 0x1fdc05a878085eb) (w 0xbe600184d109be 0x2ac27e84ff11e1 0x132c20084d3150e 0x1cd2192c0e70546)) (q (w 0x2a2c0c3818f148a 0xbdc2bc87811056 0x1e542f485e5131a 0xc9440987f70e02) (w 0x44420d840901ce 0xbe400184cb0b52 0xc1c000859102a2 0x204c0a087a88653))) (q (q (w 0x44420d83290283 0xca60a8830705f2 0xcae409884f0f01 0xc1c17c83250005) (w 0x249c516432582a2 0x16a407488130f2a 0x54407382a30996 0xbe400183250142)) (q (w 0x5041948151060e 0xc1c17c81110836 0x4d2001c59d02a2 0xc043d440a183d2) (w 0x146c05085a90f2a 0x1ea2074c0010a92 0x284074879505ea 0x42a4851b10ca)))))) (q (q (q (q (q (w 0x7543ca40e9918e 0xc8a09ac5a90546 0x5062d487a9062e 0xaa43c4831712c9) (w 0x79a0a0c1350282 0x7ec0c380d5038a 0xc5c0f483af10f6 0x75600085490f52)) (q (w 0x7520b5c16b03d9 0x134409a816b0552 0x3a4432814109be 0xb7c17682c11242) (w 0x3a617482ef118e 0x209c31b887f0101 0x111433486711052 0x2843ca87a90103))) (q (q (w 0x42a4851b10ca 0x231c04087948143 0x4d616082e905de 0x16a4154819f04f1) (w 0x50618b887b01aa 0x7140a086430f31 0x21943d481e903f6 0x152449080a1026a)) (q (w 0xb7c17682c10002 0x3a417482ef118e 0xe0a883070006 0x9e2040c0ab0101) (w 0xa7c4d440a18a42 0xe00187bc81d3 0xac202dc05b01f5 0x16cc48a40fb90ae)))) (q (q (q (w 0x83c2b785d6826b 0x11940c0414185c6 0x5ae279843682a3 0xaf20c0c5ff14b1) (w 0x10f406d419f8b62 0x7562db8a3c81b7 0x3020f3c4551219 0x10ec0f940c18352)) (q (w 0x7ce2ac826e83db 0xc0a107c5b705f5 0x77c116426f8b5e 0xac62208a26845b) (w 0x69a091c0a30245 0x16dc17841a784fa 0xa662db8298857b 0x8b216fc1bb1445))) (q (q (w 0x112c091422d8b6a 0xb8e2ec81a68247 0x13ba178c3550825 0x13c08e42f58356) (w 0xa6c14c419d833a 0xa6613082ff01da 0x25b217cc199022d 0x17fc00142fb89da)) (q (w 0x20aa17fc307087e 0x20604083350672 0x215c16480a10825 0x64431a82d510ea) (w 0x28620080e10446 0x282111c7011001 0x1e0415884dd09b2 0xaac00085a9087e))))) (q (q (q (q (w 0x172440988ad1002 0xc3a682ff0fee 0xc2fb8307087e 0x2860d68307087e) (w 0x16a421f80810f29 0x2843d4859d01ce 0xc1c21f80030e9a 0x2ac52a87948103)) (q (w 0x10fc001874d0102 0x17a44524081860e 0xeac0de8507047e 0x17fc3fb847d0d52) (w 0xcc40ed802b005e 0x80410d843f0006 0x1de403485491372 0x4040822303de))) (q (q (w 0x143a017c59d060e 0x6ac27882f51516 0xb2407d40a188fa 0x182c26e84d90cee) (w 0x2843c086fd0532 0x1e542ff87f7114a 0x1de42d484010b92 0xbc3d482a10102)) (q (w 0xc1c21f80030002 0x5dc149402f8b3a 0x86c45280fb83de 0x15240f781ff0402) (w 0x43bc80690446 0xc2ff87f68357 0xa620dec307087e 0x1e0426281b3123e)))) (q (q (q (w 0x11f445280a10ece 0x2c40d587a9037a 0x1de421f80030f2a 0xbc04083070002) (w 0x1f3a001c5990b3a 0xbca017c74d00d2 0x11436a40818636 0x76a050c55703b2)) (q (w 0x960fd80250442 0x198a0d5c1ef13d5 0x9d20dec2c3059e 0x101c51c41d984c6) (w 0x274056860c83b7 0x17d4409409d837a 0x17fc40740ad901e 0x2ee05d800c837b))) (q (q (w 0xa7c08b866b01d1 0xa7c38489ec83ff 0x3b433a86b8847f 0x82c1974263861a) (w 0x35436042998412 0xa4e149829503ba 0x157a150c04f0e55 0x4dc32f42b188ee)) (q (w 0x108448087e2826f 0xb0e1b888270dda 0x98a164c0a301d1 0x6fc28a426389be) (w 0x22943de42cf88ea 0xbd62a787ce85ab 0x75421482f7042d 0x142a0eac0e70e06))))))) (q (q (q (q (q (q (w 0x28b210bc47107f2 0x166c3ee42ff9092 0x1dda181c0030603 0x132c2104323819a) (w 0x39c38181d5104e 0x896112857083ab 0x2ea192c17705e5 0xdc40ea40bb818e)) (q (w 0xca634b8658818f 0x209c41a85310841 0x67e073819e865f 0xcce15480a313b1) (w 0x281219ac9431419 0x27e40f14337880e 0x78e41386ed06e2 0xce62748465085d))) (q (q (w 0x179c04082fd0521 0x118421740818636 0xcee4a385bc85fb 0x5be0b78173022d) (w 0x5ce22880ab022d 0x174a037c3c500dd 0x2c425882750cda 0x16c44ce434385a6)) (q (w 0x21fc37180a8869f 0x2a621e84010c6e 0xd4605888771245 0x52a11ec2430479) (w 0x5e404982bb02c6 0x884048803082c7 0xe7c006820b044e 0x10bc4d18571073a)))) (q (q (q (w 0x5e40b185d70b32 0xee41ff40318126 0xc42194091876e 0x5e421987ea8063) (w 0x12dc28783030936 0x126c01887ea82f3 0x143c2858003076e 0x37c4ec4031896e)) (q (w 0x90e00187ea844f 0xd5e154829f0e81 0xd6622b84530e89 0x52c2eb820b1349) (w 0x26b4219809302c6 0xc41ff81b70486 0x143c28583b70772 0x1f5a018c179096e))) (q (q (w 0xc418041798606 0x23244c187908063 0x24840b1887a86bb 0x24c0724163867e) (w 0x276c2b8820b0296 0x3960b185d70b32 0x2420b1c2ed0bad 0x144401884650e22)) (q (w 0x392048c4e3096e 0x119404881af0372 0xee44d684e30062 0x2482048c4b7076e) (w 0x1faa072c33f12ca 0x10ba048c3030122 0xc440a7435f86f6 0x4160828295012a))))) (q (q (q (q (w 0x10cc28182c70bad 0x104a0a7c4650862 0xb1e2c085a50df6 0x18d442b82230676) (w 0x23721b6c80f023a 0x1f4428b854d06aa 0x1e4a1bac8031016 0x23243c8878d0112)) (q (w 0xdb41ba82230552 0x22411089e08113 0x175c2b1856b0ac2 0x139c21984390a12) (w 0x53c44d836b008e 0x61c2c888990122 0xd0402988c7075e 0xa5453a8297067e))) (q (q (w 0x2482023c3af1122 0x2192044c33f10f6 0x8a20a7c345057e 0x8600681d10042) (w 0x142c1d183df07fd 0xb1c4e841d1885e 0x208c385835d101e 0x45431a863710ae)) (q (w 0x340e880650872 0x152402483bb09ce 0x15bc110802503f2 0x226404885630baa) (w 0xebc0c387110b22 0x842cc8053118e 0x53c18b8341051e 0x14c082814d075e)))) (q (q (q (w 0x42c06a8091003a 0xd544a4401d808e 0x24072801c8043 0x102402983af0b3a) (w 0xc02004c74d0602 0x26004801d8486 0x714199854903f5 0x21d413a82790b06)) (q (w 0x9615481170c6a 0x11e273846506bd 0x175c2098563115d 0x263a048c8571046) (w 0x23400440e588ca 0x23643988aa8013 0x1f3a082c71b0a25 0x2652085c9ed08a6))) (q (q (w 0x42c3ee414d89ce 0x203c07488750e0a 0x15142a487a9035a 0x34407a8a310b0a) (w 0x164400480970b36 0x225c11e84690b3a 0xd2c124834d0582 0x4b2085c1bf04a6)) (q (w 0x6fc234810b140e 0x42c01189f28217 0x11a40df8253047a 0x42e27180308047) (w 0x6fc23489211231 0x11a408580230776 0x139c0df81048047 0xeea011c4690046)))))) (q (q (q (q (q (w 0x394234810b11f6 0x2762011c1bf0046 0x115c19d410588ae 0x74622b85bc829f) (w 0x88607288cb0861 0x17a2114c2d30591 0xb741a3423d8996 0x155c4dc42798372)) (q (w 0xa5e2f987b2851f 0x283215fc26105fd 0x18cc43a88271082 0x112405182f90c6a) (w 0x11a428942c7854a 0xbe61b783948593 0x130c28642ff87ae 0xd0625d88f8867f))) (q (q (w 0x20da164c4e90591 0x23a44c3435d853e 0xdb625f841886bf 0x143a1b7c1af11f9) (w 0xfec04343758792 0xe06443852486ef 0xb0420b8589093a 0x119c217438585e2)) (q (w 0xe3e13089988713 0xbc20b9c19302e5 0x11d41b6439591ce 0xe5e27189a286db) (w 0x22321cdc8b10505 0x215c43a8a290162 0x26604c8604873b 0xf8428a84e51399)))) (q (q (q (w 0xe8e23d839f8a1e 0x1104200835f0889 0xd46169835086bf 0x215c4118853081d) (w 0x12c2d981e2875b 0x95416e404b809a 0x230414081a483c7 0xa0618189fc84ab)) (q (w 0xe021d8c3d9145d 0x290c20982c10b12 0x10ca1c0c8571046 0x30c1b643b789c6) (w 0xeac1fc85728187 0x21120c2c367030a 0x92c03e43678de2 0x134421d897a8497))) (q (q (w 0x179c166834486db 0xeae235855e859b 0x1c1a1dfc1090865 0x92a0f1c8ed03c6) (w 0xf7c412424b87da 0x86e10d80fa8783 0x21f21e2c4e912c1 0x49421743d381fe)) (q (w 0x7043394125886e 0x266053809887ab 0x1d1a18ec0f90639 0x13a421743d7943e) (w 0x1c02b812e87b7 0x120423785970052 0x37430440298aae 0x1624375405781ae))))) (q (q (q (q (w 0x37649487bc81af 0x324006412f901e 0xc6c09740bd817a 0x10041a840c98522) (w 0x1f7440887670fd6 0x1f7452d892c87bb 0xfae022889087cf 0xca61bc83290075)) (q (w 0x27a21bcc1c10299 0x15bc0b143ed8146 0xa1c01d828882c7 0xfd61548a328077) (w 0xc2037c21900dd 0x82c16f403189ca 0x85e25d82168417 0xb220edc5b703b5))) (q (q (w 0x42449d4219837e 0x50626381408593 0xfd216fc03d0651 0xa7415f432988ae) (w 0xeb61aa83ac857f 0x61219ac5b50669 0x28c012418580ca 0xe060558380804b)) (q (w 0x279a1fac5bb0001 0x1cc188831710ca 0x6c4fe431183de 0x346001840901a2) (w 0x1d9c1b588df1245 0x2fc4088795005a 0x4cc06a80d1030a 0x16a403481311462)))) (q (q (q (w 0x10fc20080030812 0x6fc23e80010a92 0x88c02d800c805b 0x1a435485a11462) (w 0x11f40df802d12de 0x23c2016c0010812 0x1d9c0c380a50962 0x39c4fe82b913aa)) (q (w 0x204411183110f52 0x100400185a10e9a 0xfd40008549087e 0x3a43ca405b805a) (w 0xb7a034c5cf0f52 0xc40840a587b2 0x1bfc29880a4817f 0x9845168289130e))) (q (q (w 0x1afc3d4879501ce 0x100400085a90cee 0x1a440840a5887e 0x215c20888750006) (w 0x16c034c43f0802 0x34602d802d0e2e 0xc204805307cd 0x34442b843f0802)) (q (w 0x25fa068c02d00b6 0x1ad406a86ff0996 0x2bc46b8202830b 0x88c0c2825703a6) (w 0x152438b8a1b0e9a 0x18d402d802d0002 0xfd406889fd0d7e 0x1d32057c003087e)))))))) (q (q (q (q (q (q (q (w 0x16c06880af014a 0x4bc016838b07ea 0x1322016c5b90006 0x6fc243405b876a) (w 0x154c1f581aa814b 0x17ec33f87bc815f 0x61629681d301a3 0x20440c2856d01a1)) (q (w 0xc01687790a92 0x29428540d18002 0xf341e3812f0a22 0x16e4001840901a2) (w 0x1e52052c41b005a 0x34c05880d18b42 0xc40884b102ea 0xb43bc82f5015e))) (q (q (w 0x132c20d80010a92 0x25ca069c0a509e2 0x1e0438b80690d7e 0x16e4097823b13aa) (w 0x1d9c09781b90006 0x29426584f101a6 0x152420d80af0f52 0xb417a87790b72)) (q (w 0x342034c0010006 0x17a417b80a58d72 0x25cc362867d02b2 0x4016877907ea) (w 0x11406440af80d2 0x16e42a981ef0356 0x263409740c98836 0x3243d480af0f02)))) (q (q (q (w 0xbd43bc85b90a92 0x2be0008003005a 0x1d9c04d823b0e99 0x104c25684b10766) (w 0xa0c33b8857081e 0xdac1c6854703ba 0x10042d4883d0116 0x4bc17a8549087e)) (q (w 0xc40887cf0b72 0x19f4052408b8002 0xbdc26e808b0d8a 0x26342f4878102ea) (w 0x132c3bc83f50912 0xb42dc812f015e 0x22e13e80010006 0x1e040ba839b1079))) (q (q (w 0xbdc190836b03ba 0x15e42f585430a8a 0x152413e808b0776 0x132c03482f507ea) (w 0x1f3c2dc812f015e 0x1a601680010006 0x7bc0d580451381 0x4bc03487a90aa6)) (q (w 0x16e42a480030836 0xb400082f50ef2 0x11400189fc808b 0x11944e7836e808b) (w 0xa7413a406982a2 0xb4c41f408b84c2 0xabc15682868137 0x2be22985bc814b))))) (q (q (q (q (w 0x108a064c4e91345 0x39c2db89870762 0x13ac1ba88fc81a7 0x6742c08394825f) (w 0x53e155804f029e 0x984143807704e9 0x143c1e4851280ef 0x6ae233822e830b)) (q (w 0x74e200843d05e1 0x24ea141c0ab05e1 0x16c27c40f781ee 0x11fc16c8515092a) (w 0x32e25f80ca80b7 0x216a155c5931009 0x27614f88a3013a 0x26ea0fcc1f503f1))) (q (q (w 0xc4a156c0fd08da 0x38c0c142af83de 0xae61e384188307 0xeea16fc3b912c1) (w 0x2c4074431385f6 0xc5e272898881d3 0x2552046c08d13d9 0xdbe15184570962)) (q (w 0x27321bac5ab13ad 0x394287851509c6 0xb7e27982de871b 0xa742db80e700ed) (w 0x80e12e820280ef 0x5a21cac4511071 0xdb4144842302de 0x39c2db8a2d05a2)))) (q (q (q (w 0x100425382610116 0x1aec30b86390cfa 0x2ac30c86b1104e 0x26c33583ec82d3) (w 0x17c412f881282df 0x9cc41c80031022 0xeac3f5425f8f9e 0x1e0212fc7cf04be)) (q (w 0x5a4408427391c6 0x1fac15887dd0006 0x1443fb83950756 0x97c3d4829d0662) (w 0x1f3c3a685970f2a 0x166c4fe425f84a2 0xdb622b87dd0563 0x15dc0ef822d0cb5))) (q (q (w 0xeea116c30b0466 0x42c0d788fb0442 0x24641dd423388ca 0xc2e232810b01ca) (w 0xc2c0c381af04e5 0x1e02139c59b0fba 0x20a431b834f0466 0x2ac22286690ce2)) (q (w 0x166c13987dd0582 0x17d43fb83030fd6 0xa7c409836d13fa 0x8ce12f87cf101e) (w 0x1664110822306e9 0x16641114221878a 0x8843fb819313b2 0x1e0406f829f0b56)))))) (q (q (q (q (q (w 0x88618187eb09ee 0xc02139c0ab0601 0x886139822108ae 0x85c1b6c72d0775) (w 0x1fdc3ee84e905be 0x112c22e84570fd6 0x11c4b042178872 0x1fc43fb804789d2)) (q (w 0xff439a43758442 0x65c26583958a26 0x184c0ff832f030e 0x28c11482d30cd2) (w 0x39c130829f0b56 0x6e425f839e865f 0x1f74238832f0ece 0x1fac3f887f7005a))) (q (q (w 0x884408821706ea 0x203c3e788090466 0x29844a7421784be 0x276431985491052) (w 0x1e0406f8193022e 0x1fac27b827306fa 0x1f3c22e87f10606 0x97c407829f0b56)) (q (w 0xce2110c21704c2 0xc0c3f5823386fa 0x6e425f850e84e7 0x61c0cb8394865f) (w 0x8a433886371316 0x11c414f832f0ece 0x7fc16987668453 0x145404b81870372)))) (q (q (q (w 0xfe41b084bb0832 0x1f74238822902b2 0x1fac073844b008a 0x1fdc13988110466) (w 0x1f3c12f880f0442 0x17bc40841ff842e 0x238c0c388fb0443 0x54427387810776)) (q (w 0x115c01687eb00d2 0x8a640982b10fba 0x11c43f5802d0fb9 0xc3c3f5423388ca) (w 0x8a415887dd005a 0x8c410342298466 0x2961448287014a 0x7fc40982290241))) (q (q (w 0x97c40787cf042e 0x97c3f8880e8243 0x81e279843283ff 0x95c30b8a4d0139) (w 0x1c340ef81e1005e 0x7d42de808d0ece 0xc5418f82230282 0x9f417b88210b32)) (q (w 0x1f74227829f0b56 0x2b4103836d0b36 0xdfc090874d08da 0x1fac3e7837d1012) (w 0x97c40781ff0606 0x20041118366805f 0x179c2ba85991012 0x16ac1b5837d005e))))) (q (q (q (q (w 0x166c3ee844f053e 0x7fc18187eb015a 0x10d43e7825f101e 0x1f3c090874d08da) (w 0xbe0ff83030fd6 0xb043b3861701d1 0x16f42eb89930e1a 0x152422783c90796)) (q (w 0xd8c1d487dd074a 0xdb414f85ab0b36 0xc0c3f5846d12ce 0x10b44b0406380c6) (w 0x34031837d06f6 0x2b401780fd01ea 0x203c0ff83030fd6 0x4843a687cf04be))) (q (q (w 0xfe416f83ba805f 0xdec4fe87f70432 0x18e3fb802306fa 0xc4c04ec4b51311) (w 0x1f74140834102b2 0x6fc03187eb005a 0x272031c7f708fa 0xc0c110409d88fa)) (q (w 0x204c04e84e30fd6 0x27623e84b5062e 0x1fac011896713f9 0x11f404e87dd005a) (w 0xfe4189409d8e9a 0x1fac01189fd0432 0x27423e81bf005a 0x3a63fb874d00c6)))) (q (q (q (w 0x5063fb83410625 0x11f41f084bd0441 0x16405d4159837e 0x12ec1b083a50832) (w 0x204c0ac83bb07f2 0x27407487dd0282 0x1fdc0df847d00c6 0x203c090874d005e)) (q (w 0x32017c7cf04be 0x1664b78a11055a 0xb4031c5a30fb9 0x6fc23e80590fd6) (w 0x11403140598f2a 0x97c407802f0f2a 0x27607283ba80c7 0x414072c5a10445))) (q (q (w 0x24d406a87810312 0x125c3b38213012a 0x2743a681510972 0xa8c2d187dd0b56) (w 0xdba04ac38d0e9a 0x2764098189061a 0x144c26184e90ece 0xfe43a688110a2a)) (q (w 0x486174830a81d3 0x23c3b386b30139 0x20440748095017a 0x1d342d187dd0242) (w 0x40c35989fc812b 0x25609080950f02 0x4bc03482df0991 0x20442f78813109a))))))) (q (q (q (q (q (q (w 0x2764ad842e80d3 0xcfc04e84b911ed 0x13ac03482e7017a 0x27ea034c5a30242) (w 0x3a421883bb040e 0x1f740348781021a 0x48440880950b46 0x1e5413e80630fd6)) (q (w 0x203c3e7802f00b2 0x3244fe406384be 0x26ba034c7950242 0x13ec0a08499096a) (w 0x1143ee809593fa 0x18c03487eb0606 0x97c40787cf005e 0x1a62d1879480c7))) (q (q (w 0x18cc4148a610c05 0x204a04ec0df022e 0x3941be809d07b6 0x84c3f581050a92) (w 0x1a43ee8457005a 0x6e40d7878101be 0x1e542d58063030e 0xbc02c874d0546)) (q (w 0x8cc12f880f0f9e 0xb63e7825f101e 0x1663f583030fe1 0x203c031c0eb0fed) (w 0xbc3ca802d04be 0x203c0318794805b 0x23bc056402f84be 0x11b43fb89970afa)))) (q (q (q (w 0x16407f889113be 0xd12031c7f7101e 0xb3204ec2eb04ae 0xbbc04e832501f6) (w 0x203c3f880ad0636 0x3540f48024813b 0xb040c380891242 0x944a580ac804b)) (q (w 0x1d9c0e1825d0fe2 0x1d3422e816d013a 0xb43d4802f00c6 0x1fdc12f880f0f9e) (w 0xbe0ff87f6804b 0xbc01683af0f51 0x3fc5274025804a 0x15241888222805f))) (q (q (w 0x26f405d812c80c7 0x2154056408988f2 0x2763fb87a90f02 0x16843ee80630001) (w 0x42402c40638b46 0x1fdc3d4880f013a 0xb412f80250f02 0x204444c89fa804b)) (q (w 0xc6c4fe40598012 0x2b60048295013b 0x12fc0b3896505b9 0x48c03440bb8372) (w 0x167c11180bb0ece 0x1f74047809300e6 0x1643f5809d008a 0x2740d080ad0012))))) (q (q (q (q (w 0x40400640738012 0x2b40398781020e 0x1f74238809480e7 0x23e0d78009008a) (w 0x23e04782c90fd5 0x48a049c559055d 0x32c2cf87670446 0x18c3ee879508e2)) (q (w 0x24c02c87eb008a 0x1cc032808f0f02 0xcf202cc7a9101e 0x1143ee8089146a) (w 0x6fc087802f0fd6 0xbc02c874c805f 0x1f3c01687a9004a 0x1fa2016c25f101e))) (q (q (w 0xa42017c5a90b4e 0x17a201fc041007e 0x86c147404189ca 0x7cc1f483a10afe) (w 0x7bc2ab86d50a8a 0x10ac2df40598abe 0x155c36a88910142 0x104a02cc7a900b2)) (q (w 0x1e7438788cd08aa 0x18e3d288cd115e 0x242032c3fb0a29 0x4743908635093a) (w 0x1ebc427877080e7 0x22626584d109a6 0x132c26884d30655 0x7ac12981fa811f)))) (q (q (q (w 0xde01b80d28123 0x4fa049c30312bd 0xe2c01240958462 0x155c0888093090a) (w 0x5fa012c41b09f6 0x974432807b0576 0x3540ba80c110da 0x7c43b380b11152)) (q (w 0x1f74014823b094e 0x10e42bc874d011e 0x8bc3ca84270236 0x9f42cb85950b26) (w 0xa602c85b70aae 0x1ee01485c912bd 0x23e07783730841 0x164440880290fd5))) (q (q (w 0x8dc2c88811117a 0x17c403d88128053 0x17f43da407b846e 0x239411b802900f6) (w 0xa4252874c8053 0x3f400640298aae 0x24e2bc816080f7 0x10ca03dc07b0865)) (q (w 0x1ef203dc07b01ea 0x6dc032409d8be6 0x23fc0a683ba80cb 0x163a050c1b700ca) (w 0x1f12056c5250dce 0x179205dc45108b6 0x1cd205ec57909ea 0x35c43c40c18f56)))))) (q (q (q (q (q (w 0x16444af87f68197 0x8c401a862a81a7 0x19f431c838f0232 0x23ac16882c50d8a) (w 0x1004220835f084a 0x1f642db80e70156 0xd614e82610fca 0x109206bc5fd02d1)) (q (w 0x271421c85551212 0xa407385b703ba 0xb1431540e580b2 0x26413b808b038e) (w 0x28b401d82310caa 0x394362867d0c2e 0x204414e82610a5e 0x39c2db88b70b22))) (q (q (w 0xd201dc0590052 0x11ec014852f004a 0x2714408846b08ee 0xd602c88b70b22) (w 0xee01a803d0075 0x1f942fe825f0f69 0x2714408846b08f6 0xda04cc38b0b22)) (q (w 0x10442478119095a 0x215c073829d0156 0x39601287d8806f 0x19ec31b86e3006e) (w 0xec14482bd0cee 0x2642db80e7006a 0x22dc14e82610a5e 0x11ec21c802900b2)))) (q (q (q (w 0x16444e2881108ee 0x100407240358716 0x11ec01480350132 0x39201ac9c508ee) (w 0xa44e2847708f6 0xdc06b82e0806f 0x10e40148059053a 0x16444e2881108f6)) (q (w 0xd604c8035116e 0x1bc027825f0f61 0x188415b85d30bfa 0x4400286010c7a) (w 0x56c06f80d901c6 0x1c7408e8117112a 0x19c430b86370c8a 0x98404d82d30956))) (q (q (w 0x28c01a8059053a 0x16014819b116e 0x1f4c43f89850555 0x80a008c591006a) (w 0x12402787390aae 0x164401a87d30052 0xdc145888a806f 0x28a446887c1038a)) (q (w 0x1f8425480110ce2 0xa7413080bb000a 0x28c01a859100b2 0xeea002c8b70052) (w 0x119c1db812f06f2 0x1f643eb87770e62 0x79445540118f66 0x57409e82050566))))) (q (q (q (q (w 0x188c31d865500de 0x164c46989330c0a 0x16042c384030686 0x442588351082e) (w 0x36407181870332 0x46408e80d501be 0x28c01a852f02de 0x18dc334882905a6)) (q (w 0x26c338887f0c8a 0x9842c880051022 0xa402c88b7053a 0xacc1ad88aa8023) (w 0x56c31d813d040a 0x37c07181131266 0x19a441482d30146 0x98404d86710c8a))) (q (q (w 0x2541c74037853a 0x101400b80370512 0xd4420b85810806 0x20a4051852f0962) (w 0x26c338887f0cd2 0x16445b829d04c2 0x6ac3eb40378052 0x4401b803b8fb2)) (q (w 0x462c880051022 0x1f1c01bc1ab0f91 0x1401a803b08aa 0x162ca80110052) (w 0x242008c59112bd 0x8240f5825304ce 0x24645e88e48077 0x13c39381a30ea9)))) (q (q (q (w 0x61c08b811d01be 0x22c16082db0662 0x261435d86390c2e 0x22dc14e80ab094e) (w 0x165405d88e500b2 0x20040488029006a 0x164c12f85950fba 0xda008c0050022)) (q (w 0x9744ab4037806a 0x18d42e781e6812b 0x13c0c781190e42 0x1dec06f80950e66) (w 0x1fcc16e8355034a 0x155c0d5803b0ec2 0x204402c829d04d6 0x2ac01b84550b22))) (q (q (w 0xde2c98029116e 0x6ac01b85950fb1 0x164404e8810806f 0x67204cc037012b) (w 0x11540f380ab0c6a 0x1f3c40087dd0e6a 0x4ac05087bd0596 0xa7404c88130706)) (q (w 0xd40148059116e 0x204401b876708ce 0xdc06985950b22 0x1fac00280110b26) (w 0x45c335808a800b 0xb7405a4011853a 0x155c45b826b0076 0x4442ab8484806f))))))))) (q (q (q (q (q (q (q (q (w 0x1420d80350052 0x22e2f888e48077 0x164c2ca803707b9 0x16445b829d04c2) (w 0x1420d85910052 0x22c47287f7013a 0xa400284491026 0xdc12f821c806f)) (q (w 0xde40988e5006a 0x1dd43e28441041d 0x19ec0cf87728117 0x98405580a9041e) (w 0x112407385b7053a 0x15d42a14099852e 0x19f41b587230bc6 0xd3c18684df04c6))) (q (q (w 0x170422485b70eee 0x98414e80350116 0x239440980370b2a 0x16401488b7000a) (w 0x19c453180768143 0x2a410783510cf6 0x26405080ab0802 0x13ec2ca808b0892)) (q (w 0x16dc01a829d04c2 0x164014800501ce 0xdc4728813116e 0xa201bc5570076) (w 0x1ef2012c005004a 0x19c422282cb0036 0x1f741ee80ab0152 0x112401287f70b2a)))) (q (q (q (w 0x106c2c8829d04c2 0xa400280e70b6e 0xdc45b88e500b2 0x4aa002c0350f9e) (w 0x9623d83a305f6 0x28fa014c0510f9d 0x13a401ac42f039a 0x1df427587e6806f)) (q (w 0xc23988108077 0x16626180648007 0x19618c87ef14e9 0x21203bc9a50bad) (w 0x29c08c408b8496 0x16ac113404d809a 0x162410888e08133 0x215c38686170b16))) (q (q (w 0x2502050c0ab0e0a 0xf0410c40a78962 0x2d60e787948153 0x1e5205dc2e50f29) (w 0x9ac06740d384f6 0x3160628794819f 0x1e52072c26b0419 0x9ac50440e99422)) (q (w 0x3be1358a5a81d7 0x2382031c26b00c5 0x5c00a84130b1a 0x5e03383d4802b) (w 0x25d2033c2611321 0x13c1f640eb81d6 0x20540e585d681f7 0x252437284148203))))) (q (q (q (q (w 0x41e1c5802c8207 0x256a084c02d0f79 0x1792086c4b70982 0xa7c144410f89e6) (w 0x13241f0411184c2 0x2622089c3b50772 0x46e27482190792 0x2612090c6e712d1)) (q (w 0x1c54141412b90ae 0x460738010825f 0x4f60cd82d30146 0x217a09fc9cf0a15) (w 0xe5c1c3414188d2 0x2fa0a6c467108e 0xee40a641518be6 0x50c2eb414d800a))) (q (q (w 0x50e26289cb10a2 0x56642b82710759 0x4fa0aec5d1082d 0xc623284e90062) (w 0x4fe4f6886f10b5 0x272c02384c11509 0x19f405240478062 0x264309870d0312)) (q (w 0x37c15189ed027e 0x42c023416184c2 0xe2c084404788ca 0x5a6024813082cf) (w 0x1d340b6c0230039 0x3bc1c2806682df 0x1d3a077c3550e76 0x166c191417f8b22)))) (q (q (q (w 0x25c04f875e8333 0x17242a8819902c2 0x5bc22f85ab0662 0x1f6a04fc59b060e) (w 0x27e2cd809f0b32 0x7240ac83c3025d 0x208c42b83550142 0x18e40c188010e0a)) (q (w 0x744309813f0e1a 0x117c2d5829d04c2 0xf440b785990156 0x16643bc8307013e) (w 0xc9a04fc307020e 0x269a097c307020e 0x1494205807f091a 0x1f2c05081c9128a))) (q (q (w 0x292c2cc80e30ac6 0xf4427d875d014a 0x19f409f82610c26 0x1c1441188570e1a) (w 0x16ac22b829d03a2 0x166c3e280ab060e 0x27c2e4833102de 0x2414397407f820e)) (q (w 0x98430982c1032e 0x16ac22b81610eea 0x1724198816f0156 0x41c183859b0f8a) (w 0x2512052c07f013e 0x364499882f1476 0xcec1998033002a 0x185c42b807f014a)))))) (q (q (q (q (q (w 0x4fc3868705042a 0xf4413081d10c26 0xc1c22b85ab053a 0x41c04f87c50156) (w 0xc1c193816f0b36 0x167c3bc4015820e 0x1fe274867e8067 0x27e2dc845307ad)) (q (w 0x27e04f83590f89 0x1df41aa80a10a49 0x28638288230eea 0x1f7c40b8a1f11c5) (w 0x61c3df80a58fa2 0x13040b1807f0b22 0x366083833109f6 0x3641dd814d101d))) (q (q (w 0x241a06cc015020e 0xf1403f81010396 0x5454580d90b92 0xddc2b840e38b36) (w 0x12414c8599079e 0x292c17781190692 0x1cdc3b4863704ba 0xd3c0c781890cf6)) (q (w 0x37c0718817014a 0x1f7c3c18a1f0156 0xa74083827d0fa2 0x2962c8859b01b2) (w 0x214021805f0019 0x8940bd817d086e 0x51c0a48931079e 0x5fc06680a48087)))) (q (q (q (w 0xbbc033873a814b 0x25c17840cd8582 0x14942c481b906d2 0x3663a5835501de) (w 0x13042eb85630ad2 0x1d14382882310ae 0x1c3430b8747019a 0x41c2cd809f0b7a)) (q (w 0x38e14f812f0b56 0x1dc2b1856b01b1 0x38c1dd84b70bae 0x543a28747019a) (w 0x208c42b870d0c2e 0x166c04f85bd0e0a 0x4bc2d5829f020e 0x14942b48800819b))) (q (q (w 0x105c24e85d70ac6 0x1c3430b84450582 0x215c05584130b12 0xa7c2de87051046) (w 0x200206cc12f0b56 0x149406c80770ad6 0x12742c485d70ac6 0x208c42b84170826)) (q (w 0x185c22282c10e0a 0x16f438680cd0156 0xa7c083859b013e 0x366052812f0b56) (w 0x87c0b089810ef9 0x12dc2eb80770ad6 0x5419885c90776 0x33422282c10156))))) (q (q (q (q (w 0x27c2de870d0c2e 0x16ac14f81070b36 0x144203bc0a5025e 0xd3c01d877d035e) (w 0x1fc2b483cb100e 0x1dc26081630bae 0x1114160867d0836 0x16f43868617019a)) (q (w 0xa7c083859b013e 0xee052812f0b56 0x1de26080b30bad 0x175c288804307fd) (w 0x1dc1dd84b7135a 0x282021c1af09d6 0x16f428d80ab02c2 0x36203bc29f0b56))) (q (q (w 0x146c02180770a46 0x234422282c10076 0x185c00a83310b92 0x166c04f85bd0e1a) (w 0x4bc2d5829f020e 0x166c3ee80a5019a 0x540bc8243002b 0x560d6816d0b36)) (q (w 0x1ada01dc3050d71 0x26141aa854d0242 0x862a680208087 0x1de3b380b1082d) (w 0x1fdc23481bf13e5 0x32050c7eb018a 0x1fdc23481bf01d2 0x1982050c7eb0142)))) (q (q (q (w 0x3f43fb81bf08d2 0x28607887eb0142 0x203a052c903023d 0x152050c0a1116e) (w 0x2d441040558376 0x406887788167 0x41c45b880f0142 0x403487dc8003)) (q (w 0x28600288088003 0x2d601489bf0f91 0x4d2062c3210f01 0x15043588827047a) (w 0x10f405084010162 0xa12066c00104a2 0x3142f484cb03da 0x31625382510142))) (q (q (w 0x2c42c9823b0ec5 0x134c07681ed1076 0x9440508001018a 0x1a2c3ac40c5894e) (w 0x20040f684cb0476 0x1a2c04440d18b26 0x1ac441381350996 0x31406880b10a82)) (q (w 0x2842008001094e 0xad2044c251087a 0x164c16c8549119a 0xe2c3d181bf093e) (w 0x164c3f1877c818b 0x19c066827f0642 0x132c34580c501da 0x209c37686a1026a))))))) (q (q (q (q (q (q (w 0x1aec35886b70c2e 0x2c425885411076 0xdc4200800105a6 0x224128843d0142) (w 0x22611d876680cf 0x4c3d1406780ce 0xd5416186bc8027 0x164c1f784df0ec6)) (q (w 0x10f407b805b0eaa 0x1d743ac876d06e2 0x106c20480050eca 0x1ea202dc49f0a92) (w 0x19c2e4805b003e 0x4e5448013137e 0x4c00fc0671179 0x152430381308027))) (q (q (w 0x1fdc24f847f05b2 0x35426584df0ff2 0x10041b8883b026a 0x1a844098809087a) (w 0xc35886b7104e 0x2c4033800504a2 0x7c00984b10002 0x16e03388128027)) (q (w 0x36c1aa85cd0159 0x100440081750a2e 0x16dc000826104fa 0x152402d85c10026) (w 0x145c4a94067893e 0x1d9c40080b10006 0x98403382550802 0x16c2e085b70002)))) (q (q (q (w 0x202424f855b0026 0x2d400f87f7000a 0x2c40954003803e 0x8ec28087670db2) (w 0x132c3c08801032a 0x204c2c9803509ee 0x11bc002800107e6 0x11341c580030fd6)) (q (w 0x4e39a84a704a2 0x3200fc0891025 0x144b8890300aa 0x7e202ac1bb08de) (w 0x204c29f80e504ca 0x3402e81330056 0x1402a80ff01ea 0x3ac128838b0b92))) (q (q (w 0x6ec204801f02a6 0xc3f5846f0026 0xf9403e40138002 0x82412d820b010e) (w 0x1fda00fc05d0376 0x14409802b806e 0x4c128838b08de 0x17c4009c0030fd6)) (q (w 0xc744b880a480ab 0x11bc00281a901f2 0x1407a897080b7 0x3f4330405d88de) (w 0x5e123801680cf 0x784304813702b5 0xa34202864103be 0x1d433c86ad0c92))))) (q (q (q (q (w 0x5c39a806b0316 0x40c26583bd0ace 0xb4c2588a3f0776 0x1d9c0898097004e) (w 0x240c44e89f301aa 0x1534033800d001e 0x20240df814d0a2e 0x172420480050fee)) (q (w 0xd5402e85c108de 0xc342d8800104c2 0xe2c02d80550f02 0x4c00187eb04a2) (w 0x6fc0fb849e801f 0x1ea407f85f10fee 0xc3f5846f001e 0x1f7447282850026))) (q (q (w 0x11a405440038b2a 0x13cc27a83ba801f 0x5e2d5835c8027 0x442013c4690235) (w 0x144b040558b56 0x1760da81e280b7 0x2fa00fc007003d 0x110406b406782e2)) (q (w 0x1d62d5808c80d7 0x53a03ec2a30131 0x16b4116408788aa 0x18e03187408113) (w 0x1534200843d02ad 0xe02046c355017e 0x5740f3409988aa 0x215c05583550042)))) (q (q (q (w 0x12c01c40a59046 0x1341ad40398d62 0x285201ec03d06e2 0xfc006404b80c2) (w 0x7140fe400d846a 0x1360c68066807f 0x76200fc071003d 0x3cc43e4061858a)) (q (w 0x159c0e3852680cf 0x2c4254885880e3 0xd1405980d28153 0x1de403e82d6815b) (w 0x42422c838b0b32 0x7427b87810326 0x1ef42fa88130fe2 0x2ce05587f70bfe))) (q (q (w 0x4143d480d50101 0x202417a85a700fa 0xe2c15480ab0166 0x1e040c9810908b2) (w 0x204c3f8801d09ee 0x1fdc2ff87bd0bea 0x1fdc3f8874d035a 0x14f4093820080fb)) (q (w 0x95c0b58433069a 0x77433e801701aa 0xa7c4f680750e1a 0x19fc2bd82f70f52) (w 0x43c0e585e90d16 0x1de400082df09e6 0x127403b40758716 0x8240b18257049e)))))) (q (q (q (q (q (w 0x2a43b340778002 0x9740c381b10182 0x17a41a283470996 0x1c1442b80771042) (w 0x422c838b13da 0xf4c3d4407786aa 0x2904021407780ee 0x12a405882450482)) (q (w 0x20242b087670bce 0x24840e582ef063e 0x1de403a83bb00ee 0x11641c585b91002) (w 0x7408485990002 0x1f42fa88130fe2 0x1d63fb85ff0f7a 0x95c1f481250699))) (q (q (w 0x13d441085e505da 0x7403e807505e6 0x204c3f885ff0f7a 0x1fc418087f70bea) (w 0xa9c0d6401d8fee 0x1d9c1ce81ac80eb 0x208c01085630286 0x1d42d380af0e0a)) (q (w 0xc0c3f585f71026 0x1de1aa8453003a 0x26400b83650e99 0x27b438687050cfa) (w 0x6b41aa845305ee 0x202405e8a8b10a2 0x17dc40984e900ee 0x1f600e83030fd6)))) (q (q (q (w 0x10dc065853d007d 0x354024858304b2 0x45c08e89d10e6a 0x64431a8705010e) (w 0x5043a680790132 0x1ea40c0817703de 0x2f454581ad00fa 0x114c1aa80771012)) (q (w 0x92427487cf0ef2 0x204c03a88511396 0x7418187eb0bee 0x10ba01fc5991002) (w 0xfc0188465021a 0x17dc40984e90fba 0xc600e83030fd6 0xfe3dc801514f9))) (q (q (w 0x16ac3dd80090f4d 0x267c3d940758b4e 0x1d344ec80ab0ebe 0x61c44d80d50276) (w 0x14440d6843908d2 0x1fac27480310a16 0xda03bc01d0606 0x7418187eb08d2)) (q (w 0x54004806280f3 0x208c20b88b90a46 0x1d7c38288a710ae 0xc400e813b13a2) (w 0x166401f81ad013e 0x1dc262849d09d2 0xf8c1f4803100ea 0x1d3417a89cb078a))))) (q (q (q (q (w 0x7418187eb00f2 0x54004879e80c7 0xf2c4e140758f66 0x42c28583bb065a) (w 0x11a401186e90282 0x13a405e8a8b10a2 0x1de01887bc8047 0x1e7446682a100e5)) (q (w 0x5400489210382 0x1de4288818700ee 0x27c2748599007e 0x8c3a680ab0276) (w 0x18c05e8a8b035a 0x272c124803100ea 0x7418187eb10a2 0x1c02f808a80ef))) (q (q (w 0x51406783a6800f 0x92c024808480bf 0x52c0c4800b00e6 0x704003805f0eb2) (w 0xffc4d683cf043e 0x58c1dd88cd0bae 0x13dc18a8921127a 0x1ef400a807f0012)) (q (w 0x1d3409d80ab00ee 0x1de401f8023013e 0x2f454581ad0b32 0x1764018807500c6) (w 0x21444e5824909d2 0x11c00e83030fd6 0x1e00e83030fd6 0xb5400a80090f51)))) (q (q (q (w 0x1e2cd8007003a 0x4e400c861100dd 0x26d2004c15b02be 0x372005c4e90192) (w 0x660168015800e 0x8e16f80270775 0x743f580450fb9 0xc60038810805b)) (q (w 0x1ec1ff801f0cfd 0x11a410c80270dd2 0x1e0200fc4e9001e 0x17a417b83211336) (w 0x13a42de870d0cfa 0x1d3415185ab013e 0x1c4fe802d003e 0x9e3d4801d002a))) (q (q (w 0xca42e78393082d 0x21d442b8637088a 0x37c4cd86770cf6 0x17a417b83210f02) (w 0x13a400c80ab004e 0x7c3a687dd013e 0x5400389fd005a 0xc43d485ab003a)) (q (w 0x61c0538766804f 0x2b41a68695012e 0xc7c12b80bb0f02 0x17a417b88210642) (w 0x1c4fe8015003a 0x1ea43a680270546 0x27c27480310fba 0x1c4fe802d003e)))))))) (q (q (q (q (q (q (w 0x54345801d002a 0x1c4fe802d09d2 0x3c0114027803a 0x35417b8334801f) (w 0xe641dd81691362 0x143c0c283ef096a 0xdc40df84750a26 0x13c40ba84208047)) (q (w 0x209c35180230996 0x1c34381870b0cfa 0x1ea4489829f13da 0x3c3f584471012) (w 0x1c4fe8015003a 0x3e17a80270032 0x74011c461006d 0xb6013800713fa))) (q (q (w 0x274440480c70f51 0x117c01687eb005e 0x27f4007874d06ae 0x3e17a8019000e) (w 0x244c15181d50b79 0x1fac01788090f52 0x43a6845f0046 0x27f400a801d001e)) (q (w 0xbd40138019000e 0x17ac1f4800a8003 0x2e274846105fa 0x6fc02580670019) (w 0xd2a006c31b08ea 0x3ec421873904ba 0x7427d876b0246 0x111c00a8331000e)))) (q (q (q (w 0xb8c506400f8552 0x20243b3809b0b1a 0x18e430b8827001e 0xaa44e8870d0e06) (w 0x6c223831b0662 0x1c4fe801d002a 0x74006874d00d2 0x1fac00a800713fa)) (q (w 0x418d800b005e 0x27f400a801d05ea 0x60138019000e 0xb4c05180330c25) (w 0x1ea43b385ab04c2 0x13a4230832f0062 0x7c3a6845f004e 0x7400a800713fa))) (q (q (w 0x2e01380690032 0x9d416780970571 0xd1c1dd82c10976 0x6fc23a80930082) (w 0xe440368082801b 0x16f40c5835b0c56 0x1d9c0ed808f0842 0x1c1400b803b0612)) (q (w 0x20d441488270c4a 0x1e0412687350186 0x19a4337887502ea 0xfbc1fd83c70996) (w 0x2624006884d0696 0x5423a81bf059e 0x98414f84470a5e 0x1041dd84bb0f52))))) (q (q (q (q (w 0x7400389fd0126 0xcdc01e8420801b 0x15411885e90996 0x19f431c8827145a) (w 0xa7c223870d0e06 0x3e073800713fa 0x1d34007803313a1 0x1e840008027001a)) (q (w 0x2c3f584470b72 0x8fa006c7a90032 0xbdc19087810066 0x27f400a87a9001a) (w 0x1fac2238027000e 0x9c03480190016 0x2c50d80008017 0x41c00a800713fa))) (q (q (w 0x94c13c4001802a 0x5ca003c1b90696 0x101437c400b81be 0x16440de400d84d2) (w 0xf0402d400f92ba 0x1fda00ac4e90a16 0x119c00a400f801e 0x20440078155002b)) (q (w 0x1d9a007c49d0b22 0x3c40740178962 0x1edc25387c0801f 0x129c3ee40198f66) (w 0x16543fb801d9022 0x207200fc80f0b22 0x8e1aa854d014a 0xe2428583df147d)))) (q (q (q (w 0x1f72013c467000a 0x13c39a4017802e 0x8e22a88010046 0x1ea2016c1d711d9) (w 0x164c0508023053a 0x1f74016874d0f9e 0x6e4003851507de 0x139c1dd801700b2)) (q (w 0xeac408814d004e 0x203c23385910b2a 0x203a00bc49d003e 0x1f0c04e802391ca) (w 0x203c00a800f002e 0x6200bc49d003e 0xc00785950b22 0x1f0a00cc017101e))) (q (q (w 0xc24e8015012a 0x3c00b880f0032 0x5627583be801f 0x4a200bc3f105f1) (w 0x66098812d016e 0x119c3fb830702c9 0x2e200fc813101e 0x2e38c800b01aa)) (q (w 0x1ea4004805d0ecd 0x2c14e826d004f 0x13dc3c080170326 0x253401083530e6a) (w 0x18e432386a10dce 0x145c02186bb0d6e 0x20041aa854d130a 0x20244af88110b26)))))) (q (q (q (q (w 0x1400787dd060e 0x7c40784630872 0x7c05587dc803f 0x1f3c3a6880f08c6) (w 0x7e40784670fee 0x203a016c1651025 0x9c39a402f8122 0x2534010829d04da)) (q (w 0x1a84373800b002e 0x1adc1de86390c8e 0xd5400981930d76 0x1e0405589850086) (w 0x165427b87dd006a 0x14404854d08b6 0xc1c2c9880112be 0x203c00f802f001e))) (q (q (w 0x203a005c7cf0e9a 0x1842b240138b2a 0x98414e800d0112 0x1bb405585c10b5a) (w 0x236402b8114801b 0x56c0048139009e 0x1e043b382d30312 0x1ea404e801500a6)) (q (w 0x1c41a981c9001a 0x1b9c17f89dd0042 0x185c32386ed0d42 0x1ac435b867d0c72) (w 0x145c1aa84170d76 0x11542c988010a9a 0x204c3ee85ad0156 0x3c3a688090fee)))) (q (q (q (w 0xc1c408801f000a 0xac009880f0016 0x2c00f880f000a 0x2401487c88013) (w 0x257a004c00b101e 0x1fdc2c8800b8006 0x8aa006c009101e 0xdc2c888110006)) (q (w 0x203c2378005001a 0xeac40740098012 0x22fc00340098012 0x1ac05f4007834a) (w 0xb43fb400d853a 0x39c163400f860e 0x5e00487ea802b 0x204409e800b0e99))) (w 0x203c18380170886 0xb8f52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,16711688345),(2,2040039),(3,123708011438237),(4,14429388853),(5,6715155328116774576157),(6,3579060210200169848857),(7,17047486584),(8,217903743264660562530653118484),(9,1745016),(10,255041944922882353791269838873),(11,8053768245),(12,972865490979594390),(13,140202833617053),(14,138552692973661),(17,1015928),(18,9408960997607634895005),(28,4639019163724903049559523191506880283414020121),(38,255041945365640245854876196893),(40,16711950537),(41,123708011634845),(50,869295344135168150),(70,3800484190580992712726),(82,69288544836535373050657345516545155097),(132,589888),(168,69824827531329),(170,17046675521),(179,1646656),(211,6752075832363795554327),(233,12544240881519320178708),(284,140200686051423),(311,314463369556634417250026561567),(329,470472527085176068175894863945),(351,26296424243129542303227924),(355,255041944922882352690147565590),(385,2072663),(387,2072696),(431,26297272838395678129823769),(494,623986465153303138386995224626),(1053,31133234447846165530722324),(1070,38386973855493776128655380),(1110,140202833535135),(1115,2039860),(1138,2039932),(1161,117661166788679),(1173,140200014766233),(1198,16912228417),(1199,16913006689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2666258 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x202422182390525 0x164c400831b000a 0x2c407800f12be 0x1f3c3b38307002e) (w 0xc0c408400b8fee 0x17f40b3400f802e 0x2e3fb800f0016 0x65c1a5825d0e69)) (q (w 0xafc00882f7030e 0x4243d487bd0892 0x5c051802305a6 0x1e040d78064801f) (w 0x12c441d80d501c2 0x4243de85950fba 0x5c00788e51012 0x2c40780050146))) (q (q (w 0x1ef4001874c801f 0x3e407800f0007 0x1fac3e780150f51 0x203c00280091012) (w 0x22b40aa4011801e 0x202416380e10f02 0x1fac3e78023000a 0x2c40780090022)) (q (w 0x10f41ee4011801e 0x98414d85950fba 0x8c2e4880f0f9e 0x5600780090fd6) (w 0x17cc3c0892b1025 0x20242ca87dd009a 0x8c00a87a9000a 0x443f587cf0e9a)))) (q (q (q (w 0x1444078009001e 0x2e3b3800b101e 0x21743d481a71075 0xc1b8800d0156) (w 0x203c00288090212 0x743ee80090fd6 0x4c01185c90fee 0x8c2e487f712ba)) (q (w 0x1e0414e826e801b 0x110402980070f52 0x6c40940078f7a 0x74a003c7bd000e) (w 0xd54052854d0072 0xd7c2c988010a2e 0x1440489130f9e 0xa9416584410156))) (q (q (w 0x1fac00987dd000e 0x203c00580230012 0x344078051001a 0xe0a88002800f) (w 0x164c3e7808d1001 0x3540018813004a 0x11fc00288090032 0x1f74003874d0366)) (w 0x2c009800d0fd6 0x22dc000880f0012 0x1101e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h56 h64 h81 h92 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2666258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4144 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u84 Z1040 84) u92 92),(R u57 Z2067 57),Z3317⟩,⟨Z376,Z1352,Z2269,Z3602⟩,⟨Z550,Z1560,Z2457,Z3854⟩,⟨Z772,Z1801,(R u57 Z2921 57),(R (R Z3977 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1109 85),Z2192,Z3372⟩,⟨Z469,Z1401,Z2335,Z3656⟩,⟨Z595,Z1589,Z2557,Z3881⟩,⟨Z804,Z1853,(R u122 (R u121 Z2981 121) 122),Z4055⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),Z2227,Z3452⟩,⟨Z497,Z1500,Z2369,Z3721⟩,⟨Z647,Z1640,Z2639,Z3924⟩,⟨Z823,(R u37 Z1910 37),(R u57 Z3106 57),Z4077⟩⟩,⟨⟨(R u84 Z181 84),(R u57 Z1239 57),Z2250,Z3522⟩,⟨Z519,Z1532,Z2406,Z3774⟩,⟨Z698,Z1749,(R Z2694 u120 120),Z3952⟩,⟨Z956,(R u101 Z1986 101),(R u64 Z3221 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4150 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),Z2117,Z3322⟩,⟨(R u1 Z408 1),Z1365,Z2276,Z3619⟩,⟨Z557,Z1570,Z2474,Z3862⟩,⟨Z778,(R Z1817 u97 97),(R u57 Z2926 57),Z4034⟩⟩,⟨⟨(R u65 Z67 65),Z1128,Z2201,Z3401⟩,⟨Z474,Z1410,Z2342,Z3665⟩,⟨(R Z612 u92 92),Z1598,(R Z2565 u58 58),Z3901⟩,⟨Z809,Z1869,(R u57 Z3002 57),(R (R Z4061 u56 56) u120 120)⟩⟩,⟨⟨Z141,(R u85 Z1170 85),Z2232,Z3462⟩,⟨Z502,Z1512,Z2380,Z3745⟩,⟨Z660,(R Z1656 u128 128),Z2647,Z3931⟩,⟨Z903,(R u101 Z1933 101),Z3158,Z4105⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1251 57),Z2256,Z3563⟩,⟨Z528,Z1539,Z2414,Z3782⟩,⟨Z721,(R Z1763 u97 97),Z2796,Z3958⟩,⟨(R u84 Z967 84),(R u101 Z1996 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4163 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1076,(R Z2140 u58 58),Z3328⟩,⟨(R u65 Z437 65),(R (R Z1388 u89 89) u92 92),(R u37 Z2290 37),Z3637⟩,⟨Z565,Z1580,(R Z2485 u128 128),Z3868⟩,⟨Z783,Z1828,(R u122 (R u121 Z2973 121) 122),Z4042⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R Z2218 u105 105),Z3427⟩,⟨Z478,(R u21 Z1456 21),Z2348,Z3707⟩,⟨(R Z616 u92 92),Z1606,Z2604,Z3907⟩,⟨Z815,(R u37 Z1879 37),(R u57 Z3012 57),Z4067⟩⟩,⟨⟨(R Z164 u20 20),Z1196,Z2236,Z3495⟩,⟨Z510,Z1518,Z2388,Z3754⟩,⟨(R Z670 u69 69),Z1723,Z2661,Z3938⟩,⟨(R u84 Z921 84),Z1958,Z3178,Z4111⟩⟩,⟨⟨Z285,Z1305,Z2260,Z3569⟩,⟨Z533,Z1543,Z2418,Z3789⟩,⟨Z737,Z1773,(R (R Z2802 u117 117) u120 120),Z3965⟩,⟨(R u84 Z972 84),Z2016,(R u64 Z3267 64),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4167,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1086 21),(R Z2165 u105 105),Z3341⟩,⟨Z462,(R (R Z1393 u89 89) u123 123),(R u101 Z2317 101),Z3649⟩,⟨Z589,Z1585,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3875⟩,⟨Z789,Z1843,(R u122 (R u121 Z2977 121) 122),Z4049⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1144 21),Z2223,Z3439⟩,⟨Z488,(R u85 Z1475 85),Z2359,Z3713⟩,⟨Z622,(R u64 Z1622 64),Z2618,Z3916⟩,⟨Z819,(R u101 Z1895 101),Z3052,Z4071⟩⟩,⟨⟨Z176,(R u84 Z1220 84),Z2240,Z3505⟩,⟨Z515,Z1524,Z2395,Z3759⟩,⟨Z691,Z1729,(R u84 Z2683 84),Z3945⟩,⟨(R u84 Z925 84),(R u37 Z1969 37),Z3211,Z4115⟩⟩,⟨⟨Z309,(R Z1314 u58 58),Z2264,Z3575⟩,⟨Z545,Z1554,Z2434,Z3833⟩,⟨Z751,(R Z1788 u33 33),Z2849,Z3971⟩,⟨(R (R u84 Z1036 84) u92 92),Z2048,(R u64 Z3276 64),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u84 Z1041 84) u92 92),(R u57 Z2070 57),Z3318⟩,⟨Z379,Z1362,Z2270,Z3604⟩,⟨Z551,Z1561,Z2465,Z3858⟩,⟨Z773,Z1808,(R u57 Z2922 57),Z3978⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1110 85),Z2193,Z3375⟩,⟨Z471,Z1404,Z2336,Z3658⟩,⟨Z596,Z1592,Z2560,Z3886⟩,⟨Z805,Z1854,(R u122 (R u121 Z2982 121) 122),Z4056⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),Z2228,Z3454⟩,⟨Z498,Z1506,Z2370,Z3722⟩,⟨Z648,(R Z1653 u92 92),(R (R Z2641 u113 113) u123 123),Z3925⟩,⟨Z825,(R u37 Z1913 37),(R u57 Z3111 57),Z4078⟩⟩,⟨⟨Z182,(R u57 Z1242 57),Z2252,Z3524⟩,⟨Z520,Z1536,Z2409,Z3776⟩,⟨Z700,Z1751,Z2753,Z3953⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1987 101),Z3237,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),Z2122,Z3323⟩,⟨(R u1 Z414 1),Z1366,(R u37 Z2278 37),Z3620⟩,⟨Z558,Z1571,(R Z2482 u128 128),Z3863⟩,⟨Z779,Z1818,(R u57 Z2927 57),Z4035⟩⟩,⟨⟨(R u65 Z69 65),Z1129,Z2205,Z3408⟩,⟨Z475,Z1413,Z2345,Z3666⟩,⟨Z613,Z1599,(R Z2567 u58 58),Z3902⟩,⟨Z810,Z1870,(R u57 Z3003 57),Z4062⟩⟩,⟨⟨Z150,(R u85 Z1171 85),Z2233,Z3463⟩,⟨Z503,Z1513,Z2382,Z3746⟩,⟨(R Z665 u69 69),(R (R Z1657 u92 92) u128 128),Z2649,Z3932⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1934 101),Z3168,Z4106⟩⟩,⟨⟨Z261,Z1288,Z2257,Z3564⟩,⟨Z530,Z1540,Z2415,Z3783⟩,⟨Z723,Z1765,Z2797,Z3959⟩,⟨(R u84 Z969 84),(R u101 Z1998 101),(R (R Z3261 u125 125) u128 128),(R (R Z4129 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4164 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1078 21),(R Z2141 u58 58),Z3331⟩,⟨(R u65 Z443 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u37 Z2296 37),Z3641⟩,⟨Z570,Z1582,(R Z2486 u128 128),Z3871⟩,⟨Z784,Z1834,(R u122 (R u121 Z2974 121) 122),Z4043⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1141 21),(R (R Z2219 u105 105) u123 123),Z3432⟩,⟨Z479,(R u21 Z1461 21),Z2353,Z3708⟩,⟨(R Z617 u92 92),Z1609,Z2610,Z3909⟩,⟨Z816,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3013 57),Z4068⟩⟩,⟨⟨(R Z165 u20 20),(R u84 Z1213 84),Z2237,Z3498⟩,⟨Z511,Z1519,Z2389,Z3755⟩,⟨Z671,Z1724,(R u84 Z2677 84),Z3939⟩,⟨(R u84 Z922 84),(R u37 Z1959 37),(R Z3183 u58 58),Z4112⟩⟩,⟨⟨Z291,(R Z1310 u58 58),Z2261,Z3570⟩,⟨Z541,Z1546,Z2420,Z3791⟩,⟨Z743,Z1774,(R (R Z2803 u117 117) u120 120),Z3966⟩,⟨Z980,Z2029,(R u64 Z3268 64),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1103 85),Z2170,Z3351⟩,⟨Z463,Z1395,(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z590,Z1586,Z2541,Z3876⟩,⟨Z790,Z1844,(R u122 (R u121 Z2978 121) 122),Z4050⟩⟩,⟨⟨(R u1 Z103 1),Z1154,Z2224,Z3445⟩,⟨Z489,(R u85 Z1481 85),Z2366,Z3715⟩,⟨(R Z642 u5 5),Z1627,Z2619,Z3918⟩,⟨Z820,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u64 Z3070 64),Z4072⟩⟩,⟨⟨(R u84 Z177 84),Z1222,Z2241,Z3517⟩,⟨Z516,Z1527,Z2399,Z3763⟩,⟨Z694,Z1730,(R u84 Z2688 84),Z3946⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u64 Z3214 64),Z4116⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1335 u89 89) u92 92),Z2266,Z3578⟩,⟨Z546,Z1556,Z2435,Z3835⟩,⟨Z762,Z1796,Z2850,Z3972⟩,⟨(R (R u84 Z1037 84) u92 92),Z2052,(R u64 Z3277 64),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4146,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1050 21),(R u57 Z2074 57),Z3319⟩,⟨Z400,Z1363,Z2271,Z3610⟩,⟨Z554,Z1565,Z2468,Z3859⟩,⟨Z775,(R Z1813 u97 97),(R u57 Z2923 57),Z3979⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),Z2194,Z3395⟩,⟨Z472,Z1406,Z2340,Z3661⟩,⟨Z598,Z1595,(R Z2562 u58 58),Z3896⟩,⟨Z806,Z1866,(R u57 Z3000 57),Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),Z2230,Z3456⟩,⟨Z499,Z1507,Z2371,Z3724⟩,⟨Z651,(R (R Z1654 u92 92) u128 128),(R (R Z2642 u113 113) u123 123),Z3928⟩,⟨Z883,(R u37 Z1915 37),(R u57 Z3117 57),Z4103⟩⟩,⟨⟨(R u84 Z183 84),(R u57 Z1245 57),Z2254,Z3540⟩,⟨Z521,Z1537,Z2411,Z3778⟩,⟨Z719,Z1753,Z2770,Z3954⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1988 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4152,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1066 85),Z2135,Z3325⟩,⟨Z429,Z1367,(R u37 Z2284 37),Z3632⟩,⟨Z559,Z1572,Z2483,Z3864⟩,⟨Z780,Z1821,(R u57 Z2928 57),Z4038⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),Z2214,Z3412⟩,⟨Z476,(R u21 Z1449 21),Z2346,Z3668⟩,⟨(R Z614 u92 92),Z1600,(R Z2590 u113 113),Z3903⟩,⟨Z811,(R u37 Z1873 37),(R u57 Z3010 57),Z4063⟩⟩,⟨⟨Z156,Z1182,Z2234,Z3475⟩,⟨Z508,Z1514,Z2383,Z3749⟩,⟨(R Z666 u69 69),(R (R Z1658 u92 92) u128 128),Z2650,(R (R Z3936 u56 56) u120 120)⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1936 101),(R u64 Z3172 64),Z4107⟩⟩,⟨⟨Z264,Z1299,Z2258,Z3566⟩,⟨Z531,Z1541,Z2416,Z3784⟩,⟨Z724,Z1770,Z2798,Z3960⟩,⟨(R u84 Z970 84),(R u101 Z2000 101),(R (R Z3263 u123 123) u125 125),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4165,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R Z2142 u58 58),Z3337⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2304 101),Z3644⟩,⟨Z587,Z1583,(R Z2487 u128 128),Z3872⟩,⟨Z786,Z1839,(R u122 (R u121 Z2975 121) 122),(R (R Z4046 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1142 21),(R (R Z2220 u105 105) u123 123),Z3433⟩,⟨Z480,(R u21 Z1462 21),Z2356,Z3710⟩,⟨Z619,(R u64 Z1610 64),Z2615,(R (R Z3914 u56 56) u120 120)⟩,⟨Z817,(R u101 Z1889 101),(R u57 Z3014 57),Z4069⟩⟩,⟨⟨Z172,Z1216,Z2238,Z3500⟩,⟨Z512,Z1520,Z2392,Z3756⟩,⟨Z681,Z1726,Z2681,Z3940⟩,⟨(R u84 Z923 84),(R u37 Z1960 37),(R u122 Z3201 122),Z4113⟩⟩,⟨⟨Z305,(R Z1311 u58 58),Z2262,Z3572⟩,⟨Z542,Z1551,Z2425,Z3823⟩,⟨Z747,Z1782,Z2806,Z3969⟩,⟨(R Z988 u81 81),Z2042,(R u64 Z3270 64),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1104 85),Z2188,Z3353⟩,⟨Z465,Z1397,Z2329,Z3652⟩,⟨Z591,Z1587,Z2545,Z3879⟩,⟨Z794,Z1845,(R u122 (R u121 Z2979 121) 122),Z4053⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),Z2225,Z3446⟩,⟨Z491,(R u85 Z1487 85),Z2367,Z3716⟩,⟨(R Z644 u5 5),Z1634,Z2626,Z3919⟩,⟨Z821,Z1905,(R Z3076 u58 58),(R (R Z4075 u56 56) u120 120)⟩⟩,⟨⟨Z178,(R u84 Z1225 84),Z2242,Z3519⟩,⟨Z517,Z1529,Z2400,Z3765⟩,⟨Z696,Z1732,(R u84 Z2689 84),Z3949⟩,⟨Z936,(R u37 Z1973 37),(R u64 Z3215 64),(R (R Z4120 u56 56) u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z1341,Z2267,Z3579⟩,⟨Z547,Z1558,(R u64 Z2438 64),Z3837⟩,⟨Z764,Z1799,(R (R Z2855 u117 117) u120 120),Z3973⟩,⟨(R u84 Z1038 84),Z2055,(R u64 Z3280 64),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),Z3321⟩,⟨Z405,Z1364,Z2273,Z3613⟩,⟨Z555,Z1566,Z2470,Z3861⟩,⟨Z777,(R Z1814 u97 97),(R u57 Z2924 57),Z3980⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1112 85),Z2195,Z3399⟩,⟨Z473,Z1407,Z2341,Z3663⟩,⟨Z609,Z1597,(R Z2563 u58 58),Z3897⟩,⟨Z807,Z1868,(R u57 Z3001 57),Z4058⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1169 85),Z2231,Z3458⟩,⟨Z500,Z1511,Z2375,Z3742⟩,⟨Z657,(R (R Z1655 u92 92) u128 128),(R (R Z2644 u113 113) u123 123),Z3929⟩,⟨Z901,(R u101 Z1932 101),(R Z3129 u53 53),Z4104⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1248 57),Z2255,Z3543⟩,⟨Z522,Z1538,Z2413,Z3780⟩,⟨Z720,Z1754,Z2771,(R (R Z3957 u56 56) u120 120)⟩,⟨(R (R Z960 u17 17) u20 20),(R u101 Z1995 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4162 u56 56) u120 120),Z35,Z35⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2138 u58 58),Z3327⟩,⟨(R u65 Z434 65),Z1384,(R u37 Z2287 37),Z3635⟩,⟨Z560,Z1577,(R Z2484 u128 128),Z3866⟩,⟨Z782,Z1822,(R (R u57 Z2929 57) u58 58),Z4041⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R (R Z2217 u105 105) u123 123),Z3413⟩,⟨Z477,(R u21 Z1452 21),Z2347,Z3670⟩,⟨(R Z615 u92 92),Z1605,Z2594,Z3906⟩,⟨Z813,(R u37 Z1875 37),(R u57 Z3011 57),Z4064⟩⟩,⟨⟨Z159,Z1190,Z2235,Z3488⟩,⟨Z509,Z1517,Z2387,Z3752⟩,⟨(R Z668 u69 69),Z1712,Z2655,Z3937⟩,⟨(R u84 Z920 84),(R u101 Z1941 101),(R u64 Z3174 64),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨(R Z270 u5 5),Z1302,Z2259,Z3568⟩,⟨Z532,Z1542,Z2417,Z3786⟩,⟨Z734,Z1771,Z2799,Z3964⟩,⟨(R u84 Z971 84),Z2011,(R u64 Z3265 64),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4166,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R Z2143 u58 58),Z3339⟩,⟨Z459,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2311 101),Z3645⟩,⟨Z588,Z1584,(R u57 Z2490 57),Z3874⟩,⟨Z788,Z1842,(R u122 (R u121 Z2976 121) 122),Z4048⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1143 21),(R (R Z2222 u105 105) u123 123),Z3437⟩,⟨Z486,(R u21 Z1467 21),Z2358,Z3712⟩,⟨Z621,Z1620,Z2616,Z3915⟩,⟨Z818,(R u101 Z1891 101),(R u57 Z3015 57),Z4070⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1219 84),Z2239,Z3503⟩,⟨Z513,Z1521,Z2394,Z3757⟩,⟨Z687,Z1727,(R u84 Z2682 84),Z3944⟩,⟨(R u84 Z924 84),(R u37 Z1961 37),(R (R Z3208 u125 125) u128 128),Z4114⟩⟩,⟨⟨Z308,(R Z1312 u58 58),Z2263,Z3574⟩,⟨Z544,Z1553,Z2427,Z3830⟩,⟨Z749,Z1785,Z2824,Z3970⟩,⟨(R u84 Z1025 84),Z2046,(R u64 Z3271 64),(R (R Z4137 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1106 85),Z2191,Z3359⟩,⟨Z466,Z1398,Z2330,Z3653⟩,⟨Z592,Z1588,Z2551,Z3880⟩,⟨Z801,Z1851,(R u122 (R u121 Z2980 121) 122),Z4054⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),Z2226,Z3449⟩,⟨Z496,(R (R Z1496 u89 89) u125 125),Z2368,Z3718⟩,⟨Z645,Z1635,Z2630,Z3923⟩,⟨Z822,(R u37 Z1907 37),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u84 Z179 84),(R Z1232 u120 120),Z2243,Z3521⟩,⟨Z518,Z1530,Z2401,Z3773⟩,⟨Z697,(R Z1735 u33 33),(R u84 Z2693 84),Z3950⟩,⟨Z954,(R u101 Z1985 101),(R u64 Z3219 64),Z4121⟩⟩,⟨⟨Z375,Z1349,Z2268,Z3598⟩,⟨Z548,Z1559,(R u64 Z2445 64),Z3839⟩,⟨Z771,Z1800,(R (R Z2856 u117 117) u120 120),Z3974⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2060 u120 120),(R u64 Z3283 64),Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
