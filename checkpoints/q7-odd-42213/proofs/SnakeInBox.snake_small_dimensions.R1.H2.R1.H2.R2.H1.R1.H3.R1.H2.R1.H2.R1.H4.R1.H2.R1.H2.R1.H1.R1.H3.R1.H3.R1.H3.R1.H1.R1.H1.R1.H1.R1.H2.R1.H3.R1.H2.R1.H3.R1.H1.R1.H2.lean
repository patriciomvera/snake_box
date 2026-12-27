import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 1433773) (lf 6241787981) (lf 15973761222)) (node (node (lf 112710479093893) (lf 11275567132) (lf 112710479093893) (lf 112710479093893)) (lf 8855301943827497320592) (lf 8855446076609906966728) (lf 13577312605488242360368)) (node (node (lf 1761415) (lf 109963242962996) (lf 1761415) (lf 1761415)) (lf 139100905971869) (lf 14967087323) (lf 1139548160517701820)) (node (node (lf 6509830173) (lf 138553498501216) (lf 6509830173) (lf 6509830173)) (lf 55531042021381) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3211631) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 1695823) (lf 2056427)) (node (node (lf 82209907429036952849072140) (lf 11275583518) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 103366241173668) (lf 14430134419) (lf 1007667)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117051) (lf 68725987057741) (lf 141304359002353)) (node (node (lf 123708011454621) (lf 139654083887216) (lf 123708011454621) (lf 123708011454621)) (lf 47834058006599) (lf 9371954918371161129118) (lf 3211569))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 13893165199) (lf 139104396091565)) (node (node (lf 1728659) (lf 12885426211) (lf 1728659) (lf 1728659)) (lf 12685107379) (lf 990909030104334484) (lf 17181909208)) (node (node (lf 121508719730829) (lf 16912449603) (lf 121508719730829) (lf 121508719730829)) (lf 4362592317) (lf 123709890928845) (lf 141303956250817)) (node (lf 99517145063557) (lf 57729259987013) (lf 141302345474265) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 101553901283135817486237712) (lf 140203907735759)) (node (node (lf 117110136283283) (lf 1376323) (lf 117110136283283) (lf 117110136283283)) (lf 68723570745373) (lf 136904298930391) (lf 2072701)) (node (node (lf 12819095707) (lf 14227955796) (lf 12819095707) (lf 12819095707)) (lf 1153027620096835744) (lf 53332690034775) (lf 3350935)) (node (lf 11342766215) (lf 936859236700815496) (lf 1876069) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 7315628109) (lf 130857051930790)) (node (node (lf 17043571204103) (lf 13087506460) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 8855446076609906933904) (lf 141303419363505)) (node (node (lf 172041) (lf 125356405981236) (lf 172041) (lf 172041)) (lf 9298023808194401632412) (lf 16846119067) (lf 1720444884832075838)) (node (node (lf 4362346513) (lf 136354743648356) (lf 4362346513) (lf 4362346513)) (lf 125907840344261) (lf 140202833862871) (lf 3326235))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 5436465167) (lf 62129722662957)) (node (node (lf 6493974569610265067656) (lf 109961766567966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241058964) (lf 51132995624981) (lf 1666398938913718322)) (node (node (lf 33537319477269) (lf 136352327729216) (lf 33537319477269) (lf 33537319477269)) (lf 106115691307167) (lf 51132995575837) (lf 141304358969569)) (node (lf 1008911880453079196) (lf 118211393167559) (lf 53332689952801) (lf 3506485))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 8781650092566125265038) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 14227767331) (lf 46732801122323) (lf 46732801122323)) (lf 16845856923) (lf 188022797295698) (lf 8523849851)) (node (node (lf 8117414157133615939724) (lf 116561655005256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691421857) (lf 123709890863261) (lf 9482770506747171700928)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 141302345441489) (lf 3375433))) (node (node (node (lf 756683911430455428) (lf 85771570872336) (lf 756683911430455428) (lf 756683911430455428)) (lf 106114751766697) (lf 132506252353743) (lf 17114718383)) (node (node (lf 117110136283269) (lf 14362673238) (lf 117110136283269) (lf 117110136283269)) (lf 139101174472891) (lf 136903762026697) (lf 1711436586065559612)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 811075) (lf 53332690001951) (lf 3482023)) (node (lf 1368199) (lf 647245) (lf 13134550210374361710628) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 15906513101) (lf 66528037642313)) (node (node (lf 96217938927759) (lf 123155772080156) (lf 96217938927759) (lf 96217938927759)) (lf 12550824083) (lf 6107603027) (lf 1153054011731837136)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956091) (lf 68725987057755) (lf 141304358985967)) (node (node (lf 88521357631633) (lf 16643981419) (lf 88521357631633) (lf 88521357631633)) (lf 125907571875973) (lf 140202699612375) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 7449862223) (lf 68726792429613)) (node (node (lf 7674638256168252850312) (lf 125354929586206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12752142502) (lf 1531270608053633044) (lf 1859795)) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114325179) (lf 105181121531399715726917660) (lf 141304358772929)) (node (lf 811043) (lf 118210990497927) (lf 1585320401457348640) (lf 3211583))) (node (node (node (lf 1140924423) (lf 3416479) (lf 1140924423) (lf 1140924423)) (lf 62126769446959) (lf 62128917192783) (lf 9298226494919463764140)) (node (node (lf 3556941829) (lf 876579) (lf 3556941829) (lf 3556941829)) (lf 68723570860085) (lf 14967054551) (lf 8523833403)) (node (node (lf 34636696870927) (lf 13422649416) (lf 34636696870927) (lf 34636696870927)) (lf 106115557105825) (lf 139103053717661) (lf 9482761497348356702400)) (node (lf 1026915284316102788) (lf 119310502125765) (lf 8302034753247350751392) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 105562780467216) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607917) (lf 132505178579145) (lf 62129856946281)) (node (node (lf 954862087049461892) (lf 1925288) (lf 954862087049461892) (lf 954862087049461892)) (lf 106115557138605) (lf 1117012018962530504) (lf 139105067180253)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 1859779) (lf 69825364451415) (lf 3178765)) (node (lf 792726454291169416) (lf 1794253) (lf 129757741859012) (lf 3408215)))) (node (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 15906611405) (lf 1007723)) (node (node (lf 44531361898505) (lf 136349911810076) (lf 44531361898505) (lf 44531361898505)) (lf 3557072917) (lf 14430150867) (lf 1153054011731607728)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (lf 69823216607263) (lf 68725718605853) (lf 1153061709118423230)) (node (node (lf 123705863954577) (lf 17046683755) (lf 123705863954577) (lf 123705863954577)) (lf 7822338331541218279556) (lf 122609976598687) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (lf 7449468943) (lf 14966989007) (lf 139104396091621)) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (lf 171531867521076) (lf 121510599237781) (lf 2039929)) (node (node (lf 103914654638229) (lf 15301640259) (lf 103914654638229) (lf 103914654638229)) (lf 17114325151) (lf 123709890977949) (lf 141304224686305)) (node (lf 10773132750418740527108) (lf 14430036103) (lf 141302345490653) (lf 3375425))) (node (node (node (lf 4899086345) (lf 3539325) (lf 4899086345) (lf 4899086345)) (lf 11215908654132681342992) (lf 62128917192777) (lf 13503521126143666798638)) (node (node (lf 46732801122309) (lf 16912449571) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311917) (lf 123709622509781) (lf 17114816731)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 1153027620231151792) (lf 9298167940976811344028) (lf 3252619)) (node (lf 96218610196615) (lf 119310502109321) (lf 9445746396616225063072) (lf 3260747))) (node (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 132506252353737) (lf 62129722695761)) (node (node (lf 1761427) (lf 17047027838) (lf 1761427) (lf 1761427)) (lf 139101174472877) (lf 6241869907) (lf 139104127525053)) (node (node (lf 53328528793617) (lf 125359358771296) (lf 53328528793617) (lf 53328528793617)) (lf 55531042054213) (lf 69825364418591) (lf 3522835)) (node (lf 385059) (lf 1794243) (lf 129757741613220) (lf 3539287))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 1532077) (lf 7315529805) (lf 15973761190)) (node (node (lf 112711552835717) (lf 98966515908636) (lf 112711552835717) (lf 112711552835717)) (lf 1466419) (lf 8265082710607389065360) (lf 13577312604388730732592)) (node (node (lf 117658348568710) (lf 116560312827956) (lf 117658348568710) (lf 117658348568710)) (lf 139100905906333) (lf 14832853203) (lf 1153060608667254972)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 97926090784102505085681668) (lf 140202833862875) (lf 3473689))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 5436465223) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 98966650126366) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241173652) (lf 14698569875) (lf 811091)) (node (node (lf 981886983952621714) (lf 12885778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575599) (lf 53332555702301) (lf 141304359002337)) (node (node (lf 123708011454609) (lf 138555109113976) (lf 123708011454609) (lf 123708011454609)) (lf 47833655336967) (lf 9371950412022486253726) (lf 3326257))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 16040845519) (lf 132507057627309)) (node (node (lf 1220629) (lf 548899) (lf 1220629) (lf 1220629)) (lf 12685107355) (lf 990910679573102740) (lf 2040024)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362575921) (lf 139103322218709) (lf 141303956119745)) (node (lf 125906229469349) (lf 57729796874311) (lf 123709890961569) (lf 3293509))) (node (node (node (lf 110510650499205) (lf 3473791) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783057) (lf 123709085573321) (lf 140203907735727)) (node (node (lf 99516339626117) (lf 1597608) (lf 99516339626117) (lf 99516339626117)) (lf 95507501207548606221221916) (lf 136903762043081) (lf 68726792364093)) (node (node (lf 14966579355) (lf 131955623329876) (lf 14966579355) (lf 14966579355)) (lf 565315) (lf 69825498701915) (lf 3391749)) (node (lf 11745419399) (lf 972888033719779464) (lf 57731139018789) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 7315496973) (lf 66528037642341)) (node (node (lf 43432789811215) (lf 109961632350236) (lf 43432789811215) (lf 43432789811215)) (lf 12148170899) (lf 8855446076609772716176) (lf 141303419347153)) (node (node (lf 270345) (lf 12080472116) (lf 270345) (lf 270345)) (lf 9298010295745849426076) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (node (lf 6509830161) (lf 138553766936676) (lf 6509830161) (lf 6509830161)) (lf 112713432342661) (lf 123710025162911) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 6375989319) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 116558836432926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1564851) (lf 51132995510293) (lf 2056419)) (node (node (lf 51131384602653) (lf 138551351017536) (lf 51131384602653) (lf 51131384602653)) (lf 140200686117039) (lf 68725718556701) (lf 141304358969537)) (node (lf 1008911880453079184) (lf 13893181639) (lf 53332555735073) (lf 3522869))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 16040452239) (lf 1712209) (lf 9298240007368016167084)) (node (node (lf 1946329093) (lf 14362001443) (lf 1946329093) (lf 1946329093)) (lf 9224227824150620029082) (lf 188022327492678) (lf 8389615707)) (node (node (lf 8117414155484147122316) (lf 117661166649416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691323553) (lf 139103322218653) (lf 9482770506747171569856)) (node (lf 125905692565637) (lf 12101532526851584983048) (lf 141302345441441) (lf 3408201))) (node (node (node (lf 900799099506311300) (lf 86871082516496) (lf 900799099506311300) (lf 900799099506311300)) (lf 97318390276241) (lf 123709085573265) (lf 16040714415)) (node (node (lf 810733704834072708) (lf 15033761888) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916399665309) (lf 136904298930377) (lf 14020088513050138345532)) (node (node (lf 2214846493) (lf 123159664394326) (lf 2214846493) (lf 2214846493)) (lf 1614019) (lf 69825498701903) (lf 3514795)) (node (lf 97318121824421) (lf 12175328519692063703106) (lf 13134568226422339960868) (lf 3490133)))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14832738501) (lf 893035)) (node (node (lf 113810124972175) (lf 125354795368476) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 5704933395) (lf 1153054011731837104)) (node (node (lf 50029859676187) (lf 139650057355316) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956079) (lf 53332555816989) (lf 141304358887615)) (node (node (lf 106113677910173) (lf 16644923512) (lf 106113677910173) (lf 106113677910173)) (lf 125908377247941) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 7449731087) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252833928) (lf 10604077086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 532533) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 85837127663781805736230924) (lf 14362894422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 141304224751857)) (node (lf 1351717) (lf 13490512007) (lf 12986944728738600452128) (lf 3277119))) (node (node (node (lf 4899020807) (lf 3441021) (lf 4899020807) (lf 4899020807)) (lf 35737416605713) (lf 53331750412305) (lf 1957999)) (node (node (lf 5704425477) (lf 1925155) (lf 5704425477) (lf 5704425477)) (lf 68723570860061) (lf 14564384967) (lf 17114833147)) (node (node (lf 10551960966121102983182) (lf 131954818023496) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 141300197728433) (lf 139103053652125) (lf 3162371)) (node (lf 1026919682362613892) (lf 110514274869385) (lf 9445746397716005191840) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 116557896908816) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833297) (lf 114912724066449) (lf 62129856946257)) (node (node (lf 954862087519248516) (lf 16107503728) (lf 954862087519248516) (lf 954862087519248516)) (lf 106115557138589) (lf 1117015867454570696) (lf 139105067180221)) (node (node (lf 2214846481) (lf 136353804124246) (lf 2214846481) (lf 2214846481)) (lf 1613893) (lf 52232909938719) (lf 3326223)) (node (lf 92919873962120) (lf 1695939) (lf 129757741858980) (lf 3424599)))) (node (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 14832738445) (lf 1941739)) (node (node (lf 44533509398543) (lf 138548935098396) (lf 44533509398543) (lf 44533509398543)) (lf 33538661720085) (lf 14698586323) (lf 1153054011597390000)) (node (node (lf 120407194837147) (lf 116561118134336) (lf 120407194837147) (lf 120407194837147)) (lf 11732417495893935505438) (lf 53332555767885) (lf 1153061708313116862)) (node (node (lf 123708011454623) (lf 17047576702) (lf 123708011454623) (lf 123708011454623)) (lf 8412634141899923931268) (lf 140202699579551) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 16040730831) (lf 132507057823949)) (node (node (lf 12013707411) (lf 139648580960286) (lf 12013707411) (lf 12013707411)) (lf 4228358203) (lf 990910679573217476) (lf 25233924200)) (node (node (lf 121506840682645) (lf 1597547) (lf 121506840682645) (lf 121506840682645)) (lf 140200551768223) (lf 139103053766869) (lf 141304224686273)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 123710025212065) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (lf 11216124835161333678124) (lf 53331750363153) (lf 17114734831)) (node (node (lf 83418980840616371454885892) (lf 17046683683) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723839311901) (lf 119311441764553) (lf 17114816699)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 1153027620231151776) (lf 9298167940976811278492) (lf 3260675)) (node (lf 11745435815) (lf 119311039013001) (lf 1859683) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607889) (lf 123709085524113) (lf 13577312605488510992464)) (node (node (lf 1302663) (lf 105565196386356) (lf 1302663) (lf 1302663)) (lf 139101174472861) (lf 8255152219) (lf 1153060609606910172)) (node (node (lf 53330676293663) (lf 15033262176) (lf 53330676293663) (lf 53330676293663)) (lf 46734143692805) (lf 105784551419033653416149022) (lf 3277077)) (node (lf 876591) (lf 1053962173398220994) (lf 16040878247) (lf 3391835))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 1925293) (lf 6241755205) (lf 15168225446)) (node (node (lf 918828891648401540) (lf 105563585773596) (lf 918828891648401540) (lf 918828891648401540)) (lf 3557187603) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 2214764553) (lf 117659824472116) (lf 2214764553) (lf 2214764553)) (lf 9298023808194401697964) (lf 16846135515) (lf 2089087)) (node (node (lf 53328528777233) (lf 15301697636) (lf 53328528777233) (lf 53328528777233)) (lf 97926681079912863791333380) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 6376005711) (lf 68727060930661)) (node (node (lf 97316510998665) (lf 105563719991326) (lf 97316510998665) (lf 97316510998665)) (lf 99517749035156) (lf 8043744303020015894674) (lf 811059)) (node (node (lf 1286173) (lf 15772155968) (lf 1286173) (lf 1286173)) (lf 12953575583) (lf 68725987057693) (lf 141304359002305)) (node (node (lf 864779649745649808) (lf 139654620758136) (lf 864779649745649808) (lf 864779649745649808)) (lf 12027628456416746422278) (lf 1843297) (lf 3391797))) (node (node (node (lf 13355786375) (lf 3506553) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 14966972559) (lf 139104127590605)) (node (node (lf 1946329107) (lf 1597475) (lf 1946329107) (lf 1946329107)) (lf 16845873339) (lf 1761367) (lf 17181909208)) (node (node (lf 8117288054694580748428) (lf 17046683715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11806208975238779502624) (lf 123709890928797) (lf 141303419248833)) (node (lf 125905424130181) (lf 44535120453641) (lf 141302345474257) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 3506559) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607919) (lf 132505178595529) (lf 132507191861423)) (node (node (lf 117108525670533) (lf 13423149128) (lf 117108525670533) (lf 117108525670533)) (lf 106115557187765) (lf 123709622493385) (lf 1711436586065690716)) (node (node (lf 12819095695) (lf 136353669906516) (lf 12819095695) (lf 12819095695)) (lf 581699) (lf 53332690001999) (lf 3416479)) (node (lf 1433767) (lf 972891882211819656) (lf 13134568226422340206660) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14027432133) (lf 62129454227529)) (node (node (lf 9961593105863934074886) (lf 116558702215196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532083) (lf 1728595) (lf 141303419347121)) (node (node (lf 153933775536136) (lf 131953475846196) (lf 153933775536136) (lf 153933775536136)) (lf 9298023808193998979228) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 6510092321) (lf 139653278580836) (lf 6510092321) (lf 6510092321)) (lf 125908377215173) (lf 123710025097375) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 7449731143) (lf 68727060930605)) (node (node (lf 7674638247921714299016) (lf 117658348077086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466535) (lf 1531274456545771588) (lf 2056403)) (node (node (lf 33537050976269) (lf 139650862661696) (lf 33537050976269) (lf 33537050976269)) (lf 140200686117023) (lf 68725718491165) (lf 141304358904033)) (node (lf 303139) (lf 113812943986823) (lf 1585320401457348688) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 53331750412361) (lf 8855504637150434525356)) (node (node (lf 3557007381) (lf 15033172003) (lf 3557007381) (lf 3557007381)) (lf 1548349) (lf 188022797295686) (lf 8389615675)) (node (node (lf 8117414157133615890572) (lf 123158724870216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197744817) (lf 139103053717709) (lf 9482770506746634698944)) (node (lf 125906229436549) (lf 12101532530700077023240) (lf 141302345375905) (lf 3424585))) (node (node (node (lf 900812293645844612) (lf 11275468816) (lf 900812293645844612) (lf 900812293645844612)) (lf 132503030833321) (lf 132505178595473) (lf 9372026984762365821102)) (node (node (lf 954848892909928580) (lf 15302197348) (lf 954848892909928580) (lf 954848892909928580)) (lf 139100906021045) (lf 1008925627905638600) (lf 1711436585126035516)) (node (node (lf 18144022470673) (lf 125358687682646) (lf 18144022470673) (lf 18144022470673)) (lf 1630403) (lf 53332689936415) (lf 3547567)) (node (lf 792726454291169416) (lf 1695949) (lf 125909316706469) (lf 3539285)))) (node (node (node (node (lf 106662426886276) (lf 3375461) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 15906480325) (lf 909419)) (node (node (lf 927837191354310790) (lf 10469859356) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074917) (lf 6107619411) (lf 1085498367919390896)) (node (node (lf 10404369013426366930962) (lf 12885450816) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823350956063) (lf 68725718605909) (lf 1153061709118554334)) (node (node (lf 123705863954589) (lf 16912449643) (lf 123705863954589) (lf 123705863954589)) (lf 117111747289221) (lf 140202699612319) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 100949364644900102929432590) (lf 110016824881924623630434348)) (node (node (lf 10109185075051814354963) (lf 131951999451166) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 991285) (lf 121510599237843) (lf 1728691)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 12819226783) (lf 123709890978005) (lf 141304224751841)) (node (lf 55528894341157) (lf 14430101703) (lf 1585320401457250336) (lf 3309887))) (node (node (node (lf 1140924421) (lf 3473789) (lf 1140924421) (lf 1140924421)) (lf 62126769446957) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 5704687637) (lf 16107044899) (lf 5704687637) (lf 5704687637)) (lf 68723839311925) (lf 14967038151) (lf 16980599003)) (node (node (lf 10551960982613844549658) (lf 136352864600136) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 141300197630113) (lf 9298167940976811344076) (lf 3187075)) (node (lf 1026919682631049348) (lf 114912455614601) (lf 9445746397716005126304) (lf 3195211))) (node (node (node (lf 9887797121271134814221) (lf 123154966773776) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751733905) (lf 132506252353741) (lf 62129856913489)) (node (node (lf 1302675) (lf 16644374648) (lf 1302675) (lf 1302675)) (lf 139101174472885) (lf 1117015867454554312) (lf 141304224653501)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 46734412161093) (lf 69825364418639) (lf 3375377)) (node (lf 96768366002312) (lf 1794255) (lf 125909249589412) (lf 3473751)))) (node (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 15906480269) (lf 1958123)) (node (node (lf 26939175837705) (lf 139648446742556) (lf 26939175837705) (lf 26939175837705)) (lf 11363464594523139899412) (lf 14295916691) (lf 1007715)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 12953575611) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 8412670172895966150788) (lf 140202699514015) (lf 3326251))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (lf 12819243183) (lf 14966972615) (lf 132507057823917)) (node (node (lf 1269907) (lf 1376291) (lf 1269907) (lf 1269907)) (lf 8254890043) (lf 990910679573217428) (lf 17181909208)) (node (node (lf 121508719763613) (lf 16643981379) (lf 121508719763613) (lf 121508719763613)) (lf 9371810785588751483038) (lf 121510733455517) (lf 141304224555201)) (node (lf 95119098552453) (lf 1646665) (lf 141302345490593) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783081) (lf 62127843385361) (lf 16175194319)) (node (node (lf 99516339626131) (lf 12080971828) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810925) (lf 136903762043093) (lf 16846119099)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 9445602264933595480224) (lf 9298167940976408625308) (lf 3293443)) (node (lf 11342766215) (lf 972891882211819716) (lf 13060772240729089523746) (lf 3342667))) (node (node (node (lf 112710479126669) (lf 86871887822876) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 132505178546321) (lf 13577312605488510992432)) (node (node (lf 14429708423) (lf 12080144436) (lf 14429708423) (lf 14429708423)) (lf 103915996946589) (lf 6241869851) (lf 1153060609606910140)) (node (node (lf 2214830097) (lf 131956428636256) (lf 2214830097) (lf 2214830097)) (lf 55530236715013) (lf 105785658228184424664121374) (lf 3375385)) (node (lf 483363) (lf 1679437) (lf 15235342503) (lf 3178845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 7315497029) (lf 15973531814)) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (lf 1482931) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 270357) (lf 123157382692916) (lf 270357) (lf 270357)) (lf 9298023808194401697948) (lf 14832853147) (lf 1720444884832075870)) (node (node (lf 53330676293661) (lf 131956697071716) (lf 53330676293661) (lf 53330676293661)) (lf 117111747322053) (lf 123710025162959) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 7449747535) (lf 62129722662989)) (node (node (lf 97317584773261) (lf 13087522846) (lf 97317584773261) (lf 97317584773261)) (lf 846776247694688404) (lf 1744981) (lf 679987)) (node (node (lf 51131384569883) (lf 131954281152576) (lf 51131384569883) (lf 51131384569883)) (lf 17114341567) (lf 68725718556749) (lf 141304358969585)) (node (node (lf 1008894837821505680) (lf 139654889193596) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12027664488512300269574) (lf 53332690051153) (lf 3424565))) (node (node (node (lf 1171591) (lf 3539321) (lf 1171591) (lf 1171591)) (lf 12819226767) (lf 16040714383) (lf 139104127590573)) (node (node (lf 5704425491) (lf 13422362659) (lf 5704425491) (lf 5704425491)) (lf 12819325083) (lf 1540282755446358086) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 17047249022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691421873) (lf 139103322218701) (lf 9482770506747171700960)) (node (lf 99517413499013) (lf 44535120437257) (lf 123709890896033) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849681) (lf 114912858284177) (lf 17114718415)) (node (node (lf 117110136348821) (lf 14228455508) (lf 117110136348821) (lf 117110136348821)) (lf 106115557187741) (lf 136904298930389) (lf 1711436586065690684)) (node (node (lf 8191210140627843104910) (lf 138552693194836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 680003) (lf 69825498701911) (lf 3449251)) (node (lf 11745419399) (lf 972891882211803272) (lf 13134568226422340206628) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14832771277) (lf 66527500738633)) (node (node (lf 87420906365063) (lf 117658213859356) (lf 87420906365063) (lf 87420906365063)) (lf 1466515) (lf 5839167571) (lf 132507057660081)) (node (node (lf 17044376608787) (lf 136351522422836) (lf 17044376608787) (lf 17044376608787)) (lf 1564735) (lf 53332555817045) (lf 14093884496544365527102)) (node (node (lf 53330676293649) (lf 16107044971) (lf 53330676293649) (lf 53330676293649)) (lf 117111478853765) (lf 140202833862815) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 5302181903) (lf 68726792429645)) (node (node (lf 7674638256168252850316) (lf 123155906297886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564839) (lf 1531274456545771540) (lf 2056371)) (node (node (lf 85837127537679366701088780) (lf 14227767363) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819325087) (lf 105180088500219139439820828) (lf 141304358904001)) (node (lf 417827) (lf 14430052551) (lf 12986944728738600452128) (lf 3178813))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 35737416622097) (lf 62127843434569) (lf 9298240007368015970476)) (node (node (lf 5704491029) (lf 15301640227) (lf 5704491029) (lf 5704491029)) (lf 35738222026781) (lf 14564384979) (lf 8523833435)) (node (node (lf 1302559) (lf 125357748158536) (lf 1302559) (lf 1302559)) (lf 141300197744801) (lf 121510330736797) (lf 9482770504547611443392)) (node (lf 810742502202318980) (lf 12101532530700077006856) (lf 9445746397716005191888) (lf 3457353))) (node (node (node (lf 1155085) (lf 98965710602256) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 123709085556937) (lf 1974385)) (node (node (lf 954862087519248530) (lf 1376363) (lf 954862087519248530) (lf 954862087519248530)) (lf 139100906021021) (lf 1117015867454570708) (lf 141304224768189)) (node (node (lf 35736342749213) (lf 14362173526) (lf 35736342749213) (lf 35736342749213)) (lf 1728707) (lf 69825498701855) (lf 3383707)) (node (lf 96768366002340) (lf 1679555) (lf 130307497435301) (lf 3359063)))) (node (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 13758931085) (lf 876643)) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 87421711769747) (lf 13087801408) (lf 87421711769747) (lf 87421711769747)) (lf 69823216705567) (lf 51133398294557) (lf 1153061709118554302)) (node (node (lf 106113677910161) (lf 16913358972) (lf 106113677910161) (lf 106113677910161)) (lf 125908377182341) (lf 140202699579599) (lf 3195179))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 14027448519) (lf 110016824868412175078228012)) (node (node (lf 1220755) (lf 136350046027806) (lf 1220755) (lf 1220755)) (lf 991297) (lf 117112149942421) (lf 137454121795762)) (node (node (lf 103914654638235) (lf 15033983072) (lf 103914654638235) (lf 103914654638235)) (lf 17114325167) (lf 139103322218715) (lf 141304224751809)) (node (lf 55528894275589) (lf 13893165191) (lf 1585320401323032608) (lf 3350935))) (node (node (node (lf 4899020805) (lf 3506557) (lf 4899020805) (lf 4899020805)) (lf 62126769446929) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 16643981347) (lf 46732801187861) (lf 46732801187861)) (lf 35738221912093) (lf 999917878962176198) (lf 16980598971)) (node (node (lf 10551960982613844549646) (lf 138551887888456) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 869299194305052832) (lf 8265136760400524181660) (lf 3227907)) (node (lf 11745435815) (lf 119310502125705) (lf 9445746397715736690848) (lf 3244363))) (node (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607913) (lf 123709085556881) (lf 62129856716849)) (node (node (lf 14429708435) (lf 16912810108) (lf 14429708435) (lf 14429708435)) (lf 106115557073053) (lf 6376104027) (lf 141304224522429)) (node (node (lf 6509830175) (lf 139652339056726) (lf 6509830175) (lf 6509830175)) (lf 55530505183301) (lf 52232641437727) (lf 3522833)) (node (lf 96768365985928) (lf 1925327) (lf 1062975421309026468) (lf 3490135)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3178861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906250925) (lf 8707854109071898083468) (lf 1925347)) (node (node (lf 44531361882121) (lf 10603487262) (lf 44531361882121) (lf 44531361882121)) (lf 103915996881045) (lf 14698602707) (lf 1007699)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 53332555767837) (lf 141304359002361)) (node (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 1630279) (lf 8265145767599913156766) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 16040714439) (lf 139104396091597)) (node (node (lf 1466515) (lf 12080021539) (lf 1466515) (lf 1466515)) (lf 12819341499) (lf 972894631594852500) (lf 2097401)) (node (node (lf 121506572181645) (lf 16644595832) (lf 121506572181645) (lf 121506572181645)) (lf 1581121) (lf 139103053766813) (lf 141303956250849)) (node (lf 125905692598437) (lf 44535120453701) (lf 123709890961617) (lf 3178821))) (node (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (lf 97318524493969) (lf 62128917192721) (lf 16175194287)) (node (node (lf 117108525670547) (lf 12886278208) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 123709622509769) (lf 9372081034554964132026)) (node (node (lf 10671579279) (lf 125358553464916) (lf 10671579279) (lf 10671579279)) (lf 1153027620231053472) (lf 1826911) (lf 3326211)) (node (lf 1384615) (lf 7969930299079227113608) (lf 1876195) (lf 3359055))) (node (node (node (lf 95118293049477) (lf 10469269532) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 132506252353681) (lf 13577312605488510795824)) (node (node (lf 1761439) (lf 13087703092) (lf 1761439) (lf 1761439)) (lf 139100905971885) (lf 104576584825608357357961242) (lf 1153060609606779068)) (node (node (lf 4362346525) (lf 136354475212896) (lf 4362346525) (lf 4362346525)) (lf 55531042086981) (lf 105785658223678075989245982) (lf 3408153)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 16040648871) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e063c088411011 0x38c0e382fd0551 0x38c0e082a8838f 0x26ae364870a9353) (w 0x50a4d6c48f0991 0x12b24d7c2210446 0x1fa44d8c6e50d3e 0x206c3b3876910a6)) (q (w 0xde430685eb1032 0xcac10447698c4a 0x1a7c38543218642 0x26d642888169367) (w 0x13324dbc4170109 0x165c26b49b98ad2 0x26f642e87ee9377 0x201c4dfc851109d))) (q (q (w 0x16c44e1c6e51383 0x271e3178521138b 0x1c524e4c6b30c05 0xc41cd49cb8d5a) (w 0x1bec25d84bd0c72 0x47a4e6c49b0daa 0x48a09ac1350172 0x273e0a2814d0586)) (q (w 0x274637d86ad0979 0x12ba4e9c6d30df5 0x217442d49d5891e 0x1c2c4ecc84d13af) (w 0x276e36485790dd2 0x2776074838f097d 0x1b944efc9bf1055 0x18e448449e18cf6)))) (q (q (q (w 0x247a4f1c90d1222 0x24aa4f2c7370e6a 0x279e4f289810e86 0x2604495819b1171) (w 0xc7c194820893d3 0x24042748902863f 0x13a448d4329921e 0x1e2a4f5c9291232)) (q (w 0x217441d478b90a2 0x1c9437f49ed90b6 0x21743f149ef8da6 0x66c49449f18fde) (w 0x1aa24f9c97f116e 0x24aa41ac76f106a 0x24b24fac72b0e3e 0x27d64fa89a70e6e))) (q (q (w 0x1bfa4fbc84b0fa9 0xbd44f749f98da6 0x27f642e880493f7 0x27fe2da885b90b6) (w 0x1c8c36982ff0dfd 0x269439289289403 0x1c5a501c9f51346 0x1a8c2f44a058cb6)) (q (w 0x282642887e4940f 0x27f43f74a0b900e 0x1d9440385b693fb 0x27f42634a0d8fca) (w 0x28460ef8604941f 0x237c48c8a13875e 0x203c4064a15923a 0x285e3648706901b))))) (q (q (q (q (w 0x1c1a3f3c8410fcd 0x286e2638a198d3e 0x12ea50ec9ff0e15 0x1b4c37e4a1f870e) (w 0x288e39189f89443 0x822512c6d70595 0xe1c2614a2784d2 0x28ae13b83609453)) (q (w 0x1bf2516c41d0e01 0x200c3ed4a2f8d5e 0x28c60ff83eb0f36 0x28ce30e86630411) (w 0x38451ac28b0545 0x28e60708014946f 0x10be21784331435 0x1bfa50dc27706b1))) (q (q (w 0x1d843ce4a3b85ea 0xc0437f479d83fe 0x28fe36b8208947b 0xa8a520c5510979) (w 0x10341f24a43850e 0x8641044a4587c6 0x1e9642887a4948f 0x1c0a49fc93f0029)) (q (w 0x1fa2524c5530c7e 0x12c4525c81b1062 0x77c3034a4d8bd2 0x294618082a2949f) (w 0xcc41044a5381ce 0x283650684b294ab 0x1afa52bc80f0fd5 0x16f437f4a598e3e)))) (q (q (q (w 0x296e420883e8b7b 0x1c2a52eca091079 0x1b542854a5f8d9e 0x298e2a385ce94c3) (w 0x7d23cdc79b03fd 0x152c51e4a6583c2 0x29a652e86ba94cf 0x29ae13481bb03ed)) (q (w 0x1a6a536c27706bd 0x52537c64104da 0x149409948a7914e 0x29461438a5094e3) (w 0x214a539c27703e9 0x3a451c4a759082 0x29de29286e89473 0x23a2514c54f1451))) (q (q (w 0x27643734a7983be 0x29f60ef88e694f7 0x1ada53fc38d0be9 0x13a436146dd8dba) (w 0xfac4fb88209503 0x21043f94a838cb2 0x1f32542c8610fe7 0x2a264048a879082)) (q (w 0x2a362da8a8b879a 0x1d5a547c6d30e29 0x8943274a919072 0x7da549c5f10bea) (w 0x2a56327821f044a 0x2a5e17682ff0411 0xfac0038a910fad 0x270e4e185ac9523)))))) (q (q (q (q (q (w 0x16dc54cc9c10dd1 0x2a7641c87d69537 0xa9254fc69d0bcd 0x159c2634aa1850e) (w 0x2a9603081f69547 0x2a9e08d853f0a15 0x2aa614886d70d6d 0xbbe17783030411)) (q (w 0x2872181c85b0e15 0x1d7a50ec3150ade 0x1a8c2f2475f8ec2 0x1f9440b84ad0ec3) (w 0x37400a48178eca 0x1ada555c2a301c6 0x203c3fb4aad851a 0x28d606e8a348fef))) (q (q (w 0x2942557c0dd14a1 0x1b243724ab181c6 0x147c06b84ae9567 0x2ade36486e8956b) (w 0x16da55cc4590b69 0xc741ad49c19382 0x283e50785b09577 0x2af649083791231)) (q (w 0x16da55fca0b0b61 0x190c1fd4ac188b2 0xdb434c8693086e 0x2b0e06a89d48c87) (w 0x1a4254cca990b61 0x16c2562c699043e 0x137435e4ac793fa 0x2b2e36d82089593)))) (q (q (q (w 0x1e123e8c80f0fa1 0xbdc18f47858eda 0x203e0c9836106be 0x12b2566c45f0b69) (w 0x33c4414acf86f2 0x2b4e22585b695a3 0x12ba56ac7e710a5 0x214c3f586e90d3e)) (q (w 0x1e9c3d487670ed6 0x1d643ab80068ecf 0x1d660ef88f88eaf 0x123c25789f11545) (w 0x90411d83588f4f 0x1a6420886508f53 0xb343744ad78d26 0x24041bc890895b3))) (q (q (w 0x2b763ce882695b7 0x1b9256fc6230d29 0x77c46e4ae1880e 0x2b9626986c295c7) (w 0x2b8a573c2870541 0xa2c00a4ae98566 0x2bb60ed820895d7 0x1894479874111bd)) (q (w 0x18944794aef91da 0x2bce08c814895e3 0x2ca3b6c76d0f55 0x9d41ab47ab84ea) (w 0x2bde0e48ae695eb 0x2be646f82b311b9 0x1b9457dcad5095d 0x2bfe0ef88e495fb))))) (q (q (q (q (w 0x237a580c69d0bc9 0x1f5c1f54b0383be 0x2c1617282088faf 0x822583c2f31485) (w 0x2baa584c2fd05d6 0x2bae15482a30382 0x2c2e4928b091109 0x12b4586c69f0dd1)) (q (w 0x1d963b287e5109e 0x202c3f2c831105d 0x262c38f898c905f 0x1c7c393899e909f) (w 0x269c39989a0961f 0x46c2854b0f961e 0x2c4e0ef88f69623 0x1f2a554c4a11551))) (q (q (w 0x33c44b4b15936a 0x2c6601782a2962f 0x1afa58dc2210545 0x1cdc35f4b1d8e66) (w 0x1f3e41887ce963f 0x35456847838f06 0x2c8632385f295a3 0x2c8e0c681811109)) (q (w 0x1dfa592c6a10e15 0x1d4c0034b279412 0xc941ab47538eaa 0x2ca628f84ae8eab) (w 0x2aae1438b091555 0x16c2595c51f0b61 0x1cac47c4b2d8302 0x2b2e3108aca965f)))) (q (q (q (w 0x2aaa593cb27095d 0x2b9453c4aab83ca 0x2a8c0838ac694f3 0x1e9e24785670f4e) (w 0xe7c3d381df165d 0x2c4c35f851d14f2 0x1dbc3f784ca965f 0x220406784af0fc6)) (q (w 0x2cbc57c88f11556 0x147453c848f03be 0x1341cf836d1626 0x1e9e1cf87a68edf) (w 0x23c446e8aab1101 0x29e60ef8b030566 0x29e428f87a711d1 0x1d64026836d03be))) (q (q (w 0x1e9e35f87370e3e 0x2a8a53cc28d0595 0x1c5a57cc567158e 0x1e9c3b74b138da6) (w 0xc4456e476f95ca 0x1c1c38582370cb2 0x159c3f784cc8f4f 0x2b963b78a7c95bb)) (q (w 0x1afc574873711bd 0x2a5c5754ae983be 0x1c7c4cd88f903b6 0x266e1b6804d1472) (w 0x12f4209853b07f5 0xeec26e8499097e 0x217456e4aeb86da 0x23a42b385b5100a))))))) (q (q (q (q (q (q (w 0x23945758459076a 0x23c4479818d1502 0x13451c839f11be 0x2ba44cd81df06da) (w 0x1afc39b873315ca 0x123457c88f89337 0xb1415f86b70e3a 0x8840c085250412)) (q (w 0x2aac55082a31102 0x1341cf836d050e 0x79447885fd0bfe 0x137447483bb087a) (w 0xdb40268a390d86 0x266c0ef88f71502 0x17fe1cb85f48bfb 0x29f23b5c76b10ad))) (q (q (w 0x1c722fec76f0bfa 0x6740a6476f8672 0x29f608b81469473 0x532555c07b015d) (w 0x39410482f700fe 0x3d40b380150232 0xdb415788a11102 0x27f42da4add809a)) (q (w 0x2bae2b48ae9899a 0x23e2597c3970985 0x1ada598c8e90ace 0x2cd624e8b33851e) (w 0x2b8a59bc3330e39 0x143456e45fd8bfa 0x16b40b481770302 0x79447984590b6a)))) (q (q (q (w 0x1fbc42e880503be 0x16941cf874d099a 0x23a4220843d07ee 0xeac57f83b51662) (w 0x2c0c3a0872b03be 0x2b944cd85fd0566 0x137436143f78d7e 0xfdc1b683bb0bfb)) (q (w 0x2b94540804d15ca 0x1fbe28f888087ef 0x266e16f81711531 0x1b9a56ec6250dc9) (w 0x2002571c62d05ba 0x15fc4fbc3eb13ee 0x2b9636d8b368aff 0x2b7259bc2570689))) (q (q (w 0xbc45824b3990ae 0x2cee1108308960b 0xc1e18382030619 0x12b2186c1df11d5) (w 0x2cf61bc86ed15aa 0x1d6439483f70619 0xc54385430d8d7e 0x2b5437447598af2)) (q (w 0xb7c06b852b13aa 0xed41d584ec967f 0x2d0e29589d49683 0x2dc0764b45819e) (w 0xd841378320968f 0x13843604b4986b6 0x1abc10c82a09697 0xf325a6c21f0dfa))))) (q (q (q (q (w 0x2440584b4f88ba 0x2d4e29584ae96a3 0x44608881131461 0x1d0c5aac4e70d81) (w 0x2d6639f86be96af 0x8f419e820304f9 0x804101833c84fb 0x2d762ef860496b7)) (q (w 0x2d7e00580090205 0x74c0e882211485 0x19a410441d396be 0x8fc10d827e96c3) (w 0x2d2a5b1c35f06b6 0x29d440c4b4b8e86 0x2d9e2f586e716cb 0x38c57382bf0611))) (q (q (w 0x161c26b4b69805e 0x48c17b814a96d7 0x2b9a041c2030106 0x2db61438b199632) (w 0x2dbe24f858109ad 0x281e1bc8a070961 0x1c625b8c0f9127d 0x12ba5b9c3270b12)) (q (w 0x2c124f8c9ad13e2 0x8224cbc2f5132e 0x4325bac2e705ee 0x2c9c0864b778f0a) (w 0x2de627586c2964f 0x14ac57dcafb0dd1 0x33c5bec6c916f7 0xa240e882a096ff)))) (q (q (q (w 0x6841b042038406 0xf343c1810c9703 0x2dc017893e8f07 0x2e0e14382a315ce) (w 0xf2a5c2c43f0cd9 0x88c0a643cb962a 0x2e262ef8602970f 0x2dd2416c8411059)) (q (w 0x2e2e1af83610646 0x9941048b751575 0x176255dcb8b04e2 0x1baa5c6c54708de) (w 0x210440c46eb95aa 0x210652585e49033 0x292e16f852b13b5 0x2d9a5c7c6250dcd))) (q (q (w 0x22e25b3c3790c4a 0x2e464ba89a70af2 0x1b1240dc8311035 0xafc59d48318e7e) (w 0x1f3259dc2a50546 0x8ec1af47cd905a 0xd84137831e905b 0x1abc1514b9386b6)) (q (w 0xc8c1388208972b 0x2e5e1ad8361063a 0x20fa5ccc1e50561 0x1b2435d86e914ea) (w 0x29d64de883a907f 0x13224f6c9ed0d75 0x123c53ac6bb14ea 0x2e7618e82089737)))))) (q (q (q (q (q (w 0xf7a5cfc1190595 0x2a144d64ba186e6 0x2e9619382b09747 0x17a25d3c9ed1355) (w 0x941544ba986e6 0x1cc45b94bab8046 0x1aec52e84ae96e7 0x2eb631c86fc94bb)) (q (w 0x1812523c23d148d 0xa245234baf808a 0x2ec61b082a30552 0x277e37289df0d05) (w 0x29ea5d9c0270be9 0x1acc1504bb5859a 0x2ee622e83ce976f 0x1a5ddc6b30549))) (q (q (w 0x1c4088475f8ebe 0x1c60b681310266 0x2c124efc6c913bd 0x20b41584bbd84ca) (w 0xc8c5824bbf8646 0x22aa5e0c36106be 0x276c45b4bc38af2 0x2f1e04780b0978b)) (q (w 0x29524edc31513b5 0x7341524a55866e 0x2f2e12282b09793 0x2f3636983370e2e) (w 0x2f3e2478a6916a5 0x1aea58dcb1b0549 0x194c38e4bd1907a 0x2e865d0895497a7)))) (q (q (q (w 0xd143ddc7bd0f75 0xc3c1584bd590ce 0x2f6622e868297af 0x15e43ac8a850991) (w 0x2a5a5eec6c917b7 0x1c5a5e6c287179a 0xe340e84bdf9596 0x2f8e23c83e497c3)) (q (w 0xd7a5bfc48f16fd 0xac25f2c19b063e 0x150c25e4be78092 0xbe4174820897d3) (w 0x2fb606b8b5297d7 0x2fbe5f5823f1625 0x18025f8c6af0e2d 0x123c4f84bf38bbe))) (q (q (w 0x1b245ea875893e3 0x1dac3764bd5862a 0x1b245b3476b8fd6 0x1e3e3de878e8fd7) (w 0x1b1253dca7b1355 0xecc5f14bf589d6 0x2fde364875897c7 0x1c6c38c86631595)) (q (w 0xfac54e87c097f3 0x189431587c1870a 0x2f045de8b96953b 0xbc41388360977b) (w 0x82419987189783 0x186c37e4bfb9596 0xd6c1518bb10d5e 0xde44c54bb185ea))))) (q (q (q (q (w 0x15e44d54bfd92ae 0x26de01689b697ff 0xeea310c6210dbd 0xdbc25243bb86da) (w 0xe761b5839c894b 0xe6a1ccc36b0731 0x1874336439b86d6 0x193630d864c8cdb)) (q (w 0x192a327c61b0c9d 0x186c328464b8c36 0x1b7e30e8b848ca3 0x18d231bc6130c6d) (w 0x184c31946358c26 0xe161b183848c67 0xe921d3c365074d 0x6b40dc43a586ca))) (q (q (w 0xe0e1b183828373 0x177232cc6150cb1 0x17c53245dd8c2e 0x2d3617f8b4c8c2f) (w 0x2a52102c2050c85 0x65c5c9461b8c36 0x1fae30687ea8c87 0x10ba4e6c3f91399)) (q (w 0x14944cd442f8aea 0x20e1f880829337 0x2fba54ac60d16cd 0x184c54e4b6786a6) (w 0x1d763ae8006953b 0x7a003c75b000d 0x1de405a401f8ec6 0x1d6e3ca81fe816b)))) (q (q (q (w 0x7fa3b1c79703fd 0x1f4c1f541ff8f32 0x1e563ea83ea8ef3 0xfaa3cbc7d907d5) (w 0x1f741f547998fb6 0x10d63ef843487d7 0x177227fc7fb09fd 0x20dc35445dd9026)) (q (w 0x10d642e84348d53 0x13fa00fc851003d 0x214435444ff90a2 0x1e363de878c8d53) (w 0x2d23bbc7bd0eed 0x21243ad40b58f7a 0x1de642487788eb7 0x1e523b1c84b0ec5))) (q (q (w 0x20e43c847959096 0x1ef641c87c48f23 0x7fa003c823000d 0x208c3cb41ff9046) (w 0x1f0e40187c28f2f 0x1e623aec8030eb9 0x1edc3b947999006 0x1e263db87888ee7)) (q (w 0x523d1c7b70f45 0xdbc00a43f387e6 0xdae1b5801486df 0x523dbc8c50029) (w 0xdb400a47c59276 0xdc61b8801486db 0x521f7c3ef0029 0x238c00a43f987f2)))))))) (q (q (q (q (q (q (q (w 0x1f5649880148fa7 0x523ecc9170029 0x251c00a47db9286 0x1f7e49980148fbb) (w 0x523fdc9370029 0x222400a480391fe 0x4e00983fa802b 0xfea006c00d07f5)) (q (w 0x6c42ee40118022 0x17761f889cc87f7 0x20a409c17b1439 0xd1c5b340838016) (w 0x208e1b18a9c868f 0x130c24e838f06dd 0xf9a41bc543097a 0x74241cc479071a))) (q (q (w 0x21261528b1b004a 0x340088013127d 0x2cec158484b9326 0x193411486fe90a3) (w 0x222611e828090bb 0x185c0f9821903a9 0xa2c15248c583c2 0x18945ec48e38386)) (q (w 0x101c51848ff84ae 0x179c2f486130422 0x24c632d8692922f 0x133424b83a30ead) (w 0x15cc3cc49338992 0xde44ac49378aee 0x704152493b931a 0x24224a3c2871287)))) (q (q (q (w 0x26824e6c90d0c16 0x253a50ec98d0c16 0x25224a7c60b0c22 0x258a54ec95f0c1e) (w 0x220a5b3c95f0c16 0x1bea5c2c2d505b6 0x11a42e7485d90ba 0x12ec20a885c9727)) (q (w 0x150c4e986d317b3 0x2404307890897df 0xac41988a469803 0x196c4e481f503e6) (w 0x76c5654c0383be 0x301e0ef8602980b 0x2fac1a3832b06bd 0x98c1378b9c868f))) (q (q (w 0xd7a5cec36106b6 0x2fac1318c098646 0xd1c1ad4c0b973a 0x30360c68ac0868f) (w 0x303e11e82470151 0x80c144802f0541 0x179c34e86e48407 0x2a42608c9b5137e)) (q (w 0x12ca548c4930922 0x11641e74c13819e 0x305e0d985e8982b 0x12b406186a30552) (w 0x8943264c198966 0x28244da8c189837 0x1bfc10f8a3e9833 0x1b4c38c4a3f8e06))))) (q (q (q (q (w 0xbc11281d0983b 0x1bfc35782a10546 0x80c1514c1f8e06 0x98c10442038512) (w 0xc3c1ab4c2184de 0x297e2b18a5e9847 0x3096228845707d5 0x19f2613c0dd0fa9)) (q (w 0x2a9a614c6130c2a 0x164e36a8593093e 0x264e4c98c2110ed 0x16c2553c2031841) (w 0x3fc45b4c2b90b6 0x143c2b185b0985b 0xc9419388ba8ac7 0x275c4d984ae985f))) (q (q (w 0x16c440388051412 0x30ce2c8884a9863 0x1bfa61ac6530d01 0x24c0574c378dae) (w 0x1e003877a9873 0x30ee43881911109 0x12f261ec0330735 0xea44dd4c3f81ce)) (q (w 0x287e2a68a1e9883 0x3400880130fb1 0x1dc03180b29887 0x311e3928c1c988b) (w 0x19ea5e3c05d178d 0xcb41ae4c498c46 0x3423380b29897 0x16da626c07700c6)))) (q (q (q (w 0xc5c385445788ae 0x6c42f388ce989f 0x3fc4524c51835a 0x219c3c7815498a7) (w 0x250431285e498ab 0x315e1b183691272 0x184c30c86e71329 0x316e3648b8e98b3)) (q (w 0xb8a62ec96712be 0xaf43ad8c5f8f5e 0x31863ce8c24857b 0xd841ab83270e8d) (w 0x189428e8c1098c7 0x1b9430c82bc98cb 0x1b3437442bd8dda 0x31145e3893e98cf))) (q (q (w 0x2dc60808b70978f 0x31a611882350e11 0x31ae1b383630959 0x31b611882350e19) (w 0x312a637c7251441 0x1de43f04c4b8e5e 0xebc26b446188c2 0x31c63908a8e8fc3)) (q (w 0x2fe2639c3391839 0x1cbc193835905e2 0x40407c87da98eb 0x1e8e3d183ea98ef) (w 0x205a63cc20f0dd9 0x36a63dc62f06fe 0x64c6254007800e 0xbd4179889a9897)))))) (q (q (q (q (q (w 0x31fe17a8a4298fb 0x1a621c1c3ff0705 0xbd45734c818cb6 0x31c06285329907) (w 0x1f5c3cb87570ffe 0xa9c35786fe8a67 0x18543834c8585ea 0x1c944934c878c32)) (q (w 0x1cec4d04c898e42 0x269a644cc89125a 0x32244cf892b0e5e 0x8c411981569913) (w 0x8ce08a81548463 0x1302645c3af0c01 0x109c3834c8d8932 0x1b9a647c56b0b6a))) (q (q (w 0x1b9a648c631041e 0xcc1b54c939602 0x30fe24c8c3e992b 0x324264bc45b079d) (w 0x31e254fc631153e 0x196c3a84c798422 0x1f6a64cc7190e3a 0x196c3034c9b81d2)) (q (w 0x327e0c98122993b 0x205a492c9251885 0x2882621c3ff0806 0x1122650c2ff0c82) (w 0x24c236865d076a 0x1c844fc44498b32 0x3296009836c9947 0x26c61ff84031361)))) (q (q (q (w 0x64c5fc827106b9 0x1962653c72f065a 0x112c1f24827904e 0x32ae32d86029953) (w 0x32b632f81e50c05 0xc9c63a827117f1 0xc8c1ac4c758e5e 0x16d454483ce995f)) (q (w 0x2f1e0c88bc69513 0x1c72658c2cd156d 0x2a2c2db4cb38d56 0x32d624884ac9517) (w 0x2fe265bc6d70e01 0x2f7a65cc72f0642 0x1cbc13882650642 0xbcc0738a4297bf))) (q (q (w 0x136c24c87e09977 0x32fe34386fc997b 0x330623284711095 0xe6a661ca491095) (w 0x331625e84bf0826 0x1bf2663c00b01c2 0x30ac4d54cc98dae 0x2b9c5b681d09857)) (q (w 0x333632f86069997 0x15bc667c6c91531 0x334e0088c9499a3 0x196c38a86ab0c05) (w 0x1aac3004cd58e4e 0x196c1fb871519af 0x30c266ac72719aa 0x12f266cc51f019e))))) (q (q (q (q (w 0x2a2266dc49909ba 0x18943414cdd86e6 0x338621b848099bf 0x16c2671c51d0b61) (w 0x9941044ce58a4a 0x3284190427184e2 0x339e13883589943 0x33a654c86c70e2d)) (q (w 0x306660c82cd0ec9 0x205e28e8625102d 0x3292675c2f30551 0x2ba1d8c3a90762) (w 0x3841b64ca584ce 0xe2e1c583e699db 0x135a677c6cb0dc9 0xf8a2ccc3a90b32))) (q (q (w 0xf72678ca45073a 0xf72679c3e5004e 0x38425f4cf5873a 0x282e50584ae99ef) (w 0xc040764cf98b62 0x16c267dcaa115ce 0x216c3834cfd901a 0x532680c5b119ff)) (q (w 0x15344e94d0380fa 0x2f346654d058c7e 0x342619a8b989a0f 0x342e0738b090545) (w 0x341c37e822515cd 0x341e38f86d3179a 0x33a242dc85b1355 0x2c1465c86630abe)))) (q (q (q (w 0x33a61ac82cd05e2 0x19b2673c20319cd 0x14743b44d0d8876 0x325e02c8c969a1f) (w 0x30fe4738c3f1101 0xe6a688c7910371 0x1843ec4d13882a 0x840574d1580b6)) (q (w 0x75c1584d178162 0x346e2c884d69a33 0x202468eca5b0d75 0x180a690c5b11a3f) (w 0xc363828601061a 0x12c21e84d50775 0x48e05e81229a47 0x1292692c5691531))) (q (q (w 0xfc42ac44a58182 0x14944e245598aba 0x13a4362455d8302 0x62c22d85b49a4f) (w 0x2c401080869a53 0x61c5954d2b815e 0x34be39a86bc9a5b 0x18945c783430cf9)) (q (w 0x34c639486c08687 0xa420d813f010d 0x4fe05580b1043a 0x2ec2699c48f14b9) (w 0x14ac4f84bb18e7a 0xf9a69bc5791a6b 0x16ec2de4d3988f2 0x34ee2a184c28b7b))))))) (q (q (q (q (q (q (w 0xd1a69ec6390df5 0x9c46044347864e 0x34fe5cb82e917d6 0x2f426a0c7e50cf5) (w 0x2e6260cc3791832 0x17dc4764d43866e 0x2f426a2c6230c4a 0x196c5ef4bd1936a)) (q (w 0x10e0218bae97bf 0x13225d7c63b0d35 0x35264028d47937a 0x13224cdc6c91335) (w 0x35242d84d4b8d3e 0x353668f85b49a93 0x353e476860b11e5 0x2fac1ac868718dd))) (q (q (w 0x266a343cb130cc6 0x1c94589499b8ade 0x354e30886ba9aa3 0x353269fc73b1a7d) (w 0x27c26a6c61108b2 0x26f44d64d558a3e 0x2bc26acc7e31aaf 0x26fc47c86ed0e4e)) (q (w 0x16c454c88070d92 0x356e39388f295e3 0x2caa6aec3791419 0x2f7c1ac4d5f9a3e) (w 0x358e68f85b69ac3 0x2c6c35b85ed03a1 0x1a7c6a44d65854a 0xe3c5f04d679532)))) (q (q (q (w 0x35a65dd85f497c3 0xe126b5c44b07c1 0x1bb21c2c7530f7e 0x2c6c0e847539382) (w 0x347c2d647bf854a 0x1f5a6b6c5691383 0x27241584d6f9266 0x18cc1f486589ae3)) (q (w 0x18041fb860287d3 0x5ec2b485b49ae7 0x35de58e88f29aeb 0x34826bcc83b0d75) (w 0x177c2f94d7b8a1a 0x30663078c189afb 0x188c6bfc5df0be1 0x2b3c376837311da))) (q (q (w 0x1d9650489bf0eca 0x3606048823b0151 0x22046a1cd431a15 0x16c428e852511ce) (w 0x2374143818d11e2 0x30fa6c1c8070566 0x130261fc50d0a4a 0x123407a80fb192a)) (q (w 0x1b243ac84c91142 0x23a46c18d8591f2 0x22040738aa119b6 0x239c2d8850d0a4a) (w 0x1fc4403885f19c6 0x23d415988dd031a 0x9245e54d83856e 0x361e68488a09797))))) (q (q (q (q (w 0x1a526c4c28717ba 0x34a43a6886d04ce 0x12f427488e50d7e 0x12346c442678b4a) (w 0x1b24373862304ce 0x360c4df86e111f2 0x342c5e582a3059a 0x112c19f828711e2)) (q (w 0x39c66d88e90b6a 0x237428685251102 0x63415b88f50566 0x574015814484cf) (w 0x1c7408187d302c6 0x356a0b1c6ad093a 0x13a447286bf08b2 0xac40f18163097a))) (q (q (w 0x6342da8267066e 0x14340738cdb1542 0x14944408d0b1796 0xacc46e828711e2) (w 0x350a0b1c2b711ea 0xacc46e828711e2 0x20144de89d71b0a 0x2a8466d88e902c6)) (q (w 0x1434292888101ce 0xadc47a82b311ba 0xa1c65882a282c7 0x99e47c82b311ba) (w 0x39c44082db156d 0xacc46e88f904ce 0x2dc07487d284cf 0x352434f8d249963)))) (q (q (q (w 0x3e407a88e91142 0x23cc39387169a4b 0x1bb437486250d8e 0x34943e981cd11da) (w 0x32c455082a3059a 0x99c19b82b103c6 0x2374143818d1796 0x26fc15b88f50566)) (q (w 0x28120f1c1631b06 0x23e431288f30e4e 0x23b41628ab70dda 0x2c6c59d8bc90412) (w 0x1b8419f8b6d01d2 0xa1c685888105b6 0x34943e9426791e2 0x220416d818d140b))) (q (q (w 0x99c47882871a16 0x360c4df816303c6 0xacc46e82b711ea 0x274054886c84cf) (w 0xd14086824d013b 0x4cc3dd878500de 0x2cec2d880c31022 0x10415881a9061e)) (q (w 0x99c024804701f6 0x1e2c370818d0b4a 0x220416d81631b06 0xcfc14381e31a16) (w 0x58e15988dd11e2 0x23e40618b1b14a9 0x123c1878bff095e 0x3ec47482b11142)))))) (q (q (q (q (q (w 0xa1c47881010092 0x360c50482b311ba 0x338c40289d70a3a 0x78e0c6816311ce) (w 0x2f2c4768af10e2d 0x22043e98b091792 0x12bc47480cf01f2 0x1b1c34f8a55135a)) (q (w 0xb3455b86e911f2 0xa1c47882a31636 0xadc47a82b311ba 0x14746c189bf1412) (w 0x239c6718805137a 0x99e0f1818d02c6 0x1f4c34f8ad916d9 0x99c06180b7095e))) (q (q (w 0x26fc50482b311ba 0x58c473851d1b06 0x3743e9416383c6 0x2db4133c88103c7) (w 0x1a7c37482cd05b6 0x2723c5c0c3095e 0x91c11e83450352 0x13c19f830f066a)) (q (w 0x138c472409d80de 0x21b402c8ad98d86 0x23a407f81a90152 0xac4121823b135a) (w 0x13c037809d813a 0x1e344de810d0266 0x204440287bb0f0a 0x6342d280cf0b62)))) (q (q (q (w 0x2a5c1668a511102 0x23dc47882870546 0xadc47a833f02c6 0x336a037c2b311ba) (w 0x3592121cac90dee 0x352424684c10066 0x90c47486f70dde 0x1d646c346ef8546)) (q (w 0x2f3447c8d490d3e 0x16c440289d70dde 0x23a44788a971542 0x239c14382a30486) (w 0x58c47b818d00de 0xadc47a82b311ba 0x1bbe35f88f480df 0x2f842614af1856e))) (q (q (w 0x74a66dc4e917c3 0xe7c68481e516ba 0x336c472845915d2 0x23a4578873311e6) (w 0x143428f88e70486 0x2c6c4408a9700de 0x23c45288aa10546 0xacc46e8287031a)) (q (w 0x58c47b82b711ea 0x43404e813283a7 0x1eec3c2878d137a 0x147c2d88811100a) (w 0xa444082cd152e 0x23c45588b6d0046 0xadc47a818d0b4a 0x58c47b833f050e))))) (q (q (q (q (w 0x74c65888e70186 0x1f4a04ec2b311ba 0x2760e9809d016e 0x2f9a121c1e916b9) (w 0x3ec5ad4cdb850e 0xcfc4788ccb1a0e 0x12c14f824319b6 0xacc46e84a719f6)) (q (w 0xadc47a816311ee 0x33ee04e800f0012 0x33ec52887ef00dd 0x58c47b82b311ba) (w 0x117c058886c80df 0x2f3437f47ef8896 0x351a5e6c6d30e3e 0x16d440988050d3e))) (q (q (w 0x19bc13e87ee9027 0x22840d488131aee 0x11c07d804111d2 0x336c0c685a50202) (w 0x294c15b88f5013a 0x58c47b806f11ce 0xacc46e833f050e 0x23c45e6809d91f2)) (q (w 0xadc47a816311ee 0x27213ec2b311ba 0x9f425c86c10e3e 0x23dc03788e703a6) (w 0x1be15b88f502c6 0x8fc10f8c2104fd 0x2764788d5106b2 0x58e311844b0d2d)))) (q (q (q (w 0x23720e9c3791825 0x2e9213ec2b51976 0x1fbe0f2866917e2 0x23d4529c72b0d7d) (w 0x1494473888104fa 0x2f3603788df0a3a 0x304e0378a5311bd 0x3fc45081771a41)) (q (w 0x239c5e68b9b11d2 0x237c60988f504fa 0x1cbc6b04cfb80de 0xc9c67d860b11e6) (w 0x23d415a88dd05e6 0x1bc46f88f11826 0xc9c4788ce699f7 0x339e2f0806f11be))) (q (q (w 0x1bbc692c60b1a3d 0x6042d88ce711e6 0x1bbe5e68cfb1102 0x1cbc47a8d2511e5) (w 0x9946744ce78e56 0x1bb4195862511e6 0x23c437782cd160a 0x16c46738807137e)) (q (w 0x2f3467d88810302 0x23ca195c06f11be 0x189436387170cb6 0xb7c37686e9064e) (w 0x26fc673832b11ba 0x22040c085b1100e 0x1bc46f8bcd19f6 0xb9c610880e8657))))))))) (q (q (q (q (q (q (q (q (w 0x239c13e88808ddf 0x28125e6c51d0a4a 0x290c5e48181059a 0xa1c13e8cb11102) (w 0x2f3402482b511ba 0x2c6213ec06f11be 0x3e454c87d3059a 0x2d0c25788e90d3e)) (q (w 0x2cac06788071412 0xad446e82870302 0x281603788df179a 0xbcc5218b1903c5) (w 0x9f44738a051102 0x23741438ba50092 0x23b460988f5056a 0x78e03788df0656))) (q (q (w 0x9f617d855113dd 0x2dc09d85010241 0x1a1c04e815d0596 0xd1c63f8c6f183a) (w 0xbd44fd8327050e 0x304c47a82b511ba 0x78c47b87250da6 0x27603788df11e2)) (q (w 0xac405b80490fa5 0x57618185b08277 0x1c0c37e850d0d8e 0x22841048177044a) (w 0xc3c1928323063a 0x27447c813b11e2 0x1bc46f8c8318fe 0xad446e82871632)))) (q (q (q (w 0xc0e143813a83c7 0x16d432b86d118c1 0x20343868a5f0e16 0x1aec41d884513ae) (w 0x82c0e488ed0c16 0xc74450820902ee 0xc0c18783250646 0x2c640f1873b11e6)) (q (w 0x22f44788c7f1906 0x1bc46f88ef11c2 0x2374143809d11f2 0x5dc67e41e3856a) (w 0xc944d588a110ca 0x9ec4794303861e 0x62c33c835710da 0x1aec2d885ad02d2))) (q (q (w 0x26fc52d880d0dca 0x1b2442f886110ca 0x78c47b8bcd0606 0x1bc46f809d11f2) (w 0x21b413d87468657 0x5a40c5835b06ae 0x23dc5e683030b4a 0x27447c88f503c6)) (q (w 0x19621a3c06f11be 0x80a33cc67108a6 0x54409746878bc2 0x102c52180a10186) (w 0x21b433c86870c66 0x2374478827b04e2 0x19c44798237056a 0x239430783e88143))))) (q (q (q (q (w 0xd5c34a81a708fa 0x494479825b0142 0xc6c1718671029e 0x20843d7881f0d76) (w 0x1ddc52d87a10f62 0x20243b1875b0f1a 0x188c10b82bb1022 0xd1c4e28a990b62)) (q (w 0x26ac38382370ca6 0x1b245e683030656 0x23bc45e81e311ee 0xad403788df0b4a) (w 0x28647a809d11f2 0x1b245e681811531 0xbd417988f71102 0xad446e80a1059a))) (q (q (w 0x23e403788df11ea 0x177c6b940a1813a 0x54632988ed025f 0x8dc3b187ad0571) (w 0x23bc45e8d011356 0x20144eb86b900de 0x2a644e282170b62 0x28404e88f90d92)) (q (w 0x20144eb89ab0576 0x23e43648a990b62 0x10cc0a941e3813a 0x124420381151462) (w 0x238425784b30926 0x201c50488110f1e 0x85c0ff87870b62 0x23bc3648a99138a)))) (q (q (q (w 0x16408641ff917a 0x13a443688e504b7 0xae61ad86c1033a 0xae457785e102a1) (w 0x220416688110f0a 0x1ec418d81ff11ce 0x23bc4e282170ec6 0x275c4d58237117a)) (q (w 0x340418185b1100a 0x78c16f82d1052e 0x23e405086c91532 0x54603788df013a) (w 0x5440f1cb1f11ed 0x546050806f11be 0x13e42f284090fad 0x132449983a10d46))) (q (q (w 0x23dc39b8ac883ff 0xae628d852111ce 0x30fc2f5829511b9 0x23dc3648625171e) (w 0x129c56484dd0e6e 0x27447c806f11be 0x195438342e38142 0x12c434f8a910607)) (q (w 0x23a415c82e311ce 0x275c54383c903fe 0x28244da89bf137a 0x2024084805300ae) (w 0x16d45448807100a 0x23bc47088bd08b2 0x27447c806f11be 0xd620ffc1510142)))))) (q (q (q (q (q (w 0x10bc21a42b9843e 0x275c4de86550742 0xb8c2908d6e85c7 0x18340ff851106fa) (w 0x1d0447b88f308b2 0x22f44de86bf0e6e 0x1bc46f88ef11c2 0x27447c81510142)) (q (w 0xcae3a086be83ff 0x20142da845911e6 0x28403788df03fe 0x239c28e81e283ff) (w 0x237c0ff88e90bfa 0x78e0a880a100de 0x4ba0ffc5fd11cd 0xfa638383478ca6))) (q (q (w 0x16d4203c80513ae 0x23dc47986c908b2 0x23b435f87370e82 0x27447c80a103c6) (w 0x2820f1c06f11be 0x2a04473440b8d7e 0x1cdc47b842f8a3a 0x5440f188e50816)) (q (w 0x546050806f11be 0x23a427183af07b9 0x239c259837313e2 0x1b9442987e71502) (w 0x78e364844b0b56 0x1b240f1842f1385 0x195c3d1825883c7 0x19ec341820f0caa)))) (q (q (q (w 0x218c4df87e5171e 0x2372205c6c910be 0x1db435282f3053a 0xc7c42c85e706ae) (w 0x82c648820f041a 0x1f94341824d04b2 0x83e46f88f11036 0xc7c46e8aa706ad)) (q (w 0xb34478820b05ba 0x28c415d89aa885f 0x83c42a8b8f085e 0x195432b87950f42) (w 0x1b2443688df117a 0x238447788ed0816 0x1444290840b0e0e 0x239422c860d1386))) (q (q (w 0x23844768aef03c6 0x41c0c5816911de 0x60444081771142 0x1b243a088f302a2) (w 0x1bc46f873711ee 0x78e04e88f90142 0x1d52107c9d70e0d 0x19fc12686e7059a)) (q (w 0x1b2438388630fca 0x10be24c84ba8817 0x35bc3b88075003d 0x16b41d084f90ef2) (w 0x1fcc40684cd0992 0x1c1c42f886110ca 0x239447483730366 0x2a042fe85f10be6))))) (q (q (q (q (w 0x188c316862b0bbe 0x23bc47088bd0816 0x41c0c0818b02d2 0x5440bb88a10216) (w 0xd1c39b88f70d92 0x237c3a088f303c6 0x27447c80a100de 0x116454088e4803f)) (q (w 0x2843a088f3003e 0x1b0a00fc06f11be 0x116456c407589c6 0x27c44748cff0b5a) (w 0x42e1a386c90a3a 0x239c00f820f1099 0x1b240f183470216 0x1cdc3a088f711e6))) (q (q (w 0x27447c806f11be 0x7e0a881070142 0x220400f86ef0c85 0x22840c5886d0302) (w 0x237c478815102ee 0x8fc5ba401f80de 0x64c196835b0e36 0x157c66a406f901e)) (q (w 0x237c15b88f5003e 0x1e2c01b8a90813b 0xdec50489bf095e 0x2b04506880706ea) (w 0x23bc47088bd0a3a 0x2860618459031a 0x1c6c38c8bcb1595 0x2bc446f410b94aa)))) (q (q (q (w 0x201c56983e082a3 0x28425788e51412 0xfdc4738525091e 0x32c401880231102) (w 0x63458d81c70186 0x1c7c47b809d11e6 0x23a42b282b102a2 0x3d43e9801f01fe)) (q (w 0x237419c8cdb050e 0x237c15b88f50566 0x35143b584ae83c7 0x32c4017803111ce) (w 0x35ac472420f8186 0x215c4068c0d0b6e 0x23b401986250dda 0x83c5e482a51092))) (q (q (w 0x17ec29286b7091a 0x2c2438e83f71102 0x7c2af88f11596 0x23dc04e88f3031a) (w 0xb3415881510e3e 0xa1c07a87d316da 0xadc47a833919b6 0x78c46f82b311ba)) (q (w 0xa1c19c82b103ca 0x78e46f82b311ba 0xb344df8b0d0ec9 0x28456082a3100e) (w 0x23cc143818d0a3a 0x54438f88f7013a 0x23a403a88e50ada 0x7c0f188a10ad2))))))) (q (q (q (q (q (q (w 0xadc47a82b311ba 0xadc47a81ff11be 0x22842b488e911be 0x228204ec01f03c6) (w 0x23e4598856f01fe 0x27600f809d0143 0x78e0cb8c2106ad 0x83e012802b0151)) (q (w 0xc9447c856f1141 0x294c0504347864e 0x2c12205c09d003e 0x2845d288f103ca) (w 0x2374143809d003e 0x28620588f5056a 0xa1c58c813b1485 0x23741a380a1086b))) (q (q (w 0x27420588f5056a 0xc8c5cc401f803e 0xc8c1438b98813b 0x12ea050c8f1160a) (w 0x2f821a3c4e5071a 0x12743e9440b89ca 0x12466588bc9097a 0xa92249c0591771)) (q (w 0xc9c21a440b8816 0x6845a344b38142 0x15b618e8a4689f3 0x17ee050831d0869) (w 0x1f4a319c0a10869 0x14ac44080dd0202 0x20f42bc8c1111d2 0x182c31286bb174e)))) (q (q (q (w 0x82445081c911da 0x18cc1878323064a 0x290c58c81b30bf6 0x23d4479828715ce) (w 0x1cf43a1874511ee 0x28400f88eb11e2 0x17ee47384b311f2 0xc7452384f906c1)) (q (w 0x2c6457385fb11e2 0x23ac0508a43050e 0x13e60508435003e 0xd842b6c56d15cd) (w 0x17ee05088f106b6 0x1a6a319c5430e05 0x23cc472867188f2 0x135a33cc60b0c1e))) (q (q (w 0x136424c867f8096 0x23ac2af857911d2 0x19e45d38687803e 0x2d5c47a863311ee) (w 0x8240e4822511da 0x290c191831d1962 0x23c4187834b15ce 0x13e425988f90142)) (q (w 0x23ac2fd819b1142 0x17ee0508435003e 0x2e9a33cc12702a9 0x1a1c0e488ed0c16) (w 0xc9418e88a10412 0x32c421a830f0646 0x23d44798ae71486 0x1cf43a1874511ee))))) (q (q (q (q (w 0x12cc47c84f90bf6 0x7c47588f10142 0x12ce42084b08143 0x1afa27cc55f1359) (w 0x7c47585fb8e86 0x28446e82b511ea 0x1a1e0d18c0a8143 0x2372360c2fd15ed)) (q (w 0x28446f82b3086a 0x5460508150886b 0x13844738b7f11d1 0x2c2444086c309ce) (w 0x23dc39488f911e2 0x7c47581510e6a 0xadc47a82b311ba 0x10d416680a111be))) (q (q (w 0x1bbe0718bc8886b 0xa1c15881e50869 0x28446f82b311ba 0x14342738490886b) (w 0x2f7424789db11ce 0x3e407a88e91142 0x1f4c06e82a3059a 0x1ca447c82870dde)) (q (w 0x23740a8873511ee 0x237c15b88f50566 0x124600f88eb0142 0x23a4377c4e10d85) (w 0xb6c65888e716fe 0xa1c24888811676 0x1ca447c82b311ba 0x23d40a8873511ee)))) (q (q (q (w 0x23ac05088df056e 0x90a248c435003e 0x124624887658096 0x2d6c5fb8bb51995) (w 0x40447480fb1142 0x23e436482b311ba 0x23b431284350e52 0x23dc39f88f30922)) (q (w 0xadc47a81510e6a 0x7c47580a111be 0x8c10d80a88ed7 0x1f4c58d807916da) (w 0x3d40b2815b0412 0xa1c478832f1a12 0x1f9447f886d0ed6 0x2de4472860d10aa))) (q (q (w 0x23b415988dd086a 0x23cc39a88f70922 0x7c47581510e7e 0x28446f82b711ea) (w 0x1dc4248c0e80f3 0xc243e9819f01c6 0x23a415f80f9067a 0x22845ad8bf71996)) (q (w 0x183447f886d00f2 0x275c3f28b7911ca 0x2374143884d10aa 0x23e439f88f30566) (w 0x54439a88f70e52 0x28446f82b711ea 0x23b421a801f11d6 0xa8a03cc76b0922)))))) (q (q (q (q (q (w 0xb3416d8b6d04ce 0x23dc15988dd050e 0xadc47a81510e6a 0x7c47580a111be) (w 0x1e437341658ed6 0x1244476862502ca 0x23e447988f70d92 0x544394873f0e6a)) (q (w 0x28446f82b711ea 0x352200fc01f11d6 0x14442b08079892a 0x182c5e88c568143) (w 0x177c35b41519272 0x12ec01884bc82cb 0xa8c1458c9484cf 0x34b2184c4c10552))) (q (q (w 0x5e456644358ace 0x11e426f85ce8923 0x3941c784c28ed7 0x1dde1d586008ee3) (w 0xaa23c5c5df0cce 0x196c38a47a38386 0x1eb611281ce8e2b 0x1bfa3d7c2fb0e05)) (q (w 0xe3425f480f85f6 0x20866798cf49037 0x19c423c84df0c7e 0x1b4c17c86fc9093) (w 0x1c7c60e486d8c8e 0x22860bd85b09103 0xd7a470c1770b61 0x136c50f48ff861e)))) (q (q (q (w 0x62c5664a058932 0x287e23283e6941b 0x1e8a553c6610e35 0x9dc34d4ac985e6) (w 0x2b6624e84bc95a7 0x193a577c6391991 0x127440d4af18456 0x2c362ef85f495ef)) (q (w 0x28ea530c58114c1 0x19fc1b64b318e7a 0x2ed635686fa9687 0x1c32327c2290c9d) (w 0x119434c49ff93fe 0x2f362b485b09773 0x12b25f0c1e103e5 0x1aea605c51d14d2))) (q (q (w 0xe342174c0f8c1e 0x304e35885f0885f 0x1ac42fa87ad0be1 0x30fe0ef81f28f5b) (w 0x288262bc5430975 0x88c0e742b98572 0x31be0e18aa098c3 0xf7a658c06503e5)) (q (w 0x8fc3364cc980c6 0x70c14482a09997 0x289e12e8a2699ab 0x339e0ed826103e9) (w 0x33a628e86c91389 0x221267ac033039d 0x13c0864cfb8602 0x33fe2ef8a1099fb))))) (q (q (q (q (w 0x2f463128bd10bc9 0x34b614380e70549 0x350e28e86c91a01 0x351617d873b0e05) (w 0x356e06480d90ebd 0x298629b849f14c1 0x1bec11482bf0411 0x840f64d618dfe)) (q (w 0x8c0f64d658056 0x127c68d4d6b805e 0x1b2416f8a769a37 0x116c0bc85b494ef) (w 0x6f413581f09aef 0xbec37e4d8380c2 0x1abc5df4d858d56 0x361e3fb89ac977f))) (q (q (w 0x3626247851d1a91 0x27c26c5cc6f1179 0xb6c54c4d8d8a1a 0x77c1584d8f8a4a) (w 0x364e685887e9b23 0x3656303839f0999 0xc3c4d588610fe6 0x342c5e581d70562)) (q (w 0x338c29288c910fe 0x159c14388d30b62 0x364a43fc01f031a 0x2adc158852503ae) (w 0x26ac464830f0682 0x26fc4de89d7135a 0x234c43f8807100a 0xd0600f8567050e)))) (q (q (q (w 0x75c3db8a9716d9 0x227c66d82b101ea 0x1a7c4d98759061e 0x234c4de89d70992) (w 0x2dc3db487f850e 0x75c54b8b6d0546 0xa1c4698cdb0562 0x235433a8c509b27)) (q (w 0x1c0439981c30c46 0x234c54b8d610542 0x49c04d83449b2f 0x55404dc08d022a) (w 0x365c19a889f02ae 0x1fe43c387730f1e 0x109c264879707d6 0x1c344d98a5f0d8e))) (q (q (w 0x7e400280030e16 0xa1c46888c303fa 0x20543dc8d93061e 0x16c428685b50802) (w 0x21fe2b3887f100a 0xfac3c387730135 0x100421484fd0f2e 0x1400185b50b62)) (q (w 0x234446181fd03f2 0x1e3c406815702aa 0x5ec43388650f76 0x35ac4a340038ade) (w 0x26e02081f4800b 0x1cd4466800310fd 0x232c0ba80038d7e 0x1404d87b701f2)))))))) (q (q (q (q (q (q (q (w 0x230444f88db117a 0xcd4120823d066e 0x80a002c30f0646 0xcfc0ba833d0006) (w 0x232c07d889f061e 0xa8c05b87b70202 0x1454b8b6d050e 0x2302001c70511a6)) (q (w 0x341a001c003163e 0x2a5c1508a550376 0x80e14388d3000a 0xe101800311b5) (w 0xa8400181c31179 0xa1c4698005152e 0xc6c988bc8007 0xa840dd88bc8007))) (q (q (w 0x2f7446d8a5505fa 0x40444f88cb091e 0x23243db80fb19b6 0xa1c46980e701c6) (w 0x1605b800311b2 0x6ec573821b03d9 0x236c00f8a550407 0x1b0c27388cd0682)) (q (w 0x40402480ed1196 0x234c0048cdb0082 0xc46c8005016e 0x1e1e10d8d6a800b) (w 0xa1c6c882af16d2 0x143db8b6d067e 0x1645e8003016e 0x18945c78b6518a1)))) (q (q (q (w 0x231c6c588cf0c1a 0x236c46a86c916f2 0xc46c87290e7e 0x1afc14382a3059a) (w 0x232c07c87b690ff 0x236c0fa83410082 0xac415f8a55148e 0x234c00f81c103be)) (q (w 0xa8c43f88cd1636 0xc46c8aa1050e 0x11645454003800a 0x1242b681f4800b) (w 0x2dc3db8cdb0082 0xa1c4698b6d0546 0xd061918d188093 0x230445e8049160a))) (q (q (w 0xe14388d30006 0x1b92024c6250bcd 0x233c3128c5116ca 0x227e074894290ff) (w 0x17a24a1c2b71181 0x8c0f949b386f2 0x250a545c1c114bf 0x7cc0fa829f0ada)) (q (w 0xabc54587b70082 0x2dc00188d711a6 0x235a2b6c2871b22 0x40a001c003056e) (w 0xa8a3dbc1dd017a 0x15b414388d3160a 0x23041a080031182 0x2e22001c2870006))))) (q (q (q (q (w 0xc45e456d83ca 0x234e50c84c88007 0x250e2a3864d0df9 0x206a50cc1c91641) (w 0x2c4a5b2c49909b6 0x177c6454b138cb6 0x2e260dd81ee96d3 0xe62645c7270d7d)) (q (w 0x13846984d07882a 0x362e39486be9a63 0x364e36485670e0d 0x33324eac51d13a9) (w 0xb9466a4ccd83b6 0x36661938a6c9b2f 0x366e301843f0775 0x21fe43f84070b59))) (q (q (w 0x1f946cec6530cf5 0x31441f48863025e 0x1b8e2b3887f0dc6 0x41c0848cdd0981) (w 0x21fc14e850d0186 0x26d43d281ad0dc6 0xc45f86a9091a 0x159c22c81af0362)) (q (w 0x332c02181f48213 0x77c67f843f0776 0x1834467812f0bbe 0x23541de84c50212) (w 0x1afc39588db0e82 0x139c4664109917a 0x22fa084c6c30212 0x231a354c0030566)))) (q (q (q (w 0x1aa446081091502 0x1b8e1c684c08213 0x4243d2c2b511ad 0x42600188bf1192) (w 0x22fa431c1771799 0x2ee25e6c003056a 0xecc3024bb98cc2 0x1aa44604c5183c2)) (q (w 0x1b2446d8a5319bb 0x36860ef81f49b3f 0x367c6d1cbcd11ad 0xacc46041098212) (w 0x22fc35f87411b4b 0x2f3446b8da78006 0x1e5c3d9831a9b53 0x1444290833f02ee))) (q (q (w 0x1d344d585b50caa 0x1b242b38d9310fe 0x230c0fe81f90e0a 0x217c40386e111a2) (w 0x139c46684590d7e 0x42454088c70d86 0x23544648bcd11ae 0x1cac6d241f99b52)) (q (w 0x22fc35f81f911b6 0x7e65e688d70006 0x364c46d8a531b49 0x1834467812f0ca6) (w 0x139c4668da911aa 0x217c00188bf0d86 0x23245e688d70212 0x232454088c703f2)))))) (q (q (q (q (q (w 0xc32084cbcd11ae 0xa3415841f98cb6 0xc360e285f883fb 0x77c3d9c27503e9) (w 0x14742fd88cc90ff 0x1f8c35484af1182 0xc45f80d5091e 0x1aa46cf88348d53)) (q (w 0x42424781b1035e 0x6be27c87188213 0xc45f81090f49 0x1074115864c8213) (w 0x33fc2ef8d9a8363 0x146c22b44f983be 0x1aa635f8da288af 0x42446c873719b9))) (q (q (w 0x1302084cda30d52 0x198c5f546a98d5a 0x230612f8b50906b 0x230e23c84e50bb1) (w 0x323c211869f1545 0x235e1468b9e91a3 0x157c46dc44b0b69 0x2d4602583ba9547)) (q (w 0x2f3608485fd1195 0x367e2ef84d31421 0x231c46c8d0f119e 0x13842718737119a) (w 0x232c0d686c30d7e 0x22f46d388d50212 0x42666e8bcd1192 0x284a0d6c50d0e05)))) (q (q (q (w 0x4243d248bd8bbe 0x1a6a001c003117e 0x2922084c63f08ea 0x157c6a647a585f6) (w 0xda61b483fa917f 0x21b21fdc41d15e1 0x1c84589486d8e4a 0x10be26d842e918f)) (q (w 0x20e23d2c73b0f49 0x14ec2ee483989ca 0x20de27288368bbb 0x2fba462c0091189) (w 0x1cbc65048c98e46 0x1a1e39e86869197 0x2a7a466c60b17a1 0x15d4171420d841a))) (q (q (w 0x233e0c08cd885c7 0x102a409c5671025 0x1ce4424440b9636 0x122c1f684889093) (w 0x3bc00580f28913 0x3ce24e8cc681df 0x31ea245c05f1189 0x100462148c58a4e)) (q (w 0x1fbe19b87ee91ab 0xb8a46cc5271361 0xc467842e3889e 0x19c43b49b187c6) (w 0x17c49f4a1391ea 0x6ec6414a4991ea 0x143c28d83ea953f 0x2c4e0098cd295e3))))) (q (q (q (q (w 0x39c1808b951479 0x6c40a64bcd8aa2 0xaac0d74bd18e06 0xc1c241af8d5e) (w 0x1904139869a870b 0x2fbe2a5888484e7 0xe6c621c4150e05 0x328623d85d898f7)) (q (w 0x2b3c2588d5b15e1 0x11e42784cc78006 0x1d4a278c5d30baa 0x34322eac4590c4a) (w 0xbfc3814753847e 0x13942e74cd38c82 0x30444034cd988f2 0x15f266ec6251582))) (q (q (w 0x17922bec7951002 0x1e5635183770c4e 0x12f2400c0e919d9 0x33b640084c107a2) (w 0x28242938ae10959 0xa1c44f4ae1937e 0x15bc2b48976913f 0x22b42b388ba99e3)) (q (w 0x1a8c2644cf199e2 0x261c30789529a1f 0x7840f6494f929e 0x1c4638886b69ab7) (w 0x21f26d1c9fd0999 0x21a2435c86b030a 0x21ae435817102f2 0x2d86304861d16c1)))) (q (q (q (w 0x17a42f282150c69 0x1a7c18142158d46 0x18d626c8c568607 0x3ca6d2c1df1749) (w 0x2dba6d3c0e111c6 0xe3c6644b6f875e 0x1b3c2b887069993 0x36ae2bc88d29b53)) (q (w 0xe926d6c5730991 0x11ac0064daf8f8e 0x1ac42604db188ee 0x16d420085b09b67) (w 0x1e9e00187a69b6b 0x1c2088c0030221 0xc48b40718006 0x2a460018a90922f))) (q (q (w 0x1d5a3afc0030ebd 0xc3ae47578006 0x1e6e001879a8ebb 0x1d6a3cec0030f39) (w 0xc3b1475b8006 0x24ce00189328ec7 0x28c215ec0030579 0xc2994a318006)) (q (w 0x1e00180068a67 0x752001c0031add 0x77c00f4d6f96b6 0x11841298a309b6f) (w 0x36e622c894a84a7 0x7a603c5df180d 0x86434a4dbb9b42 0x13846974dbd844a))))))) (q (q (q (q (q (q (w 0x370622c86809b7f 0x1a426e1c5671861 0xfaa6e2c63f08e2 0xe841e44dc78ebe) (w 0x61c6724dc9889a 0x2e065ba8b8099cb 0xd726e5c4590f81 0x104c6214dcd833a)) (q (w 0x20d641a8d509887 0x373e0fa802503dd 0x22326e8c6af0df5 0x8a40a64dd3819a) (w 0x2bb4303422b8456 0xf2e1e585e49bab 0x375e3bc87fd0a5d 0x19ea0e5c1cb0bf1))) (q (q (w 0x275c32a8707084a 0x376642187e51076 0x376e0f083b90c09 0x37762b285610fad) (w 0xf7a6efca550e39 0x37861c784c30046 0xeea6f1c5790991 0x77c4784de5808a)) (q (w 0x1f5c3de83a491e3 0x37a63168a309bcf 0x180a6f5c74317e9 0x187630e861f11e2) (w 0x358a30fc75f1b5d 0x126431a48f18a1a 0x150c24c82668c6b 0x2ea65d484c09b5f)))) (q (q (q (w 0x179a6f6c2870561 0x28c26f7c213042e 0x14543724df1846e 0xe0e1c18df38d96) (w 0x16b26fac6c90dcd 0xf226fbc4590ace 0x28c258ac5e5162a 0x2b3a6fcc6290c4e)) (q (w 0x12c26fdc6e515aa 0x13c0fa4dfd86f2 0x1e4e3c981b89bff 0x32d61bc85151969) (w 0x17a2700c75b103d 0x2354341401b8036 0xb4437346278c4e 0x149459648d58d9a))) (q (q (w 0x380e2008682965b 0x18ac37284010cf5 0x210c3f2883d137e 0xc4c188879a8803) (w 0xc4e192835e8623 0x2cba570c48f15c1 0xf4c2fc4b2f81ca 0x381e016814c9c0b)) (q (w 0x1a02704c47f0d2d 0x132a212c431084a 0x18ac3414e0b9bce 0x1ce4533468391b2) (w 0x299e2168a1691b3 0x14c2706c575098e 0x231a298c7970ffe 0x32d41d247ff8672))))) (q (q (q (q (w 0xe963af87c707d6 0x33ea3e3c6310dcd 0x31244934cb585ea 0x24b43698ca30e02) (w 0x320c01780ec9893 0x1cc41ad4ca398fe 0x2274398810a99f7 0xaa417982f11122)) (q (w 0x307a707c61d050e 0x2f42708c2f50e7a 0x68439e854b09e2 0x384e1968c4697a3) (w 0x22ba70ac6c70e0d 0xbd43aa83610e7a 0x38663aa88ba9c2f 0x386e0c981a1115d))) (q (q (w 0x225a67dc32719f5 0x2f4263ac89d18ea 0xbdc5fc4bd185f6 0x2b841f54ca7994e) (w 0x38762b885750d92 0xf723e3c2d90f8d 0x18e434d4e1f88f2 0xdec1d08dc69c43)) (q (w 0xbd439e836086f7 0x24ac65a8c489c47 0x38960f486049893 0x389e211842d0cf5) (w 0x1822627c6d1189d 0xe941b44e298cbe 0xaec38543698ebe 0x196c5f94e2b8da2)))) (q (q (q (w 0x295630e8a549c5b 0x38be29385150fad 0x244a5f7cbef123d 0xdea718c9a718fe) (w 0x247a1bac3750746 0x380a1bdc7390e76 0x3182204c5310812 0x13dc2044c618056)) (q (w 0xc9c6234409884a 0x380e39e8982988f 0x38ce3928723123d 0x380e7198e031259) (w 0x1b4c392876f1149 0x38ce63988a48edf 0x1c62655c5df1955 0x320c4834e35864e))) (q (q (w 0x38d271bc981123e 0x38e648988fb0da6 0x38e271dc6ab0be1 0x38e648988fb0e4a) (w 0xc8271ec647039d 0x187410443218c3a 0xc7e30e831e8413 0xbba56bc61d15ad)) (q (w 0x187458442ef8c3a 0x2a4e30e8a929613 0x2dd2582c61d1609 0x18745c54b758c3a) (w 0x2ef630e8bbc9717 0x2e5a523c61d148d 0x18743214b978c3a 0x2f9630e8be48c87)))))) (q (q (q (q (q (w 0x2a5a5f5c61d17d5 0x18745fd4a978c3a 0x300e30e8c0297f7 0x2e72006c61d0019) (w 0x18745a44b9d8c3a 0x28fe30e8a3e9693 0x42610c61d1841 0x187400940118c3a)) (q (w 0x313630e8c4c8027 0x342a65cc61d1971 0x18741384d0b8c3a 0x232e30e88ca84e3) (w 0x34fa5efc61d17bd 0x187455d4d3f8c3a 0xec630e83b09577 0x78a085c61d0215))) (q (q (w 0x187403741e38c3a 0x1a1e30e868680df 0x289a6b0c61d1ac1 0x18746d84a278c3a) (w 0x2c4e30e8b129b63 0x377a5c0c61d1701 0x18746ea4ddf8c3a 0x2bb630e8aec9bab)) (q (w 0x244a30ec61d1069 0x20d645188fb1c26 0x2ef2709cb071139 0x14746994e3f8e8a) (w 0x390e12683569c83 0x200a037c73100dd 0x1d6c62f4e45801a 0x391e71c891098bf)))) (q (q (q (w 0xa8c6ef8bcb152d 0x392614386d31636 0x1b4c5008a550e31 0xa1c6d24a018e46) (w 0x65c0c988689c97 0x2e9448c48699876 0x112c1ee8aff050e 0x6e257fc1070b6e)) (q (w 0x189463286ed0426 0xe7c57f41b9937e 0x2b3c25683730996 0x28244de880d095e) (w 0x1aec41e883b108a 0x13142d284ef091e 0x3642567c4a70d72 0x30ee1438aff864a))) (q (q (w 0x13145678cf1125a 0xce41584acf803e 0x9dc1894c65850e 0x22945818c649c9b) (w 0x6cc6754c659c96 0x30c0678c11113a 0x189435d8d33107a 0x24b40cd8e3f1342)) (q (w 0x31944d389831176 0x2b9a567cacf003e 0xa1c08581bb05e2 0x2d608780b498cb) (w 0x1942632c73118c9 0x1a6c1f08a6b082a 0x28aa535c27708f2 0x7a727c2f30342))))) (q (q (q (q (w 0x2c2c1544e519c96 0x3272729c0c3019e 0x26f4265839f03be 0x6ec72984af0fc6) (w 0x249c396810b0402 0x1e4a100c287091e 0x304437689370426 0x20f406989bf118a)) (q (w 0x80431286bb1a66 0x394448a892b123e 0x15a4149801f0abe 0xe7c2654201959e) (w 0x1f8c4ac89bd14d6 0x21ec257804f00b2 0x5a40d180cf164e 0x1d147278bbd18ea))) (q (q (w 0x383a3c9c48f1342 0x30c0678c110366 0x189435d8d33107a 0x269c4c1892d0f26) (w 0x157c56785690402 0x29b2100c01f0bc2 0x228c48681930e5e 0x24423c9c0d515a2)) (q (w 0x6e2462ce41056a 0xdfc41e8ddd0f22 0x23f44888c0b0d76 0x231406a80d30f26) (w 0x80400f848f185e 0x23ec06a88c48373 0x241a0dcc2010372 0x35456888a300de)))) (q (q (q (w 0x6e4100855f1a66 0x6e615a88fa80df 0x2dd21bfc2b51225 0xd7c1ad879184ba) (w 0x231619387310f27 0x2b4448389378342 0x15a46998a6b81aa 0x8040dc837f00de)) (q (w 0x2f045f2406f803e 0xc82100c74504ee 0x2b3e1af836105e2 0x9a4582832106b5) (w 0x225a567cacf04ba 0x261c3d180cf05e6 0x115c6e54bc18186 0x211440683631ac6))) (q (q (w 0x4a415e44578d76 0x1bb433d8c79046a 0xd8c3e088230d06 0xdd41e64129803a) (w 0x4a41b180c7020a 0xa4c082c4570b52 0x302c00e85610aca 0x20f44df8a09091e)) (q (w 0x210c3f288450fa2 0x70c6b441298d76 0x2b3c0c98892857b 0x1cbc15e88b1019e) (w 0x302c1b981291782 0x30c2b4801f091e 0x1e8c0678c7c8253 0x30c09484579316)))))))))) (q (q (q (w 0x4a62478a5d003e 0x39041b980c30579 0x4a44d3898d1816 0x4a600f806f091e) (w 0x386c448819b10f9 0x25e456488908b53 0x2b263988ace94bb 0x30c06785a914ba)) (q (w 0x30c0678a5c959f 0x8d43668c5e94bb 0x2b84376867b18f2 0x1f0441183ff0d06) (w 0x33c06384cb06ea 0x1f942568c6b003a 0x210c50489bf137a 0x123c35d883d1076))) (w 0x3758526 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,56826646987983072070380302455825514500),(2,279805884528888644087987830792),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(13,107598235323386771133341701),(15,168),(33,15167725703),(36,107599010140684363213062180),(55,343025563651673620362058441344113638547520),(56,3166850113202627131669033295454382120826470417),(58,16711868617),(60,3579091739248268337184),(65,544755581855044992760196268165),(77,96768366002311),(78,12953469103),(80,563003285842878496),(90,130869245464508722273484819),(119,116560313417877),(121,8412688192242479177875),(130,5767980134518802268712030627233812545027704103964580251299889034904845348409650094084),(132,9445872508951267483824),(133,1153061707239014572),(136,2150128559605231334346751075393563),(145,119859250970779),(148,23020803056258750612968291050407247007368054743104),(151,136905171443809),(154,837758051981418645),(157,855781797010776196),(159,66800826099900788803485832),(168,1135032458544029763),(174,38387896215219308503482400),(177,9445818464103182475345),(178,137454323122354),(214,1153060608666992733),(215,12618726008121685893205),(216,131957302001805),(220,105565196853312),(227,99517413433477),(229,1062975419295572101),(233,12544240884268099248157),(241,7121298999747663880337),(252,140204444623074),(254,12752216230),(255,136903627440212),(256,72846082535908822301802655),(257,815246651652620424),(258,77380144857956366622785709),(260,12483674284),(262,114861087508177387602190381),(263,6493997095854940471429),(266,7383678546518012172228435154403396),(277,8744747577974843482260),(280,10551960975468025610271),(281,47525620721578902731620967879989755922),(289,15369552007),(297,1248986025796747394734326425294449235749904430),(301,1261048029985800209),(307,990910679573217413),(312,132504104681649),(313,9445872508950126370961),(318,1148557007496159389),(348,77380661434330680401559725),(350,1031432078955454612),(369,15237582624165011775561),(375,139100905914525),(385,14093884491595489370191),(387,1135012671898681500),(388,66498779337639292866560134),(390,1062975419295539333),(392,14905541226988472623148),(393,1153027619291398303),(399,106115691282591),(400,140200686117036),(404,8006697641899207491636),(405,16712081601),(416,106114818891945),(417,7708226811039982178460666096820289),(419,8449622216635707965641),(436,3791296842547945516467084161223374730959044612),(437,108311694327940),(438,109411205955716),(439,116008275722372),(440,124804368744580),(442,135451699065619992670151873718366938208949356410175509),(445,1157564208629153856),(447,139650057355385),(449,7708117872316008457067274237943812),(450,247610980104290664207699984388),(453,7969930301278451204229),(460,954875284611965060),(461,1026932878649892996),(462,1026937276964839556),(466,3791296842547986081286291464564222625461616644),(467,1468220762757849094),(472,8043748802220925706372),(477,963883583378350214),(485,267426484283635815526437519368),(500,115461603283139935385428062),(501,15053020595190753755202),(503,112709740839044),(505,113809252466820),(507,136902553690209),(508,120406322233476),(509,138554573168781),(512,113945870734198511432958029),(515,106696891090933873868808286),(516,500916249433730844350698202408922258997276),(517,557139516457718226752334266516),(530,13577312602189103489072),(535,1031445275377049801),(538,106390158035979087915786269),(548,1085485721589112977),(555,5111645119685514107280623653265429),(560,2271892346101135253292025345753104),(580,1080987069898621072),(581,1026931228040044679),(584,12987016787982039638033),(585,12101573076290862874641),(594,119861130461395),(601,267426484283635822124312592404),(632,5192910949640395843681501287448736),(636,1031441975835172998),(639,126035018123768025208995866),(664,2515281263158786803703400460992540),(665,20605184100368234123130393486312914948),(684,1135030266232471708),(686,4612235516962065334301),(689,12987079838376621940768),(694,15973785775),(702,2555846082366163931527589801771038),(703,2555846082063747991168796903096350),(713,1139531116677685405),(716,7969961829225025052831),(724,869283245211238428),(734,9335178524913900683425),(746,309519165702428384634585186336),(750,77380587593325485431103688),(765,16711950529),(766,16711868629),(767,1031448573777313925),(779,110512731136135),(781,9298240007366002417800),(782,9408979020801700774077),(783,23576710133423741717233668),(784,1144052860663316666),(787,1032553218108844285700589854768),(793,9445872506202488479932),(794,1139534415213011140),(795,13429788191944442740780),(801,1153027620096696465),(805,1135039063399366828),(806,1080994217999302828),(807,1135039063399170237),(808,1135037413527748780),(812,1648379043718479918),(822,1144046262788145326),(824,9445818463006959935664),(828,708130115659372115452030607389),(831,999917878962176135),(835,139103321989265),(852,1130524467044843668),(864,125906229502109),(878,1017933926403367090),(879,1144046262788087982),(881,8449599694789079015572),(885,12581242475300793319484),(887,16711950551),(904,9482775003198496850098),(906,1153061709118578910),(937,1144046262788169905),(938,869298093987987615),(939,1787965337157812228),(940,14093884496542821785631),(941,1751958533056086060),(942,1823994134176776196),(943,1842008532686258180),(944,13134568226422340083780),(945,1769972931565568044),(946,1876103),(947,11400650838089163833364),(948,37783101282031965672382500),(949,77380144799411771899830473),(950,3547445),(951,77682892889259078853328926),(952,8117540287063193264261),(953,3350799),(955,130857052004553),(956,14352044320389790793794),(960,2892057),(961,31435023117833409923285000),(962,3547417),(963,6973648475517619445893),(964,3350811),(965,140203102167241),(966,3547421),(967,3547423),(968,869298643810984093),(969,9445602264932320280733),(970,107598567378292547061915721),(971,14794766178158820032578),(972,14942340130748496445506),(973,1819512527466643500),(974,1842030525603495980),(977,1031427680908943508),(978,1139543210634780829),(979,7748194942241286634889617919713324),(980,1153027620096827559),(981,62871263824369476659413128),(982,8449559153044570308740),(983,9445872506202152771741),(985,869287647956312200),(987,963863240198307995),(989,3547457),(990,3252551),(991,8412530547011919970436),(992,2150183033198643116711202311913476),(993,3318085),(994,80273342496875),(995,14020088513049668362285),(998,3023177),(999,3481929),(1000,3514697),(1001,92368775725188),(1002,954843394345042004),(1003,14610298737421724516418),(1004,864771401797632064),(1005,1134987379439861884),(1006,1143994578694602878),(1007,963850593599782998),(1008,999917878962176201),(1010,3481969),(1011,3449173),(1013,314474553079768617940953825316),(1015,140754602696879),(1017,3449175),(1019,3514711),(1021,1008886589873487968),(1023,140204713058463),(1024,959376134184804486),(1025,810728206269186100),(1030,3514721),(1031,9445872513898734166173),(1033,38386973832971928358617119),(1035,1032479775865302696979031826500),(1036,3449189),(1037,8449581680390569533588),(1040,68916741666351189388239046),(1043,1837530228068040750),(1046,9445602264932722991264),(1047,3023201),(1048,136905372737752),(1050,76472749255711228795715614),(1051,9335065928324669931654),(1052,8892362091552025682056),(1055,4686036011203080978492),(1056,12581165904211053658180),(1060,5132046385739881891808669817422000),(1061,1117012568181407864),(1063,9482747975546707083364),(1064,76169411000695342704590996),(1069,1589840495839526974),(1070,77380587633869427754893516),(1073,1585320401323089951),(1076,725166955476254736),(1077,711654512695975969),(1078,1148557008569901229),(1087,106114214666376),(1088,1148557009912316094),(1092,8855301951524280041616),(1103,117110136447109),(1104,12986944728738600329247),(1107,711649014467035166),(1118,125908511432873),(1119,8227792854558288977952),(1120,62870599741582824055120008),(1121,77380144799410671918325920),(1122,9408852893622244475037),(1123,140204713058494),(1124,631425893449098665299034153170),(1125,9408979020801700782261),(1126,4612231016111485501508),(1127,4685909895568832315421),(1128,7748752081750438496603893685411872),(1129,14094852773213029253207),(1130,1711436585125765173),(1131,9224227824150619873437),(1132,9335178533710127866013),(1133,1585381974309847072),(1136,1585320401457348639),(1137,1031423831812767891),(1144,8154005873315648503840),(1151,1153027619291398207),(1163,484579372508127609298420768501293839138852),(1170,981897982156210240),(1176,1153061708514558128),(1177,119998505593084561551015940),(1179,1148541612990996637),(1181,9371972920119111884869),(1183,1116972980930379896),(1185,5192923331761425220963724221186220),(1187,99517144924293),(1191,1080989268317249641),(1225,9150454357554480742416),(1227,869298644079460476),(1229,4686035998005518393373),(1236,846776247090651269),(1237,1720444885033271358),(1238,188022797295701),(1239,6383316631413488566420),(1240,68916741666347340694462600),(1241,107598235323386772274618404),(1242,3416421),(1243,108313439240333),(1244,1540284404713701407),(1245,9408812373322977894598),(1246,3383639),(1247,3416445),(1248,4464580493531580956752),(1249,37783433354953239219109968),(1250,37783433354953239219109920),(1251,37783433323428041827393568),(1252,15973376166),(1253,1153061708313116883),(1254,8855464075059792781364),(1255,544759509646406076895413289100),(1256,77380587570808037050065044),(1257,1153061709319864540),(1258,12544348973408069525524),(1259,3383679),(1260,3137917),(1261,38388006873161902521286687),(1262,7969952822025367494789),(1263,314474553079800153584981114928),(1264,309521886228302930912586989648),(1265,8744567407048492089396),(1266,1157564209166024768),(1267,1157562001754161216),(1268,9297884160865784561694),(1269,8006751685094735937600),(1270,25703686248),(1271,1148557007965921468),(1272,423388948346871828),(1273,9150310206077084893214),(1274,1157562001888608320),(1275,12950091770787864870978),(1276,1153061709319733436),(1277,1148557007965921461),(1278,2892119),(1279,38387453493361538668937248),(1280,9408979012007554154677),(1281,1157494381789249600),(1282,1139528917520589001),(1283,881516070503235676836121051156),(1284,3416405),(1285,1589821251701587988),(1286,1585329197751713809),(1287,29319919527919614859722784),(1288,15168225449),(1289,1117003217701371920),(1290,1017919074673950784),(1291,1720444885033402462),(1292,1139536614974202029),(1293,9445818439365111021737),(1294,9372026978707803414633),(1295,8892303534860459868296),(1296,1153061709319864508),(1297,1148557008301686972),(1298,9334908288592877338778),(1299,106115355779241),(1300,7969952819276588228756),(1301,9445818439364976648352),(1302,9335178522163913654413),(1303,1153060608666992819),(1304,262470492037476332793191841836),(1305,1148550412171165868),(1306,103366241001619),(1307,117110606307475),(1308,66498041368780108037496972),(1309,9445872513898734166197),(1310,9445872513898734067869),(1311,9445872497403912134830),(1312,9335025395928627650708),(1313,12617949332),(1314,972890232944377992),(1315,105015844151461),(1316,9150490364358582894712),(1317,314474552120465855868293079069),(1318,257522057164249056065618214932),(1319,15973531817),(1320,139100368904340),(1321,17114800321),(1322,17114325164),(1323,3514709),(1324,17114833145),(1325,3449209),(1326,554655474949129287014395060245),(1327,761199607497793669),(1328,1139534415481462938),(1329,77380587521269540660576461),(1330,96768365756551),(1331,14093884498192559104071),(1332,22885113960),(1333,77076142254385909876826133),(1334,9445818439365110866080),(1335,9445872508950126370985),(1336,703187724824897537175839735820),(1337,1085473624411127944),(1338,544992735825420370),(1339,14020097521897922011165),(1340,1126004373065261210),(1341,38388007008281438160666684),(1342,66497856775239681491239059),(1343,1031448573777617060),(1344,16711852233),(1345,277332120402534598015944507438),(1346,3137879),(1347,3449161),(1348,257520848090832965900827885576),(1349,815244452427899013),(1350,257520848090832965900962103304),(1351,1153061709319880926),(1352,262468981064678267941168398340),(1353,9298240002969432588484),(1354,309521886228262385869476298788),(1355,139100905971886),(1356,37783433305411993916112928),(1357,37783433305410893599178784),(1358,8412670170691841892436),(1359,1139516820744937641),(1360,12148048020),(1361,1585389678407458848),(1362,792726454156796037),(1363,9445881516150320914622),(1364,1139534964968611987),(1365,62870636653085369849487502),(1366,137454121795771),(1367,139100368904339),(1368,139100368904325),(1369,1711437685778645084),(1370,12544222866021097578525),(1371,1711437685778513980),(1372,12987016787982039982112),(1373,1153054008711315613),(1374,8412616123095850721344),(1375,1535780805556273184),(1376,12987016787981905764384),(1377,1531274456680013877),(1378,1153054011731607725),(1379,1544788004811014176),(1380,9408852893623049855136),(1381,140204578291884),(1382,12987016787982039646225),(1383,5172492348496468902364289123467285),(1384,98966516178965),(1385,9445818463005819019433),(1386,3121493),(1387,77380550699847784177467564),(1388,990910679572709523),(1389,8412616116498780954676),(1390,14020088513050473963612),(1391,1085498366040080493),(1392,15385147574503235821645),(1393,14020088513050473570349),(1394,1148548761762881695),(1395,12617949348),(1396,3579091736498750930976),(1397,3579060207452397240351),(1398,102266125492391),(1399,9445872508951535780027),(1400,123314344747336099095494722),(1401,66497856896837421320347788),(1402,7121298999746523037841),(1403,8449581680389965119635),(1404,38386973855493775927328800),(1405,37783433282889047305846804),(1406,37783433354950489835978772),(1407,106114818842783),(1408,13134635782615975370820),(1409,12886270016),(1410,106115557138606),(1411,106115020071060),(1412,103915996954781),(1413,7084401004151520624668),(1414,15369535652),(1415,1157562001888608368),(1416,75566055071195379098968221),(1417,981897982156251301),(1418,267426484283635819374929559620),(1419,1080949679992774677),(1420,103366241173637),(1421,99517749108884),(1422,16980582641),(1423,16980582593),(1424,1139536614974136484),(1425,105563586043937),(1426,1720444882952634419),(1427,3394583760613008375816),(1428,12544222866021097381908),(1429,12986944728738130296861),(1430,1585335794821480477),(1431,8449599696438547423365),(1432,9335178524913699397813),(1433,137454121795731),(1434,137454121820307),(1435,96718234826099057001496593),(1436,15790975944126590918748),(1437,76169411045732989051043988),(1438,309517654545131344502293340220),(1439,4612235505416387600413),(1440,1008925627771379911),(1441,67103352950441143683924100),(1442,1531292598621872157),(1443,116558702747780),(1444,9445881489759759761553),(1445,136904298913985),(1446,1153060604975915181),(1447,99136086640974748803276808),(1448,117661570236615),(1449,12544348966810663755796),(1450,140754200305877),(1451,136904298897601),(1452,16712081633),(1453,1144019871287582878),(1454,15369552038),(1455,14362591365),(1456,9408857399971791863974),(1457,633897844481704544924962390160),(1458,1031442526463664276),(1459,8855464092651978825812),(1460,130857253396681),(1461,8302007728900404797638),(1462,12617949317),(1463,1013430327178879177),(1464,136353871331448),(1465,1148555359034204353),(1466,106115557081245),(1467,238046415061000),(1468,16711950537),(1469,37783433251362199170162708),(1470,38388006841633956014825492),(1471,4686035992510107975709),(1472,9445746381770133455005),(1473,1116996073828696184),(1474,810733703222796349),(1475,66497856833789775383339156),(1476,815248301188522150),(1477,1153027619291398301),(1478,77380587521266241387438240),(1479,14020088513050473963580),(1480,9372081014208897974367),(1481,77380144799411771899838671),(1482,138001327235220),(1483,1153054008711544992),(1484,12752142511),(1485,544992735825420373),(1486,1153027620096704657),(1487,75564874335441879278280861),(1488,614083549154545128489636921413),(1489,210562785665109),(1490,140200686010534),(1491,4686036011203080994878),(1492,7221082576900328431826064871538724),(1493,103366240837765),(1494,9445872513900143747260),(1495,9445818459157528420528),(1496,9335065917328211574932),(1497,1031448570488758405),(1498,1153060608667254995),(1499,124807187701924),(1500,9445881516149314232496),(1501,124806717800596),(1502,1153054008711487648),(1503,1153059506269577376),(1504,594269556206261462408505237525),(1505,7822131125819338842196),(1506,5030428809146035444571228785328188),(1507,5030552625516973389041000359534712),(1508,1031423832416747653),(1509,16040476847),(1510,1153060607123431581),(1511,37783396443445195127889940),(1512,42041865968848338277653021053246742676),(1513,1148555358832672879),(1514,314474552120375782775898505247),(1515,11946737727),(1516,42540427933789595742189732397735125202),(1517,4686022481711024578591),(1518,4686035992509906690079),(1519,140203907358897),(1520,92919739515015),(1521,8892344072204908036231),(1523,12752142471),(1524,9335065929974743187604),(1525,139101174472878),(1526,12544348966810663952413),(1527,9335047902374241239068),(1528,1153061708312854707),(1529,15973785798),(1530,140754200305865),(1531,14093884498192089227295),(1532,9445881516150320775340),(1533,9445881505701738938527),(1534,9298185943824139460677),(1535,14093884498192089202719),(1536,8412616116501197168692),(1537,140203907162248),(1538,1148555905232871591),(1539,15973785769),(1540,1153027619291521184),(1541,37783396443450692686463044),(1542,12987016787981905764417),(1543,206716307021897),(1545,129757741736132),(1546,99136086640987943144554504),(1547,13134824931601100324932),(1548,54708505568571483967103049),(1549,1080994217999302821),(1550,1153061709319749822),(1551,77380587534779238151790760),(1552,106115355779217),(1553,869298093987987519),(1554,123314603042287727034376258),(1555,64079746868077093224218708),(1556,1657386792460812336),(1557,38388006895683750760792096),(1558,136353871233054),(1559,106115690905630),(1560,314466089898014508338383159316),(1561,77078171589914098054824056),(1562,13577880060690558484528),(1563,1153060607593251003),(1564,62871780364728738858016908),(1565,106115020169375),(1566,1026932878649893029),(1567,11342741640),(1568,9408812373322977894601),(1569,1153060606586691772),(1570,62871559003799854209179781),(1571,140204712902849),(1572,500932201772176319685672911735344203300892),(1573,77077913200374231879377053),(1574,539803519761609985081052635269),(1575,1720444882952609823),(1576,124258304204935),(1577,118210385412126),(1578,14130629332913497563162),(1579,9335065929974743187652),(1580,208924121587772),(1581,14020097521898996146236),(1582,940910600596194861120471334972),(1583,262462633392378466706752110620),(1584,98967322140813),(1585,623996742056093833370596147360),(1586,9408852909566773862569),(1587,1711436584052031547),(1588,1720444884831576111),(1590,1720444882952527919),(1591,125906229469332),(1592,1148557009375576286),(1593,1153061709319749791),(1595,138552894587004),(1597,633901773084911525537613578372),(1598,869298644079050780),(1599,139101174407316),(1600,1153061708514328752),(1601,139101174407332),(1602,77380587498735597255950484),(1603,210015244607582),(1604,1157494381789184064),(1605,17114800369),(1606,990910129817288852),(1607,115465402853049207104331808),(1608,14020088513049668231213),(1609,940942028867007175288410374204),(1610,108312969494662),(1611,12101532540045925842961),(1612,631425591586668714559125586110),(1613,76170185763930494244798588),(1614,140203907399846),(1615,65893578449967793822720146),(1616,77379554481080115246923921),(1617,9335007370533055725714),(1618,72845455265533976401526924),(1619,633902378027445682119143317661),(1620,972888033719287889),(1621,140203907653798),(1622,16175087791),(1623,1153027620096835759),(1624,905316444975431813),(1625,1148548762098712766),(1626,1139514621720789020),(1627,1139540462862303419),(1628,1148550411030372524),(1629,117110941851805),(1630,122060220833993),(1631,77380587633869978248642737),(1632,9150670547930928717944),(1633,5192923331156999159598113203921016),(1634,68916741670855888258367620),(1635,3791270980257251462960290220463081835398078470),(1636,65289853509024612403519621),(1637,1144046262788145329),(1638,132504440135849),(1639,38388006895683750760775712),(1640,38388006895682649101434911),(1641,9445872508950931742893),(1642,1031427681311695017),(1643,16846274758),(1644,77380144799411771899814089),(1645,12752167047),(1646,2535581006341135288118527773671456),(1647,111225787599528250737033264),(1648,8855446076609772716231),(1649,12987070831177568526368),(1650,12987070831177568362525),(1651,132502896582792),(1652,38388006945224996063715360),(1653,869294244891959444),(1654,66498779337646440900370566),(1655,1711436585126035547),(1656,1144031963700273247),(1657,972891882211819653),(1658,887308094182588581),(1659,7969952822025031950483),(1660,29319919527918515347783700),(1661,1148541612991152288),(1662,153940822065172),(1663,15369552041),(1664,38387896273767753061204000),(1665,66498484090639526938181777),(1666,9445881522748665798861),(1667,1067469673342738564),(1668,11946811551),(1669,959366238379032733),(1670,1144046262788169902),(1671,188023132897367),(1672,1787957642321502212),(1673,1067478469435760772),(1674,7084310912915574169664),(1675,7674638256168252850309),(1676,104465551450281),(1677,1148538315999994054),(1678,28253823080),(1679,23690420328),(1680,4464580493531580956704),(1681,14966915271),(1682,194071923400805),(1683,140754200207561),(1684,1585320401457192977),(1685,515044718053547161499015979150),(1686,117110136406173),(1687,139104932864216),(1688,140204444491991),(1689,4464580490782332067860),(1690,4612109404626821029908),(1691,38388006850642802590851092),(1692,8892344072204908527752),(1693,9335065929974743072916),(1694,9445872513900143747292),(1695,139104395731104),(1696,15680241429891399876688),(1697,38388006954232195318456352),(1698,9335137998564367016093),(1699,227055460081746),(1700,3579091739247999860768),(1701,188024743510103),(1702,4464621025928227135520),(1703,1080989266169765993),(1704,1148557009173881022),(1705,206716307120201),(1706,3579091736499086139412),(1707,227055460081749),(1708,187473041481813),(1709,792726454156722311),(1710,250093207781356229803358027796),(1711,36573843403010710727557149),(1712,9445872513898734149806),(1713,4464580493531446640672),(1714,792726454290980997),(1715,37782510954696409709248544),(1717,792726454291046533),(1718,36573843403009611350540319),(1719,628942455813101224312129699972),(1720,15973466278),(1721,136905171419233),(1722,12986944724889504325663),(1723,12986944728737324982289),(1724,27649843304),(1725,8154005873315648618528),(1726,15839568036),(1727,15839568068),(1728,52896666541324006669254792),(1729,779215655408902277),(1730,9445872506202622533789),(1731,235851553103957),(1732,4612122919274128515104),(1733,17114800353),(1734,995347200534552596),(1735,37783433305411992103944221),(1736,12752142505),(1737,14093884498193632993367),(1738,1540361925585256535),(1739,1031430430090764457),(1740,9445881516148374446240),(1741,8338892201601493418118),(1742,13577880060690827116624),(1743,125908645765289),(1744,11812544648),(1745,194070111248454),(1746,140200686010537),(1747,7969952816526467080339),(1748,1720444884026613847),(1749,14094852773213029195807),(1750,1540281106178916383),(1751,9335065929974877429893),(1752,1013429776952729733),(1753,1022438075987951764),(1754,1585320401457225760),(1755,167),(1756,7896107245602079424593),(1757,1441928),(1758,1085498366040055973),(1759,139104932864215),(1760,111225344864159682557190192),(1761,314466089824205014045408100372),(1762,9445872508952139899081),(1763,262470492037476332790507159556),(1764,99135754568063921825587268),(1766,77378373754336014173970577),(1767,96768366002309),(1768,1153060608667254963),(1769,954848888547090453),(1770,1071965575448985769),(1771,2150173130585465956269840052797468),(1772,113945944521174806136946767),(1773,124259243729031),(1775,1148555359906676908),(1776,66498890031625530464845957),(1777,1540300897388216351),(1778,963883583378350217),(1779,262470492037476336092599304198),(1780,20771479616327491572077834781940203566),(1781,136904298799297),(1782,12752167078),(1783,13134550210374361653293),(1784,2251609936497372893390938420232236),(1785,1711436585126027349),(1786,1711437685778645052),(1787,106390158108042179981795401),(1788,2292182188181463838263381710028846),(1789,309521886043794948981476966473),(1790,12544240880419607224340),(1791,96768366002185),(1792,1643872141999194156),(1793,1157564200911634496),(1794,8707894637619850805385),(1795,66498188942734347585355909),(1796,77380144857966263972266129),(1797,56826646978078644877265108547588866054),(1798,115465033918169381509677135),(1800,76472970819353782246613160),(1801,9371815283688270184476),(1802,1720513054888542302),(1803,76471679349086047502598174),(1804,76773910835514902188113950),(1805,869283249305419806),(1806,8458775002182810373307018299220034),(1807,8892344072204908544196),(1808,9445872508951535943856),(1809,9335065917328211706016),(1810,15168225415),(1811,13577312604388730724423),(1812,1085491768299217062),(1813,1720444882952626235),(1814,140203907653830),(1815,119688268305299409180672066),(1816,9371815265544851914804),(1817,77380661434346623453364254),(1818,1153061709118423233),(1819,8264880003536931782708),(1820,9335052399378812108852),(1821,138004548853956),(1822,76473302878739515617616004),(1823,1085491218207908000),(1825,869299194304921649),(1826,65894058146388948185825332),(1827,8191165085937522180148),(1828,1148557008100040852),(1829,140200686035113),(1830,9445818439363701506207),(1831,77380144799395826363605149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224c3d182f11971 0xdd45e08e4f019e 0x2b3c2bb85730e62 0x7c52e80c30abe) (w 0x1e8c179889c86eb 0x1a0e061898d019e 0x30c341837508ad 0x4a6094801f00de)) (q (w 0x2c121bac04f164d 0x4a4699445783ae 0x312c3318b748253 0xcb439782770e36) (w 0x289c56588d69047 0xcb4631825d04d2 0x41448648d78326 0x26fc3e887e51046))) (q (q (w 0x20f442288431412 0x24444518c0b0d76 0x158456880d301aa 0x157c24785690aca) (w 0x447224105803e 0x41453548238026 0x4a41bf801f00de 0x6fc31e85f2820b)) (q (w 0x4160828d328253 0x17e2212c24d0849 0x31ba52ec1bf0c7a 0x24840dc88df0186) (w 0x1be699806f020a 0x311a082ca5517f1 0xd5a535c06f0abe 0x64c567c31f144e)))) (q (q (q (w 0xa8c44e81bb0512 0x34cc06180cf0552 0x22725e0c4c519e2 0x129c06180cf17a2) (w 0xbd45e089831a66 0x13142f08a6b06fe 0x7c037855f0d72 0x2f960e18c829783)) (q (w 0x2f04535898d06fe 0x289a535c06f003e 0x232c50d4bc185d2 0x250a465c2f50e4a) (w 0x289c51f8d970dae 0x388c515825d169a 0xc74513494385ea 0x3022515c36106b6))) (q (q (w 0x28ac1748beb144e 0x33c5288884969b 0x29ac69981b90186 0xcec104406f80de) (w 0xac40ac87b68677 0x1ede104828d0596 0x3642535ca551b21 0xb543764bf9850e)) (q (w 0x1be15b806e85ab 0x26a2604c0d5120d 0x3d40eb87db1612 0xa1c19c82b101f6) (w 0x304606a890c9817 0x1932625c0d51211 0x534380807b00fa 0x119c1d583e098c7))))) (q (q (q (q (w 0x31d6177870298d7 0x181c225824d1869 0x30d60ef83e11b9e 0x302e45c8c0b1135) (w 0x312471986530edd 0x7c60582b713f6 0x14742b4850d0abe 0x210c3f285a70a3e)) (q (w 0x210a2d3c06f0d76 0x7d23b7c6bb1a82 0x18942f549fb84f2 0x2c32624c1b31817) (w 0xce46c84c798386 0xadc725891e9a83 0x22926b4c5a711d6 0xadc4424dcb856e))) (q (q (w 0x16a46e581951bbb 0x33ea707c06f0a56 0xadc3ec4cfb85e6 0x3d40eb8b091352) (w 0x372c19c80fb0562 0xa1c00f8e0f19f6 0x33ec5648ddc99f7 0x1bc295801f1c1e)) (q (w 0x33ee52a8d189593 0x372e14382fd1616 0xac4020820314a9 0x3743ec820383ba) (w 0xa1c6e589a91486 0xbf467d8b089c1f 0x383c00f42fd9486 0x35a40d0806f0a56)))) (q (q (q (w 0x7743ec4e0f856e 0x88c52a80bd0562 0xa1c0a681470552 0xde46f34e239352) (w 0xac452a86c11242 0x12c43ec803703ba 0x132c71180c301ba 0x20f441d8a09137a)) (q (w 0x24546e589a90d76 0x37747078287091e 0x2b242bb801f18ca 0x13dc29585270b4e) (w 0x157c037850d1ad2 0xadc49545a7856e 0x169c00f8a0118ca 0x1bc286855f1ad2))) (q (q (w 0xbbc12f80a88b4f 0x1dc0a2814d02be 0x280604880a88d83 0x1474564c2b71c8d) (w 0x31962d3806f0abe 0x6846b4c2b711f5 0x37744628d689bbb 0x220c632890711ba)) (q (w 0x2b242d3806f0a56 0x8222d3c55f0b4e 0x169a462c26104da 0x3ec3ed45a7856a) (w 0x2292632c8b91593 0x237a6eec1950342 0x3862707c8f7188e 0x26844a2857d084a)))))) (q (q (q (q (q (w 0xaa2212c9831c7e 0x30c25586831892 0x15f6295889d05e6 0x384a341c1c315cd) (w 0x379c01b8103016e 0x132c2be84b106f2 0x28244d0848f098a 0x20ec4de883d136a)) (q (w 0x1f942128577029e 0x68471f86bb1086 0x149c27b851d1306 0xbcc341898d128a) (w 0x244c037852b113a 0x822212c5a711f2 0x24b227bc335065e 0x169c212857d856e))) (q (q (w 0x2abc3ee4425856a 0x33c428f80fb113a 0x251614382f51632 0x684624c0b71945) (w 0x25144c18e031286 0x269c25389131c62 0xbec5154945925a 0x2f041894e038342)) (q (w 0x131415a89449783 0x169c21288f900de 0x70c631406f856e 0xc0415182a90d5e) (w 0x1be0378b9a884b 0xd6412e82690f6d 0x14fc49245a7864e 0x1a6c11f8a968f6f)))) (q (q (q (w 0x18fc2388dc50dfa 0x384e0dd8ae6928b 0x186c70cc41107c1 0x13fe36584fe9c47) (w 0x1a62718c28f1005 0x9b44984e3388f2 0xa1405a49318c82 0xa165f58358816b)) (q (w 0xd7a720c04103d9 0x3916398832704d2 0x2272723c31d0411 0x393e06180cf14a2) (w 0x394603785671735 0x6ec04286af1459 0xaa40a682a3084a 0x2bfc43e44259352))) (q (q (w 0x30c1438b07145b 0x20f4504801f168a 0x2bfe03785790d76 0x3d458589a90fb1) (w 0x1d7c44280371a12 0x2d1406380d3050e 0x2bfc48a88a51c3a 0x20f45048579003e)) (q (w 0x1d5257fc06f0d76 0x38761798119144e 0x229c1bc80371bcd 0x51c05e8e1d1162) (w 0x15e417987a31352 0x20f457085750ae2 0xd8c03786c90d76 0x28b61438a2c9c3b))))) (q (q (q (q (w 0x7c5168e1d0995 0x12bc286883b137a 0x20f4504848f0962 0x2f3c2bc85a90d76) (w 0xdc7054e1d80de 0x30ec45888a706f2 0xbcc06e80e30d06 0x20ec4de801f091e)) (q (w 0x20f4570857506c6 0x15e42b886c90d76 0x7c70e8a2d00de 0x20f4504848f0962) (w 0x2f3c2bc8e510d76 0x2b3a453c06f15fe 0x3ec3ec4a2d8232 0x26a40a38117159f))) (q (q (w 0x2b846848b0a95c3 0x22142bc88a50a1a 0x38c5674ae1850e 0x22146ee8ae101ba) (w 0x2f3c453891f114a 0x7c2478aff095e 0x20f450485791ca2 0xac2453c06f0d76)) (q (w 0xc940ef8a110d66 0x2bfe516814695c3 0x123c265839f15c1 0x228c41d89bd003e) (w 0x1bc35d88fb0af2 0x9a457f48a7914e 0x9d40424b0b86ae 0x2bfc0a183570836)))) (q (q (q (w 0x2e4220dca2d063e 0x157c20d88af17a2 0x22445d8889a8837 0xaa40dd81c10836) (w 0x33c63e85a90f46 0x109220dc0c3094e 0xa8c6ee86af11b2 0x33c65a8bef110a)) (q (w 0x30c20d891f1256 0x109663f89e88837 0x26024a1c73d1285 0x3d46324aff98fe) (w 0xaa40e08bb11172 0xc8c0eb8dec9763 0x109457f8bb1132e 0x386c2538c48884b))) (q (q (w 0x2e451249e993d2 0xbd40e087fb144e 0x3ec19282871c2e 0x2e645789811c6e) (w 0x43426580511bcd 0x189c204837902fa 0x28244de87e50962 0x20ec42188790f0a)) (q (w 0x93413a8847107a 0x267c3aa86bb1a66 0x38fc4a088b91316 0x15c42bc848f1286) (w 0x1026341806f0aea 0x75c6b580b718c9 0x10241728997144e 0x10944f480b91286))))))) (q (q (q (q (q (q (w 0x131435c87050836 0x39440378579114e 0x3d43ec40b9803e 0x2a5a172c94701f6) (w 0x2dc3ec44099a12 0x10241438b1901f6 0x24ac452828705ca 0x1bc2bc801f0172)) (q (w 0x2f0451540b9914e 0x228c20dc73d0336 0x241c47d8911084b 0x15e4728801f0172) (w 0x1be5cd88a700de 0x2e617a8b951475 0x189e02781690219 0x4340eb82611bfd))) (q (q (w 0x265e39e8e02914f 0x70c6cb8a2703ed 0x289636b820893d3 0x391a57fc269063d) (w 0x13dc68c4b958646 0x26a40e38b9b9612 0x3ec3fd41c7850e 0x2f064a38bb181ea)) (q (w 0x2f3e06380d30ebd 0x1ba5e8c3711421 0x195c384406f856e 0x2a5c11e81ec97df) (w 0x33fc36f8c069877 0x1ee03d81d498cb 0x2aea037c2b500dd 0x1d145364abb8e8a)))) (q (q (q (w 0x1ce44954d33864a 0x195c33e4d978e8a 0x34f431c8e3a9bbb 0x373c0ea81ee9bdb) (w 0x9dc39d83589bff 0x382e1878e429c07 0x275c384830f1b21 0x185430c86bb1076)) (q (w 0x242c03788ef050e 0xadc4914e1780de 0x266447781df174a 0x1bc48582871c2e) (w 0x1e445c5406f856a 0xb7c37547919456 0x2142375cbed0a56 0x2c6c5cd4851850e))) (q (q (w 0x24fa5cdc2870546 0x387607d8e1781ea 0x50c71bc21b03dd 0x13dc0b089af00fe) (w 0x3ec07a88030562 0x38fe0ca81df1c77 0x1812721c0c31736 0x13141de8d9b9b36)) (q (w 0x180a728c0fb1c8f 0x39444804e538dbe 0x77c037890f16f2 0x30c5cd8e430d66) (w 0x1fac5ac88b49c87 0x6cc45882cd1152 0xa1c63782a316f2 0x394645b88a31542))))) (q (q (q (q (w 0x214272ac0cf1131 0x390c5688e5783be 0x15e4370833f1ca2 0x2242721c06f0186) (w 0x22bc5cd8e59819e 0x159c0618e43120e 0x1cd435f4e438af2 0x243c72ec9111cb7)) (q (w 0x22e272fc06f1736 0x241a730c8a314a2 0x2f067308e5f1782 0x3ec07a80cf0029) (w 0x30c14382a50382 0x398e067887c9cbf 0x390c5e08ad11cbe 0x2f0606185670af2))) (q (q (w 0xbf614382fd1349 0xe7c02786250795 0x37540fa89a10bb6 0x26344ac8b590c06) (w 0xac419b823d1276 0x2c2417581d71796 0xbf41518b1b16f2 0xbae037828718de)) (q (w 0x243a1e5c04b0c09 0x390e489806f1b16 0x1ca40854e5f85d6 0x294417e8b1b134e) (w 0xcdc6b0410b850e 0x220439186d30a96 0x42c48789131222 0x260a085c06f1cbe)))) (q (q (q (w 0xac419b872399e2 0x2e6c1518b0903ae 0xfec01a4881850e 0x228a732c5f91cbf) (w 0x822733c9131a82 0x373c0f9823f0432 0xab4723890100ca 0xa3c401828d0d66)) (q (w 0x1a0641786809c8f 0x399c3578e470e39 0x15a4451833901f6 0x42c4408913120e) (w 0x2952085c55f098a 0x220615881ed0436 0x30c72b8e491c9d 0x33c44e4e49867e))) (q (q (w 0x2b442af8e489caf 0x2f060618bc10216 0x268c724c48f17b9 0x399e03780c314a2) (w 0x71e45b81c71c39 0x1bc72a806f1cce 0x2de443189809ccf 0x1a742f484ab17fa)) (q (w 0x26ac3858e611316 0x2c240eb82b1061e 0xa8c6378a511736 0x30c55081b3050e) (w 0x336c07a80148957 0x2adc59d8e510a56 0x70424786e117ba 0xa1c15182cd1542)))))) (q (q (q (q (q (w 0x2ff42f44e69867e 0x17a634e8e5b1316 0x336c00a80f510f9 0x1d64385830f019e) (w 0x31bc5bc8e690bd2 0x26fc55081c10366 0x20143fb88650956 0x26b43f889b5137a)) (q (w 0x224200ac0c300de 0x17a655b852b0a3a 0x39a644d84351301 0x21f643e8435115d) (w 0x35d444b86770689 0x21f472c8435031a 0xac418783350e1a 0x39a458e8a9703ae))) (q (q (w 0x219425580150bd2 0x1eec4da89bf100a 0x1fe43f889bd0fee 0x399c15182cd135a) (w 0x565e080c3050e 0x1acc1568b791b35 0x2f7472880fb1c7e 0x1bc487848f098a)) (q (w 0x243c72e80150186 0x3522255c06f002a 0x123c2f4c51d031a 0x64436088028cef) (w 0x313c119487d81ea 0xdc43e88a3062a 0x14cc480878900ce 0x11642288c2510de)))) (q (q (q (w 0x16d456685630a1a 0x34c0c68d491b6a 0x1e3c4028865018e 0x26b43fc89bd0fee) (w 0x49447e80c3091e 0x8ce4888b1d121a 0x8ca299c4ed0d85 0x2f0425589070cee)) (q (w 0x2b440378015121e 0x17a44c14015802a 0xac419b89a705d6 0x29441518b0903ae) (w 0x395a119c287091e 0xa1c1198b1b14d6 0x296448842eb8186 0x1c7c6c489108957))) (q (q (w 0x390c483818d0d7e 0x54175890f1226 0x229200ac06f1782 0xa1c1518b9b05e6) (w 0xac422b87d885d7 0xa1c07d84f701ea 0x2c6c0e082eb1cc6 0x30c2bc8aa10546)) (q (w 0x219438545e9850e 0xac44d6830f0fee 0x2c2449581d70d92 0xa1c1518a5105e6) (w 0x221422b82b08cef 0x1ba44d5852b061e 0x115e16682870d92 0x115c0678c7d1109))))) (q (q (q (q (w 0x1fc43fb89bf10ca 0x17a41518677135a 0x1e4a22bc0c3050e 0x228c70d8743064a) (w 0x17a62b38579120e 0x1e4e0d087430f21 0x8dc10bc21718bd 0x285c37486e50576)) (q (w 0x21f6364851d1356 0x21f45e0cb1f1221 0x241c6c3885710ca 0x23ec09285e90f26) (w 0x115e22b890f15a2 0x4941798dcb1259 0x33e0678884984b 0x33c62fc3411609))) (q (q (w 0x30c14382a3184a 0x31f65298912819f 0x33c4878d7591f6 0x56037801508ae) (w 0x29444d18bdd038d 0x22da067c06f091e 0x115e2bc81c79c3a 0x10cc27e84050a61)) (q (w 0x55c0aa84b10e1a 0x5d43c78a0910ca 0x1fc43fb8bdd062a 0x27c44d688b70ff2) (w 0x361e49e848f1c3a 0xcd427b8b091c25 0x169422b8d869b13 0x2e8222bc12500de)))) (q (q (q (w 0x112c08684b1078e 0x1fc440987851412 0x12c4d688b70ff2 0x159c2478e1d0082) (w 0x115c4bf84ef031a 0x33c06e80e3127e 0x1bc00a84c5094e 0x10d428f8a0a819f)) (q (w 0x1a7448b43c7891e 0xa7c61d44358866 0x1b2416d8b7a88af 0x38742048b18922f) (w 0x123c48b89a3050e 0x1026037889900de 0x43c21980391b8d 0x55c258870d0032))) (q (q (w 0x2824432810d02aa 0x1fc43fb87850f1e 0x26b429485170ff2 0x22dc2bc831513e2) (w 0x33c44c817f0812 0x1bc49e8015091e 0x38c101893e819f 0x269414382fd01ba)) (q (w 0xdd2087c06f019e 0x6ec4d188810a56 0xac419b8a55152e 0x1bc143848f03be) (w 0xaa40dd8a6a8407 0x22640bf82870406 0x35045af420380de 0x131425380b701da)))))))) (q (q (q (q (q (q (q (w 0x43c10182fd850e 0x5403780cf134a 0x63428e8dc2819f 0x2f7472888af021f) (w 0x13f421a4203891e 0x55c3ac8c4f0e1a 0x26d4432834502aa 0x1fc43fb87bb0f1e)) (q (w 0x27c44d681750ff2 0x262c4a08b911cc2 0x75c158830f0406 0x6cc1668b09045e) (w 0x294455082a31736 0x1bc14384c518de 0x390408142038e0a 0x75c1588d89047a))) (q (q (w 0xa7c1bac2871612 0x10d606e84c50813 0x1812440c4f71b21 0x22a41bc8a4d0bb6) (w 0xc3c08788af16f2 0x22c466d81dd0096 0x13145ee88810206 0x6ec0d98287091e)) (q (w 0x1adc0eb8a24821f 0xdc43ed836f0562 0x232505c0fb09ee 0x14c43b988130132) (w 0x10cc1b1840507d6 0x12c438684fd0472 0x2194086815502ae 0x1fdc3c2878f1412)))) (q (q (q (w 0x27c44d687f90fe2 0x236247857902ea 0x332c1f6839d18d5 0x181c39a84ed1112) (w 0x2c7435f86c303ea 0xc3c04688b90133 0x336c0ee804b0082 0x43c5058103006e)) (q (w 0x10d457386830376 0x129c10180dd01c6 0xcfc1438015098a 0x43e38280cf024a) (w 0x1022101c10b0465 0x301435b423381ba 0x1f741b8836f0562 0x24ea11cc0fb09ee))) (q (q (w 0x176c3a68a4d16f2 0x7d430386050d12 0x295404c898d0d7e 0x336c0ee804b0082) (w 0x6cc0dd82390206 0x129c1198ae70d06 0x374143848f098a 0x43c101809981c6)) (q (w 0x43e067833f002a 0x1cd45a083d70775 0x1afc36181f50c0e 0x26c26284a70407) (w 0xafc54b8a471796 0xa8c19f82af1676 0x33c0878aa1050e 0x13da04dc2871b22))))) (q (q (q (q (w 0x3644067c2af0f0e 0x3b45b68b5f06c7 0x129c04d8409816e 0x26e0878287098a) (w 0x2a5c5238bcb0405 0x129c1588851057e 0x2a8414382a3098a 0x291c0fa410f83be)) (q (w 0x336c0ee8041057e 0xa1c55082a3021e 0x2dc00480ec821f 0xa8c54b8b3a8407) (w 0x7dc1ec84ec886b 0x2ffa27ec5f90d86 0xac23b9c2b1061e 0xa840dd8787972a))) (q (q (w 0x2c1c06e893f03ba 0x1bc17989a9050e 0x19da428c06f1252 0xa8c1758c250af2) (w 0x194c30342eb850e 0x1fdc432870d0cef 0xc3c4528579135a 0x336c0ee80fb0096)) (q (w 0x2204081493b8fb2 0x131449d8b9519b6 0x40a440c1bb050e 0x26411c8b9519b6) (w 0x8cc57381bb1102 0x38c06e8287098a 0x26c00a885105d6 0x1b245d289a48133)))) (q (q (q (w 0xb3458286e903ae 0x215c5218233850e 0x268c2958b5314ae 0x2b744c4423998fe) (w 0x8cc1008683133a 0x159c42b897f13e6 0x14ac5a989f114ae 0x53c4d289a30d92)) (q (w 0x24fc5af82fd1946 0x131425380b70406 0x1bc49488990472 0x10240874201891e) (w 0x80414384c5094e 0x2c145ca8d18821f 0x80614382a31636 0x3b2119c28718bd))) (q (q (w 0x80405b823316da 0x26c04c84a7021e 0x88471b4099802a 0x159c28e89f08137) (w 0xe40ab410f920e 0x1fe43c2878f021a 0x5d42bc808d135a 0xc1427b86e11146)) (q (w 0xe615f830f067e 0x2d6c11cc15b1c75 0x1c1415582af067e 0x2952175c1250072) (w 0xabc17589130136 0x2b32175c0150132 0x23217ec9ad13fa 0xdc07d88a3062a)))))) (q (q (q (q (q (w 0x272411f8dce811b 0x1b8404688030813 0x26400a83050412 0xa341478125067e) (w 0xbac158809b10a3 0x228c71f810e9103 0xab4177891117ba 0x54247888103ae)) (q (w 0x2964182410f8132 0x243c158828d0136 0x362c483409b80de 0xbbc48889f10a3a) (w 0x42c489809b03ae 0x243c00a82eb021e 0x43e19f806f0132 0x33e05b80cf01e1))) (q (q (w 0x129c0678b5b0071 0x3c201cc705067e 0x2144067c21b1ad6 0x49425380390562) (w 0x5404c810f016e 0x33c52a403983be 0x77c05b84a70136 0x26408780391226)) (q (w 0x8e44514039867e 0x26e155848f17ba 0x5ec6f782550689 0x301c2988a311212) (w 0x195432b869d09f6 0x1c2c62784050ca6 0x26d443284b10e1a 0x1fc43fb87bb1412)))) (q (q (q (w 0x15e44f889ad0ff2 0x2c7448688fd091e 0x33e037890f1222 0x56c401807f0285) (w 0x3ec07a84f702c2 0xc3c04d80cf1146 0xe40928099002a 0x6f46588d9a80ff)) (q (w 0x26e40184090412 0x13145ee88a301f6 0xa3414786b3091e 0x33c046809a819f) (w 0xac4359828f051a 0x26400a84c500fe 0x1c7c4fc407f824a 0x362c483851d1222))) (q (q (w 0x42c48989f10a1a 0x264487801500fe 0xe60ef803900de 0x13dc07881bd14bd) (w 0x2f7406788a30562 0x1fe253848f016e 0x3c4276802f1961 0x1b0c35f8735011b)) (q (w 0x1314253807f1222 0x2dc0378099121e 0x362c046407f8072 0x1fc48980b70d86) (w 0x26448784c5094e 0xe60ef803900de 0x241a03fcde503e9 0xf1c48b808d9cba))))) (q (q (q (q (w 0x3ec723409b891e 0x242419c812f0562 0x1bb42b486251146 0x295c403885719ca) (w 0x147c5c28b531412 0x243438f89071222 0x322c0ef86bf1b16 0xe4441809b1226)) (q (w 0x2644878015091e 0x215c43e403980de 0x12bc3f18a5713ae 0x17a44838bc10a3a) (w 0x123c0928d750f26 0x159c6aa409b91f6 0x243c35f8743120e 0x220c63e88fb00de))) (q (q (w 0x243c01c88fb0136 0x5603780150132 0x2a2c0f980b71491 0xe60eb81c318de) (w 0x2660e183750d05 0x2a2a04dc84f0d7d 0x2dc04c80ed03be 0x2a5a04cc09b18de)) (q (w 0x26244aa86830072 0x6fc59040399346 0x33e03389fa8137 0x93412b8a1303e9) (w 0x43e32f86028217 0x7d211cc5391095 0x330a156c26103b2 0x212a175c6d50b1a)))) (q (q (q (w 0xbac27843758b1a 0x268c18088d90e72 0x199434b42eb832a 0x2a5c37c8261080b) (w 0x95421981108813 0xd140ab81550e1a 0x1fdc3dd878f10ca 0x5bc2bc89ad0ff2)) (q (w 0x9560c5887682df 0x2552219ca1312a9 0x1ce469e44f19582 0x14c631c85f289f7) (w 0x8222f4c6470411 0xfc42d146f99642 0x213e1d989b08b47 0x2a5c66a8bb70df1))) (q (q (w 0x1be60f981f70476 0x2b72428c19d06ad 0x341c2f9487d9602 0x1be60e186f89103) (w 0x23660ed825f03dd 0x341a49dcc691bb9 0x26c62fa85f30062 0xf824fcc05f17c1)) (q (w 0x332c68683ed073a 0x185c1d98607047e 0x33324fec05f03c2 0x822505cce707ae) (w 0xa8c15482890376 0x352252fcb09144b 0x27f43fd4a6b82ee 0x1fee18089a9146a))))))) (q (q (q (q (q (q (w 0x26a451a89fd0fb1 0x32d458f8b1d110a 0x2c0652c84a70a3e 0xdaa590c62b1bd1) (w 0x1f625a0c2bd11c6 0x2c7c65a8885146a 0x15240094b538a3e 0x21042564b7b8a72)) (q (w 0x295c34e8b389083 0x2ce631284ad1082 0x3722535c56914d5 0x23ea5c8c2e30f92) (w 0x38ca5cdc88305f6 0x2314104884b0cca 0x1c0c36b86d50c7e 0x1ce423c8a6f0dfe))) (q (q (w 0xbae2a582ea94df 0xe625d0c6611095 0x6843c84bc1838a 0x30160ee893e97c3) (w 0x26c2204c4690811 0x152411c4c258bbe 0x18ec1c485f88473 0x317e2ef85309877)) (q (w 0x43a420c3791081 0x208a634c20915da 0x52661c5370a8e 0x3241b44cd58566) (w 0x12c42f28e270746 0x1f9c40c87e50996 0x21344298855137a 0xde454a8b8f036e)))) (q (q (q (w 0x123c3128b3d0a4e 0x389c1d183a4836f 0x26f452b882b0996 0x36440a881d136a) (w 0x1a7425985e50192 0xde459e8527036e 0x19b2064c625091e 0x284468486030756)) (q (w 0x199c1dd40d983be 0x7141c885f8836f 0xe961d18dc686d3 0x7141c88e5f06d1) (w 0x2a560ef8d9a903b 0x2cf667f804b09f1 0xdb2450c5691141 0x19461f4ce58096))) (q (q (w 0x3d45644d07838a 0x194c0ef8d709593 0x5840a34d41861e 0x14341668b0b9616) (w 0x123c1bc8b390192 0xa3451340c9802a 0x35c60ef82b11ad6 0x35c406484f91311)) (q (w 0x131407d83251c3a 0xef43a2899d127a 0x1b2459f88990342 0x1bc00a8731134a) (w 0x2cfe32a8a308193 0x2ffc3838c4f0632 0x14544df886515c6 0x27c43f887f70a4e))))) (q (q (q (q (w 0x1b2406a8579135a 0x2dd40eb8dce9ae3 0x14345858d7586a6 0x18943758afd1132) (w 0x1944ce881d1312 0x28b40a4481d9c3a 0x2dd26c3c26906a6 0x370e6b5835703ae)) (q (w 0x8e40b3844107bd 0x28b42dc85c50b82 0x370c13483531b0e 0x207407780310052) (w 0x129c1928e1d00ca 0x1b2406a87450526 0x3244aa8731134a 0x26946b888b713e6))) (q (q (w 0x24a43a28731133a 0x54037848f127a 0x189425940c999aa 0x366c4908abd0bb6) (w 0x131407d8b0309f2 0x229406a83bd091e 0x249c394892d1ae2 0x335400a89150e7e)) (q (w 0x2de448c42398e86 0x335406487430472 0x1bc361897e8193 0x131425383bd09da) (w 0xd5c0148d868473 0x1434259cd751616 0x1bac57e88910b52 0x16a64578bb1064a)))) (q (q (q (w 0x188c312836912f1 0x25344578bb10b52 0x25f43648d710472 0x302439587411306) (w 0x3244bf8935123e 0x54149806f091e 0x279c4d140c999aa 0x32666a806f0192)) (q (w 0x1ba44d582cd1845 0x1fc43fb89bf10ca 0x35244d6827702d2 0x1c1436485670e8e) (w 0x147449485a5091e 0xde459c42399346 0x123c67f89890b53 0x235c44c45c180de))) (q (q (w 0x1ca64d182cd05be 0x188c31283691311 0x17044aa87290dda 0x26f442b84cb073e) (w 0x22dc3f18a571c3a 0x123c06a8a6b095e 0x26744d1851d0b4a 0xa642f345c180de)) (q (w 0x269439785c08533 0x24a400a80c90472 0x24fa11cc06f19aa 0x3544f845c1851e) (w 0x147400a892d0ace 0x1ca60648cd51256 0xef42d484f91241 0x30d22d4c48f098a)))))) (q (q (q (q (q (w 0x20760328b3906e6 0x24841b483911c45 0x16a448c8065103a 0x249c07d80f50fb2) (w 0x1fa43f282390e4e 0x3354495851d095e 0x132c1cf848f0192 0x22943f189bd0e52)) (q (w 0x12bc504880710c6 0x147400a848f01aa 0xda666a80c91256 0x1b246c9867315f9) (w 0x201c2d6851d091e 0x12bc3f18a0913ae 0x331a2d4c51d091e 0x2e4460a83c90076))) (q (q (w 0x28242478bfd1316 0xef43fa87cf0fe2 0x1b44700472988b2 0x1c1c1088c6d0c6e) (w 0x194c28d8dc10cf6 0x21942f0812f1bee 0x1fdc39487e5100a 0x11642b387f5137a)) (q (w 0x18de2b389f08423 0x1ca606a851d1342 0x16da2d4c5670b51 0x13f23e7c18b08be) (w 0x1a844c6829d0366 0x1bb437486230c4a 0x65c6178357059a 0x22ec3e7887b04ea)))) (q (q (q (w 0x215c43187290b52 0x282452b876d100e 0x129c28e84af0fda 0x3542d2848f098a) (w 0x64c25987da89fb 0x12ce07d832501ea 0x2cc2f0807b03ed 0x21e43e08275033a)) (q (w 0x13c00c844b08a2 0x5dc08685b5159a 0x12c425988b916be 0x1e1450488051136) (w 0x143428f851b0a1e 0x1fe43f889bd0422 0x123c26289ad13e2 0x267c4a080d50526))) (q (q (w 0x1d0427e8a030ace 0x5411c83690e56 0x1ee064806f19aa 0x2ad428f8181157d) (w 0x289c1a681fc8193 0x8e615989288423 0x34d21b4c01500de 0x12ce55d889901ae)) (q (w 0x12ca27ec4691bc9 0x269472688b70af2 0xa346d244b380de 0x2df44d28e450616) (w 0x28ac44c82cd01ae 0x35e4d1829317c2 0x12ca394c19b1c99 0x27c429588990342))))) (q (q (q (q (w 0x269439488b70af2 0x2c9a259c0d500de 0x21dc295872980b2 0x5a40d081a31132) (w 0x1bc24784b31b32 0x194c0b144b381aa 0x159c6c986e50b5a 0x96c43b41638d92)) (q (w 0x1e147268169032e 0x123c06a84af0fda 0x54259897f0a3a 0xf142d7425b80de) (w 0x15a40bb89b9164e 0x26f4403825b116e 0x147425787e31412 0x1bc24784b312fe))) (q (q (w 0x393212dc01501aa 0x1b2437588990342 0xf162478623134a 0x1fdc43288ff0e1d) (w 0xf1445b8579135a 0x1b2437588990342 0x188c13b848f134a 0x1b1c2af8e34878b)) (q (w 0x226429586eb13e2 0x188c1e28d990342 0x123c71986710ca6 0x4121e2c27701aa) (w 0x7dc2d782210abe 0xd64086804f013e 0x226443b82df14e2 0x39340b48193032e)))) (q (q (q (w 0x1fb43c68785065a 0x295c42b8163134a 0x1f8c4eb8a09100e 0x147424780d5095e) (w 0x9dc4d183c512fe 0xe7c0278ca8813f 0x5dc4dc8b270b5e 0x201c04f88b70ad2)) (q (w 0x12bc3f18a09137a 0xf144bf84ef0a3a 0x1314253825b12aa 0x1bc4d1807b091e) (w 0x27e00a80d506d2 0x54247819b01ad 0x416037836900f6 0x27c206bc48f01ad))) (q (q (w 0x1cc08983eb0aee 0x15409981310ebe 0x2c9c3c680b500a2 0x2fb429582df0fda) (w 0x6840d1889910ee 0x41445b80d702d2 0x268c49e807b091e 0x5406a836900de)) (q (w 0x9d40cb831281af 0x218c3e788b710ee 0x14742578a09100e 0x27c4ce80d712fe) (w 0x54247836901aa 0x27e03789a300f6 0x1afa06bc2b31259 0x24aa03dc09f00f6))))))))) (q (q (q (q (q (q (q (q (w 0xcc4523409f8566 0x4c61668b8e820b 0x77c50883d703e9 0x96e1cf867682c7) (w 0x19ea189c0930161 0x97c10443698f9a 0x159c4bf43c584d6 0x1b844948a030e7a)) (q (w 0x1bc03d82b30967 0x1cf411c4577802a 0x54037807b12fe 0x284c0c5810c8b5f) (w 0x8440fa4677809e 0x19dc49481df0e1f 0x2824258837912aa 0x1fe43c2848f0fe2))) (q (q (w 0x16bc2bb8cd5135a 0x1f36037801501aa 0x21dc45b82750ea9 0x1fa60b4818b02ee) (w 0x6422c84510f81 0x1fa400cc10d0b6a 0x1e1450488050962 0x143c3fc87f1137a)) (q (w 0x27c44ce89ad0a36 0xacc494873b05f6 0x32444c80d5127a 0x16bc3e68451891e) (w 0x1bc03d80150aee 0x14dc2a3884a8aef 0x159c63989a48b5f 0xde46ac84b08f83)))) (q (q (q (w 0x1aac29847cd891e 0x4ac33c47ed89f6 0x19e62af87c08257 0x157c2bc8c471349) (w 0x26741a886708f83 0x179c31186290e06 0x1e6c0da829d0d4a 0x54c18b8319024e)) (q (w 0x25541f5808b02ae 0x15402c875f0eba 0x2d44da810d00a2 0x1fc43c2878f0eda) (w 0x26b429485170ff2 0x35449e848f13e2 0x21dc4cb8899002a 0x15dc5a681690d0e))) (q (q (w 0x24a420d88b70f82 0x22e037807b19aa 0x169c38b866917d5 0x22c4d286d3064e) (w 0x33544948b4d098a 0x22e03d806f0aee 0x14402a80590709 0x2d4504810d0962)) (q (w 0x14a43fc87f10f0a 0x35424789f1135a 0x24f400a808b00a3 0x1a1c43b89971132) (w 0x1f042bb8b4d02d2 0x3354494841b116e 0x1f046c6806f00f6 0x35403d841b116e))))) (q (q (q (q (w 0x1bc66a8929002a 0x22da02ac06f12fe 0x2faa045c5690cf2 0x2e541ac40b58cbe) (w 0x6d613b8641024f 0xe165a686d30b4d 0x14344ce81b50e05 0x67443b89f105fa)) (q (w 0x22c5a6816905f6 0x169c6aa88988b4f 0x154045c0d50116 0x1bc2bb8cd51252) (w 0x279a02ac07b002a 0x15403d86e119aa 0x159c66a89f48aef 0x15dc03d86e100aa))) (q (q (w 0x18a61878c308b4f 0x129c33cc3bd0a65 0xbc36046a5898a 0x3ec07a8c3f0fb2) (w 0x5dc43888a500ce 0x22142da81690316 0x1cd435289190192 0x1f8c257850d100a)) (q (w 0x35402a87371aae 0x169c2bb8015091e 0x2e7a360c07b19aa 0x27245af86d7065e) (w 0x332c0ea82ef0412 0x30fc0fa826b04be 0x17841f083f70756 0x43400c8871009e)))) (q (q (q (w 0x1b0422585ab08be 0x221448a8293098a 0x1cd435289190192 0x12c41b988050efa) (w 0x1f8c257850f0a36 0x335439989271aae 0x1ec39b871f0b4e 0x5424780d500aa)) (q (w 0x2de44a940198aee 0x1afa03dcb1d12fa 0x20bc2da432f8032 0x154c3db45778cf6) (w 0x16ae52c889c8b4f 0x66c1b08aff06b5 0xcbe197801e8d83 0xc8238fc23d147d))) (q (q (w 0x1d7e38c875d90da 0x30723dbc2fb13dd 0x1fd636987170886 0x14344328e150dfd) (w 0x20764d689f10fee 0xcbe1978b1f1245 0x822417c65d0c0d 0x1904190486d8cd6)) (q (w 0x249436a86fe91af 0x8fc0b145a78b4e 0x5640a548ff98ca 0x32c4017802b029a) (w 0x7d24a6c0f50fb2 0x52c438804f014e 0x2f4566810d028e 0x22940818177016e)))))) (q (q (q (q (q (w 0x2f5c59240a7929a 0xb3405341478506 0x17842f1848b053a 0x23fc09740a78526) (w 0x51c05389210bbe 0x282440288650962 0x1fdc28687850eda 0x27c43fc87f1137a)) (q (w 0x1b0c58184ed135a 0x324493888511be 0x131425386bf0e66 0x2c7c2d2832f091e) (w 0x29e06a85670e0a 0x21c452f80671181 0x30c0b48b230896 0x27c46a485ad0f9e))) (q (q (w 0x249c24785e11602 0x26b44de8805163a 0x129455640c98ace 0x19b410483f50dae) (w 0x2b9c2ef812f0392 0xcbe1438d09152e 0x3245808a6b1149 0x32646f848f0bc2)) (q (w 0x90c5358b6d16a5 0x2f2c36f88a5152e 0x324490812f065e 0x129c36184ed050e) (w 0x1c142d2848f098a 0x2c7c05388fb163a 0x29c4fa86be814f 0x279435f40a78dc2)))) (q (q (q (w 0x2ca2053c0a70193 0x73a121c88315a2 0x197434c432f8442 0xe6417c8c42894b) (w 0x17c42f9803319ea 0x17d22f1c5df0c72 0x23d2460c5f11c7a 0x235c34948ff969a)) (q (w 0x235e5ef865b118e 0x25364c4860d1339 0x265e1c881cd0be9 0x7341cccc430731) (w 0x1e8c0e189b093cb 0x9741ac47a38bbe 0x28ae14782b093cf 0x119434d4a2d972a))) (q (q (w 0x1b5413883891626 0x7d2538c5f30be2 0x1aac5384abf944e 0x29c631c8bad15de) (w 0x230257fc8d711f1 0x44009800d06d6 0x1d7460e87f50a02 0x23e44f78a210832)) (q (w 0x230657f8d4f0bbe 0x2fac510c6691aa1 0x2bfc6a788f90eba 0x19a430148c19182) (w 0x123c2b38d489603 0x2c4e0e18c5e9617 0x2792592c25d18c9 0x178c2f985f105ea))))) (q (q (q (q (w 0x23cc47685df0c72 0x7141cc85f08bc7 0xe662ef85310c72 0x1c2298c8070b59) (w 0x15b2038c13300e6 0x394c302456d847e 0xac418e8abe93cb 0x43408180bf009e)) (q (w 0x1fe42f087850916 0x226443b89ad00a2 0x68436081a30af2 0x77c4bf816913e6) (w 0x24f4262808b169a 0x2ca606a8293014e 0x23d459483851349 0x2ca60538955098a))) (q (q (w 0xa1c0ef8a9f0f0d 0x243c5a9c8f51673 0x2882594c0a71652 0x28865f582f90642) (w 0x2afc6e78a2d1491 0xba447a8aed144e 0x29c4aa8b2905f2 0x2ca63268700945b)) (q (w 0x3540ef86770e1d 0x1fe43c2873d12fe 0x19de24788f50992 0x23d433b8b39121d) (w 0x255451680a70966 0x2a7c5ca4677814e 0x9dc516c3590e1f 0x2e4623c8e2096fb)))) (q (q (q (w 0x41c6a481b50359 0x123c06a8c1111ba 0x6d40d68cf8973f 0x243413b836102d2) (w 0x123c5cf82b511ba 0x2e7e020806a835b 0x2eb634381f51b9e 0x241c13b81b50ce1)) (q (w 0xad446e8901121a 0x2df400f41ad835a 0x2df459c88f296fb 0xc8c4f341ad835a) (w 0x220a5becc4b18ca 0x194c40e4bed833a 0x1bc15a89cd180e 0x19bc382801f16fa))) (q (q (w 0x4ea40ec06f0c16 0xa1c4cb8a19172a 0x239447685df18fe 0x207450ccb390277) (w 0x6b60d6806f0c16 0x207615a88d71225 0x235e4c68a7112b1 0x2bfc13b8a2d1039)) (q (w 0x28b61c289a0903b 0x2076262881d11e6 0x1314460838506fd 0x2f9450e437f80de) (w 0x13141bf813b070a 0x1bc40e860b0cde 0x171c45741ad835a 0xd64381869b064a))))))) (q (q (q (q (q (q (w 0x7c13b81b5172e 0xdfe0d685670af2 0x23cc4be86c11169 0x6b42b3857906fe) (w 0x25e420d88b086ff 0x228c0cd8906903b 0x15e400f8b4d056a 0x2072460c1ad0ace)) (q (w 0x182c460813b0d06 0x159c2bc806f06fe 0x383c47c413b835a 0x4ec0d6855f0dc2) (w 0x19c4391437f8cee 0xe140da832512b2 0x182c51682771436 0x4ec0d6806f098a))) (q (q (w 0xd620d6c37f0cee 0x286c1c28a1d164a 0xe1446b89a08e47 0xc8c632898c903b) (w 0x20743378723070a 0x4ec03784c5035a 0x37fa09dc37f0cee 0x147c67c41ad83ae)) (q (w 0x10471882b086ff 0x2e540eb8dcf03ea 0x2fac00f8a27056a 0x4ec17a82e905f2) (w 0x28ac1b6413b8cee 0x33fc0ef83230766 0x24044e68d0718ca 0x19dc00f806f056a)))) (q (q (q (w 0x1c8e09d87250e76 0x1bc2f08b391a9d 0x1c8c09d873b0cee 0x25fa09dc7231432) (w 0x9dc04581df175a 0x1541de860d133a 0x1f0402846779322 0x5a44f9889910ee)) (q (w 0x25fc5a68be10d0e 0x243c47a86770116 0x14609d80a7127a 0x9dc1cc80b50d25) (w 0x1b84600890d13c6 0x22e30785e3056a 0x129c028806f0c22 0x1142028c13b077a))) (q (q (w 0x25fc47a80550c1a 0x264448784b3133a 0x1cf439d813b014e 0x19ac03f405580a2) (w 0x319460381df0ada 0x253c47985df1422 0x1cec02a806f0c22 0x4ec1de84c500a2)) (q (w 0x2bbc13840518e0a 0x29c5a9805080ab 0x129c59c85e280ff 0x1bc3078611077a) (w 0x253c3d188f2816b 0x1bc30880b50e76 0x129c02882f500fe 0xe12028c13b077a))))) (q (q (q (q (w 0x269426288f51442 0x14405386e11406 0x1844644808a80ff 0x1b84028807f00de) (w 0x22e253813b077a 0x1e8c4c688cb130d 0x32242f1808b05ea 0x1fc03786110c1e)) (q (w 0x129c09d83bd00a2 0xeac41740518dc2 0x29c0dc892880ff 0x2bb4580408b80a2) (w 0x119425240b58412 0x11c431f869a8277 0x1b5c462813b124a 0x80c1fc413b8daa))) (q (q (w 0x2c6449285a7016e 0x2c0c1438a4300fe 0x237c09d8945094e 0x1bc30789190116) (w 0x4ee02880a71252 0x1a64101c3d519cd 0xbfc32f82611baa 0x22c09d8a9705da)) (q (w 0x1bc307891911be 0x4ee02880a71252 0x18e446f81c31af9 0x22c028813b1242) (w 0x76c2b681ee8277 0x24840e18683152e 0x4ec493860b11be 0x144494806f0116)))) (q (q (q (w 0x17c427413b814e 0x290c58c80b70fb2 0x131425384ef050e 0x80c34a439991be) (w 0xbfc32f82611baa 0xe6454b82ed0dea 0x1ce446f808b014e 0x80e02889190276)) (q (w 0x32d40618b2306fd 0x70c5738c6f0602 0x237c045848f0406 0x32241bd856700a2) (w 0x80e370813b0cde 0x80c3078b131241 0x22c053892900de 0x1a0a101c05111be))) (q (q (w 0x70c2ef85f30dea 0x80c493860b1242 0x1bc09d808b11be 0x14605380511252) (w 0x1c0c045c6410411 0x1bfc35586d7195a 0x4ee32e8776814f 0x2c52101c3330675)) (q (w 0xcce2258623073e 0x1aac36b8cad0411 0xdee23380aa8677 0x17a21bfc657167d) (w 0x154c37d43998dae 0x4bc48443d58c8a 0x104442e44518ca6 0x1bfc1cc8702894b)))))) (q (q (q (q (q (w 0x129437d42ef85de 0x12964eb8c868733 0x154c239807d083d 0x2dba259c6450712) (w 0x13646d745a789be 0x17a630687948bc7 0x31aa084c7390211 0x1ce45c8467780ce)) (q (w 0x1dde1b38a908e47 0x187a3cac4951b59 0x68455d461f86ca 0x1f063978d988f47) (w 0x204a248c56f0921 0xd946f3481382f6 0xb9663f82e4903b 0x37e2417c6131641))) (q (q (w 0x1cec0da48c18c26 0x1c8e3918848836b 0xe12424c32d194d 0x1ce420443858e4a) (w 0x232e3068cdc8813 0x19323d3cc870f4d 0x10541cd83d9055a 0x7441448209097a)) (q (w 0x17bc1848009044a 0x1abc38086b50982 0x39c15485510546 0x1cd45aa41d18602) (w 0x17be39788488613 0x2126180854b183d 0x244a46bca970e01 0x25160288a590566)))) (q (q (q (w 0x1bfc38186d70115 0x25e633286988117 0x19ac66549e388ca 0xac414689c90412) (w 0x32c46e781bd09ee 0x14250cc1df1762 0xa345eb4a1d8566 0x97c33a82090e1a)) (q (w 0x21940fa85b504d6 0x26f43fb8067100a 0x77c17e89ad10de 0x243448580150ace) (w 0x24040c68b1d04bf 0x14472d8a1d120e 0x40a17ec945003e 0x2ac45578d8913fa))) (q (q (w 0x13dc0dd8c3e9457 0x33e45938cf1009e 0xac451585ab0a3e 0xa1c0c685e103be) (w 0x256458e89830132 0x123c26284a70dc2 0x2660288e5b14b2 0x225c18086831455)) (q (w 0x77c1588d490a3e 0x13142538b1d050e 0x16ae2b38a59091e 0x321c38686750029) (w 0x1fdc40288650b6a 0xac418789ad137a 0x159c149828703be 0x1bd41ec85f88ceb))))) (q (q (q (q (w 0x1bd634186f90386 0x1440c686750b55 0x4ac117816e8b57 0x14a405b878f086a) (w 0x26b44f881030ff2 0xac42bc831513fa 0x77c4578b5f1122 0x1ec37a8a190ff6)) (q (w 0x25ec58e82870d86 0x14cc2d589350d7e 0xcfc26284a70132 0xbf40288e5b14b2) (w 0x396c276407b803e 0xef426284a70d86 0x2c74486407b80f6 0x5be2c283748133))) (q (q (w 0x1ec17eca1d121d 0x2924427893e86eb 0xc0452889a9146a 0xe42f083c71132) (w 0xdd425386e1077a 0x161603d805111ea 0x26240e18c2518dd 0x159c25389550f9a)) (q (w 0x16141ba807b134a 0x13144bf84ef11ea 0x161603d89a5094e 0x23d2175c6e105d5) (w 0x229c54b45ab80f6 0x14343fc8a6f0f0a 0x1ec24789f10992 0x1bd62c285ab06ea)))) (q (q (q (w 0x5fc45b82eb1131 0x373c70e42eb82ea 0x1fee54b81d704c2 0x22dc2d580fb1706) (w 0x131417586f50af2 0x1ec4d28051094e 0x2c62175c58506ea 0x15e445b8e1d0ff6)) (q (w 0xa1c03d89a50f9a 0xbac4aa88f506ea 0x10242d742eb80f6 0x16ac0e186830fda) (w 0x1ec1ba82eb1312 0xb5c1bf42eb8b0a 0x21941a2870d059e 0x1fdc29485170f76))) (q (q (w 0x123c26489f10ff2 0x2a5c0e08bb6859f 0x22dc68480d91c3a 0x22640bf82cf0af2) (w 0x42c158830f1456 0x129c26285ab03be 0x2694028893d1322 0xbac4ce8375050e)) (q (w 0x23d206cc5e100f6 0x3644aa860d002a 0x26741ba82931322 0x23d206cc07b05d6) (w 0xdd437083bd0072 0x31ba01cc07b01b2 0x177c47a81c31362 0x3644c48375094e)))))))) (q (q (q (q (q (q (w 0x3201cc07b0072 0x384a03dc46f08c6 0xac419b8a55152e 0xdd401c828703be) (w 0x24c1bd40398b56 0x42e46085e481b3 0x7c06a818d04bd 0x1afc01c873300a2)) (q (w 0x129c2628533128a 0x97e72d80391812 0xb3e0618a51162d 0x294472c818d0ce9) (w 0x97c02880390186 0x393c58e82cf003e 0x396c12f8a590072 0x3952167c2fd04bf))) (q (q (w 0x97c01c80c314a2 0x23140eb81f48073 0x97e52182ed152e 0x289201cc039059d) (w 0x183c47642cf952e 0xecc1b642d791ca 0x231c4988a5485d7 0x81405a42ed8e42)) (q (w 0x159c6a342fd918a 0xe415b8050866f 0x14607d87dc8073 0xdd654b8c370411) (w 0x197c6738de51ba9 0x341b8437b840e 0x1bfa1bfc0110026 0xdb45e844098d56)))) (q (q (q (w 0x1acc14680b48a2f 0x2d60ef8a550562 0x1e9a294c24918c9 0x1b5442e4585991e) (w 0x16be23585d08b57 0x290233ac6810b69 0x1fd2340c0df093a 0x15a441a46f5864e)) (q (w 0x1eba3e6c55f0ace 0x28844f747af8aa2 0x1fee32f86988fdb 0xe5c2ff802f0985) (w 0x2fac1a887fa906b 0x150c23c88c3014e 0x5bc2e9484f8e7a 0x1cf44f988b7171a))) (q (q (w 0x28fa0b7c92912fe 0x21da453c35d04c6 0x5bc2ec817308f6 0x25fc39e854309ca) (w 0x16d20b7c1691252 0x10b46f845d991a2 0x230e2728ca09183 0x231603b80e50299)) (q (w 0x46c0af8db10155 0x23462ef8a7e82bf 0x1c7e1ad871f06c1 0x239654a804b1421) (w 0x7bc6e7822503a9 0x14ec2a6884a91db 0x24d611e82089263 0x26f44eb865311a5))))) (q (q (q (q (w 0x16d41cf88050c0e 0x1f624a2c56715d2 0x3ec07a84f71b06 0x5dc0c588a510e2) (w 0x116435982b1128a 0x249c4f58a0311ca 0x2c7436186bf1502 0x1b8426289291236)) (q (w 0x25124d4c1df0072 0x2964194891308b2 0xacc48780990d86 0x77c01c89a9031a) (w 0x241c159891e9353 0x286600f89a913fb 0xa3c508826705d5 0x243a175c6b30d6a))) (q (q (w 0x286650c8e5b0472 0x38741468a271b9d 0x28760ef83250562 0x28ae13b81b50d35) (w 0x255443b8a130f65 0x28ac4ce845908be 0xe144d289450896 0x1ece58f81df098a)) (q (w 0x6b4033805b09f1 0x2fac1a881a7157e 0x1ecc17d82f905d2 0x28744bf81df169a) (w 0x10ca27cc4c5163e 0x25140fa845908be 0x1cec5018211133a 0x77c19f86e109f2)))) (q (q (q (w 0x5dc219cb1f12fe 0x2c7c4bf8a1d116e 0xbe40d68bea89f3 0x213c0538277167a) (w 0x1b7a053c73d0a86 0x1abc3018a111796 0x6b60ef86ff0812 0xac46e780410b81)) (q (w 0xba41a48351157e 0x1fb40ef80a7035a 0x2c7c39e8b4d0a86 0x131458f896509f2) (w 0x13e600f8a190072 0x17fa2e0c2b70371 0x13e23d9c5df038a 0x194c6ca4a198b82))) (q (q (w 0xcdc50ec69f0e0e 0xcde4eb89bd0ace 0x145c27b81bd187d 0x301a515c0fb01ea) (w 0x6540af45298a52 0x17a43eb415f80ee 0x28b62648933092a 0x28d64de856705c6)) (q (w 0x38c251fc40d0735 0x2afc1588dcf0082 0x6b4174834906a2 0x240c2a180a70fda) (w 0x131439e8b4d056a 0xe12528c1df0072 0x189c5394a6f9442 0x38c2313c9cd1a7e)))))) (q (q (q (w 0x1ecc5ca82b10096 0x77c2ef8cff0136 0x1aec0ef86269523 0xcdc3be883b1522) (w 0xad448189071226 0x77c50c8a5114de 0x13e400f8039098a 0x1d642bc8d4a89f3)) (q (w 0xbac1a482b08c4f 0x13220d6c1ad169a 0x1d664de89d7143a 0x150c42784e50359) (w 0x200a0d6c1df0e7a 0x37c53e484f81be 0x287606f893e9433 0x1302189c0670625))) (q (w 0x1aac3568a1107a2 0x168e1f685a287a3 0xe4c008801306d5 0xad411c4393872e) (w 0x29460ef83368473 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,56826646987983072070380302455825514500),(2,279805884528888644087987830792),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,6235476935654773530676),(12,9482387620504831451221),(13,107598235323386771133341701),(15,168),(28,16979255381),(33,15167725703),(36,107599010140684363213062180),(40,1144001726325489790),(42,77380587593330981445533873),(55,66527433515093),(56,3166850113202627106908418604445470220431294481),(58,16711868617),(60,3579091739248268337184),(61,1013429776953188485),(63,132505044328614),(65,544755581855044992760196268165),(69,9445872508950931800238),(70,1121495271584038964),(76,1139547607002906676),(77,1139536614974136489),(78,12953469103),(79,138551351017525),(80,563003285842878496),(83,626470505961032921107230261417),(90,17114169513),(92,9445872497404247711892),(100,139104931807296),(103,1085478022457639057),(107,139650862661685),(108,62569327476838052316414088),(119,116560313417877),(121,8412688192242479177875),(130,140200551784613),(132,1139543211977056432),(133,484580867950477526198262923973449409314862),(135,132506319184038),(136,2150128559605231334346751075393563),(145,119859250970779),(147,1153027620096835756),(148,1085493419445690537),(149,86441664509200697687007261),(151,136905171443809),(152,14020376745076497195109),(154,837758051981418645),(157,132506319446217),(159,66800826099900788803485832),(163,1720466325644230707),(168,1135032458544029763),(174,38387896215219308503482400),(175,68007944125088694094856325),(177,1017932826287669417),(178,137454323122354),(183,626472621138436791010299740193),(214,76776124611457277264142505),(215,12618726008121685893205),(216,131957302001805),(218,9335137999112310849705),(219,9408915955563980447878),(220,105565196853312),(227,136348301197342),(229,1062975419295572101),(232,139102516584605),(233,12544240884268099248157),(241,7121298999747663880337),(252,140204444623074),(254,12752216230),(255,136903627440212),(256,106115020169364),(257,140200551743647),(258,77380144857956366622785709),(260,12483674284),(262,114861087508177387602190381),(263,6493997095854940471429),(264,1157531218985951398),(266,7383678546518012172228435154403396),(267,269902967459890680502558244892),(277,8744747577974843482260),(280,10551960975468025610271),(281,106115557138601),(284,16644571189),(289,102765336197724889177276468),(297,1248986025796747394734326425294449235749904430),(298,1116971880478941217),(301,11140980807),(303,9335137968324374331528),(307,990910679573217413),(312,132504104681649),(313,9445872508950126370961),(318,1148557007496159389),(322,9445872482560639369390),(332,107598382910851810972835861),(342,1085463728806232199),(348,77380661434330680401559725),(350,1031432078955454612),(359,1139510223205376148),(362,14020088505352482988085),(363,1026930677478531177),(369,15237582624165011775561),(370,9334867745748991246400),(373,8117540287063193444521),(374,140204713058473),(375,9445872502353861918877),(382,5192928280801425472364564314538153),(385,14093884491595489370191),(387,1135012671898681500),(388,139104932864213),(390,1062975419295539333),(392,14905541226988472623148),(393,515045625670267095502954946705),(399,106115691282591),(400,140200686117036),(404,8006697641899207491636),(405,16712081601),(407,851279296895164548),(409,586846752337617685906125824068),(411,1860077914092740695),(413,139105067212972),(416,106114818891945),(417,7708226811039982178460666096820289),(419,8449622216635707965641),(433,6973670993515286536325),(436,12138466567739165966416),(437,108311694327940),(438,109411205955716),(439,116008275722372),(440,124804368744580),(442,9445872497403442348204),(445,72845676766096441610698921),(447,124809201172684),(449,7708117872316008457067274237943812),(450,9408979005958293782697),(453,7969930301278451204229),(457,1031444175731146949),(460,77380587633869427754893521),(461,1026932878649892996),(462,1026937276964839556),(466,17614096576439607659686152916426702852),(467,1468220762757849094),(472,8043748802220925706372),(477,963883583378350214),(482,102266461036689),(483,38386973832974677137661972),(485,15167963271),(488,75868212725608643533545620),(490,9445872513899338244253),(500,115461603283139935385428062),(501,15053020595190753755202),(503,112709740839044),(505,113809252466820),(507,136902553690209),(508,120406322233476),(509,138554573168781),(512,113945870734198511432958029),(514,77380144848943670346776751),(515,106696891090933873868808286),(516,1153060608063275196),(517,557139516457718226752334266516),(525,1139534413736255647),(530,76472859994752160069222430),(535,1031445275377049801),(537,626465366845554791634340339744),(538,58035486812987758201766036),(548,1085485721589112977),(552,9187289257669890416692),(555,626455393059973521956687487112),(560,2271892346101135253292025345753104),(580,1080987069898621072),(581,1026931228040044679),(584,12987079847173117173777),(585,12101573076290862874641),(594,227057674838110),(597,1148554806257745972),(601,9335083938325132976273),(632,871584748436961944105837625376),(635,12819202207),(636,139100301221908),(637,9335178533710396661980),(638,72846082630499809720066185),(639,126035128804232467466305562),(651,92918531539076),(660,1144046262116933801),(664,1873550777609060432),(665,1121519466880598216),(684,1135030266232471708),(686,4612235516962065334301),(689,12987079838376621940768),(694,15369380015),(699,279807698323500492044639010848),(702,139650862661753),(703,2555846082063747991168796903096350),(706,63477776521383864667638425931248664608),(713,1139531116677685405),(716,7969961829225025052831),(721,1144036915261579422),(723,123709756727497),(724,38388006967742993730805780),(725,77380587588826833874542796),(727,68010268698602297288294545),(734,9335178524913900683425),(736,12886376569),(746,309519165702428384634585186336),(748,7748752081750438496607742378762272),(750,77380587593325485431103688),(753,1139534415213011077),(756,13134590742770001485897),(759,9408924967160811610269),(765,16711950529),(766,16711868629),(767,1031448573777313925),(779,110512731136135),(781,9298240007366002417800),(782,9408979020801700774077),(783,2878016373705731522564),(784,1144052860663316666),(787,14094852773211485511711),(788,472931481980879768735627608084),(793,9445872506202488479932),(794,1139534415213011140),(795,4685909894469455093780),(801,1153027620096696465),(805,1135039063399366828),(806,1080994217999302828),(807,1135039063399170237),(808,1135037413527748780),(812,1648379043718479918),(822,1144046262788145326),(824,9445818463006959935664),(826,279807698175895012607363776544),(827,932355636939006097),(828,1121519466880598089),(831,999917878962176135),(832,1139529467276009619),(833,125906699329705),(835,139103321989265),(850,1121519458356731977),(852,1130524467044843668),(864,9445746381770938720415),(878,1017933926403367090),(879,1144046262788087982),(881,8449599694789079015572),(885,37783433354946641343717405),(887,16711950551),(890,1153061709319626945),(892,1139536611954204808),(903,1139516821416091817),(904,9482775003198496850098),(906,1153061709118578910),(911,9445872497404247769248),(913,626470505961037424157638836400),(916,27808430166964305408458769),(937,1144046262788169905),(938,869298093987987615),(939,1787965337157812228),(940,1860077914092716119),(941,1751958533056086060),(942,1148557008569901247),(943,77380661434362019100475585),(944,13134568226422340083780),(945,1769972931565568044),(946,1876103),(947,11400650838089163833364),(948,37783101282031965672382500),(949,77380144799411771899830473),(950,3547445),(951,4464621033075992494160),(952,8117540287063193264261),(953,115458983561754692306001951),(955,32039670540121858879045636),(956,14352044320389790793794),(960,2892057),(961,31435023117833409923285000),(962,3547417),(963,106114818867366),(964,3350811),(965,140203102167241),(966,3547421),(967,3547423),(968,1153027618821636253),(969,1121520015226773661),(970,188022595969055),(971,14794766178158820032578),(972,14942340130748496445506),(973,1819512527466643500),(974,1842030525603495980),(977,132506252222621),(978,1139543210634780829),(979,945824577910313303324905447468),(980,1153027620096827559),(981,62871263824369476659413128),(982,8449559153044570308740),(983,9445872506201683009693),(985,125908376952965),(987,1148557007965921437),(989,3547457),(990,3252551),(991,8412530547011919970436),(992,1148550409084018848),(993,3318085),(994,80273342496875),(995,14020088513049668362285),(998,76471199355393227235000372),(999,1585329197751697425),(1000,3514697),(1001,92368775725188),(1002,954843394345042004),(1003,14610298737421724516418),(1004,864771401797632064),(1005,1134987379439861884),(1006,1143994578694602878),(1007,963850593599782998),(1008,999917878962176201),(1010,3481969),(1011,3449173),(1012,74960522106089107450765345),(1013,314474553079768617940953825316),(1014,140204712886465),(1015,140754602696879),(1017,3449175),(1018,1153061709319626942),(1019,3514711),(1021,1153054009718079663),(1023,140204713058463),(1024,959376134184804486),(1025,810728206269186100),(1030,3514721),(1031,9445872513898734166173),(1033,4685909891720206098463),(1035,1032479775865302696979031826500),(1036,3449189),(1037,8449581680390569533588),(1038,32039854985043498058178566),(1040,68916741666351189388239046),(1041,981897982156111924),(1043,1837530228068040750),(1046,9445602264932722991264),(1047,309519165997544756919495245870),(1048,136905372737752),(1050,8449626720235536687237),(1051,9335065928324669931654),(1052,8892362091552025682056),(1055,4686036011203080978492),(1056,267426484283635825972804730953),(1060,77380587534781986460991645),(1061,1117012568181407864),(1063,64381941429492603098791988),(1064,7121298999746992775313),(1069,1589840495839526974),(1070,77380587633869427754893516),(1073,1585320401323089951),(1076,725166955476254736),(1077,711654512695975969),(1078,131405532577964),(1086,7708197100478707265419444872773700),(1087,106114214666376),(1088,69219342056131922356371588),(1092,8855301951524280041616),(1103,117110136447109),(1104,12986944727638753157151),(1107,633901772789642017670159401105),(1118,125908511432873),(1119,8227792854558288977952),(1120,2251609936497299083896645445173292),(1121,77379554481078465979482257),(1122,66498779238544706290983045),(1123,140204713058494),(1124,631425893449098665299034153170),(1125,309519165702428384634584989728),(1126,4612231016111485501508),(1127,4685909895568832315421),(1128,125908377215140),(1129,14094852773213029253207),(1130,1711436585125765173),(1131,9335178530961013252270),(1132,96218610172049),(1133,1585381974309847072),(1136,1585320401457348639),(1137,1031423831812767891),(1138,124259176874153),(1142,8744783610621226983590),(1144,8154005873315648503840),(1151,9445872512797410328696),(1163,38388006841633956350369812),(1170,981897982156210240),(1176,9335169515514951745656),(1177,119998505593084561551015940),(1178,105015844151468),(1179,1148541612990996637),(1181,945897415875457571913424764975),(1183,1116972980930379896),(1185,9335065917328211648672),(1186,6124891042956400263200),(1187,99517144924293),(1190,9150666049822886010953),(1191,1080989268317249641),(1212,9445818447612588982447),(1225,9150454357554480742416),(1227,1031448572972146821),(1229,4686035998005518393373),(1236,76471642451090449481080919),(1237,1720444885033271358),(1238,188022797295701),(1239,6383316631413488566420),(1240,8449626715836416032917),(1241,107598235323386772274618404),(1242,3416421),(1243,108313439240333),(1244,1540284404713701407),(1245,9408812373322977894598),(1246,3383639),(1247,3416445),(1248,4464580493531580956752),(1249,37783433354953239219109968),(1250,37783433354953239219109920),(1251,37783433323428041827393568),(1252,15973376166),(1253,1153061708313116883),(1254,8855464075059792781364),(1255,544759509646406076895413289100),(1256,77380587570808037050065044),(1257,1153061709319864540),(1258,12544348973408069525524),(1259,3383679),(1260,3137917),(1261,38388006873161902521286687),(1262,7969952822025367494789),(1263,314474553079800153584981114928),(1264,309521886228302930912586989648),(1265,9445818447062430515375),(1266,1144046261915467942),(1267,9445602264933595472041),(1268,1031430429688012936),(1269,8006751685094735937600),(1270,25703686248),(1271,1148557007965921468),(1272,423388948346871828),(1273,9150310206077084893214),(1274,1157562001888608320),(1275,12950091770787864870978),(1276,110512261333127),(1277,1085460430070096008),(1278,123158188687456),(1279,38387453493361538668937248),(1280,53199193144132843315757192),(1281,1157494381789249600),(1282,1139528917520589001),(1283,881516070503235676836121051156),(1284,3416405),(1285,1085486820698218665),(1286,1585329197751713809),(1287,29319919527919614859722784),(1288,15168225449),(1289,1117003217701371920),(1290,1017919074673950784),(1291,1720444885033402462),(1292,66498779238544706425299091),(1293,9445818439365111021737),(1294,74961259836229473207877752),(1295,8892303534860459868296),(1296,140204712665277),(1297,1148557008301686972),(1298,846776247426293908),(1299,106115355779241),(1300,7969952819276588228756),(1301,105014703153288),(1302,484618917284410936155224662270280418738180),(1303,1153060608666992819),(1304,262470492037476332793191841836),(1305,1148550412171165868),(1306,562205623375348596550740609662451645431812),(1307,117110606307475),(1308,66498041368780108037496972),(1309,9445872513898734166197),(1310,9445872513898734067869),(1311,1026935627428962436),(1312,9335025395928627650708),(1313,12617949332),(1314,972890232944377992),(1315,105015844151461),(1316,9150490364358582894712),(1317,314474552120465855868293079069),(1318,257522057164249056065618214932),(1319,15973531817),(1320,1860079563360182359),(1321,17114800321),(1322,17114325164),(1323,3514709),(1324,17114833145),(1325,3449209),(1326,1085493417432424617),(1327,815247201408360596),(1328,1139534415481462938),(1329,77380587521269540660576461),(1330,96768365756551),(1331,14093884498192559104071),(1332,22885113960),(1333,436899747228958751),(1334,9445818439365110866080),(1336,77380587593330981982445756),(1337,1085473624411127944),(1338,544992735825420370),(1339,14020097521897922011165),(1340,1126004373065261210),(1341,38388007008281438160666684),(1343,1031448573777617060),(1344,16711852233),(1345,277332120402534598015944507438),(1346,3137879),(1347,3449161),(1348,257520848090832965900827885576),(1349,815244452427899013),(1350,257520848090832965900962103304),(1351,1153061709319880926),(1352,76473007658783889857781812),(1353,9298240002969432588484),(1354,1017931176953061510),(1355,139100905971886),(1356,37783433305411993916112928),(1357,37783433305410893599178784),(1358,8412670170691841892436),(1359,1139516820744937641),(1360,12148048020),(1361,1585389678407458848),(1362,792726454156796037),(1363,9445881516150320914622),(1364,1139534964968611987),(1365,62870636653085369849487502),(1366,137454121795771),(1367,139100368904339),(1368,139100368904325),(1369,1711437685778645084),(1370,12544222866021097578525),(1371,1711437685778513980),(1372,12987016787982039982112),(1374,8412616123095850721344),(1375,869296994006646920),(1376,12987016787981905764384),(1377,1531274456680013877),(1378,1153054011731607725),(1379,1544788004811014176),(1380,138549136490620),(1381,140204578291884),(1382,12987016787982039646225),(1383,864778549428518976),(1384,98966516178965),(1385,9445818463005819019433),(1386,3121493),(1387,77380550699847784177467564),(1388,990910679572709523),(1389,8412616116498780954676),(1390,14020088513050473963612),(1391,1085498366040080493),(1392,108864604545183),(1393,14020088513050473570349),(1394,1148548761762881695),(1395,12617949348),(1396,3579091736498750930976),(1397,3579060207452397240351),(1398,102266125492391),(1400,123314344747336099095494722),(1401,66497856896837421320347788),(1402,7121298999746523037841),(1403,8449581680389965119635),(1404,38386973855493775927328800),(1405,37783433282889047305846804),(1406,37783433354950489835978772),(1409,12886270016),(1410,106115557138606),(1411,106115020071060),(1412,103915996954781),(1413,4685909894469455093792),(1414,15369535652),(1415,1157562001888608368),(1416,75566055071195379098968221),(1417,1139543212245295273),(1419,1080949679992774677),(1420,103366241173637),(1421,99517749108884),(1422,16980582641),(1423,16980582593),(1425,105563586043937),(1428,626473226597592430477972045996),(1429,12986944728738130296861),(1430,1585335794821480477),(1431,8449599696438547423365),(1432,9335178524913699397813),(1433,137454121795731),(1434,137454121820307),(1435,96718234826099057001496593),(1436,139101174407337),(1437,76169411045732989051043988),(1438,125908444315817),(1440,8449424030210194456708),(1441,67103352950441143683924100),(1442,1531292598621872157),(1443,116558702747780),(1444,9445881489759759761553),(1445,136904298913985),(1446,1153060605781156000),(1447,99136086640974748803276808),(1448,117661570236615),(1451,136904298897601),(1452,16712081633),(1453,1144019871287582878),(1454,15369552038),(1455,14362591365),(1456,9408857399971791863974),(1457,633897844481704544924962390160),(1458,1031442526463664276),(1459,8855464092651978825812),(1460,130857253396681),(1461,8302007728900404797638),(1462,12617949317),(1464,136353871331448),(1465,1148555359034204353),(1466,106115557081245),(1467,238046415061000),(1468,16711950537),(1469,1013431426018943123),(1471,4686035992510107975709),(1472,9445746381770133455005),(1474,810733703222796349),(1475,66497856833789775383339156),(1476,815248301188522150),(1477,1153027619291398301),(1479,14020088513050473963580),(1481,77380144799411771899838671),(1482,12953575596),(1484,12752142511),(1485,9334903780586948034588),(1486,1153027620096704657),(1487,109960827576452),(1488,77078171670992086292332664),(1489,210562785665109),(1490,140200686010534),(1491,4686036011203080994878),(1492,7221082576900328431826064871538724),(1493,103366240837765),(1495,9445818459157528420528),(1496,123155973701728),(1497,1031448570488758405),(1498,1153060608667254995),(1499,124807187701924),(1500,9445881516149314232496),(1501,124806717800596),(1502,1153054008711487648),(1503,1153059506269577376),(1504,69218825511269061470003365),(1505,7822131125819338842196),(1506,5030428809146035444571228785328188),(1507,5030552625516973389041000359534712),(1508,1031423832416747653),(1509,16040476847),(1510,1153060607123431581),(1511,1842018981268070406),(1513,1148555358832672879),(1514,314474552120375782775898505247),(1515,11946737727),(1516,42540427933789595742189732397735125202),(1517,4686022481711024578591),(1518,4686035992509906690079),(1519,140203907358897),(1520,1153045212618367133),(1521,8892344072204908036231),(1522,1139536612759609513),(1523,12752142471),(1524,9335065929974743187604),(1525,139101174472878),(1526,7121253948905230860316),(1527,14093884496544566591535),(1528,1153061708312854707),(1529,15973785798),(1530,140754200305865),(1531,14093884498192089227295),(1532,12752167081),(1533,9445881505701738938527),(1535,14093884498192089202719),(1536,8412616116501197168692),(1537,140203907162248),(1538,9150346260715983110264),(1539,15973785769),(1541,107599010140684363212816420),(1542,12987016787981905764417),(1543,206716307021897),(1545,129757741736132),(1546,99136086640987943144554504),(1547,13134824931601100324932),(1548,54708505568571483967103049),(1549,1080994217999302821),(1550,1153061709319749822),(1552,106115355779217),(1555,64079746868077093224218708),(1556,1657386792460812336),(1557,38388006895683750760792096),(1558,136353871233054),(1559,106115690905630),(1560,314466089898014508338383159316),(1561,77078171589914098054824056),(1564,62871780364728738858016908),(1565,1085493418036633764),(1566,1026932878649893029),(1567,11342741640),(1568,9408812373322977894601),(1569,1153060606586691772),(1570,62871559003799854209179781),(1571,140204712902849),(1572,9335007370533055725717),(1574,539803519761609985081052635269),(1575,1720444882952609823),(1576,124258304204935),(1577,118210385412126),(1578,14130629332913497563162),(1579,9335065929974743187652),(1580,208924121587772),(1581,14020097521898996146236),(1582,940910600596194861120471334972),(1583,139104396026020),(1584,98967322140813),(1585,42041906563379013144303608042341171345),(1586,1144046262116794537),(1587,1711436584052031547),(1588,1085491767493886121),(1591,125906229469332),(1592,1148557009375576286),(1593,1153061709319749791),(1594,9445872506202152616093),(1595,138552894587004),(1596,125907236200617),(1597,633901773084911525537613578372),(1598,1121502422167961652),(1599,139101174407316),(1600,1153061708514328752),(1601,139101174407332),(1602,77380587498735597255950484),(1603,210015244607582),(1605,17114800369),(1606,990910129817288852),(1608,14020088513049668231213),(1609,940942028867007175288410374204),(1610,108312969494662),(1611,12101532540045925842961),(1612,631425591586668714559125586110),(1613,76170185763930494244798588),(1614,140203907399846),(1615,65893578449967793822720146),(1617,9335007370533055725714),(1618,72845455265533976401526924),(1621,140203907653798),(1622,16175087791),(1623,1153027620096835759),(1624,905316444975431813),(1625,1148548762098712766),(1626,1139514621720789020),(1627,1139540462862303419),(1628,1148550411030372524),(1629,117110941851805),(1630,122060220833993),(1631,77380587633869978248642737),(1632,9150670547930928717944),(1633,9335065932723052249140),(1634,68916741670855888258367620),(1636,65289853509024612403519621),(1637,1144046262788145329),(1638,132504440135849),(1639,38388006895683750760775712),(1640,38388006895682649101434911),(1641,9445872508950931742893),(1643,16846274758),(1644,77380144799411771899814089),(1645,12752167047),(1647,111225787599528250737033264),(1648,8855446076609772716231),(1649,12987070831177568526368),(1650,13355860100),(1652,38388006945224996063715360),(1653,869294244891959444),(1654,66498779337646440900370566),(1655,1711436585126035547),(1656,1144031963700273247),(1657,972891882211819653),(1659,7969952822025031950483),(1660,29319919527918515347783700),(1661,1148515773259808937),(1662,153940822065172),(1663,15369552041),(1664,38387896273767753061204000),(1665,66498484090639526938181777),(1666,9445881522748665798861),(1667,125907571646597),(1668,11946811551),(1669,959366238379032733),(1670,1144046262788169902),(1671,188023132897367),(1672,1787957642321502212),(1673,1067478469435760772),(1674,7084310912915574169664),(1675,7674638256168252850309),(1676,104465551450281),(1677,1148538315999994054),(1678,28253823080),(1679,23690420328),(1680,4464580493531580956704),(1681,14966915271),(1682,194071923400805),(1683,140754200207561),(1684,1585320401457192977),(1685,515044718053547161499015979150),(1686,117110136406173),(1687,139104932864216),(1688,140204444491991),(1689,8892344059558377029791),(1691,38388006850642802590851092),(1692,8892344072204908527752),(1693,9335065929974743072916),(1694,9445872513900143747292),(1695,139104395731104),(1696,11342307391),(1697,38388006954232195318456352),(1698,9335137998564367016093),(1700,3579091739247999860768),(1702,4464621025928227135520),(1703,1080989266169765993),(1704,1148557009173881022),(1705,206716307120201),(1706,3579091736499086139412),(1709,792726454156722311),(1710,250093207781356229803358027796),(1711,36573843403010710727557149),(1712,9445872513898734149806),(1713,4464580493531446640672),(1714,792726454290980997),(1715,37782510954696409709248544),(1716,105565196853300),(1717,792726454291046533),(1718,36573843403009611350540319),(1719,628942455813101224312129699972),(1721,136905171419233),(1723,12986944728737324982289),(1724,27649843304),(1725,8154005873315648618528),(1727,15839568068),(1728,52896666541324006669254792),(1730,9445872506202622533789),(1733,17114800353),(1735,37783433305411992103944221),(1736,12752142505),(1737,14093884498193632993367),(1739,1157557610485874752),(1741,1017931176953036934),(1742,13577880060690827116624),(1743,125908645765289),(1744,11812544648),(1745,194070111248454),(1746,140200686010537),(1747,7969952816526467080339),(1748,1720444884026613847),(1749,14094852773213029195807),(1753,1022438075987951764),(1754,1585320401457225760),(1755,167),(1756,7896107245602079424593),(1757,1441928),(1758,1085498366040055973),(1759,139104932864215),(1760,111225344864159682557190192),(1762,9445872508952139899081),(1766,77378373754336014173970577),(1767,96768366002309),(1768,1153060608667254963),(1769,954848888547090453),(1771,2150173130585465956269840052797468),(1772,113945944521174806136946767),(1773,124259243729031),(1775,1148555359906676908),(1776,66498890031625530464845957),(1777,1540300897388216351),(1778,963883583378350217),(1781,136904298799297),(1782,9445872508951536042180),(1783,13134550210374361653293),(1785,1711436585126027349),(1786,1711437685778645052),(1787,106390158108042179981795401),(1789,309521886043794948981476966473),(1790,12544240880419607224340),(1793,9335137974922853712041),(1794,8707894637619850805385),(1795,66498188942734347585355909),(1796,77380144857966263972266129),(1797,869298092913451057),(1798,115465033918169381509677135),(1800,76472970819353782246613160),(1803,1116980127755960440),(1804,8744680039376146169992),(1806,136350113235064),(1807,8892344072204908544196),(1810,15168225415),(1811,13577312604388730724423),(1812,1085491768299217062),(1813,1720444882952626235),(1814,140203907653830),(1815,119688268305299409180672066),(1818,1153061709118423233),(1820,9335052399378812108852),(1824,792726454291169415),(1828,4686035992510108016671),(1829,140200686035113),(1834,1116978477548609557),(1835,1144000075715485717),(1837,16980582625),(1842,623994323798500117755466940549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c1e683770749 0x29be07a8516874b 0xd961b28367098d 0xd9e4de89d70c4d) (w 0x1c7a263c5790eb1 0x2e5445346278342 0xbec0a6822b136e 0x13cc1e888f4914f)) (q (w 0x130452088a70342 0x15443d786ff0d5a 0xad44b2889905f6 0x3340618039098a) (w 0x10ca1e8c23909f2 0xbec47a897f0fd2 0xf4439e82b51132 0xf4627c80cd0472))) (q (q (w 0xf44219cd69121d 0x229e15b890e8fd3 0x1f342bc8425120d 0x354c4804425867e) (w 0x19c0fa41ad835a 0x1164437890104ea 0x6b448385b5159a 0x1c143ac88051076)) (q (w 0x10940ef80391206 0x243c27c88dd020e 0x6b61e8890d0fd2 0x294434d880511b5) (w 0x2a440b4890711da 0x9dc2128b4d014e 0xe448184c503be 0x1fa40d688dd0e76)))) (q (q (q (w 0x1cf431340a787a2 0xacc06441ad85f6 0x32658f86b91352 0x12741b64425814e) (w 0xf9c25e83b3071e 0xdba313c4e907ca 0x9c358849d0086 0x13a431384bd0986)) (q (w 0x1096212801e8c4f 0x30523e6c19d1739 0x7400b89090c1a 0x1a7c24b800707d2) (w 0x23f457484c90746 0x2a1c40289d7137a 0x159c22c85b51012 0x35cc21d8822800f))) (q (q (w 0x189c358849b070e 0xca44808a410986 0x154418489070d72 0xbec38f40179206) (w 0x5a40c688fb0e6e 0x220c2a88017000e 0xe44818309120e 0x114446940078186)) (q (w 0x159c47e890b146a 0x20144da89d7137a 0x159c22c85b5100e 0x241c00381810196) (w 0x1e01c89030612 0x1c00bc3290d85 0x29c04c80390d72 0x7a003c42509f2))))) (q (q (q (q (w 0x29d200ec3d10192 0x10544e684c1091a 0x208c2a686fb0c8a 0x31cc3fa855f0b2a) (w 0x243c36984f90186 0x1ffc19c80391206 0x26600e80071226 0x244c04c87251ad1)) (q (w 0x26600e890f000e 0x35a2053c54d1045 0x240c2a180c98fda 0x243c00389130072) (w 0x32448943a3803a 0x32600e890f000e 0x1aec480878b1399 0x208c4048a5b1a9a))) (q (q (w 0x143429d854d10c6 0xe4481890d0192 0x5dc48780071226 0x228c1d189070ad2) (w 0x187a1e8c01d0132 0x1aec484803d0c1e 0x296c71681571372 0x108421e878f137a)) (q (w 0x201440484970196 0x29ac441859f1022 0x14342a8853b10c6 0x231c38a830f0192) (w 0x5dc2b483d10e42 0x26445183a3120e 0x240c27c84c5121e 0x7448986d30072)))) (q (q (q (w 0x14ec0534099800e 0x1c52c8912814f 0x2aa003c01d0132 0x132200ec02d004e) (w 0x222204cc571092a 0x1cf45a640c996b6 0xf463ac8d788747 0x209a047c08f0155)) (q (w 0xe6c62b44258f3a 0xe8e1d188e688a3 0x18e41c68c131035 0x165629d885c89f3) (w 0x69a2cfc6b50561 0x1a8c5d4461f819e 0x38a41ba4627891a 0x1c7e17a8cd30812))) (q (q (w 0x25523c5c1bb0541 0x18723f4c87700b2 0x130230ec2f90642 0xb0435b47ed9a26) (w 0x1ffe0058d128583 0x441b780eb0981 0x19141c98013001a 0x22262a8880e904f)) (q (w 0x1012463c6ad0975 0x9c61748beb04e2 0xa92174c5830e29 0x1ad431f840b187a) (w 0x150c5f489d11a76 0x22e5f5808a880b 0x38414f8e410fb1 0x227c0eb839b0982)))))) (q (q (q (q (q (w 0xfc436a849b0dfe 0x150c669837504c2 0x37445e586968817 0x102c492863f08ea) (w 0x6e4669837504c2 0x9844bc440b8a86 0x1a5e669846906ea 0x11462a1826708a1)) (q (w 0x19ac0f383b70c11 0x70c35782a083cf 0x3aa1dbc2f51476 0x193431948d3816e) (w 0x217435782f50f16 0x327c0a546338a86 0x209c5da8c5690bb 0xdba413c5430726))) (q (q (w 0x2cbc35683d50022 0xe4c4138c570d02 0x334c1ba43d58a86 0x2bc1138d2a8d03) (w 0x236e65a8b9a904f 0x42463c8c70dfd 0x26f42ec41e783ce 0x321c4cc45d993ae)) (q (w 0x1c1c11b865892f3 0x1c1e35885f68cb3 0x28b24d4c1e90c0d 0x1cec56949d18742) (w 0x28d65ca8356945b 0x268253acc471149 0x1c8438a4a7d88b2 0x10ec3034a918da6)))) (q (q (q (w 0xf8255dc48119c2 0x33ec54b4ad3871a 0xac2577c28705fe 0x1c3c7014aff94aa) (w 0x30bc60e4b0185ea 0x3845674b158e4a 0x29d458a889f05ca 0x3ec07087dc94eb)) (q (w 0x29d4678889f05ca 0x159c2b482b70abe 0x14607a805094eb 0x2bfa1e8c3d11259) (w 0xe145738b030376 0xf421c2c28715de 0x13141c281df1672 0x29d415b8007003e))) (q (q (w 0xe16003801f098a 0x2bd21e8c31f06ad 0x17c253ac87b185e 0x1fea567c411081a) (w 0x36ca3fdc68104c2 0x38459a84bd07b2 0x185c0fa8103093a 0x1a3446b4af583be)) (q (w 0x2d6c19d8af504c2 0xa1c1588b0105da 0x3ec53748d783be 0x16c428687fb11ae) (w 0x251440289190896 0x6042b38a510c1e 0x2c04442892d1242 0x1314003889f03a2))))) (q (q (q (q (w 0x7c17681df070a 0x235c589800691af 0x341b748d7803e 0xcec3448cbe94df) (w 0x181c0fa825f08ae 0x3ec025804116b6 0xa1c15882ed0a2e 0x13cc6d382ed83be)) (q (w 0xf4c25f433b913e 0x97c1678a0b199a 0x227c176849d01c2 0x1ae426280070676) (w 0x7c46b833f0b4a 0x2afc18e81fc84bf 0x249c305892083fb 0x7c0038b3905db))) (q (q (w 0x97e15b825f070a 0x2d4446881c3000d 0x97c6038cff087e 0x23ac12fc4c5003e) (w 0xe163588c568677 0xf4e1f3804507b9 0x1ad45f583491a31 0xbd41c388c688af)) (q (w 0x139439e85430c66 0x235e14981b8913f 0x288c46b8aef11f5 0x235e12f891f0a86) (w 0x282e23284710019 0x1a24bc4970991 0x247c19d8a239672 0x2744266425f84be)))) (q (q (q (w 0x97e15b825e8677 0xa9a4e8c6b118a1 0x2a5a577c7011836 0x13020f3c83703ce) (w 0x894356864d1886 0xbd46428b310e06 0x2bba57ac5430e7a 0x1ac424d838703ce)) (q (w 0x2fa469d86ad0d6a 0x10120f3c4e50a86 0x1a02202c73909ca 0x1a5c2054aef840e) (w 0x1ce400f80070a86 0x114035440b84be 0x2afc38f81a31b9e 0x2bb4205894304ee))) (q (q (w 0x150c39c8cd315de 0x102e00f800704be 0x2ce400f88d71259 0x229234bc01f000e) (w 0x2c0c17284c7898e 0x97c57a86bb1076 0x1a5c205801f000e 0x102e511801e85cb)) (q (w 0x1aec41d80fb098d 0x3a420587d903c2 0x1c34b82e501c2 0x11e43fd42e5803e) (w 0x332c30b440b8e72 0x181c1f288c908c6 0xecc0f0805f13a2 0x79c07080e90fb2))))))) (q (q (q (q (q (q (w 0xb94272840b113e 0x7c003825f0a86 0x1fec234837a83cf 0x1ce42a18cd30d02) (w 0x79e15b81e685cb 0x97c26282e5000d 0xb5e0f382d7129e 0x8ec30383b31001)) (q (w 0x1a0432f84050d32 0x150c6a7873908f2 0xb942a1840a85cb 0x97c16b81e7000e) (w 0x227c15b82ec880b 0xb5c0f382e5080a 0x7c20f3c25f000e 0x82402189c9047e))) (q (q (w 0xa2c144836b15da 0x7c637800683e3 0x1bcc35b425f83ce 0x70c63c81f10be6) (w 0x12dc34185df0136 0x1c63c87b304be 0x24a20f3c1e7003e 0x205a0f8c7330e76)) (q (w 0x135a12fc60d06f2 0x242a16bc58909be 0xad449188ef1c96 0x81410442e5856e) (w 0x1b6436d8cad0c02 0x196c5ef87170d56 0xb5a102c3270e5e 0x23ba16bcb730d5a)))) (q (q (q (w 0xebc302440597f2 0x2c6c52a84048817 0xacc4914405850e 0x266435f872b096f) (w 0x25840738894898f 0x184c4f0851d0a4a 0x265230cc6150c32 0x1164306861914b2)) (q (w 0x1c4230ccc8b131e 0x1b0c35f812f099e 0x254430c89850bbe 0x1014698807512f6) (w 0x25bc263890b050e 0xb944c844059332 0x25ba172c999080a 0x136426b440580ea))) (q (q (w 0x19745f944c78932 0x1a5e08087c48c33 0x8cc0808b190f89 0x7c4858923050e) (w 0x264407c82b5056e 0x1f12379c96f0dde 0x9dc0ef80f91b9e 0x296c35d860b131e)) (q (w 0x15bc4c28c8710c2 0x3fc11988b30d06 0xadc47789230202 0x2db407c86968e23) (w 0x15bc252884c8d2f 0x3fc17a88b318b2 0x147c4b044a5859a 0x263c44a8ac10bfa))))) (q (q (q (q (w 0x203462c8b1d0602 0xb3442f8865137e 0x3fc4594301831a 0x254418089790ade) (w 0x1a5c2528923080a 0x25bc38889910e0a 0xad4485430192f6 0x101637982e50602)) (q (w 0x265435f8737096d 0x15bc2fe896119d2 0x184c07f88b302ee 0xc0420289911216) (w 0x25bc17286f312f6 0xc06508801e85cb 0x60429282df1531 0x260439f899e880b))) (q (q (w 0x12de2c685ae894b 0x1b845fb89d918b9 0x19742698b508b1b 0x20b22d7c6030c0a) (w 0x4dc08f42418482 0x1bfc0ac80bd0586 0xfd42ee8484826f 0xd1c1cc45dd87e2)) (q (w 0x14dc36a85dd08f2 0x17764b283998936 0xe44b9815914c1 0x174c0cc85cf0bba) (w 0x246a0ccc6c50a6e 0xe40f38697856e 0x1c4615b891c8de7 0x56629b81590ba5)))) (q (q (q (w 0x1bcc0ac8a610e21 0x14dc2e9819b0332 0x66615a890482b3 0x14dc36a891d1476) (w 0x4dc2e946f38072 0x1b5415b86f314c2 0x1b5409b46f38a6e 0x1c7e53085370ba6)) (q (w 0xe438f86c512e5 0x2e448146f38de6 0xadc15a80c31236 0x1aec4238785021a) (w 0x252427d8059153a 0xfd41cc848510e6 0x2e629b86d507e2 0xadc48d81e71239))) (q (q (w 0x173c0b480b90346 0x1bcc38f85370ba6 0x142c16181348173 0x14dc36a849b17d2) (w 0x4d435e8964826b 0x174c36a80b90dfe 0x2e637981590a6e 0x28ec09ac2b51205)) (q (w 0x28f42e041a5834a 0x2fd42ee81a50342 0xe640ac85d30daa 0x14dc2e780b908f6) (w 0x373c00f40b98de6 0x47c16186fe82b3 0xbe4381411f8daa 0x47a161c641034b)))))) (q (q (q (q (q (w 0x1cf429b8a61017a 0x1cf436a80ff101e 0x1cf409b411f8a6e 0x1bfa09bc5370daa) (w 0xe4482439988ae 0xad44b944579206 0xe642de850a89f7 0x14dc36a873d003e)) (q (w 0x2e7c0fa4137826e 0xd445f581d716be 0x68c0cd811f026e 0x17c0814137803e) (w 0x75c158828f03ea 0x1bfc1a4835117d6 0x1b5429b801f026e 0x4de0cd811f0e7a))) (q (q (w 0xd2601c81e711cd 0x23a21ccc5831c69 0x4dc08f873d169a 0x139c5a688e6823f) (w 0x142e39e88ff1a5e 0x160e08f8039026e 0x47c2c18b4d0691 0x142a08fc73d026e)) (q (w 0x1a09bc3a303ce 0x7c2a1873d076e 0xe8e51383588693 0x384417a870f0dae) (w 0x150c1a480071662 0x312463f43498e7a 0xd2409b81a1076f 0x1ea41584137800e)))) (q (q (q (w 0x2e541ac805504fe 0xa1c17a873d0392 0x328a02ac6871906 0x150c4ad834981f2) (w 0x1cf402a88491c22 0x3e44744055826e 0xea426b450b826e 0x178c0758be88b07)) (q (w 0x23a42dec49909b2 0x142c4738543035a 0x2dc202ac055026e 0x2d0a0d6c9730bc6) (w 0xf542c384c701f2 0xf5624c84d90bc6 0x6b41ea8be50331 0x4dc08f873d17ca))) (q (q (w 0x13ea0ccc30900aa 0x4dc4828309026e 0x1c3c4f38374835b 0x1cf40d682f5153e) (w 0x18ca0d6c54300aa 0x1cf417a8b011886 0x2f8407c85bc8613 0x6640d686350612)) (q (w 0x25920ccc0550e7a 0x2f841a48dbf026a 0x4dc02a819912b6 0xaac1d140558e7a) (w 0xb2c5134135851a 0x8940f7413786b2 0x4dc5ca834b055e 0x2f840908b4d0dfa))))) (q (q (q (q (w 0x1cf409a811f0836 0x6f46b2822c8243 0x170c37884d706da 0x208a09ac6ad0b76) (w 0x23b209bc84b056a 0xabc09a87030c8e 0x1b5c5138359172a 0x40439e8b4d0242)) (q (w 0xfbc09b412181f2 0x4d66df8dcf07e6 0x4de6e7806b03e9 0xd445f581d70269) (w 0xd2407c81010242 0x47c39e8be1169a 0x13ea08fc055094e 0x2f841db8905163e))) (q (q (w 0x15401c873d094e 0x137c2c14055823e 0x33cc1b7411f8b0e 0x7a090c10101f2) (w 0xc645f7405580aa 0x135c3588608826b 0x2e62c080b88333 0x7a0d6c1ed003d)) (q (w 0xed4300422d80be 0xdaa184c6670597 0x32aa1a4c10101f2 0x17fa1a5ce2d009a) (w 0x11821a8c1cd1776 0x135a127c24f04a2 0x2472128c36d06de 0x1d045de43a380de)))) (q (q (q (w 0xf5622d8a8c876f 0x106e36686cb105d 0x142e0d08b7506b5 0x19e22c1c0b70205) (w 0x14ca2ddcd8b098a 0x13141de85338b4a 0x7041b18aa08b7b 0x1f521b1c28716da)) (q (w 0xd8e1b180fb01ea 0x20a432986c90685 0x1d643038967109a 0x3b43c9891b1cb6) (w 0x2d7c45585790c1a 0xd8c081804b03ba 0x3b62628b5912c6 0xb342c68e5b12cd))) (q (q (w 0x22ac1008a431236 0x25745ac896306c6 0x16ec4b488e70b7a 0x80405b80ec8403) (w 0x25742dd896912be 0x246a076c8e70b7a 0x66c69942018566 0x1afc3a182008687)) (q (w 0x3b448185bd12ba 0xd8e270883081db 0x25722c6c0270c35 0x28922ddc03903ce) (w 0x194434a45bd960a 0xafc523874d0b87 0x241415182a50dee 0x16c440289bd099a)))))))) (q (q (q (q (q (q (q (w 0x17762868b5b19e2 0x2404482845915d5 0x295458d890d1146 0x4bc15885dd0e4e) (w 0x10dc273839f0d7e 0xe6c26083f7017e 0xfb4005843f025e 0x2dc274804b0776)) (q (w 0x3d40c6833f0182 0x165c2c88822817f 0x24140f38456825f 0x15ee4fb857a87ef) (w 0x18222eec9ed142d 0x97c29845e39b3a 0x1e8412c46338a3a 0x116431946358ec6))) (q (q (w 0x191e2888cee8c67 0xf7a270c4e109ad 0x1f4a33cc4d71546 0x194c30046878a2e) (w 0x1af615a893e8d2b 0x3532365c09116e9 0x121a366c56f02ee 0x1bc61ee83e300ce)) (q (w 0x2e1a379c1811ac5 0x8ae11585f70442 0x37f42f5829b1925 0xde450489b5137e) (w 0x17de49d8a308537 0x14b428c82d305c2 0x1b6c17e86008def 0x1c5432d86ab0db2)))) (q (q (q (w 0x1a7c26542fd8e5a 0x20bc17086e68dfb 0x1a74420470f8f3a 0x1bdc5c7471f8d3e) (w 0x18943648ab31bb2 0x20ec4eb883d137e 0x1b9237bc8430fca 0x14ac60c473d8e3e)) (q (w 0x23e02e808e8e7f 0xa7435086a715f5 0x342c21a46a18ece 0x181c0868bcb0186) (w 0x2ba4408839f0f0a 0x5dc143845b1aee 0x10405f87dc886b 0xf145e581f50c0e))) (q (q (w 0x137427389830412 0x2e5449681df050e 0x16d21e2c91317f2 0x16c40889fb14fa) (w 0x38408687dd0f0a 0x81c15f8a250186 0x256421a887b078a 0x2e540ef897709d2)) (q (w 0x1374678891317f2 0x260c02888bb02ee 0x96c33a43c589ce 0x2684306845915d2) (w 0x7d443d824d04f2 0x5dc1e2804f00b2 0x1440ef88bb19e2 0x139c4c184e912b2))))) (q (q (q (q (w 0x1d3212dc4dd12ee 0x16c53243c5859e 0x263412d86c2886b 0x25a40e181c10376) (w 0x186212dc9a51226 0x96c47c4619876a 0x19d61c687ac84b7 0x206a353c26316e9)) (q (w 0x113457446758cea 0x7ac108444d8aca 0x25620f5c6bf125a 0x64c3aa45659196) (w 0x75c01281f48ecf 0x7ac3b38b7500a2 0x2a042b241eb925a 0x6cc02881c5131a))) (q (q (w 0x1d0c4c187411342 0x260c0f5889d0a4a 0x7ae35f892d0e86 0x2dd40288091041d) (w 0x21ec13a814f14ea 0x5a40c0818b113a 0x280c3a1898303d6 0x269447c86bf125a)) (q (w 0x7ae4b4825b0566 0x26342ed860d0091 0xe7c4da8cff1422 0x15a42da8ae9100e) (w 0x35a024c45902ee 0x25da06bc98316ae 0x1d044d080490bfa 0x256435f892d13ea)))) (q (q (q (w 0x22ec06b82b31502 0x269412d88f903d6 0x135a024c1b312d2 0x3206bc6010886) (w 0x2daa0f5c54f0a7a 0x7743ee420f876a 0xa1c11982b1146e 0x244c0dd81c1172a)) (q (w 0x364212dc2b511f2 0x15960ef8abf051a 0x1d0e05b80bd0285 0x96e024825b12d1) (w 0xf823b3c49d19ed 0x17423c9c3b300ba 0x96c2be45d189ca 0x2f046bf40498092))) (q (q (w 0x9dc0f7425b98be 0x1e761d78e1e8afb 0x17423d0c53d0979 0x38425e45d18a8a) (w 0x2ec1b647a9893a 0x1cb464040bb805e 0x1f4e13388d28f8b 0x127c29a84d9097a)) (q (w 0xfb41fa855a8fbb 0x203e2b38cce8ff7 0xea61d883a90019 0x102c4018aa915d9) (w 0x177c6838ddb0136 0x208a04dc9cd11ba 0xec62808439081e 0x205e23b846b1045)))))) (q (q (q (q (q (w 0x37ea04ac24b0129 0x2d8c38b424b8e3e 0x55608881548e3f 0x129c22b80751201) (w 0x5e35c80171222 0x228a22bc0071221 0x15bc4ff482981fe 0x364407f830f1146)) (q (w 0x284430386b30ca6 0x12ac48981df09a6 0x244458f88fb031a 0x243422c8457120a) (w 0x3dc1284017802e 0x5c361445781fa 0x3aa00bc911163a 0x5c46e44ab8012))) (q (q (w 0x11a423a8822802f 0x5e00b808c88d3 0x2402046cad503a5 0x9d4552482d96f2) (w 0x17d420a858c9063 0x20a220ac1c50be6 0x159c482858d8ade 0x210648785fb120e)) (q (w 0x32540a6835303ed 0x24005802d004e 0x13746d98a949093 0xd540fb48738d86) (w 0x21cc0138c951092 0x149444186bf01ca 0x189448189c30a1a 0x5c36483bd0c66)))) (q (q (q (w 0x241c195890d08b2 0x2126004800b0bf6 0x212448485df0829 0x212619580170dc2) (w 0x18cc2d684071211 0x116400b86c90a3a 0x2b741f48908880f 0x201c40289bf13ae)) (q (w 0x18ce00b86c91bee 0xdf402b860d079d 0x2a1c1f480031212 0x20244de89d705c6) (w 0x1b2448588fd100a 0x18cc288852108b2 0x17b46cd4003802e 0x1f457688d90736))) (q (q (w 0x51417b82e716ea 0x37c08b8a190982 0x9d421a8687093a 0x5a40bb886f1146) (w 0x220c00185b51a52 0x2414319850d0a4a 0xef420389030bfa 0x21044248459002e)) (q (w 0x17ec483832b121a 0x23744878c7d121e 0x2404540890285ef 0x35221f4c90f05ee) (w 0x14742478637020e 0x37ac483801707d2 0x41e48782f71202 0xfa628e848f19f1))))) (q (q (q (q (w 0x41c203c0751209 0x41e48782f71202 0x241c0838567080d 0x243c17b89011bd6) (w 0x29aa083c90f18fa 0x1ba217bc48f0a3a 0x2dd411786ed0836 0x201c5604407859a)) (q (w 0xb34407425f84be 0x17b632f8ad68837 0x2e722fdc653142d 0x2eba319cb8b0d4e) (w 0x141459946a788e2 0x177c24c80b7097a 0x210631d8d7e9013 0x202430c88230726))) (q (q (w 0x24346ed87b31006 0x240430885df11ba 0xebc1d883dc8c33 0x3e44014849997a) (w 0xe34424842e90e7 0x33cc1a446198c32 0xfe2424c3af07ba 0x9dc0ef80f91b9e)) (q (w 0x208c245887b8b82 0x32f442484710872 0x186460089cd11ba 0x376c3d988728c33) (w 0x3004424c5df11ba 0x2c3230cc61909b6 0x200c1cb84bf005e 0x202624c88090202)))) (q (q (q (w 0xe4c25d84190be1 0x177c24c88091046 0x20241da80d69013 0x25206bc5df0932) (w 0x14c3ab4095888e 0x1844486405380ae 0x11ec23f87579202 0x228c46d86429013)) (q (w 0x5dc0c088fb10de 0x23ea321c18d0316 0x62c478418f831e 0x119c483809b10de) (w 0xfdc225846308ca 0x227e5f98c00913b 0x211a464c0ff07ed 0x5b446bc05916ee))) (q (q (w 0x220c568886f0d76 0x150c2a5846b1206 0x10dc44e889f1202 0x15bc4e0454b8876) (w 0x227444f850d0896 0x10ec2a58907086e 0x23ec0bd8d6291b3 0x23644898a8f0e4a)) (q (w 0x227444f850d0896 0x10ec2a58907086e 0x2324451454b8762 0x23722a5c54b113b) (w 0x358c600863904b6 0x29c286844b0902 0x220c66189070302 0x103c2a588230a7e))))))) (q (q (q (q (q (q (w 0x34fc07f81a684b7 0x1bcc04d847d0b82 0x14fc483888304b6 0xfdc2a588231986) (w 0x96e207850d0896 0x14fe080887b1399 0x120c13b806503ed 0x14fc0e28831090e)) (q (w 0xfd407c810107f2 0x7c12d840f0aaa 0x17bc37844838b82 0x228c1b989131202) (w 0x12b42b3839f0782 0x123c4d684cb14d6 0x1704241890509de 0x201450489bd003e))) (q (q (w 0x143422585b7100e 0x241c2ac86b90762 0x103c2aa83f51206 0x1b2c0b343c184b6) (w 0x7c13a832506ae 0x23ec0bb88a30907 0x5a40c5886f031a 0x103c2aa85070782)) (q (w 0x241c12d83b10ab2 0x38b41a583ba8783 0x1ca21a5c4811802 0x14e44418ad102fa) (w 0x2404308890d08d2 0xf04404886f0a1a 0x12b64818905091e 0x14a46038ccb06bd)))) (q (q (q (w 0x23744e685050732 0x12b423184791046 0x171420782b711f6 0x208a1ccc3c10b8e) (w 0x11a2256c4630b4e 0x23744868ddb10f6 0x240460086110bbe 0x103c1e08399095a)) (q (w 0x11a423187568733 0xe6420785351046 0x208c21d8c068783 0x13be60088dd081e) (w 0x159c2d68a511009 0x13bc1fa834b1226 0x103c286844b11ba 0x186448283c1120e))) (q (q (w 0x177c549434b8732 0x301a277c9cd071a 0xe342ef85f10d0a 0x294410289128a7f) (w 0x6142db88050b82 0x103c277847d10de 0x143429e88830696 0xf04483825b0896)) (q (w 0x23741cc8619120a 0x208c23284ee830b 0x103c1cc834b030a 0x62c6b1418584b6) (w 0x119c483834b90de 0x1434225882308c6 0x220a1ccc185081e 0x14d429e89070de6))))) (q (q (q (q (w 0x614286844b0732 0xec428384828733 0xfd42438559033a 0x2414256825b0aaa) (w 0x6141cc890300de 0x22f448443c1881e 0x120e2db8d25003e 0x63445183c111f5)) (q (w 0x12b4483848302ee 0xe64481806f120a 0x614207850d0896 0x1ac43004399921a) (w 0x43406184bf0783 0x5f402c849306e6 0x205c21d843710de 0x151429a88831046))) (q (q (w 0x1bc481840f0b7e 0x21143e888470f0a 0x61407f89050d76 0x120e1cc8901121a) (w 0x101c1968ae503c5 0x10ec3fd88fb1226 0x12246068df70842 0x203424189070902)) (q (w 0x1aec41e8845137e 0x143447e80ff120a 0x24340c2840f0762 0xe64480825b1222) (w 0x3494424890883c7 0xfd42db89050aaa 0x241c24081771ada 0x614207850d0896)))) (q (q (q (w 0x228c1cc825b121a 0x36dc0cc440783c6 0x3141d289088333 0x4343ca8c070196) (w 0x220c3c289bd0fa2 0x211c41d8845003e 0x1bc48186bb0a8a 0x1640b98199120a)) (q (w 0x10ec21b846b10de 0x112c48588fd0842 0xe6448081850762 0x101c2df81e31146) (w 0xb3441f8912818b 0x170413a836116e6 0x240c037890511ba 0x208c24285350a0a))) (q (q (w 0x101c2e285c7018a 0x24440c2840f0a1a 0xf32062c39904b6 0xe7c42287d100b2) (w 0x1bc48284d70d76 0x21bc29a85031206 0x11e423f84691202 0x6141d8844b0b7e)) (q (w 0x1cbc38a40cb818a 0x2b6c18688dc82e7 0xf2422b862306e6 0x26fc3e888a31566) (w 0x358c41e884502ee 0x17040b989130d76 0x13d448084d7073e 0x241c48185050a06)))))) (q (q (q (q (q (w 0xec44888185018a 0x155435c844b0a1a 0x666065825b081e 0x112c0cc847d0695) (w 0x241c06281850a1a 0x60444141998196 0x62c43741e38a7a 0x228c0f188230892)) (q (w 0x211440685ad0ade 0x143422586bb1ac6 0x241c0628185081e 0x5ca0ccc1990196) (w 0xec421b85c119ae 0x3140cc89130cb6 0x14140b98d6883c7 0x66448981e31046))) (q (q (w 0x666062840f0762 0x220c0b9818711f5 0x21ba0b9c53d0a0a 0x156c23685ef031e) (w 0x159c48981731046 0x228c422880d0b5a 0x35b448186bb1ac6 0x112c0cc890500de)) (q (w 0x61420783b10a1a 0x96c0658907018a 0x32e4e589ba818b 0x243a0b9c49909ad) (w 0x16fc2e280c50d8a 0x1afc4874185920e 0x216c2d9418f818a 0x666414856f062a)))) (q (q (q (w 0x2aea0b9c4dd02e5 0x29440ef89130e4e 0x20142d2840f11ba 0x634225850d0b6e) (w 0x243c08388fb030a 0x2d20f1c18f018a 0x244c0fa825b8432 0x237452881df187e)) (q (w 0x16dc40281e307b6 0x6140c6844b0a1a 0x78e062810711f6 0x78c06286c3121d) (w 0x5ce0b9855483c7 0x103c2408ce107ea 0xfd421b8172861b 0x66400b4173881e))) (q (q (w 0x63c18687271226 0x112c286810711f6 0x5c37081850b4a 0x2414062890f0762) (w 0x138c3f0418f83c6 0x208c281818d031e 0x16940f1890502e6 0x5c47d86e1030a)) (q (w 0x103c062890f020e 0x361430f40c58762 0x6d450881df15c2 0x9dc5f583610e46) (w 0xebc66685c10e76 0xfdc04d861911ba 0x26e3708017121e 0x5ce2b783150e19))))) (q (q (q (q (w 0x1b8400b88c9121d 0x63e07b8802830b 0x23720ccc75d0fe9 0x5c48783f7117a) (w 0x1c943af41e38dc2 0xd2e033801e861b 0x241a0b8c1711abd 0x1c940cc439980aa)) (q (w 0x15bc0bb85b48333 0x177c1228604874b 0xfda122c66d075e 0x1b8400b890f075e) (w 0x1b8400b88a68763 0x3c46108c44879b 0x11cc0a48c630232 0x362203c07d0aa6))) (q (q (w 0x1a1c411806300ee 0x236c45180fd080e 0x78c0c081771106 0x1ab41e688fb0cde) (w 0x5a424c849f0942 0x243c1fb818b10de 0x90a06cc6e1002e 0x240c246809b14d2)) (q (w 0x5c48783f70932 0x163471c42438dc2 0x1b8400b890f07ee 0x211440685b10abe) (w 0x26c1e680d90d76 0x101e3708017121e 0x14343db858d1225 0xf3412188fb080e)))) (q (q (q (w 0x1b8400b890f07ee 0x18c26783de8877 0x67463180f10062 0x2b342da886f0896) (w 0x101c28683af0876 0xbec35d8845101a 0x78c04d80d90486 0x1ab41e688fb0cde)) (q (w 0x243c1fb84990942 0x23ec1cc86e1002e 0x15447d40d9879a 0x2fb400e40f1879a) (w 0x18c48183df1656 0x2b34286886f1bc2 0x1aec422880d0b62 0x135c3438439088a))) (q (q (w 0x26c08080f90b1a 0x3c448383cd11f6 0x208c62089130752 0x5c48780d907ee) (w 0x190c48342438dc2 0x240a121c24301e2 0x1f321ccc6d50b2a 0x357c437888311b6)) (q (w 0x23ec0bb856f0922 0x1aec422880d079a 0x26c1fb8d1b1226 0x78c33782430732) (w 0x5c48780f1120e 0x243c1fb88290dc2 0xfdc1d786e1002e 0x90e3708017121e))))))))) (q (q (q (q (q (q (q (q (w 0x117c1268dcd10dd 0x3544329867b0cfa 0x1c0c31186490642 0x5c451088830aa6) (w 0x157c0c288a30b42 0x1aec42187e509ae 0x3641e688fb0136 0x281448183f107da)) (q (w 0x243c078890707ee 0x90c1d886e1002e 0x220c46d8a388487 0xb4018890302e2) (w 0x16c433c850d071e 0x3e4343806302ee 0xebc248886f0202 0xfdc35d8845101a))) (q (q (w 0x5c48780d90136 0x1c94489856f0dc2 0x241c1e688fb0486 0x5c487889d01e2) (w 0x6745a440d98dc2 0x16d4441845f10de 0x23ec510872502e2 0x1aec422880d079a)) (q (w 0x3c448381770136 0xfdc06c84db1206 0x3663708017121e 0xf3406c855f1c71) (w 0x19c43f40d99226 0x2034248886f11ba 0x26c06c86bb108a 0x3c448383cd11f6)))) (q (q (q (w 0x20a43708017121e 0x1b8400b890f07ee 0x22408a815281b3 0x3c651688dc8113) (w 0x243c48380551ad1 0x243208ac6e1002e 0x54e48980d91522 0x3c606c80f11219)) (q (w 0x2cac2868c751105 0x1aec422880d0b62 0x26c34d8dc5047e 0x243431f84710e42) (w 0xfdc502890301b2 0x1b8400b890f022a 0x18fc07888fb02f6 0x166c09788a308e2))) (q (q (w 0xfdc48981530abe 0x24343708017121e 0x63a078c11501b2 0x112c679415381fa) (w 0x40440181770b6a 0x20341d883f701f2 0x26c08a86bb108a 0x5c63708017121e)) (q (w 0x5c60b881851145 0x220c2c987a51045 0xfdc0bb81811146 0x24343708017121e) (w 0xf3447d811501b2 0x35140da88dc82f7 0x2cac286888311b6 0x136c481817b0b62))))) (q (q (q (q (w 0xf3447d83f702e2 0x211440680d9121a 0x243c04d81150d76 0x3c42c686e1002e) (w 0x5c48783f7022a 0x198463840f18dc2 0x244c2c6811482e3 0x36448680f102e2)) (q (w 0x1b8400b890f07ee 0x31c0448bce82f7 0xf841b982150962 0x1e2440f88dd00ca) (w 0x158c57884610ef2 0x16c42da8db51656 0x26d44eb880d189e 0x20ec422878f1412))) (q (q (w 0x240c4018847107a 0x3e408081770d76 0x61445184d709b6 0x23f40b8891302f6) (w 0x26c1de83f71216 0x5c48781e31212 0x108408a83b10dc2 0x36448680f108ca)) (q (w 0x243c26883f68113 0x200a04dc6e1002e 0x26c07c810119e6 0x36448684650762) (w 0x243c07883f70112 0x4ea044c6e1002e 0x243407880890d62 0x1964385408981b2)))) (q (q (q (w 0xf3c01d83a68137 0x35044d540c78792 0x36640289d7142e 0x174a078c5df1bb5) (w 0x2e9a08ac5d7018a 0x3f44514171861e 0x3234481417b82ee 0x32540ce88830a3e)) (q (w 0x35ac6b281ed0166 0x143407c880300c2 0x22e39d808a830b 0x63e28685251222) (w 0x34fc1ab81711221 0x63c441819d16ea 0x9ec00f818503ae 0x17c1d68ad282e3))) (q (q (w 0x127406f84c0830b 0x1d14704418f871a 0x1cc408a41b584f6 0x186435d41e38b12) (w 0x8fe072884e842b 0x153c44181811a41 0x150441142438a1a 0xe9e1ca83488733)) (q (w 0x23ea1d8c4990979 0x228c0cb8191170a 0x6460b485b10ade 0x644059827911b9) (w 0xe6c4378027005a 0x20fc1b983bd192e 0x4041c788728323 0x64448643cd9202)))))) (q (q (q (q (q (w 0x64648486c915ba 0x24c00e81970b81 0x6042d8856f1146 0x24442a880a71106) (w 0x325c1cd886f0322 0x31406b83cd077a 0x20f44df86190a1a 0x854422880d0fa2)) (q (w 0xdcc361890f120e 0x15bc470401d8762 0x130c2868829014f 0x854422880d003a) (w 0x76361890f120e 0x14d44118499041d 0x7624c84bd003a 0x31600e83a70985))) (q (q (w 0x1504483858d0485 0x186400e80c501af 0x35a00ec6c3121e 0x316361890f0c32) (w 0x38ac51882d90635 0x1b243858a17046e 0x1eaa06bc7990f6a 0x40411f41918346)) (q (w 0x85406287d2842b 0x12ea062c01d0932 0x126446980311af6 0x16340c08125003a) (w 0xc6361890f0c32 0x7401882151105 0x85629e8b108063 0x208a121c00f0955)))) (q (q (q (w 0x21ba16cc5810b0e 0x24040c886bb11ae 0x47c0148023086e 0x170407c825109ae) (w 0x186424c816b003e 0x49412180c3121e 0x7436188231052 0x314018890705b2)) (q (w 0xc448381250fba 0x220c33f823e8053 0xc448382d90052 0x7624c801d018a) (w 0x112c22c81711219 0x15bc2e083a5014e 0x136c48081011a3e 0x241c26e890f0c32))) (q (q (w 0xa6451801d09b2 0x15bc4378d1f1a51 0x240407f88a30052 0x1364483861909b6) (w 0x7600e84dd121e 0x98c6108b7515e5 0x2a403088dc8053 0x2dd408b80911006)) (q (w 0xc611f814d028a 0x7448984d903c5 0x5ec0148030818b 0x31448381771146) (w 0x1dc0a9403182d2 0x241c0bb88a30062 0x6044418169018a 0x314483818b10de))))) (q (q (q (q (w 0x22fc60e403182d2 0x187417c890d0642 0x2244f787251202 0x7448985251222) (w 0x220c2868031020e 0xbf42068484818b 0x1e0c061801f0986 0x10dc1cf890100b2)) (q (w 0x12b20a9c86f0896 0x173c0d1815308de 0x162439884c7022a 0x186400e891309b2) (w 0x12f208ac031020e 0x126426d8101047e 0x1c74329876e82a7 0x243422c8625064e))) (q (q (w 0x32320b8c1070e5e 0x5c4484417b872e 0x38d407c880302f6 0x244c13e89110c32) (w 0x4544838107003a 0x5c611f81531202 0x48c42981310295 0x242430c80ff1a3a)) (q (w 0x4c611f880302f6 0x4c4486872f154d 0x41c4018327005a 0x1b6c363827d1222) (w 0x7448986d91046 0x3e411f8171191a 0x122420f41318202 0x273c65c864b033a)))) (q (q (q (w 0x2041ca817b0106 0x8fc07f80f91006 0x54c09883f10202 0x45400e891304fa) (w 0x1b400589ce8103 0x2bc059803f047e 0x67403e827b0f82 0x16d4694844b10de)) (q (w 0x3534422890d101a 0x18641de81070d76 0x45448381070062 0x1644097859b0abe) (w 0x130a018c01d1226 0x40426d8387047e 0x20409780311202 0x244c08a8907018a))) (q (q (w 0x12ea018c50d003a 0x143426e82670692 0xc601884330932 0x2a3a036c7211a09) (w 0x1b4c38c8d610492 0x28cc6ef40818e42 0x31629a83988107 0xd2208ac2490cd9)) (q (w 0x1d846fe412f871e 0x26d450483790c4a 0x54e15b89648263 0x5c638e86af0561) (w 0x24d20c8c5670bb1 0x2e220f1c2bf0436 0x2fe40ef8b9504d2 0x77c5458aa084a3))))))) (q (q (q (q (q (q (w 0x78c57342d98382 0xbf60ef8bf903de 0x34343c983ed0739 0x1a244a480c90cda) (w 0x12c4ad860701da 0x289405b87d50202 0x70c0e081df0d7e 0x6ec27b8a55172a)) (q (w 0x2fe40f1823d05fa 0x6ec5ca891b02a6 0x23a17ecbf905fa 0x61c6c7408f88e6) (w 0xfb421b85c2830f 0x342c1308ccd06f6 0x2a042fe8d730d66 0x67c2a288c286f7))) (q (q (w 0xe1e1d98e24833f 0x290a1cac4a30db9 0x30435b82c5016e 0xa82060c2870bbe) (w 0x8240e485f30452 0x30414385df03ca 0x17cc11482a683cb 0x2f2c10441c98392)) (q (w 0x79430180b70392 0x30614385df0182 0x7344cb89b11791 0x7960f483ca8393) (w 0x72406087650d0d 0xdaa0e4c2870bbe 0x1a1a0f4c5f50bfe 0x7940f4c1e9039a)))) (q (q (q (w 0x3060e480c10bbe 0x25620e4c3b91c49 0x255c4a588a917ee 0x3740718686854f) (w 0xe4e1c985f086d7 0xe664b2803912e5 0x24444818b451105 0x12ec29e8242874f)) (q (w 0x18821d8c49b097e 0x85a103c6df040e 0x233448842178576 0x6921dcc909121a) (w 0xefc2f141a58c92 0x1a8c2ed84cb073e 0x20f44da85eb0bce 0x210c3f2883b137a))) (q (q (w 0x26ac11b8a16877f 0x14d42a0884a8797 0xf3e08c8166879b 0x8fa203c7250de9) (w 0xbc43c5423f81ce 0xd460748350881b 0x85220fc4df0f39 0x1cec53842158936)) (q (w 0x10ee30586ba8873 0x85a065c5970195 0x185421242178c26 0x9c639d8270884b) (w 0xa2222c3a10899 0xd944994029833a 0x7ee0fd824e8893 0x1c2127c60b0ded))))) (q (q (q (q (w 0x7ec129407182da 0x7ee1b2833a82db 0x2ffa06bcc8701ad 0x94400f42539746) (w 0x94e2bc82528677 0x3ec51580650a2d 0x246412988a501ea 0x24845fc860f061e)) (q (w 0xe4060833b1256 0xcee15b806f003e 0x9b410d868305d9 0xd9458181ee86cb) (w 0x24b45fc8a550376 0xadc19d8251003e 0x364219dc01f00de 0x1f8c4de8327035e))) (q (q (w 0x244c49b8731074e 0x7c01c84a7056a 0x36ac45141af8676 0x26f44eb86c106cb) (w 0xe9c5bf87e3059a 0x2f8415a89111106 0x7c19d8039094e 0xa3c6c843a7835e)) (q (w 0x564294804106da 0xe9c108874503ea 0x77c5088c070ca6 0x6bc382801f0bbe) (w 0x9dc476869a835f 0x30044e684790e8a 0x77c15a83a7803e 0xcec037801f035e)))) (q (q (q (w 0x6be15b833b0372 0x6e61478d070d0d 0x210219dcb951b21 0x1b64174444d8712) (w 0x9e418942e98e5a 0x115e5ef87c48627 0x180a230cccd14bd 0x11a63558acb0476)) (q (w 0x11b6007800919c9 0x45c006c00d0d0d 0x70c440411b8236 0x2aca239c5df18f2) (w 0x1b24417870f0a5e 0xfae3bc87fd07d6 0x2472240c03912bd 0x120e494891b035e))) (q (q (w 0x1092243c6c915b9 0x16b411b8673084e 0x23a244cba7142e 0x37c56c407d80fa) (w 0x123623f8ca4811f 0x17d224fc42b14cd 0xe5e0e283971b66 0x1acc14681290411)) (q (w 0x2d7c5158d908253 0x128e2478dfc8943 0x1b0a255c60d0031 0x2cf44c544ad89ce) (w 0x12b44b380190c1a 0x169425288f7132a 0x2de44ab89750d7e 0x104c41044b18dde)))))) (q (q (q (q (q (w 0x26d450344c787ba 0x15143b844cb9412 0x126c29a8346899f 0x77c0b185ae868f) (w 0x58c2698de489df 0x28445138abf087e 0x1acc14689c90d86 0x117c4a244f583be)) (q (w 0x25d403388790316 0x373c3068c7712ae 0xc74134898b157e 0xd046c8833b18ca) (w 0x294c4d381df09ea 0xcac2588981133e 0x12c40d789a2863b 0x24ac12889108683))) (q (q (w 0x268c15b82b5003e 0x140e294856489eb 0x2c22297c1c503ed 0xf1c44d454b9a12) (w 0x1c7c5df827e878f 0xc9c1af835b0436 0x9fe18e84f48437 0x1a9200cc31d0031)) (q (w 0x2dd218ec4f50682 0x9d40fa83610482 0x283443c8067033a 0x147c4de889b100a) (w 0x255c06a89f1135a 0x26042b388f7063a 0x267c4ca80190682 0x269a00cc4f511ee)))) (q (q (q (w 0x27c27a801914a6 0x13d4159892b0656 0x177c20a84728033 0x267c4ab860d1316) (w 0x6413f8014813f 0x23da120c99511ee 0x41461f427f9b42 0x1afc3a6827f17f2)) (q (w 0x13d400c88f7002e 0x293a082c3410482 0x4141eb8bf90e26 0x27c35f874d0d86) (w 0x5c2538995002a 0x90427a88f70032 0x5b41a2409f8682 0x2f6c3dd84530da2))) (q (q (w 0x143c28d8813062a 0x26b46a488b90ff2 0x25045218ac9059a 0x269c2b3866f091e) (w 0x24ac0c6809f1916 0x21e403283bd1302 0x5c12084ed00ce 0x1b0c25384c50682)) (q (w 0x23dc27a8019132a 0x30c06e83c6820b 0x19402f87db020a 0x129c26286c309da) (w 0x322c4d382411256 0x6447b8017013e 0x3761a0898109ea 0xb1c4db81ab0291))))) (q (q (q (q (w 0xcf41f080cf1612 0x336c0ee82ad16b6 0x1f6c5648ce50896 0x226c40280e30b6a) (w 0x26b4286851f137a 0x159c24780b71a92 0x37404f8c8b134e 0x904495818d002e)) (q (w 0x13141a084ed1302 0x13d400c86c3094e 0x109c0b640cf91ee 0xc540b98c4f068a) (w 0x146c3dd88651026 0x1fe43fb88b90a1e 0xb344d68ac91a92 0xef40678a43128e))) (q (q (w 0x13144a0818d09da 0x904495848f094e 0x322c4d385670cde 0x5c1a08981013e) (w 0x13d400c89950d86 0x4740a1401991ee 0x17c204fc0a51842 0xae2067c3891c32)) (q (w 0x77c0fe40dd85f2 0x18c46f78df4820b 0xf2a08ec9bf136a 0x5e42db41498ace) (w 0xecc4d4416d88be 0xe0a0bcc65302e7 0xffc3cd8a310f86 0x147401889028357)))) (q (q (q (w 0x7f65bc8b3c8063 0x7f4484860d1059 0x12b448188dd002a 0x243200ac4c51216) (w 0x241200ac01516b2 0xe2a00ac0150dde 0xc400b41fd80ca 0x2aa018c015120e)) (q (w 0x9453f4241882e 0x228213fc6b10f5a 0x2ae2156c5691b46 0x41c47d818d0006) (w 0x5448385670d72 0xae647288dc8007 0x20144eb85fb1ae5 0x54483818d19c6))) (q (q (w 0x240c35c810711f6 0x1b0c26e858d002e 0xae44898015120e 0x24246cf88dc85f3) (w 0xbe40fc890d04be 0xae426e80311206 0x63448086c3002e 0x41c47d8015120e)) (q (w 0x97c48141f98d72 0x1b0c00b84dd0062 0x23ec00a8907031a 0x200a12fc6b9020e) (w 0x293c5af804b017e 0x1afc6c887130672 0x241427680031226 0x41c47d88dd04be)))))))) (q (q (q (q (q (q (w 0x1b0c00a89070d72 0x177c48486b31202 0xf0c60b400383f2 0x9e4266837d03de) (w 0x1f5c43787f30892 0x271c40a845b10c2 0x29444a289ab0142 0xc3c22286c90ace)) (q (w 0x77c3938d911226 0x241c47e890b0d7e 0x23744828017002a 0x23ec00a8907031a) (w 0x243448486b9020e 0x241c0c6815c84bf 0x1ae408388fb002a 0x15bc00b86c90062))) (q (q (w 0x364407f830f1146 0x97c6458913003e 0x176c2ef8003121a 0x5448381f90d66) (w 0x105440140039202 0x7e60de8cb08063 0x2d407d80f51006 0x2be448988dd03be)) (q (w 0xab4451818d091e 0x24141de83290a3a 0x5c361800309c6 0x41c47d8015120e) (w 0x159c6a1425f8d72 0x1afc15887131226 0x284452786b30ca6 0x237412f839f03be)))) (q (q (q (w 0x138c1948905031a 0x241c3618003077a 0x5c08388fb002a 0x19440140038d72) (w 0x3ec08286b3152a 0x3d4262801f1b22 0x10c08140159146 0x364408286b3051e)) (q (w 0xc3c00a814f003e 0x243c15b88fb098a 0xf0c40e40178006 0x55c4dc8429007a) (w 0x228c1928014807b 0x20342da803d002b 0x2184432878f0fe6 0x5c3858ba710ce))) (q (q (w 0x159c36485110a42 0x1c48882b711f6 0x5e4858003121e 0x5c2d880d9003d) (w 0x5e2b380071222 0x23ec00b81770029 0x244c001890f056e 0x275c24f84cc802b)) (q (w 0x1c488883b137a 0xbac19d40178aea 0x2d740df8b3d07ae 0x77c082857d074e) (w 0x5c35d801f0b82 0x240c2628421018a 0x5e001890f035e 0x177c19d810f0251))))) (q (q (q (q (w 0x17042be83a7037e 0x77c001890f0d76 0x37d410a8b84807b 0x1e641fe862f1046) (w 0x228c1a188fb0622 0x1c2410589090abe 0x4a450b8da91b56 0x43c329865d0412)) (q (w 0x1abc359828d1392 0x5c36488fd1216 0x26f441e89bf03be 0x240c01e883b13ae) (w 0x243c0038911035e 0xc21940178006 0xd0c3b988a2818b 0x20ec4eb8017018a))) (q (q (w 0x1c48881df007a 0x5e48388dd121a 0x177c28180431529 0xc945ff88a2807b) (w 0x2f841088357061e 0x93c16688830342 0x242c01e8909171e 0x243c36484c511fa)) (q (w 0x26fc33789130006 0x77c41d89d7107a 0x354c1de89071ad2 0x5400b80071222) (w 0x2374001890f1226 0x81c59a8802807b 0x1ecc67f8347070e 0xd92021c5df180e)))) (q (q (q (w 0x275c4de80fb02f2 0x10c4e686bb1076 0x240c01e890111ba 0x5c3378907035e) (w 0x243c4898007002a 0x15e468740c58006 0xdcc45183b901b3 0x8fc40184c301ea)) (q (w 0x220c2a28771018a 0x1aec41d824f137a 0x23740218909139a 0x19bc01e890109ca) (w 0x241c0d78903002e 0x242c0038911002a 0xc487891311fa 0xc6418b81aa802b))) (q (q (w 0x1c2433d851d0af6 0x1f942438df3142e 0xe044df811d13ae 0x376441e883b1086) (w 0x189435d83b90802 0x27342ed86c90ca6 0x102c4888a4f1212 0xef404483af117a)) (q (w 0x7448188fd1216 0x243c48681df120a 0x84c68840178006 0x302c0698dd91c5e) (w 0x4c43128487171e 0x26d447e890b0d92 0x243c35d883d137e 0x170201ec3790006)))))) (q (q (w 0x241c01e891100aa 0xf6001890f0d9a 0xc2021c003114d 0x10c47d805501f2) (w 0xf448485df01e2 0x240448686cd120e 0x7448180170eae 0x243c4898015120a)) (w 0x5448288290006 0x2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16711581748),(2,279805884528888644087987830792),(3,16980017239),(6,981897982155833478),(8,119860593524871),(9,119860593524883),(10,139650057035828),(11,1144046258828419124),(12,138546787311701),(13,107598235323386771133341701),(15,168),(20,66498041319241612252029068),(28,16979255381),(33,12080128052),(36,139649050722388),(40,139648648118398),(41,1787969188669833225),(42,16980385985),(54,1148557009375371469),(55,66527433515093),(56,386578382959305066761281567924922548912145),(58,16711868617),(60,3579091739248268337184),(61,1013429776953188485),(62,61964864567030738534408327),(63,132505044328614),(64,1148557009375445212),(65,9408965510004764786860),(69,1139543211641413806),(70,14056873898312282480669),(71,990910679572783251),(74,131402243891334),(76,188025011920983),(77,115465919361883271978532942),(78,12953469103),(79,3914970572460414878002624829989001),(80,563003285842878496),(83,1585336894333091871),(90,17114169513),(92,9445872500154771898583),(93,896314743211597958),(95,5050857321971706349257379367362612),(96,1876149),(99,812187197062818173496804843588),(100,76775644847480476873769104),(101,77380661366789332052598982),(103,8449626711988192723080),(107,63473212974262819592171896764212158494),(108,1540300898193563679),(110,9445881522745444384941),(118,9187505485976468881481),(119,116560313417877),(121,8412688192242479177875),(130,12953395336),(132,1139543211977056432),(133,484580867950477526198262923973449409314862),(136,2150128559605231334346751075393563),(138,1144046262788145343),(141,7600977380114030616710),(142,126035202730826948493983789),(143,1013428127752904905),(144,7969961829774847975622),(145,119859250970779),(147,1153027620096835756),(149,86441664509200697687007261),(151,118211795820741),(152,1032479775865302696978226421780),(154,14093884496544566468639),(155,7379490355938111651974),(157,132506319446217),(159,66800826099900788803485832),(163,1720466325644230707),(164,14093884498192760496175),(168,1135032458544029763),(169,136353669611585),(170,3189150858733464753756798055739965689267740701),(172,11812520069),(174,38387896215219308503482400),(175,68007944125088694094856325),(177,1017932826287669417),(178,137454323122354),(182,12987016787981905420305),(183,626472621138436791010299740193),(184,1148548761762906278),(185,15973556359),(189,8449599695888791535749),(194,69218862422775455957721223),(195,4612235510914549817373),(199,8449599694788474675347),(200,124834577955048838641868832),(204,1148557008570015937),(207,9445746392766927315089),(210,9445872497405053116589),(214,96768164659336),(215,123703179010133),(216,131957302001805),(218,8892402629996791210129),(219,9408915955563980447878),(220,1031434827600306310),(227,136348301197342),(228,15168364679),(229,1062975419295572101),(232,139102516584605),(233,12544240884268099248157),(241,12819341489),(242,1851527),(243,139102516093015),(244,8449626716384896630918),(245,995412629462950021),(248,1157564208629350464),(252,905318644200030341),(253,7221384604042931439805398319177732),(254,7969930301278451474565),(255,136903627440212),(256,116561118134325),(257,140200551743647),(258,17114734785),(260,12483674284),(262,114861087508177387602190381),(263,1013428677844287695),(264,1157531218985951398),(267,32945590051500394952376348),(269,77380661375783883769118864),(277,567044850418962585529831628948),(278,13490004103),(280,10551960975468025610271),(281,106115557138601),(284,16644571189),(288,62871706672328035255042184),(289,98966516703367),(290,76775645059170552631640265),(293,309517654655852345189689081929),(295,7646782895130054720405976321114141),(296,12953493673),(297,4686035992510107992095),(298,1116971880478941217),(301,140199612194981),(307,990910679573217413),(312,76473450484232698465886397),(313,9445872508950126370961),(318,1148557007496159389),(319,567040921078029975302104744073),(322,9445872482560639369390),(332,107598382910851810972835861),(333,8458074322377402419127344983253045),(339,945862966101698952407162617921),(350,1031432078955454612),(352,1126024165750972603),(353,9445872508950931841197),(357,130857052070095),(359,1139510223205376148),(362,14020088505352482988085),(363,9408852905719020175553),(364,12148088965),(369,15237582624165011775561),(370,876630),(372,140203907621083),(374,8855464081656862548032),(375,9445872502353861918877),(379,563003285574426655),(382,954862638684512340),(384,1851590),(385,14093884491595489370191),(387,1135012671898681500),(388,140202900906191),(390,9408979025751919280321),(393,596749970716030616178789703825),(399,106115691282591),(400,140200686117036),(405,16712081601),(407,851279296895164548),(409,586846752337617685906125824068),(411,1860077914092740695),(413,106114818867369),(419,1031448024424554697),(420,14430019716),(421,13490069641),(424,125908377051269),(433,136905372737751),(435,1860056470931382303),(436,12138466567739165966416),(437,99516339626118),(438,109411205955716),(439,116008275722372),(440,124804368744580),(442,9445872497403442348204),(445,343046002966324819533008994723478249906273),(447,124809201172684),(450,9335074942122001604804),(451,15168249991),(457,8707894651365021622478),(458,1017933924859789459),(459,8449599694786327117957),(460,1139547059529613432),(461,1026932878649892996),(462,1026937276964839556),(465,7896071221203576725568),(466,1585336894332993567),(468,981902929958609095),(472,8080646798915438805127),(475,1121528811319894176),(477,963883583378350214),(479,7646879450825861865342468115472420),(480,15973638342),(482,5213208214222250455147510632882324),(485,1720444885033271343),(486,9150598491986426708088),(487,67102393593621030745907342),(488,7121289985950399856799),(489,972891882211803271),(490,257520848090801439051752808456),(500,37782510954693660795731988),(501,34712080154089011957989825642064308485680303390766),(503,112709740839044),(505,113809252466820),(507,1139528365549494324),(508,120406322233476),(509,138554573168781),(514,4612235510914549719069),(515,140204712779969),(516,1153060608063275196),(518,869294245831614633),(525,57126431012789236640964640),(527,1085491219684466884),(530,4132570614954423861292),(535,1031445275377049801),(538,96768365830279),(540,9335137994714801250492),(541,206716307120229),(546,436896997912944672),(548,14648255077280830267396),(550,132506520756425),(552,626466576952128180762808254664),(555,1148550411231822017),(560,8892222455771368235156),(564,1148555909662122156),(566,1630343),(576,1139536064278200407),(577,9150598488138068787264),(579,14020097521898996146268),(580,4259921471596003735290311135680224814906687532),(581,1026931228040044679),(582,72846082454832482526281868),(584,12987079847173117173777),(585,12101573076290862874641),(587,188022797295635),(592,963868188134670469),(593,12544240881519320178708),(594,9482761497890326970464),(597,636352261478005777130817495113),(600,138555177050236),(601,9335083938325132976273),(603,68010194893606652984156305),(611,68916926151808524284928198),(613,126034354072502719557697556),(615,8302007727800288780421),(624,9187491980683735875782),(631,1085491769574293673),(632,871584748436961944105837625376),(635,12819202207),(636,76473450452711899523522708),(637,136353803845685),(638,72846082630499809720066185),(639,126035128804232467466305562),(645,9445746381771072979101),(651,92918531539076),(660,1144046262116933801),(663,1031421083033600133),(664,1873550777609060432),(665,1121513969188143201),(671,8892362084954687479977),(677,851279847322017949),(684,1135030266232471708),(686,4612235516962065334301),(694,15369380015),(699,279807698323500492044639010848),(703,2555846082063747991168796903096350),(705,117658348593286),(706,63477776521383864667638425931248664608),(716,7969961829225025052831),(719,14161526950),(721,1144036915261579422),(723,123709756727497),(724,38388006967742993730805780),(725,77380587588826833874542796),(733,1139533859148005463),(734,869294245563146388),(736,12886376569),(744,68010268667072701447536797),(746,309519165702428384634585186336),(750,4686036011203483730014),(753,911192180528506421730907848784),(756,13134590742770001485897),(758,77380550699842283129659564),(763,285879952189649323800356369704677015495351146732011564),(766,16711868629),(767,1031448573777313925),(779,110512731136135),(781,9298240007366002417800),(784,1144052860663316666),(787,881479806750249125659288428580),(788,472931481980879768735627608084),(793,1153027618217631889),(794,32038895664264827462058000),(795,4685909894469455093780),(803,1711436585126076507),(806,1080994217999302828),(807,1135039063399170237),(808,1135037413527748780),(822,1144046262788145326),(824,9445818463006959935664),(826,567041827846181653771925487748),(827,932355636939006097),(831,999917878962176135),(832,9445872508950931742894),(835,9798992004),(842,15168225391),(843,116561118437460),(848,37782326446705681499455508),(851,9445818459157327061168),(852,1130524467044843668),(862,1116972980930379829),(879,1144046262788087982),(881,8449599694789079015572),(885,37783433354946641343717405),(892,1139536611954204808),(894,188024743452742),(899,1062975420302393508),(904,117660630065238),(906,1153061709118578910),(913,626470505961037424157638836400),(926,940872212773717115899065573449),(927,54708505568571483497242653),(929,846764701413171340),(937,1144046262788169905),(938,869298093987987615),(940,1860077914092716119),(941,1751958533056086060),(945,1769972931565568044),(947,972894630655205523),(948,37783101282031965672382500),(949,77380144799411771899830473),(950,3547445),(952,8117540287063193264261),(955,32039670540121858879045636),(960,2892057),(961,31435023117833409923285000),(962,3547417),(963,106114818867366),(966,3547421),(967,3547423),(968,1153027618821636253),(970,188022595969055),(971,14794766178158820032578),(972,14942340130748496445506),(976,8080646798916378140820),(977,132506252222621),(979,945824577910313303324905447468),(980,990910679572979859),(982,8449559153044570308740),(983,9445872506201683009693),(987,1148557007965921437),(989,3547457),(990,3252551),(991,8412530547011919970436),(994,1148550411231822000),(995,14020088513049668362285),(999,1585329197751697425),(1000,3514697),(1003,14610298737421724516418),(1004,864771401797632064),(1005,1134987379439861884),(1007,963850593599782998),(1010,3481969),(1011,3449173),(1012,1117002668415320073),(1013,314474553079768617940953825316),(1014,586852495510515058780119662724),(1015,140754602696879),(1017,3449175),(1019,3514711),(1021,1135030266232430748),(1023,1067478469435760787),(1024,959376134184804486),(1025,810728206269186100),(1030,3514721),(1031,38388006895682650913603616),(1036,3449189),(1037,8449581680390569533588),(1038,32039854985043498058178566),(1043,515044718533180521813973803150),(1050,8449626720235536687237),(1051,9335065928324669931654),(1052,8892362091552025682056),(1055,4686036011203080978492),(1061,1117012568181407864),(1064,7121298999746992775313),(1070,36558191927280464109599749622318907532),(1073,1585320401323089951),(1076,725166955476254736),(1077,711654512695975969),(1078,131405532577964),(1086,7708197100478707265419444872773700),(1092,9445872513898264404125),(1120,2251609936497299083896645445173292),(1122,66498779238544706290983045),(1123,77380587498748243787415740),(1125,309519165702428384634584989728),(1127,4685909895568832315421),(1128,125908377215140),(1129,98966516703364),(1130,1711436585125765173),(1137,1031423831812767891),(1138,124259176874153),(1163,38388006841633956350369812),(1170,981897982156210240),(1176,9335169515514951745656),(1179,1148541612990996637),(1181,945897415875457571913424764975),(1183,1116972980930379896),(1186,6124891042956400263200),(1190,9150666049822886010953),(1191,1080989268317249641),(1225,9150454357554480742416),(1227,1031448572972146821),(1229,4686035998005518393373),(1237,1720444885033271358),(1239,6383316631413488566420),(1241,107598235323386772274618404),(1242,3416421),(1246,3383639),(1247,3416445),(1250,37783433354953239219109920),(1251,37783433323428041827393568),(1252,15973376166),(1255,544759509646406076895413289100),(1257,1153061709319864540),(1258,12544348973408069525524),(1259,3383679),(1260,3137917),(1261,38388006873161902521286687),(1262,7969952822025367494789),(1263,314474553079800153584981114928),(1265,9445818447062430515375),(1266,1144046261915467942),(1268,1031430429688012936),(1269,8006751685094735937600),(1272,423388948346871828),(1273,9150310206077084893214),(1276,110512261333127),(1277,1085460430070096008),(1278,123158188687456),(1279,38387453493361538668937248),(1280,53199193144132843315757192),(1284,3416405),(1285,1085487370991116421),(1286,1585329197751713809),(1287,29319919527919614859722784),(1288,15168225449),(1289,1117003217701371920),(1290,1017919074673950784),(1291,1720444885033402462),(1292,66498779238544706425299091),(1293,9445818439365111021737),(1294,74961259836229473207877752),(1295,8892303534860459868296),(1298,846776247426293908),(1299,106115355779241),(1300,7969952819276588228756),(1301,105014703153288),(1303,1153060608666992819),(1304,262470492037476332793191841836),(1306,869298093988085920),(1307,117110606307475),(1311,1026935627428962436),(1312,9335025395928627650708),(1313,12617949332),(1314,972890232944377992),(1316,9150490364358582894712),(1317,314474552120465855868293079069),(1318,257522057164249056065618214932),(1319,15973531817),(1320,1860079563360182359),(1321,17114800321),(1322,17114325164),(1323,3514709),(1324,17114833145),(1326,1085493417432424617),(1329,77380587521269540660576461),(1330,96768365756551),(1334,9445818439365110866080),(1335,8043730788922128744582),(1337,1085473624411127944),(1339,14020097521897922011165),(1340,1126004373065261210),(1341,38388007008281438160666684),(1343,1031448573777617060),(1344,16711852233),(1345,277332120402534598015944507438),(1346,3137879),(1347,3449161),(1348,257520848090832965900827885576),(1350,257520848090832965900962103304),(1353,9298240002969432588484),(1355,139100905971886),(1357,37783433305410893599178784),(1360,12148048020),(1365,62870636653085369849487502),(1366,137454121795771),(1367,139100368904339),(1368,139100368904325),(1369,1711437685778645084),(1370,12544222866021097578525),(1371,1711437685778513980),(1374,8412616123095850721344),(1376,12987016787981905764384),(1377,1531274456680013877),(1378,1153054011731607725),(1379,1544788004811014176),(1381,140204578291884),(1383,125909249695949),(1384,98966516178965),(1385,8449568166842304348296),(1386,3121493),(1387,77380550699847784177467564),(1390,14020088513050473963612),(1391,1085498366040080493),(1393,14020088513050473570349),(1395,12617949348),(1399,9445872508950931792053),(1403,8449581680389965119635),(1406,37783433354950489835978772),(1409,12886270016),(1410,106115557138606),(1411,106115020071060),(1412,103915996954781),(1413,4685909894469455093792),(1415,1157562001888608368),(1419,1080949679992774677),(1420,103366241173637),(1421,99517749108884),(1422,16980582641),(1423,16980582593),(1425,105563586043937),(1428,626473226597592430477972045996),(1430,1585335794821480477),(1431,8449599696438547423365),(1435,96718234826099057001496593),(1437,76169411045732989051043988),(1440,8449424030210194456708),(1443,116558702747780),(1445,136904298913985),(1447,99136086640974748803276808),(1448,117661570236615),(1452,16712081633),(1453,1144019871287582878),(1455,14362591365),(1456,9408857399971791863974),(1458,1031442526463664276),(1459,8855464092651978825812),(1460,130857253396681),(1462,12617949317),(1464,136353871331448),(1465,1148555359034204353),(1466,106115557081245),(1468,16711950537),(1469,1013431426018943123),(1472,9445746381770133455005),(1477,1153027619291398301),(1479,14020088513050473963580),(1481,77380144799411771899838671),(1482,12953575596),(1484,12752142511),(1486,1153027620096704657),(1487,109960827576452),(1488,77078171670992086292332664),(1490,140200686010534),(1491,4686036011203080994878),(1493,103366240837765),(1496,123155973701728),(1497,1031448570488758405),(1499,124807187701924),(1500,9445881516149314232496),(1501,124806717800596),(1505,7822131125819338842196),(1506,5030428809146035444571228785328188),(1507,5030552625516973389041000359534712),(1509,16040476847),(1510,1153060607123431581),(1513,1148555358832672879),(1514,314474552120375782775898505247),(1515,11946737727),(1516,42540427933789595742189732397735125202),(1517,4686022481711024578591),(1518,4686035992509906690079),(1519,140203907358897),(1521,8892344072204908036231),(1523,12752142471),(1525,139101174472878),(1528,1153061708312854707),(1531,14093884498192089227295),(1532,12752167081),(1533,9445881505701738938527),(1535,14093884498192089202719),(1536,8412616116501197168692),(1537,140203907162248),(1538,9150346260715983110264),(1539,15973785769),(1541,107599010140684363212816420),(1543,206716307021897),(1552,106115355779217),(1555,64079746868077093224218708),(1556,1657386792460812336),(1557,38388006895683750760792096),(1558,136353871233054),(1560,314466089898014508338383159316),(1561,77078171589914098054824056),(1564,62871780364728738858016908),(1565,1085493418036633764),(1567,11342741640),(1571,140204712902849),(1574,539803519761609985081052635269),(1575,1720444882952609823),(1577,118210385412126),(1578,14130629332913497563162),(1579,9335065929974743187652),(1581,14020097521898996146236),(1584,98967322140813),(1587,1711436584052031547),(1588,1085491767493886121),(1591,125906229469332),(1596,125907236200617),(1597,633901773084911525537613578372),(1599,139101174407316),(1605,17114800369),(1606,990910129817288852),(1608,14020088513049668231213),(1610,108312969494662),(1612,631425591586668714559125586110),(1613,76170185763930494244798588),(1614,140203907399846),(1622,16175087791),(1623,1153027620096835759),(1625,1148548762098712766),(1627,1139540462862303419),(1628,1148550411030372524),(1629,117110941851805),(1632,9150670547930928717944),(1634,68916741670855888258367620),(1636,65289853509024612403519621),(1637,1144046262788145329),(1638,132504440135849),(1640,38388006895682649101434911),(1641,9445872508950931742893),(1644,77380144799411771899814089),(1645,12752167047),(1647,111225787599528250737033264),(1649,12987070831177568526368),(1650,13355860100),(1652,38388006945224996063715360),(1653,869294244891959444),(1654,66498779337646440900370566),(1656,1144031963700273247),(1657,972891882211819653),(1662,153940822065172),(1663,15369552041),(1664,38387896273767753061204000),(1665,66498484090639526938181777),(1668,11946811551),(1669,959366238379032733),(1670,1144046262788169902),(1673,1067478469435760772),(1674,7084310912915574169664),(1675,7674638256168252850309),(1681,14966915271),(1683,140754200207561),(1684,1585320401457192977),(1685,515044718053547161499015979150),(1686,117110136406173),(1691,38388006850642802590851092),(1692,8892344072204908527752),(1694,9445872513900143747292),(1695,139104395731104),(1697,38388006954232195318456352),(1700,3579091739247999860768),(1703,1080989266169765993),(1706,3579091736499086139412),(1709,792726454156722311),(1710,250093207781356229803358027796),(1713,4464580493531446640672),(1715,37782510954696409709248544),(1719,628942455813101224312129699972),(1728,52896666541324006669254792),(1733,17114800353),(1736,12752142505),(1737,14093884498193632993367),(1739,1157557610485874752),(1746,140200686010537),(1749,14094852773213029195807),(1753,1022438075987951764),(1755,167),(1756,7896107245602079424593),(1757,1441928),(1758,1085498366040055973),(1759,139104932864215),(1760,111225344864159682557190192),(1767,96768366002309),(1769,954848888547090453),(1771,2150173130585465956269840052797468),(1772,113945944521174806136946767),(1775,1148555359906676908),(1777,1540300897388216351),(1781,136904298799297),(1782,9445872508951536042180),(1787,106390158108042179981795401),(1794,8707894637619850805385),(1795,66498188942734347585355909),(1797,869298092913451057),(1798,115465033918169381509677135),(1803,1116980127755960440),(1806,136350113235064),(1811,13577312604388730724423),(1813,1720444882952626235),(1815,119688268305299409180672066),(1818,1153061709118423233),(1828,4686035992510108016671),(1834,1116978477548609557),(1835,1144000075715485717),(1842,623994323798500117755466940549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e46e781011005 0x5c2e081df04ee 0xc4878015120a 0x9c0e5401591ba) (w 0x9ac10f8e0500d6 0x2d40df81ef187e 0x5e0ef8cff0096 0xc48782690b81)) (q (w 0x170200ec1df03de 0xc6401828f174a 0xf6001890f0082 0xfdc1df86251221) (w 0x1aec001890f120a 0x369414788030202 0x300c486804311f6 0x740d981bd007a))) (q (q (w 0x3004480890903be 0xc4878015002e 0x19a4691871c803b 0x1acc146820916c2) (w 0x7452a8d910d5e 0xc200ec1df002a 0x7424580b503f2 0x54001890f002e)) (q (w 0x2b2c556400383be 0x106454940158412 0x1b4c3a8401d8be2 0xe00188dc8063) (w 0x1b9201ec279003d 0x10e29085ad0806 0x14ba044c49d0dc5 0x18cc10d40c580ca)))) (q (q (q (w 0x2a0a069c731126e 0x6542e840f18a22 0x29b400f41078b1e 0x4a65828002821f) (w 0xa0abc47908ad 0x28dc64d417985ea 0x1e1a0cacb050b7a 0x6520d5c287081a)) (q (w 0x79c0d581d703ba 0x6ae39c8a62832b 0x28020dfc1e70901 0xe6a014cb750052) (w 0x72e25e84c109d2 0x59e101859d02cd 0x14c20ebc2b30005 0x12bc57e8a090ce6))) (q (q (w 0xc7c1e741dd8a3a 0x30ca103cc2104de 0x5c29442138b2e 0x1f6200bc1df0562) (w 0x2a6a10ac7a904ce 0x282416f8ab50d3e 0x86e28e85b7100e 0x2c5a10fcdeb12f9)) (q (w 0x147431b80c3160e 0x258c4d080390032 0x8fe529897d12e2 0x13ac27184e9076e) (w 0x97c1db895284bf 0x644b3425f8d86 0x97c001426f92ea 0xab66f5895284bf))))) (q (q (q (q (w 0x294c44b8a771341 0x295c42b88f30f22 0x64247851d095e 0x25c44b180d50072) (w 0x25f436284e309d2 0x39406f86868573 0x25c407f88b485d7 0x25c217ac5670ade)) (q (w 0x3541f482f980ea 0x25c2188ca8112c6 0x5dc45a80ff13e2 0x35428e82f50622) (w 0x1cac4d08a8112c6 0x25f415c8737133e 0x97e12f8953055a 0x97a156c6c914f5))) (q (q (w 0x15bc618425f8656 0xbd62b383e88573 0x572188c51d1615 0x5762b38d490d3e) (w 0x13ac27184e9047d 0x8fe19589530d86 0x267c17a8a531341 0xbd60b480d50072)) (q (w 0x97c17a8a8112c5 0x8fc001832b12a6 0xbe41958953043e 0x7aa10fc32b12a6) (w 0x3dc34387710b32 0x3de26d849901fa 0x3f60f3803912c5 0xa0f5c3ad07b9)))) (q (q (q (w 0x97e479823f84a2 0x97a17ac28f0d0d 0x87e10f899d056a 0x267a12fc2511a9d) (w 0xad400140fd81fa 0x18c03b802885f3 0xc7607c86868633 0x106432843298202)) (q (w 0xc5688dd28683 0x223c0d7888c8687 0x7c12882f886b7 0xd241b683dc84a3) (w 0x28c217cc10101f2 0x32ec001434991aa 0x13043ff885c86c3 0x52c35685090592))) (q (q (w 0x30606080028593 0x23da1b2c49d0205 0x6564ba826f032a 0x275c40684891565) (w 0x20f441d8845137e 0x20fc35d82e105a6 0x149444642d38a4a 0x2f7c1ac43818a3a)) (q (w 0xe2e50d801e8707 0xe2a1d3c5bb12d5 0x6fc4b6438b8e76 0x1d8c3d8831a837f) (w 0xeb634484ee8637 0x4a1dbc5df0d7e 0x71400f4395872a 0xefe26988e48773)))))) (q (q (q (q (q (w 0xf1e2ef86c319fe 0x27521dbc3b70d85 0x275c6c943cf81aa 0xff6258898087ef) (w 0x6e21ffc03912d5 0xedc1e38017070e 0x5e2ef801f180e 0xf5c665825b187d)) (q (w 0x28443018163087e 0x3d41b8416383be 0x7e410c8b5b13f2 0x6e63598d9103be) (w 0xa045af839d0ced 0x77c10881b909ee 0x3644389866d07da 0x7520dcc6b31796))) (q (q (w 0x4320fcc33b078a 0x16c440887850686 0x96e678886b0702 0x260c4578a4b1121) (w 0x9bc12d895d12d6 0x2c7c1a787430006 0x2d6c11182210376 0xdc407a80b703f2)) (q (w 0x7d430b804f00ce 0x1c4c0dc8dcf03de 0x2de454081df1796 0x364418780750d7e) (w 0x19e36181630d66 0x86411e80b503f1 0x145c61f81f5016e 0x293c1d983d70942)))) (q (q (q (w 0x58c3598d9100ce 0x1b0c35f8b7900ea 0xefc508406783be 0x1c4c05ac2b10d66) (w 0x58e35f86c303be 0x2d636181df0169 0xacc49682b918a5 0x5a44fe820101aa)) (q (w 0x155c015802f0286 0x19343808c3f0a1a 0x2d6c3a68061058e 0x8440f180c9067a) (w 0xca416c8dcf0006 0x77c26e84e101fe 0xfb418786bf0d86 0x1aac08a844307ea))) (q (q (w 0x92436f8a110d62 0x5c0338163016a 0x1c159891c8193 0x2ca20dcc74d0006) (w 0xb3c15084b90432 0x6e6276874d0372 0x26cc251860d12e1 0x26346d588b083f3)) (q (w 0x275c15381f912da 0x1df450489b5137a 0x392445841f98efe 0x22d2100c96d131a) (w 0x26f44eb89a11b56 0x128c52687e30c1a 0x293212dc379091e 0x1da430685270eee))))) (q (q (q (q (w 0xde412d82e512e2 0x39244ac405780ae 0x15c4a588a90503 0x15e0fc810d0402) (w 0x246448e84ab1241 0x22a20fcc923124e 0x15c0ba88ad04b6 0x13dc01b81f90402)) (q (w 0x2dc0d9821906e2 0xbf451282a10186 0x139c2ed842105b2 0x78c0dc87350962) (w 0x1acc06481df0422 0xfb436f8a110d56 0x194c0b18249022a 0x19c35f86c3016a))) (q (q (w 0x3b44a44037802e 0x96e0fc891a80af 0x6e4273803703ae 0x1afc0ef821103c6) (w 0x1aac08a83ed0d86 0x92436f8a110d66 0x5c0338163016a 0xd3c05740378192)) (q (w 0x2892064cb5b0446 0x32410481d5057e 0x1ac28b80f5016e 0x373c0f781f50082) (w 0x343435f81df006e 0x2d41248115088e 0xde00b806702c6 0x246c00384e70e99)))) (q (q (q (w 0x290c0eb81f9123a 0x8443618103016e 0x2d40f181df0d7e 0x5f43c1416380ce) (w 0x21c430680cd08ba 0x249c48c8921110a 0x2c6c0a180030566 0x13c01180610042)) (q (w 0x56c51584f719ca 0x78c0b180f502c2 0xe7c35f81df0422 0x1b0c05a804b09a6) (w 0x1fac4ad402180ce 0x56e4b6897112ee 0x22ec45487eb1155 0x26820b0c8b51162))) (q (q (w 0x123c5ee89990956 0x252a0b1c15b01da 0x3b20dcc9490502 0x6e40ad81630402) (w 0x12c40e5825b02c2 0x2bc55781410e9a 0x1d32076c2cd1a56 0x3b42e581a9155e)) (q (w 0x32419d81d50546 0xdb40d980f5016e 0x846e781ef026e 0x1ac405a86bf03be) (w 0xeec220843707da 0x12c03386c309a6 0x7bc135806a8043 0x12064c1df187e))))))) (q (q (q (q (q (q (w 0x2464490891f0c1a 0x5a402782b3124e 0x32410c89af03ea 0x13b4260850d0ff6) (w 0xe7c36181df0736 0xc03383bb07da 0x2d7c1b680b71636 0x362c19883390246)) (q (w 0x845298ddf14b2 0x1aac35883bb07ea 0x2724691804b09a6 0x2d401b8a4f0c06) (w 0x5c0ef80670d86 0x8656384cc800b 0xde4628a190d0d 0x92a033cad50e79))) (q (q (w 0x1a1a064c6250c1a 0x32a076c771011e 0x7a065c667076a 0x6840694005800a) (w 0x14ac03381d281a7 0x2c2415140678c4a 0x37619380dc8247 0x3543f181dd07ed)) (q (w 0x1b242b3848f079e 0xacc195891e826f 0xeb4301415b800a 0x2dc672416183be) (w 0x1a240f18a4f1486 0x1fcc266416397f2 0x2fdc2bc839f10c2 0x3e459d896b08c2)))) (q (q (q (w 0x7d40208371016e 0x2ec4457816102c6 0xa1c0ef8bf905b2 0x1b0c58e866f094a) (w 0x1d0448f8c8b1306 0x56c00188eb0d7e 0x15c4ad415b800a 0x56c5ac800480af)) (q (w 0x16c44e380f082b7 0x159c6c981490322 0x203442689d70d92 0x197c1bd40f190ae) (w 0x24b431b891c8293 0x64628e82b301aa 0x6e6403885f0b09 0x342c3df8d0916bd))) (q (q (w 0x35ba0e5c28701ce 0x345466680f51a16 0x27ec1cf81ef1b9e 0x21c444284cd04f2) (w 0x21846948b2d0fe6 0x29442b389ab100a 0x2d448e830f0556 0x24ac39380170bfa)) (q (w 0x2c0c0ad83bd0e66 0x1435f874111be 0x7e6299815a83bb 0x145c52786891b9d) (w 0x3e4361810109a6 0x237c58181dd03f2 0x1435f8741077a 0xbdc07d88a483bb))))) (q (q (q (q (w 0x2474399892b02b6 0x1d040ee891900ea 0x152a100c0050d7e 0xc5918b6d050e) (w 0x3d40c88d490fb2 0x2294247851d0e4e 0x1ccc495815b05ee 0x1435f8741123a)) (q (w 0x56c2b3891b0402 0x77448c8075123a 0x64600286bf0e82 0x642100c42d0849) (w 0x1d040ee89191502 0x7e20c8c0050d7e 0xdc40b041dd894e 0x1416c86c30202))) (q (q (w 0x75c0b0c0f90d7e 0x75e0ee801f0322 0x2cea0eec8e903fe 0x38405fc0bf08c2) (w 0x58c0fa80410a2e 0x2fe40b086c300ae 0x5c001828705b2 0x1afc3a0873302b6)) (q (w 0x64415981df000a 0xa02bc1dd03ae 0xacc3ed80c3017e 0x10d40278061021a) (w 0x34a443c89fb04f2 0x2d43be88050d66 0x77c52886c311ca 0x6344ab85670e82)))) (q (q (q (w 0x1ccc02b84c504de 0x56c0c880050d7e 0x1435f873311ee 0x75e1598190817f) (w 0x34b468581bb0291 0x169400b84ed0396 0xa1c35f873302b6 0x222c0a4c0050d86)) (q (w 0x159c2628191030e 0x2fc364805702b6 0x4320e5c1d70006 0x1a8c1be83c30036) (w 0x133422485b500a6 0x1fcc40684970992 0x219c43088650f0a 0x111405087d70f4e))) (q (q (w 0x3c43e381b9136a 0x221c4498895138e 0x61c0c686c90ace 0x75c00181cb0292) (w 0x13142b380bf0d92 0x56c337801700ae 0x23a200dc191000a 0x3d407d87df05b2)) (q (w 0x56c0c3856719e2 0x9bc36481910e4e 0x1afc399801b1502 0x38c6134053800a) (w 0x38c4474057911a 0x30c05b86370fbe 0x63467140bf8a3a 0x215c4068d0919e2)))))) (q (q (q (q (q (w 0x634407888e81e3 0xb3455b80f11612 0x3c628e82870546 0x2f9c678818d0c51) (w 0x3c406180bf01f6 0x48a05fc2870a3a 0xa1c66d8b9900ae 0x36c0864057911a)) (q (w 0x20743bd80010076 0x125c26684230f2e 0x2514430877d0fe6 0xc3c15789ab066e) (w 0x6344e380a100ae 0x2584497895f0ace 0x1b2402980bf12b6 0xa4c03a8a8104de))) (q (q (w 0x1c9c399815b002e 0xef40c880050d7e 0x75c00140018036 0x58447c40018002) (w 0x449682b30006 0x1435f87410e4e 0x13dc5af806a802f 0x2d413682790082)) (q (w 0x13a426e81ef187e 0x77c36189690092 0x1afc393800111f2 0x118472b401b800a) (w 0x7d41f4858307ae 0x1440b18cf10c2e 0x13b4001897705b2 0x6c25382b3002e)))) (q (q (q (w 0x1b0c0c688f903be 0x1c9c0008b0f125a 0x56c2d286bf0e82 0x21f2000c0050cde) (w 0x1631289b5137e 0x5e00180e719d5 0xa6a00dcae30691 0x189400281310952)) (q (w 0xffc4ae40058c1a 0x179435180c88077 0x1e82024c8531032 0x1ec67940518936) (w 0x11bc231892480a7 0x2ac10e808680af 0x44006406b8162 0x15245bd8539001b))) (q (q (w 0x36009800c80f7 0x4e3128049090d 0x1f2c2278e270791 0x1dc24240499056) (w 0x2d6004811b028a 0x4a05fc65513fd 0x29ba009c3790c1a 0x144c03c40c98022)) (q (w 0x183403340798ac2 0x14ec2a6800c80cf 0x3c6148839481b7 0x23a08dc46f0019) (w 0xbcc00141238a8a 0x51616286208263 0x2a20a4c3f10b55 0x2c6400140a9812a))))) (q (q (q (q (w 0x14e2d3805282b7 0xa0b0c65315bd 0x11d40d540e781ce 0x646145800282c7) (w 0xa0d5c73b0585 0xa8400141b98376 0x72e15280028377 0xa0ebc2a30005)) (q (w 0xaa400141dd85e2 0x3ae14980ea83f3 0xa071c0e30005 0x3a400140e181c2) (w 0x7060e0800281d3 0xc2a0ffc2870005 0xa2400142118526 0x70e0e18002843b))) (q (q (w 0x73a0e6c1cd0005 0xa4c0ea41cf8526 0x926149830683ab 0xa125c2930609) (w 0xbfc001425b853e 0x9e6573800284d7 0xa140cab10005 0x2a8400142879612)) (q (w 0xa2e5d580028513 0xa148cb1b0005 0x2a5c001429b9676 0xa865db8002853f) (w 0xa151cbbb0005 0x31fc00142a591c6 0xaa65218002854f 0xa079c0f30005)))) (q (q (q (w 0x342c00142ab93ba 0xb0e14987ac8573 0xa162cc6f0005 0x33b400142c799a6) (w 0xb665e68002859f 0x3ba172c8010005 0x8cc00140ef8526 0xbc64f480028467)) (q (w 0xa179cc790005 0x2d0400142bd857a 0x7460e8800285fb 0xa17fcaaf0005) (w 0xa4c2e04305932e 0xc2e1ba8002860f 0xa195cbf90005 0x2bbc00143318df2))) (q (q (w 0xcf634080028677 0x1a1a1c3510005 0xa4c46940078526 0xd463d480028693) (w 0xa197c293065d 0x28dc00143758ece 0xe061498c6086f7 0xec20f4c1e90005)) (q (w 0xdac00143958526 0x90e149824286d7 0xa13fc29304fd 0x854001439d8e7e) (w 0x6560ca8002842b 0x19d2001c25f0005 0x44b2425f8526 0x98c5ba809e8527)))))))) (q (q (q (q (q (q (q (w 0x7c27d823e813f 0x6a131c6b9047f 0x153c006401b9276 0x44b943ad8a7a) (w 0x1c74018871a8763 0x174664893e8063 0xeee04b8a12876f 0x46a1dfc30f0655)) (q (w 0xfec383411b88c6 0x3a401a84bf0787 0xd61ba893f039a 0x736280840f1095) (w 0x1a1a1e2c7711439 0x137c24c810104ce 0x87c49343c781f2 0x126408f800c8793))) (q (q (w 0x47e1e385410a6a 0xf1e29b85470751 0x24a200cc0390031 0x8521ebc001060e) (w 0x24942a083d70202 0x126426c820f0b02 0x150429a892487d3 0xfc41eb821487e3)) (q (w 0x136410783e90cfe 0x183c2ee420f8932 0xbcc32989191242 0x104c4958691083e) (w 0x24a42a385b90832 0x1624496855f0002 0x161c2c0892508ea 0x33cc48c421587ae)))) (q (q (q (w 0x135426885170c1e 0x30407c89210202 0x4494855f174e 0x424130833c85e7) (w 0xefc179892b1b2e 0x24b423a83d7042a 0x161c2c089250b12 0x24641228b68842b)) (q (w 0x4494861105da 0x17c28b4245924e 0x15c52281fd01f2 0x160449283af09be) (w 0xc1c1df40578b0e 0x42a0fec0011252 0x15c6038921157a 0x194c32b8655122a))) (q (q (w 0x1c2c386869d0d9e 0x26d44eb8c4f03fa 0x91435d883d1076 0x83c48d8215124e) (w 0x162c45285870abe 0x44948589125a 0xad4060405791be 0x7b40f1815a8217)) (q (w 0x3e41948d150382 0x21c41eb81ff0656 0x77c0858abd0926 0x21143e883bd11be) (w 0x83c48d86110d76 0x42e0008929124e 0x137c26b86b11429 0x13140858919075e))))) (q (q (q (q (w 0xd6c44c410b80ae 0x37639280dc83bf 0x7b61c4863b0be1 0x17e2015c02b0109) (w 0x282c1f340858386 0x83e24e8cc483fb 0x1aa10acdb91ac5 0xe4a122c3ed08d6)) (q (w 0xbb62ad837f0c72 0x126c40d80230691 0x103c23c846505da 0xbce1c683e307ba) (w 0x141440d80bb02c9 0x3141a440bb8936 0x9fc40d416584ee 0x9fe1c680650046))) (q (q (w 0xeac1e680bb05d9 0x234415a82f3089a 0x20e42ad40bb8002 0x97c358805f03da) (w 0x90c1ca881b09f2 0x2ee1c680bb0012 0x1ac424e883501d5 0xe3405d84bb0986)) (q (w 0x17c50f80108177 0x126c161836f03da 0x12ec597808f0d62 0x612047c0bb071a) (w 0x324161836f08ca 0x7aa0c2c38d093a 0x1af2008c01108ca 0xf742f8868b1a4e)))) (q (q (q (w 0x206c06f836d06e2 0x153c29e8011030a 0x7ae1c680bb011e 0x14f40f5827f03f9) (w 0x23e1c680bb011e 0x324008830507e5 0x28a440d80510d62 0xe34047837501ce)) (q (w 0x12ec23c82ec80a3 0xfbc1f9836f07ba 0xe34047837506da 0x11c41e9405180a2) (w 0x1ac415540118022 0x4402840bb860a 0x4604780bb071a 0x7c042868f03e9))) (q (q (w 0xfe41e98045009a 0x23c00883750176 0x8b41f14045871a 0x2ec00883f9008a) (w 0x461c6808f06ea 0x7a022c1c3003d 0x126c064404d8a7e 0x1cbc3534051893a)) (q (w 0x1041f0408f84ee 0x3260ca892a8177 0x29e20c2c49b0309 0x141c65c80830492) (w 0x295436c853d0a02 0x34040b089c48107 0x157c65941618d92 0x7a0f5c6610b62)))))) (q (q (q (q (q (w 0xe3425c82b5057a 0x12c05d41fd8022 0xe1c07885168177 0x18f40e7813b18d2) (w 0x29fc017838d0be2 0x612017c5df03da 0x1b8c53f81ed0772 0x7f41c6802f1b66)) (q (w 0xbc162801e805f 0x116017804481e3 0x11453f80bb06e1 0xbc07880e101d2) (w 0x2ea017c38d009a 0x29241784045871a 0x38742c1404d803e 0x72a05dc2890686))) (q (q (w 0x4ee35980f181c2 0x11409d8343127d 0x29fc00884e9005e 0x2ec6ad88f4808b) (w 0x17e402283db0d1e 0x4426d84e9005e 0x70c47a4045871a 0xbc00884e9008a)) (q (w 0x2ee21c8238808b 0x119405d82710471 0x13a401786391262 0x22da05dc0450022) (w 0x62c0bb88771872 0x278c39789a5101e 0x33044258b7504ca 0x143429e813d0282)))) (q (q (q (w 0xb04108413b859a 0x177c0f682390276 0x136c4b984e512fe 0xbc05d89a3096a) (w 0x884022801109d2 0x156c09d824a827b 0x14140a286db03da 0x25fc110813d0d56)) (q (w 0x268c26d897309ca 0x44274802f0176 0x32e44d2413d808a 0x156c0c08501101e) (w 0x14344bf813b1132 0x7aa09dc2cd1346 0x215c42589a5101a 0xb5429e82bf101e))) (q (q (w 0x27ac124824b031a 0x17e4311863d0276 0xb3409e8c3b14fe 0x25fc25383bd071a) (w 0x143426d897309ca 0x13a401780bb1346 0x2e8209dc0450022 0x1cbc65c87170a02)) (q (w 0x9ec1e8413d8642 0x62c0bb8877116e 0x1b242b389c502d2 0xacc494813d134a) (w 0x17e435586230c7a 0x25fc1c68c3b14fe 0x143426d897309ca 0x13a401780bb1346))))) (q (q (q (q (w 0x4ee09d80450022 0xc4c13d8c4d039d 0x62c0bb8877116e 0x4f64258cc102d2) (w 0x5840a2c277003d 0x1b242028899027a 0x21da09eccc10ace 0x111c0b4818b015e)) (q (w 0x8646de822302c2 0x153c660884b027a 0x159c20288990a7a 0x4f628689a50d92) (w 0x2ee435581cd1c69 0x18f410c85f10d36 0x4ec09e872f071a 0x25cc02280bb1346))) (q (q (w 0xbc272897f09b6 0x23d20b0c01109d2 0x23d2047c55b011e 0x153c4258bb904ee) (w 0x1cbc0b08083011e 0x25cc272897f027a 0x2ec4d1804509b6 0x4ec00884e9005e)) (q (w 0x11400884e90472 0x4427482388107 0x1cec6f6408f808a 0xd7c09c83488177) (w 0x6143718b9506b2 0x297402280830d4e 0x23c13b81c5071a 0x24fc5248a648273)))) (q (q (q (w 0x159c2028899031e 0x4e439789a50d92 0x13944bf81c504ee 0x268c02284db12e6) (w 0xe34041808f0176 0x23d400884e9005e 0x2ee00884e9005e 0x44274802f11e9)) (q (w 0x3140c78c048273 0x13a45ca81650562 0x1acc022802f0022 0x18f40418a7f1b66) (w 0x9dc1c680bb0bf2 0x1d22008c08f0272 0x12dc083800d0966 0xd1c2a2811b033e))) (q (q (w 0x226443b88b709ca 0x5fc0c4817512fe 0x5a40088929031a 0x48c1e9893e805f) (w 0x46c272838d099e 0x132022c97f068e 0x1ac424e883501d6 0x13941c684bb0986)) (q (w 0x136022802f12fe 0x9d440d83810785 0x345c01a813f0156 0x5a41c6800900c6) (w 0x1394017833f02de 0x24c00883470236 0x21dc4bf804d079a 0x22640b588b702fa))))))) (q (q (q (q (q (q (w 0x2dc57b4035808a 0x1ac02e868700c7 0x15041e68093006a 0x5f445b8877009a) (w 0x46c022889902d6 0x5a44bf84e5068e 0x11606f8af6806b 0x81c21e83b707bd)) (q (w 0x1362338093178e 0x12ec076807d00a1 0xe34022804d075a 0x62c43b802f02d2) (w 0x60444c8177116e 0x3ec45b4045806a 0xda026c03502ee 0x5a402686870632))) (q (q (w 0x22dc0c58877005e 0xd40c0889902ee 0x50c0528ad2809b 0x81c1738119087a) (w 0x119c0498bc71842 0x5a402683ad0972 0x22dc0c58877005e 0xd40c0889902ee)) (q (w 0x10f45694045808a 0xbc0b480b1040e 0x63c1d6809308ce 0x21dc0c08899008a) (w 0xd40bb88b70316 0x59c3a3835c809b 0x2bc5558141063e 0x119c049804d013e)))) (q (q (q (w 0x45c0c783ad0aa2 0x22dc44c804501be 0x62c0bb818110ee 0x5a401780350b4a) (w 0xa5c6b3402f8022 0x20443c2810d05fa 0x2d944b9816d0ad2 0x2c00780df00d2)) (q (w 0x143443b804f005e 0x444ce85511346 0x75a01ac54512fe 0x1acc6b382cd052e) (w 0x1e140868a930ad2 0x2d944b988631022 0x268c286802f071a 0x15144bf80110aa2))) (q (q (w 0x1360728a48808b 0xfb40278035008a 0xd40c7804c806b 0xac53f405d8776) (w 0x1746d989cf0456 0xeec1c68035031e 0xae45b83f507da 0x292201ac0df0099)) (q (w 0x23d202ec00f0012 0xac02e8e1700ca 0x17c19781308057 0x9420e893f029a) (w 0x36cc0288a7f0be2 0xeb40c7838d0dc6 0xeb40c7804d0056 0x193c0eb402b8056))))) (q (q (q (q (w 0x23d4008838d010a 0x6442a78551009b 0x14611c80e7031e 0x154454986b30099) (w 0x39c008838d0a9e 0xc14524404d8472 0xe34028804d1b66 0x112026c23901ce)) (q (w 0x19449f818f0a9e 0x22dc027801f00be 0xd4026802b0326 0x1a1c28680888057) (w 0x284c02f80650f9e 0xd6008899d003e 0x2924022c065003d 0xd2028c063009b))) (q (q (w 0xbc1a4810d0f02 0x114272897f009e 0xac44c80cd00a2 0x38415288f48057) (w 0xae0228a490056 0x7a200ec5df0039 0xb941678db3093a 0x186a01ac38d08da)) (q (w 0xe3404283310822 0xe341f088f50022 0x186a01ac0350056 0x23d404283310832) (w 0xac008838d006a 0xd1c08d83e6806b 0xac1c6897f09ca 0x8e4082801e80a3)))) (q (q (q (w 0x7202ec0350056 0x271200ec011071a 0x283a02fc6c90ace 0x1bf2031c9c50d3e) (w 0xdc44c4065873e 0xb3416f887710d2 0x26fc40286ed0f9e 0xcfc03287f1137a)) (q (w 0x268c2d286c71932 0x9d400f4037933a 0x1a60cb80b300cb 0x1d44018866917f5) (w 0x20343e7887700d2 0x80c01b86e510ae 0x18c2af8569116e 0x26742d2805f134a))) (q (q (w 0x23d2018c39f1346 0x63c34380e5072e 0xecc01885251132 0x33c20e84110c46) (w 0x234454985f1044a 0xac017838d0bbe 0x25cc01a89a30022 0x76028801d085e)) (q (w 0x340a015c56705a5 0x674462402f8a9e 0x7a018c55105f6 0x1914006403584ba) (w 0x1460e0801e806f 0x17e62d89d917ed 0x126426d812f0975 0x268c28e829280c7)))))) (q (q (q (q (q (w 0x6dc30240698002 0x3154385406b8c06 0x20e0fb801e80fb 0x7a042c1b9003d) (w 0x76c00f408983c2 0x27e513801e811f 0x1bea052c233003d 0x7cc00f40b797b2)) (q (w 0x316539801e8177 0x22a017c02f0735 0x139409140cf813a 0x6340ba88ae81d7) (w 0xa2c0af814281db 0x63443a410580ee 0x946c082b0820f 0x72c03b84f7050e))) (q (q (w 0x2ec4071829103ae 0x3b40c48107031a 0x2d2076c16903fe 0x11ac23b847b00f6) (w 0x38c03b8d17091a 0x3ec11d86870122 0x7fc19a82b101ea 0x246071810480f7)) (q (w 0xa1c04880011c39 0x5d445b407b80f6 0x5a4076807b0002 0x443b407b856e) (w 0x1ee15b807b0312 0x9e2048c17f1131 0x404840b5810a 0x6203dc07b056e)))) (q (q (q (w 0x1d140874091879e 0x416671801881db 0xc32083c19d0c65 0xbdc00c410f8da6) (w 0x4660ff8786822f 0x1c8a091c1370031 0xc4400c411f823e 0xa60cb8028825f)) (q (w 0x53209bc49906c9 0x9a400f41398592 0x4f6136801e8277 0x7a09fc1bd003d) (w 0x18400f414184c2 0x16e02d801e80c3 0x7a0a1c1d9003d 0x7d400f415f83de))) (q (q (w 0x5865f882b0803f 0x3b20b2c001127d 0x322076c19b064a 0xc72064c2b5056e) (w 0x4fc5ca4167804a 0x8220b5c0bb0562 0x28a0b6c13d0282 0xe4473240a3825a)) (q (w 0x4041e2412d8772 0x12642a884db1482 0x5d66db8ba482df 0x2d3a0bfcb510601) (w 0x6164aa88770fd2 0xfe059803f015d 0x20ec0c4cdb70eb1 0x65e1dc815e831f))))) (q (q (q (q (w 0x17fa0cfc089003d 0xd220dbc5df0772 0xa340b541b984ce 0x4ec01a81d50412) (w 0x5ae6db801f0176 0x57a01ec03d0161 0x44bf413d827a 0xac40f1815e837b)) (q (w 0x70e0428b948383 0x6b20e2c3270705 0x22406241cd8366 0x23c0b041cf845a) (w 0xdc4e941618cc6 0x66408780db0b22 0x36c26880b6806f 0x12643698407188e))) (q (q (w 0x14dc0064037806e 0x161c5c940b78a8e 0x1a4c1998698821f 0x32b40a086070bb6) (w 0x246a0ccc08f0cbe 0x18405441d980aa 0x136406540a98012 0x1f1456284688197)) (q (w 0x70c13c41db8cb6 0x70e0a280a506b2 0x2d20f0c3af05ad 0xe8c48d40b584d6) (w 0x147410a897083d3 0x5845ba41eb80de 0x2f4a0b0c327038a 0x4ec01a8dc11596)))) (q (q (q (w 0x6b20e2c357049a 0x21420f6c2af03c6 0xd428541ef80ca 0x7a20f9c1a106be) (w 0x7a648c89270c22 0x76c18484750019 0x1cb42c487150d56 0xde400241db85d2)) (q (w 0x5d43598300800b 0x1acc06e801483eb 0x36dc0ba87ef0b3e 0x1aa00ac725064e) (w 0x1acc6db81f50096 0x4ec00f406b82ea 0x5d43578b7281bb 0x1440e0827883ef))) (q (q (w 0x36dc07c81010d0e 0x247a0fec2b503fe 0x1143434203856e 0x643884207845a) (w 0x253c0f5421183fa 0x7a60f480c100f6 0x2ec0fc822d0b05 0x295419c80850382)) (q (w 0x7a40ff8db70562 0x80c0fe82b50422 0x12c2c1829083d3 0xac464e8a550672) (w 0x7f415a81ff1b6e 0x7fc0ba41e983d2 0x7a615a81e903d7 0x7f60f482b70215))))))))) (q (q (q (q (q (q (q (q (w 0x1ae4108c2b70905 0x8420fec1e903fa 0x7a435c81fd03b6 0x1a5c0edc2b503d6) (w 0x7ac48d41e9867e 0x76e0ed82b503d2 0x1a1a0f4c2d118cd 0x5c202dc05b00c2)) (q (w 0x7f65ba8171811e 0x84602283b90105 0x5ea01bc725006d 0x94448c421581ca) (w 0x36ec0b3815e8433 0x59e08081451b6e 0x1c0205fc56b017d 0x15bc61642218d5e))) (q (q (w 0x8ce18a8c2c8457 0x1aac3328acf0019 0x84a11dc69b0d26 0x6b2036c08100da) (w 0x5942b683b91766 0x36dc2ef81c913ca 0x2e4087800c8103 0x12f2006c73902c6)) (q (w 0x1474495410f8372 0x8ea0b1c91b123e 0x2a220dccd3d0c72 0x32ba02cc37900b2) (w 0x4041754213806a 0x33c17781b10272 0x2224357816f0426 0x24a417d850d0f5e)))) (q (q (q (w 0x3e404040cf8566 0xbac0bd86868273 0x1c14007808082f7 0x3c07c817a801f) (w 0xacc06781f10a1a 0x1a1c7038c8c801f 0x674017408185d6 0xdcc54487e90062)) (q (w 0x5dc08082eb191a 0x22dc22c894d0ade 0x3c0b780ff12aa 0xbec06781f1133a) (w 0xacc494897f0a1a 0x34f436a81b8801f 0x4e40f8808b028a 0x1c1415989290a1a))) (q (q (w 0x194c165884a805f 0x188c104867b034a 0x1c0c20482130dae 0x1f944ce81490dfe) (w 0x178a018c3a51016 0x1acc11084d30c46 0x195c0aa40cf8562 0x2e5405f89ff0416)) (q (w 0x126413380cf061e 0x20443c7856f0302 0xca41d2880b0fca 0x6cc67e81ac817f) (w 0xb345f5829d006a 0x275c6db8147017e 0x204440287850eda 0x3fc45b856f074a))))) (q (q (q (q (w 0x18c4aa894d08b2 0xacc494850d133a 0x604291893d1322 0x3c44c80cd12fe) (w 0x312017c001005e 0x40407c816500c2 0x34fc07f808f034e 0x1434007802f0116)) (q (w 0x3e00082b31252 0x3c4d2806d006d 0x415989290a1a 0xbe3828138801f) (w 0x1942658db70399 0x2a2443b8807009e 0x11641bc80590b6a 0x1664c4899d129a))) (q (q (w 0x1360b580f90099 0x35402c806392aa 0x8ac07f88b702ee 0x3c4b2802f805e) (w 0xacc000892912fe 0xbec0a2812680b3 0x143402c81f10356 0x3c4b2851f1132)) (q (w 0xacc000892912fe 0x147c3db889880b3 0x1644d2850d1252 0xacc4bf800f12ca) (w 0x7240bd400f8002 0x176c34a40598bbe 0x2a342f38577073e 0x25543f48295129a)))) (q (q (q (w 0x2624026862518b6 0x26d44df80f900b2 0x5dc22f8491100e 0x41c45b88770ade) (w 0xacc494850d01fe 0x149444c851d12ca 0x3c3a389a3133a 0x166382800112fe)) (q (w 0x231403b80610051 0x1fa41ea40298326 0x562036c95510ee 0x2dc40a2808b9b6e) (w 0x49e1598929017f 0x1620a4c4db0ee1 0x61202cc001024e 0x10c4215894d06d2))) (q (q (w 0x3dc014857f12aa 0x24f44c884c5029e 0x5c207bc215133a 0x231403b8b750152) (w 0x432054c19d00ca 0x20ac3c289b50532 0x9c0d641279066 0x38d46468355192a)) (q (w 0x2c0ba8db70d5e 0x7f20a7c0e50012 0xc9c33d81c50ca6 0x43414b8b8e82ab) (w 0x49c3c289bf0d3a 0x53c0aa88331056 0x8544c486250fd2 0x253419380a9077a)))))) (q (q (q (q (q (w 0x1c72054c215133a 0x2a2432983730d52 0x21dc3f4818b0aee 0x166c196802901ee) (w 0x267422c80e5134a 0x8540a48955129a 0x11642af80a88053 0x5dc4ce814912aa)) (q (w 0x25c03640a9916e 0x28c43cf8e2704b2 0x337c11a820d0eb6 0x26d44df87e511aa) (w 0x15dc2da88071016 0xa445b81770152 0x24f44c882b31252 0x1644d285110a42))) (q (q (w 0x267422c89890c4a 0x8540a48955129a 0x14744b285251132 0x44bf800f1346) (w 0x582014c3290a1a 0xacc49480290e5e 0x3c4d185251132 0x402c89a512fe)) (q (w 0xa61338b70801f 0x259426c84990a1a 0x1544d188990a56 0x16600782b31252) (w 0xa626c84990051 0xed43438ccb032d 0xc040e480f90c06 0x31a036c5df1b6e)))) (q (q (q (w 0x1dc03080b30896 0x21dc3de806516e2 0x1f2c02484931c5e 0x13144a68379000a) (w 0x25940d0893d1322 0x2624312850d0052 0xacc49480551346 0x24a40368063133a)) (q (w 0x18e00780590566 0x24a403180d300b1 0x162031c00f0566 0xacc494800f0f46) (w 0x4ec5ca400f80c6 0x1660d081f31716 0x43a007c001001d 0xb34018834f019e))) (q (q (w 0x16c0d681b3053a 0x3e406681a700ca 0x20443b6894d08b2 0x51c24c880b0fca) (w 0x259407f88b70ade 0x26244038a0903a6 0x20144eb8db7134a 0x4e402689551582)) (q (w 0x267444c8181001e 0x432031c97f002a 0x4fc5b840778fd2 0xa741668a35012f) (w 0x19402d81ad0366 0x15bc0a3806300ee 0x1db44eb80ff116e 0x2b0440888050f0a))))) (q (q (q (q (w 0x269409c804d12aa 0x6044ce800f002a 0x3e444c80cd12fe 0x203427840639b6e) (w 0x29dc0368857009a 0x26740c0800f0e0a 0x1342ea89548153 0x3c059c1b71312)) (q (w 0x284c4c981ac818f 0x116422f81b312aa 0x31c4b2821b0d42 0x26945d28329051a) (w 0x18c4d182df0152 0x6044ce800f1b6e 0x18e44c80cd12fe 0x1acc146886d0c11))) (q (q (w 0x6b404b8b950562 0x1e1403b806500b6 0x1344aa8ac11022 0xed46db813901f2) (w 0x2674007803701b6 0x357201bc0cd0302 0x2624026895508b2 0xdc4b280150272)) (q (w 0x25fc0c0899d001e 0xde0318899019a 0x268c16f80b30651 0x60403180370ab2) (w 0x26744bf800f1132 0x29041a780ce806f 0xc408082eb0102 0x36dc09c80f9129a)))) (q (q (q (w 0x22dc053880b0fca 0x5bc4aa80ff08b2 0x126413e8551134a 0xbec4ce897f001e) (w 0xbc00a89a48063 0xdc4bf803112ca 0x262431289c4802b 0x269403686c90ade)) (q (w 0xa54465402f933a 0x262402689550baa 0x2ecc05d4031801e 0x5d435980310772) (w 0x2674007802f0652 0x3fc45b8db702ee 0x564bf80151346 0x9cc0478b950509))) (q (q (w 0x51423e834b018a 0x8e40b38014805f 0x43c06583cc802b 0x136424c806d0e62) (w 0x19540384031802a 0xde22e867b0cae 0x1946dd80f900b5 0x24f44c8803710ee)) (q (w 0x22dc42a87e512aa 0x21643c680cd01fe 0xb7c4ce86250dda 0x3c00a80551346) (w 0xdc0fb89a4806f 0x25540188989129a 0x1b2018c0151132 0x2674033898903ee))))))) (q (q (q (q (q (q (w 0x5402a89a31132 0xc64aa803112ca 0xc400a85450051 0x4c03689888053) (w 0x1544d1800f134a 0x25944aa899d002a 0xc406989290052 0x52007c0151252)) (q (w 0x114096401383c2 0x4c036804c802b 0x24a405f800f1252 0x2bc04a81b4801f) (w 0x2e541138229007e 0x68c5ce835f064a 0x34e2009c74508fe 0x1a1c0228083192a))) (q (q (w 0x3e159800e8053 0x2e408483a9023d 0x131a018c4df0e72 0xebc0294037878e) (w 0x19402d81ac807f 0x3e000800e809b 0x62443b88051419 0x1d1c2928899020e)) (q (w 0x16942b380071346 0x3c4b989a5133a 0x6e42b801a80a7 0x33408681890ef9) (w 0x68c2bc88990fd2 0x25cc0b489f30342 0x24a44d2897f001e 0x180c335817e80b7)))) (q (q (q (w 0x18e2ef8db713ca 0xd4c0d64067801e 0xcc0168027029a 0x226402c82eb0982) (w 0x1fa40be810c804f 0x6cc026802d90ee 0x21643c2876d053a 0x267406682df18b6)) (q (w 0xa0c1478e1d004e 0xc9407d82b10b3e 0x612013c0551346 0x194c0f78601073e) (w 0x21944d58a17061e 0xdf42ed81fb0fee 0xa5444c8c0b0bce 0x20545c782cd05be))) (q (q (w 0x15e40c4884d0f92 0x25cc4c88027116e 0x25344d286c9001e 0x26744c4862512aa) (w 0x9e6db80551346 0x20ac42f8a570035 0x145400284a30092 0x259406a83790a4e)) (q (w 0x26244a68625004e 0x268c364805b00ce 0x24f4029897f00aa 0x25cc4d2899d1322) (w 0x3c4aa89290a1a 0x25cc00389a2800b 0x2834509401b801e 0x159c0c4816b100a))))) (q (q (q (q (w 0x2694091896500ba 0x57a019c00f12e6 0xd342c180bd135e 0x8b41588325172a) (w 0x5ac0228a49051e 0x6840078db700b2 0x2e6410882f48093 0xe1c4f28323006a)) (q (w 0x43a01acdb70bbe 0x14ac4b284e5093a 0x5ac44c80451492 0xcc4bf80350092) (w 0x1400d89290a1a 0x2622002c2b3133a 0x136007803580c6 0x15042a28093104d))) (q (q (w 0xd5c1af83cd0b8a 0x14e0328325004e 0x226402980cd0059 0x9c2bc8545116e) (w 0x1342f0818900b6 0x21643c2884d1252 0x215c4068df712fe 0x269400d86c90dd2)) (q (w 0x25cc4aa899d000a 0x2b0c4b24027801e 0x1ba442987e7004e 0x1b24002800f12e6) (w 0x17da013c9a50036 0x21544eb82e30fca 0x18343128add109a 0x25cc4c8893d009a)))) (q (q (q (w 0x2694364899d000a 0xb74168800f12aa 0x18d2026c01b004e 0xddc4ef893b0926) (w 0x1f940338989129a 0x214c42a89d7150e 0x18ac22a86e5109a 0x26740028991009a)) (q (w 0xb444aa89a50d92 0x9e00d802705ba 0xce024803312fd 0xac418783251789) (w 0x5ac0228a49051e 0x269400789731b6e 0x2262024c6e1003a 0x7402482df0066))) (q (q (w 0x36dc4f240498dc2 0x38340f48a31045e 0x26f44eb88570bbe 0x18b43f18a571312) (w 0x123c57e84af0c4a 0x24f4024896501aa 0x1400789731322 0x269400d86c9133a)) (q (w 0x1cc0be81328093 0x5ac44c8a13019a 0x1b9442c878d0066 0x2694364899d0c56) (w 0x6c370801d000a 0x74019899c809b 0xb7c44c801b0dc2 0x24a40138049009a)))))) (q (q (q (q (q (w 0x123c57e40338036 0x18ac019896501aa 0x3c4b980270092 0x6c364899d000a) (w 0x262013c929134a 0x3c4b9884d137a 0x26ac1e5831a8067 0x15c44de89d70f2a)) (q (w 0xcc24380348093 0x269400d899d000a 0x1ba201ac00f004e 0x1364d286c90066) (w 0x744c4803315b9 0x1f8a019c6c90dc2 0x259406a84af0092 0x13416882dd0066))) (q (q (w 0x26440138495006a 0x6c002800f12e6 0x16159899d134a 0x24a4002800f00d5) (w 0xa3c103816a8037 0x1400e802782ea 0x25cc003801b1252 0x19400f401d801e)) (q (w 0x1f3c43b8db71426 0x1a40488a09100e 0x6c4ce801d12ca 0x24a40078973000e) (w 0xa3c00a8ce48067 0x5d40fa802701de 0xcc4bf801d01a6 0x140078973000e)))) (q (q (q (w 0x16159801b1252 0x3ec0af80250d0d 0x3d40a28db71b76 0x26a00ac929000a) (w 0x3444128449150a 0x10c08687990fae 0x284426877d100a 0x13c3648337088a)) (q (w 0x36dc0358dbb134a 0x19bc4c8893d028a 0x15a40bb8929000a 0x268c4aa8015116e) (w 0x6e0078973000e 0x52a00ec02f034d 0x2dd45ca80bd0446 0x27415880df075a))) (q (q (w 0x266c14789651132 0x26940228a49025e 0x8146dd807f02be 0x51400389a31b6e) (w 0x3c4b98929000a 0x6c00a88b702ee 0x57c0128b9e800f 0x5146db8dbb0026)) (q (w 0x24a4003897f000a 0x5624786ea8027 0x440af822503a9 0x544b28db70116) (w 0x269402a89a30d92 0x188c007897302ae 0x1d1400981450ce2 0x14494800712fe))))) (q (q (q (q (w 0x3c5c08898801f 0x1d140a286990cbe 0x25fc002892908f2 0x161598013000e) (w 0x7a003c1891009 0x13fa007c3e50ea6 0xe62008c5730226 0x15449440138a86)) (q (w 0x400240159346 0x6e07d8686800b 0x9601c81d90075 0x12013c20f0d0d) (w 0x15448e4005856a 0xce0ec8966805f 0x27a017c02f12e9 0xc941588357051a))) (q (q (w 0x247c5818336806b 0x13642a1800c8073 0xbe017896a801b 0x46c02b812109ad) (w 0xee1d784df0b4e 0xbc0d781e70065 0x76c4b4402f874e 0x12611f891c808b)) (q (w 0x247201acdb70069 0x98c48e403b8076 0x15d41818e0c809b 0x2f8c1c78686809f) (w 0x14e27282071a72 0x4202bc0050181 0x3c2008c4950a32 0x1400b40598322)))) (q (q (q (w 0x1660028058802f 0x16e315852d1565 0x4409a831707d5 0x26fc02d86c917fe) (w 0x16e65b82088023 0x72a02ec0050375 0x140eb4063800a 0x19e00281dc80cb)) (q (w 0x39a034c00503f1 0x14070406b800a 0x1c600280e880db 0x872039c00503fd) (w 0x1412d4077800a 0x206002817880ff 0xa1a041c0050501 0x14144408b800a))) (q (q (w 0x24e00281288123 0xa4204ac0050515 0x1414d4097800a 0x26e002829e8133) (w 0xa8a04ec0050541 0x14153409f800a 0x29e00282a88143 0xae2054c00501e5)) (q (w 0x140ad40b3800a 0x2f600282c68173 0xbfa05fc00505b1 0x1418540c1800a) (w 0x32e002833a818f 0x742066c0050679 0x141a840cf800a 0x34e002837a81a3)))))))) (q (q (q (q (q (q (w 0x46206ac005042d 0x141ce40db800a 0x386002819481bf 0xd82001c0050005) (w 0x1409840e5800a 0x3a6002836a81cf 0x142071c00501c5 0x1403d4051800a)) (q (w 0x216002808480f7 0x70a05ac0050169 0x1405240ef800a 0x1600281ea814b) (w 0x268a078c0e700c9 0x1144b240f387fa 0x3de0c18b36808b 0xac4194802303d9))) (q (q (w 0x2262084c073011e 0x1a1a086ce55122e 0x1a1a087c0d30172 0x18a089c06d00e2) (w 0x46e038811980a2 0xc7208fc2b712e5 0x48603981010236 0x48e09081531235)) (q (w 0x48c08fc11f1239 0x30404186868247 0x30ac11b80d48107 0x15bc6688d4319d2) (w 0x22940b1892b02ee 0x129c09280ff0106 0xac2060c101123e 0x1cc467830f1b6e)))) (q (q (q (w 0x3542b78c5281ab 0xadc48f80c1110a 0x147461540c18246 0x22dc4d183150ade) (w 0x40403d80ff0106 0x8cc11588ce81ab 0x24a44bf80d51132 0x30608f81230182)) (q (w 0x1a206ac0810715 0x47e34380ff80a2 0x31611681430189 0x1cc08080a5021d) (w 0x1a1c03880fe8247 0x2e40418b4680e3 0x20403981010142 0x286074811e8107))) (q (q (w 0xc7207fc0d3023d 0x496080811f80a2 0x3c2093c2510181 0x34c03840f180d6) (w 0x1904517805c80e3 0x1cec06a831f010a 0x2e545f340d38102 0x4a604080b500e2)) (q (w 0x21403b80c50411 0x5c07380f101fe 0x59c4ce407780d6 0x15bc4b28ce90c4a) (w 0x2624616812302ee 0x25cc02b897f1346 0x20a062c0c1024e 0x30406289730246))))) (q (q (q (q (w 0x47c0484083824e 0x2ada048c10101d2 0x23616d852b011a 0x412041c0010105) (w 0x257c0c4807b100a 0x322060c0570ace 0x6434b84c503ce 0x8b4346801e818b)) (q (w 0x26c06680710e02 0x22404d807081ff 0x1b5c07f4105811e 0xf6426040ff8412) (w 0x81c089849d01a2 0x3fc0a0801f045a 0x11c020803c803f 0x2a4694810310ee))) (q (q (w 0x112c00f84f312aa 0x5740d485b50a1a 0x62418784f7100a 0x1cc06781050562) (w 0x268c1cc818d016a 0x1314062899d1252 0xf602b80830ace 0x2cc04b81410bd9)) (q (w 0x2014596888500d6 0x1b8404185670072 0x4f201cc05700e6 0x36dc15884f7010a) (w 0xe448d8117114a 0x20c03982b7124e 0x1c1401e86e10e96 0x1b845e58ad68073)))) (q (q (q (w 0x15c0a08073012e 0x25e039806b0166 0x25c4b2800719c5 0x24a40c681871132) (w 0x1b243a58039133a 0x159c382803d0dc2 0x24aa003c0010106 0x268a01cc92903ce)) (q (w 0x34c00e403d81c2 0x1dc01e873b1a7e 0x268a00ec083098a 0x7410f40978192) (w 0x231a00ec007077a 0xc3c0ae850d18f6 0x2439d80d50302 0x33c038899d1132))) (q (q (w 0x131401e808103ce 0x3f44ce400980ae 0x7427980088103 0x260418007098a) (w 0x8415d82e11181 0x359c4e38c2b1a02 0x159c0c0852500f2 0x1ad4662401d8d92)) (q (w 0x149420d80708043 0x94444c81cf0302 0x1de1de821f00ee 0x1ac07880510041) (w 0x1a00bc057002e 0x7444c402184a2 0x8449e89911312 0x131403b84f3002e)))))) (q (q (q (q (q (w 0x15c0048083000e 0x226472a8d548013 0x64c0a28754802f 0x45c45b801701ce) (w 0x24128899d12ca 0x400380830ace 0x26240df898a800f 0x131404b400980ae)) (q (w 0x255450980b0802f 0x31c11e8459048e 0x6a443b850d0896 0x13dc50685b10b6a) (w 0x2d40c482b1100a 0x5c0f380bf020a 0x1c337874f0ace 0xe403d80730e0a))) (q (q (w 0x63c21d40178106 0x2400b8965003b 0x20c2b384c50032 0xadc4904009800e) (w 0x47200bc0571312 0x10c51880d701b2 0x185462d86471c56 0x26f44eb880d046e)) (q (w 0x37645d385dd137e 0x182c41e883b108a 0x1b842b381510876 0x8602b86250d92) (w 0x1941668bd70559 0x2264059806b011e 0x84494818700e6 0x20c2b380170c4a)))) (q (q (q (w 0x5e00486c9000e 0x10e02b80c11241 0x33a200ec5670039 0x74494896500f6) (w 0x5c2b380430c4a 0x400380830012 0x5e04d805a8013 0x131401e80730251)) (q (w 0x10e00080090106 0xc072802b1125 0x2262015c0571312 0x189401080e50aba) (w 0x19bc04185670056 0x10c3648009000e 0x744af402b8002 0x6414980570032))) (q (q (w 0x7601580070106 0x26244af800300dd 0x41c12a404380ae 0x15744b2889919d2) (w 0x1d1c02186250042 0x1b8433785670e0a 0x24015801d0d92 0x29a010c083000e)) (q (w 0xa4c2d480a50186 0xac00e80210d72 0x1e04180070012 0x34245f38093021d) (w 0x1c12882028013 0x1daa003c007037a 0x1ce426f8479006e 0x32a006c057001a))))) (w 0x340b68587016e 0xd8062 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,249),(1,1080989267847487593),(2,2089153),(3,1835135),(4,959372836254138527),(6,9445872508951267565769),(7,628946084324666612666122682504),(8,38094646038153790530149205543163665686983262593053),(9,9335169517714511937656),(10,1117016410968490048),(11,1139540462862188716),(12,8322211925),(13,10671505540),(15,76473450412177852804202662),(18,9335016388171966111808),(19,68916741670850387210453124),(20,72846082639502609317249158),(22,84633957858883700531634196),(23,9335016339795132284992),(25,1013426472713093184),(26,106115489857695),(28,9150544432842005995584),(29,1013420429962559552),(30,1135043459902087292),(31,1013428677844213893),(34,136353669955668),(36,136353803845696),(38,117655865049152),(39,115465033918169383254548559),(40,1351813),(41,1085491219550249106),(42,16980385985),(43,229),(44,14295531667),(46,12617924772),(47,314474553079768619039928582175),(48,9731907717),(49,11946721428),(50,12617924756),(51,12953559213),(52,12617810068),(53,14295474325),(54,14295408787),(56,14295728262),(57,179),(58,16711868617),(61,532513),(62,38387896201690913408540698),(63,12684927125),(64,1117024657305632855),(66,1417381),(68,1368199),(69,12685000861),(70,38388006913693200192905245),(71,1433767),(72,1761437),(74,12617588869),(76,9298023809293376258196),(77,16980091054),(78,15235252388),(79,15235055764),(80,103364630298758),(81,5517013501037429796842939644780552),(82,1581245),(90,2072749),(92,12617924741),(93,11141415048),(94,1153060609002799277),(99,1153060607593136300),(102,1153060609002799278),(103,16980287645),(104,120960776315027),(109,12953419942),(110,106114483273864),(111,4612231009513341788189),(113,10537312389),(114,14295769245),(115,12953559197),(116,10537312390),(117,1013427027636887699),(118,132506252222623),(119,17181843649),(121,138546787582048),(123,96718234826099057001472017),(130,16980287655),(132,968377835478876309),(133,1080987620057022528),(134,614065412278549597539829170241),(135,117110606282886),(136,2150128559605231334346751075393563),(137,14295408774),(138,1144046262788145343),(140,11946590341),(141,14295646341),(142,126035202730826948493983789),(144,1761493),(145,14430150849),(146,1761445),(149,86441664509200697687007261),(155,117112149622918),(160,16174686383),(161,11745419399),(162,16174817457),(168,1135032458544029763),(179,16174997697),(185,15973556359),(196,227057674731607),(204,77380144574166911358148676),(207,11812274311),(214,96768164659336),(215,123703179010133),(216,131957302001805),(224,103915795562660),(227,136348301197342),(231,132504641609863),(233,12544240884268099248157),(237,17114497145),(239,9150598488138068492316),(241,12819341489),(242,1851527),(246,105016045371528),(256,4132570611106133164076),(259,13490077833),(268,109959283540032),(278,13490004103),(280,10551960975468025610271),(281,9150553404306864218175),(288,62871706672328035255042184),(290,557135585493246925617446846596),(295,7646782895130054720405976321114141),(296,1581177),(297,4686035992510107992095),(311,138552828133500),(380,972895730972303492),(398,14429503620),(404,1761412),(416,1135037413527888044),(433,136905372737751),(435,1860056470931382303),(450,9335074942122001604804),(461,1026932878649892996),(472,14362280022),(480,15973638342),(484,131948912115776),(485,1720444885033271343),(516,1153060608063275196),(552,626466576952128180762808254664),(577,9150598488138068787264),(579,14020097521898996146268),(600,138555177050236),(638,72846082630499809720066185),(705,117658348593286),(721,1144036915261579422),(756,13134590742770001485897),(787,881479806750249125659288428580),(808,1135037413527748780),(835,9798992004),(963,106114818867366),(967,3547423),(970,188022595969055),(977,132506252222621),(989,3547457),(1010,3481969),(1011,3449173),(1012,1117002668415320073),(1014,586852495510515058780119662724),(1017,3449175),(1051,9335065928324669931654),(1190,9150666049822886010953),(1242,3416421),(1246,3383639),(1247,3416445),(1259,3383679),(1261,38388006873161902521286687),(1266,1144046261915467942),(1311,1026935627428962436),(1322,17114325164),(1374,8412616123095850721344),(1409,12886270016),(1435,96718234826099057001496593),(1445,136904298913985),(1452,16712081633),(1459,8855464092651978825812),(1464,136353871331448),(1505,7822131125819338842196),(1509,16040476847),(1514,314474552120375782775898505247),(1517,4686022481711024578591),(1518,4686035992509906690079),(1531,14093884498192089227295),(1535,14093884498192089202719),(1543,206716307021897),(1556,1657386792460812336),(1575,1720444882952609823),(1579,9335065929974743187652),(1581,14020097521898996146236),(1608,14020088513049668231213),(1622,16175087791),(1644,77380144799411771899814089),(1668,11946811551),(1673,1067478469435760772),(1691,38388006850642802590851092),(1739,1157557610485874752),(1749,14094852773213029195807),(1755,167),(1757,1441928),(1759,139104932864215),(1771,2150173130585465956269840052797468),(1777,1540300897388216351),(1797,869298092913451057),(1806,136350113235064),(1834,1116978477548609557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x46c00dc0f50035 0x1d14077401d80e6 0x1c15b89210043 0x2622015c057130e) (w 0x1c4c3802b16b2 0x2c17c402b80ae 0x11e426f81010052 0x40405c831c8017)) (q (w 0x1ce4006403180e6 0x137c01f82f8801b 0x48448d403788f2 0x340a2892a807f) (w 0x44c41b400b8016 0x10e0758052801b 0x225a02dc06d0131 0xdc003406d81d2))) (q (q (w 0x1a4656808a80df 0x2dc402880e3013e 0x7040344077856e 0x2c0c07c868700a2) (w 0x1dc039810101d2 0x26a03bc0070f46 0x8640188abd0332 0x1c6cb892b0016)) (q (w 0x2e02b802b007e 0x2c06f803b0431 0xac0038885007e 0x6b2005c167056e) (w 0x2dc402880630046 0xc404d8141011e 0x255201dc07301e6 0x214c3f381d3006e)))) (q (q (q (w 0x259416d852b0dd2 0x1b2444c89290242 0x8400385a50076 0xac03b800b006f) (w 0xadc024400b800e 0x2d64005803b92e6 0x1bc10c400b800e 0x2c015860f056e)) (q (w 0x2dc407481188017 0x1a01fc0730202 0xac005803f006e 0xea005c00706c6) (w 0x1a2005c00b0002 0x258c05280df00da 0x48c0928101133e 0xadc49383c900aa))) (q (q (w 0x2c4b880070056 0x225c0468962806f 0x254c49380910242 0x36fc03a8b4b0962) (w 0x2c4b88037133a 0xe2005c02b000e 0x1694019802f007a 0x22ca017c1af098a)) (q (w 0x802019c6151b56 0x36ac2668c4f0796 0x47201bc00b0af2 0xde6f180370d46) (w 0x3340068143003d 0x226200fc739017a 0xb3416d806500d6 0x3a408c8e1c8077))))) (q (q (q (q (w 0x336201ec07301f6 0x1a6c1a086510b46 0x15c003870508f2 0xfc0338070807f) (w 0x1c0768745039e 0xdc015403f828a 0x4c00f40378016 0x1cc08d8e1c803f)) (q (w 0xa4103819e8093 0x2f54286824d01a2 0xec02488b713b6 0x1314272801f1346) (w 0x2c15b807b00e6 0x13f4303401f800e 0x5046dd865f0d32 0x1ce40098105019a))) (q (q (w 0x1c00f82b7098a 0x4446eb40138016 0x8c4266862f0742 0x32443c787f30dce) (w 0x219c4308495109a 0xd9c4ed8bd500fa 0x15e418a8bf717ba 0x1b2400580070b4a)) (q (w 0x268c01d81c70056 0x24f400f89550026 0x129c08d82b71322 0x22da009c07b00e6) (w 0x123c0868bdd007a 0x4c15b89650032 0x4e0038b590016 0xbc01c805501e5)))) (q (q (q (w 0x16c158401f8b4a 0x1cc58180530086 0x4c00384c5007e 0x2292014c00b0dc2) (w 0x20f43078037003a 0x303c41d89d7137a 0xac00980290432 0x20f43078036803b)) (q (w 0x303c41d89d7137a 0x8400e40298056 0x84494401d800e 0x1c005801f003a) (w 0x395469b401d8026 0x77c1288965116e 0x120c13787a301da 0x13142d2801d004a))) (q (q (w 0x2d6400980070016 0xadc4ce4013800e 0xc94004401d8026 0xf2401488b500e6) (w 0x6bc4b1801d124e 0x2c003899d0102 0x18a004c0010026 0x26c5b880510212)) (q (w 0x3cc6df80730062 0xec415b80070b4a 0x28444c400b856e 0x6b2009c2cd05b6) (w 0x2cdc126887700c2 0x316c42c87bb068a 0x3e45b880510026 0x262403d81011b6e)))))) (q (q (q (q (q (w 0x15c15b80090466 0xadc00583b10002 0x37401183288017 0x2940348db701b6) (w 0x19bc0854013824a 0x4c003800b0012 0xec4005804d0027 0xbc003400b8026)) (q (w 0x4e15b800b0d72 0x30a4384819b1c15 0x1c30a89230066 0x2c00986c90012) (w 0x4400d88b0803b 0x20ec4de89d7009e 0x1e1c4424011907a 0x194044808500d6))) (q (q (w 0x6e039810f00ba 0x7e0c480351785 0x39444980110d75 0x24e44c289210006) (w 0x6bc004866f0b4a 0x46c15b80130016 0xe02b800700e6 0xb3400e824f0035)) (q (w 0x26f44eb87e518b6 0x20f441d8843137e 0xc30581510d76 0xadc00986e10012) (w 0x68400f400380ae 0x93c41d81df01ce 0x2d9c497895f0d76 0xadc001848312c2)))) (q (q (q (w 0x1c35c81af0026 0x2c26280090cde 0x3c0b9400380ae 0x19bc38280890766) (w 0x1394007c22d0012 0x1fb2006c007001a 0x1ac420486fb00fe 0x10430081ad0d56)) (q (w 0x2f2c006811b0096 0x150c05a80c7047a 0x41403982b1000e 0x1b1c5ed401180ae) (w 0x344c0d986fb0c4e 0x44c09b84c100c6 0x46c00385430022 0xd9c40a800d00e6))) (q (q (w 0x28a008c0570016 0xb412b80f708ba 0x1ec00488770fd2 0x255418a80cf1132) (w 0xd9c3be87750f72 0x387445b8015001a 0x644b280730236 0xc00385a501e6)) (q (w 0x28fc12040138016 0x18043588c5708a2 0x1c3828245022a 0x6e02b80090cde) (w 0x5c62b8bcb0781 0x19bc0d88087082e 0x1c2a180730012 0x279200ec057019e))))) (q (q (q (q (w 0x8f400b8d13070a 0x6c2e6801d015a 0x1c2a180090cde 0xac406780b50236) (w 0x1cc025800d020a 0x15c38280470082 0x8f40d880168037 0x17242e580b10156)) (q (w 0x19bc02080470036 0x2d400385430012 0x15c08280730562 0x105c2e580ae802f) (w 0x9c1238a3f0736 0x4dc04d81e30982 0x4c00b80710226 0x344aa894d0022))) (q (q (w 0x41470e88b70562 0x1cc004866f0236 0x3cc2a180151312 0x644b280070b4a) (w 0x3602b800b0006 0xec02f8049116d 0xc4c4800b0012 0x4602b8073001a)) (q (w 0x139400780a500e1 0xc0088929000e 0xe842f48dd6801f 0x13346f187950256) (w 0x26fc3f98c5b090e 0x217c430878f136a 0x22dc5ff857910ce 0x36dc1588e1d061e)))) (q (q (q (w 0x129c08d800f12aa 0x1cc00580070b4a 0xc4c4893d1322 0x1e02b8009001a) (w 0x259400682530015 0x36dc158830f000e 0x272003c00300e6 0x38744f280510382)) (q (w 0x36dc00388b71a12 0xc004866f0e0a 0x252001c00100e6 0x1cc02880bb0382) (w 0x7b2003c3291b6e 0x16402e86870082 0x7942c1400980e6 0xce40038069013a))) (q (q (w 0xac44d28a55010a 0xc15b80731b6e 0xac452a80850382 0x1cc15b89a51b6e) (w 0x2692003c0010006 0xc003892d04a2 0x295404280088017 0x1cc08d8db70562)) (w 0xe001800b008a 0x129c0ed80051251 0x4003800b0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h12 h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z291,(R Z3943 u20 20),Z291,Z291⟩,Z1232,Z2058,(R Z2884 u64 64)⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4038,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1545,(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨⟨(R u12 Z790 12),Z4139,(R u12 Z790 12),(R u12 Z790 12)⟩,Z1732,Z2409,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),Z1958,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z377,(R Z3963 u20 20),Z377,Z377⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨(R Z666 u69 69),Z4071,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1583,Z2343,Z3292⟩,⟨⟨Z819,Z4164,Z819,Z819⟩,Z1770,Z2432,Z3546⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3861,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2794⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3987,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u85 Z1478 85),(R Z2168 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z717,Z4099,Z717,Z717⟩,(R u28 Z1607 28),Z2366,Z3308⟩,⟨Z923,Z1821,Z2473,Z3635⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,Z1215,Z2034,Z2840⟩,⟨⟨Z495,(R Z4020 u20 20),Z495,Z495⟩,Z1520,Z2255,Z3158⟩,⟨⟨(R u75 Z762 75),Z4118,(R u75 Z762 75),(R u75 Z762 75)⟩,(R Z1658 u92 92),Z2383,Z3328⟩,⟨(R u115 Z972 115),(R Z1867 u116 116),Z2541,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1913 37),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z305,Z3948,Z305,Z305⟩,(R u121 Z1268 121),Z2062,Z2894⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4042,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1550,(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u12 Z794 12),Z4145,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1750,Z2414,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),(R u37 Z1962 37),Z2766⟩,⟨⟨Z400,Z3969,Z400,Z400⟩,(R (R Z1340 u92 92) u122 122),Z2124,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z683,Z4076,Z683,Z683⟩,Z1587,Z2347,Z3296⟩,⟨(R Z826 u76 76),Z1796,Z2444,Z3569⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3866,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1170 85),Z2009,Z2799⟩,⟨⟨Z469,Z3995,Z469,Z469⟩,(R u85 Z1493 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u57 Z3106 57)⟩,⟨⟨Z721,Z4103,Z721,Z721⟩,Z1635,Z2370,Z3312⟩,⟨Z927,(R Z1839 u44 44),Z2478,Z3652⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3896,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1219,Z2045,(R u115 Z2850 115)⟩,⟨⟨Z505,(R Z4024 u20 20),Z505,Z505⟩,Z1530,Z2263,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z777,Z4123,Z777,Z777⟩,(R u37 (R u1 Z1678 1) 37),Z2389,Z3335⟩,⟨(R u115 (R u91 Z982 91) 115),(R u37 Z1873 37),(R Z2565 u58 58),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2664⟩,⟨⟨Z334,Z3952,Z334,Z334⟩,(R u121 Z1280 121),(R u57 Z2070 57),(R Z2906 u116 116)⟩,⟨⟨Z621,Z4048,Z621,Z621⟩,Z1557,Z2332,Z3239⟩,⟨⟨Z805,Z4156,Z805,Z805⟩,Z1754,Z2420,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u37 Z1972 37),Z2771⟩,⟨⟨Z404,Z3973,Z404,Z404⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2141 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z694,Z4082,Z694,Z694⟩,(R u91 Z1592 91),Z2353,Z3300⟩,⟨(R u21 (R u1 Z849 1) 21),Z1800,(R (R Z2458 u44 44) u64 64),Z3608⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3875,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1191,Z2019,Z2804⟩,⟨⟨(R u12 Z473 12),Z4005,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1507,(R u75 Z2203 75),(R u57 Z3118 57)⟩,⟨⟨Z738,Z4108,Z738,Z738⟩,Z1646,Z2374,Z3316⟩,⟨(R Z932 u81 81),Z1846,Z2483,Z3658⟩⟩,⟨⟨⟨Z261,Z3903,Z261,Z261⟩,Z1223,Z2049,Z2860⟩,⟨⟨(R Z509 u76 76),(R Z4029 u20 20),(R Z509 u76 76),(R Z509 u76 76)⟩,Z1537,(R Z2273 u76 76),Z3192⟩,⟨⟨Z781,Z4129,Z781,Z781⟩,(R u101 (R u65 Z1704 65) 101),Z2394,Z3372⟩,⟨(R Z1038 u116 116),(R u101 Z1891 101),(R (R Z2588 u116 116) u122 122),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z360,Z3958,Z360,Z360⟩,(R u28 Z1302 28),(R u121 Z2093 121),(R Z2910 u116 116)⟩,⟨⟨Z647,Z4067,Z647,Z647⟩,Z1573,Z2339,(R Z3260 u123 123)⟩,⟨⟨Z812,Z4160,Z812,Z812⟩,Z1760,Z2426,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1145 21),(R u101 Z1986 101),Z2790⟩,⟨⟨(R u65 Z437 65),Z3979,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R (R Z1416 u20 20) u27 27) 28),Z2156,Z3052⟩,⟨⟨Z709,Z4087,Z709,Z709⟩,(R u91 Z1598 91),Z2359,Z3304⟩,⟨(R Z904 u20 20),(R u115 Z1811 115),Z2464,Z3614⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3879,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1203 u20 20),Z2028,(R Z2829 u51 51)⟩,⟨⟨Z479,Z4013,Z479,Z479⟩,Z1515,Z2250,(R u121 Z3143 121)⟩,⟨⟨(R u75 Z751 75),Z4113,(R u75 Z751 75),(R u75 Z751 75)⟩,(R Z1654 u92 92),Z2378,Z3322⟩,⟨Z968,Z1859,Z2487,Z3666⟩⟩,⟨⟨⟨Z285,Z3916,Z285,Z285⟩,Z1227,Z2054,Z2871⟩,⟨⟨(R u91 (R u75 Z554 75) 91),(R Z4033 u20 20),(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1541,(R u37 Z2281 37),Z3204⟩,⟨⟨Z786,Z4133,Z786,Z786⟩,Z1726,Z2401,Z3410⟩,⟨(R u21 Z1049 21),(R u101 Z1898 101),(R (R Z2593 u116 116) u122 122),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z292,Z3944,Z292,Z292⟩,Z1235,Z2059,(R Z2885 u64 64)⟩,⟨⟨(R (R u75 Z560 75) u76 76),Z4039,(R (R u75 Z560 75) u76 76),(R (R u75 Z560 75) u76 76)⟩,Z1546,(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,Z1734,Z2411,Z3436⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2753⟩,⟨⟨Z379,Z3964,Z379,Z379⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R Z670 u69 69),Z4073,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1584 91),Z2344,Z3293⟩,⟨⟨Z823,Z4165,Z823,Z823⟩,Z1774,Z2434,Z3551⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z2795⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,(R u85 Z1481 85),(R Z2169 u122 122),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,(R u28 Z1617 28),Z2367,Z3309⟩,⟨Z924,Z1824,Z2474,Z3639⟩⟩,⟨⟨⟨Z180,Z3884,Z180,Z180⟩,Z1216,Z2042,Z2841⟩,⟨⟨Z502,(R Z4021 u20 20),Z502,Z502⟩,Z1521,Z2257,Z3178⟩,⟨⟨(R u75 Z763 75),Z4120,(R u75 Z763 75),(R u75 Z763 75)⟩,(R u37 (R u1 Z1666 1) 37),Z2385,Z3330⟩,⟨(R u91 Z979 91),(R Z1868 u116 116),Z2557,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u37 Z1915 37),Z2658⟩,⟨⟨Z309,Z3949,Z309,Z309⟩,(R u121 Z1271 121),Z2063,Z2899⟩,⟨⟨(R u28 (R u12 Z582 12) 28),Z4044,(R u28 (R u12 Z582 12) 28),(R u28 (R u12 Z582 12) 28)⟩,Z1551,Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u12 Z795 12),Z4146,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1751,Z2415,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u37 Z1969 37),Z2767⟩,⟨⟨Z401,Z3970,Z401,Z401⟩,(R u91 (R u75 Z1379 75) 91),Z2135,(R u121 Z2939 121)⟩,⟨⟨Z687,Z4077,Z687,Z687⟩,Z1588,Z2348,Z3297⟩,⟨(R Z828 u76 76),(R u115 Z1797 115),Z2450,Z3570⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3868,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1171 85),Z2011,Z2801⟩,⟨⟨(R u12 Z470 12),Z3997,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1496,(R (R (R Z2194 u11 11) u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨Z722,Z4104,Z722,Z722⟩,Z1640,Z2371,Z3313⟩,⟨Z928,(R Z1842 u44 44),Z2480,Z3653⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3897,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1220,Z2046,(R u115 Z2851 115)⟩,⟨⟨(R Z506 u76 76),(R Z4025 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1532,Z2266,(R Z3183 u58 58)⟩,⟨⟨(R u12 Z778 12),Z4124,(R u12 Z778 12),(R u12 Z778 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2390,Z3337⟩,⟨Z1016,(R u37 (R Z1888 u5 5) 37),(R Z2567 u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z335,Z3953,Z335,Z335⟩,Z1288,(R u57 Z2074 57),(R Z2907 u116 116)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,Z1562,Z2333,Z3246⟩,⟨⟨Z806,Z4157,Z806,Z806⟩,Z1755,Z2421,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),(R u37 Z1974 37),Z2776⟩,⟨⟨Z405,Z3975,Z405,Z405⟩,(R u28 (R u12 Z1406 12) 28),(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z697,Z4084,Z697,Z697⟩,Z1595,Z2354,Z3301⟩,⟨Z883,(R u115 Z1801 115),(R Z2459 u64 64),Z3610⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3876,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1196,Z2020,Z2806⟩,⟨⟨(R u12 Z474 12),Z4006,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1510,(R u75 Z2205 75),(R u121 Z3132 121)⟩,⟨⟨(R Z746 u11 11),Z4110,(R Z746 u11 11),(R Z746 u11 11)⟩,Z1647,Z2375,Z3317⟩,⟨(R Z933 u81 81),Z1848,Z2484,Z3661⟩⟩,⟨⟨⟨Z262,Z3907,Z262,Z262⟩,Z1224,Z2050,Z2862⟩,⟨⟨(R Z511 u76 76),(R Z4030 u20 20),(R Z511 u76 76),(R Z511 u76 76)⟩,Z1538,(R Z2274 u76 76),Z3193⟩,⟨⟨(R u12 Z782 12),Z4130,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1712,Z2395,Z3390⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1894 101),(R (R Z2589 u116 116) u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z363,Z3959,Z363,Z363⟩,Z1305,(R u121 Z2096 121),(R Z2911 u116 116)⟩,⟨⟨Z648,Z4068,Z648,Z648⟩,(R Z1574 u27 27),Z2340,(R Z3262 u123 123)⟩,⟨⟨Z813,Z4161,Z813,Z813⟩,Z1761,Z2427,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z2791⟩,⟨⟨(R u65 Z440 65),Z3980,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1449 21),(R Z2164 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z710,Z4093,Z710,Z710⟩,Z1599,Z2361,Z3305⟩,⟨Z920,Z1813,Z2465,Z3619⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,(R Z1204 u20 20),Z2029,(R u115 Z2837 115)⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,Z1516,Z2251,(R u121 Z3144 121)⟩,⟨⟨(R u75 Z756 75),Z4114,(R u75 Z756 75),(R u75 Z756 75)⟩,(R Z1655 u92 92),Z2379,Z3323⟩,⟨(R u115 Z969 115),Z1862,Z2488,Z3668⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,Z1228,Z2055,(R Z2880 u64 64)⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4035,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1542,(R u37 Z2284 37),(R Z3205 u122 122)⟩,⟨⟨Z787,Z4135,Z787,Z787⟩,Z1727,Z2404,Z3417⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u115 Z2633 115),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1064 85),(R u37 Z1910 37),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3946,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1245 57),Z2060,Z2888⟩,⟨⟨(R u12 Z576 12),Z4040,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1548,(R u101 Z2310 101),Z3211⟩,⟨⟨Z792,Z4142,Z792,Z792⟩,Z1735,Z2412,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2764⟩,⟨⟨Z391,Z3966,Z391,Z391⟩,(R (R Z1338 u92 92) u122 122),Z2112,(R u57 Z2927 57)⟩,⟨⟨Z671,Z4074,Z671,Z671⟩,(R u91 Z1585 91),Z2345,Z3294⟩,⟨⟨(R Z824 u76 76),Z4166,(R Z824 u76 76),(R Z824 u76 76)⟩,(R Z1788 u51 51),Z2435,Z3564⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z2796⟩,⟨⟨(R u12 Z460 12),Z3990,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1482 85),Z2170,(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨Z719,Z4101,Z719,Z719⟩,(R Z1630 u64 64),Z2368,Z3310⟩,⟨Z925,Z1825,Z2475,Z3645⟩⟩,⟨⟨⟨Z183,Z3885,Z183,Z183⟩,Z1217,Z2043,Z2842⟩,⟨⟨Z503,(R Z4022 u20 20),Z503,Z503⟩,Z1527,Z2260,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u75 Z767 75),Z4121,(R u75 Z767 75),(R u75 Z767 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2387,Z3331⟩,⟨(R u115 (R u91 Z980 91) 115),(R Z1869 u116 116),(R Z2562 u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),Z2659⟩,⟨⟨(R Z323 u5 5),Z3950,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),Z2064,Z2900⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u44 44),Z4046,(R (R u12 (R Z587 u11 11) 12) u44 44),(R (R u12 (R Z587 u11 11) 12) u44 44)⟩,Z1552,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u12 Z796 12),Z4147,(R u12 Z796 12),(R u12 Z796 12)⟩,Z1752,Z2417,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R u37 Z1970 37),Z2768⟩,⟨⟨Z402,Z3971,Z402,Z402⟩,(R u91 (R u75 Z1381 75) 91),(R (R Z2138 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z688,Z4078,Z688,Z688⟩,Z1589,Z2349,Z3298⟩,⟨(R u21 (R u1 Z836 1) 21),Z1798,(R (R Z2456 u44 44) u64 64),Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,Z2016,Z2802⟩,⟨⟨(R u12 Z471 12),Z3999,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1500,(R (R (R Z2195 u11 11) u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z723,Z4105,Z723,Z723⟩,Z1641,Z2372,Z3314⟩,⟨Z929,(R Z1843 u44 44),Z2481,Z3654⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z3900 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1221,Z2047,Z2856⟩,⟨⟨(R Z507 u76 76),(R Z4026 u20 20),(R Z507 u76 76),(R Z507 u76 76)⟩,Z1533,(R Z2271 u76 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z779,Z4125,Z779,Z779⟩,(R u101 (R u65 Z1698 65) 101),Z2391,Z3339⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),Z2577,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3775,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3955,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1299 28),(R u57 Z2076 57),(R Z2908 u116 116)⟩,⟨⟨(R Z643 u5 5),Z4065,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1563,Z2335,(R Z3258 u123 123)⟩,⟨⟨Z807,Z4158,Z807,Z807⟩,Z1756,Z2424,Z3517⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,(R u21 Z1133 21),Z1983,Z2777⟩,⟨⟨(R Z429 u11 11),Z3977,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u28 (R u12 Z1410 12) 28),Z2144,(R u121 Z2944 121)⟩,⟨⟨Z698,Z4085,Z698,Z698⟩,(R u91 Z1596 91),Z2356,Z3302⟩,⟨Z901,(R u115 Z1808 115),(R (R Z2460 u44 44) u64 64),Z3611⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3877,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1197,Z2023,Z2814⟩,⟨⟨(R u12 Z475 12),Z4009,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1513,(R u75 Z2214 75),(R u121 Z3137 121)⟩,⟨⟨(R Z747 u11 11),Z4111,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1652,Z2376,Z3318⟩,⟨(R Z934 u81 81),Z1851,Z2485,Z3663⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3909,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1225,Z2051,Z2865⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R Z4031 u20 20),(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1539,(R Z2275 u76 76),Z3199⟩,⟨⟨(R u12 Z783 12),Z4131,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1723,Z2399,Z3392⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1895 101),(R (R Z2591 u116 116) u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R u101 Z1941 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z365,Z3960,Z365,Z365⟩,(R Z1313 u58 58),(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨⟨Z650,Z4069,Z650,Z650⟩,(R u91 Z1580 91),Z2341,(R Z3263 u123 123)⟩,⟨⟨Z817,Z4162,Z817,Z817⟩,Z1763,Z2428,Z3525⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2792⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z3981 u20 20),(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u21 Z1456 21),(R Z2166 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z713,Z4097,Z713,Z713⟩,Z1603,Z2362,Z3306⟩,⟨Z921,Z1818,Z2471,Z3620⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,Z1213,Z2030,(R u115 Z2838 115)⟩,⟨⟨Z491,(R Z4017 u20 20),Z491,Z491⟩,Z1518,Z2252,(R u121 Z3150 121)⟩,⟨⟨(R u75 Z757 75),Z4115,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1656,Z2381,Z3325⟩,⟨(R u91 Z970 91),(R Z1865 u116 116),(R Z2511 u51 51),Z3670⟩⟩,⟨⟨⟨Z288,Z3940,Z288,Z288⟩,Z1230,Z2056,(R Z2881 u64 64)⟩,⟨⟨(R u75 Z556 75),Z4036,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1543,(R u37 Z2285 37),(R Z3206 u122 122)⟩,⟨⟨(R u12 Z788 12),Z4137,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1728,Z2406,Z3432⟩,⟨(R u21 Z1053 21),Z1905,(R u115 Z2636 115),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),Z3947,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 (R u91 Z1265 91) 121),Z2061,Z2889⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4041,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,Z1549,(R u101 Z2311 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z793,Z4144,Z793,Z793⟩,Z1749,Z2413,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2765⟩,⟨⟨Z393,Z3968,Z393,Z393⟩,(R Z1339 u122 122),Z2117,(R u57 Z2928 57)⟩,⟨⟨Z681,Z4075,Z681,Z681⟩,(R u91 Z1586 91),Z2346,Z3295⟩,⟨⟨(R Z825 u76 76),Z4167,(R Z825 u76 76),(R Z825 u76 76)⟩,(R Z1791 u51 51),Z2437,Z3566⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3864,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1169 85),(R u101 Z2000 101),Z2797⟩,⟨⟨(R u12 Z463 12),Z3993,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1487 85),(R (R Z2191 u44 44) u59 59),Z3105⟩,⟨⟨Z720,Z4102,Z720,Z720⟩,Z1634,Z2369,Z3311⟩,⟨Z926,Z1831,Z2476,Z3651⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,Z1218,Z2044,(R u115 Z2849 115)⟩,⟨⟨Z504,(R Z4023 u20 20),Z504,Z504⟩,Z1529,Z2261,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z774,Z4122,Z774,Z774⟩,(R u37 (R u1 Z1677 1) 37),Z2388,Z3333⟩,⟨(R u115 Z981 115),(R Z1870 u116 116),(R Z2563 u58 58),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1933 101),Z2661⟩,⟨⟨Z331,Z3951,Z331,Z331⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2067 57),Z2901⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,Z1553,Z2330,(R Z3237 u59 59)⟩,⟨⟨Z797,Z4154,Z797,Z797⟩,Z1753,Z2418,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,(R u37 Z1971 37),Z2770⟩,⟨⟨Z403,Z3972,Z403,Z403⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2140 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z693,Z4081,Z693,Z693⟩,(R u91 Z1591 91),Z2351,Z3299⟩,⟨(R u21 (R u1 Z847 1) 21),(R u115 Z1799 115),(R Z2457 u44 44),Z3598⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z1190,Z2017,Z2803⟩,⟨⟨(R u12 Z472 12),Z4001,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1503,(R u75 Z2200 75),(R u57 Z3117 57)⟩,⟨⟨Z724,Z4106,Z724,Z724⟩,Z1642,Z2373,Z3315⟩,⟨(R Z930 u81 81),(R Z1844 u44 44),Z2482,Z3656⟩⟩,⟨⟨⟨Z247,Z3901,Z247,Z247⟩,Z1222,Z2048,Z2859⟩,⟨⟨(R Z508 u76 76),(R Z4028 u20 20),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1536,(R Z2272 u76 76),Z3188⟩,⟨⟨Z780,Z4127,Z780,Z780⟩,(R u101 (R u65 Z1703 65) 101),Z2392,Z3341⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1890 101),Z2586,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z3957,Z353,Z353⟩,(R u28 Z1300 28),(R u57 Z2080 57),Z2909⟩,⟨⟨Z645,Z4066,Z645,Z645⟩,Z1569,Z2336,(R Z3259 u123 123)⟩,⟨⟨Z811,Z4159,Z811,Z811⟩,Z1758,Z2425,Z3519⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,(R u21 Z1144 21),(R u101 Z1985 101),Z2778⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3978,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u28 (R u12 Z1413 12) 28),Z2152,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z700,Z4086,Z700,Z700⟩,(R u91 Z1597 91),Z2358,Z3303⟩,⟨Z903,(R u115 Z1810 115),(R (R Z2461 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3878,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1202,Z2025,Z2815⟩,⟨⟨Z478,Z4011,Z478,Z478⟩,Z1514,(R Z2217 u123 123),(R u121 Z3138 121)⟩,⟨⟨(R Z749 u11 11),Z4112,(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1653 u92 92),Z2377,Z3321⟩,⟨(R u91 Z967 91),Z1853,Z2486,Z3665⟩⟩,⟨⟨⟨Z284,Z3915,Z284,Z284⟩,Z1226,Z2052,Z2869⟩,⟨⟨(R u75 Z551 75),(R Z4032 u20 20),(R u75 Z551 75),(R u75 Z551 75)⟩,Z1540,(R u37 Z2278 37),Z3200⟩,⟨⟨(R u12 Z784 12),Z4132,(R u12 Z784 12),(R u12 Z784 12)⟩,Z1724,Z2400,Z3399⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1896 101),(R Z2592 u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨Z61,Z3810,Z61,Z61⟩,(R u85 Z1106 85),Z1957,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z366,Z3961,Z366,Z366⟩,Z1331,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨⟨(R Z665 u69 69),Z4070,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1582,Z2342,Z3291⟩,⟨⟨Z818,Z4163,Z818,Z818⟩,Z1765,Z2430,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2793⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3983,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u85 Z1475 85),(R Z2167 u122 122),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z715,Z4098,Z715,Z715⟩,Z1606,Z2365,Z3307⟩,⟨Z922,Z1819,Z2472,Z3632⟩⟩,⟨⟨⟨Z177,Z3882,Z177,Z177⟩,Z1214,Z2031,(R u115 Z2839 115)⟩,⟨⟨Z492,(R Z4019 u20 20),Z492,Z492⟩,Z1519,Z2254,Z3155⟩,⟨⟨(R u75 Z761 75),Z4116,(R u75 Z761 75),(R u75 Z761 75)⟩,(R Z1657 u92 92),Z2382,Z3327⟩,⟨(R u115 (R u91 Z971 91) 115),Z1866,(R u121 (R u115 Z2516 115) 121),Z3680⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,Z1231,Z2057,(R Z2883 u64 64)⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4037,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1544,Z2299,(R Z3207 u122 122)⟩,⟨⟨(R u12 Z789 12),Z4138,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1729,Z2408,Z3433⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u115 Z2639 115),Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
