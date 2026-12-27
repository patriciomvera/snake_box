import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105564391079976) (lf 57349) (lf 57349)) (lf 101716168319113) (lf 6375989263) (lf 15906513073)) (node (lf 11342651529) (lf 11879702697) (lf 9076798002144061571270) (lf 9445872513900345131228)) (node (lf 47830433718279) (lf 68723570810925) (lf 12913288357382577635406) (lf 3293473)) (node (lf 1319057) (lf 15369543813) (lf 61029808365607) (lf 3260753))) (node (node (node (lf 10000343173) (lf 1736788) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 14027448465) (lf 2056437)) (node (lf 2951695242168969052172) (lf 3557187603) (lf 1794139) (lf 9445881521099197104318)) (node (lf 13745371906056) (lf 16980123837) (lf 17114587343) (lf 3244331)) (node (lf 29140078370853) (lf 1035945575865442438) (lf 7047258153) (lf 3342687))) (node (node (node (lf 10134560903) (lf 125358553464916) (lf 10134560903) (lf 10134560903)) (lf 15906218125) (lf 6107619411) (lf 16980549845)) (node (lf 10403094675) (lf 6936804533563976614036) (lf 68725987057741) (lf 3227907)) (node (lf 1269907) (lf 140200686117039) (lf 9445746397715736690848) (lf 3244349)) (node (lf 125906229502117) (lf 647245) (lf 1639378441399271468) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 138553901154406) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452263) (lf 50583239688212) (lf 16980599003)) (node (lf 12147925139) (lf 4094124083) (lf 16980386013) (lf 3178773)) (node (lf 12819062927) (lf 141300197744825) (lf 486445941139456068) (lf 3342661)) (node (lf 1384489) (lf 14832771277) (lf 17114718439) (lf 125353990062096)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 14966989007) (lf 1071986469257216176)) (node (lf 11611021453) (lf 106114751766697) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 118207768879251) (lf 11658900736126696718380) (lf 123710025162959) (lf 3227941)) (node (lf 12953329817) (lf 56630687948871) (lf 495453140528414758) (lf 3277139))) (node (node (node (lf 11074183301) (lf 1884262) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 1712333) (lf 2056439)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 6376087635) (lf 141304359002337)) (node (lf 119309428007061) (lf 16980091053) (lf 53332690051105) (lf 3178801)) (node (lf 55528088969221) (lf 14564253833) (lf 128108608659625) (lf 3178857))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 14698586323) (lf 16443416757)) (node (lf 46730922074131) (lf 9002857884217955877012) (lf 12839492372788973043788) (lf 3318163)) (node (lf 12550627475) (lf 1144019871287689390) (lf 194620404039779) (lf 3162431)) (node (lf 1026919682631049348) (lf 1695949) (lf 16980484301) (lf 3187075))) (node (node (lf 9731907719) (lf 1450033) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 12147957909) (lf 3959840795) (lf 16980353229) (lf 3293461)) (node (lf 999903581619568782) (lf 9445602264933595480224) (lf 486445941139210276) (lf 3260743)) (node (lf 26940786647049) (lf 15906611405) (lf 17114718383) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 13893165199) (lf 1007715)) (node (lf 1216014783430647814) (lf 12953460909) (lf 15101272279) (lf 69827243532351)) (node (lf 14429642899) (lf 12685107381) (lf 15101321423) (lf 3162407)) (node (lf 15101075617) (lf 1468229558850871302) (lf 9076870068535266394278) (lf 3277149))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 1843409) (lf 2056419)) (node (lf 1543675923) (lf 33538661834773) (lf 14967070875) (lf 141304358772929)) (node (lf 7969822190145161576596) (lf 1432179870104240174) (lf 436900847076114464) (lf 3326257)) (node (lf 10773132750418941878276) (lf 14564237449) (lf 1908965) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 14698569875) (lf 2056315)) (node (lf 46732801155093) (lf 101716973658265) (lf 139103053766869) (lf 3211529)) (node (lf 846764701211852940) (lf 35738356162593) (lf 57731139264581) (lf 3309887)) (node (lf 56627600613383) (lf 5436448837) (lf 139104127590573) (lf 3342715))) (node (node (lf 84122371432581) (lf 35737416605737) (lf 9003002018649834291348) (lf 68726792364093)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 69825498701915) (lf 3277079)) (node (lf 53328528744465) (lf 55531042086981) (lf 8707908163813707907236) (lf 3195211)) (node (lf 468400752277372936) (lf 1695823) (lf 1144045712428351662) (lf 117657945423896)))) (node (node (node (node (lf 4630683653) (lf 126455917625396) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 53331750395921) (lf 811059)) (node (lf 13892968591) (lf 11879653521) (lf 123709622493337) (lf 69826371108926)) (node (lf 13745439023113) (lf 12953559221) (lf 17114587355) (lf 3309863)) (node (lf 12953329809) (lf 15503909063) (lf 1908841) (lf 3211615))) (node (node (node (lf 1543626759) (lf 138551351017536) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 1728595) (lf 1859763)) (node (lf 3422740499) (lf 32988906012692) (lf 68725987057755) (lf 17248821441)) (node (lf 1269787) (lf 1432213954964701230) (lf 9445746397716005191888) (lf 3309875)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 1941613) (lf 3342701))) (node (node (node (lf 22541666164743) (lf 139653010145376) (lf 22541666164743) (lf 22541666164743)) (lf 11879702671) (lf 51132995510293) (lf 8523833435)) (node (lf 10182981059645083369476) (lf 101716906541208) (lf 139103322218709) (lf 3178765)) (node (lf 990895282450497676) (lf 35738289143840) (lf 55531981545509) (lf 3195205)) (node (lf 127005338443943) (lf 7315497029) (lf 69826438291503) (lf 105562780467216))) (node (node (lf 11342520453) (lf 11215841098488869093392) (lf 51682885648454) (lf 563017030879117372)) (node (lf 117110136283269) (lf 68723570860085) (lf 69825364451415) (lf 3195163)) (node (lf 1297089471455625232) (lf 14295867589) (lf 1892455) (lf 3342667)) (node (lf 92919941079177) (lf 6375989319) (lf 16040927409) (lf 138548666662936))))) (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 128105521160357) (lf 7449731087) (lf 17248886961)) (node (lf 1155085) (lf 106114751783057) (lf 8191327264458147414166) (lf 9445872513900345131196)) (node (lf 1252013892092182534) (lf 11658630518499585720364) (lf 123710025195735) (lf 3326241)) (node (lf 1581217) (lf 125908377182341) (lf 56631493189671) (lf 3293521))) (node (node (node (lf 11074084997) (lf 1753174) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 15101206735) (lf 2007267)) (node (lf 2951695242168969035784) (lf 3959840787) (lf 6376104027) (lf 9445881518900173848766)) (node (lf 17593863946248) (lf 12685058221) (lf 9371954918371161194702) (lf 3260715)) (node (lf 55528357437477) (lf 14564253893) (lf 1621353597059760168) (lf 3162467))) (node (node (node (lf 11208302727) (lf 126458065109076) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 5839151123) (lf 16980549813)) (node (lf 7748434236364146507923) (lf 9002857885867424759972) (lf 68725718556749) (lf 3252619)) (node (lf 1532059) (lf 17114341567) (lf 9445746396616225063072) (lf 3277117)) (node (lf 125906229436549) (lf 745549) (lf 16980484325) (lf 3309935))) (node (node (node (lf 9740061023700435124228) (lf 139653412798566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 121510599237843) (lf 16980598971)) (node (lf 14295408787) (lf 8254890043) (lf 139103053717709) (lf 3195157)) (node (lf 855771900466610318) (lf 7121298999747529801888) (lf 486445941139456036) (lf 3162439)) (node (lf 26940786663461) (lf 15906513101) (lf 16040911055) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 16040730831) (lf 1153052362329948336)) (node (lf 13758505101) (lf 97318390276241) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 10268893319) (lf 106115557187765) (lf 140202833862871) (lf 3260709)) (node (lf 15100813465) (lf 47834057990151) (lf 468430992672604198) (lf 3178845))) (node (node (node (lf 13221666949) (lf 2064508) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 14027432081) (lf 2023651)) (node (lf 7674638256168252850312) (lf 12550824083) (lf 8255168603) (lf 141304359002305)) (node (lf 119309428007049) (lf 1564735) (lf 53332689952801) (lf 3211569)) (node (lf 29140078338053) (lf 14564335813) (lf 1908967) (lf 3211625))) (node (node (node (lf 11208417415) (lf 125358687682646) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 14295916691) (lf 17114783975)) (node (lf 46732801122323) (lf 9002857885867424645268) (lf 123709890978005) (lf 3326211)) (node (lf 14698111123) (lf 1581121) (lf 15504023779) (lf 3211583)) (node (lf 1368103) (lf 1794255) (lf 16980484269) (lf 3219847))) (node (node (lf 92919001325703) (lf 35737416622121) (lf 9003002018649834406036) (lf 2072701)) (node (lf 14295441557) (lf 4501284810151336230938) (lf 9298167940976811344076) (lf 3326229)) (node (lf 999903581619536014) (lf 9445602264933327044768) (lf 130307497435301) (lf 3293511)) (node (lf 216195324652584968) (lf 14832738445) (lf 16040714415) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 8781650092566125265038) (lf 1007699)) (node (lf 9731956871) (lf 11879686289) (lf 123709622509721) (lf 69827176546398)) (node (lf 14429642887) (lf 139100906021045) (lf 17114603743) (lf 3211559)) (node (lf 10805780625) (lf 14430101703) (lf 8781695141208057757862) (lf 3293533))) (node (node (node (lf 1543577607) (lf 123158187999296) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 15101206673) (lf 2056403)) (node (lf 3422724115) (lf 29140480991253) (lf 9224371956933029675162) (lf 17249050849)) (node (lf 7969822186296669536392) (lf 1432213955031851066) (lf 53332622934048) (lf 3162419)) (node (lf 10773348923201055662084) (lf 15638143113) (lf 15638241449) (lf 3195245))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1744981) (lf 8523849851)) (node (lf 46732801122309) (lf 106115288604825) (lf 14832853205) (lf 3227913)) (node (lf 990879889287708812) (lf 35738221944865) (lf 57731139264549) (lf 3326271)) (node (lf 1324083581899038726) (lf 6241787981) (lf 1135037413527748780) (lf 83572547584016))) (node (node (lf 9731907717) (lf 26941055115281) (lf 1761367) (lf 68727664902236)) (node (lf 12147925125) (lf 1548349) (lf 53332690001999) (lf 3293463)) (node (lf 53330676293657) (lf 55531042021381) (lf 9003056068993060733092) (lf 3244363)) (node (lf 468400752277356552) (lf 5436465223) (lf 17248936173) (lf 123155503644696)))) (node (node (node (node (lf 4630814725) (lf 138550545711156) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 1513254010252525584) (lf 679987)) (node (lf 44533509398541) (lf 12953460881) (lf 14564368537) (lf 9445881521099734106334)) (node (lf 18143619768329) (lf 139101174472885) (lf 140202699579599) (lf 3326247)) (node (lf 15101075617) (lf 14430036103) (lf 7047274597) (lf 3277151))) (node (node (node (lf 2617434119) (lf 139650862661696) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 5839167571) (lf 1728691)) (node (lf 5570224147) (lf 29140413874196) (lf 68725718605909) (lf 3162371)) (node (lf 155035032051730) (lf 12953575611) (lf 8302034753247350751392) (lf 3326259)) (node (lf 99517145063557) (lf 1044953874094915720) (lf 68726792429645) (lf 3162479))) (node (node (node (lf 13745036271621) (lf 126459138850916) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 50583239802948) (lf 8523833403)) (node (lf 10268876947) (lf 105565532782744) (lf 15101305045) (lf 3260685)) (node (lf 990895282853150860) (lf 35738289045536) (lf 59930430971973) (lf 3227973)) (node (lf 127004935774343) (lf 5167947789) (lf 61029808201775) (lf 116557896908816))) (node (node (lf 92919001391241) (lf 11215908654132681342992) (lf 51682885648406) (lf 68726725247036)) (node (lf 7822230218758660702340) (lf 35738221977645) (lf 69825364418639) (lf 3244315)) (node (lf 1297089473536073752) (lf 15369609413) (lf 57731273482311) (lf 3178833)) (node (lf 101716705222823) (lf 7449731143) (lf 17248936145) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 123156577386536) (lf 155655) (lf 155655)) (lf 101716705222793) (lf 4058707078566841466894) (lf 1153052362330144976)) (node (lf 1207006484530044932) (lf 12953460911) (lf 9076798002144061571222) (lf 9445872513900345000124)) (node (lf 1252047976952643590) (lf 11658900736126696767532) (lf 140202833862875) (lf 3178789)) (node (lf 1843361) (lf 1026937276964839556) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 13221568645) (lf 1835104) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 14027448465) (lf 2007251)) (node (lf 6493974569610265067656) (lf 1378133375302656018) (lf 6241869907) (lf 9408965512754617893054)) (node (lf 17593863929864) (lf 139100905971885) (lf 1843297) (lf 3309867)) (node (lf 29139809902597) (lf 13356277897) (lf 15638257893) (lf 3228003))) (node (node (node (lf 13355786375) (lf 138552693194836) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 12470404365078758055954) (lf 16443547861)) (node (lf 1220629) (lf 9002857885867424759956) (lf 12839366271999406669900) (lf 3260675)) (node (lf 1794203) (lf 17114325179) (lf 1859683) (lf 3309885)) (node (lf 810742502202318980) (lf 745551) (lf 15906676941) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 139654889193596) (lf 84122371432583) (lf 84122371432583)) (lf 16040583343) (lf 121510599237781) (lf 17114816731)) (node (lf 117110136283283) (lf 4228341811) (lf 14832804045) (lf 3227925)) (node (lf 999887088542466190) (lf 9445602264933595545776) (lf 468429893160960036) (lf 3211591)) (node (lf 22542605918217) (lf 14832738501) (lf 16040911023) (lf 138548129792016)))) (node (node (node (node (lf 9798992004) (lf 139649252048936) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034123400) (lf 14966972615) (lf 1153052362061512880)) (node (lf 11610988677) (lf 11879686313) (lf 123709622509781) (lf 2089087)) (node (lf 14429659287) (lf 12953559227) (lf 15101321431) (lf 3309861)) (node (lf 12953329809) (lf 56630687883271) (lf 495453140528185382) (lf 3195229))) (node (node (node (lf 13221798021) (lf 2080894) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 15101206733) (lf 2023635)) (node (lf 7674638256168252833928) (lf 1482805) (lf 4501428942933745877018) (lf 17249067233)) (node (lf 6789122479188201341064) (lf 69823350956091) (lf 53332555735073) (lf 3260721)) (node (lf 55528894341157) (lf 14027366537) (lf 15638257833) (lf 3228009))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 14698602707) (lf 17114783959)) (node (lf 29138736029701) (lf 106115288703145) (lf 139103322218715) (lf 3350935)) (node (lf 14698373275) (lf 35738356260913) (lf 1876069) (lf 3244351)) (node (lf 25841275035655) (lf 14631420108) (lf 15906480301) (lf 3277179))) (node (node (lf 10268778631) (lf 26941189333009) (lf 9002984002601856041108) (lf 68727732019293)) (node (lf 99516071190661) (lf 12819341499) (lf 1826911) (lf 3211543)) (node (lf 1318945) (lf 9445602263833815416992) (lf 9003074085041039229124) (lf 3342663)) (node (lf 468400752277372964) (lf 15906480269) (lf 140203773452495) (lf 1245208)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 1712209) (lf 1007667)) (node (lf 11745239183) (lf 106114751733905) (lf 14564384921) (lf 69827176546366)) (node (lf 1253401) (lf 16980091067) (lf 140202699612375) (lf 3227943)) (node (lf 12953329817) (lf 15503843527) (lf 9076843046387410583718) (lf 3342685))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 1712273) (lf 2056371)) (node (lf 5570207763) (lf 33538661720085) (lf 1810525) (lf 17249050817)) (node (lf 7969822190145161576584) (lf 11732696719620923932718) (lf 53332622835744) (lf 3227955)) (node (lf 10773348927599370608644) (lf 1044953874766020804) (lf 15638241449) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 126458870415456) (lf 13745036271623) (lf 13745036271623)) (lf 11879702695) (lf 51132995624981) (lf 8389615707)) (node (lf 10182836929063844724740) (lf 105565532881064) (lf 16980353243) (lf 3293449)) (node (lf 990895282853200020) (lf 292768064666468384) (lf 59930162520133) (lf 3350935)) (node (lf 1324114368627269638) (lf 7315529805) (lf 1957999) (lf 98965710602256))) (node (node (lf 92919001325701) (lf 35737416605713) (lf 52232641470535) (lf 68727664902204)) (node (lf 14295408773) (lf 35738222026805) (lf 69825498701911) (lf 3326231)) (node (lf 53330676293649) (lf 1459212463857246212) (lf 9003074083391570215076) (lf 3260747)) (node (lf 97318121824421) (lf 6376005711) (lf 16040960209) (lf 125354526933016)))) (node (node (node (node (lf 2508919334607006007301) (lf 139650057355316) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532079) (lf 15101206735) (lf 67076786634802)) (node (lf 1771031555610981269512) (lf 1466419) (lf 15101272217) (lf 9445881521099734106302)) (node (lf 18143619751945) (lf 12953559213) (lf 14967038159) (lf 3162411)) (node (lf 123708011454617) (lf 15503777927) (lf 57731273498665) (lf 3293535))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 53332555767885) (lf 3187075)) (node (lf 155037179535378) (lf 140200686117051) (lf 9445746397716005191840) (lf 3178813)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 68726792429613) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 50583239802900) (lf 13946306041455445753914)) (node (lf 99516071190675) (lf 1531963) (lf 139103322218701) (lf 3293453)) (node (lf 10805797007) (lf 35738154827808) (lf 57731139018789) (lf 3260741)) (node (lf 95668787273862) (lf 7315628109) (lf 1648378493358686254) (lf 117657408552976))) (node (node (lf 10268844169) (lf 106114751783081) (lf 47834259308566) (lf 141304224768189)) (node (lf 1237015) (lf 68723839311925) (lf 12913153249393756520526) (lf 3326235)) (node (lf 1297089473536073744) (lf 15369674949) (lf 61029942616135) (lf 3211601)) (node (lf 101716168335497) (lf 5302181903) (lf 17248919785) (lf 98967321215016))))) (node (node (node (node (node (lf 141838207991812) (lf 125355600674856) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123428) (lf 14027448519) (lf 1153052362330144944)) (node (lf 9731940485) (lf 11879702673) (lf 9076770979996205891734) (lf 9445872513899808129212)) (node (lf 10268893331) (lf 11658900734477227950124) (lf 15101321435) (lf 3195173)) (node (lf 10805780625) (lf 1630279) (lf 495453140528414790) (lf 3162451))) (node (node (node (lf 11074117765) (lf 1867876) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 15101206733) (lf 2007219)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 8255152219) (lf 17249067261)) (node (lf 119309428007063) (lf 16980091061) (lf 53332690051153) (lf 3326251)) (node (lf 55528894308389) (lf 14564335815) (lf 15638257893) (lf 3309923))) (node (node (node (lf 11208351879) (lf 139652204838996) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 14430150867) (lf 16443547829)) (node (lf 29138736029715) (lf 9002839869819446395028) (lf 12839492374438441861196) (lf 3293443)) (node (lf 14698111123) (lf 17114325167) (lf 6913040483) (lf 3326269)) (node (lf 1026915284316102788) (lf 181425459019852) (lf 15906676909) (lf 3252619))) (node (node (lf 92918464454791) (lf 16040452239) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 10268876933) (lf 8254906427) (lf 16980353237) (lf 3277077)) (node (lf 999903581619568790) (lf 9445602264933595545760) (lf 486444291670442020) (lf 3227975)) (node (lf 26940786663433) (lf 15906480325) (lf 17114718415) (lf 139647641436176)))) (node (node (node (node (lf 1089541) (lf 1474612) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 16040714439) (lf 1153051262549885104)) (node (lf 918828891648401540) (lf 106114751766673) (lf 14564384981) (lf 69827243663423)) (node (lf 118207768879239) (lf 139101174472891) (lf 140202833862863) (lf 3326245)) (node (lf 15100813457) (lf 1468220762757849094) (lf 9076870068535266394310) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 14027432081) (lf 2023603)) (node (lf 1204243) (lf 33538661834789) (lf 14967087323) (lf 17249067201)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 53332622934096) (lf 3309873)) (node (lf 55528894275589) (lf 15638143173) (lf 15638257833) (lf 3342697))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 14430134419) (lf 16577781975)) (node (lf 46730922074117) (lf 106115288703129) (lf 15101305051) (lf 3178761)) (node (lf 10403094669) (lf 35738356260897) (lf 59930430972003) (lf 3277119)) (node (lf 56628003282983) (lf 1679437) (lf 139104127590605) (lf 3309947))) (node (node (lf 11342520455) (lf 35737416622097) (lf 9003002017000365523092) (lf 68727731888189)) (node (lf 117108257235077) (lf 12819325083) (lf 53332690034775) (lf 3227927)) (node (lf 35736342700049) (lf 1613893) (lf 9003074085041039229092) (lf 3162443)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 140203773452463) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 125356405981236) (lf 2483200005) (lf 2483200005)) (lf 163831125229612) (lf 53331750412305) (lf 811091)) (node (lf 13892722831) (lf 12953460905) (lf 15101272277) (lf 69827176415294)) (node (lf 18143619768341) (lf 106115557138605) (lf 14967070935) (lf 3260711)) (node (lf 15100813465) (lf 13893165191) (lf 9076870068535266164902) (lf 3162463))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 15101206673) (lf 1859795)) (node (lf 1812127763) (lf 32988906012708) (lf 53332555817045) (lf 141304224555201)) (node (lf 7969822190145161560200) (lf 1432213955031851054) (lf 53332488618016) (lf 3277107)) (node (lf 99517413531813) (lf 972891882010476680) (lf 1908905) (lf 3309933))) (node (node (node (lf 22541129293831) (lf 138553498501216) (lf 22541129293831) (lf 22541129293831)) (lf 12819243183) (lf 46734814781461) (lf 8389615675)) (node (lf 10182981044251920580612) (lf 105565532881048) (lf 123709890928845) (lf 3326217)) (node (lf 990895282853200012) (lf 35738289143856) (lf 59930162520101) (lf 3178821)) (node (lf 96218610196615) (lf 6241755205) (lf 69826438291535) (lf 1179664))) (node (node (lf 10268778629) (lf 35737416572945) (lf 52232641372183) (lf 68727664771132)) (node (lf 14295670933) (lf 68723839311931) (lf 69825498701903) (lf 3162395)) (node (lf 1297071879269580816) (lf 1459221259950268420) (lf 9003074085041038983332) (lf 3293515)) (node (lf 101716168335525) (lf 7449747535) (lf 16040960177) (lf 126454038577176)))) (node (node (node (node (lf 9463472261) (lf 1572928) (lf 9463472261) (lf 9463472261)) (lf 12483674284) (lf 1712335) (lf 2023669)) (node (lf 2951623176328392572936) (lf 3959857203) (lf 1008925627905638552) (lf 9445881521099733975230)) (node (lf 17593863946260) (lf 139101174472877) (lf 17114587351) (lf 3195179)) (node (lf 1351717) (lf 118211393151111) (lf 7047274537) (lf 3318163))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 5704933395) (lf 16980549861)) (node (lf 10134659219) (lf 103915996881045) (lf 68725987057749) (lf 3195139)) (node (lf 155037179789339) (lf 12953575599) (lf 9445746397716005126304) (lf 3195197)) (node (lf 99517413499013) (lf 1044953874766004360) (lf 1639370194458083372) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 11745419407) (lf 46734747664404) (lf 17114833147)) (node (lf 117108257235091) (lf 4228358203) (lf 15101305037) (lf 3326223)) (node (lf 14966595739) (lf 106115691389105) (lf 59930162274341) (lf 3293509)) (node (lf 126455515504774) (lf 14027432133) (lf 1648386740299874350) (lf 123154966773776))) (node (node (lf 11342585993) (lf 97318524493969) (lf 51682885550102) (lf 139104127525053)) (node (lf 47830433718291) (lf 68723839311917) (lf 12913288357932669026382) (lf 3244321)) (node (lf 1319065) (lf 14295801989) (lf 61029808365639) (lf 3244369)) (node (lf 101716705222821) (lf 7449862223) (lf 17248919761) (lf 1376296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219e1c484f308f1 0xb2a434c0d1023d 0xc8c160c2c10c4e 0xb02435c0f3037e) (w 0x1a5a436c0f30376 0x10ec23d486f8ca6 0x19cc309845a90e3 0xcf41a0821e90e7)) (q (w 0xd063098696867b 0x14440b5804d0825 0xee2026c25704b6 0x188434348758b5e) (w 0x34415c46878d16 0xc6416782c48d17 0x193428d848090ef 0x15c4311857690f3))) (q (q (w 0x18bc31c85908ae3 0x21ee28383cc8aef 0x186c23d487d8a22 0x11c4312846890ff) (w 0x11c6319846a88d3 0x2206320865f0d01 0x1212441c43b08b9 0x19da442c10d0c9a)) (q (w 0x42c00648878ca6 0x1222445c1071113 0x11b2241c4830c5a 0x1c5a446c0f906fe) (w 0x170c40b47178f82 0x62c09a488f9036 0xb4416788009123 0xcec19f821e9127)))) (q (q (q (w 0x225e0c48134912b 0x225a44cc5470b0d 0x126c409489b85a6 0x197c35586849027) (w 0x227e078846a913b 0x1dc2450c43b08f1 0x197c34248a38f96 0xc6c321889c914b)) (q (w 0x144c358853c914f 0x22ae1a3821e9153 0x62c402889b1065 0xe6c028489b826a) (w 0x20042da883480a3 0x22be2da87f4915b 0x22c61be85c30ad9 0x207c459c2d30ffd))) (q (q (w 0x121a45bc7ed116b 0x194c34948b98732 0x22f630986929177 0xb343f748bf88f2) (w 0x119a460c8930fd2 0x127441948c386f2 0x231e24e8858918b 0x1a0a464c6530d29)) (q (w 0xe6c24448cb8cbe 0x227a244c64d0a3e 0xe6c241489f8c92 0x233e24d8820919b) (w 0x214a468c6a91149 0x1f2c37c48d38b36 0x235631782c48df3 0x87a46bc0e90259))))) (q (q (q (q (w 0xde423448d98512 0x237614b836c91b7 0x150a46fc17f02c9 0xcac1ad48e18862) (w 0x203c078882091c7 0x239e2e1868691cb 0x1ff2364c6c90de5 0x1bce449881105a6)) (q (w 0x1dda449c6510d2d 0x85c1e387250f3e 0x23ae2f4821e91d3 0x23b607282a90589) (w 0x100e1fe8403117d 0x181a45fc39b0019 0xc6c34248ef8bd2 0xdaa479c64311e3))) (q (q (w 0x23de0c488f58686 0x1c9e10b86cd0e4d 0x159247cc43b08bd 0x190c34248fb8c32) (w 0x198c10f48fd864e 0x221628f888491ff 0x11aa377c7c70ddd 0x1ffa480c4e70c82)) (q (w 0x2416407890385a2 0x241e1dd83df0779 0x1bd2484c4ed0a69 0x8c410f46f58d9a) (w 0x24362e486869217 0x38c234490f89d2 0x30a488c37909ca 0x18ec23749138282)))) (q (q (q (w 0x19240de837d0592 0x20540ce8810922b 0x24662a38564922f 0x246e0cb81951065) (w 0x120a48ec5b90d0d 0x196434b491f8a1a 0x248e33084b29243 0x85a492c61b08bd)) (q (w 0x144c2a047258e4a 0x76c10649278316 0x138447e49298b5e 0x12bc1f283cc9257) (w 0xf962a08543081a 0x51e22881470965 0x24b62e5828d0c1d 0x24be2db82970419))) (q (q (w 0x24c60ca832106d9 0x4ba499c4e511b5 0x39c09b493580fa 0x10342588522926f) (w 0x15ca258c16b02c6 0x19a431e452386fa 0x19a630d82b88c7b 0x17741e388a30f79)) (q (w 0x24ee32f869a9273 0x1c8449ec7c70d81 0xc9410f493f800e 0x24f43b943138626) (w 0x1dca49ec3c7000e 0x18442b149418f8e 0x251627a84789287 0x251e0a284d50965)))))) (q (q (q (q (q (w 0x87a2e7c5cf0ad9 0x1b2a18ac3150652 0x185c2b046cb8d9a 0x69c0f646cd88b6) (w 0x252e32986729293 0x181c20385cd0799 0x8d4302494d8c1a 0x18142e9894f8c1a)) (q (w 0x9540fd81dc92a3 0x254e333821e83f7 0xdb41b5831d1129 0x16e433949558306) (w 0x2566309845c92af 0x1b0636186c1000d 0x1b0e15d861b08b9 0x181c30683e30ba5))) (q (q (w 0x257602f812292b7 0x1f124afc2fd0ced 0xf6433949618e4e 0x2596062846092c7) (w 0x55a4b3c1d9043d 0x24fc10b49698286 0x25ae30a82b8927f 0x25b64af82fd01a2)) (q (w 0x257e4af82fd12d5 0x19ca390c721042d 0x15824b7c45d0c26 0x1dcc1e349718c22) (w 0xc2e185821e8ee7 0xc8e1918311043d 0x116c4b9c6130ced 0x25de0a284b292eb)))) (q (q (q (w 0xb124bcc6650a32 0x34415d497b846e 0xa7614e82c892fb 0x116a4bfc6150d2d) (w 0x1aec0034981897a 0x13d445046bb8d7a 0x199428c86a48d7b 0x260e1b7845a9143)) (q (w 0x25824c2c65f0d39 0x1a5c12985dd065a 0x33409249878d26 0x262e0a081549313) (w 0x19da4c6c0890151 0x1f2437b498f8c2a 0x264614980a88def 0x20321c1c38308d1))) (q (q (w 0x1a924c9c80309ea 0x1ec0554995868a 0x2666273846a932f 0x14041e388a30f31) (w 0x265633389949147 0x11f24cdc081026d 0x9dc1ae499d81fa 0xc2e18b830a933f)) (q (w 0x14ea4cbc299132d 0xdbc23449a18a1a 0x269630c85629347 0xf8c30349a78576) (w 0x18e42ba49a98c1a 0x26b604a80aa9357 0x12024d7c08902b5 0xb024d8c44d0a06))))) (q (q (q (q (w 0x87a4d9c36d0462 0x1622186c30d063a 0x1f2c3ac49b58a8e 0xb0a4dbc77d0eb3) (w 0x26e610d82a7038e 0x23a24ddc19b06d9 0xdaa4dec5d70bb2 0x109c2a149bf850a)) (q (w 0x22524e1c4dd1383 0x27161b3836d0522 0x142621185090a81 0xb0249bc077126d) (w 0xa3c44a49c781d2 0xb124e4c36706da 0x138434249cb8c6a 0x273e0a182f0939b))) (q (q (w 0x163a4e8c36f0ac9 0x50c0aa49d38baa 0x275e2e1868293ab 0x242a4ecc6b71255) (w 0x1142ca490b84ae 0xb2c153890a808b 0xb1a165c36d058a 0x1a4edc6230c72)) (q (w 0x142c24146cb8d96 0x277e04980aa93bb 0x56a4bdc97b058d 0x151c2c549e1804e) (w 0x27964a9869c93c7 0x279e21885ab0779 0x27a602180470149 0x27ae0c8889506d5)))) (q (q (q (w 0x254a4f6c4d908d5 0xc3c10f49ef84b6 0xe1c4e949f1863e 0x27ce1ce89e693a7) (w 0x1a8c34f85e912a5 0xf1c4a0875a93eb 0x22ac4fa494186ee 0x27de32585e1132a)) (q (w 0x27e618b829106d9 0x27ee34086310ae9 0x254c10f83450d3d 0xc6c165836693fb) (w 0x1a8431486a28597 0x9c11c81c68d43 0x21de07488768d47 0x24a2244c1130911))) (q (q (w 0x1914291492980de 0x27ee31f89fa8a47 0x100a4e4c18d1391 0x964026440389f6) (w 0x9663638006809b 0x1a35fc6bf000d 0x1c7410b40078d8a 0x1b1e38f82168d8b)) (q (w 0xa9210bc723042d 0x1cdc152471d8e6a 0x1c8e39c82a48e3f 0xa92399c7330549) (w 0x1dbc1e342a58e76 0x1cde3b883c68e6b 0xf1a39cc775078d 0x1de41e3473b8eee))))))) (q (q (q (q (q (q (w 0x1dbe3c48444878f 0x1522222c7870889 0x1e9c2a447718f4a 0x15263d185488eeb) (w 0x19723bbc7cd0cb9 0x1f3c32e47798fa2 0x1d263e487488cbb 0x1d8a388c7c90e21)) (q (w 0x1f243cb47638f92 0x1e263e487ba8f0f 0x1cca362c7c90d89 0x1f2439a47338f92) (w 0x11163e484448e6b 0x1b8a2a4c7c90a91 0x1f2c38346e38f96 0x1cfe3e5873e8e0f))) (q (q (w 0x1eca3c6c7cb0f19 0x1f2c35f47978f96 0x1b1e3e586c68d7f 0x1b4a39bc7cb0e6d) (w 0x1f1c37246d38f8e 0x1c263e387088dcb 0x1d6a38ac7c70e29 0x1f1c3b3475b8f8e)) (q (w 0x1e8e3e387ac8ecf 0x1dc238ec7c70e39 0x1f0438547718f8e 0x1d763e0875c8e17) (w 0x1cb236dc7c10db5 0x1f043b4472d8f82 0x1e063e087808ed3 0x85a003c7c1000d)))) (q (q (q (w 0x1f0439c42178f82 0x1b563cf86d48e73 0x1ba236ec79f0db9 0x1e7c38046e98f3e) (w 0x1d7e3cf875e8e03 0x1e0a3b5c79f0ed5 0x1e7c3c947838f3e 0x1e763cf879c8f27)) (q (w 0x1cea12cc79f04b1 0x1d543a9473b8f3e 0x1b7e3aa86de8ea7 0x1bf2387c7550e1d) (w 0x1d5438d46fd8eaa 0x1b5e3aa86d68e37 0x1d1a375c7550dd5 0x1d5438147478eaa))) (q (q (w 0x1cc63aa87308e07 0x269a152c7550549 0x16e42ba4755834e 0x69c2b4479f8cf6) (w 0x69c47d82b68f4b 0x1eb628783cc8f4f 0x1ece150829f127d 0x1eee15e82b9034a)) (q (w 0xb1c4bd8023038d 0x1f1e28287ac8f83 0xef23e4c23f0d09 0x23a23e5c4310b6e) (w 0x159411387cd87b2 0x178430347cf8ac6 0x108c29c47d18b5a 0x17c0f948fb8a1e))))) (q (q (q (q (w 0x1a8411989ee934f 0xd0c1b583670d3e 0xada4f7c64d0a3e 0xdbc23749ff834e) (w 0x280e2ea86949403 0xa9c502c0290585 0x1a8c0ad49b99372 0x19ca504c2c1140f)) (q (w 0x24f2505c5630c22 0xae2506c43f087a 0x8d447f4a0f924a 0x19da47fc6870d0a) (w 0x74449f4a1192d6 0x197c34f4a13839e 0xa411d81c6942b 0x1a1431a82c3058a))) (q (q (w 0x1cf41834a178d0e 0x26e41624a198d8a 0xa0c10f49b9854e 0x14c0564a1b851e) (w 0x7840cf86a303e6 0x287e03480a4943b 0x12b2490c4f11241 0x3840064a218cb2)) (q (w 0x2de05b813c9447 0x287a512c633090d 0x24c0898163029e 0x1c3788104829f) (w 0x287e15389ce82c7 0xda450d8a278cc6 0x12d432886849453 0x251a515c52f0d2e)))) (q (q (q (w 0x251e3308517089a 0xaa422781110185 0x1f5a061c0e10282 0xec0b14a2d9436) (w 0x48c0f880cf0192 0x6643eb4a2f824a 0x28ce2aa861c9463 0x116a51ac13d05d5)) (q (w 0x289c5164a37896e 0x289e0b6817106d2 0x28e625b84f10a65 0x285251dc51f1429) (w 0x12d448e4a3d8c9a 0xccc10a8336947f 0xcde1a1882c8667 0x28f2520c6630d09))) (q (q (w 0x123c2354a438686 0x139c523c0f7148b 0x32524c4470c86 0xaa42428a4b8226) (w 0x8c40e34a4d8c5e 0x29341648a1d149f 0x12d41bf853309da 0x111c0f0846b08da)) (q (w 0x6a41ba4a1d891e 0x1322526c5610ac6 0x2862528c7350f16 0x139c3444a53845e) (w 0x295e07b846a94ab 0x21e252cc3e90d09 0x138c46148798726 0x21c03980ac9187)))))) (q (q (q (q (q (w 0x2976355836894b7 0x277a52fc6ab1429 0x12d422e49df80d2 0x298e049805094c3) (w 0x1aac532c34306d1 0x3cc0a7800c94cf 0x224052414f8186 0x297441640a58126)) (q (w 0xdcc00e4a5d866e 0x760d4805d019e 0x29a6223848f0909 0x14da466c1131199) (w 0x1cf41814a6b897e 0xb8c537c6c514db 0xcd410b874e94e3 0x2264430433585be))) (q (q (w 0x19ca539c3870732 0x291a538c67b14e2 0x228a53ac4470c92 0x29de44386770caa) (w 0x228c39282df0d29 0x1741ba4a798e76 0x120a53dc1f30ad2 0xe6c1e68a7d8a3a)) (q (w 0x19da53fc00d0226 0x19343524a818cae 0x2236324888c9507 0x2a16006843514b5) (w 0x2a1e06181130fae 0x2a26124824b0d29 0xbac19586b5144d 0x116c064861b027a)))) (q (q (q (w 0x1cdc184837108c2 0x1cac37c873f0d8e 0x89c1568a8904f6 0x1a0a184c17102e6) (w 0xc9c32186510d6a 0x13dc27883089517 0xc9c2dc852f1516 0x92412586988613)) (q (w 0x1ee4398827b1517 0xc241ea852b0b82 0xc260b88173044e 0x27a6028808913d1) (w 0x225403480930226 0x10d452d8a29001a 0x30c19387e70d6a 0x2a3e35588ca951b))) (q (q (w 0x16e41348309151a 0xc9c0b8816d0c86 0x2a464ef800c8613 0x2a4e21a8a5b0186) (w 0x9a41848a958fb2 0xc260b8817302da 0x1aea501c6511405 0x157c09181ef0076)) (q (w 0x116c02f80cf0192 0x1e0c21e841b08ba 0x17043d887b70e6a 0x14dc29983d507ea) (w 0x2a4652d8a90952f 0xc2454cca930fc9 0x89c54b816d02e2 0x24c4f4430984d2))))) (q (q (q (q (w 0x28a4006889500d2 0x1f5c35a843514b6 0x27a60618327150e 0x182c514c5cb1129) (w 0x27a2543c4350d6a 0x2a324f4c17102da 0x2a52533c32714ce 0x5c40b9816d13d2)) (q (w 0x1a542ea860a93d3 0x28c452e4a8d8b96 0x106c3bd87351472 0x2a3254ac32704d2) (w 0xf1c393821f0cb6 0xda4195833f0676 0x28e419381830d6a 0xc9c0c18a5c951b))) (q (q (w 0x172c19e8a3c952f 0x2a5a547c6b5151e 0x2a54139826d151a 0xfd420a837104d2) (w 0x2a560628124951b 0x207a54bc7370ef9 0x2a6e54b841b04ee 0x7ba54ec2db0581)) (q (w 0x2a7e02c81230076 0x106c02f81050245 0x1c36586f10f0a 0x32454e819f153e) (w 0x2a6c21e845d018a 0x78408a8327151a 0xc24366837306e2 0x27a429b853307ea)))) (q (q (q (w 0x5c454c430984d2 0x60c532478582da 0xc2441549e98d5e 0x1cd43d885c08613) (w 0x2a6602e81ee951b 0x1f6c1958a03150d 0x1ad452483690d06 0x5b4533831b0c86)) (q (w 0x22541b44a8782e2 0x1ad4550c5cb1537 0x2a1e0b68a870636 0x2a1c0b98a49105d) (w 0x89c5464a498f0a 0x29963578a64950f 0x1ca2546c5dd0d25 0x15a2551c27b0d8a))) (q (q (w 0x9a45244aa58032 0x280c3054a498612 0xcac44a85cb0d06 0x106a501c6b506d2) (w 0x9a45014a97952e 0xc6c3218a31082a 0x193c1cc8480954f 0x2aae11385c09553)) (q (w 0x297618d826914b9 0x6343f386b51485 0x290e55384ed14ba 0x134452ec3930799) (w 0x123c461846b0906 0x2a9e3218821088e 0x2ab61ba86cb0ec1 0x1b8406c4aaf8032)))))))) (q (q (q (q (q (q (q (w 0x3f45534ab18d76 0x2a9e0928123018a 0x13b45218ab380be 0x2a9a521c5370a66) (w 0xf441ea856903d2 0x13b42788ab3152e 0x1a9c49d4aa787ea 0x20b432785e11567)) (q (w 0x2ade2a38ab59052 0x1d643cb8aab149a 0xfd4276841b0efa 0xf5455b85609573) (w 0x2ade2768ab907a2 0x29a255cc0190249 0x20ec07e8abb8c9a 0x17c13b8123105e))) (q (q (w 0xc245218aa7156e 0x292429984ed0a6e 0x190c5188a028613 0x2a3c4164a038636) (w 0x18740cf829c9487 0x292637380d8853b 0x2a3e172871d0e41 0x20aa553c5dd0d29)) (q (w 0x1cc41e343098612 0x2a2411285bb04f6 0x221c27884f70ce6 0x299441647318ca6) (w 0x5b440f8ab78632 0x9a43988abd82e6 0x1872398c17102e6 0xfd454b4abf85c2)))) (q (q (q (w 0x19cc2dd84f10a6e 0x162c2ee4ac18ca6 0xec01e8a790aae 0x48c0648105153e) (w 0x2a24560805f024a 0x1ce43788887044a 0x16ec278873b0f86 0x14dc1fa86530ce6)) (q (w 0x2b0e38e861c94f3 0x1bc4082800101b1 0x2c439a87390dc2 0x2b0402f81250246) (w 0x13c429b83f5055a 0x29e432986730b76 0x2b062a3861c94f3 0x1e0c33985bb0835))) (q (q (w 0x9ec551872f0cae 0x19ea562c3f50e5f 0x2b262de8ac7844a 0xc0c3a187810835) (w 0x14dc1fa8acb94ee 0x16ec1b886cc959b 0x2b1410a8acc959f 0x2b1656785371592)) (q (w 0x1c94566c7830835 0xfd453b82f715a3 0x2b5617b8a8095a7 0x2b141358ad30a6d) (w 0x58a562cacf1592 0x10f422d855f153e 0x7406488a314e2 0x26c13681250246))))) (q (q (q (q (w 0x2b3c562805f04ee 0x7629b83f51592 0x14dc1fa8ac90e5d 0x1cbe53488208137) (w 0x29c61fa82ad1595 0x14da562c18d14c9 0x25c43394a7194e2 0x29c2565c5bb07a2)) (q (w 0x2b2c564809b042a 0x2b4204dc7310a6e 0x2b5429b8acb07ea 0x26de4db841a94e3) (w 0x2b2404d826b14e1 0x27a4423409b8e62 0x218c3278a6894e3 0x29c65388abb14d3))) (q (q (w 0x9dc4178abb1075 0x187425488a29577 0xbcc1708a710a8e 0x3f427686570cee) (w 0x1cf41818a7694e3 0x2aec1568a710d8a 0x9dc136812301fa 0x74565809b00be)) (q (w 0x1cc429b83f514f2 0x2b2413482ad09da 0xb7c551401d8612 0x26e443886f1516) (w 0x2af2398c51f1075 0x67c54e4a7184d2 0x5c404d8abc94f3 0x2b2400e853302e6)))) (q (q (q (w 0x20aa00ec2690612 0xf42c5409b956a 0x92c12389b48613 0x1f9c0c68a66956b) (w 0x33c0924a6790ca 0x151c2b14abb80ba 0x11841b88a0c9593 0xffc2c34ad188ba)) (q (w 0x2ae256bc3f915a7 0x2c43654ab980ba 0x7a40d481250246 0x29a6534884695b3) (w 0xdd2184c03b0611 0x147c4324adb87a2 0x2b7e2f0860c95bb 0x2a92570c5470ac1))) (q (q (w 0x2b6454c4aa58352 0x2a663d887b90d76 0x2b661e283c30835 0x12bc1f4851b0799) (w 0xc6c44e88cb1486 0x20ac40f882d0c86 0x2b8e35a881e895f 0xf742b44ae59056)) (q (w 0x3242644ae787ae 0x1ce4360879115d3 0x2d42224aeb8ee6 0x291205ac455094a) (w 0xc9c54e4455888e 0x1e443ae837495db 0x11642b04aef8992 0xcac5134a4d949a)))))) (q (q (q (q (q (w 0x207c321831b1456 0x14a42968ae51056 0x2a84343452d803a 0x20ac40f831b1462) (w 0x2a7a513c4b504d2 0x2a941648163033e 0x31405885b90c6a 0x48c09286870d0a)) (q (w 0x207c02f86430636 0x289e25a8a271056 0x28ae16486350d09 0x14b45728a270039) (w 0x289e1ee8a868a5b 0x23a410b84bd1491 0x2a741798359065a 0x48c09280c50162))) (q (q (w 0x4540cf81e90352 0x5cc1a581e1055a 0x13dc251827104d6 0xcb43de8aa69493) (w 0x2b2430888e90e6e 0x2924550cae70ac6 0x7425184f7144e 0x2926296827104d6)) (q (w 0x2a9e55587270f71 0x1a4a578c4b701b1 0x23a41fb8a4d0c22 0x1c9c373876115e2) (w 0xd641968aa7042e 0x3140588a9d05e6 0x7a40d48123024a 0x7841568115033e)))) (q (q (q (w 0xf4c138826b0696 0x2482526c1730a6a 0x289e5538a27065a 0x158c5648611130d) (w 0x2a9c2b14a27944e 0x1a64349832d0c22 0x29341e98a2707ee 0x5cc00e8a490a6a)) (q (w 0x14b6296827104d6 0x1a5a22ac64908a9 0x20ea513c32d0cb6 0x228a524c6a70d6a) (w 0x1abc4324a4d8946 0x20ba524ca491072 0x29242574af394ea 0x2bd61ee8560895f))) (q (q (w 0x1a82515c6431455 0x19244224af78bc2 0x2bbe22c8aee908b 0x163a257c52d095d) (w 0x17842d58af98732 0x2bf62a3830895f7 0x1cda57fc3271455 0x106c3be86e315e2)) (q (w 0x20b428f809a8dc7 0x14b40b18afd15e3 0x48c09280b10352 0x2c06257817303d2) (w 0x15a2526cae71499 0x1d643cb83751556 0x1b8c20d80c90efa 0x47c5738a4d0a6a))))) (q (q (q (q (w 0x2ba2371c12300ba 0x2aac3db8a990f26 0x1b8c1e28aef0ad2 0x48c08f805d03ce) (w 0x1cda371cae7153e 0x2aac2b48adb096e 0x106c3be87590f2e 0x2b240ea4a9995ce)) (q (w 0x1ee43898aab15d3 0x49405886cb0d7e 0x2a6429a4aef83de 0x10d41dc4a4d949a) (w 0x1f9c2d583991533 0x278c04d4b0390c6 0x2bc204dc4ed07f2 0x26c29a83f313c6))) (q (q (w 0x2a7c57781e7149a 0x9dc13586e315ce 0x75204dc2ad02e6 0x151c0f3c7b10e22) (w 0x7bc2b485651556 0x2b9c04d805d1572 0x14b400e8b01153e 0x26e257826b02e6)) (q (w 0x12be32686a71475 0x111405a80bb0241 0xb7c33a85570c3a 0x21bc3948aa305ca) (w 0x12fc0b8852904f6 0x88c3298a890972 0x149c20b8a8c816b 0x1cb4042827b013e)))) (q (q (q (w 0x1b8437387890db6 0x2ac406c803915fa 0x2d409181250162 0x12fc11181e90352) (w 0x2d63298a890982 0x1f5c410814f08a9 0x5c4294886f0656 0x12fc25a826902da)) (q (w 0x1c643648104829f 0x14b62b2854703aa 0x4940588ab11572 0x2a240f781230dc7) (w 0x1a4a3c4ca9f0ca6 0x28ee27b853507ee 0x29362de82250ce9 0x1ca413d805f0f11))) (q (q (w 0x2d40a78a3b0e6a 0x12e426084bf055a 0x2d63298a4d1512 0x2c406c87350dc1) (w 0x7a40d48123024a 0x1ca61968358829f 0x53c55088e90ce2 0xab405a81731476)) (q (w 0x2a2425c84c1097e 0x291a05ac653149a 0x2d4538414f888e 0x27c20b87348f13) (w 0x19b42ab861c948f 0x25c64b8867494e3 0x25c2546c51f1059 0x1ccc181837514e2))))))) (q (q (q (q (q (q (w 0x214523827b042a 0x1d7436d872d0e82 0x1b9c3728039088a 0x2c406c8ab10dc2) (w 0xab43c48123024a 0x88c25f84b90982 0x29c23c4c1a903d2 0xbdc1ac897105ca)) (q (w 0x12fc26083750d8a 0x1b8437384450eba 0x48c09280b101b2 0x6a43c4817304d6) (w 0x12e4156822303d2 0x2c455840d9897e 0x1e26016800c888b 0x291e534864d0e5d))) (q (q (w 0xdd41ac86710ad1 0x1b143a587570672 0x2a3452343758d8e 0x2e41ba86571582) (w 0x12fc26081630176 0xdd607e8173153e 0x17455c852d03dd 0x5cc54f83750006)) (q (w 0x115622a882086eb 0xdd4296c11f018a 0x9c40b984b5097e 0x26c06c80b504d6) (w 0x28c455b4375803a 0x9a4534caf3148f 0x9b437181ee9543 0x1b8e1568aa100be)))) (q (q (q (w 0x1b8c091805f14d1 0x1b8e1348abd153e 0x29362de89431499 0x2d406c83750dc5) (w 0x7425a809b097e 0x26e072800c803b 0x209a05ac5cb038d 0x5c0f7401d803a)) (q (w 0x32405d845c81b3 0x1b8e1138ac686eb 0x1d2c534ca3b0671 0xd6c16f88e90d8e) (w 0x17843524aa186ba 0x193428f872e956f 0x211c07b8a9c8e5f 0x7b40cf872f1573))) (q (q (w 0x3f4550832f049a 0xbcc1a581e1022a 0xbfc296835b06ba 0x130425c866f06ba) (w 0x2ba2296c35d096a 0x68c11781ed153e 0x1d2c3a786c70e2e 0xd7416f8a189543)) (q (w 0x1c6c3b04ac786b6 0x2a7c5648a7b03aa 0x68c11781ed15ce 0x7ca53dc35d158e) (w 0x14d2563c1a900ba 0x14d2574c4a315b2 0x13241e083d30a02 0x1e1c3c0879315d2))))) (q (q (q (q (w 0xc1c39e87430e8a 0x111c24788b895d3 0x7c402f8ae895df 0xab4108832f049a) (w 0x29ec1ae835b05be 0x1cda296c2ad0a5a 0x2a7c0ea871314d2 0x7b456485630c22)) (q (w 0x2a8450c81a3045e 0x12dc25e84bf05be 0x16ac1dc4a69855a 0x1f944308a73086a) (w 0x197c353868494e7 0x2c0c5398a7b8c86 0x32421f845f06de 0x14c02c805f0d76))) (q (q (w 0xc1c51789b50e7a 0x844129832f049a 0xbcc25a82ad14d2 0x2b1c1ae835b05be) (w 0x14b600e852d097e 0x48c092803b0889 0x3dc22a4a6983e2 0x29d442344559042)) (q (w 0x29d625a845494e7 0x29a2422c6431089 0x67c0f94a9f958e 0x30c049800c9543) (w 0xa6c0558a5b15d3 0x31453c4af1886a 0x87a53cc12503e6 0x172c055836904c6)))) (q (q (q (w 0x1a1c21a829b0cc6 0x20ac3eb8a3111fa 0x17c580c31915ca 0x28ac4154b0380a6) (w 0x314550831915ca 0x12d45818aa1824a 0x12fc296801d103e 0xa1410f452d94ea)) (q (w 0x2bc657887da9607 0x19245784b05829e 0x2a72578c053160a 0x180c1dc4b05940e) (w 0x95404588ff070a 0x10d402880a70156 0x24c08980690736 0xc9c58280f3001a))) (q (q (w 0x1f6441c80c30c86 0x5c40b9816d022a 0x1f9414d878480a3 0xcac34b40a782e2) (w 0x2c0c18c8a6706d2 0x23f42e586510cc6 0x5b418c86b50d0e 0x5c418c80a7113a)) (q (w 0x12fc02880a70c86 0x14b42948a7508a6 0x1f6a028c1e1096a 0x17c0c080a7829e) (w 0x14b61568ac714d2 0x47c07e8ae902d5 0x2c1405380c501e6 0x14b4276832b022a)))))) (q (q (q (q (q (w 0x14cc1798a6900be 0x2bcc1ae835b158e 0x14400e81e1055a 0x78408a8a78814f) (w 0x29cc55b88428a5b 0x94c197824d136a 0xfd420d877d0d8e 0x14cc1958acb09da)) (q (w 0x2a7c02f835b0a6e 0x20bc1ae82ff05ee 0x187c3108649108a 0x14400e82ad014e) (w 0x1f6c0cc8af0814f 0xab45638a6900be 0x15a20a7c14f0c07 0x740a74785833e))) (q (q (w 0x1924301414f814e 0x29e00e80a7029e 0x106c06486c10efd 0x53e02c805f15a2) (w 0x180e29682f314ed 0xfd455d8acf029e 0xf441ea86cc94cf 0xd7419388388d9b)) (q (w 0x2aec0a7852d05e6 0x14cc1fa8a670d9a 0x29c028801d0a6e 0x12ac2af867294cf) (w 0x1b04506877308b6 0x7cc0f883750076 0xfd455d814f0246 0xfd455d814e86eb)))) (q (q (q (w 0x29ce29b85330d9a 0xdd4539834b1541 0x7429b85330d9a 0x29e53380a700a2) (w 0x207a1bac29b0fad 0x13dc34b4a6782e6 0x29cc5168abc94e7 0x1d0418182dd05be)) (q (w 0x19cc33b86c1045e 0x2b4422e8613087e 0x5cc1568059023a 0x298a53acac702e2) (w 0x298e00680690226 0xa6c21a80c314b6 0x29e60b8816d0fae 0x2a7e0b883751579))) (q (q (w 0x1f5c043814114c5 0x1184062815b02aa 0x2a7c32986730abe 0x7cc0f881cb0632) (w 0x298e0b8816d14ea 0x5c40b980531601 0x7c40e58a7894eb 0x11545338a6314ea)) (q (w 0x29e028801d014e 0x3f408f80c51539 0x7b40cf8ab90e5e 0xbfc363832f049a) (w 0xd741ad8ad505e6 0x287222ac1e1022a 0x29dc0c080f705e6 0x115441787d90c92))))) (q (q (q (q (w 0x106c3be8415003a 0x14dc29983f51596 0x180a22ac05f00a2 0x14dc565853307ea) (w 0x1156028801d08aa 0x180e56d83d1136d 0x7b42b4824d14a5 0xcbc50c472f85be)) (q (w 0x1e1c3c08ad90a02 0x68c183873d0e86 0x180c16f83f50e5e 0xd6c179852d00be) (w 0xfd456382ad06ba 0x292a296c5370a66 0xe4c397c4830222 0x134424783cd111a))) (q (q (w 0x20bc41c844709c6 0x7429984ed0a5a 0x29e22a8051014e 0x221c33b86550a01) (w 0xc0c10a81d488ab 0x282c2b285bd0a8e 0x291a280c73f03da 0xb7439b84f1145a)) (q (w 0xab428081a30606 0x1cfc02f80590696 0x1dec388878708aa 0x17c301841b0efa) (w 0x2b2c29983f5158e 0xab453444558a6e 0x115656384550a03 0x1f5c521829b1405)))) (q (q (q (w 0x211427684151056 0xc6c415452d80be 0x1a52296c52d0c07 0x2b1c28047878cb6) (w 0x14dc29984550a5a 0x29e028801d014e 0x232a22ac5e71275 0xc9632183250b96)) (q (w 0x1b341fa814f145d 0x7455d85370a66 0x299c00ec0a700a2 0x25c21280a880a3) (w 0x5b414d8a92814f 0x53e0b887d68153 0x209c00e80510152 0xf441ea8872803b))) (q (q (w 0x27d4148836880a3 0x2a635783430306 0x109639d87b70b7d 0x1f142ee450187aa) (w 0x2242e582428a5b 0x211617f893e8487 0x209a4dbc4bf0a65 0x7600e8a038b42)) (q (w 0x1ca250ec6550ced 0x9c4392472985ee 0x3dc5764a2f84d6 0x291e197835a9487) (w 0x29ea00ec01d1045 0x1a9c1924a4b864e 0x298e29083cc94a7 0x163a533c74f0671))))))))) (q (q (q (q (q (q (q (q (w 0xe642f0848b0c6e 0x18c43524a698b56 0x29de51388e894eb 0x27253cc43d08b5) (w 0xcf44f240398072 0x2763578291050a 0xda24f2c7c30bb9 0x26a2549c29b031a)) (q (w 0x178404e85ab0bc2 0x111c5544a9f8d5e 0xe641de4aa1891e 0x2ae633186829553) (w 0x2af622d855b0ce5 0x27f256dc3f50a65 0xc9451e893b04ca 0xc4c2e5868284cb))) (q (q (w 0x18c42c74325843e 0xd1c4fa4a3d8d36 0x13dc278873a95d3 0x13dc278877295e3) (w 0x28de21e8a3695e7 0x12f420cc4190a6d 0x2c0e1488b029603 0x2232583c4bf1055)) (q (w 0x1954339488d888e 0x2c2e17f835c9613 0x16542c7826103b9 0xef401283b484c3) (w 0x2c36072846c804b 0x2542502ca050589 0x138c4404b0f8bce 0xd1c34e4b118b92)))) (q (q (q (w 0xc8c1624b138bd2 0xaa41644b1581ee 0x281405a82c2962f 0x2d6314862f0d06) (w 0x14d258ccab506b5 0xfc1c74ad795ae 0xddc3af87b69637 0x8bc00c8b1d8b7e)) (q (w 0xdc44394b1f88ba 0x2b6c29b48738b76 0xfdc1f9858695b7 0x3256bcad71643) (w 0x2ac0568093010e 0x2c962f086089647 0x20a2593c27506b9 0x14542404b298b36))) (q (q (w 0x2cb6088800c9657 0x2bea0d8c22b0361 0x33c2304afb8c9a 0xbf433a4b2f86e6) (w 0x1b143d885be9663 0x2cd618d82c49667 0x2cde00386f10205 0x2ce6288841d0a81)) (q (w 0x32208c4110741 0x4d406e8b3b80da 0x3b409b4b3d8262 0xc5c4d94b3f80ee) (w 0xb2a4d9c6b1067a 0x1a02165c6b70c86 0x13b423c4b418d66 0x2d162e186809687))))) (q (q (q (q (w 0x2725a3c1410019 0x11204ec64b0bc2 0x171430740458086 0x2d2e35589849693) (w 0x325a6c0fd10e1 0x1c40064b4f8552 0x2d4e083800c96a3 0x27e45aac33d06cd)) (q (w 0x4c4020813696af 0x2d6e3298abc96b3 0xdda5aec9db0ae5 0x2b25afc6bb0eae) (w 0x7042b74b618112 0x12fc4434b638b8e 0x36c073800c96cb 0x2da62a5856e96cf))) (q (q (w 0x10125b5c0d108b9 0x111c23344058806 0x1a8412d830c96db 0x25540c1834306ce) (w 0x63450d836296df 0x2dc6218860e831b 0x14ca5b9c0f31445 0xd725bac4b909de)) (q (w 0x15025bbc2ff0dc6 0x2dee2488b798862 0x12a625184a908b9 0x242a5bec2cd11b9) (w 0x2dfe1b6836705de 0x66c5c0c50d16f5 0x194c30e4b838d72 0xb141548788970b)))) (q (q (q (w 0x1a823c4c46f0582 0x99c0b54b878bd2 0x126444f42678d42 0x26ae4d582c8913f) (w 0x2e2621884910a71 0x2e2e07a837f08d1 0x14fa5c6c3210d09 0x192c55b4437886e)) (q (w 0x2e3e1ca858e956f 0xb025c8c64b0bda 0x1a6a5c9c2d1037a 0x2be25cac64b0bc2) (w 0x143c3504b978c9e 0x1ab44934b998bce 0x19141be846c924f 0x2e6e11d81c488db))) (q (q (w 0x24c25cec3210d0d 0xa5c47b4b9f852e 0x4c25d1c6af1743 0x193c45c4ba58312) (w 0x1aac31f8b8c9173 0x2dfe5bf82c0971b 0x2e9e0de82cd0581 0x1a825d4c56b08dd)) (q (w 0x29525d5c5e70a42 0x10c429d4a558c82 0x2ebe32f892a975b 0x27b25d8c37d0ae1) (w 0x7c09749ed8c82 0x2c4a00fc0e702b6 0x5cc2994bb38cbe 0x24d60c38934976b)))))) (q (q (q (q (q (w 0x2ede0c3807b0259 0x14fa5dcc27706b5 0x170c2b74bbb8336 0x121e0258486977b) (w 0x18325dfc1850a79 0x19044614bc18532 0x2f0e223848f1187 0x26621cfc39f0915)) (q (w 0xd8a4ccc64101d6 0x107c1df4bc5912a 0x2f2628e88cc978f 0x23325a2c63f1689) (w 0x14ea5e5c50d0922 0xc645d34bcd884e 0x2f46218853e979f 0x23e25e9c2970c1d))) (q (q (w 0x17c0924bd5818a 0x2f66225846a97af 0x182a55cc5c31571 0x112c2364bdb84ae) (w 0x2f7e2a5857297bb 0x248a5f0c5110a75 0x1adc47849238a06 0x275e31f89d691e3)) (q (w 0x2f8e204840b0d41 0x2f9632783990b2d 0x14ea5f3c19d0a81 0x22e25f4c4df030a) (w 0x22c0564beb889e 0xc9c473442f885e 0x197c19389d697db 0x2fc620f860c97df)))) (q (q (q (w 0x2fce307840b0c0d 0x19345d9c6a71765 0x996353826497eb 0x5525fbc19f0ae1) (w 0x116a5fcc19501d2 0xdf45b64bfb897e 0x2ff621483be96db 0x12125ffc44d0909)) (q (w 0x15b2600c44d0a2e 0x189431b85731736 0x300e21883be9737 0xd7206fc0df17b9) (w 0x1acc4734bdd82ea 0x170c3538680980b 0x1a22603c63f0cbe 0x20409a4c09896a))) (q (q (w 0x1152606c49d1817 0xb9c1ab44558a1e 0x303e38a81d485cf 0x22c211cc2390389) (w 0x52417848b18a96 0x304617e83588293 0xed401283e70709 0xf242118b0e870b)) (q (w 0xd1450f4b0f8d5a 0x287e10f89530646 0x2362149c293050e 0xa0430348d984fa) (w 0x304e34383150bca 0x30560ec82810419 0x163a60bc43b08f9 0x128c1e34c198c96))))) (q (q (q (q (w 0x193c5774c1b87ba 0x1784325859695df 0x307e01681c4983b 0x161c2c5824f03a5) (w 0x308e08d85349843 0x27be358819113dd 0x309619086b50d0d 0x309e06580d30d95)) (q (w 0x248a614c4bf12e9 0xf32491c4cd089a 0x87a615c41d084e 0x1a0411f8c2d85da) (w 0x1ecc15c4c2f8d0a 0x2db63228b6c8f67 0x2cae326844d1655 0x2cda618c3010ced))) (q (q (w 0xae415e82a10036 0x8ac5994c3388b2 0x19dc33a83dd14e2 0xadc115867a986b) (w 0xfcc1c84c378602 0x30ee39d865c9873 0x14d2446c48f1119 0x302422d4c3d82e2)) (q (w 0x22f645e847a987f 0x177420d87830f85 0x14cc1e986931476 0x310627a81730a6a) (w 0xd9a621c54b15f5 0x192c4c24c458312 0x1b5c0304c478bc2 0x2be62a58af89893)))) (q (q (q (w 0x1a4a3b7c7390edd 0x220a625c65309ea 0x16fc33a4c4d897e 0x29a63268a68989f) (w 0x26fa628c1891789 0x2d5c4fc830b067a 0x2d5e08b847e937f 0x314e322837d08dd)) (q (w 0x23825f8c5e717e1 0x31560cb88e1893a 0xbcc48e4c578d66 0x266e24e899a923b) (w 0x4b262bc4e118ad 0x1d743a14c598102 0x11ba62dc30506ee 0x3144d14c5d8c66))) (q (q (w 0x31161698c449347 0x4ba13fc27f1359 0x10242a14c5f8102 0x318627a85328813) (w 0x2ed2264c3d30991 0x125c2a14bb589ea 0x184c4a24c638862 0x14d2632ca3b07e6)) (q (w 0x31a62768c67882a 0xeea635c17306b9 0x166c4f14c6d870e 0x28fe1798a3e93c7) (w 0x17c25f5c10917d5 0x31be303860f0816 0x31c62e4842d0c1d 0x291245cc4951171))))))) (q (q (q (q (q (q (w 0x139c522c4470c82 0x31d6190890e98e7 0x2db2623c6a7188d 0x126c06f4b6d891e) (w 0x2fae24a8bea81bf 0x23ea63ac6b518e9 0x166c4da48fb8d5a 0x31e62cd8afc98ef)) (q (w 0x2ae2562c29b1589 0x190c4784ab98c7e 0x2fbe3538bee91e3 0x2fe260ac5ad1829) (w 0x166c5644bf98632 0x21ce261887298f7 0x2c5254fc64b153d 0x187c05a4b158c92))) (q (q (w 0x285e3218a16816b 0x1e224dfc6af137d 0x190c19247898c92 0x29361118a4c864b) (w 0x304a591c1811645 0x18ac2cb4c138b5a 0x130c56745938b26 0x1b361e986cc8b2f)) (q (w 0x142565c3d31595 0x193413240518986 0x167c2d0885a84cb 0x1f842cd87e2959f) (w 0x12dc25e83c68fc3 0x151c0d3856498fb 0x32062708bec98ff 0x1a1c51586331751)))) (q (q (q (w 0x3dc19384e70d0a 0x18342f583cc9753 0x71c10181ff0756 0xb1410f802d07ce) (w 0x198411d846b08de 0x1a1c31986350cc6 0x3dc19388fd1456 0x31fa016c64109ce)) (q (w 0x2ad40f641ff8b36 0x320e0d782ba8407 0x32160e8805903dd 0x10da643c6a91275) (w 0x135447e44378d5a 0x1e0c3db4c898cc2 0x323621985429917 0x2aba647c6ab1739))) (q (q (w 0x324609281230162 0x150a649c0ff08f5 0x10c424b84db0336 0x203264ac6b90a87) (w 0xe2449e4c978b42 0x21c423c80ff127b 0x1cdc3cc84fe9933 0x26e07c809a9937)) (q (w 0x26c23783a308d5 0x1934226848a8137 0xf1c25d845a81f3 0x327e3658b5f193b) (w 0x3286261896308b5 0x116c33b80191089 0x1b8406a484588ba 0xb4462c4ca38d76))))) (q (q (q (q (w 0x329e11181b4994b 0x14f2654c5ef0d49 0x137c29f44098812 0x143c29f4cab885a) (w 0x3443aa4cad883a 0x32c617f8676995f 0x30b2593c16f164d 0x54c0aa8263047a)) (q (w 0x26c20a9c16711be 0x1a4a11ec64f0732 0xe4246fc65909f2 0x298429d49b18eda) (w 0x13e427d88e8985b 0x1a2e14f868a9967 0x32d6311863708dd 0xf4e29a83d30a65))) (q (q (w 0x209a65bc0e30019 0x1ce43c84cb99652 0x169c57c4cbb8992 0x2a5c13a88e895f3) (w 0x158c1ec85c0997b 0x31fe0d3854718fe 0x8c611d82310c11 0x18c65fc6bb0d9d)) (q (w 0x6cc12c870c9983 0x1c8438a81d29987 0x331e27d8698998b 0x187456884a71875) (w 0x1ddc27a86989877 0x13541e647778c3a 0xc344dd4cc989d2 0x12fc34487f89377)))) (q (q (q (w 0x57c0ad4ccb896a 0x69c15d415f82b2 0x8340118206999b 0x1cd43c584c4999f) (w 0x8fc11a836899a3 0x8fe1678b3e846b 0x328a533c21714cd 0x13bc3b94cd38162)) (q (w 0x92c2ee4cd589e6 0x3bc24d846899af 0x69c36140ef86fe 0x336e25f845c99b3) (w 0x164266ec4f510dd 0x1d9c1c84cdf8b4a 0x16c42b64ce18ee6 0x3396325869c99c7))) (q (q (w 0x26c2558c4431561 0x307c2b649b18d96 0x192c5a54ce78ade 0xac060800c99d3) (w 0x64c5b3812e8057 0x33ae59b847c8183 0x235a4e8c9d108dd 0x158a46bc2d10102)) (q (w 0x1c9a676c229045e 0x23a2677c2f505f6 0x33ce17b8cf185fe 0x18267ac1a503e5) (w 0x8a41ae4cbf997e 0x33e60b9835a99ef 0x2ede06d8107176d 0x19ca67dc7090e41)))))) (q (q (q (q (q (w 0x2cda67ec6550976 0x13c2434cff8196 0x34064b085de890f 0x19d2681c4bf12d9) (w 0xdcc64c4d058ca6 0x342625c89bc9a0f 0x14ba685c19f0579 0x3445074d0d89ea)) (q (w 0x15940d885609a1f 0x344614f82b68363 0x344e27b85d70d25 0x136c286848d0a75) (w 0x345625d8a78891b 0x7ca68bc58503dd 0xaf268cc1a304e2 0x3240904d1b81a2))) (q (q (w 0xdcc2b24d1d81fe 0xe344f14d1f8352 0xf1a691c1d11a43 0x5c2b24d2589f6) (w 0x34a64a0845e9a4f 0x2be24d0c4911341 0x1c0c0be4af98c9e 0xb7c4644d2b878e)) (q (w 0x34be219853a9a5b 0x1a22698c24d03e1 0x128c3394d338642 0x45c4414d358caa) (w 0x4043654d3790e2 0xbe433a4d3981fe 0xdbc47c4d3b8cae 0x30460b98c109a7b)))) (q (q (q (w 0x34fe39c8791098d 0x125c29d4d4189f6 0xcbc19687249a87 0x351e63c8c169a8b) (w 0xf1a6a4c43b1941 0x13845ce4d4b87f6 0x3d41c14d4d8d6e 0x3f40ca88d68707)) (q (w 0x18442c44d4f90e2 0x1b1439e83049aa3 0x106626084189aa7 0xd8a6aac4ef078d) (w 0x94c2c44d57832a 0x10541db4d59849a 0x2ee60ba8bb89ab7 0x1b026aec49518bd))) (q (q (w 0x4040904d5f81a6 0xfc0f84d6180b2 0x35961c880371ac7 0x11e46b3c03d19a5) (w 0x305a6b4c43b10e2 0x1d9c06a8d650162 0x35ae1e387730dd6 0x35b600881a903e5)) (q (w 0x7ca6b7cce108f9 0xfe423e4d718036 0x28526bac8711ae7 0x8a43924a158d52) (w 0x7cc12c824d05be 0x4041ad835d03e2 0x6d26bbc1170232 0x7c40f6811d19ee))))) (q (q (q (q (w 0x1b2c1c6847c99ef 0x128c53c4d799a72 0x35ee3b083c706ee 0xe340f88033182d) (w 0x351466341d183a2 0x35f61bb89410ebe 0x1c8c17282e106ad 0x116c60d85609aff)) (q (w 0xfe4255877306e2 0x10ec6bb887108fa 0x35fc30e80c9019e 0x10ec6bc82590d82) (w 0x151c0e880c9019e 0x1acc19389cc9b03 0xba617484ac939b 0x2bd61b88af508b5))) (q (q (w 0x360e4f183fb0bbd 0x2aac63d81e3136a 0x2ad655a87b90f8a 0x1c941e384f9144d) (w 0x31ec0f189b50bae 0x9643dc8ab51556 0x348c13582711af2 0x2bd406480cf1b0b)) (q (w 0x26d26c3c43b0a8e 0x1dcc64c81e307fe 0x2b5422c84bb0aca 0x9ac138843b0e4a) (w 0x33c36082590a8e 0x2bd46c38d898192 0x361e21d85471a46 0x2bfe35984e115fd)))) (q (q (q (w 0x1dcc1ac81171ae9 0xbdc30e84bb05ca 0x1b04392865715aa 0x324067843b04b2) (w 0x1d841bb8c9c9aeb 0x362e253861c993b 0x9643ca8d7f098e 0xfe469f4d8d9af2)) (q (w 0x3fc438847d0952 0x11741eb82ad1b1a 0x151c21d845f06e6 0xe245694d8d9a46) (w 0x10ec6bc83c71932 0x23a42de8c7a95a7 0x26f20f2c1cf03ca 0x363e4da81ed0346))) (q (q (w 0x194c30e82a303ca 0x11f41fc8c9b0a8e 0x2b4c07f8d1d10e2 0x348c2a3843b0976) (w 0xdcc22e83d71b1a 0x22ea0f2c43b08be 0x13ec23c8d8d87f6 0x364e28883cc9b23)) (q (w 0x351a6cacbd1121e 0x5bc0314d47871a 0xfe45438c7a9b2f 0x21c423e81e90952) (w 0xf5c6c280ff1a3a 0x10ec22f837308ba 0x19b4151861c9b33 0x7a41fc8c7b0f9e)))))))) (q (q (q (q (q (q (q (w 0x3fc68e887108fa 0x348c6cc84bb15a6 0xdcc22e83d70a8e 0x3666135843b08be) (w 0x20a20f2c1e51051 0x131a0f2c1e51b32 0x11e469c84a90f2a 0x117422f83d708fa)) (q (w 0x10c424f4d9b8876 0x24ea6cec3bb0772 0x366a6cfc5e10c96 0x11cc2298d9d070e) (w 0x10ec22f836f022a 0xf142634da18b56 0x1e546cd8d651b47 0x14c0908d390eda))) (q (q (w 0x117422f83d71b42 0xd5a6d0c5790876 0x75430e824d0cde 0x1afc12c87131afe) (w 0x7c40f981010ab2 0xdcc21d8d1d0242 0x1c9412681ec9b4b 0x19bc17f861d0ab2)) (q (w 0xd6c1ae8d7f05be 0x11f407f811b04b2 0x14c02c8d9d070e 0x114c2d58da11b4a) (w 0xdbc22e811508e6 0x15e421d845f06e6 0xf141c84da1855a 0x1db43ca8da5898e)))) (q (q (q (w 0x14c09081011a72 0x45423983871b3a 0xdbc2298d9b1b4f 0x117c1b9845d07ae) (w 0x36a62d585790876 0x195c0f7855f0ce9 0x964389872503aa 0x49408083530d7e)) (q (w 0x9c41b98d1d0242 0xb9430e4dab84d6 0xbdc33a83590aaa 0x46c12c87250cae) (w 0x36741c3847d01fe 0x36a46d5805300b2 0x45423984530b56 0x10ec22f837306de))) (q (q (w 0x368413582710af2 0x151c62041e583ca 0x84467683390c22 0x33e41ae82df060e) (w 0x30e423c4c4182e6 0x366466a85351b43 0x117425f83d71882 0x1db4360812500be)) (q (w 0x1d1435f874b1a72 0x47c08080ff04b2 0x10ec22f837302e6 0x10da0f2c2ad03ca) (w 0x7943ff44378a26 0x361c1568d8103cb 0x1646b14c4183ca 0x358e69c86cb08fa))))) (q (q (q (q (w 0x361e23e83f90721 0x21c423e83f91ac9 0x358c3b68d770876 0x366606480cf0876) (w 0x67c4128aff1055 0x36ae08c8da983de 0x1e1a6d6c0c510e2 0x3146d54daf99ae)) (q (w 0x1c4c0ea8dad1b0e 0x10ec36586bf0eda 0x361e13580c9019e 0x36ae3df8daf0e41) (w 0x335c57a86110d29 0x1cda6d6c7c5078e 0xbac3de861915ea 0x4f43c3865b0bba))) (q (q (w 0x4f66d686fd0e4e 0x16423e803f1b51 0x31421d8d870202 0xbdc33a46fd9b32) (w 0x1c840f786110aae 0x1afc38981d51aea 0x33c08c81010d82 0x155e13582710192)) (q (w 0x326a50ec4bb1439 0xd441a98a1d027a 0xfe44d880590246 0x165c2ab887108fa) (w 0x324067843b0dfa 0x31046cc826b04e2 0x36246c2413d83ca 0x151c6918d8115ea)))) (q (q (q (w 0x155e06480cf0876 0x14cc1f984b70ee5 0x10ec29a847907a6 0x1b3636685368dfb) (w 0x1bf42798cd518fa 0x5cc0808d390d82 0x13cc02c89b09883 0x3104438847d0246)) (q (w 0x4f42ab81730876 0x79406480cf055a 0xc9c2708b04827b 0x16f433a41e5830a) (w 0x4f609e87fe8aaf 0x26c26c0c37108b5 0x361606480cf07f2 0x20ea6c3c3271b29))) (q (q (w 0x361a6c4c6b70d2e 0x23446c4881f0322 0x20ac4128643064e 0x12ec30e872305ca) (w 0x117425a84b7094e 0x21c407f813d055a 0x361e250843b0a8e 0x1164253829d0ac9)) (q (w 0xba4391429d818a 0x276441d42e98c2a 0x159632184e111a2 0x19642b285331049) (w 0xa74174861d0ca2 0x10ec1568643064e 0x1954174861c853b 0x45c14e882b0976)))))) (q (q (q (q (q (w 0x2bd412c8ad31b0e 0xab421d85471a3e 0x21c408080ff027a 0xba653d883a853b) (w 0xba42b2c89d1059 0x34c2174c3270c86 0x196c198811b1516 0xba434986990a6a)) (q (w 0x46e33584b5098e 0x46a174c2e50e45 0x1e5422e83d7027a 0xf1435f874b1a72) (w 0xdcc4d883fb07e6 0x21c407f810108be 0x2a2e21d8479053a 0x59c29f81451855))) (q (q (w 0x34c60c885130d62 0xcdc6c3c82d104a 0x20ac25f88bb103e 0xdcc4d883fb1516) (w 0x4f422e845f096a 0x3fc07e843b08f2 0x2a2e14e88710202 0x7bc0f9824703a9)) (q (w 0x46e1fd811a9b13 0x31f425e84b707e6 0x1e54438843b08f2 0x365461c85309b2b) (w 0x2a7431a89d9104a 0x45432183270592 0x45c0628479027a 0x10ec3a58d390eda)))) (q (q (q (w 0x1afc3898d89033e 0x2a2c08c80ff019e 0x36564388101053a 0x36663eb8ac51059) (w 0x27c45d881f0632 0x2141f983fb07fa 0x365441585971362 0x1c4c36c8d890346)) (q (w 0x45c08c86bf0d76 0x40414e8a8b019e 0x10ec438847901fe 0x14a4695429d827a) (w 0x11f408f805f07f2 0x12a456980ff1a3a 0x348c14e813d08ba 0x10ec2a38af51a3e))) (q (q (w 0x209432f89d887fb 0x20e2545c81f105a 0x269c5164d1d943a 0x1ac41b4855f04d2) (w 0x209418c819b0cf2 0x347419b882b105a 0x1c8c17082dd1516 0x12ac27c845b0c3a)) (q (w 0x2b4c12c84ef0946 0x347c57a83fd0192 0xab421d85471a46 0x1cd21fec29d027a) (w 0x131c6cd878b07f2 0x117422f83d70952 0x34e463e4a8b8876 0x14a4279811f15a7))))) (q (q (q (q (w 0x48268ec43b08ba 0x34ae69c86cb00b2 0x1d9423e80050721 0xf1c39b8d391a56) (w 0xcdc07e8d869b2b 0x12d41fc84fb08fa 0x34746ca843b08ba 0x12a41eb8373103e)) (q (w 0x361e21d845d08be 0x11f46cac03f03dd 0x36226cdc10100b2 0x1afc23e87130232) (w 0x33c21d8d9b1b0a 0x1ccc5364d858192 0x156433c861d05c2 0x128c255845b0abe))) (q (q (w 0xb7c538867494db 0x1c942ee878705d2 0x36a60d186531512 0x1a7a6d6c13d103d) (w 0x13d419b882d0d56 0x18bc31a89d9104a 0x13b432183270592 0x1ef46d484c69b5f)) (q (w 0x1cdc39d8d630f16 0x13e427d83c70e6a 0x361406480cf0876 0x116c2af894a9b53) (w 0x165c6c2843b1b52 0xda404f8a2c9b53 0x59c35880850286 0x20b418c86d90336)))) (q (q (q (w 0x45c08c86bb104a 0x11f419b80fd0202 0x326c1fc83f50802 0x165c06784ed1b52) (w 0x67c6d7882b14da 0x3246c281a3018a 0x1b6621d82ad1b0e 0x19ec33986570605)) (q (w 0xf1c2af8747145b 0x1b6425f84f308b6 0x36bc415859714da 0x36140cf81a31b5a) (w 0xff46c380c50192 0x4f4156843b053a 0x13845e8413d8ffe 0x131a14ec19b0d6e))) (q (q (w 0x1a459143fd8f16 0x3fc5af46d9801a 0xf5c591c10114db 0x1a2432886929b0b) (w 0x209c5f7882c9b0f 0x16141a886991b53 0x6c55d81ef03e6 0x36926d6cb5f002a)) (q (w 0x1c4c38c878d0ed6 0x6c55d8d8902e6 0x19ac6d68d85002a 0x40407f843b08f2) (w 0x195c6274da587ae 0x23a46d8c7b11b5b 0x20ac6d9c4bb0e6a 0x7cc1a981cf04e2))))))) (q (q (q (q (q (q (w 0x5400d8abb03de 0x36d61eb838916be 0x131c6dbc6570ce9 0x16fc1c886c7078a) (w 0x9c43c687970ed6 0xd4c12387130e32 0x7bc6c481f302e6 0x361400a801b1576)) (q (w 0xf5c40f8da51b6a 0x10ec23c845d08be 0x3696438810101fe 0x6d40f8821103a9) (w 0x35da6dacd89194e 0x40412c8a27145e 0xce41aa4db981fe 0x6d410982110452))) (q (q (w 0x130c33b4355994e 0x20ac6ba82f70cae 0x160c1388a2f1b52 0xd540f781f3039e) (w 0x1c346da881f1b72 0x1afc12c87130e96 0x369406781170232 0x40407f813d055a)) (q (w 0xd5621d847910e2 0x361c6bac5c3104d 0x20b418d8643096a 0x16146c3c4b5114e) (w 0x2d7c00a801b03de 0x11e4438810101fe 0x10ec22e845f07ae 0x30e41e2811a9b4b)))) (q (q (q (w 0x1e343b5874d0722 0x362438987190e2a 0x36946c280150036 0xd2c23c88710202) (w 0x10ec22e845f07ae 0x20b435888248237 0xc646d2c3690f1b 0x12fc45d8db9866e)) (q (w 0x1c6c6c44dbb9056 0x36f62c283fb078e 0x9a441584bb1b76 0x2aec0f781f302da) (w 0x46c6c280150036 0x40422e845f07ae 0x46e21d847910e2 0x27644128c7d0a65))) (q (q (w 0x190c0cf82c90c6a 0x353441249d98636 0x2d7c1e885311aea 0x7bc2c28d8708b6) (w 0x1c346da838913b2 0xab435f871304b2 0x36624ecc43b08f2 0x35361568ca70146)) (q (w 0x7cc13481831b49 0x252c19b83191a9a 0xf441ec83db0a62 0x20ac64f84c308b6) (w 0x1c346da838913b2 0x34e435f82590e26 0x31406781170232 0x3fc08083550236))))) (q (q (q (q (w 0xab421d887108f2 0x13ec39a411b827a 0x131c3c58da906ab 0x18721edc5290cd6) (w 0xb843c385318b02 0x1cd46d983fc8b03 0x1b1405b82ea87fb 0x19d42df87b10dee)) (q (w 0x161c41586190c22 0x9c41a883fd07fe 0x11dc1ed881f06a6 0x7cc0f782470a52) (w 0x29b455d80150036 0x117c2548d6107ae 0x46c21d845d027a 0xbae6d4882a816f))) (q (q (w 0x9c42df86c71b6e 0x1cdc27d881f06a6 0x2dc6c487130f2e 0x7cc0f782471576) (w 0xf5c53680150036 0x46c2548d6108ba 0x2de21d845f027a 0x131c41683550f15)) (q (w 0xd5625a866b114e 0xb7c17085311191 0x9cc32988e907fa 0x1e6c6c4817d09fe) (w 0xf1c39c871b0e06 0x7bc12385290876 0x20ac6dc84fb03e6 0x9a4294816d06aa)))) (q (q (q (w 0x2aec05b834b03e6 0x4f453680150036 0xf5c6b0811b0952 0x2de21d845d08be) (w 0x4841fc805d1281 0x12a41eb80b708fa 0x4f421d845d08be 0xbdc6d640b78236)) (q (w 0x35dc517827102fb 0x1b0466a84c7103e 0x96435d878b0f6e 0x128c08080cf0192) (w 0x196c2c0835886ab 0x329c51781ef065a 0xf6e27f881f1aee 0x128c1aa83c1097a))) (q (q (w 0x10ec3cc81170236 0x1c4c12c870d1b6a 0x33c08c80c90d7e 0xab409e8101016e) (w 0x1e6408b83da86ab 0x1c4c12c870d1b6a 0xab408081190d7e 0xf041e183d10a6e)) (q (w 0x10ec1aa845b1646 0x324067811b027a 0xdd21aac0b7022e 0x56c13480830146) (w 0x13ec18c81831b72 0x12d425183c707ea 0xdd4536845a86eb 0xdd6080843b19aa)))))) (q (q (q (q (q (w 0x7cc44a826906d1 0x67c0e081830d6e 0x20ac6d78827104a 0xf6422d43db8632) (w 0x13fc1ed84c31296 0xf6e1e183c10876 0x31f422d83d10a6d 0xd541ba83c107b6)) (q (w 0x1afc36586c10f32 0x31408d813d0876 0x45c08080c9019e 0x366a1aac0b70232) (w 0x1c3c6b186cb194e 0x196c2c2869486eb 0x329c517835103de 0x1a441ab43db8e1a))) (q (q (w 0x160c0da861d0452 0xf6c0f881f31afe 0xfe412c89b10e1a 0xd443848daa87b7) (w 0x3594111826b194e 0x48c1ed838d1b36 0xdd43b6847d07f2 0xd642bf8abe87b7)) (q (w 0x28bc6a2865b0f0e 0x160c30e453184e2 0xd6c67b8d7f0d22 0x9644d8870d0a62) (w 0xf6e1ed8059023a 0xdd43d084ff103e 0xab409e80cf0192 0x10ec1aa847d07f2)))) (q (q (q (w 0x31f405b811b0946 0xdd408d847d07f2 0x2dc06780c906aa 0x14c621d82ad027a) (w 0xf34219804d0db1 0x514047800d043e 0x70c0e082a70552 0x2bb4162815502b6)) (q (w 0x20e43238327030a 0x2342026c8351066 0xf0c6bd4581864e 0x1384026469189fe) (w 0xf3c1ec894b1072 0x1a4441984f9078e 0xfe4062811505b6 0xdd43d0811b08fa))) (q (q (w 0x2dc06780c906aa 0x14c422d82ad027a 0xfe41ed404d8876 0x10ec06780c908fa) (w 0x1e8423e83f90d22 0x10ec06780c906ea 0x2dc1aa811b009a 0x7ca026c2ad027a)) (q (w 0x195c1818229044a 0x366c6538d64879f 0x1d0c35d870b071a 0xf6e1ba876d0e7a) (w 0x5cc29b83d106ed 0xdd43b0804d103e 0x4f405b80cf0192 0x10ec298845b055a))))) (q (q (q (w 0x14c6615853e809b 0x20ac35b8c890306 0x13b41e384c3104a 0x12d421d82ad06ea) (w 0x10ec23e83f90946 0x14c2348c0cf0192 0x1adc644818309c2 0x252c276882b104a)) (q (w 0xddc1e183d909fe 0x1e843b0847d07f2 0x10ec22d82ad06ea 0x1a4606780c90d22) (w 0x1b6641588a71059 0x1bde0f78ca703e1 0x19cc33d811d079d 0xf441ec82eb0a6e))) (q (q (w 0x1d8423e837707b6 0x116c1a582ad06ea 0x13434884f518fa 0xd5423e83f906ea) (w 0x46c05b80cf0192 0x13609e82ad0876 0x1ffa05bc3d716bd 0x545af404d809a)) (q (w 0xfe400a89408237 0x49208ec47d0242 0x3474294813d802a 0xd5621d845f08ba) (w 0xf5c43884a90239 0xf3e21d845d08be 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,8412530502476195242009),(15,66498889919009148279898245),(18,1044953874766020741),(21,108312298430598),(22,1153060608130326709),(28,14508290530588405591506951),(34,9076843046387410083975),(38,6678478016600699740185),(40,68725181653069),(77,73752592523266994566766726),(78,140203236270257),(82,6494033124651959386247),(83,932341890627543180),(84,1148553159809441980),(90,633901773785923822537653264552),(91,3689767687441614946308),(96,7969682573058617966726),(97,14429888659),(108,3837107435808439205893),(111,125908376821907),(119,120960574496901),(124,9408839397120100843670),(141,3689691126247949672454),(142,16617276999079299553541270503644381204),(158,310765968152494085),(163,1126021967399051411),(164,9224227824150620029075),(167,79171347030041),(169,67103500276664964442407060),(175,1004423675800354956),(177,387322213545590788),(190,110016861721351430827630636),(198,7121298999747664085137),(216,722988418740655753939327975428),(232,31435871731119442756968455),(242,626466576952020076776746320020),(243,1643869942170574854),(253,101716705206406),(255,463926291520200745),(257,31435871794148946349441060),(267,220455974060076),(280,1071984268623061157),(282,9445800424966601416864),(284,810740302977540228),(286,1040455223679320279),(287,7969862734087149789317),(289,9334899274795613192337),(300,222652312633348),(304,74357498236005667501834374),(306,1148557008100319413),(307,77380661294717441678770326),(319,7674633757517434462344),(329,140199880695953),(334,139103322226881),(338,1842004136921817106),(352,846777897163456660),(357,76472859994754359898669204),(371,553978492321488944),(372,1819488887564034066),(373,99514259046500),(388,468430992672219143),(389,106115557138606),(390,12953559214),(393,139100905971886),(394,16980091054),(401,12685058222),(402,9445872513896452366510),(409,174830805057599),(410,4648867771589669011500),(411,12953575550),(414,140200686117036),(416,69825297276990),(426,3579096240098713477140),(442,67958890902716908795084137445997035524),(449,1031445275444158597),(450,71637415128356456358346950),(463,74357129229057803783684231),(483,224306412503116),(487,3689740674640413638676),(489,53332622811168),(498,77379554463061318557016224),(510,16617297288917450245978162564323196972),(513,69824827482127),(514,38387453479846891496267846),(516,9445746396616225054880),(520,1035945575395221638),(524,563003284902903825),(530,4021840617514677665836),(535,923334691372802184),(539,1148541614802862225),(546,3099287204209620992004),(554,9445881522749001441487),(564,990910679573102740),(566,1031443076219551892),(568,9261364524272049627284),(577,999917878962077846),(579,9076770979996205637767),(580,140202229817479),(582,1013428127954239648),(596,52232909922324),(599,140204712845502),(600,628941247698974383220416757902),(612,12839492372788973043793),(640,4021840617514879008812),(644,9445746394417134690464),(657,1044961022799683748),(662,1837529677708247086),(664,9445746397716005208224),(673,140752589594817),(676,213861857525859),(683,563017030409093165),(690,9335151500565344125054),(696,1062977070777794724),(699,1071984270166614182),(704,9408979022453115945141),(713,1071984270166769830),(715,563007134804648013),(743,76473561146694288360972484),(769,106115557138556),(798,74357940935341590908985522),(814,14905536733288342437946),(820,45633759518740),(835,1153060608667254972),(837,382838957635182617),(848,1153061708313116862),(849,125355601207437),(861,213856219611140),(862,572010484829167686),(863,216055242866692),(864,218254266122244),(865,414377898519330836),(866,213858904293420),(867,216057927548972),(868,3318039),(869,224851335888900),(870,31435797989182994966487072),(873,3252489),(874,3318025),(875,3350793),(876,990898033041326204),(877,3285261),(878,3318029),(879,3350799),(881,68725651152941),(882,3252501),(884,3318037),(885,3350805),(887,3252503),(889,833250047998459944),(890,3350807),(891,722988418703555085364703068164),(892,3219739),(894,14610258207224705490976),(896,3318049),(899,3219749),(900,3252517),(901,3285285),(903,3350821),(904,3186983),(906,3252519),(907,3285287),(909,3350823),(910,1787960941393371154),(911,1801471740275482642),(912,217707194990636),(913,1819486138784964626),(914,222105241501740),(915,224854020571180),(916,572025876515348512),(918,3285297),(919,999917878962077828),(920,1004420927289540672),(921,1751932144374407186),(922,213861052039244),(923,216060075294796),(924,220458121805900),(925,222657145061452),(927,3219773),(931,3350845),(932,3187007),(937,3350847),(938,3984965149811403989012),(940,3219781),(941,3252549),(942,3285317),(943,3318085),(945,3187015),(947,3252551),(948,3285319),(949,3318087),(951,27204004159657838140555282),(952,218259904036963),(953,217709342736460),(954,222108194734179),(955,544472392338743929706584993514618278592562),(956,15053110685878018850874),(960,3285329),(961,3318097),(962,743153319124181060),(963,69826370846779),(964,544758000333941088814342766726),(966,141300197212256),(969,3318109),(971,3219821),(974,3318111),(975,604183958513249628683049336892),(977,3252585),(978,3984965149812410720297),(979,3837377668281373466665),(982,1148541615004664012),(985,18135842856281024290144260),(989,18135842856281025699545094),(992,604183654732200676539210301577),(995,140202833862860),(996,77380587633871627382128813),(997,1013428676703101064),(998,32946549349750620708782124),(999,2109620692289712716710386317246500),(1000,9445881513402145570985),(1008,1035953268285317136),(1033,977380085454241844),(1058,20771662115917615945649282286008549382),(1075,463924093772251215),(1076,382835107532316694),(1077,101167217877125),(1078,846777897163497605),(1079,69827377741886),(1080,51682885672982),(1081,68726255427661),(1082,8523332619641111781512),(1083,1098984424098644121),(1084,1148536666665402575),(1085,123710025089228),(1086,15101321420),(1087,51682885394454),(1088,9445881522748330311893),(1089,50583374045204),(1090,1148536666665402521),(1091,69827377725500),(1092,84122774159492),(1093,10268893316),(1094,118211795656837),(1095,1067452076055625780),(1096,8302007711854148894856),(1097,137997232881726),(1098,12953575596),(1099,7969862735735947444360),(1100,495453140528439366),(1101,534845713204365852970920181800),(1102,9408979022452780179644),(1103,8302025742199402438809),(1104,1148553160883396798),(1105,4649007398023202455628),(1106,9445881522748867182780),(1107,1148557007965921461),(1108,9408852908468805836960),(1109,140200551858348),(1110,1049444273005002792),(1111,1049431632111239192),(1112,9335151507164964364501),(1113,106115288473640),(1114,101715093749800),(1115,101709120864280),(1116,1040449725516685462),(1117,69827377872990),(1118,572017632124526614),(1119,118210855846020),(1120,833265441161150488),(1121,1139529467276443853),(1122,977386682524106816),(1123,1144033612632408160),(1124,69827377872958),(1125,9445881522748867313852),(1126,122060287959175),(1127,14563876948),(1129,1026943867390058592),(1130,9113790554088039424148),(1131,815244452025278614),(1132,106115355779241),(1133,990910679573176468),(1134,9445602263833815359648),(1135,69826371084375),(1136,1153045214430232729),(1137,105007722922016),(1138,84122639433780),(1139,1153060608197492924),(1140,3320765255823988736044),(1141,140203773083820),(1142,9002970478057333629075),(1143,9445881513402212679855),(1144,9335178524913699397813),(1145,9445872513898734166197),(1146,9445881489759491457184),(1147,9445881489759491457177),(1148,47834460618772),(1149,1148541614803321039),(1150,1153060609606779061),(1151,77380587606836832189685934),(1152,1139529467276443796),(1153,101716973527080),(1154,101715093651496),(1155,1044953874564694152),(1156,122602056712224),(1157,105015844151461),(1158,1153060607593390268),(1159,140754468577468),(1160,118761551667347),(1161,945853788350218387),(1162,69219120699700039325655188),(1163,6641553030194527731764),(1164,468430992873914404),(1165,88520954478656),(1166,1153060607592603709),(1167,1013428677844189334),(1168,69825498669118),(1169,1139534415481462938),(1170,46733808001044),(1171,1148541614534819993),(1172,1040432680804884615),(1173,1153060609606820021),(1174,9445872504002324045993),(1175,869295894495019144),(1176,9445872482560236716185),(1177,118761551667348),(1178,972861642219094161),(1179,972878685320454277),(1180,4095636601008770613294),(1181,9445881522749001547998),(1182,255042852133805447216663412740),(1183,2140029502323630850052),(1184,3689754181594427990020),(1185,554002134774620196),(1186,572010484829143110),(1187,16980336855),(1188,3837377660034230853670),(1189,69827377856604),(1190,77380034150470326601253037),(1191,1153052362061512877),(1192,77380550686333686760734924),(1193,140204578291884),(1194,140750441873584),(1195,130300517498972),(1196,67626139820052),(1197,77380550686333686760472748),(1198,184665178586136593),(1199,563000535318700052),(1200,201764276387884),(1201,563017029805252677),(1202,81919790981188),(1203,1040433780048076967),(1204,990895284665188492),(1205,67623992074260),(1206,4612100396326712680473),(1207,563009333223923732),(1208,4612172464368527114300),(1209,68725651431484),(1210,563000536661000252),(1211,1126021967399051474),(1212,140202498285778),(1213,9002839869819446468756),(1214,382835108740366361),(1215,69825297104947),(1216,436895898602676292),(1217,108308070047826),(1218,9445881522749001547966),(1219,38387896237737305700835372),(1220,238708374114467845),(1221,990895282853150867),(1222,7674638263316085088398),(1223,68725651243059),(1224,7674624745369370738828),(1225,9371909852130196578344),(1226,1148553160883421371),(1227,7674606730971398152334),(1228,1139529467276443801),(1229,8301863588420205617300),(1230,83018967040070),(1231,292766963879641105),(1232,1013430876867526816),(1233,990910679572062229),(1234,486445941139071012),(1235,3837138962656105013265),(1236,1153052362061488304),(1237,604186074244114431924260602004),(1238,7674638264415596716168),(1239,8117414164280642797713),(1240,3763487110841554223108),(1241,631417429234200764237563035796),(1242,495453140528439334),(1243,563003286044188704),(1244,73752887558569537844977832),(1245,9445746381770670342318),(1246,38387490413869084560539692),(1247,1148524020201070752),(1248,9445746396616225038496),(1249,9445872500154570481824),(1250,1153027620096901280),(1251,846777897163456665),(1252,1153027620096901265),(1253,9261364506677715837076),(1254,1139548161054613685),(1255,1126004373065261234),(1256,4949452701291341344343972727504932),(1257,9076843046387409870919),(1258,990895284665188500),(1259,1153060609606852796),(1261,1022418282630906004),(1262,9408852906269715513494),(1263,936845490254913671),(1264,8117414159882596286597),(1265,56631627399206),(1266,1819515279198765102),(1267,1040455223477846152),(1268,140200686092464),(1269,9445746381770670342316),(1270,9335065929974743187604),(1271,1148541614467588280),(1272,139101174472878),(1273,1040455223477338247),(1274,9445881518899099844780),(1275,1153061707843354796),(1276,9445602261634590810272),(1277,77380587570812985120686244),(1278,9445881518899099713708),(1279,454896551270432809),(1280,9003002017000365129797),(1281,15301681193),(1282,9002857885867424759941),(1283,68916889132195395157622932),(1284,564567155771016743521914978452),(1285,4612172464368527310884),(1286,3136320334185749331972),(1287,382843355748802580),(1288,563000534983155732),(1289,31131979875570177766735876),(1290,9408979023552627589310),(1291,633901773084911518939671339176),(1292,4575067281746565644332),(1293,106115355779217),(1294,68725584339004),(1295,140199880671404),(1296,4685896383670841393178),(1297,99515802632324),(1298,9261373529272213880982),(1299,69825297129531),(1300,139104127295679),(1301,77380587498732848476881044),(1302,95509751922013473775976492),(1303,1819489987478298665),(1304,12953329680),(1305,4501496501875354673202),(1306,698235057715145910666859528210),(1307,53332421550148),(1308,572010485097603104),(1309,572024229395554336),(1310,633902378211985201893505482950),(1311,1153060600143388733),(1312,9445872510600199241915),(1313,76472417268391341102235800),(1314,1139531666433941652),(1315,571992890025566240),(1316,141295700901952),(1317,140204712886453),(1318,563007134804353069),(1319,1026918033095172228),(1320,4575211414528975290444),(1321,140204712566957),(1322,1139548160517644476),(1323,9003002018649834406069),(1324,77380587633871627382005948),(1325,936845490254913669),(1326,119861197504711),(1327,9408979023552426025150),(1328,121501739794452),(1329,140202699604172),(1330,1148524020469465248),(1331,567488191557648428),(1332,1148544913472413846),(1333,563003285440167968),(1334,247614304797868534487954014212),(1335,2361457992901419450412),(1336,37782953708079925550268453),(1337,572024229395554366),(1338,9408947493957323702462),(1339,314465183056012789434441646124),(1340,50583642480708),(1341,1148557007965880501),(1342,972895730905170070),(1343,8043753311868067922052),(1344,68725651243067),(1345,9408965508355497582782),(1346,792721505146511494),(1347,4575283472122610548785),(1348,69827176046639),(1349,307038147467718293178493861892),(1350,14967038078),(1351,2324523968508660645906),(1352,936845490254921873),(1353,1153027620231151761),(1354,81915763957768),(1355,405368501919383568),(1356,1044943978355630216),(1357,9445602263833278513312),(1358,58035376132517817715196052),(1359,140203236368577),(1360,127008492937429),(1361,2361444477154332344336),(1362,3984965149810598518789),(1363,37480722140567033904218156),(1364,8560329700476840444040),(1365,1639378441399271473),(1366,3099395315889243996164),(1367,3099395315889445421062),(1368,26297236003449925537939460),(1369,1148557009711120606),(1370,8275535116660319243546881163665449),(1371,1148555359436914878),(1372,1153060608197230779),(1373,382828510462550021),(1374,37783433341444639225978962),(1376,549495786166698034),(1377,119990389043703778071969810),(1378,140200686092433),(1379,3837377657284981891077),(1380,486445941273698340),(1381,563007134804615245),(1382,1824002384541089808),(1383,126459138875433),(1384,30528771529027799841030148),(1385,240188478356786131135161884676),(1386,68725651284027),(1387,3837386691975785865248),(1388,184724061036560),(1389,53332488609824),(1390,1135029716073300092),(1391,9445881511203122577584),(1392,486445941273698372),(1393,17249050688),(1394,17247993920),(1395,468429892825489444),(1396,9445881518899099721900),(1397,2515249074903823188992562502352900),(1399,127008023158934),(1400,1824027674583752780),(1401,1783495277937418316),(1402,3837377684775725842509),(1403,1153061707843354814),(1404,130857387729111),(1405,140203236540631),(1406,468430992873545735),(1407,1139534412930908308),(1408,436895898266763281),(1409,12953534641),(1410,4624934141285242556498746354630804),(1411,138544975421525),(1412,68726725247067),(1413,562985690770808864),(1414,73752444949314404689027219),(1415,9408974512256620175567),(1416,1153061709319676109),(1417,1153061709118619823),(1418,959367887847833774),(1419,9002857884217016221843),(1420,31435871794158843363450912),(1421,1468220762757849127),(1422,4021840609817492029444),(1423,269901155104287026273338302525),(1424,468430992672694351),(1425,30226355566146061338861572),(1426,9408902454662783434928),(1427,292766964148019217),(1428,15435898981),(1429,1148538315999994054),(1430,118207634522244),(1431,454914145603756037),(1432,563017030878896181),(1433,4021840609816753848364),(1434,76473560971029160861778068),(1435,108099036648620036),(1436,1153045214162182304),(1437,84122438541444),(1438,65288783476248604302295172),(1439,7969822201690503454853),(1440,9335178535360133865692),(1441,122601385640006),(1442,1153060609606852828),(1443,10402971780),(1444,9445777926760882086064),(1445,9408979023553499766974),(1446,83019436843093),(1447,99517815898244),(1448,689131017068421254),(1449,84122774061188),(1450,77380661164111953577476256),(1451,3468379737510098706453),(1452,7969822190145161560199),(1453,38388006931716396070641746),(1454,604184865318294815096062640276),(1455,3689691126247949647876),(1456,7674638263316085088392),(1457,9003056068993060610221),(1458,572025878663045180),(1459,10268876934),(1460,9003074085041173471396),(1461,414377900465627161),(1462,125908847091925),(1463,1153061707239137464),(1464,1153051262550024368),(1465,12147925126),(1466,563003285842878496),(1467,563000535318634528),(1468,1153045214564909216),(1469,1153045214564901024),(1470,9445602263833614033056),(1471,633883637721715640168799756436),(1472,140752589611168),(1473,15101255873),(1474,572025878730129458),(1475,1153061707239112879),(1476,1153045214564942039),(1477,120960776315013),(1478,9408979025751919263937),(1479,9076870068535266394319),(1480,1148545463832297679),(1481,8449455562006065258644),(1482,1153061709118496990),(1483,1071984270166999255),(1484,1153061707440578750),(1485,70126147096801536703266948),(1486,1153060608667254977),(1487,9445872482560236658841),(1488,9445881489759491399833),(1489,1148524020200972441),(1490,7969862735735947444372),(1491,8449478083853298245780),(1492,9445872510600803426485),(1493,140754602811582),(1494,1013431976714764448),(1495,1153061709319774389),(1496,1062977070777933988),(1497,140204713099439),(1498,4685909894469454929945),(1499,828755250437578897),(1500,436884902143926289),(1501,9445746397716005126337),(1502,9335151507164830122148),(1503,1153045214564942040),(1504,9445804950007913455761),(1505,139102651064525),(1506,7121289990348714901664),(1507,1044953874698895496),(1508,118761685901447),(1509,15101255815),(1510,8302034753247350726816),(1511,1031430429688012948),(1512,1153045214564941984),(1513,9445795942808658911401),(1514,81919455436868),(1515,184665178586120209),(1516,9003002018649833898131),(1517,9445804952206936891567),(1518,436884902009765905),(1519,9003056070092773687460),(1520,8302025743848535875744),(1521,1153061706366836926),(1522,1071984270166909094),(1523,77379554490087314971697305),(1524,1013431976446263501),(1525,127008022667411),(1526,1153060608197492917),(1527,140204712960181),(1528,1153061707910340784),(1529,1153051262549876912),(1530,140204712845487),(1531,1062977070777794597),(1532,990898033041555609),(1533,563003285440184388),(1534,1044953874564677768),(1535,9076798003793396162710),(1536,1108005919353659542),(1537,1044958823105200264),(1538,1139536614907412668),(1539,140204712960220),(1540,9335178535360133562461),(1541,7969822195093433688214),(1542,8301863588420205617302),(1543,1787985130246430726),(1544,4612122903329531928601),(1545,9445872506202891190441),(1546,1040432680737775752),(1547,47834460635158),(1548,9408911461862038323398),(1549,1837528577726980174),(1550,1148545463832068262),(1551,887308094182588581),(1552,88859885128367218314510342),(1553,3579091732646768861193),(1554,139104060408001),(1555,1842018980395655174),(1556,563003285440069692),(1557,15101280465),(1558,557140121031340012155456602132),(1559,77380587633871626241040558),(1560,563017029805056045),(1561,230282539526668469289428901894),(1562,309521885084379590869811314725),(1563,563000534513369133),(1564,1468229559052197894),(1565,11510708177673530382704159784512483238466725920772),(1566,436900846270357521),(1567,626473226745202394264494555204),(1568,17282012708760540060641942222846181380),(1569,140203236565207),(1570,9445602264933595422873),(1571,140204712976574),(1572,15089544747482167164932),(1573,572025879535558743),(1574,563003285574426644),(1575,110016861820443817507520556),(1576,7121289990348714901657),(1577,1031445275242807444),(1578,140752589652121),(1579,16980385945),(1580,6789163015433339715732),(1581,2515266401832800720248480370884612),(1582,9261364524271848161428),(1583,7969754636150751019156),(1584,572010485164728352),(1585,1153045214430666912),(1586,4685909891720273322016),(1587,114905475432480),(1588,122609573044256),(1589,436884902009765913),(1590,1044953873960206407),(1591,77380624464302782478155950),(1592,9445872504003465158832),(1593,139102651064468),(1594,16980222145),(1595,60480052568102),(1596,56631627014151),(1597,59380540940324),(1598,1837521980522930254),(1599,901257829137551587253078556713),(1600,1153060608197533877),(1601,454892702778163205),(1602,3837386660635610390535),(1603,9408979023553500029150),(1605,2990417),(1606,9445746396616224669841),(1607,1148557009039884481),(1608,25390246427772384673071110),(1609,423386199231766547),(1610,15101239489),(1611,1144006672785416293),(1612,17115717215089039464917264092310323204),(1613,4649011904371877331020),(1614,1010196854678464927274843602948),(1615,2535548814157015163209898149330948),(1616,563017029335531597),(1617,1918569481602930360324),(1618,6678482550991082406036),(1619,10773348927599706152964),(1620,77078245480481981489201327),(1621,1153045214564819104),(1622,9445881507354093674656),(1623,32644834507272614469509145),(1624,563017029805154349),(1625,38386900045993434027507756),(1626,1022438075987951764),(1627,117107988676740),(1628,15436906601),(1629,37480131907821365780660300),(1630,222853690697250030531020988462),(1631,885524789128048197636),(1632,1475820599486753849348),(1633,30224768984008543076139012),(1634,2140029502325107515398),(1635,572017631654699070),(1636,16980353230),(1637,5071206586985648889196275609280536),(1638,454892702778335252),(1639,8560118009301034123397),(1640,3542193746401240399948),(1641,1918569482702643314692),(1642,1783478785128718412),(1643,1648378493358686257),(1644,3726656680787848798228),(1645,563003285440184340),(1646,572025878663061566),(1647,9076870067985376362662),(1648,3763541157889266212870),(1649,1099008066820260036),(1650,9445881521099197178046),(1651,604186074354943536044875022504),(1652,9408979019154983493822),(1653,26297162157911442179801092),(1654,468429893160902701),(1655,1842007985816510510),(1656,309512213530320782689804173358),(1657,37782252628212986168188974),(1658,3837161484502867968005),(1660,436884902143983641),(1661,161082346160172),(1662,68726725238869),(1663,25691629129781720024924164),(1664,4649079449018291306540),(1665,4612122914324849532953),(1666,69827377856572),(1667,140213118581642789757407029574218696302598),(1668,2576175538225075449395465706487852),(1669,90713736257556),(1670,572010485164728400),(1671,382843355748802585),(1672,32989308690468),(1673,572024229798355023),(1674,68725584339012),(1675,33551528880983088218537992),(1676,3837377666631099293704),(1677,382838957232390169),(1679,3837377684775725506565),(1680,463926292795146247),(1681,463926292795170823),(1682,15053115173532513001548),(1683,3837377684774584492037),(1684,247615211824333214722377809924),(1685,123615874973725988535549956),(1686,572025879535263803),(1687,8302034753247350358161),(1688,9408852908467262308502),(1689,9335178535360133824705),(1690,68726725271643),(1691,3468402264857574121497),(1692,1842020078028251140),(1693,68726724976693),(1694,108307734503444),(1695,4575224926977527496780),(1696,314474250221097398578958753868),(1697,8302034753247149424800),(1698,1819524072808636460),(1699,463926292795531271),(1700,563017029469773901),(1701,1837529676902924359),(1703,58337349278952996511342677),(1704,554003234286264358),(1705,4575080794195117850668),(1706,15052980065543490486348),(1707,7121298999747529801881),(1708,468430992672546863),(1709,972886384317628497),(1710,7932861148003331915924),(1711,14647097629632178044934),(1712,391835709247488007),(1713,8295763045718866621333201490165764),(1714,98531291680769657035685929),(1715,2619671858843062804484),(1716,28412966877247168307175428),(1717,9500898103172103200294135469250187886761919815684),(1718,3837377657284981858309),(1719,252566972055261712116812529670),(1720,3837233542096905895941),(1721,427889798859579414),(1722,16980484196),(1724,123616465476733266517180420),(1725,123314123377395616809844740),(1726,21103725745757153064187735750503399428),(1727,14905261974123822055442),(1728,454914145604223053),(1729,110621361574201334557949990),(1730,30226576976614541754556420),(1732,88859885123832280323784710),(1733,441403896880578610),(1734,572025878461669447),(1735,21103604058730496046561872340423352358),(1736,572025877991931983),(1737,123710025187532),(1738,3837242545447534395399),(1739,653651987263137681299793297412),(1741,31435281412766895853215751),(1742,70125593698984025629327496),(1743,1153061709319823582),(1744,98531217857769513719308294),(1745,12839492374438441771084),(1747,21194137887091117329000346582587263824231336673284),(1748,139100368650340),(1752,117270416639039205540323372),(1753,2535548816574977482903601574953004),(1754,48855051566222284086320996748709904388),(1755,68726724984891),(1758,18445148034966666791827868406056550406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf414f8ced0609 0x25221edc811034e 0xbec63f46918b0a 0xf6c40781a7057a) (w 0x129c4d885470c3a 0x9643a284c7078a 0x1c0e33882bc87b7 0x2f423a1ccaf034e)) (q (w 0x20743d0c6ad0a26 0xf1c0c283fb1176 0xf6c25d8743102a 0x117c1eb84b50202) (w 0x34ac3dc879508ba 0x21c407f843b08f2 0x117422f88711b0a 0x8946a943db8876))) (q (q (w 0x23464be82bd053e 0xaf440749d99022 0x276612389d906a6 0x207440a84370fa9) (w 0xd441a9886f057a 0x5b44ec881f02de 0x6c55d81ef03e6 0x117c25a83db002a)) (q (w 0x203a1edc43b08ba 0x1341ed843781a2 0x8bc14f830487b7 0x32bc0d3897d057a) (w 0x9643a2834b101e 0x3614438810101fe 0x10ec22e845f10e2 0x1d0e3a1880e93b3)))) (q (q (q (w 0x117c1eb89d916be 0x21c408080ff08ba 0x203a4ecc4370876 0x23a2468c34b11a2) (w 0x23a255fc8bb07f6 0xb641b14aed8712 0xbcc1808abf066e 0x203c4be82bd053e)) (q (w 0x9a412388d10976 0xf5c00d81ef03e6 0x2aec22e845f02da 0xf6c4ec80cf00ba) (w 0x454026843b08f2 0x3584536811c87b7 0x10ec3a1845c91a3 0x1d0e02683db1516))) (q (q (w 0x117c1eb84a911a1 0xf6c3a1843b08ba 0x234612c87228e87 0x2a6054831d13e9) (w 0x13ec3298d49078d 0x13421b49d989f2 0x13440747438e86 0x1c4c2c38d8894db)) (q (w 0x91c47486c707fe 0x894644c1ef03e6 0x25f415e8619053e 0x6c23b81f314da) (w 0x117c254812107ae 0x4067805d08ba 0xf6e21d83db0e86 0x36223a1c3711301))))) (q (q (q (q (w 0x1c4c64c83f31846 0x69c69c86bf18fa 0x21c408080ff06e6 0x12f425b845f08f2) (w 0x260621d80d108ba 0xa7c11282471aa5 0x25f415e81ef03e6 0x4940b98b230036)) (q (w 0x12f425f89810236 0x203c068845d08be 0x10ec43880ff0202 0x297c516881a9303) (w 0x116c408855f066e 0x48c325852902e6 0x1646cd88190446 0x1cf469c8d791ac6))) (q (q (w 0x335439a83c70d82 0x13bc27984ed0876 0x32406784f5103a 0x10ec3a1898106aa) (w 0x28b60b985368e87 0xc8435582d906cd 0x1f52536c3430306 0x14dc1798171158a)) (q (w 0x2044536881b0cf6 0x116c1e883d9145a 0x1d0c1ba83c718fa 0x20741aa80cf0192) (w 0x13bc27a84f30876 0xf6c02681151302 0xdd4068835486eb 0x13602683db1302)))) (q (q (q (w 0xdd617d81ad0579 0x1a5c34c84a71a95 0x1d0e12c83db9a8a 0x3441b983751a72) (w 0x1f5608080ff07ae 0x22ec4378253157d 0x47c01b8d969303 0x1b5c69c847d0242)) (q (w 0x2afe02687fe94db 0xa842a38b851515 0x48401b86cb0722 0x1dcc69c876708fa) (w 0x11741eb84fb078e 0x34422f83730952 0x1d4c1984b238876 0x308e12983c7170b))) (q (q (w 0x1b43518b170019 0xc9c00f812f02b6 0x23140cb80e90c86 0x279200fc8331072) (w 0x18742a383910ed6 0x237c1978b370172 0xf1423c803d0d2e 0x2c5c00f8810962f)) (q (w 0x10ec25384bb0fda 0x12d443880fd157e 0x273258bc3730a9a 0x1cd41fd86930ca2) (w 0x11e41eb84c70f16 0x11743fc86430fe6 0x155a4e6c43b08be 0x194c4c0855785fe)))))) (q (q (q (q (q (w 0x1fac3f78a27139a 0x117422f83d708f2 0x68c0f649cd8876 0x1c641ed8a2f03aa) (w 0x1acc47043db944e 0x20940c5882b195f 0x2b041c84cf7896a 0x1dcc36587670172)) (q (w 0x22ec32983fb078e 0x273467b8ac1807a 0x11741eb8abf162e 0x117c1b9887108f2) (w 0x1aa45d749cd8876 0x1fcc3fd87f9162f 0x2ad46bf4baf8fd6 0x187405c82590d96))) (q (q (w 0xc1c1ab4ab58a8e 0x75410a8211049a 0x3624030827703da 0x1cfc38d86d70ab2) (w 0x2e43b2876d0c3a 0xf455a89b10722 0x3f400f83d708f2 0x7e5d7854d096a)) (q (w 0x65c20489c30799 0x206c40e849d0d52 0x12ec5d7801f102a 0x10ec1e284a1094e) (w 0xdcc25a8871157e 0x17bc1a38984803f 0x1ab45e843078c96 0x1cfe0c287a08813)))) (q (q (q (w 0x12d455f87f30ff6 0x1e8621d845d139a 0x177c63d81e31369 0xf5c69f41e3950e) (w 0x261621d845f08ba 0x2ad62d584310769 0x20b25d7c829093a 0xdbc5d74b17962e)) (q (w 0xe2421d8479070e 0x117c00f87a1130a 0x10ec23c89cd08ba 0x29ec5898312975f) (w 0x215432f864b0d4e 0xe245d7885910ae 0x7c25a8479130a 0x10ec22e845f139a))) (q (q (w 0x94c4da4985901e 0x28bc1ab8339039e 0x187440f86570cde 0x1cec3a986cb0172) (w 0xf42a38389078e 0x231c55a8862975f 0x1ab462a48c786de 0x10ec5d788c7156b)) (q (w 0xdcc1c383d7096a 0x231e438843b08f2 0x231a67bc6ad0a79 0x4ac3e048c7803e) (w 0xf3421483b9076a 0x188c31c863712f2 0x192c2d585e10b1e 0x2ebc670885507e2))))) (q (q (q (q (w 0x231c40a885901d2 0x273400f87a1130a 0x11741eb836f096a 0x21c423c803d070e) (w 0x10ec22f83730a9a 0x127411f8b3c803f 0x285a095c2cf033a 0x4ac42b831b0d6a)) (q (w 0x153443880fd059e 0x206c48b8cae8257 0x1fb4095823f902a 0x34c2095c34b157e) (w 0x1e863f987fb0686 0x1f0607483191411 0x246c3e048c7859e 0x22a23e0c34b059e))) (q (q (w 0x205448b881d093a 0x12ec56087a10f82 0x2afc00f834b0256 0x12d423c887101fa) (w 0xdcc2a6845d07ae 0x187200fc43b08be 0x129c46f83910afe 0x1e86263812b878a)) (q (w 0x1d5c3ad87630f1e 0xf5c5af83770172 0x21c421d8479007a 0x170c2d8860e8f83) (w 0x261628283cc9153 0x5400d8d1719c1 0x12ec45d83fb1282 0x7540958aec939b)))) (q (q (q (w 0x1b1c38987210e3a 0x289c1388a2f0ed6 0x7cc0f78247103e 0x1f0400180150036) (w 0x10ec23c803d07ae 0xf41eb89cd10e2 0x1f06438843b08f2 0x190c25a85811059)) (q (w 0x20ac58b880e8b03 0x1b2408149cd904a 0x27363e089cc9413 0x93450bc1b503d9) (w 0x28bc1ab83390422 0x1c3c30e86570cde 0x1d843af87490a92 0xddc1c480b90eae))) (q (q (w 0xf41eb894116be 0x23a417b83fc8e93 0x5f436343fd8976 0x3624389817d8f2e) (w 0x91c13883fd0712 0x5400d81f303de 0x207c3a4879787ae 0x273425d803d0876)) (q (w 0x11e422e845f0f82 0x1d2600f88710876 0x187438785830ded 0xddc05c84a70ec2) (w 0xf41eb8b5f1282 0x1ae4301836c8f83 0x239a301c2cf033a 0x214c42b831b0d6a))))))) (q (q (q (q (q (q (w 0x7cc134823f0c06 0x12d43e0823f8036 0x11e41c4834b10e2 0x15fc46f46038876) (w 0x250405c84a70c3a 0xe2430180150236 0x10ec23c803d07ae 0x1c3c6da460390e2)) (q (w 0xddc3ab87610e22 0x12d41a5823f0f83 0x209211fc03d07ae 0x1944407882b11e2) (w 0x2e43ab85490c3a 0x8fc00a811b06ee 0xf41eb84b50c06 0x8fe438843b08f2))) (q (q (w 0x1c34301c75f06ed 0x229c2c0885891e3 0x8fc25a882b101e 0x6c68b8390847f) (w 0xfec3b989410ece 0x10ec23c803d1176 0x1e345bf458190e2 0x246c0748bf90632)) (q (w 0x1e36407834b059e 0x12ec1eb84b50b02 0x22ec3c64581847e 0x160400a894107f6) (w 0x1fb43a4823f0976 0x117c1eb84b5157e 0x7c21d847908ba 0x8fe3658742803f)))) (q (q (q (w 0x23f42ff85fd0769 0xc9c32184b51996 0x331a2c0c4bf0ff2 0xfcc1fd853506a2) (w 0x17f6513826b11d2 0x1d0e1c481cf11d1 0xcbc3a4cc0f0e41 0x1d0c67083fb198e)) (q (w 0x289c68c85fd03e2 0x10ec23c803d103e 0x17f23c6c4b710e2 0x2f7403045fd84e2) (w 0x31f43a186d719da 0x12dc2a383891b1e 0x1b5c36a83da914f 0x331c0ba832f00c2))) (q (q (w 0x33841f983fb0a6a 0x207c51385fd114e 0x21c421d8479007a 0xdcc1eb878d096e) (w 0x33843e181e287b7 0x23f20f1c26b0e76 0x20b432f882d0d4e 0xb9a453c82b0f1b)) (q (w 0x229a173c65d05c6 0x203c1ed84bf096a 0xc08143db957e 0x197663e89410dea) (w 0x1604328869307f6 0xf41c383d706de 0xf5c32e4581896e 0x31243b0465d896e))))) (q (q (q (q (w 0x35c237ac3770f82 0x14d40ba86f5002a 0x17f432e886707e6 0x11e41eb84b7007a) (w 0x17f640f88710876 0x15b2175c4bf05d5 0x20642a585a7111e 0x206c40b863f10ce)) (q (w 0xf6c2fe82eb0cba 0x11e401e836f157e 0xbae25f88710876 0x26f46c781a30f9d) (w 0xf6e2a385850bb2 0x26d434c81cf0661 0x2e430e865b07b6 0x33843a986cb0a8e))) (q (q (w 0x12dc01e843b18fa 0x14d40b688c687b7 0x10ec23c83db07e6 0x203c2a6834b096a) (w 0xf6e4388abf0fda 0xda22fec195118d 0x187c1a18b4b0bee 0x323c0ca83210d0a)) (q (w 0x206c40e865f0d56 0xdcc1ed87ed0bfa 0xf5c25a8abf0a9a 0xd9a1edc2eb097e) (w 0x331c0b6832b0d6a 0xfcc1fd882b0a6a 0x338237ac4791282 0xcac34c83fb0b0a)))) (q (q (q (w 0x7cc0f782691aae 0xb3c37a80150036 0x11e401e87ed0632 0x12d436c46f5901e) (w 0x197c5c646d9897e 0x1b6440d881d102e 0x2afc17583db0dea 0xf5c25a843b10e2)) (q (w 0x117c00f84bf096e 0x1fb200fc43b08ba 0x1e12175c81f0bfa 0xf6e3438a2b0b72) (w 0x7ca06cc01101b1 0x28ba36cc011002e 0x2c436c86f59412 0x207c5138b37007a))) (q (q (w 0xf400f80b1157e 0x1d4e438843b08f2 0x197c41286a91255 0x20b455a88248f0b) (w 0x30723e0c4b50fda 0x1d4c3e047cf8b56 0xb3c4984753957e 0x223e41287ed0d6e)) (q (w 0x130c25d8dbd1175 0x5c0f7803d1056 0xab400f8d690022 0x2afc438843b08f2) (w 0x35a436c8269111e 0xab43a9801f157e 0x223e01e8b368ea7 0x231e438843b08f2)))))) (q (q (q (q (q (w 0x2094167819d0595 0x9b439042cb8fda 0x11e400c8d6684db 0x23f621d887108b6) (w 0xab4495c01f157e 0xbec15e47538ea6 0xd344bf49cd8342 0x6c15d82bd03e6)) (q (w 0x34c67f4a09802a 0xf5c504823e9457 0xaf211fc45f139a 0xf1a4e6c1a1044a) (w 0x1a5c1fd8a098cb2 0xfec69f4ab58d32 0x2b0634b86990cb2 0x180e56086031a89))) (q (q (w 0x33fa576c1a716bd 0x21c421d8479007a 0x16c41da4b1781a6 0x203a5a5c49d0862) (w 0x8bc2e047538ea6 0x2dfe0d38755057a 0x2e361798c05104d 0xa8415d82b9034e)) (q (w 0x10ec22e84b5118e 0xdcc5c682bc975f 0x12d422f8baf034a 0x1e9a5c6c43b08ba) (w 0x28fe22d87a5147e 0x1d4c55f8b171719 0xaec15088c6971b 0x10ec22f81a706e6)))) (q (q (q (w 0x2e365c68824975f 0xf5c23c86031071 0x180e21d845d08be 0x2f7625d82f91301) (w 0x231c15082b90c06 0x11e40d281a70342 0x10ec22e845f07ae 0x12ec18089808c07)) (q (w 0xa8414f823f1072 0xf430182bb057a 0x117c1eb887108f2 0x20aa301c43b08ba) (w 0x11e415082b917ba 0x10ec22e845f07ae 0x161445d83049303 0x1b1438a873d1b12))) (q (q (w 0xa7c12389cd0e42 0xaec15e81ef03e6 0x11e401e81a5002a 0x2f7621d845f10e2) (w 0xa8415d81a11301 0x180c1a58bdd118e 0x10ec23c803d1456 0x2afc5c6875310e2)) (q (w 0xba41fd873a8c07 0x1d4e30a897f0d26 0x1cdc38b88671b11 0x36224c0c6ed0de2) (w 0x1c843a18b8d8e2a 0x26040814bf983de 0x5c22d8a37097a 0xf46b480110032))))) (q (q (q (q (w 0x21c4058843b08f2 0x26063018abf003e 0x1a5a51bc8671281 0x3382602c65b05be) (w 0x316a607c4bd096e 0x301460783fb1afa 0x231c15082b9146e 0x11e401e81a50342)) (q (w 0x12f425b845f10e2 0x10ec22e84bf175e 0x8fc5ee88c6975f 0x11745d782bb0542) (w 0x21c421d8479007a 0x10ec23c803d1456 0x180c55f898110e2 0x17842a58c18847f))) (q (q (w 0x69459b46038b4a 0x1bd40f948c7807a 0xaec14f888f002a 0x2bb237ac03d118e) (w 0xc12447c3d7034a 0x2d7c3aa8ced0ce2 0x117c1eb86c10e82 0x10ec23c803d08ba)) (q (w 0xa7c30c82bd10e2 0x12ec18248c78576 0x91c3628bf90e7a 0x540f781f3139a) (w 0xaec15e829f118e 0x117c1eb86f5111e 0x10ec23c803d08ba 0x170c2ba473d90e2)))) (q (q (q (w 0x15141b788270c7e 0x15d621d84a70c3a 0x215c3fc8b4b10b9 0x67c1c3836f0aea) (w 0xdda2bac2fd034e 0xf5c26387910eba 0x1c843ad83768f23 0xbf42ba8790911f)) (q (w 0xe242a44575834e 0x18741bb89410eae 0x1e461eb87910cde 0x207c413863f0ac9) (w 0x10ec3c884bb1056 0x69c2ba82f3096a 0xc15082bb0572 0x11e422e845f0e7a))) (q (q (w 0x8fc55f801f0876 0x15d6190881e8acb 0x1cf626184bb0ee5 0x214a136c27304d9) (w 0x16c42b8427389c2 0x32fc0f748c78b86 0x1b04390826d048e 0x260617c8d1084db)) (q (w 0x9ea576c3c11b45 0x9b40f6427b813e 0x160c0f6426d9426 0xc143bc82250c3a) (w 0x1b043a0826d0602 0x1de60588b368e83 0x21c421d8479007a 0x643e0845a975f)))))))) (q (q (q (q (q (q (q (w 0x159411f8abf175e 0x7a413d45658876 0x117405b845e8f83 0x2ebe24e812e816f) (w 0x19ea048c2510121 0x327c22d825187b2 0x19ca5eec6c10e7a 0x15243bb4c1d8c2a)) (q (w 0x1d5c3ae82f5069e 0xfec1bb82b90a6a 0xc150886707e6 0x11e401e86f50cba) (w 0x12f425b88710876 0x46c67a46f588b2 0x28dc3ba475d96be 0x1d1c18282e30c3a))) (q (q (w 0xaec3b0875f0342 0xc15083770572 0xa7c1238bf885c7 0x6944e682bb03de) (w 0xb8c5af811b0eba 0x11e401e84590dea 0x12f425b88710876 0x1bd601e8a2a85c7)) (q (w 0x1dde21d875d88f2 0x10ec1718b1708bd 0x2d7c1e8852e85c7 0x117422d80b101a6) (w 0x10ec23c803d05c6 0xb8e55f856510e2 0x309c1f983d11939 0x117422d852f01a6)))) (q (q (q (w 0x11e401e82e3097e 0xb8e2b2843b10e2 0x207440b8c071035 0x12d411f88a7139b) (w 0x8fe1718565097e 0x8fe11f82e31255 0xa8436587b916fd 0x12f425f82e386e6)) (q (w 0x69c22e845f0576 0x11e4438803d0dea 0x8fc21d8abf0aca 0xf40f38aaa8deb) (w 0x2a940f78547048e 0x4400b8d6d1a3e 0x159455f84bd1ad2 0x21c437a801f047e))) (q (q (w 0xb020f3c43b08f2 0xdcc6b448a7859e 0x8fc55f81e708b6 0x79e21d86f5003e) (w 0x79c11fc4bf11f9 0x1bd400f8565157e 0x79e6038826803f 0x342c4fd4565896a)) (q (w 0x1bd62e188e705e6 0x27d449d82ed11d5 0x231c2b682370c56 0x275c2e1863f0b62) (w 0xdbc27686a70cbe 0x10ec2b2845b104e 0x24ae24e8b788acb 0x31522b2c5651055))))) (q (q (q (q (w 0x62c495493b89c2 0x36524fdc82513eb 0x27ec3f64a37806e 0x20a24fdc6a709da) (w 0x33543608d231b3e 0x10ec3538a3f06e2 0x32c06989fb09da 0x28fe01981ee93f7)) (q (w 0x28fa4fdc9fb1055 0x28de51b847d0076 0x20940c586b31255 0x2aae0c28bd0947f) (w 0x28fc3f986b309c2 0xf1c5738d80947f 0x15962b2882c962f 0x159427a8a3f1055))) (q (q (w 0x1b043da456589da 0xaec57382e2947f 0xb8e0d3845d08be 0x28dc17189fb1059) (w 0x2afc00f8565034e 0x13ec58b49fb8876 0xb8c61389fb09f2 0x10ec2b281a7146e)) (q (w 0x8e2171c01f157e 0x138429e4027804e 0x306c15086ca8473 0x117c3aa82bb06e6) (w 0x33aa2b2c1a708ba 0xdcc15089fb87f2 0x10ec22f82bb0aca 0xa7c1364565834e)))) (q (q (q (w 0x2c5e2f08ce484db 0x2d7a5bcc4f91a49 0x26f42c64b7f8542 0x1dc43cc81cf09fe) (w 0x306e3b9873711d2 0x1632624c76106ed 0xddc3ab8549039e 0x306c1ff8c490e4e)) (q (w 0xbe433787910c3a 0x2dfc15d82b90342 0x12a422e84c3097e 0x313a5bfc43b08be) (w 0x306e1bb875f0f6e 0x28dc0d08615055e 0xddc3af8774855f 0xffc01d858d1893))) (q (q (w 0x1e444a0861d08fa 0x2dfc15782b90cde 0x12a422e84c3097e 0x3222157c43b08be) (w 0xa7c180824717f2 0xaf40f781f30c32 0x40d280150576 0x117c25484c3055e)) (q (w 0x2d7a157c43b08ba 0x185422c867907b2 0x10ec1598a370562 0x1cf2158c0cb01a6) (w 0x10ec51b86c113f6 0x116c33cc0cb01a6 0xabc21d82b30562 0x19ec1ec85be8563)))))) (q (q (q (q (q (w 0x1ee417e8c370f23 0x20cc48d892a93f7 0x178466f4b7f8fde 0x26c25fcc64b0a96) (w 0x11f415a82f90e82 0xf041e18b3717ba 0x1d844ec89fb06ee 0xac406580d3184e)) (q (w 0x1d0615784590876 0xcdc34f864b1051 0x16fc33d49fb96fe 0x34c1bb875f0f6e) (w 0x28dc15a81a108b2 0x28dc15a82510876 0xabc21d84590e82 0x94655f801f05c6))) (q (q (w 0x1d061fc810308f9 0x309c00383c70de2 0x1e06580d30876 0x2dfe261826b1b65) (w 0x2dfc1ab8d4509fd 0x12fc39d87370f32 0xd625bfc4c30946 0x1c043a781790672)) (q (w 0x1ed210bc725042e 0x18745eec5bf0ee2 0x9ac10b86571b6e 0xec0f8858d04ee) (w 0xffc27d847d0066 0x12fc21d8b7f07f2 0x194c6274b7f8986 0x1cdc3db879909fe)))) (q (q (q (w 0x130c25184bf0e76 0x18745ee8674989f 0x209435689fa97bb 0x28d24fdcbdd0ca2) (w 0x16344fd4a358666 0x13ec23e803b105a 0x2dfc62783f907fe 0x19e40d082b5000e)) (q (w 0x116c25f84a30986 0x2afc15782b104a2 0x10ec171801f09da 0x18742de826c84a3) (w 0x11f44d8854718f6 0x1c59b83c50956 0x28dc2b280d30196 0x10ec12881a70b2e))) (q (q (w 0x946171801f157e 0x3622136cbd10fe5 0x1acc40a42af8e2e 0xec47886f68563) (w 0x41fc847d0066 0x1596000894105c7 0x62c27682b11255 0x250233cc8150fd6)) (q (w 0x18c42b647178032 0x2dfe359882493f7 0x2dfc4138c811049 0x7c55f882b0cf2) (w 0x13d46d4467984a2 0x7c33c882b101e 0x16942b6467984a2 0x6744d98366989f))))) (q (q (q (q (w 0x17440e24c55859e 0x313e2a58c4e98b7 0x19e2640c0191945 0x6d2644c1e10cd6) (w 0xb8438f4c8f8456 0x1c1438585490c3a 0x12ac69a8a1d191e 0x1400c86790e2e)) (q (w 0x7c12882e3146e 0x187264ec43b03c2 0xddc05987570a92 0x10ec38b84ab193e) (w 0x640f08679003e 0x1de46b94549993a 0x6400f8c9d0a92 0x152621d81e1009a))) (q (q (w 0x11f401d80330ded 0x28dc6538d650eaf 0x1de41c8847c993b 0x1e6c3838769193a) (w 0xf644a584ff0f32 0x10ec2a483c10786 0x19e4128801f009a 0x152600c845903c2)) (q (w 0x1d5a3b4c2cf0fd9 0x1b9c39a870b07f2 0x1400080d50dc2 0x11f41fc8ce08eaf) (w 0x1b243a0479b8ef2 0x362438987190e6e 0x1e6c0018011002e 0x2d4c09847418eae)))) (q (q (q (w 0x96c185479b96b2 0xb3c0ce8c5506d6 0x2c406a4c558d62 0x7443858ca6993b) (w 0x35465186e7146e 0x78402682510876 0x1da44df882c83a3 0x14dc0b6880f103e)) (q (w 0x12fc5fd871707a2 0x13cc128804d0876 0x78400f84ef09ea 0x1fca385c1e10cf2) (w 0x11f264fc1890322 0xf041fc82e30ef2 0x329e356892a85c7 0x6544d98c550d41))) (q (q (w 0x20b441287ed0d62 0x27124d9c81f0ed2 0x209462ac6b90632 0x203c40f8769193e) (w 0x784657c251009a 0x3a43f6470b8e16 0x944026880f1366 0x31340f0801f09da)) (q (w 0x29241b3470b8e16 0xb3c0c483430632 0x1c2c40d87f910ca 0x32240f0804d04a2) (w 0x13d4657470b903e 0x1c2e0f0801f0e16 0x1d8c4d9c1cf1ac9 0x11f436886cf0d8e))))))) (q (q (q (q (q (q (w 0x7b40f9877900c2 0x26cc0f846cf946e 0x14058806108fa 0x1b1436a86e901aa) (w 0x6d4382870d0ec6 0x5d417f83530d9e 0xf441ec85370cf6 0x13cc128804d0e2e)) (q (w 0x12fc56a801f09de 0x2fec00c870b03c2 0x73c0f646cf8876 0x19ec17f86c7036a) (w 0x1e741ec8707145e 0x152427f8c9b0f32 0x2b543678251003e 0x784385845b0032))) (q (q (w 0x9ac0f644ff8876 0x160c3878727191e 0x32c423e861d1af6 0x12ac69a80b10166) (w 0x152427f81d10786 0x2b543678251003e 0x784385845b0032 0x116c00c82e30876)) (q (w 0x94400f804d0876 0xfe464d42e383c2 0x10ec66984ff88fa 0x128c367804d04a2) (w 0x152626181e1003e 0x5f6081817d0dd9 0x9c41fe83f908fa 0x152400186d904d6)))) (q (q (q (w 0xb8c25184c30eae 0x134128801f0876 0xb8e367870b03c2 0x9dc17f8c3503d9) (w 0x184197832d1a8a 0x160c2bf86f71192 0x334c059847d0c3a 0x13ec39d875703a2)) (q (w 0x13e43298d490e82 0x1b5c387843b04a2 0x7c02682e313b2 0xff20e8c1e10e16) (w 0x74436c826b04e2 0x1b3c21d871708b6 0x352400f84fb09f2 0x78438582e30ca6))) (q (q (w 0x19bc624861c83a3 0x16340e7888e85c7 0x11f459b80b905c6 0x159464d83f907fe) (w 0x85a171c2ff05ee 0x6d210bc26b04ee 0x1d220dac1ed11e2 0x85c1ab81b5049a)) (q (w 0x306a0dacbdd0cae 0x6d60da85870c22 0xce43a5875906ed 0x84c108827106ae) (w 0x11f459b80b9036a 0x159464d83f907fe 0x117c026825105c6 0x130c626801f0952))))) (q (q (q (q (w 0x1c2c21d81d108ba 0x9c40be41b583c2 0x1e5c0f9847d04d6 0x3134001801b002a) (w 0x1174261845f0aca 0x94438581d10952 0x10ec0f0804d003e 0x6d427d894082fb)) (q (w 0x7c254845f02fa 0x10ec0e8845d0986 0x5f60f0867903c2 0x6d60f8803308f9) (w 0x7464a582a51465 0x8463f589171255 0x23a2171cced0605 0x16f419cc7430406))) (q (q (w 0x195c171867b0abe 0x11f467085470c3a 0x35400280b10166 0x33541e386e50e8e) (w 0x13bc5fd837306e2 0x134128843b09e6 0xff60be81e1003e 0x3382101c7430405)) (q (w 0x334c23e83f90672 0x195c2af85bd146e 0x7c50e86770cf6 0x165c0f0804d04a2) (w 0x5f421d845b06e6 0x152632b82e28673 0x28dc30e80b31945 0x12ac69a855f0aaa)))) (q (q (q (w 0x1d142a486728acb 0x28dc37485590abe 0x11f4058877901aa 0xce42b28c9b07f2) (w 0x78400f8251009a 0x116c1b9859707fa 0x18721fec17d0876 0x1bac2aa80d50166)) (q (w 0xff432989d91296 0x7c21d845b06e6 0x5f40f0804d04a2 0x17f441943fd9106) (w 0x326a2a4c7f3102a 0x85413d45558946 0x1bfc399808502f6 0x1b9453886db0e5a))) (q (q (w 0x28dc0f886e10dce 0x1de401d803301aa 0xfd4200847d0162 0x9ee2de855507f2) (w 0x1be4363874d1469 0x91c6c487130e2a 0x347c06c86190a8e 0x400880171ada)) (q (w 0x19b42de827b0006 0x7c251843b12e2 0x9440be84bf0986 0xff422c81e1009a) (w 0x9ee05884fe81b3 0x130c00f84a30876 0x13fe0f083fd097e 0x1f0401d803303e1)))))) (q (q (q (q (q (w 0xc0c0bd847d042a 0xfe41fa8401010a 0x1b6c39687450dfe 0x1b9c37486e50e6a) (w 0x13fc06a8ca30dc2 0x19c455285690346 0x7c251843b01b2 0x9440be84bf0986)) (q (w 0xff422c81e1009a 0x93c12688c881b3 0x194c54481ed02f7 0x18742a38ce08607) (w 0x1405880b308fa 0x151c6c444ff8ca6 0x400880171a3e 0x1bac27f858381aa))) (q (q (w 0x36427d89d90e36 0x130c00f84a30876 0x784026825102fa 0x80c39240d987fa) (w 0x19b42de861d0546 0x28ca101c5470ac6 0x1ae410844ff8cda 0xc641b342119022)) (q (w 0x1ae419b8c9f0b1b 0x13b4108881f0ed2 0x12d425f8549003e 0x134128854d07fa) (w 0x80a108c17d03c2 0xb8c23e86750abe 0x151c30e82a30172 0x335c696872485c7)))) (q (q (q (w 0xc0c0ea81ed149a 0x13fc30e86750ab2 0xb8c670847d0172 0x1cec3e18653000a) (w 0x19d417082a485c7 0x28dc2ac855f0c3a 0x1c6c3a382e30d96 0x84427d865313b2)) (q (w 0x130c06c845f06e6 0x7c21d83fd0946 0x3660be81e104a2 0x7c41298bb900c1) (w 0x1c9c00281cf136a 0x28bc17f80d51ad6 0xdcc19c86d30dca 0x33541e3873b15aa))) (q (q (w 0x13bc25f8bfb189a 0x94400f843b09e6 0x7840be8597009a 0xfe40e681b4839f) (w 0x1ba439a86c5145e 0x6d606a8ca30dc2 0x9ec3298a331295 0xbfc2b281b50166)) (q (w 0x116c56a833906e6 0x7c026843b1106 0x7840be859704a2 0x3a45d741cd839e) (w 0x8460b6880f0fda 0x7b4029824d06b6 0x1c6451787251b12 0x18410880a0854b))))) (q (q (q (q (w 0x2e32108c1f300a6 0x9ac13b872100c2 0x1b5436e80850422 0x19d417b82ff054a) (w 0x1861b985630c22 0x5b43f68ca71059 0x195c337821706ba 0x1840d185590c3a)) (q (w 0x3f405c84ff1132 0x10041ff847d104a 0x142aa83f907ea 0x13b4128804d0876) (w 0x73c0f08597003e 0x1860be80d9039a 0x1c82042cdb7042d 0x21417b866f1586))) (q (q (w 0x7c42ac855f04d6 0xec0198a371a32 0x326c1fc847d166e 0x94421d837300c2) (w 0x73c0be8597009a 0x7c06c81cd0946 0x29c42b0406183c2 0x9ea042c5470406)) (q (w 0x1c542c142118946 0xabc37842178dca 0x28dc65181030022 0x5e4547835884f7) (w 0x7c44b8827714e2 0xec019821505ee 0x5c0d18ca3036a 0xffc23e889904f6)))) (q (q (q (w 0x85c37f873d07f2 0x10ec030845f0422 0x5f42cb804d04a2 0x3640e684a3039e) (w 0x338201dc1e1003e 0x186002873b0406 0x2e427f8cf30ce9 0x194c181806108fa)) (q (w 0x2e44de8d6e80c3 0x351430e86950546 0x10ec03081a30ab2 0x165c27d873b0ca6) (w 0x78400f84a302fa 0x2146704061800a 0x117c05880b308fa 0x1cec21d800500c2))) (q (q (w 0x128c0be859709f6 0x36400f803b039a 0xbdc38e406183c2 0x15642af861d0cea) (w 0x117c1b986c1146e 0x194c3b98061042e 0x734251803b09f6 0x134128801f0876)) (q (w 0x78406c817d0b2e 0x18630a86748077 0x203c19386ab0169 0x207c19b882b14be) (w 0x20b43f6880f059e 0x21640f84ed09ea 0x207c41582cb101d 0x10ec22e80c5010a))))))))) (q (q (q (q (q (q (q (q (w 0x78400f804d04a2 0x2160be803b0a9a 0x13425a82eb101d 0x5f42a681e104a2) (w 0xb9c30e4085810a 0x2cc0f18ce10a8e 0x1cec3bc8c8108fa 0x2d400280d4816b)) (q (w 0xdcc1b88cd50dca 0x94421d845d08b6 0x13cc01d817d009a 0x78400f84ef09ea) (w 0x1e344074005810a 0x9444158005096a 0x78400f84f50076 0x2d601d882a800b))) (q (q (w 0xf3206cc6a9177d 0x12740c581799672 0x1aa406c84cd09ba 0x20943f6849d105a) (w 0x1400f84ed009a 0x1fca06cc0b503c2 0xd2c2a687eb03ca 0x21422e80c51056)) (q (w 0xec002817d0876 0x2160f0804d04a2 0x21401d8c571055 0x2bfa042c005104a) (w 0xdc40cf845f018a 0x10ec4128d3f15ce 0x128c002803b02fa 0x78400f84fb010a)))) (q (q (q (w 0x24ea00fc0b501b2 0x7c3f588150562 0x7840268251016a 0x17b45594005800a) (w 0xee615853a803f 0x1aa40c5849d0471 0x1455f87e8809b 0x1f5c18c8ac4810b)) (q (w 0xdc0918171103e 0xf1c3608d3908fa 0x116c06483710ee6 0x13cc21d8b2f08ba) (w 0x2d641687ed09de 0x226206cc30b06cd 0xdc464d83f907fe 0x16320bec43b08b6))) (q (q (w 0xb3435883370306 0x74a0dac825103e 0x9644688719042a 0x151c44c8589071a) (w 0x93c69088d0839b 0x1f140e685df042a 0x2cbc22e80b31af2 0x151c002843b0c3a)) (q (w 0x2140da882c839b 0xc8c16040b5816a 0x73e3578b6e836b 0xd520f1c005116e) (w 0x2d427681e3086e 0x1fb421b888283c7 0x1fea05ac0b503cb 0x73a0f8c81d16d6))))) (q (q (q (q (w 0x45400288b709da 0x73e40f80b5816a 0x1ae414b89f913d5 0x73e0e7882c8407) (w 0xdac1b683170679 0xa241858b548423 0x23d2108c21104fa 0x16dc6014217852e)) (q (w 0xe1c4ce42518102 0x127404087cb0266 0x16cc3238b5c84f7 0x60c10842a3837a) (w 0xa9604282cd0d5e 0x31341b780c50545 0xa94432885f17f6 0x21416681cf0876))) (q (q (w 0xabe5e78852854b 0x60c15786b10421 0x84604280c5059a 0xabe0628bcf10bd) (w 0xa9404281cf0422 0x17a418642119106 0x1abc14b86a113d2 0x13b404282a58686)) (q (w 0x84421d81f10563 0xdb4144833c8423 0x17e42b642cb86ce 0x17a41868a650bee) (w 0x2a4350861f0c56 0xdbc27686af0686 0xb8e403845b032a 0x73c002843b101a)))) (q (q (q (w 0xb4c5d142e78422 0x15c2175c21105ce 0x6e62d981b90b8e 0x195c1ec8c3711d1) (w 0x19dc33d82450c2a 0x6e462882f3061a 0x2fec1b782a3103a 0xb4c21d84f309de)) (q (w 0xa8e42f8297018a 0xa8c42c86b912a9 0xb9c43282d3052e 0x73e17581cf0422) (w 0x8464ed82f30f3d 0xb020e7c1cf1105 0x8460de86470422 0xa8e48d899b1065))) (q (q (w 0x1fb20e7c1cf103d 0x1aac5b742e781a2 0xc0e14e881485d7 0x13b418182cd05d5) (w 0xa743f942eb810a 0x117427682eb01a2 0x78e0e7843b03c6 0xa7644a88d906c5)) (q (w 0xb140db82a70306 0x220c16680c50582 0x78c0f886430636 0x78e04281cf0876) (w 0xac40f882af08b9 0x78e21d808503c6 0x23dc165830f11b1 0xb4c0f8c6ab0312)))))) (q (q (q (q (q (w 0xcf446c836a855f 0x1aac165831f061e 0x1421d82e28563 0x2d40e781e3055e) (w 0x42c0dd800c816b 0xb1465282c10552 0x207c05a882c839f 0x78e58989fc816b)) (q (w 0xc4c165c347170d 0xbae30f88d485c7 0x18d415388eb0d49 0xb9e173880e8617) (w 0xce656a8b770e49 0xee41c38c9d08f9 0xdbc21d80810b6e 0xab43ff81150032))) (q (q (w 0xc2461043fd8dca 0x1ec2db8a988613 0x19ea200c36f0fae 0x21c01744378b7a) (w 0x157c0d945498376 0xadc61b87090aab 0x19dc1ec861519aa 0x202c3fe82fd0cf6)) (q (w 0xd7412483588acb 0x20ac17e85838672 0xf44295873b101e 0x10ec22d84ef09e6) (w 0xa640188a848a57 0x203c3eb8c27176e 0x5b427784f3078e 0xbf433d458d82ea)))) (q (q (q (w 0x17e6407882b0b2f 0x15942c6866d87b2 0x157c2df45658032 0x19dc30a8c37056e) (w 0x241441585f905fa 0x13bc279873b0f6e 0x2d421d845b1206 0x143ff458d800a)) (q (w 0x1b2c01b847c8cdf 0x5cc0648d390246 0xf1c3f686798876 0x116c00c84ef09e6) (w 0x8443fa46cf8876 0xdc41e88a2d0ff2 0x116c06286cf06de 0x19bc05a88830876))) (q (q (w 0x14dc20a83fc8da7 0x220c21d845b000a 0x1ec2a4800c87fb 0x32943eb81070216) (w 0x3141fe816d02ea 0x10ec22d836f1106 0x1b4c33780b519aa 0x20ac108882680f7)) (q (w 0x31403d83710423 0x10ec22d836f1106 0x185415b407b8cde 0x14ac2b2853687fb) (w 0x116c441807b03ca 0x1ee00280b50876 0xf44295ca2d0fd9 0x116c00289030d9e))))) (q (q (q (q (w 0x152605a88830876 0x19b42a4858d03c9 0x2d421d845b0a92 0xf441e3407b80f6) (w 0x116c00c8a2d0cf2 0x32922a4c8830876 0x17844a8456582fe 0x16b421886ad1956)) (q (w 0x153441481850b1b 0x13b4412821102fa 0xdbc44180c500f6 0x1b3e042843b08b6) (w 0x73435689f71051 0xab441287ed0422 0x6dc21d845b06de 0x31433b82f30582))) (q (q (w 0x1ec27680851106 0x20ac36784ab078a 0x1ffc13d88248423 0x10ec44180c5000a) (w 0x846416821100f6 0x5f413dc58d1051 0x6143b083770a9a 0x326c1fc847d1a72)) (q (w 0x10ec22d801909da 0x1fb403d8825010a 0x73413d417d9106 0x20940c284ed0a9a) (w 0x191c4d541cd80f6 0xbcc0e68827037a 0x12ac69a8a1d0b72 0xab43f6817d078a)))) (q (q (q (w 0x116c1b78883018a 0x241441680850876 0x5f610882ad000a 0x73616486390ae5) (w 0x6f432385b505e6 0xf64413867b0ffe 0x314002817d06e2 0x10ec22d836f1106)) (q (w 0x8462d48bde82fb 0x20a20bec17d1055 0xffc2b885870b52 0x157c64d882707f2) (w 0x185430882b7033e 0xbf42dc8677143a 0x143ff880f0bf2 0x5f422d836f00f6))) (q (q (w 0x116c336843b016a 0x1ee21d80b502fa 0x3f40bec49d18bd 0xbd417d872484f7) (w 0x1ee03d882a8957 0x16363f980d11029 0x157c2d4c3fd0ced 0x19b647881b28bf3)) (q (w 0x1b3e24e80810f95 0x152627984ef0a91 0x1fb42a4878500f5 0x15c205ac82d016a) (w 0x7322a4c5b30b86 0x222465241cd8b6a 0xc9c0bf80af10da 0x31408a82ad01aa))))))) (q (q (q (q (q (q (w 0x220c22d801905a2 0x3354372866f0876 0x116c05a807b06e2 0x2fbc03d40af8876) (w 0x2bc0028807101a 0x209c1938b9281ab 0x220c06280af01aa 0x2012057c0b500f6)) (q (w 0x13b4002880d009a 0x2be05780b500f6 0x190c193817f039d 0x2bc03d80c505a2) (w 0x127412840af816a 0x2be0578882816b 0x14fa06ac34704cd 0x3443fa41cf830a))) (q (q (w 0x2bc0f24251902e 0x49c636847c83cb 0xd1c654412781fa 0x23400642678c96) (w 0x5540a18141043e 0x7c1e6408d82b6 0xc5404684e909aa 0x351c414864b04ce)) (q (w 0x13b41b880070062 0x13bc32f8115018a 0x18ac0f1401f82fe 0x170c2d981b90ada) (w 0x7c413863f0d4e 0x13b400287ff101e 0x10ec22d836f08ba 0x1ec05781e50cbe)))) (q (q (q (w 0x13b40268824803f 0x7e00f807b03ca 0x16d40be81271335 0x7c416404d8102) (w 0x1e1c68006803f 0x20aa03dc0cf0cf1 0x2be25f84b51496 0xb8c53d41e3803e)) (q (w 0x22c1e641e58d4e 0x514041809f0fae 0x1022041c15502b6 0x13b4412809f830a) (w 0x27a133c01f096a 0x99a04fc4b509da 0x127401d41e383c6 0x84201dc153028a))) (q (q (w 0x85a133c647037a 0x5f43fe42178d62 0x4a60948cf685c7 0x48a0f1c1e3101d) (w 0x12fc412440980aa 0xa3410f44e9803e 0xd543f6453f8502 0xd560f182ad05ce)) (q (w 0x2a2c1b98c0710a5 0x10ec22f8857096a 0x7c1aa87f30b1a 0xd5627481e3055a) (w 0x351c3538b951051 0x19e6415865f03ce 0x13a42798c7d184e 0x13b400f84b503c6))))) (q (q (q (q (w 0x1b5e17a8c3a8da7 0xa8441482b90a8e 0xdcc35386c1172a 0x20ac32f845f03ce) (w 0xa8436b82b883cf 0x117c1b985470d82 0x2240a1821e8daf 0x1b6e18a815b02aa)) (q (w 0x12d4276843b03cd 0x1ffc157881f0da6 0x1dcc274882b000a 0x128c1aa84f3097a) (w 0x13b433c81e3003e 0x209400f84e9096a 0x6ca00fc01f013e 0x1aec2af822b0e0a))) (q (q (w 0xaf430a801b0cea 0x40407f8d0f0572 0x207a04fc00501a2 0x302a0f1c7ff042e) (w 0x127469741e7918a 0x207c158882a855f 0x7e00f882c8563 0xd5669f83d708bd)) (q (w 0x2cda274c2cd103d 0x14cc00c803d1a6e 0x220c058845b08f2 0x203a33cc43b10e2) (w 0x203a057c679015e 0x4f422f44e989d2 0x1ee21d807b1a72 0x1ec29a83f318f9)))) (q (q (q (w 0x2be00f80ae80f7 0x19e621d8b6b0fd9 0x32643b68c390a69 0x5b409280151a72) (w 0x10ec23c86d38202 0x344438845f0562 0x12dc042843b0fda 0x2bc33c84bd097e)) (q (w 0x1b4c45b42b1803e 0xda2369c43b08f2 0x20ac19086ab052e 0x14c6ad46ab866e) (w 0x20da36ec1250a6a 0x22b42d783731932 0x5c43ec46e58876 0xeec029807f024a))) (q (q (w 0xe1c36986ab0dca 0x40422f847906de 0xac445b887101a2 0x19e425b84bf097a) (w 0x21400f80050876 0x14942298473093e 0x340c51542b1815e 0x10ec23c803d189a)) (q (w 0x28ac441467990e2 0x21c421d8479007a 0xed436b88ae8d57 0x309c47c836f19c2) (w 0x1bf420a83f318fa 0x114c239849f0a6a 0x10ec23c83870a4a 0xeea369c4bd096e)))))) (q (q (q (q (q (w 0x23e41b7807f0b6e 0x1b4c0ba87d31456 0x11cc24f80850d56 0xf41c3852508a6) (w 0x19e4438843b08f2 0x19e600f80af0562 0x19e40b9807b16d5 0x2bc158887108f2)) (q (w 0x273a03dc01f0876 0x23f422e42b18c4e 0x316233cc1150876 0x220c062853302da) (w 0x22dc43880fd0cde 0x20aa355c115000a 0x1ffc08a88b703e2 0x1aac25f881f000a))) (q (q (w 0x235a0f8c01f00f6 0x146453146ab82fe 0xee40ba8c668da7 0x16dc040836f0802) (w 0xe1c08a877708be 0x2bc438843b08f2 0x19bc03d801f03e2 0x207c0cd81e280f7)) (q (w 0x7c43840af904a 0x1ec00280ae83c7 0x362057c08509d2 0x3f4289834301aa) (w 0x1ff4438819d0d62 0x1437988051002 0x3f40c581e681ab 0x1bcc6a7883303c6)))) (q (q (q (w 0x1ec05780d5000a 0x85c40a40d9803e 0x35406c89171022 0x7c00280af0de6) (w 0x1e1441540af80f6 0x366356882481ab 0xbac16081b713f9 0x160c12282f30a26)) (q (w 0x2143f68d370672 0x11e401e8259018a 0x2c421d845b0032 0x2bc06c88711106) (w 0x35400f807b104a 0x12d439f40af80f6 0x1ec057882501ab 0x2fc41e640af901e))) (q (q (w 0x133c6ce820501b3 0x1ab439f8cab0b6e 0x114c22d836f030a 0x11e41c3808508e6) (w 0x209406a85130876 0x2be03d801f015e 0x238a0f1c6ab1009 0x144c01d41e784d2)) (q (w 0x140f1817f01d2 0x19e425a887101fa 0x1d40358b468077 0x22420a9c12d02a6) (w 0x39c006806b093a 0x54e0cb815301b6 0x4a40cb800505c5 0x20540cb851302a6))))) (q (q (q (q (w 0x19e425a803b0ffa 0x2bc002887101fa 0x183201dc01f00f6 0x27a057c4310b6e) (w 0x6c05b409f85fa 0x1ee03d88248253 0x35621d80d508b9 0xf40a9c0d11455)) (q (w 0x10ec0f8c47903c7 0x35401d801f10e2 0xbec661401f80f6 0x7c416403b8036) (w 0x202c3218b34803f 0x1b400682a9047e 0x3f40c4812d00ee 0x21455f84f510e2))) (q (q (w 0x1ee06280050ffa 0x4c459f8b5916a5 0x1ec402819d093a 0x143fe8085018a) (w 0x1dc0368b4e80f7 0x3a40ca812d10ee 0x21c440580fd0c86 0x1404284f5189a)) (q (w 0x56c0e0808e81ab 0x3a418c85fd0582 0x12d461682af084e 0x127459f843b08ba) (w 0x2cf2102c085033a 0x814276887101fa 0x20140ce849d167e 0x1ff4042807b01aa)))) (q (q (q (w 0x21440086f3000a 0xf1a03dc01f000a 0x28e41e98d3907e6 0x13d408b80cf0a6a) (w 0x35627a823e810b 0x236444a86b506c9 0xb1416082a7036e 0x3543fc86430636)) (q (w 0x2143f587ef1182 0x21c403d8005018a 0x10ec00f894509ea 0x16bc4b3859481ab) (w 0xb144148639054e 0xdcc64c882b0c86 0xb041758827036e 0x207c21d8319174e))) (q (q (w 0x341c41342058fda 0xeec2d785b51052 0x384006806f042f 0xdbc21d87ed10da) (w 0x127c102881f0632 0xe1c22984730a4a 0x13d44388945007a 0x12dc22f83d7189a)) (q (w 0x7c21d80d508ba 0x356407807b09d2 0x1ec0c182031049 0x34e44ec40d581aa) (w 0x35606a881e8407 0x5540a1c1430539 0x13a406a880e840b 0xa5404740d580f6)))))))) (q (q (q (q (q (w 0x8140a8836307d6 0x6dc0dd8143112a 0x644412408f8582 0x18742bf87748287) (w 0x30146db82e509fe 0x308a102c6530d26 0x10ec23c869307f6 0x1a4c1fd873b040a)) (q (w 0x130c25d845f08f2 0x10ec329886f1106 0x272c479423f803e 0x23a14ec6430636) (w 0x1ec07483190312 0x23e00280d50de6 0x3a400f84f50545 0x14379807b011e))) (q (q (w 0x1bcc4cd408f81aa 0x245c03d8815000a 0x23c00f84f501aa 0xdb414488948547) (w 0x127444d42af988a 0x36c006806b0216 0x23c40a82a301ce 0x1bcc03d801f09ea)) (q (w 0x1aaa047c0d5000a 0x35403d887101fa 0x654408410b811e 0x1bcc5a68c588547) (w 0x35404782a3000a 0xaba171c10b00f6 0x1437983210d6a 0x1ec06a82a31022)))) (q (q (q (w 0xb8c062823f1036 0x29b203dc10b011e 0x1421d845906e6 0x7c27a8824811f) (w 0x32406786ca81ab 0x220c047811c8217 0x352421d89d909f2 0x742047c01f0ca6)) (q (w 0x33c22c894115aa 0x13ec27c808f0192 0x1ec6a4843b13b2 0x23208ec01f0ca6) (w 0xa6405580950646 0x5bc3eb807f0866 0x12d401880370246 0x47422f845b0216))) (q (q (w 0x10ec23e89d90cde 0x1fb400f807b030a 0x6f40e6411d81aa 0x7361b78371104e) (w 0x5540a28b7f0a61 0x13b4193818509c2 0x746415801f09ea 0x74211fc22306b9)) (q (w 0x20a208ec0d5023a 0x15cc2a2854b1842 0x209c32381bd0b6a 0x42c22f836f06e6) (w 0x10ec4ec82030e36 0x40423b801f000a 0x20ac5bf83da83a3 0x209c0de8afe8407))))) (q (q (q (w 0x73441582030547 0x42c2708327078e 0x80e41586430fda 0x74410183551105) (w 0x19bc21d87ed0202 0x7c27d84f909ea 0x117a06ac11d01aa 0x1fb40e8843b011e)) (q (w 0xf5c27a8d3f018a 0x117c27d84f91106 0x35400f843b018a 0x2092047c66f00f6) (w 0x5fc16880d59336 0x23c337801f09ea 0x20940c580d4823b 0x23c074811c83a3))) (q (q (w 0x47607e8564811f 0xcbc377873d1089 0x289c329886f0206 0x21c421d8479007a) (w 0x4744384103803e 0x26d208ec08f0cde 0x80e197868f03a6 0x34e208ec0e90239)) (q (w 0x40c25d83c7019e 0x2c422d86531a92 0x7c438843b08be 0x10ec23c88bb07f6) (w 0x103803e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,57180443811881),(3,17115737497498643116560663694897512469),(14,8412530502476195242009),(15,69276212584533),(18,1044953874766020741),(19,98967322140813),(21,108312298430598),(22,1153060608130326709),(28,14508290530588405591506951),(29,2028411815737883735100150828384262),(34,9076843046387410083975),(38,4645228931497511829481431491076178),(40,68725181653069),(48,68726724984883),(61,468422195707117620),(65,4462640200924970216509539453353992),(66,314466089639728558409993347093),(70,8117414164830398611590),(71,6678189781276745703476),(72,1216014784571498502),(77,73752592523266994566766726),(78,140203236270257),(79,309516445102771359614796767255),(82,6494033124651959386247),(83,932341890627543180),(84,9445881518899099869374),(87,1153052361591488681),(90,123708212846745),(91,30226281806164425760096260),(96,7969682573058617966726),(97,14429888659),(106,6789163015433339699296),(108,9445881511202250129584),(111,125908376821907),(119,120960574496901),(124,9408839397120100843670),(129,37782769209110692729749569),(133,1842018978516606982),(141,3689691126247949672454),(142,6678410462606289182772),(147,574463422419562005420531441746),(148,247613700556319662654749818886),(149,6612379995671306050116424070217734),(158,310765968152494085),(161,12953329760),(163,1126021967399051411),(164,9224227824150620029075),(167,79171347030041),(169,382835106928304134),(175,1004423675800354956),(177,387322213545590788),(188,9445746395516713402528),(189,69827377356839),(190,8301796029477522948244),(198,7121298999747664085137),(216,722988418740655753939327975428),(218,828761848916770964),(220,125907236135081),(230,604171565363270006111432450117),(231,1153045214564942032),(232,828755250437587040),(241,382845004546236437),(242,1148557008100360373),(243,105015239254048),(248,28412966877263662927765525),(253,101716705206406),(255,463926291520200745),(257,48851705015680007627356457234831048710),(258,67128589962671338353355842272172171323),(264,9003051565391419875492),(267,161648477344164268388417003593183108311788655774736390),(280,1071984268623061157),(282,9445800424966601416864),(284,9445872500154973225120),(286,1040455223679320279),(287,292766964148117536),(289,9334899274795613192337),(296,8412526029114077519893),(300,222652312633348),(304,74357498236005667501834374),(306,1148557008100319413),(307,1040457421158785193),(310,77379443800584883375177752),(313,1139536064882180192),(317,8301796029477522931735),(319,7674633757517434462344),(329,140199880695953),(334,77380587498735597457416340),(337,9335065910730336403556),(338,140202632290473),(344,1126034609769251003),(352,846777897163456660),(357,140754602934447),(371,98966247743509),(372,1819488887564034066),(373,1112492474403037332),(385,9335052406529261830196),(387,1153061709319823535),(388,88859885128367218314510359),(389,77078097798420458015973548),(390,12953559214),(393,139100905971886),(394,16980091054),(401,12685058222),(402,9445872513896452366510),(409,174830805057599),(410,4648867771589669011500),(411,12953575550),(414,140200686117036),(416,69825297276990),(442,454899300049461268),(449,1031445275444158597),(450,71637415128356456358346950),(463,74357129229057803783684231),(483,224306412503116),(487,3689740674640413638676),(489,53332622811168),(498,77379554463061318557016224),(510,67623992074276),(513,69824827482127),(514,38387453479846891496267846),(516,144128933447737351),(520,1035945575395221638),(524,563003284902903825),(530,4021840617514677665836),(535,923334691372802184),(539,563005484933021741),(546,3099287204209620992004),(554,9445881522749001441487),(564,990910679573102740),(566,1031443076219551892),(568,9261364524272049627284),(577,999917878962077846),(579,9076770979996205637767),(580,140202229817479),(582,1013428127954239648),(596,52232909922324),(597,1819489987679658030),(599,140204712845502),(600,628941247698974383220416757902),(612,12839492372788973043793),(640,4021840617514879008812),(644,9445746394417134690464),(657,1044961022799683748),(661,684600475848933441),(662,1837529677708247086),(671,12483698857),(673,140752589594817),(676,1139536612960837796),(682,88255606532848564664836100),(683,563017030409134125),(696,1062977070777794724),(698,16980090944),(699,1071984270166614182),(704,19732290528320439027988874695364249052225164476439),(710,8264952076524132671509),(713,1071984270166769830),(715,563009333223759925),(724,563000534983155748),(743,76473561146694288360972484),(764,37782953708079374922121269),(769,140203236565190),(798,74357940935341590908985522),(814,2028481148843450010019420191252486),(820,45633759518740),(822,30225949706237499448532996),(823,92365956767829),(835,1153060608667254972),(837,382838957635182617),(840,274854124593148583168899940393),(848,1153061708313116862),(849,125355601207437),(861,213856219611140),(862,572010484829167686),(863,216055242866692),(864,218254266122244),(865,414377898519330836),(866,213858904293420),(867,216057927548972),(868,3318039),(869,224851335888900),(870,31435797989182994966487072),(871,123708347064473),(873,17114587340),(874,3318025),(876,468400752277233669),(877,9335043388883304874129),(878,534849946030915780637762986004),(879,3350799),(881,68725651152941),(889,833250047998459944),(890,77380587539282838314983444),(892,3219739),(896,3318049),(897,4612176961917619044372),(899,3219749),(900,3252517),(903,3350821),(904,3186983),(906,3252519),(907,3689754181594427990037),(909,3350823),(910,1787960941393371154),(911,1801471740275482642),(912,217707194990636),(913,1819486138784964626),(914,222105241501740),(915,224854020571180),(916,572025876515348512),(919,999917878962077828),(920,1004420927289540672),(922,213861052039244),(923,216060075294796),(924,220458121805900),(925,222657145061452),(926,1783494178157273166),(931,3350845),(937,314465183056003779485535461394),(938,3984965149811403989012),(940,3219781),(941,3252549),(942,232759024658543926704322306069),(943,3318085),(947,3252551),(949,3318087),(951,27204004159657838140555282),(952,218259904036963),(953,217709342736460),(956,108099036849946628),(960,3285329),(961,3318097),(963,69826370846779),(964,544758000333941088814342766726),(968,110016861721360227189096492),(969,3318109),(973,7969822190145161560196),(974,3318111),(976,3880773413854803019972561787611271158955393030),(977,3252585),(978,3984965149812410720297),(979,3837377668281373466665),(982,1148541615004664012),(985,18135842856281024290144260),(989,18135842856281025699545094),(995,140202833862860),(996,77380587633871627382128813),(998,32946549349750620708782124),(999,140203236311206),(1000,9445881513402145570985),(1002,1416234809803246058619917554695154723790725143),(1008,1035953268285317136),(1033,977380085454241844),(1058,20771662115917615945649282286008549382),(1075,463924093772251215),(1076,382835107532316694),(1077,101167217877125),(1079,69827377741886),(1080,51682885672982),(1081,68726255427661),(1082,8523332619641111781512),(1084,1148536666665402575),(1085,123710025089228),(1086,15101321420),(1087,51682885394454),(1088,9445881522748330311893),(1089,50583374045204),(1090,1148536666665402521),(1091,69827377725500),(1092,84122774159492),(1093,10268893316),(1094,118211795656837),(1097,137997232881726),(1098,12953575596),(1099,7969862735735947444360),(1100,495453140528439366),(1102,9408979022452780179644),(1103,8302025742199402438809),(1104,1148553160883396798),(1105,4649007398023202455628),(1106,9445881522748867182780),(1107,7121289988698641997972),(1108,1153060608197394608),(1109,140200551858348),(1112,9335151507164964364501),(1113,106115288473640),(1114,101715093749800),(1115,101709120864280),(1116,1040449725516685462),(1117,69827377872990),(1118,572017632124526614),(1119,118210855846020),(1120,833265441161150488),(1121,1139529467276443853),(1123,139103590449316),(1124,69827377872958),(1125,9445881522748867313852),(1126,122060287959175),(1127,14563876948),(1128,2140056527769685770244),(1129,1026943867390058592),(1132,106115355779241),(1133,990910679573176468),(1134,9445602263833815359648),(1135,69826371084375),(1136,1153045214430232729),(1137,105007722922016),(1138,84122639433780),(1139,1153060608197492924),(1140,3320765255823988736044),(1142,9002970478057333629075),(1143,9445881513402212679855),(1144,1319609671501783044),(1145,9445872513898734166197),(1147,9445881489759491457177),(1148,47834460618772),(1149,1148541614803321039),(1151,77380587606836832189685934),(1152,1139529467276443796),(1154,101715093651496),(1155,1044953874564694152),(1156,122602056712224),(1157,105015844151461),(1158,1153060607593390268),(1159,140754468577468),(1160,118761551667347),(1161,945853788350218387),(1162,69219120699700039325655188),(1164,468430992873914404),(1166,1153060607592603709),(1167,1013428677844189334),(1168,69825498669118),(1169,1139534415481462938),(1170,46733808001044),(1171,1148541614534819993),(1172,1040432680804884615),(1174,9445872504002324045993),(1175,869295894495019144),(1176,9445872482560236716185),(1177,118761551667348),(1178,972861642219094161),(1179,972878685320454277),(1180,4095636601008770613294),(1182,255042852133805447216663412740),(1183,2140029502323630850052),(1184,3689754181594427990020),(1185,554002134774620196),(1186,572010484829143110),(1187,16980336855),(1188,3837377660034230853670),(1189,69827377856604),(1190,77380034150470326601253037),(1191,1153052362061512877),(1192,77380550686333686760734924),(1193,140204578291884),(1194,140750441873584),(1195,130300517498972),(1196,67626139820052),(1197,77380550686333686760472748),(1198,184665178586136593),(1199,563000535318700052),(1200,201764276387884),(1201,563017029805252677),(1202,81919790981188),(1203,1040433780048076967),(1204,990895284665188492),(1205,67623992074260),(1206,4612100396326712680473),(1207,563009333223923732),(1209,68725651431484),(1210,563000536661000252),(1211,1126021967399051474),(1212,140202498285778),(1213,9002839869819446468756),(1214,382835108740366361),(1215,69825297104947),(1216,68723436593188),(1217,108308070047826),(1218,1148541615004565708),(1219,38387896237737305700835372),(1220,238708374114467845),(1221,990895282853150867),(1222,7674638263316085088398),(1223,68725651243059),(1224,7674624745369370738828),(1225,9371909852130196578344),(1226,1148553160883421371),(1227,7674606730971398152334),(1228,1139529467276443801),(1231,292766963879641105),(1232,1013430876867526816),(1233,990910679572062229),(1234,486445941139071012),(1235,3837138962656105013265),(1236,1153052362061488304),(1238,7674638264415596716168),(1239,8117414164280642797713),(1240,3763487110841554223108),(1243,563003286044188704),(1244,73752887558569537844977832),(1245,9445746381770670342318),(1246,38387490413869084560539692),(1247,1148524020201070752),(1248,9445746396616225038496),(1249,9445872500154570481824),(1250,1153027620096901280),(1251,846777897163456665),(1252,1153027620096901265),(1254,8117378109642684268596),(1255,1126004373065261234),(1256,4949452701291341344343972727504932),(1257,9076843046387409870919),(1258,990895284665188500),(1259,1153060609606852796),(1262,9408852906269715513494),(1263,936845490254913671),(1264,8117414159882596286597),(1265,56631627399206),(1266,1819515279198765102),(1267,1040455223477846152),(1270,9335065929974743187604),(1271,1148541614467588280),(1272,139101174472878),(1273,1040455223477338247),(1274,140752589668505),(1275,1153061707843354796),(1277,9261364533069216522436),(1278,9445881518899099713708),(1279,454896551270432809),(1280,9003002017000365129797),(1281,15301681193),(1282,9002857885867424759941),(1283,68916889132195395157622932),(1284,1837538475210555468),(1285,4612172464368527310884),(1286,3136320334185749331972),(1287,382843355748802580),(1288,563000534983155732),(1289,31131979875570177766735876),(1290,9408979023552627589310),(1291,5922721126019523290836145675747332),(1292,4575067281746565644332),(1293,106115355779217),(1294,68725584339004),(1295,140199880671404),(1296,4685896383670841393178),(1297,99515802632324),(1298,9261373529272213880982),(1299,69825297129531),(1300,139104127295679),(1303,1819489987478298665),(1304,12953329680),(1307,3837314625581896466439),(1308,572010485097603104),(1309,572024229395554336),(1310,633902378211985201893505482950),(1311,200662080077828),(1312,9445872510600199241915),(1313,76472417268391341102235800),(1314,1139531666433941652),(1315,571992890025566240),(1316,141295700901952),(1317,140204712886453),(1318,563007134804353069),(1319,1026918033095172228),(1320,4575211414528975290444),(1321,140204712566957),(1322,1139548160517644476),(1323,9003002018649834406069),(1324,77380587633871627382005948),(1325,936845490254913669),(1326,119861197504711),(1327,9408979023552426025150),(1328,121501739794452),(1330,1148524020469465248),(1331,567488191557648428),(1332,1148544913472413846),(1333,563003285440167968),(1335,2361457992901419450412),(1336,37782953708079925550268453),(1337,572024229395554366),(1338,9408947493957323702462),(1339,314465183056012789434441646124),(1340,50583642480708),(1342,972895730905170070),(1343,8043753311868067922052),(1344,68725651243067),(1345,9408965508355497582782),(1347,4575283472122610548785),(1348,69827176046639),(1350,14967038078),(1351,2324523968508660645906),(1352,936845490254921873),(1353,1153027620231151761),(1354,81915763957768),(1355,405368501919383568),(1356,1044943978355630216),(1357,9445602263833278513312),(1358,58035376132517817715196052),(1359,140203236368577),(1360,127008492937429),(1361,2361444477154332344336),(1362,3984965149810598518789),(1363,37480722140567033904218156),(1364,8560329700476840444040),(1365,140752589668572),(1366,3099395315889243996164),(1367,3099395315889445421062),(1368,26297236003449925537939460),(1369,1148557009711120606),(1370,15053115172981817532478),(1371,1148555359436914878),(1372,1153060608197230779),(1373,382828510462550021),(1374,37783433341444639225978962),(1376,314474250221092894978391728190),(1379,3837377657284981891077),(1380,486445941273698340),(1381,563007134804615245),(1382,1824002384541089808),(1383,126459138875433),(1384,30528771529027799841030148),(1385,240188478356786131135161884676),(1386,68725651284027),(1387,3837386691975785865248),(1388,184724061036560),(1389,53332488609824),(1390,1135029716073300092),(1391,9445881511203122577584),(1392,486445941273698372),(1393,17249050688),(1394,17247993920),(1395,468429892825489444),(1396,9445881518899099721900),(1397,2515249074903823188992562502352900),(1398,1567320846489067599),(1399,127008023158934),(1400,1824027674583752780),(1401,1783495277937418316),(1402,3837377684775725842509),(1403,1153061707843354814),(1404,130857387729111),(1405,140203236540631),(1406,468430992873545735),(1407,1139534412930908308),(1408,436895898266763281),(1409,12953534641),(1410,4624934141285242556498746354630804),(1411,138544975421525),(1412,68726725247067),(1413,562985690770808864),(1414,73752444949314404689027219),(1415,9408974512256620175567),(1416,1153061709319676109),(1417,1153061709118619823),(1418,959367887847833774),(1419,1153061709118496958),(1420,31435871794158843363450912),(1421,1468220762757849127),(1422,4021840609817492029444),(1423,269901155104287026273338302525),(1424,468430992672694351),(1425,314467298897634611162333487129),(1426,9408902454662783434928),(1427,292766964148019217),(1428,15435898981),(1429,1148538315999994054),(1430,118207634522244),(1431,454914145603756037),(1432,563017030878896181),(1433,4021840609816753848364),(1435,108099036648620036),(1436,1153045214162182304),(1437,84122438541444),(1440,9335178535360133865692),(1441,122601385640006),(1442,1153060609606852828),(1444,9445777926760882086064),(1445,1031448023015129241),(1448,689131017068421254),(1451,3468379737510098706453),(1453,38388006931716396070641746),(1455,3689691126247949647876),(1456,7674638263316085088392),(1457,9003056068993060610221),(1458,572025878663045180),(1459,10268876934),(1460,9003074085041173471396),(1461,414377900465627161),(1462,125908847091925),(1464,1153051262550024368),(1465,12147925126),(1466,563003285842878496),(1467,563000535318634528),(1468,1837538473331581004),(1469,1153045214564901024),(1470,9445602263833614033056),(1471,17249050720),(1472,140752589611168),(1473,15101255873),(1474,1842007436194955310),(1476,1153045214564942039),(1477,120960776315013),(1479,9076870068535266394319),(1480,1148545463832297679),(1482,1153061709118496990),(1483,1071984270166999255),(1484,1153061707440578750),(1485,70126147096801536703266948),(1486,1153060608667254977),(1487,9445872482560236658841),(1488,9445881489759491399833),(1490,7969862735735947444372),(1492,9445872510600803426485),(1493,140754602811582),(1494,1013431976714764448),(1496,1062977070777933988),(1497,140204713099439),(1498,4685909894469454929945),(1500,436884902143926289),(1501,9445746397716005126337),(1502,9335151507164830122148),(1503,1153045214564942040),(1504,9445804950007913455761),(1505,139102651064525),(1506,7121289990348714901664),(1507,1044953874698895496),(1508,118761685901447),(1509,15101255815),(1510,8302034753247350726816),(1512,1153045214564941984),(1513,9445795942808658911401),(1514,81919455436868),(1515,184665178586120209),(1516,9003002018649833898131),(1517,9445804952206936891567),(1520,8302025743848535875744),(1521,1153061706366836926),(1522,1071984270166909094),(1523,77379554490087314971697305),(1524,1013431976446263501),(1525,127008022667411),(1526,1153060608197492917),(1527,140204712960181),(1528,1153061707910340784),(1529,1153051262549876912),(1530,140204712845487),(1531,1062977070777794597),(1532,140203236565158),(1533,563003285440184388),(1534,1044953874564677768),(1535,9076798003793396162710),(1536,1108005919353659542),(1537,1044958823105200264),(1538,69825297096763),(1539,140204712960220),(1540,9335178535360133562461),(1542,8301863588420205617302),(1543,30831187487404843432730630),(1544,4612122903329531928601),(1545,9445872506202891190441),(1546,1040432680737775752),(1547,47834460635158),(1548,9408911461862038323398),(1550,68726725247027),(1551,887308094182588581),(1552,88859885128367218314510342),(1554,139104060408001),(1555,1842018980395655174),(1556,563003285440069692),(1557,15101280465),(1559,77380587633871626241040558),(1560,563017029805056045),(1561,230282539526668469289428901894),(1563,563000534513369133),(1564,1468229559052197894),(1566,436900846270357521),(1567,626473226745202394264494555204),(1568,17282012708760540060641942222846181380),(1569,140203236565207),(1571,140204712976574),(1573,572025879535558743),(1574,563003285574426644),(1575,1099008066954502340),(1576,7121289990348714901657),(1577,1031445275242807444),(1578,1013416031379955872),(1581,76473302878739515617616004),(1582,9261364524271848161428),(1584,572010485164728352),(1585,1153045214430666912),(1586,4685909891720273322016),(1587,114905475432480),(1588,122609573044256),(1589,436884902009765913),(1591,77380624464302782478155950),(1592,9445872504003465158832),(1593,139102651064468),(1594,16980222145),(1595,60480052568102),(1596,56631627014151),(1597,59380540940324),(1598,1837521980522930254),(1599,901257829137551587253078556713),(1601,454892702778163205),(1602,3837386660635610390535),(1603,9408979023553500029150),(1605,2990417),(1606,9445746396616224669841),(1608,25390246427772384673071110),(1609,423386199231766547),(1610,15101239489),(1611,1144006672785416293),(1612,17115717215089039464917264092310323204),(1615,106113677393944),(1616,563017029335531597),(1621,1153045214564819104),(1622,9445881507354093674656),(1625,38386900045993434027507756),(1626,1022438075987951764),(1627,117107988676740),(1628,15436906601),(1629,37480131907821365780660300),(1630,222853690697250030531020988462),(1632,1475820599486753849348),(1634,2140029502325107515398),(1635,572017631654699070),(1636,16980353230),(1638,454892702778335252),(1639,8560118009301034123397),(1640,3542193746401240399948),(1642,1783478785128718412),(1643,1648378493358686257),(1644,3726656680787848798228),(1645,563003285440184340),(1646,572025878663061566),(1648,3763541157889266212870),(1649,1099008066820260036),(1651,604186074354943536044875022504),(1652,9408979019154983493822),(1654,468429893160902701),(1655,1842007985816510510),(1656,309512213530320782689804173358),(1660,436884902143983641),(1661,161082346160172),(1662,68726725238869),(1664,4649079449018291306540),(1665,4612122914324849532953),(1666,69827377856572),(1668,2576175538225075449395465706487852),(1670,572010485164728400),(1671,382843355748802585),(1673,572024229798355023),(1674,68725584339012),(1676,3837377666631099293704),(1677,382838957232390169),(1681,463926292795170823),(1683,3837377684774584492037),(1684,247615211824333214722377809924),(1689,9335178535360133824705),(1692,1842020078028251140),(1693,68726724976693),(1694,108307734503444),(1695,4575224926977527496780),(1696,314474250221097398578958753868),(1697,8302034753247149424800),(1698,1819524072808636460),(1700,563017029469773901),(1704,554003234286264358),(1705,4575080794195117850668),(1706,15052980065543490486348),(1708,468430992672546863),(1710,7932861148003331915924),(1711,14647097629632178044934),(1712,391835709247488007),(1722,16980484196),(1724,123616465476733266517180420),(1727,14905261974123822055442),(1729,110621361574201334557949990),(1732,88859885123832280323784710),(1733,441403896880578610),(1734,572025878461669447),(1736,572025877991931983),(1737,123710025187532),(1744,98531217857769513719308294),(1747,21194137887091117329000346582587263824231336673284),(1752,117270416639039205540323372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c4151854715e9 0x1e540958aed098e 0x33c08588d10eda 0x10ec3f688251056) (w 0xf4513866f018a 0x2c422d811d08f2 0x7c438843b08be 0x40e03d808f0206)) (q (w 0x117c08180850fd9 0x10ec047847910e2 0x2112081c11d003e 0x1d4a095c0b108b2) (w 0x33842bf861d0172 0xfec09588830976 0x21bc45d8d49065e 0x11e401e8a270ca6))) (q (q (w 0x7c03d88710876 0xfc420180828257 0x12b2041c3911872 0x2ad40418c990406) (w 0xc9c27081cd16be 0x209441581850c86 0x1db422c80c5000a 0x45c35f87130d96)) (q (w 0x1bec3bc813b0232 0x11e401e80190d82 0x289c43880b10876 0x11643bc8bb5003e) (w 0x11e401e866f0032 0x7c03d88710876 0x20e04781030256 0x23443b687950f41)))) (q (q (q (w 0x11e401e8a270d96 0x152441541cd8876 0x7341b98827037a 0x4ac1b788710cde) (w 0x20c44183d7011e 0x4ae081801f00f6 0x21c409580ff0fd9 0x2cda095c08f023a)) (q (w 0x73621d80b71882 0xdcc2c081730249 0x1fb407f81cd002a 0x220c0958525093e) (w 0x114c08e81030106 0x10ec23c803d08e6 0x7c03d808f10e2 0x3514464407b901e))) (q (q (w 0x1a5466b83568107 0x13b425a8bac811f 0x62c22d8825093a 0xb9c22f4103904a) (w 0x1ec156843b0206 0xd5a081c01f09ea 0xa5c4aa411d9512 0x39c444412b8d72)) (q (w 0x62c06a8c0d017e 0x2fe00f84f5104a 0xaf42af822b0b7d 0x2fc45a82fd0cea) (w 0x1edc03d800508b2 0x13ec3298d490e76 0x2fe081801f09f2 0xbf406288b501a9))))) (q (q (q (q (w 0x1405f88871106 0x13d4412818b00f6 0xf5c6a040bf803e 0x13d408184f9017e) (w 0x1c41440bf803e 0x3f42d7837108fa 0x1340be8127104e 0x220c06281d10102)) (q (w 0x454412818b017e 0x13e427a807b0876 0x1e081836f003e 0xaf4115801b0aa9) (w 0x2f42026c2fd0cea 0xf3c04f881f0d72 0x12d41eb8d3f030a 0x1fb41738b6b1646))) (q (q (w 0xab421d8007104a 0x13e427a84ed00f6 0x1ffc081801f09f6 0x1b0439e4007800a) (w 0x117c22d80cb01a6 0x8140268330813f 0x1cdc39d87090e96 0x352422c84bb0e7a)) (q (w 0xfec04f82530ca6 0x10ec23c803d1176 0x32c069893e809b 0x221c22e8c31180a) (w 0x22ec01e8253009a 0x194c437887108f2 0x1ec00f80050876 0x7c422f404d800e)))) (q (q (q (w 0x1c03d843b10e2 0x6c1a782bc813f 0x3fc08d80b7024a 0xf5c22c843b0faa) (w 0x243c43e40bf807a 0x1acc0c282f304da 0x2b0405f87f91866 0xf429283d7096a)) (q (w 0x10ec23c807b003e 0xcc205fc00710e2 0x1a6206ac6c70e96 0x30ca081cd45137a) (w 0xf5c39d810305f6 0x30ca081c03d0712 0xfec29a8699069e 0x40e0818ce107e6))) (q (q (w 0x49e04f836f0169 0x12dc1eb8a270205 0x2b945cf4103807a 0x40c45a881f1056) (w 0x49c412887108f2 0x7c002843b022a 0x27c026800700f6 0x2f44638887c803f)) (q (w 0x64435b82970b6e 0x27c25a80bf103e 0x13600f804d1056 0x5c43eb807f042d) (w 0x209424f84b70dba 0x40423c8387009a 0xf5c00f87ed10e2 0x114c04f836f08b2)))))) (q (q (q (q (q (w 0x7e003843b08e6 0x2dac003875d10e1 0x1ec00f843b08ba 0x6ca002c0050ffe) (w 0xda2003c2b90452 0x21423c401f9606 0x29ba026c43b10e2 0x216129807b845e)) (q (w 0x83204fc5e50b21 0x182a05fc28103ae 0xc4c33f82810bd6 0x19e03380a48207) (w 0x15ba052c6b31689 0x271a093c5c30b66 0x174410f417d864e 0x6d607481b4839b))) (q (q (w 0x87a0e8c10b078d 0xb1416082a7036e 0x19a101c32303e3 0x13845df40678516) (w 0x85e57489fc840b 0x15c2081c4230205 0x14fa136c5c506f6 0x13741e6428b868a)) (q (w 0xcbc08e42a3899a 0xefc20383a0823b 0x17542c942af8776 0xb9600d8a0e85c7) (w 0xce630f862b0ae5 0x162a1aac1750835 0x9540ef43db806a 0xfae2ac845e83bf)))) (q (q (q (w 0x2d219ac24d0669 0x100621886cf07ca 0x183a201cda10a5d 0xe3449e44078852) (w 0xb8e1c382e2884f 0xaec05b801b08bd 0x13a625e894088fb 0x11f422f845d0006)) (q (w 0x13fe04b80aa88fb 0xae415d82fb0365 0x600084e88a63 0x25f2274ccfb0365) (w 0xee06882b90076 0x117c22e837315a5 0xe1c36e45558876 0x29431881268ab3))) (q (q (w 0x9f447f45658c7e 0x160e02d8d388b03 0xaf22cac05b1311 0x354a094ca0f0252) (w 0x1a122e8c2df0452 0x22541b345eb862a 0x19be0c188dc8bfb 0x1e9233cc25711fd)) (q (w 0x257233fc6870b72 0x5c45eb468f82e2 0x8e60a182388d57 0x2ce236bc2f30579) (w 0x21ec11c46dd8286 0x1d5211cc9c30dba 0x17f236ec2bd123a 0x178c2c945fd8322))))) (q (q (q (q (w 0x1b9e2e5833c8dcb 0x9fa2aec55d08bd 0x28a41b2427f80fe 0x178c30646838d06) (w 0xda44e78b028dd3 0x15b462d85728dd7 0x1b9c30346ed8c7e 0x1b9e04e85e1188e)) (q (w 0x1bbe1c081c30ae5 0x181c33085e30799 0x307c18f829113ae 0x170c2b7856d06f6) (w 0x16843fa863f0a96 0x181a378c5990fd2 0x225434c85cb0baa 0xc840c183690656))) (q (q (w 0x27c41b446f789ea 0x2bc49685e5112a 0x1bdc3f98c9f0862 0x1fdc15686f1052e) (w 0x1fea378c0050b32 0x16643fb86f10dce 0x309c3b646f1800a 0x100e21d845d0806)) (q (w 0x17dc30f86230b1d 0x19440b683690d0a 0x331c34985350656 0x1a1c67083fb07e6) (w 0x100c25a84bd096e 0x25144388387007a 0x20122fbc43b09ea 0x9ce13985a109c2)))) (q (q (q (w 0x2dc237bc28511fe 0x214c37dc8950b96 0x168437d88048dfb 0x1bee2cc83690dfa) (w 0x127447084dd02f1 0x1bf64298179829a 0x1bf42d081791009 0x1bdc331862705e2)) (q (w 0x5e637d835f1606 0x2c0c1bd8bf30799 0x2ae4178c56d0cc2 0x18fc2a585c313ae) (w 0x17dc64f859902f2 0x5e600286f10b32 0x1bde40285a110a5 0x214a0bcc32102f1))) (q (q (w 0x17f440246fb8bfa 0x2c0c55c86fb0b42 0x18fc5de45fd8522 0x17dc2fe89308df7) (w 0x140bc86f10b32 0xb4c5cf41798642 0x5e637881790bfb 0xbc237ec8d90419)) (q (w 0x18fc4eb8ab90c62 0x2b3c19082f18b86 0x5e42fe85991012 0x217a0bcc6f1000a) (w 0xbc437386ff992e 0x170c42f470b8b32 0x20342f285a10c0e 0x166458186e713e2))))))) (q (q (q (q (q (q (w 0x17bc6744719861e 0x1c2e38c870a8e5b 0x1c2a2f7c5ef0b21 0x2c0c477470b8bfa) (w 0x170c4eb830f13e2 0x1c6632f8599159e 0x1c6440482d31741 0x5e4385c70b10c6)) (q (w 0x1fd20bcc0050de2 0x1fa417886f18b42 0x168440b47198b32 0x1ff2379c2cf0de6) (w 0x24c2399c8170b42 0x1ccc32189b91606 0x166438c82f10de6 0x181a379c179000a))) (q (q (w 0x27c42e18b030bca 0x1bcc187831b0e66 0x1bce0bc80050b32 0xa7238cc5fd0fd5) (w 0xa7663084b516e6 0xf3433184cd11e5 0x24b42f185e5043e 0x1fcc2188c71015e)) (q (w 0x2df40b68929053a 0x1c644608b9f052e 0x7840bc80050b32 0x20437e429d8de6) (w 0xc6c4b387eb05a6 0x1bcc14e831f061e 0xa760bc80050b32 0xb4e2cc82f1159d)))) (q (q (q (w 0xc6c1698b9f1011 0xa743fb8819059e 0x1fb20bcc179000a 0x1ad400281790e16) (w 0xa7617887f482f3 0x17f4169c2f1100d 0x1ad40028599053a 0x5e4002859f0b36)) (q (w 0x16ac37341798642 0xc7c19e872c853b 0x16c4178433d93e2 0x17f621888a885e3) (w 0x209a05bc2a1016d 0xbc442946e785e2 0x142d086e68de7 0x6445308bd08dfb))) (q (q (w 0x7e44a801e8e17 0x20a237ec3210df9 0x17de00285990bee 0x142fb859b0dcd) (w 0x1bf43ff45f7901e 0x10c449688948e33 0x50c412872d86d2 0x142cc8733852e)) (q (w 0x16041b4473f8e32 0x17de2fb873e8b03 0x14cc25a889311e5 0xd941958b7d02da) (w 0x1cfe3ff8297059a 0x9cc0cd8a0715fd 0x2df2139c805018a 0x17dc39f87190286))))) (q (q (q (q (w 0x4f45af45f78dfa 0xa74414413d91f2 0xa76002859b105a 0x1b9a39fc2f110bd) (w 0xc0a2fbc5f7053a 0x1c2c402430381a2 0x1b9e27a84ed0876 0x1bf400285990e66)) (q (w 0x17dc27684f50606 0xa5c0c8872c8607 0x1b9a169c2d30de6 0x1ccc27a800504e6) (w 0x1664169854d0606 0x17dc27a86fd000a 0xa760bc829d04e7 0x17dc27682a50e7d))) (q (q (w 0x5e414e871904e6 0x9ce2f280ae82f3 0x5e635a832102f1 0xa7630385e513e1) (w 0x207a152cab91605 0xe54372417982f2 0x87c4b385ee85a7 0xdec2e743038c96)) (q (w 0x17be20f86e88b9f 0x87a2fbc5cb043d 0xa1c4d64607868a 0x1b9e2f18b8e8dcb) (w 0x2b22374c41f0799 0x2c4c18a46f38b3a 0x170c31f865f1196 0x198426a86888dfb)))) (q (q (q (w 0x1a4c19689bc89ab 0xd14455470b8d2e 0x1bf637e882c8e33 0x4a2396c5a516d1) (w 0x144429c473381fe 0x105c29a473f883a 0x17c0b781248e83 0x73633181cc8e87)) (q (w 0x11f422e800108bd 0x1a043188ce68003 0x1d2602c812288fb 0xc5434281cd0d0d) (w 0x68415b41cd89c2 0x4bc01485728ea7 0x8f23abc0770702 0x145407c423d8922))) (q (q (w 0x9b62d8826c81f3 0x1152169c5ab05a5 0x191c5d444558d52 0x12360c2848c8ebb) (w 0x1bba093c63f024d 0x1acc2fe46ef8c8e 0x1b9e2d586e68bfb 0x2a9a132c51f04c9)) (q (w 0x12742004761844e 0x73631f81cc8803 0xc2a04dc6490135 0x167463f430b8c5e) (w 0x2a61a180a88b3b 0x2fa081c6b30205 0x87c23583b1075e 0x2411d81c7054e)))))) (q (q (q (q (q (w 0x18ec237856b0f12 0x139c16286350d12 0xc9c07b82c10c86 0xb63ae802c817f) (w 0x19a08dc0370235 0x1abc05440678302 0xebe1958cf88153 0x14e2192c3450649)) (q (w 0x17da1d8c73f10f6 0xc5434286870cc6 0x2fc414586a08ad7 0x18c4344428b8bce) (w 0x27ec34445f7896a 0x311a39fc4b506de 0x1a9c32f8307064a 0x1d7652c88ca864b))) (q (q (w 0xaea3b1c14502cd 0x14c1dc41a5834a 0x9fe21a827e8ed3 0x20220f8c31303e1) (w 0x1dd656788070b36 0x10ec47c873f08b9 0x156239fc0050b32 0x156627a894502e6)) (q (w 0x132378c6f10fd1 0x167c431404d89ea 0xd3c4b54777901a 0x14d4349869902a6) (w 0x251401e83f307f6 0x1a6621d84f508f6 0x11ec01e8c0f0805 0x13d44a286990876)))) (q (q (q (w 0x13541e644038876 0x339c11b86e70b9e 0x1cb42a580050b32 0xf3226ac63f0b86) (w 0x1e1631486610dce 0x1e262e1863f187d 0x1a4c30a81530001 0x21c401e857d11be)) (q (w 0x10ec27a89450d32 0x10745f04001800a 0x1e3650187fe883b 0x18a43c44797800a) (w 0x10ec67384d5046e 0x152c2b6836f0e5a 0x16643cb85c30c7e 0x173c3c24237800a))) (q (q (w 0xdbc11b83270f12 0x166421d854b0ada 0x1e5c2e1863f000a 0x20a42cf87fe846f) (w 0x1e2211bc005046e 0xc0a26ac36f064e 0x1464181c53f129a 0x17845ca83451832)) (q (w 0x173e32f86a7188e 0x8dc0028599105a 0x87c2e587d08f0b 0x311c5d983450a7e) (w 0x18ac11b882d0d4e 0x166c40c43458f0a 0x2ca4002453f902e 0xd143c4c8270f0b))))) (q (q (q (q (w 0x1e5e4698854868b 0x2de2200c18b0801 0x369c60b84791a72 0x11741b783d706e6) (w 0x10ec22980d111f2 0x20923ccc0050b32 0xd1440785790806 0x10043f6440382f2)) (q (w 0x149411b866b0f32 0xd1420185790d66 0x1e14201c827101e 0x216c00088528f0b) (w 0x14201853f0f0a 0x25fa000c179068a 0x5b41a78bd109da 0x3fc09e803b0252))) (q (q (w 0xf3c1eb84b50202 0x9443fa88f908ba 0x78421d87850802 0x14201853f046e) (w 0x43598179068a 0xbcc01987328003 0x5cc39f8125023e 0x18fc2a6843b01a2)) (q (w 0x301c416403b82f2 0x421d845b096a 0x20b435386fc8253 0x4a41b7856d0c56) (w 0x170c31f80050b32 0x197422f41298002 0x11ec01e815308ba 0x13d401d89450d32)))) (q (q (q (w 0xee0bc854d0876 0x209209ec57d08f1 0x4a400085c30076 0xa040e6403b901e) (w 0x401d86b30bfa 0x3a41014001846e 0xee1688081182a 0x1fda094c64303e1)) (q (w 0x1fb20a9c7f50b36 0x127c47c836f0ab2 0xec21d845308e6 0x43218237104a) (w 0x1fb201dc179068a 0x20460a4179809a 0x5e416881298252 0x20940628001046e))) (q (q (w 0x155201dc3450076 0x251429a811b07e6 0x14cc07f84bd024a 0x10ec0b988f9023e) (w 0xec65c411b89ea 0x18c426a403b800a 0xec0de81270a92 0xee00082370876)) (q (w 0x190c1898a41043d 0x5e4140827282f3 0x1664218892d09c2 0x1acc0008237000a) (w 0x7360028cb90076 0x18c44eb81030799 0x159409384cd09ba 0xec35981cd037a)))))))) (q (q (q (q (q (q (q (w 0x1a12000c2370002 0x9ea01dc6310c46 0x69c36e410382fe 0x73615082ba824f) (w 0x18540f8ca3b130d 0x8de22589128407 0xdd415e81af0f65 0x30e4252847884a3)) (q (w 0x11ea139c76b0e76 0x9cc252827b8202 0x35141ac43458e76 0x75601a81d4879f) (w 0x1006071844b1201 0x2272201c4e71739 0xa44f0433d867a 0x169c1be85230dda))) (q (q (w 0xaf224fc54b09ce 0x20b20f4c35d03d2 0xd6c19784e7114a 0xbcc17a8a2f0956) (w 0x1740f480ff04b2 0x19046b08125023e 0x1356000880f1042 0x190432f87c91101)) (q (w 0x135626a87fe8a7f 0x27222a4c4411289 0x1aac2aac7d70aea 0x135440f87ff05b2) (w 0x15ac142836889ab 0xb642aa43698642 0x13540b98171103e 0x1e344a4882689ab)))) (q (q (q (w 0x6041ad849f049a 0xbcc17a84ab145e 0x7a640787ff03d2 0x17407f825915ca) (w 0x3584092811f0fae 0x19ac3ff88210d56 0x2b9224fc4d50002 0x19ac26a849f02e6)) (q (w 0x135651b8b36893f 0x291a24fc49f0fd9 0x9640f4455584d6 0x207c02f805d0fae) (w 0xcc07f87ff1042 0x7a60008125023e 0x32322acc5a10ea9 0x3d40ad4565892e))) (q (q (w 0x13642b245fd810e 0x207c0b787d716fe 0x7a40b68821104a 0x5aa0f4c001093e) (w 0x169c2914565812e 0xd2c2ba465d8a96 0xd9c33c836c8d33 0x136435b86990286)) (q (w 0x208416c88250c82 0x1fb424f800103d2 0x333c11d81c883d3 0x95c10f41c9840e) (w 0x127e3188c2e84af 0x94233cc0371361 0xd3c12846998956 0x110451046dd865e))))) (q (q (q (q (w 0x138c36946fd89f2 0x192c19e8a5f09c7 0x2d0219ec82d066e 0xec42e488c30c66) (w 0x190424b86b30862 0x441083b189b2 0x18c1378cf88e67 0x96436886991a8a)) (q (w 0x320a34cc3750d7e 0x5cc1ba86990406 0x80c45888268407 0x2084320857909ea) (w 0x40407f81250002 0x127a101c173023e 0x311c5898b9509c6 0x197c32586a70b9e))) (q (q (w 0x1ccc4128203105a 0x208432081e1103e 0x7a440785af0002 0x149424b82388407) (w 0x208429281430d6e 0x190419e42398002 0x100c5148368867b 0x19040b686b509ce)) (q (w 0x290224fc0011042 0x24b42f2821f13e2 0x12d457282970c1a 0x127c29a8533082a) (w 0x8e4412833d09ea 0x19042d782030696 0x7a4000866b1042 0x4fe37c813e83d3)))) (q (q (q (w 0x1fb2101c29f0571 0x38c4c541e983d2 0xbec11f82bc8473 0xcf603f84fe847f) (w 0x127e32084e70bd5 0x27b2271c1d90ad5 0x318a27fc633092e 0x208441284d9030a)) (q (w 0xa040e444d98002 0x304c2b584e30b86 0x16b432082d709ce 0xb5e0b983588393) (w 0x1e343eb81a7134d 0x170c1348287104e 0x10542d586050c1a 0x15ac0b985350bca))) (q (q (w 0x13d4273881f0ffe 0x208426c81c90c82 0x19e20e4cb7f0002 0x46423f88bd07f6) (w 0x46627a80c7019a 0x1e5461c85490991 0x48c0808d390eda 0x5cc29a8bb50232)) (q (w 0x15e4000866b103e 0x7a40e484f5019a 0x139c27f86848233 0x19041a588250aea) (w 0x72608c81e9018a 0x17542d583a30b1d 0x194423789010d26 0xec34286290c66)))))) (q (q (q (q (q (w 0x72427a832109ce 0x4640f480c50c82 0x46435a80011042 0x46608087488077) (w 0x28ba01dc03b101d 0x7261ae8359065a 0x7a632f8307093d 0x7a201dc03b1059)) (q (w 0x208401d81e98d4e 0x110423d403b8002 0x35a183c4f9050f 0x1b6a06bc6bb0dc2) (w 0xec3f643fb8302 0x1de4221847a89b3 0x102c1e640d781ae 0x62c29d43df87be))) (q (q (w 0x138e17987a68817 0x69c27fc9a513fd 0x2d1434088530b72 0x1e9c0628a008a93) (w 0xaf22b5c641024e 0x16be0d387a71346 0x7a296c7270a59 0x1a1434386630b96)) (q (w 0xaf41508aae803f 0x127e165849e8b9f 0x17ae32f8b110da6 0x19042738183003d) (w 0x185c4e8401f8642 0xb341b246798872 0x6dc1614365852e 0x1a0c44a8635059a)))) (q (q (q (w 0xc6c14b82cd06ca 0x1a0e1238aa286cb 0x19042b586330a91 0x15ae1b787a48a93) (w 0x1a1c31985b908de 0x3142a482f30d0a 0x1bd22a4c641024e 0x11be320846f018a)) (q (w 0xb2a282c5051729 0xd0c5d546998a42 0x1b8614289f08db7 0x181a37ac02d1029) (w 0x962303cbab0d32 0xa8400c8a2f146e 0x1e9c15e861b053e 0x1a662d081a713fe))) (q (q (w 0x20d2399c01f1001 0x139c2a4473f803e 0x2cea3a4c8050dee 0x1de6235812f0896) (w 0x14cc55784b50cfd 0x20ea33fc00107a6 0x13fa2f5c5eb003e 0x1a1444082f30b72)) (q (w 0x13fe32f81a70c82 0x2c433f8aaf09c5 0x31433c847b146e 0xf4c29984b5024e) (w 0x69c2d086410002 0x126c07787788163 0x3f408b87ef09c7 0x49c062867908f6))))) (q (q (q (q (w 0x5b40d385a10c82 0x13d4058801f09ce 0x3bc44584e28cff 0x7c016881089c7) (w 0x1cfc2f587330cfe 0x19fc3a488528cff 0x138a33fc67f0dea 0x49c062873382fe)) (q (w 0xf643b9473f8c82 0x28dc36081ff0de6 0x19e406680c710c6 0x1cfc06287fb09b2) (w 0x13bc27384ff024e 0x69c156864109e6 0x1cfc3fd41278b42 0x2c40b984e709fe))) (q (q (w 0x19fc3ff85a1024e 0x13fe016880e824f 0xacc63d4127824e 0xace1ae82510ec2) (w 0x1a6233cc0eb09c5 0x1b6406b469986a6 0x333436e897e81af 0x25240f9803501ae)) (q (w 0x69c05881730d32 0x13d400087ff0b42 0x234402e8d188163 0x2c427f40d7951e) (w 0x2c6413867f024e 0x1bdc40285490de9 0x17ba058c0b110a6 0x139c05841278b56)))) (q (q (q (w 0x18cc1be846e8163 0x16c423e446f968a 0x170c320831b063e 0xc9c408447d91ce) (w 0x139c473846f08fa 0x9a4305447d8162 0x13fe29a835d082a 0x15266038bed1039)) (q (w 0x5cc3f588131331 0x170c34985d509fe 0xbcc5a286510c66 0x11bc2a484f511ce) (w 0x11f4273802d0002 0x11bc058402d8162 0xb6273802d0dea 0x21fc08b801909a9))) (q (q (w 0x27fc15e861b0542 0x2b32058c7a7034e 0x14d41e98d4518ca 0xd74138827706b2) (w 0x126c236446f89ea 0x139c0bf867888fb 0x13fe2ca8ad889ab 0x5cc255878304b2)) (q (w 0x11ec07f8921065e 0x60454845498882 0x17be2738a4a8b2b 0x3ac273864109c5) (w 0x19e65738a5089c7 0xb233fc37907dd 0x1e9a34cc52515c6 0x173e0d389ff0b9e))))))) (q (q (q (q (q (q (w 0x2baa36ec05d1a71 0x34e408f812300b2 0x1bde02e89888deb 0x14d239fc3891131) (w 0x5d454b474998ca 0x19ac52885330a5e 0x7523b0c6990002 0x34643e281ed0e36)) (q (w 0x7564c385dd0346 0x7b405c81a911a1 0x7542a385850c3a 0xf41a8834f0162) (w 0x2c6197847b08f2 0x12ac1a6869104e5 0x14cc19785a108de 0x151c4c341a98a6a))) (q (q (w 0xf5c2b081a30c22 0x13520d1c3dd15ce 0x1bd41e341d58c82 0x14dc347841a83db) (w 0xf1c0f6877b1a72 0xd5429741ed8e6a 0x289c058434f8a66 0x129c3fd86930d2e)) (q (w 0x168429a852f02e6 0x172433f43518882 0x5640ae8413079a 0x2a74351815b02be) (w 0x6a43f580f7064e 0x1fec49088df0baa 0xf41c384a10696 0x1054220847908f6)))) (q (q (q (w 0x149401686a706a2 0x14cc25a87ff03aa 0x28fa0acc7610d32 0x7fc2ce8c91002a) (w 0x173c17d84d910c6 0x576000866b055a 0x6043f38277134d 0x2a740cf86a302b6)) (q (w 0x207419380f70696 0xd144f2415b82ba 0x35c30e854702bb 0x248446f85550352) (w 0x56407f815b144e 0x168429984b5094e 0x110423c847b007a 0xb4353876106a2))) (q (q (w 0x1ffc34c81d50a4a 0x248405888de81af 0x5cc3fd8a270cb2 0x1a643b0844101ae) (w 0x1a9c0ea87ff0b42 0x56a058c525005a 0x1fec23f810101fe 0x14d463284b507e6)) (q (w 0x1ffc2d086990a66 0x149401686a703aa 0xc9c58240d78162 0x1cfa0acc4e701ee) (w 0x56426c87f70bae 0x35c0b681730ff6 0x168434c834b0162 0xb435381d50ffe))))) (q (q (q (q (w 0xf443d240b18a4a 0x56429787eb07aa 0x5b40b987fb0346 0xd2c05883c107a6) (w 0x7543ff85a10d32 0x2c6292802d0d4e 0x2b1c0928a871549 0x35e2d081ed00ba)) (q (w 0x67c0d38a431039 0xf541e8856882b3 0x35c0ac86790a6e 0x13cc27787fb02e6) (w 0x19ac35380b109ea 0xd2c292802d0002 0x7543ff85a10d32 0x35e27a87488163))) (q (q (w 0x1772058c0b1104d 0xd040acc69304a6 0xf4670415b8c26 0x11a20afc47908f6) (w 0x6a624d81a381d6 0x10ac0f6c4210799 0x126c27381a28683 0xd4605881a386fa)) (q (w 0x67c56b805d1b11 0x231c30b81011a72 0x1fec23c847f06fa 0x1e543a483f30e22) (w 0x19ac2648a510f16 0xd561e985350002 0xafc09282bd0fd5 0x14c34480c505e6)))) (q (q (q (w 0xee40cf8631196a 0xdf42d888c70ada 0xd542208479070e 0x12d432086a70b86) (w 0x1ffc29a84150a66 0xd440588525005a 0xbcc15e89cc805b 0x32d452a80c501ee)) (q (w 0x231c2b6819f0c62 0x170c273837d0b62 0x13d42a686410cd6 0x1fb2016c0b1005a) (w 0xb41a882bf82e6 0xca40e2402d8d32 0x32d452a80f501ee 0xdf4463856d0c62))) (q (q (w 0x2c432085c309ce 0x2f4a016c02d0b32 0x139c60340b18d6a 0xd5616880be86a3) (w 0xf0632f86a7093d 0xa2a210c6a70bd5 0x14fc10f442b8b6e 0x134422484b3029a)) (q (w 0x16dc165828b079a 0x53632f86a71622 0x1b2a145c68d0841 0x2452210c0cd018e) (w 0x11be27380f7064e 0x7a1b2c6b506c9 0x292400f449f8d6a 0xee200fc66b1076)))))) (q (q (q (q (q (w 0x1fb2264c5b506fa 0x33466044d583aa 0x11ec08f81230886 0x2baa29fc47f071a) (w 0x11ec08f8441019a 0x13fa2cec3d30a66 0x1d2c3a786bf0f02 0x3fc30e829f0662)) (q (w 0x11e4129857f0202 0x129c49088df08f6 0x7c3a48cbb0882 0x429a853307a6) (w 0x203c26a828b0cd6 0x75426c8828803f 0x1b4c0a6401f803e 0x53601686a71622))) (q (q (w 0x11fc20b80370b39 0xa2e29a853f0246 0x11fc00880371561 0x46091811f08f6) (w 0x9a41598d750c11 0x17542bf835d0c3a 0x237c2a48479065e 0x32ec22084a71242)) (q (w 0x20b406b8a270b6e 0xa2c080841507a6 0x78400085350a66 0xa2e26a802d0cd6) (w 0x1dfc6768b2715b1 0xace30e871d151e 0x7c0a6828b101d 0x237c19785dc8517)))) (q (q (q (w 0x1f0c65d84179242 0x53443180d7068a 0x14d429983d30516 0x1354000866b003e) (w 0xf0200fc1d509b2 0xa2e00f814d89da 0xa2c00f84f51059 0x207a145c5ef003f)) (q (w 0xb4320834586ca 0xacc4134365803e 0x245423c832f0afe 0x1104253892111be) (w 0x289c65d80f7064e 0xf4c29a882d01ae 0x4407f8533096a 0x7c156828b06ca))) (q (q (w 0x13543358001005a 0x13d4416814d0567 0x94c0ae414d8566 0x19ac65d892111be) (w 0x14d406b814d0002 0xa2c41683d30a66 0xc94416415d89aa 0x7c414815d09ea)) (q (w 0x2b942c0414d829a 0x8e40068067112a 0x15d43eb84e70bfa 0xb4320866b103e) (w 0x5340b8817302da 0x15e465c406789aa 0x7c033802d08de 0xb440788128829b))))) (q (q (q (q (w 0xb43f688290253 0x57a0aec14d003e 0x9cc3e1815b082e 0x4429a83d30202) (w 0x20b406b84f5176a 0x5341b2815d0516 0x4600f82ad0002 0x7e41b859b1069)) (q (w 0x100a0a6c49f0fdd 0x207c5728cb90b86 0x13620adc0670cd6 0x56c008816d09c6) (w 0x574094814c82bb 0xea094c15b005a 0x56c0948115068a 0x104201dc02d0c82))) (q (q (w 0x10d44cb83bd0092 0x54c3f0849b0102 0x68c3f641298b32 0x5b40b981750252) (w 0x11cc01680670022 0x75426c40678076 0xd543f6406780ce 0xb401d817300ce)) (q (w 0x31436b40118022 0x18c43208cb50d12 0x44412402d833e 0xee30c8d588023) (w 0xf32033c44912f1 0x42094c41f0852 0xe3423f40118762 0x110c649414d8202)))) (q (q (q (w 0x15dc12d820882b7 0x344b3821f008a 0x11631782a9054e 0x57628584910901) (w 0x2eea0d1c175133d 0x189424041d58d72 0x8e6012800c8413 0x8c212dc66908b9)) (q (w 0x8641e484290be2 0xa2e2e381c484e7 0x14ea159c5b91661 0x11e21a2c5070996) (w 0xd5659083f50c2e 0x772158c6210561 0xd962c8858f009e 0x1a1a1d8c0330249))) (q (q (w 0x321a1e0c5cb063e 0x187c10443c98c9a 0x4d608681348413 0x8120aec64d02b9) (w 0xf4e35b84910a1a 0x19a201c6291449 0xb8c23c406789a6 0xbdc65942e39176)) (q (w 0x2b54390441185fe 0x142c50a441796ee 0xcc56844438c9a 0x11be597811f024a) (w 0x52218fc31f1129 0x2fe20a4c663061e 0x1d4a187c603009e 0x16e433d447b8602))))))))) (q (q (q (q (q (q (q (q (w 0x135625c83c6894f 0x117401980151419 0x136608f812508c2 0x48c01a80370b15) (w 0x9bc54b44e398f2 0x25d456a8cf089ff 0x18bc31d84808a7f 0x208c00088208a93)) (q (w 0x185415985708aef 0xbf415e82b9033e 0x4008883e8567 0x125424382388aff) (w 0x8e61cc864f17d6 0x3342243c2fd06ad 0x142c1e4458187ba 0x197c35389d68793))) (q (q (w 0x177617e8b648b3b 0x23a22f5c4df1799 0x357416a45ef87f2 0x32c6af45fd8262) (w 0x18be21f845c8c27 0x351232cc4d71381 0x2c6c2c3466395e2 0x12e458446698b12)) (q (w 0x19fe25f896e8cf3 0x2682348c4cb0a79 0x13e413d4699830a 0x31c26282590882) (w 0x9ee3c980cd01a2 0x247a219c4331341 0x962351c493021a 0x54235bc0c9019e)))) (q (q (q (w 0xc0c60c46d78112 0x16b431886650cce 0xc0e3568b950bc2 0x2c6237ac0c70d7d) (w 0x27fa388c5471ab2 0x19f4162471d931e 0x23a233ec6430c6a 0x134c1e6473f8e22)) (q (w 0xf323a7c4e50e93 0x192458647538996 0x22641278d008ec3 0xd72127c5470b16) (w 0x14ca2c5c22f044e 0x112c3b047799aaa 0x159e30885668ec3 0x102413c46118cea))) (q (q (w 0x1b1c12c872b0202 0xd741ac82490e4a 0x14cc1fa841a8eff 0x3ac42347818a6e) (w 0x140c5ff47858ff6 0x1e2e269846a8a07 0x350a3c6c36f03fd 0x1ab456f479389b6)) (q (w 0x12fc02885368f33 0x101e2e684068f3f 0x25fa073c0e7025d 0x175445d47a18a52) (w 0x1e9e28f80a88f4b 0xc3418e85e512b5 0x2714142830c863b 0x7ea2f2c9550306))))) (q (q (q (q (w 0x13e2c78591009e 0x7ee45d89d308f1 0x2d223d3c64d0f4d 0x27c415247c18852) (w 0x171462742a5850a 0xeb61d684688f93 0x1a123e5c5c7189d 0x2e5c31986890be6)) (q (w 0xf32342c6250c6e 0x14741e647d1928e 0x1ad415247d58a2e 0x1f860868934854b) (w 0xf323f4c0771675 0x19345594097812e 0x10d42db8bc08fd7 0x179c28d87ea8feb))) (q (q (w 0x5660ac86968a37 0xb7c33980851175 0x5cc329886f110e 0x1bc1cb84c8810b) (w 0x15a611485688993 0x14ca3f5cd590d29 0xbfc1984085810a 0x22ec1298c0511d2)) (q (w 0x1cec3a886530d2e 0x1ff635c86588663 0x12ca400c4d312ed 0xd6a015c4670056) (w 0xc344b44805844a 0x2bda141c2831436 0x1a9c58848078d5e 0xe7e089839e901b)))) (q (q (q (w 0x225a37ac0cd0de9 0xfcc1aa4811821a 0xbb4119825686ab 0x301412989608467) (w 0x13e446f886f02b2 0x185c18442578ca6 0x2d8a184c47f08f2 0xfce2d386470a96)) (q (w 0x2d8a228c4510c79 0x3cc017463d8c8e 0xfbe01383ee805f 0x92c1ff84a31271) (w 0xf741ab86970d2a 0xbf444386531662 0x19141be87ca8d2f 0x204e0c583448f97))) (q (q (w 0x23a240ac37917f9 0xd6433d824907aa 0x205e5bb8ad506ba 0x19d203dc2df00f5) (w 0x206617f8357044e 0x206e43782531175 0x104c023825f03b9 0x1abc36d40478b26)) (q (w 0x1b6e32488ec84bf 0x10ca0a4c33b0291 0x16c43e0418f831e 0x10ce22488008677) (w 0xa0a178c6b505e1 0x31c0e641998332 0xa0e35a8368839b 0x32f21b4c4950bf9)))))) (q (q (q (q (q (w 0x166c27144ff89fe 0x21842cd885c89c7 0x1f06000882a8bfb 0x344400cd3d0565) (w 0x200240ec0050b32 0x2fda400c0050b32 0x11642cb85a90b72 0x20aa22cc2fd06de)) (q (w 0x305c1c5845b0e7a 0x42c69c843b0002 0x168c3d187af019e 0x142bc854d03c2) (w 0xdbc47c826706de 0x192c027438b84ce 0xb443fd85e10f32 0xdbc5ea82c6809f))) (q (q (w 0xb241798d048f5f 0x13c3fc88f9018a 0x16e41c587af05a2 0x1bbc396836f008a) (w 0x191c0de82670c7a 0x10c400285990002 0x31408140458a96 0xe1c1b788f9182e)) (q (w 0x1fb4027c6cf016a 0xc0c5c889848207 0x1e640fa8bf885a3 0x2074095881e83eb) (w 0x7dc40780011056 0xb8a095c103008a 0x20ac361873d09f6 0x10ec000880f01a2)))) (q (q (q (w 0x1e8c171c0050b32 0x142a681e10b46 0x7d4095882d0af2 0x10c40028599033e) (w 0x20b2095c103008a 0x152c002859905a2 0x11e20fac12b04da 0x12846a4873709f6)) (q (w 0xe5441583cd0ca6 0xb4621d8001070e 0xa5c4dd81fd10e9 0x23e440f836f0d72) (w 0x10c4000882b103a 0x203c16881d901a2 0x4ac13681f5008a 0x7842d187ab0206))) (q (q (w 0x4ae2bc80050a9a 0x23e46a4801b06ed 0x4ac171882b0ca6 0x1e8c000880f01a2) (w 0x7842d187ab0eb2 0x1142bc80050a9a 0x9b2022c1f50206 0x1172095c5c507de)) (q (w 0xb9a0fac45b0e2e 0x13b40c2853b093a 0x35242bc843102be 0x12ec25a88f90ca6) (w 0x313a0fec43b08b6 0x57c30f8cfd0b72 0x15e4002859903f6 0x7ee21d8d910a96))))) (q (q (q (q (w 0x187c19c828b189d 0x1c9c11281ea8517 0x164417082450396 0x16e42f98d0506ca) (w 0x23246a2881e8397 0x71411082310baa 0x187414581cb0ae2 0x6c00a8aab0b46)) (q (w 0x12d43d48771001e 0xf1c3b9873b1282 0x13b427c81f50e6a 0x16640fe836f03f6) (w 0x15e42a68431000a 0x194c6a480450a96 0x752007c43b1b22 0x13b427c81f5096a))) (q (q (w 0x12ec4c141cb8876 0x3c0e5815f03f6 0x10ec3298d491b22 0x20ac2bc854d0862) (w 0xe54023400f8002 0x10c42f18511008f 0x7f61bd87c883f7 0x73e2678507039d)) (q (w 0x250447c42318862 0x23a145c0030166 0xa2c38f82e905c2 0x1cec3b887bd0c3a) (w 0x207c3b987390e6e 0x35246c884a10af2 0x102a047c43b0ca6 0x72c04742d1893a)))) (q (q (q (w 0x15e421884a102be 0x10ec6c886531a92 0xf342f18046811f 0x142cc815f09da) (w 0x194c6a485790862 0x95a023c43b1b22 0x11c50e8cfd045e 0x7f43e08d91011e)) (q (w 0x10ec00782ad0c8e 0x3e02285790a9a 0x287467e8b1f14f1 0x11e21d83c30976) (w 0x142cc81fb0799 0x137c095408f808a 0x23c1bd81fd0c8e 0x1412022c0450862))) (q (q (w 0x20b4047c6ad0cca 0x7d2007c00f008a 0xb42022cd491b22 0x7d423c84b509da) (w 0x1ffc3678d91070e 0x20a4329859f1a92 0x400287ed1056 0x3c2a684310876)) (q (w 0xb744de412b8942 0x98c46488190692 0x194c0b381650656 0x187414582e882cb) (w 0x305c2be857b1192 0x207c40e816501fa 0x141c0c2814503aa 0x20a42a68431000a))))))) (q (q (q (q (q (q (w 0x128421d8d910e76 0x20ac26786531a92 0x3c416812b0002 0x4ac35682308257) (w 0x167c4fa87f68257 0x7ee25a82d082cb 0x1cd44de84111b61 0x20e39d80830bb2)) (q (w 0x207a09ec13d1175 0xa5c173880f1002 0x20b2118c26d037a 0x36441642578d5a) (w 0x142cc833b0256 0x238c35040d984ae 0x1f5c2f3850f02de 0x4ac416881f079a))) (q (q (w 0xf34287842a84c7 0xa6411882630ff6 0x4ac06c8269052e 0x3663ff82570f82) (w 0x2c9a118c2990679 0x20c385425785fe 0xf3411887d704ae 0x203c0c281bd04da)) (q (w 0x36440958431103a 0x153402386531a92 0x2ba041c7c10876 0x1ae414b81cb0f4a) (w 0x20c41442318862 0x3c3ff8231103e 0x36443298d490a9a 0x3643f6843b0f82)))) (q (q (q (w 0x3662cf88288107 0x20e00780050106 0x116c1e684b511f5 0x2d2c3bb836f06f6) (w 0x11e409e83870d9e 0x1f04095800f0876 0x8c60028083093a 0x13b4041843103f5)) (q (w 0x194c493877683f7 0xe841f881f51942 0x2d45a58c0300da 0x8c40fd845b06de) (w 0x166421d8473008e 0x1f04007854d0862 0x2d60028083093a 0x112027c04f0105))) (q (q (w 0x59435687770ca6 0x10ec00284ed03f6 0x13c4048083022a 0x1534023800f016a) (w 0xfc40af400f8f82 0xdec22d83cd0986 0x11e41c38b4b06de 0x153421d8047001e)) (q (w 0x2d404187c10256 0x1da2027c789001f 0x166447c812106de 0x20e60b8387000a) (w 0x33f4023855b14f1 0x3512023c0050976 0x194c34b8b310b7a 0x4ae5ad81f4816b))))) (q (q (q (q (w 0x13b40c5853b096a 0x194c6c88d4902be 0x10c421d8005008e 0x59624e804f0af2) (w 0x62e42e85a11015 0xfa41c38b430a71 0x1ab44a88605070a 0x62c0b286ff0bc2)) (q (w 0x114c08186f1093a 0x142cc843b0002 0x40e027800f0862 0x17340cd831d1535) (w 0x232441541658c1e 0x174a0cdc2350656 0x3c000819b02ca 0x10c400285990c1e))) (q (q (w 0x2bc2ea8183009e 0x2d6a057c6b9052e 0x13b40e581d5096a 0x194c6c88d4902be) (w 0x14057818b008e 0x3c218843b0002 0x1c8a057c04f0af2 0x194c6828b3105ee)) (q (w 0x8ac68d8d7e82cb 0x59433885bf044e 0x1dc43d8861d0516 0x20d439e87350e76) (w 0x36443298d490256 0x4ae002843b008e 0x35fc05980b90105 0xd6c0b6808c8107)))) (q (q (q (w 0x104466b8031048a 0x2324062810b05e6 0x1ef46a288f90c22 0x1cec2a885530a9e) (w 0x15e430e83c70e6e 0x2d6c25a88731b22 0x194c2ab80050876 0x20c66b88c8811b)) (q (w 0x1cec3de80b51a8a 0x10ec6c880470e6e 0x234329855710e6 0x21cc2bc8d9102be) (w 0x10c440f843b008e 0x20ac0578103009e 0x4ac42e40838002 0x3c00080af0106))) (q (q (w 0x3e081804f0af2 0x18c44a982550b21 0x144c5ca40838c96 0x178435687990106) (w 0x13c21880050b32 0x20b2046c00f105a 0x1ab44a7400f801e 0x13c046800f0bc2)) (q (w 0x3e00285990862 0x1f141e384f902b1 0x128c33b404f9412 0x4420408d8caa) (w 0x20bc0078830815f 0x169c1c085728167 0x2e607688a6816b 0x2254186808902ad)))))) (q (q (q (q (q (w 0x38c5ec40ed867e 0x400888428207 0x814286812b909a 0x1244095415f8d66) (w 0xfe46c6415f82be 0xfdc1fa88ba82cb 0x14640bf87628317 0x72e28386908337)) (q (w 0x300a073c07701cd 0x136c5c541d587ca 0x7ee2f58a5c83eb 0x8160a284cf0965) (w 0x1f82118c1710fc9 0x1abc56f4235892a 0x9562698c52848b 0x98e22484cb113d))) (q (q (w 0x492145c129076d 0x2c2a168c11f0dba 0x3ac09b42dd84e2 0x9041f685d2826f) (w 0x16f46768d048483 0xb9e27a881a85c7 0x29aa174c51f0d35 0x188434d430382e6)) (q (w 0xe6c03e80c0863b 0x8c291407d8906 0x33f2060c6371736 0xcf63dc83c70b7e) (w 0x194c4a5807b0ced 0xd26044899080f7 0x18cc21c8b430d49 0x1f624a807c86cb)))) (q (q (q (w 0x1e4a1c2c6270d11 0x125c0fa438b830a 0xe8640b853683eb 0x130429783d50ce5) (w 0xa6c21a89de87cb 0xfbe279852e87db 0x2b4055808b012d 0x25e289838a8117)) (q (w 0x26fa055c49103f5 0x8cc30540ad859e 0x143c2f384230d42 0x275c26684dd079a) (w 0x29632f80a50b86 0x203a056c0ad101d 0xf5c4b141fb8636 0x2be00880ae8467))) (q (q (w 0x1baa18dc0d11899 0x31ba1c5c6270c42 0xd7c44a833f0b8e 0x8162838204867f) (w 0x199428a8147117d 0xd7e17c8a80828f 0x1c721fbc4db0a79 0xf6458e43f9896a)) (q (w 0x19c42b584688817 0x14545ff4411896a 0x135c46d442b8c9a 0x128e24e80f108d3) (w 0x11ba259c3970769 0x33543a044bb95b6 0xfa42e944cb878e 0xa46148840687d3))))) (q (q (q (q (w 0x2fda203c0d10d85 0x125c23444cd86de 0x2134007884288d3 0x8cc21e842489af) (w 0xc84549443d88c2 0x141611582bc89bf 0x2752283c3011a0a 0x60c1428b03061a)) (q (w 0xc360268c4c850b 0xf5420d8c8b0b7d 0x6fe0df80b887ab 0x2122287c4b518a5) (w 0x2bc42545118afe 0x14562608d08815f 0x1fb229cc3f10799 0xbd4345453b9a06))) (q (q (w 0x155425581c88a9f 0x114622883cc8393 0x1042255c6151661 0x69c5058755018a) (w 0x12ae25582b88823 0x203a1fcc3f90b5d 0x10c40ea401d803a 0x1546681801c83ab)) (q (w 0x154e0008c4d1055 0xef2143c4ef050d 0xf7e1dd859307be 0x1e2a2b5c10d14f9) (w 0x250c598457b8892 0x2541a381688afb 0x287c19186d6812b 0x5a60708141012a)))) (q (q (q (w 0x2540a88089143d 0xd1e61580248113 0x106020804b07bd 0x17c2025c2ab08a1) (w 0x5c43ec87f504fe 0x10ec5fd427f82da 0xabe1bf82ae87bf 0x11aa228c4e71715)) (q (w 0x198426886410056 0xc6618c880e8057 0x255a235c10d1749 0x15fe34d860b0ca2) (w 0x203a2c8c0eb1265 0x14842b245a3940a 0x16be3108c5c8acb 0x15ae1c984950ad5))) (q (q (w 0xd9a2e6c5ab17c9 0x1f421b3c36b0dc2 0x157c230436b98ea 0xa6e14d85948ba7) (w 0x186430b83eb12f9 0x3dc40743eb81a2 0x17a45ed869c81ef 0x85e28f82168b2b)) (q (w 0x29f2074c0e9101d 0x178e60083cd14ba 0x14ca154c2a9101d 0x1ad41e045eb8972) (w 0xb3e167880e8783 0x1b422c2c5851289 0x88c1fe413f827e 0xbec2c5835d1662)))))))) (q (q (q (q (q (q (q (w 0x26340b080ec8447 0x2bba076c895051e 0x6dc407428f821e 0xb0e161880e836f) (w 0x203a163c2c7101d 0xb1440743fd90d6 0xc5e18b880e858b 0x203a078c0f1101d)) (q (w 0xb0440742c98592 0x3ee15680fa8583 0x203a079c0f3101d 0x37440740e181c2) (w 0x396072880e81bb 0x203a2c5c643101d 0x191c40745f18c92 0xb36166880e8c17))) (q (q (w 0x203a0ddc1bb101d 0xc4440742a7854e 0x6f60de880e8623 0x203a0e0c1c1101d) (w 0xab416c41c38386 0xb5615682d485b3 0x203a0e2c2ad0389 0xc8c4074327864e)) (q (w 0x18464bd880e8647 0x203a189c313101d 0x26e440740c38186 0x18ce529880e8c4f) (w 0x203a132c265101d 0x2dcc4074643962a 0x19265f7880e8c8f 0x203a330c2ad1735)))) (q (q (q (w 0xa4c4074691911a 0x26e04d880e8527 0x203a2c6c2ad0b19 0x794407430b8616) (w 0x99e133880e83cb 0x203a34bca1f101d 0x6d440742eb85d6 0x5f60be880e836b)) (q (w 0x203a350ca23101d 0xab437640bf817e 0xc96192880e8d87 0x203a367c6ef101d) (w 0x3154407417982f2 0x1b5e453880e8da3 0x203a1b4c2ad06d1 0x1d84407467d8cfa))) (q (q (w 0x1b6e36d880e8dbb 0x203a013c2ad004d 0x18f4407402f805e 0x98e131880e8c7b) (w 0x203a060c2ad0181 0x6fc40740b98172 0xab6251880e837f 0x203a1f9c3f3101d)) (q (w 0x224407416982d2 0x128e52b880e8113 0xdce1b989251905 0x1b8622f861b12f9) (w 0x2d2375c0150026 0x169c36180b58a96 0xaf2108c2110a96 0x692172c0d305ca))))) (q (q (q (q (w 0x26bc34b41a5819a 0x124455445a78646 0xa9c18882c88d87 0x22404a83228623) (w 0x111c24788788113 0x1bb65c58cb6812b 0x32aa246c4310919 0x12e421246ef830a)) (q (w 0x19dc33a8d130982 0x7ec17846f18ca6 0x15de00885768dff 0x1234411470b88e6) (w 0x1c2e385882a8e2f 0xda238fc44d0409 0x1cb6086872382fe 0x17161bd85c519c5))) (q (q (w 0x1b424a810f025d 0xc143a387b88e73 0xf742df473d8b82 0xbf433b8b310b7f) (w 0x1d1e51d88e88cef 0x16d62da81bd0ae1 0xf0e1e18b1d19f9 0x1d862d88129077d)) (q (w 0x1ad41b3831f1389 0xbf422c8c28863f 0x8da1b3c4bf12be 0xaa416242378552) (w 0x1d8e445812c88b3 0x16fa3b4c00d00da 0x84c4c08d3b034e 0x1f7420a8c3c8b7f)))) (q (q (q (w 0x18362db87f50c1a 0x11f20c8c1910da1 0x16c41df447d81d6 0xdf406f87e90936) (w 0x11241f086e881bf 0x11f41be81a901be 0xa414b81c481bf 0x16c4136833b0522)) (q (w 0x84060846c8353 0x6a2010c37d00f2 0x2f1c1e640c18d5e 0x198400685c500de) (w 0xe0c08186370892 0x16c41be864508ce 0x3420f84c88207 0xdf422583cd0cc2))) (q (q (w 0x107c25941a98b62 0x32dc2364291879a 0x139426982910352 0xe0e1be85b10206) (w 0x134c1c180210ec1 0x862d8837d0206 0x18dc14886cf0019 0x3dc499846d0af6)) (q (w 0x8436e85b10c8a 0x34343f3402186fa 0x5c43ee83cd00ce 0x19c68687fa8207) (w 0x40e08187f1079a 0xf3422480f704a9 0x37c081853684ab 0xcc43dd4103891e)))))) (q (q (q (q (q (w 0x194c68982e70a0e 0x19c62987e7018a 0x53425084490982 0x1f743f183cd0fca) (w 0x12d412a852902e2 0xcc43784291891e 0x1fec3298d130a0e 0x112462980c500ce)) (q (w 0xf343fb84c10972 0x14a412a82910ff2 0x12d406f854d0ffe 0x10d4214841f0206) (w 0x1fea148c021082a 0xf3429a84f500ce 0x13d43f343838fe2 0x19c4c986ab0fba))) (q (q (w 0x112462980c50a6a 0x40c1488383096a 0x1054214841f086a 0xf3406f8021091e) (w 0x314a081c41f0852 0x17c2688171152a 0x200c1e687dd0c6e 0x170c008856d0fe2)) (q (w 0x37c1be86450206 0x10d4010848f0b62 0x712081c41f0852 0x12d462982550052) (w 0x20ac2c7862d1296 0x20b42dc85c30bea 0x19743018c4f0f96 0xdf432281030a96)))) (q (q (q (w 0xe9c20f84290b62 0xdb440f40298042 0x194c6828b3105e6 0x95627a88228207) (w 0x20ac081816d0a6a 0x17d42ff859303ee 0x20b42dc85c30c02 0x99c32e8603189e)) (q (w 0x123c2d8837d0c8a 0xa401083a7082a 0x13d433788308207 0xdb413f87ee84cf) (w 0x1054133853502da 0x17fc300868d083e 0x341417986531662 0x364419842678b72))) (q (q (w 0xaec30d82550c1a 0x314c0628267116e 0x2cc425a84c10972 0x78406f894b1a0a) (w 0x67c010848f0206 0x16e43298029037a 0x9562ff85f50c02 0x3143f185070a29)) (q (w 0x12d429a8cb502e2 0x99e68684f51896 0x1f740b889090865 0x99e318898104ce) (w 0x145465a80c50a0d 0x1fdc6868c4b09a6 0xf344c082670fe2 0x37c32282550ada))))) (q (q (q (q (w 0x10d420a848f0b62 0x40c1be841f0852 0xa40de819f0042 0x95603383cc8207) (w 0x99e2d480c50a1d 0x20b420f842904a9 0x99c15e41038206 0x53e0a787ec84cf)) (q (w 0x14d213fc4ed0865 0x18c41e6827f029e 0x16c406f81030a46 0x107c2148435082a) (w 0x53e11887f88207 0x443f881710fb9 0xb42b6414f829e 0x19142e188c70b6a))) (q (q (w 0x2192016c5b106fa 0x213c1e684f500ce 0x14dc29a84b5005a 0xa420f8429082a) (w 0x123c21a8103029e 0xf32014c0df0042 0xa4412402d8892 0x125c214841f005a)) (q (w 0x125c41240298042 0x1abc19d41038042 0xbf4133414f852e 0x265404c821e8463) (w 0x2662f385210826 0x7062e381c10ae1 0x1484133c62b14e9 0x6a622481a884ff)))) (q (q (q (w 0x208a148c4a70ae1 0x16e430485d51896 0x20b441582971296 0xa4010848f0b62) (w 0x2fc43a4433b8206 0x16c419d86af029e 0x2c20a7c297096a 0xa42d8814f0b86)) (q (w 0x20ac118881e8163 0x16c42b8819f029f 0x2c4273837d08c6 0x165c40f42318042) (w 0x139c11885b91056 0x1a92058c4b50162 0x1b4c38c83cd0bce 0x20ac4a5882d09a6))) (q (q (w 0x18c42dc85c7096a 0x9b446385230ae2 0x8c62d8837d0672 0x13d432983e50661) (w 0xfc409c882d0dfa 0xf3417981510d5e 0x134c2d481830bca 0x44415814f09ca)) (q (w 0x67c013882305b2 0x123c06f80b10462 0x119423184b50206 0x21441540278042) (w 0x1fb4416801109ea 0x40c24780df1046 0x2c60138021096a 0xb2416281bd05b5))))))) (q (q (q (q (q (w 0x13bc185881705e6 0x14cc29b84ed09e6 0x1fb440f81730e32 0x53e16586968273) (w 0x1abc1be85b10382 0x54427286d282a3 0x208c1a8882b0272 0x40c25a8465091e)) (q (w 0x70432280df0042 0x2c41be85b1004e 0x7bc2c28c4a804f 0x2642cf8053105a) (w 0xe5c3ff88290772 0x340cf81bd0dce 0x18b421c844b005a 0x314c29185c50d9e))) (q (q (w 0x19140e080f7196a 0x9c01485b106fa 0x123c41180111056 0xd92058c1030042) (w 0x103c4a2882d0e32 0x171c01183b9070e 0x18b421c802d0352 0x314c291856d0b8a)) (q (w 0x16c41be8645196a 0x123c41180270052 0x8e05881030042 0x12c40b580c10da5) (w 0x6e41dc88950092 0x4943ff80fd00a6 0x1f5c0b886ab023e 0x3440f818307da)))) (q (q (q (w 0x31407a80e30566 0x4441580b10046 0x37c1be88230fda 0x8424b848f0b62) (w 0x1082010c1030052 0x2e62011c2d10232 0x2e1402740278d5a 0xa4c04380a68053)) (q (w 0x89c39487468093 0x4741ae84c10972 0xbf44438b3102e6 0x13c42f5404f8ca6) (w 0xfe01f8cc4814f 0x2c6359850d1711 0x1f628f810d00f9 0x30624a810d0bc5))) (q (q (w 0x101a081c6650e3d 0x1b8209cc0d10e06 0x15b42b7836f033e 0x20141ac415181a2) (w 0x2a241238d508353 0x89e21886988373 0x2502118c615186d 0x116c22e83d1019e)) (q (w 0x11841e884d8848f 0x30c39c800c8567 0x5fc24a80e701d2 0x259416442d1821a) (w 0x165c2fc8c288617 0xc52198c4bf05fa 0x10a42e4890f0b2a 0x177c3344339879a))))) (q (q (q (w 0xf3219dc7650f7a 0x146c3538315121e 0x2c218ac94717ea 0x34c1b940b189c2) (w 0xd96117856886a3 0x24321b6c67108c1 0x44423437389ba 0xdf61e988510002)) (q (w 0xe0e37b82590391 0x62c2eb84fb0809 0xe1e3ca84c48317 0x21421cbcb071041) (w 0x20b21d3c8470002 0x208a1dfc82b1296 0xfb641083d1801e 0xe640ae43f1904a))) (w 0x1016642838282bb 0xe082800300c5 0x107c20f0ffd 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,688374454119786135678038908934),(2,6980034645),(3,722987208043732520057752944644),(7,15100207189),(8,16980287575),(14,8412152194057900466201),(15,1035953271506542656),(16,1876181),(17,15089828494601804316697),(18,1044953874766020741),(19,140202833731774),(20,2576118585728790972419823855157294),(21,76472749431401102286930054),(22,117112150016204),(23,7231862344207974834228),(28,14508290530588405591506951),(29,468430990323638319),(31,2619698892536864374823),(32,70126220915314025257164935),(34,2576175541549510750351607013744722),(35,68725584355413),(36,9408771810685399113780),(37,74357940935334443680751763),(38,4685909891720541315093),(39,4686035998006323879961),(40,68725181653069),(48,68726724984883),(51,17114554581),(61,38388006873149258003284014),(62,140202162200721),(65,77078282337941882249027756),(66,38388006895683750760710169),(68,77077212075461949636354100),(69,8043717261627619418248),(70,68725852823612),(71,140203236532443),(72,1216014784571498502),(74,140202162692303),(75,140202833780944),(76,9408947477463306911916),(77,8117526774614909304884),(78,140203236270257),(79,9076843046387410395302),(82,1153061709319807201),(83,572025878663094304),(84,140204243140801),(85,8302034752147771941024),(86,1148524018590228532),(87,139103523487844),(88,16980386007),(89,1013427578131185728),(90,1099005318040682629),(91,247613700556247612757293187076),(92,7121289979352054800436),(95,139102516609076),(96,135254360293529),(97,14429610036),(106,288265014660677676),(107,572010484829118496),(108,15435898921),(110,84122639949876),(111,15369674905),(112,10000425012),(114,117107988783156),(115,972865490711134341),(116,10268876852),(118,8117504247270386958481),(119,120960574496901),(120,117108257234996),(121,10000310324),(123,14295408692),(124,1148538315932745878),(125,7822104116319625445429),(129,140202833830103),(133,1842018978516606982),(140,391835709717291015),(141,38386973832974677137629204),(142,572024227247915055),(147,140752992198832),(148,1786065),(149,139103657705574),(154,7969961814928219381896),(155,7969952807728964640904),(156,4612176957519572533273),(158,38388006931717495716503634),(159,145691330953243),(161,12953329760),(163,9408830389920846110852),(164,1139516821147631763),(166,463922444504342535),(167,1153061707238965300),(168,604186074354943536038498705433),(169,1035953268822188056),(172,13503588686185123004494),(173,51682885181459),(174,1148544913673740498),(175,139103657795686),(177,387322213545590788),(178,69827377619015),(180,9408839364679943987252),(188,9445872497402972569652),(189,69827377356839),(190,1139511871801598004),(197,4686036001306335371334),(198,7121298999747664085137),(199,123709823836305),(200,123708011642932),(204,990898032773046412),(205,1148538314254655638),(209,436884902009708561),(210,238718270792998917),(212,35738289020960),(216,722988418740655753939327975428),(218,828757999954894900),(219,95119098552372),(220,4685968447862754123823),(221,92919806599220),(222,125905424130100),(223,7121289984299857125428),(224,1044961020786090036),(225,125905155432500),(226,774711505958502453),(228,14905541204447678767136),(229,9445746396066469290144),(230,29139474259987),(231,140752589643984),(232,27203967239144241109311494),(234,77379812758015145183281288),(239,126455716831366),(241,382845004546236437),(242,1148557008100360244),(243,105015239254048),(244,140204712976597),(246,119860794851473),(248,314473645979557527896218501152),(250,15101239429),(253,139101174472756),(254,134155922612429),(255,463926291520200745),(257,32989308690452),(258,137454054760658),(260,1103503968993730758),(263,8560118009300698333224),(264,76473561142190686720000053),(267,1153061708849930412),(273,562985691106353184),(275,15101296855),(280,563017579560869933),(281,68727664648261),(282,118207768854673),(283,959349193935314996),(284,70126220901799928511389849),(286,127008694296791),(287,292763115857379348),(288,138554371768461),(289,9334899274795613192337),(290,9408884439712974512304),(291,247615816471723975772302065689),(295,311992325771709995265305296940),(296,30527775292244086690578438),(298,140202028417228),(299,562985690569318417),(300,222652312633348),(301,414377898989232148),(303,17114456257),(304,74357498236005667501834374),(305,1013430326977044532),(306,140204712845364),(307,1148548762098712766),(310,15369609380),(313,9371990951015598104741),(317,8214690355266556165292223898001429),(319,1148548762098589886),(321,9335151500565344141472),(322,120959232516244),(323,53332421566486),(325,981903479311728776),(327,1040449725718012039),(328,70126147029229946415054908),(329,140199611998260),(333,114362162495633),(334,633901773380113490954656653488),(337,139103322218702),(338,139103590424753),(339,12550823988),(340,12013690932),(342,1013427027905290292),(343,574473699433001616000639090821),(344,134702926627003),(345,27808430162463454560198676),(351,83569393803297),(352,846777896022474804),(353,9002857885867223318580),(354,9002857885867223187508),(355,9002839868169239298100),(356,9002857882567748780084),(357,140754602934447),(358,106115288604724),(359,106115288473652),(360,14429659188),(361,15503843494),(362,105565532782645),(363,436884902144081945),(364,101716101103669),(366,562985690569449504),(369,4686036001857030864941),(370,46733271146501),(371,572025878663061551),(372,9445881521099734106327),(373,1112492474402766900),(376,139103590424764),(385,4612122914325856264217),(387,69825095983126),(388,88859885128365020432351272),(389,604171565252566992884712636468),(390,4686035998007800537113),(391,140203236565127),(392,1098981124422664244),(393,139100905914420),(394,17114833111),(395,106115557072948),(396,12953559092),(397,4612122915425703338009),(398,9445881518900643741918),(399,139101174431904),(401,12685000756),(402,140204712976436),(403,16980090932),(408,4612140935321771057205),(409,174830805057599),(410,4648867771589668995111),(411,12953575550),(412,77380661434362020241293518),(413,970583075800442688314964295726),(414,123315045737117300424278060),(415,633902075463985433723507564729),(416,14631444625),(418,8302021240249244057760),(419,8560302679978654875781),(420,936843840987472014),(423,101553347939368098071150657),(424,55531041890309),(426,468430991934496847),(431,68725651234869),(434,468429891147636781),(435,70126146709437536547643445),(436,64986847074670685694623797),(437,139102651007169),(438,4612176957520579371028),(441,1153060607928934588),(442,454899300049461268),(446,1144053408674095230),(449,314456416978594864540265103366),(450,9335178530961013309619),(451,15052975560844552863820),(453,9445836453763620503712),(459,138552692973661),(463,9076798001593970188423),(464,309514329667076999896604573728),(467,1144053407936053374),(470,8117540287063730061449),(471,860240859504181273),(472,144128933514870791),(479,139654889046108),(480,139102986444973),(481,37782621621646203585658884),(483,224306412503116),(484,1148557009174143191),(487,14905541204448148553760),(488,15101247573),(489,139103322169537),(490,4021840612566875078672),(493,3837386691973973352455),(495,563003285574426692),(498,563017030140936269),(500,1135037413527888044),(501,454917993894682649),(502,15101247700),(503,436899747228942415),(504,14363033696),(505,127008962355252),(507,9445746397715736731808),(508,534854476883333206077973372969),(509,1139531663681945745),(510,101166680678452),(512,139102718173331),(513,1130522268155822230),(514,21103604058719614348968641140684431378),(515,414377898519330841),(516,144128933447737351),(517,490947339595644932),(520,4381527874628413211676686955225129),(523,14610384306913283522592),(524,563003284902903825),(526,1013430876934627488),(528,1842001386330562566),(530,4021840617514677665836),(531,31133160660864922755940356),(533,1148538315999994006),(535,923334691372802184),(539,563005484933021741),(542,20771662158012111122200733704765407252),(545,1148557008301646014),(546,3099287204209620992004),(552,139102718173317),(554,1148557009711014095),(556,9002857885865209913396),(564,123709353992340),(565,7969961819877632319636),(567,30528771529027800646492180),(568,9261364524272049627284),(573,562979093835259945),(577,999917878962077846),(579,562985691710398512),(580,140202229817479),(582,15101255893),(591,16980287681),(593,9003002018649834405940),(596,52232909922324),(597,4612172442925298786324),(599,140204712845502),(605,30528956027997583424299028),(613,1010278759292085874705953980433),(614,1062977070776754213),(618,15053106167432971141196),(619,1035951623716372582),(623,1153060605781328017),(625,3800484196624749502471),(628,30225285519868054475153412),(639,27203819665191654117556273),(640,4021840617514879008812),(641,9076811514592278274198),(642,490925348289355796),(643,572025875709927444),(644,9445746394417134690464),(648,139103255052384),(650,314474553005990655443782287404),(653,140204712845519),(661,684600475848933441),(662,4095636594410358423596),(664,722987208486467894123423760388),(668,14631403599),(669,5608373201693143736373),(671,2535529008627654552108231844962350),(673,140752589594817),(676,999917878962077875),(679,382841706414252057),(680,564538440425052069116923682841),(681,53332153114644),(682,571992889958408224),(683,563017030409134125),(684,486444288650321940),(686,3874271165776117669908),(690,9408771827179080302737),(691,554002134573023268),(693,14430101657),(696,1062977070777794724),(698,16980090944),(699,16980295767),(701,1098998720098902164),(702,37782916828106973918961700),(703,5192928282312582728862953171296348),(704,4021822604766240997454),(705,15089828479207433445385),(709,16980549684),(710,8264825944947502260245),(712,118761551667353),(713,1071984270166769830),(714,77380661420849021664755887),(715,563009333223759925),(718,140204712960188),(721,9002857885867223064628),(723,77077138351539348116217908),(724,563000534983155748),(727,1130524467044843668),(735,13429792686745225437225),(738,134155788370125),(742,130857387614374),(743,257522056647699677509469937670),(744,4575080795294830805029),(745,4021845122214286106644),(750,4686035998007666155573),(754,17181450424),(757,563003286044237856),(759,28715308972093318854197292),(760,16443416628),(763,9335151509363718848605),(766,1135033565236396137),(769,140203236565190),(771,140754602811564),(773,16443547700),(776,9002839868169843277876),(777,1787975784867209222),(787,73752887558569537844871220),(791,50583239294995),(793,140204712501300),(798,1044961022799355956),(801,959367887646474292),(803,10000318516),(804,140204712960052),(812,9445746394417000456352),(817,38386973868998526354579500),(822,30225949706237499448532996),(827,110016861820443816769265708),(828,68726725288027),(830,9482766002593492795444),(831,563009333559468052),(833,2361444477154198085648),(834,76473118420327971163889852),(835,1153060608667254972),(837,382838957635182617),(839,436871705521209361),(840,118211795263540),(843,140199410892852),(848,81922609938484),(849,123709488152729),(853,436871705521192977),(859,1824004580007124998),(861,213856219611140),(862,572010484829167686),(863,216055242866692),(864,218254266122244),(865,8560329705424642769032),(866,213858904293420),(867,216057927548972),(868,3318039),(869,224851335888900),(870,31435797989182994966487072),(871,1044961022799028276),(873,17114587340),(874,3318025),(875,7121289979352054923316),(876,468400752277233669),(877,959370087072161844),(879,3350799),(881,68725651152941),(882,936844940499099784),(883,135255434215631),(885,3136185197056112009221),(886,990910679572717702),(887,140752589668557),(889,486445391383175204),(890,1769943792292634630),(891,238713322386694149),(892,3219739),(893,1139538264443338916),(895,139103590424628),(896,3318049),(899,3219749),(900,3252517),(901,1015895),(903,3350821),(904,3837386693622905561120),(906,3252519),(907,15101239382),(908,17114325164),(909,3350823),(910,4612140932571314167849),(912,217707194990636),(913,7932964726946269397045),(914,222105241501740),(915,224854020571180),(918,968379483269791797),(919,999917878962077828),(920,1004420927289540672),(921,1098999269652897940),(922,213861052039244),(923,216060075294796),(925,222657145061452),(926,37480722140570333244506156),(927,17282053283484174114425687844971708448),(928,436900846203306001),(929,292756517445337105),(935,14832804046),(937,1013431426489106636),(938,3984965149811403989012),(939,4949482416688578074015010187821189),(940,3219781),(941,3252549),(942,77380661434362020106969276),(943,3318085),(945,6789122479188067025028),(947,3252551),(948,6789122479188067106948),(949,3318087),(951,27204004159657838140555282),(954,126459139391593),(956,123314012683421475182051360),(959,14456672959355533238530143528209760260),(960,12396648917279309037584),(961,3318097),(962,1143996227424780312),(963,69826370846779),(966,887265758219247657),(968,110016861721360227189096492),(969,1013431976244936864),(971,1035953273654026336),(972,9408884439714115485872),(973,7969822190145161560196),(974,3318111),(975,563003285440143392),(976,4685909895017532907553),(979,17114521793),(982,1148541615004664012),(985,18135842856281024290144260),(989,18135842856281025699545094),(992,8322211925),(995,140202833862860),(998,32946549349750620708782124),(999,140203236311206),(1002,14967038156),(1012,10268852361),(1013,38387896273771601955930159),(1022,8302007727800557510816),(1027,1148544913472233662),(1030,140204712829133),(1032,7969961819877632319624),(1033,8302021240249244057753),(1034,1044953875101622408),(1037,69827377741871),(1075,463924093772251215),(1076,382835107532316694),(1079,69827377741886),(1080,51682885672982),(1081,68726255427661),(1090,1148536666665402521),(1091,69827377725500),(1093,10268893316),(1098,12953575596),(1100,495453140528439366),(1104,1148553160883396798),(1105,4649007398023202455628),(1113,106115288473640),(1115,101709120864280),(1116,1040449725516685462),(1117,69827377872990),(1119,118210855846020),(1123,139103590449316),(1124,69827377872958),(1126,122060287959175),(1127,14563876948),(1138,84122639433780),(1139,1153060608197492924),(1140,3320765255823988736044),(1144,1319609671501783044),(1147,9445881489759491457177),(1154,101715093651496),(1155,1044953874564694152),(1157,105015844151461),(1160,118761551667347),(1164,468430992873914404),(1168,69825498669118),(1169,1139534415481462938),(1170,46733808001044),(1175,869295894495019144),(1179,972878685320454277),(1180,4095636601008770613294),(1184,3689754181594427990020),(1187,16980336855),(1188,3837377660034230853670),(1189,69827377856604),(1190,77380034150470326601253037),(1191,1153052362061512877),(1196,67626139820052),(1199,563000535318700052),(1206,4612100396326712680473),(1209,68725651431484),(1210,563000536661000252),(1214,382835108740366361),(1216,68723436593188),(1219,38387896237737305700835372),(1226,1148553160883421371),(1232,1013430876867526816),(1236,1153052362061488304),(1243,563003286044188704),(1246,38387490413869084560539692),(1262,9408852906269715513494),(1265,56631627399206),(1267,1040455223477846152),(1271,1148541614467588280),(1273,1040455223477338247),(1275,1153061707843354796),(1279,454896551270432809),(1281,15301681193),(1285,4612172464368527310884),(1286,3136320334185749331972),(1287,382843355748802580),(1288,563000534983155732),(1289,31131979875570177766735876),(1291,5922721126019523290836145675747332),(1292,4575067281746565644332),(1303,1819489987478298665),(1304,12953329680),(1307,3837314625581896466439),(1308,572010485097603104),(1309,572024229395554336),(1310,633902378211985201893505482950),(1314,1139531666433941652),(1316,141295700901952),(1318,563007134804353069),(1319,1026918033095172228),(1325,936845490254913669),(1326,119861197504711),(1330,1148524020469465248),(1331,567488191557648428),(1332,1148544913472413846),(1333,563003285440167968),(1336,37782953708079925550268453),(1337,572024229395554366),(1339,314465183056012789434441646124),(1343,8043753311868067922052),(1345,9408965508355497582782),(1348,69827176046639),(1350,14967038078),(1355,405368501919383568),(1356,1044943978355630216),(1359,140203236368577),(1360,127008492937429),(1361,2361444477154332344336),(1366,3099395315889243996164),(1367,3099395315889445421062),(1371,1148555359436914878),(1373,382828510462550021),(1374,37783433341444639225978962),(1379,3837377657284981891077),(1381,563007134804615245),(1386,68725651284027),(1387,3837386691975785865248),(1390,1135029716073300092),(1392,486445941273698372),(1395,468429892825489444),(1399,127008023158934),(1400,1824027674583752780),(1401,1783495277937418316),(1404,130857387729111),(1405,140203236540631),(1406,468430992873545735),(1408,436895898266763281),(1409,12953534641),(1415,9408974512256620175567),(1419,1153061709118496958),(1424,468430992672694351),(1426,9408902454662783434928),(1427,292766964148019217),(1429,1148538315999994054),(1430,118207634522244),(1431,454914145603756037),(1432,563017030878896181),(1433,4021840609816753848364),(1448,689131017068421254),(1451,3468379737510098706453),(1456,7674638263316085088392),(1459,10268876934),(1462,125908847091925),(1466,563003285842878496),(1467,563000535318634528),(1469,1153045214564901024),(1471,17249050720),(1472,140752589611168),(1473,15101255873),(1477,120960776315013),(1480,1148545463832297679),(1482,1153061709118496990),(1483,1071984270166999255),(1496,1062977070777933988),(1500,436884902143926289),(1505,139102651064525),(1506,7121289990348714901664),(1508,118761685901447),(1509,15101255815),(1521,1153061706366836926),(1523,77379554490087314971697305),(1524,1013431976446263501),(1525,127008022667411),(1532,140203236565158),(1534,1044953874564677768),(1538,69825297096763),(1539,140204712960220),(1540,9335178535360133562461),(1544,4612122903329531928601),(1550,68726725247027),(1552,88859885128367218314510342),(1554,139104060408001),(1556,563003285440069692),(1560,563017029805056045),(1569,140203236565207),(1573,572025879535558743),(1576,7121289990348714901657),(1587,114905475432480),(1588,122609573044256),(1589,436884902009765913),(1593,139102651064468),(1594,16980222145),(1595,60480052568102),(1598,1837521980522930254),(1602,3837386660635610390535),(1608,25390246427772384673071110),(1610,15101239489),(1621,1153045214564819104),(1622,9445881507354093674656),(1628,15436906601),(1632,1475820599486753849348),(1636,16980353230),(1638,454892702778335252),(1644,3726656680787848798228),(1645,563003285440184340),(1646,572025878663061566),(1654,468429893160902701),(1655,1842007985816510510),(1660,436884902143983641),(1662,68726725238869),(1665,4612122914324849532953),(1666,69827377856572),(1671,382843355748802585),(1673,572024229798355023),(1674,68725584339012),(1681,463926292795170823),(1683,3837377684774584492037),(1684,247615211824333214722377809924),(1689,9335178535360133824705),(1692,1842020078028251140),(1693,68726724976693),(1698,1819524072808636460),(1700,563017029469773901),(1705,4575080794195117850668),(1708,468430992672546863),(1712,391835709247488007),(1724,123616465476733266517180420),(1729,110621361574201334557949990),(1733,441403896880578610),(1736,572025877991931983),(1737,123710025187532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb12207c3190581 0xeda0fdc58b03f6 0xb121dbc3e707c6 0x1ffa1f1c6230c72) (w 0x3a423541bd837a 0xf9e41182cf092a 0x104e06e82a9058d 0x20420dfc317037d)) (q (w 0xaa40fd4317892a 0x2e20fdc2cf01ba 0x37422c40b98386 0xf7e1ef87c081bb) (w 0x1b941498b610d2d 0xb3c0c48768883f 0x6dc14b8c508853 0x211a219c6d7059e))) (q (q (w 0x1dd4002883f19ba 0xecc1b182610656 0x4b40988a4f0752 0x374083882b0c16) (w 0x10a400586db03f6 0xbac36b83e70312 0x2e21982cf07c6 0x2c0a06ec2b11605)) (q (w 0x314416780dd0c4e 0x2c0df80b9112a 0x2b2005c433059e 0xb3c0c8800b0312) (w 0x1ffa005c0e90632 0x37c413406b80d6 0x2e610587fe815b 0x3206ec92f0ffd)))) (q (q (q (w 0x2f8c1e640df97d6 0x199404e89a9048a 0x178432583430d3a 0x26a204ec5ab0d5e) (w 0x15f2083c69d03ce 0xb7c3c34191834e 0x197c32682e8837f 0x2f0c0158a5c83cf)) (q (w 0x1c9a015c39b088e 0xd641ae832d04e2 0x14b20fdc55519de 0x5cc3ef420b87fe) (w 0x5d43f942458fa6 0x3840aa426182de 0x12a427e41418282 0xac6359837282ab))) (q (q (w 0x208a167c65f0eb9 0x2342f542e98aee 0x28ec0538a7686bb 0x30a4179830a814f) (w 0x16dc3ff4373897e 0x52615581488737 0x32b2122c2610489 0xc6c3e042618d5a)) (q (w 0xc6e2f884a28557 0x1f021d4c9b70f81 0xca412143b39a92 0x29635480a48487) (w 0x84210bc64d042d 0x11c3e042118c7e 0x6e612581b8808f 0x1cf2194c2fd0955))))) (q (q (q (q (w 0x194c08e43e3845e 0xe2e0c1838a823b 0x169a044c1810111 0xe240c543e78302) (w 0xc3618687c08317 0x138a1ffc0cf0dd5 0x10441fc44298a8e 0xa2614487fe8823)) (q (w 0x1ffa146c28d0ffd 0x9f43ff41b7836e 0xa5614a87fe84fb 0x1ffa14bc2970ffd) (w 0x16b43ff44338b66 0xb3616687fe8893 0x1ffa14cc2990ffd 0x1fc3ff42818502))) (q (q (w 0x20604087fe80ff 0x1ffa03ac0750ffd 0x6ec3ff406f80de 0x75e0eb87fe8377) (w 0x1ffa0ecc1d90ffd 0x1e43ff41db83b6 0x7de0fb87fe80f3 0x1ffa0fcc1f90ffd)) (q (w 0x81c3ff42018402 0x83610687fe840f 0x71a0eec1e103b9 0x7840e241c783c2) (w 0xb6e0f082da838b 0xb5216cc1e105b1 0x6f42b941e183c2 0x22541c542d58c16)))) (q (q (q (w 0x15b411d81c48717 0x2041dd423b8ae6 0x1fc54c4459892a 0x17643f544638736) (w 0x11ae45988f688cb 0x343a0eec25d03b9 0x34409c855f06da 0x1864338856284bb)) (q (w 0x1a0a1b6c2bb057a 0x7be0f981ef149a 0x5be0b78257079d 0xadc2e7861b146d) (w 0x95e28380d483e7 0x105a15bc1190705 0x9643608a2f0b7e 0x1bdc3dc87bb018e))) (q (q (w 0x8e17e80230232 0x105c13c84c10995 0x1bd436086cb0e56 0xd7412880cd018e) (w 0x3044124817305fa 0xfd404683a084a3 0x252c451408d8a6e 0x1b0420b435d8cf2)) (q (w 0x2da1c1c4290e22 0xf5c1bb40b78c36 0x10c436143a188be 0x12dc56b873e879f) (w 0x151c0b984bb097a 0x11b62f882c8882f 0x11f635b862f04b1 0xe8e24583a30909)))))) (q (q (q (q (q (w 0x12161468281043d 0x202251c4bf0b2d 0x4c6098812f03c2 0x26004849b055d) (w 0xabe040839b0779 0x32207c0f7081d 0x5c0d9406b80d6 0xbe414f89810572)) (q (w 0x2ab200bc7070d8e 0x482253c5a1158e 0x2e2a01bc037007a 0xe6c483403d8e9e) (w 0x2cac26981468957 0xfe20a3c095007a 0x164a258c5a105fa 0x7121cec39d03b6))) (q (q (w 0x16c45fe41c584e6 0x77c05c427386f6 0xa3410740b9841e 0xdee2d0894883bf) (w 0x2322259c2f90405 0x17ba264c32f0bb2 0x1a5444c88bb1ab2 0x132e3298547137a)) (q (w 0x6b62de81ad0ac5 0x1e5a268c4f50299 0xf842ca44d38042 0x172416786810626) (w 0xce2167c58b0cbe 0x193428d865f128e 0xe72189c8570a22 0x83a19cc39b0bc2)))) (q (q (q (w 0x75c021821f036e 0x170c14e82f08087 0x22cc040831683af 0xa942d281d6853b) (w 0x11240ec809e83af 0x12d42dc8c24813f 0x122a152c4610ac2 0x5c408f80fd0a2e)) (q (w 0xa941b784630fce 0xa9622680d107d6 0x10cc2e3828d0c1d 0x10cc0de8570851b) (w 0xc7630f831c862f 0x17843cc894f0105 0xe7633283cc8107 0x81a1f5c0270d3e))) (q (q (w 0x12645f340438086 0x14f42118752840f 0x12640ce82070cb2 0x72e0e58d92840f) (w 0x67424c82070cb2 0x81e24b83f6833b 0x72e3fe81cb0a81 0x208a03ac0750019)) (q (w 0x6d21fbc821000a 0x1c243da4463836e 0x10bc1e641b38366 0xb3e16783cc89b3) (w 0x32406783830815 0x2a0a26ecd1519fa 0x18c410b87190be6 0x147c16a83170382))))) (q (q (q (q (w 0x12946c541c18866 0x10c03a820e862f 0x3a40da83110502 0x241430584130866) (w 0x1a9c1894075837a 0x57c430420f90ae 0x172c151868682bf 0x248a151c6ad0a36)) (q (w 0x17a41e6821f05de 0xf2428d82b10546 0x6cc33b42a38886 0xac6132882a8367) (w 0xc4e48284630d2d 0xd8c144827d0d2d 0xb3418c83430306 0xcc41b388268513))) (q (q (w 0x146c6648c068793 0x209465c83671056 0x4c2209c599103e 0x1254244810d16ce) (w 0x10ac1e6444382fe 0x10ae24a856b021a 0x105c231c8f10a61 0x117c25e831510c2)) (q (w 0x58c150843f0c5e 0x49411f83ff0066 0x344681854f10d2 0x207c23987ed02e6) (w 0x974115840a882f 0xca41728d0f057a 0x1fcc2c6820f05fa 0x97622184171066)))) (q (q (q (w 0x117c25e801b08c5 0x104c12e441788ba 0x8ac2af866c84bb 0xb9415e8a0f0986) (w 0x34417e896d0652 0x104e21889a08457 0x10c435681850a81 0x97421fc4910a16)) (q (w 0x12cc599832884bb 0x195c0d989808887 0x106422180cd14ce 0x92400b872b04f2) (w 0x5cc1118c6b06b2 0x974410401785fa 0xea425f808c8367 0xf644a0408d8f82))) (q (q (w 0x11c1ef84a310ce 0x212a12ec7c10876 0xbf43e0882b0b3a 0x974411427985e6) (w 0x9762cd827905ca 0x2184198836710b5 0xfdc412825d0256 0x75212ec1b30736)) (q (w 0x127404082af032e 0x1fc20eac6ad0862 0x29441581d50456 0xfdc2cc859b1096) (w 0x6cc12e84d7001e 0x15941e640a5903e 0x20820c3c1870336 0xec53340a5814a))))))) (q (q (q (q (q (q (w 0x308201dc4b30572 0x66e2a38429071e 0x320d9c0a50561 0x43c08480b90376) (w 0x3a409940b9920a 0x20424a89050172 0xacc26e88a28173 0x26dc1fa805116ee)) (q (w 0x2e43f6852b02e6 0x19ac0028825072e 0x43e0db81de80a3 0x1a340d9839b00a1) (w 0x14640f8829014a 0x1b3c00681130745 0x18e431d82a905aa 0x5448c41338866))) (q (q (w 0xf3431e8098802b 0x122c07c83ab0c6e 0x345400c83c28133 0x2ddc1fa88a30566) (w 0x6618189b70f3e 0x3439781130131 0x7041c080c3117e 0x6f4136851f0133)) (q (w 0xdca07cc39b0c9a 0x182c0e0813306de 0x208a089c64d037a 0xc2a028c00500a2) (w 0x15c42b7836f0c72 0x6ce2dc81338c16 0x1a5c1e685e7129d 0x144c16586ef039e)))) (q (q (q (w 0x14435684310736 0x147c0894051814a 0x166405c87f302a6 0x294132882b00a2) (w 0x9b456e80988173 0x166434685fd037a 0x12fc00c40998c9a 0x1a3407c879702e6)) (q (w 0x156c68a401988e6 0xc0c1fa88a306ba 0x1e5c0b984bf0a66 0x26400c854d10e6) (w 0x14413284730d1a 0x44a00cc0b9014a 0x20e400f868d0e62 0x29413280191066))) (q (q (w 0xa4200cc43f00a2 0x212a04cc97506de 0x409586490b36 0x1d603a87ec8003) (w 0x11c4db83f5048d 0x12fc0b983030876 0x153403a88251046 0x294000882b1972)) (q (w 0x640f801900a2 0xa3413687c7029d 0x212c21886ad037a 0x400784d70b36) (w 0x208405280510032 0x6617981b28003 0x14608f85830249 0x1fb203ac7a70001))))) (q (q (q (q (w 0x4357829708d6 0x208c15583f0814b 0xa2441080a500ea 0x157420b40018002) (w 0x113c020800c80eb 0xe640ae89dd068e 0x79a052c491047a 0x42f0882b0d4e)) (q (w 0x8e459581288173 0x17842e68449092a 0x3e657d86370732 0x3e405c853b1049) (w 0x208a05cc81f0002 0x11241e440f98f82 0x2e400080f9104a 0x1c6434e40b9903e))) (q (q (w 0x192c2188083129e 0x112405c86ad0bc2 0x34433f40b98002 0x2e404e800081f3) (w 0xb142d186a08173 0x7dc32382c88227 0x188c31c83230226 0xce42e68afb03b2)) (q (w 0x4ae05c80010bc2 0x53e03780790019 0x8320a9c64b1479 0x576224828103b2) (w 0x405c83251055 0x87c025800c8367 0x7f405a809f1722 0x152c1f981bd0c16)))) (q (q (q (w 0x12e19c84490c96 0x2414040815d0625 0x19441d78ab6816b 0x2af427682f709fe) (w 0x26dc04683f510e6 0x1fb4023817314d6 0x10ec0258827016a 0x2e400083f71046)) (q (w 0x207c0d984bf0256 0x23605c8289104a 0x2d63568455059d 0x2cc083816d02ad) (w 0x90417782ed0d5a 0x181424283e9162e 0x10b44d4894f0106 0x2d40258b0f079a))) (q (q (w 0x112404786ad014a 0x2e4000864b0bc2 0x27bc1e8404b811a 0x2e4046804b059a) (w 0x12144a6404b9042 0x144c4ca89f702a6 0x23c22485e10c96 0x133423040838d5a)) (q (w 0x32c317408d8576 0x14640a28088811f 0x208c257882a814b 0x2d63e0832b0167) (w 0xcc425181a10815 0x34c4b9845b0b52 0x2e617e84bf1422 0x12a065cc43104d)))))) (q (q (q (q (q (w 0x2e641280b50172 0x1712083c0cb1051 0x125421588850c6e 0xbfc21b412b8c16) (w 0x209c2a38d5914ce 0x29a434688290256 0x12fc56a87ed021a 0x285a095c68d151a)) (q (w 0x299c19e824d0e1e 0x153417f879f07ea 0x5cc55d8a6b136e 0x12fc56a855118d6) (w 0x11cc025868d0256 0x41a095c0b50172 0x4ac083c59f0b42 0x17141e6412b8096))) (q (q (w 0x152c30588a1072a 0x209c32585e10c06 0xfdc2cf85a11052 0xcac09581458096) (w 0x1fb205cc8250172 0x2a2005c81f0016 0x1934346881f151a 0x7aa095c0b90153)) (q (w 0x11ec02b82b5066a 0xf6430a81770cf6 0x184c1bb83b30f3e 0xaac2a983df01a6) (w 0x51400285a1097e 0x1d443a687590e02 0x4ac41183330e96 0x2d4195804b0d1a)))) (q (q (q (w 0x1e9c42440578172 0x27442a859f000a 0x12c05c80571066 0x12fc3c88c2880af) (w 0x1fdc03e87e2813b 0x12fc2e9867e80fb 0x199437783cc816b 0x1ab4326850b0d3e)) (q (w 0xcac02b8027804e 0x15e02b800f1046 0x61c217809316a1 0x434149816902d6) (w 0x2ee454682bf0fae 0x5b405982fd104a 0x12c346835b06ae 0x1e9c40f800500ae))) (q (q (w 0x1f41a88a128127 0x12d404788271292 0x16742e58b950d0e 0xbd4179865f0d4e) (w 0x18cc02b804b06ae 0x33e45dc87191056 0x83c28f80570096 0xcdc40f407d8126)) (q (w 0x24c03e80b38d1a 0x5841f0834880fb 0x22410c83e709d6 0x1f5c38c80e9014a) (w 0x20945dc82bf151a 0xd6c1ab816d05fa 0x2cc335804b0d1a 0x1f6049805700fa))))) (q (q (q (q (w 0x2265fc830f03b9 0x1f6002807d1045 0x20ac41186a7042d 0x1402b835705fe) (w 0x208a03ec07d0442 0x1f603e80050152 0xd5c17982a31055 0x14941f8807d00ae)) (q (w 0x1ab41f5409380fa 0xb0a052c50b0c9a 0x199c2bf82db1216 0xc7425a84930c6a) (w 0x179c13085090d36 0x29408183cd0846 0xd5c0b682f31956 0xd2c02586ad06b6))) (q (q (w 0x24c243850b0c9a 0x14941f8805700fa 0x9c411409380fa 0x207a013c07d000a) (w 0x9c34683370126 0x1f60258107004f 0x168402b827906ad 0x51202bc04b004e)) (q (w 0x36402b88270112 0x12c01385a100fa 0x1f606c804a80af 0x180c58b840d0739) (w 0x209c3578807153e 0x2244134093903e 0x1f402585a10126 0x9e01380570113)))) (q (q (q (w 0x1e0202bc0e90469 0x1ec404e83530f3e 0x2b5439286c50f06 0xc544154093897e) (w 0xafc02b87d6813b 0x21cc51787830f02 0x12fc0498ad50662 0x2094138826b04ee)) (q (w 0x2a4013804b013a 0x1f603e805787ee 0x1b8c13b826b0125 0x16840654093897e) (w 0x1f43e088230096 0x1684049407d80ae 0x1f4025802700ae 0x9e41280570112))) (q (q (w 0x208401383ed087e 0xb741358022804f 0x1362011c17318d6 0x7ca024c04900e2) (w 0x2a7c1e6404b834e 0x22fc4888a5c80af 0x254247803d028e 0x111c326848f0902)) (q (w 0x109469d4071804e 0x147c038407d8426 0x2260c9842e80e3 0x2052049c4491649) (w 0xeb204ac39b0102 0xed402083e10dda 0x123c1cc8aef0776 0x604045404186f2)))))))) (q (q (q (q (q (q (q (w 0x27635a84de8117 0xa6421781ed0115 0x2a663a83cc814b 0x2252059cc050d15) (w 0x27405282010486 0x27614a8947063e 0x2cca05cc1bf1aa5 0xaea065c47b13fe)) (q (w 0x95a069c2b90ba2 0x5fc09a40d98966 0x2960c080a48207 0x14b2083c6350709) (w 0x170c0a8412b8496 0x1a1209ac54b0b4a 0x18a410241458b56 0xa0a0a3c44d0a06))) (q (q (w 0x54e1e08183112a 0x6641fd808701f5 0x6341b1821d0292 0x54a043c1830642) (w 0x3ee1e083210716 0x52617c83010e41 0xdfc1e583930515 0x102a01ec03d00f2)) (q (w 0x1184339861b034a 0x3444ac80d108ba 0x9b403b81c480f3 0x320a9c5b104e6) (w 0x321412c41579792 0x21bc40d80d482c3 0x1884238416989f2 0x25e218809682d7)))) (q (q (q (w 0x1ae421884970395 0x61e0b8840882ef 0x194c44385810ce9 0xd645938d44831b) (w 0x4de24d81368327 0x299412f874f0509 0x69625c835e8333 0x21620d9c3450799)) (q (w 0x109a0e0c8470556 0x716260852902b6 0x72e50582b50cf5 0x20a20e7c11d0f75) (w 0x13a415e41d58c9e 0xfc2c441dd8d16 0x18415c403f8b0e 0x21bc10588c880c3))) (q (q (w 0x9ec3db41df81aa 0x79e69d85bf07ba 0x7ae43180711099 0x208c0f9c0711059) (w 0x4d631f813483fb 0x8064328071109d 0x29c20afc15f10a9 0x16f4682420b8ede)) (q (w 0x2bcc0ac420d8602 0x1ae42f241598f7e 0x141c25981de841f 0x85e02788248427) (w 0x86641d80711061 0x876424807110b1 0x8ae431809709ad 0xb6440f86af0bc9))))) (q (q (q (q (w 0x8e624f882a846b 0xd7c25c820b00f9 0x1f614f89811a76 0x21bc3ce85d702a9) (w 0x55606a87251192 0x82e0dc832f19f1 0x20aa101c2f50405 0x1414030423d85d2)) (q (w 0x1ad40eb40618602 0x2a240bd837a83af 0x2be4413417b8ca6 0x47a121c8291046) (w 0xdf442c42478762 0x92e100882300e2 0x12041de844f029d 0x193c24884310a1a))) (q (q (w 0xa12bc3990892 0xe08f8125048e 0x96642f80711095 0x3ea11cc239103d) (w 0xa5c35a81271992 0x20a411c882f04bb 0x29cc49c42399056 0x23c32d82df097a)) (q (w 0x1ecc0b18d530172 0x4941238a3907fe 0x96a05cc0d1023e 0x354c06a82b90f42) (w 0xdc4413425f81a2 0x13c4294893908c2 0x2cc069869514e6 0x2e412f829f0cb6)))) (q (q (q (w 0x2bc463340b381a2 0xc141b787450772 0x23c15c845f097a 0xffc0b182a10176) (w 0x47c092824700a6 0x2743eb40b981a2 0x1fc052409d903e 0x5b40b8809c80ff)) (q (w 0x208c1cc84490172 0x20ac09a80b3042a 0x2152052c8290472 0x1f52059c8371706) (w 0x209205ccaa11786 0x208c41480d384ae 0xa9405440a5814a 0x9641cc849f108e))) (q (q (w 0xa5c12581d7024e 0x80410c864f00e2 0x2940f588231492 0x23a45788740814b) (w 0x31425a8a448153 0x3f4276811f0a66 0x122a093caef1542 0xdbc0a283b918d2)) (q (w 0xae422f84b505e6 0x58c15080bb011e 0x91c02983ff01fa 0x20840688125023e) (w 0x20ac1cc8449024e 0x5cc414882303aa 0x14c1e78824811f 0x14e0688449024a)))))) (q (q (q (q (q (w 0x5b44128b7f1701 0x20ac05c882100a6 0x294047815f1046 0xf42008a7e80a7) (w 0xf64a38bc3091e 0xa840e680bb00e9 0x49401983ff02c6 0x31ca03ac0d110d2)) (q (w 0x97440f408f818a 0x145c02083cc814b 0x20aa020caa10a3a 0x1d207ec829014a) (w 0x10403ac82102e6 0x20a4029859901fa 0x3f64a3807e80a7 0x208c414805301a5))) (q (q (w 0x5160f4802680a7 0x9fa029c70b00a5 0x1020afcb910bda 0x29441441638892) (w 0x131c3ad878e814b 0x1a4c1eb83770952 0x6ac12d8a0f0baa 0x5cc41082430c2a)) (q (w 0x8fc1ba82b9057a 0x20820d5c2fb08e6 0x2940d581d781a2 0x7f4029882902c6) (w 0x14e11e882b08e6 0x842043c0ed010d 0x1184413819f06de 0x2960688cd9080e)))) (q (q (q (w 0x12d44a38341010d 0x1aac3eb8a31014a 0xb6440f882101a2 0x207c1e98824810f) (w 0x49a043c0b9010e 0x3b6246882502e6 0x4d4093c559104d 0x29406884bd0b82)) (q (w 0x5cc0fd87b91042 0x20a4029808701da 0x1d0c0c787d6814b 0x209441084e101a2) (w 0x20a404380a501da 0x21e23981fd00a6 0x4d415e822f024d 0x68405c882101a2))) (q (q (w 0x20ac04380531052 0x56c15b4053847a 0x12ea043c4f502e6 0x3ec04e84b502e2) (w 0xbc441386b50306 0x302204ec0d10aea 0x34415c808d05e6 0x29631f81510c62)) (q (w 0x250434482f305c9 0x11741eb84b5096e 0x185430d8d1308be 0x170c0a88631014a) (w 0x2e606888270c7e 0x1cdc38d87650335 0x2b5c23784bd18fa 0x22a076c5471472))))) (q (q (q (q (w 0x3f43ec408b928e 0x3b405c40fb82e2 0xbcc2fb40fd81a2 0x170c15c808d02a2) (w 0x166c00f80b70c7e 0x4941ff803301fa 0x34404e80fb10d2 0xf42bc88210736)) (q (w 0x212a01ec1fd00a6 0xf4411408d8042 0x1f040088820807b 0xa7c551403d807a) (w 0x33b43558ccd0372 0xf642e78aaf094e 0x151c64281cd0de6 0x8441381a703fe))) (q (q (w 0x14c01e84530b3e 0x209a04ec01103fa 0xf8a05cc0b90b62 0x1d5415e8371053e) (w 0x2e40d381ff199a 0x2742cf882101a2 0x11cc0fe8053007a 0x2b5c0cd403d847a)) (q (w 0x16c15085310a8e 0x1c2438a8003020a 0x1c8436a86c90ed6 0x47c09282470e4a) (w 0xe0b98203047e 0x23e239820b011e 0x2762738b6d104d 0x14c01e808f0b36)))) (q (q (q (w 0x82c0eb8002811f 0x14c01e808f08e6 0xf4239808f00ea 0xe9a001c47303fa) (w 0xc11e4075804e 0x139c3c684668007 0x111c320848f013a 0x167c0e68404811f)) (q (w 0x91c05b80a4813b 0x209c06885b10b86 0x2740d3808f1042 0xf402981730dee) (w 0x344492408f8006 0x170c41e836f014a 0x2bc01088c70b62 0x21c04e819f034e))) (q (q (w 0xf4029808f02e6 0x7cc11e40038006 0x114400640038006 0xac46684830222) (w 0xae5e1848f0faa 0x34405b800712f9 0x11f405d83a0800f 0x1c1438686bb0ebe)) (q (w 0xe3a003c0d1000e 0x1dac01f8c210bae 0xf636387130e4a 0xdc090803513c5) (w 0x1a01ac03d15fa 0x47c09283ff0066 0x2c4412400781a2 0xe4158003047a))))))) (q (q (q (q (q (q (w 0xce22480411045 0x6c20540379052 0x3e409c8461016a 0x141c01b8821097e) (w 0xcc410401b8006 0x6e00d80d11052 0x13d40b28b5701ad 0x24e40d280288067)) (q (w 0x21bc1f280d90066 0x6c27a82e71896 0xc02780030ca6 0x15a014c1fd0037) (w 0x207c1a1806702be 0x6c4148449105a 0xf60138846806f 0x6c01482ab006e))) (q (q (w 0x4040c387e2806f 0x19c00b825100fe 0x31ac155803d10c6 0x5e0b9822305fa) (w 0x13b429a84150125 0xf41bc85af156e 0x304419581730556 0x10617e8c6b04d2)) (q (w 0x104029c15f04a9 0x16e400b8449105a 0xd7c69d80c5096a 0xcac1248a670966) (w 0x5cc6088c6b0446 0xaac01e803705fa 0x5e001801b0052 0x2ec200dc4350535)))) (q (q (q (w 0x119401a40298866 0x15e465c88270a8e 0x194c28384b30042 0x72a01ac003002e) (w 0x145449083c70b76 0x119401f80d50e4e 0x15e465c88270a8e 0x1f201bc6531a26)) (q (w 0x83401b835f0982 0xd40638021104e 0xc00b86531a26 0x2d421e403588a6) (w 0x336c25f80f90272 0x344c0eb85071042 0x5c01a80030ca6 0x2b5c03e403583fa))) (q (q (w 0xa412c859b0a8e 0x31c260819f0b72 0x12cc1af89811a76 0x9240278a67007a) (w 0x340c6088c6b0446 0xc01a82fd02e6 0x12e44434029802e 0x108436083c70292)) (q (w 0x21bc1f280d9019a 0xb9c27a804f02b6 0xd632984d11a26 0x4ea01bc4c109a9) (w 0x110432a84ad02b6 0x71423f403f89de 0x14d2020c2870a52 0x308202bc4f306aa))))) (q (q (q (q (w 0x14d415d84770c32 0x34e43bd841b0026 0xdc39a871b00a2 0x40409284c10972) (w 0xaea028c057023e 0x16c00983d5183a 0x330420c83c68027 0x11dc12780131a72)) (q (w 0x144299853709de 0x494259803500ae 0x4e08f80ff0202 0x166c028c021104d) (w 0xd401e801300b7 0x6bc1b640138556 0x1f601b86cb00a2 0x1c4c2c385db0d8d))) (q (q (w 0xe2443383090c2e 0x14a40a6815b00fa 0x12cc1558035007a 0x5203ec0610026) (w 0x4fc05e4015835e 0x5466080630542 0x13bc23b84750242 0x1be43be4015871a)) (q (w 0x2b2c54b841b007e 0xd412780150a5e 0xfba00ac0610966 0x151c00a803f9642) (w 0xd401e807d00a2 0x18400981710556 0xaac01a803d00b6 0x108469c81868027)))) (q (q (q (w 0xdc3bc4015819a 0x48a00ac419002a 0x35e469c861707b6 0x12e401b84270842) (w 0x15c06380cd0982 0x2a5c5658050806f 0xdc299853709de 0xd401e8057002a)) (q (w 0xf200ac0130556 0x166c155803500a2 0x16ec2134015802a 0x334028824f0396) (w 0x30c201bc35f018e 0xfc01b40578462 0x15c028859b0a8e 0x5408b82870082))) (q (q (w 0xd401e8013019a 0x5c01480030556 0x5635885428027 0x213200bcc951061) (w 0x34c41140298166 0x20ba014c0130052 0x8141e640379706 0x11a420e816b005a)) (q (w 0xb60c284db092e 0xda01fc1470155 0x207a01bc825091a 0x5b44128b7b0d72) (w 0x9342768c77000e 0x5542ec88c91176 0x208c03084b3006e 0x8645c18858800f)))))) (q (q (q (q (q (w 0x1e411800700e2 0x1c06880371045 0x1e00980030052 0x81a014c0971075) (w 0x207c35c88210286 0x206c2768825001e 0x50c0bb40378426 0x20dc041883a8083)) (q (w 0x2094007803d0082 0xb44104037806e 0x15e06280d1104a 0x1c0098003006e) (w 0x7c2658834806f 0x16e2bc80210082 0x20d411985bb15c1 0x84020805b003e))) (q (q (w 0x12cc0b4882507e2 0x194c2bc847300c2 0x25c416401f80ae 0xfc4020802880b7) (w 0xdc00f8473104a 0x1e0098003000e 0xe4200ac0151059 0x110418384790202)) (q (w 0xb200fc3c509f2 0x3c4108037818a 0x1e5400f84c48083 0x80c03087270eda) (w 0xf7408e800f0082 0x85c17e88871a0a 0x344f9822a8083 0xb407a80e3029e)))) (q (q (q (w 0x11cc007803d092e 0x1f603f824480c7 0x1c02080631049 0x1f6a020c0030026) (w 0x9ec250816f00fe 0xf740c58037031a 0x3c17e88871a0a 0x13e40a687b2806f)) (q (w 0xaf459981af11d2 0x62c264820300c2 0xbf44438d0507ba 0x5bc03f87de80c7) (w 0xdc0c6827b0942 0x62c1ee806301a2 0xde17e88871a0a 0x16e007805b0079))) (q (q (w 0x108418b83dd070d 0xe0c214829f1a76 0x19c03f82450efe 0x114c17e80cd018e) (w 0x844298547035a 0x15e442c802709a6 0x4c020803700b6 0x1f2031c003000e)) (q (w 0x18c01d835900ce 0x134c4298547035a 0x16c42c80270042 0x4c0208579006e) (w 0xde001800705fa 0x6ca01dc01300ad 0x53c1cd8431102a 0xb40c280e3083a))))) (q (q (q (q (w 0x772020c49709b6 0x283c15e855f023a 0xbf417280610652 0x15c020882080af) (w 0x209400180070076 0x25c42840418026 0x12d41134057891a 0x15c013885112be)) (q (w 0xdc01d8041043a 0x1e0018013000e 0x125c24684b10119 0x12340018007002e) (w 0x4740d384428027 0x257c2618061057a 0x5e41082fd01a2 0x1c16c820f103d))) (q (q (w 0xc0038013002e 0x17402c86c08027 0xfe40e681ef0292 0x209c0d385a102f6) (w 0x208c24788250d56 0x5e25982170042 0x2604392816103bd 0x69c2d0817b041a)) (q (w 0x29cc39d40379096 0x35439285bb1242 0x69c0bd84111302 0x10610688268077) (w 0x123c329803b104d 0xdc41280411406 0x31c06682170042 0x24843e64017802e)))) (q (q (q (w 0x35468981ff0de6 0x5ec106898103be 0x1e201bc653034e 0x208406884bf00c2) (w 0x5c412804f006e 0x4e0098003000e 0x77c0b485bb0995 0x5ec10684111302)) (q (w 0x5e0d385a10962 0x14201dc2fd039d 0xea00bc497002e 0x63201dcd6100c2) (w 0x45c30d83071b22 0xfb2020c1c90196 0x10200bc01708e6 0x4740f383dd04f6))) (q (q (w 0x194c17e88871662 0x1c00b80128083 0xd410940178006 0xee01d882505ce) (w 0x77c3908d230d81 0x69c0bd820d1302 0x10441f802110a6 0x10606380cd01a2)) (q (w 0x56449c8767003d 0x13d401a803307ca 0x10432982e71896 0xc00980170076) (w 0x5e0fe8013800e 0x3c01e80150051 0x3c01e84970962 0x8404b885e802b))))))))) (q (q (q (q (q (q (q (w 0x3e007803d002a 0x64438e83dd0095 0x4c0078016802b 0x52007c003000e) (w 0x214a00ac2fd0b42 0x5401082fd0046 0x3c00b80070006 0x2b9c025400388a6)) (q (w 0x562d081a70e3a 0x4c00382351059 0x9c0e040038006 0x4c00b800f0006) (w 0x120c0128b2c8007 0x2fa420984cf14ba 0x12442868bcb030a 0x3e1cd80078862))) (q (q (w 0x4f2001c0030fd9 0x4e3e080050876 0x672003c5b1000d 0x2041e740178d72) (w 0x20a441180030892 0xa74001401f904a 0xf3424c88128047 0x10c44f38095072a)) (q (w 0x209400184990102 0xa60758002804b 0x7c239802507e1 0xdfc06f401f9052) (w 0x11241cc828f08b2 0x1f5a012c0031046 0xcac03f835902ea 0x254224805300ce)))) (q (q (q (w 0x11cc416823d05fa 0x126c0128579003e 0x222c09840338006 0x3bc01ac0eb02fe) (w 0x8f417e8887096a 0x94239849b0066 0x4da012c34b0006 0x9440f4033832a)) (q (w 0xce04080328077 0xc08a8025116e 0x9c41640258076 0x78c438403b804a) (w 0x208435e84f50aa6 0x942bc801f0083 0x30200fc8230076 0x2042248399120e))) (q (q (w 0x15e400f81d5092a 0x126c01a401f8006 0x7c1cd80090006 0xca004c0030102) (w 0x2600180091166 0x7c00480011059 0x20a400988208003 0x4004801f09ea)) (q (w 0x6411800907e2 0x400180290e59 0x36c45f84aa8013 0x251c1b480e7079a) (w 0x20ac086817f0ad6 0xc0008081092a 0x7f42ee88208027 0x2400084730026))))) (q (q (q (q (w 0x65c2094009903e 0xbf44128887096a 0xfa00fc0010006 0x1a8c08680258a1a) (w 0x7c4198493032e 0x400980090006 0x26000847303fa 0x600480230001)) (q (w 0x40f081030005 0x42406d87228013 0x1dc036800d0006 0xc24a80030012) (w 0xc2b5836b0013 0x20441b0833e8027 0x8ec0a583a502ce 0x1d5c4668483001a))) (q (q (w 0xf3430f862b0a2e 0x40a985b10182 0x624086849500e2 0x7e001856b0012) (w 0x209c00980371055 0x400f80090696 0x4e23981fd104a 0x117425a8d33072d)) (q (w 0xedc06288251042 0x189421c87e9025e 0x22e457780c10806 0x4c3278beb0732) (w 0xc0c4810d092a 0x9435140138012 0x62408684950026 0x1e6a004c0090006)))) (q (q (q (w 0x126c014817f126e 0x4e00081e10006 0x2b200fc0090479 0x40018825006e) (w 0x5c00f80130696 0xa00bc0130006 0x3ac0cc4023815a 0x400a82f3032a)) (q (w 0x208c009801f08a6 0x240018017105a 0x2441140018046 0xc00080408007) (w 0xfc40008027105a 0x103a000c0010012 0x411b4003859a 0x107c04481ec8013))) (q (q (w 0x222c004800d00ca 0x5fc07882930092 0xb1a004c00100ce 0xa009c2a901ca) (w 0x400940038002 0x30c0ab874e8027 0x5600084470636 0x5e00084db0635)) (q (w 0x43058c090265 0x170c37d8631064e 0x26400c894a803f 0x416840198002) (w 0x96000817c8047 0xa63f680231045 0x112005c0010015 0xe5c21d8653008e)))))) (q (q (q (q (q (w 0x1534410823d05d2 0x9c41684730042 0x7a014c0290042 0x7e0008433037a) (w 0xce0108821072e 0xcc00c801f1055 0x6f4010882103fa 0x46a00cc0010866)) (q (w 0x9c410882d009a 0xc45068d28803f 0x19f40898a3b018a 0x239c34481070ca2) (w 0xe5c25e83270b86 0x28e4305854d096a 0xc600080211042 0xb743cf840b0a7d))) (q (q (w 0x2aec2aa882b077e 0x5cc29984f71472 0x341cf8cc88067 0xb140e1863b020e) (w 0x170c19382c105d6 0xacc06280c30066 0x14cc29b84ed09ee 0x7f44118abb0062)) (q (w 0x153400c82db1042 0x5cc1a580270c16 0x84014801f022a 0x13c428040198002) (w 0x7e51d85330a6e 0x208c3eb80c30035 0x8bc00f830d02e2 0xe5c32988871296)))) (q (q (q (w 0x20b4014854d1056 0x208400c881f004e 0x207c37f80010042 0x107a00cc0010032) (w 0x3200fc0010302 0xb1a014c06900e6 0x41fe40318002 0xd600082c48067)) (q (w 0x3da01bc0010581 0x4154403b8002 0x10600085f0807f 0x2392022c001054d) (w 0x419140478002 0x12e00086108093 0x18ca026c0010185 0x450c404f8002))) (q (q (w 0x14e000831880a3 0x7202bc0010889 0x4321401d8002 0x16e000869080b3) (w 0x26a02ec0010525 0x40f240618002 0x19600081b480c7 0xba034c00102f1)) (q (w 0x40d8402f8002 0x1ce000808480db 0xab203bc00100f5 0x405f40798002) (w 0x1f6000826280f7 0x3a2041c00101c1 0x407840858002 0x22600080f2810f))))) (q (q (q (q (w 0x2412046c0010621 0x4166408f8002 0x25e00081ba812b 0x6da04cc0010281) (w 0x4144409b8002 0x296000810e813b 0x11b2021c0010085 0x22400640018002)) (q (w 0x6400388248113 0x1e00c802107e2 0x80200cc045043d 0x9c3fd40218162) (w 0x134014808a8157 0x1d4415408b886a 0x16c247801480eb 0x25c035812c802b))) (q (q (w 0x94026808502fe 0x2082012c08f021a 0x4aa00ac823002a 0x16e32988c914e6) (w 0x1fb2012c0251055 0x1c34036406b8046 0x187406786b708ae 0x742a3842901da)) (q (w 0x12f4366406d800e 0x29cc0368938815b 0x14432d82e1037e 0x20ac04587d704de) (w 0xb5c41380ad1472 0x33e413481730352 0x29cc27f406d800e 0x1b4329830305ee)))) (q (q (q (w 0x2b451c8cf905ae 0x1b60038173104e 0x10a40768ad703a1 0x2b451c801d0a8e) (w 0x2a40c940af800e 0xcbc0b9834d04ea 0x332403440a9865a 0x27c37383b90bf6)) (q (w 0xd942a2836f172e 0x31ac028822119da 0x251c03f87d70152 0x53c1cd88271056) (w 0xe64196832f009a 0x155c3314069800e 0x1a432984bf00e6 0x1b4057882903aa))) (q (q (w 0x209c0b98a39015a 0x24e2034c007003a 0x196c0df8a731602 0x22c3eb826f00a2) (w 0x8941348a391056 0x1b417b805a80db 0x5cc67c8359044a 0x28402a809080b7)) (q (w 0xdbc2b3406d8146 0x105429383b90d26 0x24e41e386df00da 0x1ce27b874080db) (w 0x42c02a8039030d 0x1cc1e3806d0976 0x1441178229045a 0x1f5c58080a918d6))))))) (q (q (q (q (q (q (w 0x28e4415894700fe 0x1340a7839b02e6 0x16c196832f104e 0x21cc3314039800e) (w 0xe432989b70aae 0x32e42cd839900b6 0x74413817300d2 0x540358825000e)) (q (w 0x2f1200ac823103e 0x9f401cc0530306 0x26c01a8045043e 0x25401d800300a6) (w 0x25406e40038082 0x341cd8042808b 0xe410d809b0066 0x5414b8095009a))) (q (q (w 0x1bc0ed80448067 0x11604180888087 0x1c1a5801d0015 0x208c00a8033104a) (w 0x29400c8058802b 0x5200cc44902ba 0x1e0c1a740338e16 0xb8c1f28d450a2a)) (q (w 0x21bc45d832d0bae 0x194c27a859b0a8e 0x1460038827009b 0x1940bf80970ec5) (w 0x23c414808102ba 0x207c02887ed010a 0x7c2028c0150066 0x209c0b9804d0aae)))) (q (q (q (w 0x1c32984f5103e 0x146019801500a2 0x15ec2c88539130d 0x1fb4467804d0aae) (w 0x114c32984f5104e 0x136003803b0082 0xf9417382dd014d 0x5202ac4f50ca6)) (q (w 0x104399404d809a 0x1dc25a87ef010e 0x13d445d886f04a6 0x1360198015009a) (w 0x1560b980550029 0x1b2c2a38c911a4d 0xf1c49c805f0d56 0x46429a80d7152e))) (q (q (w 0x207a02cc4f502b6 0xcc028804d00aa 0x209c2d083f6809b 0x134003801508e6) (w 0x12c0e3404d80a2 0x1461a5800a8097 0x1f5a001c0030099 0x16404c81710036)) (q (w 0x209c2d080530306 0x1dc25a84b9000e 0x312c173886f07ca 0x194c229834b09ea) (w 0x13401980510006 0x26c01b4003802a 0x25402980450072 0x32e414b80430037))))) (q (q (q (q (w 0x11cc1fb88270b42 0x13400a8003000e 0xec0164003904a 0xce38b8002802b) (w 0xc292802307e1 0xa011c7ed0066 0x2c4415400f801e 0x152401a40338006)) (q (w 0x221c52e82f30412 0x2fa420984b5099e 0x14345e58185008a 0x10c4248834b05b6) (w 0x8c00781150006 0xa007c81f0066 0x3e411800f1706 0xc292801507e1))) (q (q (w 0xc2001c00f08e6 0x4da007c0070096 0x8e0bf808f0102 0x1fea018c007104d) (w 0xc04787f100e2 0xc6c18c768067 0x44019807a806b 0x9403a40119056)) (q (w 0x4600180110156 0x139c1e6851900c5 0x2034353804f0c0e 0x804001802b10a2) (w 0xcea012c70b0006 0x32435f402b8006 0x1cdc25b84bb165e 0x1c442148ad70056)))) (q (q (q (w 0x151c10e8173015a 0x8400180310b36 0xf43e080750022 0x7f2008c003004a) (w 0x8c01e40218006 0xc42cd8021000a 0xd2011c0030fda 0x1cec38d87c303a6)) (q (w 0x1f5c20c8b75078e 0x151c56b817300fe 0x166c0b987110852 0xae001882d00ce) (w 0x8c01580151049 0x442cd8005007a 0x1600180210062 0x182008c0031059))) (q (q (w 0x563e782d30e9e 0x7dc0ec80490001 0xec01f844b002a 0x90404940018672) (w 0x4a4046802f090a 0x53c006809706fe 0xec02083390002 0x7e400a4001800e)) (q (w 0xce40a7844b0026 0x51400080410032 0x14414802700ce 0x1bc05240018022) (w 0x2541cd801b0072 0xc000883b052e 0x274000881e800b 0xc01e4001800a)))))) (q (q (q (w 0xa401f800e800b 0x10d40c0801f14b6 0x60c0cc400d80ba 0x1b9a009c0530076) (w 0x1c4413388290c96 0xbdc1958a670da6 0x5d40d18bb905ba 0xc2f388270b42)) (q (w 0x1f5a00ac0070002 0x16441e680150012 0x1fb446780470af6 0x9402088250016) (w 0xb2004c011000a 0x2e00180090f0a 0x1e421887ad0f25 0x2c004819700fa))) (q (q (w 0xb6c31d800e8017 0x325401d801703ea 0x3e00084970082 0x1600280090016) (w 0x1a3c13b86d900ad 0x1f5a004c0010d56 0x5cc08c8009001a 0x168400982db103e)) (q (w 0x10408a803b104e 0x140038001003a 0x3a000c8250022 0xf40008005022a) (w 0x42000c4530006 0x1004e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4019,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1029,(R u37 Z1973 37),(R u120 Z2901 120)⟩,⟨(R u100 Z187 100),(R u120 Z1215 120),Z2217,Z3205⟩,⟨Z521,Z1518,(R Z2408 u15 15),Z3473⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1754 100),Z2607,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4054 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u100 Z2044 100),(R u121 Z2931 121)⟩,⟨(R Z377 u136 136),(R u57 Z1245 57),Z2276,Z3261⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u79 Z2428 79),Z3521⟩,⟨Z894,(R Z1817 u97 97),(R u60 Z2662 60),Z3757⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z2978 121)⟩,⟨(R u65 Z437 65),Z1335,Z2343,Z3321⟩,⟨(R u79 (R u78 Z645 78) 79),Z1588,Z2486,Z3601⟩,⟨Z927,(R u37 Z1873 37),(R (R Z2777 u53 53) u56 56),Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4152,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u78 Z491 78),(R u21 Z1452 21),(R u78 Z2371 78),Z3412⟩,⟨(R u79 Z764 79),Z1639,(R (R Z2562 u58 58) u178 178),Z3641⟩,⟨Z989,(R u101 Z1933 101),(R u120 Z2837 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u101 Z1986 101),(R u120 Z2908 120)⟩,⟨(R u78 Z287 78),Z1219,Z2221,Z3209⟩,⟨Z542,(R Z1526 u14 14),Z2413,Z3491⟩,⟨(R u79 Z809 79),Z1782,(R (R Z2616 u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4058 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2935 121)⟩,⟨Z403,(R u121 Z1271 121),(R u37 Z2287 37),Z3293⟩,⟨Z607,(R u78 Z1546 78),Z2439,Z3545⟩,⟨Z899,(R u100 Z1853 100),Z2677,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u121 Z2096 121),(R u121 Z2982 121)⟩,⟨Z463,Z1339,(R Z2354 u14 14),Z3326⟩,⟨(R u79 Z656 79),(R Z1601 u91 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3606⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R u120 Z2793 120),Z3866⟩⟩,⟨⟨(R u100 Z174 100),Z1182,Z2165,(R u121 Z3150 121)⟩,⟨(R u78 Z497 78),(R u21 Z1464 21),(R u78 Z2375 78),Z3418⟩,⟨(R u79 Z774 79),Z1656,(R (R Z2567 u58 58) u178 178),Z3647⟩,⟨Z1001,(R u101 Z1939 101),(R u120 Z2841 120),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u120 Z1223 120),(R u100 Z2254 100),Z3227⟩,⟨(R u79 Z551 79),(R u78 Z1532 78),(R u79 Z2417 79),Z3498⟩,⟨(R u79 Z813 79),(R (R Z1788 u33 33) u36 36),Z2642,Z3746⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u85 Z1103 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2939 121)⟩,⟨(R u1 Z408 1),Z1294,(R u101 Z2317 101),Z3300⟩,⟨Z614,(R (R Z1574 u15 15) u27 27),(R (R Z2457 u44 44) u176 176),Z3551⟩,⟨(R Z904 u17 17),(R u100 Z1859 100),(R u120 (R u100 Z2685 100) 120),Z3810⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,(R u21 Z1143 21),(R u121 Z2109 121),Z3105⟩,⟨Z475,Z1434,Z2361,Z3352⟩,⟨(R u78 Z718 78),Z1614,Z2544,Z3611⟩,⟨Z946,(R u37 Z1906 37),Z2797,Z3872⟩⟩,⟨⟨Z178,Z1193,Z2169,Z3178⟩,⟨Z501,Z1496,Z2385,Z3427⟩,⟨Z795,Z1729,Z2590,Z3663⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R Z2858 u117 117),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4043,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z2026,(R u57 Z2927 57)⟩,⟨(R u79 Z346 79),(R u120 Z1227 120),Z2262,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z567,(R u78 Z1538 78),(R u79 Z2424 79),Z3505⟩,⟨(R u78 Z817 78),(R u100 Z1799 100),Z2647,Z3752⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),Z2064,(R u121 Z2943 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,(R u120 Z3310 120)⟩,⟨Z618,(R (R Z1579 u15 15) u27 27),Z2482,Z3560⟩,⟨Z922,(R u100 Z1867 100),Z2753,Z3817⟩⟩,⟨⟨⟨Z149,Z4140,Z149,Z149⟩,(R u85 Z1158 85),Z2135,(R u57 Z3117 57)⟩,⟨(R Z484 u14 14),(R (R Z1444 u91 91) u124 124),Z2367,Z3372⟩,⟨(R u78 Z722 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2551,Z3633⟩,⟨Z969,(R u37 Z1911 37),Z2824,Z3903⟩⟩,⟨⟨(R u100 Z183 100),(R Z1205 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨Z505,Z1507,Z2394,Z3443⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1749 100),Z2594,Z3670⟩,⟨Z1018,(R u37 Z1969 37),(R u120 Z2892 120),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1030,(R u37 Z1974 37),(R u120 Z2903 120)⟩,⟨Z247,Z1216,Z2218,Z3206⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1521 u14 14),Z2409,Z3475⟩,⟨(R u79 (R u78 Z806 78) 79),Z1758,Z2610,Z3694⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4055 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u120 Z2045 120),(R u121 Z2932 121)⟩,⟨(R Z379 u136 136),(R u57 Z1254 57),(R u37 Z2278 37),Z3262⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1543 78),Z2429,Z3522⟩,⟨Z896,(R u100 Z1846 100),(R (R Z2670 u36 36) u56 56),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,(R u57 Z2080 57),(R u121 Z2979 121)⟩,⟨Z455,Z1336,Z2346,Z3322⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1589 79),Z2487,Z3602⟩,⟨Z929,(R u37 Z1875 37),(R u120 Z2790 120),Z3824⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4153,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1169 85),Z2144,(R u121 Z3138 121)⟩,⟨(R u78 Z492 78),(R u21 Z1456 21),Z2372,Z3413⟩,⟨(R u79 Z771 79),Z1653,(R (R Z2563 u58 58) u178 178),Z3642⟩,⟨Z990,(R u101 Z1934 101),(R u120 Z2838 120),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u101 Z1987 101),(R u120 Z2909 120)⟩,⟨(R u78 Z288 78),Z1220,Z2222,Z3210⟩,⟨(R u79 Z543 79),Z1527,Z2414,Z3493⟩,⟨(R u79 Z810 79),Z1783,(R (R Z2618 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4063 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u100 Z2050 100),(R u121 Z2936 121)⟩,⟨Z404,(R u121 Z1280 121),(R u37 Z2290 37),Z3294⟩,⟨Z611,Z1553,Z2444,Z3546⟩,⟨Z900,(R u100 Z1855 100),(R u120 (R u100 Z2679 100) 120),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z469,Z1340,Z2356,Z3327⟩,⟨(R u79 Z657 79),Z1606,(R u121 Z2516 121),Z3608⟩,⟨Z936,(R u101 Z1895 101),(R u120 Z2794 120),Z3868⟩⟩,⟨⟨Z175,Z1187,Z2166,Z3158⟩,⟨(R u78 Z498 78),(R Z1470 u157 157),Z2376,Z3420⟩,⟨(R u79 Z775 79),Z1657,Z2586,Z3649⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1940 101),(R u120 Z2842 120),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4039,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),Z2009,(R u57 Z2924 57)⟩,⟨(R u79 Z331 79),(R u120 Z1224 120),Z2256,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1533,(R u79 Z2418 79),Z3500⟩,⟨(R u78 Z814 78),(R u100 Z1796 100),Z2643,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨(R u1 Z414 1),Z1296,Z2325,(R u120 Z3304 120)⟩,⟨Z615,(R (R Z1576 u15 15) u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3553⟩,⟨(R Z906 u17 17),(R u100 Z1864 100),(R u120 Z2686 120),Z3811⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,(R u21 Z1144 21),Z2117,(R u57 Z3106 57)⟩,⟨Z479,Z1437,(R u78 Z2362 78),Z3353⟩,⟨(R u78 Z719 78),Z1620,Z2545,Z3612⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1907 37),(R Z2804 u117 117),Z3895⟩⟩,⟨⟨(R u100 Z180 100),Z1194,Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),Z1500,Z2387,Z3428⟩,⟨Z796,Z1732,Z2591,Z3665⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u120 Z2887 120),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4048,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R (R Z2034 u36 36) u56 56),(R u57 Z2928 57)⟩,⟨Z369,(R u120 Z1228 120),(R u100 Z2264 100),Z3258⟩,⟨Z570,Z1539,Z2425,Z3506⟩,⟨(R u78 Z819 78),(R u100 Z1800 100),(R u60 Z2649 60),Z3754⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3317⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1582 79),Z2483,Z3561⟩,⟨Z923,(R u100 Z1868 100),Z2770,Z3818⟩⟩,⟨⟨⟨Z152,Z4141,Z152,Z152⟩,(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u78 Z486 78),(R (R Z1445 u91 91) u124 124),(R u78 Z2368 78),Z3376⟩,⟨(R u78 Z723 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2553,Z3635⟩,⟨Z972,(R u37 Z1912 37),Z2825,Z3907⟩⟩,⟨⟨Z184,(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z509,Z1511,Z2399,Z3445⟩,⟨(R (R Z800 u14 14) u15 15),(R u100 Z1750 100),Z2597,Z3689⟩,⟨Z1020,(R u37 Z1970 37),(R u120 Z2893 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4025,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R Z1983 u167 167),(R u120 Z2906 120)⟩,⟨(R (R Z272 u5 5) u14 14),(R u120 Z1217 120),Z2219,Z3207⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1524 u14 14),Z2411,Z3488⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1763 u97 97),Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4056 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u120 Z2047 120),(R u121 Z2933 121)⟩,⟨Z400,(R (R Z1256 u17 17) u27 27),(R u37 Z2281 37),Z3263⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1544,Z2435,Z3524⟩,⟨Z897,(R u100 Z1848 100),(R u120 Z2674 120),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,(R Z2086 u33 33),(R u121 Z2980 121)⟩,⟨Z459,Z1337,(R Z2351 u14 14),Z3323⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1595 79),Z2488,Z3603⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),(R u120 Z2791 120),Z3825⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u85 Z1170 85),Z2156,(R u121 Z3143 121)⟩,⟨Z495,(R u21 Z1458 21),(R u78 Z2373 78),Z3415⟩,⟨(R u79 Z772 79),Z1654,(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨Z992,(R u101 Z1936 101),(R u120 Z2839 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1040,(R u101 Z1995 101),(R u120 Z2910 120)⟩,⟨(R u78 Z290 78),(R u120 Z1221 120),Z2250,Z3211⟩,⟨(R u79 Z545 79),(R u78 Z1529 78),(R u79 Z2415 79),Z3495⟩,⟨(R u79 Z811 79),Z1785,(R (R Z2619 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4064 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),(R u120 Z2051 120),(R u121 Z2937 121)⟩,⟨Z405,Z1288,(R Z2299 u173 173),(R u120 Z3298 120)⟩,⟨Z612,Z1557,Z2450,Z3548⟩,⟨Z901,(R u100 Z1857 100),(R u120 Z2680 120),Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z473,Z1431,Z2358,Z3328⟩,⟨(R u79 Z660 79),Z1608,Z2541,Z3609⟩,⟨Z942,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2795 120),Z3870⟩⟩,⟨⟨(R u100 Z176 100),Z1188,Z2167,Z3166⟩,⟨Z499,(R u85 Z1475 85),Z2382,Z3424⟩,⟨Z777,Z1658,Z2588,Z3651⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),Z2849,(R (R Z3924 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z2011,(R u57 Z2925 57)⟩,⟨(R u79 Z334 79),Z1225,(R u100 Z2258 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u78 Z1536 78),Z2420,Z3501⟩,⟨(R u78 Z815 78),(R u100 Z1797 100),Z2644,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2941 121)⟩,⟨(R u1 Z415 1),Z1305,Z2329,(R u120 Z3305 120)⟩,⟨Z616,(R Z1577 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3557⟩,⟨(R Z908 u17 17),(R u100 Z1865 100),(R u100 Z2689 100),Z3813⟩⟩,⟨⟨⟨Z146,Z4134,Z146,Z146⟩,(R u85 Z1156 85),Z2124,(R u57 Z3111 57)⟩,⟨(R Z480 u14 14),(R (R Z1442 u91 91) u124 124),(R u78 Z2365 78),Z3357⟩,⟨(R u78 Z720 78),(R (R Z1627 u28 28) u160 160),Z2547,Z3613⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1908 37),Z2806,Z3901⟩⟩,⟨⟨Z181,Z1196,Z2181,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z503 78),Z1501,Z2388,Z3430⟩,⟨Z797,(R (R Z1734 u33 33) u36 36),Z2592,Z3666⟩,⟨Z1016,(R u37 Z1960 37),(R u120 Z2888 120),Z3932⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4049,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1066 85),(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z374 u136 136),Z1235,(R u100 Z2267 100),Z3259⟩,⟨Z576,(R u78 Z1540 78),(R u79 Z2426 79),Z3517⟩,⟨Z822,(R u100 Z1801 100),Z2651,Z3755⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3318⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1583,Z2484,Z3598⟩,⟨Z924,(R u100 Z1869 100),Z2771,Z3820⟩⟩,⟨⟨⟨Z155,Z4146,Z155,Z155⟩,(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3129 u53 53)⟩,⟨Z488,Z1447,Z2369,Z3378⟩,⟨(R u79 Z752 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2557,Z3637⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1913 37),(R (R Z2829 u53 53) u56 56),Z3908⟩⟩,⟨⟨(R u100 Z185 100),Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3188⟩,⟨Z512,Z1513,(R Z2404 u15 15),Z3449⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1752 100),Z2600,Z3690⟩,⟨Z1023,(R u37 Z1971 37),(R u120 Z2896 120),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4026,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1037,(R u101 Z1985 101),(R u120 Z2907 120)⟩,⟨(R u78 Z284 78),(R u120 Z1218 120),Z2220,Z3208⟩,⟨(R u79 Z539 79),(R Z1525 u14 14),(R u79 Z2412 79),Z3489⟩,⟨(R u79 Z808 79),Z1765,(R (R Z2615 u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4057 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u100 Z2048 100),(R u121 Z2934 121)⟩,⟨Z401,(R u121 Z1268 121),(R u37 Z2284 37),(R u120 Z3292 120)⟩,⟨Z601,(R u78 Z1545 78),Z2437,Z3525⟩,⟨Z898,(R u100 Z1849 100),(R u100 Z2676 100),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u121 Z2093 121),(R u121 Z2981 121)⟩,⟨Z462,Z1338,(R Z2353 u14 14),Z3325⟩,⟨(R u78 Z651 78),(R u79 Z1599 79),(R u57 Z2490 57),Z3604⟩,⟨(R Z932 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2792 120),Z3854⟩⟩,⟨⟨Z173,(R u85 Z1171 85),Z2164,(R u121 Z3144 121)⟩,⟨(R u78 Z496 78),(R u21 Z1462 21),(R u78 Z2374 78),Z3417⟩,⟨(R u79 Z773 79),Z1655,(R (R Z2566 u58 58) u178 178),Z3645⟩,⟨Z995,(R u101 Z1937 101),(R u120 Z2840 120),Z3917⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4034 u27 27) u91 91),Z35,Z35⟩,Z1041,(R u101 Z1996 101),(R u120 Z2911 120)⟩,⟨(R Z296 u69 69),Z1222,(R u100 Z2251 100),Z3226⟩,⟨Z547,Z1530,Z2416,Z3496⟩,⟨(R u79 Z812 79),(R (R Z1787 u33 33) u36 36),Z2641,Z3745⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R u21 Z1085 21),(R u120 Z2053 120),(R u121 Z2938 121)⟩,⟨Z406,Z1293,(R u101 Z2304 101),(R u120 Z3299 120)⟩,⟨Z613,Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨Z903,(R u100 Z1858 100),(R u100 Z2683 100),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨Z474,Z1432,(R u78 Z2359 78),Z3351⟩,⟨(R u78 Z702 78),Z1609,Z2542,Z3610⟩,⟨Z943,Z1905,Z2796,Z3871⟩⟩,⟨⟨(R u100 Z177 100),Z1190,Z2168,Z3168⟩,⟨Z500,(R u85 Z1487 85),Z2383,Z3425⟩,⟨Z794,Z1712,Z2589,Z3661⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,Z2850,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2020,(R u57 Z2926 57)⟩,⟨(R u79 Z335 79),(R u120 Z1226 120),(R u100 Z2260 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z566,Z1537,(R u79 Z2421 79),Z3503⟩,⟨(R u78 Z816 78),(R u100 Z1798 100),Z2645,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨(R u1 Z417 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3306⟩,⟨Z617,(R (R Z1578 u15 15) u27 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3559⟩,⟨Z920,(R u100 Z1866 100),(R u120 (R u100 Z2692 100) 120),Z3816⟩⟩,⟨⟨⟨Z147,Z4139,Z147,Z147⟩,(R u85 Z1157 85),Z2126,(R u57 Z3112 57)⟩,⟨(R Z481 u14 14),(R (R Z1443 u91 91) u124 124),Z2366,Z3359⟩,⟨(R u78 Z721 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2548,Z3632⟩,⟨Z968,(R u37 Z1910 37),Z2823,(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨(R u100 Z182 100),Z1199,Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),Z1504,Z2390,Z3441⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1735 u33 33) u36 36),Z2593,Z3668⟩,⟨Z1017,(R u37 Z1961 37),(R u120 Z2889 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4050 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 (R u100 Z2043 100) 120),(R u121 Z2930 121)⟩,⟨(R Z375 u136 136),(R u57 Z1242 57),(R Z2272 u124 124),Z3260⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1541,(R u79 Z2427 79),Z3519⟩,⟨Z883,Z1809,(R u60 Z2656 60),Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R u121 Z2977 121)⟩,⟨(R u65 Z434 65),Z1331,Z2341,Z3319⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1587 79),Z2485,Z3599⟩,⟨Z926,(R u100 Z1870 100),(R (R Z2776 u53 53) u56 56),Z3821⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z489,(R u21 Z1449 21),(R u78 Z2370 78),Z3390⟩,⟨(R u79 Z754 79),Z1637,Z2560,Z3639⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1932 101),(R (R Z2830 u53 53) u56 56),Z3909⟩⟩,⟨⟨(R u100 Z186 100),Z1214,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3204⟩,⟨Z516,Z1515,(R Z2406 u15 15),Z3471⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z1753 100),Z2606,Z3691⟩,⟨Z1026,(R u37 Z1972 37),(R u120 Z2899 120),(R (R Z4018 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
