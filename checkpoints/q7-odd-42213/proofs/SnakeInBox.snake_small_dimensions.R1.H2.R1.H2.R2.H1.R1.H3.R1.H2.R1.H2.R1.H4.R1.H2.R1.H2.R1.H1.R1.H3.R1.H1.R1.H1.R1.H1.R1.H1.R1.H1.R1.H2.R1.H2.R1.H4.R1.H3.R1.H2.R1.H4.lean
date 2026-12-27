import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (lf 57349) (lf 32988906012708) (lf 436900846807679008) (lf 1335403)) (node (lf 1187857) (lf 17114325179) (lf 16577650871) (lf 14362132566)) (node (lf 1286173) (lf 14832771277) (lf 3260715) (lf 1286173)) (node (lf 26940786663461) (lf 66526963769369) (lf 10939924496) (lf 26940786663461))) (node (node (lf 1089541) (lf 9076626847213796245654) (lf 60480052543526) (lf 876584)) (node (lf 12147990681) (lf 811075) (lf 68727664902204) (lf 983140)) (node (lf 18143888220177) (lf 1712209) (lf 3195205) (lf 18143888220177)) (node (lf 1532079) (lf 68725987057741) (lf 100065759117336) (lf 1532079))) (node (node (lf 4765048839) (lf 4094124085) (lf 59930162339885) (lf 139650057355316)) (node (lf 47832446984199) (lf 14430036103) (lf 9445881521099734106302) (lf 139654889193596)) (node (lf 123705863905425) (lf 15101206673) (lf 3244369) (lf 123705863905425)) (node (lf 7449485359) (lf 14832738461) (lf 100066027552796) (lf 7449485359))) (node (node (lf 84122371432583) (lf 103916399665309) (lf 1007715) (lf 819267)) (node (lf 118209782145159) (lf 1794253) (lf 3293443) (lf 118209782145159)) (node (lf 55528357404677) (lf 14765670596) (lf 3244397) (lf 55528357404677)) (node (lf 11879702673) (lf 140202833862871) (lf 12214255651) (lf 11879702673)))) (node (node (node (lf 548871) (lf 846777897163571364) (lf 1153045214564941984) (lf 16912449571)) (node (lf 7674638256168252833928) (lf 4228358193) (lf 8389615675) (lf 138552827412566)) (node (lf 414348759850500108) (lf 5436465223) (lf 3211569) (lf 414348759850500108)) (node (lf 26391030841380) (lf 8255152219) (lf 117657408552976) (lf 26391030841380))) (node (node (lf 4630814725) (lf 12416630964) (lf 1925227) (lf 17046683688)) (node (lf 12147990661) (lf 1859779) (lf 1153060609606910172) (lf 1925222)) (node (lf 6509830173) (lf 15101206735) (lf 3162439) (lf 6509830173)) (node (lf 4094042157) (lf 12839366271999406604316) (lf 123155503644696) (lf 4094042157))) (node (node (lf 10134610055) (lf 68723570860061) (lf 16980484269) (lf 123157516910646)) (node (lf 10268893319) (lf 114362498449544) (lf 9408965512754617893054) (lf 10268893319)) (node (lf 417827) (lf 6107619411) (lf 3162451) (lf 417827)) (node (lf 11879702695) (lf 53332690034775) (lf 123155772080156) (lf 11879702695))) (node (node (lf 10268778629) (lf 139100905971885) (lf 811059) (lf 876611)) (node (lf 48380659310614) (lf 1925327) (lf 3326221) (lf 48380659310614)) (node (lf 1368103) (lf 423386749323591702) (lf 3162479) (lf 1368103)) (node (lf 3691421747) (lf 17114603743) (lf 1335363) (lf 3691421747)))) (node (node (node (lf 1335429) (lf 34088551858198) (lf 6913040483) (lf 12080021544)) (node (lf 5570224147) (lf 4161241136) (lf 16980599003) (lf 15033262176)) (node (lf 14966595727) (lf 7449731143) (lf 3178813) (lf 14966595727)) (node (lf 385069) (lf 14832853147) (lf 9664659472) (lf 385069))) (node (node (lf 1351813) (lf 4228358203) (lf 1007723) (lf 117659824472116)) (node (lf 810733705035399300) (lf 1613957) (lf 1153060608667254972) (lf 983147)) (node (lf 6509830161) (lf 123709085573265) (lf 3162443) (lf 6509830161)) (node (lf 7315365933) (lf 16980353243) (lf 15771828248) (lf 7315365933))) (node (node (lf 13356032135) (lf 4094009373) (lf 13503516619794991923246) (lf 15772074038)) (node (lf 118207768879239) (lf 876621) (lf 17249050849) (lf 118207768879239)) (node (lf 1466531) (lf 1794259) (lf 3277149) (lf 1466531)) (node (lf 16040583343) (lf 69825498701903) (lf 15771861020) (lf 16040583343))) (node (node (lf 86321394720901) (lf 8523341883) (lf 2023635) (lf 983107)) (node (lf 12416458905) (lf 1679437) (lf 3293467) (lf 12416458905)) (node (lf 56627600613383) (lf 999917328870719638) (lf 3309935) (lf 56627600613383)) (node (lf 3691405331) (lf 140202699579599) (lf 15033172003) (lf 3691405331)))) (node (node (node (lf 1597575) (lf 135802102669463) (lf 55531914428452) (lf 14362001448)) (node (lf 1728659) (lf 1597507) (lf 2072701) (lf 139653010145376)) (node (lf 999903581619568790) (lf 4058707078566841466894) (lf 3277119) (lf 999903581619568790)) (node (lf 876591) (lf 1810525) (lf 10200834072) (lf 876591))) (node (node (lf 2617319431) (lf 12819341499) (lf 2056427) (lf 12080472116)) (node (lf 30238247673863) (lf 12027664488512300269574) (lf 69827176546366) (lf 17046683755)) (node (lf 10805780625) (lf 14027432081) (lf 3293515) (lf 10805780625)) (node (lf 15906349229) (lf 15101304989) (lf 10469269532) (lf 15906349229))) (node (node (lf 13745036271621) (lf 68723570810925) (lf 2105583) (lf 14362001475)) (node (lf 118209782145171) (lf 745539) (lf 3195139) (lf 118209782145171)) (node (lf 29139809902597) (lf 14698569875) (lf 3318163) (lf 29139809902597)) (node (lf 3288703017) (lf 123710025195735) (lf 327715) (lf 3288703017))) (node (node (lf 918828892453707908) (lf 69823216705591) (lf 1728691) (lf 17046683715)) (node (lf 12550643867) (lf 5436448781) (lf 3326247) (lf 12550643867)) (node (lf 88859811084653856798556166) (lf 9076798001593970114710) (lf 3219847) (lf 88859811084653856798556166)) (node (lf 12550856883) (lf 9371954918371161194702) (lf 835619) (lf 12550856883))))) (node (node (node (node (lf 286725) (lf 4026966066) (lf 436899747296051232) (lf 1925283)) (node (lf 7674566190327676371080) (lf 140200551833775) (lf 2056315) (lf 14362173526)) (node (lf 51131384569883) (lf 13758931085) (lf 3309867) (lf 51131384569883)) (node (lf 22542605918217) (lf 1794139) (lf 9664004112) (lf 22542605918217))) (node (node (lf 872488965) (lf 9076653869361651826838) (lf 56631426072614) (lf 1925160)) (node (lf 1286297) (lf 1614019) (lf 68727664771132) (lf 16912449636)) (node (lf 2214830105) (lf 53331750412305) (lf 3227973) (lf 2214830105)) (node (lf 1925295) (lf 53332555702301) (lf 10201096216) (lf 1925295))) (node (node (lf 10134560903) (lf 4094124061) (lf 13429720636300764741676) (lf 12214362166)) (node (lf 10256777044238822162438) (lf 963883583311200390) (lf 9445881521099733975230) (lf 10256777044238822162438)) (node (lf 1335331) (lf 1712273) (lf 3260753) (lf 1335331)) (node (lf 4228243495) (lf 16980353181) (lf 10469531676) (lf 4228243495))) (node (node (lf 9731907719) (lf 139100906021045) (lf 1007699) (lf 1597540)) (node (lf 1253401) (lf 1925325) (lf 3326211) (lf 1253401)) (node (lf 55528894275589) (lf 1761367) (lf 3260781) (lf 55528894275589)) (node (lf 11879686289) (lf 15101321431) (lf 12215148598) (lf 11879686289)))) (node (node (node (lf 548883) (lf 1499191) (lf 9445746397716005126304) (lf 16912769148)) (node (lf 1204243) (lf 4228358177) (lf 8523833435) (lf 139652339056726)) (node (lf 14832345229) (lf 6376005711) (lf 3227955) (lf 14832345229)) (node (lf 22542538801160) (lf 6241869851) (lf 123154966773776) (lf 22542538801160))) (node (node (lf 1122437) (lf 12416630936) (lf 893035) (lf 100067638165556)) (node (lf 1286277) (lf 1613893) (lf 1153060609606910140) (lf 983142)) (node (lf 2214797329) (lf 1712335) (lf 3227975) (lf 2214797329)) (node (lf 7315267629) (lf 12839492372788972978204) (lf 10201366552) (lf 7315267629))) (node (node (lf 11208351879) (lf 4094074925) (lf 1957999) (lf 12214632502)) (node (lf 12282175639) (lf 647245) (lf 17249067261) (lf 12282175639)) (node (lf 811043) (lf 5839151123) (lf 3277139) (lf 811043)) (node (lf 12819226791) (lf 69825498701915) (lf 10469802012) (lf 12819226791))) (node (node (lf 10268844169) (lf 139100905906333) (lf 679987) (lf 1925187)) (node (lf 396334361072549896) (lf 1794243) (lf 3162391) (lf 396334361072549896)) (node (lf 30239724216359) (lf 396364601467912214) (lf 3211631) (lf 30239724216359)) (node (lf 3959857203) (lf 140202699612375) (lf 1597603) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 30239925518358) (lf 128658095751330) (lf 12214255656)) (node (lf 1237139) (lf 4161241120) (lf 16980598971) (lf 15772418144)) (node (lf 12819030159) (lf 5302181903) (lf 3277117) (lf 12819030159)) (node (lf 368675) (lf 16846151899) (lf 138548129792016) (lf 368675))) (node (node (lf 1613957) (lf 4094124083) (lf 1941739) (lf 123157382692916)) (node (lf 1237015) (lf 1630279) (lf 2089087) (lf 1925240)) (node (lf 10805813401) (lf 14027448465) (lf 3195211) (lf 10805813401)) (node (lf 12685025453) (lf 14832853149) (lf 10201530392) (lf 12685025453))) (node (node (lf 1122313) (lf 8389107757) (lf 13503584176538449985582) (lf 12214796342)) (node (lf 118209782161559) (lf 647235) (lf 141304291885280) (lf 118209782161559)) (node (lf 1859747) (lf 1728659) (lf 3293533) (lf 1859747)) (node (lf 1450033) (lf 69825364451415) (lf 10469965852) (lf 1450033))) (node (node (lf 95118293082253) (lf 4228309039) (lf 2023603) (lf 1597560)) (node (lf 828750302635278472) (lf 5436448837) (lf 3178789) (lf 828750302635278472)) (node (lf 56628540203047) (lf 1108007568553951382) (lf 3342703) (lf 56628540203047)) (node (lf 92484965266054652776169490) (lf 14967038159) (lf 15033720928) (lf 92484965266054652776169490)))) (node (node (node (lf 1335443) (lf 7010591510958326464662) (lf 59380406452260) (lf 15033172008)) (node (lf 1253523) (lf 565315) (lf 68727731888189) (lf 835684)) (node (lf 999903581619568782) (lf 14966989007) (lf 3309887) (lf 999903581619568782)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 10939990040) (lf 10994736881380318609442))) (node (node (lf 4764803079) (lf 12819325083) (lf 1941613) (lf 15772057652)) (node (lf 47830433718279) (lf 12027736546106338197510) (lf 69827176415294) (lf 17047576702)) (node (lf 15100813465) (lf 15101206733) (lf 3342667) (lf 15100813465)) (node (lf 1433647) (lf 123709890863261) (lf 10940022812) (lf 1433647))) (node (node (lf 22541666164741) (lf 68723570810909) (lf 2105521) (lf 14362894422)) (node (lf 12282159239) (lf 12175328519692063703106) (lf 3227907) (lf 12282159239)) (node (lf 55528894308389) (lf 14832787653) (lf 3342687) (lf 55528894308389)) (node (lf 3288702993) (lf 140202833862875) (lf 1335336) (lf 3288702993))) (node (node (lf 9731956871) (lf 69823216672815) (lf 1126035161941164210) (lf 17047249022)) (node (lf 14698127515) (lf 6241755205) (lf 3162411) (lf 14698127515)) (node (lf 88859811120685952352403462) (lf 66526963769431) (lf 83572547584016) (lf 88859811120685952352403462)) (node (lf 12282388627) (lf 1843297) (lf 1335398) (lf 12282388627))))) (node (node (node (node (lf 155655) (lf 3557179428) (lf 1153045214564942032) (lf 983075)) (node (lf 7674638247921714299016) (lf 17114325175) (lf 8523849851) (lf 15772336214)) (node (lf 51131384569869) (lf 14832738445) (lf 3326251) (lf 51131384569869)) (node (lf 26940786663433) (lf 6376104027) (lf 98965710602256) (lf 26940786663433))) (node (node (lf 2483101701) (lf 9076653868811560468630) (lf 60480052314150) (lf 983080)) (node (lf 1253509) (lf 1630403) (lf 563017030879117372) (lf 17046683748)) (node (lf 53328528777241) (lf 53331750395921) (lf 3293509) (lf 53328528777241)) (node (lf 1053944579064430754) (lf 68725987057693) (lf 13087473688) (lf 1053944579064430754))) (node (node (lf 11208302727) (lf 8389107771) (lf 13429788191944845393964) (lf 13087719478)) (node (lf 100615582834835) (lf 1630405) (lf 9445881521099197104318) (lf 100615582834835)) (node (lf 303139) (lf 15101206673) (lf 3293521) (lf 303139)) (node (lf 7449468967) (lf 9298167940976811278492) (lf 13087506460) (lf 7449468967))) (node (node (lf 10268778631) (lf 139100906021021) (lf 1007667) (lf 835651)) (node (lf 18143619768329) (lf 1695939) (lf 3350935) (lf 18143619768329)) (node (lf 88255274414894044026257412) (lf 52232641372183) (lf 3309933) (lf 88255274414894044026257412)) (node (lf 97318457409680) (lf 140202833862863) (lf 548899) (lf 97318457409680)))) (node (node (node (lf 9518817198302440767492) (lf 34638307581975) (lf 1153045214564843680) (lf 17046683683)) (node (lf 1812127763) (lf 4228259873) (lf 8523833403) (lf 15033204832)) (node (lf 12819112087) (lf 7449747535) (lf 3277107) (lf 12819112087)) (node (lf 26391030841352) (lf 6376087579) (lf 9664495632) (lf 26391030841352))) (node (node (lf 1155205) (lf 12416614552) (lf 909419) (lf 12080144436)) (node (lf 1482909) (lf 1459208065340948484) (lf 1153060609606779068) (lf 16912449638)) (node (lf 53328528744465) (lf 14027448465) (lf 3293511) (lf 53328528744465)) (node (lf 4094009381) (lf 15101305051) (lf 10201382936) (lf 4094009381))) (node (node (lf 11208417415) (lf 4094074909) (lf 69826438291535) (lf 12214648886)) (node (lf 14429659287) (lf 630851) (lf 141304359002337) (lf 14429659287)) (node (lf 1351843) (lf 12470404365078690807826) (lf 3342675) (lf 1351843)) (node (lf 11745419407) (lf 53332690001999) (lf 10469818396) (lf 11745419407))) (node (node (lf 684626317392527492) (lf 1564735) (lf 67076786634802) (lf 1597547)) (node (lf 48380659310600) (lf 1925339) (lf 3277079) (lf 48380659310600)) (node (lf 56628003282983) (lf 423386749323493398) (lf 3244399) (lf 56628003282983)) (node (lf 3557187603) (lf 14967070935) (lf 14362001443) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 34088551759894) (lf 59380406698052) (lf 548904)) (node (lf 1269907) (lf 4161142816) (lf 17114816731) (lf 15033368672)) (node (lf 855771900466610318) (lf 7449862223) (lf 3309885) (lf 855771900466610318)) (node (lf 483373) (lf 14967070875) (lf 139647641436176) (lf 483373))) (node (node (lf 1105927) (lf 8254890043) (lf 1958123) (lf 12080414772)) (node (lf 30238247673875) (lf 56630687948871) (lf 69826438225983) (lf 16912449643)) (node (lf 10805813393) (lf 15101206733) (lf 3244363) (lf 10805813393)) (node (lf 11879686285) (lf 15101305037) (lf 138548666662936) (lf 11879686285))) (node (node (lf 13745036271623) (lf 8389107741) (lf 17114718415) (lf 138550679928886)) (node (lf 12282159251) (lf 745551) (lf 3162371) (lf 12282159251)) (node (lf 29140078370853) (lf 14698602707) (lf 3162463) (lf 29140078370853)) (node (lf 3288719401) (lf 69825364418639) (lf 138548935098396) (lf 3288719401))) (node (node (lf 112710479126669) (lf 8523341879) (lf 2056403) (lf 16912449603)) (node (lf 1270064576834265106) (lf 6241787981) (lf 3227943) (lf 1270064576834265106)) (node (lf 56628540137479) (lf 1108003719927611542) (lf 3252619) (lf 56628540137479)) (node (lf 12282405043) (lf 17114587351) (lf 819235) (lf 12282405043)))) (node (node (node (lf 1597587) (lf 9076653869361651925158) (lf 61029808136231) (lf 819240)) (node (lf 1286291) (lf 581699) (lf 68726792364093) (lf 876644)) (node (lf 999903581619536014) (lf 14027448463) (lf 3350935) (lf 999903581619536014)) (node (lf 1532077) (lf 53332555816989) (lf 10200875032) (lf 1532077))) (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 68726792429645) (lf 12080578612)) (node (lf 47832447000599) (lf 14430101703) (lf 69826371108926) (lf 16912449656)) (node (lf 15100813457) (lf 123709085556881) (lf 3178833) (lf 15100813457)) (node (lf 3288719399) (lf 139103322218653) (lf 10469310492) (lf 3288719399))) (node (node (lf 22541666230281) (lf 68723570745373) (lf 1712305) (lf 15033172035)) (node (lf 14429642887) (lf 1695949) (lf 3252619) (lf 14429642887)) (node (lf 55528088969221) (lf 1728709) (lf 3178861) (lf 55528088969221)) (node (lf 3288670225) (lf 15101321435) (lf 12080021539) (lf 3288670225))) (node (node (lf 11745239183) (lf 11732696719070832541742) (lf 17114783959) (lf 123159664394326)) (node (lf 120407060603027) (lf 7315497029) (lf 3195179) (lf 120407060603027)) (node (lf 100067236438178) (lf 53332287348761) (lf 85771570872336) (lf 100067236438178)) (node (lf 1482805) (lf 436900847076180048) (lf 876579) (lf 1482805))))) (node (node (node (node (lf 286727) (lf 4026966052) (lf 1013431976714698912) (lf 1335416)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 8389615707) (lf 14362280022)) (node (lf 270233571774644236) (lf 1695823) (lf 3178801) (lf 270233571774644236)) (node (lf 26940786647049) (lf 6241869907) (lf 13087408144) (lf 26940786647049))) (node (node (lf 4630585349) (lf 101717107974297) (lf 495452590436827174) (lf 16912449576)) (node (lf 1482905) (lf 1728707) (lf 68726725247036) (lf 876646)) (node (lf 2214830097) (lf 1513254010252525584) (lf 3342661) (lf 2214830097)) (node (lf 3288703013) (lf 68725718491165) (lf 117657945423896) (lf 3288703013))) (node (node (lf 13355786375) (lf 68723570860085) (lf 16980484301) (lf 117659958689846)) (node (lf 118207768879251) (lf 1712327) (lf 9445881518900173848766) (lf 118207768879251)) (node (lf 319523) (lf 1728595) (lf 3342673) (lf 319523)) (node (lf 7449600047) (lf 1826911) (lf 117658213859356) (lf 7449600047))) (node (node (lf 9731907717) (lf 103915996946589) (lf 811091) (lf 1597542)) (node (lf 48930482233367) (lf 1794255) (lf 3178761) (lf 48930482233367)) (node (lf 94569074278532) (lf 423386749323591750) (lf 3342701) (lf 94569074278532)) (node (lf 1466419) (lf 15101321423) (lf 1597475) (lf 1466419)))) (node (node (node (lf 1106053) (lf 34088551858214) (lf 1153045214430625952) (lf 17046986878)) (node (lf 3422740499) (lf 4094042145) (lf 17114833147) (lf 15033221216)) (node (lf 12819112079) (lf 6375989319) (lf 3309875) (lf 12819112079)) (node (lf 26391030824968) (lf 14967087323) (lf 15771762704) (lf 26391030824968))) (node (node (lf 13221601413) (lf 1531963) (lf 876643) (lf 13087703092)) (node (lf 1482885) (lf 1679557) (lf 1139548160517701820) (lf 17046683750)) (node (lf 6509830169) (lf 15101206735) (lf 3342663) (lf 6509830169)) (node (lf 7315234853) (lf 139103322218715) (lf 10201423896) (lf 7315234853))) (node (node (lf 13355901063) (lf 8389107765) (lf 69826438291503) (lf 12214689846)) (node (lf 100615582834823) (lf 745549) (lf 17249067233) (lf 100615582834823)) (node (lf 1368227) (lf 1761491) (lf 3178845) (lf 1368227)) (node (lf 16040452263) (lf 69825498701911) (lf 10469859356) (lf 16040452263))) (node (node (lf 9887797121270329483268) (lf 4228341815) (lf 2056439) (lf 1925315)) (node (lf 10805780631) (lf 1053962173398220994) (lf 3277083) (lf 10805780631)) (node (lf 56628540153895) (lf 1108007568553951430) (lf 3285391) (lf 56628540153895)) (node (lf 3959873587) (lf 17114587355) (lf 14362632278) (lf 3959873587)))) (node (node (node (lf 1335431) (lf 135802505339063) (lf 59380406698020) (lf 1597480)) (node (lf 1466515) (lf 4026925088) (lf 17114816699) (lf 138553498501216)) (node (lf 999887088542466190) (lf 7449731087) (lf 3211583) (lf 999887088542466190)) (node (lf 385059) (lf 9224371956933029675162) (lf 85772107743256) (lf 385059))) (node (node (lf 1543577607) (lf 4228341811) (lf 1925347) (lf 12080431156)) (node (lf 47830433718291) (lf 56630687883271) (lf 69827176546398) (lf 16913358972)) (node (lf 15100813469) (lf 1712333) (lf 3260747) (lf 15100813469)) (node (lf 15906218149) (lf 16980386013) (lf 139648178307096) (lf 15906218149))) (node (node (lf 22541666164743) (lf 33538661785629) (lf 17114718383) (lf 139650191573046)) (node (lf 14429642899) (lf 876623) (lf 3187075) (lf 14429642899)) (node (lf 55528357437477) (lf 14430134419) (lf 3211615) (lf 55528357437477)) (node (lf 3288719377) (lf 12913288357382577635406) (lf 139648446742556) (lf 3288719377))) (node (node (lf 112711552868493) (lf 8523341871) (lf 2056371) (lf 16913031292)) (node (lf 10537361555) (lf 7315529805) (lf 3260711) (lf 10537361555)) (node (lf 88858040197222780681601030) (lf 1108007568553853078) (lf 3187075) (lf 88858040197222780681601030)) (node (lf 12550840499) (lf 17114587343) (lf 1335396) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 9076653869361651925142) (lf 60480052543558) (lf 835624)) (node (lf 1482899) (lf 680003) (lf 68727664902236) (lf 1925220)) (node (lf 1318945) (lf 8781650092566125265038) (lf 3178821) (lf 1318945)) (node (lf 1925293) (lf 68725718605853) (lf 98966247473176) (lf 1925293))) (node (node (lf 4764917767) (lf 1548349) (lf 68726792429613) (lf 138550545711156)) (node (lf 47832446984211) (lf 13893165191) (lf 9445881521099734106334) (lf 17046683768)) (node (lf 123705863938193) (lf 1843409) (lf 3211601) (lf 123705863938193)) (node (lf 4228259887) (lf 16980353229) (lf 98966515908636) (lf 4228259887))) (node (node (lf 9739988966106397196292) (lf 95509714816837451367415836) (lf 1153052362329948336) (lf 15033983072)) (node (lf 14429905047) (lf 1679555) (lf 3260675) (lf 14429905047)) (node (lf 55528894341157) (lf 1810629) (lf 3195245) (lf 55528894341157)) (node (lf 11215841098488869093392) (lf 123710025162959) (lf 12080930868) (lf 11215841098488869093392))) (node (node (lf 13892722831) (lf 140200551866551) (lf 17114783927) (lf 14362116182)) (node (lf 981886983818403986) (lf 7315628109) (lf 3244331) (lf 981886983818403986)) (node (lf 95668720124038) (lf 66526426882073) (lf 9663963152) (lf 95668720124038)) (node (lf 33538661834789) (lf 436900847076180000) (lf 1925155) (lf 33538661834789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0e15a83cd06cd 0x86e10d84730445 0x12ea111c4850975 0xfc41b746c588c6) (w 0x16c00646c788fa 0x119410846c980ae 0xf9c1ee82ee8d97 0x1b3e23583688d9b)) (q (w 0x12a2368c1e90421 0x11f41b946d3891e 0x128a36bc0cd0dab 0x11c41bb46d9890a) (w 0xf7c15e837186e2 0x1b6e126820286ef 0x107a27bc56f09ed 0x15e429946dd8822))) (q (q (w 0x158e2b785628dbf 0x12b2370c33f0809 0xdec20046e3891e 0xd3c1fa86d48dcb) (w 0x11fc142821e8dcf 0x1bae23184b68dd3 0xabc1b046ed86ce 0x1bc624784aa8ddf)) (q (w 0x12ea379c2c106e1 0x29c2df46f584ea 0x1be619f840e8def 0x184237dc1e90409) (w 0x29c31e46fd814e 0x1c0605386408dff 0xb6c28185590a71 0xc5c37647038336)))) (q (q (q (w 0xb0400f43138626 0xe6411f84ac862f 0x1412376c109020e 0x87a282c19b09ca) (w 0xfd436b470588fe 0x1bde05186f68daf 0x19ce3038673003d 0x692383c2c106e9)) (q (w 0xa9418b427f84fe 0x1c2621d84b0862f 0x12ea385c3e306e1 0x11e4110470d8916) (w 0x140c0cd470f88e2 0x1c461f4840c8a07 0x3f41cb47138276 0x1b141b440fd86b2))) (q (q (w 0xe9412d84a286b3 0x1c5e0f482028e2b 0x83a38cc15b040d 0x7a4107471b84ea) (w 0x1c7e23284a28e3b 0x15aa390c26d041d 0x1144391c2db0dbe 0x12fe24784be8e4b)) (q (w 0x3427f857509b5 0x98c13481a48e4f 0x1ca612a84a284c7 0x105a395c1e90401) (w 0xf3c1b3472d88c2 0x99413581a48e5f 0x138e27284e284cb 0x1c72272c15b0311))))) (q (q (q (q (w 0x124423d473184ea 0x125e24b81a48e67 0x1cd626e84db0019 0x15ca39bc05d01d5) (w 0x2cc07447398a0a 0x1cf617e849e8e77 0x66a39fc1f50411 0x13fc0cd47278e4e)) (q (w 0x1d06230841489ff 0x69229ac53505b5 0xe5a130c26704c2 0x3ee24a83ef01f6) (w 0x99e26e84db0d91 0x3226dc4650975 0xffa26ac4d709aa 0x2f41b544d7824a))) (q (q (w 0x125e21c849689bb 0x1302364c0b901d5 0x9c439c4743891e 0x12dc25d81c708a2) (w 0x13ce2bb84f28e73 0x13223a2c46b06d5 0x79c1014747850a 0x7a412782028e93)) (q (w 0x1c5624287148e97 0x1d3630c83cf0c51 0x1d3e2ac8545064d 0x155a3a8c34f06e5) (w 0x1b7e1eb82db0dbe 0x101a3a9c1dd052d 0x48c14b475587c6 0x11a420b475784aa)))) (q (q (q (w 0x1f40434759840a 0x59427984fa8eb7 0xd5c1ba41658336 0x1d7624080d909e7) (w 0x14fc290c5790a41 0x13c02882208ebf 0x113422787028ec3 0x1d9623384228ec7)) (q (w 0x1c3c10f81cb02fd 0xe4407f476788f2 0x1da619a840e8723 0x1b32252c43f0949) (w 0x1032366c62f0c76 0x974252476b87c6 0x12963b2836a84bb 0x1ada07cc0f90479))) (q (q (w 0x138c006423d8956 0x1d961ec837089c7 0x9fa3b6c07b010d 0x73c10e427f8506) (w 0x1dbe20884208507 0xc7a3b8c4110845 0x121425c477380fe 0x7d406586e88eeb)) (q (w 0x69414084c28eef 0x11bc2634779892e 0x53c0be44c5898a 0xb0e15282c282fb) (w 0x5fa209c2a90825 0x5340b3417f829e 0x59e1138776829b 0x110a222c42b0889)))))) (q (q (q (q (q (w 0x51c0bb44438856 0x5ee0a3817a82ef 0x7ca0bcc14702f1 0xa7c1a641f38292) (w 0xae614e82b8869b 0x114a15dc29d0575 0xa6c1564453885a 0x11462168450855b)) (q (w 0xc4a263c4710ecd 0x10b43b1431387aa 0x1386270800c8ec7 0x3226cc4d90019) (w 0x13ec0cd400d89be 0x13ee27e819a89bf 0x7ca0cdc5010335 0x14340f944fd8a16))) (q (q (w 0x7ce28781f28a03 0xb6a285c53105b5 0x14dc16d450d8a66 0x14c629c82da8a1f) (w 0xd3216dc53b05b5 0x15341a645338a96 0xd362a4834c8a6f 0x14a2275c57709d5)) (q (w 0x15dc2aa45298aee 0x14ee2bb85688a73 0x142a26fc57709bd 0x15dc1a6450b8aee) (w 0x15262bc855e869b 0x13ea26cc57909b1 0x15e428644fb8af2 0x13d62ba84f48a1b)))) (q (q (q (w 0x14aa291c5750a45 0x15d427e452b8aea 0x150e2b7854289fb 0x66a006c56f0019) (w 0x15bc287419b8ade 0x13c62ac84f08a1f 0x14b2292c5590a49 0x15642a2452d8ab2)) (q (w 0x152e2ac85528a8b 0x14c2270c55909c1 0x147427c45318ab2 0x13a628e84e889f3) (w 0x7a28ec66f003d 0xa9c00f42e585ca 0xa8e151801e854f 0x7a2a6c5e7003d))) (q (q (w 0xa6400f45538cda 0xa96152801e8533 0x7a154c2a9003d 0xbac00f42df85be) (w 0x155630b801e85d7 0x7a2acc663003d 0x19ec00f455f8cee 0x15be32d801e8ad3)) (q (w 0x7a2bac645003d 0x169400f45778cce 0x169632f801e8af3 0x7a2f3c62f003d) (w 0x171400f45878b0e 0x7600e82ee803f 0xbba2e2c5eb05dd 0x6417740138026))))) (q (q (q (q (w 0xbbe30185c48033 0x104a28ec6030a39 0x50c2a6441382a6 0x154e30085528a9b) (w 0xaa214cc5e90531 0x176c2aa42a982a6 0x15662fb85588aab 0x15a22afc60b0abd)) (q (w 0x17bc2b745698c1e 0x15d62f185748adf 0x15e22bbc5fb0aed 0x17cc2d245798b36) (w 0x17162ef85e68b4b 0x7a2c0c5810b0d 0x56c3ac401f8b76 0x179e0ad841a8b0f))) (q (q (w 0x17a6126824f0ba9 0x17ae0f681eb0e4d 0x180e103820302b2 0x4c00c801d0ce5) (w 0xf9400c46178d66 0x6e4256462f87b6 0x196e12682968c8b 0x197e04d80a50aa9)) (q (w 0x10ac0d582fd0e05 0x16fa331c4170832 0x1012333c24f04aa 0x19be1f2866d865e) (w 0x31606780c50b89 0x1c9a067c0310411 0x130a33bc16d02e2 0x6dc0a6467b891e)))) (q (q (q (w 0x12b423b82090062 0x2d439a40318962 0x1c361e5870c836f 0x3e2393c16f0edd) (w 0x8340c640f983ee 0x5140c441f781d6 0x342764759828e 0x7c410844ed8186)) (q (w 0xf2c1ff4767816a 0x1dee23e867a8eef 0x12b23bec46b0421 0x66c289477f8926) (w 0xe743bb478184be 0xc0e18180788eef 0x105420b815d0559 0x3a23c2c4610f07))) (q (q (w 0x99c27f4787816a 0xa54137827303ee 0x1e1c3ac829704a2 0x1e260d8878084cf) (w 0x108a3c5c0df06e5 0xaf4363478d82de 0x1e3e1df86ee8d8f 0x1e461f983ed0c2d)) (q (w 0x1e3c24080df06e6 0x11941074793869e 0x4c00c85688f2b 0x19c04447978d76) (w 0x18c3b6479980e2 0x52c20b85f48edb 0x2e40db479b828a 0x1bce06e86f2836f))))))) (q (q (q (q (q (q (w 0x128435a479d8ce6 0x127a3cfc42b0862 0x37438347a18862 0x106c02d82ac8f47) (w 0x7bc23647a5831e 0x1ea61f983708f4f 0x9243d5c4890945 0x1eb623e84c88493)) (q (w 0x1ebe3cc876d0ce5 0x1ec606b80dd0ce5 0x1ece0df81c10971 0x1ed60df81c10979) (w 0x62a3dbc44b08bd 0x1ee602b80eb007a 0x1eee285855d0889 0x1ef621581ab05ee))) (q (q (w 0x6ac3ddc42b0f75 0x6f43ca87b28f7f 0x142c29e4795837e 0x9e410747c1864e) (w 0x143415087828f87 0x1f16193853f0a42 0x1f0a3e3c1ab0889 0x106426f818103de)) (q (w 0x179414d82a10aba 0x1f0e21587bb088a 0x1f2615684e30a4d 0x1f1c3e2842f0f05) (w 0xc9c29f85210a92 0x1f2e24087508f8b 0x106c3e6c18701d9 0x1f1417982f70f9f)))) (q (q (q (w 0x1f4e02e80ec8fa3 0xc2c1c083cb0fa2 0x1f5626584be8fa3 0x1d423ebc2850cf5) (w 0x19343ecc48101be 0x15243e387830822 0xf1c193853f0a42 0x2cc3a847db8616)) (q (w 0x61c32680eb0902 0xbdc20a841b0822 0xf1c1c087db05e6 0x3ac0c282128fb7) (w 0x1f7e02d80ec8fbb 0x1f7405a80b909b2 0x1f1c3cd878308d2 0x14fc16c85210a92))) (q (q (w 0xf5a3f0c3270f8a 0x2d405c84d90aae 0x1e6c234815d0fba 0xbcc17b84150836) (w 0x1f6c3f082cd059e 0x1d422abc30b0702 0x7742ab47db88fa 0x4bc1ff84030fa2)) (q (w 0x10bc20b45578702 0x8dc27e84fe8fa3 0x10d40e782628fbb 0x114425c41cf829e) (w 0x1f8e23484228fc3 0x2bc07080d90abd 0x10ac3d047e58ea2 0x134c3db84b88f43))))) (q (q (q (q (w 0x12cc24c81d30512 0x104423647b7890a 0x127c21d87b68fcf 0xc841fd84850db2) (w 0x129a3dbc3810806 0x1fae21f87e98352 0x127a3d5c2450f55 0x1fb621e82f30e82)) (q (w 0xc2c3d0874f0a05 0xe043d584030fda 0x1d7e3af83268fdf 0x5140a58419055a) (w 0x1fac0ea87ef0006 0x4bc20187ed0616 0x1f6c35747eb8702 0x155c0ee87ea8fe3))) (q (q (w 0x1fae09783fe8aaf 0x108a2abc3810aae 0x6f43b747f3807e 0x104420b47f58382) (w 0xc3c18a841e8fef 0x1fee29382ac8ff3 0xab23f9c03d0fe5 0xfd436047fd85e6)) (q (w 0x200620884148fff 0xb3e16a82cf064d 0x105c0ca82ff0f75 0xbfc20d41958cc6) (w 0x37c112480385f6 0x157427580c2900b 0x13ae17f87be8187 0x1f82403c12f0f99)))) (q (q (q (w 0x1c0c28682710ad6 0x105c3fb8461085e 0x1e6c40387e19006 0x155c1c283d109d6) (w 0x20260ec81d50702 0x1f1c405c5050acd 0x10b425b480d8856 0xe04403480f8862)) (q (w 0x13ac138870c900f 0x118439c44eb901a 0x203c27584170fee 0x1184406841689d7) (w 0xc3425e84b704e2 0xab2275c2f509d6 0x10643e385650a4a 0x13ac001814b0f36))) (q (q (w 0x202420082f5100e 0x75409783810aae 0x10443c1452583b2 0x9c424684b908a2) (w 0x14d4381856b0a46 0x123425d45238a1a 0x201c275478384e2 0x30c07544eb8802)) (q (w 0x10540c387c70f86 0xa8416682d90832 0xb4c004800b0536 0x4bc0ea81d90a4a) (w 0xe1436f40098702 0xb6620887f28187 0xe14061842f0329 0x1f1c20d40c39006)))))) (q (q (q (q (q (w 0x14fc2908549055a 0x200c0618401064e 0x6561c080e88187 0x1aba290c7f702f5) (w 0xa4a292c6ad0996 0x12b41368549847e 0x1ab4357848f0ef6 0xf1c18787710a4a)) (q (w 0x73c11246df8732 0x8fc149826d0e86 0x1ab4357848f095a 0x193424081f50a4a) (w 0x1b7c20083090ee2 0xe6407681850186 0x7540ca80b30702 0x201c3ef812f03ba))) (q (q (w 0xe0409780090aae 0x1f1c3e4841a8187 0x1f7c40184e30ace 0x1f343dc8195016a) (w 0xe0409785570186 0x123c21d84a88187 0x18343cd81958996 0x65420a41cf8c12)) (q (w 0xa6c15086750cf2 0xe6400481cf0186 0xc3425b40098aae 0x1f42061c3d10802) (w 0x6a425041958856 0x9c414941cf887e 0x1f84381849d0a4b 0x4bc06187cd032a)))) (q (q (q (w 0x73c3d9839b0742 0x170a36fc381090a 0x2b42dc477b815a 0x1d063a084a08b73) (w 0x1f0e1eb83270801 0x106a3e3c12f01d9 0x9f41568293093a 0x13ec26f85170a3e)) (q (w 0xfd435747cd832a 0x1f3424487e70fe2 0xe842768091011e 0x1ee41d285b90ef6) (w 0x1f7c0598381025e 0x4bc0748381025e 0x9bc10740918702 0x1064281818508d2))) (q (q (w 0x6543e484e101da 0x1f7c05a81d903aa 0x7643dc809101d2 0x1b7c1d0812f03aa) (w 0xe041d2877b0b72 0x262ab8009100e 0x24621f872d039d 0x2bc160809f0ab1)) (q (w 0x2cc0c2c34f06ea 0x3a43258481039f 0x11240a644ed8702 0x138412185028aaf) (w 0x3b413a805b0526 0x1a740c2847d0d4a 0x2d405986610bea 0x2b42e580e90172))))) (q (q (q (q (w 0x13b41c081d503b2 0x13b602b86c8830b 0x26004812f0309 0x4c00e80190ab1) (w 0x16e60d587e8830b 0x13ec28b80c304f9 0xa5411887590e06 0x1d42364c381052e)) (q (w 0x2b42eb46df87ea 0x1b2413b86e70e5b 0x94c07482950166 0x173a364c381052e) (w 0x126c36486e7815a 0xa5c1d0839b074a 0x6243dc85208937 0x13ec27b81570362))) (q (q (w 0x13de3ac85170a32 0x14c422287850185 0x157412f839d0746 0x137c28185110a3e) (w 0x8c427b827d0eb2 0x13de1c08295052e 0x1e940bd84f90a4d 0x62440187b90fee)) (q (w 0xa5c27b81570362 0x16c0c744f78702 0x1dec24d452182ba 0xaac1b0449b874a) (w 0x10ac2178415069e 0xe1416784008d93 0xbd41eb84008f0b 0x152c3c283ab0596)))) (q (q (q (w 0x144c28a85390a86 0x1f9228ac25f0a22 0x1bb22a5c7ff0902 0x152c357848f0996) (w 0x4143b781030c9a 0x70c0c6805d0a2a 0x7f40c881c704ee 0xe0414b82950462)) (q (w 0x94440584448207 0xa84166877b082a 0x1b2408184f70536 0x1d641cc81fd0936) (w 0x40e14b82950462 0x7c405a81830425 0x140c28f84e10f4a 0x1b9c290875909be))) (q (q (w 0xe9424e82530ef6 0x83407441058742 0x1f0a0c8c1570312 0xe8c29e855b05a6) (w 0x137c282839d04ce 0x41436481910a2a 0x7dc139827500ba 0xe640fe810309da)) (q (w 0xa5c14a82310eb2 0x157a081c0090702 0x4bc0814105815e 0x64613684ba8207) (w 0xffc05983c706e1 0x8361e884ba83ef 0x9dc396873b0fb5 0xa543d5825309f6)))))))) (q (q (q (q (q (q (q (w 0xffc1e38759052e 0x14fc00483810f42 0xffc18587ed064e 0x99e1c081030806) (w 0x99c169c255052d 0x3b2133c05d0012 0x1d7a133c2670702 0x1e2224dc7fd05e6)) (q (w 0x6240ca841b0386 0x1e020cac2310eb2 0xc9c1eb82d104ee 0x144c29c8543059e) (w 0x6540ab825f0a22 0x656118830b0eb2 0x1bc19384e90a8d 0xb34193406f85f2))) (q (q (w 0x3d42778543001a 0x1bc084808d071a 0x126c0ca825101d2 0x8c4076805700ba) (w 0x1d640fe8297052a 0x100c1ff830b0a42 0x40c004800d8702 0x123425c406f84ce)) (q (w 0x40e22a84be811b 0x42613484490de1 0x3a2037c12f00dd 0x132c3714195839e) (w 0x4bc23e8194839f 0x7415241958702 0x656037819484bf 0x5a40c481ad02c9)))) (q (q (q (w 0x37c076822500b6 0x9dc325848103ea 0x8c40ca86a504ea 0x4bc14b829504da) (w 0x1a74004838103fa 0x1142004c06f0bea 0x1db42ac406f8ae6 0x59609a83430f32)) (q (w 0xe940cac0ad0b8d 0xa4c136874284cf 0x132c131823f08ae 0x1a141338689039e) (w 0x71c14a42678bde 0x14ac2b6845303aa 0x1c9c3b883110572 0x1a0432384ed02de))) (q (q (w 0x98a166c4b308fe 0x73c26584bf08ae 0x7540ec87ee85f3 0xe361c083ff03ba) (w 0xb4e1c682d30329 0xffc1e382f90d12 0x17bc34282cd04ce 0x1492133c3810bda)) (q (w 0x76428142f9848a 0x9dc381438d83aa 0xa5c1ebc29504a6 0x30c29882f9071a) (w 0x126e24283a10736 0x7640ea838109d5 0x7543df852289d3 0xe8c0ca44eb83b2))))) (q (q (q (q (w 0xe141e884ea832b 0x13a61c0849b09d2 0xa5413a827709ed 0x7f424d819509d2) (w 0xe0434186590bda 0x126e13b8294832b 0x1eac3f687b707ad 0x1a0c32c85ed0db2)) (q (w 0xffc1e584030616 0xf5e1c080090cfe 0x1ef43e282f30f9d 0xf5c00684e983ba) (w 0xffc201830b0796 0x1964133868b032a 0x6561c080090cfe 0x1a02133c5ed05a5))) (q (q (w 0x9fc22586470e4e 0x17bc342867b097e 0x132c08482cd0996 0xffc1e382670d12) (w 0x2433f81950732 0x132c08442678702 0xc2c32c84e8859b 0xe641ff83cb0806)) (q (w 0xf5c1cc800d0702 0x6541cc82670d16 0x15ba004c0090cfe 0x1a1400e80130032) (w 0x260978008801b 0x9f20cac1350f5d 0x27c3ce42678a32 0xdd2169c0af078e)))) (q (q (q (w 0xf5e24082c101c2 0x2bc1eb809f0ce5 0xabc16444e9869e 0xfac0218617066e) (w 0x11f4363836f06ea 0x1bd2275c2c1069e 0x13ac35f84ed890a 0x13a4329809f0ce6)) (q (w 0x2434380af05a6 0x42413f84c285a7 0x1c0a274c48f0996 0x1e441b844ef8f06) (w 0x19cc16084f78f62 0xd3c057878f013e 0x2434382d30d7a 0xb4e20884188013))) (q (q (w 0x108a288c57108a1 0x5bc20887270622 0xcac19b86168a27 0xe741d187c0866f) (w 0x98c22484aa8a2b 0xe943944519834a 0xf441e585308a47 0xf441e585348a4b)) (q (w 0x1aec00e87968a73 0x150e1cc83fe8a7b 0x100a2a5c4850a45 0xe941ff455b864a) (w 0xde615983788cf7 0x1b2605680af003d 0x97e15e82c104bd 0xa92371c2550525)))))) (q (q (q (q (q (w 0x27c36446e7813e 0x54439982ee8d93 0x104a154c2a9054a 0x9d414a4413886e) (w 0x2bc16086e68ddb 0xb0407083708e53 0x1cce24284b68e5b 0x1d7e22383bf0da5)) (q (w 0x12ac06785570411 0xa52104c46f08e6 0x1fe420045578fea 0x9cc0b9820e8ef7) (w 0x6dc0ba821282e7 0x5d628184ff09c2 0x1e161868309083d 0x76c14b477b8ef6))) (q (q (w 0x1e5e1f5836e8f13 0x12823cec44b0841 0x4c15247a5849e 0xd841da83ad0126) (w 0x42c03c47af809e 0x21c0da802d060a 0x11fc3a1402d8106 0xc1626884a88217)) (q (w 0x3ca3d8c065054d 0x18409c80c98192 0x1ce039808880c3 0x1552141c1d10505) (w 0xdd23dbc0d501b6 0x27c2aa47b9869e 0x1340bf47bd815e 0xc4e1898318809b)))) (q (q (q (w 0x1ee218cc3b70961 0xf241ff47c381c2 0x16e414b47c58736 0xcfc20645b984a6) (w 0x51c0a4820e8f93 0xa7c14e84dc8f9b 0x1f4615883608f9f 0x3a23edc1250805)) (q (w 0x4bc07447e1824a 0x1f9e22b84c48fcb 0x1c5a3e7c37f0f9d 0x9342e147e984b6) (w 0x1b823f7c1e90406 0xd1420547f189a2 0x1fe6242846c8fe7 0x1ffe14f829d0e5d))) (q (q (w 0x1b5a403c2350f4d 0xca420346d7869e 0x11541f284c49013 0x204626787129017) (w 0x472409c2550db1 0x56c169431d863a 0xa6c0ad8418902b 0x205e330829b8542)) (q (w 0x2066150829d0f19 0x206e22a83f70989 0x80a257c3c3095d 0x7a436d481d84b6) (w 0x208615e8374903f 0x206633288190c29 0x1032411c1dd0529 0x13c1b94825827a))))) (q (q (q (q (w 0x4dc204482786de 0x20ae19d80189053 0x13b2398c16f0e61 0x1fbc316482d879e) (w 0x1f3c2d180a70146 0x1fbe1a7878e8f9f 0x1bca383c34f0e0d 0xcfc203482f87e6)) (q (w 0x20ce09182929063 0x190a41ac3e30de5 0xf9c20346439032 0x20de13a82909033) (w 0xa86150829f0ff1 0x1fe61dd8137080d 0x7a441cc2750421 0x20f61f488249077))) (q (q (w 0xa4a40bc8170c29 0x2106136883f8252 0x80a421c34f0d8d 0x29c3164845847e) (w 0x21261aa8372908f 0xd8232dc1290cb5 0x205c423484b876e 0x211e1e387ca902f)) (q (w 0x213612782550ded 0x40a427c3c7080d 0x11fc3a3410387ca 0x11fc14282248e8f) (w 0x214e127829290a3 0x84a42ac0670591 0xa0407c48578d9e 0x69424b826101f3)))) (q (q (q (w 0xb6a42cc1e303c2 0x1c0a42dc2ff070a 0x1dca42ec27904f6 0x742bc432d865a) (w 0x1dce2d880130032 0x42a415c3291055 0x1b3c108410b84fe 0x692367c0bd04ff)) (q (w 0x12b425481b90472 0x8e61bd83fe8373 0x1e5a2f5c5eb0405 0x1bba3cbc47d06aa) (w 0xc2415d485f876a 0x9d41e7835890c3 0x218e05e821286b3 0x1b62432c0d306e9))) (q (q (w 0xd2415c48678732 0x1084211844d0a16 0xab428f85290bf2 0x17d43cd8419087a) (w 0xc0a4814708da 0x17940a58145000e 0x114a003c4850bfa 0xab415a851f0a76)) (q (w 0x106421e87710ede 0x51c2fa879b0bf2 0x65c0a581450006 0x65e394875c8007) (w 0xd3c0cb83d70a99 0x1c0a180030bda 0x37c1104003815e 0x65e0538598800f))))))) (q (q (q (q (q (q (w 0x424085879d0bf1 0x17fc0a181470996 0x42600186090296 0x17e42a2877b064d) (w 0x4bc37284450aca 0x62c02e81930296 0xbf40a281470702 0x2420c8417079e)) (q (w 0x65c084860d0bea 0x18140a581450bb2 0x1e7422f41098006 0x17d420b843b0bf2) (w 0xd140a58145028e 0x1d640e981dd0afe 0x17c4001860909a2 0x3a2001c5d90212))) (q (q (w 0x14ac2b6410986fe 0xd140a080868287 0xab637583688327 0x147e0a4814710c5) (w 0x14a60a481470e35 0x14ee22583c70989 0x12da2a6c47506e5 0x65a2bfc485079e)) (q (w 0x65e00185e10a3e 0x112c23a8379084d 0x52c0a384c50986 0x1534264414b88fa) (w 0xfd423e814b08b2 0x1f3413681970bda 0x5240a382130166 0xc2f085290c1a)))) (q (q (q (w 0x48407640038bf2 0x52e11f8708828f 0x17740a281490409 0xbd41d540038006) (w 0xf3c0978238828b 0xc24231872e8293 0x4bc14b41978186 0x109e40b85a286f3)) (q (w 0x1f0a28fc4cf0cdd 0x10ac42d45298902 0x13a623f84e88a9b 0x1fb2048c1a70121) (w 0x24c279459985ea 0x168e0ad86fa89e7 0x17660b880570315 0x84a2eec4cf0fe5))) (q (q (w 0x2dc1b545e182de 0x11fc3eb45e58696 0x8c4119820e8bdb 0x61634f81848467) (w 0x12c22f8c12301d9 0xda2134c44904d2 0x2bc37345f5816e 0x2fc0f882128bf3)) (q (w 0x7c605e8856817f 0xdec1b445fd86fe 0x10540d784448bff 0x102a302c4670832) (w 0x1e221ddc33b0776 0x11c1b846098256 0xac442a40478086 0x122c1e984b68c1b))))) (q (q (q (q (w 0x1b2e36584b88cdf 0x1c0a373c52f0575 0x1c2600183d307aa 0xcf619e83310025) (w 0xffa394c4cd0bd9 0x1ce217ac40105ea 0xc3b147398006 0x180e00186028eb3)) (q (w 0x198a33bc0030ced 0xc26a46638006 0x136600184d889ab 0x1cd2271c00309c5) (w 0xc27047358006 0x140e001850289c3 0x13fa282c0030a09 0xc26f44ff8006))) (q (q (w 0x13ee00184fa89bf 0x13ba0cdc0030335 0xc38144ef8006 0x1d8e00187dc8e07) (w 0x1e021c6c0030719 0xc40647818006 0x6de00181b68f13 0x21720bac00302e9)) (q (w 0xc2f5479b8006 0x17ae04e85548007 0x1c0c29f81db064d 0x143c2a8453f8a1a) (w 0x140a0a2c1450f3b 0xbf422247c389c2 0x56c2088815082e 0x135626a84e68f9b)))) (q (q (q (w 0x139e27f84f502ed 0x7400980190b49 0x138c16d44f58d26 0xa5c137838c8faf) (w 0x4a433d47dd8526 0x1cbe1bd872e8cf7 0x84e10984690841 0xd5c24080d906e5)) (q (w 0x1fb60ad820486af 0xea23e5c0d30f95 0x11421d4c50b0a9e 0xac164450b8382) (w 0x10e4255454f8562 0xf3c11147f38866 0x28605085b0901b 0x632239c473019d))) (q (q (w 0x5bc2fe481782de 0x874026821e8bfb 0x215625a8214809b 0x10e41a7848108f5) (w 0x18ea42bc1f5086e 0x138c373485b8012 0x2176242849e8dcf 0x218e35b84af0ba1)) (q (w 0x10dc21c834708f5 0x21a61dc8406886f 0x1742235c46b0405 0x254152486b8772) (w 0x1fcc35b40338066 0x74c14b823f04aa 0x21be1dc840a90db 0x12a621984390951)))))) (q (q (q (q (q (w 0x1742438c4db041d 0x4a4097863b0142 0x1372050c2950e3a 0x212a26ec0bd0efa) (w 0x1c3c1b9477d869e 0x1adc127863a90e7 0x21de05e80e890eb 0x8fc126824f10c5)) (q (w 0x1322431c4330872 0x21e613a86bb07ea 0x1dc443dc3650429 0x10e4136887890fb) (w 0x6c420b4879886a 0x11f435d487f835a 0x194243cc87904ea 0x37c10d48818e2e))) (q (q (w 0x7ac0f686769107 0x5bc3f1871a8cef 0x74c43c80a08e37 0x17e26a805e8143) (w 0xa5410a812f0182 0xadc06084a489ab 0x4bc0d68296894b 0x129439a805f09fe)) (q (w 0x2fc26a826f04e6 0x10a4050868506f6 0x1aa404081d30cd6 0x4bc14a405f804a) (w 0x205c02f81888103 0x11fc02fc65102de 0x68c0cf81e503a6 0xa1402f40a18d52)))) (q (q (q (w 0x79435980a10982 0x68c21a8439033e 0x116c31186a903a6 0x9b41f484c480bf) (w 0x21ac37c40a1886a 0xa5408f8123035b 0x16c2252c0a103a6 0x116c22e84a50e26)) (q (w 0x194202fc05f0d26 0x129613682751106 0x1c6a26ac0cd06e1 0x17c35d86a90566) (w 0x21c2389c3710c46 0x188c0b78713078e 0x17c35d82750d52 0x188c0b782148e27))) (q (q (w 0x9d435487130166 0x21d2389c05f0d76 0x10e443982270956 0x12ae11f84810866) (w 0x12ac1e382230479 0x1dac349812f0b62 0x1944219843901be 0x47c22e845b0e26)) (q (w 0x74c148823f052a 0x8f2255c05f0d76 0x10cc21c823f049e 0x7d431d8203047b) (w 0x9b406f822503ce 0x1944240845b0956 0x33c0a644ab8e26 0x9b4148823f0e7e))))) (q (q (q (q (w 0x33e0e9819f0436 0xa5c09180a90ba1 0x35428e8473047e 0x33c0e985b101b6) (w 0x20a0a6c0cf0196 0x163c015834100e2 0x4bc09585d10d26 0x16c428e82950246)) (q (w 0x44c06580db01aa 0x53410e826d021a 0x1a4a038c1d3019e 0xda41e383cf104a) (w 0x21ba067c37f0166 0x1fcc35b8223078e 0x4bc11f85d10d26 0xa54148811f0246))) (q (q (w 0x10dc067822504da 0x117422d81e503a6 0x89c2d881a3033e 0x1acc255868500e2) (w 0x21b2086c05f0d76 0x116c0d681138246 0x67c0f285b1027a 0x2a428e414d8346)) (q (w 0x46408e80f700f6 0x17440a6813507f2 0x43410b82190226 0x89c0f285b108b6) (w 0xba40d1819f00e2 0x1c6255805f05da 0x8b410d846b019d 0xa5c136812b0b1e)))) (q (q (q (w 0x18ec0e9823d0522 0x1a1402f86bb08ba 0x116c2d886b30956 0x28c2e840cf80e2) (w 0x43634980f78252 0xe641db86d90d6d 0xa5c08f810d081e 0x8f402f86bb03a6)) (q (w 0x18ec22d845d019e 0x21ec438407180e2 0x33e0b782750e36 0x1aa403886510c46) (w 0x12ac342805f0d76 0x8040ad869e80e3 0x19440fa863b047a 0x1aa4311845b019e))) (q (q (w 0x12ac342805f0d76 0x5fa02fc07103ce 0x1442944071808a 0x1e02086c17f02fa) (w 0x1e0c4368297093a 0x10a41e7812f0292 0xee403c411383a6 0x1a4c09e86f90106)) (q (w 0x113c05385b10226 0x1dbc0ab84150c76 0x116c34f8411102a 0x1c417182c90556) (w 0x3c0cf81e50686 0x1a140bf804b00a2 0x5a40c481a3021a 0x1aa431181d300be))))))))) (q (q (q (q (q (q (q (q (w 0xa1422d84c080e3 0x10e403886bb08fe 0x68c02f817d086a 0x1c6282857280bf) (w 0x1aca089c66b0f75 0x1214250405f80be 0x5361cd87588233 0xff20bec15b0401)) (q (w 0xcfc34941ad879e 0x2f4385868483cb 0xdc434242178166 0x100405983c7079e) (w 0x163c02e812d01d6 0xc8416383430c46 0x17c219843508be 0x147210cc6b30702))) (q (q (w 0x802045c08b00f6 0x113425b421d83d6 0x2443e1423d87a2 0x1dd414a8767089e) (w 0xbe4335842904ea 0xbb61dc87548123 0x63a21bc4df0ab9 0x214a22ec15703b2)) (q (w 0x2b4264863b04da 0x11ae21a843908fa 0x205c122816d04f9 0x17414b818d052a) (w 0x22c271447383ba 0x14c02d8057010e 0x3b4045c05f0cd6 0x163c1a181350f32)))) (q (q (q (w 0x14c416d851b08e6 0x17442358685079a 0xe6c1d083a5078e 0x19ac21484030802) (w 0xe04259812f00be 0xe043e3446b8d66 0x93c42d44738d66 0xe6c1ff84a30792)) (q (w 0x11cc02e87c1090e 0x1a7c20885990ef6 0x4bc335842908d6 0x134c35486b30702) (w 0x11ce311849907f6 0x93c24ec4a50525 0x43442b863b045a 0x24432884a58346))) (q (q (w 0x188c076805700b6 0x1e2048c5b10d52 0x67c306851d013a 0x21c03d82c305c6) (w 0x163c048813d0112 0xba4076805300ba 0x2462d8862300be 0x47c09182ed0ba1)) (q (w 0x39420e818c833f 0xea41c3836906ce 0x113436c84a1087a 0x88c25b828d0516) (w 0x10a41dc8407078e 0x174408f84850cd6 0x1a4c0cf86850246 0x5c415b877081cb))))) (q (q (q (q (w 0x188c072809082e3 0x2462d886a90d26 0x1c6c10a82b3042d 0x1294328816f04ea) (w 0x2441bf8685033e 0x133c35d869f0d52 0x188c2398693067e 0x163a048c6b30b62)) (q (w 0x4bc0958693068a 0x11ac10c86ba81cb 0xc8419f86a90d26 0x17c219843508be) (w 0x1acc1c081e4831b 0x2440c68622833f 0x1e6404540918b62 0xc9c2e88547026a))) (q (q (w 0x3b402e858f0a2a 0xf3c0a4840105ea 0x10443bd866b0852 0x17c35483810d3e) (w 0x1272045c12f0d66 0x18ec116810d10c6 0x68c04586850012 0x4bc26586bb0c46)) (q (w 0x24435b84d10d26 0x1f4c2c7408b8b62 0x4bc311808b0686 0x1adc26886930702) (w 0x22e2d886b30122 0x10d4045833f08bd 0x12a20c6c05f0866 0x63434984030732)))) (q (q (q (w 0x117c19080e5033e 0x17c21984350116 0x22e04886b70b62 0x1382048c2710119) (w 0x138a072c0ed00b6 0x13120c6c0b70176 0xedc254419f84da 0x10e414284c083cb)) (q (w 0x85e35d847f086a 0x135a10cc12f10a5 0x9c428142e3874a 0x49c14942e984ee) (w 0x13440f244398b1e 0x29c045446b8d6e 0x11ae235869288e7 0x127628e809b0115))) (q (q (w 0x10a410381550c05 0xd414882770cd6 0x7643d98602894b 0x10a424e8035094a) (w 0x18ec12784850cd6 0x22c052862308e6 0x28c045442988d6 0x79626681e488d7)) (q (w 0x117c1a280a10871 0x93c23585d1099e 0x10cc21a81e50d6e 0x10a435d869300be) (w 0x163a050c4730c76 0xc841a186e50262 0x79622f80a10d66 0x1e221a2c28b040d)))))) (q (q (q (q (q (w 0xd14431829703b2 0x1fdc17e878304ee 0x1aa434f881502b6 0x44a1a2c0a1079e) (w 0x1c3436182010496 0xbf41a286c509b6 0x1a7c0ad88150fee 0xf3c359837b0d52)) (q (w 0x18ec35d84990142 0x792089c62308e6 0x10cc21a811309a6 0x1aec1e783fb00be) (w 0x1184210405f8142 0x93c38c869e8227 0x85c31184cb0d6e 0x22c0b3863b0966))) (q (q (w 0x11cc31d405f80be 0x85e1d0855a83cb 0x218c0f2805f1101 0x71c210405f83ca) (w 0x215c34243458386 0x434112442980be 0x34c0d1826d0e92 0x17c34284810116)) (q (w 0xa4a086c4290c76 0x22c05080f781ee 0x604100410d821a 0x3da0d1c2910e3a) (w 0x22c086865110f2 0x17e02f86850142 0x17e02f886303c9 0xba2045c1311045)))) (q (q (q (w 0xfa439440a184a2 0x12c0e6817e81ef 0x2144142810d823a 0x21442eb41cd826e) (w 0x140423641e58b82 0x1dc418884528853 0x10d61c4846c8867 0x1cca0e6c3e90399)) (q (w 0xf541b384398622 0x11ce09e840e88d7 0x18a224ec3e90bb9 0x10fc25044a5899e) (w 0x1b040fa88508953 0x107410a44ab8caa 0x134e20e84e48983 0x190226bc6e90c81))) (q (q (w 0x18ac31f863301ee 0x56c12682068a03 0x7ce27081f28a2b 0x146e125815f040d) (w 0x87a254c2530951 0x64623784830322 0x111228ec1ab031d 0x56c2c382070362)) (q (w 0x123411884ba8a53 0x1a3407b86a48463 0x11fc11245478c96 0x876123821c8ab7) (w 0x5fa2c7c3ef05dd 0x1cd42b0404b8096 0x55412b82068ac3 0x16c60b7842484af))))) (q (q (q (q (w 0x180432784e90d71 0x9c0c544e980be 0xa605f84e30052 0x99205fc05f0349) (w 0x17c13041a580be 0x98e02f826284c3 0x4a132c05f0ef1 0x17c00c401380be)) (q (w 0x7602f801c8033 0x14622e8c05f0c5d 0x17c3d7451980be 0x97e02f825e8bbb) (w 0x42a0dcc05f0371 0x17c42c410b80be 0x188e02f882a8c1b 0x1ad202fc05f0679))) (q (q (w 0x12243d3433d8f42 0x18ee00985c48c5f 0x19462e081670bad 0x19ae009801d0ae9) (w 0x15da342c01d0abd 0x1a4e009801d0032 0x5bc225819f10f9 0x6431d419f8e4e)) (q (w 0x742aa469f803a 0xa1c3f346a98026 0x80235bc2630d67 0x64342420188ca) (w 0x92c28146858026 0x9542de46bb8482 0x1c2e10084a28d87 0x73a2bec12b0af9)))) (q (q (q (w 0x3aa35bc4cb0d6e 0x112c36e405580aa 0x7400c801e8e27 0xfdc27a47298026) (w 0x64354473f87de 0x19ae00c866a8d53 0x1d2606a80db0b49 0x1dae25c850b0521)) (q (w 0x19ca3bcc7b30521 0x3e23d3c0db01aa 0x185a07cc0bf092e 0xfbc30b449787ce) (w 0x1f1e1f784c48f5f 0x1de23d7c3f70f5d 0x1d84152477984ee 0x10de21b84428ec3))) (q (q (w 0x1c0a3f1c3e91051 0xad43eb415f82be 0x16407647d7856e 0x1fce01282068fcf) (w 0x205e1f783f70cd5 0x105a411c43b0bcd 0x4b439b482582b6 0x1f4e09687d28e6f)) (q (w 0x180a414c23f040d 0x52c2c3425784ae 0x1740a3414b840e 0x161e22480be828f) (w 0x1d6a415c281017d 0xcac34f475b83c2 0x215e22b810a90a3 0xa4a135c1a504d6))))))) (q (q (q (q (q (q (w 0x1ebc2f6485984ea 0x216e09185c88f5f 0x12ec25b82710eb1 0xca41f3840490c7) (w 0x17409580ec90d7 0x21be27086ba90db 0x1aa239fc73f0bd9 0x14c4174487187de)) (q (w 0x21d602b80ea90e7 0xc0a43cc3ef0d25 0x1334081402f805e 0xc0e09e849c8207) (w 0x1e22176c13705d9 0xa74373449d8356 0x3e613080f88dcf 0x1cfa130c4cb04d5))) (q (q (w 0xa743eb40f781ee 0x64623b819084d7 0x146239cc80f0e71 0xebc202473f8502) (w 0x124c2c3478987ba 0x6960d284ad0962 0x1142249c3dd092d 0xfa435b41438286)) (q (w 0x161e09180e8892f 0x1f5e094812f0b2d 0x102e09b84930815 0xf6c2e8801d0c75) (w 0xca440c45d187ca 0x98c3bf80be8c77 0x2066120849c8eff 0x8120a5c15b0295)))) (q (q (q (w 0x2dc07441ed83da 0x81c0b18002840b 0xe1c1b341638a36 0x146e296853110c2) (w 0x146c1c380bb06d1 0xe40bd48618a62 0x21ee198840682f7 0x22061d883bf0d51)) (q (w 0x191624786450da5 0xc2406184630e5d 0x15e2441c40108c7 0xd0423948858156) (w 0x11ce34c8595076e 0x221e26884cb0d31 0xf9c444c07f0239 0x99e0cd82669117))) (q (q (w 0x22361d883bf0e51 0x1be2447c3ef0d3d 0xbf43844891876e 0x224626888909127) (w 0x225613b828b02c5 0x225e12182510a05 0xc1244cc0270831 0x226e223878f08ea)) (q (w 0x17120f5c1eb0405 0x274339489d813a 0x81c0d38296913f 0x4bc14948a18496) (w 0x3ac02b86e69147 0x15e1b682ad0622 0xd62156c0bb10e9 0xe32373c0bd06fa))))) (q (q (q (q (w 0x21d614b829304e2 0x22961d883bf0d3d 0x229e1e9834906d1 0x5ae13d816b0e39) (w 0x22a604d80a50b49 0x20a455c81f003d 0x209434648ad80f6 0x141403748258876)) (q (w 0xec41a8836080df 0x17860f485e0915f 0x95e07480bb04ad 0xa622980290ae5) (w 0x1cda458c0bd0bc1 0xa0440d4737817a 0x15c62b884528503 0x54c177835108f5))) (q (q (w 0x6cc22f48b382a2 0x6e20d9c31b0892 0x52a224c48f050e 0x11d41b0445f876e) (w 0xc141558822916b 0x208e1db8491115e 0x3da45bc45f0bed 0x6cc25f40f78ebe)) (q (w 0x6ce22a847f0216 0x18a445cc3db0dc1 0x22e435248bb876e 0x208e1db88bb1046) (w 0x7415182a71095 0x147a425c0190026 0x117c31448bb876e 0x212c45d88bd8d4a)))) (q (q (q (w 0x22f2411c4471046 0x176a45ec3b70da6 0x208e45e8823116e 0x16a41bf812310ed) (w 0x1a5405685c9014e 0xb3422b810b0c92 0x29c2d444578be6 0x17cc22b8262916f)) (q (w 0x9b41e386ce84c7 0xdfc1048743097e 0x192405385a90456 0xec427a84550216) (w 0x1d7c1668263039e 0x1aca104c6950be6 0x47c074426387ee 0x224222bc3b70df2))) (q (q (w 0x22e43b946cf8276 0x1b3c2db875f1176 0x215c3bf4743876e 0x22e61db849690af) (w 0x2b445c85870b75 0x22ee2c385d69173 0xdfc05680bd1172 0x40c45988569173)) (q (w 0x123c1db826908fe 0x178c24b41038ebe 0x125e45c83b70206 0x48c076805d08e5) (w 0x2b424b86290bae 0x2114256405d86fe 0x2f40844473891e 0xec41df84f48213)))))) (q (q (q (q (q (w 0x211604980b0892f 0x1dfa19ac3350809 0x824319426984d2 0x206c131882a8413) (w 0x14ee136853a8eff 0x1fdc21d88290de1 0xfbc0c246f182b6 0x12b41e185cc9053)) (q (w 0x187c0be823f049a 0x5f60f4869b091e 0x1a6e26286b30e7d 0x1a4a415c3f710f1) (w 0x1acc1d885190502 0x17ec31b882b0d6e 0x1ada140c75f091e 0x205c34d451987de))) (q (q (w 0x42e166848f0216 0x1c0a34dc5a30c51 0x225c3ee46b3838a 0x205e0ea82948fbb) (w 0xa5a415c7dd04e6 0x14c41c682950142 0x225c14b40a18eee 0xffc1cc814a90af)) (q (w 0x206c126884090f3 0x11cc1e188810b7a 0x11ce0f4869b0b46 0xa142f6881b10e1) (w 0x1a6e31486130ebe 0xfdc2eb85ed0b81 0x21061e1888d0bae 0x11cc34d85150296)))) (q (q (q (w 0x206c131873e88e7 0x220428c4263891e 0x18443af82630d52 0x1f1a28cc5db0c52) (w 0x206c393869f0896 0x177c3af84490c6e 0xa420a44498c82 0x5c40b787270a26)) (q (w 0x1f3c13982810822 0x1cfe05385968053 0xa414988a30252 0x1b4c0e7843b047e) (w 0x1f92014c449015a 0x29c2db87c7817a 0xa628c84490052 0xffc136816f10f9))) (q (q (w 0x1a7c094881b0c6e 0xa02224c6410b7e 0x22320cfc3c7033e 0x8e409485bb04c6) (w 0x67e1e18399033e 0x9cc19285310fb9 0xd9419682150b2a 0x1c9c3b8844b0566)) (q (w 0x4a435c87cf02de 0x1abc1e483c7060e 0x14f409483ff0806 0xefc224819f0bae) (w 0xa41cc83c30762 0x223c2f640298a32 0x67e2ef862b0366 0x112c085858f0989))))) (q (q (q (q (w 0xa043fb81810ede 0xa4c14b826d1036 0x67c11f86d30876 0x42e3af848f095a) (w 0x4bc09486510b2d 0x12b40cf80ad0216 0x19aa085c75f091e 0x17b42f1862b04c6)) (q (w 0x21040948239078e 0x1d7c08583990762 0xc2436e86ae8217 0x225c3a9419f861a) (w 0xe740cf85310f82 0x1ae437283ff05ea 0x67e0dd81290cf2 0x1fdc0c0c1810edd))) (q (q (w 0x114c14b87bf0d5e 0x1434298856b112e 0x6ce0dd86790d72 0xbdc20a84110d5d) (w 0x6cc1d1840305e6 0x4a40cf83cd0792 0xa5c1a28896833f 0x14c43e081dd0116)) (q (w 0xbdc20a408b8252 0x1abc208808b05e6 0x100c1e683c90117 0x67c13483990472) (w 0x190405685d70252 0x42c35c86790c1e 0x126423980290d36 0xc440a182ba8053)))) (q (q (q (w 0x83c397841d038a 0x30436284bd09b6 0x3061e7835904ea 0x10443fb877b02bd) (w 0xa5c13b849d0c3e 0x126412687770526 0xbd43c1880f0ffe 0x10ec3fb410b879e)) (q (w 0x58c11f81ff0962 0x1cbc2ff846d007e 0x1dec0a283490916 0x203c3ff84990822) (w 0xf3c17a83ff0dca 0x16f40d281bb0c3e 0x16f2085c5db0216 0x4a42ce81438146))) (q (q (w 0x16f2085c10b025e 0xe641e182390252 0x1c62085c3cf0216 0x225426d415f851e) (w 0x13940c780390fda 0x42c0ad887902be 0x42e1e7880f0ffe 0x1f0438182510c11)) (q (w 0x16740c7c46302bf 0xe6413480a70376 0x1ddc37283ff05ea 0x184405685bd0252) (w 0x1e0c40787ff0bb6 0x16c22e419f879e 0x7fe3b181f30367 0x173405b841108da)))))))) (q (q (q (q (q (q (q (w 0x83e2df80a70b2e 0x7cc0ab889908b9 0x1044236808f0ec6 0xfc10780ad0c6e) (w 0x1c3439785ff04ee 0x2840a283490916 0x1b941ff82f508c6 0x1e0c40787ff0932)) (q (w 0x304085819f079e 0x83e39f85be833f 0x2b4140c6f70b3d 0x67c0978129041e) (w 0xba014c0290216 0x2241d888af0c8a 0x1ac40d8139030a 0x16341a182570b56))) (q (q (w 0x9b40e981d503ba 0x4041268293052e 0xa430e86610d3a 0x1c5c325402f8ebe) (w 0xf0c256823f04c2 0xa42fb802f0b96 0x28c2e5402f891e 0x4bc09485ab0217)) (q (w 0x98c41486b6833f 0x98c0c2420f8bee 0xbc31a820f0762 0xa40cf85f70ebe) (w 0xa5c0ee87c0805f 0x1632107c24d0eee 0x8fc0b2829703ba 0x64410d84ad0392)))) (q (q (q (w 0x2cc04e80a3045a 0xd2438685ff04da 0x83c2e58145034a 0xbd4325839908c6) (w 0x7f406082390dca 0x19842fb869d0932 0x3061e7819f0c3a 0x1b9417a8777031d)) (q (w 0x6ec0b2c3cf0f06 0x1a7413480a70b56 0x2b42e586610bee 0x150c0608635033e) (w 0x67c01786a5079e 0x3dc32440298052 0x186c10486f102fa 0x392017c0290d1a))) (q (q (w 0xe3442b40c1840a 0x5c405d805681cb 0x39406080050002 0x60433140018f06) (w 0xa5c1498271096a 0x60c3b840058822 0x3a407687f706ca 0x1411f84b10876)) (q (w 0x1a3c00083d307aa 0x17240dd80a70b52 0x52c31980ad04d2 0x186c2f986910cba) (w 0xa401786990d1a 0x30613b881680af 0x1b74072c36501d1 0xa540c3866281ef))))) (q (q (q (q (w 0x90c07b84b501da 0xf4c3478411000a 0x29c2d480c10002 0x172418385150c66) (w 0x197402b83c3092e 0x1a64346861b0d22 0x22da002c029005e 0x18cc05685c90246)) (q (w 0x1ac016402f8296 0x49c2d4858b00fe 0x125c2e4832b0246 0x1408f802f0786) (w 0x16014861b0d1a 0x52c014c0a70c65 0xa2016c68d0c36 0xb41e185c90a2a))) (q (q (w 0x1a341bf85a90c36 0x2fa002c00506f6 0xa7c1b3402983c2 0x1fc08d402d853a) (w 0x15e45a84ac805f 0xbd417484630e9d 0x7640ee82930802 0x3de1e7837b052e)) (q (w 0xfec00284cb0c51 0xba40ed87c08297 0x1bf412682970526 0xbd437284630a62) (w 0x18540a583cf0eee 0x52e094837b0c42 0x59413b87b50101 0xd8c26586290e9a)))) (q (q (q (w 0x4a4310861506f6 0x3b4011810682cb 0x52c0b2859c8047 0x50c083c3fb000a) (w 0x13843f382ce8297 0x9dc09786bb0a8a 0xd241b480b70e1a 0x5f6056861082cb)) (q (w 0x16f4310861502ca 0x1cbc01f812f0dca 0x16741bd834906d2 0x188430a81628303) (w 0x9dc2de818102fa 0xda4397803f0e1a 0x1b9423181450692 0x41c310812f05ea))) (q (q (w 0x126430a86290292 0xfec00284cb0e9a 0x16741bd861d06c6 0x1e741d541078296) (w 0x3a20a5c803028b 0xad436e417d831a 0x61e1bd88828303 0x2820c7c5150e01)) (q (w 0xbd44078783030e 0x63a050c37b0252 0x2841fd80050996 0x63e08380e3084e) (w 0x8e41fe81310f81 0xdec0d2c499028a 0x7260c780e3084e 0x132c0f0c0a30bad)))))) (q (q (q (q (q (w 0x62427c817a8413 0x11440ab845d0ae6 0x7ca0bdc6f50e72 0x11b40c4808f02ba) (w 0x1c640bd8411083a 0xd9c01f828d0516 0x23e13b86f506d2 0x1aec14484d30a35)) (q (w 0x1b9411c827701ee 0x23c37b815d86f6 0x1e0c245870d0cde 0xd9c1b4803f0412) (w 0xfec00281c90692 0x38c213837b020e 0x203c35c417b831e 0x118420887388393))) (q (q (w 0xbec20a81f382ae 0x106a107c2ff1006 0xbdc179841503e6 0x5ec104820f07fa) (w 0x132c0e4818f020e 0x5ee1bd83fb000a 0x15442b185290ded 0x41c24c83fd0756)) (q (w 0x5ec0c782d50596 0x1bac39741f386f6 0x7840f98309061a 0xfec00284cb02f6) (w 0x132c380417b831e 0x5ec1e783fb000a 0x8220c7c1070a2a 0x140bd818f079e)))) (q (q (q (w 0x5f416d417b87f6 0x159c3fe8604831f 0xd9c1b6818d0a4e 0xe743ef818f0612) (w 0x8e437281c90b6e 0xdec01680a105ea 0xdec0c740a18252 0xe8c0458402831f)) (q (w 0x19e435c87df031e 0xf3c1e683c90b6e 0x1424c84cb0142 0x5ec1bd810707f6) (w 0xb40d2808b8252 0xfec00284cb0392 0x1e0c04740a186f6 0xe242db84b70976))) (q (q (w 0xb420083fd025e 0x167a0d2c34906f6 0x1c34337815d015a 0xb404585b70b2e) (w 0xd9c1b4803f0392 0xfec00284cb0692 0x2841bd810702f6 0x3b4013856083c3)) (q (w 0x92c35788150f9a 0x1902013c4990e32 0x175c01381f3815a 0x10444308510804f) (w 0x3040ae81ff08da 0x9c3c1870d0cde 0xe240f080bd016e 0x724016808b0472))))) (q (q (q (q (w 0xd241b38369007e 0x132c05081a506f6 0x41c0bd83fb000a 0x1c34047866e807f) (w 0x4bc2db87830916 0x41c0508349007e 0xfec00284cb02f6 0x9a01fc37b005a)) (q (w 0x16dc1b680bb016e 0x41c37284630612 0x14265808b02f6 0xfc1bd802d07f6) (w 0x16b42268180804f 0xfc013812f0b6e 0xfec00284cb02f6 0xbdc17985e6804f))) (q (q (w 0x83c05683fd0b3e 0xbd409785b70b2e 0xdec08380270596 0x14265808b02f6) (w 0x1f7c0c7402787f6 0x56c0f9403f86f6 0xbdc179841a811f 0xfc047814b0806)) (q (w 0x19e435c85d7025e 0xf3c1e683c90b6e 0x1424c84cb004e 0x5ec1bd810707f6) (w 0x93407b40278116 0x29c31a403f8252 0x1a9434e8107007e 0x9c1fd80050996)))) (q (q (q (w 0x57a01fc0270216 0x77414a827104ee 0xdec3bb86e50f82 0x61a045c12f079e) (w 0x4bc045808f879e 0x4bc0b280f68117 0xf3c1a483690176 0x2b431a40a186f6)) (q (w 0x8e437281450142 0x4bc04783cf0932 0xfc2d5808b0b96 0xfec00284cb0d4a) (w 0x9c083869d0cc2 0x9440ec8296807f 0xfc0cf82f48117 0xdec26586a5079e))) (q (q (w 0x9e01383fb000a 0xfe25b81c708a1 0xb6c047c7df02f9 0x3b207bc3cd0143) (w 0x168c31941078fe6 0x51630d86490d1a 0x13442ce845f0b55 0x5761bf84568297)) (q (w 0x184c325845f0c55 0x2f40ae415f89a2 0x52c2cf416589a2 0x57c36781650297) (w 0x221a0a2c027028a 0x1430d8649019e 0x1d0a0afc0270d1e 0x22e20b2c4d110b2))))))) (q (q (q (q (q (q (w 0x1720b2c16510b2 0x16842e0837f0002 0x594309864f0c96 0x4ec1158031047e) (w 0x190c01382690376 0x1b841e386f9023e 0x13440a280ad076e 0x33c3a1403182be)) (q (w 0x176c2f185fb0bfa 0x134437083c70062 0x12e2018c15f076e 0x120c26f8277089e) (w 0x17243e684af0aba 0x8fc12682410496 0x126420888250e32 0x18cc34680270d22))) (q (q (w 0x9c00288870c36 0x57e05685c8828b 0x16a41bf81658be2 0x814270417b804e) (w 0xa5c138838d02fb 0x6061bf81230526 0x19740bd805b02be 0x221c2d4861b0d22)) (q (w 0x16a20bdc027000a 0x394000416582ca 0x57c1bf81230182 0x186c348865d0d1a) (w 0x9c00288870b52 0x9c0b8868c81cb 0x90c449800082bf 0x172420c87f70246)))) (q (q (q (w 0x19740b280ad0306 0x104443f861b0d22 0x9c2d4837f0d1a 0x1a3436e8771089e) (w 0x57c44380e502f6 0x29c013861b000a 0x16013868f028a 0x13442c2845f0b19)) (q (w 0x1844268882281cb 0xc14223884a828b 0x2cc0c8886b0f12 0x4ec116814b02ba) (w 0x1be419f85db028a 0xedc26886e1078e 0x3c4077821e828b 0x9b4256846f08ee))) (q (q (w 0x77414b8295047e 0x13441db814101ca 0x117c2a340ef823e 0x3c626884990a02) (w 0xa5c0ee813d01c9 0x3c40c884ad047e 0x8b40a5815d0166 0x82c013814501de)) (q (w 0x1b841e386f9023e 0x226a072c3b709a2 0x1e2435440ef876e 0x1dca078c4d110d6) (w 0x13441db886b0f12 0x6140008728828b 0xb40e4886b0f12 0x5141bf805d0182))))) (q (q (q (q (w 0x2b405380ef01e2 0x47c1e380e50206 0x134419f86f90dc2 0x9c0188005076e) (w 0x161a880fa8003 0x15e2013c7010b6d 0xadc1b6402d815e 0xd2c2fa40318176)) (q (w 0x39605185c880bb 0x13fa078c2430525 0x137c28340fb8182 0xf841b7410383be) (w 0x52e1c086b0828b 0xf5c04d80a50aa5 0x1a0c0a585af069e 0xac42ee414b8c9e))) (q (q (w 0x51439682bd0aa6 0x1204300834f0ea2 0x52c34883e106ae 0x52e35c864f0d06) (w 0x7d411081690edd 0x56c310415d885a 0x10ac0ae86390fee 0x193c06f869d0902)) (q (w 0x18e20aec6a70d06 0x10ac056815f8f4a 0xcf41d285cf0862 0x13a411641658d6a) (w 0x1f4c1938401078e 0x14ac27c854102ee 0x108402082b90a5e 0xb440cc82d7083e)))) (q (q (q (w 0x1a9c0b2842f085a 0x4bc2d7815d0296 0x10b420f414b8b5e 0xdba0aec2b3085e) (w 0x12040ae8165869e 0x52c348864f07c2 0x52e35386b90d06 0x1ae40a583f50f95)) (q (w 0x10820a5c6830c9e 0x211a0aec42f085a 0x52c25981c901be 0x101a0a5c64f0d06) (w 0x21ea0bbc3dd075a 0xc74203417b87ce 0x119c1b3418387ce 0x2fa0c2c7850616))) (q (q (w 0x45c0c9823b03c6 0xcbc3ad888b00fe 0xebc370407f8282 0x5440a9847a822f) (w 0x61e028822482a7 0x17ba0c7c3d9022d 0xaf41b741918002 0x67e1ef866c8327)) (q (w 0x64a089c1130971 0x1204432419387be 0x51623e8144834b 0xa8a002c3b30009) (w 0x105a0ddc0e101b2 0x914384416182c2 0x17a431f41c984a6 0xb6a0f0c2970cce)))))) (q (q (q (q (q (w 0x52417a81f38736 0x9f424280c3079e 0x4bc28284fb0a2e 0xec21141ff8702) (w 0xe616c80eb0072 0x7a01dc1d70f81 0x45a0ebc3a5015a 0x4ac3a9411787ba)) (q (w 0x83e00086308413 0x55c3fb81ab0311 0x62613a84b882af 0x1b620a9c34f02a5) (w 0xbfc1d4423b8cce 0x95e2478152847f 0x176a131c2750d95 0x81c2ac826982b6))) (q (q (w 0x4400d80a70b8a 0x4305884d002e 0xa2605385de84fb 0x9f6303827d0b35) (w 0x9a64268269040d 0x6c24087170ae9 0xaa2145c0170022 0x5c008801b057a)) (q (w 0xdbc1f982ee853b 0xa2c0a98491053a 0x1fbc051801f049a 0x15bc1a782690c16) (w 0x54e00b801b0022 0x17da12bc47d04ad 0xbba0a9c28902a6 0x1c0a134c3eb07e2)))) (q (q (q (w 0x9f40a94289861e 0xed43b441538b36 0x9d4402857484fb 0x5c00881510036) (w 0x177a145c26d029e 0x9e4046429d8d92 0x93c12a829c811b 0xeb4204429d802e)) (q (w 0xb2e0bd82ee853f 0xb3e1da83ad05dd 0x1b22168c3410ea9 0xee43f142d5874a) (w 0xd142ab42d7899e 0x18c45642d98822 0xc16098875285e7 0xc4606b80dd0ad1))) (q (q (w 0x1c2a18ec34f10bd 0x444044432584b6 0x6ac14b4085810a 0x14142a640898362) (w 0x2ec02a81de8223 0x140c27d84e10a12 0x15614b8293037e 0xa5a193c24f0e31)) (q (w 0x216219ec255024e 0xaf4009435784aa 0xc0434f425f84be 0x1bda1acc38f0636) (w 0xeb434f436d874a 0x31c2e24389865e 0x97c1ba438d81a2 0xd3c3f7875107da))))) (q (q (w 0xccc34f439d81be 0xeae00780b08747 0xebe197833b0d3d 0x11ea1e9c7d90c55) (w 0x25c1b983938726 0x2941c640978126 0x10561f6869e871b 0x21421c4c3010711)) (q (w 0x29417544178602 0x105c2ef82c10136 0x105c1c68370882f 0xe041bd859f0c62) (w 0xe24319441786b2 0x135220bc4170833 0x163c359058e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,262463237818372264577114095620),(2,17114554525),(3,9076766459352336187558),(4,815204864639705113),(6,981902380337037398),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(17,26598581784941819729223685),(19,139646432870424),(20,837766849014022289),(22,815235105236762648),(23,8191286718314249928849),(24,3800452665933490757639),(25,896324638614970502),(28,31133566538780734719729671),(29,262470492148165809932798926895),(31,110621398517228527652814911),(35,122060220211335),(37,11678310543),(38,9076653869361651925166),(42,1182059289371972438605669066512746617688440836),(43,1153060607593316540),(46,423386749323124755),(47,1013429776952729733),(48,101165338599559),(55,33551602663459632861003820),(56,1652879341253935148),(57,62870636653085369849487496),(63,557140120699091449401897525384),(64,53330475089945),(66,8228184702363708260488),(68,7315234848),(69,24741763350557),(70,69826370822199),(71,123615912074402260211466265),(72,8523726907),(75,9076816018191838494867),(80,17614096578918207895151530725131681817),(95,102266259734690),(96,69822142816288),(97,4686022487208985485344),(98,6752319063033396625460),(100,828750302635163783),(103,572013783363805225),(114,123155570753564),(119,16980385997),(120,34088820146205),(123,144295842390978568766987958236671956484121),(124,9408654724793481052317),(125,119688342092256459813625888),(126,9224371956933029240979),(129,32038674262801896899411984),(130,1135006621698670716),(131,3246897202089729138693),(132,544983387358887961),(133,10268475420),(134,999903582089379990),(136,2211045118801780238390740591689772),(137,572017632728301606),(139,140754468741339),(140,69827377856572),(161,10267983900),(162,1148541614467727558),(163,396339309143334929),(164,4686017983609626615833),(165,7181353014),(166,21104030009139818081447655068085469228),(169,1335320),(171,463926289976598566),(174,7181492262),(175,810716660591591531),(176,486444291670253573),(177,32040260759361126771572742),(178,135254830145734),(179,140200014946457),(181,571987392802971689),(184,463926292795170823),(185,56628540227631),(186,144296838723706290810476723457673614475268),(187,123709756670112),(188,10847144907794660253702),(189,1013430876330262673),(190,1002758031399220268504866406404),(191,11678310534),(192,172883549119423825795374509357121922973700),(193,8302025738899525206166),(194,3800425643785568510022),(195,74356280566225577106915463),(196,69827176546359),(198,15089828501747556081668),(199,1153060607929049303),(200,139102583545977),(201,1108009217821393103),(202,7674638254519052542072),(203,38386973837479377350811680),(205,1806001728584532012),(207,1153045214430683343),(209,2287666511357753573417),(210,968389381894627481),(214,4685909894469522219088),(217,454888304127713285),(219,14647012062339038109700),(220,77380587633858430155210914),(221,7932987261437885997188),(228,2576175536713622981926657091674158),(230,9408852888125290291350),(231,140204712886460),(235,54709280390386419569008733),(240,1135006072613240864),(242,53803323994527483543601180),(245,4027015221),(246,3557064723),(248,3468384250457051414553),(249,1010196854899879905402200621122),(251,64987068151839254418554903),(255,1393961289187992233865504629587886971550007321),(256,67623992074276),(258,396364598112100371),(260,32988100501521),(262,572024229395554366),(263,1139528365549494324),(265,495452587550883862),(267,4612122915974922108945),(268,563003283896442905),(269,855785096552431766),(270,68723436593188),(273,69827377741886),(280,69825297096763),(281,33539064520742),(284,4464548966684787662880),(285,810733703357505628),(286,572024229798355023),(287,269902968640626434001976442908),(292,68725651234845),(299,140204712845475),(302,4612235513113438691357),(303,981902929958592674),(304,9408978992213727133853),(305,69826370789398),(306,77380661402821424854696098),(307,38085074311363111413989420),(308,1148540514956050595),(309,262474421489161483201370275844),(318,140752589529248),(319,3468384250457521315862),(320,98959536390168),(321,9076874545743393079471),(324,2150170653798176453410861072367660),(325,1108003716772913215),(332,80273342496835),(333,55529833930793),(334,10939768893),(335,1153045214564933792),(336,69827377520690),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,5132058759699407531524040141357188),(342,3247018792682598375431),(348,1468220762757849094),(349,1468229558850871302),(353,117661570228358),(355,8154429269410552422452),(357,68010194902612203172790417),(358,140204712566957),(359,123709890871459),(360,1013430876867133585),(361,56631627382820),(362,815225208222523485),(363,17114603677),(364,56631627210784),(365,15053020595190753755202),(367,923326993851793540),(369,4612122919274195165209),(370,932334193106534532),(372,1819524075560099884),(373,986377388634980484),(374,123709488234653),(375,119860593524899),(377,936836693155217543),(378,436900846807654432),(380,69827377455136),(385,140202833838225),(386,53330340814865),(392,1144032512986611838),(393,314470018906910242585411444806),(395,968383332164452484),(396,1153060608667295932),(398,15101255885),(402,563000534513254429),(403,68726255165481),(406,1071978770998018193),(410,1153045214564942029),(411,14631444600),(414,68722698199057),(418,56631426015279),(422,1751949738842415122),(427,572025875844038685),(438,689119468974743604),(440,122060220711062),(443,123709488226454),(444,53330340872217),(452,1013431426220458036),(454,968372886200049716),(456,995397782700515474),(457,9076816020391130185906),(462,1139545960084856994),(465,8043721780621751754804),(468,262472305979671133941301526556),(469,810733705035399303),(471,1013429776953016372),(477,9445746397714998100125),(489,999917326856273972),(491,118211594346631),(517,77379554481075717401714808),(521,227),(522,8228216244057734021172),(523,8154402231865909649460),(524,995410428694364212),(531,548888),(532,990388907281733631615105925138),(537,110621361574201334557949990),(538,441403896880578610),(539,32947139744644019507281964),(540,572025878461669447),(545,1639370194458083372),(546,1639378441399271468),(552,1648378493358686254),(565,4686035993059998187599),(585,123710025072760),(587,1139533865859792992),(589,69822209974304),(594,141302344695848),(596,68727664844845),(597,76169005104756330836492342),(607,9445881522749001547998),(608,4095641094161963606038),(611,7785354762053053759622),(619,55617340021349719261298740),(620,1769950938648330244),(621,69825297104947),(622,3247018808627530489881),(623,1751958533056086060),(624,1823994134176776196),(625,1842008532686258180),(627,262460819745340580137078677510),(629,140202162053240),(630,69827377741879),(631,2576128491365168170659189658861612),(632,3318043),(633,135254360244371),(634,1008926177124515936),(635,968386083359326328),(636,3350823),(638,14646976032994075500562),(639,1783483730447679532),(641,1819512527466643500),(642,1842030525603495980),(645,1648378493358686257),(646,14499618272979467206722),(647,14794766178158820032578),(649,463926292258414633),(650,55528894308381),(654,490917101146767368),(655,140202833838287),(656,454889953395154949),(657,68727664812061),(658,122408425186410819356295234),(662,3318087),(664,14942340130748496445506),(665,1801489334743490578),(666,14610298737421724516418),(667,1837518131762454546),(668,119688342092277903713206338),(669,1153061699789250623),(670,1144034165945630846),(671,2150158271677774314969489413120046),(676,12684083232),(677,69827377766429),(679,13960265861),(681,80273342496875),(682,80273342496808),(684,80273342496868),(685,9408695262138332397718),(687,1134987379439861884),(692,1143994578694602878),(695,963850593599782998),(696,1819523526139953198),(698,819735405523927094),(699,80273342496870),(700,684627416702812184),(702,702640708921819161),(703,572025879535558743),(704,657604719426961424),(707,48380457984022),(716,68726255394893),(721,55529028624425),(722,1008886589873487968),(728,495452588557656105),(732,68725651120160),(738,810728206269186100),(744,9408852910117267865652),(748,463893304023654407),(752,463901001746030614),(754,396364600662237203),(757,86320656449576),(764,109413554995334),(766,36573806496007914122453017),(767,4464548966684452077590),(769,262463237818372264577114382342),(774,9408654726442077364369),(779,119860593524856),(785,123709689569415),(791,563003834994483255),(797,123709823770784),(801,1491011),(813,53329871110173),(815,10268753960),(819,98966516506685),(823,69826371084375),(825,80273342496888),(827,2150190453584401461496005454520324),(829,563003286044213277),(834,1135026966690889852),(841,119860593524838),(847,981897982156111924),(852,119860593524776),(857,2251609936497372893390938084573223),(859,9408979010358152175778),(861,1819512527668027438),(865,85770296074280),(867,140202162667727),(868,12147802140),(870,1013432525396541492),(872,34088551882774),(874,1148539965200285846),(875,17114521753),(876,69827377725500),(877,3557179421),(878,60480052568134),(879,140204243083414),(880,140752589668572),(881,68723637747741),(883,572010484828921881),(884,1148519072331612310),(886,69822679744544),(887,14765670605),(889,14899929223),(891,10268082204),(892,140752589652128),(893,3691421732),(895,10268639284),(897,262470492037476332793191841836),(898,9408695262688423854230),(899,135254359851143),(900,2576128491667288936085707345477676),(902,69825498669118),(903,950360688727212182),(904,1153061707440586912),(905,131398552559686),(906,572025878662783005),(907,4026982453),(908,55529364168745),(909,572013782222954537),(910,34088551882790),(911,68725651243059),(912,105007051849766),(913,13540387581146570522690),(914,274854729019115366590001463342),(915,495452590638030889),(916,981897982155915292),(917,32989040255012),(919,4686017983609291030598),(920,572013781216305193),(921,69827377872990),(922,1787965337157812228),(923,29319698144455137270374417),(925,83019033739289),(926,563017029805252677),(928,563009333827764284),(930,396364600662450198),(931,1148555359906676919),(932,1008906931979452512),(933,8389058613),(936,135254830145686),(939,68722698199065),(940,314470321470415540720478142508),(941,936844940499099784),(942,118210789040275),(943,140754603188429),(944,609126650177158998776142250116),(945,262462330902642123870004674578),(946,1013430327111630998),(947,34088551653395),(949,110621398517228526578942012),(950,936845490254913671),(951,60480052568102),(952,56631627399206),(953,981897982155882520),(954,69827377872958),(956,69827176136751),(957,3800470685279870115872),(958,139103322169540),(959,1153061706232332450),(960,307041168527758110209454997532),(961,8523595835),(963,396347005926055955),(965,1108007568553951415),(966,463924642386993193),(967,16980263117),(968,122609976574072),(969,139102650818680),(970,69822679752751),(971,140202431144134),(972,7674638256169058181253),(973,2576128490155799620174094440783916),(975,16912310332),(976,8389484636),(977,135254360342663),(978,68727664902197),(979,100615448461432),(980,118211393142934),(981,8389361723),(982,9408965508355497582782),(983,9445881522746182525048),(984,7785255666367503343748),(985,69827176046639),(987,100615448461352),(988,135254360244374),(989,37480722203628425615786028),(990,12147802152),(993,262463237744553761983627837444),(994,4612122917624928198688),(995,436897548205482009),(996,140752589668512),(997,122060220588185),(1000,14765670533),(1001,436897545118228497),(1002,1148557009711120606),(1003,85772108308513),(1004,14899929271),(1005,3579082729849251667993),(1007,396339309344661509),(1008,436897544312922134),(1010,53332219731990),(1011,396334361072508933),(1012,68723168157725),(1013,436900847076179993),(1014,55528894382121),(1015,16980304077),(1016,139103322226908),(1018,56631627227183),(1019,59380540940324),(1020,1013431975909367965),(1021,224305472905220),(1023,572010484896292931),(1024,59380540940356),(1027,441397847553171511),(1028,1013431976714690720),(1029,1153061707440578750),(1030,572025878663061566),(1031,8523702366),(1032,140202833739929),(1033,69827377725469),(1034,463926291520200745),(1036,37480722140568683440119854),(1038,68723033915421),(1039,3691421725),(1040,1108003719927685270),(1043,1108007568553951367),(1045,14905446623357140467741),(1046,572025878663061559),(1047,14430101639),(1048,123709958095008),(1049,34088887230489),(1050,15101255815),(1051,69823015346224),(1052,69822679760918),(1053,69822679785494),(1054,1153061707440586897),(1055,53330475188253),(1057,17114521807),(1058,810733705035440260),(1060,1108007568822427798),(1063,1013430876397371487),(1065,68723637919776),(1066,4685972946511357853718),(1069,1008892084880678937),(1070,69827377856604),(1071,15101214925),(1073,314473646016437503046470615084),(1075,121504558719036),(1076,1013431975908999325),(1077,140752589652175),(1078,48381263290385),(1079,262463237855265752722788368388),(1081,314468809833471633322033012780),(1082,14905541226988136898592),(1083,396364599655661593),(1087,55531914371117),(1088,139103053660200),(1090,707148714179870744),(1092,8191286718314249896081),(1096,16980385952),(1099,1819512527667970077),(1102,810734253583138868),(1103,86320656449656),(1104,3557138464),(1105,53330475188249),(1106,1139532215585505332),(1107,572007186361409558),(1108,123155571064928),(1109,5756041750219114078261),(1111,16980336836),(1112,3800421122591875735577),(1117,9371648620261460353046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1614319812d0805 0xb1c2cf8343067e 0x4b620b83990642 0x16142df80050745) (w 0xc8420181310252 0x18cc20b83010732 0x6b420c42c78712 0x4b431882c70c82)) (q (w 0x18f41cc8321082e 0xd841578414825b 0x4b41c683710636 0xfcc34f41ad869e) (w 0x35c2e242c787da 0xc861a0883c8637 0x83a1acc0690f61 0x1f521c4c63d0fde))) (q (q (w 0x22bc12f438d88fa 0x18f410782c50bbe 0xe8e31e820f0fde 0xc6e1b886f30635) (w 0x18f410783a307da 0x18f410783550fa2 0xd561c4869f114a 0xcac1d1854f0635)) (q (w 0xfcc31e820f06aa 0xc6e1aa863d041e 0xd5622a83f10719 0x101201fc03f0975) (w 0xc6c31f4389875e 0x10340968408871b 0x7ec06c8220825b 0xf0405842218902)))) (q (q (q (w 0xdc416382af06c2 0xd3c160800f002a 0xabc16343a381ba 0x3440d683710592) (w 0x6b616083a300ca 0xb1e052809b0b8a 0x97a1d1c0ab1139 0x7bc35944098bbe)) (q (w 0x1e6c3ba8211042a 0x18ba20ac4ed0796 0x18dc3ac84430822 0x159405a87750a66) (w 0x149420a850f0f36 0x217427681b10796 0x167c1b186390c5a 0x6b41d141b1858e))) (q (q (w 0xe9420ac5bf035b 0x105c0d886d8882f 0x10661c087ea8363 0x71c11882530e05) (w 0x8c624284bb0e66 0xdcc1e384170831 0xd3c0d8862b0902 0x18cc163859f05e2)) (q (w 0x8f431b441b8c7a 0xe3431984850836 0xe8a11ec34f10be 0x167c09285bf01ba) (w 0xe9420c40dd858e 0xe0406e80e88747 0x8f4059831d0c66 0x37631e82c70b3e))))) (q (q (q (q (w 0x6c211ec0150755 0x18fc1e8885d05ee 0xe6445283ff0fb6 0x1204315840905ce) (w 0x2cc1b8834f06e6 0x6b42df812501d2 0x167c06e863d0702 0xcc1cb41b1858e)) (q (w 0x10240d8803386c2 0x177c1b8837308de 0x3a405980dd069e 0x167c1c085bf024a) (w 0xb1c0d6823d0c7a 0xf1c1d1838c8363 0x167c0d685bf0362 0x1a7a0d8c63d058e))) (q (q (w 0x211211ec3d907be 0x97c1bb83290a9e 0x18cc16385df0d3e 0xb9e08080dd0362) (w 0x954149827507a5 0x37411e8407023e 0x6c431982e7075a 0x18cc19f831b0c7e)) (q (w 0x228a06ec4150362 0x6a414a41b184ea 0x16fc1d2838c847b 0x19041f08633035a) (w 0x132c3af42e781ba 0x6e40e884be8653 0xe220dcc48f0986 0xe6406e8641099e)))) (q (q (q (w 0x105c31941d185ce 0x7461c682e103a2 0x13220dcc4cb0371 0x199c149826d0e26) (w 0x18fc31b8635092a 0x594159831b04be 0x7440d685bf0246 0xb1c2cf85df05ce)) (q (w 0x6b606e864108fa 0x10443fa80390f85 0x61618481848073 0x65e1e781970801) (w 0x9607680250df5 0x1a120e8c33905e5 0x19d2173c63b07ba 0x48c37142f38002))) (q (q (w 0xce60ea82668613 0x89410d81f50459 0xeb41da86a88713 0xb604f802c8747) (w 0x1c0a1d5c1dd0679 0x129c1e8c1bf05ee 0x16e43d582970526 0xb7417083f887a7)) (q (w 0x1f7c156873485bb 0x1dac17f872285c3 0xe1424286d90942 0x88c18a84850946) (w 0x1b1c16743f98eea 0xcfc267834f080a 0xa74451440987c2 0x182c20485f3082b)))))) (q (q (q (q (q (w 0x47c388440984ae 0xa74267826d0526 0x182c20a85f3067e 0x9b420485ef0002) (w 0x1e54038440982a6 0x6ac25040718a16 0x1cca20ac2530522 0x185a20bc223038e)) (q (w 0x125a20cc3ad076a 0xf8c3ec441b876e 0xb6053802c883f 0xb42210c3b50669) (w 0xdf439b42d1827a 0x1be216806e885f 0xea03fc3e700fd 0x8c201dc53f0332))) (q (q (w 0x1e841e94199901e 0x57e215815e8463 0x15d2197c32f063d 0x69615282a7034a) (w 0xf4e34688150d1d 0xe1624383850945 0x31e06380d10b49 0xc6203ac07503a1)) (q (w 0x435541d189a2 0xcd41f183198d02 0x67c3494335877a 0xc641de818f066a) (w 0xc3c21c418f89a2 0xc341858732833f 0xc660008626861b 0x70e0e181c70849)))) (q (q (q (w 0x130a0e3c3dd053d 0x85214fc49507de 0x1c6c15983710166 0x20ac3c384e0866b) (w 0x77a1dec1230fbe 0x141c02cc0ed00b2 0x225c26f84e10873 0x2e405a86ed0f2a)) (q (w 0x6c43f2824304a2 0x21ba128c381025e 0x110e1058643004a 0x1f9405c83bd04a1) (w 0x94610586430702 0x5e427c85730a15 0x8cc048820d02f3 0x1c2048c781046a))) (q (q (w 0x12143ba8245041a 0x6a404881a904ea 0x1e543f280b90886 0x6c413a87670dda) (w 0x1c61288381025e 0x2460ec8253052d 0x1b520d8c3810c79 0x19041ff83c70e76)) (q (w 0x4bc0d6834f01ba 0xdb431f41ad8362 0xc2c1e841b18636 0xe1414985b90806) (w 0x4a433d8297094e 0x18e43d586f704aa 0xdec18d863f0c5a 0xcfc40841b18362))))) (q (q (q (q (w 0xb1c0d8863083b3 0x6c60ec86330c7a 0x8d621f887f0231 0x18c21b6c3cf082d) (w 0xe041bd859f058e 0x9f42e8812c858f 0x133c37043bd899e 0x110e3a2821087a3)) (q (w 0xa2026c2830099 0x9d441f402983c6 0xa0e044811883c7 0xbd40ff839b0332) (w 0xdb4061822307fe 0x12141bf812f05f2 0xd1c1b04199879e 0x16fc333883283ff))) (q (q (w 0x7840ee8584888f 0x78608f8137027a 0x8ea224c3a50fb5 0x8ee43484070732) (w 0x4ec09b84470b3d 0x18fc11183c70476 0x8ee06e863d041e 0x114e434885f0d99)) (q (w 0x18b410581990501 0x18c41e7867b0c72 0x374107863f058e 0xcfc22941998c7a) (w 0x66431985bf026e 0x114e38488628503 0x1d5c13882770356 0x12143168639088e)))) (q (q (q (w 0xe6437744578202 0x18fc14082550db2 0x117631e80dd041e 0x4ec22e86cd1061) (w 0xe7c1d384570b3e 0x95436c81190732 0x18dc0cc86330502 0x374107863f0c62)) (q (w 0x6c432042818c7a 0x1b7a22bc59f0502 0x130a22ec47f01be 0x135c23b874708b2) (w 0xa14071847f045a 0x117e14084570c82 0x14c416c85710edd 0xe240c281690c6a))) (q (q (w 0xa1423f862d0c72 0xbd4320845d0c62 0x18fc20083ff0736 0x18f416386370636) (w 0x4bc071845f078e 0xe26140863308ae 0x954118c2310805 0x1cec1c4445d874a)) (q (w 0x115c097863d058e 0x70421243898c66 0x6f60e18295037a 0x130a0e0c11f0779) (w 0x120c149826d099e 0xee433384a30382 0x70631f83d10732 0x7020e1c41f0711))))))) (q (q (q (q (q (q (w 0xe24140864108fe 0xfa431e81c3041e 0x7061c482810c82 0xacc1ac835d0591) (w 0xd441d783530bbe 0x8ec32041c38382 0x8940a0826d077a 0x1dc41d581690b0a)) (q (w 0x11c405186350b7e 0x70c1a883af08f2 0x83c31f86370c22 0x70e31e81c1069e) (w 0x3160e180a50189 0x1a7c22c8049063d 0xac415784050b8a 0xd4c1d782c906b6))) (q (q (w 0xacc1b483c706a2 0x3142cf837f06d6 0xd1c1a786310166 0x16fa0e1c63d0382) (w 0x3ac2e281230156 0x2cc0e180530086 0x18c42cf837f06a6 0x18f406281c1069e)) (q (w 0x3c11684c68387 0x114116870e801f 0xd4c2ef800f0b8a 0x3e0e180c50382) (w 0xabc320851f0d3d 0x9b4164823b06b6 0x177c116821f0ec2 0x70c062847908e2)))) (q (q (q (w 0xd4c2e28623001e 0x87a007c1c106a2 0x2ac223826d045a 0x167c23c8471001e) (w 0x7041a7820f0c7e 0x3e0e1863d018a 0x1bdc0cc822d09ad 0x11e42ff867b0166)) (q (w 0x83c31f8631068e 0x18cc16381c1069e 0x8b2062c63d001e 0xa143a3804d0362) (w 0x3141e383cf0c82 0x18c423c847508e2 0x3c31981c1069e 0xff417b849e801f))) (q (q (w 0x424318404d8742 0x6c42cf812f035a 0x18ac319863d0c82 0x20b431840c5801e) (w 0x314007862b01ba 0x31618d863f0c66 0x117206ec39b0e49 0xcfc11d41998252)) (q (w 0x3c3158275018a 0x9d40b78334801f 0xfa40f0812c835b 0x133c1c680c50932) (w 0x314308800f0c82 0x31626084dc801f 0x7c2096c13710d1 0x1cf20d8c0bd10aa))))) (q (q (q (q (w 0xf9400641c185f6 0x27c082400d87b6 0x5d605a8174820b 0x3220e1c0b30da1) (w 0x3f418b40c980ca 0x212207ec49507d6 0x1c7a0f0c47d07d6 0x7c640e825b074a)) (q (w 0x11602880450591 0x16d2028c1af040d 0xac172420f814e 0x8ee00086808057) (w 0xe72140c0010cf9 0x433f42c78902 0x5361d0814c85f7 0xc6e06086bb10e9))) (q (q (w 0x1e9218fc3ed0ee5 0xd40b1433588ca 0xd4e129850486a3 0x3a19ac3350405) (w 0x19ec2e040098012 0xd6e1c2845c86b3 0x1ea20d1c1e90345 0xa1c08d435d819a)) (q (w 0x1b0c313411b80fa 0xe2612a85c6850f 0x21c04181b500f1 0xe5c04a82a280f3) (w 0x214a041c3610fa2 0x48c2be409584ea 0x12441d88032836b 0xe5e053800e871b)))) (q (q (q (w 0x222216ac2d5001d 0xaf41ae439d87ee 0xfb4379808286bb 0xd3c3f786a90922) (w 0x189c18c88810c32 0xa0c17440838bb6 0xebe05585ea8507 0x186c09d83a31061)) (q (w 0x197c1a8861c877b 0x28c0538287001e 0xfa4314822304ee 0x188430a83bd078e) (w 0x186c09d88910c4e 0x3c40f85bc814f 0x1d7430987bd013a 0x2b6056800e877b))) (q (q (w 0xfae24c8287049e 0x1b621fec3f30d51 0xe6c1ff4425849e 0x115e21e84a6888f) (w 0x1ad222cc285053d 0x48c450445d8002 0x1e940d3820088bf 0x8061258089052e)) (q (w 0x118639482550d09 0x2c2054c0a9001d 0x27c00740b183fa 0x2be057800e813f) (w 0x3a113c227001d 0x7f411641f583ea 0x8a60fe8228845b 0x3a0b3c167001d)))))) (q (q (q (q (q (w 0x1b2400742cd859a 0x11ce306800e88c7 0x3a23bc5f9001d 0x1adc00744798956) (w 0x3e607c800e88f7 0x21120ebc1d7001d 0x7f40af448383fa 0xb6016800e82bf)) (q (w 0x3a0fec20f001d 0x9141a9400f820a 0x83e055889e820b 0xdf4102867105c1) (w 0xd4e1f483d0848b 0xb7a247c3e107a1 0x120a248c0ab013a 0xd3c3a884958fa2))) (q (q (w 0x6c019801c892f 0x120c058837706e2 0xc741a7846f0fa2 0x20d41e384970067) (w 0x13441ab800e88df 0x48424786e10ad2 0x118c01685810aea 0xb4423780af013e)) (q (w 0xd5e1e3841f106a 0xb041bb87650031 0xf64019884888df 0x27c0498377003a) (w 0x3a00ac31d002a 0x1b8426882750446 0xcc3e885750ad2 0xd5c20f834f08fa)))) (q (q (q (w 0xce00a83e3106a 0xa2c049c29d0525 0x3c24781210622 0xb423b82a90b02) (w 0x20d418e80af08c6 0x1d441a7819305a2 0xcc24b83e302ca 0x11ba007c01507c6)) (q (w 0x54c1b082a301a2 0xd3c07180a50136 0xcfc1764015863a 0x1e32007c015001e) (w 0x1b640fe40158572 0x7406b83768067 0x34600783b5075a 0xd7c16480470055))) (q (q (w 0x9d43ba402b857a 0xf7c01583b70c16 0x183c00780d1067e 0x344007802b0bc6) (w 0x12041ef8843067e 0x24a023c34f0326 0x182c2c0812104ea 0x178c0a985bb0c1e)) (q (w 0x124015832d0022 0xedc023844b065e 0xcfc068800f0772 0xaf41ef83771086) (w 0xae1a781930902 0x14f424284610945 0x4c34282a5028a 0x3440158019059e))))) (q (q (q (q (w 0xedc1d683b50772 0x3e1a7800f0732 0x8fa015c4cf1079 0x11e36c8119070a) (w 0x84a024c1370775 0x55428e40938362 0x35e061870281a3 0xd6a090c1dd0cb5)) (q (w 0x16f411c837b079a 0x51630c861b050e 0x1af20aac3010789 0x64e2e9816583e2) (w 0xa020d8c1f10b81 0x13c0c34213876e 0x2f40b78092809f 0x189c0a286248127))) (q (q (w 0x186c2de81290c2a 0xfec0808627074a 0x80c0f38704828b 0xea20c3c22d049e) (w 0x218c0d583790eae 0x46417f86150c42 0x1ccc22684850946 0x9d4062818883cf)) (q (w 0x4b42de40c5817a 0xf3c30d833f0612 0xc64096c223078e 0x160c09587e68407) (w 0x60c2aa86a900ea 0x4dc1dc809d02ee 0x186c19f80210f6e 0x128c1c581e68307)))) (q (q (q (w 0x16f414381230046 0xdfc18c84850932 0x60c0a68148847f 0x12a417484e1047e) (w 0x188425a805d0c3a 0x121406286130c2a 0x9b415b837f0632 0x21a20c1c20304e2)) (q (w 0xf1c09b8203867e 0xc642bf861b0e66 0x4640448110847f 0x16f414381230946) (w 0x121424c86150c42 0xf5411f827104ee 0x108a088c3190e66 0xd240f3825309ce))) (q (q (w 0x60c018836708ce 0x9dc1388111096a 0xc6424280c50c42 0xc618c812d06fe) (w 0x101a062c2830525 0x4fc0bd4111827a 0x1b64252412d8772 0x5ec2068399050e)) (q (w 0xcc4096813d07ce 0x3c30c83190002 0x4fe267880a825b 0x1b641d3839f10e5) (w 0x76c136813f0c52 0xa1c093833d0526 0x16f418386150c42 0x3c30c83190002)))))))) (q (q (q (q (q (q (q (w 0x2022096c12d0b06 0x4b41dc83e7026e 0xfac1a880ac825b 0x274055861d0aaa) (w 0xcec3fc83c7082e 0x4b430a86210d52 0x5ee00786190632 0x4dc0bd83dd0405)) (q (w 0x15407a802282f7 0xa5c27881db05f2 0x160c1bf8205018a 0x5dc09d813d0b3a) (w 0xc6430a86210706 0x186400082870b7a 0x11aa011c17b001e 0x3141cf853103fe))) (q (q (w 0x167202ac4850946 0x1541bf80a7814e 0x8c35482f1055e 0xc641fd86150c42) (w 0xa1c2de812d0746 0x5ec00786190002 0x48c0534023867e 0x5ec2de812d07f6)) (q (w 0xd4c31440238046 0x8e09683a30046 0x67c0a4803101b9 0xdb42bf86150c42) (w 0x186c1bd83cf009a 0x15618c84850046 0x4bc01881970e49 0xdb42bf86150c42)))) (q (q (q (w 0x12141bd83cf009a 0x15439783490632 0x2b2018c0230c36 0x2f43098285030e) (w 0xc6407480e30166 0x16f4097862906f6 0x186c1b18031028a 0x1672018c0010046)) (q (w 0x16f401880558146 0x29e19181de8063 0xd8c00081450061 0x186a018c0230c36) (w 0x15206ec02303e2 0x8c30d80558702 0xc436b861881eb 0x184c1fa878a825b))) (q (q (w 0xeba0a2c47d04de 0xc430c834f104e 0xbd4053803a82f7 0x5ec1e384470802) (w 0x8040a284df0a0e 0x4bc10c8297037e 0x16f407a812d0b3a 0x18a423e824f01ba)) (q (w 0x8c30d86150c42 0xee0188619069e 0xe6c0d582f901ad 0x4bc3bc82970742) (w 0x121412786d90f4a 0x35e1e58446814f 0x8c30d80a70075 0xff2053c6210c2a))))) (q (q (q (q (w 0x1c540a140dd87da 0x1674011861b0076 0x1c542de8055014e 0xee011861b0076) (w 0xec0564055872e 0x664185867a8077 0xe9425184870806 0xec2de8287014f)) (q (w 0x1542ce8381025e 0x1264011861b0c2a 0x167412886128077 0x176c310835d058e) (w 0xf0c2de80230c36 0x189c44088430c52 0x8e01886190076 0x1bcc15e83bd0aa9))) (q (q (w 0x8c3e880dd0106 0xd3c01d86270f1e 0x8e31280310c32 0xa4a018c1a70e55) (w 0xf4368403b847a 0x138c3fd403d8e3a 0x20e270831a80ab 0x2b42cb40dd8fbe)) (q (w 0x3d2096c25501eb 0x9c43848863073e 0x1de42d784270522 0x1db42bc4143890a) (w 0x51604e81350f32 0x16a4431813d109d 0x5142cb83a5073e 0xe6424284270686)))) (q (q (q (w 0xe7c17c8452828b 0x15ec07a8485024e 0x10f40a181d3028a 0x4b401981190ef2) (w 0x109c2d58411046a 0x16b42da84850b5e 0x11341ea83128067 0xcc2db40f5861a)) (q (w 0x176406e40338002 0xca400683d081bb 0x9d42a4412d876e 0xaac400823a8287) (w 0x50c0e880570876 0xedc33f86f9023e 0x191c096868b09a2 0x4143d9849a80af))) (q (q (w 0x35c29882db018a 0x3162428131042e 0x185a063c0c70e0d 0x1cc07c41058666) (w 0x1a5a039c75b08e6 0x144c00a40f98fd2 0xfb427a40158822 0xe3412f412d87e6)) (q (w 0x4c6160834f0fde 0x136c0c4831500dd 0x6fc001414388ca 0xa5c01b829308be) (w 0xe12680ed01d2 0xde0b380ad0fad 0x51606a80db1109 0x133c0e3805f1079)))))) (q (q (q (q (q (w 0x5142cb81270af6 0x47c06d80d50af2 0x89202fc0370b52 0xfa4142805f021a) (w 0x16a423f811f03ea 0x12a01bc167006e 0xfa4142811d00fa 0x7d410581b503ca)) (q (w 0xdc09184b3023e 0x12c0fa81cc8097 0x12c05685c88097 0x12e01b8123025e) (w 0x17e2e480a90e91 0x1f62c083b90605 0x4fc024829f0025 0x35403e83e9099e))) (q (q (w 0x17c23f828501b6 0x4ac09781230096 0x133c1324049806e 0x1f61f485bb08fe) (w 0xeb439480ff005d 0x46a017c19d076a 0x1f2054c1a10722 0xa141f480a9005e)) (q (w 0x1240da80d50606 0x4bc091804b00be 0x16a2017c11f006e 0x169a01bc7d710b6) (w 0x48c2d940338066 0x107c01940498ba6 0x12e00085c68067 0x17e1cb841f006d)))) (q (q (q (w 0x200203ec1230b99 0x11a054c43d0382 0x88c227844d0392 0x1cd2023c4850972) (w 0x1c2427f852100ba 0x11c13b828d04e2 0x48c0b884a90152 0x1f42e5837f090a)) (q (w 0x1f5c011805f0b8e 0x48c2eb85cf0b86 0x11e1cb8049005e 0x11c2ea841f0095) (w 0xe5c02480370246 0xbc01b80490066 0x1a62017c0ad072e 0x43234033801e))) (q (q (w 0xffc17b80f6808f 0x100c2518487094e 0x17e1d281250046 0x169203ec5a30011) (w 0x15e41b1807d001e 0x2203ec0230ab2 0x102409f40d5902a 0x4f40bb82ca81b7)) (q (w 0x1b641cc82090b02 0xa8c0a9829d0046 0x19ca07bc2af067e 0xa8c167813f0812) (w 0x147c1ed82ee81ff 0xabc15180ff07a2 0x182c000860681ff 0x15bc07f856901ee))))) (q (q (q (q (w 0x137a07bc2a3001e 0x1eec2ae83cb0f06 0xbfc20140ff888a 0xb643bd80ff05ee) (w 0x104414c8553025e 0x20041c082d3035e 0x15a42ac82ab0aee 0x3dc2d2856f04ae)) (q (w 0x111a07fc2a30c16 0x77c284850d070a 0x4bc16c829d052e 0x9a41b7410d8702) (w 0x314162860f08fa 0xabc097877b021a 0x35440081af087a 0x3fc2bb841105a6))) (q (q (w 0xaac14c85530702 0x156407b85a50546 0xa8c303856f069e 0xa8a06ac2a302a6) (w 0x35c27740ff82a6 0x35e24283cf0186 0xb141fb84550659 0x35c307800505de)) (q (w 0x6ac0df843d0b02 0x1d041828293003e 0x157c14e805f06f2 0xaac14c85530002) (w 0xabc06a837d0ab2 0xa8c07b85a5025e 0x8c151860701fe 0x8b42408006803f)))) (q (q (q (w 0x1694004807d0bc6 0x53c0a883630efa 0x7c011815301c6 0x1c0c88606800f) (w 0x22ac0d240078abe 0x185a02fc0070146 0x17c2b7807d8002 0x1c16f82eb05ca)) (q (w 0x157a02fc3970abe 0xb9417582df00fa 0x7dc3f2407d800e 0xa941b083990702) (w 0x17c2bc8673025e 0x1df42d28007054e 0x1f42b7855f003e 0x361f0800c800f))) (q (q (w 0x4b202fc47f08b1 0x10c40af407d87c6 0x1d609a807481ab 0x25a06bc42b086d) (w 0xe043f040978132 0x3de21687248133 0x1de207fc24f0669 0xad407a410d890a)) (q (w 0x46e097824481eb 0xf341e4819908c5 0xb5414c812f07fe 0x19cc2d2837b000e) (w 0x93c38c8558824f 0xe5c096c023000e 0x93c1568602828b 0x40e3d98102829f))))))) (q (q (q (q (q (q (w 0x8540f781c50285 0xe1411841438422 0x118a0a8c4030616 0xa641ff815104aa) (w 0xe04003812d03ae 0x3c2d2812f0ce6 0x49a0a8c1450af2 0x15bc0a28579025a)) (q (w 0x36c161415382a2 0x36e0a88673054a 0x36c164832100d9 0x15a40a9833f099e) (w 0x10a200fc145003e 0x14c4384834900ba 0xdfc20880f50152 0x15dc0cd8503090a))) (q (q (w 0xbc06082f90952 0x15e409685530532 0x19cc0a8856f028a 0x1c24285750046) (w 0x85200fc559003e 0x5bc39385fd0a76 0x8c3398577017a 0x5142bc81510ade)) (q (w 0x1b4267812680db 0x15bc09681450af2 0x12a40a1406d82a2 0x36e24282750312) (w 0x2f403685690126 0xdfc0038023003e 0x15e433981510ade 0x372003c559028a)))) (q (q (q (w 0x41c001401f83da 0x1ad4001c123049a 0x42da406d8cea 0x41e12381ea8127) (w 0x49e055809d000d 0x3440c586770fd9 0x1fdc15582c900a6 0x1a3c348865d07a6)) (q (w 0x84011868d02b6 0x863ae80e1000e 0x5202ac52100a9 0x140c003852d006a) (w 0x9e413d825d013e 0x1924111848501f2 0x1a4423e84810d32 0x1a00ac6970cfa))) (q (q (w 0x543dc84f30086 0xf0416485c90046 0xe641c784f50602 0x1a3433e834f06c2) (w 0xc942e44015878e 0x1a5c04f809d02b6 0xcac16440d18732 0x1c3dc80150086)) (q (w 0x19f42f980d1062e 0x1a3c1a783610d1a 0x561c0837f0cfa 0x346057809f0b49) (w 0x104c0fd839304bd 0x6ec1b985a50f72 0x12042f982b1055e 0x209a070c34f07ae))))) (q (q (q (q (w 0xabc2488023002a 0x2ac23e834f0be6 0x5624c837f0cfa 0x2ac3cb83b301f9) (w 0x543f7869681f3 0x19f442180f909ea 0x16a200ac5f306fe 0xdc200ac0150146)) (q (w 0x17cc12f84f507e2 0x5434a40f983c2 0x1a5c193868c802b 0x22a2096c28101fb) (w 0x210c20d87d1018e 0x4b423e834f01fa 0x1eb2063c3970d2a 0x1e3422584690e42))) (q (q (w 0x8a096c16f0b62 0x55416440c7818e 0x13d43f782af06c2 0x50e421834f0f2e) (w 0x17cc0a182c108ed 0xb0402187b88287 0x125407c404381a2 0x50a07cc7ef0836)) (q (w 0x3e2021c47d0086 0x3f40218843069e 0x31c00a80230086 0x19f41bf8694802b) (w 0x31c2d480150087 0x31e03e867c802b 0x97c19580211041 0x8624085f309ea)))) (q (q (q (w 0x39207cc3270045 0xe5c34680230a2a 0x19f406381ac81cb 0x8c00a869906fe) (w 0x1a541bf867d0fde 0x342063c0e50b52 0x1a3a068c34f07ae 0x19f40688649018e)) (q (w 0x3942d4869506fe 0x31c3718696818f 0x192413a85c9006e 0x1a541bf867d01a2) (w 0x5434c80e50b52 0x39c41d40c7815a 0x16a406380150d32 0x70c1b840e781ca))) (q (q (w 0x1a6413a85f30262 0x1fbc03e80c7002a 0x1f4429869680fb 0x5434c827501ce) (w 0x219c1b0407d818e 0xd3c00a869901c2 0x31c127807d0c92 0x38445740158d2e)) (q (w 0x31c1a787ef0042 0x10c00a807d0c92 0x5fa00ac0e50b52 0x364110821f0396) (w 0xc9c1cb402183f6 0x1a5414086970d1a 0xfe2021c02306c6 0xc3c1b4407d84ea)))))) (q (q (q (q (q (w 0xd1414440c786d6 0x1d6425c86dd0e66 0x173206cc4850822 0x1a070c6ad0fd2) (w 0x4e00e80190026 0x9f43e483e507b6 0x76021867c8033 0x10d2072c8a102e9)) (q (w 0x1b42ea40e7870e 0x35c07f406d8b6a 0x742d440ff820e 0x11d4159812c820f) (w 0x2cc23e837306e2 0x5a42ad412d8bc2 0x54614286548287 0x53a0a9c3210af5))) (q (q (w 0x4bc1bc820103aa 0x5cc07287e4829f 0xc5a072c12f03d2 0x34c05283750136) (w 0xec400940d3869e 0xca41aa81b902ab 0x954053415f88fa 0x1c5c12080e4814f)) (q (w 0x1a072c12f004a 0x4600d8011002e 0x16d200bc1b10c91 0x29a00dc5d50132) (w 0xe0400a40998252 0x2ac04e8316814f 0x11dc1b741678022 0x441a7847d104e)))) (q (q (q (w 0x6e00d869682df 0x1ab2070c12d01c1 0x5a096c655025a 0x8c0af812d01c2) (w 0x11f41b781670022 0xc9c2e54017869e 0x4b619385aa81c3 0x59c00d81f101c1)) (q (w 0x1f2c3a8836f0166 0x8c1a7847d002e 0x57c07e801102be 0x3c0b780110046) (w 0x6e0528144802f 0x40a00bc3f5002d 0x52a062c2f9018a 0x386218842d0312))) (q (q (w 0x3f624080210ad1 0x9d40d1803d10dd 0x4c427b403d82d6 0xd3c3f787d10f22) (w 0x4c61cc81038022 0x1fbc0098413012d 0xd3c24180b11042 0x2c6275820e812f)) (q (w 0x1af41d285d30d7e 0x4bc04a41458262 0x194c1eb889e812b 0x2ac05185b3012a) (w 0xd3c1d285d3028a 0x4a04ac1310d7a 0x63c347413187da 0x2540078694828b))))) (q (q (q (q (w 0xd3c3e88096812b 0x1e4c32940978902 0x5942e9824d0e2e 0x1a0afc6950ba6) (w 0xd3c04e83d70156 0x1af41e1810282cb 0x2c435f8095084a 0x4405f409582be)) (q (w 0x2fe00884768163 0x982081c01108f5 0x4403f415f8022 0xa6008802880ff) (w 0x1ca0b3c011058d 0x443bf40738022 0x4600880d282d7 0x4204ac00f0129))) (q (q (w 0x9340f140118902 0x5be0b285d481a7 0x1eba088c4930221 0x73a0b8c4cb0652) (w 0xedc3f8417b82be 0x8c38c86a082ff 0x58a0c1c5d3049a 0x3bc249416384ee)) (q (w 0x56c06e417f82fe 0x1aac35886710046 0x4bc1be82050d42 0x37604a86870b66) (w 0x57c07480bd0ca5 0x4bc06e86bf039e 0xf0c34385b306fa 0x3760c180950d7a)))) (q (q (q (w 0xcfc26880ef0815 0x1af41e180dd0d2a 0x58c10c40dd8306 0x2ec35886710d7e) (w 0x93c097837d01d2 0x37435080950d0e 0xa40ca415f8b66 0x21b4374859103f2)) (q (w 0x1419b8023045a 0x194c059809d02be 0xdf4097887701d2 0x60c2d980950d0e) (w 0x114116821a8053 0x1e9c3398493055e 0x9b4055809d10d2 0x93c38b82930ca6))) (q (q (w 0x60c06e8137067e 0x83a022c0290d2a 0x16441dc811100ea 0x60c2d980450256) (w 0xa60148695067e 0x34c022c0a30ba5 0x6a069c6bf0052 0x37603d801b8136)) (q (w 0xb741ca810500f1 0x19cc03d811d022a 0x1e609c809b014a 0x1e203dc1210045) (w 0x1644035829304da 0x4a412680cb00f6 0x194c1fd80290202 0xa4022809501a6))))))))) (q (q (q (q (q (q (q (w 0x1e61e1817a808b 0x1ee38184890a45 0x1644030c0610035 0x8c114865b03ba) (w 0xa405180290ba6 0x4e406e8086812b 0x2540b88192810f 0x11601480a3008a)) (q (w 0x4ec44883ab0d79 0x11434a80290046 0xa405185d30b22 0x2541148060812b) (w 0x1fc20c40618052 0x25403580610196 0x18601480450d2a 0x184207845b010d))) (q (q (w 0x2540a0806b0682 0xa601480450d2a 0x4a022c37d0029 0x2ec041406190d6) (w 0x4bc3f287df016e 0x8ec356406b86fa 0x12e02585d480ff 0xf641d80b50079)) (q (w 0x195a041c0010d81 0x1a02043c647002e 0x1a2204ac6af002e 0xfa052c6c1002e) (w 0x1a4201fc56d0a72 0x197205ac42d0afe 0x5c34c40bb8ffe 0x5cc0ba40cb8cfa)))) (q (q (q (w 0x5c35c40d383d2 0x5c33c40dd8d06 0x434b41058cb2 0x11e0238654822b) (w 0x14612c80510669 0xc61258031106d 0x173208ec3bf02a9 0x19fa090c6ad028a)) (q (w 0x1fa095c6a5002e 0x5942e64139801e 0x1c4001807f0c9a 0x25400181210052) (w 0x4e400a40718052 0x1a9c01480710702 0xd8c03f40718cca 0xf2038c02900e2))) (q (q (w 0x1a9c04a86fb02b2 0x82c321802906c6 0x59c326403d80e2 0xa403f86ad007a) (w 0x1c60b385c0807b 0x25c05988210239 0xa41c081010fc2 0x52a03fc481069e)) (q (w 0x904069409588ba 0x9d441d80310526 0xc6105864301c2 0x190c01880dd01c9) (w 0x4bc1c0820b004a 0x192a012c02906c6 0x2ac04e800707ae 0x392018c34f00e2))))) (q (q (q (q (w 0xa41c0820b0c86 0x25e22e868280e3 0x402580790d15 0x25c0018071008e) (w 0x7c0ad803080f3 0x1cc404a812f0006 0xa4011803d0702 0xa6c03f8030812f)) (q (w 0xf439880970c86 0x56c17d40318046 0x1cc404a812f003e 0x196203fc0290702) (w 0xa4018807f05e6 0x3f2018c023007a 0x175c1a780ab07ae 0x9406e80870006))) (q (q (w 0xa41c08363002e 0x96014838100f2 0xc401282f30209 0x9601e8029045a) (w 0x113c0b682770225 0x197400786588063 0x1a03cc02905e6 0xf5c2e480ab0042)) (q (w 0x1924001834f0902 0x1cc404a800f002a 0xa417d802900f2 0x1c6440c80548043) (w 0x17640f687f705fa 0x1e4010815b102a 0x94011822d0062 0x5c0194021807a)))) (q (q (q (w 0x1014194800c8063 0x84c34584cd067e 0xa401882810002 0x1952006c0250042) (w 0x19d4038800302de 0xf401483810d6a 0x1ad40354003801a 0xc34480230cea)) (q (w 0xa3c02a4003801a 0x1c6402e82f1003e 0xf1c173815b102a 0x4dc01a82030d46) (w 0x8c03683b9024e 0xf4007868906fe 0x1a5c35a86750052 0x1a001c00d0006))) (q (q (w 0xe7400980ab00ea 0x3a42c980b3026a 0x1b404e80050fa6 0xdfc3608151025e) (w 0x29401e80231162 0x7e00680290006 0x7c34b82d700d9 0xc05286c106fe)) (q (w 0x4c2001c029001a 0x5c2e3400d87e6 0xe840f9401f8bae 0xf340c284008043) (w 0x4c1d683d0804b 0xce193867e8063 0xd60018023001e 0xbfc01ec05101fd)))))) (q (q (q (q (q (w 0x93c36c87a5021a 0x8c0018485064e 0x108409f801280a3 0x133c1f4805f050a) (w 0x1a2c015858880ab 0xce2015c33f001e 0x8641bc874b0402 0x56c10e824f025e)) (q (w 0x32c01480dd0256 0x8c0018029006a 0x51c2c6403580a2 0x133c16b83210b96) (w 0xa41bf83270d4a 0x14401a80230006 0x1a34330814e80a3 0xc9c127802906fe))) (q (q (w 0x14401a80230006 0x8a001c00301aa 0x168201ac003025a 0xc01181670b46) (w 0x169c2d580350b6a 0xc9c04940358006 0xa401180350006 0x12a001c0030b56)) (q (w 0x42c00140358146 0x46008800280a3 0x8c2e087310b99 0x81c0ad864a80bf) (w 0x28c02f824d0e2e 0x7a02fc0230006 0x21c0f486db0266 0x8a4079836300be)))) (q (q (q (w 0xc06680030052 0x1c04d8002803f 0xc00f806900ca 0x28c00140118022) (w 0x7c28a85c6803f 0xa417d80230022 0x8a00fc0110d12 0x7e00f80110066)) (q (w 0xc01480110069 0xcc07c80508067 0x26438c86a28067 0xc0718427049a) (w 0xdec01980010046 0x4400e8029003e 0x145435140118006 0xcc00f80010046))) (q (q (w 0xe9c01e401d8052 0x7e12d86d9021a 0x1c6400f81d90d49 0xcc00e825b0022) (w 0x2b4001c0030046 0x83406280808023 0x190c13a812f082a 0x27a00ec4850416)) (q (w 0xc1cb401f8006 0xe9c04480d68053 0xc00780d08067 0xf609486e2806b) (w 0x146001813500e5 0x17e0318067000d 0x7d2031c003015d 0xc37f40658006))))) (q (q (q (q (w 0x1a600184fc80cf 0x1d8a035c0030599 0xc3c0406d8006 0x26001800880e3) (w 0x11e2039c003017d 0xc08140758006 0x9e001802680f3 0x7f2016c0030059)) (q (w 0xc113407f8006 0xe001802e810f 0x1a5200dc0c90035 0xbe2d480430196) (w 0x1a00dc13b0035 0x165a021c0630de6 0x20bc18f40898022 0x1fbc00f802d0086))) (q (q (w 0x148c044402d8052 0xa4016807f090a 0x22601485b2805b 0xb601680290b4d) (w 0x38400e82510ba9 0x3402140958012 0x254006c7ef003e 0x10e40db40438022)) (q (w 0x90c07484ff09be 0xa4c3ca80e10352 0x195204ac2750dda 0x4400685c10132) (w 0x10e05380430c86 0x342e9854b0d79 0x10e01680430022 0x14dc283805909c5)))) (q (q (q (w 0x1660978009069a 0x164403841102f1 0x1234119808d0186 0x1c3405c81a900e2) (w 0x3a414987670f2a 0x29c00e8081012a 0x1a1c33f868304ea 0x2409780430c8e)) (q (w 0x1a5a00ec02d0c86 0x442e4400d801a 0x9d4149800d04aa 0x340088036801b) (w 0x74324867d0052 0x1ee43d18072801b 0x761a780df0902 0xb600f8063000d))) (q (q (w 0x8a00ec01d0019 0xa42d380378012 0xd433e401d803a 0x1a006c00d003a) (w 0x40444007857e 0x1fa00ec00d00fe 0x442e540358002 0x16600885d28087)) (q (w 0xd62038c8130b2d 0x403340738022 0x10740ab806c80cf 0x1c3433780e706ce) (w 0x20620883cf0692 0x4bc17a82e10a69 0x1bc0d98734811b 0x122c3378081007e))))))) (q (q (q (q (q (q (w 0x65c0a482f5011a 0x304156805d0f06 0x1af435186b50cea 0x22a01fc12f079e) (w 0x9c427f4081825e 0x3c407d408d84ee 0x2040468081025e 0x402c86b10236)) (q (w 0x1b9c0068045007e 0x76011800d003a 0xfe006837b0111 0x30c11c839b09dd) (w 0x1214026836d0122 0xc039404d879e 0xf3c41680b5009a 0xfc0448427001a))) (q (q (w 0x13201fc01d0046 0x13600680bb016a 0x1aac1e7814d07fd 0x4bc25486710afe) (w 0x203413884850d42 0x34022812f009a 0x7600e8023007e 0x194a01fc0930b65)) (q (w 0xbec351404d808e 0x45434a40598d42 0x36a039c01d001a 0x9d413184430982) (w 0x41c3468081817a 0x3400e801506c6 0x1c0c07a868e811b 0x1b6408683a7073e)))) (q (q (q (w 0x197400885c904aa 0x1a3424284a90d22 0x1cc00a800305f2 0xaea006c00d003a) (w 0x2dc1a585e5018e 0x343244015855a 0x3600e8073011a 0x1ce33f801d801e)) (q (w 0x236039836300b1 0x1ba049c0290b55 0xf540e2841d03de 0x62420a82151072) (w 0x9d405e84ed09ba 0x1cc049837f090a 0xcc08c4073811a 0xc17c82550db2))) (q (q (w 0x43404680730c96 0x1a84021808d04aa 0x3400785a68067 0x15c34440438052) (w 0x1ce105801d001a 0x442e383891065 0x7403982750086 0xedc07780608087)) (q (w 0x3434484d1022e 0x3643404061803a 0xe2436c83a7073e 0xbe425480110b8e) (w 0xc34186590066 0x18424280430c8e 0x7600e8687003a 0x202021c0d90b59))))) (q (q (q (q (w 0x186019801d06fe 0xd2402e806908d9 0x170c381870909fe 0x124371405d8b9e) (w 0x38c00882750ba6 0x194c006817f0d7a 0xd601a801c8093 0x1f7c12182050071)) (q (w 0xec14a80110096 0xbcc22e83630526 0xba201cc37f0006 0x12c04587df02fa) (w 0x11741b180390022 0xd41bf82ad05e6 0xe600e80330006 0x225c296801509c1))) (q (q (w 0x4402587df0302 0xbcc22e83630072 0x30401a837f055a 0x136201cc01d0006) (w 0x1bc2b5844102c2 0x11a40f780f708a2 0x8541878041038a 0x98c13f8839114e)) (q (w 0x33c13a876709ba 0xdfc01c8047017a 0xcc1b182f3006a 0xa41154035803a) (w 0xe9c1cf80428073 0x12a4008859700e2 0xd42d78427090a 0xee00182f90066)))) (q (q (q (w 0x8c01a8039010e 0x33c12a807c8073 0x7400885a10b2e 0x6c01d85af084e) (w 0x8c01a800d0072 0x2c03682a08037 0xc243ef879f0302 0xdfc156849904aa)) (q (w 0x4402e400b8182 0xcc20880a901ea 0xe600e837f090a 0x14bc00a87df0e69) (w 0xdfc156850509fe 0xe400885cf0b86 0xc06082f90016 0x7401984850952))) (q (q (w 0x48c005401580c2 0x5400885c08017 0x121425480610016 0xd400d801d0066) (w 0x56044800b8046 0x5600a800b0091 0xb240168471009d 0x44402f82af10be)) (q (w 0x16444338065003e 0x954371826d0756 0x442e9817f0d7a 0x340018023067e) (w 0x16da005c0150016 0x1dba006c5a7002e 0x3200ac00b0866 0x3604480290016)))))) (q (q (q (q (q (w 0x1fc0068067007d 0x4c1f780788037 0x132c035816b023a 0x2c013401d8652) (w 0xb61bd8098804f 0x129a019c3cd0cf5 0xe9412a807b087e 0x442eb403588ae)) (q (w 0xee139803c8073 0xa42d9802d0b2d 0x6c2138011001a 0x142006c00b005e) (w 0x3200dc34300be 0x54a014c02703b2 0x442cb80230756 0x3c2d3803f099e))) (q (q (w 0x3600680270052 0x4360802d0071 0x8c00586790012 0x9e005800d0d7e) (w 0x2f41bf80111175 0x2c007868b0cae 0x9c34c800d0d7e 0x1dc05840298016)) (q (w 0x17c00980850eb6 0xe6400f863b080e 0x4f4117824902ee 0x6fc2ca81d304ce) (w 0x175c37183ab0eae 0x20c00180910022 0x3c345833f0d72 0x1afc011800b0416)))) (q (q (q (w 0x3401386990052 0x1f1c00440138016 0x9e00680a70046 0x166418583c90141) (w 0x1704092844905c6 0x9c327864b009a 0x29c32180090022 0x8c0098017001a)) (q (w 0x2f40538586804f 0x192433e80110b92 0x340098017004e 0x16440298050804f) (w 0x8c05e842f01d6 0x160978005066e 0x9541ff83cd0069 0x142e983a50076))) (q (q (w 0x4bc00e86bd0f8a 0xdc35086b10c86 0x114329800d0026 0x1a54013800d006e) (w 0x6f42814005804e 0x8e43d584e106ca 0x23c076802100b6 0x244156815d004a)) (q (w 0x8c00480b7025e 0x1ab416c8014803b 0x63403a857302d2 0x4bc3ef820b0166) (w 0x5c02c800d0012 0x4c074800b0046 0x29c0048001025e 0x560118005001a))))) (q (q (q (q (w 0x7940b4801d0b99 0x44032820b0166 0x3a4005800d0132 0x34053812f002a) (w 0xce43714015800a 0x2441d282490eae 0x5433482f30b86 0x14105812f0022)) (q (w 0x8c005800d0012 0x6c436858a802b 0x29c00a8013013a 0x1dc200bc023001a) (w 0x1f4413587490286 0x104423683470696 0xe641cf83a70d1e 0x99c24482370492))) (q (q (w 0x1f7c3ab826d03aa 0x24400b85c90dc6 0x1a4406581150006 0x3405380150d1a) (w 0x14032820b0026 0x1af2001c0230016 0x1f4c2c8401582e2 0x34011809d0036)) (q (w 0x115c29a40178026 0x9543e283a50066 0x19c435880b705c2 0x8c09780090d42) (w 0x5c2e9812f01d2 0x1140098015001a 0x14001800d0012 0xe00186950046)))) (q (q (w 0x95414b81dd0055 0x1a1c02b85c7014a 0x16011800b001e 0x1702004c1090ca9) (w 0x1084018400b8212 0xa4c136813f07d2 0x4004800b04aa 0x133c00c811f000a)) (q (w 0x18c00340018022 0x1154087832f003e 0xfa41e88419027e 0x3400084cf0032) (w 0x4c02a80030026 0x6 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h96 h100 h106 h108 h116 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2460 u64 64) u176 176),Z4007⟩,⟨Z353,(R u79 Z1595 79),(R u121 Z3041 121),(R Z4126 u115 115)⟩,⟨Z671,(R u101 Z1933 101),Z3522,Z671⟩,⟨Z990,Z2242,Z3899,Z990⟩⟩,⟨⟨Z35,Z1391,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4028 u84 84)⟩,⟨(R u74 Z497 74),(R u37 (R u1 Z1678 1) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z4145 u114 114) u124 124)⟩,⟨Z788,Z2011,Z3633,Z788⟩,⟨(R u85 Z1066 85),Z2343,Z3924,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1501 32),Z2772,Z4049⟩,⟨Z532,(R u100 Z1800 100),Z3259,Z4167⟩,⟨Z821,(R u100 Z2055 100),Z3691,Z821⟩,⟨(R u21 Z1133 21),(R u106 Z2373 106),Z3945,(R u21 Z1133 21)⟩⟩,⟨⟨Z172,Z1532,(R u57 Z2923 57),(R Z4087 u114 114)⟩,⟨Z558,(R u101 Z1891 101),Z3325,Z558⟩,⟨Z902,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3813,Z902⟩,⟨(R u120 Z1218 120),Z2414,Z3985,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R Z1336 u122 122),(R Z2484 u108 108),Z4013⟩,⟨Z405,(R u32 Z1608 32),(R u57 Z3112 57),Z4131⟩,⟨(R (R Z693 u10 10) u142 142),(R u37 Z1959 37),Z3546,(R (R Z693 u10 10) u142 142)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z2284 37),Z3908,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1442 u84 84) u96 96) u124 124),Z2700,(R Z4033 u84 84)⟩,⟨(R u74 Z502 74),(R u101 (R u65 Z1704 65) 101),(R Z3205 u122 122),(R Z4149 u115 115)⟩,⟨(R u32 Z793 32),(R u100 Z2042 100),Z3642,(R u32 Z793 32)⟩,⟨(R u21 Z1078 21),(R Z2351 u42 42),Z3931,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1510,(R u120 Z2794 120),Z4056⟩,⟨(R u79 Z543 79),(R (R u100 Z1866 100) u108 108),Z3263,(R u79 Z543 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2076 57),Z3697,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1156 85),Z2383,Z3952,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1544,(R u57 Z2927 57),Z4091⟩,⟨(R (R (R Z588 u10 10) u28 28) u140 140),(R u101 Z1896 101),Z3380,(R (R (R Z588 u10 10) u28 28) u140 140)⟩,⟨Z936,(R (R Z2193 u59 59) u171 171),Z3818,Z936⟩,⟨(R u57 Z1239 57),(R u79 Z2418 79),Z3991,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2490 57),(R Z4017 u84 84)⟩,⟨(R u1 Z421 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u121 Z3137 121),Z4135⟩,⟨(R u79 Z759 79),(R u37 Z1970 37),Z3598,(R u79 Z759 79)⟩,⟨(R u21 Z1044 21),(R u101 Z2311 101),(R Z3915 u124 124),(R u21 Z1044 21)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u21 Z1449 21),(R u37 (R u21 Z2720 21) 37),Z4040⟩,⟨(R u74 Z506 74),(R u106 (R u100 Z1753 100) 106),(R Z3210 u122 122),(R Z4156 u124 124)⟩,⟨(R u32 Z797 32),Z2046,Z3661,(R u32 Z797 32)⟩,⟨(R u21 Z1085 21),(R u106 Z2361 106),Z3935,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1514 32),(R Z2829 u56 56),Z4060⟩,⟨Z547,(R u37 Z1876 37),(R u120 Z3304 120),Z547⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 (R u106 Z2096 106) 121),Z3746,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1170 85),Z2390,Z3956,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,(R u32 Z1557 32),(R u121 Z2937 121),(R Z4097 u124 124)⟩,⟨(R u74 Z603 74),Z1905,Z3447,(R u74 Z603 74)⟩,⟨Z946,(R Z2218 u108 108),Z3824,Z946⟩,⟨(R u57 Z1251 57),Z2425,Z3999,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1377,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4024 u84 84)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1659,Z3158,Z4140⟩,⟨(R u79 Z773 79),(R Z1983 u167 167),Z3610,(R u79 Z773 79)⟩,⟨(R u21 Z1052 21),Z2329,Z3920,(R u21 Z1052 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨Z520,(R Z1787 u36 36),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4160⟩,⟨(R u79 Z808 79),(R u100 Z2050 100),Z3668,(R u79 Z808 79)⟩,⟨(R u85 Z1111 85),(R u106 Z2368 106),Z3941,(R u85 Z1111 85)⟩⟩,⟨⟨Z152,Z1518,(R u120 (R u116 Z2890 116) 120),Z4083⟩,⟨Z554,(R u37 Z1882 37),Z3319,Z554⟩,⟨Z897,(R u121 Z2109 121),Z3756,Z897⟩,⟨(R u32 Z1193 32),Z2409,(R Z3981 u84 84),(R u32 Z1193 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1566,(R u121 Z2944 121),Z4101⟩,⟨(R u79 Z647 79),(R u37 Z1909 37),Z3506,(R u79 Z647 79)⟩,⟨Z959,Z2222,Z3868,Z959⟩,⟨(R u121 Z1274 121),Z2429,(R Z4003 u115 115),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R (R Z2461 u64 64) u176 176),Z4008⟩,⟨Z401,Z1597,Z3105,Z4127⟩,⟨Z681,(R u101 Z1938 101),Z3524,Z681⟩,⟨Z992,Z2276,(R Z3900 u84 84),Z992⟩⟩,⟨⟨(R u1 Z36 1),Z1392,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4029 u84 84)⟩,⟨(R u106 (R u74 Z498 74) 106),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4146 u114 114)⟩,⟨(R u32 Z789 32),Z2020,Z3635,(R u32 Z789 32)⟩,⟨(R u85 Z1068 85),Z2344,Z3926,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1503 32),(R Z2776 u56 56),Z4051⟩,⟨(R Z538 u15 15),(R Z1817 u115 115),Z3260,(R Z538 u15 15)⟩,⟨Z830,(R u120 (R u100 Z2056 100) 120),Z3692,Z830⟩,⟨(R u21 Z1140 21),(R u106 Z2374 106),Z3947,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1533,(R u57 Z2924 57),(R Z4088 u114 114)⟩,⟨Z565,(R u101 Z1892 101),Z3327,Z565⟩,⟨Z903,Z2170,Z3814,Z903⟩,⟨(R u120 Z1224 120),(R u79 Z2415 79),Z3986,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1341,Z2485,Z4014⟩,⟨Z406,(R u32 Z1609 32),(R u57 Z3117 57),Z4132⟩,⟨(R u74 Z715 74),(R u37 Z1960 37),Z3557,(R u74 Z715 74)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z2285 37),Z3909,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z1445 u84 84) u96 96) u124 124),(R u37 (R u21 Z2710 21) 37),Z4034⟩,⟨(R u106 (R u74 Z503 74) 106),Z1712,(R Z3206 u122 122),(R (R Z4151 u115 115) u124 124)⟩,⟨(R u32 Z794 32),(R u120 (R u100 Z2043 100) 120),Z3645,(R u32 Z794 32)⟩,⟨(R u21 Z1080 21),(R Z2354 u42 42),(R Z3932 u114 114),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1511 32),Z2806,(R Z4057 u114 114)⟩,⟨(R u79 Z544 79),(R u37 Z1873 37),(R u120 Z3292 120),(R u79 Z544 79)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2080 57),Z3703,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1166 85),Z2385,(R Z3953 u114 114),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1546,(R u57 Z2928 57),Z4092⟩,⟨(R (R Z590 u28 28) u140 140),(R u101 Z1898 101),Z3422,(R (R Z590 u28 28) u140 140)⟩,⟨Z941,(R (R Z2194 u59 59) u171 171),Z3820,Z941⟩,⟨(R u57 Z1242 57),Z2420,Z3992,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2537 u114 114) u115 115),(R Z4018 u84 84)⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z3138 121),Z4136⟩,⟨(R u79 Z767 79),(R u37 Z1971 37),Z3602,(R u79 Z767 79)⟩,⟨(R u21 Z1045 21),(R u101 Z2316 101),Z3916,(R u21 Z1045 21)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u21 Z1452 21),(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨Z512,Z1765,Z3211,(R Z4157 u124 124)⟩,⟨(R u79 Z804 79),(R u120 Z2047 120),Z3663,(R u79 Z804 79)⟩,⟨(R u85 Z1104 85),(R u106 Z2362 106),(R Z3937 u124 124),(R u85 Z1104 85)⟩⟩,⟨⟨Z141,(R u32 Z1515 32),(R Z2830 u56 56),(R Z4062 u124 124)⟩,⟨Z548,(R u37 Z1878 37),(R (R Z3313 u96 96) u124 124),Z548⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 (R u106 Z2100 106) 121),Z3747,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,Z2394,(R Z3958 u124 124),Z1182⟩⟩,⟨⟨Z287,(R u32 Z1558 32),(R u121 Z2938 121),(R Z4098 u124 124)⟩,⟨(R Z616 u108 108),(R u37 Z1906 37),Z3488,(R Z616 u108 108)⟩,⟨Z954,(R Z2219 u108 108),Z3825,Z954⟩,⟨Z1256,(R u79 Z2426 79),Z4000,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1388,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4025 u84 84)⟩,⟨(R u106 (R u74 Z489 74) 106),(R u37 (R u1 Z1666 1) 37),Z3168,(R (R Z4141 u114 114) u115 115)⟩,⟨(R u79 Z774 79),(R u101 Z1986 101),Z3611,(R u79 Z774 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3921,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),Z2753,Z4045⟩,⟨Z521,(R Z1788 u36 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4161⟩,⟨(R u79 Z810 79),(R u120 Z2051 120),Z3670,(R u79 Z810 79)⟩,⟨Z1129,Z2370,Z3942,Z1129⟩⟩,⟨⟨Z155,Z1519,(R u120 (R u116 Z2903 116) 120),Z4084⟩,⟨(R u79 Z555 79),(R u37 (R Z1888 u5 5) 37),Z3321,(R u79 Z555 79)⟩,⟨Z898,(R u106 Z2148 106),Z3757,Z898⟩,⟨(R u32 Z1196 32),Z2411,(R Z3982 u84 84),(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z331 79),Z1571,(R (R u121 Z2945 121) u122 122),Z4102⟩,⟨(R u79 Z648 79),(R u37 Z1910 37),Z3517,(R u79 Z648 79)⟩,⟨Z962,Z2229,Z3895,Z962⟩,⟨(R u121 Z1277 121),Z2435,(R Z4004 u115 115),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2482 u108 108),(R Z4011 u124 124)⟩,⟨Z402,(R u79 Z1598 79),(R u57 Z3106 57),Z4128⟩,⟨Z691,(R u101 Z1940 101),Z3525,Z691⟩,⟨Z995,(R u37 Z2278 37),Z3901,Z995⟩⟩,⟨⟨(R u1 Z38 1),Z1393,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4031 u84 84) u124 124)⟩,⟨(R u106 (R u74 Z500 74) 106),(R u101 (R u65 Z1698 65) 101),(R (R Z3183 u58 58) u190 190),(R Z4147 u114 114)⟩,⟨Z790,Z2026,Z3639,Z790⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2345,Z3927,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1504 32),(R Z2777 u56 56),Z4052⟩,⟨Z541,(R u116 (R u100 Z1847 100) 116),Z3261,Z541⟩,⟨(R u21 (R u1 Z836 1) 21),(R u120 Z2057 120),Z3694,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1142 21),Z2379,Z3948,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1536,(R u57 Z2925 57),(R Z4089 u115 115)⟩,⟨Z570,(R u101 Z1894 101),Z3328,Z570⟩,⟨Z908,Z2188,Z3816,Z908⟩,⟨(R (R Z1229 u84 84) u96 96),Z2416,Z3989,(R (R Z1229 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1358,(R Z2486 u108 108),Z4015⟩,⟨(R u1 Z417 1),(R u32 Z1614 32),(R u57 Z3118 57),(R Z4133 u114 114)⟩,⟨(R u79 Z756 79),(R u37 Z1961 37),Z3559,(R u79 Z756 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2291 37),(R Z3910 u114 114),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z1446 u84 84) u96 96) u124 124),(R u37 (R u21 Z2716 21) 37),Z4036⟩,⟨(R u106 (R u74 Z504 74) 106),(R (R Z1734 u36 36) u42 42),(R Z3207 u122 122),(R Z4152 u115 115)⟩,⟨Z795,(R u100 Z2044 100),Z3649,Z795⟩,⟨(R u21 Z1081 21),(R u106 Z2356 106),(R Z3933 u115 115),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1512 32),Z2823,(R Z4058 u115 115)⟩,⟨(R u79 Z545 79),(R u37 Z1874 37),Z3293,(R u79 Z545 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2086 u42 42),Z3706,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1167 85),Z2387,(R Z3954 u115 115),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z188 u84 84),Z1553,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩,⟨(R (R (R Z591 u10 10) u28 28) u140 140),(R u101 Z1901 101),Z3427,(R (R (R Z591 u10 10) u28 28) u140 140)⟩,⟨Z943,(R (R Z2195 u59 59) u171 171),Z3821,Z943⟩,⟨(R u57 Z1245 57),(R u79 Z2421 79),Z3997,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4020 u84 84)⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u121 Z3143 121),(R Z4138 u124 124)⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),Z3603,(R u79 Z771 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2317 101),Z3917,(R u21 Z1046 21)⟩⟩,⟨⟨Z88,(R u21 Z1456 21),(R u101 (R u85 Z2742 85) 101),(R Z4042 u114 114)⟩,⟨Z515,Z1782,Z3231,Z4158⟩,⟨(R u79 Z805 79),(R u100 Z2048 100),Z3665,(R u79 Z805 79)⟩,⟨(R u85 Z1105 85),(R u106 Z2366 106),Z3938,(R u85 Z1105 85)⟩⟩,⟨⟨Z146,(R u32 Z1516 32),(R u120 Z2840 120),Z4063⟩,⟨(R u79 Z550 79),(R u37 Z1879 37),Z3317,(R u79 Z550 79)⟩,⟨Z894,(R u121 Z2102 121),Z3750,Z894⟩,⟨(R u32 Z1187 32),Z2399,Z3959,(R u32 Z1187 32)⟩⟩,⟨⟨Z288,(R u32 Z1560 32),(R u121 Z2940 121),Z4099⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1907 37),Z3501,(R (R Z644 u5 5) u15 15)⟩,⟨Z956,(R Z2220 u108 108),Z3854,Z956⟩,⟨(R u121 Z1265 121),(R u79 Z2427 79),(R Z4001 u114 114),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1389,Z2613,(R (R Z4026 u84 84) u114 114)⟩,⟨(R u106 (R u74 Z492 74) 106),(R u37 (R u1 Z1672 1) 37),Z3178,(R Z4142 u114 114)⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),Z3613,(R u79 Z775 79)⟩,⟨(R u85 Z1062 85),Z2333,(R Z3922 u84 84),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1496,Z2770,(R Z4047 u124 124)⟩,⟨Z522,(R u100 Z1796 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4165 u124 124)⟩,⟨(R u79 Z812 79),Z2052,Z3689,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),Z2371,(R Z3943 u84 84),(R u21 Z1130 21)⟩⟩,⟨⟨Z158,Z1520,(R u120 (R u116 Z2904 116) 120),Z4085⟩,⟨(R u79 Z556 79),(R u101 Z1889 101),Z3322,(R u79 Z556 79)⟩,⟨Z899,(R u106 (R u74 Z2152 74) 106),Z3810,Z899⟩,⟨(R u32 Z1199 32),(R u79 Z2412 79),Z3983,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1579 u15 15),(R u121 Z3037 121),Z4124⟩,⟨Z651,(R u37 Z1911 37),Z3519,Z651⟩,⟨(R (R Z984 u84 84) u115 115),Z2230,Z3896,(R (R Z984 u84 84) u115 115)⟩,⟨Z1288,(R (R Z2456 u64 64) u176 176),Z4005,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2483 u108 108),(R Z4012 u124 124)⟩,⟨Z404,(R u79 Z1599 79),(R u57 Z3111 57),(R Z4130 u124 124)⟩,⟨(R (R Z692 u10 10) u142 142),Z1958,Z3545,(R (R Z692 u10 10) u142 142)⟩,⟨Z1001,(R u37 Z2281 37),Z3905,Z1001⟩⟩,⟨⟨(R u1 Z39 1),Z1423,(R (R Z2620 u59 59) u179 179),(R Z4032 u84 84)⟩,⟨(R u106 (R u74 Z501 74) 106),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4148 u115 115)⟩,⟨(R u32 Z791 32),(R (R Z2034 u36 36) u56 56),Z3641,(R u32 Z791 32)⟩,⟨(R u21 Z1077 21),Z2349,Z3930,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,(R u120 Z2793 120),Z4055⟩,⟨Z542,(R u116 (R u100 Z1850 100) 116),Z3262,Z542⟩,⟨(R u21 (R u1 Z842 1) 21),Z2064,Z3696,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),Z2382,Z3951,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1543,(R u57 Z2926 57),(R Z4090 u115 115)⟩,⟨Z572,(R u101 Z1895 101),Z3351,Z572⟩,⟨(R (R Z932 u84 84) u114 114),(R (R Z2191 u59 59) u171 171),Z3817,(R (R Z932 u84 84) u114 114)⟩,⟨Z1235,(R u79 Z2417 79),Z3990,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2487 u108 108),Z4016⟩,⟨(R u1 Z420 1),(R u32 Z1620 32),(R u121 Z3132 121),(R Z4134 u115 115)⟩,⟨(R u79 Z758 79),(R u37 Z1969 37),Z3560,(R u79 Z758 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2304 101),Z3913,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),Z1447,(R u37 (R u21 Z2719 21) 37),Z4037⟩,⟨(R u106 (R u74 Z505 74) 106),(R u106 (R u100 Z1749 100) 106),(R Z3209 u122 122),(R Z4153 u115 115)⟩,⟨(R u32 Z796 32),(R u120 Z2045 120),Z3651,(R u32 Z796 32)⟩,⟨(R u21 Z1083 21),Z2358,Z3934,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1513 32),Z2824,Z4059⟩,⟨Z546,(R u37 Z1875 37),(R u120 Z3298 120),Z546⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 (R u106 Z2093 106) 121),Z3742,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1168 85),Z2388,Z3955,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1554 32),(R u121 Z2935 121),Z4094⟩,⟨(R u74 Z592 74),(R u101 (R Z1904 u69 69) 101),Z3446,(R u74 Z592 74)⟩,⟨Z945,(R Z2217 u108 108),Z3823,Z945⟩,⟨(R u57 Z1248 57),(R u79 Z2424 79),Z3998,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1374,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4021 u84 84)⟩,⟨(R u74 (R u65 Z440 65) 74),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z3144 121),Z4139⟩,⟨(R u79 Z772 79),(R u37 Z1974 37),Z3608,(R u79 Z772 79)⟩,⟨(R u21 Z1049 21),Z2325,Z3918,(R u21 Z1049 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1458 21),(R u101 (R u85 Z2745 85) 101),(R Z4043 u115 115)⟩,⟨Z516,Z1785,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4159⟩,⟨(R u79 Z807 79),(R u120 (R u100 Z2049 100) 120),Z3666,(R u79 Z807 79)⟩,⟨(R u85 Z1109 85),(R u106 Z2367 106),Z3939,(R u85 Z1109 85)⟩⟩,⟨⟨Z149,Z1517,(R u120 Z2841 120),Z4064⟩,⟨(R u79 Z551 79),(R u37 Z1880 37),Z3318,(R u79 Z551 79)⟩,⟨Z896,(R u121 Z2106 121),Z3752,Z896⟩,⟨(R u32 Z1190 32),(R Z2408 u15 15),Z3960,(R u32 Z1190 32)⟩⟩,⟨⟨Z289,(R u32 Z1562 32),(R u121 Z2941 121),Z4100⟩,⟨(R u79 Z645 79),(R u37 Z1908 37),Z3503,(R u79 Z645 79)⟩,⟨Z957,(R Z2221 u108 108),Z3866,Z957⟩,⟨(R u121 Z1268 121),(R u79 Z2428 79),(R Z4002 u114 114),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1390,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4027 u84 84) u115 115)⟩,⟨(R u106 (R u74 Z495 74) 106),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4143 u114 114)⟩,⟨Z777,Z2009,Z3632,Z777⟩,⟨(R u85 Z1064 85),Z2339,Z3923,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2771,Z4048⟩,⟨Z528,(R u100 Z1798 100),Z3258,(R Z4166 u124 124)⟩,⟨Z818,(R u120 (R u100 Z2054 100) 120),Z3690,Z818⟩,⟨(R u21 Z1131 21),(R u106 Z2372 106),Z3944,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z163 u36 36),Z1525,(R u120 Z2909 120),Z4086⟩,⟨(R u79 Z557 79),(R u101 Z1890 101),Z3323,(R u79 Z557 79)⟩,⟨Z901,(R u106 (R u74 Z2161 74) 106),Z3811,Z901⟩,⟨(R Z1205 u56 56),Z2413,Z3984,(R Z1205 u56 56)⟩⟩,⟨⟨(R u79 Z335 79),Z1592,(R u121 Z3038 121),(R Z4125 u114 114)⟩,⟨(R Z669 u69 69),(R u37 Z1913 37),Z3521,(R Z669 u69 69)⟩,⟨(R (R Z985 u84 84) u115 115),Z2233,Z3898,(R (R Z985 u84 84) u115 115)⟩,⟨Z1293,(R (R Z2458 u64 64) u176 176),Z4006,Z1293⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
